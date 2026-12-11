import { type BranchId, type CompiledIR, evalBuild } from "../compile/ir.ts"
import type {
	Forest,
	InterNode,
	LeafNode,
	LeoFrame,
	NontermAlt,
	NontermNode,
	Packed
} from "../engine/structures.ts"
import { assertNever, type Ambiguity, type Token } from "../errors.ts"
import { recoverValue } from "../internal/erased.ts"
import type { ParseResult } from "../results.ts"
import { spanOf, type Span } from "../span.ts"
import {
	createVirtualIdCounter,
	getCanonicalNontermAlts,
	getSortedInterAlts,
	unrollLeoChainOutsideIn,
	type VirtualIdCounter
} from "./ambiguity.ts"
import { countCandidates, countTransparentSubtree } from "./count.ts"

export interface TokenAccessor {
	readonly length: number
	get(index: number): Token<string>
}

export function arrayTokenAccessor(tokens: readonly Token<string>[]): TokenAccessor {
	return {
		get length(): number {
			return tokens.length
		},
		get(index: number): Token<string> {
			const t = tokens[index]
			if (t === undefined) {
				throw new RangeError(`Token index ${index} out of bounds [0, ${tokens.length})`)
			}
			return t
		}
	}
}

/**
 * Tier 2 Arena SPPF view interface (defined here so `evaluate.ts` and `batch-gll.ts` stay cleanly decoupled).
 */
export interface BatchArenaView {
	readonly sppfKind: Uint8Array
	readonly sppfGssOrPos: Int32Array
	readonly sppfSlotOrKind: Int32Array
	readonly sppfEnd: Int32Array
	readonly sppfAltTag0: Uint8Array
	readonly sppfBranchOrChain0: Int32Array
	readonly sppfLeft0: Int32Array
	readonly sppfRightOrTail0: Int32Array
	readonly sppfExtraHead: Int32Array
	readonly altTag: Uint8Array
	readonly altBranchOrChain: Int32Array
	readonly altLeft: Int32Array
	readonly altRightOrTail: Int32Array
	readonly altNext: Int32Array
	readonly gssRule: Int32Array
	readonly gssState: Int32Array
	readonly gssStart: Int32Array
	readonly leoBranch: Int32Array
	readonly leoLeft: Int32Array
	readonly leoGss: Int32Array
	readonly leoNext: Int32Array
	readonly narrowedLeaves: ReadonlyMap<number, Token<string>>
}

export const ARENA_SPPF_LEAF = 0
export const ARENA_SPPF_INTER = 1
export const ARENA_SPPF_NONTERM = 2
export const ARENA_ALT_NONE = 0
export const ARENA_ALT_PACKED = 1
export const ARENA_ALT_LEO = 2

// ---- Iterative evaluation over Tier 3 Forest SPPF (§8.3, §9.1–§9.4) ----

function applyTokItemMap(
	ir: CompiledIR,
	branchId: BranchId,
	itemIndex: number,
	val: unknown
): unknown {
	const item = ir.branches[branchId]?.items[itemIndex]
	if (item !== undefined && item.tag === "Tok" && item.mapFn !== null) {
		// Invariant: for a `Tok` item, `val` is always its `Token<string>` leaf.
		const tok = val
		if (typeof tok === "object" && tok !== null && "span" in tok) {
			const maybeSpan = tok.span
			if (
				typeof maybeSpan === "object" &&
				maybeSpan !== null &&
				"start" in maybeSpan &&
				"end" in maybeSpan &&
				typeof maybeSpan.start === "number" &&
				typeof maybeSpan.end === "number"
			) {
				return item.mapFn(tok, { start: maybeSpan.start, end: maybeSpan.end })
			}
		}
	}
	return val
}

function applyTokItemMapsInPlace(ir: CompiledIR, branchId: BranchId, values: unknown[]): void {
	const branch = ir.branches[branchId]
	if (branch === undefined) return
	for (let i = 0; i < branch.items.length; i += 1) {
		const item = branch.items[i]
		if (item !== undefined && item.tag === "Tok" && item.mapFn !== null) {
			values[i] = applyTokItemMap(ir, branchId, i, values[i])
		}
	}
}

/**
 * Unpacks the flat item-value array for a branch from its binarized `(left, right)` forest nodes
 * along the unique derivation path (called only after candidate count === 1 is verified).
 * Strictly iterative (explicit stack).
 */
function evalUniqueForestValue(
	startNode: Forest,
	rootIsBoundary: boolean,
	ir: CompiledIR,
	tokens: TokenAccessor,
	endOffset: number,
	userMemo: ReadonlyMap<number, unknown>,
	nestedLeoUserMemo: ReadonlyMap<string, unknown>,
	virtualCounter: VirtualIdCounter
): unknown {
	type Task =
		| { readonly tag: "EvalNode"; readonly node: Forest; readonly isRoot: boolean }
		| {
				readonly tag: "ApplyBranch"
				readonly branchId: BranchId
				readonly arity: number
				readonly startPos: number
				readonly endPos: number
		  }
		| {
				readonly tag: "ApplyLeo"
				readonly frames: readonly LeoFrame[]
				readonly stopAtUserIdx: number
				readonly endPos: number
				readonly itemCounts: readonly number[]
		  }

	const tasks: Task[] = [{ tag: "EvalNode", node: startNode, isRoot: rootIsBoundary }]
	const valStack: unknown[] = []

	function pushPackedBranch(
		branchId: BranchId,
		left: Forest | null,
		right: Forest | null,
		startPos: number,
		endPos: number
	): void {
		const branch = ir.branches[branchId]
		const arity = branch?.items.length ?? 0
		tasks.push({ tag: "ApplyBranch", branchId, arity, startPos, endPos })
		if (arity === 0) return
		if (arity === 1) {
			if (right !== null) {
				tasks.push({ tag: "EvalNode", node: right, isRoot: false })
			}
			return
		}
		// Unwind InterNode spine iteratively into item nodes [item_0 .. item_{arity-1}]
		const itemNodes: Forest[] = []
		if (right !== null) itemNodes.push(right)
		let cur: Forest | null = left
		while (cur !== null && cur.tag === "Inter") {
			if (cur.right0 !== null) itemNodes.push(cur.right0)
			cur = cur.left0
		}
		if (cur !== null) itemNodes.push(cur)
		// `itemNodes` is right-to-left; push onto LIFO `tasks` in right-to-left order so left runs first!
		for (let i = 0; i < itemNodes.length; i += 1) {
			const itNode = itemNodes[i]
			if (itNode !== undefined) {
				tasks.push({ tag: "EvalNode", node: itNode, isRoot: false })
			}
		}
	}

	function pushLeftItems(left: Forest | null): number {
		if (left === null) return 0
		const itemNodes: Forest[] = []
		let cur: Forest | null = left
		while (cur !== null && cur.tag === "Inter") {
			if (cur.right0 !== null) itemNodes.push(cur.right0)
			cur = cur.left0
		}
		if (cur !== null) itemNodes.push(cur)
		for (let i = 0; i < itemNodes.length; i += 1) {
			const itNode = itemNodes[i]
			if (itNode !== undefined) {
				tasks.push({ tag: "EvalNode", node: itNode, isRoot: false })
			}
		}
		return itemNodes.length
	}

	while (tasks.length > 0) {
		const task = tasks.pop()
		if (task === undefined) break

		switch (task.tag) {
			case "EvalNode": {
				const n = task.node
				if (n.tag === "Leaf") {
					valStack.push(n.token)
					break
				}
				if (n.tag === "Inter") {
					// Standalone InterNode shouldn't occur here; defensive handling
					if (n.right0 !== null) tasks.push({ tag: "EvalNode", node: n.right0, isRoot: false })
					if (n.left0 !== null) tasks.push({ tag: "EvalNode", node: n.left0, isRoot: false })
					break
				}
				// NontermNode
				if (!task.isRoot && (ir.rules[n.gss.rule]?.isUser ?? false)) {
					valStack.push(userMemo.get(n.id))
					break
				}
				const { node: normN, alts } = getCanonicalNontermAlts(n, ir, virtualCounter)
				const soleAlt = alts[0]
				if (soleAlt === undefined) {
					valStack.push(undefined)
					break
				}
				if (soleAlt.tag === "Packed") {
					pushPackedBranch(
						soleAlt.branch,
						soleAlt.left,
						soleAlt.right,
						normN.gss.startPos,
						normN.endPos
					)
				} else {
					const frames = unrollLeoChainOutsideIn(soleAlt.chain)
					let stopAtUserIdx = frames.length
					for (let k = 1; k < frames.length; k += 1) {
						const fk = frames[k]
						if (fk !== undefined && (ir.rules[fk.gss.rule]?.isUser ?? false)) {
							stopAtUserIdx = k
							break
						}
					}
					// Evaluate left-to-right: frames[0].left, ..., frames[stopAtUserIdx-1].left, then inner value
					// Since `tasks` is LIFO, push ApplyLeo first, then inner, then frames[stopAtUserIdx-1].left .. frames[0].left
					const itemCounts: number[] = Array.from({ length: stopAtUserIdx }, () => 0)
					tasks.push({
						tag: "ApplyLeo",
						frames,
						stopAtUserIdx,
						endPos: normN.endPos,
						itemCounts
					})
					if (stopAtUserIdx === frames.length) {
						tasks.push({ tag: "EvalNode", node: soleAlt.tail, isRoot: false })
					}
					for (let k = stopAtUserIdx - 1; k >= 0; k -= 1) {
						const fk = frames[k]
						if (fk !== undefined) {
							itemCounts[k] = pushLeftItems(fk.left)
						}
					}
				}
				break
			}
			case "ApplyBranch": {
				const startIdx = valStack.length - task.arity
				const values = valStack.splice(startIdx, task.arity)
				applyTokItemMapsInPlace(ir, task.branchId, values)
				const span = spanOf(tokens, task.startPos, task.endPos, endOffset)
				valStack.push(
					evalBuild(ir.branches[task.branchId]?.build ?? { tag: "Single" }, values, span)
				)
				break
			}
			case "ApplyLeo": {
				let curVal: unknown
				if (task.stopAtUserIdx < task.frames.length) {
					const innerFrame = task.frames[task.stopAtUserIdx]
					curVal =
						innerFrame !== undefined
							? nestedLeoUserMemo.get(`u:${innerFrame.gss.id}:${task.endPos}`)
							: undefined
				} else {
					curVal = valStack.pop()
				}
				for (let k = task.stopAtUserIdx - 1; k >= 0; k -= 1) {
					const f = task.frames[k]
					const cnt = task.itemCounts[k] ?? 0
					if (f === undefined) continue
					const leftVals = cnt > 0 ? valStack.splice(valStack.length - cnt, cnt) : []
					leftVals.push(curVal)
					applyTokItemMapsInPlace(ir, f.branch, leftVals)
					const span = spanOf(tokens, f.gss.startPos, task.endPos, endOffset)
					curVal = evalBuild(ir.branches[f.branch]?.build ?? { tag: "Single" }, leftVals, span)
				}
				valStack.push(curVal)
				break
			}
			default:
				assertNever(task)
		}
	}

	return valStack[0]
}

/**
 * Evaluates all candidates (2 <= count <= maxCandidates) of an ambiguous user-rule `NontermNode`
 * in canonical order (§9.2). Because `leoAllowed === 0` for any rule with a resolver (and all
 * hidden rules owned by it), no `LeoPacked` exists inside its transparent region.
 * Strictly iterative.
 */
function enumerateUserCandidates(
	rootNode: NontermNode,
	ir: CompiledIR,
	tokens: TokenAccessor,
	endOffset: number,
	userMemo: ReadonlyMap<number, unknown>,
	virtualCounter: VirtualIdCounter
): unknown[] {
	// Memo:
	// - for NontermNode (non-root user or hidden): list of candidate values
	// - for InterNode: list of item-value prefix arrays `unknown[][]`
	const valueMemo = new Map<number, readonly unknown[]>()
	const tupleMemo = new Map<number, readonly (readonly unknown[])[]>()

	interface EnumFrame {
		readonly node: InterNode | NontermNode
		readonly alts: readonly Packed[]
		readonly deps: readonly (InterNode | NontermNode)[]
		depIdx: number
	}

	function isTransparentChild(f: Forest | null): f is InterNode | NontermNode {
		if (f === null || f.tag === "Leaf") return false
		if (f.tag === "Nonterm" && f.id !== rootNode.id && (ir.rules[f.gss.rule]?.isUser ?? false)) {
			return false
		}
		return true
	}

	function getNodeValues(f: Forest): readonly unknown[] {
		if (f.tag === "Leaf") return [f.token]
		if (f.tag === "Nonterm" && f.id !== rootNode.id && (ir.rules[f.gss.rule]?.isUser ?? false)) {
			return [userMemo.get(f.id)]
		}
		return valueMemo.get(f.id) ?? []
	}

	function pushEnum(n: InterNode | NontermNode): void {
		const alts: Packed[] = []
		if (n.tag === "Inter") {
			const sorted = getSortedInterAlts(n, ir)
			for (let i = 0; i < sorted.length; i += 1) {
				const a = sorted[i]
				if (a !== undefined) alts.push(a)
			}
		} else {
			const { alts: sorted } = getCanonicalNontermAlts(n, ir, virtualCounter)
			for (let i = 0; i < sorted.length; i += 1) {
				const a = sorted[i]
				if (a !== undefined && a.tag === "Packed") alts.push(a)
			}
		}
		const deps: (InterNode | NontermNode)[] = []
		for (let i = 0; i < alts.length; i += 1) {
			const a = alts[i]
			if (a === undefined) continue
			if (isTransparentChild(a.left)) deps.push(a.left)
			if (isTransparentChild(a.right)) deps.push(a.right)
		}
		stack.push({ node: n, alts, deps, depIdx: 0 })
	}

	const stack: EnumFrame[] = []
	pushEnum(rootNode)

	while (stack.length > 0) {
		const top = stack[stack.length - 1]
		if (top === undefined) break

		if (top.depIdx < top.deps.length) {
			const dep = top.deps[top.depIdx++]
			if (dep !== undefined) {
				const already = dep.tag === "Inter" ? tupleMemo.has(dep.id) : valueMemo.has(dep.id)
				if (!already) {
					pushEnum(dep)
				}
			}
			continue
		}

		stack.pop()
		const n = top.node

		if (n.tag === "Inter") {
			const tuples: (readonly unknown[])[] = []
			for (let i = 0; i < top.alts.length; i += 1) {
				const alt = top.alts[i]
				if (alt === undefined || alt.left === null || alt.right === null) continue
				const rightVals = getNodeValues(alt.right)
				if (alt.left.tag === "Inter") {
					const leftTuples = tupleMemo.get(alt.left.id) ?? []
					for (let l = 0; l < leftTuples.length; l += 1) {
						const lt = leftTuples[l]
						if (lt === undefined) continue
						for (let r = 0; r < rightVals.length; r += 1) {
							tuples.push([...lt, rightVals[r]])
						}
					}
				} else {
					const leftVals = getNodeValues(alt.left)
					for (let l = 0; l < leftVals.length; l += 1) {
						for (let r = 0; r < rightVals.length; r += 1) {
							tuples.push([leftVals[l], rightVals[r]])
						}
					}
				}
			}
			tupleMemo.set(n.id, tuples)
		} else {
			const vals: unknown[] = []
			const span = spanOf(tokens, n.gss.startPos, n.endPos, endOffset)
			for (let i = 0; i < top.alts.length; i += 1) {
				const alt = top.alts[i]
				if (alt === undefined) continue
				const branch = ir.branches[alt.branch]
				if (branch === undefined) continue
				const arity = branch.items.length

				if (arity === 0) {
					vals.push(evalBuild(branch.build, [], span))
				} else if (arity === 1) {
					if (alt.right === null) continue
					const rVals = getNodeValues(alt.right)
					for (let r = 0; r < rVals.length; r += 1) {
						const itemVals = [rVals[r]]
						applyTokItemMapsInPlace(ir, alt.branch, itemVals)
						vals.push(evalBuild(branch.build, itemVals, span))
					}
				} else if (alt.left !== null && alt.right !== null) {
					const rVals = getNodeValues(alt.right)
					if (alt.left.tag === "Inter") {
						const leftTuples = tupleMemo.get(alt.left.id) ?? []
						for (let l = 0; l < leftTuples.length; l += 1) {
							const lt = leftTuples[l]
							if (lt === undefined) continue
							for (let r = 0; r < rVals.length; r += 1) {
								const itemVals = [...lt, rVals[r]]
								applyTokItemMapsInPlace(ir, alt.branch, itemVals)
								vals.push(evalBuild(branch.build, itemVals, span))
							}
						}
					} else {
						const lVals = getNodeValues(alt.left)
						for (let l = 0; l < lVals.length; l += 1) {
							for (let r = 0; r < rVals.length; r += 1) {
								const itemVals = [lVals[l], rVals[r]]
								applyTokItemMapsInPlace(ir, alt.branch, itemVals)
								vals.push(evalBuild(branch.build, itemVals, span))
							}
						}
					}
				}
			}
			valueMemo.set(n.id, vals)
		}
	}

	return [...(valueMemo.get(rootNode.id) ?? [])]
}

type EvalFrame =
	| { readonly tag: "EvalUser"; readonly origNode: NontermNode }
	| {
			readonly tag: "FinishPackedUser"
			readonly origNode: NontermNode
			readonly normNode: NontermNode
	  }
	| {
			readonly tag: "ScanTrans"
			readonly stack: Forest[]
			readonly visited: Set<number>
			readonly boundaryId: number
	  }
	| {
			readonly tag: "LeoChain"
			readonly origNode: NontermNode | null
			readonly normNode: NontermNode | null
			readonly nestedKey: string | null
			readonly frames: readonly LeoFrame[]
			readonly startFrameIdx: number
			readonly tail: NontermNode
			readonly endPos: number
			frameIdx: number
			scannedTail: boolean
	  }

/**
 * Evaluates a Tier 3 `NontermNode` SPPF root strictly iteratively (§8.3, §9.1–§9.4).
 * Enforces:
 * - Two-phase outside-in / inside-out `LeoPacked` unfolding (Bug 1 fix)
 * - Local spine-trie reconstruction on multi-alt `LeoPacked` nodes (Bug 2 fix)
 * - Canonical alternative sorting before child ambiguity traversal (Bug 3 fix)
 * - Polynomial candidate counting & canonical resolver enumeration
 */
export function evaluateForest<K extends string, T>(
	ir: CompiledIR,
	root: NontermNode,
	tokens: TokenAccessor,
	endOffset: number
): ParseResult<K, T> {
	const virtualCounter = createVirtualIdCounter()
	const userMemo = new Map<number, unknown>()
	const nestedLeoUserMemo = new Map<string, unknown>()
	const evalStack: EvalFrame[] = [{ tag: "EvalUser", origNode: root }]

	let ambiguity: Ambiguity | null = null

	function pushScanTrans(forest: Forest | null, boundaryId: number): void {
		if (forest === null || forest.tag === "Leaf") return
		evalStack.push({
			tag: "ScanTrans",
			stack: [forest],
			visited: new Set(),
			boundaryId
		})
	}

	while (evalStack.length > 0 && ambiguity === null) {
		const top = evalStack[evalStack.length - 1]
		if (top === undefined) break

		switch (top.tag) {
			case "EvalUser": {
				evalStack.pop()
				const orig = top.origNode
				if (userMemo.has(orig.id)) break

				const { node: norm, alts } = getCanonicalNontermAlts(orig, ir, virtualCounter)
				const soleAlt = alts.length === 1 ? alts[0] : undefined
				if (soleAlt !== undefined && soleAlt.tag === "LeoPacked") {
					const frames = unrollLeoChainOutsideIn(soleAlt.chain)
					evalStack.push({
						tag: "LeoChain",
						origNode: orig,
						normNode: norm,
						nestedKey: null,
						frames,
						startFrameIdx: 0,
						tail: soleAlt.tail,
						endPos: norm.endPos,
						frameIdx: 0,
						scannedTail: false
					})
					break
				}

				// Packed (1 or >= 2 alts): first scan all child user-rule nodes in canonical left-to-right order
				evalStack.push({ tag: "FinishPackedUser", origNode: orig, normNode: norm })
				const scanNodes: Forest[] = []
				for (let i = alts.length - 1; i >= 0; i -= 1) {
					const a = alts[i]
					if (a !== undefined && a.tag === "Packed") {
						if (a.right !== null) scanNodes.push(a.right)
						if (a.left !== null) scanNodes.push(a.left)
					}
				}
				if (scanNodes.length > 0) {
					evalStack.push({
						tag: "ScanTrans",
						stack: scanNodes,
						visited: new Set(),
						boundaryId: norm.id
					})
				}
				break
			}

			case "ScanTrans": {
				if (top.stack.length === 0) {
					evalStack.pop()
					break
				}
				const node = top.stack.pop()
				if (node === undefined || node.tag === "Leaf") break
				if (top.visited.has(node.id)) break
				top.visited.add(node.id)

				if (node.tag === "Nonterm") {
					if (node.id !== top.boundaryId && (ir.rules[node.gss.rule]?.isUser ?? false)) {
						if (!userMemo.has(node.id)) {
							evalStack.push({ tag: "EvalUser", origNode: node })
						}
						break
					}
					const { node: norm, alts } = getCanonicalNontermAlts(node, ir, virtualCounter)
					if (alts.length === 1 && alts[0]?.tag === "LeoPacked") {
						const leoAlt = alts[0]
						const frames = unrollLeoChainOutsideIn(leoAlt.chain)
						// Find first inner user-rule frame (k >= 1), if any
						let firstUserIdx = frames.length
						for (let k = 1; k < frames.length; k += 1) {
							const fk = frames[k]
							if (fk !== undefined && (ir.rules[fk.gss.rule]?.isUser ?? false)) {
								firstUserIdx = k
								break
							}
						}
						// Push right-to-left onto top.stack: inner boundary first, then frames[firstUserIdx-1].left .. frames[0].left
						if (firstUserIdx < frames.length) {
							const innerFrame = frames[firstUserIdx]
							const nestedKey = `u:${innerFrame?.gss.id ?? -1}:${norm.endPos}`
							if (!nestedLeoUserMemo.has(nestedKey)) {
								// Push a task to evaluate the inner user-rule Leo segment AFTER frames[0..firstUserIdx-1].left!
								// To guarantee frames[0..firstUserIdx-1].left run BEFORE inner user-rule segment:
								// Pop current ScanTrans work after pushing LeoChain, then push a fresh ScanTrans for frames[0..firstUserIdx-1].left!
								evalStack.push({
									tag: "LeoChain",
									origNode: null,
									normNode: null,
									nestedKey,
									frames,
									startFrameIdx: firstUserIdx,
									tail: leoAlt.tail,
									endPos: norm.endPos,
									frameIdx: firstUserIdx,
									scannedTail: false
								})
								const prefixNodes: Forest[] = []
								for (let k = firstUserIdx - 1; k >= 0; k -= 1) {
									const fl = frames[k]?.left ?? null
									if (fl !== null) prefixNodes.push(fl)
								}
								if (prefixNodes.length > 0) {
									evalStack.push({
										tag: "ScanTrans",
										stack: prefixNodes,
										visited: new Set(),
										boundaryId: top.boundaryId
									})
								}
								break
							}
						} else {
							top.stack.push(leoAlt.tail)
						}
						for (let k = firstUserIdx - 1; k >= 0; k -= 1) {
							const fl = frames[k]?.left ?? null
							if (fl !== null) top.stack.push(fl)
						}
						break
					}
					for (let i = alts.length - 1; i >= 0; i -= 1) {
						const a = alts[i]
						if (a !== undefined && a.tag === "Packed") {
							if (a.right !== null) top.stack.push(a.right)
							if (a.left !== null) top.stack.push(a.left)
						}
					}
				} else {
					// InterNode
					const alts = getSortedInterAlts(node, ir)
					for (let i = alts.length - 1; i >= 0; i -= 1) {
						const a = alts[i]
						if (a !== undefined) {
							if (a.right !== null) top.stack.push(a.right)
							if (a.left !== null) top.stack.push(a.left)
						}
					}
				}
				break
			}

			case "FinishPackedUser": {
				evalStack.pop()
				const { origNode, normNode } = top
				const count = countCandidates(normNode, ir, ir.maxCandidates, virtualCounter)
				const rule = ir.rules[normNode.gss.rule]
				const span = spanOf(tokens, normNode.gss.startPos, normNode.endPos, endOffset)

				if (count === 1) {
					const val = evalUniqueForestValue(
						normNode,
						true,
						ir,
						tokens,
						endOffset,
						userMemo,
						nestedLeoUserMemo,
						virtualCounter
					)
					userMemo.set(origNode.id, val)
					userMemo.set(normNode.id, val)
				} else if (rule === undefined || rule.resolver === null) {
					ambiguity = {
						rule: rule?.name ?? "",
						span,
						reason: "no_resolver"
					}
				} else if (count > ir.maxCandidates) {
					ambiguity = {
						rule: rule.name,
						span,
						reason: "too_many_candidates"
					}
				} else {
					const cands = enumerateUserCandidates(
						normNode,
						ir,
						tokens,
						endOffset,
						userMemo,
						virtualCounter
					)
					const c0 = cands[0]
					const c1 = cands[1]
					const val = rule.resolver([c0, c1, ...cands.slice(2)], span)
					userMemo.set(origNode.id, val)
					userMemo.set(normNode.id, val)
				}
				break
			}

			case "LeoChain": {
				// Phase 1 (outside-in, left-to-right): resolve all child user-rule nodes in each frame.left, then tail
				if (top.frameIdx < top.frames.length) {
					const f = top.frames[top.frameIdx++]
					if (f !== undefined && f.left !== null) {
						pushScanTrans(f.left, -999999998)
					}
					break
				}
				if (!top.scannedTail) {
					top.scannedTail = true
					const tail = top.tail
					if (ir.rules[tail.gss.rule]?.isUser ?? false) {
						if (!userMemo.has(tail.id)) {
							evalStack.push({ tag: "EvalUser", origNode: tail })
						}
					} else {
						pushScanTrans(tail, -999999998)
					}
					break
				}

				// Phase 2 (inside-out, bottom-up): verify transparent ambiguity per user-rule segment, then build values
				evalStack.pop()
				const { frames, startFrameIdx, tail, endPos } = top

				// Partition frames[startFrameIdx .. frames.length - 1] into user-rule segments
				const segStarts: number[] = [startFrameIdx]
				for (let k = startFrameIdx + 1; k < frames.length; k += 1) {
					const fk = frames[k]
					if (fk !== undefined && (ir.rules[fk.gss.rule]?.isUser ?? false)) {
						segStarts.push(k)
					}
				}

				const countMemo = new Map<number, number>()
				let curVal: unknown

				// First check/evaluate `tail`
				const tailIsUser = ir.rules[tail.gss.rule]?.isUser ?? false
				if (tailIsUser) {
					curVal = userMemo.get(tail.id)
				} else {
					const tailCount = countTransparentSubtree(tail, ir, 1, virtualCounter, countMemo)
					if (tailCount > 1) {
						const lastSegStart = segStarts[segStarts.length - 1] ?? startFrameIdx
						const uFrame = frames[lastSegStart]
						const uRule = uFrame !== undefined ? ir.rules[uFrame.gss.rule] : undefined
						const ownerRule = uRule !== undefined ? ir.rules[uRule.owner] : undefined
						const reportStart = uFrame !== undefined ? uFrame.gss.startPos : tail.gss.startPos
						ambiguity = {
							rule: ownerRule?.name ?? uRule?.name ?? "",
							span: spanOf(tokens, reportStart, endPos, endOffset),
							reason: "no_resolver"
						}
						break
					}
					curVal = evalUniqueForestValue(
						tail,
						false,
						ir,
						tokens,
						endOffset,
						userMemo,
						nestedLeoUserMemo,
						virtualCounter
					)
				}

				// Process user-rule segments inside-out (innermost segment first -> guarantees innermost ambiguity!)
				for (let s = segStarts.length - 1; s >= 0; s -= 1) {
					const segStart = segStarts[s] ?? startFrameIdx
					const segEnd =
						s + 1 < segStarts.length ? (segStarts[s + 1] ?? frames.length) : frames.length
					const uFrame = frames[segStart]

					// Check transparent ambiguity across the entire user-rule segment before running any callbacks in it
					let segAmbiguous = false
					for (let k = segStart; k < segEnd; k += 1) {
						const fk = frames[k]
						if (fk !== undefined && fk.left !== null) {
							if (countTransparentSubtree(fk.left, ir, 1, virtualCounter, countMemo) > 1) {
								segAmbiguous = true
								break
							}
						}
					}
					if (segAmbiguous) {
						const uRule = uFrame !== undefined ? ir.rules[uFrame.gss.rule] : undefined
						const ownerRule = uRule !== undefined ? ir.rules[uRule.owner] : undefined
						const reportStart = uFrame !== undefined ? uFrame.gss.startPos : 0
						ambiguity = {
							rule: ownerRule?.name ?? uRule?.name ?? "",
							span: spanOf(tokens, reportStart, endPos, endOffset),
							reason: "no_resolver"
						}
						break
					}

					// Unambiguous segment: apply evalBuild inside-out from segEnd - 1 down to segStart
					for (let k = segEnd - 1; k >= segStart; k -= 1) {
						const fk = frames[k]
						if (fk === undefined) continue
						const branch = ir.branches[fk.branch]
						if (branch === undefined) continue
						const itemVals: unknown[] = []
						if (fk.left !== null) {
							// Collect left item nodes left-to-right iteratively
							const leftNodes: Forest[] = []
							let cur: Forest | null = fk.left
							while (cur !== null && cur.tag === "Inter") {
								if (cur.right0 !== null) leftNodes.push(cur.right0)
								cur = cur.left0
							}
							if (cur !== null) leftNodes.push(cur)
							for (let li = leftNodes.length - 1; li >= 0; li -= 1) {
								const ln = leftNodes[li]
								if (ln !== undefined) {
									itemVals.push(
										evalUniqueForestValue(
											ln,
											false,
											ir,
											tokens,
											endOffset,
											userMemo,
											nestedLeoUserMemo,
											virtualCounter
										)
									)
								}
							}
						}
						itemVals.push(curVal)
						applyTokItemMapsInPlace(ir, fk.branch, itemVals)
						const span = spanOf(tokens, fk.gss.startPos, endPos, endOffset)
						curVal = evalBuild(branch.build, itemVals, span)
					}
				}

				if (ambiguity !== null) break

				if (top.origNode !== null) {
					userMemo.set(top.origNode.id, curVal)
				}
				if (top.normNode !== null) {
					userMemo.set(top.normNode.id, curVal)
				}
				if (top.nestedKey !== null) {
					nestedLeoUserMemo.set(top.nestedKey, curVal)
				}
				break
			}

			default:
				assertNever(top)
		}
	}

	if (ambiguity !== null) {
		return { _tag: "Ambiguous", ambiguity }
	}

	const rootVal = userMemo.get(root.id)
	const rootSpan = spanOf(tokens, root.gss.startPos, root.endPos, endOffset)
	return {
		_tag: "Parsed",
		value: recoverValue<T>(rootVal),
		span: rootSpan
	}
}

// ---- Tier 2 Batch Arena SPPF Direct Evaluator (§9.3 item 4) ----

function isArenaUnambiguous(arena: BatchArenaView, rootIdx: number): boolean {
	const sppfKind = arena.sppfKind
	const sppfAltTag0 = arena.sppfAltTag0
	const sppfBranchOrChain0 = arena.sppfBranchOrChain0
	const sppfLeft0 = arena.sppfLeft0
	const sppfRightOrTail0 = arena.sppfRightOrTail0
	const sppfExtraHead = arena.sppfExtraHead
	const leoLeft = arena.leoLeft
	const leoNext = arena.leoNext

	const visited = new Set<number>()
	const stack: number[] = [rootIdx]

	while (stack.length > 0) {
		const idx = stack.pop()
		if (idx === undefined || idx < 0) continue
		if (visited.has(idx)) continue
		visited.add(idx)

		const kind = sppfKind[idx]
		if (kind === ARENA_SPPF_LEAF) continue
		if ((sppfExtraHead[idx] ?? -1) !== -1) return false

		const tag0 = sppfAltTag0[idx]
		if (tag0 === ARENA_ALT_PACKED) {
			const r = sppfRightOrTail0[idx] ?? -1
			const l = sppfLeft0[idx] ?? -1
			if (r >= 0) stack.push(r)
			if (l >= 0) stack.push(l)
		} else if (tag0 === ARENA_ALT_LEO) {
			const tail = sppfRightOrTail0[idx] ?? -1
			if (tail >= 0) stack.push(tail)
			let f = sppfBranchOrChain0[idx] ?? -1
			while (f >= 0) {
				const fl = leoLeft[f] ?? -1
				if (fl >= 0) stack.push(fl)
				f = leoNext[f] ?? -1
			}
		}
	}

	return true
}

/**
 * Materializes the reachable subgraph of a Tier 2 `BatchArenaView` into Tier 3 `Forest` nodes
 * (invoked ONLY on ambiguous Tier 2 parses or CST extraction — zero overhead on unambiguous parses!).
 * Strictly iterative.
 */
export function materializeArenaForest(
	arena: BatchArenaView,
	rootIdx: number,
	tokens: readonly Token<string>[]
): NontermNode {
	const gssMap = new Map<
		number,
		{
			readonly id: number
			readonly rule: number
			readonly state: number
			readonly startPos: number
			readonly edges: []
		}
	>()
	const forestMap = new Map<number, Forest>()
	const leoMap = new Map<number, LeoFrame>()

	function getGss(gssIdx: number) {
		let g = gssMap.get(gssIdx)
		if (g === undefined) {
			g = {
				id: gssIdx,
				rule: arena.gssRule[gssIdx] ?? 0,
				state: arena.gssState[gssIdx] ?? 0,
				startPos: arena.gssStart[gssIdx] ?? 0,
				edges: []
			}
			gssMap.set(gssIdx, g)
		}
		return g
	}

	function getForestStub(idx: number): Forest | null {
		if (idx < 0) return null
		const existing = forestMap.get(idx)
		if (existing !== undefined) return existing
		const kind = arena.sppfKind[idx]
		if (kind === ARENA_SPPF_LEAF) {
			const pos = arena.sppfGssOrPos[idx] ?? 0
			const tok = arena.narrowedLeaves.get(idx) ?? tokens[pos]
			const leaf: LeafNode = {
				tag: "Leaf",
				id: idx,
				pos,
				token: tok ?? {
					kind: "",
					span: { start: 0, end: 0 },
					origin: "source",
					bytes: new Uint8Array(0),
					text: ""
				}
			}
			forestMap.set(idx, leaf)
			return leaf
		}
		if (kind === ARENA_SPPF_INTER) {
			const inter: InterNode = {
				tag: "Inter",
				id: idx,
				slot: arena.sppfSlotOrKind[idx] ?? 0,
				gss: getGss(arena.sppfGssOrPos[idx] ?? 0),
				endPos: arena.sppfEnd[idx] ?? 0,
				branch0: arena.sppfBranchOrChain0[idx] ?? 0,
				left0: null,
				right0: null,
				extraAlts: null
			}
			forestMap.set(idx, inter)
			workQueue.push(idx)
			return inter
		}
		const nonterm: NontermNode = {
			tag: "Nonterm",
			id: idx,
			gss: getGss(arena.sppfGssOrPos[idx] ?? 0),
			endPos: arena.sppfEnd[idx] ?? 0,
			firstAlt: null,
			extraAlts: null
		}
		forestMap.set(idx, nonterm)
		workQueue.push(idx)
		return nonterm
	}

	function getLeoChain(startFrameIdx: number): LeoFrame {
		const cached = leoMap.get(startFrameIdx)
		if (cached !== undefined) return cached
		const chainIds: number[] = []
		let cur = startFrameIdx
		while (cur >= 0 && !leoMap.has(cur)) {
			chainIds.push(cur)
			cur = arena.leoNext[cur] ?? -1
		}
		let nextFrame: LeoFrame | null = cur >= 0 ? (leoMap.get(cur) ?? null) : null
		for (let i = chainIds.length - 1; i >= 0; i -= 1) {
			const fId = chainIds[i]
			if (fId === undefined) continue
			const frame: LeoFrame = {
				branch: arena.leoBranch[fId] ?? 0,
				left: getForestStub(arena.leoLeft[fId] ?? -1),
				gss: getGss(arena.leoGss[fId] ?? 0),
				next: nextFrame
			}
			leoMap.set(fId, frame)
			nextFrame = frame
		}
		const res = leoMap.get(startFrameIdx)
		if (res === undefined) {
			throw new Error("Internal error: empty Leo chain in arena")
		}
		return res
	}

	const workQueue: number[] = []
	const rootForest = getForestStub(rootIdx)

	let qHead = 0
	while (qHead < workQueue.length) {
		const idx = workQueue[qHead++]
		if (idx === undefined) continue
		const node = forestMap.get(idx)
		if (node === undefined || node.tag === "Leaf") continue

		if (node.tag === "Inter") {
			node.branch0 = arena.sppfBranchOrChain0[idx] ?? 0
			node.left0 = getForestStub(arena.sppfLeft0[idx] ?? -1)
			node.right0 = getForestStub(arena.sppfRightOrTail0[idx] ?? -1)
			let extra = arena.sppfExtraHead[idx] ?? -1
			if (extra >= 0) {
				const extras: Packed[] = []
				while (extra >= 0) {
					extras.push({
						tag: "Packed",
						branch: arena.altBranchOrChain[extra] ?? 0,
						left: getForestStub(arena.altLeft[extra] ?? -1),
						right: getForestStub(arena.altRightOrTail[extra] ?? -1)
					})
					extra = arena.altNext[extra] ?? -1
				}
				node.extraAlts = extras
			}
		} else {
			const decodeAlt = (tag: number, bOrC: number, l: number, rOrT: number): NontermAlt | null => {
				if (tag === ARENA_ALT_PACKED) {
					return {
						tag: "Packed",
						branch: bOrC,
						left: getForestStub(l),
						right: getForestStub(rOrT)
					}
				}
				if (tag === ARENA_ALT_LEO) {
					const tailNode = getForestStub(rOrT)
					if (tailNode !== null && tailNode.tag === "Nonterm") {
						return {
							tag: "LeoPacked",
							chain: getLeoChain(bOrC),
							tail: tailNode
						}
					}
				}
				return null
			}

			node.firstAlt = decodeAlt(
				arena.sppfAltTag0[idx] ?? ARENA_ALT_NONE,
				arena.sppfBranchOrChain0[idx] ?? 0,
				arena.sppfLeft0[idx] ?? -1,
				arena.sppfRightOrTail0[idx] ?? -1
			)
			let extra = arena.sppfExtraHead[idx] ?? -1
			if (extra >= 0) {
				const extras: NontermAlt[] = []
				while (extra >= 0) {
					const alt = decodeAlt(
						arena.altTag[extra] ?? ARENA_ALT_NONE,
						arena.altBranchOrChain[extra] ?? 0,
						arena.altLeft[extra] ?? -1,
						arena.altRightOrTail[extra] ?? -1
					)
					if (alt !== null) extras.push(alt)
					extra = arena.altNext[extra] ?? -1
				}
				if (extras.length > 0) {
					node.extraAlts = extras
				}
			}
		}
	}

	if (rootForest === null || rootForest.tag !== "Nonterm") {
		throw new Error("Internal error: arena root is not a NontermNode")
	}
	return rootForest
}

/**
 * Evaluates a Tier 2 `BatchArenaView` directly over flat `Int32Array` arenas with ZERO JS SPPF
 * allocations when unambiguous (§9.3 item 4), and falls back seamlessly to single-source-of-truth
 * `evaluateForest` on ambiguous parses for bit-for-bit G9 equivalence with Tier 3.
 */
export function evaluateArena<K extends string, T>(
	ir: CompiledIR,
	arena: BatchArenaView,
	rootIdx: number,
	tokens: readonly Token<string>[],
	endOffset: number
): ParseResult<K, T> {
	if (!isArenaUnambiguous(arena, rootIdx)) {
		const forestRoot = materializeArenaForest(arena, rootIdx, tokens)
		return evaluateForest<K, T>(ir, forestRoot, arrayTokenAccessor(tokens), endOffset)
	}

	// Fast unambiguous zero-SPPF-allocation direct Arena evaluation (strictly iterative, left-to-right post-order)
	const sppfKind = arena.sppfKind
	const sppfGssOrPos = arena.sppfGssOrPos
	const sppfEnd = arena.sppfEnd
	const sppfAltTag0 = arena.sppfAltTag0
	const sppfBranchOrChain0 = arena.sppfBranchOrChain0
	const sppfLeft0 = arena.sppfLeft0
	const sppfRightOrTail0 = arena.sppfRightOrTail0
	const gssStart = arena.gssStart
	const leoBranch = arena.leoBranch
	const leoLeft = arena.leoLeft
	const leoGss = arena.leoGss
	const leoNext = arena.leoNext
	const narrowedLeaves = arena.narrowedLeaves
	const tokenCount = tokens.length

	function spanOfIdx(startPos: number, endPos: number): Span {
		if (startPos < endPos) {
			const first = tokens[startPos]
			const last = tokens[endPos - 1]
			if (first !== undefined && last !== undefined) {
				return { start: first.span.start, end: last.span.end }
			}
		}
		const next = tokens[startPos]
		const offset = next !== undefined ? next.span.start : endOffset
		return { start: offset, end: offset }
	}

	// Parallel typed task stack:
	// tag 0 = EvalNode(nodeIdx)
	// tag 1 = ApplyBranch(branchId, arity, startPos, endPos)
	// tag 2 = ApplyLeoFrame(branchId, leftItemCount, startPos, endPos)
	let taskCap = 128
	let taskTop = 0
	let tTag = new Uint8Array(taskCap)
	let tA = new Int32Array(taskCap)
	let tB = new Int32Array(taskCap)
	let tC = new Int32Array(taskCap)
	let tD = new Int32Array(taskCap)

	function pushTask(tag: number, a: number, b: number, c: number, d: number): void {
		if (taskTop === taskCap) {
			const nextCap = taskCap << 1
			const nt = new Uint8Array(nextCap)
			nt.set(tTag)
			tTag = nt
			const na = new Int32Array(nextCap)
			na.set(tA)
			tA = na
			const nb = new Int32Array(nextCap)
			nb.set(tB)
			tB = nb
			const nc = new Int32Array(nextCap)
			nc.set(tC)
			tC = nc
			const nd = new Int32Array(nextCap)
			nd.set(tD)
			tD = nd
			taskCap = nextCap
		}
		tTag[taskTop] = tag
		tA[taskTop] = a
		tB[taskTop] = b
		tC[taskTop] = c
		tD[taskTop] = d
		taskTop += 1
	}

	const valStack: unknown[] = []
	const scratchItems: number[] = []
	const scratchFrames: number[] = []

	function pushInterOrNodeLeftRightToLeft(leftIdx: number): number {
		if (leftIdx < 0) return 0
		scratchItems.length = 0
		let cur = leftIdx
		while (cur >= 0 && sppfKind[cur] === ARENA_SPPF_INTER) {
			const r = sppfRightOrTail0[cur] ?? -1
			if (r >= 0) scratchItems.push(r)
			cur = sppfLeft0[cur] ?? -1
		}
		if (cur >= 0) scratchItems.push(cur)
		// scratchItems is right-to-left; push onto LIFO task stack in that order so leftmost executes first!
		const cnt = scratchItems.length
		for (let i = 0; i < cnt; i += 1) {
			pushTask(0, scratchItems[i] ?? -1, 0, 0, 0)
		}
		return cnt
	}

	pushTask(0, rootIdx, 0, 0, 0)

	while (taskTop > 0) {
		taskTop -= 1
		const tag = tTag[taskTop] ?? 0
		const a = tA[taskTop] ?? 0
		const b = tB[taskTop] ?? 0
		const c = tC[taskTop] ?? 0
		const d = tD[taskTop] ?? 0

		if (tag === 0) {
			// EvalNode(nodeIdx = a)
			const kind = sppfKind[a]
			if (kind === ARENA_SPPF_LEAF) {
				const pos = sppfGssOrPos[a] ?? 0
				const tok = narrowedLeaves.get(a) ?? (pos < tokenCount ? tokens[pos] : undefined)
				valStack.push(tok)
				continue
			}
			const gssIdx = sppfGssOrPos[a] ?? 0
			const startPos = gssStart[gssIdx] ?? 0
			const endPos = sppfEnd[a] ?? 0
			const altTag = sppfAltTag0[a]

			if (altTag === ARENA_ALT_PACKED) {
				const branchId = sppfBranchOrChain0[a] ?? 0
				const branch = ir.branches[branchId]
				const arity = branch?.items.length ?? 0
				pushTask(1, branchId, arity, startPos, endPos)
				if (arity === 0) continue
				const rightIdx = sppfRightOrTail0[a] ?? -1
				if (arity === 1) {
					if (rightIdx >= 0) pushTask(0, rightIdx, 0, 0, 0)
					continue
				}
				if (rightIdx >= 0) pushTask(0, rightIdx, 0, 0, 0)
				pushInterOrNodeLeftRightToLeft(sppfLeft0[a] ?? -1)
			} else if (altTag === ARENA_ALT_LEO) {
				// Unroll Leo chain (innermost -> outermost)
				scratchFrames.length = 0
				let f = sppfBranchOrChain0[a] ?? -1
				while (f >= 0) {
					scratchFrames.push(f)
					f = leoNext[f] ?? -1
				}
				// Phase 1 left-to-right (outermost -> innermost):
				// Push ApplyLeoFrames outermost-first (so innermost executes first!),
				// then tail, then frame.lefts innermost-first (so outermost left executes first!)
				const len = scratchFrames.length
				// First compute left item counts and push ApplyLeoFrame from outermost (len-1) down to innermost (0):
				// Wait: in `evalBuild`, `frame[k]` needs its own `leftItems` followed by `childVal`!
				// If we push `frame[k].left` right BEFORE `frame[k+1]` (i.e. LIFO order:
				//   for k = 0 .. len-1: push ApplyLeo(outermost first -> k = len-1 down to 0)
				//   Wait: if outermost `left` runs first, its values sit at the bottom of valStack,
				//   then next `left` sits above it, ..., then `tail` runs and pushes `tailVal` at top!
				//   Then innermost `ApplyLeo` pops `leftCount_inner + 1` values (which are IMMEDIATELY below `tailVal`!)
				//   and pushes `innerVal`!
				//   Then next outer `ApplyLeo` pops `leftCount_next + 1` values (which are IMMEDIATELY below `innerVal`!)
				//   and pushes `nextVal`!
				//   ALL THE WAY OUT TO OUTERMOST!!
				// Let's verify that!!
				// Suppose frames outside-in are F0 (left=[L0]), F1 (left=[L1]), tail=T.
				// Execution order desired: eval L0 -> eval L1 -> eval T -> build F1(L1, T) -> build F0(L0, F1).
				// valStack trace:
				//   eval L0 -> [vL0]
				//   eval L1 -> [vL0, vL1]
				//   eval T  -> [vL0, vL1, vT]
				//   build F1 (arity=2): pops [vL1, vT], pushes vF1 -> [vL0, vF1]
				//   build F0 (arity=2): pops [vL0, vF1], pushes vF0 -> [vF0]!
				// LIFO push order onto `tasks` (reverse of execution order!):
				//   1. push ApplyBranch(F0)
				//   2. push ApplyBranch(F1)
				//   3. push EvalNode(T)
				//   4. push EvalNode(L1)
				//   5. push EvalNode(L0)
				// IT'S LITERALLY JUST `ApplyBranch` WITH ZERO EXTRA FRAME TYPES!!
				for (let i = len - 1; i >= 0; i -= 1) {
					const fIdx = scratchFrames[i] ?? -1
					const bId = leoBranch[fIdx] ?? 0
					const arity = ir.branches[bId]?.items.length ?? 0
					const fStart = gssStart[leoGss[fIdx] ?? 0] ?? 0
					pushTask(1, bId, arity, fStart, endPos)
				}
				const tailIdx = sppfRightOrTail0[a] ?? -1
				if (tailIdx >= 0) {
					pushTask(0, tailIdx, 0, 0, 0)
				}
				for (let i = 0; i < len; i += 1) {
					const fIdx = scratchFrames[i] ?? -1
					const lIdx = leoLeft[fIdx] ?? -1
					if (lIdx >= 0) {
						pushInterOrNodeLeftRightToLeft(lIdx)
					}
				}
			}
		} else {
			// ApplyBranch(branchId = a, arity = b, startPos = c, endPos = d)
			const startIdx = valStack.length - b
			const values = valStack.splice(startIdx, b)
			applyTokItemMapsInPlace(ir, a, values)
			const span = spanOfIdx(c, d)
			const branch = ir.branches[a]
			valStack.push(evalBuild(branch?.build ?? { tag: "Single" }, values, span))
		}
	}

	const rootGss = sppfGssOrPos[rootIdx] ?? 0
	const rootSpan = spanOfIdx(gssStart[rootGss] ?? 0, sppfEnd[rootIdx] ?? 0)
	return {
		_tag: "Parsed",
		value: recoverValue<T>(valStack[0]),
		span: rootSpan
	}
}
