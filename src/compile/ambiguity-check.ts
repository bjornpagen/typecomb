import { runBatchGllArena } from "../engine/batch-gll.ts"
import type { Forest, NontermNode } from "../engine/structures.ts"
import type { GrammarWarning, Token } from "../errors.ts"
import {
	createVirtualIdCounter,
	getCanonicalNontermAlts,
	getSortedInterAlts,
	unrollLeoChainOutsideIn
} from "../eval/ambiguity.ts"
import { countCandidates, countTotalDerivations, countTransparentSubtree } from "../eval/count.ts"
import { materializeArenaForest } from "../eval/evaluate.ts"
import { recoverKind } from "../internal/erased.ts"
import { EMPTY_BYTES } from "../lex/utf8.ts"
import { certifyEntryDeterministic } from "./certify.ts"
import {
	bitsetAdd,
	bitsetHas,
	bitsetIntersects,
	bitsetUnionInto,
	type BranchId,
	type CompiledIR,
	type KindId,
	type RuleId,
	type RuleStateId
} from "./ir.ts"
import type { AnalyzeOptions } from "./types.ts"

const MAX_AMBIDEXTER_STATES = 2048
const DEFAULT_MAX_SEARCH_STEPS = 2000
const DEFAULT_MAX_WITNESS_LENGTH = 16
const DEFAULT_SEED = 0x517cc1b7

function childRuleStateOf(
	ir: CompiledIR,
	callerLocalState: number,
	childRule: RuleId,
	site: number
): RuleStateId {
	const childLocal = site < 0 ? 0 : (ir.transitions[site]?.[callerLocalState] ?? 0)
	return (ir.ruleStateOffset[childRule] ?? 0) + childLocal
}

// ---- Deterministic xorshift32 PRNG (G7: never Math.random) ----

class XorShift32 {
	private state: number

	constructor(seed: number) {
		const s = seed >>> 0
		this.state = s === 0 ? DEFAULT_SEED : s
	}

	nextU32(): number {
		let x = this.state
		x = (x ^ (x << 13)) >>> 0
		x = (x ^ (x >>> 17)) >>> 0
		x = (x ^ (x << 5)) >>> 0
		this.state = x
		return x
	}

	nextInt(bound: number): number {
		if (bound <= 1) return 0
		return this.nextU32() % bound
	}
}

// ---- Stage 1: AmbiDexter LR(0)/SLR(1) NU-filter ----

interface Lr0Item {
	readonly rs: number
	readonly branch: number
	readonly dot: number
}

function itemKey(rs: number, branch: number, dot: number): string {
	return `${rs}:${branch}:${dot}`
}

function collectReachable(ir: CompiledIR, entryRs: RuleStateId): Uint8Array {
	const reachable = new Uint8Array(ir.totalRuleStates)
	const queue: RuleStateId[] = [entryRs]
	reachable[entryRs] = 1
	let head = 0
	while (head < queue.length) {
		const rsId = queue[head++]
		if (rsId === undefined) continue
		const localState = ir.rsLocalState[rsId] ?? 0
		for (const bid of ir.admitted[rsId] ?? []) {
			const b = ir.branches[bid]
			if (b === undefined) continue
			for (const item of b.items) {
				if (item.tag !== "Ref") continue
				const childRs = childRuleStateOf(ir, localState, item.rule, item.site)
				if (reachable[childRs] === 0) {
					reachable[childRs] = 1
					queue.push(childRs)
				}
			}
		}
	}
	return reachable
}

function computeEntryFollow(
	ir: CompiledIR,
	entryRs: RuleStateId,
	reachable: Uint8Array
): Uint32Array {
	const W = ir.fast.bitsetWords
	const totalRS = ir.totalRuleStates
	const follow = new Uint32Array(totalRS * W)
	bitsetAdd(follow, entryRs * W, ir.eofKind)

	const trailer = new Uint32Array(W)
	let changed = true
	while (changed) {
		changed = false
		for (let rsId = 0; rsId < totalRS; rsId += 1) {
			if (reachable[rsId] === 0) continue
			const localState = ir.rsLocalState[rsId] ?? 0
			const parentOff = rsId * W
			for (const bid of ir.admitted[rsId] ?? []) {
				const b = ir.branches[bid]
				if (b === undefined || b.items.length === 0) continue
				trailer.fill(0)
				let trailerNull = true
				for (let i = b.items.length - 1; i >= 0; i -= 1) {
					const item = b.items[i]
					if (item === undefined) continue
					if (item.tag === "Tok") {
						trailer.fill(0)
						bitsetAdd(trailer, 0, item.kind)
						trailerNull = false
					} else {
						const childRs = childRuleStateOf(ir, localState, item.rule, item.site)
						const childOff = childRs * W
						if (bitsetUnionInto(follow, childOff, trailer, 0, W)) changed = true
						if (trailerNull && bitsetUnionInto(follow, childOff, follow, parentOff, W)) {
							changed = true
						}
						if (ir.nullable[childRs] === 1) {
							bitsetUnionInto(trailer, 0, ir.fast.firstRule, childOff, W)
						} else {
							trailer.fill(0)
							bitsetUnionInto(trailer, 0, ir.fast.firstRule, childOff, W)
							trailerNull = false
						}
					}
				}
			}
		}
	}
	return follow
}

interface NuFilterResult {
	readonly provablyUnambiguous: boolean
	readonly residualBranches: ReadonlySet<BranchId>
}

function runAmbiDexterNuFilter(
	ir: CompiledIR,
	entryRs: RuleStateId,
	reachable: Uint8Array
): NuFilterResult {
	const W = ir.fast.bitsetWords
	const entryFollow = computeEntryFollow(ir, entryRs, reachable)

	function closeLr0(kernel: readonly Lr0Item[]): readonly Lr0Item[] {
		const seen = new Set<string>()
		const items: Lr0Item[] = []
		const expandedRs = new Set<RuleStateId>()
		for (const it of kernel) {
			const k = itemKey(it.rs, it.branch, it.dot)
			if (!seen.has(k)) {
				seen.add(k)
				items.push(it)
			}
		}
		let head = 0
		while (head < items.length) {
			const it = items[head++]
			if (it === undefined) continue
			let nextRs = -1
			if (it.rs === -1) {
				if (it.dot === 0) nextRs = entryRs
			} else {
				const b = ir.branches[it.branch]
				if (b !== undefined && it.dot < b.items.length) {
					const sym = b.items[it.dot]
					if (sym !== undefined && sym.tag === "Ref") {
						nextRs = childRuleStateOf(ir, ir.rsLocalState[it.rs] ?? 0, sym.rule, sym.site)
					}
				}
			}
			if (nextRs >= 0 && !expandedRs.has(nextRs)) {
				expandedRs.add(nextRs)
				for (const bid of ir.admitted[nextRs] ?? []) {
					const k = itemKey(nextRs, bid, 0)
					if (!seen.has(k)) {
						seen.add(k)
						items.push({ rs: nextRs, branch: bid, dot: 0 })
					}
				}
			}
		}
		items.sort((a, b) => a.rs - b.rs || a.branch - b.branch || a.dot - b.dot)
		return items
	}

	function stateKey(items: readonly Lr0Item[]): string {
		let s = ""
		for (let i = 0; i < items.length; i += 1) {
			const it = items[i]
			if (it !== undefined) s += `${it.rs},${it.branch},${it.dot};`
		}
		return s
	}

	const startState = closeLr0([{ rs: -1, branch: -1, dot: 0 }])
	const states: (readonly Lr0Item[])[] = [startState]
	const stateMap = new Map<string, number>([[stateKey(startState), 0]])
	const conflictStates: number[] = []
	const conflictBranches = new Set<BranchId>()
	let exceeded = false

	let sIdx = 0
	while (sIdx < states.length) {
		if (states.length > MAX_AMBIDEXTER_STATES) {
			exceeded = true
			break
		}
		const stateId = sIdx++
		const state = states[stateId]
		if (state === undefined) continue

		const shiftKinds = new Set<number>()
		const tokGroups = new Map<number, Lr0Item[]>()
		const refGroups = new Map<number, Lr0Item[]>()
		const reductions: Lr0Item[] = []

		for (const it of state) {
			if (it.rs === -1) {
				if (it.dot === 0) {
					let g = refGroups.get(entryRs)
					if (g === undefined) {
						g = []
						refGroups.set(entryRs, g)
					}
					g.push({ rs: -1, branch: -1, dot: 1 })
				} else {
					reductions.push(it)
				}
				continue
			}
			const b = ir.branches[it.branch]
			if (b === undefined) continue
			if (it.dot === b.items.length) {
				reductions.push(it)
			} else {
				const sym = b.items[it.dot]
				if (sym === undefined) continue
				if (sym.tag === "Tok") {
					shiftKinds.add(sym.kind)
					let g = tokGroups.get(sym.kind)
					if (g === undefined) {
						g = []
						tokGroups.set(sym.kind, g)
					}
					g.push({ rs: it.rs, branch: it.branch, dot: it.dot + 1 })
				} else {
					const childRs = childRuleStateOf(ir, ir.rsLocalState[it.rs] ?? 0, sym.rule, sym.site)
					let g = refGroups.get(childRs)
					if (g === undefined) {
						g = []
						refGroups.set(childRs, g)
					}
					g.push({ rs: it.rs, branch: it.branch, dot: it.dot + 1 })
				}
			}
		}

		let hasConflict = false
		const seenReduceLa = new Uint32Array(W)
		const curLa = new Uint32Array(W)
		for (const red of reductions) {
			curLa.fill(0)
			if (red.rs === -1) {
				bitsetAdd(curLa, 0, ir.eofKind)
			} else {
				bitsetUnionInto(curLa, 0, entryFollow, red.rs * W, W)
			}
			for (const sk of shiftKinds) {
				if (bitsetHas(curLa, 0, sk)) {
					hasConflict = true
					break
				}
			}
			if (bitsetIntersects(seenReduceLa, 0, curLa, 0, W)) {
				hasConflict = true
			}
			bitsetUnionInto(seenReduceLa, 0, curLa, 0, W)
		}

		if (hasConflict) {
			conflictStates.push(stateId)
			for (const it of state) {
				if (it.branch >= 0) conflictBranches.add(it.branch)
			}
		}

		for (const kernel of tokGroups.values()) {
			const next = closeLr0(kernel)
			const key = stateKey(next)
			if (!stateMap.has(key)) {
				stateMap.set(key, states.length)
				states.push(next)
			}
		}
		for (const kernel of refGroups.values()) {
			const next = closeLr0(kernel)
			const key = stateKey(next)
			if (!stateMap.has(key)) {
				stateMap.set(key, states.length)
				states.push(next)
			}
		}
	}

	if (!exceeded && conflictStates.length === 0) {
		return { provablyUnambiguous: true, residualBranches: new Set() }
	}

	if (exceeded) {
		const allReachable = new Set<BranchId>()
		for (let rsId = 0; rsId < ir.totalRuleStates; rsId += 1) {
			if (reachable[rsId] === 0) continue
			for (const bid of ir.admitted[rsId] ?? []) {
				allReachable.add(bid)
			}
		}
		return { provablyUnambiguous: false, residualBranches: allReachable }
	}

	// Backward-close residual branches through callers of conflicting rules so witness search reaches conflicts
	const residual = new Set<BranchId>(conflictBranches)
	const activeRules = new Set<RuleId>()
	for (const bid of residual) {
		const b = ir.branches[bid]
		if (b !== undefined) activeRules.add(b.rule)
	}

	let grew = true
	while (grew) {
		grew = false
		for (let rsId = 0; rsId < ir.totalRuleStates; rsId += 1) {
			if (reachable[rsId] === 0) continue
			for (const bid of ir.admitted[rsId] ?? []) {
				if (residual.has(bid)) continue
				const b = ir.branches[bid]
				if (b === undefined) continue
				for (const item of b.items) {
					if (item.tag === "Ref" && activeRules.has(item.rule)) {
						residual.add(bid)
						activeRules.add(b.rule)
						grew = true
						break
					}
				}
			}
		}
	}

	return {
		provablyUnambiguous: residual.size === 0,
		residualBranches: residual
	}
}

// ---- Shortest terminal string per RuleStateId (from Knuth minRuleBranch) ----

function computeMinStrings(
	ir: CompiledIR,
	reachable: Uint8Array,
	maxLen: number
): readonly (readonly KindId[] | null)[] {
	const totalRS = ir.totalRuleStates
	const result: (readonly KindId[] | null)[] = Array.from({ length: totalRS }, () => null)

	// Compute shortest token-count derivations iteratively (by token length, independent of repair weights)
	const bestLen = new Int32Array(totalRS).fill(0x3fffffff)
	const bestBranch = new Int32Array(totalRS).fill(-1)

	let changed = true
	while (changed) {
		changed = false
		for (let rsId = 0; rsId < totalRS; rsId += 1) {
			if (reachable[rsId] === 0) continue
			const localState = ir.rsLocalState[rsId] ?? 0
			for (const bid of ir.admitted[rsId] ?? []) {
				const b = ir.branches[bid]
				if (b === undefined) continue
				let len = 0
				let ok = true
				for (const item of b.items) {
					if (item.tag === "Tok") {
						len += 1
					} else {
						const cRs = childRuleStateOf(ir, localState, item.rule, item.site)
						const cl = bestLen[cRs] ?? 0x3fffffff
						if (cl >= 0x3fffffff) {
							ok = false
							break
						}
						len += cl
					}
					if (len > maxLen + 8) {
						ok = false
						break
					}
				}
				if (ok && len < (bestLen[rsId] ?? 0x3fffffff)) {
					bestLen[rsId] = len
					bestBranch[rsId] = bid
					changed = true
				}
			}
		}
	}

	for (let rsId = 0; rsId < totalRS; rsId += 1) {
		if (reachable[rsId] === 0) continue
		if ((bestLen[rsId] ?? 0x3fffffff) > maxLen) continue
		const out: KindId[] = []
		const stack: (
			| { readonly tag: "Tok"; readonly kind: KindId }
			| { readonly tag: "Rs"; readonly rs: RuleStateId }
		)[] = [{ tag: "Rs", rs: rsId }]
		let steps = 0
		let valid = true
		while (stack.length > 0) {
			steps += 1
			if (steps > maxLen * 16 + 32 || out.length > maxLen) {
				valid = false
				break
			}
			const sym = stack.pop()
			if (sym === undefined) break
			if (sym.tag === "Tok") {
				out.push(sym.kind)
				continue
			}
			const bid = bestBranch[sym.rs] ?? -1
			const b = bid >= 0 ? ir.branches[bid] : undefined
			if (b === undefined) {
				valid = false
				break
			}
			const localState = ir.rsLocalState[sym.rs] ?? 0
			for (let i = b.items.length - 1; i >= 0; i -= 1) {
				const item = b.items[i]
				if (item === undefined) continue
				if (item.tag === "Tok") {
					stack.push({ tag: "Tok", kind: item.kind })
				} else {
					stack.push({ tag: "Rs", rs: childRuleStateOf(ir, localState, item.rule, item.site) })
				}
			}
		}
		if (valid) {
			result[rsId] = out
		}
	}

	return result
}

// ---- Callback-free ambiguity locator over SPPF (zero user callback invocation!) ----

function findUnresolvedAmbiguousRule(ir: CompiledIR, root: NontermNode): string | null {
	const virtualCounter = createVirtualIdCounter()
	const checkedUsers = new Set<number>()

	type Frame =
		| { readonly tag: "User"; readonly node: NontermNode }
		| { readonly tag: "CheckUser"; readonly node: NontermNode }
		| {
				readonly tag: "Scan"
				readonly stack: Forest[]
				readonly visited: Set<number>
				readonly boundaryId: number
		  }

	const stack: Frame[] = [{ tag: "User", node: root }]

	while (stack.length > 0) {
		const top = stack[stack.length - 1]
		if (top === undefined) break

		if (top.tag === "User") {
			stack.pop()
			const n = top.node
			if (checkedUsers.has(n.id)) continue
			const { node: norm, alts } = getCanonicalNontermAlts(n, ir, virtualCounter)

			if (alts.length === 1 && alts[0]?.tag === "LeoPacked") {
				const leoAlt = alts[0]
				const frames = unrollLeoChainOutsideIn(leoAlt.chain)
				// Check children first (outside-in), then transparent ambiguity inside-out!
				// Push inner user frames and transparent checks cleanly:
				const segStarts: number[] = [0]
				for (let k = 1; k < frames.length; k += 1) {
					const fk = frames[k]
					if (fk !== undefined && (ir.rules[fk.gss.rule]?.isUser ?? false)) {
						segStarts.push(k)
					}
				}
				// First check if any child user rule inside frame.left or tail is ambiguous
				const childStack: Forest[] = []
				const tail = leoAlt.tail
				childStack.push(tail)
				for (let k = frames.length - 1; k >= 0; k -= 1) {
					const fl = frames[k]?.left ?? null
					if (fl !== null) childStack.push(fl)
				}
				// Check transparent ambiguity of this Leo chain after children
				const countMemo = new Map<number, number>()
				let foundInnerRule: string | null = null
				const tailIsUser = ir.rules[tail.gss.rule]?.isUser ?? false
				if (!tailIsUser && countTransparentSubtree(tail, ir, 1, virtualCounter, countMemo) > 1) {
					const lastSeg = segStarts[segStarts.length - 1] ?? 0
					const uRule = ir.rules[frames[lastSeg]?.gss.rule ?? 0]
					const owner = uRule !== undefined ? ir.rules[uRule.owner] : undefined
					if (owner !== undefined && owner.resolver === null) {
						foundInnerRule = owner.name
					}
				}
				if (foundInnerRule === null) {
					for (let s = segStarts.length - 1; s >= 0 && foundInnerRule === null; s -= 1) {
						const segStart = segStarts[s] ?? 0
						const segEnd =
							s + 1 < segStarts.length ? (segStarts[s + 1] ?? frames.length) : frames.length
						const uRule = ir.rules[frames[segStart]?.gss.rule ?? 0]
						const owner = uRule !== undefined ? ir.rules[uRule.owner] : undefined
						if (owner !== undefined && owner.resolver !== null) continue
						for (let k = segStart; k < segEnd; k += 1) {
							const fl = frames[k]?.left ?? null
							if (
								fl !== null &&
								countTransparentSubtree(fl, ir, 1, virtualCounter, countMemo) > 1
							) {
								foundInnerRule = owner?.name ?? uRule?.name ?? ""
								break
							}
						}
					}
				}
				checkedUsers.add(n.id)
				if (foundInnerRule !== null) {
					// Still check children first for innermost rule; if a child is ambiguous it will return earlier
					const childRes = findChildAmbiguityInList(ir, childStack, checkedUsers, virtualCounter)
					return childRes ?? foundInnerRule
				}
				const childRes = findChildAmbiguityInList(ir, childStack, checkedUsers, virtualCounter)
				if (childRes !== null) return childRes
				continue
			}

			stack.push({ tag: "CheckUser", node: norm })
			const scanNodes: Forest[] = []
			for (let i = alts.length - 1; i >= 0; i -= 1) {
				const a = alts[i]
				if (a !== undefined && a.tag === "Packed") {
					if (a.right !== null) scanNodes.push(a.right)
					if (a.left !== null) scanNodes.push(a.left)
				}
			}
			if (scanNodes.length > 0) {
				stack.push({ tag: "Scan", stack: scanNodes, visited: new Set(), boundaryId: norm.id })
			}
			continue
		}

		if (top.tag === "Scan") {
			if (top.stack.length === 0) {
				stack.pop()
				continue
			}
			const node = top.stack.pop()
			if (node === undefined || node.tag === "Leaf") continue
			if (top.visited.has(node.id)) continue
			top.visited.add(node.id)

			if (node.tag === "Nonterm") {
				if (node.id !== top.boundaryId && (ir.rules[node.gss.rule]?.isUser ?? false)) {
					if (!checkedUsers.has(node.id)) {
						stack.push({ tag: "User", node })
					}
					continue
				}
				const { alts } = getCanonicalNontermAlts(node, ir, virtualCounter)
				for (let i = alts.length - 1; i >= 0; i -= 1) {
					const a = alts[i]
					if (a === undefined) continue
					if (a.tag === "Packed") {
						if (a.right !== null) top.stack.push(a.right)
						if (a.left !== null) top.stack.push(a.left)
					} else {
						const frames = unrollLeoChainOutsideIn(a.chain)
						top.stack.push(a.tail)
						for (let k = frames.length - 1; k >= 0; k -= 1) {
							const fl = frames[k]?.left ?? null
							if (fl !== null) top.stack.push(fl)
						}
					}
				}
			} else {
				const alts = getSortedInterAlts(node, ir)
				for (let i = alts.length - 1; i >= 0; i -= 1) {
					const a = alts[i]
					if (a !== undefined) {
						if (a.right !== null) top.stack.push(a.right)
						if (a.left !== null) top.stack.push(a.left)
					}
				}
			}
			continue
		}

		// CheckUser
		stack.pop()
		const n = top.node
		checkedUsers.add(n.id)
		const rule = ir.rules[n.gss.rule]
		if (rule !== undefined && rule.resolver === null) {
			if (countCandidates(n, ir, 2, virtualCounter) >= 2) {
				return rule.name
			}
		}
	}

	return null
}

function findChildAmbiguityInList(
	ir: CompiledIR,
	nodes: readonly Forest[],
	checkedUsers: Set<number>,
	virtualCounter: ReturnType<typeof createVirtualIdCounter>
): string | null {
	const stack: Forest[] = [...nodes]
	const visited = new Set<number>()
	while (stack.length > 0) {
		const n = stack.pop()
		if (n === undefined || n.tag === "Leaf") continue
		if (visited.has(n.id)) continue
		visited.add(n.id)
		if (n.tag === "Nonterm") {
			if (ir.rules[n.gss.rule]?.isUser ?? false) {
				if (!checkedUsers.has(n.id)) {
					const sub = findUnresolvedAmbiguousRule(ir, n)
					if (sub !== null) return sub
				}
				continue
			}
			const { alts } = getCanonicalNontermAlts(n, ir, virtualCounter)
			for (let i = alts.length - 1; i >= 0; i -= 1) {
				const a = alts[i]
				if (a === undefined) continue
				if (a.tag === "Packed") {
					if (a.right !== null) stack.push(a.right)
					if (a.left !== null) stack.push(a.left)
				} else {
					const frames = unrollLeoChainOutsideIn(a.chain)
					stack.push(a.tail)
					for (let k = frames.length - 1; k >= 0; k -= 1) {
						const fl = frames[k]?.left ?? null
						if (fl !== null) stack.push(fl)
					}
				}
			}
		} else {
			const alts = getSortedInterAlts(n, ir)
			for (let i = alts.length - 1; i >= 0; i -= 1) {
				const a = alts[i]
				if (a !== undefined) {
					if (a.right !== null) stack.push(a.right)
					if (a.left !== null) stack.push(a.left)
				}
			}
		}
	}
	return null
}

// ---- Stage 2: SinBAD Witness Search (BFS + seeded xorshift32 randomized search) ----

type SentSym =
	| { readonly tag: "Tok"; readonly kind: KindId }
	| { readonly tag: "Ref"; readonly rs: RuleStateId }

interface VerifiedWitness {
	readonly rule: string
	readonly kinds: readonly KindId[]
	readonly witnessCount: number
}

/**
 * Hybrid static ambiguity analyzer (§5.5):
 * 1. AmbiDexter LR(0)/SLR(1) NU-filter eliminates provably unambiguous entries and productions.
 * 2. SinBAD bounded BFS + seeded xorshift32 randomized derivation witness search verifies every
 *    candidate through `runBatchGllArena`, emitting zero-false-positive `AmbiguityWitness` warnings.
 * An entry neither proven by (1) nor refuted by (2) gets `AmbiguityUnproven`: a bounded search that
 * finds nothing is not a proof, and must not read as one.
 */
export function checkAmbiguities<K extends string = string>(
	ir: CompiledIR,
	options?: AnalyzeOptions
): readonly GrammarWarning<K>[] {
	const maxSearchSteps = Math.max(1, options?.maxSearchSteps ?? DEFAULT_MAX_SEARCH_STEPS)
	const maxWitnessLength = Math.max(1, options?.maxWitnessLength ?? DEFAULT_MAX_WITNESS_LENGTH)
	const seed = options?.seed ?? DEFAULT_SEED
	const rng = new XorShift32(seed)

	const warnings: GrammarWarning<K>[] = []

	for (let ei = 0; ei < ir.userRuleNames.length; ei += 1) {
		const entry = ir.userRuleNames[ei]
		if (entry === undefined) continue
		if (certifyEntryDeterministic(ir, entry) !== null) continue

		const entryName: string = entry
		const entryRuleId = ir.userRuleIds.get(entryName)
		if (entryRuleId === undefined) continue
		const entryRs = ir.ruleStateOffset[entryRuleId] ?? 0
		const reachable = collectReachable(ir, entryRs)

		// Stage 1: AmbiDexter NU-filter
		const nu = runAmbiDexterNuFilter(ir, entryRs, reachable)
		if (nu.provablyUnambiguous) continue

		const minStrings = computeMinStrings(ir, reachable, maxWitnessLength)
		const testedKeys = new Set<string>()
		let bestWitness: VerifiedWitness | null = null

		function verifyKinds(kinds: readonly KindId[]): VerifiedWitness | null {
			if (kinds.length > maxWitnessLength) return null
			if (bestWitness !== null && kinds.length >= bestWitness.kinds.length) return null
			const key = kinds.join(",")
			if (testedKeys.has(key)) return null
			testedKeys.add(key)

			const toks: Token<string>[] = []
			for (let i = 0; i < kinds.length; i += 1) {
				const k = kinds[i]
				if (k === undefined) return null
				const meta = ir.tokens.parseTokens[k]
				if (meta === undefined) return null
				toks.push({
					kind: meta.name,
					span: { start: i, end: i + 1 },
					origin: "source",
					bytes: EMPTY_BYTES,
					text: meta.constantString ?? meta.name
				})
			}

			const run = runBatchGllArena(ir, entryName, toks)
			if (!run.ok) return null

			const forestRoot = materializeArenaForest(run.arena, run.acceptNode, toks)
			const totalCount = countTotalDerivations(forestRoot, ir, 1000)
			if (totalCount < 2) return null

			const ambigRule = findUnresolvedAmbiguousRule(ir, forestRoot)
			if (ambigRule === null) return null

			return { rule: ambigRule, kinds: [...kinds], witnessCount: totalCount }
		}

		function materializeShortest(syms: readonly SentSym[]): readonly KindId[] | null {
			const out: KindId[] = []
			for (let i = 0; i < syms.length; i += 1) {
				const s = syms[i]
				if (s === undefined) continue
				if (s.tag === "Tok") {
					out.push(s.kind)
				} else {
					const ms = minStrings[s.rs]
					if (ms === null || ms === undefined) return null
					for (let j = 0; j < ms.length; j += 1) {
						const k = ms[j]
						if (k !== undefined) out.push(k)
					}
				}
				if (out.length > maxWitnessLength) return null
			}
			return out
		}

		function minLengthOf(syms: readonly SentSym[]): number {
			let sum = 0
			for (let i = 0; i < syms.length; i += 1) {
				const s = syms[i]
				if (s === undefined) continue
				if (s.tag === "Tok") {
					sum += 1
				} else {
					const ms = minStrings[s.rs]
					if (ms === null || ms === undefined) return maxWitnessLength + 1
					sum += ms.length
				}
				if (sum > maxWitnessLength) return sum
			}
			return sum
		}

		function sentKey(syms: readonly SentSym[]): string {
			let s = ""
			for (let i = 0; i < syms.length; i += 1) {
				const sym = syms[i]
				if (sym === undefined) continue
				s += sym.tag === "Tok" ? `t${sym.kind},` : `r${sym.rs},`
			}
			return s
		}

		// Stage 2A: Shortest-first bucketed BFS over sentential forms
		const bfsBudget = Math.max(1, Math.floor(maxSearchSteps * 0.65))
		const buckets: (readonly SentSym[])[][] = Array.from({ length: maxWitnessLength + 1 }, () => [])
		const bucketHeads = new Int32Array(maxWitnessLength + 1)
		const seenForms = new Set<string>()

		const initForm: readonly SentSym[] = [{ tag: "Ref", rs: entryRs }]
		const initMinLen = minLengthOf(initForm)
		if (initMinLen <= maxWitnessLength) {
			buckets[initMinLen]?.push(initForm)
			seenForms.add(sentKey(initForm))
		}

		let stepsUsed = 0
		while (stepsUsed < bfsBudget) {
			let curLen = -1
			for (let l = 0; l <= maxWitnessLength; l += 1) {
				const b = buckets[l]
				if (b !== undefined && (bucketHeads[l] ?? 0) < b.length) {
					curLen = l
					break
				}
			}
			if (curLen < 0) break
			if (bestWitness !== null && curLen >= bestWitness.kinds.length) break

			const bList = buckets[curLen]
			const h = bucketHeads[curLen] ?? 0
			bucketHeads[curLen] = h + 1
			const form = bList?.[h]
			if (form === undefined) continue
			stepsUsed += 1

			// Test shortest concrete terminal realization of this sentential form
			const concrete = materializeShortest(form)
			if (concrete !== null) {
				const w = verifyKinds(concrete)
				if (w !== null && (bestWitness === null || w.kinds.length < bestWitness.kinds.length)) {
					bestWitness = w
				}
			}

			// Find leftmost Ref symbol to expand
			let refIdx = -1
			for (let i = 0; i < form.length; i += 1) {
				if (form[i]?.tag === "Ref") {
					refIdx = i
					break
				}
			}
			if (refIdx < 0) continue

			const refSym = form[refIdx]
			if (refSym === undefined || refSym.tag !== "Ref") continue
			const targetRs = refSym.rs
			const localState = ir.rsLocalState[targetRs] ?? 0
			const adm = ir.admitted[targetRs] ?? []

			// Prioritize residual conflict branches first
			const orderedBranches: BranchId[] = []
			for (const bid of adm) {
				if (nu.residualBranches.has(bid)) orderedBranches.push(bid)
			}
			for (const bid of adm) {
				if (!nu.residualBranches.has(bid)) orderedBranches.push(bid)
			}

			for (const bid of orderedBranches) {
				const b = ir.branches[bid]
				if (b === undefined) continue
				const expanded: SentSym[] = []
				for (let i = 0; i < refIdx; i += 1) {
					const s = form[i]
					if (s !== undefined) expanded.push(s)
				}
				for (const item of b.items) {
					if (item.tag === "Tok") {
						expanded.push({ tag: "Tok", kind: item.kind })
					} else {
						expanded.push({
							tag: "Ref",
							rs: childRuleStateOf(ir, localState, item.rule, item.site)
						})
					}
				}
				for (let i = refIdx + 1; i < form.length; i += 1) {
					const s = form[i]
					if (s !== undefined) expanded.push(s)
				}
				const ml = minLengthOf(expanded)
				if (ml <= maxWitnessLength && (bestWitness === null || ml < bestWitness.kinds.length)) {
					const fk = sentKey(expanded)
					if (!seenForms.has(fk)) {
						seenForms.add(fk)
						buckets[ml]?.push(expanded)
					}
				}
			}
		}

		// Stage 2B: Seeded xorshift32 randomized SinBAD witness search (if still searching)
		const randBudget = maxSearchSteps - stepsUsed
		for (let r = 0; r < randBudget && bestWitness === null; r += 1) {
			const syms: SentSym[] = [{ tag: "Ref", rs: entryRs }]
			let expandSteps = 0
			const targetLen = 1 + rng.nextInt(maxWitnessLength)

			while (expandSteps < maxWitnessLength * 6) {
				// Find all Ref indices
				const refIndices: number[] = []
				for (let i = 0; i < syms.length; i += 1) {
					if (syms[i]?.tag === "Ref") refIndices.push(i)
				}
				if (refIndices.length === 0) break
				expandSteps += 1

				const curMin = minLengthOf(syms)
				if (curMin > maxWitnessLength) break

				const pickSlot = refIndices[rng.nextInt(refIndices.length)] ?? 0
				const sym = syms[pickSlot]
				if (sym === undefined || sym.tag !== "Ref") break
				const rs = sym.rs
				const localState = ir.rsLocalState[rs] ?? 0
				const adm = ir.admitted[rs] ?? []
				if (adm.length === 0) break

				let chosenBid: BranchId
				if (curMin >= targetLen || expandSteps >= maxWitnessLength * 4) {
					chosenBid = ir.repair.minRuleBranch[rs] ?? adm[0] ?? 0
				} else {
					const resCands: BranchId[] = []
					for (const bid of adm) {
						if (nu.residualBranches.has(bid)) resCands.push(bid)
					}
					const pool = resCands.length > 0 && rng.nextInt(4) !== 0 ? resCands : adm
					chosenBid = pool[rng.nextInt(pool.length)] ?? adm[0] ?? 0
				}

				const b = ir.branches[chosenBid]
				if (b === undefined) break
				const repl: SentSym[] = []
				for (const item of b.items) {
					if (item.tag === "Tok") {
						repl.push({ tag: "Tok", kind: item.kind })
					} else {
						repl.push({
							tag: "Ref",
							rs: childRuleStateOf(ir, localState, item.rule, item.site)
						})
					}
				}
				syms.splice(pickSlot, 1, ...repl)
			}

			const concrete = materializeShortest(syms)
			if (concrete !== null) {
				const w = verifyKinds(concrete)
				if (w !== null) {
					bestWitness = w
				}
			}
		}

		if (bestWitness === null) {
			warnings.push({ _tag: "AmbiguityUnproven", entry, maxWitnessLength, maxSearchSteps })
		} else {
			const tokenNames: K[] = []
			for (let i = 0; i < bestWitness.kinds.length; i += 1) {
				const k = bestWitness.kinds[i]
				const meta = k !== undefined ? ir.tokens.parseTokens[k] : undefined
				if (meta !== undefined) {
					tokenNames.push(recoverKind<K>(meta.name))
				}
			}
			warnings.push({
				_tag: "AmbiguityWitness",
				entry,
				rule: bestWitness.rule,
				tokens: tokenNames,
				witnessCount: bestWitness.witnessCount
			})
		}
	}

	return warnings
}
