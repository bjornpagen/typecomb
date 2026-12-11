import { assertNever } from "../errors.ts"
import type { GrammarDef } from "../grammar.ts"
import type { ErasedMapFn } from "../internal/erased.ts"
import { TESTING_CONFIG } from "../internal/testing.ts"
import {
	type BranchId,
	type Build,
	buildUsesSpan,
	type RawBranch,
	type RawIR,
	type RawItem,
	type RawRule,
	type RuleId,
	type SpliceEntry
} from "./ir.ts"

const MAX_INLINE_ITEMS = 32
const MAX_INLINE_SITES = 4
const MAX_FACTOR_PASSES = 16

function composeMapFns(first: ErasedMapFn, second: ErasedMapFn): ErasedMapFn {
	return (value, span) => second(first(value, span), span)
}

function fuseMapsInBuild(build: Build): Build {
	switch (build.tag) {
		case "Map": {
			const inner = fuseMapsInBuild(build.inner)
			if (inner.tag === "Map") {
				return {
					tag: "Map",
					inner: inner.inner,
					fn: composeMapFns(inner.fn, build.fn)
				}
			}
			return { tag: "Map", inner, fn: build.fn }
		}
		case "Splice":
			return {
				tag: "Splice",
				template: build.template,
				inner: fuseMapsInBuild(build.inner)
			}
		case "Inline":
			return {
				tag: "Inline",
				outer: fuseMapsInBuild(build.outer),
				slotIndex: build.slotIndex,
				inner: fuseMapsInBuild(build.inner),
				innerArity: build.innerArity
			}
		case "FactorTail":
			return {
				tag: "FactorTail",
				build: fuseMapsInBuild(build.build)
			}
		case "Single":
		case "Tuple":
		case "Const":
		case "ListOne":
		case "ListSnoc":
		case "ListSnocSep":
		case "ListFinalize":
		case "ApplyFactor":
		case "SelectLast":
			return build
		default:
			return assertNever(build)
	}
}

function computeRecursiveRules(
	rules: readonly RawRule[],
	branches: readonly RawBranch[]
): Uint8Array {
	const n = rules.length
	const adj: number[][] = Array.from({ length: n }, () => [])
	for (const r of rules) {
		const seen = new Set<number>()
		for (const bid of r.branches) {
			const b = branches[bid]
			if (b === undefined) continue
			for (const item of b.items) {
				if (item.tag === "Ref" && !seen.has(item.rule)) {
					seen.add(item.rule)
					adj[r.id]?.push(item.rule)
				}
			}
		}
	}

	// Iterative Tarjan SCC to find every rule on any call cycle (direct or mutual).
	const index = new Int32Array(n).fill(-1)
	const lowlink = new Int32Array(n)
	const onStack = new Uint8Array(n)
	const recursive = new Uint8Array(n)
	const tarjanStack: number[] = []
	let nextIndex = 0

	for (let start = 0; start < n; start++) {
		if (index[start] !== -1) continue
		const callNode: number[] = [start]
		const callEdge: number[] = [0]
		index[start] = nextIndex
		lowlink[start] = nextIndex
		nextIndex++
		tarjanStack.push(start)
		onStack[start] = 1

		while (callNode.length > 0) {
			const top = callNode.length - 1
			const v = callNode[top]
			const ei = callEdge[top]
			if (v === undefined || ei === undefined) break
			const neighbors = adj[v]
			if (neighbors !== undefined && ei < neighbors.length) {
				callEdge[top] = ei + 1
				const w = neighbors[ei]
				if (w === undefined) continue
				if (index[w] === -1) {
					index[w] = nextIndex
					lowlink[w] = nextIndex
					nextIndex++
					tarjanStack.push(w)
					onStack[w] = 1
					callNode.push(w)
					callEdge.push(0)
				} else if (onStack[w] === 1) {
					const lv = lowlink[v] ?? 0
					const iw = index[w] ?? 0
					if (iw < lv) lowlink[v] = iw
				}
			} else {
				callNode.pop()
				callEdge.pop()
				if (callNode.length > 0) {
					const parent = callNode[callNode.length - 1]
					if (parent !== undefined) {
						const lp = lowlink[parent] ?? 0
						const lv = lowlink[v] ?? 0
						if (lv < lp) lowlink[parent] = lv
					}
				}
				if (lowlink[v] === index[v]) {
					const scc: number[] = []
					while (tarjanStack.length > 0) {
						const w = tarjanStack.pop()
						if (w === undefined) break
						onStack[w] = 0
						scc.push(w)
						if (w === v) break
					}
					if (scc.length > 1) {
						for (const node of scc) recursive[node] = 1
					} else if (scc.length === 1) {
						const sole = scc[0]
						if (sole !== undefined && (adj[sole]?.includes(sole) ?? false)) {
							recursive[sole] = 1
						}
					}
				}
			}
		}
	}

	return recursive
}

function isSimpleHiddenRule(r: RawRule): boolean {
	return !r.isUser && r.label === null && !r.hidden && r.jsonSchema === null
}

function buildOperatorRuleSet(ir: RawIR, def: GrammarDef): Set<RuleId> {
	const opRules = new Set<RuleId>()
	for (const r of ir.rules) {
		for (const bid of r.branches) {
			const b = ir.branches[bid]
			if (b !== undefined && b.prec !== null) {
				opRules.add(r.id)
				break
			}
		}
	}
	for (const name of def.precedence.keys()) {
		const id = ir.userRuleIds.get(name)
		if (id !== undefined) opRules.add(id)
	}
	for (const clique of def.cliques) {
		for (const name of clique) {
			const id = ir.userRuleIds.get(name)
			if (id !== undefined) opRules.add(id)
		}
	}
	return opRules
}

function buildSchrodingerKinds(ir: RawIR): Uint8Array {
	const numKinds = ir.tokens.parseTokens.length
	const flags = new Uint8Array(numKinds)
	for (const meta of ir.tokens.parseTokens) {
		if (meta.overlap) flags[meta.parseKindId] = 1
	}
	if (ir.tokens.overlapKinds !== null) {
		for (const kinds of ir.tokens.overlapKinds) {
			if (kinds === null) continue
			for (const k of kinds) {
				if (k >= 0 && k < numKinds) flags[k] = 1
			}
		}
	}
	return flags
}

function compactReachableIR(
	ir: RawIR,
	rules: readonly RawRule[],
	branches: readonly RawBranch[]
): RawIR {
	const reachable = new Uint8Array(rules.length)
	const queue: RuleId[] = []
	for (const r of rules) {
		if (r.isUser) {
			reachable[r.id] = 1
			queue.push(r.id)
		}
	}
	let qHead = 0
	while (qHead < queue.length) {
		const rid = queue[qHead++]
		if (rid === undefined) continue
		const r = rules[rid]
		if (r === undefined) continue
		for (const bid of r.branches) {
			const b = branches[bid]
			if (b === undefined) continue
			for (const item of b.items) {
				if (item.tag === "Ref" && reachable[item.rule] === 0) {
					reachable[item.rule] = 1
					queue.push(item.rule)
				}
			}
		}
	}

	const oldToNewRule = new Int32Array(rules.length).fill(-1)
	const newRulesList: RawRule[] = []
	// Keep user rules first in exact original order
	for (const r of rules) {
		if (r.isUser) {
			oldToNewRule[r.id] = newRulesList.length
			newRulesList.push(r)
		}
	}
	for (const r of rules) {
		if (!r.isUser && reachable[r.id] === 1) {
			oldToNewRule[r.id] = newRulesList.length
			newRulesList.push(r)
		}
	}

	const newUserRuleIds = new Map<string, RuleId>()
	for (const [name, oldId] of ir.userRuleIds) {
		const mapped = oldToNewRule[oldId]
		if (mapped !== undefined && mapped >= 0) {
			newUserRuleIds.set(name, mapped)
		}
	}

	const finalBranches: RawBranch[] = []
	const finalRules: RawRule[] = []
	for (let newRid = 0; newRid < newRulesList.length; newRid++) {
		const oldRule = newRulesList[newRid]
		if (oldRule === undefined) continue
		const newOwner = oldToNewRule[oldRule.owner] ?? newRid
		const newBranchIds: BranchId[] = []
		for (let i = 0; i < oldRule.branches.length; i++) {
			const oldBid = oldRule.branches[i]
			if (oldBid === undefined) continue
			const oldBranch = branches[oldBid]
			if (oldBranch === undefined) continue
			const newItems: RawItem[] = oldBranch.items.map((item) => {
				if (item.tag === "Tok") return item
				const target = oldToNewRule[item.rule]
				return {
					tag: "Ref",
					rule: target !== undefined && target >= 0 ? target : item.rule,
					refOpts: item.refOpts
				}
			})
			const newBid = finalBranches.length
			finalBranches.push({
				id: newBid,
				rule: newRid,
				index: i,
				sourceBranchIndex: oldBranch.sourceBranchIndex,
				items: newItems,
				build: oldBranch.build,
				prec: oldBranch.prec,
				branchTag: oldBranch.branchTag,
				followForbid: oldBranch.followForbid
			})
			newBranchIds.push(newBid)
		}
		finalRules.push({
			id: newRid,
			name: oldRule.name,
			owner: newOwner,
			isUser: oldRule.isUser,
			label: oldRule.label,
			hidden: oldRule.hidden,
			resolver: oldRule.resolver,
			branches: newBranchIds,
			sourceNode: oldRule.sourceNode,
			jsonSchema: oldRule.jsonSchema
		})
	}

	return {
		tokens: ir.tokens,
		rules: finalRules,
		branches: finalBranches,
		userRuleIds: newUserRuleIds,
		userRuleNames: ir.userRuleNames,
		sourceRules: ir.sourceRules,
		jsonRootSchemas: ir.jsonRootSchemas
	}
}

export function optimizeIR(ir: RawIR, def: GrammarDef): RawIR {
	if (!TESTING_CONFIG.enableOptimize) return ir

	const operatorRules = buildOperatorRuleSet(ir, def)
	const schrodingerKinds = buildSchrodingerKinds(ir)

	// Working mutable copies
	const rules: RawRule[] = [...ir.rules]
	let branches: RawBranch[] = ir.branches.map((b) => ({
		...b,
		build: fuseMapsInBuild(b.build)
	}))

	// ---- Pass 1: Fold single-branch [Tok(k)] (with optional Map(Single, fn)) into Item.mapFn ----
	const singleTokRule = new Map<
		RuleId,
		{ readonly kind: number; readonly mapFn: ErasedMapFn | null }
	>()
	for (const r of rules) {
		if (!isSimpleHiddenRule(r) || r.branches.length !== 1) continue
		const bid = r.branches[0]
		if (bid === undefined) continue
		const b = branches[bid]
		if (b === undefined) continue
		if (b.followForbid !== 0n || b.prec !== null || b.branchTag !== null) continue
		if (b.items.length !== 1) continue
		const sole = b.items[0]
		if (sole === undefined || sole.tag !== "Tok") continue
		if (b.build.tag === "Single") {
			singleTokRule.set(r.id, { kind: sole.kind, mapFn: sole.mapFn })
		} else if (b.build.tag === "Map" && b.build.inner.tag === "Single") {
			const fn = sole.mapFn !== null ? composeMapFns(sole.mapFn, b.build.fn) : b.build.fn
			singleTokRule.set(r.id, { kind: sole.kind, mapFn: fn })
		}
	}

	if (singleTokRule.size > 0) {
		branches = branches.map((b) => {
			let changed = false
			const newItems = b.items.map((item) => {
				if (item.tag === "Ref" && item.refOpts === null) {
					const folded = singleTokRule.get(item.rule)
					if (folded !== undefined) {
						changed = true
						return { tag: "Tok" as const, kind: folded.kind, mapFn: folded.mapFn }
					}
				}
				return item
			})
			return changed ? { ...b, items: newItems } : b
		})
	}

	// ---- Pass 2: Exclusively-nulling `succeed` folding into Build.Splice ----
	const constNullRule = new Map<RuleId, unknown>()
	for (const r of rules) {
		if (!isSimpleHiddenRule(r) || r.branches.length !== 1) continue
		const bid = r.branches[0]
		if (bid === undefined) continue
		const b = branches[bid]
		if (b === undefined) continue
		if (b.items.length !== 0) continue
		if (b.followForbid !== 0n || b.prec !== null || b.branchTag !== null) continue
		if (b.build.tag !== "Const") continue
		constNullRule.set(r.id, b.build.value)
	}

	if (constNullRule.size > 0) {
		branches = branches.map((b) => {
			let hasFoldable = false
			for (const item of b.items) {
				if (item.tag === "Ref" && item.refOpts === null && constNullRule.has(item.rule)) {
					hasFoldable = true
					break
				}
			}
			if (!hasFoldable) return b
			const newItems: RawItem[] = []
			const template: SpliceEntry[] = []
			for (const item of b.items) {
				if (item.tag === "Ref" && item.refOpts === null && constNullRule.has(item.rule)) {
					template.push({ constValue: constNullRule.get(item.rule) })
				} else {
					template.push(newItems.length)
					newItems.push(item)
				}
			}
			return {
				...b,
				items: newItems,
				build: fuseMapsInBuild({ tag: "Splice", template, inner: b.build })
			}
		})
	}

	// ---- Pass 3: Single-branch non-recursive hidden-rule inlining (Build.Inline) ----
	const recursive = computeRecursiveRules(rules, branches)
	const refCounts = new Int32Array(rules.length)
	for (const b of branches) {
		for (const item of b.items) {
			if (item.tag === "Ref") {
				const prev = refCounts[item.rule] ?? 0
				refCounts[item.rule] = prev + 1
			}
		}
	}

	const inlineCandidates = new Map<RuleId, RawBranch>()
	for (const r of rules) {
		if (!isSimpleHiddenRule(r) || r.branches.length !== 1) continue
		if (recursive[r.id] === 1) continue
		if ((refCounts[r.id] ?? 0) > MAX_INLINE_SITES) continue
		const bid = r.branches[0]
		if (bid === undefined) continue
		const b = branches[bid]
		if (b === undefined) continue
		if (b.followForbid !== 0n || b.prec !== null || b.branchTag !== null) continue
		if (b.items.length > MAX_INLINE_ITEMS) continue
		inlineCandidates.set(r.id, b)
	}

	if (inlineCandidates.size > 0) {
		branches = branches.map((b) => {
			if (
				b.build.tag === "ListOne" ||
				b.build.tag === "ListSnoc" ||
				b.build.tag === "ListSnocSep"
			) {
				return b
			}
			let curItems: RawItem[] = [...b.items]
			let curBuild: Build = b.build
			let changed = false
			const inOperatorRule = operatorRules.has(b.rule)

			// Iterate right-to-left so nested Build.Inline slot indices remain exact.
			for (let i = curItems.length - 1; i >= 0; i--) {
				const item = curItems[i]
				if (item === undefined || item.tag !== "Ref" || item.refOpts !== null) continue
				if (item.rule === b.rule) continue
				const targetBranch = inlineCandidates.get(item.rule)
				if (targetBranch === undefined) continue
				if (curItems.length - 1 + targetBranch.items.length > MAX_INLINE_ITEMS) continue

				// Span preservation: only inline a build that reads `span` if it spans the entire outer branch.
				const wholeBranch = curItems.length === 1
				if (!wholeBranch && buildUsesSpan(targetBranch.build)) continue

				// Operator-rule safety: never change corner shape of a branch in an operator rule.
				if (inOperatorRule && (i === 0 || i === curItems.length - 1)) {
					const firstInlined = targetBranch.items[0]
					const lastInlined = targetBranch.items[targetBranch.items.length - 1]
					const touchesOp =
						(firstInlined !== undefined &&
							firstInlined.tag === "Ref" &&
							operatorRules.has(firstInlined.rule)) ||
						(lastInlined !== undefined &&
							lastInlined.tag === "Ref" &&
							operatorRules.has(lastInlined.rule))
					if (touchesOp) continue
				}

				const nextItems: RawItem[] = [
					...curItems.slice(0, i),
					...targetBranch.items,
					...curItems.slice(i + 1)
				]
				curItems = nextItems
				if (wholeBranch && curBuild.tag === "Single") {
					curBuild = targetBranch.build
				} else {
					curBuild = fuseMapsInBuild({
						tag: "Inline",
						outer: curBuild,
						slotIndex: i,
						inner: targetBranch.build,
						innerArity: targetBranch.items.length
					})
				}
				changed = true
			}
			return changed ? { ...b, items: curItems, build: curBuild } : b
		})
	}

	// ---- Pass 4: Transparent prefix left-factoring ----
	let lfCounter = 0
	for (let pass = 0; pass < MAX_FACTOR_PASSES; pass++) {
		let anyFactored = false
		const currentRuleCount = rules.length

		for (let rid = 0; rid < currentRuleCount; rid++) {
			const r = rules[rid]
			if (r === undefined) continue
			if (operatorRules.has(rid)) continue
			if (r.branches.length < 2) continue

			// Verify no branch carries precedence, branchTag, or followForbid
			let eligible = true
			let allStartWithTok = true
			const ruleBranches: RawBranch[] = []
			for (const bid of r.branches) {
				const b = branches[bid]
				if (b === undefined) {
					eligible = false
					break
				}
				if (b.prec !== null || b.branchTag !== null || b.followForbid !== 0n) {
					eligible = false
					break
				}
				const first = b.items[0]
				if (first === undefined || first.tag !== "Tok") {
					allStartWithTok = false
				}
				ruleBranches.push(b)
			}
			if (!eligible) continue

			const newRuleBranchIds: BranchId[] = []
			let ruleChanged = false

			if (allStartWithTok) {
				// All branches start with a Tok, so non-overlapping Tok groups never compete in canonical order.
				const handled = new Uint8Array(ruleBranches.length)
				for (let i = 0; i < ruleBranches.length; i++) {
					if (handled[i] === 1) continue
					const bi = ruleBranches[i]
					if (bi === undefined) continue
					const tok0 = bi.items[0]
					if (tok0 === undefined || tok0.tag !== "Tok") {
						newRuleBranchIds.push(bi.id)
						continue
					}
					if (schrodingerKinds[tok0.kind] === 1) {
						newRuleBranchIds.push(bi.id)
						continue
					}
					const group: RawBranch[] = [bi]
					for (let j = i + 1; j < ruleBranches.length; j++) {
						if (handled[j] === 1) continue
						const bj = ruleBranches[j]
						if (bj === undefined) continue
						const tokJ = bj.items[0]
						if (
							tokJ !== undefined &&
							tokJ.tag === "Tok" &&
							tokJ.kind === tok0.kind &&
							tokJ.mapFn === tok0.mapFn
						) {
							handled[j] = 1
							group.push(bj)
						}
					}
					if (group.length < 2) {
						newRuleBranchIds.push(bi.id)
						continue
					}

					ruleChanged = true
					anyFactored = true
					const tailRuleId = rules.length
					const tailBranchIds: BranchId[] = []
					for (let g = 0; g < group.length; g++) {
						const gb = group[g]
						if (gb === undefined) continue
						const tBid = branches.length
						branches.push({
							id: tBid,
							rule: tailRuleId,
							index: g,
							sourceBranchIndex: gb.sourceBranchIndex,
							items: gb.items.slice(1),
							build: { tag: "FactorTail", build: gb.build },
							prec: null,
							branchTag: null,
							followForbid: 0n
						})
						tailBranchIds.push(tBid)
					}
					const ownerRule = rules[r.owner]
					const ownerName = ownerRule?.name ?? r.name
					rules.push({
						id: tailRuleId,
						name: `${ownerName}#lf${lfCounter++}`,
						owner: r.owner,
						isUser: false,
						label: null,
						hidden: false,
						resolver: null,
						branches: tailBranchIds,
						sourceNode: r.sourceNode,
						jsonSchema: null
					})

					const factoredBid = branches.length
					branches.push({
						id: factoredBid,
						rule: rid,
						index: newRuleBranchIds.length,
						sourceBranchIndex: bi.sourceBranchIndex,
						items: [tok0, { tag: "Ref", rule: tailRuleId, refOpts: null }],
						build: { tag: "ApplyFactor" },
						prec: null,
						branchTag: null,
						followForbid: 0n
					})
					newRuleBranchIds.push(factoredBid)
				}
			} else {
				// Mixed Tok/Ref/epsilon branches: factor only maximal contiguous runs of identical leading Tok.
				let i = 0
				while (i < ruleBranches.length) {
					const bi = ruleBranches[i]
					if (bi === undefined) {
						i++
						continue
					}
					const tok0 = bi.items[0]
					if (tok0 === undefined || tok0.tag !== "Tok" || schrodingerKinds[tok0.kind] === 1) {
						newRuleBranchIds.push(bi.id)
						i++
						continue
					}
					let end = i + 1
					while (end < ruleBranches.length) {
						const bj = ruleBranches[end]
						const tokJ = bj?.items[0]
						if (
							tokJ !== undefined &&
							tokJ.tag === "Tok" &&
							tokJ.kind === tok0.kind &&
							tokJ.mapFn === tok0.mapFn
						) {
							end++
						} else {
							break
						}
					}
					if (end - i < 2) {
						newRuleBranchIds.push(bi.id)
						i++
						continue
					}

					ruleChanged = true
					anyFactored = true
					const tailRuleId = rules.length
					const tailBranchIds: BranchId[] = []
					for (let j = i; j < end; j++) {
						const gb = ruleBranches[j]
						if (gb === undefined) continue
						const tBid = branches.length
						branches.push({
							id: tBid,
							rule: tailRuleId,
							index: j - i,
							sourceBranchIndex: gb.sourceBranchIndex,
							items: gb.items.slice(1),
							build: { tag: "FactorTail", build: gb.build },
							prec: null,
							branchTag: null,
							followForbid: 0n
						})
						tailBranchIds.push(tBid)
					}
					const ownerRule = rules[r.owner]
					const ownerName = ownerRule?.name ?? r.name
					rules.push({
						id: tailRuleId,
						name: `${ownerName}#lf${lfCounter++}`,
						owner: r.owner,
						isUser: false,
						label: null,
						hidden: false,
						resolver: null,
						branches: tailBranchIds,
						sourceNode: r.sourceNode,
						jsonSchema: null
					})

					const factoredBid = branches.length
					branches.push({
						id: factoredBid,
						rule: rid,
						index: newRuleBranchIds.length,
						sourceBranchIndex: bi.sourceBranchIndex,
						items: [tok0, { tag: "Ref", rule: tailRuleId, refOpts: null }],
						build: { tag: "ApplyFactor" },
						prec: null,
						branchTag: null,
						followForbid: 0n
					})
					newRuleBranchIds.push(factoredBid)
					i = end
				}
			}

			if (ruleChanged) {
				rules[rid] = { ...r, branches: newRuleBranchIds }
			}
		}

		if (!anyFactored) break
	}

	return compactReachableIR(ir, rules, branches)
}
