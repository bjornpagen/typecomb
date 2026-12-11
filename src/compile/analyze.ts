import type { GrammarProblem, GrammarWarning } from "../errors.ts"
import type { TokenSetInternal } from "../lex/types.ts"
import type { SpecializedIR } from "./follow-state.ts"
import { bitsetHas, type CompileOptions, type RuleId, type RuleStateId } from "./ir.ts"

const MAX_SLOTS = 1 << 20
const MAX_STATES = 65_535

export interface AnalysisResult {
	readonly problems: readonly GrammarProblem[]
	readonly reachable: Uint8Array
	readonly nullable: Uint8Array
	readonly productive: Uint8Array
	readonly leoAllowed: Uint8Array
	readonly maxCandidates: number
	readonly enableFastPath: boolean
}

function childRuleStateOf(
	spec: SpecializedIR,
	callerLocalState: number,
	childRule: RuleId,
	site: number
): RuleStateId {
	const childLocal = site < 0 ? 0 : (spec.transitions[site]?.[callerLocalState] ?? 0)
	return (spec.ruleStateOffset[childRule] ?? 0) + childLocal
}

export function analyzeGrammar(spec: SpecializedIR, options?: CompileOptions): AnalysisResult {
	const problems: GrammarProblem[] = []

	// 1. Validate compile options and size limits
	const maxCandidates = options?.maxCandidates ?? 64
	if (!Number.isInteger(maxCandidates) || maxCandidates < 2) {
		problems.push({ _tag: "InvalidMaxCandidates", value: maxCandidates })
	}
	const enableFastPath = options?.enableFastPath ?? true

	if (spec.slotCount >= MAX_SLOTS || spec.totalRuleStates > MAX_STATES) {
		problems.push({
			_tag: "GrammarTooLarge",
			slots: spec.slotCount,
			states: spec.totalRuleStates
		})
	}

	const totalRS = spec.totalRuleStates

	// 2. Reachable rule-states from every (userRule, 0)
	const reachable = new Uint8Array(totalRS)
	const reachQueue: RuleStateId[] = []
	for (const uid of spec.userRuleIds.values()) {
		const rsId = spec.ruleStateOffset[uid] ?? 0
		if (rsId < totalRS && reachable[rsId] === 0) {
			reachable[rsId] = 1
			reachQueue.push(rsId)
		}
	}
	let rqHead = 0
	while (rqHead < reachQueue.length) {
		const rsId = reachQueue[rqHead++]
		if (rsId === undefined) continue
		const localState = spec.rsLocalState[rsId] ?? 0
		const adm = spec.admitted[rsId] ?? []
		for (const bid of adm) {
			const b = spec.branches[bid]
			if (b === undefined) continue
			for (const item of b.items) {
				if (item.tag !== "Ref") continue
				const childRs = childRuleStateOf(spec, localState, item.rule, item.site)
				if (childRs < totalRS && reachable[childRs] === 0) {
					reachable[childRs] = 1
					reachQueue.push(childRs)
				}
			}
		}
	}

	// 3. Nullable least fixpoint via reverse-dependency worklist
	const nullable = new Uint8Array(totalRS)
	const nullQueue: RuleStateId[] = []
	const nullDeps: { readonly parentRs: RuleStateId; readonly counterIdx: number }[][] = Array.from(
		{ length: totalRS },
		() => []
	)
	const nullCounters: number[] = []

	for (let rsId = 0; rsId < totalRS; rsId++) {
		const localState = spec.rsLocalState[rsId] ?? 0
		const adm = spec.admitted[rsId] ?? []
		for (const bid of adm) {
			const b = spec.branches[bid]
			if (b === undefined) continue
			let hasTok = false
			const refs: RuleStateId[] = []
			for (const item of b.items) {
				if (item.tag === "Tok") {
					hasTok = true
					break
				}
				refs.push(childRuleStateOf(spec, localState, item.rule, item.site))
			}
			if (hasTok) continue
			if (refs.length === 0) {
				if (nullable[rsId] === 0) {
					nullable[rsId] = 1
					nullQueue.push(rsId)
				}
			} else {
				const uniqueRefs = new Set<RuleStateId>(refs)
				const cIdx = nullCounters.length
				nullCounters.push(uniqueRefs.size)
				for (const refRs of uniqueRefs) {
					nullDeps[refRs]?.push({ parentRs: rsId, counterIdx: cIdx })
				}
			}
		}
	}

	let nqHead = 0
	while (nqHead < nullQueue.length) {
		const rsId = nullQueue[nqHead++]
		if (rsId === undefined) continue
		for (const dep of nullDeps[rsId] ?? []) {
			const rem = (nullCounters[dep.counterIdx] ?? 0) - 1
			nullCounters[dep.counterIdx] = rem
			if (rem === 0 && nullable[dep.parentRs] === 0) {
				nullable[dep.parentRs] = 1
				nullQueue.push(dep.parentRs)
			}
		}
	}

	// 4. Cycle detection (unit graph over reachable ruleStates, iterative Tarjan SCC)
	const unitAdj: RuleStateId[][] = Array.from({ length: totalRS }, () => [])
	for (let rsId = 0; rsId < totalRS; rsId++) {
		if (reachable[rsId] === 0) continue
		const localState = spec.rsLocalState[rsId] ?? 0
		const adm = spec.admitted[rsId] ?? []
		const seenTarget = new Set<RuleStateId>()
		for (const bid of adm) {
			const b = spec.branches[bid]
			if (b === undefined) continue
			let nonNullCount = 0
			let soleNonNullIdx = -1
			for (let i = 0; i < b.items.length; i++) {
				const item = b.items[i]
				if (item === undefined) continue
				if (item.tag === "Tok") {
					nonNullCount++
					soleNonNullIdx = i
				} else {
					const childRs = childRuleStateOf(spec, localState, item.rule, item.site)
					if (nullable[childRs] === 0) {
						nonNullCount++
						soleNonNullIdx = i
					}
				}
				if (nonNullCount >= 2) break
			}

			if (nonNullCount === 0) {
				for (const item of b.items) {
					if (item.tag !== "Ref") continue
					const childRs = childRuleStateOf(spec, localState, item.rule, item.site)
					if (!seenTarget.has(childRs)) {
						seenTarget.add(childRs)
						unitAdj[rsId]?.push(childRs)
					}
				}
			} else if (nonNullCount === 1) {
				const item = b.items[soleNonNullIdx]
				if (item !== undefined && item.tag === "Ref") {
					const childRs = childRuleStateOf(spec, localState, item.rule, item.site)
					if (!seenTarget.has(childRs)) {
						seenTarget.add(childRs)
						unitAdj[rsId]?.push(childRs)
					}
				}
			}
		}
	}

	// Iterative Tarjan SCC on unitAdj
	const tIndex = new Int32Array(totalRS).fill(-1)
	const tLow = new Int32Array(totalRS)
	const onStack = new Uint8Array(totalRS)
	const tStack: RuleStateId[] = []
	let nextIdx = 0
	const reportedCycles = new Set<string>()

	for (let start = 0; start < totalRS; start++) {
		if (reachable[start] === 0 || tIndex[start] !== -1) continue
		const callNode: number[] = [start]
		const callEdge: number[] = [0]
		tIndex[start] = nextIdx
		tLow[start] = nextIdx
		nextIdx++
		tStack.push(start)
		onStack[start] = 1

		while (callNode.length > 0) {
			const top = callNode.length - 1
			const v = callNode[top]
			const ei = callEdge[top]
			if (v === undefined || ei === undefined) break
			const neighbors = unitAdj[v]
			if (neighbors !== undefined && ei < neighbors.length) {
				callEdge[top] = ei + 1
				const w = neighbors[ei]
				if (w === undefined) continue
				if (tIndex[w] === -1) {
					tIndex[w] = nextIdx
					tLow[w] = nextIdx
					nextIdx++
					tStack.push(w)
					onStack[w] = 1
					callNode.push(w)
					callEdge.push(0)
				} else if (onStack[w] === 1) {
					const lv = tLow[v] ?? 0
					const iw = tIndex[w] ?? 0
					if (iw < lv) tLow[v] = iw
				}
			} else {
				callNode.pop()
				callEdge.pop()
				if (callNode.length > 0) {
					const parent = callNode[callNode.length - 1]
					if (parent !== undefined) {
						const lp = tLow[parent] ?? 0
						const lv = tLow[v] ?? 0
						if (lv < lp) tLow[parent] = lv
					}
				}
				if (tLow[v] === tIndex[v]) {
					const scc: RuleStateId[] = []
					while (tStack.length > 0) {
						const w = tStack.pop()
						if (w === undefined) break
						onStack[w] = 0
						scc.push(w)
						if (w === v) break
					}
					const hasInternalEdge =
						scc.length > 1 ||
						(scc.length === 1 &&
							scc[0] !== undefined &&
							(unitAdj[scc[0]]?.includes(scc[0]) ?? false))
					if (hasInternalEdge) {
						scc.reverse()
						const names: string[] = []
						for (const rsId of scc) {
							const r = spec.rules[spec.rsRule[rsId] ?? 0]
							if (r !== undefined) names.push(r.name)
						}
						if (names[0] !== undefined) names.push(names[0])
						const key = names.join(" -> ")
						if (!reportedCycles.has(key)) {
							reportedCycles.add(key)
							problems.push({ _tag: "CyclicDerivation", cycle: names })
						}
					}
				}
			}
		}
	}

	// 5. Productivity least fixpoint via reverse-dependency worklist
	const productive = new Uint8Array(totalRS)
	const prodQueue: RuleStateId[] = []
	const prodDeps: { readonly parentRs: RuleStateId; readonly counterIdx: number }[][] = Array.from(
		{ length: totalRS },
		() => []
	)
	const prodCounters: number[] = []

	for (let rsId = 0; rsId < totalRS; rsId++) {
		const localState = spec.rsLocalState[rsId] ?? 0
		const adm = spec.admitted[rsId] ?? []
		for (const bid of adm) {
			const b = spec.branches[bid]
			if (b === undefined) continue
			const refs = new Set<RuleStateId>()
			for (const item of b.items) {
				if (item.tag === "Ref") {
					refs.add(childRuleStateOf(spec, localState, item.rule, item.site))
				}
			}
			if (refs.size === 0) {
				if (productive[rsId] === 0) {
					productive[rsId] = 1
					prodQueue.push(rsId)
				}
			} else {
				const cIdx = prodCounters.length
				prodCounters.push(refs.size)
				for (const refRs of refs) {
					prodDeps[refRs]?.push({ parentRs: rsId, counterIdx: cIdx })
				}
			}
		}
	}

	let pqHead = 0
	while (pqHead < prodQueue.length) {
		const rsId = prodQueue[pqHead++]
		if (rsId === undefined) continue
		for (const dep of prodDeps[rsId] ?? []) {
			const rem = (prodCounters[dep.counterIdx] ?? 0) - 1
			prodCounters[dep.counterIdx] = rem
			if (rem === 0 && productive[dep.parentRs] === 0) {
				productive[dep.parentRs] = 1
				prodQueue.push(dep.parentRs)
			}
		}
	}

	const reportedUnprod = new Set<string>()
	for (let rsId = 0; rsId < totalRS; rsId++) {
		if (reachable[rsId] === 0 || productive[rsId] === 1) continue
		const r = spec.rules[spec.rsRule[rsId] ?? 0]
		if (r === undefined) continue
		const lbl = spec.rsLabel[rsId] ?? ""
		const context = lbl.length > 0 ? lbl : "initial"
		const dedupKey = `${r.name}\0${context}`
		if (!reportedUnprod.has(dedupKey)) {
			reportedUnprod.add(dedupKey)
			problems.push({ _tag: "UnproductiveRule", rule: r.name, context })
		}
	}

	// 6. leoAllowed per rule: owner user rule must have resolver === null
	const leoAllowed = new Uint8Array(spec.rules.length)
	for (let r = 0; r < spec.rules.length; r++) {
		const rule = spec.rules[r]
		if (rule === undefined) continue
		const owner = spec.rules[rule.owner]
		leoAllowed[r] = owner !== undefined && owner.resolver === null ? 1 : 0
	}

	return {
		problems,
		reachable,
		nullable,
		productive,
		leoAllowed,
		maxCandidates,
		enableFastPath
	}
}

export function computeDefaultWarnings(
	spec: SpecializedIR,
	tokens: TokenSetInternal,
	reachable: Uint8Array,
	nullable: Uint8Array,
	firstRule: Uint32Array,
	lastRule: Uint32Array,
	bitsetWords: number
): readonly GrammarWarning[] {
	const warnings: GrammarWarning[] = []
	const totalRS = spec.totalRuleStates

	// 1. EmptyAmbiguity: any reachable ruleState with >= 2 nullable admitted branches
	const emptyAmbigRules = new Set<string>()
	for (let rsId = 0; rsId < totalRS; rsId++) {
		if (reachable[rsId] === 0 || nullable[rsId] === 0) continue
		const localState = spec.rsLocalState[rsId] ?? 0
		const adm = spec.admitted[rsId] ?? []
		let nullBranchCount = 0
		for (const bid of adm) {
			const b = spec.branches[bid]
			if (b === undefined) continue
			let branchNull = true
			for (const item of b.items) {
				if (item.tag === "Tok") {
					branchNull = false
					break
				}
				const childRs = childRuleStateOf(spec, localState, item.rule, item.site)
				if (nullable[childRs] === 0) {
					branchNull = false
					break
				}
			}
			if (branchNull) {
				nullBranchCount++
				if (nullBranchCount >= 2) break
			}
		}
		if (nullBranchCount >= 2) {
			const r = spec.rules[spec.rsRule[rsId] ?? 0]
			const ownerName = r !== undefined ? (spec.rules[r.owner]?.name ?? r.name) : ""
			if (ownerName.length > 0 && !emptyAmbigRules.has(ownerName)) {
				emptyAmbigRules.add(ownerName)
				warnings.push({ _tag: "EmptyAmbiguity", rule: ownerName })
			}
		}
	}

	// 2. UnreferencedRule: user rules never referenced by any rule
	const userCount = spec.userRuleNames.length
	if (userCount > 1) {
		const inDeg = new Int32Array(userCount)
		const extInDeg = new Int32Array(userCount)
		const userAdj: number[][] = Array.from({ length: userCount }, () => [])

		for (const b of spec.branches) {
			const fromRule = spec.rules[b.rule]
			if (fromRule === undefined) continue
			const fromOwner = fromRule.owner
			for (const item of b.items) {
				if (item.tag !== "Ref") continue
				const targetRule = spec.rules[item.rule]
				if (targetRule === undefined || !targetRule.isUser) continue
				const targetOwner = targetRule.owner
				if (targetOwner >= 0 && targetOwner < userCount) {
					inDeg[targetOwner] = (inDeg[targetOwner] ?? 0) + 1
					if (fromOwner !== targetOwner) {
						extInDeg[targetOwner] = (extInDeg[targetOwner] ?? 0) + 1
						if (fromOwner >= 0 && fromOwner < userCount) {
							userAdj[fromOwner]?.push(targetOwner)
						}
					}
				}
			}
		}

		// Check if there is a single connected root (unique user rule with extInDeg === 0 reaching all others)
		const extRoots: number[] = []
		for (let u = 0; u < userCount; u++) {
			if (extInDeg[u] === 0) extRoots.push(u)
		}
		let singleConnectedRoot = false
		if (extRoots.length === 1 && extRoots[0] !== undefined) {
			const root = extRoots[0]
			const visited = new Uint8Array(userCount)
			const q: number[] = [root]
			visited[root] = 1
			let seenCount = 1
			let qh = 0
			while (qh < q.length) {
				const cur = q[qh++]
				if (cur === undefined) continue
				for (const nxt of userAdj[cur] ?? []) {
					if (visited[nxt] === 0) {
						visited[nxt] = 1
						seenCount++
						q.push(nxt)
					}
				}
			}
			singleConnectedRoot = seenCount === userCount
		}

		if (!singleConnectedRoot) {
			let allInDegZero = true
			for (let u = 0; u < userCount; u++) {
				if ((inDeg[u] ?? 0) > 0) {
					allInDegZero = false
					break
				}
			}
			const firstHasOut = (userAdj[0]?.length ?? 0) > 0
			for (let u = 0; u < userCount; u++) {
				if (inDeg[u] !== 0) continue
				if (u === 0 && (firstHasOut || allInDegZero)) continue
				const name = spec.userRuleNames[u]
				if (name !== undefined) {
					warnings.push({ _tag: "UnreferencedRule", rule: name })
				}
			}
		}
	}

	// 3. ShadowedToken (from TokenSet DFA minimization)
	for (const s of tokens.shadowed) {
		warnings.push({
			_tag: "ShadowedToken",
			kind: s.kind,
			shadowedBy: s.shadowedBy
		})
	}

	// 4. TokenGluingHazard: reachable adjacent token pairs (A, B) that can glue under maximal munch
	const numKinds = tokens.parseTokens.length
	if (numKinds > 0) {
		const adjMatrix = new Uint8Array(numKinds * numKinds)
		const leftKinds: number[] = []
		const rightKinds: number[] = []

		for (let rsId = 0; rsId < totalRS; rsId++) {
			if (reachable[rsId] === 0) continue
			const localState = spec.rsLocalState[rsId] ?? 0
			const adm = spec.admitted[rsId] ?? []
			for (const bid of adm) {
				const b = spec.branches[bid]
				if (b === undefined || b.items.length < 2) continue
				for (let i = 0; i < b.items.length - 1; i++) {
					const itemI = b.items[i]
					if (itemI === undefined) continue
					leftKinds.length = 0
					if (itemI.tag === "Tok") {
						leftKinds.push(itemI.kind)
					} else {
						const lRs = childRuleStateOf(spec, localState, itemI.rule, itemI.site)
						const lOff = lRs * bitsetWords
						for (let k = 0; k < numKinds; k++) {
							if (bitsetHas(lastRule, lOff, k)) leftKinds.push(k)
						}
					}
					if (leftKinds.length === 0) continue

					for (let j = i + 1; j < b.items.length; j++) {
						const itemJ = b.items[j]
						if (itemJ === undefined) break
						rightKinds.length = 0
						let jNullable = false
						if (itemJ.tag === "Tok") {
							rightKinds.push(itemJ.kind)
						} else {
							const rRs = childRuleStateOf(spec, localState, itemJ.rule, itemJ.site)
							const rOff = rRs * bitsetWords
							for (let k = 0; k < numKinds; k++) {
								if (bitsetHas(firstRule, rOff, k)) rightKinds.push(k)
							}
							jNullable = nullable[rRs] === 1
						}
						for (const lk of leftKinds) {
							const rowOff = lk * numKinds
							for (const rk of rightKinds) {
								adjMatrix[rowOff + rk] = 1
							}
						}
						if (!jNullable) break
					}
				}
			}
		}

		for (let a = 0; a < numKinds; a++) {
			const metaA = tokens.parseTokens[a]
			if (metaA === undefined) continue
			const rowOff = a * numKinds
			for (let b = 0; b < numKinds; b++) {
				if (adjMatrix[rowOff + b] === 0) continue
				const metaB = tokens.parseTokens[b]
				if (metaB === undefined) continue
				const gw = tokens.checkGluing(metaA.declIndex, metaB.declIndex)
				if (gw !== null) {
					warnings.push({
						_tag: "TokenGluingHazard",
						left: metaA.name,
						right: metaB.name,
						witness: gw.witness
					})
				}
			}
		}
	}

	return warnings
}
