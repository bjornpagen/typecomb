import type { TokenSetInternal } from "../lex/types.ts"
import type { SpecializedIR } from "./follow-state.ts"
import {
	bitsetAdd,
	bitsetHas,
	bitsetIntersects,
	bitsetUnionInto,
	type BranchId,
	type BranchShape,
	type CompiledIR,
	type DeterministicCertificate,
	type ExecutionTier,
	type FastTables,
	type Ll1ListSpec,
	type PrattTable,
	type RuleId,
	type RuleStateId
} from "./ir.ts"

const MAX_LR_STATES = 4096

function childRuleStateOf(
	spec: SpecializedIR,
	callerLocalState: number,
	childRule: RuleId,
	site: number
): RuleStateId {
	const childLocal = site < 0 ? 0 : (spec.transitions[site]?.[callerLocalState] ?? 0)
	return (spec.ruleStateOffset[childRule] ?? 0) + childLocal
}

function childRuleStateOfIR(
	ir: CompiledIR,
	callerLocalState: number,
	childRule: RuleId,
	site: number
): RuleStateId {
	const childLocal = site < 0 ? 0 : (ir.transitions[site]?.[callerLocalState] ?? 0)
	return (ir.ruleStateOffset[childRule] ?? 0) + childLocal
}

function computeLeftRecursiveStates(spec: SpecializedIR, nullable: Uint8Array): Uint8Array {
	const totalRS = spec.totalRuleStates
	const adj: RuleStateId[][] = Array.from({ length: totalRS }, () => [])

	for (let rsId = 0; rsId < totalRS; rsId++) {
		const localState = spec.rsLocalState[rsId] ?? 0
		const adm = spec.admitted[rsId] ?? []
		const seen = new Set<RuleStateId>()
		for (const bid of adm) {
			const b = spec.branches[bid]
			if (b === undefined) continue
			for (const item of b.items) {
				if (item.tag === "Tok") break
				const childRs = childRuleStateOf(spec, localState, item.rule, item.site)
				if (!seen.has(childRs)) {
					seen.add(childRs)
					adj[rsId]?.push(childRs)
				}
				if (nullable[childRs] === 0) break
			}
		}
	}

	// Iterative Tarjan SCC
	const index = new Int32Array(totalRS).fill(-1)
	const low = new Int32Array(totalRS)
	const onStack = new Uint8Array(totalRS)
	const stack: number[] = []
	const isLeftRec = new Uint8Array(totalRS)
	let nextIdx = 0

	for (let start = 0; start < totalRS; start++) {
		if (index[start] !== -1) continue
		const callNode: number[] = [start]
		const callEdge: number[] = [0]
		index[start] = nextIdx
		low[start] = nextIdx
		nextIdx++
		stack.push(start)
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
					index[w] = nextIdx
					low[w] = nextIdx
					nextIdx++
					stack.push(w)
					onStack[w] = 1
					callNode.push(w)
					callEdge.push(0)
				} else if (onStack[w] === 1) {
					const lv = low[v] ?? 0
					const iw = index[w] ?? 0
					if (iw < lv) low[v] = iw
				}
			} else {
				callNode.pop()
				callEdge.pop()
				if (callNode.length > 0) {
					const parent = callNode[callNode.length - 1]
					if (parent !== undefined) {
						const lp = low[parent] ?? 0
						const lv = low[v] ?? 0
						if (lv < lp) low[parent] = lv
					}
				}
				if (low[v] === index[v]) {
					const scc: number[] = []
					while (stack.length > 0) {
						const w = stack.pop()
						if (w === undefined) break
						onStack[w] = 0
						scc.push(w)
						if (w === v) break
					}
					if (scc.length > 1) {
						for (const node of scc) isLeftRec[node] = 1
					} else if (scc.length === 1) {
						const sole = scc[0]
						if (sole !== undefined && (adj[sole]?.includes(sole) ?? false)) {
							isLeftRec[sole] = 1
						}
					}
				}
			}
		}
	}

	return isLeftRec
}

function computeItemsFirst(
	spec: SpecializedIR,
	firstRule: Uint32Array,
	nullable: Uint8Array,
	bitsetWords: number,
	localState: number,
	branchId: BranchId,
	startDot: number,
	out: Uint32Array
): boolean {
	out.fill(0)
	const b = spec.branches[branchId]
	if (b === undefined) return true
	for (let i = startDot; i < b.items.length; i++) {
		const item = b.items[i]
		if (item === undefined) continue
		if (item.tag === "Tok") {
			bitsetAdd(out, 0, item.kind)
			return false
		}
		const childRs = childRuleStateOf(spec, localState, item.rule, item.site)
		bitsetUnionInto(out, 0, firstRule, childRs * bitsetWords, bitsetWords)
		if (nullable[childRs] === 0) return false
	}
	return true
}

function hasAnySchrodingerBit(
	buf: Uint32Array,
	offset: number,
	numKinds: number,
	isSchrodinger: Uint8Array
): boolean {
	for (let k = 0; k < numKinds; k++) {
		if (isSchrodinger[k] === 1 && bitsetHas(buf, offset, k)) return true
	}
	return false
}

export function buildFastTables(
	spec: SpecializedIR,
	tokens: TokenSetInternal,
	nullable: Uint8Array,
	enableFastPath: boolean
): FastTables {
	const numKinds = tokens.parseTokens.length
	const eofKind = numKinds
	const laCount = numKinds + 1
	const bitsetWords = Math.max(1, Math.ceil(laCount / 32))
	const totalRS = spec.totalRuleStates

	// 1. Identify Schrödinger overlap token kinds
	const isSchrodingerKind = new Uint8Array(numKinds)
	for (const meta of tokens.parseTokens) {
		if (meta.overlap) isSchrodingerKind[meta.parseKindId] = 1
	}
	if (tokens.overlapKinds !== null) {
		for (const kinds of tokens.overlapKinds) {
			if (kinds === null) continue
			for (const k of kinds) {
				if (k >= 0 && k < numKinds) isSchrodingerKind[k] = 1
			}
		}
	}

	// 2. Compute FIRST(rsId) and LAST(rsId) bitsets
	const firstRule = new Uint32Array(totalRS * bitsetWords)
	const lastRule = new Uint32Array(totalRS * bitsetWords)

	let firstChanged = true
	while (firstChanged) {
		firstChanged = false
		for (let rsId = 0; rsId < totalRS; rsId++) {
			const localState = spec.rsLocalState[rsId] ?? 0
			const dstOff = rsId * bitsetWords
			const adm = spec.admitted[rsId] ?? []
			for (const bid of adm) {
				const b = spec.branches[bid]
				if (b === undefined) continue
				for (const item of b.items) {
					if (item.tag === "Tok") {
						if (bitsetAdd(firstRule, dstOff, item.kind)) firstChanged = true
						break
					}
					const childRs = childRuleStateOf(spec, localState, item.rule, item.site)
					if (bitsetUnionInto(firstRule, dstOff, firstRule, childRs * bitsetWords, bitsetWords)) {
						firstChanged = true
					}
					if (nullable[childRs] === 0) break
				}
			}
		}
	}

	let lastChanged = true
	while (lastChanged) {
		lastChanged = false
		for (let rsId = 0; rsId < totalRS; rsId++) {
			const localState = spec.rsLocalState[rsId] ?? 0
			const dstOff = rsId * bitsetWords
			const adm = spec.admitted[rsId] ?? []
			for (const bid of adm) {
				const b = spec.branches[bid]
				if (b === undefined) continue
				for (let i = b.items.length - 1; i >= 0; i--) {
					const item = b.items[i]
					if (item === undefined) continue
					if (item.tag === "Tok") {
						if (bitsetAdd(lastRule, dstOff, item.kind)) lastChanged = true
						break
					}
					const childRs = childRuleStateOf(spec, localState, item.rule, item.site)
					if (bitsetUnionInto(lastRule, dstOff, lastRule, childRs * bitsetWords, bitsetWords)) {
						lastChanged = true
					}
					if (nullable[childRs] === 0) break
				}
			}
		}
	}

	// 3. Compute FOLLOW(rsId) bitsets (seeding EOF on every user rule entry)
	const followRule = new Uint32Array(totalRS * bitsetWords)
	for (const uid of spec.userRuleIds.values()) {
		const rsId = spec.ruleStateOffset[uid] ?? 0
		if (rsId < totalRS) {
			bitsetAdd(followRule, rsId * bitsetWords, eofKind)
		}
	}

	const trailerScratch = new Uint32Array(bitsetWords)
	let followChanged = true
	while (followChanged) {
		followChanged = false
		for (let rsId = 0; rsId < totalRS; rsId++) {
			const localState = spec.rsLocalState[rsId] ?? 0
			const parentOff = rsId * bitsetWords
			const adm = spec.admitted[rsId] ?? []
			for (const bid of adm) {
				const b = spec.branches[bid]
				if (b === undefined || b.items.length === 0) continue
				trailerScratch.fill(0)
				let trailerNull = true
				for (let i = b.items.length - 1; i >= 0; i--) {
					const item = b.items[i]
					if (item === undefined) continue
					if (item.tag === "Tok") {
						trailerScratch.fill(0)
						bitsetAdd(trailerScratch, 0, item.kind)
						trailerNull = false
					} else {
						const childRs = childRuleStateOf(spec, localState, item.rule, item.site)
						const childOff = childRs * bitsetWords
						if (bitsetUnionInto(followRule, childOff, trailerScratch, 0, bitsetWords)) {
							followChanged = true
						}
						if (trailerNull) {
							if (bitsetUnionInto(followRule, childOff, followRule, parentOff, bitsetWords)) {
								followChanged = true
							}
						}
						if (nullable[childRs] === 1) {
							bitsetUnionInto(trailerScratch, 0, firstRule, childOff, bitsetWords)
						} else {
							trailerScratch.fill(0)
							bitsetUnionInto(trailerScratch, 0, firstRule, childOff, bitsetWords)
							trailerNull = false
						}
					}
				}
			}
		}
	}

	// 4. Build Tier 2 CSR predictBranches(rsId, la) (`kind in FIRST(b) || nullable(b)`)
	const predictOffset = new Int32Array(totalRS * laCount + 1)
	const predictList: number[] = []
	const branchFirstScratch = new Uint32Array(bitsetWords)

	for (let rsId = 0; rsId < totalRS; rsId++) {
		const localState = spec.rsLocalState[rsId] ?? 0
		const adm = spec.admitted[rsId] ?? []
		const bFirsts: Uint32Array[] = []
		const bNulls: boolean[] = []
		for (const bid of adm) {
			const bf = new Uint32Array(bitsetWords)
			const bn = computeItemsFirst(spec, firstRule, nullable, bitsetWords, localState, bid, 0, bf)
			bFirsts.push(bf)
			bNulls.push(bn)
		}
		const baseIdx = rsId * laCount
		for (let la = 0; la < laCount; la++) {
			predictOffset[baseIdx + la] = predictList.length
			for (let bi = 0; bi < adm.length; bi++) {
				const bid = adm[bi]
				const bf = bFirsts[bi]
				if (bid === undefined || bf === undefined) continue
				if (bNulls[bi] === true || (la < numKinds && bitsetHas(bf, 0, la))) {
					predictList.push(bid)
				}
			}
		}
	}
	predictOffset[totalRS * laCount] = predictList.length
	const predictData = new Int32Array(predictList)

	// 5. Tier classification: LL1_CLEAN, LL1_LIST, PRATT_CLEAN, GENERAL
	const rsTier: ExecutionTier[] = Array.from({ length: totalRS }, () => "GENERAL")
	const ll1Table = new Int32Array(totalRS * laCount).fill(-1)
	const ll1Lists = new Map<RuleStateId, Ll1ListSpec>()
	const prattTables = new Map<RuleId, PrattTable>()

	if (!enableFastPath) {
		const entryTier = new Map<string, ExecutionTier>()
		for (const name of spec.userRuleNames) {
			entryTier.set(name, "GENERAL")
		}
		return {
			bitsetWords,
			firstRule,
			followRule,
			lastRule,
			predictOffset,
			predictData,
			rsTier,
			entryTier,
			ll1Table,
			ll1Lists,
			prattTables,
			isSchrodingerKind
		}
	}

	const isLeftRec = computeLeftRecursiveStates(spec, nullable)

	// 5a. Identify local LL1_LIST candidates (left-recursive Many/SepBy hidden list rules)
	for (let rsId = 0; rsId < totalRS; rsId++) {
		const rid = spec.rsRule[rsId] ?? 0
		const rule = spec.rules[rid]
		if (rule === undefined || rule.isUser) continue
		const owner = spec.rules[rule.owner]
		if (owner === undefined || owner.resolver !== null) continue
		if ((spec.ruleStateCount[rid] ?? 1) !== 1) continue
		const adm = spec.admitted[rsId] ?? []
		if (adm.length !== 2) continue
		const b0Id = adm[0]
		const b1Id = adm[1]
		if (b0Id === undefined || b1Id === undefined) continue
		const b0 = spec.branches[b0Id]
		const b1 = spec.branches[b1Id]
		if (b0 === undefined || b1 === undefined) continue
		if (b0.build.tag !== "ListOne" || b0.items.length !== 1) continue
		if (b1.build.tag !== "ListSnoc" && b1.build.tag !== "ListSnocSep") continue
		if (b1.items.length < 2) continue
		const selfItem = b1.items[0]
		if (selfItem === undefined || selfItem.tag !== "Ref" || selfItem.rule !== rid) continue
		const baseItem = b0.items[0]
		if (baseItem === undefined || (baseItem.tag === "Ref" && baseItem.rule === rid)) continue

		// Check base item non-nullable and cont [1..] non-nullable
		const baseFirst = new Uint32Array(bitsetWords)
		const baseNull = computeItemsFirst(
			spec,
			firstRule,
			nullable,
			bitsetWords,
			0,
			b0Id,
			0,
			baseFirst
		)
		if (baseNull) continue

		const contFirst = new Uint32Array(bitsetWords)
		const contNull = computeItemsFirst(
			spec,
			firstRule,
			nullable,
			bitsetWords,
			0,
			b1Id,
			1,
			contFirst
		)
		if (contNull) continue

		// Compute external FOLLOW(rsId) excluding b1's own self-call `L -> L cont`
		const listExtFollow = new Uint32Array(bitsetWords)
		for (let callerRs = 0; callerRs < totalRS; callerRs++) {
			const callerState = spec.rsLocalState[callerRs] ?? 0
			const callerAdm = spec.admitted[callerRs] ?? []
			for (const cbid of callerAdm) {
				const cb = spec.branches[cbid]
				if (cb === undefined) continue
				for (let dot = 0; dot < cb.items.length; dot++) {
					const item = cb.items[dot]
					if (item === undefined || item.tag !== "Ref") continue
					if (callerRs === rsId && cbid === b1Id && dot === 0) continue
					const targetRs = childRuleStateOf(spec, callerState, item.rule, item.site)
					if (targetRs !== rsId) continue
					const tailNull = computeItemsFirst(
						spec,
						firstRule,
						nullable,
						bitsetWords,
						callerState,
						cbid,
						dot + 1,
						branchFirstScratch
					)
					bitsetUnionInto(listExtFollow, 0, branchFirstScratch, 0, bitsetWords)
					if (tailNull) {
						bitsetUnionInto(listExtFollow, 0, followRule, callerRs * bitsetWords, bitsetWords)
					}
				}
			}
		}

		// Must not intersect external FOLLOW(rsId)
		if (bitsetIntersects(contFirst, 0, listExtFollow, 0, bitsetWords)) continue

		// Must not involve Schrödinger tokens
		if (
			hasAnySchrodingerBit(baseFirst, 0, numKinds, isSchrodingerKind) ||
			hasAnySchrodingerBit(contFirst, 0, numKinds, isSchrodingerKind) ||
			hasAnySchrodingerBit(listExtFollow, 0, numKinds, isSchrodingerKind)
		) {
			continue
		}
		let directSchrodinger = false
		for (const item of [...b0.items, ...b1.items]) {
			if (item.tag === "Tok" && isSchrodingerKind[item.kind] === 1) {
				directSchrodinger = true
				break
			}
		}
		if (directSchrodinger) continue

		ll1Lists.set(rsId, {
			ruleState: rsId,
			baseBranch: b0Id,
			stepBranch: b1Id,
			contFirst
		})
		rsTier[rsId] = "LL1_CLEAN"
	}

	// 5b. Identify local LL1_CLEAN ruleStates
	const unionPredictScratch = new Uint32Array(bitsetWords)
	const branchPredictScratch = new Uint32Array(bitsetWords)

	for (let rsId = 0; rsId < totalRS; rsId++) {
		if (ll1Lists.has(rsId)) continue
		if (isLeftRec[rsId] === 1) continue
		const rid = spec.rsRule[rsId] ?? 0
		const rule = spec.rules[rid]
		if (rule === undefined) continue
		const owner = spec.rules[rule.owner]
		if (owner === undefined || owner.resolver !== null) continue
		const localState = spec.rsLocalState[rsId] ?? 0
		const adm = spec.admitted[rsId] ?? []
		if (adm.length === 0) continue

		unionPredictScratch.fill(0)
		let nullCount = 0
		let ok = true
		for (const bid of adm) {
			const b = spec.branches[bid]
			if (b === undefined) {
				ok = false
				break
			}
			for (const item of b.items) {
				if (item.tag === "Tok" && isSchrodingerKind[item.kind] === 1) {
					ok = false
					break
				}
			}
			if (!ok) break

			const bNull = computeItemsFirst(
				spec,
				firstRule,
				nullable,
				bitsetWords,
				localState,
				bid,
				0,
				branchPredictScratch
			)
			if (bNull) {
				nullCount++
				if (nullCount > 1) {
					ok = false
					break
				}
				bitsetUnionInto(branchPredictScratch, 0, followRule, rsId * bitsetWords, bitsetWords)
			}
			if (bitsetIntersects(unionPredictScratch, 0, branchPredictScratch, 0, bitsetWords)) {
				ok = false
				break
			}
			bitsetUnionInto(unionPredictScratch, 0, branchPredictScratch, 0, bitsetWords)
		}

		if (ok && hasAnySchrodingerBit(unionPredictScratch, 0, numKinds, isSchrodingerKind)) {
			ok = false
		}
		if (ok) {
			rsTier[rsId] = "LL1_CLEAN"
		}
	}

	// 5c. Identify local PRATT_CLEAN operator rules
	for (const [rid, precMeta] of spec.rulePrecMeta) {
		if (
			!precMeta.isOperator ||
			precMeta.isCliqueMember ||
			precMeta.hasAsymmetric ||
			precMeta.hasAmbiguousIncomparable ||
			precMeta.hasForbidTags
		) {
			continue
		}
		const rule = spec.rules[rid]
		if (rule === undefined) continue
		const owner = spec.rules[rule.owner]
		if (owner === undefined || owner.resolver !== null) continue

		const stateCount = spec.ruleStateCount[rid] ?? 1
		const rsBase = spec.ruleStateOffset[rid] ?? 0

		// Partition branches into nud (!hasLeft) and led (hasLeft), checking disjointness
		const nudUnion = new Uint32Array(bitsetWords)
		const ledUnion = new Uint32Array(bitsetWords)
		const nudFirstByBranch = new Map<BranchId, Uint32Array>()
		const ledFirstByBranch = new Map<BranchId, Uint32Array>()
		const branchLeftSite = new Map<BranchId, number>()
		const branchRightSite = new Map<BranchId, number>()
		const branchShape = new Map<BranchId, BranchShape>()
		const branchLeftBit = new Map<BranchId, bigint>()
		const branchRightBit = new Map<BranchId, bigint>()

		let ok = true
		let hasLed = false
		let hasNud = false

		// Precompute which rules can left-corner reach `rid` (so nud branches aren't indirectly left-recursive!)
		const leftReachesSelf = new Uint8Array(spec.rules.length)
		leftReachesSelf[rid] = 1
		let lrChanged = true
		while (lrChanged) {
			lrChanged = false
			for (const b of spec.branches) {
				if (leftReachesSelf[b.rule] === 1) continue
				for (const item of b.items) {
					if (item.tag === "Tok") break
					if (leftReachesSelf[item.rule] === 1) {
						leftReachesSelf[b.rule] = 1
						lrChanged = true
						break
					}
					const childRs0 = spec.ruleStateOffset[item.rule] ?? 0
					if (nullable[childRs0] === 0) break
				}
			}
		}

		for (const bid of rule.branches) {
			const b = spec.branches[bid]
			const bm = precMeta.branchMeta.get(bid)
			if (b === undefined || bm === undefined) {
				ok = false
				break
			}
			if (b.followForbid !== 0n) {
				ok = false
				break
			}
			for (const item of b.items) {
				if (item.tag === "Tok" && isSchrodingerKind[item.kind] === 1) {
					ok = false
					break
				}
			}
			if (!ok) break

			branchLeftSite.set(bid, bm.leftSite)
			branchRightSite.set(bid, bm.rightSite)
			branchShape.set(bid, bm.shape)
			branchLeftBit.set(bid, bm.lGroupBit)
			branchRightBit.set(bid, bm.rGroupBit)

			if (bm.shape === "closed" || bm.shape === "prefix") {
				hasNud = true
				// Verify no indirect left recursion into `rid`
				for (const item of b.items) {
					if (item.tag === "Tok") break
					if (leftReachesSelf[item.rule] === 1) {
						ok = false
						break
					}
					const childRs = childRuleStateOf(spec, 0, item.rule, item.site)
					if (nullable[childRs] === 0) break
				}
				if (!ok) break

				const bf = new Uint32Array(bitsetWords)
				const bNull = computeItemsFirst(spec, firstRule, nullable, bitsetWords, 0, bid, 0, bf)
				if (bNull) {
					ok = false
					break
				}
				if (hasAnySchrodingerBit(bf, 0, numKinds, isSchrodingerKind)) {
					ok = false
					break
				}
				if (bitsetIntersects(nudUnion, 0, bf, 0, bitsetWords)) {
					ok = false
					break
				}
				bitsetUnionInto(nudUnion, 0, bf, 0, bitsetWords)
				nudFirstByBranch.set(bid, bf)
			} else {
				hasLed = true
				const tf = new Uint32Array(bitsetWords)
				const tNull = computeItemsFirst(spec, firstRule, nullable, bitsetWords, 0, bid, 1, tf)
				if (tNull) {
					ok = false
					break
				}
				if (hasAnySchrodingerBit(tf, 0, numKinds, isSchrodingerKind)) {
					ok = false
					break
				}
				if (bitsetIntersects(ledUnion, 0, tf, 0, bitsetWords)) {
					ok = false
					break
				}
				bitsetUnionInto(ledUnion, 0, tf, 0, bitsetWords)
				ledFirstByBranch.set(bid, tf)
			}
		}

		if (!ok || !hasNud || !hasLed) continue

		// Check externalFollow(R) disjoint from ledUnion
		const extFollow = new Uint32Array(bitsetWords)
		if (rule.isUser) {
			bitsetAdd(extFollow, 0, eofKind)
		}
		for (let callerRs = 0; callerRs < totalRS; callerRs++) {
			const callerRule = spec.rsRule[callerRs] ?? 0
			const callerState = spec.rsLocalState[callerRs] ?? 0
			const adm = spec.admitted[callerRs] ?? []
			for (const bid of adm) {
				const b = spec.branches[bid]
				if (b === undefined) continue
				const bm = callerRule === rid ? precMeta.branchMeta.get(bid) : undefined
				for (let dot = 0; dot < b.items.length; dot++) {
					const item = b.items[dot]
					if (item === undefined || item.tag !== "Ref" || item.rule !== rid) continue
					// Skip left/right corner self-calls of R's own operator branches
					if (callerRule === rid && bm !== undefined) {
						const isLeftCorner = dot === 0 && (bm.shape === "infix" || bm.shape === "postfix")
						const isRightCorner =
							dot === b.items.length - 1 && (bm.shape === "infix" || bm.shape === "prefix")
						if (isLeftCorner || isRightCorner) continue
					}
					const tailNull = computeItemsFirst(
						spec,
						firstRule,
						nullable,
						bitsetWords,
						callerState,
						bid,
						dot + 1,
						branchFirstScratch
					)
					bitsetUnionInto(extFollow, 0, branchFirstScratch, 0, bitsetWords)
					if (tailNull) {
						bitsetUnionInto(extFollow, 0, followRule, callerRs * bitsetWords, bitsetWords)
					}
				}
			}
		}

		if (bitsetIntersects(ledUnion, 0, extFollow, 0, bitsetWords)) continue

		// Build PrattTable for rule `rid`
		const nudTable = new Int32Array(stateCount * numKinds).fill(-1)
		const ledTable = new Int32Array(stateCount * numKinds).fill(-1)
		const stateRMask: bigint[] = []
		const stateNoPostfixMask: bigint[] = []

		for (let s = 0; s < stateCount; s++) {
			const st = precMeta.states[s]
			stateRMask.push(st?.rMask ?? 0n)
			stateNoPostfixMask.push(st?.noPostfixMask ?? 0n)
			const adm = spec.admitted[rsBase + s] ?? []
			const rowOff = s * numKinds
			for (const bid of adm) {
				const nf = nudFirstByBranch.get(bid)
				if (nf !== undefined) {
					for (let k = 0; k < numKinds; k++) {
						if (bitsetHas(nf, 0, k)) nudTable[rowOff + k] = bid
					}
				}
				const lf = ledFirstByBranch.get(bid)
				if (lf !== undefined) {
					for (let k = 0; k < numKinds; k++) {
						if (bitsetHas(lf, 0, k)) ledTable[rowOff + k] = bid
					}
				}
			}
		}

		prattTables.set(rid, {
			rule: rid,
			stateCount,
			numKinds,
			nudTable,
			ledTable,
			branchLeftSite,
			branchRightSite,
			branchShape,
			branchLeftBit,
			branchRightBit,
			stateRMask,
			stateNoPostfixMask
		})
		for (let s = 0; s < stateCount; s++) {
			rsTier[rsBase + s] = "PRATT_CLEAN"
		}
	}

	// 5d. Whole-subgraph tier propagation (fixed point)
	let tierChanged = true
	while (tierChanged) {
		tierChanged = false
		for (let rsId = 0; rsId < totalRS; rsId++) {
			const curTier = rsTier[rsId]
			if (curTier === undefined || curTier === "GENERAL") continue
			const localState = spec.rsLocalState[rsId] ?? 0
			const adm = spec.admitted[rsId] ?? []
			let worst: ExecutionTier = curTier
			for (const bid of adm) {
				const b = spec.branches[bid]
				if (b === undefined) continue
				for (const item of b.items) {
					if (item.tag !== "Ref") continue
					const childRs = childRuleStateOf(spec, localState, item.rule, item.site)
					const childTier = rsTier[childRs] ?? "GENERAL"
					if (childTier === "GENERAL") {
						worst = "GENERAL"
						break
					}
					if (childTier === "PRATT_CLEAN" && worst === "LL1_CLEAN") {
						worst = "PRATT_CLEAN"
					}
				}
				if (worst === "GENERAL") break
			}
			if (worst !== curTier) {
				rsTier[rsId] = worst
				tierChanged = true
				const rid = spec.rsRule[rsId] ?? 0
				if (worst === "GENERAL" && prattTables.has(rid)) {
					prattTables.delete(rid)
					const base = spec.ruleStateOffset[rid] ?? 0
					const cnt = spec.ruleStateCount[rid] ?? 1
					for (let s = 0; s < cnt; s++) {
						rsTier[base + s] = "GENERAL"
					}
				}
				if (worst === "GENERAL") {
					ll1Lists.delete(rsId)
				}
			}
		}
	}

	// 5e. Populate flat ll1Table for non-Pratt, non-List clean ruleStates
	for (let rsId = 0; rsId < totalRS; rsId++) {
		if (rsTier[rsId] === "GENERAL") continue
		const rid = spec.rsRule[rsId] ?? 0
		if (prattTables.has(rid) || ll1Lists.has(rsId)) continue
		const localState = spec.rsLocalState[rsId] ?? 0
		const adm = spec.admitted[rsId] ?? []
		const rowOff = rsId * laCount
		for (const bid of adm) {
			const bNull = computeItemsFirst(
				spec,
				firstRule,
				nullable,
				bitsetWords,
				localState,
				bid,
				0,
				branchPredictScratch
			)
			if (bNull) {
				bitsetUnionInto(branchPredictScratch, 0, followRule, rsId * bitsetWords, bitsetWords)
			}
			for (let la = 0; la < laCount; la++) {
				if (bitsetHas(branchPredictScratch, 0, la)) {
					ll1Table[rowOff + la] = bid
				}
			}
		}
	}

	const entryTier = new Map<string, ExecutionTier>()
	for (const [name, uid] of spec.userRuleIds) {
		const rsId = spec.ruleStateOffset[uid] ?? 0
		entryTier.set(name, rsTier[rsId] ?? "GENERAL")
	}

	return {
		bitsetWords,
		firstRule,
		followRule,
		lastRule,
		predictOffset,
		predictData,
		rsTier,
		entryTier,
		ll1Table,
		ll1Lists,
		prattTables,
		isSchrodingerKind
	}
}

// ---- Bounded SLR(1) & Canonical LR(1) conflict-freedom certifier (§5.4 item 4) ----

interface Lr0Item {
	readonly rs: number // -1 for augmented start rule S' -> entryRs
	readonly branch: number // -1 for augmented start rule
	readonly dot: number
}

function lr0ItemKey(rs: number, branch: number, dot: number): string {
	return `${rs}:${branch}:${dot}`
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
		for (let rsId = 0; rsId < totalRS; rsId++) {
			if (reachable[rsId] === 0) continue
			const localState = ir.rsLocalState[rsId] ?? 0
			const parentOff = rsId * W
			const adm = ir.admitted[rsId] ?? []
			for (const bid of adm) {
				const b = ir.branches[bid]
				if (b === undefined || b.items.length === 0) continue
				trailer.fill(0)
				let trailerNull = true
				for (let i = b.items.length - 1; i >= 0; i--) {
					const item = b.items[i]
					if (item === undefined) continue
					if (item.tag === "Tok") {
						trailer.fill(0)
						bitsetAdd(trailer, 0, item.kind)
						trailerNull = false
					} else {
						const childRs = childRuleStateOfIR(ir, localState, item.rule, item.site)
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

function checkSlr1(ir: CompiledIR, entryRs: RuleStateId, reachable: Uint8Array): boolean {
	const W = ir.fast.bitsetWords
	const entryFollow = computeEntryFollow(ir, entryRs, reachable)

	function closeLr0(kernel: readonly Lr0Item[]): readonly Lr0Item[] {
		const seen = new Set<string>()
		const items: Lr0Item[] = []
		const expandedRs = new Set<RuleStateId>()
		let head = 0
		for (const it of kernel) {
			const k = lr0ItemKey(it.rs, it.branch, it.dot)
			if (!seen.has(k)) {
				seen.add(k)
				items.push(it)
			}
		}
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
						const localState = ir.rsLocalState[it.rs] ?? 0
						nextRs = childRuleStateOfIR(ir, localState, sym.rule, sym.site)
					}
				}
			}
			if (nextRs >= 0 && !expandedRs.has(nextRs)) {
				expandedRs.add(nextRs)
				for (const bid of ir.admitted[nextRs] ?? []) {
					const k = lr0ItemKey(nextRs, bid, 0)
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
		for (const it of items) {
			s += `${it.rs},${it.branch},${it.dot};`
		}
		return s
	}

	const startState = closeLr0([{ rs: -1, branch: -1, dot: 0 }])
	const states: (readonly Lr0Item[])[] = [startState]
	const stateMap = new Map<string, number>([[stateKey(startState), 0]])

	let sIdx = 0
	while (sIdx < states.length) {
		if (states.length > MAX_LR_STATES) return false
		const state = states[sIdx++]
		if (state === undefined) continue

		// Collect shifts, gotos, and reductions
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
					const localState = ir.rsLocalState[it.rs] ?? 0
					const childRs = childRuleStateOfIR(ir, localState, sym.rule, sym.site)
					let g = refGroups.get(childRs)
					if (g === undefined) {
						g = []
						refGroups.set(childRs, g)
					}
					g.push({ rs: it.rs, branch: it.branch, dot: it.dot + 1 })
				}
			}
		}

		// Conflict check for this state
		const seenReduceLa = new Uint32Array(W)
		const curLa = new Uint32Array(W)
		for (const red of reductions) {
			curLa.fill(0)
			if (red.rs === -1) {
				bitsetAdd(curLa, 0, ir.eofKind)
			} else {
				bitsetUnionInto(curLa, 0, entryFollow, red.rs * W, W)
			}
			// Shift/Reduce conflict?
			for (const sk of shiftKinds) {
				if (bitsetHas(curLa, 0, sk)) return false
			}
			// Reduce/Reduce conflict?
			if (bitsetIntersects(seenReduceLa, 0, curLa, 0, W)) return false
			bitsetUnionInto(seenReduceLa, 0, curLa, 0, W)
		}

		// Expand transitions
		for (const kernel of tokGroups.values()) {
			const next = closeLr0(kernel)
			const key = stateKey(next)
			if (!stateMap.has(key)) {
				stateMap.set(key, states.length)
				states.push(next)
				if (states.length > MAX_LR_STATES) return false
			}
		}
		for (const kernel of refGroups.values()) {
			const next = closeLr0(kernel)
			const key = stateKey(next)
			if (!stateMap.has(key)) {
				stateMap.set(key, states.length)
				states.push(next)
				if (states.length > MAX_LR_STATES) return false
			}
		}
	}

	return true
}

interface Lr1Entry {
	readonly rs: number
	readonly branch: number
	readonly dot: number
	readonly la: Uint32Array
}

function checkLr1(ir: CompiledIR, entryRs: RuleStateId): boolean {
	const W = ir.fast.bitsetWords
	const betaLaScratch = new Uint32Array(W)

	function closeLr1(kernel: readonly Lr1Entry[]): readonly Lr1Entry[] {
		const map = new Map<string, Lr1Entry>()
		const queue: Lr1Entry[] = []
		const queued = new Set<string>()

		function mergeItem(rs: number, branch: number, dot: number, la: Uint32Array): void {
			const k = lr0ItemKey(rs, branch, dot)
			const existing = map.get(k)
			if (existing === undefined) {
				const copy = new Uint32Array(la)
				const entry: Lr1Entry = { rs, branch, dot, la: copy }
				map.set(k, entry)
				queue.push(entry)
				queued.add(k)
			} else if (bitsetUnionInto(existing.la, 0, la, 0, W)) {
				if (!queued.has(k)) {
					queue.push(existing)
					queued.add(k)
				}
			}
		}

		for (const it of kernel) {
			mergeItem(it.rs, it.branch, it.dot, it.la)
		}

		let qHead = 0
		while (qHead < queue.length) {
			const it = queue[qHead++]
			if (it === undefined) continue
			queued.delete(lr0ItemKey(it.rs, it.branch, it.dot))

			if (it.rs === -1) {
				if (it.dot === 0) {
					for (const bid of ir.admitted[entryRs] ?? []) {
						mergeItem(entryRs, bid, 0, it.la)
					}
				}
				continue
			}

			const b = ir.branches[it.branch]
			if (b === undefined || it.dot >= b.items.length) continue
			const sym = b.items[it.dot]
			if (sym === undefined || sym.tag !== "Ref") continue

			const localState = ir.rsLocalState[it.rs] ?? 0
			const childRs = childRuleStateOfIR(ir, localState, sym.rule, sym.site)

			// Compute FIRST(beta) U (nullable(beta) ? it.la : 0)
			betaLaScratch.fill(0)
			let betaNull = true
			for (let j = it.dot + 1; j < b.items.length; j++) {
				const nextSym = b.items[j]
				if (nextSym === undefined) continue
				if (nextSym.tag === "Tok") {
					bitsetAdd(betaLaScratch, 0, nextSym.kind)
					betaNull = false
					break
				}
				const nextRs = childRuleStateOfIR(ir, localState, nextSym.rule, nextSym.site)
				bitsetUnionInto(betaLaScratch, 0, ir.fast.firstRule, nextRs * W, W)
				if (ir.nullable[nextRs] === 0) {
					betaNull = false
					break
				}
			}
			if (betaNull) {
				bitsetUnionInto(betaLaScratch, 0, it.la, 0, W)
			}

			for (const bid of ir.admitted[childRs] ?? []) {
				mergeItem(childRs, bid, 0, betaLaScratch)
			}
		}

		const result = [...map.values()]
		result.sort((a, b) => a.rs - b.rs || a.branch - b.branch || a.dot - b.dot)
		return result
	}

	function lr1StateKey(items: readonly Lr1Entry[]): string {
		let s = ""
		for (const it of items) {
			s += `${it.rs},${it.branch},${it.dot}:`
			for (let w = 0; w < W; w++) {
				s += (it.la[w] ?? 0).toString(16) + ","
			}
			s += ";"
		}
		return s
	}

	const eofLa = new Uint32Array(W)
	bitsetAdd(eofLa, 0, ir.eofKind)
	const startState = closeLr1([{ rs: -1, branch: -1, dot: 0, la: eofLa }])
	const states: (readonly Lr1Entry[])[] = [startState]
	const stateMap = new Map<string, number>([[lr1StateKey(startState), 0]])

	let sIdx = 0
	while (sIdx < states.length) {
		if (states.length > MAX_LR_STATES) return false
		const state = states[sIdx++]
		if (state === undefined) continue

		const shiftKinds = new Set<number>()
		const tokGroups = new Map<number, Lr1Entry[]>()
		const refGroups = new Map<number, Lr1Entry[]>()
		const reductions: Lr1Entry[] = []

		for (const it of state) {
			if (it.rs === -1) {
				if (it.dot === 0) {
					let g = refGroups.get(entryRs)
					if (g === undefined) {
						g = []
						refGroups.set(entryRs, g)
					}
					g.push({ rs: -1, branch: -1, dot: 1, la: it.la })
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
					g.push({ rs: it.rs, branch: it.branch, dot: it.dot + 1, la: it.la })
				} else {
					const localState = ir.rsLocalState[it.rs] ?? 0
					const childRs = childRuleStateOfIR(ir, localState, sym.rule, sym.site)
					let g = refGroups.get(childRs)
					if (g === undefined) {
						g = []
						refGroups.set(childRs, g)
					}
					g.push({ rs: it.rs, branch: it.branch, dot: it.dot + 1, la: it.la })
				}
			}
		}

		// Conflict check
		const seenReduceLa = new Uint32Array(W)
		for (const red of reductions) {
			for (const sk of shiftKinds) {
				if (bitsetHas(red.la, 0, sk)) return false
			}
			if (bitsetIntersects(seenReduceLa, 0, red.la, 0, W)) return false
			bitsetUnionInto(seenReduceLa, 0, red.la, 0, W)
		}

		for (const kernel of tokGroups.values()) {
			const next = closeLr1(kernel)
			const key = lr1StateKey(next)
			if (!stateMap.has(key)) {
				stateMap.set(key, states.length)
				states.push(next)
				if (states.length > MAX_LR_STATES) return false
			}
		}
		for (const kernel of refGroups.values()) {
			const next = closeLr1(kernel)
			const key = lr1StateKey(next)
			if (!stateMap.has(key)) {
				stateMap.set(key, states.length)
				states.push(next)
				if (states.length > MAX_LR_STATES) return false
			}
		}
	}

	return true
}

/**
 * Statically proves `entry` is unambiguous: returns `"LL1"`, `"LL1_PRATT"`, `"SLR1"`, `"LR1"`, or `null`.
 */
export function certifyEntryDeterministic(
	ir: CompiledIR,
	entry: string
): DeterministicCertificate | null {
	const entryRuleId = ir.userRuleIds.get(entry)
	if (entryRuleId === undefined) return null
	const entryRs = ir.ruleStateOffset[entryRuleId] ?? 0

	// 1. Collect reachable ruleStates from entryRs and verify no resolvers & no Schrödinger tokens
	const reachable = new Uint8Array(ir.totalRuleStates)
	const queue: RuleStateId[] = [entryRs]
	reachable[entryRs] = 1
	let qHead = 0
	while (qHead < queue.length) {
		const rsId = queue[qHead++]
		if (rsId === undefined) continue
		const rid = ir.rsRule[rsId] ?? 0
		const rule = ir.rules[rid]
		if (rule === undefined) continue
		const owner = ir.rules[rule.owner]
		if (owner !== undefined && owner.resolver !== null) return null

		const localState = ir.rsLocalState[rsId] ?? 0
		for (const bid of ir.admitted[rsId] ?? []) {
			const b = ir.branches[bid]
			if (b === undefined) continue
			for (const item of b.items) {
				if (item.tag === "Tok") {
					if (ir.fast.isSchrodingerKind[item.kind] === 1) return null
				} else {
					const childRs = childRuleStateOfIR(ir, localState, item.rule, item.site)
					if (reachable[childRs] === 0) {
						reachable[childRs] = 1
						queue.push(childRs)
					}
				}
			}
		}
	}

	// 2. Fast-path tier certificates
	const tier = ir.fast.entryTier.get(entry)
	if (tier === "LL1_CLEAN") return "LL1"
	if (tier === "PRATT_CLEAN") return "LL1_PRATT"

	// 3. Bounded SLR(1) then canonical LR(1) conflict-freedom proof
	if (checkSlr1(ir, entryRs, reachable)) return "SLR1"
	if (checkLr1(ir, entryRs)) return "LR1"
	return null
}
