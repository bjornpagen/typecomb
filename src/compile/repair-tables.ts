import type { TokenSetInternal } from "../lex/types.ts"
import type { SpecializedIR } from "./follow-state.ts"
import type { BranchId, RepairTables, RuleId, RuleStateId } from "./ir.ts"

const INF = 0x3fffffff

function childRuleStateOf(
	spec: SpecializedIR,
	callerLocalState: number,
	childRule: RuleId,
	site: number
): RuleStateId {
	const childLocal = site < 0 ? 0 : (spec.transitions[site]?.[callerLocalState] ?? 0)
	return (spec.ruleStateOffset[childRule] ?? 0) + childLocal
}

class MinHeap {
	private readonly costs: number[] = []
	private readonly ids: number[] = []

	get size(): number {
		return this.ids.length
	}

	push(cost: number, id: number): void {
		let idx = this.ids.length
		this.costs.push(cost)
		this.ids.push(id)
		while (idx > 0) {
			const parent = (idx - 1) >>> 1
			const pCost = this.costs[parent] ?? INF
			const pId = this.ids[parent] ?? 0
			if (cost < pCost || (cost === pCost && id < pId)) {
				this.costs[idx] = pCost
				this.ids[idx] = pId
				this.costs[parent] = cost
				this.ids[parent] = id
				idx = parent
			} else {
				break
			}
		}
	}

	pop(): { readonly cost: number; readonly id: number } | null {
		const len = this.ids.length
		if (len === 0) return null
		const topCost = this.costs[0] ?? INF
		const topId = this.ids[0] ?? 0
		const lastCost = this.costs.pop() ?? INF
		const lastId = this.ids.pop() ?? 0
		const newLen = len - 1
		if (newLen > 0) {
			this.costs[0] = lastCost
			this.ids[0] = lastId
			let idx = 0
			while (true) {
				const left = (idx << 1) + 1
				const right = left + 1
				let best = idx
				let bestCost = this.costs[idx] ?? INF
				let bestId = this.ids[idx] ?? 0
				if (left < newLen) {
					const lc = this.costs[left] ?? INF
					const li = this.ids[left] ?? 0
					if (lc < bestCost || (lc === bestCost && li < bestId)) {
						best = left
						bestCost = lc
						bestId = li
					}
				}
				if (right < newLen) {
					const rc = this.costs[right] ?? INF
					const ri = this.ids[right] ?? 0
					if (rc < bestCost || (rc === bestCost && ri < bestId)) {
						best = right
						bestCost = rc
						bestId = ri
					}
				}
				if (best === idx) break
				this.costs[best] = this.costs[idx] ?? INF
				this.ids[best] = this.ids[idx] ?? 0
				this.costs[idx] = bestCost
				this.ids[idx] = bestId
				idx = best
			}
		}
		return { cost: topCost, id: topId }
	}
}

export function computeRepairTables(spec: SpecializedIR, tokens: TokenSetInternal): RepairTables {
	const numKinds = tokens.parseTokens.length
	const insertCost = new Int32Array(numKinds)
	const deleteCost = new Int32Array(numKinds)
	const avoidInsert = new Uint8Array(numKinds)

	for (let k = 0; k < numKinds; k++) {
		const meta = tokens.parseTokens[k]
		if (meta === undefined) continue
		insertCost[k] = meta.insertCost
		deleteCost[k] = meta.deleteCost
		avoidInsert[k] = meta.avoidInsert ? 1 : 0
	}

	const totalRS = spec.totalRuleStates
	const minRuleCost = new Int32Array(totalRS).fill(INF)
	const minRuleBranch = new Int32Array(totalRS).fill(-1)
	const minRuleDeclIdx = new Int32Array(totalRS).fill(INF)

	// 1. Knuth's generalized Dijkstra fixpoint for minRuleCost & minRuleBranch
	const revDeps: { readonly parentRs: RuleStateId; readonly branchId: BranchId }[][] = Array.from(
		{ length: totalRS },
		() => []
	)
	const heap = new MinHeap()

	function evaluateBranchCost(rsId: RuleStateId, bid: BranchId): number {
		const b = spec.branches[bid]
		if (b === undefined) return INF
		const localState = spec.rsLocalState[rsId] ?? 0
		let sum = 0
		for (const item of b.items) {
			if (item.tag === "Tok") {
				sum += insertCost[item.kind] ?? 2
			} else {
				const childRs = childRuleStateOf(spec, localState, item.rule, item.site)
				const cc = minRuleCost[childRs] ?? INF
				if (cc >= INF) return INF
				sum += cc
			}
			if (sum >= INF) return INF
		}
		return sum
	}

	function relaxRule(rsId: RuleStateId, bid: BranchId, cost: number): void {
		const b = spec.branches[bid]
		if (b === undefined || cost >= INF) return
		const curCost = minRuleCost[rsId] ?? INF
		const curDecl = minRuleDeclIdx[rsId] ?? INF
		if (cost < curCost) {
			minRuleCost[rsId] = cost
			minRuleBranch[rsId] = bid
			minRuleDeclIdx[rsId] = b.index
			heap.push(cost, rsId)
		} else if (cost === curCost && b.index < curDecl) {
			minRuleBranch[rsId] = bid
			minRuleDeclIdx[rsId] = b.index
		}
	}

	for (let rsId = 0; rsId < totalRS; rsId++) {
		const localState = spec.rsLocalState[rsId] ?? 0
		const adm = spec.admitted[rsId] ?? []
		for (const bid of adm) {
			const b = spec.branches[bid]
			if (b === undefined) continue
			let hasRef = false
			let tokSum = 0
			const seenChild = new Set<RuleStateId>()
			for (const item of b.items) {
				if (item.tag === "Tok") {
					tokSum += insertCost[item.kind] ?? 2
				} else {
					hasRef = true
					const childRs = childRuleStateOf(spec, localState, item.rule, item.site)
					if (!seenChild.has(childRs)) {
						seenChild.add(childRs)
						revDeps[childRs]?.push({ parentRs: rsId, branchId: bid })
					}
				}
			}
			if (!hasRef) {
				relaxRule(rsId, bid, tokSum)
			}
		}
	}

	while (heap.size > 0) {
		const popped = heap.pop()
		if (popped === null) break
		if (popped.cost > (minRuleCost[popped.id] ?? INF)) continue
		for (const dep of revDeps[popped.id] ?? []) {
			const cost = evaluateBranchCost(dep.parentRs, dep.branchId)
			if (cost < INF) {
				relaxRule(dep.parentRs, dep.branchId, cost)
			}
		}
	}

	// 2. minSuffixCost[slotStateOffset[slot] + localState]
	const minSuffixCost = new Int32Array(spec.totalSlotStates).fill(INF)
	for (let bid = 0; bid < spec.branches.length; bid++) {
		const b = spec.branches[bid]
		if (b === undefined) continue
		const stateCount = spec.ruleStateCount[b.rule] ?? 1
		const len = b.items.length
		for (let s = 0; s < stateCount; s++) {
			let acc = 0
			const endSlot = b.firstSlot + len
			minSuffixCost[(spec.slotStateOffset[endSlot] ?? 0) + s] = 0
			for (let dot = len - 1; dot >= 0; dot--) {
				const item = b.items[dot]
				let itemCost = INF
				if (item !== undefined) {
					if (item.tag === "Tok") {
						itemCost = insertCost[item.kind] ?? 2
					} else {
						const childRs = childRuleStateOf(spec, s, item.rule, item.site)
						itemCost = minRuleCost[childRs] ?? INF
					}
				}
				acc = acc >= INF || itemCost >= INF ? INF : acc + itemCost
				const slot = b.firstSlot + dot
				minSuffixCost[(spec.slotStateOffset[slot] ?? 0) + s] = acc
			}
		}
	}

	// 3. minDistToShift[(slotStateOffset[slot] + s) * numKinds + kind] (saturated at 255)
	const minDistToShift = new Uint8Array(spec.totalSlotStates * numKinds).fill(255)
	if (numKinds === 0 || totalRS === 0) {
		return {
			insertCost,
			deleteCost,
			avoidInsert,
			minRuleCost,
			minRuleBranch,
			minSuffixCost,
			minDistToShift
		}
	}

	// 3a. minRuleDistToShift[rsId * numKinds + kind]: min insertion cost to shift `kind` strictly inside `rsId`
	const minRuleDist = new Int32Array(totalRS * numKinds).fill(INF)
	const insideEdges: { readonly targetRs: RuleStateId; readonly weight: number }[][] = Array.from(
		{ length: totalRS },
		() => []
	)

	for (let rsId = 0; rsId < totalRS; rsId++) {
		const localState = spec.rsLocalState[rsId] ?? 0
		const adm = spec.admitted[rsId] ?? []
		const rowOff = rsId * numKinds
		for (const bid of adm) {
			const b = spec.branches[bid]
			if (b === undefined) continue
			let prefixCost = 0
			for (const item of b.items) {
				if (prefixCost >= 255) break
				if (item.tag === "Tok") {
					if (prefixCost < (minRuleDist[rowOff + item.kind] ?? INF)) {
						minRuleDist[rowOff + item.kind] = prefixCost
					}
					prefixCost += insertCost[item.kind] ?? 2
				} else {
					const childRs = childRuleStateOf(spec, localState, item.rule, item.site)
					insideEdges[childRs]?.push({ targetRs: rsId, weight: prefixCost })
					const cc = minRuleCost[childRs] ?? INF
					prefixCost = cc >= INF ? INF : prefixCost + cc
				}
			}
		}
	}

	// Propagate inside-rule distances to fixpoint via FIFO worklist (values capped at 255)
	const inRuleQueued = new Uint8Array(totalRS)
	const inRuleQueue: RuleStateId[] = []
	for (let rsId = 0; rsId < totalRS; rsId++) {
		inRuleQueued[rsId] = 1
		inRuleQueue.push(rsId)
	}
	let irHead = 0
	while (irHead < inRuleQueue.length) {
		const src = inRuleQueue[irHead++]
		if (src === undefined) continue
		inRuleQueued[src] = 0
		const srcOff = src * numKinds
		for (const edge of insideEdges[src] ?? []) {
			const dst = edge.targetRs
			const dstOff = dst * numKinds
			const w = edge.weight
			let changed = false
			for (let k = 0; k < numKinds; k++) {
				const d = minRuleDist[srcOff + k] ?? INF
				if (d >= 255) continue
				const cand = d + w
				if (cand < (minRuleDist[dstOff + k] ?? INF) && cand < 255) {
					minRuleDist[dstOff + k] = cand
					changed = true
				}
			}
			if (changed && inRuleQueued[dst] === 0) {
				inRuleQueued[dst] = 1
				inRuleQueue.push(dst)
			}
		}
	}

	// 3b. minDistAfterRule[rsId * numKinds + kind]: min insertion cost to shift `kind` AFTER `rsId` completes
	const minAfterDist = new Int32Array(totalRS * numKinds).fill(INF)
	const afterEdges: { readonly childRs: RuleStateId; readonly weight: number }[][] = Array.from(
		{ length: totalRS },
		() => []
	)

	for (let rsId = 0; rsId < totalRS; rsId++) {
		const localState = spec.rsLocalState[rsId] ?? 0
		const adm = spec.admitted[rsId] ?? []
		for (const bid of adm) {
			const b = spec.branches[bid]
			if (b === undefined) continue
			const len = b.items.length
			for (let dot = 0; dot < len; dot++) {
				const item = b.items[dot]
				if (item === undefined || item.tag !== "Ref") continue
				const childRs = childRuleStateOf(spec, localState, item.rule, item.site)
				const childOff = childRs * numKinds

				// Cost to shift `k` within caller's suffix [dot + 1 .. len)
				let suffixPrefix = 0
				for (let j = dot + 1; j < len; j++) {
					if (suffixPrefix >= 255) break
					const nextItem = b.items[j]
					if (nextItem === undefined) break
					if (nextItem.tag === "Tok") {
						if (suffixPrefix < (minAfterDist[childOff + nextItem.kind] ?? INF)) {
							minAfterDist[childOff + nextItem.kind] = suffixPrefix
						}
						suffixPrefix += insertCost[nextItem.kind] ?? 2
					} else {
						const nextRs = childRuleStateOf(spec, localState, nextItem.rule, nextItem.site)
						const nextOff = nextRs * numKinds
						for (let k = 0; k < numKinds; k++) {
							const d = minRuleDist[nextOff + k] ?? INF
							if (d >= 255) continue
							const cand = suffixPrefix + d
							if (cand < (minAfterDist[childOff + k] ?? INF) && cand < 255) {
								minAfterDist[childOff + k] = cand
							}
						}
						const cc = minRuleCost[nextRs] ?? INF
						suffixPrefix = cc >= INF ? INF : suffixPrefix + cc
					}
				}

				// Or finish caller suffix and shift `k` after `rsId` completes
				const suffixSlot = b.firstSlot + dot + 1
				const suffixFinishCost =
					minSuffixCost[(spec.slotStateOffset[suffixSlot] ?? 0) + localState] ?? INF
				if (suffixFinishCost < 255) {
					afterEdges[rsId]?.push({ childRs, weight: suffixFinishCost })
				}
			}
		}
	}

	const afterQueued = new Uint8Array(totalRS)
	const afterQueue: RuleStateId[] = []
	for (let rsId = 0; rsId < totalRS; rsId++) {
		afterQueued[rsId] = 1
		afterQueue.push(rsId)
	}
	let aqHead = 0
	while (aqHead < afterQueue.length) {
		const parentRs = afterQueue[aqHead++]
		if (parentRs === undefined) continue
		afterQueued[parentRs] = 0
		const pOff = parentRs * numKinds
		for (const edge of afterEdges[parentRs] ?? []) {
			const cOff = edge.childRs * numKinds
			const w = edge.weight
			let changed = false
			for (let k = 0; k < numKinds; k++) {
				const d = minAfterDist[pOff + k] ?? INF
				if (d >= 255) continue
				const cand = d + w
				if (cand < (minAfterDist[cOff + k] ?? INF) && cand < 255) {
					minAfterDist[cOff + k] = cand
					changed = true
				}
			}
			if (changed && afterQueued[edge.childRs] === 0) {
				afterQueued[edge.childRs] = 1
				afterQueue.push(edge.childRs)
			}
		}
	}

	// 3c. Backward pass per (branch, localState) filling minDistToShift
	const rowScratch = new Int32Array(numKinds)
	for (let bid = 0; bid < spec.branches.length; bid++) {
		const b = spec.branches[bid]
		if (b === undefined) continue
		const stateCount = spec.ruleStateCount[b.rule] ?? 1
		const rsBase = spec.ruleStateOffset[b.rule] ?? 0
		const len = b.items.length

		for (let s = 0; s < stateCount; s++) {
			const rsId = rsBase + s
			const afterOff = rsId * numKinds
			// Initialize at endSlot from minAfterDist[rsId]
			for (let k = 0; k < numKinds; k++) {
				rowScratch[k] = minAfterDist[afterOff + k] ?? INF
			}
			const endSlotState = (spec.slotStateOffset[b.firstSlot + len] ?? 0) + s
			const endOutOff = endSlotState * numKinds
			for (let k = 0; k < numKinds; k++) {
				const v = rowScratch[k] ?? INF
				minDistToShift[endOutOff + k] = v >= 255 ? 255 : v
			}

			for (let dot = len - 1; dot >= 0; dot--) {
				const item = b.items[dot]
				if (item !== undefined) {
					if (item.tag === "Tok") {
						const ic = insertCost[item.kind] ?? 2
						for (let k = 0; k < numKinds; k++) {
							if (k === item.kind) {
								rowScratch[k] = 0
							} else {
								const prev = rowScratch[k] ?? INF
								rowScratch[k] = prev >= 255 ? 255 : Math.min(255, prev + ic)
							}
						}
					} else {
						const childRs = childRuleStateOf(spec, s, item.rule, item.site)
						const childCost = minRuleCost[childRs] ?? INF
						const childOff = childRs * numKinds
						for (let k = 0; k < numKinds; k++) {
							const inChild = minRuleDist[childOff + k] ?? INF
							const prev = rowScratch[k] ?? INF
							const through =
								childCost >= 255 || prev >= 255 ? 255 : Math.min(255, childCost + prev)
							rowScratch[k] = Math.min(255, inChild, through)
						}
					}
				}
				const slotState = (spec.slotStateOffset[b.firstSlot + dot] ?? 0) + s
				const outOff = slotState * numKinds
				for (let k = 0; k < numKinds; k++) {
					const v = rowScratch[k] ?? 255
					minDistToShift[outOff + k] = v >= 255 ? 255 : v
				}
			}
		}
	}

	return {
		insertCost,
		deleteCost,
		avoidInsert,
		minRuleCost,
		minRuleBranch,
		minSuffixCost,
		minDistToShift
	}
}
