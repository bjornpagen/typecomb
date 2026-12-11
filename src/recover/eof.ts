import type { BranchId, CompiledIR, KindId, RuleStateId, SlotId } from "../compile/ir.ts"
import { computeExpected, expectedKinds, extractErrorContext } from "../engine/expected.ts"
import { feedGllKindIds } from "../engine/step.ts"
import {
	type FrontierItem,
	getInternalState,
	type GssNode,
	type LiveStateImpl,
	type Session
} from "../engine/structures.ts"
import type { Diagnostic } from "../errors.ts"
import type { ParseState } from "../grammar.ts"
import { recoverKind } from "../internal/erased.ts"
import { Int3Set } from "../internal/smi-set.ts"
import { createToken, EMPTY_BYTES } from "../lex/utf8.ts"

export const INF_REPAIR_COST = 0x3fffffff
const DEFAULT_MAX_EOF_INSERTIONS = 64

/**
 * Creates a recognize-only (`buildForest: false`) shadow `LiveStateImpl` anchored to `liveImpl`'s
 * frozen GSS frontier and `root`. Advancing this shadow with `feedGllKindIds` never mutates
 * `liveImpl` or its `Session`, and allocates zero SPPF nodes / `TokenLog` entries.
 */
export function createRecognizeShadow(liveImpl: LiveStateImpl): LiveStateImpl {
	const recSession: Session = {
		ir: liveImpl.session.ir,
		entry: liveImpl.session.entry,
		entryRule: liveImpl.session.entryRule,
		buildForest: false,
		root: liveImpl.session.root,
		nextGssId: liveImpl.session.nextGssId,
		nextNodeId: liveImpl.session.nextNodeId,
		capacityExceeded: false,
		seen: new Int3Set(64)
	}
	return {
		tag: "Live",
		session: recSession,
		pos: liveImpl.pos,
		tokens: null,
		frontier: liveImpl.frontier,
		accept: liveImpl.accept
	}
}

export interface EofCompletionResult<K extends string, T> {
	readonly state: ParseState<K, T>
	readonly edits: readonly Diagnostic<K>[]
}

interface UpwardBestEdge {
	readonly edgeIdx: number
	readonly target: GssNode
}

interface UpwardCostTable {
	readonly dist: ReadonlyMap<number, number>
	readonly bestEdge: ReadonlyMap<number, UpwardBestEdge>
}

interface ReverseEdge {
	readonly child: GssNode
	readonly edgeIdx: number
	readonly weight: number
}

class UpwardMinHeap {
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
			const pCost = this.costs[parent] ?? INF_REPAIR_COST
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
		const topCost = this.costs[0] ?? INF_REPAIR_COST
		const topId = this.ids[0] ?? 0
		const lastCost = this.costs.pop() ?? INF_REPAIR_COST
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
				let bestCost = this.costs[idx] ?? INF_REPAIR_COST
				let bestId = this.ids[idx] ?? 0
				if (left < newLen) {
					const lc = this.costs[left] ?? INF_REPAIR_COST
					const li = this.ids[left] ?? 0
					if (lc < bestCost || (lc === bestCost && li < bestId)) {
						best = left
						bestCost = lc
						bestId = li
					}
				}
				if (right < newLen) {
					const rc = this.costs[right] ?? INF_REPAIR_COST
					const ri = this.ids[right] ?? 0
					if (rc < bestCost || (rc === bestCost && ri < bestId)) {
						best = right
						bestCost = rc
						bestId = ri
					}
				}
				if (best === idx) break
				this.costs[best] = this.costs[idx] ?? INF_REPAIR_COST
				this.ids[best] = this.ids[idx] ?? 0
				this.costs[idx] = bestCost
				this.ids[idx] = bestId
				idx = best
			}
		}
		return { cost: topCost, id: topId }
	}
}

/**
 * Iterative cycle-safe calculation of upward completion cost `d_up(g)` over the live GSS
 * reachable from `frontier`, plus deterministic winning upward edge pointers for witness
 * extraction (§11.2). Skips compressed Leo chains in O(1) via `e.leo.target` and
 * `e.leo.minSuffixCost`.
 */
function computeUpwardCostTable(
	frontier: ReadonlyMap<KindId, readonly FrontierItem[]>,
	ir: CompiledIR,
	root: GssNode | null
): UpwardCostTable {
	const dist = new Map<number, number>()
	const bestEdge = new Map<number, UpwardBestEdge>()
	if (root === null) {
		return { dist, bestEdge }
	}

	// 1. Collect all GSS nodes reachable upward from `frontier` (following Leo shortcuts in O(1))
	const nodes = new Map<number, GssNode>()
	const bfsQueue: GssNode[] = []
	for (const items of frontier.values()) {
		for (let i = 0; i < items.length; i += 1) {
			const it = items[i]
			if (it === undefined) continue
			const g = it.gss
			if (!nodes.has(g.id)) {
				nodes.set(g.id, g)
				bfsQueue.push(g)
			}
		}
	}

	const revAdj = new Map<number, ReverseEdge[]>()
	const minSuffixCost = ir.repair.minSuffixCost
	const slotStateOffset = ir.slotStateOffset

	let head = 0
	while (head < bfsQueue.length) {
		const g = bfsQueue[head++]
		if (g === undefined) continue
		const edges = g.edges
		for (let ei = 0; ei < edges.length; ei += 1) {
			const e = edges[ei]
			if (e === undefined) continue
			const target = e.leo !== null ? e.leo.target : e.parent
			const weight =
				e.leo !== null
					? e.leo.minSuffixCost
					: (minSuffixCost[(slotStateOffset[e.nextSlot] ?? 0) + e.parent.state] ?? INF_REPAIR_COST)
			let revList = revAdj.get(target.id)
			if (revList === undefined) {
				revList = []
				revAdj.set(target.id, revList)
			}
			revList.push({ child: g, edgeIdx: ei, weight })
			if (!nodes.has(target.id)) {
				nodes.set(target.id, target)
				bfsQueue.push(target)
			}
		}
	}

	if (!nodes.has(root.id)) {
		return { dist, bestEdge }
	}

	// 2. Reverse Dijkstra from `root` (immune to left-recursive GSS cycles and zero-weight edges)
	dist.set(root.id, 0)
	const heap = new UpwardMinHeap()
	heap.push(0, root.id)

	while (heap.size > 0) {
		const popped = heap.pop()
		if (popped === null) break
		const curDist = dist.get(popped.id) ?? INF_REPAIR_COST
		if (popped.cost > curDist) continue

		const targetNode = nodes.get(popped.id)
		if (targetNode === undefined) continue
		const incoming = revAdj.get(popped.id)
		if (incoming === undefined) continue

		for (let i = 0; i < incoming.length; i += 1) {
			const re = incoming[i]
			if (re === undefined) continue
			if (re.weight >= INF_REPAIR_COST) continue
			const cand = curDist + re.weight
			if (cand >= INF_REPAIR_COST) continue
			const prev = dist.get(re.child.id) ?? INF_REPAIR_COST
			if (cand < prev) {
				dist.set(re.child.id, cand)
				bestEdge.set(re.child.id, { edgeIdx: re.edgeIdx, target: targetNode })
				heap.push(cand, re.child.id)
			} else if (cand === prev) {
				const prevEdge = bestEdge.get(re.child.id)
				if (prevEdge === undefined || re.edgeIdx < prevEdge.edgeIdx) {
					bestEdge.set(re.child.id, { edgeIdx: re.edgeIdx, target: targetNode })
				}
			}
		}
	}

	return { dist, bestEdge }
}

/**
 * Iterative bottom-up calculation of `d_up(g)` over the live GSS reachable from `frontier` (§11.2).
 * Maps each reachable `GssNode.id` with a finite path to `root` to its exact minimum upward
 * completion cost. Handles left-recursive GSS cycles safely.
 */
export function computeUpwardCost(
	frontier: ReadonlyMap<KindId, readonly FrontierItem[]>,
	ir: CompiledIR,
	root: GssNode | null
): ReadonlyMap<number, number> {
	return computeUpwardCostTable(frontier, ir, root).dist
}

/**
 * Exact EOF completion heuristic `h_EOF(state)` (§11.2):
 * returns `0` if `liveState.accept !== null`, else
 * `min_{(slot, g) in frontier} (minSuffixCost[slotStateOffset[slot] + g.state] + d_up(g))`.
 */
export function computeEofHeuristic(liveState: LiveStateImpl, ir: CompiledIR): number {
	if (liveState.accept !== null) return 0
	const root = liveState.session.root
	if (root === null) return INF_REPAIR_COST

	const dUp = computeUpwardCost(liveState.frontier, ir, root)
	const minSuffixCost = ir.repair.minSuffixCost
	const slotStateOffset = ir.slotStateOffset
	let best = INF_REPAIR_COST

	for (const items of liveState.frontier.values()) {
		for (let i = 0; i < items.length; i += 1) {
			const it = items[i]
			if (it === undefined) continue
			const up = dUp.get(it.gss.id)
			if (up === undefined || up >= INF_REPAIR_COST) continue
			const suffix =
				minSuffixCost[(slotStateOffset[it.slot] ?? 0) + it.gss.state] ?? INF_REPAIR_COST
			if (suffix >= INF_REPAIR_COST) continue
			const total = suffix + up
			if (total < best) {
				best = total
			}
		}
	}

	return best
}

interface ExpandTask {
	readonly branchId: BranchId
	readonly startDot: number
	readonly localState: number
}

/**
 * Iteratively expands the remaining items of `(slot, localState)` using compile-time
 * `minRuleBranch` witness pointers, appending closing `KindId`s into `out`.
 * Returns `false` if expansion exceeds `maxInsertions` or encounters an unexpected cycle/invalid branch.
 */
function expandSlotSuffix(
	ir: CompiledIR,
	slot: SlotId,
	localState: number,
	maxInsertions: number,
	out: KindId[]
): boolean {
	if (ir.isEnd[slot] === 1) return true
	const branchId = ir.slotBranch[slot]
	const dot = ir.slotDot[slot]
	if (branchId === undefined || dot === undefined) return false

	const stack: ExpandTask[] = [{ branchId, startDot: dot, localState }]
	// Guard against zero-cost self-recursive witness cycles (e.g. user-configured insertCost === 0)
	const maxExpansions = maxInsertions * 64 + 256
	let expansions = 0

	while (stack.length > 0) {
		const task = stack.pop()
		if (task === undefined) break
		expansions += 1
		if (expansions > maxExpansions) return false

		const branch = ir.branches[task.branchId]
		if (branch === undefined) return false

		for (let i = task.startDot; i < branch.items.length; i += 1) {
			const item = branch.items[i]
			if (item === undefined) continue
			if (item.tag === "Tok") {
				if (out.length >= maxInsertions) return false
				out.push(item.kind)
			} else {
				const childLocalState =
					item.site < 0 ? 0 : (ir.transitions[item.site]?.[task.localState] ?? 0)
				const childRsId: RuleStateId = (ir.ruleStateOffset[item.rule] ?? 0) + childLocalState
				const winBranch = ir.repair.minRuleBranch[childRsId]
				if (winBranch === undefined || winBranch < 0) return false
				// Push remaining items of current branch first so child expands before them (LIFO)
				if (i + 1 < branch.items.length) {
					stack.push({
						branchId: task.branchId,
						startDot: i + 1,
						localState: task.localState
					})
				}
				stack.push({
					branchId: winBranch,
					startDot: 0,
					localState: childLocalState
				})
				break
			}
		}
	}

	return true
}

/**
 * Extracts the globally minimum-cost sequence of closing token `KindId`s from `liveState`
 * by picking the minimum-`h_EOF` frontier item (deterministic tie-break by `slot`, then `gss.id`)
 * and walking `minRuleBranch` + `bestEdge` pointers up to `root`.
 */
function extractEofWitness(
	liveState: LiveStateImpl,
	ir: CompiledIR,
	maxInsertions: number
): readonly KindId[] | null {
	const root = liveState.session.root
	if (root === null) return null

	const { dist, bestEdge } = computeUpwardCostTable(liveState.frontier, ir, root)
	const minSuffixCost = ir.repair.minSuffixCost
	const slotStateOffset = ir.slotStateOffset

	let bestCost = INF_REPAIR_COST
	let bestSlot = 0x7fffffff
	let bestGssId = 0x7fffffff
	let bestItem: FrontierItem | null = null

	for (const items of liveState.frontier.values()) {
		for (let i = 0; i < items.length; i += 1) {
			const it = items[i]
			if (it === undefined) continue
			const up = dist.get(it.gss.id)
			if (up === undefined || up >= INF_REPAIR_COST) continue
			const suffix =
				minSuffixCost[(slotStateOffset[it.slot] ?? 0) + it.gss.state] ?? INF_REPAIR_COST
			if (suffix >= INF_REPAIR_COST) continue
			const total = suffix + up
			if (
				total < bestCost ||
				(total === bestCost &&
					(it.slot < bestSlot || (it.slot === bestSlot && it.gss.id < bestGssId)))
			) {
				bestCost = total
				bestSlot = it.slot
				bestGssId = it.gss.id
				bestItem = it
			}
		}
	}

	if (bestItem === null) return null

	const witness: KindId[] = []
	if (!expandSlotSuffix(ir, bestItem.slot, bestItem.gss.state, maxInsertions, witness)) {
		return null
	}

	let cur: GssNode = bestItem.gss
	const visitedUp = new Set<number>()
	visitedUp.add(cur.id)

	while (cur !== root) {
		const edgeInfo = bestEdge.get(cur.id)
		if (edgeInfo === undefined) return null
		const e = cur.edges[edgeInfo.edgeIdx]
		if (e === undefined) return null

		if (e.leo !== null) {
			// Every compressed edge along a Leo link has `isEnd === 1` (0 closing tokens required)
			cur = e.leo.target
		} else {
			if (!expandSlotSuffix(ir, e.nextSlot, e.parent.state, maxInsertions, witness)) {
				return null
			}
			cur = e.parent
		}

		if (visitedUp.has(cur.id)) return null
		visitedUp.add(cur.id)
	}

	return witness
}

function makeInsertedEdit<K extends string>(
	ir: CompiledIR,
	liveImpl: LiveStateImpl,
	kindId: KindId,
	endOffset: number
): {
	readonly token: ReturnType<typeof createToken<K>>
	readonly diagnostic: Diagnostic<K>
} | null {
	const meta = ir.tokens.parseTokens[kindId]
	if (meta === undefined) return null
	const kind = recoverKind<K>(meta.name)
	const expected = computeExpected<K>(
		liveImpl.frontier,
		liveImpl.accept,
		liveImpl.session.root,
		liveImpl.pos,
		ir
	)
	const context = extractErrorContext(liveImpl.frontier, liveImpl.pos, liveImpl.tokens, ir)
	const token = createToken<K>(kind, { start: endOffset, end: endOffset }, "inserted", EMPTY_BYTES)
	const diagnostic: Diagnostic<K> = {
		_tag: "Inserted",
		kind,
		at: endOffset,
		expected,
		context
	}
	return { token, diagnostic }
}

/**
 * Zero-search exact EOF completion (§11.2): closes arbitrarily deep unclosed constructs
 * (e.g. 50 unclosed parentheses) in O(live GSS + inserted) time using compile-time
 * `minRuleBranch` / `minSuffixCost` witness pointers, feeding each synthetic `"inserted"`
 * token at `endOffset` into `state` until `state.canFinish === true`.
 */
export function completeEof<K extends string, T>(
	state: ParseState<K, T>,
	ir: CompiledIR,
	endOffset: number,
	maxEofInsertions = DEFAULT_MAX_EOF_INSERTIONS
): EofCompletionResult<K, T> | null {
	if (!state.alive) return null
	if (state.canFinish) {
		return { state, edits: [] }
	}
	const limit =
		Number.isFinite(maxEofInsertions) && maxEofInsertions >= 0
			? Math.floor(maxEofInsertions)
			: DEFAULT_MAX_EOF_INSERTIONS
	if (limit === 0) return null

	const startImpl = getInternalState(state)
	if (startImpl === null || startImpl.tag !== "Live") return null

	let curState = state
	let curImpl: LiveStateImpl = startImpl
	const edits: Diagnostic<K>[] = []

	// Phase 1: follow exact witness sequence extracted in one O(live GSS + inserted) pass
	const witness = extractEofWitness(curImpl, ir, limit)
	if (witness !== null) {
		for (let i = 0; i < witness.length; i += 1) {
			if (curState.canFinish) {
				return { state: curState, edits }
			}
			if (edits.length >= limit) return null
			const kindId = witness[i]
			if (kindId === undefined) break
			const built = makeInsertedEdit<K>(ir, curImpl, kindId, endOffset)
			if (built === null) break
			const nextState = curState.feed(built.token)
			const nextImpl = getInternalState(nextState)
			if (!nextState.alive || nextImpl === null || nextImpl.tag !== "Live") {
				// Witness stopped advancing; fall through cleanly to greedy minimum-h_EOF selection
				break
			}
			edits.push(built.diagnostic)
			curState = nextState
			curImpl = nextImpl
		}
		if (curState.canFinish) {
			return { state: curState, edits }
		}
	}

	// Phase 2: greedy minimum-(insertCost + h_EOF) expected-kind fallback for tricky edge cases
	// Probes candidates in recognize-only shadow mode (zero wasted SPPF nodes) and feeds only winner.
	const insertCost = ir.repair.insertCost
	while (!curState.canFinish && edits.length < limit) {
		const kinds = expectedKinds(curImpl.frontier)
		if (kinds.length === 0) return null

		const probeBase = createRecognizeShadow(curImpl)
		let bestScore = INF_REPAIR_COST
		let bestKind: KindId = -1

		for (let i = 0; i < kinds.length; i += 1) {
			const kId = kinds[i]
			if (kId === undefined) continue
			const probed = feedGllKindIds(probeBase, kId, null)
			if (probed.tag !== "Live") continue
			const h = computeEofHeuristic(probed, ir)
			const ic = insertCost[kId] ?? 2
			const score = h >= INF_REPAIR_COST ? INF_REPAIR_COST : ic + h
			if (score < bestScore || (score === bestScore && (bestKind < 0 || kId < bestKind))) {
				bestScore = score
				bestKind = kId
			}
		}

		if (bestKind < 0) return null
		const built = makeInsertedEdit<K>(ir, curImpl, bestKind, endOffset)
		if (built === null) return null
		const nextState = curState.feed(built.token)
		const nextImpl = getInternalState(nextState)
		if (!nextState.alive || nextImpl === null || nextImpl.tag !== "Live") return null
		edits.push(built.diagnostic)
		curState = nextState
		curImpl = nextImpl
	}

	return curState.canFinish ? { state: curState, edits } : null
}
