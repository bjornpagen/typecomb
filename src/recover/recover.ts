import { bitsetHas, type CompiledIR, type KindId } from "../compile/ir.ts"
import type { RecoveryOptions } from "../compile/types.ts"
import { computeExpected, expectedKinds, extractErrorContext } from "../engine/expected.ts"
import { createGllState } from "../engine/state.ts"
import { feedGllKindIds } from "../engine/step.ts"
import {
	type FrontierItem,
	getInternalState,
	type GssNode,
	type LiveStateImpl
} from "../engine/structures.ts"
import { assertNever, type Diagnostic, type ParseError, type Token } from "../errors.ts"
import { evaluateCst } from "../eval/cst.ts"
import type { ParseState } from "../grammar.ts"
import { recoverKind } from "../internal/erased.ts"
import type { LexResult, TokenSet, TriviaMode } from "../lex/types.ts"
import { createToken, EMPTY_BYTES } from "../lex/utf8.ts"
import type { RecoveryCstResult, RecoveryResult } from "../results.ts"
import { completeEof, computeEofHeuristic, createRecognizeShadow, INF_REPAIR_COST } from "./eof.ts"

const DEFAULT_MAX_COST_PER_SITE = 6
const DEFAULT_MAX_SITES = 20
const DEFAULT_MAX_REPAIR_STEPS = 2048
const DEFAULT_CONFIRM_TOKENS = 3
const DEFAULT_MAX_CANDIDATES_PER_SITE = 16
const DEFAULT_RANK_WINDOW = 64
const DEFAULT_MAX_EOF_INSERTIONS = 64

const MAX_SYNC_INSERTIONS = 8
const MAX_SYNC_INSERT_COST = 24
const MAX_SYNC_INSERT_STEPS = 256
const DENSE_BUCKET_LIMIT = 256

interface ResolvedRecoveryOptions<K extends string> {
	readonly maxCostPerSite: number
	readonly maxSites: number
	readonly maxRepairSteps: number
	readonly confirmTokens: number
	readonly maxCandidatesPerSite: number
	readonly rankWindow: number
	readonly syncDelimiters: readonly (readonly [K, K])[]
	readonly maxEofInsertions: number
}

function nonNegInt(v: number | undefined, fallback: number): number {
	if (v === undefined || !Number.isFinite(v) || v < 0) return fallback
	return Math.floor(v)
}

function posInt(v: number | undefined, fallback: number): number {
	if (v === undefined || !Number.isFinite(v) || v < 1) return fallback
	return Math.floor(v)
}

function resolveOptions<K extends string>(
	options?: RecoveryOptions<K>
): ResolvedRecoveryOptions<K> {
	return {
		maxCostPerSite: nonNegInt(options?.maxCostPerSite, DEFAULT_MAX_COST_PER_SITE),
		maxSites: nonNegInt(options?.maxSites, DEFAULT_MAX_SITES),
		maxRepairSteps: posInt(options?.maxRepairSteps, DEFAULT_MAX_REPAIR_STEPS),
		confirmTokens: nonNegInt(options?.confirmTokens, DEFAULT_CONFIRM_TOKENS),
		maxCandidatesPerSite: posInt(options?.maxCandidatesPerSite, DEFAULT_MAX_CANDIDATES_PER_SITE),
		rankWindow: nonNegInt(options?.rankWindow, DEFAULT_RANK_WINDOW),
		syncDelimiters: options?.syncDelimiters ?? [],
		maxEofInsertions: nonNegInt(options?.maxEofInsertions, DEFAULT_MAX_EOF_INSERTIONS)
	}
}

interface TokenStreamMeta {
	readonly kindIds: Int32Array
	readonly altKindIds: readonly (readonly KindId[] | null)[]
	readonly minReplaceCost: Int32Array
}

function computeReplaceCost(ir: CompiledIR, oldKind: KindId, newKind: KindId): number {
	const dc = ir.repair.deleteCost[oldKind] ?? 2
	const ic = ir.repair.insertCost[newKind] ?? 2
	const raw = dc + ic - 1
	const nonNeg = raw < 0 ? 0 : raw
	if ((ir.repair.avoidInsert[oldKind] ?? 0) === 0 && (ir.repair.avoidInsert[newKind] ?? 0) === 0) {
		return nonNeg < 3 ? nonNeg : 3
	}
	return nonNeg
}

function buildTokenStreamMeta<K extends string>(
	ir: CompiledIR,
	tokens: readonly Token<K>[]
): TokenStreamMeta {
	const n = tokens.length
	const kindToId = ir.tokens.kindToId
	const kindIds = new Int32Array(n)
	const altKindIds: (readonly KindId[] | null)[] = Array.from({ length: n }, () => null)

	for (let i = 0; i < n; i += 1) {
		const tok = tokens[i]
		if (tok === undefined) continue
		kindIds[i] = kindToId.get(tok.kind) ?? -1
		if (tok.altKinds !== undefined && tok.altKinds.length > 0) {
			const ids: KindId[] = []
			for (let j = 0; j < tok.altKinds.length; j += 1) {
				const kName = tok.altKinds[j]
				if (kName === undefined) continue
				const id = kindToId.get(kName)
				if (id !== undefined) ids.push(id)
			}
			altKindIds[i] = ids.length > 0 ? ids : null
		}
	}

	const numKinds = ir.numKinds
	const minReplaceCost = new Int32Array(numKinds).fill(INF_REPAIR_COST)
	if (numKinds > 1) {
		for (let oldK = 0; oldK < numKinds; oldK += 1) {
			let best = INF_REPAIR_COST
			for (let newK = 0; newK < numKinds; newK += 1) {
				if (newK === oldK) continue
				const rc = computeReplaceCost(ir, oldK, newK)
				if (rc < best) best = rc
			}
			minReplaceCost[oldK] = best
		}
	}

	return { kindIds, altKindIds, minReplaceCost }
}

function isTokenShiftable(
	frontier: ReadonlyMap<KindId, readonly FrontierItem[]>,
	kindId: KindId,
	altIds: readonly KindId[] | null
): boolean {
	if (altIds !== null) {
		for (let i = 0; i < altIds.length; i += 1) {
			const k = altIds[i]
			if (k !== undefined) {
				const items = frontier.get(k)
				if (items !== undefined && items.length > 0) return true
			}
		}
		return false
	}
	const items = frontier.get(kindId)
	return items !== undefined && items.length > 0
}

function tokenHasKind(kindId: KindId, altIds: readonly KindId[] | null, target: KindId): boolean {
	if (altIds !== null) {
		for (let i = 0; i < altIds.length; i += 1) {
			if (altIds[i] === target) return true
		}
		return false
	}
	return kindId === target
}

function computeMinShiftDist(
	frontier: ReadonlyMap<KindId, readonly FrontierItem[]>,
	ir: CompiledIR,
	kindId: KindId,
	altIds: readonly KindId[] | null
): number {
	const minDistToShift = ir.repair.minDistToShift
	const slotStateOffset = ir.slotStateOffset
	const numKinds = ir.numKinds
	let best = 255

	for (const items of frontier.values()) {
		for (let i = 0; i < items.length; i += 1) {
			const it = items[i]
			if (it === undefined) continue
			const rowBase = ((slotStateOffset[it.slot] ?? 0) + it.gss.state) * numKinds
			if (altIds !== null) {
				for (let j = 0; j < altIds.length; j += 1) {
					const k = altIds[j]
					if (k === undefined || k < 0 || k >= numKinds) continue
					const d = minDistToShift[rowBase + k] ?? 255
					if (d < best) {
						best = d
						if (best === 0) return 0
					}
				}
			} else if (kindId >= 0 && kindId < numKinds) {
				const d = minDistToShift[rowBase + kindId] ?? 255
				if (d < best) {
					best = d
					if (best === 0) return 0
				}
			}
		}
	}

	return best
}

function computeAdmissibleHeuristic(
	state: LiveStateImpl,
	index: number,
	n: number,
	meta: TokenStreamMeta,
	ir: CompiledIR
): number {
	if (index >= n) {
		return computeEofHeuristic(state, ir)
	}
	const kId = meta.kindIds[index] ?? -1
	const altIds = meta.altKindIds[index] ?? null
	if (isTokenShiftable(state.frontier, kId, altIds)) {
		return 0
	}
	const dc = ir.repair.deleteCost[kId] ?? 2
	const minRep = meta.minReplaceCost[kId] ?? INF_REPAIR_COST
	let h = dc < minRep ? dc : minRep
	if (h <= 0) return 0
	const shiftDist = computeMinShiftDist(state.frontier, ir, kId, altIds)
	return shiftDist < h ? shiftDist : h
}

function computeSkeletonSignature(
	state: LiveStateImpl,
	index: number,
	consecutiveShifts: number,
	eofH: number
): string {
	const pairs: number[] = []
	for (const items of state.frontier.values()) {
		for (let i = 0; i < items.length; i += 1) {
			const it = items[i]
			if (it === undefined) continue
			// `slot` uniquely determines `gss.rule` (`ir.slotRule[slot] === gss.rule`),
			// and `slot < 2^20`, `gss.state < 2^16`, so `slot * 65536 + state` is an exact integer key.
			pairs.push(it.slot * 65536 + it.gss.state)
		}
	}
	pairs.sort((a, b) => a - b)

	let h1 = 0x811c9dc5
	let h2 = 0x9e3779b9
	let prev = -1
	for (let i = 0; i < pairs.length; i += 1) {
		const p = pairs[i]
		if (p === undefined || p === prev) continue
		prev = p
		const lo = p & 0xffff
		const hi = Math.floor(p / 65536)
		h1 = Math.imul(h1 ^ lo, 0x01000193) >>> 0
		h1 = Math.imul(h1 ^ hi, 0x01000193) >>> 0
		h2 = Math.imul(h2 ^ hi, 0x85ebca6b) >>> 0
		h2 = Math.imul(h2 ^ lo, 0xc2b2ae35) >>> 0
	}
	const acceptBit = state.accept !== null ? 1 : 0
	return `${index}:${consecutiveShifts}:${acceptBit}:${eofH}:${h1}:${h2}`
}

// ---- Bucketed Priority Queue (exact O(1) integer buckets 0..maxCostPerSite) ----

interface BucketSlot<T> {
	readonly items: T[]
	head: number
}

class BucketQueue<T> {
	private readonly denseLen: number
	private readonly dense: (BucketSlot<T> | undefined)[]
	private readonly sparse = new Map<number, BucketSlot<T>>()
	private minF = INF_REPAIR_COST

	constructor(maxCost: number) {
		const cap = maxCost < DENSE_BUCKET_LIMIT ? maxCost : DENSE_BUCKET_LIMIT
		this.denseLen = cap + 1
		this.dense = Array.from({ length: this.denseLen }, () => undefined)
	}

	push(f: number, item: T): void {
		if (f < 0) return
		if (f < this.denseLen) {
			let slot = this.dense[f]
			if (slot === undefined) {
				slot = { items: [item], head: 0 }
				this.dense[f] = slot
			} else {
				slot.items.push(item)
			}
		} else {
			let slot = this.sparse.get(f)
			if (slot === undefined) {
				slot = { items: [item], head: 0 }
				this.sparse.set(f, slot)
			} else {
				slot.items.push(item)
			}
		}
		if (f < this.minF) {
			this.minF = f
		}
	}

	pop(maxF: number): { readonly f: number; readonly item: T } | null {
		while (this.minF <= maxF) {
			const f = this.minF
			if (f < this.denseLen) {
				const slot = this.dense[f]
				if (slot !== undefined && slot.head < slot.items.length) {
					const item = slot.items[slot.head++]
					if (item !== undefined) {
						return { f, item }
					}
				}
				this.minF = f + 1
				continue
			}

			// Sparse buckets (only reached when maxCostPerSite > DENSE_BUCKET_LIMIT)
			let bestSparse = INF_REPAIR_COST
			for (const [key, slot] of this.sparse) {
				if (slot.head < slot.items.length && key >= f && key <= maxF && key < bestSparse) {
					bestSparse = key
				}
			}
			if (bestSparse > maxF) {
				this.minF = maxF + 1
				return null
			}
			this.minF = bestSparse
			const slot = this.sparse.get(bestSparse)
			if (slot !== undefined && slot.head < slot.items.length) {
				const item = slot.items[slot.head++]
				if (item !== undefined) {
					return { f: bestSparse, item }
				}
			}
			this.minF = bestSparse + 1
		}
		return null
	}
}

// ---- A* Search Structures & CPCT+ Candidate Ranking ----

type RepairAction =
	| { readonly tag: "Insert"; readonly kind: KindId; readonly atIndex: number }
	| {
			readonly tag: "Replace"
			readonly kind: KindId
			readonly oldKind: KindId
			readonly atIndex: number
	  }
	| { readonly tag: "Delete"; readonly oldKind: KindId; readonly atIndex: number }
	| { readonly tag: "Shift"; readonly atIndex: number }

interface ActionNode {
	readonly action: RepairAction
	readonly prev: ActionNode | null
}

interface SearchNode {
	readonly state: LiveStateImpl
	readonly index: number
	readonly gCost: number
	readonly hCost: number
	readonly consecutiveShifts: number
	readonly editCount: number
	readonly avoidInsertCount: number
	readonly actions: ActionNode | null
}

interface GoalCandidate {
	readonly goalState: LiveStateImpl
	readonly goalIndex: number
	readonly editCount: number
	readonly avoidInsertCount: number
	readonly trimmedActions: readonly RepairAction[]
	readonly nonShiftEdits: readonly RepairAction[]
	forwardScore: number
}

interface SiteRepairResult<K extends string, T> {
	readonly state: ParseState<K, T>
	readonly index: number
	readonly edits: readonly Diagnostic<K>[]
}

function extractTrimmedActions(head: ActionNode | null): {
	readonly trimmedActions: readonly RepairAction[]
	readonly nonShiftEdits: readonly RepairAction[]
	readonly key: string
} {
	const reversed: RepairAction[] = []
	let cur = head
	while (cur !== null) {
		reversed.push(cur.action)
		cur = cur.prev
	}
	reversed.reverse()

	// Strip trailing confirmation Shift actions so only actions up to the final edit remain
	let lastEditIdx = reversed.length - 1
	while (lastEditIdx >= 0 && reversed[lastEditIdx]?.tag === "Shift") {
		lastEditIdx -= 1
	}

	const trimmedActions: RepairAction[] = []
	const nonShiftEdits: RepairAction[] = []
	const keyParts: string[] = []
	for (let i = 0; i <= lastEditIdx; i += 1) {
		const act = reversed[i]
		if (act === undefined) continue
		trimmedActions.push(act)
		switch (act.tag) {
			case "Insert":
				nonShiftEdits.push(act)
				keyParts.push(`I:${act.atIndex}:${act.kind}`)
				break
			case "Replace":
				nonShiftEdits.push(act)
				keyParts.push(`R:${act.atIndex}:${act.kind}`)
				break
			case "Delete":
				nonShiftEdits.push(act)
				keyParts.push(`D:${act.atIndex}:${act.oldKind}`)
				break
			case "Shift":
				keyParts.push(`S:${act.atIndex}`)
				break
			default:
				assertNever(act)
		}
	}

	return { trimmedActions, nonShiftEdits, key: keyParts.join("|") }
}

function actionTagOrder(action: RepairAction): number {
	switch (action.tag) {
		case "Insert":
			return 0
		case "Replace":
			return 1
		case "Delete":
			return 2
		case "Shift":
			return 3
		default:
			return assertNever(action)
	}
}

function actionKindId(action: RepairAction): number {
	switch (action.tag) {
		case "Insert":
			return action.kind
		case "Replace":
			return action.kind
		case "Delete":
			return action.oldKind
		case "Shift":
			return -1
		default:
			return assertNever(action)
	}
}

function compareActionLists(a: readonly RepairAction[], b: readonly RepairAction[]): number {
	const len = a.length < b.length ? a.length : b.length
	for (let i = 0; i < len; i += 1) {
		const ea = a[i]
		const eb = b[i]
		if (ea === undefined || eb === undefined) continue
		const rankDiff = actionTagOrder(ea) - actionTagOrder(eb)
		if (rankDiff !== 0) return rankDiff
		const kindDiff = actionKindId(ea) - actionKindId(eb)
		if (kindDiff !== 0) return kindDiff
		const idxDiff = ea.atIndex - eb.atIndex
		if (idxDiff !== 0) return idxDiff
	}
	return a.length - b.length
}

/**
 * Deterministic CPCT+ candidate comparison (§11.3 item 4):
 * 1. Furthest forward lookahead without error (CPCT+),
 * 2. Fewest `avoidInsert` synthetic tokens,
 * 3. Fewest total edits,
 * 4. Canonical lexicographic edit-sequence order (`Insert < Replace < Delete`, then `kindId`).
 */
function compareCandidates(a: GoalCandidate, b: GoalCandidate): number {
	if (a.forwardScore !== b.forwardScore) {
		return b.forwardScore - a.forwardScore
	}
	if (a.avoidInsertCount !== b.avoidInsertCount) {
		return a.avoidInsertCount - b.avoidInsertCount
	}
	if (a.editCount !== b.editCount) {
		return a.editCount - b.editCount
	}
	const editCmp = compareActionLists(a.nonShiftEdits, b.nonShiftEdits)
	if (editCmp !== 0) return editCmp
	return compareActionLists(a.trimmedActions, b.trimmedActions)
}

function scoreCandidateForward(
	candidate: GoalCandidate,
	errorSiteIndex: number,
	n: number,
	meta: TokenStreamMeta,
	rankWindow: number
): number {
	const horizon = errorSiteIndex + rankWindow < n ? errorSiteIndex + rankWindow : n
	let cur = candidate.goalState
	let idx = candidate.goalIndex

	if (idx > horizon) {
		return idx === n && cur.accept !== null ? n + 1 : horizon
	}

	while (idx < horizon) {
		const kId = meta.kindIds[idx] ?? -1
		const altIds = meta.altKindIds[idx] ?? null
		const next = feedGllKindIds(cur, kId, altIds)
		if (next.tag !== "Live") {
			return idx
		}
		cur = next
		idx += 1
	}

	return idx === n && cur.accept !== null ? n + 1 : idx
}

function replayActions<K extends string, T>(
	startState: ParseState<K, T>,
	errorSiteIndex: number,
	actions: readonly RepairAction[],
	tokens: readonly Token<K>[],
	endOffset: number,
	ir: CompiledIR
): SiteRepairResult<K, T> | null {
	let curState = startState
	let curIndex = errorSiteIndex
	const edits: Diagnostic<K>[] = []

	for (let i = 0; i < actions.length; i += 1) {
		const act = actions[i]
		if (act === undefined) continue
		const curImpl = getInternalState(curState)
		if (curImpl === null || curImpl.tag !== "Live") return null

		switch (act.tag) {
			case "Shift": {
				const tok = tokens[curIndex]
				if (tok === undefined) return null
				curState = curState.feed(tok)
				curIndex += 1
				break
			}
			case "Delete": {
				const tok = tokens[curIndex]
				if (tok === undefined) return null
				const expected = computeExpected<K>(
					curImpl.frontier,
					curImpl.accept,
					curImpl.session.root,
					curImpl.pos,
					ir
				)
				const context = extractErrorContext(curImpl.frontier, curImpl.pos, curImpl.tokens, ir)
				edits.push({
					_tag: "Deleted",
					token: tok,
					expected,
					context
				})
				curIndex += 1
				break
			}
			case "Insert": {
				const meta = ir.tokens.parseTokens[act.kind]
				if (meta === undefined) return null
				const kind = recoverKind<K>(meta.name)
				const atTok = tokens[curIndex]
				const at = atTok !== undefined ? atTok.span.start : endOffset
				const expected = computeExpected<K>(
					curImpl.frontier,
					curImpl.accept,
					curImpl.session.root,
					curImpl.pos,
					ir
				)
				const context = extractErrorContext(curImpl.frontier, curImpl.pos, curImpl.tokens, ir)
				const synthTok = createToken<K>(kind, { start: at, end: at }, "inserted", EMPTY_BYTES)
				curState = curState.feed(synthTok)
				edits.push({
					_tag: "Inserted",
					kind,
					at,
					expected,
					context
				})
				break
			}
			case "Replace": {
				const origTok = tokens[curIndex]
				const meta = ir.tokens.parseTokens[act.kind]
				if (origTok === undefined || meta === undefined) return null
				const by = recoverKind<K>(meta.name)
				const expected = computeExpected<K>(
					curImpl.frontier,
					curImpl.accept,
					curImpl.session.root,
					curImpl.pos,
					ir
				)
				const context = extractErrorContext(curImpl.frontier, curImpl.pos, curImpl.tokens, ir)
				const synthTok = createToken<K>(by, origTok.span, "replaced", EMPTY_BYTES)
				curState = curState.feed(synthTok)
				edits.push({
					_tag: "Replaced",
					token: origTok,
					by,
					expected,
					context
				})
				curIndex += 1
				break
			}
			default:
				assertNever(act)
		}

		if (!curState.alive) return null
	}

	return { state: curState, index: curIndex, edits }
}

/**
 * Bucketed A* + CPCT+ error repair search at a single error site (`errorSiteIndex < n`, §11.3).
 */
function repairAStar<K extends string, T>(
	startState: ParseState<K, T>,
	errorSiteIndex: number,
	tokens: readonly Token<K>[],
	meta: TokenStreamMeta,
	endOffset: number,
	ir: CompiledIR,
	opts: ResolvedRecoveryOptions<K>
): SiteRepairResult<K, T> | null {
	const startImpl = getInternalState(startState)
	if (startImpl === null || startImpl.tag !== "Live") return null

	const n = tokens.length
	const maxCost = opts.maxCostPerSite
	const maxSteps = opts.maxRepairSteps
	const confirmTokens = opts.confirmTokens
	const maxCandidates = opts.maxCandidatesPerSite
	const insertCost = ir.repair.insertCost
	const deleteCost = ir.repair.deleteCost
	const avoidInsert = ir.repair.avoidInsert

	const recStart = createRecognizeShadow(startImpl)
	const rootH = computeAdmissibleHeuristic(recStart, errorSiteIndex, n, meta, ir)
	if (rootH > maxCost) return null

	const queue = new BucketQueue<SearchNode>(maxCost)
	queue.push(rootH, {
		state: recStart,
		index: errorSiteIndex,
		gCost: 0,
		hCost: rootH,
		consecutiveShifts: 0,
		editCount: 0,
		avoidInsertCount: 0,
		actions: null
	})

	// Maps skeleton signature -> { minG, countAtMinG } to discard strictly worse gCost while
	// keeping tied min-cost branches alive for CPCT+ forward ranking.
	const seenSig = new Map<string, { minG: number; count: number }>()
	const candidates: GoalCandidate[] = []
	const seenCandKeys = new Set<string>()
	let bestGoalCost = -1
	let steps = 0

	const pushNode = (
		state: LiveStateImpl,
		index: number,
		gCost: number,
		consecutiveShifts: number,
		editCount: number,
		avoidInsertCount: number,
		actions: ActionNode | null
	): void => {
		const upper = bestGoalCost >= 0 ? bestGoalCost : maxCost
		if (gCost > upper) return
		const isGoal =
			editCount >= 1 &&
			(consecutiveShifts >= confirmTokens || (index === n && state.accept !== null))
		const hCost = isGoal ? 0 : computeAdmissibleHeuristic(state, index, n, meta, ir)
		const f = gCost + hCost
		if (f > upper) return
		queue.push(f, {
			state,
			index,
			gCost,
			hCost,
			consecutiveShifts,
			editCount,
			avoidInsertCount,
			actions
		})
	}

	while (steps < maxSteps) {
		const upper = bestGoalCost >= 0 ? bestGoalCost : maxCost
		const popped = queue.pop(upper)
		if (popped === null) break
		const node = popped.item
		steps += 1

		if (bestGoalCost >= 0 && popped.f > bestGoalCost) {
			break
		}
		if (recStart.session.capacityExceeded) {
			break
		}

		const isGoal =
			node.editCount >= 1 &&
			(node.consecutiveShifts >= confirmTokens || (node.index === n && node.state.accept !== null))

		if (isGoal) {
			if (bestGoalCost < 0) {
				bestGoalCost = node.gCost
			}
			if (node.gCost === bestGoalCost) {
				const extracted = extractTrimmedActions(node.actions)
				if (extracted.nonShiftEdits.length > 0 && !seenCandKeys.has(extracted.key)) {
					seenCandKeys.add(extracted.key)
					candidates.push({
						goalState: node.state,
						goalIndex: node.index,
						editCount: node.editCount,
						avoidInsertCount: node.avoidInsertCount,
						trimmedActions: extracted.trimmedActions,
						nonShiftEdits: extracted.nonShiftEdits,
						forwardScore: 0
					})
					if (candidates.length >= maxCandidates) {
						break
					}
				}
			}
			continue
		}

		// Live-GSS structural deduplication (§11.3 item 3)
		const sig = computeSkeletonSignature(
			node.state,
			node.index,
			node.consecutiveShifts,
			node.index === n ? node.hCost : 0
		)
		const prevSig = seenSig.get(sig)
		if (prevSig !== undefined) {
			if (node.gCost > prevSig.minG) {
				continue
			}
			if (node.gCost === prevSig.minG) {
				if (prevSig.count >= maxCandidates) {
					continue
				}
				prevSig.count += 1
			} else {
				prevSig.minG = node.gCost
				prevSig.count = 1
			}
		} else {
			seenSig.set(sig, { minG: node.gCost, count: 1 })
		}

		const curState = node.state
		const idx = node.index
		const g = node.gCost
		const curUpper = bestGoalCost >= 0 ? bestGoalCost : maxCost

		// 1. Shift (cost 0)
		if (idx < n) {
			const kId = meta.kindIds[idx] ?? -1
			const altIds = meta.altKindIds[idx] ?? null
			if (isTokenShiftable(curState.frontier, kId, altIds)) {
				const next = feedGllKindIds(curState, kId, altIds)
				if (next.tag === "Live") {
					pushNode(
						next,
						idx + 1,
						g,
						node.consecutiveShifts + 1,
						node.editCount,
						node.avoidInsertCount,
						{ action: { tag: "Shift", atIndex: idx }, prev: node.actions }
					)
				}
			}
		}

		// 2. Delete tok[idx] (enqueued before Insert so wide expected sets never starve Delete)
		if (idx < n) {
			const oldKind = meta.kindIds[idx] ?? -1
			const dc = deleteCost[oldKind] ?? 2
			if (g + dc <= curUpper) {
				pushNode(curState, idx + 1, g + dc, 0, node.editCount + 1, node.avoidInsertCount, {
					action: { tag: "Delete", oldKind, atIndex: idx },
					prev: node.actions
				})
			}
		}

		const expected = expectedKinds(curState.frontier)
		if (expected.length === 0) continue

		// 3. Insert x (pruning Insert directly after Delete when Replace is at least as cheap)
		const prevDeletedKind =
			node.consecutiveShifts === 0 && node.actions !== null && node.actions.action.tag === "Delete"
				? node.actions.action.oldKind
				: -1

		for (let i = 0; i < expected.length; i += 1) {
			const x = expected[i]
			if (x === undefined) continue
			const ic = insertCost[x] ?? 2
			if (g + ic > curUpper) continue
			if (prevDeletedKind >= 0) {
				const prevDc = deleteCost[prevDeletedKind] ?? 2
				if (computeReplaceCost(ir, prevDeletedKind, x) <= prevDc + ic) {
					continue
				}
			}
			const next = feedGllKindIds(curState, x, null)
			if (next.tag !== "Live") continue
			const avoidInc = (avoidInsert[x] ?? 0) !== 0 ? 1 : 0
			pushNode(next, idx, g + ic, 0, node.editCount + 1, node.avoidInsertCount + avoidInc, {
				action: { tag: "Insert", kind: x, atIndex: idx },
				prev: node.actions
			})
		}

		// 4. Replace tok[idx] -> x
		if (idx < n) {
			const oldKind = meta.kindIds[idx] ?? -1
			const altIds = meta.altKindIds[idx] ?? null
			for (let i = 0; i < expected.length; i += 1) {
				const x = expected[i]
				if (x === undefined) continue
				if (tokenHasKind(oldKind, altIds, x)) continue
				const rc = computeReplaceCost(ir, oldKind, x)
				if (g + rc > curUpper) continue
				const next = feedGllKindIds(curState, x, null)
				if (next.tag !== "Live") continue
				const avoidInc = (avoidInsert[x] ?? 0) !== 0 ? 1 : 0
				pushNode(next, idx + 1, g + rc, 0, node.editCount + 1, node.avoidInsertCount + avoidInc, {
					action: { tag: "Replace", kind: x, oldKind, atIndex: idx },
					prev: node.actions
				})
			}
		}
	}

	if (candidates.length === 0) return null

	// CPCT+ forward ranking across tied min-cost candidates (§11.3 item 4)
	let bestCandidate = candidates[0]
	if (bestCandidate === undefined) return null

	if (candidates.length > 1) {
		for (let i = 0; i < candidates.length; i += 1) {
			const c = candidates[i]
			if (c === undefined) continue
			c.forwardScore = scoreCandidateForward(c, errorSiteIndex, n, meta, opts.rankWindow)
		}
		for (let i = 1; i < candidates.length; i += 1) {
			const c = candidates[i]
			if (c !== undefined && compareCandidates(c, bestCandidate) < 0) {
				bestCandidate = c
			}
		}
	}

	return replayActions(
		startState,
		errorSiteIndex,
		bestCandidate.trimmedActions,
		tokens,
		endOffset,
		ir
	)
}

// ---- FOLLOW / Balanced-Bracket Synchronization Fallback (§11.3 item 5) ----

function survivesConfirm(
	state: LiveStateImpl,
	startIndex: number,
	n: number,
	meta: TokenStreamMeta,
	confirmTokens: number
): boolean {
	let cur = state
	let idx = startIndex
	let shifted = 0
	while (shifted < confirmTokens && idx < n) {
		const kId = meta.kindIds[idx] ?? -1
		const altIds = meta.altKindIds[idx] ?? null
		const next = feedGllKindIds(cur, kId, altIds)
		if (next.tag !== "Live") return false
		cur = next
		idx += 1
		shifted += 1
	}
	return shifted >= confirmTokens || (idx === n && cur.accept !== null)
}

function collectEnclosingFollowKinds(liveImpl: LiveStateImpl, ir: CompiledIR): ReadonlySet<KindId> {
	const followKinds = new Set<KindId>()
	const visited = new Set<number>()
	const queue: GssNode[] = []

	for (const items of liveImpl.frontier.values()) {
		for (let i = 0; i < items.length; i += 1) {
			const it = items[i]
			if (it === undefined) continue
			if (!visited.has(it.gss.id)) {
				visited.add(it.gss.id)
				queue.push(it.gss)
			}
		}
	}

	const words = ir.fast.bitsetWords
	const followRule = ir.fast.followRule
	const ruleStateOffset = ir.ruleStateOffset
	const numKinds = ir.numKinds

	let head = 0
	while (head < queue.length) {
		const g = queue[head++]
		if (g === undefined) continue
		const rsId = (ruleStateOffset[g.rule] ?? 0) + g.state
		const bitBase = rsId * words
		for (let k = 0; k < numKinds; k += 1) {
			if (bitsetHas(followRule, bitBase, k)) {
				followKinds.add(k)
			}
		}
		for (let i = 0; i < g.edges.length; i += 1) {
			const e = g.edges[i]
			if (e === undefined) continue
			const target = e.leo !== null ? e.leo.target : e.parent
			if (!visited.has(target.id)) {
				visited.add(target.id)
				queue.push(target)
			}
		}
	}

	return followKinds
}

interface SyncInsertNode {
	readonly state: LiveStateImpl
	readonly gCost: number
	readonly depth: number
	readonly kinds: readonly KindId[]
}

/**
 * Bounded insert-only A* finding a minimal closing token sequence from `baseState` so that
 * `tokens[syncIndex]` shifts cleanly and survives `confirmTokens` shifts (or EOF `canFinish`).
 */
function findMinimalCompletionToSync(
	baseState: LiveStateImpl,
	syncIndex: number,
	n: number,
	meta: TokenStreamMeta,
	ir: CompiledIR,
	confirmTokens: number
): readonly KindId[] | null {
	const targetKind = meta.kindIds[syncIndex] ?? -1
	const targetAlt = meta.altKindIds[syncIndex] ?? null
	const initH = computeMinShiftDist(baseState.frontier, ir, targetKind, targetAlt)
	if (initH >= 255 || initH > MAX_SYNC_INSERT_COST) return null

	const recBase = createRecognizeShadow(baseState)
	const queue = new BucketQueue<SyncInsertNode>(MAX_SYNC_INSERT_COST)
	queue.push(initH, { state: recBase, gCost: 0, depth: 0, kinds: [] })

	const seen = new Map<string, number>()
	const insertCost = ir.repair.insertCost
	let steps = 0

	while (steps < MAX_SYNC_INSERT_STEPS) {
		const popped = queue.pop(MAX_SYNC_INSERT_COST)
		if (popped === null) break
		const node = popped.item
		steps += 1

		if (node.depth > 0 && isTokenShiftable(node.state.frontier, targetKind, targetAlt)) {
			if (survivesConfirm(node.state, syncIndex, n, meta, confirmTokens)) {
				return node.kinds
			}
		}

		if (node.depth >= MAX_SYNC_INSERTIONS) continue

		const sig = computeSkeletonSignature(node.state, node.depth, 0, 0)
		const prevG = seen.get(sig)
		if (prevG !== undefined && node.gCost >= prevG) continue
		seen.set(sig, node.gCost)

		const expected = expectedKinds(node.state.frontier)
		for (let i = 0; i < expected.length; i += 1) {
			const x = expected[i]
			if (x === undefined) continue
			const ic = insertCost[x] ?? 2
			const nextG = node.gCost + ic
			if (nextG > MAX_SYNC_INSERT_COST) continue
			const nextState = feedGllKindIds(node.state, x, null)
			if (nextState.tag !== "Live") continue
			const nextH = isTokenShiftable(nextState.frontier, targetKind, targetAlt)
				? 0
				: computeMinShiftDist(nextState.frontier, ir, targetKind, targetAlt)
			if (nextH >= 255 || nextG + nextH > MAX_SYNC_INSERT_COST) continue
			queue.push(nextG + nextH, {
				state: nextState,
				gCost: nextG,
				depth: node.depth + 1,
				kinds: [...node.kinds, x]
			})
		}
	}

	return null
}

function lookupOpenDelimiter(
	kindId: KindId,
	altIds: readonly KindId[] | null,
	openToClose: ReadonlyMap<KindId, KindId>
): KindId | undefined {
	if (altIds !== null) {
		for (let i = 0; i < altIds.length; i += 1) {
			const k = altIds[i]
			if (k === undefined) continue
			const close = openToClose.get(k)
			if (close !== undefined) return close
		}
		return undefined
	}
	return openToClose.get(kindId)
}

function isTokenInKindSet(
	kindId: KindId,
	altIds: readonly KindId[] | null,
	set: ReadonlySet<KindId>
): boolean {
	if (altIds !== null) {
		for (let i = 0; i < altIds.length; i += 1) {
			const k = altIds[i]
			if (k !== undefined && set.has(k)) return true
		}
		return false
	}
	return set.has(kindId)
}

function buildDeletedDiagnostics<K extends string>(
	startImpl: LiveStateImpl,
	tokens: readonly Token<K>[],
	fromIndex: number,
	toIndexExclusive: number,
	ir: CompiledIR
): Diagnostic<K>[] {
	const expected = computeExpected<K>(
		startImpl.frontier,
		startImpl.accept,
		startImpl.session.root,
		startImpl.pos,
		ir
	)
	const context = extractErrorContext(startImpl.frontier, startImpl.pos, startImpl.tokens, ir)
	const edits: Diagnostic<K>[] = []
	for (let i = fromIndex; i < toIndexExclusive; i += 1) {
		const tok = tokens[i]
		if (tok === undefined) continue
		edits.push({
			_tag: "Deleted",
			token: tok,
			expected,
			context
		})
	}
	return edits
}

function scanSyncPoint<K extends string, T>(
	startState: ParseState<K, T>,
	startImpl: LiveStateImpl,
	errorSiteIndex: number,
	tokens: readonly Token<K>[],
	meta: TokenStreamMeta,
	ir: CompiledIR,
	opts: ResolvedRecoveryOptions<K>,
	followKinds: ReadonlySet<KindId>,
	openToClose: ReadonlyMap<KindId, KindId>,
	closeSet: ReadonlySet<KindId>,
	useDelimiters: boolean
): { readonly result: SiteRepairResult<K, T> | null; readonly unbalanced: boolean } {
	const n = tokens.length
	const delimStack: KindId[] = []
	const recStart = createRecognizeShadow(startImpl)

	for (let k = errorSiteIndex; k < n; k += 1) {
		const kId = meta.kindIds[k] ?? -1
		const altIds = meta.altKindIds[k] ?? null

		// Only attempt synchronization past errorSiteIndex when not nested inside skipped delimiters
		if (k > errorSiteIndex && delimStack.length === 0) {
			// Case A: tok[k] is directly shiftable from startState and confirms cleanly
			if (isTokenShiftable(startImpl.frontier, kId, altIds)) {
				if (survivesConfirm(recStart, k, n, meta, opts.confirmTokens)) {
					const edits = buildDeletedDiagnostics(startImpl, tokens, errorSiteIndex, k, ir)
					return { result: { state: startState, index: k, edits }, unbalanced: false }
				}
			}

			// Case B: tok[k] is in FOLLOW of an enclosing GSS construct (or a closing sync delimiter)
			if (isTokenInKindSet(kId, altIds, followKinds) || isTokenInKindSet(kId, altIds, closeSet)) {
				const closeSeq = findMinimalCompletionToSync(startImpl, k, n, meta, ir, opts.confirmTokens)
				if (closeSeq !== null) {
					const edits = buildDeletedDiagnostics(startImpl, tokens, errorSiteIndex, k, ir)
					const atTok = tokens[k]
					const at = atTok !== undefined ? atTok.span.start : 0
					let curState = startState
					let ok = true
					for (let j = 0; j < closeSeq.length; j += 1) {
						const insKindId = closeSeq[j]
						if (insKindId === undefined) continue
						const curImpl = getInternalState(curState)
						const tokMeta = ir.tokens.parseTokens[insKindId]
						if (curImpl === null || curImpl.tag !== "Live" || tokMeta === undefined) {
							ok = false
							break
						}
						const kind = recoverKind<K>(tokMeta.name)
						const expected = computeExpected<K>(
							curImpl.frontier,
							curImpl.accept,
							curImpl.session.root,
							curImpl.pos,
							ir
						)
						const context = extractErrorContext(curImpl.frontier, curImpl.pos, curImpl.tokens, ir)
						const synthTok = createToken<K>(kind, { start: at, end: at }, "inserted", EMPTY_BYTES)
						curState = curState.feed(synthTok)
						if (!curState.alive) {
							ok = false
							break
						}
						edits.push({
							_tag: "Inserted",
							kind,
							at,
							expected,
							context
						})
					}
					if (ok) {
						return { result: { state: curState, index: k, edits }, unbalanced: false }
					}
				}
			}
		}

		// Delete tok[k] and update balanced-delimiter stack when active
		if (useDelimiters && openToClose.size > 0) {
			const topClose = delimStack.length > 0 ? delimStack[delimStack.length - 1] : undefined
			if (topClose !== undefined && tokenHasKind(kId, altIds, topClose)) {
				delimStack.pop()
			} else {
				const closeKind = lookupOpenDelimiter(kId, altIds, openToClose)
				if (closeKind !== undefined) {
					delimStack.push(closeKind)
				}
			}
		}
	}

	return { result: null, unbalanced: delimStack.length > 0 }
}

/**
 * `FOLLOW` / balanced-delimiter synchronization fallback (§11.3 item 5).
 */
function syncFallback<K extends string, T>(
	startState: ParseState<K, T>,
	errorSiteIndex: number,
	tokens: readonly Token<K>[],
	meta: TokenStreamMeta,
	endOffset: number,
	ir: CompiledIR,
	opts: ResolvedRecoveryOptions<K>
): SiteRepairResult<K, T> | null {
	const startImpl = getInternalState(startState)
	if (startImpl === null || startImpl.tag !== "Live") return null

	const kindToId = ir.tokens.kindToId
	const openToClose = new Map<KindId, KindId>()
	const closeSet = new Set<KindId>()
	for (let i = 0; i < opts.syncDelimiters.length; i += 1) {
		const pair = opts.syncDelimiters[i]
		if (pair === undefined) continue
		const openId = kindToId.get(pair[0])
		const closeId = kindToId.get(pair[1])
		if (openId !== undefined && closeId !== undefined) {
			openToClose.set(openId, closeId)
			closeSet.add(closeId)
		}
	}

	const followKinds = collectEnclosingFollowKinds(startImpl, ir)

	// Pass 1: respect balanced syncDelimiters pairs
	const pass1 = scanSyncPoint(
		startState,
		startImpl,
		errorSiteIndex,
		tokens,
		meta,
		ir,
		opts,
		followKinds,
		openToClose,
		closeSet,
		true
	)
	if (pass1.result !== null) return pass1.result

	// Pass 2: if an unmatched opening delimiter blocked interior sync points, retry without balance
	if (pass1.unbalanced) {
		const pass2 = scanSyncPoint(
			startState,
			startImpl,
			errorSiteIndex,
			tokens,
			meta,
			ir,
			opts,
			followKinds,
			openToClose,
			closeSet,
			false
		)
		if (pass2.result !== null) return pass2.result
	}

	// Case C: skip remaining garbage through EOF and close via exact EOF completion
	// (only when some valid prefix was already parsed or the grammar accepts empty input,
	// so completely unparseable garbage inputs reject rather than fabricating a whole document)
	if (startState.position === 0 && !startState.canFinish) {
		return null
	}
	const n = tokens.length
	const deletedTail = buildDeletedDiagnostics(startImpl, tokens, errorSiteIndex, n, ir)
	if (startState.canFinish) {
		return { state: startState, index: n, edits: deletedTail }
	}
	const eofCompleted = completeEof(startState, ir, endOffset, opts.maxEofInsertions)
	if (eofCompleted !== null) {
		const edits: Diagnostic<K>[] = [...deletedTail]
		for (let i = 0; i < eofCompleted.edits.length; i += 1) {
			const e = eofCompleted.edits[i]
			if (e !== undefined) edits.push(e)
		}
		return { state: eofCompleted.state, index: n, edits }
	}

	return null
}

// ---- Shared Recovery Driver Loop (§11.3) ----

type DriverOutcome<K extends string, T> =
	| {
			readonly tag: "Finished"
			readonly state: ParseState<K, T>
			readonly diagnostics: readonly Diagnostic<K>[]
	  }
	| {
			readonly tag: "Rejected"
			readonly error: ParseError<K>
			readonly diagnostics: readonly Diagnostic<K>[]
	  }

function extractRejectionError<K extends string, T>(
	state: ParseState<K, T>,
	endOffset: number
): ParseError<K> {
	const res = state.finish(endOffset)
	if (res._tag === "Rejected") {
		return res.error
	}
	return { _tag: "CapacityExceeded" }
}

function runRecoveryDriver<K extends string, T, SK extends string>(
	ir: CompiledIR,
	entry: string,
	lexed: LexResult<K, SK>,
	endOffset: number,
	opts: ResolvedRecoveryOptions<K>
): DriverOutcome<K, T> {
	const diagnostics: Diagnostic<K>[] = []
	for (let idx = 0; idx < lexed.invalid.length; idx += 1) {
		const span = lexed.invalid[idx]
		if (span !== undefined) {
			diagnostics.push({ _tag: "InvalidCharacters", span })
		}
	}

	const tokens = lexed.tokens
	const n = tokens.length
	let meta: TokenStreamMeta | null = null
	let state = createGllState<K, T>(ir, entry, true)
	let i = 0
	let sites = 0

	while (true) {
		if (i >= n) {
			if (state.canFinish) {
				return { tag: "Finished", state, diagnostics }
			}
			const eofRes = completeEof(state, ir, endOffset, opts.maxEofInsertions)
			if (eofRes === null) {
				return { tag: "Rejected", error: extractRejectionError(state, endOffset), diagnostics }
			}
			state = eofRes.state
			for (let j = 0; j < eofRes.edits.length; j += 1) {
				const edit = eofRes.edits[j]
				if (edit !== undefined) diagnostics.push(edit)
			}
			return { tag: "Finished", state, diagnostics }
		}

		const tok = tokens[i]
		if (tok === undefined) {
			i = n
			continue
		}

		const next = state.feed(tok)
		if (next.alive) {
			state = next
			i += 1
			continue
		}

		const nextImpl = getInternalState(next)
		if (
			nextImpl !== null &&
			nextImpl.tag === "Dead" &&
			nextImpl.failure._tag === "CapacityExceeded"
		) {
			return { tag: "Rejected", error: { _tag: "CapacityExceeded" }, diagnostics }
		}

		if (sites >= opts.maxSites) {
			return { tag: "Rejected", error: extractRejectionError(next, endOffset), diagnostics }
		}
		sites += 1

		if (meta === null) {
			meta = buildTokenStreamMeta(ir, tokens)
		}

		const repaired =
			repairAStar(state, i, tokens, meta, endOffset, ir, opts) ??
			syncFallback(state, i, tokens, meta, endOffset, ir, opts)

		if (repaired === null) {
			return { tag: "Rejected", error: extractRejectionError(next, endOffset), diagnostics }
		}

		state = repaired.state
		i = repaired.index
		for (let j = 0; j < repaired.edits.length; j += 1) {
			const edit = repaired.edits[j]
			if (edit !== undefined) diagnostics.push(edit)
		}
	}
}

/**
 * Error-recovering parse using zero-search exact EOF completion (§11.2) and
 * bucketed A* + CPCT+ forward ranking + FOLLOW/bracket sync fallback (§11.3).
 */
export function parseRecovering<K extends string, T, SK extends string = string>(
	ir: CompiledIR,
	tokens: Pick<TokenSet<K, SK>, "lex">,
	entry: string,
	input: Uint8Array,
	options?: RecoveryOptions<K>
): RecoveryResult<K, T> {
	const opts = resolveOptions(options)
	const lexed = tokens.lex(input)
	const endOffset = input.length

	const outcome = runRecoveryDriver<K, T, SK>(ir, entry, lexed, endOffset, opts)
	if (outcome.tag === "Rejected") {
		return { _tag: "Rejected", error: outcome.error, diagnostics: outcome.diagnostics }
	}

	const result = outcome.state.finish(endOffset)
	const diagnostics = outcome.diagnostics
	switch (result._tag) {
		case "Parsed":
			if (diagnostics.length === 0) {
				return { _tag: "Parsed", value: result.value, span: result.span }
			}
			return {
				_tag: "Recovered",
				value: result.value,
				span: result.span,
				diagnostics
			}
		case "Ambiguous":
			return { _tag: "Ambiguous", ambiguity: result.ambiguity, diagnostics }
		case "Rejected":
			return { _tag: "Rejected", error: result.error, diagnostics }
		default:
			return assertNever(result)
	}
}

/**
 * Error-recovering lossless Red-Green CST parse (§9.5, §11.3).
 * Guarantees G11 (`cst.toBytes()` equals `input` byte-for-byte) even across deleted tokens,
 * inserted/replaced synthetic tokens, trivia, and invalid UTF-8 byte spans.
 */
export function parseRecoveringCst<K extends string, T, SK extends string = string>(
	ir: CompiledIR,
	tokens: TokenSet<K, SK>,
	entry: string,
	input: Uint8Array,
	options?: RecoveryOptions<K> & { readonly trivia?: TriviaMode }
): RecoveryCstResult<K, T, SK> {
	const opts = resolveOptions(options)
	const triviaMode: TriviaMode = options?.trivia ?? "roslyn"
	const lexed = tokens.lex(input, { trivia: triviaMode })
	const endOffset = input.length

	const outcome = runRecoveryDriver<K, T, SK>(ir, entry, lexed, endOffset, opts)
	if (outcome.tag === "Rejected") {
		return { _tag: "Rejected", error: outcome.error, diagnostics: outcome.diagnostics }
	}

	const diagnostics = outcome.diagnostics
	const finalImpl = getInternalState(outcome.state)
	if (
		finalImpl === null ||
		finalImpl.tag !== "Live" ||
		finalImpl.accept === null ||
		finalImpl.tokens === null
	) {
		return {
			_tag: "Rejected",
			error: extractRejectionError(outcome.state, endOffset),
			diagnostics
		}
	}

	const parsedTokens = finalImpl.tokens.toArray()
	const cstRes = evaluateCst<K, T, SK>(
		ir,
		finalImpl.accept,
		input,
		parsedTokens,
		lexed,
		diagnostics
	)

	switch (cstRes._tag) {
		case "Parsed":
			if (diagnostics.length === 0) {
				return {
					_tag: "Parsed",
					value: cstRes.value,
					cst: cstRes.cst,
					span: cstRes.span
				}
			}
			return {
				_tag: "Recovered",
				value: cstRes.value,
				cst: cstRes.cst,
				span: cstRes.span,
				diagnostics
			}
		case "Ambiguous":
			return { _tag: "Ambiguous", ambiguity: cstRes.ambiguity, diagnostics }
		case "Rejected":
			return { _tag: "Rejected", error: cstRes.error, diagnostics }
		default:
			return assertNever(cstRes)
	}
}
