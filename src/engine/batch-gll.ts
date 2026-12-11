import type { CompiledIR, KindId, RuleId, SlotId } from "../compile/ir.ts"
import type { Token } from "../errors.ts"
import {
	ARENA_ALT_LEO,
	ARENA_ALT_NONE,
	ARENA_ALT_PACKED,
	ARENA_SPPF_INTER,
	ARENA_SPPF_LEAF,
	ARENA_SPPF_NONTERM,
	type BatchArenaView,
	evaluateArena
} from "../eval/evaluate.ts"
import { Int3Set } from "../internal/smi-set.ts"
import { TESTING_CONFIG } from "../internal/testing.ts"
import { createToken } from "../lex/utf8.ts"
import type { ParseResult } from "../results.ts"
import { buildExactParseError } from "./fast.ts"
import { MAX_NODE_ID } from "./structures.ts"

const WORK_DESC = 0
const WORK_COMPLETE = 1
const WORK_LEO = 2

function hash2(a: number, b: number): number {
	let h = Math.imul(a ^ 0x9e3779b9, 0x85ebca6b)
	h = Math.imul(h ^ b, 0xc2b2ae35)
	return (h ^ (h >>> 16)) | 0
}

/** Generation-stamped flat 2-int -> int map `(gssIdx, slot) -> sppfIdx` (zero HeapNumber, O(1) clear). */
class Int2Map {
	private mask: number
	private size = 0
	private gen = 1
	private k0: Int32Array
	private k1: Int32Array
	private vals: Int32Array
	private stamp: Int32Array

	constructor(initialCap = 64) {
		let cap = 16
		while (cap < initialCap) cap <<= 1
		this.mask = cap - 1
		this.k0 = new Int32Array(cap)
		this.k1 = new Int32Array(cap)
		this.vals = new Int32Array(cap)
		this.stamp = new Int32Array(cap)
	}

	clear(): void {
		this.size = 0
		this.gen += 1
		if (this.gen === 0x7fffffff) {
			this.stamp.fill(0)
			this.gen = 1
		}
	}

	get(a: number, b: number): number {
		const mask = this.mask
		const gen = this.gen
		const k0 = this.k0
		const k1 = this.k1
		const stamp = this.stamp
		let idx = hash2(a, b) & mask
		while (true) {
			if (stamp[idx] !== gen) return -1
			if (k0[idx] === a && k1[idx] === b) return this.vals[idx] ?? -1
			idx = (idx + 1) & mask
		}
	}

	set(a: number, b: number, val: number): void {
		if ((this.size + 1) * 10 >= (this.mask + 1) * 7) {
			this.grow()
		}
		const mask = this.mask
		const gen = this.gen
		const k0 = this.k0
		const k1 = this.k1
		const vals = this.vals
		const stamp = this.stamp
		let idx = hash2(a, b) & mask
		while (true) {
			if (stamp[idx] !== gen) {
				stamp[idx] = gen
				k0[idx] = a
				k1[idx] = b
				vals[idx] = val
				this.size += 1
				return
			}
			if (k0[idx] === a && k1[idx] === b) {
				vals[idx] = val
				return
			}
			idx = (idx + 1) & mask
		}
	}

	private grow(): void {
		const oldCap = this.mask + 1
		const newCap = oldCap << 1
		const oldK0 = this.k0
		const oldK1 = this.k1
		const oldVals = this.vals
		const oldStamp = this.stamp
		const oldGen = this.gen
		this.mask = newCap - 1
		this.k0 = new Int32Array(newCap)
		this.k1 = new Int32Array(newCap)
		this.vals = new Int32Array(newCap)
		this.stamp = new Int32Array(newCap)
		this.gen = 1
		this.size = 0
		for (let i = 0; i < oldCap; i += 1) {
			if (oldStamp[i] === oldGen) {
				this.set(oldK0[i] ?? 0, oldK1[i] ?? 0, oldVals[i] ?? 0)
			}
		}
	}
}

function growInt32(arr: Int32Array, newCap: number, fillVal?: number): Int32Array {
	const next = new Int32Array(newCap)
	if (fillVal !== undefined) next.fill(fillVal, arr.length)
	next.set(arr)
	return next
}

function growUint8(arr: Uint8Array, newCap: number): Uint8Array {
	const next = new Uint8Array(newCap)
	next.set(arr)
	return next
}

/**
 * Tier 2 Batch Lookahead-Filtered Arena GLL Runner (§7.2).
 * Scoped to one `parseTokensBatch` or `recognizeBatch` invocation; flat `Int32Array` SoA arenas
 * never escape to callers.
 */
class BatchGllEngine {
	private readonly ir: CompiledIR
	private readonly buildForest: boolean
	private readonly entryRule: RuleId
	private readonly laCount: number

	// GSS Arena
	private gssCap = 128
	private gssCount = 0
	gssRule: Int32Array
	gssState: Int32Array
	gssStart: Int32Array
	private gssEdgeHead: Int32Array
	private gssEdgeTail: Int32Array
	private gssEdgeCount: Int32Array
	private poppedStamp: Int32Array
	private poppedSppf: Int32Array

	// GSS Edge Arena
	private edgeCap = 256
	private edgeCount = 0
	private edgeNextSlot: Int32Array
	private edgeLeft: Int32Array
	private edgeParent: Int32Array
	private edgeNextOnGss: Int32Array
	private edgeLeoTarget: Int32Array
	private edgeLeoChain: Int32Array

	// Leo Frame Arena
	private leoCap = 64
	private leoCount = 0
	leoBranch: Int32Array
	leoLeft: Int32Array
	leoGss: Int32Array
	leoNext: Int32Array

	// SPPF Arena (inline first alternative!)
	private sppfCap = 256
	private sppfCount = 0
	sppfKind: Uint8Array
	sppfGssOrPos: Int32Array
	sppfSlotOrKind: Int32Array
	sppfEnd: Int32Array
	sppfAltTag0: Uint8Array
	sppfBranchOrChain0: Int32Array
	sppfLeft0: Int32Array
	sppfRightOrTail0: Int32Array
	sppfExtraHead: Int32Array
	private sppfExtraTail: Int32Array
	readonly narrowedLeaves = new Map<number, Token<string>>()

	// Extra Alt Arena (only populated on ambiguity!)
	private altCap = 16
	private altCount = 0
	altTag: Uint8Array
	altBranchOrChain: Int32Array
	altLeft: Int32Array
	altRightOrTail: Int32Array
	altNext: Int32Array

	// Generation-stamped per-step scratchpads
	private stepGen = 0
	private readonly gssHereStamp: Int32Array
	private readonly gssHereIdx: Int32Array
	private readonly seen = new Int3Set(128)
	private readonly interHere = new Int2Map(64)

	// Parallel typed-array FIFO worklist
	private workCap = 256
	private workHead = 0
	private workTail = 0
	private workTag: Uint8Array
	private workA: Int32Array
	private workB: Int32Array
	private workC: Int32Array
	private workD: Int32Array

	// Double-buffered frontier shift arrays
	private shiftCap = 128
	private curShiftCount = 0
	private curShiftSlot: Int32Array
	private curShiftLeft: Int32Array
	private curShiftGss: Int32Array
	private curShiftKind: Int32Array

	private nextShiftCap = 128
	private nextShiftCount = 0
	private nextShiftSlot: Int32Array
	private nextShiftLeft: Int32Array
	private nextShiftGss: Int32Array
	private nextShiftKind: Int32Array

	// Step state
	private rootGss = -1
	private curPos = 0
	private laKind = -1
	private laAltKinds: readonly KindId[] | null = null
	acceptNode = -1
	capacityExceeded = false

	constructor(ir: CompiledIR, entryRule: RuleId, buildForest: boolean) {
		this.ir = ir
		this.entryRule = entryRule
		this.buildForest = buildForest
		this.laCount = ir.numKinds + 1

		this.gssRule = new Int32Array(this.gssCap)
		this.gssState = new Int32Array(this.gssCap)
		this.gssStart = new Int32Array(this.gssCap)
		this.gssEdgeHead = new Int32Array(this.gssCap).fill(-1)
		this.gssEdgeTail = new Int32Array(this.gssCap).fill(-1)
		this.gssEdgeCount = new Int32Array(this.gssCap)
		this.poppedStamp = new Int32Array(this.gssCap)
		this.poppedSppf = new Int32Array(this.gssCap)

		this.edgeNextSlot = new Int32Array(this.edgeCap)
		this.edgeLeft = new Int32Array(this.edgeCap)
		this.edgeParent = new Int32Array(this.edgeCap)
		this.edgeNextOnGss = new Int32Array(this.edgeCap).fill(-1)
		this.edgeLeoTarget = new Int32Array(this.edgeCap).fill(-1)
		this.edgeLeoChain = new Int32Array(this.edgeCap).fill(-1)

		this.leoBranch = new Int32Array(buildForest ? this.leoCap : 1)
		this.leoLeft = new Int32Array(buildForest ? this.leoCap : 1)
		this.leoGss = new Int32Array(buildForest ? this.leoCap : 1)
		this.leoNext = new Int32Array(buildForest ? this.leoCap : 1)

		this.sppfKind = new Uint8Array(this.sppfCap)
		this.sppfGssOrPos = new Int32Array(this.sppfCap)
		this.sppfSlotOrKind = new Int32Array(this.sppfCap)
		this.sppfEnd = new Int32Array(this.sppfCap)
		this.sppfAltTag0 = new Uint8Array(this.sppfCap)
		this.sppfBranchOrChain0 = new Int32Array(this.sppfCap)
		this.sppfLeft0 = new Int32Array(this.sppfCap)
		this.sppfRightOrTail0 = new Int32Array(this.sppfCap)
		this.sppfExtraHead = new Int32Array(this.sppfCap).fill(-1)
		this.sppfExtraTail = new Int32Array(this.sppfCap).fill(-1)

		this.altTag = new Uint8Array(this.altCap)
		this.altBranchOrChain = new Int32Array(this.altCap)
		this.altLeft = new Int32Array(this.altCap)
		this.altRightOrTail = new Int32Array(this.altCap)
		this.altNext = new Int32Array(this.altCap).fill(-1)

		this.gssHereStamp = new Int32Array(ir.totalRuleStates)
		this.gssHereIdx = new Int32Array(ir.totalRuleStates)

		this.workTag = new Uint8Array(this.workCap)
		this.workA = new Int32Array(this.workCap)
		this.workB = new Int32Array(this.workCap)
		this.workC = new Int32Array(this.workCap)
		this.workD = new Int32Array(this.workCap)

		this.curShiftSlot = new Int32Array(this.shiftCap)
		this.curShiftLeft = new Int32Array(this.shiftCap)
		this.curShiftGss = new Int32Array(this.shiftCap)
		this.curShiftKind = new Int32Array(this.shiftCap)

		this.nextShiftSlot = new Int32Array(this.nextShiftCap)
		this.nextShiftLeft = new Int32Array(this.nextShiftCap)
		this.nextShiftGss = new Int32Array(this.nextShiftCap)
		this.nextShiftKind = new Int32Array(this.nextShiftCap)
	}

	asArenaView(): BatchArenaView {
		return {
			sppfKind: this.sppfKind,
			sppfGssOrPos: this.sppfGssOrPos,
			sppfSlotOrKind: this.sppfSlotOrKind,
			sppfEnd: this.sppfEnd,
			sppfAltTag0: this.sppfAltTag0,
			sppfBranchOrChain0: this.sppfBranchOrChain0,
			sppfLeft0: this.sppfLeft0,
			sppfRightOrTail0: this.sppfRightOrTail0,
			sppfExtraHead: this.sppfExtraHead,
			altTag: this.altTag,
			altBranchOrChain: this.altBranchOrChain,
			altLeft: this.altLeft,
			altRightOrTail: this.altRightOrTail,
			altNext: this.altNext,
			gssRule: this.gssRule,
			gssState: this.gssState,
			gssStart: this.gssStart,
			leoBranch: this.leoBranch,
			leoLeft: this.leoLeft,
			leoGss: this.leoGss,
			leoNext: this.leoNext,
			narrowedLeaves: this.narrowedLeaves
		}
	}

	private allocGss(rule: RuleId, state: number, startPos: number): number {
		const idx = this.gssCount
		if (idx >= MAX_NODE_ID) {
			this.capacityExceeded = true
			return 0
		}
		if (idx === this.gssCap) {
			const nc = this.gssCap << 1
			this.gssRule = growInt32(this.gssRule, nc)
			this.gssState = growInt32(this.gssState, nc)
			this.gssStart = growInt32(this.gssStart, nc)
			this.gssEdgeHead = growInt32(this.gssEdgeHead, nc, -1)
			this.gssEdgeTail = growInt32(this.gssEdgeTail, nc, -1)
			this.gssEdgeCount = growInt32(this.gssEdgeCount, nc)
			this.poppedStamp = growInt32(this.poppedStamp, nc)
			this.poppedSppf = growInt32(this.poppedSppf, nc)
			this.gssCap = nc
		}
		this.gssCount = idx + 1
		this.gssRule[idx] = rule
		this.gssState[idx] = state
		this.gssStart[idx] = startPos
		this.gssEdgeHead[idx] = -1
		this.gssEdgeTail[idx] = -1
		this.gssEdgeCount[idx] = 0
		if (TESTING_CONFIG.counters !== null) {
			TESTING_CONFIG.counters.gssNodes += 1
		}
		return idx
	}

	private allocEdge(nextSlot: SlotId, left: number, parent: number): number {
		const idx = this.edgeCount
		if (idx >= MAX_NODE_ID) {
			this.capacityExceeded = true
			return 0
		}
		if (idx === this.edgeCap) {
			const nc = this.edgeCap << 1
			this.edgeNextSlot = growInt32(this.edgeNextSlot, nc)
			this.edgeLeft = growInt32(this.edgeLeft, nc)
			this.edgeParent = growInt32(this.edgeParent, nc)
			this.edgeNextOnGss = growInt32(this.edgeNextOnGss, nc, -1)
			this.edgeLeoTarget = growInt32(this.edgeLeoTarget, nc, -1)
			this.edgeLeoChain = growInt32(this.edgeLeoChain, nc, -1)
			this.edgeCap = nc
		}
		this.edgeCount = idx + 1
		this.edgeNextSlot[idx] = nextSlot
		this.edgeLeft[idx] = left
		this.edgeParent[idx] = parent
		this.edgeNextOnGss[idx] = -1
		this.edgeLeoTarget[idx] = -1
		this.edgeLeoChain[idx] = -1
		if (TESTING_CONFIG.counters !== null) {
			TESTING_CONFIG.counters.gssEdges += 1
		}
		return idx
	}

	private allocLeoFrame(branch: number, left: number, gss: number, next: number): number {
		const idx = this.leoCount
		if (idx === this.leoCap) {
			const nc = this.leoCap << 1
			this.leoBranch = growInt32(this.leoBranch, nc)
			this.leoLeft = growInt32(this.leoLeft, nc)
			this.leoGss = growInt32(this.leoGss, nc)
			this.leoNext = growInt32(this.leoNext, nc)
			this.leoCap = nc
		}
		this.leoCount = idx + 1
		this.leoBranch[idx] = branch
		this.leoLeft[idx] = left
		this.leoGss[idx] = gss
		this.leoNext[idx] = next
		return idx
	}

	private allocSppf(
		kind: number,
		gssOrPos: number,
		slotOrKind: number,
		endPos: number,
		altTag: number,
		branchOrChain: number,
		left: number,
		rightOrTail: number
	): number {
		const idx = this.sppfCount
		if (idx >= MAX_NODE_ID) {
			this.capacityExceeded = true
			return 0
		}
		if (idx === this.sppfCap) {
			const nc = this.sppfCap << 1
			this.sppfKind = growUint8(this.sppfKind, nc)
			this.sppfGssOrPos = growInt32(this.sppfGssOrPos, nc)
			this.sppfSlotOrKind = growInt32(this.sppfSlotOrKind, nc)
			this.sppfEnd = growInt32(this.sppfEnd, nc)
			this.sppfAltTag0 = growUint8(this.sppfAltTag0, nc)
			this.sppfBranchOrChain0 = growInt32(this.sppfBranchOrChain0, nc)
			this.sppfLeft0 = growInt32(this.sppfLeft0, nc)
			this.sppfRightOrTail0 = growInt32(this.sppfRightOrTail0, nc)
			this.sppfExtraHead = growInt32(this.sppfExtraHead, nc, -1)
			this.sppfExtraTail = growInt32(this.sppfExtraTail, nc, -1)
			this.sppfCap = nc
		}
		this.sppfCount = idx + 1
		this.sppfKind[idx] = kind
		this.sppfGssOrPos[idx] = gssOrPos
		this.sppfSlotOrKind[idx] = slotOrKind
		this.sppfEnd[idx] = endPos
		this.sppfAltTag0[idx] = altTag
		this.sppfBranchOrChain0[idx] = branchOrChain
		this.sppfLeft0[idx] = left
		this.sppfRightOrTail0[idx] = rightOrTail
		this.sppfExtraHead[idx] = -1
		this.sppfExtraTail[idx] = -1
		if (TESTING_CONFIG.counters !== null) {
			TESTING_CONFIG.counters.sppfNodes += 1
			if (this.buildForest && altTag !== ARENA_ALT_NONE) {
				TESTING_CONFIG.counters.packedAlts += 1
			}
		}
		return idx
	}

	private appendExtraAlt(
		nodeIdx: number,
		tag: number,
		branchOrChain: number,
		left: number,
		rightOrTail: number
	): void {
		if (TESTING_CONFIG.debugAssertDedup) {
			if (
				this.sppfAltTag0[nodeIdx] === tag &&
				this.sppfBranchOrChain0[nodeIdx] === branchOrChain &&
				this.sppfLeft0[nodeIdx] === left &&
				this.sppfRightOrTail0[nodeIdx] === rightOrTail
			) {
				throw new Error("debugAssertDedup: duplicate arena SPPF primary alt")
			}
			let scan = this.sppfExtraHead[nodeIdx] ?? -1
			while (scan >= 0) {
				if (
					this.altTag[scan] === tag &&
					this.altBranchOrChain[scan] === branchOrChain &&
					this.altLeft[scan] === left &&
					this.altRightOrTail[scan] === rightOrTail
				) {
					throw new Error("debugAssertDedup: duplicate arena SPPF extra alt")
				}
				scan = this.altNext[scan] ?? -1
			}
		}

		const idx = this.altCount
		if (idx === this.altCap) {
			const nc = this.altCap << 1
			this.altTag = growUint8(this.altTag, nc)
			this.altBranchOrChain = growInt32(this.altBranchOrChain, nc)
			this.altLeft = growInt32(this.altLeft, nc)
			this.altRightOrTail = growInt32(this.altRightOrTail, nc)
			this.altNext = growInt32(this.altNext, nc, -1)
			this.altCap = nc
		}
		this.altCount = idx + 1
		this.altTag[idx] = tag
		this.altBranchOrChain[idx] = branchOrChain
		this.altLeft[idx] = left
		this.altRightOrTail[idx] = rightOrTail
		this.altNext[idx] = -1

		const tail = this.sppfExtraTail[nodeIdx] ?? -1
		if (tail < 0) {
			this.sppfExtraHead[nodeIdx] = idx
			this.sppfExtraTail[nodeIdx] = idx
		} else {
			this.altNext[tail] = idx
			this.sppfExtraTail[nodeIdx] = idx
		}

		if (TESTING_CONFIG.counters !== null) {
			TESTING_CONFIG.counters.packedAlts += 1
		}
	}

	private pushWork(tag: number, a: number, b: number, c: number, d: number): void {
		const idx = this.workTail
		if (idx === this.workCap) {
			const nc = this.workCap << 1
			this.workTag = growUint8(this.workTag, nc)
			this.workA = growInt32(this.workA, nc)
			this.workB = growInt32(this.workB, nc)
			this.workC = growInt32(this.workC, nc)
			this.workD = growInt32(this.workD, nc)
			this.workCap = nc
		}
		this.workTag[idx] = tag
		this.workA[idx] = a
		this.workB[idx] = b
		this.workC[idx] = c
		this.workD[idx] = d
		this.workTail = idx + 1
	}

	private matchesLookahead(kind: KindId): boolean {
		const alts = this.laAltKinds
		if (alts === null) {
			return kind === this.laKind
		}
		for (let i = 0; i < alts.length; i += 1) {
			if (alts[i] === kind) return true
		}
		return false
	}

	private addShiftItem(slot: SlotId, left: number, gss: number, kind: KindId): void {
		if (!this.matchesLookahead(kind)) return
		const idx = this.nextShiftCount
		if (idx === this.nextShiftCap) {
			const nc = this.nextShiftCap << 1
			this.nextShiftSlot = growInt32(this.nextShiftSlot, nc)
			this.nextShiftLeft = growInt32(this.nextShiftLeft, nc)
			this.nextShiftGss = growInt32(this.nextShiftGss, nc)
			this.nextShiftKind = growInt32(this.nextShiftKind, nc)
			this.nextShiftCap = nc
		}
		this.nextShiftSlot[idx] = slot
		this.nextShiftLeft[idx] = left
		this.nextShiftGss[idx] = gss
		this.nextShiftKind[idx] = kind
		this.nextShiftCount = idx + 1
	}

	private enqueueDesc(slot: SlotId, left: number, gss: number): void {
		if (!this.seen.add(gss, slot, left + 1)) return
		this.pushWork(WORK_DESC, slot, left, gss, 0)
	}

	private internInter(
		slot: SlotId,
		gss: number,
		branch: number,
		left: number,
		right: number
	): number {
		const existing = this.interHere.get(gss, slot)
		if (existing >= 0) {
			if (this.buildForest) {
				this.appendExtraAlt(existing, ARENA_ALT_PACKED, branch, left, right)
			}
			return existing
		}
		const idx = this.allocSppf(
			ARENA_SPPF_INTER,
			gss,
			slot,
			this.curPos,
			this.buildForest ? ARENA_ALT_PACKED : ARENA_ALT_NONE,
			branch,
			this.buildForest ? left : -1,
			this.buildForest ? right : -1
		)
		this.interHere.set(gss, slot, idx)
		return idx
	}

	private pushContinuation(nextSlot: SlotId, left: number, parent: number, child: number): void {
		const ir = this.ir
		if (ir.isEnd[nextSlot] === 1) {
			this.pushWork(WORK_COMPLETE, ir.slotBranch[nextSlot] ?? 0, left, child, parent)
			return
		}
		if (ir.slotDot[nextSlot] === 1) {
			this.enqueueDesc(nextSlot, child, parent)
			return
		}
		const inter = this.internInter(nextSlot, parent, ir.slotBranch[nextSlot] ?? 0, left, child)
		this.enqueueDesc(nextSlot, inter, parent)
	}

	private gssFor(rule: RuleId, state: number): number {
		const ir = this.ir
		const rsId = (ir.ruleStateOffset[rule] ?? 0) + state
		if (this.gssHereStamp[rsId] === this.stepGen) {
			return this.gssHereIdx[rsId] ?? 0
		}

		const v = this.allocGss(rule, state, this.curPos)
		this.gssHereStamp[rsId] = this.stepGen
		this.gssHereIdx[rsId] = v

		const slotItem = ir.slotItem
		const branches = ir.branches

		if (this.laAltKinds === null) {
			// Tier 2 FIRST lookahead dispatch (testSelect): seed ONLY lookahead-compatible branches!
			const pIdx = rsId * this.laCount + this.laKind
			const pStart = ir.fast.predictOffset[pIdx] ?? 0
			const pEnd = ir.fast.predictOffset[pIdx + 1] ?? 0
			const predictData = ir.fast.predictData
			for (let p = pStart; p < pEnd; p += 1) {
				const bid = predictData[p] ?? 0
				const b = branches[bid]
				if (b === undefined) continue
				const s0 = b.firstSlot
				const item0 = slotItem[s0] ?? -1
				if (item0 >= 0) {
					this.addShiftItem(s0, -1, v, item0)
				} else {
					this.enqueueDesc(s0, -1, v)
				}
			}
		} else {
			// Schrödinger token: seed all admitted branches
			const adm = ir.admitted[rsId] ?? []
			for (let i = 0; i < adm.length; i += 1) {
				const bid = adm[i]
				if (bid === undefined) continue
				const b = branches[bid]
				if (b === undefined) continue
				const s0 = b.firstSlot
				const item0 = slotItem[s0] ?? -1
				if (item0 >= 0) {
					this.addShiftItem(s0, -1, v, item0)
				} else {
					this.enqueueDesc(s0, -1, v)
				}
			}
		}

		return v
	}

	private processDesc(slot: SlotId, left: number, gss: number): void {
		if (TESTING_CONFIG.counters !== null) {
			TESTING_CONFIG.counters.descriptors += 1
		}
		const ir = this.ir
		const itemVal = ir.slotItem[slot] ?? -1
		if (itemVal === -1) {
			this.pushWork(WORK_COMPLETE, ir.slotBranch[slot] ?? 0, -1, -1, gss)
			return
		}
		if (itemVal >= 0) {
			this.addShiftItem(slot, left, gss, itemVal)
			return
		}
		const childRule = -2 - itemVal
		const site = ir.slotSite[slot] ?? -1
		const gssSt = this.gssState[gss] ?? 0
		const childState = site < 0 ? 0 : (ir.transitions[site]?.[gssSt] ?? 0)
		const childRs = (ir.ruleStateOffset[childRule] ?? 0) + childState
		const existed = this.gssHereStamp[childRs] === this.stepGen
		const v = this.gssFor(childRule, childState)

		const nextSlot = slot + 1
		if (TESTING_CONFIG.debugAssertDedup) {
			let scan = this.gssEdgeHead[v] ?? -1
			while (scan >= 0) {
				if (
					this.edgeNextSlot[scan] === nextSlot &&
					this.edgeLeft[scan] === left &&
					this.edgeParent[scan] === gss
				) {
					throw new Error("debugAssertDedup: duplicate arena GssEdge")
				}
				scan = this.edgeNextOnGss[scan] ?? -1
			}
		}

		const edgeIdx = this.allocEdge(nextSlot, left, gss)
		const prevTail = this.gssEdgeTail[v] ?? -1
		if (prevTail < 0) {
			this.gssEdgeHead[v] = edgeIdx
			this.gssEdgeTail[v] = edgeIdx
		} else {
			this.edgeNextOnGss[prevTail] = edgeIdx
			this.gssEdgeTail[v] = edgeIdx
		}
		this.gssEdgeCount[v] = (this.gssEdgeCount[v] ?? 0) + 1

		if (existed && this.poppedStamp[v] === this.stepGen) {
			const poppedNode = this.poppedSppf[v] ?? -1
			this.pushContinuation(nextSlot, left, gss, poppedNode)
		}
	}

	private completeWith(
		gss: number,
		altTag: number,
		branchOrChain: number,
		left: number,
		rightOrTail: number
	): void {
		if (this.poppedStamp[gss] === this.stepGen) {
			const existing = this.poppedSppf[gss] ?? -1
			if (this.buildForest && altTag !== ARENA_ALT_NONE) {
				this.appendExtraAlt(existing, altTag, branchOrChain, left, rightOrTail)
			}
			return
		}

		const nodeIdx = this.allocSppf(
			ARENA_SPPF_NONTERM,
			gss,
			0,
			this.curPos,
			this.buildForest ? altTag : ARENA_ALT_NONE,
			branchOrChain,
			this.buildForest ? left : -1,
			this.buildForest ? rightOrTail : -1
		)
		this.poppedStamp[gss] = this.stepGen
		this.poppedSppf[gss] = nodeIdx

		if (gss === this.rootGss) {
			this.acceptNode = nodeIdx
		}

		let e = this.gssEdgeHead[gss] ?? -1
		while (e >= 0) {
			const leoTarget = this.edgeLeoTarget[e] ?? -1
			if (leoTarget >= 0) {
				this.pushWork(WORK_LEO, leoTarget, this.edgeLeoChain[e] ?? -1, nodeIdx, 0)
			} else {
				this.pushContinuation(
					this.edgeNextSlot[e] ?? 0,
					this.edgeLeft[e] ?? -1,
					this.edgeParent[e] ?? 0,
					nodeIdx
				)
			}
			e = this.edgeNextOnGss[e] ?? -1
		}
	}

	private runClosureAndLeo(stepEdgeStart: number): void {
		while (this.workHead < this.workTail) {
			if (this.capacityExceeded) return
			const i = this.workHead++
			const tag = this.workTag[i] ?? 0
			if (tag === WORK_DESC) {
				this.processDesc(this.workA[i] ?? 0, this.workB[i] ?? -1, this.workC[i] ?? 0)
			} else if (tag === WORK_COMPLETE) {
				this.completeWith(
					this.workD[i] ?? 0,
					ARENA_ALT_PACKED,
					this.workA[i] ?? 0,
					this.workB[i] ?? -1,
					this.workC[i] ?? -1
				)
			} else {
				this.completeWith(
					this.workA[i] ?? 0,
					this.buildForest ? ARENA_ALT_LEO : ARENA_ALT_NONE,
					this.workB[i] ?? -1,
					-1,
					this.workC[i] ?? -1
				)
			}
		}

		if (this.capacityExceeded || !TESTING_CONFIG.enableLeo) return

		const isEnd = this.ir.isEnd
		const slotBranch = this.ir.slotBranch
		const leoAllowed = this.ir.leoAllowed
		const buildForest = this.buildForest

		for (let e = stepEdgeStart; e < this.edgeCount; e += 1) {
			const nextSlot = this.edgeNextSlot[e] ?? 0
			if (isEnd[nextSlot] !== 1) continue
			const g = this.edgeParent[e] ?? 0
			if (g === this.rootGss) continue
			if ((this.gssEdgeCount[g] ?? 0) !== 1) continue
			const eg = this.gssEdgeHead[g] ?? -1
			if (eg < 0) continue
			const egNextSlot = this.edgeNextSlot[eg] ?? 0
			if (isEnd[egNextSlot] !== 1) continue
			const gRule = this.gssRule[g] ?? 0
			if (leoAllowed[gRule] !== 1) continue

			const frameBranch = slotBranch[nextSlot] ?? 0
			const egTarget = this.edgeLeoTarget[eg] ?? -1
			if (egTarget >= 0) {
				this.edgeLeoTarget[e] = egTarget
				if (buildForest) {
					this.edgeLeoChain[e] = this.allocLeoFrame(
						frameBranch,
						this.edgeLeft[e] ?? -1,
						g,
						this.edgeLeoChain[eg] ?? -1
					)
				}
			} else {
				const p = this.edgeParent[eg] ?? 0
				const pRule = this.gssRule[p] ?? 0
				if (leoAllowed[pRule] !== 1) continue
				this.edgeLeoTarget[e] = p
				if (buildForest) {
					const outer = this.allocLeoFrame(
						slotBranch[egNextSlot] ?? 0,
						this.edgeLeft[eg] ?? -1,
						p,
						-1
					)
					this.edgeLeoChain[e] = this.allocLeoFrame(frameBranch, this.edgeLeft[e] ?? -1, g, outer)
				}
			}
		}
	}

	private swapShiftBuffers(): void {
		const tmpCap = this.shiftCap
		this.shiftCap = this.nextShiftCap
		this.nextShiftCap = tmpCap

		const tmpSlot = this.curShiftSlot
		this.curShiftSlot = this.nextShiftSlot
		this.nextShiftSlot = tmpSlot

		const tmpLeft = this.curShiftLeft
		this.curShiftLeft = this.nextShiftLeft
		this.nextShiftLeft = tmpLeft

		const tmpGss = this.curShiftGss
		this.curShiftGss = this.nextShiftGss
		this.nextShiftGss = tmpGss

		const tmpKind = this.curShiftKind
		this.curShiftKind = this.nextShiftKind
		this.nextShiftKind = tmpKind

		this.curShiftCount = this.nextShiftCount
		this.nextShiftCount = 0
	}

	startStep(laKind: KindId, laAltKinds: readonly KindId[] | null): boolean {
		this.stepGen += 1
		this.curPos = 0
		this.laKind = laKind
		this.laAltKinds = laAltKinds
		this.acceptNode = -1
		this.seen.clear()
		this.interHere.clear()
		this.workHead = 0
		this.workTail = 0
		this.nextShiftCount = 0

		const stepEdgeStart = this.edgeCount
		this.rootGss = this.gssFor(this.entryRule, 0)
		this.runClosureAndLeo(stepEdgeStart)
		this.swapShiftBuffers()
		return !this.capacityExceeded
	}

	/**
	 * Advances one token at `tokenPos`, shifting all matching items from `curShift` and running
	 * step `tokenPos + 1` with lookahead `(nextLaKind, nextLaAltKinds)`.
	 * Returns true if the step stays alive (or reaches EOF cleanly).
	 */
	shiftStep(
		tokenPos: number,
		shiftedToken: Token<string> | null,
		shiftedPrimaryKindId: KindId,
		nextLaKind: KindId,
		nextLaAltKinds: readonly KindId[] | null
	): boolean {
		if (this.curShiftCount === 0) return false

		this.stepGen += 1
		this.curPos = tokenPos + 1
		this.laKind = nextLaKind
		this.laAltKinds = nextLaAltKinds
		this.acceptNode = -1
		this.seen.clear()
		this.interHere.clear()
		this.workHead = 0
		this.workTail = 0
		this.nextShiftCount = 0

		const stepEdgeStart = this.edgeCount
		const buildForest = this.buildForest
		const cnt = this.curShiftCount

		if (!buildForest) {
			for (let i = 0; i < cnt; i += 1) {
				this.pushContinuation(
					(this.curShiftSlot[i] ?? 0) + 1,
					this.curShiftLeft[i] ?? -1,
					this.curShiftGss[i] ?? 0,
					-1
				)
			}
		} else {
			// Allocate at most one Leaf SPPF node per distinct matched kind at `tokenPos`
			let primaryLeaf = -1
			let extraLeaves: Map<KindId, number> | null = null
			for (let i = 0; i < cnt; i += 1) {
				const k = this.curShiftKind[i] ?? 0
				let leafIdx: number
				if (k === shiftedPrimaryKindId) {
					if (primaryLeaf < 0) {
						primaryLeaf = this.allocSppf(
							ARENA_SPPF_LEAF,
							tokenPos,
							k,
							tokenPos + 1,
							ARENA_ALT_NONE,
							0,
							-1,
							-1
						)
					}
					leafIdx = primaryLeaf
				} else {
					if (extraLeaves === null) extraLeaves = new Map()
					const existing = extraLeaves.get(k)
					if (existing !== undefined) {
						leafIdx = existing
					} else {
						leafIdx = this.allocSppf(
							ARENA_SPPF_LEAF,
							tokenPos,
							k,
							tokenPos + 1,
							ARENA_ALT_NONE,
							0,
							-1,
							-1
						)
						extraLeaves.set(k, leafIdx)
						if (shiftedToken !== null) {
							const kName = this.ir.tokens.parseTokens[k]?.name ?? shiftedToken.kind
							this.narrowedLeaves.set(
								leafIdx,
								createToken(kName, shiftedToken.span, shiftedToken.origin, shiftedToken.bytes)
							)
						}
					}
				}
				this.pushContinuation(
					(this.curShiftSlot[i] ?? 0) + 1,
					this.curShiftLeft[i] ?? -1,
					this.curShiftGss[i] ?? 0,
					leafIdx
				)
			}
		}

		this.runClosureAndLeo(stepEdgeStart)
		this.swapShiftBuffers()
		return !this.capacityExceeded
	}

	hasShifts(): boolean {
		return this.curShiftCount > 0
	}
}

function resolveTokenLookahead(
	ir: CompiledIR,
	token: Token<string> | undefined
): { readonly kind: KindId; readonly altKinds: readonly KindId[] | null } {
	if (token === undefined) {
		return { kind: ir.eofKind, altKinds: null }
	}
	const kindToId = ir.tokens.kindToId
	const primary = kindToId.get(token.kind) ?? -1
	if (token.altKinds === undefined) {
		return { kind: primary, altKinds: null }
	}
	const ids: KindId[] = []
	for (let i = 0; i < token.altKinds.length; i += 1) {
		const kName = token.altKinds[i]
		if (kName === undefined) continue
		const id = kindToId.get(kName)
		if (id !== undefined) ids.push(id)
	}
	return { kind: primary, altKinds: ids }
}

export type BatchArenaRunResult =
	| { readonly ok: true; readonly arena: BatchArenaView; readonly acceptNode: number }
	| { readonly ok: false; readonly capacityExceeded: boolean }

/**
 * Runs Tier 2 Batch Arena GLL over `tokens` returning the raw `BatchArenaView` + `acceptNode`
 * (or failure). Used by `parseTokensBatch`, `cst.ts`, and `ambiguity-check.ts`.
 */
export function runBatchGllArena(
	ir: CompiledIR,
	entry: string,
	tokens: readonly Token<string>[]
): BatchArenaRunResult {
	const entryRule = ir.userRuleIds.get(entry)
	if (entryRule === undefined) {
		throw new Error(`Unknown entry rule "${entry}"`)
	}

	const n = tokens.length
	const engine = new BatchGllEngine(ir, entryRule, true)
	const la0 = resolveTokenLookahead(ir, tokens[0])
	if (n > 0 && la0.kind < 0 && la0.altKinds === null) {
		return { ok: false, capacityExceeded: false }
	}
	if (!engine.startStep(la0.kind, la0.altKinds)) {
		return { ok: false, capacityExceeded: engine.capacityExceeded }
	}

	let curLa = la0
	for (let i = 0; i < n; i += 1) {
		const tok = tokens[i]
		if (tok === undefined) break
		if (!engine.hasShifts()) {
			return { ok: false, capacityExceeded: false }
		}
		const nextLa = resolveTokenLookahead(ir, tokens[i + 1])
		if (i + 1 < n && nextLa.kind < 0 && nextLa.altKinds === null) {
			return { ok: false, capacityExceeded: false }
		}
		if (!engine.shiftStep(i, tok, curLa.kind, nextLa.kind, nextLa.altKinds)) {
			return { ok: false, capacityExceeded: engine.capacityExceeded }
		}
		curLa = nextLa
	}

	if (engine.acceptNode < 0) {
		return { ok: false, capacityExceeded: engine.capacityExceeded }
	}
	return { ok: true, arena: engine.asArenaView(), acceptNode: engine.acceptNode }
}

/**
 * Tier 2 Batch Lookahead-Filtered Arena GLL (`parseTokens`, §7.2).
 * Evaluates directly off flat `Int32Array` SPPF arenas on valid parses, and falls back cleanly on
 * syntax errors to guarantee bit-for-bit G6/G9 equality with Tier 3.
 */
export function parseTokensBatch<K extends string, T>(
	ir: CompiledIR,
	entry: string,
	tokens: readonly Token<K>[],
	endOffset: number
): ParseResult<K, T> {
	const run = runBatchGllArena(ir, entry, tokens)
	if (!run.ok) {
		if (run.capacityExceeded) {
			return { _tag: "Rejected", error: { _tag: "CapacityExceeded" } }
		}
		return {
			_tag: "Rejected",
			error: buildExactParseError<K>(ir, entry, tokens, endOffset)
		}
	}
	return evaluateArena<K, T>(ir, run.arena, run.acceptNode, tokens, endOffset)
}

/**
 * Tier 2 Batch Recognizer over pre-lexed tokens (`buildForest = false`, zero SPPF alts).
 */
export function recognizeTokensBatch(
	ir: CompiledIR,
	entry: string,
	tokens: readonly Token<string>[]
): boolean {
	const entryRule = ir.userRuleIds.get(entry)
	if (entryRule === undefined) {
		throw new Error(`Unknown entry rule "${entry}"`)
	}

	const n = tokens.length
	const engine = new BatchGllEngine(ir, entryRule, false)
	const la0 = resolveTokenLookahead(ir, tokens[0])
	if (n > 0 && la0.kind < 0 && la0.altKinds === null) return false
	if (!engine.startStep(la0.kind, la0.altKinds)) return false

	let curLa = la0
	for (let i = 0; i < n; i += 1) {
		if (!engine.hasShifts()) return false
		const nextLa = resolveTokenLookahead(ir, tokens[i + 1])
		if (i + 1 < n && nextLa.kind < 0 && nextLa.altKinds === null) return false
		if (!engine.shiftStep(i, null, curLa.kind, nextLa.kind, nextLa.altKinds)) return false
		curLa = nextLa
	}

	return engine.acceptNode >= 0
}

/**
 * Tier 2 Zero-Token-Allocation Pull-Lex Batch Recognizer (`recognize()`, §3.2 & §7.2).
 * Uses `ir.tokens.pullLex()` with a 1-token lookahead buffer so ZERO `Token` objects or `Token[]`
 * arrays are allocated while still enjoying full 1-token `FIRST` lookahead dispatch!
 */
export function recognizeBatch(ir: CompiledIR, entry: string, input: Uint8Array): boolean {
	const entryRule = ir.userRuleIds.get(entry)
	if (entryRule === undefined) {
		throw new Error(`Unknown entry rule "${entry}"`)
	}

	const engine = new BatchGllEngine(ir, entryRule, false)
	let hasPending = false
	let pendingPos = 0
	let pendingKind: KindId = -1
	let dead = false

	const lexRes = ir.tokens.pullLex(input, (kindId, altKindIds) => {
		if (!hasPending) {
			if (!engine.startStep(kindId, altKindIds)) {
				dead = true
				return false
			}
			hasPending = true
			pendingPos = 0
			pendingKind = kindId
			return engine.hasShifts()
		}

		if (!engine.shiftStep(pendingPos, null, pendingKind, kindId, altKindIds)) {
			dead = true
			return false
		}
		pendingPos += 1
		pendingKind = kindId
		if (!engine.hasShifts()) {
			dead = true
			return false
		}
		return true
	})

	if (!lexRes.ok || dead) return false

	if (!hasPending) {
		if (!engine.startStep(ir.eofKind, null)) return false
		return engine.acceptNode >= 0
	}

	if (!engine.shiftStep(pendingPos, null, pendingKind, ir.eofKind, null)) return false
	return engine.acceptNode >= 0
}
