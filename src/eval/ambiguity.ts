import type { BranchId, CompiledIR } from "../compile/ir.ts"
import {
	type Forest,
	type GssNode,
	type InterNode,
	type LeoFrame,
	type NontermAlt,
	type NontermNode,
	type Packed,
	startPosOfForest
} from "../engine/structures.ts"

export interface VirtualIdCounter {
	next: number
}

export function createVirtualIdCounter(): VirtualIdCounter {
	return { next: -1 }
}

export function splitPosOfPacked(alt: Packed, endPos: number): number {
	return alt.right !== null ? startPosOfForest(alt.right) : endPos
}

/**
 * Canonical alternative order (§8.3.3, §9.2):
 * 1. branch declaration index ascending
 * 2. split position ascending
 * 3. branch id ascending (tie-breaker for specialized `notFollowedBy` copies)
 */
export function comparePackedAlts(a: Packed, b: Packed, endPos: number, ir: CompiledIR): number {
	const idxA = ir.branches[a.branch]?.index ?? a.branch
	const idxB = ir.branches[b.branch]?.index ?? b.branch
	if (idxA !== idxB) return idxA - idxB
	const splitA = splitPosOfPacked(a, endPos)
	const splitB = splitPosOfPacked(b, endPos)
	if (splitA !== splitB) return splitA - splitB
	return a.branch - b.branch
}

export function getSortedInterAlts(node: InterNode, ir: CompiledIR): readonly Packed[] {
	const first: Packed = {
		tag: "Packed",
		branch: node.branch0,
		left: node.left0,
		right: node.right0
	}
	if (node.extraAlts === null || node.extraAlts.length === 0) {
		return [first]
	}
	const all: Packed[] = [first, ...node.extraAlts]
	all.sort((a, b) => comparePackedAlts(a, b, node.endPos, ir))
	return all
}

export function collectRawNontermAlts(node: NontermNode): readonly NontermAlt[] {
	if (node.firstAlt === null) return []
	if (node.extraAlts === null || node.extraAlts.length === 0) {
		return [node.firstAlt]
	}
	return [node.firstAlt, ...node.extraAlts]
}

export function hasLeoAlt(node: NontermNode): boolean {
	if (node.firstAlt !== null && node.firstAlt.tag === "LeoPacked") return true
	if (node.extraAlts !== null) {
		for (let i = 0; i < node.extraAlts.length; i += 1) {
			if (node.extraAlts[i]?.tag === "LeoPacked") return true
		}
	}
	return false
}

/** Unrolls a `LeoFrame` chain (stored innermost -> outermost) into outside-in order iteratively. */
export function unrollLeoChainOutsideIn(chain: LeoFrame): LeoFrame[] {
	const frames: LeoFrame[] = []
	let cur: LeoFrame | null = chain
	while (cur !== null) {
		frames.push(cur)
		cur = cur.next
	}
	frames.reverse()
	return frames
}

interface SpineStep {
	readonly gss: GssNode
	readonly branch: BranchId
	readonly left: Forest | null
}

interface SpineEntry {
	readonly steps: readonly SpineStep[]
	readonly idx: number
	readonly tail: Forest | null
}

interface VirtualRecord {
	readonly gss: GssNode
	readonly vNode: NontermNode
	readonly altKeys: Set<string>
	readonly queuedEntries: SpineEntry[]
	processedCount: number
	inQueue: boolean
	unpackedReal: boolean
}

function altToSpineEntry(ownerGss: GssNode, alt: NontermAlt): SpineEntry {
	if (alt.tag === "Packed") {
		return {
			steps: [{ gss: ownerGss, branch: alt.branch, left: alt.left }],
			idx: 0,
			tail: alt.right
		}
	}
	const frames = unrollLeoChainOutsideIn(alt.chain)
	const steps: SpineStep[] = []
	for (let i = 0; i < frames.length; i += 1) {
		const f = frames[i]
		if (f !== undefined) {
			steps.push({ gss: f.gss, branch: f.branch, left: f.left })
		}
	}
	return {
		steps,
		idx: 0,
		tail: alt.tail
	}
}

function addPackedToVirtual(rec: VirtualRecord, packed: Packed): void {
	const leftKey = packed.left !== null ? packed.left.id : -999999999
	const rightKey = packed.right !== null ? packed.right.id : -999999999
	const key = `${packed.branch}:${leftKey}:${rightKey}`
	if (rec.altKeys.has(key)) return
	rec.altKeys.add(key)
	if (rec.vNode.firstAlt === null) {
		rec.vNode.firstAlt = packed
	} else if (rec.vNode.extraAlts === null) {
		rec.vNode.extraAlts = [packed]
	} else {
		rec.vNode.extraAlts.push(packed)
	}
}

/**
 * Local spine-trie reconstruction (§8.3.2):
 * Triggered ONLY when a `NontermNode` has >= 2 alternatives and at least one is `LeoPacked`.
 * Unfolds Leo spines outside-in and merges shared `(gss.id)` prefixes into temporary virtual
 * `NontermNode`s so >= 3 diverging alternatives pinpoint the exact innermost-leftmost ambiguity.
 * Strictly iterative (O(sum of chain lengths), O(1) JS call stack).
 */
export function reconstructSpineTrie(
	rootNode: NontermNode,
	virtualCounter: VirtualIdCounter
): NontermNode {
	const endPos = rootNode.endPos
	const records = new Map<number, VirtualRecord>()
	const workQueue: VirtualRecord[] = []
	const frameGssIds = new Set<number>()

	function recordFrameGssIds(entry: SpineEntry): void {
		for (let i = 0; i < entry.steps.length; i += 1) {
			const st = entry.steps[i]
			if (st !== undefined) {
				frameGssIds.add(st.gss.id)
			}
		}
	}

	function ensureVirtual(gss: GssNode): VirtualRecord {
		const existing = records.get(gss.id)
		if (existing !== undefined) return existing
		const vNode: NontermNode = {
			tag: "Nonterm",
			id: virtualCounter.next--,
			gss,
			endPos,
			firstAlt: null,
			extraAlts: null
		}
		const rec: VirtualRecord = {
			gss,
			vNode,
			altKeys: new Set(),
			queuedEntries: [],
			processedCount: 0,
			inQueue: false,
			unpackedReal: false
		}
		records.set(gss.id, rec)
		return rec
	}

	function enqueueEntry(rec: VirtualRecord, entry: SpineEntry): void {
		rec.queuedEntries.push(entry)
		if (!rec.inQueue) {
			rec.inQueue = true
			workQueue.push(rec)
		}
	}

	const rootRec = ensureVirtual(rootNode.gss)
	rootRec.unpackedReal = true
	const rootAlts = collectRawNontermAlts(rootNode)
	const initialEntries: SpineEntry[] = []
	for (let i = 0; i < rootAlts.length; i += 1) {
		const alt = rootAlts[i]
		if (alt === undefined) continue
		const entry = altToSpineEntry(rootNode.gss, alt)
		recordFrameGssIds(entry)
		initialEntries.push(entry)
	}
	for (let i = 0; i < initialEntries.length; i += 1) {
		const entry = initialEntries[i]
		if (entry !== undefined) {
			enqueueEntry(rootRec, entry)
		}
	}

	// Also eagerly pre-scan any real NontermNode tail whose gss.id is in frameGssIds
	// so nested Leo chains are discovered before we decide whether to link directly or merge.
	const preScannedTails = new Set<number>()
	const tailScanQueue: SpineEntry[] = [...initialEntries]
	let tsHead = 0
	while (tsHead < tailScanQueue.length) {
		const entry = tailScanQueue[tsHead++]
		if (entry === undefined) continue
		if (entry.tail !== null && entry.tail.tag === "Nonterm") {
			const tailNode = entry.tail
			if (frameGssIds.has(tailNode.gss.id) && !preScannedTails.has(tailNode.id)) {
				preScannedTails.add(tailNode.id)
				const subAlts = collectRawNontermAlts(tailNode)
				for (let i = 0; i < subAlts.length; i += 1) {
					const sa = subAlts[i]
					if (sa === undefined) continue
					const subEntry = altToSpineEntry(tailNode.gss, sa)
					recordFrameGssIds(subEntry)
					tailScanQueue.push(subEntry)
				}
			}
		}
	}

	let qHead = 0
	while (qHead < workQueue.length) {
		const rec = workQueue[qHead++]
		if (rec === undefined) continue
		rec.inQueue = false

		const startIdx = rec.processedCount
		const endIdx = rec.queuedEntries.length
		rec.processedCount = endIdx

		for (let i = startIdx; i < endIdx; i += 1) {
			const entry = rec.queuedEntries[i]
			if (entry === undefined) continue
			const step = entry.steps[entry.idx]
			if (step === undefined) continue

			if (entry.idx + 1 < entry.steps.length) {
				const nextStep = entry.steps[entry.idx + 1]
				if (nextStep === undefined) continue
				const childRec = ensureVirtual(nextStep.gss)
				addPackedToVirtual(rec, {
					tag: "Packed",
					branch: step.branch,
					left: step.left,
					right: childRec.vNode
				})
				enqueueEntry(childRec, {
					steps: entry.steps,
					idx: entry.idx + 1,
					tail: entry.tail
				})
			} else if (entry.tail !== null && entry.tail.tag === "Nonterm") {
				const realTail = entry.tail
				if (frameGssIds.has(realTail.gss.id)) {
					const childRec = ensureVirtual(realTail.gss)
					addPackedToVirtual(rec, {
						tag: "Packed",
						branch: step.branch,
						left: step.left,
						right: childRec.vNode
					})
					if (!childRec.unpackedReal) {
						childRec.unpackedReal = true
						const tailAlts = collectRawNontermAlts(realTail)
						for (let j = 0; j < tailAlts.length; j += 1) {
							const ta = tailAlts[j]
							if (ta === undefined) continue
							const subEntry = altToSpineEntry(realTail.gss, ta)
							recordFrameGssIds(subEntry)
							enqueueEntry(childRec, subEntry)
						}
					}
				} else {
					addPackedToVirtual(rec, {
						tag: "Packed",
						branch: step.branch,
						left: step.left,
						right: realTail
					})
				}
			} else {
				addPackedToVirtual(rec, {
					tag: "Packed",
					branch: step.branch,
					left: step.left,
					right: entry.tail
				})
			}
		}
	}

	return rootRec.vNode
}

/**
 * Returns the normalized `NontermNode` and its alternatives sorted in canonical order (§8.3.2–§8.3.3).
 * If `node` has >= 2 alternatives and at least one is `LeoPacked`, reconstructs the local spine trie
 * so all returned top-level alternatives are `Packed` and sorted canonically.
 */
export function getCanonicalNontermAlts(
	node: NontermNode,
	ir: CompiledIR,
	virtualCounter: VirtualIdCounter
): { readonly node: NontermNode; readonly alts: readonly NontermAlt[] } {
	if (node.firstAlt === null) {
		return { node, alts: [] }
	}
	if (node.extraAlts === null || node.extraAlts.length === 0) {
		return { node, alts: [node.firstAlt] }
	}
	const normalized = hasLeoAlt(node) ? reconstructSpineTrie(node, virtualCounter) : node
	const rawAlts = collectRawNontermAlts(normalized)
	if (rawAlts.length <= 1) {
		return { node: normalized, alts: rawAlts }
	}
	const packedAlts: Packed[] = []
	for (let i = 0; i < rawAlts.length; i += 1) {
		const a = rawAlts[i]
		if (a !== undefined && a.tag === "Packed") {
			packedAlts.push(a)
		}
	}
	packedAlts.sort((a, b) => comparePackedAlts(a, b, normalized.endPos, ir))
	return { node: normalized, alts: packedAlts }
}
