import { Int2Set } from "../internal/smi-set.ts"
import { AutomatonTooLargeError, NOTHING_ID } from "./expr-store.ts"
import type { ByteMinterms, ExprStore } from "./expr-store.ts"
import type {
	CompiledTokenMeta,
	GluingWitness,
	RollbackWitness,
	ShadowedTokenInfo
} from "./types.ts"
import { decodeUtf8 } from "./utf8.ts"

export const MAX_DFA_STATES = 65_535

export interface IndividualDfa {
	readonly stateCount: number
	readonly startState: number
	readonly next: Uint16Array
	readonly accept: Uint8Array
}

export interface CompiledDfaBundle {
	readonly classes: number
	readonly byteClass: Uint8Array
	readonly classRep: Uint8Array
	readonly stateCount: number
	readonly startState: number
	readonly next: Uint16Array
	readonly accept: Int32Array
	readonly overlapKinds: readonly (readonly number[] | null)[] | null
	readonly repsFree: boolean
	readonly maxNonAcceptDepth: number
	readonly shadowed: readonly ShadowedTokenInfo[]
	readonly individualDfas: readonly IndividualDfa[]
	readonly individualDfaStates: readonly number[]
	tokensOverlap(declIndexA: number, declIndexB: number): boolean
	checkGluing(declIndexA: number, declIndexB: number): GluingWitness | null
	checkRollbackHazard(
		declIndexA: number,
		declIndexB: number,
		expectedDecls: readonly number[]
	): RollbackWitness | null
}

/**
 * Generic Hopcroft minimization for a DFA with `stateCount` states (0 = DEAD) and `classes`
 * minterm classes, preserving initial equivalence class labels given by `initialGroup[q]`.
 */
function hopcroftMinimize(
	stateCount: number,
	startState: number,
	classes: number,
	next: Uint16Array,
	initialGroup: readonly string[]
): {
	readonly stateCount: number
	readonly startState: number
	readonly next: Uint16Array
	readonly repState: Int32Array
} {
	if (stateCount <= 1 || startState === 0) {
		return {
			stateCount: 1,
			startState: 0,
			next: new Uint16Array(classes),
			repState: new Int32Array([0])
		}
	}

	// Build initial partition; state 0 (DEAD) is always isolated in block 0
	const groupToBlock = new Map<string, number>()
	const blocks: number[][] = [[0]]
	const blockOf = new Int32Array(stateCount)
	blockOf[0] = 0

	for (let q = 1; q < stateCount; q += 1) {
		const key = initialGroup[q] ?? ""
		let b = groupToBlock.get(key)
		if (b === undefined) {
			b = blocks.length
			groupToBlock.set(key, b)
			blocks.push([q])
		} else {
			blocks[b]?.push(q)
		}
		blockOf[q] = b
	}

	// Build CSR inverse transition table keyed by (target * classes + c)
	const totalSlots = stateCount * classes
	const invCount = new Int32Array(totalSlots)
	for (let q = 0; q < stateCount; q += 1) {
		const base = q * classes
		for (let c = 0; c < classes; c += 1) {
			const t = next[base + c] ?? 0
			const key = t * classes + c
			invCount[key] = (invCount[key] ?? 0) + 1
		}
	}
	const invStart = new Int32Array(totalSlots + 1)
	for (let i = 0; i < totalSlots; i += 1) {
		invStart[i + 1] = (invStart[i] ?? 0) + (invCount[i] ?? 0)
	}
	const invFill = invStart.slice()
	const invPred = new Int32Array(totalSlots)
	for (let q = 0; q < stateCount; q += 1) {
		const base = q * classes
		for (let c = 0; c < classes; c += 1) {
			const t = next[base + c] ?? 0
			const key = t * classes + c
			const pos = invFill[key] ?? 0
			invPred[pos] = q
			invFill[key] = pos + 1
		}
	}

	// Worklist of splitter block IDs
	const worklist: number[] = []
	const inWorklist = new Uint8Array(stateCount + 1)
	for (let b = 0; b < blocks.length; b += 1) {
		worklist.push(b)
		inWorklist[b] = 1
	}

	const splitLists: number[][] = []
	for (let b = 0; b < stateCount; b += 1) {
		splitLists.push([])
	}
	const touched: number[] = []
	const inMark = new Int32Array(stateCount)
	let markGen = 1

	while (worklist.length > 0) {
		const splitterId = worklist.pop()
		if (splitterId === undefined) break
		inWorklist[splitterId] = 0
		const splitterBlock = blocks[splitterId]
		if (splitterBlock === undefined || splitterBlock.length === 0) continue

		// Snapshot splitter members because splitting a block never mutates another block,
		// EXCEPT splitterId itself can split against itself! Snapshot keeps iteration safe.
		const splitterSnap = splitterBlock.slice()

		for (let c = 0; c < classes; c += 1) {
			touched.length = 0
			for (let i = 0; i < splitterSnap.length; i += 1) {
				const target = splitterSnap[i] ?? 0
				const slot = target * classes + c
				const lo = invStart[slot] ?? 0
				const hi = invStart[slot + 1] ?? 0
				for (let k = lo; k < hi; k += 1) {
					const pred = invPred[k] ?? 0
					const b = blockOf[pred] ?? 0
					const list = splitLists[b]
					if (list !== undefined) {
						if (list.length === 0) touched.push(b)
						list.push(pred)
					}
				}
			}

			for (let tIdx = 0; tIdx < touched.length; tIdx += 1) {
				const b = touched[tIdx] ?? 0
				const inList = splitLists[b]
				const block = blocks[b]
				if (inList === undefined || block === undefined) continue
				if (inList.length < block.length) {
					markGen += 1
					if (markGen === 0x7fffffff) {
						inMark.fill(0)
						markGen = 1
					}
					for (let i = 0; i < inList.length; i += 1) {
						const p = inList[i] ?? 0
						inMark[p] = markGen
					}
					const outList: number[] = []
					for (let i = 0; i < block.length; i += 1) {
						const q = block[i] ?? 0
						if (inMark[q] !== markGen) outList.push(q)
					}
					const newId = blocks.length
					const inCopy = inList.slice()
					// Keep larger subset in `b`, move smaller subset to `newId`
					if (inCopy.length <= outList.length) {
						blocks[b] = outList
						blocks.push(inCopy)
						for (let i = 0; i < inCopy.length; i += 1) {
							blockOf[inCopy[i] ?? 0] = newId
						}
					} else {
						blocks[b] = inCopy
						blocks.push(outList)
						for (let i = 0; i < outList.length; i += 1) {
							blockOf[outList[i] ?? 0] = newId
						}
					}
					worklist.push(newId)
					inWorklist[newId] = 1
				}
				inList.length = 0
			}
		}
	}

	// Deterministic BFS renumbering from startState (keeping DEAD at 0, start at 1)
	const deadBlock = blockOf[0] ?? 0
	const startBlock = blockOf[startState] ?? 0
	const blockToNew = new Int32Array(blocks.length)
	blockToNew.fill(-1)
	blockToNew[deadBlock] = 0
	const newToOldRep: number[] = [0]

	if (startBlock !== deadBlock) {
		blockToNew[startBlock] = 1
		newToOldRep.push(startState)
		const bfsQueue: number[] = [startBlock]
		let head = 0
		while (head < bfsQueue.length) {
			const b = bfsQueue[head] ?? 0
			head += 1
			const rep = blocks[b]?.[0] ?? 0
			const base = rep * classes
			for (let c = 0; c < classes; c += 1) {
				const target = next[base + c] ?? 0
				const tb = blockOf[target] ?? 0
				if (blockToNew[tb] === -1) {
					blockToNew[tb] = newToOldRep.length
					newToOldRep.push(blocks[tb]?.[0] ?? 0)
					bfsQueue.push(tb)
				}
			}
		}
	}

	const newStateCount = newToOldRep.length
	const newNext = new Uint16Array(newStateCount * classes)
	const repState = new Int32Array(newStateCount)
	for (let nq = 0; nq < newStateCount; nq += 1) {
		const oldRep = newToOldRep[nq] ?? 0
		repState[nq] = oldRep
		if (nq === 0) continue
		const oldBase = oldRep * classes
		const newBase = nq * classes
		for (let c = 0; c < classes; c += 1) {
			const target = next[oldBase + c] ?? 0
			const tb = blockOf[target] ?? 0
			const mapped = blockToNew[tb] ?? 0
			newNext[newBase + c] = mapped >= 0 ? mapped : 0
		}
	}

	return {
		stateCount: newStateCount,
		startState: startBlock !== deadBlock ? 1 : 0,
		next: newNext,
		repState
	}
}

/** Reverse-BFS zombie pruning: removes every state that cannot reach any accepting state. */
function pruneDeadStates(
	rawStateCount: number,
	classes: number,
	rawNext: readonly number[],
	isAccepting: Uint8Array
): {
	readonly liveCount: number
	readonly oldToLive: Int32Array
	readonly liveToOld: Int32Array
	readonly prunedNext: Uint16Array
} {
	const revAdj: number[][] = []
	for (let q = 0; q < rawStateCount; q += 1) {
		revAdj.push([])
	}
	for (let q = 1; q < rawStateCount; q += 1) {
		const base = q * classes
		for (let c = 0; c < classes; c += 1) {
			const t = rawNext[base + c] ?? 0
			if (t !== 0) {
				revAdj[t]?.push(q)
			}
		}
	}

	const live = new Uint8Array(rawStateCount)
	const queue: number[] = []
	for (let q = 1; q < rawStateCount; q += 1) {
		if (isAccepting[q] === 1) {
			live[q] = 1
			queue.push(q)
		}
	}
	let head = 0
	while (head < queue.length) {
		const cur = queue[head] ?? 0
		head += 1
		const preds = revAdj[cur]
		if (preds === undefined) continue
		for (let i = 0; i < preds.length; i += 1) {
			const p = preds[i] ?? 0
			if (live[p] === 0) {
				live[p] = 1
				queue.push(p)
			}
		}
	}

	const oldToLive = new Int32Array(rawStateCount)
	const liveToOldArr: number[] = [0]
	for (let q = 1; q < rawStateCount; q += 1) {
		if (live[q] === 1) {
			oldToLive[q] = liveToOldArr.length
			liveToOldArr.push(q)
		} else {
			oldToLive[q] = 0
		}
	}

	const liveCount = liveToOldArr.length
	const liveToOld = new Int32Array(liveToOldArr)
	const prunedNext = new Uint16Array(liveCount * classes)
	for (let lq = 1; lq < liveCount; lq += 1) {
		const oq = liveToOld[lq] ?? 0
		const oldBase = oq * classes
		const newBase = lq * classes
		for (let c = 0; c < classes; c += 1) {
			const target = rawNext[oldBase + c] ?? 0
			prunedNext[newBase + c] = oldToLive[target] ?? 0
		}
	}

	return { liveCount, oldToLive, liveToOld, prunedNext }
}

function reconstructSuffix(
	startQ: number,
	nextState: Int32Array,
	nextByte: Uint8Array
): Uint8Array {
	const out: number[] = []
	let cur = startQ
	while (cur >= 0) {
		const nxt = nextState[cur] ?? -1
		if (nxt < 0) break
		out.push(nextByte[cur] ?? 0)
		cur = nxt
	}
	return new Uint8Array(out)
}

/** Compiles one individual token expression into a zombie-pruned, Hopcroft-minimized DFA. */
export function buildIndividualDfa(
	store: ExprStore,
	exprId: number,
	classes: number,
	kindName: string
): IndividualDfa {
	store.setCurrentKind(kindName)
	if (exprId === NOTHING_ID) {
		return {
			stateCount: 1,
			startState: 0,
			next: new Uint16Array(classes),
			accept: new Uint8Array(1)
		}
	}

	const exprToState = new Map<number, number>()
	const stateExprs: number[] = [NOTHING_ID, exprId]
	exprToState.set(exprId, 1)

	const rawNext: number[] = Array.from({ length: classes }, () => 0)
	let q = 1
	while (q < stateExprs.length) {
		const expr = stateExprs[q] ?? NOTHING_ID
		for (let c = 0; c < classes; c += 1) {
			const d = store.derivativeByClass(expr, c)
			if (d === NOTHING_ID) {
				rawNext.push(0)
			} else {
				let target = exprToState.get(d)
				if (target === undefined) {
					target = stateExprs.length
					if (target >= MAX_DFA_STATES) {
						throw new AutomatonTooLargeError(kindName, store.nodeCount, target)
					}
					exprToState.set(d, target)
					stateExprs.push(d)
				}
				rawNext.push(target)
			}
		}
		q += 1
	}

	const rawCount = stateExprs.length
	const rawAccept = new Uint8Array(rawCount)
	for (let i = 1; i < rawCount; i += 1) {
		if (store.isNullable(stateExprs[i] ?? NOTHING_ID)) {
			rawAccept[i] = 1
		}
	}

	const pruned = pruneDeadStates(rawCount, classes, rawNext, rawAccept)
	const startLive = pruned.oldToLive[1] ?? 0
	if (startLive === 0) {
		return {
			stateCount: 1,
			startState: 0,
			next: new Uint16Array(classes),
			accept: new Uint8Array(1)
		}
	}

	const groups: string[] = ["D"]
	for (let lq = 1; lq < pruned.liveCount; lq += 1) {
		const oq = pruned.liveToOld[lq] ?? 0
		groups.push(rawAccept[oq] === 1 ? "A" : "N")
	}

	const min = hopcroftMinimize(pruned.liveCount, startLive, classes, pruned.prunedNext, groups)
	const accept = new Uint8Array(min.stateCount)
	for (let mq = 1; mq < min.stateCount; mq += 1) {
		const lq = min.repState[mq] ?? 0
		const oq = pruned.liveToOld[lq] ?? 0
		accept[mq] = rawAccept[oq] ?? 0
	}

	return {
		stateCount: min.stateCount,
		startState: min.startState,
		next: min.next,
		accept
	}
}

/** Finds shortest byte sequence accepted by an `IndividualDfa`, or `null` if its language is empty. */
function findShortestAccepted(
	dfa: IndividualDfa,
	classes: number,
	classRep: Uint8Array
): Uint8Array | null {
	if (dfa.startState === 0) return null
	if (dfa.accept[dfa.startState] === 1) return new Uint8Array(0)

	const visited = new Uint8Array(dfa.stateCount)
	const parent = new Int32Array(dfa.stateCount)
	const parentByte = new Uint8Array(dfa.stateCount)
	visited[dfa.startState] = 1
	parent[dfa.startState] = -1

	const queue: number[] = [dfa.startState]
	let head = 0
	while (head < queue.length) {
		const q = queue[head] ?? 0
		head += 1
		const base = q * classes
		for (let c = 0; c < classes; c += 1) {
			const t = dfa.next[base + c] ?? 0
			if (t === 0 || visited[t] === 1) continue
			visited[t] = 1
			parent[t] = q
			parentByte[t] = classRep[c] ?? 0
			if (dfa.accept[t] === 1) {
				const bytes: number[] = []
				let cur = t
				while (cur !== dfa.startState && cur >= 0) {
					bytes.push(parentByte[cur] ?? 0)
					cur = parent[cur] ?? -1
				}
				bytes.reverse()
				return new Uint8Array(bytes)
			}
			queue.push(t)
		}
	}
	return null
}

/**
 * Checks if the subgraph of non-accepting live states is acyclic via Kahn's topological sort,
 * and returns the longest path length in that DAG when acyclic.
 */
function checkRepsFree(
	stateCount: number,
	classes: number,
	next: Uint16Array,
	accept: Int32Array
): { readonly repsFree: boolean; readonly maxNonAcceptDepth: number } {
	let nonAccCount = 0
	const inDegree = new Int32Array(stateCount)
	for (let q = 1; q < stateCount; q += 1) {
		if ((accept[q] ?? -1) !== -1) continue
		nonAccCount += 1
		const base = q * classes
		for (let c = 0; c < classes; c += 1) {
			const t = next[base + c] ?? 0
			if (t !== 0 && (accept[t] ?? -1) === -1) {
				inDegree[t] = (inDegree[t] ?? 0) + 1
			}
		}
	}
	if (nonAccCount === 0) {
		return { repsFree: true, maxNonAcceptDepth: 0 }
	}

	const queue: number[] = []
	const depth = new Int32Array(stateCount)
	for (let q = 1; q < stateCount; q += 1) {
		if ((accept[q] ?? -1) === -1 && (inDegree[q] ?? 0) === 0) {
			queue.push(q)
			depth[q] = 1
		}
	}

	let popped = 0
	let maxDepth = 0
	let head = 0
	while (head < queue.length) {
		const q = queue[head] ?? 0
		head += 1
		popped += 1
		const d = depth[q] ?? 1
		if (d > maxDepth) maxDepth = d
		const base = q * classes
		for (let c = 0; c < classes; c += 1) {
			const t = next[base + c] ?? 0
			if (t !== 0 && (accept[t] ?? -1) === -1) {
				const nextDepth = d + 1
				if (nextDepth > (depth[t] ?? 0)) depth[t] = nextDepth
				const rem = (inDegree[t] ?? 0) - 1
				inDegree[t] = rem
				if (rem === 0) {
					queue.push(t)
				}
			}
		}
	}

	return { repsFree: popped === nonAccCount, maxNonAcceptDepth: maxDepth }
}

/**
 * Compiles individual DFAs, combined multi-RE derivative-vector DFA, zombie pruning, Hopcroft
 * minimization, `repsFree`, `shadowed`, and exact regular-language queries.
 */
export function buildTokenDfas(
	store: ExprStore,
	allTokens: readonly CompiledTokenMeta[],
	parseTokens: readonly CompiledTokenMeta[],
	minterms: ByteMinterms
): CompiledDfaBundle {
	const { classes, byteClass, classRep } = minterms
	const tokenCount = allTokens.length

	// 1. Build individual minimized DFAs (enforces per-token state limit <= 65,535)
	const individualDfas: IndividualDfa[] = []
	const individualDfaStates: number[] = []
	for (let i = 0; i < tokenCount; i += 1) {
		const meta = allTokens[i]
		if (meta === undefined) continue
		const dfa = buildIndividualDfa(store, meta.exprId, classes, meta.name)
		individualDfas.push(dfa)
		// Count live states (excluding DEAD = 0) or 1 if empty
		individualDfaStates.push(dfa.stateCount > 1 ? dfa.stateCount - 1 : 1)
	}

	// 2. Build combined multi-RE derivative-vector DFA
	store.setCurrentKind(null)
	const hasAnyOverlap = allTokens.some((t) => t.overlap)

	const startVec: number[] = []
	let allNothing = true
	for (let i = 0; i < tokenCount; i += 1) {
		const e = allTokens[i]?.exprId ?? NOTHING_ID
		startVec.push(e)
		if (e !== NOTHING_ID) allNothing = false
	}

	let stateCount = 1
	let startState = 0
	let next: Uint16Array = new Uint16Array(classes)
	let accept: Int32Array = new Int32Array([-1])
	let overlapKinds: readonly (readonly number[] | null)[] | null = hasAnyOverlap ? [null] : null

	if (!allNothing) {
		const vecToState = new Map<string, number>()
		const stateVecs: (readonly number[])[] = [[], startVec]
		vecToState.set(startVec.join(","), 1)
		const rawNext: number[] = Array.from({ length: classes }, () => 0)

		let q = 1
		while (q < stateVecs.length) {
			const vec = stateVecs[q]
			if (vec === undefined) break
			for (let c = 0; c < classes; c += 1) {
				const nextVec: number[] = Array.from({ length: tokenCount }, () => NOTHING_ID)
				let allDead = true
				for (let i = 0; i < tokenCount; i += 1) {
					const ei = vec[i] ?? NOTHING_ID
					const di = ei === NOTHING_ID ? NOTHING_ID : store.derivativeByClass(ei, c)
					nextVec[i] = di
					if (di !== NOTHING_ID) allDead = false
				}
				if (allDead) {
					rawNext.push(0)
				} else {
					const key = nextVec.join(",")
					let target = vecToState.get(key)
					if (target === undefined) {
						target = stateVecs.length
						if (target >= MAX_DFA_STATES) {
							throw new AutomatonTooLargeError(null, store.nodeCount, target)
						}
						vecToState.set(key, target)
						stateVecs.push(nextVec)
					}
					rawNext.push(target)
				}
			}
			q += 1
		}

		// 3. Tag accepting states (declaration-order priority + Schrödinger overlap semantics)
		const rawCount = stateVecs.length
		const rawIsAccepting = new Uint8Array(rawCount)
		const rawAccept = new Int32Array(rawCount)
		rawAccept.fill(-1)
		const rawOverlap: (readonly number[] | null)[] | null = hasAnyOverlap
			? Array.from({ length: rawCount }, () => null)
			: null

		for (let rq = 1; rq < rawCount; rq += 1) {
			const vec = stateVecs[rq]
			if (vec === undefined) continue
			let firstDecl = -1
			for (let i = 0; i < tokenCount; i += 1) {
				if (store.isNullable(vec[i] ?? NOTHING_ID)) {
					firstDecl = i
					break
				}
			}
			if (firstDecl === -1) continue
			rawIsAccepting[rq] = 1
			const firstMeta = allTokens[firstDecl]
			if (firstMeta === undefined || !hasAnyOverlap || firstMeta.isSkip) {
				rawAccept[rq] = firstDecl
				continue
			}

			// Collect all co-accepting `overlap: true` parse tokens plus the highest-priority
			// non-overlap parse token, preserving declaration order.
			const selectedKindIds: number[] = []
			let firstPrimaryDecl = -1
			let tookNonOverlap = false
			for (let i = firstDecl; i < tokenCount; i += 1) {
				const meta = allTokens[i]
				if (meta === undefined || meta.isSkip) continue
				if (!store.isNullable(vec[i] ?? NOTHING_ID)) continue
				if (meta.overlap) {
					if (firstPrimaryDecl === -1) firstPrimaryDecl = i
					selectedKindIds.push(meta.parseKindId)
				} else if (!tookNonOverlap) {
					tookNonOverlap = true
					if (firstPrimaryDecl === -1) firstPrimaryDecl = i
					selectedKindIds.push(meta.parseKindId)
				}
			}
			rawAccept[rq] = firstPrimaryDecl >= 0 ? firstPrimaryDecl : firstDecl
			if (rawOverlap !== null && selectedKindIds.length >= 2) {
				rawOverlap[rq] = selectedKindIds
			}
		}

		// 4. Reverse-BFS zombie pruning
		const pruned = pruneDeadStates(rawCount, classes, rawNext, rawIsAccepting)
		const startLive = pruned.oldToLive[1] ?? 0
		if (startLive !== 0) {
			// 5. Hopcroft minimization preserving distinct (accept[q], overlapKinds[q])
			const groups: string[] = ["D"]
			for (let lq = 1; lq < pruned.liveCount; lq += 1) {
				const oq = pruned.liveToOld[lq] ?? 0
				const acc = rawAccept[oq] ?? -1
				if (acc < 0) {
					groups.push("N")
				} else {
					const ov = rawOverlap?.[oq] ?? null
					groups.push(ov !== null ? `A:${acc}:${ov.join(",")}` : `A:${acc}`)
				}
			}

			const min = hopcroftMinimize(pruned.liveCount, startLive, classes, pruned.prunedNext, groups)
			stateCount = min.stateCount
			startState = min.startState
			next = min.next
			accept = new Int32Array(stateCount)
			accept.fill(-1)
			const minOverlap: (readonly number[] | null)[] | null = hasAnyOverlap
				? Array.from({ length: stateCount }, () => null)
				: null
			for (let mq = 1; mq < stateCount; mq += 1) {
				const lq = min.repState[mq] ?? 0
				const oq = pruned.liveToOld[lq] ?? 0
				accept[mq] = rawAccept[oq] ?? -1
				if (minOverlap !== null && rawOverlap !== null) {
					minOverlap[mq] = rawOverlap[oq] ?? null
				}
			}
			overlapKinds = minOverlap
		}
	}

	// 6. Compute repsFree & maxNonAcceptDepth
	const { repsFree, maxNonAcceptDepth } = checkRepsFree(stateCount, classes, next, accept)

	// 7. Detect shadowed tokens
	const seenDecl = new Uint8Array(tokenCount)
	for (let q = 1; q < stateCount; q += 1) {
		const acc = accept[q] ?? -1
		if (acc >= 0) seenDecl[acc] = 1
		const ov = overlapKinds?.[q] ?? null
		if (ov !== null) {
			for (let i = 0; i < ov.length; i += 1) {
				const pkId = ov[i]
				if (pkId !== undefined) {
					const meta = parseTokens[pkId]
					if (meta !== undefined) seenDecl[meta.declIndex] = 1
				}
			}
		}
	}

	const shadowed: ShadowedTokenInfo[] = []
	for (let i = 0; i < tokenCount; i += 1) {
		if (seenDecl[i] === 1) continue
		const meta = allTokens[i]
		const indDfa = individualDfas[i]
		if (meta === undefined || indDfa === undefined) continue
		const sample = findShortestAccepted(indDfa, classes, classRep)
		let shadowedBy = meta.name
		if (sample !== null && startState !== 0) {
			let q = startState
			for (let k = 0; k < sample.length; k += 1) {
				const b = sample[k] ?? 0
				q = next[q * classes + (byteClass[b] ?? 0)] ?? 0
				if (q === 0) break
			}
			const winner = accept[q] ?? -1
			if (winner >= 0) {
				shadowedBy = allTokens[winner]?.name ?? meta.name
			}
		}
		shadowed.push({ kind: meta.name, shadowedBy })
	}

	// 8. Exact regular-language queries backed by individual & combined DFAs
	const matchesPriority = (q: number, declIdx: number): boolean => {
		if ((accept[q] ?? -1) === declIdx) return true
		const ov = overlapKinds?.[q] ?? null
		if (ov === null) return false
		const meta = allTokens[declIdx]
		if (meta === undefined || meta.isSkip) return false
		return ov.includes(meta.parseKindId)
	}

	// Lazily cached shortest byte path from startState to every state q in combined DFA,
	// plus reverse adjacency list of combined DFA.
	let cachedShortestFromStart: (Uint8Array | null)[] | null = null
	let cachedRevAdj: { readonly from: number; readonly cls: number }[][] | null = null

	const getRevAdj = (): { readonly from: number; readonly cls: number }[][] => {
		if (cachedRevAdj !== null) return cachedRevAdj
		const rev: { readonly from: number; readonly cls: number }[][] = []
		for (let q = 0; q < stateCount; q += 1) rev.push([])
		for (let q = 1; q < stateCount; q += 1) {
			const base = q * classes
			for (let c = 0; c < classes; c += 1) {
				const t = next[base + c] ?? 0
				if (t !== 0) rev[t]?.push({ from: q, cls: c })
			}
		}
		cachedRevAdj = rev
		return rev
	}

	const getShortestFromStart = (): (Uint8Array | null)[] => {
		if (cachedShortestFromStart !== null) return cachedShortestFromStart
		const paths: (Uint8Array | null)[] = Array.from({ length: stateCount }, () => null)
		if (startState === 0) {
			cachedShortestFromStart = paths
			return paths
		}
		const visited = new Uint8Array(stateCount)
		visited[startState] = 1
		paths[startState] = new Uint8Array(0)
		const queue: number[] = [startState]
		let head = 0
		while (head < queue.length) {
			const q = queue[head] ?? 0
			head += 1
			const base = q * classes
			for (let c = 0; c < classes; c += 1) {
				const t = next[base + c] ?? 0
				if (t === 0 || visited[t] === 1) continue
				visited[t] = 1
				const prevPath = paths[q] ?? new Uint8Array(0)
				const nextPath = new Uint8Array(prevPath.length + 1)
				nextPath.set(prevPath, 0)
				nextPath[prevPath.length] = classRep[c] ?? 0
				paths[t] = nextPath
				queue.push(t)
			}
		}
		cachedShortestFromStart = paths
		return paths
	}

	const computeShortestSuffixTo = (
		declIdx: number
	): {
		readonly canReach: Uint8Array
		readonly nextState: Int32Array
		readonly nextByte: Uint8Array
	} => {
		const canReach = new Uint8Array(stateCount)
		const nextState = new Int32Array(stateCount)
		nextState.fill(-1)
		const nextByte = new Uint8Array(stateCount)
		const queue: number[] = []
		for (let q = 1; q < stateCount; q += 1) {
			if (matchesPriority(q, declIdx)) {
				canReach[q] = 1
				queue.push(q)
			}
		}
		const rev = getRevAdj()
		let head = 0
		while (head < queue.length) {
			const q = queue[head] ?? 0
			head += 1
			const preds = rev[q]
			if (preds === undefined) continue
			for (let i = 0; i < preds.length; i += 1) {
				const edge = preds[i]
				if (edge === undefined) continue
				if (canReach[edge.from] === 0) {
					canReach[edge.from] = 1
					nextState[edge.from] = q
					nextByte[edge.from] = classRep[edge.cls] ?? 0
					queue.push(edge.from)
				}
			}
		}
		return { canReach, nextState, nextByte }
	}

	const tokensOverlap = (declIndexA: number, declIndexB: number): boolean => {
		const dfaA = individualDfas[declIndexA]
		const dfaB = individualDfas[declIndexB]
		if (dfaA === undefined || dfaB === undefined) return false
		if (dfaA.startState === 0 || dfaB.startState === 0) return false
		const visited = new Int2Set(64)
		visited.add(dfaA.startState, dfaB.startState)
		const qA: number[] = [dfaA.startState]
		const qB: number[] = [dfaB.startState]
		let head = 0
		while (head < qA.length) {
			const a = qA[head] ?? 0
			const b = qB[head] ?? 0
			head += 1
			if (dfaA.accept[a] === 1 && dfaB.accept[b] === 1) return true
			const baseA = a * classes
			const baseB = b * classes
			for (let c = 0; c < classes; c += 1) {
				const na = dfaA.next[baseA + c] ?? 0
				const nb = dfaB.next[baseB + c] ?? 0
				if (na !== 0 && nb !== 0 && visited.add(na, nb)) {
					qA.push(na)
					qB.push(nb)
				}
			}
		}
		return false
	}

	const checkGluing = (
		declIndexA: number,
		declIndexB: number,
		followDecls?: readonly number[]
	): GluingWitness | null => {
		if (startState === 0) return null
		const reachB = computeShortestSuffixTo(declIndexB)
		if (reachB.canReach[startState] === 0) return null

		let followFirstClasses: Uint8Array | null = null
		if (followDecls !== undefined) {
			followFirstClasses = new Uint8Array(classes)
			for (let f = 0; f < followDecls.length; f += 1) {
				const fDecl = followDecls[f]
				if (fDecl === undefined) continue
				const reachF = computeShortestSuffixTo(fDecl)
				const startBase = startState * classes
				for (let c = 0; c < classes; c += 1) {
					const n = next[startBase + c] ?? 0
					if (n !== 0 && reachF.canReach[n] === 1) {
						followFirstClasses[c] = 1
					}
				}
			}
		}

		const fromStart = getShortestFromStart()
		const aStates: number[] = []
		for (let q = 1; q < stateCount; q += 1) {
			if (matchesPriority(q, declIndexA) && fromStart[q] !== null) {
				aStates.push(q)
			}
		}
		if (aStates.length === 0) return null
		aStates.sort((x, y) => (fromStart[x]?.length ?? 0) - (fromStart[y]?.length ?? 0))

		// Product BFS over (q1 in D starting from Q_A, q2 in D starting from startState)
		// requiring >= 1 byte (non-empty x in R_A ∩ Pref(L'_B) or Pref+(R_A) ∩ L'_B)
		const visited = new Int2Set(128)
		const nodeQ1: number[] = []
		const nodeQ2: number[] = []
		const nodeParent: number[] = []
		const nodeByte: number[] = []
		const nodeOriginA: number[] = []
		const nodeDepth: number[] = []

		// Seed depth=0 without inserting into `visited` so a 1-step self-loop back to
		// (qa, startState) (e.g. A=/a+/, B=/a*b/) is still explored at depth=1.
		for (let i = 0; i < aStates.length; i += 1) {
			const qa = aStates[i] ?? 0
			nodeQ1.push(qa)
			nodeQ2.push(startState)
			nodeParent.push(-1)
			nodeByte.push(0)
			nodeOriginA.push(qa)
			nodeDepth.push(0)
		}

		let head = 0
		while (head < nodeQ1.length) {
			const idx = head
			head += 1
			const q1 = nodeQ1[idx] ?? 0
			const q2 = nodeQ2[idx] ?? 0
			const depth = nodeDepth[idx] ?? 0

			if (depth >= 1) {
				const cond1 = (accept[q1] ?? -1) >= 0 && reachB.canReach[q2] === 1
				let cond2 = matchesPriority(q2, declIndexB)
				if (cond2 && followFirstClasses !== null && (accept[q1] ?? -1) < 0) {
					// q1 is a non-accepting proper prefix of a longer token; it only glues if some
					// token in FOLLOW(B) can actually continue q1 (otherwise maximal munch rolls back cleanly).
					let canContinue = false
					const base1Check = q1 * classes
					for (let c = 0; c < classes; c += 1) {
						if (followFirstClasses[c] === 1 && (next[base1Check + c] ?? 0) !== 0) {
							canContinue = true
							break
						}
					}
					if (!canContinue) {
						cond2 = false
					}
				}
				if (cond1 || cond2) {
					const originA = nodeOriginA[idx] ?? 0
					const prefixA = fromStart[originA] ?? new Uint8Array(0)
					const midBytes: number[] = []
					let cur = idx
					while (cur >= 0 && (nodeParent[cur] ?? -1) >= 0) {
						midBytes.push(nodeByte[cur] ?? 0)
						cur = nodeParent[cur] ?? -1
					}
					midBytes.reverse()
					const suffixB = cond2
						? new Uint8Array(0)
						: reconstructSuffix(q2, reachB.nextState, reachB.nextByte)
					const witnessBytes = new Uint8Array(prefixA.length + midBytes.length + suffixB.length)
					witnessBytes.set(prefixA, 0)
					witnessBytes.set(midBytes, prefixA.length)
					witnessBytes.set(suffixB, prefixA.length + midBytes.length)
					return { witness: decodeUtf8(witnessBytes) }
				}
			}

			const base1 = q1 * classes
			const base2 = q2 * classes
			for (let c = 0; c < classes; c += 1) {
				const n1 = next[base1 + c] ?? 0
				if (n1 === 0) continue
				const n2 = next[base2 + c] ?? 0
				if (n2 === 0 || reachB.canReach[n2] === 0) continue
				if (visited.add(n1, n2)) {
					nodeQ1.push(n1)
					nodeQ2.push(n2)
					nodeParent.push(idx)
					nodeByte.push(classRep[c] ?? 0)
					nodeOriginA.push(nodeOriginA[idx] ?? 0)
					nodeDepth.push(depth + 1)
				}
			}
		}

		return null
	}

	const checkRollbackHazard = (
		declIndexA: number,
		declIndexB: number,
		expectedDecls: readonly number[]
	): RollbackWitness | null => {
		if (startState === 0 || expectedDecls.length === 0) return null
		const expectedMask = new Uint8Array(tokenCount)
		let hasA = false
		for (let i = 0; i < expectedDecls.length; i += 1) {
			const d = expectedDecls[i]
			if (d !== undefined && d >= 0 && d < tokenCount) {
				expectedMask[d] = 1
				if (d === declIndexA) hasA = true
			}
		}
		if (!hasA) return null

		const reachB = computeShortestSuffixTo(declIndexB)
		if (reachB.canReach[startState] === 0) return null

		// Collect first minterm classes of L'_B
		const firstClassesB: number[] = []
		const startBase = startState * classes
		for (let c = 0; c < classes; c += 1) {
			const t = next[startBase + c] ?? 0
			if (t !== 0 && reachB.canReach[t] === 1) {
				firstClassesB.push(c)
			}
		}
		if (firstClassesB.length === 0) return null

		// Helper: does state q accept any token in expectedDecls?
		const isAcceptingExpected = (q: number): number => {
			const acc = accept[q] ?? -1
			if (acc >= 0 && expectedMask[acc] === 1) return acc
			const ov: readonly number[] | null = overlapKinds?.[q] ?? null
			if (ov !== null) {
				for (const pk of ov) {
					const decl = parseTokens[pk]?.declIndex ?? -1
					if (decl >= 0 && expectedMask[decl] === 1) return decl
				}
			}
			return -1
		}

		// Reverse-BFS on combined DFA to find every state that can reach an accepting state of E,
		// recording the smallest declaration index in E reachable from each state.
		const trapDecl = new Int32Array(stateCount)
		trapDecl.fill(-1)
		const queue: number[] = []
		for (let q = 1; q < stateCount; q += 1) {
			const matched = isAcceptingExpected(q)
			if (matched >= 0) {
				trapDecl[q] = matched
				queue.push(q)
			}
		}
		const rev = getRevAdj()
		let head = 0
		while (head < queue.length) {
			const q = queue[head] ?? 0
			head += 1
			const td = trapDecl[q] ?? -1
			const preds = rev[q]
			if (preds === undefined) continue
			for (let i = 0; i < preds.length; i += 1) {
				const edge = preds[i]
				if (edge === undefined) continue
				const prevTd = trapDecl[edge.from] ?? -1
				if (prevTd === -1) {
					trapDecl[edge.from] = td
					queue.push(edge.from)
				} else if (td >= 0 && td < prevTd) {
					trapDecl[edge.from] = td
					queue.push(edge.from)
				}
			}
		}

		const fromStart = getShortestFromStart()
		const aStates: number[] = []
		for (let q = 1; q < stateCount; q += 1) {
			if (matchesPriority(q, declIndexA) && fromStart[q] !== null) {
				aStates.push(q)
			}
		}
		aStates.sort((x, y) => (fromStart[x]?.length ?? 0) - (fromStart[y]?.length ?? 0))

		for (let i = 0; i < aStates.length; i += 1) {
			const qa = aStates[i] ?? 0
			const baseA = qa * classes
			for (let j = 0; j < firstClassesB.length; j += 1) {
				const c = firstClassesB[j] ?? 0
				const qNext = next[baseA + c] ?? 0
				if (qNext === 0) continue
				if (isAcceptingExpected(qNext) >= 0) continue
				const trap = trapDecl[qNext] ?? -1
				if (trap >= 0) {
					const prefixA = fromStart[qa] ?? new Uint8Array(0)
					const bAfterFirst = next[startBase + c] ?? 0
					const bTail = reconstructSuffix(bAfterFirst, reachB.nextState, reachB.nextByte)
					const witnessBytes = new Uint8Array(prefixA.length + 1 + bTail.length)
					witnessBytes.set(prefixA, 0)
					witnessBytes[prefixA.length] = classRep[c] ?? 0
					witnessBytes.set(bTail, prefixA.length + 1)
					return {
						trapToken: allTokens[trap]?.name ?? "",
						witness: decodeUtf8(witnessBytes)
					}
				}
			}
		}

		return null
	}

	return {
		classes,
		byteClass,
		classRep,
		stateCount,
		startState,
		next,
		accept,
		overlapKinds,
		repsFree,
		maxNonAcceptDepth,
		shadowed,
		individualDfas,
		individualDfaStates,
		tokensOverlap,
		checkGluing,
		checkRollbackHazard
	}
}
