import type { Token } from "../errors.ts"
import { recoverKind, recoverSkipKind } from "../internal/erased.ts"
import { TESTING_CONFIG } from "../internal/testing.ts"
import type { ByteEdit, Span } from "../span.ts"
import type {
	CompiledTokenMeta,
	LexOptions,
	LexResult,
	RelexResult,
	TokenSetInternal,
	TriviaMode,
	TriviaPiece,
	TriviaTable
} from "./types.ts"
import { createToken, createTriviaPiece, utf8ScalarWidth } from "./utf8.ts"

/**
 * Zero-HeapNumber flat open-addressed Int32Array map `(state, byteOffset) -> maxInspectedReach`
 * for Reps (1998) linear-time lexing + exact lookahead tracking.
 * Allocated lazily ONLY when `repsFree === false` and a scan actually backtracks.
 */
class FailMemo {
	private mask: number
	private size = 0
	private k0: Int32Array
	private k1: Int32Array
	private vals: Int32Array
	private used: Uint8Array

	constructor(initialCapacity = 64) {
		let cap = 16
		while (cap < initialCapacity) cap <<= 1
		this.mask = cap - 1
		this.k0 = new Int32Array(cap)
		this.k1 = new Int32Array(cap)
		this.vals = new Int32Array(cap)
		this.used = new Uint8Array(cap)
	}

	get(a: number, b: number): number {
		const mask = this.mask
		const k0 = this.k0
		const k1 = this.k1
		const used = this.used
		let idx = hash2(a, b) & mask
		while (true) {
			if (used[idx] === 0) return -1
			if (k0[idx] === a && k1[idx] === b) return this.vals[idx] ?? -1
			idx = (idx + 1) & mask
		}
	}

	set(a: number, b: number, value: number): void {
		if ((this.size + 1) * 10 >= (this.mask + 1) * 7) {
			this.grow()
		}
		const mask = this.mask
		const k0 = this.k0
		const k1 = this.k1
		const vals = this.vals
		const used = this.used
		let idx = hash2(a, b) & mask
		while (true) {
			if (used[idx] === 0) {
				used[idx] = 1
				k0[idx] = a
				k1[idx] = b
				vals[idx] = value
				this.size += 1
				return
			}
			if (k0[idx] === a && k1[idx] === b) {
				vals[idx] = value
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
		const oldUsed = this.used
		this.mask = newCap - 1
		this.k0 = new Int32Array(newCap)
		this.k1 = new Int32Array(newCap)
		this.vals = new Int32Array(newCap)
		this.used = new Uint8Array(newCap)
		this.size = 0
		for (let i = 0; i < oldCap; i += 1) {
			if (oldUsed[i] === 1) {
				this.set(oldK0[i] ?? 0, oldK1[i] ?? 0, oldVals[i] ?? 0)
			}
		}
	}
}

function hash2(a: number, b: number): number {
	let h = Math.imul(a ^ 0x9e3779b9, 0x85ebca6b)
	h = Math.imul(h ^ b, 0xc2b2ae35)
	return (h ^ (h >>> 16)) | 0
}

type GapEntry<SK extends string> =
	| { readonly tag: "skip"; readonly piece: TriviaPiece<SK> }
	| { readonly tag: "invalid" }

function hasNewlineByte(bytes: Uint8Array): boolean {
	for (let i = 0; i < bytes.length; i += 1) {
		const b = bytes[i]
		if (b === 0x0a || b === 0x0d) return true
	}
	return false
}

function splitGapTrivia<SK extends string>(
	gap: readonly GapEntry<SK>[],
	hasPrevToken: boolean,
	mode: "roslyn" | "swift"
): { readonly prevTrailing: TriviaPiece<SK>[]; readonly nextLeading: TriviaPiece<SK>[] } {
	const prevTrailing: TriviaPiece<SK>[] = []
	const nextLeading: TriviaPiece<SK>[] = []
	let toTrailing = hasPrevToken

	for (let i = 0; i < gap.length; i += 1) {
		const entry = gap[i]
		if (entry === undefined) continue
		if (entry.tag === "invalid") {
			toTrailing = false
			continue
		}
		if (toTrailing) {
			const nl = hasNewlineByte(entry.piece.bytes)
			if (mode === "roslyn") {
				prevTrailing.push(entry.piece)
				if (nl) toTrailing = false
			} else {
				if (nl) {
					toTrailing = false
					nextLeading.push(entry.piece)
				} else {
					prevTrailing.push(entry.piece)
				}
			}
		} else {
			nextLeading.push(entry.piece)
		}
	}

	return { prevTrailing, nextLeading }
}

function shiftToken<K extends string>(
	tok: Token<K>,
	delta: number,
	newInput: Uint8Array
): Token<K> {
	const start = tok.span.start + delta
	const end = tok.span.end + delta
	return createToken(
		tok.kind,
		{ start, end },
		tok.origin,
		newInput.subarray(start, end),
		tok.altKinds
	)
}

function shiftTriviaList<SK extends string>(
	list: readonly TriviaPiece<SK>[],
	delta: number,
	newInput: Uint8Array
): TriviaPiece<SK>[] {
	const out: TriviaPiece<SK>[] = []
	for (let i = 0; i < list.length; i += 1) {
		const p = list[i]
		if (p === undefined) continue
		const start = p.span.start + delta
		const end = p.span.end + delta
		out.push(createTriviaPiece(p.kind, { start, end }, newInput.subarray(start, end)))
	}
	return out
}

function tokensEqual<K extends string>(a: Token<K>, b: Token<K>): boolean {
	if (a.kind !== b.kind || a.span.start !== b.span.start || a.span.end !== b.span.end) {
		return false
	}
	if (a.bytes.length !== b.bytes.length) return false
	for (let i = 0; i < a.bytes.length; i += 1) {
		if (a.bytes[i] !== b.bytes[i]) return false
	}
	const aa = a.altKinds
	const ba = b.altKinds
	if (aa === undefined && ba === undefined) return true
	if (aa === undefined || ba === undefined || aa.length !== ba.length) return false
	for (let i = 0; i < aa.length; i += 1) {
		if (aa[i] !== ba[i]) return false
	}
	return true
}

export interface LexerDriverConfig {
	readonly internal: TokenSetInternal
	readonly maxNonAcceptDepth: number
}

/** Creates `lex`, `relex`, and `pullLex` backed by the compiled DFA tables. */
export function createLexerOps<K extends string, SK extends string>(
	config: LexerDriverConfig
): {
	readonly lex: (input: Uint8Array, options?: LexOptions) => LexResult<K, SK>
	readonly relex: (
		prev: LexResult<K, SK>,
		newInput: Uint8Array,
		edit: ByteEdit,
		options?: LexOptions
	) => RelexResult<K, SK>
	readonly pullLex: TokenSetInternal["pullLex"]
} {
	const { internal, maxNonAcceptDepth } = config
	const {
		allTokens,
		parseTokens,
		classes,
		byteClass,
		startState,
		next,
		accept,
		overlapKinds,
		repsFree
	} = internal

	// Precompute typed altKinds arrays per DFA state so overlap token emission does zero per-token allocation
	const overlapNames: readonly (readonly K[] | null)[] | null =
		overlapKinds === null
			? null
			: overlapKinds.map((ids) =>
					ids === null ? null : ids.map((id) => recoverKind<K>(parseTokens[id]?.name ?? ""))
				)

	const makeTokenAt = (
		meta: CompiledTokenMeta,
		acceptState: number,
		start: number,
		end: number,
		input: Uint8Array
	): Token<K> => {
		const altNames = overlapNames?.[acceptState] ?? null
		const kind = recoverKind<K>(meta.name)
		const bytes = input.subarray(start, end)
		if (altNames !== null) {
			return createToken(kind, { start, end }, "source", bytes, altNames)
		}
		return createToken(kind, { start, end }, "source", bytes)
	}

	const scanOne = (
		input: Uint8Array,
		pos: number,
		len: number,
		failMemoRef: { memo: FailMemo | null },
		trailStates: number[],
		trailOffsets: number[]
	): { readonly acceptState: number; readonly end: number; readonly reach: number } => {
		const counters = TESTING_CONFIG.counters
		if (startState === 0) {
			if (counters !== null) counters.dfaSteps += 1
			return { acceptState: -1, end: -1, reach: pos + 1 }
		}

		if (repsFree) {
			let state = startState
			let cur = pos
			let lastAccept = -1
			let lastEnd = -1
			while (cur < len) {
				const b = input[cur] ?? 0
				const c = byteClass[b] ?? 0
				if (counters !== null) counters.dfaSteps += 1
				state = next[state * classes + c] ?? 0
				cur += 1
				if (state === 0) break
				if ((accept[state] ?? -1) >= 0) {
					lastAccept = state
					lastEnd = cur
				}
			}
			const reach = state === 0 ? cur : len + 1
			return { acceptState: lastAccept, end: lastEnd, reach }
		}

		let state = startState
		let cur = pos
		let lastAccept = -1
		let lastEnd = -1
		let hitMemo = false
		let reach = 0
		trailStates.length = 0
		trailOffsets.length = 0

		while (cur < len) {
			const b = input[cur] ?? 0
			const c = byteClass[b] ?? 0
			if (counters !== null) counters.dfaSteps += 1
			state = next[state * classes + c] ?? 0
			cur += 1
			if (state === 0) {
				reach = cur
				break
			}
			if ((accept[state] ?? -1) >= 0) {
				lastAccept = state
				lastEnd = cur
				trailStates.length = 0
				trailOffsets.length = 0
			} else {
				const memo = failMemoRef.memo
				if (memo !== null) {
					const memoReach = memo.get(state, cur)
					if (memoReach >= 0) {
						reach = memoReach
						hitMemo = true
						break
					}
				}
				trailStates.push(state)
				trailOffsets.push(cur)
			}
		}
		if (!hitMemo && state !== 0) {
			reach = len + 1
		}
		if (trailStates.length > 0) {
			let memo = failMemoRef.memo
			if (memo === null) {
				memo = new FailMemo(64)
				failMemoRef.memo = memo
			}
			for (let i = 0; i < trailStates.length; i += 1) {
				memo.set(trailStates[i] ?? 0, trailOffsets[i] ?? 0, reach)
			}
		}
		return { acceptState: lastAccept, end: lastEnd, reach }
	}

	const lex = (input: Uint8Array, options?: LexOptions): LexResult<K, SK> => {
		const triviaMode: TriviaMode = options?.trivia ?? "none"
		const collectTrivia = triviaMode !== "none"
		const len = input.length

		const tokens: Token<K>[] = []
		const invalid: Span[] = []
		const lookaheadList: number[] = []
		const leading: TriviaPiece<SK>[][] = []
		const trailing: TriviaPiece<SK>[][] = []
		let eofTrivia: TriviaPiece<SK>[] = []
		const gap: GapEntry<SK>[] = []

		const failMemoRef: { memo: FailMemo | null } = { memo: null }
		const trailStates: number[] = []
		const trailOffsets: number[] = []

		let pos = 0
		let invStart = -1
		let gapMaxReach = 0

		const flushInvalid = (endPos: number): void => {
			if (invStart >= 0) {
				invalid.push({ start: invStart, end: endPos })
				if (collectTrivia) {
					gap.push({ tag: "invalid" })
				}
				invStart = -1
			}
		}

		while (pos < len) {
			const scan = scanOne(input, pos, len, failMemoRef, trailStates, trailOffsets)
			if (scan.acceptState >= 0) {
				flushInvalid(pos)
				const declIdx = accept[scan.acceptState] ?? -1
				const meta = allTokens[declIdx]
				if (meta !== undefined) {
					if (meta.isSkip) {
						if (scan.reach > gapMaxReach) gapMaxReach = scan.reach
						if (collectTrivia) {
							const piece = createTriviaPiece(
								recoverSkipKind<SK>(meta.name),
								{ start: pos, end: scan.end },
								input.subarray(pos, scan.end)
							)
							gap.push({ tag: "skip", piece })
						}
					} else {
						if (collectTrivia) {
							const split = splitGapTrivia(gap, tokens.length > 0, triviaMode)
							if (tokens.length > 0) {
								trailing[tokens.length - 1] = split.prevTrailing
							}
							leading.push(split.nextLeading)
							trailing.push([])
							gap.length = 0
						}
						const tok = makeTokenAt(meta, scan.acceptState, pos, scan.end, input)
						tokens.push(tok)
						const effectiveReach = scan.reach > gapMaxReach ? scan.reach : gapMaxReach
						lookaheadList.push(effectiveReach - scan.end)
						gapMaxReach = 0
					}
					pos = scan.end
					continue
				}
			}

			if (scan.reach > gapMaxReach) gapMaxReach = scan.reach
			if (invStart < 0) invStart = pos
			pos += utf8ScalarWidth(input, pos)
		}

		flushInvalid(len)
		if (collectTrivia) {
			const split = splitGapTrivia(gap, tokens.length > 0, triviaMode)
			if (tokens.length > 0) {
				trailing[tokens.length - 1] = split.prevTrailing
			}
			eofTrivia = split.nextLeading
		}

		const lookahead = new Int32Array(lookaheadList)
		if (collectTrivia) {
			const trivia: TriviaTable<SK> = { leading, trailing, eof: eofTrivia }
			return { tokens, invalid, trivia, _lookahead: lookahead }
		}
		return { tokens, invalid, _lookahead: lookahead }
	}

	const relex = (
		prev: LexResult<K, SK>,
		newInput: Uint8Array,
		edit: ByteEdit,
		options?: LexOptions
	): RelexResult<K, SK> => {
		const triviaMode: TriviaMode = options?.trivia ?? "none"
		const collectTrivia = triviaMode !== "none"
		const prevTokens = prev.tokens
		const prevCount = prevTokens.length

		// Fallback to full lex when there are no prior tokens or trivia wasn't captured previously
		if (prevCount === 0 || (collectTrivia && prev.trivia === undefined)) {
			const result = lex(newInput, options)
			return {
				result,
				firstChangedToken: 0,
				oldChangedCount: prevCount,
				newChangedCount: result.tokens.length
			}
		}

		const delta = edit.newEndByte - edit.oldEndByte
		const len = newInput.length

		// 1. Find safe unchanged prefix `keepPrefix` (`0 <= keepPrefix <= prevCount`)
		// such that every token i < keepPrefix satisfies `end + lookahead <= edit.startByte`.
		let keepPrefix = 0
		if (edit.startByte > 0) {
			if (repsFree) {
				// Binary search for last token with span.end <= edit.startByte, then walk back
				// over the bounded `maxNonAcceptDepth + 1` window.
				let lo = 0
				let hi = prevCount
				while (lo < hi) {
					const mid = (lo + hi) >>> 1
					const t = prevTokens[mid]
					if (t !== undefined && t.span.end <= edit.startByte) {
						lo = mid + 1
					} else {
						hi = mid
					}
				}
				let candidate = lo
				const minCheckByte = edit.startByte - maxNonAcceptDepth - 2
				for (let i = lo - 1; i >= 0; i -= 1) {
					const t = prevTokens[i]
					if (t === undefined) break
					const la = prev._lookahead[i] ?? 0
					if (t.span.end + la > edit.startByte) {
						candidate = i
					}
					if (t.span.end < minCheckByte) break
				}
				keepPrefix = candidate
			} else {
				// General (non-repsFree) DFA: a single earlier token/gap can have unbounded lookahead,
				// so find the earliest token whose end + lookahead reaches past edit.startByte.
				keepPrefix = prevCount
				for (let i = 0; i < prevCount; i += 1) {
					const t = prevTokens[i]
					if (t === undefined) break
					const la = prev._lookahead[i] ?? 0
					if (t.span.end + la > edit.startByte) {
						keepPrefix = i
						break
					}
				}
			}
		}

		const resumeByte = keepPrefix > 0 ? (prevTokens[keepPrefix - 1]?.span.end ?? 0) : 0

		// Binary search for first old token with span.start >= edit.oldEndByte for realignment checks
		let oldScanIdx = keepPrefix
		{
			let lo = keepPrefix
			let hi = prevCount
			while (lo < hi) {
				const mid = (lo + hi) >>> 1
				const t = prevTokens[mid]
				if (t !== undefined && t.span.start < edit.oldEndByte) {
					lo = mid + 1
				} else {
					hi = mid
				}
			}
			oldScanIdx = lo
		}

		// 2. Scan forward from resumeByte until EOF or exact suffix boundary realignment
		const emittedTokens: Token<K>[] = []
		const emittedLookahead: number[] = []
		const emittedInvalid: Span[] = []
		const emittedLeading: TriviaPiece<SK>[][] = []
		const emittedTrailing: TriviaPiece<SK>[][] = []
		let updatedPrefixLastTrailing: TriviaPiece<SK>[] | null = null
		let emittedEofTrivia: TriviaPiece<SK>[] = []
		const gap: GapEntry<SK>[] = []

		const failMemoRef: { memo: FailMemo | null } = { memo: null }
		const trailStates: number[] = []
		const trailOffsets: number[] = []

		let pos = resumeByte
		let invStart = -1
		let gapMaxReach = 0
		let realignedOldIdx = -1

		const flushInvalid = (endPos: number): void => {
			if (invStart >= 0) {
				emittedInvalid.push({ start: invStart, end: endPos })
				if (collectTrivia) {
					gap.push({ tag: "invalid" })
				}
				invStart = -1
			}
		}

		while (pos < len) {
			const scan = scanOne(newInput, pos, len, failMemoRef, trailStates, trailOffsets)
			if (scan.acceptState >= 0) {
				flushInvalid(pos)
				const declIdx = accept[scan.acceptState] ?? -1
				const meta = allTokens[declIdx]
				if (meta !== undefined) {
					if (meta.isSkip) {
						if (scan.reach > gapMaxReach) gapMaxReach = scan.reach
						if (collectTrivia) {
							const piece = createTriviaPiece(
								recoverSkipKind<SK>(meta.name),
								{ start: pos, end: scan.end },
								newInput.subarray(pos, scan.end)
							)
							gap.push({ tag: "skip", piece })
						}
					} else {
						if (collectTrivia) {
							const hasPrevTok = emittedTokens.length > 0 || keepPrefix > 0
							const split = splitGapTrivia(gap, hasPrevTok, triviaMode)
							if (emittedTokens.length > 0) {
								emittedTrailing[emittedTokens.length - 1] = split.prevTrailing
							} else if (keepPrefix > 0) {
								updatedPrefixLastTrailing = split.prevTrailing
							}
							emittedLeading.push(split.nextLeading)
							emittedTrailing.push([])
							gap.length = 0
						}
						const tok = makeTokenAt(meta, scan.acceptState, pos, scan.end, newInput)
						emittedTokens.push(tok)
						const effectiveReach = scan.reach > gapMaxReach ? scan.reach : gapMaxReach
						emittedLookahead.push(effectiveReach - scan.end)
						gapMaxReach = 0

						// Check suffix realignment when token starts at or past edit.newEndByte
						if (pos >= edit.newEndByte) {
							const oldStart = pos - delta
							while (oldScanIdx < prevCount) {
								const cand = prevTokens[oldScanIdx]
								if (cand === undefined || cand.span.start >= oldStart) break
								oldScanIdx += 1
							}
							const cand = prevTokens[oldScanIdx]
							if (
								cand !== undefined &&
								cand.span.start === oldStart &&
								cand.span.end === scan.end - delta &&
								cand.kind === tok.kind
							) {
								realignedOldIdx = oldScanIdx
								pos = scan.end
								break
							}
						}
					}
					pos = scan.end
					continue
				}
			}

			if (scan.reach > gapMaxReach) gapMaxReach = scan.reach
			if (invStart < 0) invStart = pos
			pos += utf8ScalarWidth(newInput, pos)
		}

		// 3. Assemble final tokens, invalid spans, lookahead, and trivia
		const suffixStartOldIdx = realignedOldIdx >= 0 ? realignedOldIdx + 1 : prevCount
		const suffixCount = prevCount - suffixStartOldIdx

		const finalTokens: Token<K>[] = []
		const finalLookahead = new Int32Array(keepPrefix + emittedTokens.length + suffixCount)

		for (let i = 0; i < keepPrefix; i += 1) {
			const t = prevTokens[i]
			if (t !== undefined) finalTokens.push(t)
			finalLookahead[i] = prev._lookahead[i] ?? 0
		}
		for (let i = 0; i < emittedTokens.length; i += 1) {
			const t = emittedTokens[i]
			if (t !== undefined) finalTokens.push(t)
			finalLookahead[keepPrefix + i] = emittedLookahead[i] ?? 0
		}
		for (let i = suffixStartOldIdx; i < prevCount; i += 1) {
			const t = prevTokens[i]
			if (t !== undefined) {
				finalTokens.push(shiftToken(t, delta, newInput))
			}
			finalLookahead[keepPrefix + emittedTokens.length + (i - suffixStartOldIdx)] =
				prev._lookahead[i] ?? 0
		}

		// Invalid spans: prefix (< resumeByte) + emitted + suffix (>= realigned token end)
		const finalInvalid: Span[] = []
		for (let i = 0; i < prev.invalid.length; i += 1) {
			const sp = prev.invalid[i]
			if (sp === undefined) continue
			if (sp.end <= resumeByte) {
				finalInvalid.push(sp)
			} else {
				break
			}
		}
		if (realignedOldIdx < 0) {
			flushInvalid(len)
		}
		for (let i = 0; i < emittedInvalid.length; i += 1) {
			const sp = emittedInvalid[i]
			if (sp !== undefined) finalInvalid.push(sp)
		}
		if (realignedOldIdx >= 0) {
			const cutOldByte = prevTokens[realignedOldIdx]?.span.end ?? edit.oldEndByte
			for (let i = 0; i < prev.invalid.length; i += 1) {
				const sp = prev.invalid[i]
				if (sp !== undefined && sp.start >= cutOldByte) {
					finalInvalid.push({ start: sp.start + delta, end: sp.end + delta })
				}
			}
		}

		// Trivia assembly
		let finalTrivia: TriviaTable<SK> | undefined
		if (collectTrivia && prev.trivia !== undefined) {
			if (realignedOldIdx < 0) {
				const hasPrevTok = emittedTokens.length > 0 || keepPrefix > 0
				const split = splitGapTrivia(gap, hasPrevTok, triviaMode)
				if (emittedTokens.length > 0) {
					emittedTrailing[emittedTokens.length - 1] = split.prevTrailing
				} else if (keepPrefix > 0) {
					updatedPrefixLastTrailing = split.prevTrailing
				}
				emittedEofTrivia = split.nextLeading
			} else {
				// Realigned at `realignedOldIdx`: trailing of the realigned token & eof come from prev shifted by +delta
				const oldTrailing = prev.trivia.trailing[realignedOldIdx]
				if (oldTrailing !== undefined && emittedTrailing.length > 0) {
					emittedTrailing[emittedTrailing.length - 1] = shiftTriviaList(
						oldTrailing,
						delta,
						newInput
					)
				}
				emittedEofTrivia = shiftTriviaList(prev.trivia.eof, delta, newInput)
			}

			const finalLeading: (readonly TriviaPiece<SK>[])[] = []
			const finalTrailing: (readonly TriviaPiece<SK>[])[] = []
			for (let i = 0; i < keepPrefix; i += 1) {
				finalLeading.push(prev.trivia.leading[i] ?? [])
				if (i === keepPrefix - 1 && updatedPrefixLastTrailing !== null) {
					finalTrailing.push(updatedPrefixLastTrailing)
				} else {
					finalTrailing.push(prev.trivia.trailing[i] ?? [])
				}
			}
			for (let i = 0; i < emittedLeading.length; i += 1) {
				finalLeading.push(emittedLeading[i] ?? [])
				finalTrailing.push(emittedTrailing[i] ?? [])
			}
			for (let i = suffixStartOldIdx; i < prevCount; i += 1) {
				finalLeading.push(shiftTriviaList(prev.trivia.leading[i] ?? [], delta, newInput))
				finalTrailing.push(shiftTriviaList(prev.trivia.trailing[i] ?? [], delta, newInput))
			}
			finalTrivia = { leading: finalLeading, trailing: finalTrailing, eof: emittedEofTrivia }
		}

		// 4. Compute tight changed-token range [firstChangedToken, +oldChangedCount / +newChangedCount]
		let firstChanged = keepPrefix
		let oldEndIdx = realignedOldIdx >= 0 ? realignedOldIdx + 1 : prevCount
		let newStartIdx = 0
		let newEndIdx = emittedTokens.length

		// The realigned boundary token itself matches prevTokens[realignedOldIdx] (shifted by +delta)
		if (realignedOldIdx >= 0 && newEndIdx > newStartIdx && oldEndIdx > firstChanged) {
			oldEndIdx -= 1
			newEndIdx -= 1
		}

		// Trim identical leading re-scanned tokens (e.g. lookahead overlap before whitespace edit)
		while (firstChanged < oldEndIdx && newStartIdx < newEndIdx) {
			const oldTok = prevTokens[firstChanged]
			const newTok = emittedTokens[newStartIdx]
			if (oldTok !== undefined && newTok !== undefined && tokensEqual(oldTok, newTok)) {
				firstChanged += 1
				newStartIdx += 1
			} else {
				break
			}
		}

		const result: LexResult<K, SK> =
			finalTrivia !== undefined
				? {
						tokens: finalTokens,
						invalid: finalInvalid,
						trivia: finalTrivia,
						_lookahead: finalLookahead
					}
				: {
						tokens: finalTokens,
						invalid: finalInvalid,
						_lookahead: finalLookahead
					}

		return {
			result,
			firstChangedToken: firstChanged,
			oldChangedCount: oldEndIdx - firstChanged,
			newChangedCount: newEndIdx - newStartIdx
		}
	}

	const pullLex: TokenSetInternal["pullLex"] = (input, onToken) => {
		const len = input.length
		const failMemoRef: { memo: FailMemo | null } = { memo: null }
		const trailStates: number[] = []
		const trailOffsets: number[] = []

		let pos = 0
		while (pos < len) {
			const scan = scanOne(input, pos, len, failMemoRef, trailStates, trailOffsets)
			if (scan.acceptState >= 0) {
				const declIdx = accept[scan.acceptState] ?? -1
				const meta = allTokens[declIdx]
				if (meta !== undefined) {
					if (!meta.isSkip) {
						const altIds = overlapKinds?.[scan.acceptState] ?? null
						const keepGoing = onToken(meta.parseKindId, altIds, pos, scan.end)
						if (!keepGoing) {
							return { ok: true, invalidSpan: null }
						}
					}
					pos = scan.end
					continue
				}
			}

			// Collect maximal invalid byte run before reporting failure
			const invStart = pos
			pos += utf8ScalarWidth(input, pos)
			while (pos < len) {
				const nextScan = scanOne(input, pos, len, failMemoRef, trailStates, trailOffsets)
				if (nextScan.acceptState >= 0) break
				pos += utf8ScalarWidth(input, pos)
			}
			return { ok: false, invalidSpan: { start: invStart, end: pos } }
		}
		return { ok: true, invalidSpan: null }
	}

	return { lex, relex, pullLex }
}
