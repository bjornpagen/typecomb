import type { CompiledIR } from "../compile/ir.ts"
import type { IncrementalSession } from "../compile/types.ts"
import { assertNever, type Expectation, type ParseError, type Token } from "../errors.ts"
import { evaluateCst } from "../eval/cst.ts"
import { evaluateForest, materializeArenaForest } from "../eval/evaluate.ts"
import type { ParseState } from "../grammar.ts"
import { recoverKind, recoverToken } from "../internal/erased.ts"
import { TESTING_CONFIG } from "../internal/testing.ts"
import type { LexResult, TokenSet, TriviaMode } from "../lex/types.ts"
import type { CstResult, ParseResult } from "../results.ts"
import type { ByteEdit } from "../span.ts"
import {
	parseTokensBatch,
	recognizeBatch,
	recognizeTokensBatch,
	runBatchGllArena
} from "./batch-gll.ts"
import { computeExpected, extractErrorContext } from "./expected.ts"
import {
	buildExactParseError,
	parseTokensFast,
	recognizeFast,
	recognizeTokensFast
} from "./fast.ts"
import { feedGllImpl, startGllImpl } from "./step.ts"
import { registerInternalState, type StateImpl } from "./structures.ts"
import { createZipperState } from "./zipper.ts"

function narrowExpectation<K extends string>(e: Expectation<string>): Expectation<K> {
	switch (e._tag) {
		case "Token":
			return e.display !== undefined
				? { _tag: "Token", kind: recoverKind<K>(e.kind), display: e.display }
				: { _tag: "Token", kind: recoverKind<K>(e.kind) }
		case "Label":
		case "End":
			return e
		default:
			return assertNever(e)
	}
}

function narrowParseError<K extends string>(error: ParseError<string>): ParseError<K> {
	switch (error._tag) {
		case "InvalidCharacters":
		case "CapacityExceeded":
			return error
		case "UnexpectedToken":
			return {
				_tag: "UnexpectedToken",
				token: recoverToken<K>(error.token),
				tokenIndex: error.tokenIndex,
				expected: error.expected.map((e) => narrowExpectation<K>(e)),
				context: error.context,
				...(error.hint !== undefined ? { hint: error.hint } : {})
			}
		case "UnexpectedEnd":
			return {
				_tag: "UnexpectedEnd",
				offset: error.offset,
				expected: error.expected.map((e) => narrowExpectation<K>(e)),
				context: error.context,
				...(error.hint !== undefined ? { hint: error.hint } : {})
			}
		default:
			return assertNever(error)
	}
}

function applyDiagnoseHooks(
	ir: CompiledIR,
	error: ParseError<string>,
	tokens: readonly Token<string>[],
	stateObj: ParseState<string, unknown>
): ParseError<string> {
	if (
		ir.diagnoseHooks.length > 0 &&
		(error._tag === "UnexpectedToken" || error._tag === "UnexpectedEnd")
	) {
		for (let i = 0; i < ir.diagnoseHooks.length; i += 1) {
			const hook = ir.diagnoseHooks[i]
			if (hook === undefined) continue
			const hint = hook(error, tokens, stateObj)
			if (hint !== null) {
				return { ...error, hint }
			}
		}
	}
	return error
}

function wrapGllState<K extends string, T>(impl: StateImpl): ParseState<K, T> {
	const ir = impl.session.ir

	const stateObj: ParseState<K, T> = {
		get position(): number {
			return impl.pos
		},
		get canFinish(): boolean {
			return impl.tag === "Live" && impl.accept !== null
		},
		get alive(): boolean {
			return impl.tag === "Live"
		},
		expected(): readonly Expectation<K>[] {
			if (impl.tag === "Dead") return []
			return computeExpected<K>(impl.frontier, impl.accept, impl.session.root, impl.pos, ir)
		},
		feed(token: Token<K>): ParseState<K, T> {
			const nextImpl = feedGllImpl(impl, token)
			if (
				impl.tag === "Live" &&
				nextImpl.tag === "Dead" &&
				nextImpl.failure._tag === "UnexpectedToken" &&
				ir.diagnoseHooks.length > 0
			) {
				const toks = impl.tokens !== null ? [...impl.tokens.toArray(), token] : [token]
				const diagnosed = applyDiagnoseHooks(
					ir,
					nextImpl.failure,
					toks,
					wrapGllState<string, unknown>(impl)
				)
				if (diagnosed !== nextImpl.failure) {
					return wrapGllState<K, T>({
						tag: "Dead",
						session: nextImpl.session,
						pos: nextImpl.pos,
						failure: diagnosed
					})
				}
			}
			return wrapGllState<K, T>(nextImpl)
		},
		finish(endOffset: number): ParseResult<K, T> {
			if (impl.tag === "Dead") {
				return { _tag: "Rejected", error: narrowParseError<K>(impl.failure) }
			}
			if (impl.accept === null) {
				const expected = computeExpected<string>(
					impl.frontier,
					impl.accept,
					impl.session.root,
					impl.pos,
					ir
				)
				const context = extractErrorContext(impl.frontier, impl.pos, impl.tokens, ir)
				let err: ParseError<string> = {
					_tag: "UnexpectedEnd",
					offset: endOffset,
					expected,
					context
				}
				if (ir.diagnoseHooks.length > 0) {
					const toks = impl.tokens !== null ? impl.tokens.toArray() : []
					err = applyDiagnoseHooks(ir, err, toks, wrapGllState<string, unknown>(impl))
				}
				return { _tag: "Rejected", error: narrowParseError<K>(err) }
			}
			if (impl.tokens === null) {
				throw new Error("Cannot evaluate finish() on a recognize-only ParseState")
			}
			return evaluateForest<K, T>(ir, impl.accept, impl.tokens, endOffset)
		}
	}

	registerInternalState(stateObj, impl)
	return stateObj
}

/**
 * Always creates a Tier 3 persistent lockstep streaming GLL `ParseState`.
 * Used directly by `recover/` and differential tests comparing Tier 1 / Tier 2 against Tier 3.
 */
export function createGllState<K extends string, T>(
	ir: CompiledIR,
	entry: string,
	buildForest = true
): ParseState<K, T> {
	return wrapGllState<K, T>(startGllImpl(ir, entry, buildForest))
}

/**
 * Creates a streaming `ParseState`: uses Tier 1 persistent Zippy LL(1) automatically when
 * `LL1_CLEAN` and fast paths are enabled in `buildForest` mode; otherwise Tier 3 persistent GLL.
 */
export function createStreamingState<K extends string, T>(
	ir: CompiledIR,
	entry: string,
	buildForest = true
): ParseState<K, T> {
	if (
		buildForest &&
		ir.enableFastPath &&
		TESTING_CONFIG.enableFastPath &&
		ir.fast.entryTier.get(entry) === "LL1_CLEAN"
	) {
		return createZipperState<K, T>(ir, entry)
	}
	return createGllState<K, T>(ir, entry, buildForest)
}

// ---- Multi-Tier Batch Dispatchers ----

function isTier1Entry(ir: CompiledIR, entry: string): boolean {
	if (!ir.enableFastPath || !TESTING_CONFIG.enableFastPath) return false
	const tier = ir.fast.entryTier.get(entry)
	return tier === "LL1_CLEAN" || tier === "PRATT_CLEAN"
}

export function parseTokens<K extends string, T>(
	ir: CompiledIR,
	entry: string,
	tokens: readonly Token<K>[],
	endOffset: number
): ParseResult<K, T> {
	if (isTier1Entry(ir, entry)) {
		return parseTokensFast<K, T>(ir, entry, tokens, endOffset)
	}
	if (ir.enableFastPath && TESTING_CONFIG.enableFastPath) {
		return parseTokensBatch<K, T>(ir, entry, tokens, endOffset)
	}
	// Baseline Tier 3 GLL when fast path is explicitly disabled
	let st = createGllState<K, T>(ir, entry, true)
	for (let i = 0; i < tokens.length; i += 1) {
		const tok = tokens[i]
		if (tok === undefined) break
		st = st.feed(tok)
		if (!st.alive) break
	}
	return st.finish(endOffset)
}

export function parseInput<K extends string, T, SK extends string = string>(
	ir: CompiledIR,
	entry: string,
	tokenSet: TokenSet<K, SK>,
	input: Uint8Array
): ParseResult<K, T> {
	const lexed = tokenSet.lex(input)
	const firstInvalid = lexed.invalid[0]
	if (firstInvalid !== undefined) {
		return { _tag: "Rejected", error: { _tag: "InvalidCharacters", span: firstInvalid } }
	}
	return parseTokens<K, T>(ir, entry, lexed.tokens, input.length)
}

export function recognizeTokens(
	ir: CompiledIR,
	entry: string,
	tokens: readonly Token<string>[]
): boolean {
	if (isTier1Entry(ir, entry)) {
		return recognizeTokensFast(ir, entry, tokens)
	}
	if (ir.enableFastPath && TESTING_CONFIG.enableFastPath) {
		return recognizeTokensBatch(ir, entry, tokens)
	}
	let st = startGllImpl(ir, entry, false)
	for (let i = 0; i < tokens.length; i += 1) {
		const tok = tokens[i]
		if (tok === undefined) break
		st = feedGllImpl(st, tok)
		if (st.tag === "Dead") return false
	}
	return st.tag === "Live" && st.accept !== null
}

export function recognizeInput(ir: CompiledIR, entry: string, input: Uint8Array): boolean {
	if (isTier1Entry(ir, entry)) {
		return recognizeFast(ir, entry, input)
	}
	if (ir.enableFastPath && TESTING_CONFIG.enableFastPath) {
		return recognizeBatch(ir, entry, input)
	}
	const entryRule = ir.userRuleIds.get(entry)
	if (entryRule === undefined) {
		throw new Error(`Unknown entry rule "${entry}"`)
	}
	let st = startGllImpl(ir, entry, false)
	const lexRes = ir.tokens.pullLex(input, (kindId, altKindIds, start, end) => {
		const meta = ir.tokens.parseTokens[kindId]
		if (meta === undefined) return false
		const altNames =
			altKindIds !== null
				? altKindIds.map((id) => ir.tokens.parseTokens[id]?.name ?? "")
				: undefined
		const tok: Token<string> =
			altNames !== undefined
				? {
						kind: meta.name,
						altKinds: altNames,
						span: { start, end },
						origin: "source",
						bytes: input.subarray(start, end),
						text: ""
					}
				: {
						kind: meta.name,
						span: { start, end },
						origin: "source",
						bytes: input.subarray(start, end),
						text: ""
					}
		st = feedGllImpl(st, tok)
		return st.tag === "Live"
	})
	if (!lexRes.ok) return false
	return st.tag === "Live" && st.accept !== null
}

/**
 * Parses `input` into a lossless Red-Green CST + typed semantic value (§9.5).
 */
export function parseCstInput<K extends string, T, SK extends string = string>(
	ir: CompiledIR,
	entry: string,
	tokenSet: TokenSet<K, SK>,
	input: Uint8Array,
	options?: { readonly trivia?: TriviaMode }
): CstResult<K, T, SK> {
	const triviaMode: TriviaMode = options?.trivia ?? "roslyn"
	const lexed = tokenSet.lex(input, { trivia: triviaMode })
	const firstInvalid = lexed.invalid[0]
	if (firstInvalid !== undefined) {
		return { _tag: "Rejected", error: { _tag: "InvalidCharacters", span: firstInvalid } }
	}
	const run = runBatchGllArena(ir, entry, lexed.tokens)
	if (!run.ok) {
		if (run.capacityExceeded) {
			return { _tag: "Rejected", error: { _tag: "CapacityExceeded" } }
		}
		return {
			_tag: "Rejected",
			error: buildExactParseError<K>(ir, entry, lexed.tokens, input.length)
		}
	}
	const forestRoot = materializeArenaForest(run.arena, run.acceptNode, lexed.tokens)
	return evaluateCst<K, T, SK>(ir, forestRoot, input, lexed.tokens, lexed)
}

// ---- Incremental Prefix-Checkpointed Session (§3.6, §7.3) ----

function buildIncrementalSession<K extends string, T, SK extends string>(
	ir: CompiledIR,
	entry: string,
	tokenSet: TokenSet<K, SK>,
	lexed: LexResult<K, SK>,
	checkpoints: readonly ParseState<K, T>[],
	stride: number,
	result: ParseResult<K, T>
): IncrementalSession<K, T> {
	return {
		result,
		tokens: lexed.tokens,
		applyEdit(newInput: Uint8Array, edit: ByteEdit): IncrementalSession<K, T> {
			const relexed = tokenSet.relex(lexed, newInput, edit)
			const newLexed = relexed.result
			const firstInvalid = newLexed.invalid[0]
			if (firstInvalid !== undefined) {
				const keepCount = Math.min(
					Math.floor(relexed.firstChangedToken / stride) + 1,
					checkpoints.length
				)
				return buildIncrementalSession<K, T, SK>(
					ir,
					entry,
					tokenSet,
					newLexed,
					checkpoints.slice(0, Math.max(1, keepCount)),
					stride,
					{ _tag: "Rejected", error: { _tag: "InvalidCharacters", span: firstInvalid } }
				)
			}

			// Find latest live persistent checkpoint at token index <= firstChangedToken
			let cpIdx = Math.min(Math.floor(relexed.firstChangedToken / stride), checkpoints.length - 1)
			while (cpIdx > 0 && !(checkpoints[cpIdx]?.alive ?? false)) {
				cpIdx -= 1
			}
			const baseState = checkpoints[cpIdx] ?? createStreamingState<K, T>(ir, entry, true)
			const nextCheckpoints: ParseState<K, T>[] = checkpoints.slice(0, cpIdx + 1)

			let state = baseState
			const startTokIdx = cpIdx * stride
			const newTokens = newLexed.tokens
			for (let i = startTokIdx; i < newTokens.length; i += 1) {
				const tok = newTokens[i]
				if (tok === undefined) break
				state = state.feed(tok)
				if ((i + 1) % stride === 0) {
					nextCheckpoints.push(state)
				}
				if (!state.alive) break
			}

			const nextResult = state.finish(newInput.length)
			return buildIncrementalSession<K, T, SK>(
				ir,
				entry,
				tokenSet,
				newLexed,
				nextCheckpoints,
				stride,
				nextResult
			)
		}
	}
}

/**
 * Opens an incremental parsing session backed by `tokens.relex()` and sparse persistent
 * `ParseState` prefix checkpoints (every `checkpointStride` tokens, default 64).
 */
export function openIncrementalSession<K extends string, T, SK extends string = string>(
	ir: CompiledIR,
	entry: string,
	tokenSet: TokenSet<K, SK>,
	initialInput: Uint8Array,
	checkpointStride = 64
): IncrementalSession<K, T> {
	const stride = Number.isInteger(checkpointStride) && checkpointStride >= 1 ? checkpointStride : 64
	const startState = createStreamingState<K, T>(ir, entry, true)
	const lexed = tokenSet.lex(initialInput)
	const firstInvalid = lexed.invalid[0]
	if (firstInvalid !== undefined) {
		return buildIncrementalSession<K, T, SK>(ir, entry, tokenSet, lexed, [startState], stride, {
			_tag: "Rejected",
			error: { _tag: "InvalidCharacters", span: firstInvalid }
		})
	}

	const checkpoints: ParseState<K, T>[] = [startState]
	let state = startState
	for (let i = 0; i < lexed.tokens.length; i += 1) {
		const tok = lexed.tokens[i]
		if (tok === undefined) break
		state = state.feed(tok)
		if ((i + 1) % stride === 0) {
			checkpoints.push(state)
		}
		if (!state.alive) break
	}

	const result = state.finish(initialInput.length)
	return buildIncrementalSession<K, T, SK>(ir, entry, tokenSet, lexed, checkpoints, stride, result)
}
