import {
	createStreamingState,
	openIncrementalSession,
	parseCstInput,
	parseInput,
	parseTokens,
	recognizeInput,
	recognizeTokens
} from "../engine/state.ts"
import { assertNever, type GrammarWarning, type Token } from "../errors.ts"
import { evalTape } from "../eval/tape.ts"
import { getGrammarDef, type Grammar, type ParseState } from "../grammar.ts"
import { recoverKind, recoverTokenSet } from "../internal/erased.ts"
import { emitLark } from "../lark/emit.ts"
import type { TokenSet, TriviaMode } from "../lex/types.ts"
import { parseRecovering, parseRecoveringCst } from "../recover/recover.ts"
import type {
	CstResult,
	DeterministicParseResult,
	ParseResult,
	RecoveryCstResult,
	RecoveryResult
} from "../results.ts"
import { checkAmbiguities } from "./ambiguity-check.ts"
import { certifyEntryDeterministic } from "./certify.ts"
import type { CompileOptions, ExecutionTier } from "./ir.ts"
import { buildCompiledIR } from "./pipeline.ts"
import type {
	AnalyzeOptions,
	Compiled,
	DeterministicCompiled,
	IncrementalSession,
	LarkOptions,
	LarkResult,
	LarkTapeMap,
	RecoveryOptions
} from "./types.ts"

export type {
	AnalyzeOptions,
	Compiled,
	CompileOptions,
	DeterministicCompiled,
	ExecutionTier,
	IncrementalSession,
	LarkOptions,
	LarkResult,
	LarkTapeMap,
	RecoveryOptions
}

function assertValidEntry(ir: ReturnType<typeof buildCompiledIR>, entry: string): void {
	if (!ir.userRuleIds.has(entry)) {
		throw new RangeError(`Unknown entry rule "${entry}"`)
	}
}

function toDeterministicResult<K extends string, T>(
	res: ParseResult<K, T>
): DeterministicParseResult<K, T> {
	switch (res._tag) {
		case "Parsed":
		case "Rejected":
			return res
		case "Ambiguous":
			// Unreachable for a statically certified unambiguous grammar (LL1/LL1_PRATT/SLR1/LR1).
			throw new Error(
				`Internal invariant violated: certified deterministic rule "${res.ambiguity.rule}" produced Ambiguous`
			)
		default:
			return assertNever(res)
	}
}

function narrowWarnings<K extends string>(
	warnings: readonly GrammarWarning[]
): readonly GrammarWarning<K>[] {
	const out: GrammarWarning<K>[] = []
	for (let i = 0; i < warnings.length; i += 1) {
		const w = warnings[i]
		if (w === undefined) continue
		switch (w._tag) {
			case "EmptyAmbiguity":
			case "UnreferencedRule":
				out.push(w)
				break
			case "ShadowedToken":
				out.push({
					_tag: "ShadowedToken",
					kind: recoverKind<K>(w.kind),
					shadowedBy: recoverKind<K>(w.shadowedBy)
				})
				break
			case "TokenGluingHazard":
				out.push({
					_tag: "TokenGluingHazard",
					left: recoverKind<K>(w.left),
					right: recoverKind<K>(w.right),
					witness: w.witness
				})
				break
			case "AmbiguityUnproven":
				out.push(w)
				break
			case "AmbiguityWitness":
				out.push({
					_tag: "AmbiguityWitness",
					entry: w.entry,
					rule: w.rule,
					tokens: w.tokens.map((t) => recoverKind<K>(t)),
					witnessCount: w.witnessCount
				})
				break
			default:
				assertNever(w)
		}
	}
	return out
}

export function compile<K extends string, Rules, SK extends string = string>(
	g: Grammar<K, Rules, SK>,
	options?: CompileOptions
): Compiled<K, Rules, SK> {
	const def = getGrammarDef(g)
	const ir = buildCompiledIR(g, options)
	const tokenSet: TokenSet<K, SK> = recoverTokenSet<K, SK>(def.tokenSet)
	const baseWarnings = narrowWarnings<K>(ir.warnings)

	return {
		tokens: tokenSet,

		parse<N extends keyof Rules & string>(entry: N, input: Uint8Array): ParseResult<K, Rules[N]> {
			assertValidEntry(ir, entry)
			return parseInput<K, Rules[N], SK>(ir, entry, tokenSet, input)
		},

		parseTokens<N extends keyof Rules & string>(
			entry: N,
			tokens: readonly Token<K>[],
			endOffset: number
		): ParseResult<K, Rules[N]> {
			assertValidEntry(ir, entry)
			return parseTokens<K, Rules[N]>(ir, entry, tokens, endOffset)
		},

		recognize<N extends keyof Rules & string>(entry: N, input: Uint8Array): boolean {
			assertValidEntry(ir, entry)
			return recognizeInput(ir, entry, input)
		},

		recognizeTokens<N extends keyof Rules & string>(
			entry: N,
			tokens: readonly Token<K>[]
		): boolean {
			assertValidEntry(ir, entry)
			return recognizeTokens(ir, entry, tokens)
		},

		parseRecovering<N extends keyof Rules & string>(
			entry: N,
			input: Uint8Array,
			recoveryOptions?: RecoveryOptions<K>
		): RecoveryResult<K, Rules[N]> {
			assertValidEntry(ir, entry)
			return parseRecovering<K, Rules[N]>(ir, tokenSet, entry, input, recoveryOptions)
		},

		parseCst<N extends keyof Rules & string>(
			entry: N,
			input: Uint8Array,
			cstOptions?: { readonly trivia?: TriviaMode }
		): CstResult<K, Rules[N], SK> {
			assertValidEntry(ir, entry)
			return parseCstInput<K, Rules[N], SK>(ir, entry, tokenSet, input, cstOptions)
		},

		parseRecoveringCst<N extends keyof Rules & string>(
			entry: N,
			input: Uint8Array,
			recoveryCstOptions?: RecoveryOptions<K> & { readonly trivia?: TriviaMode }
		): RecoveryCstResult<K, Rules[N], SK> {
			assertValidEntry(ir, entry)
			return parseRecoveringCst<K, Rules[N], SK>(ir, tokenSet, entry, input, recoveryCstOptions)
		},

		start<N extends keyof Rules & string>(entry: N): ParseState<K, Rules[N]> {
			assertValidEntry(ir, entry)
			return createStreamingState<K, Rules[N]>(ir, entry, true)
		},

		openIncremental<N extends keyof Rules & string>(
			entry: N,
			initialInput: Uint8Array,
			incOptions?: { readonly checkpointStride?: number }
		): IncrementalSession<K, Rules[N]> {
			assertValidEntry(ir, entry)
			return openIncrementalSession<K, Rules[N], SK>(
				ir,
				entry,
				tokenSet,
				initialInput,
				incOptions?.checkpointStride
			)
		},

		tierOf<N extends keyof Rules & string>(entry: N): ExecutionTier {
			assertValidEntry(ir, entry)
			return ir.fast.entryTier.get(entry) ?? "GENERAL"
		},

		certifyDeterministic<N extends keyof Rules & string>(
			entry: N
		): DeterministicCompiled<K, Rules[N], SK> | null {
			assertValidEntry(ir, entry)
			const cert = certifyEntryDeterministic(ir, entry)
			if (cert === null) return null
			const tier = ir.fast.entryTier.get(entry) ?? "GENERAL"
			return {
				entry,
				tier,
				certificate: cert,
				parse(input: Uint8Array): DeterministicParseResult<K, Rules[N]> {
					return toDeterministicResult(parseInput<K, Rules[N], SK>(ir, entry, tokenSet, input))
				},
				parseTokens(
					tokens: readonly Token<K>[],
					endOffset: number
				): DeterministicParseResult<K, Rules[N]> {
					return toDeterministicResult(parseTokens<K, Rules[N]>(ir, entry, tokens, endOffset))
				},
				start(): ParseState<K, Rules[N]> {
					return createStreamingState<K, Rules[N]>(ir, entry, true)
				}
			}
		},

		analyze(analyzeOptions?: AnalyzeOptions): readonly GrammarWarning<K>[] {
			if (analyzeOptions?.checkAmbiguity !== true) {
				return baseWarnings
			}
			const ambig = checkAmbiguities<K>(ir, analyzeOptions)
			return [...baseWarnings, ...ambig]
		},

		evalTape<N extends keyof Rules & string>(
			entry: N,
			tape: Uint8Array,
			tapeMap: LarkTapeMap
		): ParseResult<K, Rules[N]> {
			assertValidEntry(ir, entry)
			return evalTape<K, Rules[N]>(ir, entry, tape, tapeMap)
		},

		toLark<N extends keyof Rules & string>(
			entry: N,
			larkOptions?: LarkOptions
		): LarkResult<K, Rules[N]> {
			assertValidEntry(ir, entry)
			return emitLark<K, Rules[N]>(ir, entry, larkOptions)
		}
	}
}
