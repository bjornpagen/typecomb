// Public exports of `typecomb`: ultra-lean typed TypeScript shell backed 100% by Idris 2 Wasm64.

export {
	type AmbiguityAnalysis,
	type AnalysisReport,
	type AnalyzeOptions,
	compile,
	type Compiled,
	type CompiledEntry,
	type CompileOptions,
	type ExecutionTier,
	type GluingStrategy,
	type LarkArtifact,
	type LarkDialect,
	type LarkGuarantees,
	type LarkOptions,
	type LarkProblem,
	type LarkResult,
	type LarkStats
} from "./compile.ts"
export {
	type Ambiguity,
	describe,
	type ErrorContext,
	type ErrorHint,
	type Expectation,
	GrammarError,
	type GrammarProblem,
	type ParseError,
	type RegexFeature,
	type Token
} from "./errors.ts"
export {
	decodeHdt1Header,
	extractHdt1Text,
	type Hdt1Header,
	type LarkTapeMap
} from "./eval/tape.ts"
export {
	branches,
	type DefineOptions,
	type Grammar,
	grammar,
	type GrammarBuilder,
	prec,
	type PrecBranch,
	type PrecBranchOptions,
	type PrecDagSpec,
	type PrecGroupSpec,
	type RefOptions,
	type RuleBody
} from "./grammar.ts"
export { json, type JsonParser, toJsonSchema } from "./json.ts"
export {
	alt,
	type AltNull,
	between,
	hide,
	label,
	many,
	many1,
	type Nullability,
	opt,
	type Parser,
	select,
	sepBy,
	sepBy1,
	seq,
	type SeqNull,
	succeed
} from "./parser.ts"
export type { DeterministicParseResult, ParseResult } from "./results.ts"
export type { Span } from "./span.ts"
export {
	type LexResult,
	type ParseKind,
	rx,
	type SkipKind,
	type TokenPattern,
	tokens,
	type TokenSet,
	type TokenSpec
} from "./tokens.ts"
export {
	extractIdrcSection,
	type IdrcContract,
	type IdrisCallResult,
	type IdrisModuleInstance,
	initTypecomb,
	KERNEL_CONTRACT_SHA256,
	loadIdrisModule,
	loadIdrisModuleSync,
	type LoadIdrisModuleOptions,
	openIdrisModule,
	openKernel,
	parseIdrcSection,
	type WasmModuleSource
} from "./wasm-host.ts"
