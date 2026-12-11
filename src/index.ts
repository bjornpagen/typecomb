// Public exports of `typecomb` (§3 & §12.1). Nothing internal is exported here.

export { compile } from "./compile/index.ts"
export type { CompileOptions, DeterministicCertificate, ExecutionTier } from "./compile/ir.ts"
export type {
	AnalyzeOptions,
	Compiled,
	DeterministicCompiled,
	IncrementalSession,
	LarkArtifact,
	LarkDialect,
	LarkGuarantees,
	LarkOptions,
	LarkProblem,
	LarkResult,
	LarkTapeMap,
	LarkWarning,
	RecoveryOptions
} from "./compile/types.ts"
export {
	type Ambiguity,
	describe,
	type Diagnostic,
	type ErrorContext,
	type ErrorHint,
	type Expectation,
	GrammarError,
	type GrammarProblem,
	type GrammarWarning,
	type ParseError,
	type RegexFeature,
	type Token
} from "./errors.ts"
export {
	branches,
	type DefineOptions,
	type DiagnoseHook,
	type Grammar,
	grammar,
	type GrammarBuilder,
	type ParseState,
	prec,
	type PrecBranch,
	type PrecBranchOptions,
	type PrecDagSpec,
	type PrecGroupSpec,
	type RefOptions,
	type Resolver,
	type RuleBody
} from "./grammar.ts"
export { json, type JsonParser, toJsonSchema } from "./json.ts"
export type {
	LexOptions,
	LexResult,
	ParseKind,
	RelexResult,
	SkipKind,
	TokenPattern,
	TokenSet,
	TokenSpec,
	TriviaMode,
	TriviaPiece,
	TriviaTable
} from "./lex/types.ts"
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
export type {
	CstNode,
	CstResult,
	DeterministicParseResult,
	GreenChild,
	GreenError,
	GreenNode,
	GreenToken,
	GreenTrivia,
	ParseResult,
	RecoveryCstResult,
	RecoveryResult
} from "./results.ts"
export type { ByteEdit, Span } from "./span.ts"
export { rx, tokens } from "./tokens.ts"
