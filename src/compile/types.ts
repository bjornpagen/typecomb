import type { GrammarWarning, Token } from "../errors.ts"
import type { ParseState } from "../grammar.ts"
import type { TokenSet, TriviaMode } from "../lex/types.ts"
import type {
	CstResult,
	DeterministicParseResult,
	ParseResult,
	RecoveryCstResult,
	RecoveryResult
} from "../results.ts"
import type { ByteEdit } from "../span.ts"
import type { DeterministicCertificate, ExecutionTier } from "./ir.ts"

export interface AnalyzeOptions {
	readonly checkAmbiguity?: boolean
	readonly maxSearchSteps?: number
	readonly maxWitnessLength?: number
	readonly seed?: number
}

export interface RecoveryOptions<K extends string> {
	readonly maxCostPerSite?: number
	readonly maxSites?: number
	readonly maxRepairSteps?: number
	readonly confirmTokens?: number
	readonly maxCandidatesPerSite?: number
	readonly rankWindow?: number
	readonly syncDelimiters?: readonly (readonly [K, K])[]
	readonly maxEofInsertions?: number
}

export interface IncrementalSession<K extends string, T> {
	readonly result: ParseResult<K, T>
	readonly tokens: readonly Token<K>[]
	applyEdit(newInput: Uint8Array, edit: ByteEdit): IncrementalSession<K, T>
}

export interface DeterministicCompiled<K extends string, T, SK extends string = string> {
	readonly _skipKinds?: () => SK
	readonly entry: string
	readonly tier: ExecutionTier
	readonly certificate: DeterministicCertificate
	parse(input: Uint8Array): DeterministicParseResult<K, T>
	parseTokens(tokens: readonly Token<K>[], endOffset: number): DeterministicParseResult<K, T>
	start(): ParseState<K, T>
}

export type LarkDialect = "openai-lark" | "hadal" | "llguidance" | "standard-lark"

export interface LarkOptions {
	readonly dialect?: LarkDialect
	readonly maxBytes?: number
	readonly maxDefinitions?: number
	readonly gluingStrategy?: "auto-separate" | "strict" | "allow-unsafe"
	readonly rollbackStrategy?: "warn" | "strict"
	readonly emitEmbeddedJson?: boolean
	readonly compact?: boolean | "auto"
}

export interface LarkGuarantees {
	readonly certifiedExact: boolean
	readonly precedenceExact: boolean
	readonly priorityExact: boolean
	readonly gluingFree: boolean
	readonly rollbackFree: boolean
	readonly isJsonIsomorphic: boolean
}

export type LarkWarning<K extends string = string> =
	| {
			readonly _tag: "GluingSeparatorInserted"
			readonly left: K
			readonly right: K
			readonly witness: string
	  }
	| { readonly _tag: "UnsafeGluing"; readonly left: K; readonly right: K; readonly witness: string }
	| {
			readonly _tag: "RollbackHazard"
			readonly left: K
			readonly right: K
			readonly trapToken: K
			readonly witness: string
	  }
	| { readonly _tag: "PotentialAmbiguity"; readonly rule: string }
	| {
			readonly _tag: "BudgetHeadroomLow"
			readonly metric: "bytes" | "definitions" | "regexBytes" | "dfaStates"
			readonly used: number
			readonly limit: number
	  }

export type LarkProblem<K extends string = string> =
	| {
			readonly _tag: "BudgetExceeded"
			readonly metric: "bytes" | "definitions" | "regexBytes" | "lexemeStates" | "totalStates"
			readonly used: number
			readonly limit: number
	  }
	| {
			readonly _tag: "UnsupportedPriorityOverlap"
			readonly kind: K
			readonly dialect: LarkDialect
	  }
	| {
			readonly _tag: "TokenGluingUnavoidable"
			readonly left: K
			readonly right: K
			readonly witness: string
			readonly reason: "no_skip_token" | "skip_not_universal" | "strict_mode"
	  }
	| {
			readonly _tag: "RollbackHazardError"
			readonly left: K
			readonly right: K
			readonly trapToken: K
			readonly witness: string
	  }
	| { readonly _tag: "UnsupportedOverlapToken"; readonly kind: K }

export interface LarkTapeMap {
	/** Maps `hadal` tape `terminal_id` -> `typecomb` `KindId` (`-1` for ignored/skip lexemes). */
	readonly terminalToKind: Int32Array
	/** Maps `hadal` tape `rule_id` -> offset into `branchMap` (and `ruleBranchCount`). */
	readonly ruleBranchOffset: Int32Array
	readonly ruleBranchCount: Int32Array
	/** Maps `(ruleBranchOffset[ruleId] + branchIdx)` -> `typecomb` `BranchId` (`-1` for synthetic rules). */
	readonly branchMap: Int32Array
	/** Maps `hadal` tape `rule_id` -> `typecomb` `RuleId` (`-1` for synthetic rules). */
	readonly ruleToIrRule: Int32Array
	/** Maps `hadal` tape `rule_id` -> local state (`0` for non-operator rules). */
	readonly ruleToLocalState: Int32Array
}

export interface LarkArtifact<K extends string, T> {
	readonly _type?: () => T
	readonly entry: string
	readonly dialect: LarkDialect
	readonly grammar: string
	readonly sha256: string
	readonly tapeMap: LarkTapeMap
	readonly stats: {
		readonly bytes: number
		readonly rules: number
		readonly terminals: number
		readonly maxRegexBytes: number
		readonly maxLexemeStates: number
		readonly totalLexemeStates: number
	}
	readonly guarantees: LarkGuarantees
	readonly warnings: readonly LarkWarning<K>[]
	readonly jsonSchema?: Readonly<Record<string, unknown>>
}

export type LarkResult<K extends string, T> =
	| { readonly _tag: "Ok"; readonly artifact: LarkArtifact<K, T> }
	| { readonly _tag: "Err"; readonly problems: readonly LarkProblem<K>[] }

export interface Compiled<K extends string, Rules, SK extends string = string> {
	readonly tokens: TokenSet<K, SK>
	parse<N extends keyof Rules & string>(entry: N, input: Uint8Array): ParseResult<K, Rules[N]>
	parseTokens<N extends keyof Rules & string>(
		entry: N,
		tokens: readonly Token<K>[],
		endOffset: number
	): ParseResult<K, Rules[N]>
	recognize<N extends keyof Rules & string>(entry: N, input: Uint8Array): boolean
	recognizeTokens<N extends keyof Rules & string>(entry: N, tokens: readonly Token<K>[]): boolean
	parseRecovering<N extends keyof Rules & string>(
		entry: N,
		input: Uint8Array,
		options?: RecoveryOptions<K>
	): RecoveryResult<K, Rules[N]>
	parseCst<N extends keyof Rules & string>(
		entry: N,
		input: Uint8Array,
		options?: { readonly trivia?: TriviaMode }
	): CstResult<K, Rules[N], SK>
	parseRecoveringCst<N extends keyof Rules & string>(
		entry: N,
		input: Uint8Array,
		options?: RecoveryOptions<K> & { readonly trivia?: TriviaMode }
	): RecoveryCstResult<K, Rules[N], SK>
	start<N extends keyof Rules & string>(entry: N): ParseState<K, Rules[N]>
	openIncremental<N extends keyof Rules & string>(
		entry: N,
		initialInput: Uint8Array,
		options?: { readonly checkpointStride?: number }
	): IncrementalSession<K, Rules[N]>
	tierOf<N extends keyof Rules & string>(entry: N): ExecutionTier
	certifyDeterministic<N extends keyof Rules & string>(
		entry: N
	): DeterministicCompiled<K, Rules[N], SK> | null
	analyze(options?: AnalyzeOptions): readonly GrammarWarning<K>[]
	evalTape<N extends keyof Rules & string>(
		entry: N,
		input: Uint8Array,
		tape: Uint32Array,
		tapeMap: LarkTapeMap
	): ParseResult<K, Rules[N]>
	toLark<N extends keyof Rules & string>(entry: N, options?: LarkOptions): LarkResult<K, Rules[N]>
}
