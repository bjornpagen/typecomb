// Shared lexer & token-set internal/public contract types used across `lex/`, `tokens.ts`, `compile/`, and `lark/`.

import type { Token } from "../errors.ts"
import type { ByteEdit, Span } from "../span.ts"

/** Sorted disjoint inclusive Unicode scalar ranges: [lo0, hi0, lo1, hi1, ...]. Surrogates never appear. */
export type CharClass = readonly [number, number][]

export type RegexAst =
	| { readonly tag: "Empty" }
	| { readonly tag: "Literal"; readonly codePoint: number }
	| { readonly tag: "Class"; readonly ranges: CharClass; readonly negated: boolean }
	| { readonly tag: "Concat"; readonly parts: readonly RegexAst[] }
	| { readonly tag: "Alt"; readonly options: readonly RegexAst[] }
	| {
			readonly tag: "Repeat"
			readonly inner: RegexAst
			readonly min: number
			readonly max: number | null
	  }
	| { readonly tag: "And"; readonly left: RegexAst; readonly right: RegexAst }
	| { readonly tag: "Not"; readonly inner: RegexAst }

export type TokenPattern =
	| RegExp
	| { readonly _tag: "And"; readonly left: TokenPattern; readonly right: TokenPattern }
	| { readonly _tag: "Not"; readonly inner: TokenPattern }
	| { readonly _tag: "Or"; readonly options: readonly [TokenPattern, ...TokenPattern[]] }
	| { readonly _tag: "Seq"; readonly parts: readonly [TokenPattern, ...TokenPattern[]] }

export type TokenSpec =
	| TokenPattern
	| {
			readonly pattern: TokenPattern
			readonly skip?: true
			readonly asciiCaseInsensitive?: true
			readonly overlap?: true
			readonly display?: string
			readonly avoidInsert?: true
			readonly insertCost?: number
			readonly deleteCost?: number
	  }

export type ParseKind<S> = {
	[N in keyof S & string]: S[N] extends { readonly skip: true } ? never : N
}[keyof S & string]

export type SkipKind<S> = {
	[N in keyof S & string]: S[N] extends { readonly skip: true } ? N : never
}[keyof S & string]

export type TriviaMode = "none" | "roslyn" | "swift"

export interface TriviaPiece<SK extends string = string> {
	readonly kind: SK
	readonly span: Span
	readonly bytes: Uint8Array
	readonly text: string
}

export interface TriviaTable<SK extends string = string> {
	readonly leading: readonly (readonly TriviaPiece<SK>[])[]
	readonly trailing: readonly (readonly TriviaPiece<SK>[])[]
	readonly eof: readonly TriviaPiece<SK>[]
}

export interface LexOptions {
	readonly trivia?: TriviaMode
}

export interface LexResult<K extends string, SK extends string = string> {
	readonly tokens: readonly Token<K>[]
	readonly invalid: readonly Span[]
	readonly trivia?: TriviaTable<SK>
	readonly _lookahead: Int32Array
}

export interface RelexResult<K extends string, SK extends string = string> {
	readonly result: LexResult<K, SK>
	readonly firstChangedToken: number
	readonly oldChangedCount: number
	readonly newChangedCount: number
}

export interface CompiledTokenMeta {
	readonly declIndex: number
	readonly name: string
	readonly isSkip: boolean
	readonly parseKindId: number // -1 if skip
	readonly skipKindId: number // -1 if parse
	readonly overlap: boolean
	readonly asciiCaseInsensitive: boolean
	readonly display: string | undefined
	readonly avoidInsert: boolean
	readonly insertCost: number
	readonly deleteCost: number
	readonly ast: RegexAst
	/** Exact UTF-8 bytes if this token matches a single constant string (for Lark jump-forward), else null. */
	readonly constantString: string | null
	/** DFA state count of this token's individual minimized automaton (for hadal pre-flight budgets). */
	readonly individualDfaStates: number
	/** Root expression ID inside the TokenSet's ExprStore (for exact &, ~, gluing, rollback queries). */
	readonly exprId: number
}

export interface ShadowedTokenInfo {
	readonly kind: string
	readonly shadowedBy: string
}

export interface GluingWitness {
	readonly witness: string
}

export interface RollbackWitness {
	readonly trapToken: string
	readonly witness: string
}

/** Internal handle carried on `TokenSet` so `compile()`, `engine/`, and `lark/` access compiled DFA data without casts. */
export interface TokenSetInternal {
	readonly allTokens: readonly CompiledTokenMeta[]
	readonly parseTokens: readonly CompiledTokenMeta[]
	readonly skipTokens: readonly CompiledTokenMeta[]
	readonly kindToId: ReadonlyMap<string, number>
	readonly classes: number
	readonly byteClass: Uint8Array
	readonly classRep: Uint8Array
	readonly stateCount: number
	readonly startState: number
	readonly next: Uint16Array
	readonly accept: Int32Array
	/** Per DFA state: sorted parse KindIds when `overlap: true` co-accepts, else null. Whole array null if no overlap tokens exist. */
	readonly overlapKinds: readonly (readonly number[] | null)[] | null
	readonly repsFree: boolean
	readonly shadowed: readonly ShadowedTokenInfo[]
	/** Exact regular language queries backed by the symbolic Boolean derivative ExprStore & DFAs. */
	tokensOverlap(declIndexA: number, declIndexB: number): boolean
	/** Tests whether token `declA` followed directly by `declB` can glue under global maximal munch; returns shortest witness or null. Optional `followDecls` restricts 3-token proper-prefix gluing to tokens that can follow `declB`. */
	checkGluing(
		declIndexA: number,
		declIndexB: number,
		followDecls?: readonly number[]
	): GluingWitness | null
	/** Tests whether accepting `declA` followed by `FirstByte(declB)` can trap `hadal`'s 1-byte non-backtracking lexer into any token in `expectedDecls`. */
	checkRollbackHazard(
		declIndexA: number,
		declIndexB: number,
		expectedDecls: readonly number[]
	): RollbackWitness | null
	/** Pull-lex callback driver for zero-allocation `recognize()`. Returns false if any invalid byte run is encountered. */
	pullLex(
		input: Uint8Array,
		onToken: (
			kindId: number,
			altKindIds: readonly number[] | null,
			start: number,
			end: number
		) => boolean
	): { readonly ok: boolean; readonly invalidSpan: Span | null }
}

export interface TokenSet<K extends string, SK extends string = string> {
	readonly _kinds?: () => readonly [K, SK]
	readonly kinds: readonly K[]
	readonly skipKinds: readonly SK[]
	lex(input: Uint8Array, options?: LexOptions): LexResult<K, SK>
	relex(
		prev: LexResult<K, SK>,
		newInput: Uint8Array,
		edit: ByteEdit,
		options?: LexOptions
	): RelexResult<K, SK>
	readonly _internal: TokenSetInternal
}
