import type { Ambiguity, Diagnostic, ParseError } from "./errors.ts"
import type { Span } from "./span.ts"

export type DeterministicParseResult<K extends string, T> =
	| { readonly _tag: "Parsed"; readonly value: T; readonly span: Span }
	| { readonly _tag: "Rejected"; readonly error: ParseError<K> }

export type ParseResult<K extends string, T> =
	| DeterministicParseResult<K, T>
	| { readonly _tag: "Ambiguous"; readonly ambiguity: Ambiguity }

export type RecoveryResult<K extends string, T> =
	| { readonly _tag: "Parsed"; readonly value: T; readonly span: Span }
	| {
			readonly _tag: "Recovered"
			readonly value: T
			readonly span: Span
			readonly diagnostics: readonly Diagnostic<K>[]
	  }
	| {
			readonly _tag: "Ambiguous"
			readonly ambiguity: Ambiguity
			readonly diagnostics: readonly Diagnostic<K>[]
	  }
	| {
			readonly _tag: "Rejected"
			readonly error: ParseError<K>
			readonly diagnostics: readonly Diagnostic<K>[]
	  }

export type GreenChild<K extends string, SK extends string = string> =
	| GreenNode<K, SK>
	| GreenToken<K>
	| GreenTrivia<SK>
	| GreenError

export interface GreenNode<K extends string, SK extends string = string> {
	readonly _tag: "GreenNode"
	readonly rule: string
	readonly byteWidth: number
	readonly children: readonly GreenChild<K, SK>[]
}

export interface GreenToken<K extends string> {
	readonly _tag: "GreenToken"
	readonly kind: K
	readonly origin: "source" | "inserted" | "replaced"
	readonly byteWidth: number
	readonly bytes: Uint8Array
}

export interface GreenTrivia<SK extends string = string> {
	readonly _tag: "GreenTrivia"
	readonly kind: SK
	readonly byteWidth: number
	readonly bytes: Uint8Array
}

export interface GreenError {
	readonly _tag: "GreenError"
	readonly reason: "deleted" | "invalid"
	readonly byteWidth: number
	readonly bytes: Uint8Array
}

export interface CstNode<K extends string, SK extends string = string> {
	readonly green: GreenNode<K, SK>
	readonly rule: string
	readonly span: Span
	readonly parent: CstNode<K, SK> | null
	children(): readonly (CstNode<K, SK> | GreenToken<K> | GreenTrivia<SK> | GreenError)[]
	toBytes(): Uint8Array
}

export type CstResult<K extends string, T, SK extends string = string> =
	| {
			readonly _tag: "Parsed"
			readonly value: T
			readonly cst: CstNode<K, SK>
			readonly span: Span
	  }
	| { readonly _tag: "Ambiguous"; readonly ambiguity: Ambiguity }
	| { readonly _tag: "Rejected"; readonly error: ParseError<K> }

export type RecoveryCstResult<K extends string, T, SK extends string = string> =
	| {
			readonly _tag: "Parsed"
			readonly value: T
			readonly cst: CstNode<K, SK>
			readonly span: Span
	  }
	| {
			readonly _tag: "Recovered"
			readonly value: T
			readonly cst: CstNode<K, SK>
			readonly span: Span
			readonly diagnostics: readonly Diagnostic<K>[]
	  }
	| {
			readonly _tag: "Ambiguous"
			readonly ambiguity: Ambiguity
			readonly diagnostics: readonly Diagnostic<K>[]
	  }
	| {
			readonly _tag: "Rejected"
			readonly error: ParseError<K>
			readonly diagnostics: readonly Diagnostic<K>[]
	  }
