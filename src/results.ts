import type { Ambiguity, ParseError } from "./errors.ts"
import type { Span } from "./span.ts"

export type DeterministicParseResult<K extends string, T> =
	| { readonly _tag: "Parsed"; readonly value: T; readonly span: Span }
	| { readonly _tag: "Rejected"; readonly error: ParseError<K> }

export type ParseResult<K extends string, T> =
	| DeterministicParseResult<K, T>
	| { readonly _tag: "Ambiguous"; readonly ambiguity: Ambiguity }
