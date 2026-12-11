// Rule 2 quarantine: the ONLY module in `src/` permitted to contain `as` casts.
// Every cast below states the compile-time or engine invariant that makes it sound.

import type { Token } from "../errors.ts"
import type { TokenSet } from "../lex/types.ts"
import type { Span } from "../span.ts"

export type ErasedMapFn = (value: unknown, span: Span) => unknown
export type ErasedResolver = (
	candidates: readonly [unknown, unknown, ...unknown[]],
	span: Span
) => unknown

/**
 * Invariant: `map()` attaches `fn` only to a `Parser<T>` whose lowered IR value type is `T`.
 * The engine passes only values produced by that inner parser to `fn`.
 */
export function eraseMap<T, U>(fn: (value: T, span: Span) => U): ErasedMapFn {
	return fn as ErasedMapFn
}

/**
 * Invariant: `DefineOptions.resolve[N]` is statically typed as `Resolver<Rules[N]>`, and
 * the evaluator calls it only with candidate values produced by rule `N`.
 */
export function eraseResolver<T>(
	fn: (candidates: readonly [T, T, ...T[]], span: Span) => T
): ErasedResolver {
	return fn as ErasedResolver
}

/**
 * Invariant: `compile()` validates that rule `entry`'s lowered body produces values of type `T`
 * (checked by TypeScript in `grammar().define<Rules>()`).
 */
export function recoverValue<T>(value: unknown): T {
	return value as T
}

/**
 * Invariant: `TokenSet<K>` only emits kinds in `K`, and frontier lookup narrows a Schrödinger
 * token to an expected kind `N` present in `token.altKinds`.
 */
export function recoverToken<K extends string>(token: Token<string>): Token<K> {
	return token as Token<K>
}

/**
 * Invariant: `ParseState<K, T>` tracks only tokens from `TokenSet<K>` and errors over `K`.
 */
export function recoverKind<K extends string>(kind: string): K {
	return kind as K
}

/**
 * Invariant (Tier-0B JSON-isomorphic bypass, SPEC §12.5): called ONLY after verifying
 * `response.status === "completed"` on a response whose output was constrained by `hadal` / OpenAI
 * using the exact RFC 8259 JSON Schema derived from `JsonParser<T>`.
 */
export function recoverTrustedJson<T>(parsed: unknown): T {
	return parsed as T
}

/**
 * Invariant (Tier-0A branded text bypass, SPEC §12.5): called ONLY after verifying
 * `response.status === "completed"` and `artifact.guarantees.certifiedExact === true`.
 */
export function brandConstrainedText<Entry extends string>(
	text: string
): string & { readonly __typecomb_constrained: Entry } {
	return text as string & { readonly __typecomb_constrained: Entry }
}

/**
 * Invariant: `compile()` maps `TokenSet<K, SK>` skip kinds exclusively to `SK`.
 */
export function recoverSkipKind<SK extends string>(kind: string): SK {
	return kind as SK
}

/**
 * Invariant: `grammar(tokens).define()` stores the exact `TokenSet<K, SK>` passed to `grammar()`,
 * and `compile(g)` recovers it with the matching phantom `K, SK` parameters of `Grammar<K, Rules, SK>`.
 */
export function recoverTokenSet<K extends string, SK extends string>(
	tokenSet: unknown
): TokenSet<K, SK> {
	return tokenSet as TokenSet<K, SK>
}
