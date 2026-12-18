// Rule 2 quarantine: the ONLY module in `src/` permitted to contain `as` casts.
import type { Span } from "../span.ts"
import type { TokenSet } from "../tokens.ts"

export type ErasedMapFn = (value: unknown, span: Span) => unknown

/** `map()` attaches `fn` only to a `Parser<T>` whose semantic values have type `T`. */
export const eraseMap = <T, U>(fn: (value: T, span: Span) => U): ErasedMapFn => fn as ErasedMapFn

/** `compile()` validates that rule `entry` produces values of type `T`. */
export const recoverValue = <T>(value: unknown): T => value as T

/** `TokenSet<K, SK>` parse/skip names belong exclusively to `K` / `SK`. */
export const recoverKind = <K extends string>(kind: string): K => kind as K

/** `grammar(tokens).define()` stores the exact `TokenSet<K, SK>` passed to `grammar()`. */
export const recoverTokenSet = <K extends string, SK extends string>(
	tokenSet: unknown
): TokenSet<K, SK> => tokenSet as TokenSet<K, SK>

/** Tier-0B bypass: called only on completed responses constrained by `JsonParser<T>`'s JSON Schema. */
export const recoverTrustedJson = <T>(parsed: unknown): T => parsed as T

/** Tier-0A bypass: called only on completed responses with `certifiedExact === true`. */
export const brandConstrainedText = <Entry extends string>(
	text: string
): string & { readonly __typecomb_constrained: Entry } =>
	text as string & { readonly __typecomb_constrained: Entry }

/** Caller verified `value !== null && typeof value === "object"`. */
export const asObjectRecord = (value: object): Readonly<Record<string, unknown>> =>
	value as Readonly<Record<string, unknown>>

/** Caller verified `typeof fn === "function"` with exact Wasm export arity. */
export const asWasmExportFn = (
	fn: WebAssembly.ExportValue
): ((...args: readonly (number | bigint)[]) => unknown) =>
	fn as (...args: readonly (number | bigint)[]) => unknown
