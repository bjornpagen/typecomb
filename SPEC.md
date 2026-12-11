# typecomb — Implementation Specification v2.0

> **typecomb**: total, multi-tier typed parser combinators over a general context-free parsing engine, with symbolic Boolean derivative lexing, A\*+CPCT+ recovery, lossless Red-Green CSTs, and certified Lark serialization for `hadal` / OpenAI grammar-constrained decoding.
> npm name `typecomb` is unclaimed as of 2026-12-08.

Status: **ready to implement**. Every public type, every compile-time check, every engine tier, the evaluation and CST semantics, recovery, Lark serialization, `hadal` integration, and the acceptance gates are specified here. Where this document says "must", the test plan in §15 contains a test that enforces it.

---

## Table of contents

1. Summary and guarantees
2. Engineering rules
3. Public API
4. Lowering and IR optimization
5. Static analysis, certification, and `GrammarError`
6. Disambiguation: precedence DAGs, indexed exclusions, operator cliques, and `notFollowedBy`
7. Multi-tier parsing engine (Tier 1 LL(1)/Pratt, Tier 2 Batch Arena GLL, Tier 3 Persistent Streaming GLL)
8. Leo's right-recursion optimization
9. Evaluation semantics and lossless Red-Green CST
10. Expected sets, labels, and enclosing error context
11. Error recovery: A\* + CPCT+ over persistent GLL
12. Lark serializer and `hadal` / OpenAI Responses API integration
13. Complexity
14. Module layout
15. Milestones and test plan
16. Decision log
17. v2.1 Roadmap and out of scope for v2.0
18. Glossary and research bibliography

---

## 1. Summary and guarantees

typecomb is a TypeScript library for writing parsers as typed combinators. It accepts **every context-free grammar except cyclic ones** (grammars where a rule can derive itself without consuming input). That includes direct and indirect left recursion, right recursion, ambiguity, partial-order operator precedence DAGs, indexed disambiguation exclusions, and 1-token syntactic follow restrictions (`notFollowedBy`).

Input is **UTF-8 bytes** (`Uint8Array`), and every offset is a byte offset. There is no UTF-16 anywhere in the core: tokens are recognized by typecomb's own **symbolic Boolean derivative regex-to-DFA compiler** running over bytes (supporting regular intersection `&` and complement `~` alongside JavaScript's regular `u`-mode subset), and a JavaScript string exists only if user code reads `Token.text` or uses the JSON-isomorphic fast-path bridge.

`compile()` is the only build step. It turns a grammar into plain data (typed-array tables plus erased user callbacks). typecomb generates no source code and calls no `eval` or `new Function`.

Grammars are written against a closed token vocabulary and a declared map of rule result types. TypeScript checks token names, rule names, result types, and **local non-nullability** (statically rejecting `many(opt(x))`, `many(succeed(v))`, and `opt(opt(x))` at `tsc` compile time, inspired by Danielsson's _Total Parser Combinators_). `compile()` checks everything TypeScript cannot, optimizes the IR, certifies deterministic sub-grammars, and precomputes shortest-derivation repair tables.

The runtime is a **three-tier engine** over the same compiled tables:

1. **Tier 1 (Certified Deterministic Fast Path):** Statically proven `LL1_CLEAN` and `PRATT_CLEAN` entry grammars run a zero-GSS, zero-SPPF iterative `Int32Array` predictive+Pratt stack machine in batch mode, and a persistent **Zippy LL(1)** zipper in streaming mode.
2. **Tier 2 (Batch Lookahead-Filtered Arena GLL):** General CFGs in batch `parse()` / `recognize()` run lookahead-filtered (`FIRST`-dispatched) GLL with Leo's optimization over flat `Int32Array` Structure-of-Arrays (SoA) arenas, generation-stamped scratchpads, and zero-`HeapNumber` Smi deduplication tables.
3. **Tier 3 (Persistent Lockstep Streaming GLL):** `start()` / `feed()` / `finish()`, autocomplete, incremental prefix checkpoints, and A\*+CPCT+ error recovery run column-immutable persistent lockstep GLL with Leo's optimization. Every `ParseState` is an **immutable value**: feeding two different tokens to the same state yields two independent states without copying.

Finally, `compile()` supports **certified Lark serialization (`toLark()`)** targeting `hadal` (local C++26 OpenAI Responses inference engine), OpenAI's `/v1/responses` custom-tool CFG endpoint, `llguidance`, and standard Lark — complete with exact precedence and `notFollowedBy` expansion, normalized regex translation, pre-flight budget verification, **three-theorem static lexical equivalence certification** ($L_{\text{typecomb}}(G) = L_{\text{hadal}}(G')$), and a **four-tier sound constrained-decoding extraction API** (zero-parse branded constrained text, zero-GLL native `JSON.parse` bypass for JSON-isomorphic combinators, zero-parse `hadal` Derivation Tape evaluation for arbitrary custom ASTs, and certified zero-SPPF single-pass decoding for hosted OpenAI APIs).

### Guarantees

| #   | Guarantee                                                                                                                                                                                                                                                     | Enforced by                                 |
| --- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------- |
| G1  | Every non-cyclic CFG compiles; cyclic grammars are rejected with the offending cycle named (and trivially cyclic combinators like `many(opt(x))` are rejected by `tsc`).                                                                                      | §3.3, §5, T-TYPES, T-ANALYSIS               |
| G2  | `parse`, `recognize`, `expected`, and `parseRecovering` terminate on every input, use O(1) JavaScript call-stack depth, and never throw (user callbacks excepted, §2.4).                                                                                      | §7, §10, §11, T-STACK, T-EXPECTED-CYCLE     |
| G3  | Worst case O(n³) time and space for any non-cyclic CFG.                                                                                                                                                                                                       | §13, T-CUBIC                                |
| G4  | O(n) time and space for the grammar classes listed in §13, including LL(1), precedence-annotated expressions, left-recursive lists, and right-recursive chains.                                                                                               | §7.1, §8, §13, T-LINEAR                     |
| G5  | `ParseState` values are persistent: `s.feed(a)` and `s.feed(b)` never affect each other or `s`.                                                                                                                                                               | §7.3, T-PERSIST                             |
| G6  | `expected()` is exact: it lists precisely the tokens (or labels) that can extend the input towards a complete parse, even under left recursion, precedence DAGs, and `notFollowedBy`.                                                                         | §5.2, §6, §10, T-EXPECTED, T-EXPECTED-CYCLE |
| G7  | Results are deterministic: the same grammar and input always produce the same result, including ambiguity locations, resolver candidate order, recovery repairs, and Lark output.                                                                             | §7.5, §9.2, §11.3, §12, T-DETERMINISM       |
| G8  | Leo's optimization is semantically invisible: full `ParseResult`s (including ambiguity rule, span, and callback order) with Leo enabled equal results with Leo disabled.                                                                                      | §8.3, T-LEO-EQUIV                           |
| G9  | Fast paths are semantically invisible: Tier 1 (LL(1)/Pratt & Zippy) and Tier 2 (Arena + `FIRST` dispatch) produce bit-for-bit identical `ParseResult`s to unoptimized baseline Tier 3 GLL.                                                                    | §7.1–§7.2, T-FASTPATH-EQUIV                 |
| G10 | Certified Lark equivalence & Derivation Tape soundness: when `toLark()` reports `certifiedExact: true`, the emitted Lark grammar accepts the exact same byte language as `typecomb`; `evalTape()` produces bit-for-bit identical `ParseResult`s to `parse()`. | §12.4–§12.6, T-LARK-EQUIV, T-TAPE-EQUIV     |
| G11 | Lossless CST round-trip: concatenating the leaf bytes of any `CstNode` (including trivia, deleted error tokens, and invalid-byte runs) equals the original `Uint8Array` byte-for-byte.                                                                        | §9.5, T-CST-ROUNDTRIP                       |

---

## 2. Engineering rules

These apply to every file in `src/`.

1. **No `any`.** No non-null assertions (`!`). No function overloads. No type predicates that can lie.
2. **Casts only in `src/internal/erased.ts`.** That module stores user callbacks with erased types and recovers them, and performs the sole verified `JSON.parse` type recovery for Tier-0B JSON-isomorphic schemas (§12.5). Every cast carries a comment naming the invariant (established by `compile()` or `LarkArtifact.certifiedExact`) that makes it safe. No other file contains `as` (except `as const`).
3. **Closed unions.** Every variant type is a union discriminated by `_tag` (public) or `tag` (internal, hot path). Every `switch` over one is exhaustive and ends with a `never` check.
4. **Immutable data.** Public values are `readonly`. Internal persistent engine structures are mutable _only during the step that creates them_ (§7.3) and are never mutated afterwards. Batch arena buffers (§7.2) are strictly scoped to one `parse()`/`recognize()` call and never escape.
5. **Errors.** Definition-time misuse (bad token set, bad grammar, unserializable Lark budget/dialect violation in strict mode) **throws** `GrammarError` or returns a typed `LarkResult` error as specified. Parse-time problems are **returned as data** (`ParseResult`, `RecoveryResult`, `CstResult`, `DecodeResult`). typecomb's own code never throws during parsing.
6. **No recursion on input-sized structures.** Any traversal whose depth can grow with the input (or with grammar cycles in `expected()`) uses an explicit stack or worklist.
7. **Determinism.** Worklists are FIFO, maps iterate in insertion order, and repair budgets count deterministic steps rather than wall-clock time. No `Math.random` in core parsing or recovery (randomized search in `analyze({ checkAmbiguity })` uses an explicit seeded PRNG with deterministic default seed).
8. **Bytes, not strings.** Input is `Uint8Array`, and spans are byte offsets. No core module calls `TextDecoder`, `String.prototype` methods on input, or `RegExp`; the only decoders are the lazy `Token.text` getter in `src/lex/utf8.ts` and the explicit Tier-0B `JSON.parse` bridge in `src/hadal/`. (Test oracles may use strings and `RegExp`.)
9. **No codegen.** No `eval`, `new Function`, or generated source at runtime. Generated files exist only at development time (`unicode-tables.ts`) and are committed.

### 2.4 User callbacks

`map` functions, resolvers, and `diagnose` hooks are user code. If one throws, the exception propagates out of the parse call unchanged. typecomb doesn't catch or wrap it.

---

## 3. Public API

Everything in §3.1–§3.7 and §12.1 is exported from `typecomb` (`src/index.ts`). The optional `hadal` / OpenAI Responses API adapter is exported from `typecomb/hadal` (`src/hadal/index.ts`). Nothing else is public.

### 3.1 Input, spans, tokens, and trivia

**Input is UTF-8 bytes, by construction.** Every parsing entry point takes a `Uint8Array`, which is a zero-copy view over an `ArrayBuffer`; wrap an `ArrayBuffer` as `new Uint8Array(buffer)`. No core parsing function accepts a JavaScript string as input.

The core never decodes or encodes text, and every offset is a **byte offset**. A string appears in exactly one place in core parsing: `Token.text`, which decodes lazily, on demand, for callbacks that need a JavaScript string (for example `Number(t.text)`).

typecomb never mutates the input. Tokens hold views into it, so the caller must not mutate the buffer while tokens or results that reference it are in use.

```ts
/** Half-open range of byte offsets into the UTF-8 input: [start, end). Empty when start === end. */
export interface Span {
  readonly start: number
  readonly end: number
}

/**
 * The single token representation, used by the lexer, the parser, SPPF leaves, and map callbacks.
 * origin is "source" for every token produced by lex().
 * "inserted" and "replaced" tokens are created only by parseRecovering() (§11).
 */
export interface Token<K extends string = string> {
  readonly kind: K
  /**
   * For Schrödinger contextual tokens (§3.2, `overlap: true`), all parse kinds that matched this exact
   * maximal-munch span in declaration order. Undefined when only `kind` matched (the common case).
   */
  readonly altKinds?: readonly K[]
  readonly span: Span
  readonly origin: "source" | "inserted" | "replaced"
  /** The token's bytes: a zero-copy subarray of the input. Empty for synthetic tokens. Always valid UTF-8. */
  readonly bytes: Uint8Array
  /** `bytes` decoded to a JavaScript string. Decoded on first access and cached; the parser never reads it. */
  readonly text: string
}

/** A skipped token captured when lexing with trivia enabled (§9.5). */
export interface TriviaPiece<SK extends string = string> {
  readonly kind: SK
  readonly span: Span
  readonly bytes: Uint8Array
  readonly text: string
}

export type TriviaMode = "none" | "roslyn" | "swift"

export interface ByteEdit {
  readonly startByte: number
  readonly oldEndByte: number
  readonly newEndByte: number
}
```

`bytes` is always well-formed UTF-8, because the lexer's byte automaton only accepts well-formed sequences (§3.2). Decoding `text` therefore never fails and never produces replacement characters.

Map callbacks receive `Token<K>` with `origin` typed as the full union, because one compiled grammar serves both strict and recovering parses. When a Schrödinger token is shifted along a frontier branch expecting kind `N`, that branch receives a `Token<N>` whose `kind` is narrowed to `N` (zero byte copying; shares the same underlying `bytes` view).

### 3.2 Token sets and the symbolic Boolean derivative byte lexer

```ts
export type TokenPattern =
  | RegExp
  | { readonly _tag: "And"; readonly left: TokenPattern; readonly right: TokenPattern }
  | { readonly _tag: "Not"; readonly inner: TokenPattern }
  | { readonly _tag: "Or"; readonly options: readonly [TokenPattern, ...TokenPattern[]] }
  | { readonly _tag: "Seq"; readonly parts: readonly [TokenPattern, ...TokenPattern[]] }

/** Boolean regular-language combinators for token patterns (compiled directly via symbolic derivatives). */
export const rx: {
  and(left: TokenPattern, right: TokenPattern): TokenPattern
  /** Valid-UTF-8 complement: matches every well-formed UTF-8 string NOT matched by `inner`. */
  not(inner: TokenPattern): TokenPattern
  /** Set difference: `base & ~excluded`. */
  exclude(base: TokenPattern, excluded: TokenPattern): TokenPattern
  or(...options: readonly [TokenPattern, ...TokenPattern[]]): TokenPattern
  seq(...parts: readonly [TokenPattern, ...TokenPattern[]]): TokenPattern
}

export type TokenSpec =
  | TokenPattern
  | {
      readonly pattern: TokenPattern
      readonly skip?: true
      /** ASCII letters in the pattern match either case. Non-ASCII characters are unaffected. */
      readonly asciiCaseInsensitive?: true
      /**
       * Schrödinger contextual token (Aycock & Horspool 2001): when this token ties for longest match
       * with another token (e.g., contextual keyword `async` vs `Ident`), BOTH kinds are emitted on the
       * token so the parser frontier disambiguates them in O(1). Illegal on skip tokens.
       */
      readonly overlap?: true
      /** Human-readable display name for diagnostics / describe() (grmtools `%epp`), e.g. "'+'", "identifier". */
      readonly display?: string
      /**
       * Marks value-bearing tokens (Num, Ident, String) whose empty synthetic text is undesirable in error recovery.
       * Raises default insertCost from 2 to 6 (§11.3).
       */
      readonly avoidInsert?: true
      /** Custom non-negative integer repair costs for parseRecovering() (§11.3). */
      readonly insertCost?: number
      readonly deleteCost?: number
    }

/** Kinds usable in grammars: every declared name except skip tokens. */
export type ParseKind<S> = {
  [N in keyof S & string]: S[N] extends { readonly skip: true } ? never : N
}[keyof S & string]

/** Skip token names (used for typed trivia inspection). */
export type SkipKind<S> = {
  [N in keyof S & string]: S[N] extends { readonly skip: true } ? N : never
}[keyof S & string]

export interface LexOptions {
  /** Whether to retain skip tokens as structured leading/trailing trivia. Default `"none"`. */
  readonly trivia?: TriviaMode
}

export interface TriviaTable<SK extends string = string> {
  /** Leading trivia pieces for token `i` (`0 <= i < tokens.length`). */
  readonly leading: readonly (readonly TriviaPiece<SK>[])[]
  /** Trailing trivia pieces for token `i` (`0 <= i < tokens.length`). */
  readonly trailing: readonly (readonly TriviaPiece<SK>[])[]
  /** Trivia at end of file after the final token (or entire file if zero tokens). */
  readonly eof: readonly TriviaPiece<SK>[]
}

export interface LexResult<K extends string, SK extends string = string> {
  /** Tokens in input order. Skip tokens are omitted. */
  readonly tokens: readonly Token<K>[]
  /** Maximal runs of bytes that no pattern matches (including ill-formed UTF-8), in input order. */
  readonly invalid: readonly Span[]
  /** Present only when lexed with `trivia !== "none"`. */
  readonly trivia?: TriviaTable<SK>
  /** Internal lookahead metadata (bytes inspected past each token's end) for O(Δ) `relex()`. */
  readonly _lookahead: Int32Array
}

export interface RelexResult<K extends string, SK extends string = string> {
  readonly result: LexResult<K, SK>
  /** Index of the first token in `result.tokens` that changed (or was inserted/deleted). */
  readonly firstChangedToken: number
  /** Count of tokens in `prev.tokens` that were replaced starting at `firstChangedToken`. */
  readonly oldChangedCount: number
  /** Count of tokens in `result.tokens` replacing them. */
  readonly newChangedCount: number
}

export interface TokenSet<K extends string, SK extends string = string> {
  readonly _kinds?: () => readonly [K, SK] // phantom
  /** Declared parse kinds, in declaration order. */
  readonly kinds: readonly K[]
  /** Declared skip kinds, in declaration order. */
  readonly skipKinds: readonly SK[]
  lex(input: Uint8Array, options?: LexOptions): LexResult<K, SK>
  /**
   * Incremental O(Δ) re-lexing after a byte edit on `newInput`.
   * Re-lexes only from the last token whose `span.end + lookahead <= edit.startByte` until token boundaries realign.
   * Produces a result bit-for-bit identical to `lex(newInput)`.
   */
  relex(prev: LexResult<K, SK>, newInput: Uint8Array, edit: ByteEdit, options?: LexOptions): RelexResult<K, SK>
}

/** Compiles the patterns into one byte-level DFA via symbolic Boolean derivatives. Throws GrammarError on invalid specs (§5.1). */
export function tokens<const S extends Readonly<Record<string, TokenSpec>>>(
  specs: S,
): TokenSet<ParseKind<S>, SkipKind<S>>
```

#### Patterns

Patterns are written as `RegExp` literals (and optionally composed with `rx.and`, `rx.not`, `rx.exclude`, `rx.or`, `rx.seq`), so that editors highlight them and JavaScript checks their syntax. typecomb never _runs_ them as JavaScript regexes. `tokens()` parses each pattern's `source` itself and compiles it to a UTF-8 byte automaton via **symbolic Boolean derivatives**.

The supported `RegExp` syntax is exactly the regular subset of JavaScript's Unicode-mode regex syntax:

| Construct                 | Supported                                                                                                            | Meaning                                                                                                                                                                                        |
| ------------------------- | -------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Flags                     | `u` **required**, `s` optional                                                                                       | `u` aligns JS syntax validation with typecomb. `s` lets `.` match line terminators. Any other flag is `UnsupportedRegexFlags`. For ASCII case-insensitivity, use `asciiCaseInsensitive: true`. |
| Literals                  | any code point; escapes `\n \r \t \f \v \0 \xHH \uHHHH \u{H…}` and escaped syntax characters                         | as in JavaScript                                                                                                                                                                               |
| `.`                       | yes                                                                                                                  | any Unicode scalar value except `\n \r U+2028 U+2029`; with `s`, any scalar value                                                                                                              |
| Classes                   | `[…]`, `[^…]`, ranges                                                                                                | sets of scalar values; a negated class is its complement over all scalar values (`U+0000–U+D7FF`, `U+E000–U+10FFFF`)                                                                           |
| Class escapes             | `\d \D \w \W \s \S`                                                                                                  | as in JavaScript `u` mode: `\d` = `[0-9]`, `\w` = `[A-Za-z0-9_]`, `\s` = ECMAScript WhiteSpace ∪ LineTerminator (including `U+FEFF`, excluding `U+0085`)                                       |
| Unicode properties        | `\p{…}` / `\P{…}` for `L Lu Ll Lt Lm Lo N Nd Nl No P S Z Zs White_Space ID_Start ID_Continue XID_Start XID_Continue` | tables generated from Unicode 17.0 and committed to the repository; any other property is `UnknownUnicodeProperty`                                                                             |
| Groups                    | `(…)`, `(?:…)`, `(?<name>…)`                                                                                         | grouping only; captures have no meaning for a lexer                                                                                                                                            |
| Alternation & Quantifiers | `a\|b`, `* + ? {n} {n,} {n,m}` (greedy)                                                                              | standard regular operators                                                                                                                                                                     |
| Boolean combinators       | `rx.and`, `rx.not`, `rx.exclude`                                                                                     | closed under regular languages; `rx.not(e)` is **automatically intersected with `UTF8*`** so invalid UTF-8 bytes can never be matched                                                          |
| Rejected                  | `^ $ \b \B`, lookaround, backreferences, lazy quantifiers (`*?` …), `v` flag                                         | `UnsupportedRegexFeature` / `UnsupportedRegexFlags`                                                                                                                                            |

#### Symbolic Boolean Derivative Automaton Construction (`tokens()`)

Grounded in Owens, Reppy & Turon (JFP 2009), Stanford, Veanes & Bjørner (PLDI 2021), Varatalu et al. (`RE#`, POPL 2025), and `derivre`:

1. **Parse** each `RegExp` into a normalized `RegexAst` whose character classes are canonical sorted disjoint scalar-range lists (`CharClass`). Retain this normalized `RegexAst` on `TokenSet` so `toLark()` (§12.3) serializes directly from normalized `CharClass`es rather than raw JS regex strings.
2. **Lower to hash-consed UTF-8 byte `ExprStore`:**
   - Every `CharClass` is split at UTF-8 byte-length boundaries (`0x7F`, `0x7FF`, `0xFFFF`, `0x10FFFF`) and 6-bit continuation boundaries into exact UTF-8 byte-range sequences (surrogates excluded → **every accepted byte sequence is well-formed UTF-8 by construction**).
   - Each byte-range sequence is interned as a **right-nested hash-consed `Concat`** (`Bytes(b0) · (Bytes(b1) · Bytes(b2))`), yielding automatic suffix sharing across `[0x80..0xBF]` continuation tails.
   - `ByteSet` is stored as a 256-bit mask (`Uint32Array(8)` / 8-word bitset).
   - Smart constructors enforce Owens–Reppy–Turon & `RE#` algebraic normal forms: right-associated `Concat`, flattened sorted ACI `Or` and `And`, `~~r → r`, Boolean absorption (`r | (r & s) → r`, `r & (r | s) → r`), identity/annihilator elimination, and cached `nullable(expr)`.
   - `rx.not(inner)` compiles as `And(UTF8_STAR, Not(inner))` so complement never escapes valid UTF-8.
   - `asciiCaseInsensitive: true` folds ASCII letters `[A-Za-z]` in every literal and `CharClass` before UTF-8 splitting.
3. **Empty-match check:** `nullable(expr_i) === true` immediately reports `EmptyMatchingToken` in $O(1)$.
4. **Global byte minterms (equivalence classes):** Iteratively refine the 256-byte partition against all reachable `Bytes(ByteSet)` leaves in the `ExprStore`, yielding `byteClass: Uint8Array(256)` with `classes` typically 20–80 instead of 256, plus representative byte `classRep: Uint8Array(classes)`.
5. **Combined multi-RE DFA via derivative vectors:**
   - Start state is the tuple `(e_0, e_1, ..., e_{m-1})` of all declared tokens (parse and skip).
   - For each reachable vector state and each byte class `c`, transition to `(∂_{rep(c)} e_0, ..., ∂_{rep(c)} e_{m-1})` (memoized per `(exprId, c)` in the `ExprStore`).
   - **Dead-state ("zombie") pruning:** Reverse-BFS from all states where at least one `nullable(e_i)` is true; redirect all non-co-accessible states to `DEAD = 0`. (Because `&` and `~` can yield syntactically non-empty yet language-empty expressions, reverse-BFS guarantees minimal live states and exact emptiness.)
   - **Accept tagging:**
     - Default (no `overlap` tokens matching at state `q`): `accept[q]` stores the smallest declaration index `i` with `nullable(e_i) === true`, or `-1`.
     - Schrödinger (`overlap: true` tokens present): if the highest-priority accepting token is a skip token, `accept[q]` stores that skip token (skip tokens never overlap with parse tokens); otherwise, if multiple parse tokens accept at `q` and at least one of the equal-length accepting tokens has `overlap: true`, `accept[q]` stores the primary tag and `overlapTable[q]` stores the sorted array of all co-accepting parse kinds marked `overlap: true` plus the highest-priority non-overlap parse kind.
   - **Hopcroft minimization:** Minimize the pruned DFA while keeping distinct `(accept[q], overlapTable[q])` classes separate.
6. **Static DFA properties (computed once in $O(|Q| \cdot K)$):**
   - **`repsFree: boolean`:** True iff the subgraph of non-accepting live states reachable from any accepting state (or from `START`) is acyclic. When `repsFree` is true, worst-case lookahead depth is a small compile-time constant $k_{\max}$, so `lex()` skips allocating or updating the Reps `failed` Set completely!
   - **Shadowed tokens:** Any declared token `i` whose index never appears in `accept[]` or `overlapTable[]` is recorded for `analyze()`'s `ShadowedToken` warning (Chassot & Kunčak, _ZipLex_ CAV 2026).
   - **Individual per-token DFAs / `ExprId`s:** Retained (lightweight handles inside `ExprStore`) to answer exact $O(|Q_1| \cdot |Q_2|)$ language-emptiness queries (`isOverlap`, `isGluingPair`, `isRollbackHazard`) for `toLark()` (§12.4).
7. **Runtime tables** (all typed arrays):
   - `byteClass: Uint8Array(256)`
   - `next: Uint16Array(states × classes)` (state `0` is `DEAD`)
   - `accept: Int32Array(states)` (`-1` if non-accepting)
   - `overlapMasks: readonly (readonly KindId[] | null)[] | null` (`null` when no `overlap` tokens exist → zero runtime overhead)

Limits: at most 65,535 DFA states per token and for the combined automaton, and at most $2^{20}$ `ExprStore` nodes, otherwise `TokenAutomatonTooLarge`.

#### Lexing (`lex()` and `relex()`): maximal munch over bytes

- **Longest match, ties to the first declared** (or all matching Schrödinger kinds when `overlap: true`).
- **Linear time (Reps 1998 + Reps-free fast path):**
  - When `repsFree === true`: pure inner loop `state = next[state * classes + byteClass[input[i++]]]` with zero trail array and zero `failed` Set allocations.
  - When `repsFree === false`: maintains Reps' failure memo (`failed`) over `(state, byteOffset)` pairs visited after `lastEnd` on a failed lookahead, guaranteeing $O(L)$ worst-case time independent of token count. To avoid V8 `HeapNumber` boxing, `failed` uses a flat open-addressed 2-lane `Int32Array` hash table `(state, offset)` allocated only on the first backtracking failure.
- **No ReDoS:** Pure deterministic table lookups; never backtracks exponentially.
- **On-demand pull lexing (`recognize()`):** `Compiled.recognize()` drives the DFA one token at a time directly into the engine step loop without allocating a `Token[]` array, reducing memory to $O(\text{live GSS})$ (inspired by Yallop, Xie & Krishnaswami, _flap_ PLDI 2023).
- **Trivia attachment (`trivia: "roslyn" | "swift"`):**
  - `"roslyn"`: After token `i`, consecutive skip tokens on the same line **up to and including the first newline** (`\n` / `\r\n`) attach to `trailing[i]`; subsequent skip tokens attach to `leading[i + 1]` (or `eof`).
  - `"swift"`: Consecutive horizontal skip tokens **up to, NOT including, the first newline** attach to `trailing[i]`; the newline and everything after attach to `leading[i + 1]` (or `eof`).
- **Incremental `relex(prev, newInput, edit)`:**
  - Every `LexResult` records `_lookahead[i] = maxInspectedByte - token[i].span.end` (1 integer per token, already known in the scan loop).
  - Re-lex starts at the byte offset of the last token `k` with `prev.tokens[k].span.end + prev._lookahead[k] <= edit.startByte` (or byte `0` if none), scanning forward until a newly emitted token ends at `b >= edit.newEndByte` matching an old token boundary `b - Δbytes` (where `Δbytes = edit.newEndByte - edit.oldEndByte`) with equal DFA start alignment, then splices unchanged prefix/suffix token views (adjusting suffix spans lazily or in one linear span shift).

### 3.3 Combinators

Inspired by Danielsson (_Total Parser Combinators_, ICFP 2010), Krishnaswami & Yallop (PLDI 2019), and Willis, Wu & Pickering (_Parsley_, ICFP 2020): every `Parser` carries a **3-valued static nullability phantom index** (`"nonempty" | "nullable" | Nullability`) computed at $O(1)$ TypeScript type-checker depth.

```ts
/**
 * Static 3-valued nullability lattice (Kleene logic):
 * - "nonempty": statically guaranteed to consume >= 1 token.
 * - "nullable": statically known to match epsilon.
 * - Nullability ("nonempty" | "nullable"): unknown at TS type level (e.g. recursive `g.ref()`);
 *   verified globally by `compile()` via Tarjan SCC cycle detection (§5.2).
 */
export type Nullability = "nonempty" | "nullable"

export interface Parser<T, N extends Nullability = Nullability> {
  readonly _value?: () => T // phantom, covariant
  readonly _nullability?: () => N // phantom, covariant
  map<U>(fn: (value: T, span: Span) => U): Parser<U, N>
}

type ValueOf<P> = P extends Parser<infer T, Nullability>
  ? T
  : P extends PrecBranch<infer T>
    ? T
    : never

type NullOf<P> = P extends Parser<unknown, infer N> ? N : Nullability
type IsExact<A, B> = [A] extends [B] ? ([B] extends [A] ? true : false) : false

type HasExactNonEmpty<Ps extends readonly Parser<unknown, Nullability>[]> =
  true extends { [I in keyof Ps]: IsExact<NullOf<Ps[I]>, "nonempty"> }[number] ? true : false

type HasExactNullable<Ps extends readonly Parser<unknown, Nullability>[]> =
  true extends { [I in keyof Ps]: IsExact<NullOf<Ps[I]>, "nullable"> }[number] ? true : false

export type SeqNull<Ps extends readonly Parser<unknown, Nullability>[]> =
  HasExactNonEmpty<Ps> extends true
    ? "nonempty"
    : [NullOf<Ps[number]>] extends ["nullable"]
      ? "nullable"
      : Nullability

export type AltNull<Ps extends readonly Parser<unknown, Nullability>[]> =
  HasExactNullable<Ps> extends true
    ? "nullable"
    : [NullOf<Ps[number]>] extends ["nonempty"]
      ? "nonempty"
      : Nullability

/** Rejects parsers statically known to be "nullable", while allowing "nonempty" and recursive `Nullability`. */
type GuardNonEmpty<N extends Nullability, Msg extends string> =
  ["nonempty"] extends [N] ? unknown : { readonly __typecomb_error: Msg }

export function seq<const Ps extends readonly [Parser<unknown, Nullability>, ...Parser<unknown, Nullability>[]]>(
  ...parts: Ps
): Parser<{ readonly [I in keyof Ps]: ValueOf<Ps[I]> }, SeqNull<Ps>>

export function alt<const Ps extends readonly [Parser<unknown, Nullability>, ...Parser<unknown, Nullability>[]]>(
  ...options: Ps
): Parser<ValueOf<Ps[number]>, AltNull<Ps>>

/** Matches `p` zero or one time. Statically rejects `opt(opt(x))` / `opt(succeed(v))` (EmptyAmbiguity). */
export function opt<T, N extends Nullability>(
  p: Parser<T, N> & GuardNonEmpty<N, "opt() argument is definitely nullable (EmptyAmbiguity)">,
): Parser<T | null, "nullable">

/** Matches `p` zero or more times. Statically rejects `many(opt(x))` / `many(succeed(v))` (CyclicDerivation). */
export function many<T, N extends Nullability>(
  p: Parser<T, N> & GuardNonEmpty<N, "many() argument is definitely nullable (CyclicDerivation)">,
): Parser<readonly T[], "nullable">

export function many1<T, N extends Nullability>(
  p: Parser<T, N> & GuardNonEmpty<N, "many1() argument is definitely nullable (CyclicDerivation)">,
): Parser<readonly [T, ...T[]], "nonempty">

/**
 * Matches `item` separated by `sep`. Valid whenever at least one of `item` or `sep` is not definitely nullable
 * (allows e.g. `sepBy(opt(cell), tok("Comma"))` for empty CSV fields while statically rejecting `sepBy(opt(x), opt(y))`).
 */
export function sepBy<T, NI extends Nullability, NS extends Nullability>(
  item: Parser<T, NI>,
  sep: Parser<unknown, NS> &
    GuardNonEmpty<SeqNull<[Parser<T, NI>, Parser<unknown, NS>]>, "sepBy() item and sep are both definitely nullable (CyclicDerivation)">,
): Parser<readonly T[], "nullable">

export function sepBy1<T, NI extends Nullability, NS extends Nullability>(
  item: Parser<T, NI>,
  sep: Parser<unknown, NS> &
    GuardNonEmpty<SeqNull<[Parser<T, NI>, Parser<unknown, NS>]>, "sepBy1() item and sep are both definitely nullable (CyclicDerivation)">,
): Parser<readonly [T, ...T[]], NI>

export function between<T, NO extends Nullability, NB extends Nullability, NC extends Nullability>(
  open: Parser<unknown, NO>,
  body: Parser<T, NB>,
  close: Parser<unknown, NC>,
): Parser<T, SeqNull<[Parser<unknown, NO>, Parser<T, NB>, Parser<unknown, NC>]>>

/** Matches the empty string and produces `value`. The same value object is returned for every match. */
export function succeed<T>(value: T): Parser<T, "nullable">

/** Combinator-level expectation label (replaces inner first tokens in `expected()`, §10). */
export function label<T, N extends Nullability>(p: Parser<T, N>, name: string): Parser<T, N>

/** Suppresses `p`'s expectations from `expected()` unless all active expectations are hidden (§10.2). */
export function hide<T, N extends Nullability>(p: Parser<T, N>): Parser<T, N>

/**
 * Finite-domain selective combinator (Willis, Wu & Pickering, ICFP 2020):
 * parses `tag` into a finite string-literal union `Tag`, then dispatches statically to `cases[tag]`.
 * 100% statically analyzable: lowers into flat IR branches with full cycle, FIRST/FOLLOW, and Lark support.
 */
export function select<
  const Tag extends string,
  NT extends Nullability,
  const Cases extends { readonly [T in Tag]: Parser<unknown, Nullability> },
>(
  tag: Parser<Tag, NT>,
  cases: Cases,
): Parser<ValueOf<Cases[Tag]>, SeqNull<[Parser<Tag, NT>, Cases[Tag]]>>
```

#### JSON-Isomorphic Schema Combinators (`json`)

For grammars (or sub-grammars) whose concrete syntax is RFC 8259 JSON and whose AST is the corresponding JavaScript value, `json.*` builds **standard `typecomb` `Parser<T>` values** (working identically with `parse()`, `parseRecovering()`, `expected()`, etc.) while attaching exact JSON Schema metadata so `toLark()` (§12) can emit `%json { ... }` / OpenAI `json_schema` and `decodeJsonTrusted()` (§12.5 Tier 0B) can safely use V8's native `JSON.parse` without running GLL!

```ts
export interface JsonParser<T> extends Parser<T, "nonempty"> {
  readonly _jsonSchema: JsonSchemaNode // internal canonical RFC 8259 schema descriptor
}

export const json: {
  string(options?: { readonly pattern?: RegExp; readonly minLength?: number; readonly maxLength?: number }): JsonParser<string>
  number(options?: { readonly minimum?: number; readonly maximum?: number; readonly exclusiveMinimum?: number; readonly exclusiveMaximum?: number }): JsonParser<number>
  integer(options?: { readonly minimum?: number; readonly maximum?: number }): JsonParser<number>
  boolean(): JsonParser<boolean>
  null(): JsonParser<null>
  literal<const V extends string | number | boolean>(value: V): JsonParser<V>
  array<T>(item: JsonParser<T>, options?: { readonly minItems?: number; readonly maxItems?: number }): JsonParser<readonly T[]>
  object<
    const Fields extends Readonly<Record<string, JsonParser<unknown>>>,
    const Opt extends keyof Fields & string = never,
  >(
    fields: Fields,
    options?: { readonly optional?: readonly Opt[] },
  ): JsonParser<
    { readonly [K in Exclude<keyof Fields, Opt>]: ValueOf<Fields[K]> } & {
      readonly [K in Opt]?: ValueOf<Fields[K]>
    }
  >
  union<const Options extends readonly [JsonParser<unknown>, ...JsonParser<unknown>[]]>(
    ...options: Options
  ): JsonParser<ValueOf<Options[number]>>
}
```

Values are not frozen. Their types are `readonly`, and user code must treat them as immutable.

### 3.4 Defining a grammar

```ts
export interface RefOptions {
  /**
   * Indexed priority / branch exclusion (SDF3 `P <k> .> Q`, §6.3):
   * forbids the named precedence groups or branch tags at this call site.
   * `mode: "shallow"` (default) forbids them at the immediate root of the callee;
   * `mode: "deepLeft"` / `"deepRight"` propagates along the open left or right spine.
   */
  readonly forbid?: readonly string[]
  readonly forbidMode?: "shallow" | "deepLeft" | "deepRight"
}

export interface GrammarBuilder<K extends string, Rules> {
  tok<N extends K>(kind: N): Parser<Token<N>, "nonempty">
  ref<N extends keyof Rules & string>(name: N, options?: RefOptions): Parser<Rules[N], Nullability>
  /** Tagged token-level follow restriction bound to this grammar's closed token vocabulary K. */
  notFollowedBy<T, N extends Nullability>(p: Parser<T, N>, ...kinds: readonly [K, ...K[]]): Parser<T, N>
}

/** A branch annotated with operator precedence or a named exclusion tag. Usable only inside branches(). */
export interface PrecBranch<T> {
  readonly _tag: "PrecBranch"
  readonly _value?: () => T
}

/** The body of an operator or disambiguated rule. Usable only as a rule's whole body. */
export interface RuleBody<T> {
  readonly _tag: "RuleBody"
  readonly _value?: () => T
}

export interface PrecBranchOptions {
  /** Optional branch tag name usable in `g.ref(rule, { forbid: [tag] })` indexed exclusions. */
  readonly tag?: string
}

export const prec: {
  left<T>(level: number, body: Parser<T, Nullability>, options?: PrecBranchOptions): PrecBranch<T>
  right<T>(level: number, body: Parser<T, Nullability>, options?: PrecBranchOptions): PrecBranch<T>
  nonAssoc<T>(level: number, body: Parser<T, Nullability>, options?: PrecBranchOptions): PrecBranch<T>
  /** Assigns a branch to a named group in a partial-order Precedence DAG (§6.2). */
  group<T>(groupName: string, body: Parser<T, Nullability>, options?: PrecBranchOptions): PrecBranch<T>
  /** Asymmetric corner bounds (e.g. JS/C ternary `a ? b : c = d`): left corner binds at `left`, right at `right`. */
  asymmetric<T>(
    bounds: { readonly left: number | string; readonly right: number | string },
    body: Parser<T, Nullability>,
    options?: PrecBranchOptions,
  ): PrecBranch<T>
  /** Tags a non-operator (closed) branch so it can be excluded by `g.ref(rule, { forbid: [tag] })`. */
  tagged<T>(tag: string, body: Parser<T, Nullability>): PrecBranch<T>
}

export function branches<
  const Bs extends readonly [
    Parser<unknown, Nullability> | PrecBranch<unknown>,
    ...(Parser<unknown, Nullability> | PrecBranch<unknown>)[],
  ],
>(...bs: Bs): RuleBody<ValueOf<Bs[number]>>

export type Resolver<T> = (candidates: readonly [T, T, ...T[]], span: Span) => T

export interface PrecGroupSpec {
  readonly assoc?: "left" | "right" | "nonAssoc" // default "nonAssoc"
  /** Group names that bind strictly looser than this group (DAG edge: this > looser). */
  readonly tighterThan?: readonly string[]
}

export interface PrecDagSpec {
  readonly groups: Readonly<Record<string, PrecGroupSpec>>
  /**
   * Behavior when two adjacent operators belong to incomparable DAG groups (e.g., `&` vs `==`):
   * - `"reject"` (default, Rust/Zig style): requires explicit parentheses;
   * - `"ambiguous"`: leaves both parses admitted (reported as `Ambiguous` unless resolved).
   */
  readonly incomparable?: "reject" | "ambiguous"
}

export interface ErrorHint {
  readonly message: string
  readonly help?: string
  readonly span?: Span
}

/**
 * Post-failure verified-error hook (Parsley pattern, §10.3): invoked ONLY when strict parsing fails,
 * so it has zero happy-path cost and never perturbs G6 `expected()`.
 */
export type DiagnoseHook<K extends string> = (
  error: ParseError<K>,
  tokens: readonly Token<K>[],
  state: ParseState<K, unknown>,
) => ErrorHint | null

export interface DefineOptions<K extends string, Rules> {
  /** Human-readable names reported by expected() instead of the rule's first tokens (§10). */
  readonly labels?: { readonly [N in keyof Rules]?: string }
  /** Ambiguity resolvers (§9.2). */
  readonly resolve?: { readonly [N in keyof Rules]?: Resolver<Rules[N]> }
  /** Partial-order precedence DAGs per operator rule or shared across an operator clique (§6.2). */
  readonly precedence?: { readonly [N in keyof Rules]?: PrecDagSpec }
  /**
   * Mutually recursive rules sharing one operator precedence clique (Afroozeh SLE 2013, §6.1).
   * Corner bounds `(lMask, rMask)` propagate across direct calls between rules in the same clique.
   */
  readonly cliques?: readonly (readonly (keyof Rules & string)[])[]
  /** Optional post-failure diagnostic hooks (§10.3). */
  readonly diagnose?: readonly DiagnoseHook<K>[]
}

export interface Grammar<K extends string, Rules, SK extends string = string> {
  readonly _grammar?: () => readonly [K, Rules, SK] // phantom
}

export function grammar<K extends string, SK extends string = string>(
  tokens: TokenSet<K, SK>,
): {
  define<Rules extends object>(
    build: (g: GrammarBuilder<K, Rules>) => {
      readonly [N in keyof Rules]: Parser<Rules[N], Nullability> | RuleBody<Rules[N]>
    },
    options?: DefineOptions<K, Rules>,
  ): Grammar<K, Rules, SK>
}
```

**What TypeScript enforces** (verified with `tsc --strict --exactOptionalPropertyTypes --noUncheckedIndexedAccess`):

- unknown token kinds, and skip kinds used in a grammar, are type errors;
- `prec.*` outside `branches()`, and `branches()` anywhere except a rule's whole body, are type errors (`PrecBranch` and `RuleBody` are not `Parser`s);
- `many(opt(x))`, `many(succeed(v))`, `many(many(x))`, `opt(opt(x))`, `sepBy(opt(x), opt(y))` are **compile-time `tsc` errors** (3-valued `Nullability` lattice);
- `many(g.ref("expr"))` and `sepBy(opt(cell), g.tok("Comma"))` are accepted cleanly;
- a rule body whose value type isn't assignable to `Rules[N]` is a type error;
- a missing rule is a type error;
- `seq` produces precisely typed tuples, `alt` and `select` produce precise unions.

**Known blind spot:** an _extra_ key returned from `build` that isn't in `Rules` isn't a type error (TypeScript does not check excess properties on callback return values). Such a rule compiles but cannot be referenced or used as an entry, and `analyze()` reports it as `UnreferencedRule` (§5.5).

### 3.5 Compiling, certification, and analysis

```ts
export interface CompileOptions {
  /** Most candidates a resolver may receive (§9.2). Default 64. */
  readonly maxCandidates?: number
  /** Disable Tier 1 LL(1)/Pratt fast path (for testing/benchmarking). Default true. */
  readonly enableFastPath?: boolean
}

export function compile<K extends string, Rules, SK extends string = string>(
  g: Grammar<K, Rules, SK>,
  options?: CompileOptions,
): Compiled<K, Rules, SK>

export interface AnalyzeOptions {
  /**
   * Run the hybrid AmbiDexter + SinBAD ambiguity detector (§5.5):
   * LR(0)/SLR(1) NU-filter followed by bounded BFS + seeded randomized witness search.
   * Default false (keeps default `analyze()` O(|G|)).
   */
  readonly checkAmbiguity?: boolean
  /** Deterministic witness search step budget when `checkAmbiguity: true`. Default 50_000. */
  readonly maxSearchSteps?: number
  /** Maximum witness length in tokens. Default 12. */
  readonly maxWitnessLength?: number
  /** Deterministic PRNG seed for SinBAD phase. Default 0x54595045. */
  readonly seed?: number
}

export type ExecutionTier = "LL1_CLEAN" | "PRATT_CLEAN" | "GENERAL"

/**
 * Branded certificate returned by `Compiled.certifyDeterministic(entry)` when static analysis
 * proves the entry rule is unambiguous (LL(1), LL(1)+Pratt, or SLR(1)/LR(1)-conflict-free).
 * Eliminates the `Ambiguous` variant from `ParseResult` at the TypeScript type level!
 */
export interface DeterministicCompiled<K extends string, T, SK extends string = string> {
  readonly entry: string
  readonly tier: ExecutionTier
  readonly certificate: "LL1" | "LL1_PRATT" | "SLR1" | "LR1"
  parse(input: Uint8Array): DeterministicParseResult<K, T>
  parseTokens(tokens: readonly Token<K>[], endOffset: number): DeterministicParseResult<K, T>
  start(): ParseState<K, T>
}

export interface Compiled<K extends string, Rules, SK extends string = string> {
  readonly tokens: TokenSet<K, SK>
  parse<N extends keyof Rules & string>(entry: N, input: Uint8Array): ParseResult<K, Rules[N]>
  parseTokens<N extends keyof Rules & string>(
    entry: N,
    tokens: readonly Token<K>[],
    endOffset: number,
  ): ParseResult<K, Rules[N]>
  recognize<N extends keyof Rules & string>(entry: N, input: Uint8Array): boolean
  recognizeTokens<N extends keyof Rules & string>(entry: N, tokens: readonly Token<K>[]): boolean
  parseRecovering<N extends keyof Rules & string>(
    entry: N,
    input: Uint8Array,
    options?: RecoveryOptions<K>,
  ): RecoveryResult<K, Rules[N]>
  /** Lossless Red-Green CST parsing (§9.5). */
  parseCst<N extends keyof Rules & string>(
    entry: N,
    input: Uint8Array,
    options?: { readonly trivia?: TriviaMode },
  ): CstResult<K, Rules[N], SK>
  parseRecoveringCst<N extends keyof Rules & string>(
    entry: N,
    input: Uint8Array,
    options?: RecoveryOptions<K> & { readonly trivia?: TriviaMode },
  ): RecoveryCstResult<K, Rules[N], SK>
  start<N extends keyof Rules & string>(entry: N): ParseState<K, Rules[N]>
  /** Incremental document parsing session using `relex()` + sparse persistent checkpoints (§3.6). */
  openIncremental<N extends keyof Rules & string>(
    entry: N,
    initialInput: Uint8Array,
    options?: { readonly checkpointStride?: number },
  ): IncrementalSession<K, Rules[N]>
  /** Inspects which execution tier `compile()` assigned to `entry`. */
  tierOf<N extends keyof Rules & string>(entry: N): ExecutionTier
  /**
   * Statically proves `entry` is unambiguous (LL(1), LL(1)+Pratt, or SLR(1)/LR(1)-conflict-free on the
   * specialized CFG). Returns a `DeterministicCompiled` with `Ambiguous` erased, or `null` if unprovable.
   */
  certifyDeterministic<N extends keyof Rules & string>(entry: N): DeterministicCompiled<K, Rules[N], SK> | null
  analyze(options?: AnalyzeOptions): readonly GrammarWarning<K>[]
  /**
   * Zero-parse, zero-lex derivation tape evaluator (§12.5–§12.6): replays a self-contained binary
   * `"HDT1"` tape (`48`-byte header + post-order events + embedded UTF-8 bytes) directly into `Build` callbacks.
   */
  evalTape<N extends keyof Rules & string>(
    entry: N,
    tape: Uint8Array,
    tapeMap: LarkTapeMap,
  ): ParseResult<K, Rules[N]>
  /** Certified Lark grammar serializer targeting `"openai-lark"` or `"hadal-lark"` (§12). */
  toLark<N extends keyof Rules & string>(entry: N, options?: LarkOptions): LarkResult<K, Rules[N]>
}
```

`compile` throws `GrammarError` (§5.2), listing **all** problems found, not just the first.

`compile` performs every expensive step (lowering, IR optimization, precedence/`notFollowedBy` finite-state specialization, cycle/productivity checks, Knuth shortest-derivation tables, `FIRST`/`FOLLOW` bitsets, Tier-1 fast-path tables) exactly once and produces **plain data**: typed-array tables plus the user's callbacks. No code is generated at any point.

### 3.6 Streaming states and `IncrementalSession`

```ts
export interface ParseState<K extends string, T> {
  /** Number of tokens fed so far. */
  readonly position: number
  /** True if the tokens fed so far form a complete parse of the entry rule. */
  readonly canFinish: boolean
  /** True if some continuation (possibly empty) leads to a complete parse. */
  readonly alive: boolean
  /** Exact continuations (§10). Empty for a dead state. */
  expected(): readonly Expectation<K>[]
  /** Pure: returns a new state and never changes this one. Feeding a dead state returns a dead state. */
  feed(token: Token<K>): ParseState<K, T>
  /** Ends input at endOffset and evaluates the result. */
  finish(endOffset: number): ParseResult<K, T>
}

export type Expectation<K extends string> =
  | { readonly _tag: "Token"; readonly kind: K; readonly display?: string }
  | { readonly _tag: "Label"; readonly label: string }
  | { readonly _tag: "End" }

/**
 * Incremental editing session: combines `TokenSet.relex()` (O(Δ) lexing) with sparse persistent
 * `ParseState` checkpoints (every `checkpointStride` tokens, default 64) for O(log n) prefix rewind.
 */
export interface IncrementalSession<K extends string, T> {
  readonly result: ParseResult<K, T>
  readonly tokens: readonly Token<K>[]
  /** Applies a byte edit and returns a new immutable session (does not mutate this session). */
  applyEdit(newInput: Uint8Array, edit: ByteEdit): IncrementalSession<K, T>
}
```

`expected()` order: labels in rule/combinator declaration order, then token kinds in declaration order, then `End`.

### 3.7 Results, enclosing error context, and lossless CST

```ts
export type DeterministicParseResult<K extends string, T> =
  | { readonly _tag: "Parsed"; readonly value: T; readonly span: Span }
  | { readonly _tag: "Rejected"; readonly error: ParseError<K> }

export type ParseResult<K extends string, T> =
  | DeterministicParseResult<K, T>
  | { readonly _tag: "Ambiguous"; readonly ambiguity: Ambiguity }

export interface Ambiguity {
  /** The user rule whose node has more than one derivation (§9.2). */
  readonly rule: string
  readonly span: Span
  readonly reason: "no_resolver" | "too_many_candidates"
}

/** An enclosing open rule active at a syntax error, extracted from GSS ancestors with `startPos < j` (§10.3). */
export interface ErrorContext {
  readonly rule: string
  readonly label: string | null
  readonly startOffset: number
}

export type ParseError<K extends string> =
  | { readonly _tag: "InvalidCharacters"; readonly span: Span }
  | {
      readonly _tag: "UnexpectedToken"
      readonly token: Token<K>
      readonly tokenIndex: number
      readonly expected: readonly Expectation<K>[]
      readonly context: readonly ErrorContext[]
      readonly hint?: ErrorHint
    }
  | {
      readonly _tag: "UnexpectedEnd"
      readonly offset: number
      readonly expected: readonly Expectation<K>[]
      readonly context: readonly ErrorContext[]
      readonly hint?: ErrorHint
    }
  | { readonly _tag: "CapacityExceeded" } // §7.3; unreachable in practice

/** Lossless Red-Green CST types (§9.5). */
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

/** Ephemeral Red facade over an immutable GreenNode, providing absolute spans and tree navigation. */
export interface CstNode<K extends string, SK extends string = string> {
  readonly green: GreenNode<K, SK>
  readonly rule: string
  readonly span: Span
  readonly parent: CstNode<K, SK> | null
  children(): readonly (CstNode<K, SK> | GreenToken<K> | GreenTrivia<SK> | GreenError)[]
  /** Concatenates all leaf bytes in O(subtree size); always equals the exact source slice (G11). */
  toBytes(): Uint8Array
}

export type CstResult<K extends string, T, SK extends string = string> =
  | { readonly _tag: "Parsed"; readonly value: T; readonly cst: CstNode<K, SK>; readonly span: Span }
  | { readonly _tag: "Ambiguous"; readonly ambiguity: Ambiguity }
  | { readonly _tag: "Rejected"; readonly error: ParseError<K> }

export type RecoveryCstResult<K extends string, T, SK extends string = string> =
  | { readonly _tag: "Parsed"; readonly value: T; readonly cst: CstNode<K, SK>; readonly span: Span }
  | {
      readonly _tag: "Recovered"
      readonly value: T
      readonly cst: CstNode<K, SK>
      readonly span: Span
      readonly diagnostics: readonly Diagnostic<K>[]
    }
  | { readonly _tag: "Ambiguous"; readonly ambiguity: Ambiguity; readonly diagnostics: readonly Diagnostic<K>[] }
  | { readonly _tag: "Rejected"; readonly error: ParseError<K>; readonly diagnostics: readonly Diagnostic<K>[] }

/** Formats a ParseError, Ambiguity or Diagnostic as one English sentence (using token `display` names and `context`). */
export function describe(x: ParseError<string> | Ambiguity | Diagnostic<string>): string
```

Recovery types are in §11.1. Lark and `hadal` types are in §12.1 and §12.5.

### 3.8 Complete examples

#### Example A — Precedence, `display` names, `avoidInsert`, `notFollowedBy`, and `toLark()`

```ts
import { tokens, grammar, compile, seq, alt, sepBy, branches, prec } from "typecomb"

const T = tokens({
  Num: { pattern: /[0-9]+/u, display: "number", avoidInsert: true },
  Ident: { pattern: /[a-z]+/u, display: "identifier", avoidInsert: true },
  Plus: { pattern: /\+/u, display: "'+'" },
  Minus: { pattern: /-/u, display: "'-'" },
  Star: { pattern: /\*/u, display: "'*'" },
  Caret: { pattern: /\^/u, display: "'^'" },
  Bang: { pattern: /!/u, display: "'!'" },
  LParen: { pattern: /\(/u, display: "'('" },
  RParen: { pattern: /\)/u, display: "')'" },
  Comma: { pattern: /,/u, display: "','" },
  Space: { pattern: /\s+/u, skip: true },
})

type Ex =
  | { readonly tag: "num"; readonly value: number }
  | { readonly tag: "bin"; readonly op: string; readonly l: Ex; readonly r: Ex }
  | { readonly tag: "neg"; readonly e: Ex }
  | { readonly tag: "fact"; readonly e: Ex }
  | { readonly tag: "call"; readonly f: string; readonly args: readonly Ex[] }

interface CalcRules {
  expr: Ex
  args: readonly Ex[]
}

const Calc = compile(
  grammar(T).define<CalcRules>(
    (g) => ({
      expr: branches(
        prec.left(1, seq(g.ref("expr"), alt(g.tok("Plus"), g.tok("Minus")), g.ref("expr"))
          .map(([l, op, r]): Ex => ({ tag: "bin", op: op.text, l, r }))),
        prec.left(2, seq(g.ref("expr"), g.tok("Star"), g.ref("expr"))
          .map(([l, , r]): Ex => ({ tag: "bin", op: "*", l, r }))),
        prec.right(3, seq(g.tok("Minus"), g.ref("expr")).map(([, e]): Ex => ({ tag: "neg", e }))),
        prec.right(4, seq(g.ref("expr"), g.tok("Caret"), g.ref("expr"))
          .map(([l, , r]): Ex => ({ tag: "bin", op: "^", l, r }))),
        prec.left(5, seq(g.ref("expr"), g.tok("Bang")).map(([e]): Ex => ({ tag: "fact", e }))),
        seq(g.tok("Ident"), g.tok("LParen"), g.ref("args"), g.tok("RParen"))
          .map(([f, , args]): Ex => ({ tag: "call", f: f.text, args })),
        seq(g.tok("LParen"), g.ref("expr"), g.tok("RParen")).map(([, e]) => e),
        g.tok("Num").map((t): Ex => ({ tag: "num", value: Number(t.text) })),
      ),
      args: sepBy(g.ref("expr"), g.tok("Comma")),
    }),
    { labels: { expr: "expression" } },
  ),
)

// 1. Certified Tier-1 PRATT_CLEAN fast path (zero GSS, zero SPPF, ~15 µs):
const DetCalc = Calc.certifyDeterministic("expr")! // non-null: Calc is provably unambiguous
const res = DetCalc.parse(new TextEncoder().encode("-2^2 + f(1, 2)!"))
// res is DeterministicParseResult (NO `Ambiguous` branch to handle!)

// 2. Certified Lark grammar for hadal (`hadal-lark`) or OpenAI Responses API (`openai-lark`):
const lark = Calc.toLark("expr", { dialect: "hadal-lark" })
// lark.ok === true, lark.artifact.certifiedExact === true, precedence states expanded cleanly!
```

#### Example B — Zero-GLL `hadal` Constrained Decoding via `json.*` + `typecomb/hadal`

```ts
import { json } from "typecomb"
import { toJsonSchemaFormat, decodeJsonTrusted } from "typecomb/hadal"

const PlanSchema = json.object({
  steps: json.array(json.object({
    action: json.union(json.literal("search"), json.literal("edit"), json.literal("test")),
    target: json.string({ minLength: 1 }),
  })),
  confidence: json.number({ minimum: 0, maximum: 1 }),
})

// Send exact JSON Schema to hadal POST /v1/responses (`text.format`):
const format = toJsonSchemaFormat("plan", PlanSchema)
// On response (`status === "completed"`): bypasses GLL completely via native JSON.parse!
const plan = decodeJsonTrusted(PlanSchema, response) // Typed as `{ steps: ..., confidence: number }`
```

---

## 4. Lowering and IR optimization

`compile()` lowers combinator values into a flat BNF IR with semantic build instructions, optimizes the IR while preserving exact semantics, specializes finite disambiguation states (§6), and packs the hot-path tables into dense typed arrays.

### 4.1 Combinator nodes (internal)

Every `Parser`, `PrecBranch`, and `RuleBody` wraps one immutable node:

```ts
type PNode =
  | { readonly tag: "Tok"; readonly kind: string }
  | { readonly tag: "Ref"; readonly grammar: GrammarId; readonly rule: string; readonly refOpts: RefOptions | null }
  | { readonly tag: "Succeed"; readonly value: unknown }
  | { readonly tag: "Seq"; readonly parts: readonly PNode[] }
  | { readonly tag: "Alt"; readonly options: readonly PNode[] }
  | { readonly tag: "Map"; readonly inner: PNode; readonly fn: ErasedMapFn }
  | { readonly tag: "Opt"; readonly inner: PNode }
  | { readonly tag: "Many"; readonly inner: PNode; readonly min: 0 | 1 }
  | { readonly tag: "SepBy"; readonly item: PNode; readonly sep: PNode; readonly min: 0 | 1 }
  | { readonly tag: "Label"; readonly inner: PNode; readonly name: string }
  | { readonly tag: "Hide"; readonly inner: PNode }
  | { readonly tag: "NotFollowedBy"; readonly inner: PNode; readonly kinds: readonly string[] }
  | { readonly tag: "Select"; readonly tagNode: PNode; readonly cases: ReadonlyMap<string, PNode> }
  | { readonly tag: "Json"; readonly schema: JsonSchemaNode }

type BodyNode =
  | { readonly tag: "Plain"; readonly node: PNode }
  | { readonly tag: "Branches"; readonly branches: readonly BranchNode[] }

interface BranchNode {
  readonly node: PNode
  readonly prec: PrecAnnotation | null
  readonly branchTag: string | null
}
```

`between(o, b, c)` is `seq(o, b, c).map(([, v]) => v)`. `GrammarId` is a unique symbol created by each `grammar().define()` call. A `Ref` carrying another grammar's id is a `ForeignRule` problem.

### 4.2 IR

```ts
type RuleId = number
type BranchId = number
type SlotId = number // a (branch, dot) pair; dot ranges over 0..items.length inclusive
type KindId = number // index into TokenSet.kinds

type Item =
  | { readonly tag: "Tok"; readonly kind: KindId; readonly mapFn: ErasedMapFn | null } // item-level Map(Tok) transform
  | { readonly tag: "Ref"; readonly rule: RuleId; readonly site: number } // site: finite-state transition index, or -1

type Build =
  | { readonly tag: "Single" } // value = items[0]
  | { readonly tag: "Tuple" } // value = [...items]
  | { readonly tag: "Const"; readonly value: unknown }
  | { readonly tag: "Splice"; readonly template: readonly (number | { readonly constValue: unknown })[] } // folded nulling items
  | { readonly tag: "ListOne" } // value = cons(items[0], nil)
  | { readonly tag: "ListSnoc" } // value = cons(items[1], items[0])
  | { readonly tag: "ListSnocSep" } // value = cons(items[2], items[0])
  | { readonly tag: "ListFinalize" } // value = toArray(items[0])
  | { readonly tag: "Map"; readonly inner: Build; readonly fn: ErasedMapFn } // fn(innerValue, span)
  | { readonly tag: "Inline"; readonly outer: Build; readonly slotIndex: number; readonly inner: Build; readonly innerArity: number }

interface RuleIR {
  readonly id: RuleId
  readonly name: string // user name, or `${owner}#${n}` for hidden rules
  readonly owner: RuleId // itself for user rules
  readonly isUser: boolean
  readonly label: string | null
  readonly hidden: boolean // true for `hide(p)` rules
  readonly resolver: ErasedResolver | null // user rules only
  readonly branches: readonly BranchId[] // in declaration order
  readonly sourceNode: PNode | BodyNode // retained for compact EBNF reconstruction in `toLark()` (§12.3)
}

interface BranchIR {
  readonly id: BranchId
  readonly rule: RuleId
  readonly index: number // canonical declaration index within its rule
  readonly items: readonly Item[] // empty = epsilon branch
  readonly build: Build
  readonly prec: PrecAnnotation | null
  readonly branchTag: string | null
  readonly followForbid: bigint // bitmask of forbidden next tokens from `notFollowedBy`, or 0n
  readonly firstSlot: SlotId // slots firstSlot .. firstSlot + items.length
}
```

Slot tables are typed arrays indexed by `SlotId`: `slotBranch: Int32Array`, `slotDot: Int32Array`, `slotItem: Int32Array` (`kind` for `Tok`, `-2 - rule` for `Ref`, `-1` for `End`), `slotSite: Int32Array`, and `isEnd: Uint8Array`.

### 4.3 Lowering rules

`lowerBranches(node, owner)` and `lowerItem(node, owner)` lower every combinator exactly as in v1.0, plus:

| Node                                                                 | Lowering                                                                                                                                                                                                                                                                                                                                                                                                                                                                               |
| -------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `Tok`, `Ref`, `Succeed`, `Seq`, `Alt`, `Map`, `Opt`, `Many`, `SepBy` | Standard lowering (left-recursive list rules `L` for `Many`/`SepBy`; hidden rules memoized by `(owner, node identity)`).                                                                                                                                                                                                                                                                                                                                                               |
| `Label(inner, name)`                                                 | Hidden rule `H` with `label: name` and branches `lowerBranches(inner, owner)`.                                                                                                                                                                                                                                                                                                                                                                                                         |
| `Hide(inner)`                                                        | Hidden rule `H` with `hidden: true` and branches `lowerBranches(inner, owner)`.                                                                                                                                                                                                                                                                                                                                                                                                        |
| `NotFollowedBy(inner, kinds)`                                        | Each branch of `lowerBranches(inner, owner)` gets `followForbid                                                                                                                                                                                                                                                                                                                                                                                                                        | = mask(kinds)`. |
| `Select(tagNode, cases)`                                             | Lower `tagNode` into branches; for each literal `t` in `cases`, filter or pair with `cases.get(t)` as a branch `{ items: [...tagItems, caseItem], build: SelectApply }`. When `tagNode` is a literal/enum alternation (the common case), each tag branch pairs directly with its exact case branch (zero ambiguous dead branches!). If `tagNode` is general, a compile-time `SelectDispatch` validates statically that every key in `cases` is reachable and routes at reduction time. |
| `Json(schema)`                                                       | Lowers into exact RFC 8259 JSON BNF rules over the grammar's (or built-in JSON) byte lexer, attaching `schema` metadata to the `RuleIR` for `%json` / Tier-0B bypass.                                                                                                                                                                                                                                                                                                                  |

### 4.4 Semantics-preserving IR optimization pass (`src/compile/optimize.ts`)

Grounded in Kegler (_Marpa and nullable symbols_, arXiv:2303.04093), Scott & Johnstone (FGLL 2016 / EBNF-GLL 2018), and Willis, Wu & Pickering (_Parsley_ ICFP 2020). Runs after lowering and **before** cycle/productivity/state-splitting checks; must preserve exact derivation counts, spans, canonical order, and user-rule boundaries (verified by `T-OPT-EQUIV`):

1. **Exclusively-nulling elimination (`succeed` folding):** Any hidden rule `H` whose language is strictly $\{\varepsilon\}$ with a single derivation (e.g., `succeed(v)`) is folded out of every parent `BranchIR.items` into a `Build.Splice` constant! This eliminates runtime GSS calls for `succeed` and exposes true right-final edges to Leo (§8.1).
2. **`Map` fusion & item-level `Map(Tok)`:**
   - Adjacent `Map(Map(b, f), g)` with identical span collapses into a single fused `ErasedMapFn` calling `g(f(v, span), span)`.
   - A hidden rule whose sole branch is `[Tok(k)]` with `Build.Map(Single, fn)` is eliminated by attaching `mapFn: fn` directly to the caller's `Tok` item (`Item.mapFn`).
3. **Single-branch non-recursive hidden-rule inlining:** A non-recursive, unlabelled, non-hidden, non-`notFollowedBy` hidden rule `H` with 1 branch and no `Map` span dependency (or using `Build.Inline`) is inlined directly into its caller's `items`, reducing GSS push/pop overhead by 30–60% on combinator-heavy grammars. (Inlining is skipped if `items.length` would exceed 32 or if `H` is shared across >4 sites.)
4. **Transparent prefix left-factoring:** Inside any single rule `R` without per-branch `prec` annotations, if multiple branches begin with the same leading `Tok(k)` (e.g., `alt(seq(Ident, LParen, args, RParen), Ident)`), factor the shared prefix into a transparent hidden tail rule `R#tail` while preserving canonical branch indices and span reconstruction. This automatically promotes common non-LL(1) combinator idioms into `LL1_CLEAN` (§5.4), unlocking the Tier-1 fast path!

---

## 5. Static analysis, certification, and `GrammarError`

### 5.1 Token set problems & static DFA diagnostics

```ts
export class GrammarError extends Error {
  readonly problems: readonly GrammarProblem[] // never empty
}

export type RegexFeature =
  | "anchor" // ^ $
  | "wordBoundary" // \b \B
  | "lookaround"
  | "backreference" // \1 \k<name>
  | "lazyQuantifier"

export type GrammarProblem =
  // token set
  | { readonly _tag: "InvalidTokenName"; readonly name: string }
  | { readonly _tag: "UnsupportedRegexFlags"; readonly kind: string; readonly flags: string }
  | { readonly _tag: "UnsupportedRegexFeature"; readonly kind: string; readonly feature: RegexFeature; readonly at: number }
  | { readonly _tag: "RegexSyntax"; readonly kind: string; readonly message: string; readonly at: number }
  | { readonly _tag: "UnknownUnicodeProperty"; readonly kind: string; readonly name: string }
  | { readonly _tag: "TokenAutomatonTooLarge"; readonly kind: string | null; readonly exprNodes: number; readonly dfaStates: number }
  | { readonly _tag: "EmptyMatchingToken"; readonly kind: string }
  | { readonly _tag: "OverlapOnSkipToken"; readonly kind: string }
  | { readonly _tag: "InvalidRepairCost"; readonly kind: string; readonly field: "insertCost" | "deleteCost"; readonly value: number }
  | { readonly _tag: "NoParseKinds" }
  // references
  | { readonly _tag: "UnknownTokenKind"; readonly rule: string; readonly kind: string }
  | { readonly _tag: "UndefinedRule"; readonly from: string; readonly name: string }
  | { readonly _tag: "ForeignRule"; readonly from: string; readonly name: string }
  // structure
  | { readonly _tag: "CyclicDerivation"; readonly cycle: readonly string[] }
  | { readonly _tag: "UnproductiveRule"; readonly rule: string; readonly context: string }
  // precedence & disambiguation (§6)
  | { readonly _tag: "PrecLevelNotFinite"; readonly rule: string; readonly branch: number }
  | { readonly _tag: "PrecOnClosedBranch"; readonly rule: string; readonly branch: number }
  | { readonly _tag: "UnannotatedOperatorBranch"; readonly rule: string; readonly branch: number }
  | {
      readonly _tag: "PrecAssocShape"
      readonly rule: string
      readonly branch: number
      readonly assoc: "left" | "right"
      readonly shape: "prefix" | "postfix"
    }
  | { readonly _tag: "PrecMixedAssoc"; readonly rule: string; readonly level: number }
  | { readonly _tag: "PrecUnknownGroup"; readonly rule: string; readonly group: string }
  | { readonly _tag: "PrecDagCycle"; readonly rule: string; readonly cycle: readonly string[] }
  | { readonly _tag: "PrecMixedNumericAndDag"; readonly rule: string }
  | { readonly _tag: "UnknownForbidTag"; readonly from: string; readonly target: string; readonly tag: string }
  | { readonly _tag: "InvalidClique"; readonly rules: readonly string[]; readonly reason: string }
  // options and limits
  | { readonly _tag: "EmptyLabel"; readonly rule: string }
  | { readonly _tag: "InvalidMaxCandidates"; readonly value: number } // integer >= 2
  | { readonly _tag: "GrammarTooLarge"; readonly slots: number; readonly states: number } // slots > 2^20 or states > 65535
```

### 5.2 Grammar checks (thrown by `compile()`)

All checks run on the optimized, finite-state-specialized IR in $O(|G| \cdot |S|)$ using worklists:

1. **References & tags.** Every `Tok` kind exists in the token set; every `Ref` names a rule in the same grammar; every `forbid` tag names a branch tag or precedence group of the target rule.
2. **Precedence DAG & cliques.** Verify DAG acyclicity via Tarjan SCC (`PrecDagCycle`) and all validity rules of §6.2.
3. **Finite-state compilation.** Build reachable `(rule, precState, forbidFirst, endForbid)` states (§6.3–§6.4).
4. **Nullable.** Least fixpoint `nullable[ruleState]` via reverse-dependency worklist.
5. **Cycles.** Build the unit graph over `(ruleState)` pairs: edge `A → B` when some admitted branch of `A` is `α Ref(B) β` with every item of `α` and `β` nullable. Any SCC with an internal edge is `CyclicDerivation`. Guarantees an **acyclic SPPF** (§9.1).
6. **Productivity.** Least fixpoint `productive[ruleState]` over all pairs reachable from `(r, initialState)` for every user rule `r`. Every reachable pair must be productive (otherwise `UnproductiveRule`), which guarantees **G6 exact `expected()`**.
7. **Labels & options.** Non-empty labels; `maxCandidates` integer ≥ 2; slot bound $< 2^{20}$.

### 5.3 Knuth shortest-derivation fixpoint (`src/compile/repair-tables.ts`)

Grounded in Knuth (1977) and Kim & Yi (2010), computed once during `compile()` in $O(|G| \cdot |S| \log(|G| \cdot |S|))$ using a Dijkstra priority queue over the grammar hypergraph:

- Every parse token `k` has integer `insertCost[k]` (default `2`, or `6` if `avoidInsert: true`, or user-configured) and `deleteCost[k]` (default `2`).
- **`minRuleCost[ruleState]`** and **`minRuleBranch[ruleState]`**: minimum weighted insertion cost to derive a complete terminal string from `ruleState`, and the deterministic witness branch achieving that minimum (breaking ties by declaration order). Guaranteed finite for every reachable `ruleState` by §5.2.6 (productivity)!
- **`minSuffixCost[slot * stateCount + s]`**: sum of minimum insertion costs for remaining items `[dot .. len)` of `slot`'s branch in state `s` (0 at `isEnd`).
- **`minDistToShift[slot * stateCount + s][kind]`** (`Uint8Array`, saturated at 255): minimum weighted insertion cost from `(slot, s)` to reach a configuration that can shift `kind` within or immediately following the current branch. Powers both **zero-search exact EOF completion** (§11.2) and the **admissible A\* heuristic** (§11.3)!

### 5.4 `FIRST`/`FOLLOW` bitsets and determinism certification (`src/compile/certify.ts`)

Grounded in Krishnaswami & Yallop (PLDI 2019), Edelmann, Hamza & Kunčak (PLDI 2020), and Scott & Johnstone (`testSelect`, 2016):

1. **`FIRST` and `FOLLOW` bitsets:** Compute `firstRule[ruleState]` and `followRule[ruleState]` as packed `Uint32Array` bitmasks of width `words = ceil((numKinds + 1) / 32)` (including `EOF` bit), plus per-branch `predictBranch[branchState]` = `FIRST(items) ∪ (nullable(items) ? FOLLOW(ruleState) : ∅)`.
2. **`FIRST` dispatch table (for Tier 2 Batch GLL `testSelect`):** For every `(ruleState, kind)`, precompute the compact slice of admitted branches where `kind ∈ FIRST(b) || nullable(b)`.
3. **Tier classification per reachable `ruleState`:**
   - **`LL1_CLEAN`:** Not left-recursive, `resolver === null`, no Schrödinger `overlap` tokens in `FIRST`, all admitted branches have pairwise-disjoint `predictBranch` sets, and every called callee is `LL1_CLEAN` or `PRATT_CLEAN`. Precomputes flat `ll1Table[ruleState * (numKinds + 1) + kind] -> BranchId | -1`.
   - **`PRATT_CLEAN`:** An operator rule whose closed/prefix branches have pairwise-disjoint `FIRST` sets (and disjoint from infix/postfix lead tokens, or cleanly disambiguated by prefix vs infix position), whose infix/postfix branches start with `Ref(self)` followed by pairwise-disjoint leading tokens, `resolver === null`, no `overlap` tokens, and all non-self callees are `LL1_CLEAN` or `PRATT_CLEAN`. Compiles to a flat iterative Pratt dispatch table (`prefixTable`, `infixTable`, `leftBP`, `rightBP`, `precTransitions`).
   - **`GENERAL`:** Handled by Tier 2 (batch Arena GLL) / Tier 3 (persistent Streaming GLL).
4. **`certifyDeterministic(entry)`:**
   - First checks `tierOf(entry) === "LL1_CLEAN"` → certificate `"LL1"`, or `"PRATT_CLEAN"` → certificate `"LL1_PRATT"`.
   - Otherwise, runs a fast bounded **SLR(1)** (then canonical **LR(1)** if SLR(1) has conflicts and state count ≤ 4,096) conflict-freedom check over the specialized CFG of `entry` (excluding rules with resolvers, which are explicitly ambiguous by design). If zero shift/reduce and reduce/reduce conflicts exist, the grammar is **provably unambiguous** (a theorem of LR(1)), returning a `DeterministicCompiled` whose `parse()` erases `Ambiguous` from the return type!

### 5.5 Warnings and hybrid static ambiguity analysis (`Compiled.analyze()`)

```ts
export type GrammarWarning<K extends string = string> =
  | { readonly _tag: "EmptyAmbiguity"; readonly rule: string }
  | { readonly _tag: "UnreferencedRule"; readonly rule: string }
  | { readonly _tag: "ShadowedToken"; readonly kind: K; readonly shadowedBy: K }
  | { readonly _tag: "TokenGluingHazard"; readonly left: K; readonly right: K; readonly witness: string }
  | {
      readonly _tag: "AmbiguityWitness"
      readonly entry: string
      readonly rule: string
      readonly tokens: readonly K[]
      readonly witnessCount: number
    }
  | {
      readonly _tag: "AmbiguityUnproven"
      readonly entry: string
      readonly maxWitnessLength: number
      readonly maxSearchSteps: number
    }
```

- **Default `analyze()` (fast, $O(|G|)$):** Emits `EmptyAmbiguity`, `UnreferencedRule`, `ShadowedToken` (from §3.2 DFA minimization), and `TokenGluingHazard` (pairs reachable consecutively in the grammar that can glue under global maximal munch — also vital for `toLark()` and future pretty-printing).
- **Opt-in `analyze({ checkAmbiguity: true })` (AmbiDexter + SinBAD hybrid — Basten 2010/2011; Vasudevan & Tratt SLE 2013):**
  1. **Conservative NU-filter (AmbiDexter):** Build the LR(0)/SLR(1) automaton on the specialized CFG; iteratively mark and strip every item/production that cannot participate in any LR conflict cycle. Any entry whose residual grammar is empty is **provably unambiguous** in milliseconds.
  2. **Witness search (SinBAD):** On the residual unfiltered core, run short-sentence BFS (up to `maxWitnessLength`) followed by seeded randomized derivation generation, feeding each candidate token sequence into `typecomb`'s own engine (`parseTokens` / SPPF counter). Every reported `AmbiguityWitness` is a **100% verified, zero-false-positive minimal ambiguous token sequence**!
  3. **Unproven entries are reported:** an entry that is not certified deterministic, keeps a residual after (1), and yields no witness within the bounds of (2) gets `AmbiguityUnproven`. CFG ambiguity is undecidable, so an empty search is not a proof; the warning keeps "no witness found" from reading as "unambiguous".

---

## 6. Disambiguation: precedence DAGs, indexed exclusions, operator cliques, and `notFollowedBy`

Precedence applies to **operator rules** (user rules with `branches(...)` containing at least one `prec.*` branch) and **operator cliques** (mutually recursive expression rules declared in `DefineOptions.cliques`). Indexed exclusions (`forbid`) and `notFollowedBy` apply uniformly to any rule.

### 6.1 Branch shape and operator cliques

Let $C$ be an operator clique (a single operator rule $\{E\}$ by default, or a declared multi-rule clique $\{E_1, \dots, E_m\}$ sharing a precedence specification). For branch `b` of rule `E ∈ C` with `items.length >= 2`:

- `hasLeft` is true when `items[0]` is `Ref(E')` with `E' ∈ C`.
- `hasRight` is true when `items[last]` is `Ref(E')` with `E' ∈ C`.
- Shape: **infix** (both), **prefix** (right only), **postfix** (left only), or **closed** (neither).

Propagating corner bounds across all `E' ∈ C` solves Afroozeh et al. (SLE 2013)'s indirect-recursion deep-conflict hole (e.g., `Expr -> LetExpr`, `LetExpr -> let x = Expr in Expr` in `1 + let x = 2 in 3 + 4`).

### 6.2 Precedence DAGs and validity rules

Every numeric operator rule compiles into a canonical total-order DAG where each distinct finite `level` is a group and `level_a > level_b` defines `tighterThan`. Alternatively, a rule/clique may supply an explicit partial-order `PrecDagSpec` (Danielsson & Norell IFL 2008/2011):

- Let $G_1 \succ G_2$ denote the transitive closure of `tighterThan` (verified acyclic: `PrecDagCycle`).
- Groups $G_1, G_2$ are **incomparable** ($G_1 \parallel G_2$) when $G_1 \neq G_2$, $G_1 \not\succ G_2$, and $G_2 \not\succ G_1$.
- Mixing numeric `prec.left/right/nonAssoc` and named `prec.group` on the same clique is `PrecMixedNumericAndDag`.
- All v1.0 validity checks remain enforced: `PrecLevelNotFinite`, `PrecOnClosedBranch` (except `prec.tagged`), `UnannotatedOperatorBranch`, `PrecAssocShape` (`left` on prefix or `right` on postfix), `PrecMixedAssoc` (same numeric level with differing `assoc`).

### 6.3 Bitset `PrecState` automaton

Assign every precedence group in clique $C$ a dense bit index `0 .. g-1` and every branch tag a dense bit index `0 .. t-1`:

```ts
interface PrecState {
  readonly lMask: bigint         // bit g set => left-open branches in group g are FORBIDDEN
  readonly rMask: bigint         // bit g set => right-open branches in group g are FORBIDDEN
  readonly noPrefixMask: bigint  // bit g set => prefix branches in group g are FORBIDDEN
  readonly noPostfixMask: bigint // bit g set => postfix branches in group g are FORBIDDEN
  readonly forbidTopMask: bigint // bit t set => branches carrying tag/group t are FORBIDDEN at root
}
```

State `0` is all zeros (`0n`).

**Admission.** In state `S`, branch `b` (group bit `g`, tag bit `t`) is admitted iff:

1. `(S.forbidTopMask & t) === 0n`, and
2. `b` is closed, OR:
   - `hasLeft ⇒ (S.lMask & g) === 0n`,
   - `hasRight ⇒ (S.rMask & g) === 0n`,
   - `isPrefix ⇒ (S.noPrefixMask & g) === 0n`,
   - `isPostfix ⇒ (S.noPostfixMask & g) === 0n`.

**Transition.** For an operator branch `b` with left-corner group `pL`, right-corner group `pR` (for symmetric branches `pL = pR = p`), associativity `a`, and call-site `refOpts`:

Let `looser(p) = { q : p ≻ q }` and `incomp(p) = (incomparable === "reject") ? { q : q ∥ p } : ∅`.

| Call position                                | `lMask`                                                 | `rMask`                                                | `noPrefixMask`                             | `noPostfixMask`                             | `forbidTopMask`    |
| -------------------------------------------- | ------------------------------------------------------- | ------------------------------------------------------ | ------------------------------------------ | ------------------------------------------- | ------------------ |
| left corner (`i = 0`, `hasLeft`)             | `S.lMask \| deepLeft(refOpts)`                          | `looser(pL) \| incomp(pL) \| (a ≠ "left" ? {pL} : 0n)` | `0n`                                       | `(isPostfix && a = "nonAssoc") ? {pL} : 0n` | `shallow(refOpts)` |
| right corner (`i = last`, `hasRight`)        | `looser(pR) \| incomp(pR) \| (a ≠ "right" ? {pR} : 0n)` | `S.rMask \| deepRight(refOpts)`                        | `(isPrefix && a = "nonAssoc") ? {pR} : 0n` | `0n`                                        | `shallow(refOpts)` |
| interior (`0 < i < last`) or non-clique call | `deepLeft(refOpts)`                                     | `deepRight(refOpts)`                                   | `0n`                                       | `0n`                                        | `shallow(refOpts)` |

Deep conflicts are handled identically to v1.0 via inherited `S.lMask` / `S.rMask`. Indexed exclusions (`g.ref("stmt", { forbid: ["IfNoElse"] })`) and asymmetric operators (`prec.asymmetric({ left, right }, ...)`) compile into the **exact same single-array lookup `transitions[site][state]`** at runtime — zero extra runtime cost per branch!

### 6.4 Compile-time finite-state `notFollowedBy` specialization

Grounded in Barash & Okhotin (2012/2014) 1-token right context and CFG–DFA product construction:

When a grammar contains one or more `notFollowedBy(p, ...kinds)` nodes, `compile()` folds 1-token follow restrictions into the finite state index alongside `PrecState` — producing a **100% pure CFG** with zero runtime changes to GLL, Leo, or SPPF evaluation:

- Each compiled rule state is a tuple `(rule, precState, forbidFirst, endForbid)`:
  - `forbidFirst: bigint` (top-down): token kinds forbidden as the **first** token consumed by this rule.
  - `endForbid: bigint` (bottom-up): token kinds forbidden **immediately after** this rule completes (synthesized from `BranchIR.followForbid` and from the rightmost item's `endForbid`).
- **Branch specialization:** For a branch `X_0 X_1 … X_{k-1}` with `followForbid = F` starting in `(precState, forbidFirst)`:
  1. Thread a running `curForbid = forbidFirst` left-to-right across items `0 .. k-1`:
     - On `Tok(t)`: if `t ∈ curForbid`, this specialization is **pruned** (dead); otherwise `curForbid` resets to `0n` (a token was consumed!).
     - On `Ref(R)`: split over each reachable synthesized `e = endForbid` of `(R, childPrec, curForbid)` (pruning any unreachable/unproductive `e`). After `Ref(R, e)`, `curForbid` becomes `e` (if `R` was non-empty, `e` already captures `R`'s own trailing restriction; if `R` derived `ε`, `R`'s `ε`-specialization passes `curForbid` through into `e`!).
  2. At branch end, the branch's synthesized `endForbid` is `curForbid | F`.
- **Entry rules:** An entry rule `E` starts with `forbidFirst = 0n` and accepts the union of all productive `(E, 0, 0n, e)` (since EOF violates no token restriction).
- **Cost:** When a grammar uses no `notFollowedBy`, `forbidFirst = endForbid = 0n` everywhere (zero state expansion). For dangling-else (`IfNoElse = seq("if", c, "then", s).notFollowedBy("else")`), `stmt` specializes into just **2 states** (`endForbid = ∅` and `endForbid = {else}`), automatically eliminating both shallow and arbitrarily nested dangling-else ambiguities, keeping **G6 (`expected()`) 100% exact**, and serializing **100% cleanly to `hadal` Lark**!

### 6.5 Worked cases (all in `T-PREC`, `T-PREC-DAG`, `T-DANGLING-ELSE`, `T-PREC-PRATT`)

All 10 worked cases from v1.0 (`a - b - c`, `a ^ b ^ c`, `-2 ^ 2`, `2 ^ -3`, `-a!`, `x + if c then a + b`, `a ^ b! ^ c`, `a < b < c`, `nonAssoc(1)` vs `1.5`, `- - x`), PLUS:

| Case                                                                    | Mechanism                                         | Result                                                               |
| ----------------------------------------------------------------------- | ------------------------------------------------- | -------------------------------------------------------------------- |
| `a & b == c` (`bitAnd ∥ eq`, `incomparable: "reject"`)                  | Precedence DAG                                    | `Rejected` (forces `(a & b) == c` or `a & (b == c)`)                 |
| `a ? b : c = d` (`ternary`: asymmetric `{ left: cond, right: assign }`) | `prec.asymmetric`                                 | `a ? b : (c = d)`, while `a = b ? c : d` parses as `a = (b ? c : d)` |
| `if c1 then if c2 then a else b`                                        | `forbid: ["IfNoElse"]` OR `notFollowedBy("Else")` | `if c1 then (if c2 then a else b)` uniquely                          |
| `if c1 then if c2 then a else if c3 then b else d`                      | Deep `notFollowedBy("Else")`                      | Every `else` binds to innermost open `if`                            |
| `1 + let x = 2 in 3 + 4` (`Expr` & `LetExpr` in clique)                 | Operator clique                                   | `1 + (let x = 2 in (3 + 4))`                                         |

---

## 7. Multi-tier parsing engine

typecomb compiles every grammar into one shared table representation and automatically selects the fastest sound execution tier. All three tiers produce **identical `ParseResult`s (G9)**.

### 7.1 Tier 1: Certified deterministic zero-GSS, zero-SPPF fast path (`src/engine/fast.ts`, `src/engine/zipper.ts`)

Grounded in Krishnaswami & Yallop (PLDI 2019) and Edelmann, Hamza & Kunčak (_Zippy LL(1)_, PLDI 2020). Activated automatically whenever `tierOf(entry)` is `"LL1_CLEAN"` or `"PRATT_CLEAN"` (unless disabled via `CompileOptions.enableFastPath: false` for differential testing).

#### Batch `parse()` / `parseTokens()` / `recognize()`: Iterative Flat-Stack Machine

- Uses three reusable flat arrays: `slotStack: Int32Array`, `stateStack: Int32Array`, `startPosStack: Int32Array`, plus `valStack: unknown[]` (omitted in `recognize`).
- **Zero GSS nodes, zero SPPF nodes, zero `Map`/`Set` allocations, zero second evaluation pass.**
- On `Ref(rule, site)`: looks up `branch = ll1Table[ruleState * (numKinds + 1) + la]` in $O(1)$ (or enters the iterative Pratt loop for `PRATT_CLEAN` rules using `prefixTable` + `infixTable` + `precTransitions`).
- On `Tok(k)`: verifies `la === k`, pushes token (applying `Item.mapFn` if present), advances `pos`.
- On `isEnd[slot]`: pops frame, computes `span = spanOf(frameStart, pos)`, executes `Build` directly onto `valStack`, and continues parent slot!
- On mismatch (`branch < 0` or `la !== k`): computes exact `expected()` from `FIRST` bitsets + labels on the current `slotStack` (and enclosing `ErrorContext[]` directly from `slotStack` frames with `frameStart < pos`!) and returns `Rejected`!

#### Streaming `start()` / `feed()` on `LL1_CLEAN`: Zippy LL(1) Persistent Zipper

- A `ZipperState` is a tiny immutable persistent linked list of pending frames `{ slot, state, startPos, acc, parent }` plus `pos`, `tokens: TokenLog`, and precomputed `FIRST` bitmask.
- `feed(tok)` advances the zipper focus in **$O(1)$ amortized time**, sharing the entire parent stack across branches (`s.feed(a)` and `s.feed(b)` never copy the stack!), with `expected()` computed directly from the top frame's `FIRST` bitset and enclosing labels.
- For `PRATT_CLEAN` and `GENERAL` grammars, `start()` uses Tier 3 persistent streaming GLL.

### 7.2 Tier 2: Batch lookahead-filtered Arena GLL (`src/engine/batch-gll.ts`)

Grounded in Afroozeh & Izmaylova (_Iguana_, CC 2015), Scott & Johnstone (`testSelect`, SCP 2016; BSR, SCP 2019), and Johnstone (SLE 2023). Used by `parse()`, `parseTokens()`, and `recognize()` whenever `tierOf(entry) === "GENERAL"`.

Because batch execution discards GSS and SPPF before returning `ParseResult`, it eliminates V8 heap and GC bottlenecks while implementing the exact lockstep GLL + Leo semantics of §7.4 and §8:

1. **1-token `FIRST` lookahead dispatch (`testSelect`):** At step `j`, `la = (j < n) ? tokens[j].kindId : EOF_KIND`. `gssFor(ctx, ruleState)` seeds **only** branches in `predictBranches[ruleState][la]` (branches whose `FIRST` contains `la` or that are nullable). Cuts dead descriptors and GSS edges 5×–10× on real languages while preserving exact failure positions (on failure at step `j`, `expected()` and `ErrorContext[]` are reconstructed cleanly from the live frontier/unfiltered `FIRST` at `j`!).
2. **Zero-`HeapNumber` Smi deduplication & generation-stamped scratchpad:**
   - **Never** computes `slot * 2^32 + leftId` (which exceeds V8's 30-bit Smi limit and heap-allocates a `HeapNumber` per descriptor!).
   - Instead, `seen` is a **flat open-addressed `Int32Array` hash table** storing 32-bit triples `(gssIdx, slot, leftNodeIdx)` with a monotonically incremented `stepGen` stamp — reset in $O(1)$ per step (zero `Set`, zero `Map`, 100% V8 Smi!).
   - `gssHere` and `popped` are generation-stamped flat `Int32Array`s (`gssStamp[ruleState] === stepGen`, `poppedStamp[gssIdx] === stepGen`).
   - Worklist `ctx.work` is stored as parallel flat typed arrays (`workTag: Uint8Array`, `workA: Int32Array`, `workB: Int32Array`, `workC: Int32Array`, `workD: Int32Array`) — zero `WorkItem` object allocations.
3. **Flat `Int32Array` SoA Arenas + Inline First Alternative:**
   - GSS nodes, GSS edges, Leo links/frames, and SPPF nodes (`Leaf`, `Inter`, `Nonterm`) are stored as dense integer indices in growable `Int32Array` arenas (Structure-of-Arrays: `sppfKind`, `sppfGss`, `sppfSlot`, `sppfEnd`, `sppfBranch0`, `sppfLeft0`, `sppfRight0`, `sppfExtraHead`).
   - Every `Nonterm` and `Inter` node stores its **first derivation inline** (`sppfBranch0`, `sppfLeft0`, `sppfRight0`), allocating an `extraAlts` linked-list entry ONLY on a second derivation (ambiguity) — eliminating ~3× object overhead on unambiguous parses!
   - When `tokens` contains Schrödinger `overlap` tokens, shifting at step `j` iterates over all active kinds of `tokens[j]`.

### 7.3 Tier 3: Persistent lockstep streaming GLL (`src/engine/stream-gll.ts`)

Used by `start()` / `feed()` / `finish()`, `IncrementalSession`, and `parseRecovering()` for non-`LL1_CLEAN` grammars.

#### Lockstep model and column immutability

Step `j` shifts token `j - 1` (for `j > 0`) and runs every call, completion, and empty derivation ending at `j` to a fixpoint. Only then does step `j + 1` begin.

**Invariants (column immutability):**

1. A `GssNode` `v` with `v.startPos = j` receives edges only during step `j`.
2. An SPPF node with `endPos = j` receives packed alternatives only during step `j`.
3. Leo links on edges created during step `j` are assigned at the end of step `j` (§8.1), and never after.

Everything a step creates is frozen when the step returns. `ParseState` references only frozen structures; `feed()` creates step-`j+1` structures and never writes to step-≤`j` structures (G5).

#### Runtime structures (with inline first alternative & Smi-safe keys)

```ts
interface GssNode {
  readonly id: number
  readonly rule: RuleId
  readonly state: number // compiled finite state (precedence + notFollowedBy)
  readonly startPos: number
  readonly edges: GssEdge[] // appended only during step startPos
}

interface GssEdge {
  readonly nextSlot: SlotId
  readonly left: Forest | null
  readonly parent: GssNode
  leo: LeoLink | null // assigned only at the end of the edge's creation step (§8.1)
}

interface LeoLink {
  readonly target: GssNode
  readonly chain: LeoFrame | null // null in recognize mode
  readonly minSuffixCost: number // O(1) accumulated minimum suffix repair cost (§11.2)
}

interface LeoFrame {
  readonly branch: BranchId
  readonly left: Forest | null
  readonly gss: GssNode
  readonly next: LeoFrame | null // outward, towards target; last frame completes target
}

type Forest = LeafNode | InterNode | NontermNode

interface LeafNode {
  readonly tag: "Leaf"
  readonly id: number
  readonly pos: number
  readonly token: Token<string>
}

/** Partial derivation: items [0, dot) of a branch, started by `gss`. Interned by (slot, gss) per step. */
interface InterNode {
  readonly tag: "Inter"
  readonly id: number
  readonly slot: SlotId // dot >= 2 and dot < items.length
  readonly gss: GssNode
  readonly endPos: number
  // Inline first alternative (Afroozeh & Izmaylova CC 2015) — avoids Packed[] allocation when unambiguous:
  branch0: BranchId
  left0: Forest | null
  right0: Forest | null
  extraAlts: Packed[] | null // null in the 99.9% unambiguous case
}

/** Completed derivation of gss.rule over [gss.startPos, endPos). Interned by gss per step. */
interface NontermNode {
  readonly tag: "Nonterm"
  readonly id: number
  readonly gss: GssNode
  readonly endPos: number
  firstAlt: Packed | LeoPacked // always present in buildForest mode
  extraAlts: (Packed | LeoPacked)[] | null // null unless ambiguous
}

interface Packed {
  readonly tag: "Packed"
  readonly branch: BranchId
  readonly left: Forest | null
  readonly right: Forest | null
}

interface LeoPacked {
  readonly tag: "LeoPacked"
  readonly chain: LeoFrame
  readonly tail: NontermNode
}

interface FrontierItem {
  readonly slot: SlotId // slotItem[slot] is a Tok
  readonly left: Forest | null
  readonly gss: GssNode
}
```

**Deferred `Tok`-initial branch dispatch (streaming optimization):** Inside `gssFor`, branches whose first item is `Tok(k)` (`dot = 0` directly expecting a terminal) do NOT need to be pushed through `ctx.work` or `seen` — they register `v` directly into `ctx.frontier[k]` (or a lightweight `pendingTok` bucket), eliminating descriptor & `seen` overhead for terminal-led branches while preserving identical frontier semantics!

**`StateImpl`:**

```ts
type StateImpl =
  | {
      readonly tag: "Live"
      readonly session: Session
      readonly pos: number
      readonly tokens: TokenLog | null // null in recognize mode (avoids pinning input ArrayBuffer!)
      readonly frontier: ReadonlyMap<KindId, readonly FrontierItem[]>
      readonly accept: NontermNode | null
    }
  | {
      readonly tag: "Dead"
      readonly session: Session
      readonly pos: number
      readonly failure: ParseError<string>
    }
```

`TokenLog` is a persistent 32-way trie with a tail: $O(1)$ amortized `append`, $O(\log_{32} n)$ `get`, shared between branches, and **omitted (`null`) in `recognize*` mode** so recognition never pins the input buffer.

### 7.4 Normative lockstep step algorithm

Per-step deduplication uses a reusable open-addressed 2-lane `Int32Array` hash table keyed by `(gss.id, slot, left ? left.id + 1 : 0)` (zero `HeapNumber` allocation, supports `slot < 2^20` and `id < 2^31 - 1`; exhaustion ends the parse with `CapacityExceeded`).

```
start(entry):
  session = new Session()
  ctx = newCtx(0)
  root = gssFor(ctx, ruleId(entry), 0)
  session.root = root
  closure(ctx)
  return finishStep(ctx, session, buildForest ? TokenLog.empty : null)

feed(state, token):
  if state is Dead: return Dead(pos + 1, state.failure)
  // Support Schrödinger tokens (`token.altKinds`) as well as normal single-kind tokens:
  kinds = token.altKinds ?? [token.kind]
  matched = [(k, state.frontier.get(kindId(k))) for k in kinds if state.frontier has k]
  if matched is empty:
    return Dead(pos + 1, UnexpectedToken(token, pos, expected(state), errorContext(state)))
  ctx = newCtx(state.pos + 1)
  for (k, items) of matched:
    tok = (k === token.kind) ? token : narrowTokenKind(token, k)
    leaf = buildForest ? Leaf(state.pos, tok) : null
    for it of items: push continuation(ctx, it.slot + 1, it.left, it.gss, leaf)
  closure(ctx)
  return finishStep(ctx, session, state.tokens ? state.tokens.append(token) : null)

closure(ctx):
  while work has unread items:
    w = next work item (FIFO)
    switch w.tag:
      "Desc":     processDesc(ctx, w)
      "Complete": completeWith(ctx, w.gss, Packed(w.branch, w.left, w.right))
      "Leo":      completeWith(ctx, w.link.target, LeoPacked(w.link.chain, w.tail))

processDesc(ctx, { slot, left, gss }):
  switch slotItem[slot].tag:
    "End":                                    // only epsilon branches reach this (dot 0 = len 0)
      push Complete(slotBranch[slot], null, null, gss)
    "Tok":
      ctx.frontier[kind].push({ slot, left, gss })
    "Ref":
      item  = slotItem[slot]
      state = item.site < 0 ? 0 : transitions[item.site][gss.state]
      { node: v, created } = gssFor(ctx, item.rule, state)
      edge = { nextSlot: slot + 1, left, parent: gss, leo: null }
      v.edges.push(edge); ctx.newEdges.push(edge)
      if not created and ctx.popped.has(v.id):
        push continuation(ctx, edge.nextSlot, edge.left, edge.parent, ctx.popped.get(v.id))

gssFor(ctx, rule, state):
  key = rule * stateCount + state
  if ctx.gssHere.has(key): return { node: ctx.gssHere.get(key), created: false }
  v = { id: nextId(), rule, state, startPos: ctx.pos, edges: [] }
  ctx.gssHere.set(key, v)
  // In Tier 2 batch mode, iterate only predictBranches[key][lookahead]; in Tier 3, iterate admitted[rule][state]:
  for b of branchesToSeed(rule, state, ctx.lookahead):
    s0 = firstSlot[b]
    if slotItem[s0].tag === "Tok":            // deferred Tok-initial fast path (no Desc/seen needed!)
      ctx.frontier[slotItem[s0].kind].push({ slot: s0, left: null, gss: v })
    else:
      enqueueDesc(ctx, s0, null, v)
  return { node: v, created: true }

continuation(ctx, nextSlot, left, parent, child):
  if isEnd[nextSlot]:          return Complete(slotBranch[nextSlot], left, child, parent)
  if slotDot[nextSlot] == 1:   return Desc*(nextSlot, child, parent)
  I = internInter(ctx, nextSlot, parent)
  if buildForest: addInterAlt(I, slotBranch[nextSlot], left, child)
  return Desc*(nextSlot, I, parent)

completeWith(ctx, gss, alt):
  N = ctx.popped.get(gss.id)
  if N exists: if buildForest: addNontermAlt(N, alt); return
  N = Nonterm(gss, ctx.pos, alt)
  ctx.popped.set(gss.id, N)
  if gss === session.root: ctx.accept = N
  for e of gss.edges:                         // edges added later this step are replayed in processDesc
    push e.leo ? Leo(e.leo, N) : continuation(ctx, e.nextSlot, e.left, e.parent, N)

finishStep(ctx, session, tokens):
  finalizeLeo(ctx)                            // §8.1
  debugAssert(ctx.frontier is non-empty or ctx.accept !== null)
  return Live(session, ctx.pos, tokens, freeze(ctx.frontier), ctx.accept)
```

**Uniqueness without extra dedup sets** (verified by debug assertions in `T-DEDUP`):

- Each `(slot, left, gss)` descriptor runs once per step (`seen`);
- Each `Tok`-initial branch of a newly created `gss` runs once in `gssFor`;
- Each calling descriptor creates exactly one edge;
- Each `(edge, NontermNode)` pair is continued exactly once.

### 7.5 Binarization, recognize mode, and determinism

Binarization follows Scott & Johnstone (2013): `left` is `null` at `dot = 0`, the single child at `dot = 1`, and an `InterNode` at `dot >= 2`, yielding strict $O(n^3)$ SPPF size and time. `recognize*` sets `buildForest = false`, drops `TokenLog`, and pulls tokens lazily from the byte DFA (§3.2). Work queues are FIFO and maps iterate in insertion order; user-visible evaluation and expectation orders are canonicalized independently of engine arrival order (§8.3, §9.2, §10.1), guaranteeing G7.

---

## 8. Leo's right-recursion optimization

### 8.1 Problem and link finalization (end of every step)

On right-recursive rules (`E = a ^ E | a`, `stmts = stmt stmts | stmt`, prefix chains), plain GLL pops the entire chain at every completion point ($O(n^2)$ time and `NontermNode`s). Leo (1991) compresses deterministic right-final chains so each completion costs $O(1)$.

Note that §4.4's nulling-elimination pass folds trailing `succeed(...)` items into `Build.Splice` before slot creation, ensuring branches like `seq(tok("a"), ref("E"), succeed(tag))` become genuinely right-final (`isEnd[e.nextSlot]`) and benefit from Leo!

An edge `e` is **right-final** when `isEnd[e.nextSlot]`. At the end of step `j`, iterate `ctx.newEdges` **in creation order**. For each right-final edge `e` with caller `g = e.parent`:

```
if g.edges.length !== 1:                 continue  // g has other continuations
eg = g.edges[0]
if not isEnd[eg.nextSlot]:               continue  // g's completion isn't right-final in its caller
if not leoAllowed[g.rule]:               continue
frame = { branch: slotBranch[e.nextSlot], left: e.left, gss: g, next: ? }
if eg.leo !== null:
  // Because eg.nextSlot is right-final, minSuffixCost[eg.nextSlot] === 0; still propagate generically:
  e.leo = {
    target: eg.leo.target,
    chain: buildForest ? { ...frame, next: eg.leo.chain } : null,
    minSuffixCost: eg.leo.minSuffixCost,
  }
else:
  p = eg.parent
  if not leoAllowed[p.rule]:             continue
  outer = buildForest ? { branch: slotBranch[eg.nextSlot], left: eg.left, gss: p, next: null } : null
  e.leo = {
    target: p,
    chain: buildForest ? { ...frame, next: outer } : null,
    minSuffixCost: 0,
  }
```

The root node has no edges, so chains end below it naturally. `leoAllowed[rule]` is `rules[rules[rule].owner].resolver === null`.

**Soundness of creation order:**

1. At the end of step `j`, every GSS node with `startPos <= j` is frozen, so `g.edges.length === 1` is final — keeping chains unbroken even through same-position unit/hidden rules.
2. §5.2.5 forbids cyclic derivations, so no cycle of right-final edges can form within step `j`, and `eg` (being `g`'s sole edge) was pushed immediately after `gssFor(g)` before any descriptor of `g` executed, so `eg.leo` is already final before `e` is visited.
3. Pops during step `j` itself take the plain path; Leo links activate for completions at later steps `> j`.

### 8.2 Completion through a link and cost

`completeWith` (§7.4) pushes `Leo(e.leo, N)` instead of a continuation, adding `LeoPacked(chain, N)` directly to `target`'s `NontermNode` and skipping $O(\text{chain})$ intermediate `NontermNode`s. Each completion point of a depth-$d$ chain costs $O(1)$ time and $O(1)$ `NontermNode`s. Storing `minSuffixCost` on `LeoLink` likewise keeps EOF minimum-cost distance calculation (§11.2) $O(1)$ across 100,000-deep right-recursive chains!

### 8.3 Semantic invisibility (G8) — normative invariants

Leo changes the **shape** of the SPPF, not its derivation set. Evaluation (§9) must produce bit-for-bit identical `ParseResult`s (including ambiguity `rule`, `span`, and user-callback invocation order) to running with Leo disabled. Four exact invariants enforce this (fixing three subtle failure modes identified in v1.0):

1. **Two-phase `LeoPacked` evaluation (left-to-right order):**
   - Never evaluate `tail` before outer `frame.left` subtrees! Doing so evaluates `A -> X B; B -> Y C` right-to-left (`C`, `Y`, `X`), reporting `Ambiguous(Y)` instead of `Ambiguous(X)` (and reversing exception order).
   - Instead, push all `LeoFrame`s onto an explicit stack so the outermost frame is on top:
     - **Phase 1 (outside-in, left-to-right):** Walk from the outermost frame down to the innermost frame, checking/evaluating each `frame.left` (and verifying transparent-region ambiguity under `rules[frame.gss.rule].owner`, NOT `target`!). Then check/evaluate `tail`. If any child or transparent `frame.left` is ambiguous, report that exact leftmost-innermost ambiguity immediately.
     - **Phase 2 (inside-out, bottom-up):** Pop frames from innermost to outermost, applying each frame's `build` (with `frame.left`'s value and the accumulated child value) over span `[frame.gss.startPos, endPos)`.
2. **Local spine-trie reconstruction on multi-alternative `LeoPacked` nodes:**
   - When a `NontermNode` `N` has $\ge 2$ alternatives and at least one is `LeoPacked`, flat simultaneous comparison of all spines fails when $\ge 3$ alternatives diverge at different depths (e.g., `S -> A | 'x' 'y'`, `A -> B`, `B -> 'x' C | 'x' 'y'` has 3 alts at `vS` whose divergence at `vS` masks the innermost ambiguity at `vB`!).
   - On this slow path (triggered **only** when `N` has $\ge 2$ alternatives and $\ge 1$ is `LeoPacked`), unfold each alternative from outside in into its sequence of `(gss, branch, left)` steps and merge shared prefixes by `(gss.id)` into a temporary local **spine trie** of virtual `NontermNode`s (cost: $O(\sum \text{chain lengths})$). Then run standard post-order left-to-right evaluation (§9.2) on that reconstructed trie! Because shared prefixes collapse back into their exact uncompressed `NontermNode` (such as `vB`), the innermost-leftmost ambiguity rule and span are guaranteed exact for any number of alternatives.
3. **Canonical alternative order before child-ambiguity traversal:**
   - Because Leo reaches `target` in 1 hop instead of $k$ hops, FIFO arrival order into `N.alts` can differ with Leo on vs off (changing which ambiguous child wins in `S -> A | X` when both `A`'s child and `X` are ambiguous!).
   - Before recursing into children of any node with $\ge 2$ alternatives, sort its alternatives in **canonical order** (branch declaration index ascending, then split position ascending — matching §9.2!).
4. **Resolver isolation:** `leoAllowed` excludes every rule owned by a user rule with a `resolver`, so resolvers never receive candidates compressed across a child boundary.

`T-LEO-EQUIV` enforces all four invariants via property testing across random grammars (including multi-branch ambiguous chains, nested left/right recursion, and split completions) with Leo enabled vs disabled.

---

## 9. Evaluation semantics and lossless Red-Green CST

### 9.1 Derivations, values, and boundaries

- A **derivation** of an SPPF node is one choice of packed alternative at that node and, recursively, at every node beneath it. Because the SPPF is acyclic (§5.2.5), every derivation is finite.
- The **value** of a derivation of branch `b` over span `σ` is `build_b(itemValues, σ)`, where a `Tok` item yields its `Token` (or `item.mapFn(token, token.span)` when fused in §4.4), a `Ref` item yields the child node's value, and `build` is interpreted as in §4.2.
- **User-rule nodes are boundaries.** Hidden-rule nodes and `InterNode`s are **transparent**: they belong to the region of their `owner` user-rule node.
- The **candidates** of a user-rule node `N` are the derivations of `N` expanded through transparent nodes, stopping at leaves and child user-rule nodes.

### 9.2 Result, counting, canonical order, and resolvers

Evaluate user-rule nodes in **post-order, left to right** (visiting multi-alternative nodes in canonical order per §8.3.3):

1. If any child user-rule node is ambiguous (unresolved), the result is that child's `Ambiguous`. The first one found in post-order left-to-right wins (innermost and leftmost).
2. Otherwise, count `N`'s candidates over its transparent region, saturating at `maxCandidates + 1` (default `64`) via memoized sum/product (polynomial time even on exponentially ambiguous `S = S S S | a`).
   - **1 candidate:** follow the unique derivation directly with zero enumeration.
   - **> 1 candidate, with a resolver:** if `count <= maxCandidates`, enumerate candidate values in **canonical order** (lexicographic over choices left-to-right: branch declaration index first, then split position ascending, then nested transparent choices) and return `resolver(candidates, span(N))`. Otherwise return `Ambiguous(N, "too_many_candidates")`.
   - **> 1 candidate, without a resolver:** `Ambiguous(N, "no_resolver")`.

### 9.3 Iterative implementation constraints

1. Evaluation is strictly iterative: an explicit frame stack (`Enter`/`Exit` phases) and a memo keyed by node id (Rule 6, G2).
2. Every node is counted once and evaluated once.
3. `LeoPacked` uses the two-phase outside-in / inside-out stack traversal of §8.3.1 (and local spine-trie reconstruction on multi-alt ambiguity per §8.3.2).
4. In Tier 2 batch mode, evaluation reads directly from the `Int32Array` SoA SPPF arenas without allocating intermediate JS forest wrappers.

### 9.4 Spans

```
spanOf(startPos, endPos):
  if startPos < endPos: [tokens[startPos].span.start, tokens[endPos - 1].span.end)
  else:                 offset = startPos < tokenCount ? tokens[startPos].span.start : endOffset
                        [offset, offset)
```

Skipped whitespace/trivia never appears inside a semantic AST node's `Span`.

### 9.5 Opt-in lossless Red-Green CST (`src/eval/cst.ts`)

Grounded in Roslyn (Lippert 2012), SwiftSyntax, and rust-analyzer `rowan`/`cstree`. Purely opt-in (`parseCst`, `parseRecoveringCst`) with **zero cost on normal `parse()`** and **zero change to `Parser<T>`**:

1. **Lexing:** Calls `tokens.lex(input, { trivia: options.trivia ?? "roslyn" })`, capturing every skipped token into `TriviaTable` (`leading`, `trailing`, `eof`) and retaining every `invalid: Span[]` run.
2. **SPPF resolution:** Runs the exact same ambiguity counting and resolver selection as §9.2 (when a resolver chooses a value among multiple candidates, or when the parse is unambiguous, the winning derivation tree defines the CST spine; on `Ambiguous`, returns `Ambiguous` without building a partial CST).
3. **Green tree construction (iterative, bottom-up):**
   - Each user-rule boundary emits one immutable, position-independent `GreenNode { rule, byteWidth, children }`. Hidden rules and `InterNode`s flatten their children directly into their owning user-rule `GreenNode`.
   - Each leaf token `i` emits its `leading[i]` `GreenTrivia` pieces, then `GreenToken` (with `origin` and zero-copy `bytes`), then its `trailing[i]` `GreenTrivia` pieces.
   - In `parseRecoveringCst()`, every `Deleted` token and `InvalidCharacters` span is spliced into the enclosing `GreenNode` at its exact original byte position as a `GreenError { reason, byteWidth, bytes }`, and every `Inserted` synthetic token appears as a zero-width `GreenToken { origin: "inserted", byteWidth: 0, bytes: EMPTY_BYTES }`.
   - Any `eof` trivia and trailing `InvalidCharacters` attach as final children of the root `GreenNode`.
   - `GreenNode.byteWidth` equals the sum of its children's `byteWidth`s.
4. **Red facade (`CstNode`):** Ephemeral `{ green, offset, parent }` wrapper computed lazily on child access; `span = { start: offset, end: offset + green.byteWidth }`.
5. **Lossless Round-Trip Guarantee (G11):** For every `Parsed` and `Recovered` `CstResult` (even on severely malformed/invalid-UTF-8 inputs!), `cst.toBytes()` equals the original `input: Uint8Array` **byte-for-byte**. Enforced by `T-CST-ROUNDTRIP`.

---

## 10. Expected sets, labels, and enclosing error context

### 10.1 Cycle-safe iterative reverse-propagation label algorithm

In v1.0, walking upward along `g.startPos === j` edges recursively caused an **infinite loop** on left-recursive rules (`expr -> expr '+' expr` has a self-loop `vExpr -> vExpr` at `startPos = j`!), and naive cycle-breaking leaked raw token kinds past rule labels.

**Normative cycle-safe algorithm (`src/engine/expected.ts`):** For a live state at position `j`:

1. **Collect the `startPos === j` GSS subgraph:** Gather all `GssNode`s `g` reachable from frontier items at `j` via edges where `g.startPos === j`. (Bounded by the finite set of GSS nodes created at step `j`.)
2. **Identify exit edges (paths leaving step `j`):**
   - For each node `g` in the subgraph:
     - If `g.edges.length === 0` (`g === session.root`), or `g` has any edge to a parent `p` with `p.startPos < j`: mark `g` as an **exit node**, seeding its outward label set `outLabels[g]` with `{ g.label ?? RAW_TOKEN }` (where `RAW_TOKEN = -1`).
3. **Iterative reverse fixpoint propagation (explicit FIFO worklist, Rule 6):**
   - Build reverse edges `(parent -> child)` for all edges within the `startPos === j` subgraph.
   - For each edge `child -> parent` (both at `startPos === j`), propagate every label `L ∈ outLabels[parent]` downward into `outLabels[child]` as:
     - If `L !== RAW_TOKEN`: propagate `L` unchanged (outermost label wins!).
     - If `L === RAW_TOKEN`: propagate `child.label ?? RAW_TOKEN`!
   - Iterate until no `outLabels[g]` set grows (finite monotone lattice of size ≤ `|labeled rules at j| + 1`; terminates in $O(|E_j| \cdot |\text{labels}_j|)$ with **zero recursion** and **100% immunity to direct or mutual left-recursion cycles**!).
   - Notice: pure cycle edges never originate a `RAW_TOKEN` exit, so a self-loop `vExpr -> vExpr` can never leak `Num` past `expr`'s label `"expression"`!
4. **Emit expectations:**
   - For every non-hidden frontier item `(slot, g)` expecting token kind `k`:
     - If `g.startPos < j`: emit `Token(k, display[k])`.
     - If `g.startPos === j`: for each `L ∈ outLabels[g]`, emit `Label(L)` if `L !== RAW_TOKEN`, else `Token(k, display[k])`.
   - If `accept !== null`: emit `End`.
   - Deduplicate and sort: labels in declaration order, then tokens in declaration order, then `End`.

In Tier 1 (`LL1_CLEAN` Zippy / stack machine), the active stack is strictly acyclic; walk from the bottom frame at `startPos === j` downward to apply the exact same outermost-label rule.

### 10.2 `hide(p)` and token `display` names

- Any frontier item inside a `hide(p)` rule (`rules[g.rule].hidden === true`) is tagged hidden.
- `expected()` omits hidden expectations **unless** every active expectation at `j` is hidden (preventing empty expected sets on a live state!).
- Error recovery's `expectedKinds(state)` (§11.3) always includes hidden tokens so repairs can still insert valid hidden delimiters.
- `Expectation` of tag `"Token"` carries `display?: string` from `TokenSpec.display` when defined; `describe()` prefers `display` over the raw kind identifier.

### 10.3 Zero-happy-path-cost enclosing `ErrorContext[]` and `diagnose` hooks

Grounded in Willis & Wu (_Parsley_, 2021–2024):

- **Enclosing construct context (zero cost on valid parses):** When `feed()` transitions to `Dead` or `finish()` yields `UnexpectedEnd`, perform a bounded BFS upward from the failing state's frontier `GssNode`s along edges to ancestors `a` with **`a.startPos < j`** (user rules or labeled hidden rules that have already consumed ≥ 1 token and are still open!).
- Sort by `startPos` descending (innermost open construct first), deduplicate by `(rule, startPos)`, cap at 8 frames, and attach as `context: readonly ErrorContext[]` (e.g., `expected ')' while parsing call starting at byte 7`).
- **Post-failure `diagnose` hooks:** If `DefineOptions.diagnose` is provided, on any `Rejected` `UnexpectedToken` or `UnexpectedEnd`, invoke hooks in declaration order until one returns a non-null `ErrorHint`, attaching it to `error.hint`. Hooks never run during valid parses and never alter G6 `expected()`.

---

## 11. Error recovery: A\* + CPCT+ over persistent GLL

Grounded in Diekmann & Tratt (_CPCT+_, ECOOP 2020), Kim & Yi (_LR Error Repair Using A\*_, Acta Informatica 2010), Knuth (1977), and Medeiros & Mascarenhas (2020/2025).

> **v2.0 Fix over v1.0:** v1.0 §11.2 used `beamWidth = 16` sorted `Insert < Replace < Delete`, which silently dropped ALL `Replace` and `Delete` edits whenever a state expected ≥ 16 tokens, failed on > 3 unclosed delimiters at EOF, and lacked forward ranking (causing cascading errors). v2.0 replaces it with exact EOF completion plus bucketed A\* + CPCT+ forward ranking.

### 11.1 API

```ts
export interface RecoveryOptions<K extends string> {
  /** Maximum weighted repair cost per error site (default costs: Insert=2, Delete=2, Replace=3, Shift=0). Default 6. */
  readonly maxCostPerSite?: number
  /** Maximum error sites repaired before giving up. Default 20. */
  readonly maxSites?: number
  /** Deterministic queue expansion budget per error site (preserves G7 determinism; no wall-clock timers). Default 2048. */
  readonly maxRepairSteps?: number
  /** Consecutive real tokens that must shift cleanly to confirm a repair. Default 3. */
  readonly confirmTokens?: number
  /** Maximum tied min-cost repair sequences collected for CPCT+ forward ranking. Default 16. */
  readonly maxCandidatesPerSite?: number
  /** Forward lookahead tokens parsed in `recognize` mode to rank tied min-cost repairs (CPCT+). Default 64. */
  readonly rankWindow?: number
  /** Optional delimiter pairs for balanced-bracket synchronization fallback when A* exceeds budget. */
  readonly syncDelimiters?: readonly (readonly [K, K])[]
  /** Maximum EOF closing insertions allowed by exact zero-search EOF completion. Default 64. */
  readonly maxEofInsertions?: number
}

export type Diagnostic<K extends string> =
  | { readonly _tag: "InvalidCharacters"; readonly span: Span }
  | {
      readonly _tag: "Inserted"
      readonly kind: K
      readonly at: number
      readonly expected: readonly Expectation<K>[]
      readonly context: readonly ErrorContext[]
    }
  | {
      readonly _tag: "Deleted"
      readonly token: Token<K>
      readonly expected: readonly Expectation<K>[]
      readonly context: readonly ErrorContext[]
    }
  | {
      readonly _tag: "Replaced"
      readonly token: Token<K>
      readonly by: K
      readonly expected: readonly Expectation<K>[]
      readonly context: readonly ErrorContext[]
    }

export type RecoveryResult<K extends string, T> =
  | { readonly _tag: "Parsed"; readonly value: T; readonly span: Span }
  | {
      readonly _tag: "Recovered"
      readonly value: T
      readonly span: Span
      readonly diagnostics: readonly Diagnostic<K>[]
    }
  | { readonly _tag: "Ambiguous"; readonly ambiguity: Ambiguity; readonly diagnostics: readonly Diagnostic<K>[] }
  | { readonly _tag: "Rejected"; readonly error: ParseError<K>; readonly diagnostics: readonly Diagnostic<K>[] }
```

### 11.2 Zero-search exact EOF completion (`i === n`)

When the driver reaches `i === n` and `!s.canFinish`, no search is needed:

1. Compute the exact upward completion cost $d_{\text{up}}(g)$ over the live GSS reachable from `s.frontier` (memoized iteratively bottom-up):
   - $d_{\text{up}}(\text{root}) = 0$.
   - For any other GSS node `g`:
     $$d_{\text{up}}(g) = \min_{e \in g.\text{edges}} \begin{cases} e.\text{leo.minSuffixCost} + d_{\text{up}}(e.\text{leo.target}) & \text{if } e.\text{leo} \neq \text{null} \\ \text{minSuffixCost}[e.\text{nextSlot}][e.\text{parent.state}] + d_{\text{up}}(e.\text{parent}) & \text{otherwise} \end{cases}$$
   - Because `LeoLink.minSuffixCost` is accumulated in $O(1)$ (§8.1), $d_{\text{up}}$ runs in $O(\text{live GSS})$ even on 100,000-deep chains!
2. Pick the frontier item `(slot, g)` minimizing $h_{\text{EOF}}(\text{slot}, g) = \text{minSuffixCost}[\text{slot}][g.\text{state}] + d_{\text{up}}(g)$ (tie-breaking deterministically by slot id).
3. Follow the compile-time `minRuleBranch` witness pointers and the winning `d_up` edges iteratively to materialize the exact globally minimum-cost sequence of closing tokens (up to `maxEofInsertions`, default 64), feeding each synthetic `"inserted"` token at `endOffset` into `s` until `s.canFinish === true`.
4. Closes 5 or 50 unclosed delimiters `((((...` in $O(\text{inserted})$ time with zero search!

### 11.3 Bucketed A\* + CPCT+ repair search (`i < n`)

Driver loop:

```
lexed = tokens.lex(input)
diagnostics = lexed.invalid.map(InvalidCharacters)
s = start(entry); i = 0; sites = 0
loop:
  if i == n:
    if s.canFinish: break
    r = completeEof(s, endOffset, maxEofInsertions)   // §11.2 zero-search exact EOF completion
    if r is none: return Rejected(errorAt(s, i), diagnostics)
    s = r.state; diagnostics.push(...r.edits); break
  next = s.feed(tok[i])
  if next.alive: s = next; i += 1; continue
  if sites == maxSites: return Rejected(errorAt(s, i), diagnostics)
  sites += 1
  r = repairAStar(s, i) ?? syncFallback(s, i)
  if r is none: return Rejected(errorAt(s, i), diagnostics)
  s = r.state; i = r.index; diagnostics.push(...r.edits)
result = s.finish(endOffset)
return diagnostics empty ? result : with diagnostics, mapping Parsed to Recovered
```

**`repairAStar(s, i)` specification:**

1. **Integer edge weights (enabling $O(1)$ bucketed priority queue indexed by $f = g + h$):**
   - `Shift` (`tok[index]` is in `expectedKinds(state)`): cost `0`, `index + 1`, `consecutiveShifts + 1`.
   - `Insert x` (`x ∈ expectedKinds(state)`): cost `insertCost[x]` (default `2`, or `6` if `avoidInsert`), `index` unchanged, `consecutiveShifts = 0`. _(Pruning: disallow `Insert` directly after `Delete` at the same index when `replaceCost <= deleteCost + insertCost`.)_
   - `Replace tok[index] -> x` (`x ∈ expectedKinds(state) \ {tok[index].kind}`): cost `Math.min(3, deleteCost[old] + insertCost[x] - 1)` when neither is `avoidInsert`, else `deleteCost[old] + insertCost[x] - 1` (ensuring single `Insert`/`Delete` beats `Replace`, and `Replace` beats `Delete + Insert` while respecting `avoidInsert`!), `index + 1`, `consecutiveShifts = 0`.
   - `Delete tok[index]`: cost `deleteCost[tok[index].kind]` (default `2`), `index + 1`, `consecutiveShifts = 0`.
2. **Admissible heuristic $h(\text{state}, \text{index})$ (Kim & Yi 2010 lifted to GLL):**
   - If `index === n`: $h = h_{\text{EOF}}(\text{state})$ (§11.2).
   - If `index < n`: let $t = \text{tok}[\text{index}].\text{kind}$.
     - If `state.frontier.has(t)`: $h = 0$.
     - Otherwise:
       $$h(\text{state}, \text{index}) = \min\Big(\text{deleteCost}[t],\ \min_{x \neq t} \text{replaceCost}(t, x),\ \min_{(\text{slot}, g) \in \text{frontier}} \text{minDistToShift}[\text{slot}][g.\text{state}][t]\Big)$$
   - Admissible and consistent → guarantees globally minimum-cost repairs are popped first, pruning recursive insertion traps (`( ( (`) immediately via rising $g + h$!
3. **Structural state deduplication (prevents exponential re-expansion):**
   - Hash `(index, consecutiveShifts, liveGssSkeletonHash)` where `liveGssSkeletonHash` hashes the sorted set of `(slot, gss.rule, gss.state)` pairs in `state.frontier`. Discard any popped node whose `gCost` strictly exceeds the best `gCost` already expanded for that signature.
4. **Complete minimum-cost set + CPCT+ forward ranking:**
   - A node is a **goal** when it has ≥ 1 edit and (`consecutiveShifts >= confirmTokens` OR (`index === n && state.canFinish`)).
   - When the first goal is popped at total cost $c^_$, **continue draining** the $f = c^_$ bucket (until `candidates.length === maxCandidatesPerSite` or `steps === maxRepairSteps`) to collect all minimum-cost repair sequences.
   - **Forward ranking (CPCT+):** For each candidate, run `typecomb`'s lightweight `recognize`-mode stepper forward from the candidate's post-repair state across the next `rankWindow` real tokens (default 64) without building SPPF nodes! Keep the candidate(s) that advance **furthest without hitting another syntax error**.
   - Deterministic tie-breakers (G7): fewest `avoidInsert` synthetic tokens → fewest total edits → canonical edit-sequence lexicographic order (`Insert < Replace < Delete`, then declaration order).
   - Rewind to the candidate's state immediately after its final edit (confirmation shifts are not consumed by `repairAStar`; the driver feeds them normally so all SPPF leaves remain real).
5. **Deterministic budget & `FOLLOW`/bracket synchronization fallback (`syncFallback`):**
   - `repairAStar` stops after `maxRepairSteps` queue pops or when $f > \text{maxCostPerSite}$.
   - If `repairAStar` finds no goal (e.g., 20 consecutive garbage tokens), `syncFallback` scans forward deleting tokens (skipping balanced `syncDelimiters` pairs when configured) until reaching a token `tok[k]` in `expectedKinds(s)` or in `FOLLOW` of an enclosing GSS node from which a single minimal completion + `confirmTokens` shifts succeed.

---

## 12. Lark serializer and `hadal` / OpenAI Responses API integration

### 12.1 Public API (`src/lark/`, `src/hadal/`)

```ts
export type LarkDialect = "openai-lark" | "hadal-lark"

export interface LarkOptions {
  /**
   * Target engine dialect and pre-flight budgets. Default `"openai-lark"` — 100% compatible with
   * upstream OpenAI `/v1/responses` (`syntax: "lark"`, plain UTF-8 `custom_tool_call.input`).
   * `"hadal-lark"` emits identical Lark grammar syntax with `hadal`'s larger budgets (64 KiB / 1,000 defs),
   * assumes `hadal`'s bounded lexer rollback (`rollbackFree = true`), and targets `hadal`'s binary-only
   * `syntax: "hadal-lark"` self-contained `"HDT1"` response format.
   */
  readonly dialect?: LarkDialect
  /** Override maximum serialized UTF-8 byte budget (defaults: hadal-lark 65536, openai-lark 20000). */
  readonly maxBytes?: number
  /** Override maximum total rules + terminals budget (default: hadal-lark 1000, openai-lark unlimited). */
  readonly maxDefinitions?: number
  /**
   * How to handle adjacent token pairs that can glue under global maximal munch (§12.4):
   * - `"auto-separate"` (default): automatically emit mandatory universal-separator skip (`WS+`) at gluing boundaries;
   * - `"strict"`: fail with `TokenGluingUnavoidable` if any gluing boundary exists;
   * - `"allow-unsafe"`: emit standard optional `%ignore` and set `certifiedExact = false` with warnings.
   */
  readonly gluingStrategy?: "auto-separate" | "strict" | "allow-unsafe"
  /**
   * How to handle 1-byte non-backtracking rollback hazards in `hadal` / `llguidance` (§12.4):
   * - `"warn"` (default): emit grammar, set `certifiedExact = false`, attach `RollbackHazard` warning with BFS witness;
   * - `"strict"`: fail with `RollbackHazardError`.
   */
  readonly rollbackStrategy?: "warn" | "strict"
  /** Emit `%json { ... }` directly for `json.*` subrules when supported by the target dialect. Default true. */
  readonly emitEmbeddedJson?: boolean
  /**
   * Compress rule names (`r0`, `r1`, ...) and inline single-use non-recursive rules to stay within
   * OpenAI's ~20 KiB and `hadal-lark`'s 64 KiB / 1,000-definition limits. Default `"auto"`.
   */
  readonly compact?: boolean | "auto"
}

export interface LarkGuarantees {
  /** True iff L_target(grammar) === L_typecomb(entry) is statically proved (all 3 theorems in §12.4 hold). */
  readonly certifiedExact: boolean
  /** True iff all precedence DAGs, nonAssoc, indexed exclusions, and notFollowedBy constraints are exactly encoded. */
  readonly precedenceExact: boolean
  /** True iff equal-length priority overlaps are exactly subtracted via `& ~(...)`. */
  readonly priorityExact: boolean
  /** True iff no token-gluing over-acceptance can occur under the emitted skip strategy. */
  readonly gluingFree: boolean
  /** True iff no 1-byte non-backtracking rollback under-acceptance hazard exists in `hadal`/`llguidance`. */
  readonly rollbackFree: boolean
  /** True iff `entry` is a pure `json.*` schema permitting Tier-0B native `JSON.parse` bypass (§12.5). */
  readonly isJsonIsomorphic: boolean
}

export type LarkWarning<K extends string = string> =
  | { readonly _tag: "GluingSeparatorInserted"; readonly left: K; readonly right: K; readonly witness: string }
  | { readonly _tag: "UnsafeGluing"; readonly left: K; readonly right: K; readonly witness: string }
  | { readonly _tag: "RollbackHazard"; readonly left: K; readonly right: K; readonly trapToken: K; readonly witness: string }
  | { readonly _tag: "PotentialAmbiguity"; readonly rule: string }
  | { readonly _tag: "BudgetHeadroomLow"; readonly metric: "bytes" | "definitions" | "regexBytes" | "dfaStates"; readonly used: number; readonly limit: number }

export type LarkProblem<K extends string = string> =
  | { readonly _tag: "BudgetExceeded"; readonly metric: "bytes" | "definitions" | "regexBytes" | "lexemeStates" | "totalStates"; readonly used: number; readonly limit: number }
  | { readonly _tag: "TokenGluingUnavoidable"; readonly left: K; readonly right: K; readonly witness: string; readonly reason: "no_skip_token" | "skip_not_universal" | "strict_mode" }
  | { readonly _tag: "RollbackHazardError"; readonly left: K; readonly right: K; readonly trapToken: K; readonly witness: string }
  | { readonly _tag: "UnsupportedOverlapToken"; readonly kind: K }

export interface LarkTapeMap {
  /** Maps `hadal` tape `lexemeId` -> `typecomb` `KindId` (`-1` for ignored/skip lexemes). */
  readonly lexemeToKind: Int32Array
  /** Maps `hadal` tape `(ruleId, branchIdx)` -> `typecomb` `BranchId` (`-1` for synthetic EBNF helpers). */
  readonly ruleBranchOffset: Int32Array
  readonly branchMap: Int32Array
}

export interface LarkArtifact<K extends string, T> {
  readonly _type?: () => T // phantom: binds artifact to the compiled rule's TypeScript type
  readonly entry: string
  readonly dialect: LarkDialect
  readonly grammar: string
  /** SHA-256 hex digest of `grammar` UTF-8 bytes; binds `hadal` Derivation Tapes cryptographically to this exact grammar. */
  readonly sha256: string
  /** Maps `hadal` Derivation Tape `(ruleId, branchIdx)` / `lexemeId` indices back to `typecomb` IR `BranchId` / `KindId`. */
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
  /** If `isJsonIsomorphic`, the exact RFC 8259 JSON Schema object (usable directly with OpenAI `text.format`). */
  readonly jsonSchema?: Readonly<Record<string, unknown>>
}

export type LarkResult<K extends string, T> =
  | { readonly _tag: "Ok"; readonly artifact: LarkArtifact<K, T> }
  | { readonly _tag: "Err"; readonly problems: readonly LarkProblem<K>[] }
```

### 12.2 Target dialect specification (100% OpenAI-upstream compatible across `hadal` and OpenAI)

**Zero proprietary Lark syntax:** `"openai-lark"` (default) and `"hadal-lark"` emit the **exact same OpenAI-upstream / `llguidance` Lark grammar syntax** so every generated grammar works identically on OpenAI's hosted `/v1/responses` API AND on `hadal`. Only budget limits, rollback assumptions, and wire response format (`syntax: "lark"` plain UTF-8 vs `syntax: "hadal-lark"` binary-only `"HDT1"`) differ between `"openai-lark"` and `"hadal-lark"`:

| Constraint                | OpenAI Upstream (`"openai-lark"`)                                                                         | Upgraded `hadal` (`"hadal-lark"`, §12.6)                                                                                            | Serializer Enforcement                                                                                                           |
| ------------------------- | --------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------- |
| Entry rule                | Literal lowercase `start` required                                                                        | Same                                                                                                                                | Always emit `start: r_<entry>`.                                                                                                  |
| Identifier case           | Zero `[a-z]` after leading `_` → **Terminal**; ≥ 1 `[a-z]` → **Rule**. Leading `_` + digit/dash invalid.  | Same                                                                                                                                | Mangle terminals to `T_<UPPER>`; rules to `r_<lower>`.                                                                           |
| Size bounds               | `~20,000` bytes soft cap                                                                                  | `lark_bytes <= 65,536`, `rules + terminals <= 1,000`, `regex_bytes <= 16,384`, `lexeme_states <= 10,000`, `total_states <= 120,000` | Checked pre-flight before returning `Ok`.                                                                                        |
| Terminal `&` / `~`        | Supported in terminals & `%ignore` (`~` raw-byte complement → always intersect with valid-UTF-8 base)     | Same                                                                                                                                | Always emit `BASE & ~(EXCL)` with valid-UTF-8 `BASE`.                                                                            |
| Terminal `.priority`      | Refused                                                                                                   | Refused                                                                                                                             | Exact `& ~(...)` priority subtraction (§12.4) in both!                                                                           |
| Portable regexes          | Normalized `CharClass` rewrites (`\D`/`\W`/`\s`/`\S`/`\0`/`[\b]`/`\p{...}`/ASCII-folded `i`, escaped `/`) | Accepts identical portable regexes cleanly                                                                                          | Always emits portable normalized `CharClass`es (§12.3) so output works identically on BOTH OpenAI upstream and `hadal`!          |
| Right recursion (Leo)     | Upstream Earley (`max_row_items` bounded)                                                                 | **Native Leo optimization** in `hadal/src/grammar/parser.cc` (§12.6)                                                                | Always emits `many`/`sepBy` as inline Lark `*`/`+` (left-recursive in both!).                                                    |
| Lexer rollback (`12.foo`) | 1-byte non-backtracking greedy lexer (`RollbackHazard` possible)                                          | **Bounded last-accept rollback** in `hadal/src/grammar/parser.cc` (§12.6)                                                           | Under `"hadal-lark"`, `rollbackFree = true`; under `"openai-lark"`, Theorem 3 checks and emits exact BFS witness!                |
| Wire format / Tape        | `syntax: "lark"` → plain UTF-8 `custom_tool_call.input` (Tier 0A / Tier 1 `decodeTrusted`)                | **`syntax: "hadal-lark"` → self-contained base64 `"HDT1"` binary tape directly in `custom_tool_call.input`** (zero custom headers!) | `decodeFromTape()` requires `"hadal-lark"` binary `"HDT1"`; `decodeConstrainedText()`/`decodeTrusted()` require `"openai-lark"`. |

### 12.3 Five-stage sound compilation pipeline (`src/lark/emit.ts`)

1. **Stage 1 — Reachable Finite-State Expansion (`(rule, precState, forbidFirst, endForbid)` → Lark Rules):**
   - Traverse reachable compiled states starting from `(entry, 0)` (pruning unreachable rules/states).
   - Emit one named Lark rule per reachable `(userRule, state)` (e.g., `r_expr`, `r_expr__s1`), containing ONLY `admitted[rule][state]` branches with corner/exclusion `Ref` targets rewritten to their exact transitioned rule name!
   - **Result:** 100% exact encoding of left/right associativity, deep conflicts, precedence DAGs, asymmetric ternary, indexed `forbid` exclusions, `nonAssoc`, `noUnary`, and `notFollowedBy` (`precedenceExact = true`).
2. **Stage 2 — Compact EBNF Reconstruction (staying under 1,000 rules / 64 KiB / 20 KiB and avoiding `hadal` non-Leo row blowup):**
   - Reconstruct inline Lark EBNF from each branch's retained combinator structure (`sourceNode`) rather than emitting lowered hidden `RuleIR` nodes as separate named rules:
     - `Opt(x)` → `(x)?`
     - `Many(x, 0)` → `(x)*`
     - `Many(x, 1)` → `(x)+`
     - `SepBy(i, s, 1)` → `i (s i)*`
     - `SepBy(i, s, 0)` → `(i (s i)*)?`
     - Non-recursive single-use hidden `Seq`/`Alt` → inline `(...)`.
   - Convert pure constant-string tokens (single exact UTF-8 string with no overlap subtraction needed, or after verifying disjointness) into quoted string literals `"..."` — maximizing `hadal`'s **`Matcher::forced_chain` Grammar Jump-Forward** (multi-token speculative forcing at zero forward passes)!
   - Deduplicate structurally identical expanded `(rule, state)` bodies (minimizing total rules). When `compact` is enabled (or when raw output exceeds 80% of `maxBytes`/`maxDefinitions`), alpha-rename internal nonterminals to short identifiers `r0`, `r1`, …
3. **Stage 3 — Normalized `CharClass` Regex Emission (NEVER raw `RegExp.source`!):**
   - Walk `typecomb`'s normalized `RegexAst` / `CharClass` range lists directly, rewriting every code-verified `hadal` divergence automatically:
     - **`\D` and `\W`:** NEVER emit `\D`/`\W` (`hadal` treats them as ASCII-only!). Always emit `[^0-9]` / `[^0-9A-Za-z_]`.
     - **`\s` and `\S`:** NEVER emit `\s`/`\S` (`hadal` omits `U+FEFF` from `\s` and excludes `U+0085` from `\S`!). Always emit explicit ECMAScript scalar ranges `[\t-\r \u00a0\u1680\u2000-\u200a\u2028\u2029\u202f\u205f\u3000\ufeff]` and `[^...]`.
     - **`\0` and `[\b]`:** Always emit `\x00` and `[\x08]` (`hadal` rejects `\0` as a backreference and `[\b]` as a bad escape).
     - **`\p{...}` / `\P{...}`:** Expand from `unicode-tables.ts` into explicit scalar ranges `[...]` (sharing repeated large classes via a single named helper terminal `U_ID_START: /.../` to respect `regex_bytes = 16,384`!).
     - **`asciiCaseInsensitive: true`:** Fold ASCII letters directly into `[aA]` ranges in `CharClass` — **NEVER emit `/.../i` or `"..."i`**, avoiding `hadal`'s `Fault::UnicodeCase` on any char ≥ `0x80`!
     - **Escaping:** Inside `/.../`, escape every `/` (including inside `[...]`) as `\/` and `\n` as `\n`. Inside `[...]`, always escape `\`, `]`, `[`, `-`, `^`, `&`, `~`, `/` (prevents `hadal`'s `Fault::ClassSyntax` on `&&`, `--`, `~~`, unescaped `[`, or leading `]`). Strip leading zeros in `\u{...}` so hex length ≤ 6. Never emit `{,m}` inside regexes (always `{0,m}`).
     - **Dot `.` with `s` flag:** Emit `(?s:.)` (or wrap `/.../s`).
4. **Stage 4 — Static Lexical Equivalence Certification & Anti-Gluing Rewrite (§12.4).**
5. **Stage 5 — Pre-Flight Budget Verification:**
   - Measure exact UTF-8 byte length, rule + terminal count, max `/.../` byte length, and exact DFA state counts (already known from `ExprStore`!). Fail deterministically with `BudgetExceeded` if any target engine limit is breached — never wait for a 400 `lark_too_large` or `automaton_too_large` from `hadal` at runtime!

### 12.4 Three-theorem static lexical equivalence certification ($L_{\text{typecomb}}(G) = L_{\text{hadal}}(G')$)

Because `typecomb` runs a **global maximal-munch lexer with declaration-order priority** (§3.2) whereas `hadal` / `llguidance` runs a **context-sensitive 1-byte non-backtracking Earley lexer without `.priority`** (`hadal/src/grammar/lexer.cc`, `parser.cc`), naive Lark emission silently diverges in both directions. Using `typecomb`'s symbolic Boolean derivative `ExprStore` (§3.2), `toLark()` runs **three decidable regular-language emptiness proofs**:

#### Theorem 1 — Exact-Match Priority Disjointness (`priorityExact`)

Let $T_0, \dots, T_{m-1}$ be all declared tokens (parse + skip) in declaration order. For each token $T_i$, test $L(T_j) \cap L(T_i) \neq \emptyset$ for all $j < i$ via `isEmpty(and(E_j, E_i))`.

- Emit $T_i$'s priority-disjoint language using **only** the intersecting higher-priority tokens $j < i$:
  ```lark
  T_IF: "if"
  T_IDENT: /[a-z]+/ & ~(T_IF)
  ```
- Apply the identical subtraction to skip tokens overlapping higher-priority parse tokens.
- Because the left operand of `&` is always a valid-UTF-8 base regex, `hadal`'s raw-byte `~(...)` is safely intersected back to valid UTF-8.
- **Guarantee:** All terminal languages $L'_i$ are pairwise disjoint ($L'_i \cap L'_j = \emptyset$), completely eliminating equal-length priority divergence and context-sensitive keyword leakage (`"if if"`). (Schrödinger `overlap: true` tokens that actually participate in an overlap report `UnsupportedOverlapToken` unless both languages are explicitly modeled.)

#### Theorem 2 — Token-Gluing Freedom & Universal-Separator Auto-Fix (`gluingFree`)

Let $L_{\text{all}} = \bigsqcup_i L'_i$. For each token $A$, compute its non-empty global extension suffixes directly from `TokenSet`'s combined DFA:
$$R_A = (L'_A \backslash L_{\text{all}}) \setminus \{\varepsilon\} = \{ x \in \Sigma^+ \mid \exists u \in L'_A.\; ux \in L_{\text{all}} \}$$
Compute the grammar adjacency relation $\text{Adj}(G) \subseteq T \times T$ of all token pairs $(A, B)$ that can appear consecutively in the expanded CFG (`LAST_TOKENS(X) × FIRST_TOKENS(Y)`). A pair $(A, B)$ is a **gluing pair** iff:
$$\big(R_A \cap \text{Pref}(L'_B) \neq \emptyset\big) \;\lor\; \big(\text{Pref}^+(R_A) \cap L'_B \neq \emptyset\big)$$
(Computed by product-DFA reachability in $< 1\text{ ms}$; when non-empty, BFS yields the shortest concrete gluing witness, e.g. `Return + Ident -> "returnx"`, `Plus + Plus -> "++"`.)

- **Case 1 (No gluing pairs in $\text{Adj}(G)$):** Emit standard `%ignore ...`. `gluingFree = true`!
- **Case 2 (Gluing pairs exist, `gluingStrategy: "auto-separate"`):** Check whether a skip token $S_{\text{sep}}$ satisfies the **Universal Separator Theorem** (Bhat, Dandu, Park & D'Antoni, CPP 2027, arXiv:2611.38514): for every gluing pair $(A, B)$, neither $(A, S_{\text{sep}})$ nor $(S_{\text{sep}}, B)$ is a gluing pair.
  - Omit `%ignore` and instead emit explicit `ws_opt: WS*` between non-gluing symbols (and around `start`) and **mandatory `ws_req: WS+`** between gluing adjacent symbols!
  - **Guarantee:** `hadal` can NEVER generate `"returnx"` or `"++"` across a gluing boundary → $L_{\text{hadal}}(G') \subseteq L_{\text{typecomb}}(G)$ is **formally guaranteed** (`gluingFree = true`)!
- **Case 3 (No skip token, or skip token itself glues):** Fail with `TokenGluingUnavoidable` (under `"auto-separate"`/`"strict"`) or emit with `gluingFree = false` + `UnsafeGluing` warning (under `"allow-unsafe"`).

#### Theorem 3 — 1-Byte Non-Backtracking Rollback Freedom (`rollbackFree`)

Because `hadal/src/grammar/parser.cc:114-126` does NOT roll back when a longer active prefix hits `dead_lexer` from a non-accepting state (e.g., `Num: /[0-9]+/`, `Float: /[0-9]+\.[0-9]+/`, `Dot: /\./`, `Ident: /[a-z]+/` on `"12.foo"`), check for every Earley expected set $E$ (over-approximated per reachable `(rule, state)` / LR(0) item set) and adjacent $(A, B)$ with $A \in E$:

- Does any accepting state $q$ of $A$ have a transition on any byte $c \in \text{FirstByte}(L'_B)$ to a **non-accepting live state** $q' = \delta_E(q, c)$?
- If **NO** for all reachable contexts: `hadal`'s 1-byte greedy lexer never traps on a dead prefix → $L_{\text{typecomb}}(G) \subseteq L_{\text{hadal}}(G')$ is **formally guaranteed** (`rollbackFree = true`)!
- If **YES**: BFS produces the exact minimal trap witness (e.g., `12.foo`, `trapToken: "Float"`), emitting `RollbackHazard` (or `RollbackHazardError` under `rollbackStrategy: "strict"`).

**Master Certification Theorem (G10):**
$$\text{precedenceExact} \land \text{priorityExact} \land \text{gluingFree} \land \text{rollbackFree} \implies \text{certifiedExact} = \text{true} \implies L_{\text{hadal}}(G') = L_{\text{typecomb}}(G)$$

### 12.5 Four-tier sound constrained-decoding extraction & parser bypass (`src/hadal/index.ts`)

When calling `hadal` or OpenAI's `POST /v1/responses`, the API returns a raw UTF-8 string (`custom_tool_call.input` or `output_text`). Blindly casting `raw as T` is unsound for **four reasons**:

1. **Truncation:** `status: "incomplete"` (`max_output_tokens`) returns only a grammar _prefix_, never a complete parse.
2. **Representation mismatch:** A JS runtime cannot cast `"-2^2 + f(1, 2)!"` into `{ tag: "bin", ... }` without constructing the AST objects.
3. **Unverified lexer/precedence drift:** Unless `LarkArtifact.guarantees.certifiedExact` holds, `hadal` could produce a string `typecomb` rejects.
4. **Ambiguity:** `hadal` accepts strings with ≥ 2 derivations, whereas `typecomb` rejects unresolved ambiguity.

`typecomb/hadal` solves this with **four honest, sound extraction tiers** (spanning both co-designed `hadal` and hosted OpenAI APIs):

```ts
/** Minimal structural view of an OpenAI / hadal Responses API reply (zero dependency on the openai SDK). */
export interface HadalResponseLike {
  readonly status: "completed" | "incomplete" | "failed" | "in_progress"
  readonly incomplete_details?: { readonly reason?: string | null } | null
  readonly output: readonly (
    | { readonly type: "custom_tool_call"; readonly call_id: string; readonly name: string; readonly input: string }
    | { readonly type: "message"; readonly content: readonly { readonly type: string; readonly text?: string }[] }
    | { readonly type: string }
  )[]
}

/** Branded zero-copy UTF-8 text statically witnessed as belonging to L(entry). */
export type ConstrainedText<Entry extends string = string> = string & {
  readonly __typecomb_constrained: Entry
}

export type DecodeError<K extends string> =
  | { readonly _tag: "IncompleteResponse"; readonly reason: string; readonly rawText: string }
  | { readonly _tag: "FailedResponse" }
  | { readonly _tag: "MissingOutput"; readonly toolName?: string }
  | { readonly _tag: "WrongDialect"; readonly expected: LarkDialect; readonly actual: LarkDialect }
  | { readonly _tag: "UncertifiedGrammar"; readonly guarantees: LarkGuarantees }
  | { readonly _tag: "InvalidJsonPayload"; readonly message: string }
  | { readonly _tag: "InvalidTape"; readonly reason: "bad_magic" | "truncated" | "sha256_mismatch" }
  | { readonly _tag: "ParseFailed"; readonly result: ParseResult<K, never> }

export type DecodeResult<K extends string, T> =
  | { readonly _tag: "Ok"; readonly value: T; readonly tier: "zero-parse-text" | "zero-parse-json" | "zero-parse-tape" | "fast-ll1-pratt" | "gll" }
  | { readonly _tag: "Err"; readonly error: DecodeError<K> }

/** Builds an OpenAI (`syntax: "lark"`) or `hadal` (`syntax: "hadal-lark"`) `POST /v1/responses` custom tool. */
export function toCustomTool<K extends string, T>(
  name: string,
  description: string,
  artifact: LarkArtifact<K, T>,
): {
  readonly type: "custom"
  readonly name: string
  readonly description: string
  readonly format: { readonly type: "grammar"; readonly syntax: "lark" | "hadal-lark"; readonly definition: string }
}

/** Builds an OpenAI / hadal `text.format` (`json_schema`) payload directly from a `JsonParser<T>`. */
export function toJsonSchemaFormat<T>(
  name: string,
  schema: JsonParser<T>,
): {
  readonly type: "json_schema"
  readonly name: string
  readonly strict: true
  readonly schema: Readonly<Record<string, unknown>>
}

/**
 * TIER 0A — ZERO-PARSE BRANDED EXTRACTION (O(1) CPU, zero lexing, zero parsing):
 * For syntax-validated string outputs (SQL, Python, DSL commands) where the caller needs valid text
 * rather than a JS AST. Verifies `response.status === "completed"` and `artifact.guarantees.certifiedExact`,
 * then brands `custom_tool_call.input` as `ConstrainedText<Entry>` with ZERO parsing CPU cost.
 */
export function decodeConstrainedText<K extends string, T>(
  artifact: LarkArtifact<K, T>,
  toolName: string,
  response: HadalResponseLike,
): DecodeResult<K, ConstrainedText<string>>

/**
 * TIER 0B — ZERO-GLL NATIVE `JSON.parse` BYPASS (zero typecomb lexing, zero GLL, zero Zod/schema walk):
 * For `json.*` schemas enforced by `hadal`'s `text.format: json_schema`, function tool schema, or Lark `%json`.
 * Verifies `response.status === "completed"`, runs V8's native C++ `JSON.parse(raw)`, and recovers `T`
 * inside `src/internal/erased.ts` (Rule 2) with zero post-parse schema validation overhead!
 */
export function decodeJsonTrusted<T>(
  schema: JsonParser<T>,
  response: HadalResponseLike,
  options?: { readonly toolName?: string },
): DecodeResult<never, T>

/**
 * TIER 0C — ZERO-PARSE BINARY `"HDT1"` DERIVATION TAPE EXTRACTION (for `"hadal-lark"`, ANY AST!):
 * Consumes the self-contained base64 `"HDT1"` binary tape emitted directly in `custom_tool_call.input` by
 * `hadal` when `syntax: "hadal-lark"` is requested (§12.6; zero custom HTTP headers).
 * Verifies `response.status === "completed"`, `artifact.dialect === "hadal-lark"`, `"HDT1"` magic, exact byte length,
 * and cryptographic `tape.sha256 === artifact.sha256`:
 * - If unambiguous: runs `compiled.evalTape()` — a single linear `for`-loop invoking `Build` callbacks directly!
 * - If `tape.ambiguous` (grammar has user resolvers): parses the embedded UTF-8 source bytes from the binary tape.
 */
export function decodeFromTape<K extends string, Rules, N extends keyof Rules & string>(
  compiled: Compiled<K, Rules>,
  artifact: LarkArtifact<K, Rules[N]>,
  toolName: string,
  response: HadalResponseLike,
): DecodeResult<K, Rules[N]>

/**
 * TIER 1 — CERTIFIED ZERO-SPPF FAST-PATH DECODING (for hosted OpenAI or non-tape callers):
 * Verifies `response.status === "completed"`, encodes `custom_tool_call.input` to UTF-8 bytes, and runs
 * `compiled.parse(artifact.entry, bytes)` — hitting Tier 1's zero-GSS, zero-SPPF flat `Int32Array` LL(1)/Pratt
 * decoder (~10–50 µs on typical LLM outputs) when deterministic, or Tier 2 Arena GLL otherwise.
 */
export function decodeTrusted<K extends string, Rules, N extends keyof Rules & string>(
  compiled: Compiled<K, Rules>,
  artifact: LarkArtifact<K, Rules[N]>,
  toolName: string,
  response: HadalResponseLike,
): DecodeResult<K, Rules[N]>
```

> **Design Note — Reasoning Separation (CRANE, ICML 2025; Tam et al., EMNLP 2024):** Always attach Lark grammars via `toCustomTool()` (custom tool calling) rather than constraining freeform assistant prose, so `hadal`'s `Qwen4-35B-A3B` reasoning block (`reasoning.effort`) remains completely unconstrained and avoids format-induced reasoning degradation!

### 12.6 `hadal` C++26 hard-cutover co-design specification

Because we control both `typecomb` and `hadal`, four surgical hard-cutover upgrades in `hadal` (all adhering strictly to `hadal/AGENTS.md`: C++26 modules, `-fno-exceptions`, `-fno-rtti`, `core::Result`, `-Werror`, zero default arguments, 0-cost unconstrained fast path) eliminate every dialect workaround and enable true zero-parse AST materialization:

1. **Post-EOS Derivation Tape (`hadal/src/grammar/{builder.cc, compiled.cc, parser.cc, matcher.cc}` + `src/openai/`):**
   - **Zero decode-time cost:** `parser.cc` already keeps every committed `Row` in `rows_` until request completion. Add only `std::uint32_t byte_offset` to `Row` (4 bytes/row) and preserve rule/branch metadata on `CompiledGrammar` for named Lark rules (and `sha256` of the submitted Lark definition).
   - **Once at EOS (exclusively for `syntax: "hadal-lark"`):** Run Scott (2008)'s backward trace over `rows_` in C++26 (~10 µs) to verify uniqueness (`ambiguous` bit) and serialize the self-contained flat little-endian binary tape `"HDT1" | flags:u32 | sha256:32B | event_count:u32 | text_byte_len:u32 | (tag_and_id:u32, aux:u32, startByte:u32, endByte:u32)* | utf8_source_bytes` as base64 directly into `custom_tool_call.input` (zero custom HTTP headers!). Standard `syntax: "lark"` stays 100% verbatim OpenAI upstream plain UTF-8.
   - **In `typecomb` (`src/eval/tape.ts`):** `compiled.evalTape(entry, tape, tapeMap)` validates the 48-byte header, slices the embedded UTF-8 source bytes from the tail, and walks the post-order events in one flat loop pushing `Token` views (`TOK`) and applying `Build` (`REDUCE`) onto a value stack, returning `{ _tag: "Parsed", value, span }` with **zero lexing and zero parsing**.
2. **Leo's Right-Recursion Optimization in `hadal/src/grammar/parser.cc` (~100 LOC C++26):**
   - Add deterministic transitive Leo items (`LeoItem` table per row for single-waiter right-final completions) so arbitrary right-recursive Lark rules stay $O(1)$ items/row instead of $O(n)$, eliminating `MatchFault::RowTooLarge` (`max_row_items = 65,536`) and accelerating constrained decoding.
3. **Bounded Last-Accept Lexer Rollback in `hadal/src/grammar/parser.cc`:**
   - Track the last greedy-accepting `(lexer_state, byte_offset, units)` within the current lexeme inside `Position`; when `lexer_.step(from, byte) == dead_lexer` from a non-accepting state, roll back to `last_accept` and replay the buffered lexeme tail bytes (bounded by `max_rollback_bytes`, default 64). Eliminates `RollbackHazard` under-acceptance (`12.foo` under `Num`/`Float`/`Dot`/`Ident`) directly in `hadal`!
4. **Headless `hadal` Grammar Oracle Binary for CI (`T-LARK-EQUIV` & `T-TAPE-EQUIV`):**
   - Expose a tiny `engine_oracle_grammar` (`hadal-grammar-oracle`) test binary (built by `hadal`'s existing CMake `engine_grammar` target!) that accepts a Lark grammar + input bytes and outputs compile result, accept/reject, and the binary `"HDT1"` Derivation Tape — letting `typecomb`'s Vitest suite run thousands of differential property tests directly against `hadal`'s live C++26 compiler!
   - _(Note: `hadal`'s existing regex dialect in `src/regex/syntax.cc` stays strictly compatible with the Rust/ECMA common subset tested by `hadal`'s 66 existing grammar tests, while `typecomb`'s `toLark()` emits portable normalized `CharClass`es accepted identically by BOTH `hadal` AND OpenAI upstream!)_

---

## 13. Complexity

Let $n$ be the number of tokens, $L$ the input length in bytes, and $|G|$ the grammar size (constant for a compiled grammar).

| Operation / Case                                          | Time                                                       | Space                                          |
| --------------------------------------------------------- | ---------------------------------------------------------- | ---------------------------------------------- |
| Symbolic derivative lexing (`lex()`, `repsFree === true`) | $O(L)$, zero `failed` Set alloc                            | $O(n)$ tokens                                  |
| Symbolic derivative lexing (`lex()`, general, Reps 1998)  | $O(L)$, independent of token count                         | $O(n)$ tokens + flat `failed` table on failure |
| Pull lexing in `recognize()`                              | $O(L)$                                                     | $O(1)$ lexer memory (no `Token[]`)             |
| Incremental `relex()` after byte edit of span $\Delta$    | $O(\Delta + \text{realign})$                               | $O(\Delta)$ new tokens                         |
| Tier 1 `LL1_CLEAN` / `PRATT_CLEAN` batch `parse()`        | $O(n)$, zero GSS/SPPF                                      | $O(\text{depth})$ stack + AST                  |
| Tier 1 `LL1_CLEAN` streaming `feed()` (Zippy zipper)      | $O(1)$ amortized                                           | $O(1)$ amortized persistent frames             |
| Tier 2 / Tier 3 general non-cyclic CFG                    | $O(n^3)$ worst case                                        | $O(n^3)$ worst case                            |
| Linear CFG classes (below)                                | $O(n)$                                                     | $O(n)$                                         |
| `recognize()`                                             | as above                                                   | live GSS only (no `TokenLog`, no `Token[]`)    |
| `expected()` (including left-recursive cycles)            | $O(                                                        | E_j                                            | \cdot | \text{labels}_j | )$  | $O(            | V_j  | )$  |
| EOF recovery (`completeEof`, §11.2)                       | $O(\text{live GSS} + \text{inserted})$                     | $O(\text{live GSS})$                           |
| A\* + CPCT+ site recovery (§11.3)                         | bounded by `maxRepairSteps` + `maxCandidates × rankWindow` | bounded by `maxRepairSteps`                    |
| `toLark()` compilation + 3-theorem lexical certification  | $O(                                                        | G                                              | \cdot | S               | +   | Q_{\text{DFA}} | ^2)$ | $O( | G   | \cdot | S   | )$  |
| Tier 0A `decodeConstrainedText()`                         | $O(1)$                                                     | $O(1)$                                         |
| Tier 0B `decodeJsonTrusted()`                             | native V8 `JSON.parse` ($O(L)$ C++)                        | AST only                                       |
| Tier 0C `evalTape()` / `decodeFromTape()`                 | $O(\text{tape events})$, zero lexing & zero parsing        | $O(\text{depth})$ value stack + AST            |

**Classes in the $O(n)$ row,** each enforced by `T-LINEAR` (via operation-count ratios `count(2n) / count(n) <= 2.1`):

- JSON (RFC 8259) — Tier 1 `LL1_CLEAN`;
- Fully precedence-annotated expression grammars (including §3.8 Calc) — Tier 1 `PRATT_CLEAN` AND Tier 2/3 GLL;
- Left-recursive lists (`many`, `sepBy`);
- Right-recursive lists and chains (Leo, including trailing `succeed`);
- 50,000-deep nesting `((((x))))`;
- Dangling-else with `notFollowedBy` / indexed `forbid`.

---

## 14. Module layout

```
typecomb/
  package.json            name "typecomb", type "module", sideEffects false, zero runtime dependencies,
                          exports: "." -> dist/index.js, "./hadal" -> dist/hadal/index.js
  tsconfig.json           strict, exactOptionalPropertyTypes, noUncheckedIndexedAccess, ES2022
  eslint.config.js        no-explicit-any, no-non-null-assertion, switch-exhaustiveness-check,
                          consistent-type-assertions: "never" (override for src/internal/erased.ts)
  SPEC.md                 this document
  src/
    index.ts              public core exports
    span.ts               Span, spanOf
    tokens.ts             tokens(), rx, TokenSet, Token (lazy text), TriviaPiece, relex()
    lex/
      regex-parse.ts      pattern source → normalized RegexAst + CharClass (§3.2)
      utf8-ranges.ts      CharClass → UTF-8 byte-range sequences
      expr-store.ts       hash-consed symbolic Boolean derivative ExprStore (ByteSet, ACI, RE# rules)
      dfa.ts              global byte minterms, multi-RE derivative DFA, zombie pruning, Hopcroft, repsFree, queries
      lexer.ts            maximal munch (Reps-free fast path + Smi Reps memo), pull lexer, trivia, relex
      utf8.ts             well-formed scalar width + lazy TextDecoder for Token.text
      unicode-tables.ts   GENERATED: property ranges, Unicode 17.0
    token-log.ts          persistent 32-way vector
    parser.ts             Parser<T, Nullability>, combinators, label, hide, notFollowedBy, select, PNode
    json.ts               json.* schema-isomorphic combinators & RFC 8259 JSON Schema builder
    grammar.ts            grammar().define(), branches, prec (numeric + DAG + asymmetric + tagged), cliques
    errors.ts             GrammarError, GrammarProblem, ParseError, Ambiguity, ErrorContext, describe()
    results.ts            ParseResult, DeterministicParseResult, RecoveryResult, CstResult, Diagnostic, Expectation
    internal/
      erased.ts           the ONLY casts: ErasedMapFn, ErasedResolver, value recovery, Tier-0B JSON recovery
      testing.ts          counters, Leo on/off flag, fast-path on/off flag (tests only)
      smi-set.ts          zero-HeapNumber flat open-addressed Int32Array hash tables (seen, Reps memo)
    compile/
      ir.ts               RuleIR, BranchIR, Item, Build, slot tables
      lower.ts            §4.3 lowering
      optimize.ts         §4.4 nulling fold, Map fusion, single-branch inlining, transparent left-factoring
      precedence.ts       §6.1–§6.3 bitset Precedence DAG, cliques, indexed exclusions
      follow-state.ts     §6.4 compile-time finite-state `notFollowedBy` specialization
      analyze.ts          §5.2 references, nullable, Tarjan SCC cycles, productivity, warnings
      repair-tables.ts    §5.3 Knuth shortest-derivation fixpoint (`minRuleCost`, `minSuffixCost`, `minDistToShift`)
      certify.ts          §5.4 FIRST/FOLLOW bitsets, LL1_CLEAN/PRATT_CLEAN tables, SLR(1)/LR(1) certifier
      ambiguity-check.ts  §5.5 AmbiDexter LR(0)/SLR(1) NU-filter + SinBAD witness finder
      index.ts            compile()
    engine/
      fast.ts             §7.1 Tier 1 batch iterative LL(1) + Pratt flat-stack engine
      zipper.ts           §7.1 Tier 1 streaming Zippy LL(1) persistent zipper
      batch-gll.ts        §7.2 Tier 2 batch FIRST-dispatched flat Int32Array SoA Arena GLL
      structures.ts       §7.3 Tier 3 persistent GssNode, GssEdge, Forest (inline first alt), LeoFrame, StateImpl
      step.ts             §7.4 Tier 3 persistent lockstep step (deferred Tok-initial dispatch, Schrödinger feed)
      leo.ts              §8.1 Leo finalization + O(1) minSuffixCost
      state.ts            ParseState implementation (Zippy or Streaming GLL) + IncrementalSession
      expected.ts         §10.1–§10.3 cycle-safe reverse-propagation labels, hide, enclosing ErrorContext
    eval/
      count.ts            §9.2 polynomial candidate counting
      evaluate.ts         §9.3 iterative two-phase evaluation, outside-in/inside-out Leo unfolding, Arena eval
      ambiguity.ts        §8.3.2–§8.3.3 canonical alt sorting + local spine-trie reconstruction
      cst.ts              §9.5 opt-in lossless Red-Green CST evaluator
      tape.ts             §12.6 zero-parse `hadal` Derivation Tape evaluator (`evalTape`)
    recover/
      eof.ts              §11.2 zero-search exact EOF completion
      recover.ts          §11.3 bucketed A* + CPCT+ forward ranking + FOLLOW/bracket sync fallback
    lark/
      types.ts            §12.1 LarkOptions, LarkArtifact, LarkResult, LarkProblem, LarkWarning
      regex-emit.ts       §12.3 Stage 3 normalized CharClass → hadal/llguidance regex emitter
      lex-equiv.ts        §12.4 3-theorem lexical equivalence certifier (& ~ subtraction, gluing + WS+, rollback)
      emit.ts             §12.3 Stages 1, 2, 4, 5 state expansion, compact EBNF reconstruction, budgets
    hadal/
      index.ts            §12.5 toCustomTool, toJsonSchemaFormat, decodeConstrainedText, decodeJsonTrusted, decodeTrusted
  test/
    reference/
      earley.ts           oracle: naive Earley recognizer + derivation counter over the IR
      pratt.ts            oracle: Pratt parser for operator tables
      js-regex-lexer.ts   oracle: maximal munch with JS sticky RegExps over decoded text
      hadal-oracle.ts     optional integration runner invoking local `hadal` binary / `llguidance` for T-LARK-EQUIV
    gen/
      grammars.ts         fast-check arbitraries: small random grammars, operator DAGs, gluing token sets
      inputs.ts           random and sampled token/byte strings
    *.test.ts             suites in §15.2
  bench/
    json.bench.ts, expr.bench.ts, lex.bench.ts, gll-tiers.bench.ts
  scripts/
    gen-unicode-tables.ts reads pinned UCD 17.0 files and writes src/lex/unicode-tables.ts (output committed)
```

Toolchain: TypeScript ≥ 5.6, Node ≥ 20, vitest, fast-check, typescript-eslint.

---

## 15. Milestones and test plan

### 15.1 Milestones

Each milestone ends with its suites green and zero lint/type errors.

| M   | Scope                                                                                                                                                                                                                                                                                                                   | Exit criteria                                                                                   |
| --- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------- |
| M0  | Scaffold: package (`typecomb` + `typecomb/hadal`), tsconfig, lint rules (cast quarantine), CI                                                                                                                                                                                                                           | `npm test` and `npm run lint` pass                                                              |
| M1  | `span`, regex parser + `CharClass`, UTF-8 ranges, symbolic Boolean derivative `ExprStore`, minterm DFA, Hopcroft, `repsFree`, `rx.*`, `overlap`, trivia, `relex`, Unicode 17.0 tables, `TokenLog`                                                                                                                       | T-LEX, T-LEX-BOOL, T-LEX-ORACLE, T-LEX-LINEAR, T-RELEX, T-TOKENLOG                              |
| M2  | Combinators (3-valued `Nullability`, `label`, `hide`, `notFollowedBy`, `select`, `json.*`), `define`, lowering, IR optimization pass, analysis (cycles, productivity, Knuth repair tables)                                                                                                                              | T-TYPES, T-LOWER, T-OPT-EQUIV, T-ANALYSIS                                                       |
| M3  | Tier 3 Persistent Streaming GLL (recognize mode, Schrödinger `feed`, deferred Tok dispatch, cycle-safe `expected()`)                                                                                                                                                                                                    | T-ORACLE-RECOGNIZE, T-PERSIST, T-EXPECTED, T-EXPECTED-CYCLE, T-STACK (recognize)                |
| M4  | SPPF (inline first alt), two-phase iterative evaluation, canonical alt sorting, spans, resolvers, ambiguity, lossless Red-Green CST                                                                                                                                                                                     | T-ORACLE-COUNT, T-EVAL, T-AMBIG, T-SPANS, T-DETERMINISM, T-CUBIC, T-CST-ROUNDTRIP               |
| M5  | Leo + spine-trie reconstruction + `minSuffixCost`                                                                                                                                                                                                                                                                       | T-LINEAR, T-LEO-EQUIV (incl. Bug 1–3 regression cases)                                          |
| M6  | Precedence DAGs, indexed exclusions (`forbid`), operator cliques, asymmetric operators, compile-time `notFollowedBy` specialization                                                                                                                                                                                     | T-PREC, T-PREC-DAG, T-DANGLING-ELSE, T-PREC-PRATT, T-PREC-ERRORS                                |
| M7  | Tier 1 (`LL1_CLEAN` / `PRATT_CLEAN` flat stack + Zippy zipper), Tier 2 (Batch `FIRST`-dispatched Arena GLL + Smi `seen`), `certifyDeterministic`, AmbiDexter+SinBAD `analyze({ checkAmbiguity })`                                                                                                                       | T-FASTPATH-EQUIV, T-CERTIFY, T-AMBIG-ANALYZE, T-LINEAR (all tiers)                              |
| M8  | Enclosing `ErrorContext`, `display`, `hide`, `diagnose`, zero-search EOF completion, A\*+CPCT+ error recovery, `IncrementalSession`, `describe`                                                                                                                                                                         | T-LABELS, T-CONTEXT, T-RECOVER, T-RECOVER-WIDE, T-RECOVER-EOF, T-INCREMENTAL                    |
| M9  | Certified Lark serializer (`toLark`, normalized regex emission, 3-theorem lexical equivalence + `WS+` anti-gluing, pre-flight budgets), `evalTape`, `typecomb/hadal` (Tier 0A/0B/0C/1), and `hadal` C++26 hard-cutover co-design (Leo, rollback, Unicode 17.0 parity, post-EOS Derivation Tape, `hadal-grammar-oracle`) | T-LARK-SYNTAX, T-LARK-REGEX, T-LARK-EQUIV, T-TAPE-EQUIV, T-LARK-BUDGETS, T-JSON-BYPASS, T-HADAL |
| M10 | Docs, examples, benchmarks (Tier 1 vs Tier 2 vs Tier 3, Reps-free vs Reps), API review                                                                                                                                                                                                                                  | README examples compile and pass in CI                                                          |

### 15.2 Suites

All v1.0 suites (`T-LEX`, `T-LEX-ORACLE`, `T-LEX-LINEAR`, `T-TOKENLOG`, `T-TYPES`, `T-LOWER`, `T-ANALYSIS`, `T-ORACLE-RECOGNIZE`, `T-ORACLE-COUNT`, `T-PERSIST`, `T-EXPECTED`, `T-STACK`, `T-EVAL`, `T-AMBIG`, `T-SPANS`, `T-DETERMINISM`, `T-CUBIC`, `T-LINEAR`, `T-LEO-EQUIV`, `T-PREC`, `T-PREC-PRATT`, `T-PREC-ERRORS`, `T-LABELS`, `T-RECOVER`) are preserved and extended with:

- **`T-LEX-BOOL`:** `rx.and`, `rx.not`, `rx.exclude` (block comments `/* ... */`, keyword exclusion); verifies `rx.not` NEVER accepts ill-formed UTF-8 bytes; verifies `ShadowedToken` warning and `repsFree` fast path equivalence; verifies Schrödinger `overlap: true` contextual keywords (`async`/`type` as both keyword and `Ident`).
- **`T-RELEX` (property):** random inputs + random byte edits (insert/delete/replace mid-token, across tokens, in invalid UTF-8); `relex()` equals fresh `lex(newInput)` bit-for-bit, and inspects $O(\Delta)$ bytes on local edits.
- **`T-TYPES` (extended):** `@ts-expect-error` tests proving `many(opt(x))`, `many(succeed(v))`, `many(many(x))`, `opt(opt(x))`, `sepBy(opt(x), opt(y))` fail `tsc`, while `many(g.ref("x"))`, `sepBy(opt(cell), g.tok("Comma"))`, `select`, `json.*`, and `DeterministicCompiled` (no `Ambiguous` case!) pass `tsc --strict --exactOptionalPropertyTypes --noUncheckedIndexedAccess`.
- **`T-OPT-EQUIV` (property):** compares full `ParseResult`s and `expected()` with IR optimization pass (§4.4) on vs off across random grammars (including `succeed`, `Map(Map)`, `Map(Tok)`, and left-factorable `Alt`s).
- **`T-EXPECTED-CYCLE` (Bug 4 regression):** direct left recursion (`expr -> expr '+' expr | num`) and mutual left recursion (`A -> B 'x' | 'a'; B -> A 'y' | 'b'`) with labels at `pos = 0` and mid-input — asserts O(1) termination and zero raw-token leakage past labels!
- **`T-LEO-EQUIV` (Bug 1, 2, 3 regressions + property):** explicitly tests (1) `A -> X B; B -> Y C` with both `X` and `Y` ambiguous (asserting `Ambiguous(X)` both ways!), (2) 3-alt split completion `S -> A | 'x' 'y'; A -> B; B -> 'x' C | 'x' 'y'` (asserting `Ambiguous(B)` both ways!), (3) unequal-hop child ambiguity `S -> A | X` (asserting identical child reported both ways!), plus ≥ 2,000 random grammars.
- **`T-PREC-DAG` & `T-DANGLING-ELSE`:** partial-order DAGs (`a & b == c` rejected under `incomparable: "reject"`, ambiguous under `"ambiguous"`), `PrecDagCycle`, `prec.asymmetric` ternary, operator cliques (`1 + let x = 2 in 3 + 4`), shallow and arbitrarily nested dangling-else via both `forbid` and `notFollowedBy`, plus `T-EXPECTED` verification on `notFollowedBy` grammars.
- **`T-FASTPATH-EQUIV` (property):** runs ≥ 2,000 random `LL1_CLEAN`, `PRATT_CLEAN`, and `GENERAL` grammars through Tier 1 (batch + Zippy), Tier 2 (Batch Arena GLL + `FIRST` dispatch), and baseline Tier 3 GLL (fast path disabled) — asserts bit-for-bit identical `ParseResult`s and `expected()` sets!
- **`T-CERTIFY` & `T-AMBIG-ANALYZE`:** verifies `certifyDeterministic` succeeds on JSON (`LL1`), Calc (`LL1_PRATT`), and LR(1)-only grammars (`SLR1`/`LR1`), and returns `null` on ambiguous grammars; verifies `analyze({ checkAmbiguity: true })` finds minimal verified `AmbiguityWitness`es on dangling-else (without disambiguation) and `S = S S | a`, with zero false positives.
- **`T-CST-ROUNDTRIP` (property):** parses valid, whitespace/comment-heavy (Roslyn & Swift trivia modes), invalid-UTF-8, and error-recovered inputs with `parseCst`/`parseRecoveringCst`; asserts `cst.toBytes()` equals `input` byte-for-byte (G11).
- **`T-CONTEXT`:** asserts `error.context` reports exact enclosing open rules & byte offsets on nested calls/blocks, and `diagnose` hooks attach hints only on failure.
- **`T-RECOVER-WIDE` (Bug 5 regression) & `T-RECOVER-EOF`:** grammar with 30 expected tokens at statement start + single stray token (`Delete` must win, never dropped by beam!), `avoidInsert` prefers deleting stray token over inserting empty `Num`/`Ident`, CPCT+ forward ranking picks the non-cascading repair over an equal-cost cascading repair, and `((((((((((1` (10–50 unclosed parens) recovers in zero search via exact EOF completion!
- **`T-INCREMENTAL`:** applies 50 random edits to a 5,000-token document via `IncrementalSession`; asserts `session.result` equals fresh `parse(newInput)` every time and reuses prefix checkpoints.
- **`T-LARK-SYNTAX` & `T-LARK-REGEX`:** verifies every `hadal` regex rewrite (`\D`, `\W`, `\s`, `\S`, `\0`, `[\b]`, `\p{ID_Start}`, `asciiCaseInsensitive` with non-ASCII chars, `/`, `[...]` metachars, valid-UTF-8 `& ~(...)`), exact rule/terminal case mangling, and all `hadal` pre-flight budget errors (`T-LARK-BUDGETS`).
- **`T-LARK-EQUIV` (differential property test against `hadal` / `llguidance`):** generates random `typecomb` grammars (with precedence DAGs, `nonAssoc`, `notFollowedBy`, overlapping keywords/idents, and gluing token pairs like `Return`+`Ident` and `Plus`+`Plus`):
  1. Verifies every emitted Lark grammar compiles cleanly under `hadal`'s real Lark compiler (zero `Refusal`s!).
  2. Samples valid strings from `hadal`'s matcher and asserts `compiled.parse(entry, bytes)._tag === "Parsed"` whenever `certifiedExact === true`!
  3. Samples valid strings from `typecomb` and asserts `hadal` accepts them whenever `rollbackFree === true` (modulo mandatory `WS+` where inserted)!
  4. Verifies `RollbackHazard` detects `12.foo` (`Num`/`Float`/`Dot`/`Ident`) with concrete witness!
- **`T-TAPE-EQUIV` (differential property test against `hadal-grammar-oracle`):** feeds random valid inputs through `hadal-grammar-oracle` to produce self-contained binary Derivation Tapes, runs `compiled.evalTape(entry, tape, tapeMap)`, and asserts bit-for-bit deep equality with `compiled.parse(entry, bytes)` across precedence DAGs, left/right recursion, `notFollowedBy`, and `Calc`-style ASTs!
- **`T-JSON-BYPASS` & `T-HADAL`:** tests `json.*` normal byte parsing (`parse`), `%json` Lark emission, `toCustomTool`, `toJsonSchemaFormat`, Tier 0A `decodeConstrainedText`, Tier 0B `decodeJsonTrusted` (and verifies `status: "incomplete"` is NEVER cast!), Tier 0C `decodeFromTape` (including cryptographic `sha256` mismatch rejection & ambiguity fallback), and Tier 1 `decodeTrusted`.

---

## 16. Decision log

| #   | Decision                                                                                                                                                                                                                                                                                                            | Rejected alternatives and why                                                                                                                                                                                                                                                                                   |
| --- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| D1  | Three-tier engine: Tier 1 LL(1)/Pratt + Zippy, Tier 2 Batch Arena GLL (`FIRST`-dispatched), Tier 3 Persistent Streaming GLL                                                                                                                                                                                         | **Single unoptimized GLL for everything**: pays 10×–30× overhead on deterministic LL(1)/Pratt grammars (JSON, Calc) and allocates HeapNumbers/`Map`/`Set` per token in batch mode. **Pure LL(1)/LR(1)**: rejects general CFGs, indirect left recursion, and exact `expected()` on ambiguous grammars.           |
| D2  | Symbolic Boolean derivative `ExprStore` (`&`, `~` over UTF-8 `ByteSet`) + minterm DFA + Hopcroft + `repsFree` fast path                                                                                                                                                                                             | **Thompson NFA only (v1.0)**: cannot support `&`/`~` token patterns, cannot cleanly run `toLark()` priority-overlap / gluing / rollback emptiness proofs, and allocates Reps `failed` Sets even on acyclic DFAs.                                                                                                |
| D3  | Bitset `PrecState` supporting partial-order Precedence DAGs, asymmetric corners, indexed `forbid`, and operator cliques                                                                                                                                                                                             | **Numeric total order only (v1.0)**: cannot express incomparable operators (`&` vs `==`), dangling-else, asymmetric ternary, or indirect-recursion cliques.                                                                                                                                                     |
| D4  | Compile-time finite-state `notFollowedBy` (`(forbidFirst, endForbid)` pure-CFG splitting)                                                                                                                                                                                                                           | **Runtime deferred completions**: complicates `step.ts`, Leo, and `expected()`, and cannot serialize to `hadal` Lark. Pure-CFG splitting has zero runtime GLL changes, preserves G6, and serializes 100% faithfully to Lark.                                                                                    |
| D5  | 3-valued `Nullability` phantom index (`"nonempty" \| "nullable" \| Nullability`) on `Parser`                                                                                                                                                                                                                        | **2-valued `boolean` requiring `true` in `many`**: rejects recursive `many(g.ref("x"))`! **Full type-level global fixpoint**: hits TS recursion limits (`TS2589`). Kleene 3-valued logic catches `many(opt(x))` at `tsc` time in $O(1)$ depth while deferring recursive `ref` cleanly to `compile()`.           |
| D6  | Two-phase `LeoPacked` evaluation + local spine-trie reconstruction + canonical alt sorting                                                                                                                                                                                                                          | **v1.0 inside-out Leo + flat spine alignment**: violated G8 on ambiguous chains (Bugs 1–3).                                                                                                                                                                                                                     |
| D7  | Cycle-safe iterative reverse-propagation from exit nodes in `expected()`                                                                                                                                                                                                                                            | **v1.0 upward walk over `startPos === j`**: infinite-looped on left-recursive GSS cycles (Bug 4).                                                                                                                                                                                                               |
| D8  | Bucketed A\* + CPCT+ (`(2,2,3,0)` costs, `avoidInsert`, `Shift`, `recognize`-mode forward ranking, `maxRepairSteps`) + zero-search exact EOF completion                                                                                                                                                             | **v1.0 `beamWidth = 16` sorted `Insert < Replace < Delete`**: dropped all `Replace`/`Delete` edits when ≥ 16 tokens were expected (Bug 5) and failed on > 3 unclosed delimiters at EOF. **Wall-clock timeout**: violates G7 determinism.                                                                        |
| D9  | Certified `toLark()` with exact precedence/follow expansion, compact inline EBNF (`*`/`+`), normalized `CharClass` regex emission, and 3-theorem lexical equivalence (`& ~(...)` + universal-separator `WS+` + rollback check)                                                                                      | **Dumping raw `RuleIR` & raw JS `RegExp.source`**: blows `hadal`'s 1,000-rule limit, triggers $O(n)$ Earley rows (no Leo in `hadal`), hits `hadal`'s `\D`/`\W`/`\s`/`\0`/`\p{}`/`UnicodeCase` divergences, and silently desyncs on keyword/gluing/precedence mismatches.                                        |
| D10 | Honest 4-tier `hadal` extraction (Tier 0A zero-parse `ConstrainedText`, Tier 0B zero-GLL `JSON.parse` via `json.*`, Tier 0C zero-parse `hadal` Derivation Tape `evalTape`, Tier 1 ~10 µs zero-SPPF `decodeTrusted` for hosted OpenAI) + `hadal` C++26 co-design (Leo, rollback, Unicode 17.0 parity, post-EOS tape) | **Unchecked `raw as AST` cast**: impossible in JS for non-JSON ASTs and unsound on `status: "incomplete"` truncation. **Treating `hadal` as frozen**: leaves `RollbackHazard`, non-Leo Earley blowups, multi-KB `\p{...}` expansions, and forces client-side re-parsing even though `hadal` already ran Earley! |
| D11 | Schrödinger `overlap: true` tokens on global maximal-munch DFA                                                                                                                                                                                                                                                      | **Full scannerless GLL**: loses token-level `expected()` and hurts speed. **Requiring manual lexer modes for contextual keywords**: unnecessary boilerplate when equal-length bitset acceptance solves `async`/`type`/`from`/`match` in $O(1)$.                                                                 |
| D12 | Opt-in Lossless Red-Green CST (`parseCst`) + `TokenSpec.trivia` capture over existing SPPF                                                                                                                                                                                                                          | **Always building CSTs / attaching trivia to `Parser<T>`**: complicates AST combinators and taxes callers who only want typed ASTs.                                                                                                                                                                             |
| D13 | Branded `certifyDeterministic()` returning `DeterministicCompiled` (erasing `Ambiguous`)                                                                                                                                                                                                                            | **Runtime-only ambiguity**: forces every JSON/Calc caller to handle an unreachable `Ambiguous` branch.                                                                                                                                                                                                          |
| D14 | Hybrid AmbiDexter + SinBAD opt-in ambiguity checker (`analyze({ checkAmbiguity: true })`)                                                                                                                                                                                                                           | **Running exhaustive ambiguity search inside `compile()`**: too slow for startup; opt-in with deterministic step budget gives zero-false-positive witnesses in CI/tooling.                                                                                                                                      |
| D15 | Preserved from v1.0: UTF-8 `Uint8Array` only, zero `eval`/codegen, casts quarantined to `erased.ts`, `Token.origin`, operation-count complexity gates, `TokenLog` omitted in `recognize`, zero runtime dependencies                                                                                                 | Same rationale as v1.0 D6–D16; Engine stays in TypeScript so persistent states share JS GC while batch mode uses zero-GC `Int32Array` arenas.                                                                                                                                                                   |

---

## 17. v2.1 Roadmap and out of scope for v2.0

The following extensions are explicitly designed to layer cleanly onto v2.0's architecture without breaking public APIs, and are deferred from v2.0 to keep scope tight:

- **Full suffix incremental reparsing (Green SPPF subtree skipping) & Fill-in-the-Middle right quotients:** v2.0 ships $O(\Delta)$ `relex()`, sparse persistent prefix checkpoints (`IncrementalSession`), and position-independent `GreenNode.byteWidth`; v2.1 adds relative-width SPPF subtree caching (exploiting CFG zero-lookahead independence on isolated subtrees) and reversed-IR right quotients (Melcer et al. 2024).
- **Lexer modes & frontier-driven MGLL byte-lockstep** (Scott, Johnstone & Walsh TOPLAS 2023): for template literals `${...}`, nested comments, heredocs, and `/regex/` vs `/` without manual pre-lexing.
- **Bounded-domain DDGLL layout sensitivity (`offside`, `align`, `indent`, `ignoreLayout`):** Adams (POPL 2013), Afroozeh & Izmaylova (Onward! 2015), SDF3 (SLE 2018) via an optional `layoutCol` GSS parameter (default `-1` → zero overhead when unused).
- **Stratified general CFG Boolean/conjunctive combinators (`and(a, b)`, `not(b)`):** Okhotin (2004/2013); deferred because CFG intersection emptiness is undecidable (relaxing G6). Regular `&`/`~` IS already in v2.0 (`rx.and`, `rx.not`, `rx.exclude`).
- **`typecomb/codec` tuple-free bidirectional pretty-printer:** CPS/record codecs (Boespflug & Spiwack 2025; Xie, Schrijvers & Hu POPL 2025) leveraging v2.0's `ZipLex` token-gluing DFA checks for provably round-trip-safe printing!
- **Optional `typecomb/effect` adapter**, line/column helper tables, compiled table serialization to disk, WASM lexer kernel, and Unicode full case folding / `v`-mode set operations.

---

## 18. Glossary and research bibliography

### Glossary

- **Branch / Slot / Descriptor:** One alternative of a rule; `(branch, dot)`; `(slot, left forest, GSS node)`.
- **GSS / SPPF:** Graph-Structured Stack; binarized Shared Packed Parse Forest (inline first alternative in v2.0; `Int32Array` SoA arenas in Tier 2 batch mode).
- **Leo chain:** Compressed deterministic sequence of right-final completions carrying $O(1)$ `minSuffixCost`.
- **Operator clique:** One or more mutually recursive rules sharing a partial-order precedence DAG and corner bounds.
- **Universal separator:** A skip token $S$ that never glues with either side of any gluing token pair $(A, B)$, guaranteeing $L_{\text{hadal}} \subseteq L_{\text{typecomb}}$ when inserted mandatorily (`WS+`).
- **Schrödinger token:** A maximal-munch token carrying multiple equal-length parse kinds (`overlap: true`) disambiguated by the parser frontier.
- **Green / Red CST:** Position-independent immutable syntax tree (`GreenNode`) paired with an ephemeral offset-and-parent facade (`CstNode`).

### Research bibliography

- **Total, Typed & Staged Combinators:**
  - N. A. Danielsson (ICFP 2010), _Total Parser Combinators_, DOI `10.1145/1863543.1863585`.
  - N. R. Krishnaswami & J. Yallop (PLDI 2019), _A Typed, Algebraic Approach to Parsing_, DOI `10.1145/3314221.3314625`.
  - J. Willis, N. Wu & M. Pickering (ICFP 2020), _Staged Selective Parser Combinators_, DOI `10.1145/3409002`; J. Willis & N. Wu (Haskell 2021 / Scala 2022), _Design Patterns for Parser Combinators_; J. Willis (PhD 2024), _Parsley_.
  - R. Edelmann, J. Hamza & V. Kunčak (PLDI 2020), _Zippy LL(1) Parsing with Derivatives_, `arXiv:1911.12737`.
  - J. Yallop, N. Xie & N. Krishnaswami (PLDI 2023), _flap: A Deterministic Parser with Fused Lexing_, `arXiv:2304.05276`.
  - S. Schaefer, N. Varner, P. H. Azevedo de Amorim & M. S. New (PLDI 2025), _Intrinsic Verification of Parsers and Formal Grammar Theory in Dependent Lambek Calculus_, `arXiv:2504.03995`.
  - R. Xie, T. Schrijvers & Z. Hu (POPL 2025), _Biparsers: Exact Printing for Data Synchronisation_, DOI `10.1145/3704910`; M. Boespflug & A. Spiwack (OLIVIERFEST 2025), _Invertible Syntax without the Tuples_, `arXiv:2508.09856`.
- **General CFG Engines, GLL, Earley & Leo:**
  - J. M. I. M. Leo (TCS 1991), _A general context-free parsing algorithm running in linear time on every LR(k) grammar without using lookahead_.
  - E. Scott & A. Johnstone (ENTCS 2010; SCP 2013; SCP 2016 FGLL/RGLL/`testSelect`; SCP 2018 EBNF-GLL; SCP 2019 BSR; TOPLAS 2023 MGLL; SCP 2025/2026 Earley Table Traversing); A. Johnstone (SLE 2023), _A Reference GLL Implementation_.
  - A. Afroozeh & A. Izmaylova (CC 2015), _Faster, Practical GLL Parsing_ (Iguana); (Onward! 2015), _One Parser to Rule Them All_; (PEPM 2016), _Practical, General Parser Combinators_ (Meerkat).
  - J. Kegler (2019/2023), _Marpa_ (`arXiv:1910.08129`) & _Handling Nullable Symbols in Earley's Parsing Algorithm_ (`arXiv:2303.04093`).
  - H. Vo, D. Liyanage, H. J. Kang, S. Rubin & R. Gopinath (2026), _An Empirical Comparison of General Context-Free Parsers_, `arXiv:2606.08465`.
- **Symbolic Boolean Derivatives & Lexing:**
  - T. Reps (TOPLAS 1998), _Maximal-Munch Tokenization in Linear Time_.
  - J. Aycock & R. N. Horspool (SPE 2001), _Schrödinger's Token_.
  - S. Owens, J. Reppy & A. Turon (JFP 2009), _Regular-Expression Derivatives Re-Examined_.
  - C. Stanford, M. Veanes & N. Bjørner (PLDI 2021), _Symbolic Boolean Derivatives for Efficiently Solving Extended Regular Expression Constraints_; D. Moseley et al. (PLDI 2023); I. Varatalu, M. Veanes & J. Ernits (POPL 2025), _RE#_.
  - S. Chassot & V. Kunčak (CAV 2026), _ZipLex: Formally Verified Linear-Time Invertible Lexing_, `arXiv:2510.18479`.
- **Disambiguation, Precedence & Ambiguity Analysis:**
  - N. A. Danielsson & U. Norell (IFL 2008/2011), _Parsing Mixfix Operators_ (partial-order precedence DAGs).
  - A. Afroozeh, M. van den Brand, A. Johnstone, E. Scott & J. Vinju (SLE 2013), _Safe Specification of Operator Precedence Rules_; A. Afroozeh & A. Izmaylova (PEPM 2016), _Operator Precedence for Data-Dependent Grammars_.
  - L. E. de Souza Amorim & E. Visser (SEFM 2020), _Multi-purpose Syntax Definition with SDF3_.
  - M. Barash & A. Okhotin (LATA 2012 / I&C 2014), _Grammars with Two-Sided Contexts_; A. Okhotin (CSR 2013), _Conjunctive and Boolean Grammars_.
  - H. J. S. Basten (SCAM 2010 / PhD 2011), _AmbiDexter_; N. Vasudevan & L. Tratt (SLE 2013), _Detecting Ambiguity in Programming Language Grammars_ (SinBAD).
- **Error Recovery, Diagnostics & Incremental Parsing:**
  - D. E. Knuth (IPL 1977), _A Generalization of Dijkstra's Algorithm_; I.-S. Kim & K. Yi (Acta Inf. 2010), _LR Error Repair Using the A\* Algorithm_.
  - L. Diekmann & L. Tratt (ECOOP 2020), _Don't Panic! Better, Fewer, Syntax Errors for LR Parsers_ (CPCT+), `arXiv:1804.07133`.
  - S. Medeiros & F. Mascarenhas (SCP 2020 / `arXiv:2507.03629`), _Automatic Syntax Error Reporting and Recovery_.
  - T. A. Wagner & S. L. Graham (TOPLAS 1998), _Efficient and Flexible Incremental Parsing_; D. Melcer et al. (2024), _Left and Right Quotienting for FIM_, `arXiv:2402.17988`.
- **Grammar-Constrained Decoding (GCD) & Lark:**
  - M. Moskal et al. (Microsoft, 2024–2026), `llguidance` (`derivre`, `toktrie`).
  - L. Beurer-Kellner, M. Fischer & M. Vechev (ICML 2024), _DOMINO_, `arXiv:2403.06988`; S. Ugare et al. (TMLR 2025), _SynCode_, `arXiv:2403.01632`.
  - K. Park, J. Wang, T. Berg-Kirkpatrick, N. Polikarpova & L. D'Antoni (NeurIPS 2024), _Grammar-Aligned Decoding (ASAp)_, `arXiv:2405.21047`; K. Park, T. Zhou & L. D'Antoni (ICML 2025), _GreatGramma_, `arXiv:2502.05111`.
  - Z. R. Tam et al. (EMNLP 2024), _Let Me Speak Freely?_, `arXiv:2408.02442`; D. Banerjee et al. (ICML 2025), _CRANE_, `arXiv:2502.09061`.
  - Y. Dong et al. (MLSys 2025), _XGrammar_, `arXiv:2411.15100`; L. Li et al. (Jan 2026), _XGrammar-2_, `arXiv:2601.04426`.
  - N. Mündler et al. (PLDI 2025), _Type-Constrained Code Generation with LMs_, `arXiv:2504.09246`; S. Nagy et al. (POPL 2026), _ChopChop_, `arXiv:2509.00360`.
  - R. Bhat, S. Dandu, K. Park & L. D'Antoni (Nov 2026 / CPP 2027), _Machine-Checked Grammar-Constrained Decoding_, `arXiv:2611.38514`.
