# typecomb

**Total, multi-tier typed parser combinators over a general context-free parsing engine for Node 26 / TypeScript 7 — with symbolic Boolean derivative lexing, A\*+CPCT+ recovery, lossless Red-Green CSTs, and certified OpenAI-compatible Lark serialization for [`hadal`](../hadal) and OpenAI Responses API grammar-constrained decoding.**

- **Zero runtime dependencies.** Zero `eval` / `new Function` / runtime codegen.
- **0BSD licensed.**
- **UTF-8 bytes (`Uint8Array`) everywhere** — zero UTF-16 in the core; `Token.text` decodes lazily on demand.
- **Every non-cyclic CFG** (direct & indirect left recursion, right recursion, ambiguity, partial-order precedence DAGs, indexed exclusions, `notFollowedBy`).

---

## Highlights

1. **Total Combinators (3-Valued Kleene `Nullability` Lattice):** Inspired by Danielsson (_Total Parser Combinators_, ICFP 2010) and Krishnaswami & Yallop (PLDI 2019), `Parser<T, Nullability>` catches `many(opt(x))`, `many(succeed(v))`, `opt(opt(x))`, and `sepBy(opt(x), opt(y))` at **`tsc` compile time**, while keeping recursive `g.ref()` ergonomic and validating global cycles via Tarjan SCC in `compile()`.
2. **Symbolic Boolean Derivative Byte Lexer:** Compiles JS `u`/`s`-mode regexes, Unicode 17.0 `\p{...}` properties, and `rx.and` / `rx.not` / `rx.exclude` directly to a minimized UTF-8 byte DFA (`Uint16Array` tables), with a zero-allocation `repsFree` fast path, Reps (1998) $O(L)$ linear fallback, Schrödinger `overlap: true` contextual keywords, Roslyn/Swift trivia, and $O(\Delta)$ incremental `relex()`.
3. **Generalized Disambiguation at $O(1)$ Runtime Cost:** Supports numeric precedence, **partial-order Precedence DAGs** (`incomparable: "reject" | "ambiguous"`), asymmetric corner bounds (`prec.asymmetric`), operator cliques, indexed `forbid` exclusions, and compile-time pure-CFG `g.notFollowedBy()` specialization (solving shallow & deep dangling-else while keeping `expected()` exact and Lark output 100% faithful).
4. **Three-Tier Parsing Engine (Bit-for-Bit Equivalent):**
   - **Tier 1 (`LL1_CLEAN` / `PRATT_CLEAN`):** Zero-GSS, zero-SPPF iterative `Int32Array` stack machine in batch mode + persistent **Zippy LL(1)** zipper in streaming mode. `certifyDeterministic()` returns a branded `DeterministicCompiled` erasing `Ambiguous` from the return type.
   - **Tier 2 (Batch `FIRST`-Dispatched Arena GLL):** Lookahead-filtered GLL + Leo over flat `Int32Array` SoA arenas, generation-stamped scratchpads, zero-`HeapNumber` Smi `Int3Set` dedup, and inline-first-alt SPPF.
   - **Tier 3 (Persistent Lockstep Streaming GLL):** Immutable `ParseState` values (`s.feed(a)` and `s.feed(b)` share structure without copying), cycle-safe reverse-propagated `expected()`, enclosing `ErrorContext[]`, bug-free two-phase Leo unfolding + spine-trie reconstruction, and opt-in **Lossless Red-Green CSTs** (`parseCst` / `parseRecoveringCst`, guaranteed `cst.toBytes() === input` byte-for-byte).
5. **A\* + CPCT+ Error Recovery:** Compile-time Knuth shortest-derivation tables power **zero-search exact EOF completion** (closing 50+ unclosed delimiters in $O(k)$) and bucketed A\* + CPCT+ forward-ranking recovery (`(Insert=2, Delete=2, Replace=3, Shift=0)`, `avoidInsert`, `FOLLOW`/bracket sync fallback).
6. **Certified OpenAI-Upstream Lark Serializer & 4-Tier `typecomb/hadal` Extraction:**
   - `compiled.toLark(entry)` supports two explicit dialects — `"openai-lark"` (100% OpenAI-upstream `/v1/responses` `syntax: "lark"`, plain UTF-8 text) and `"hadal-lark"` (`syntax: "hadal-lark"`, self-contained binary `"HDT1"` format with zero custom HTTP headers) — emitting identical portable Lark grammar syntax with exact precedence/`notFollowedBy` expansion, normalized `CharClass` regex emission, and **3-theorem static lexical equivalence certification** (`& ~(...)` priority subtraction, DFA token-gluing detection + automatic universal-separator `WS+`, and rollback-hazard checking).
   - `typecomb/hadal` provides four sound constrained-decoding extraction tiers:
     - **Tier 0A (`decodeConstrainedText`):** $O(1)$ zero-parse branded `ConstrainedText` (for `"openai-lark"`).
     - **Tier 0B (`decodeJsonTrusted`):** Zero-GLL, zero-lexer native V8 `JSON.parse` bypass via `json.*` schemas.
     - **Tier 0C (`decodeFromTape` / `compiled.evalTape`):** Zero client lexing & zero client parsing for **arbitrary custom ASTs** via `"hadal-lark"`'s self-contained binary `"HDT1"` tape directly in `custom_tool_call.input` (48-byte header + events + embedded UTF-8 source bytes; zero custom HTTP headers).
     - **Tier 1 (`decodeTrusted`):** Certified zero-SPPF ~10–50 µs fast-path decoder for hosted OpenAI `"openai-lark"` responses.

---

## Quick Start

```ts
import { alt, branches, compile, grammar, prec, sepBy, seq, tokens } from "typecomb"
import { decodeFromTape, toCustomTool } from "typecomb/hadal"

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
	Space: { pattern: /\s+/u, skip: true }
})

type Ex =
	| { readonly tag: "num"; readonly value: number }
	| { readonly tag: "bin"; readonly op: string; readonly l: Ex; readonly r: Ex }
	| { readonly tag: "neg"; readonly e: Ex }
	| { readonly tag: "fact"; readonly e: Ex }
	| { readonly tag: "call"; readonly f: string; readonly args: readonly Ex[] }

const Calc = compile(
	grammar(T).define<{ expr: Ex; args: readonly Ex[] }>(
		(g) => ({
			expr: branches(
				prec.left(
					1,
					seq(g.ref("expr"), alt(g.tok("Plus"), g.tok("Minus")), g.ref("expr")).map(
						([l, op, r]): Ex => ({ tag: "bin", op: op.text, l, r })
					)
				),
				prec.left(
					2,
					seq(g.ref("expr"), g.tok("Star"), g.ref("expr")).map(
						([l, , r]): Ex => ({ tag: "bin", op: "*", l, r })
					)
				),
				prec.right(3, seq(g.tok("Minus"), g.ref("expr")).map(([, e]): Ex => ({ tag: "neg", e }))),
				prec.right(
					4,
					seq(g.ref("expr"), g.tok("Caret"), g.ref("expr")).map(
						([l, , r]): Ex => ({ tag: "bin", op: "^", l, r })
					)
				),
				prec.left(5, seq(g.ref("expr"), g.tok("Bang")).map(([e]): Ex => ({ tag: "fact", e }))),
				seq(g.tok("Ident"), g.tok("LParen"), g.ref("args"), g.tok("RParen")).map(
					([f, , args]): Ex => ({ tag: "call", f: f.text, args })
				),
				seq(g.tok("LParen"), g.ref("expr"), g.tok("RParen")).map(([, e]) => e),
				g.tok("Num").map((t): Ex => ({ tag: "num", value: Number(t.text) }))
			),
			args: sepBy(g.ref("expr"), g.tok("Comma"))
		}),
		{ labels: { expr: "expression" } }
	)
)

// 1. Certified deterministic Tier-1 PRATT_CLEAN parse (no Ambiguous case in the return union):
const DetCalc = Calc.certifyDeterministic("expr")!
const res = DetCalc.parse(new TextEncoder().encode("-2^2 + f(1, 2)!"))

// 2. Certified hadal-lark grammar + zero-parse binary HDT1 Derivation Tape extraction:
const lark = Calc.toLark("expr", { dialect: "hadal-lark" })
if (lark._tag === "Ok") {
	const tool = toCustomTool("calc", "Emit an arithmetic expression", lark.artifact)
	// Send `tool` (`syntax: "hadal-lark"`, zero custom headers) to hadal POST /v1/responses, then:
	// const decoded = decodeFromTape(Calc, lark.artifact, "calc", response)
}
```

### Zero-GLL JSON Schema Bypass (`json.*` + `typecomb/hadal`)

```ts
import { json } from "typecomb"
import { decodeJsonTrusted, toJsonSchemaFormat } from "typecomb/hadal"

const PlanSchema = json.object({
	steps: json.array(
		json.object({
			action: json.union(json.literal("search"), json.literal("edit"), json.literal("test")),
			target: json.string({ minLength: 1 })
		})
	),
	confidence: json.number({ minimum: 0, maximum: 1 })
})

const format = toJsonSchemaFormat("plan", PlanSchema)
// On completed hadal / OpenAI response: native V8 JSON.parse + verified type recovery
// const plan = decodeJsonTrusted(PlanSchema, response)
```

---

## Benchmarks (Node v26.14.0, Apple Silicon)

Measured via `pnpm bench`:

| Workload                           |                        Baseline |                                 Upgraded Tier |                             Speedup |
| ---------------------------------- | ------------------------------: | --------------------------------------------: | ----------------------------------: |
| **~300-tok Calc AST** (end-to-end) | Tier 3 Streaming GLL (`513 Hz`) |           **Tier 0C `evalTape` (`5,116 Hz`)** | **10.0×** (1.5× faster than Pratt!) |
| **~900-tok Calc AST**              | Tier 3 Streaming GLL (`153 Hz`) |         **Tier 1 `PRATT_CLEAN` (`2,943 Hz`)** |         **19.2×** (12.7× vs Tier 2) |
| **~15 KB JSON AST** (parse-only)   |  Tier 3 Streaming GLL (`88 Hz`) |           **Tier 1 `LL1_CLEAN` (`1,221 Hz`)** |          **13.8×** (4.7× vs Tier 2) |
| **~15 KB JSON** (LLM constrained)  | Tier 1 `LL1_CLEAN` (`1,221 Hz`) | **Tier 0B `decodeJsonTrusted` (`20,830 Hz`)** |          **17.1×** (237× vs Tier 3) |
| **200-op right-rec `^` chain**     |       Tier 2 Leo OFF (`104 Hz`) |                  **Tier 2 Leo ON (`863 Hz`)** |                            **8.3×** |
| **100 KB Lexing**                  |           Reps memo (`51.6 Hz`) |                **`repsFree` DFA (`80.3 Hz`)** |                           **1.56×** |
| **100 KB Local Edit Re-lex**       |        Full `lex()` (`74.6 Hz`) |        **Incremental `relex()` (`212.3 Hz`)** |                           **2.84×** |

---

## Development

Requires **Node >= 26** and **pnpm 12+**.

```bash
pnpm install
pnpm check     # tsc --noEmit + oxlint + oxfmt --check + full vitest suite (incl. live hadal oracle)
pnpm build     # emit dist/ ESM + .d.ts declarations for `typecomb` and `typecomb/hadal`
pnpm bench     # run Vitest benchmark suite
```

Full implementation specification: [SPEC.md](./SPEC.md).
