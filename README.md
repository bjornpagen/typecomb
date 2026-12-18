# typecomb

**Bilingual (first-class Idris 2 + ultra-lean TypeScript 7) total, multi-tier parser-combinator compiler — one formally verified `%default total` Idris 2 core compiling to native ARM64/x86-64 via `idris-llvm`, upstream stock Idris 2 (`0.8.0`), and a zero-import freestanding Wasm64+SIMD128 `idris2ts` kernel for Node 26 / browsers.**

- **0BSD licensed.** Zero runtime dependencies. Zero `eval` / `new Function`.
- **One verified core, two native worlds:**
  - **Idris 2 (`idris/typecomb.ipkg`):** 23 `base`-only modules (`--total -Werror`), compiling cleanly on **both upstream stock Idris 2 and `idris-llvm`**, with **zero** `unsafePerformIO`, `believe_me`, `assert_total`, `assert_smaller`, or `partial`.
  - **TypeScript 7 (`src/`):** A ~4.3k-LOC thin typed DSL & `idris2ts` Wasm64 host (`src/wasm/Kernel.idr.wasm`, 0 Wasm imports, SHA-256 `IDRC` contract verified) plus a unified flat V8 `HDT1` tape evaluator — **zero duplicated lexer, compiler, parser, or Lark code in TypeScript**.
- **Beats hand-written native Idris 2 parsers by 2.3×–3.5×:** `Typecomb.Compile.Bake` AOT-stages declarative grammars into unboxed, zero-allocation (`alloc_cell = 0`, `apply_clos = 0`, `idris_rt_big_ = 0`) direct-style Idris 2 with inline 8-byte SWAR lexing.
- **Certified OpenAI & Hadal Lark emission:** Supports exactly `"openai-lark"` (OpenAI Responses API `syntax: "lark"`) and `"hadal-lark"` (self-contained 48-byte-header `"HDT1"` binary derivation tapes, zero custom HTTP headers).

---

## Architecture

```
                ┌────────────────────────────────────────────────────┐
                │   Single Verified Idris 2 Core (idris/src/)        │
                │   23 modules • depends = base • --total -Werror    │
                │                                                    │
                │  Core.Syn / DetSyn    Lex.Rx / Dfa / Scan (SWAR)   │
                │  Core.Prec (DAG)      Compile.Ir/Optimize/Split    │
                │  Compile.Analyze      Compile.Bake (AOT Stager)    │
                │  Engine.Det / Gll / Sppf                           │
                │  Lark.Emit (SHA-256)  Hadal.Tape (HDT1 48B)        │
                └──────────────┬─────────────────────┬───────────────┘
                               │                     │
             ┌─────────────────▼───────┐   ┌─────────▼─────────────────────┐
             │  Native Idris 2 / LLVM  │   │  Freestanding Wasm64+SIMD128  │
             │  • Upstream Idris 2     │   │  idris/wasm/.../Kernel.idr    │
             │  • idris-llvm native    │   │  → src/wasm/Kernel.idr.wasm   │
             │  • AOT Compile.Bake     │   │  (0 imports, IDRC v1 SHA-256) │
             └─────────────────────────┘   └─────────┬─────────────────────┘
                                                     │ TGS1 in / HDT1 out
                                           ┌─────────▼─────────────────────┐
                                           │  Thin TypeScript 7 Shell      │
                                           │  • Typed DSL (3-val null)     │
                                           │  • TGS1 wire encoder          │
                                           │  • Unified V8 evalTape (HDT1) │
                                           │  • typecomb/hadal client      │
                                           └───────────────────────────────┘
```

### Core Innovations

1. **Algebraic Total Core (`Core.Syn`, `Core.DetSyn`, `Core.Prec`):**
   - Synthesizes Danielsson (_Total Parser Combinators_, ICFP 2010), Krishnaswami & Yallop (PLDI 2019), `flap` (PLDI 2023), and Willis/Wu/Pickering (_Staged Selective Parser Combinators_, ICFP 2020).
   - Static 3-valued nullability lattice catches `many(opt(x))` / `opt(opt(x))` at compile time (`DetSyn` in Idris 2; phantom `Nullability` types in TypeScript); global null-cycles and unproductive rules fail closed via Tarjan SCC.
   - `Core.Prec` enforces acyclic partial-order precedence DAGs (`AcyclicDag` private-constructor witness), `asymmetric` bounds, `incomparable: reject | ambiguous`, indexed `forbid` tags, and compile-time `notFollowedBy` state splitting.
2. **Boolean-Derivative DFA & 8-Byte SWAR Scanner (`Lex.Rx`, `Lex.Dfa`, `Lex.Scan`):**
   - Compiles UTF-8 regexes + Boolean algebra (`rx.and`, `rx.not`, `rx.exclude`) via Owens–Reppy–Turon derivatives and Hopcroft minimization into flat byte tables with SWAR self-loop detection (`SwarSpace`, `SwarRange`, `SwarRangeExcept`, `SwarIdent`, `SwarBitSet`) and 64-bit `ConstLiteral` matching.
   - Pull-lexing (`scanNextToken`), flat SoA `TokenTape` batch lexing (**177.9 MB/s** native ARM64), multi-mode stateful lexing, and lazy Reps (1998) linear-time fallback.
3. **AOT Unboxed Code Generator (`Compile.Bake`):**
   - **Mode A (`ModeStaticTables`):** Pure `.rodata` `case` lookup tables (0 `AllocCaf`, Wasm64 `--library` safe) + native `Buffer` materializer.
   - **Mode B (`ModeTier0AFused`, `flap` mode):** Pull-lexed direct-style LL(1) + Pratt + tail-recursive `FoldMany` with inline 8-byte SWAR loops, 0/1-space fast path, and unboxed void/accumulator states (`ActionRecognize`, `ActionHdt1`, `ActionCustom`).
   - **Mode C (`ModeTier0BTape`, layout-language mode):** Direct first-order parser over flat SoA `TokenTape` with unboxed `indentCol : Int` register for indentation-sensitive layout blocks (designed to replace the Idris 2 compiler's own parser).
4. **Bit-Exact Multi-Tier Runtime (`Engine.Det`, `Engine.Gll`, `Engine.Sppf`):**
   - Deterministic flat-`Buffer` bytecode LL(1)+Pratt VM (`Tier0A_Fused` / `Tier0B_Direct`), dense-arena `FIRST`-guarded GLL+Leo (`Tier1_Gll`), and persistent streaming `ParseState` — verified to emit **byte-for-byte identical `"HDT1"` tapes**.
5. **Certified Lark Emission & Zero-Parse `"HDT1"` (`Lark.Emit`, `Hadal.Tape`, `typecomb/hadal`):**
   - Two dialects only: `"openai-lark"` and `"hadal-lark"`. Pure FIPS 180-4 SHA-256 grammar digest, 3-theorem lexical equivalence certification (`& ~(...)` priority subtraction, DFA token-gluing detection, rollback-hazard checking), and explicit-brace `{ ; }` layout projection.
   - Four extraction tiers in `typecomb/hadal`: **Tier 0A** (`decodeConstrainedText`), **Tier 0B** (`decodeJsonTrusted` native V8 `JSON.parse`), **Tier 0C** (`decodeFromTape` zero-parse `"HDT1"` binary tape), and **Tier 1** (`decodeTrusted`).

---

## Benchmarks

### Native ARM64 (`idris-llvm`, Apple Silicon) — 200,000-Line JSON + Expr Workload (10.07 MB)

Head-to-head on the exact `idris-llvm` `bench/json-lines` 200k-line corpus (`json 100000 size 781578 sum 43502537 | expr 87500 sum 5806921847 | error 12500`):

| Implementation                                   |         Median |           Best |       Throughput | vs `json-hand` | vs `json-linear` | Guarantees                                                 |
| ------------------------------------------------ | -------------: | -------------: | ---------------: | -------------: | ---------------: | ---------------------------------------------------------- |
| **Clang 24 `-O3` C** (hand-written)              |     `36.16 ms` |     `35.39 ms` |     `284.6 MB/s` |        `4.86×` |         `32.35×` | Manual C                                                   |
| **Typecomb AOT Baked (`ActionRecognize`)**       | **`50.23 ms`** | **`49.65 ms`** | **`202.9 MB/s`** |    **`3.50×`** |     **`23.29×`** | `%default total`, `alloc_cell=0`, `apply_clos=0`           |
| **Typecomb AOT Baked (`JsonBench`, full tally)** | **`77.28 ms`** | **`76.00 ms`** | **`132.5 MB/s`** |    **`2.27×`** |     **`15.14×`** | `%default total`, `--total -Werror`, zero-leak `--checked` |
| `idris-llvm` `json-hand` (hand-written)          |    `175.65 ms` |    `166.69 ms` |      `60.4 MB/s` |        `1.00×` |          `6.66×` | `%default partial`                                         |
| `idris-llvm` `json-linear` (combinators)         |  `1,169.68 ms` |  `1,157.01 ms` |       `8.7 MB/s` |        `0.15×` |          `1.00×` | Linear combinators                                         |

### TypeScript + Freestanding Wasm64 Kernel (`pnpm bench`, Node 26, Apple Silicon)

| Workload                                                                         |        Throughput |        Mean |
| -------------------------------------------------------------------------------- | ----------------: | ----------: |
| **Tier 0B:** `decodeJsonTrusted` (`json.*` native V8 bypass)                     | **381,825 ops/s** | `0.0026 ms` |
| **Tier 0C:** Zero-parse `"HDT1"` V8 `evalTape` (JSON ~1 KB)                      |   **8,749 ops/s** |  `0.133 ms` |
| **End-to-end:** TS → `Kernel.idr.wasm` Precedence Expr (`Tier0B_Direct`)         |  **13,353 ops/s** |  `0.075 ms` |
| **End-to-end:** TS → `Kernel.idr.wasm` `lexCompiled` (JSON ~1 KB)                |   **2,521 ops/s** |  `0.397 ms` |
| **End-to-end:** TS → `Kernel.idr.wasm` `parseCompiled + evalEvents` (JSON ~1 KB) |   **1,612 ops/s** |  `0.620 ms` |

---

## Quick Start (TypeScript 7 / Node 26)

```ts
import { alt, branches, compile, grammar, prec, sepBy, seq, tokens } from "typecomb"
import { decodeFromTape, toCustomTool } from "typecomb/hadal"

const T = tokens({
	Num: { pattern: /[0-9]+/u, display: "number" },
	Ident: { pattern: /[a-z]+/u, display: "identifier" },
	Plus: /\+/u,
	Minus: /-/u,
	Star: /\*/u,
	LParen: /\(/u,
	RParen: /\)/u,
	Comma: /,/u,
	Space: { pattern: /[ \t\r\n]+/u, skip: true }
})

type Ex =
	| { readonly tag: "num"; readonly value: number }
	| { readonly tag: "bin"; readonly op: string; readonly l: Ex; readonly r: Ex }
	| { readonly tag: "call"; readonly f: string; readonly args: readonly Ex[] }

const Calc = compile(
	grammar(T).define<{ expr: Ex; args: readonly Ex[] }>((g) => ({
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
			seq(g.tok("Ident"), g.tok("LParen"), g.ref("args"), g.tok("RParen")).map(
				([f, , args]): Ex => ({ tag: "call", f: f.text, args })
			),
			seq(g.tok("LParen"), g.ref("expr"), g.tok("RParen")).map(([, e]) => e),
			g.tok("Num").map((t): Ex => ({ tag: "num", value: Number(t.text) }))
		),
		args: sepBy(g.ref("expr"), g.tok("Comma"))
	})),
	"expr"
)

// 1. Parse locally through verified Idris 2 Wasm64 kernel -> HDT1 -> V8 evalTape:
const res = Calc.parse(new TextEncoder().encode("1 + 2 * 3 + f(4, 5)"))

// 2. Emit certified hadal-lark grammar + zero-parse HDT1 extraction:
const lark = Calc.toLark({ dialect: "hadal-lark" })
if (lark._tag === "Ok") {
	const tool = toCustomTool("calc", "Emit an arithmetic expression", lark.artifact)
	// Send `tool` (`syntax: "hadal-lark"`, zero custom HTTP headers) to hadal POST /v1/responses, then:
	// const decoded = decodeFromTape(Calc, lark.artifact, "calc", response)
}
```

### Zero-Parse JSON Schema Bypass (`json.*` + `typecomb/hadal`)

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

## Quick Start (Idris 2)

`idris/typecomb.ipkg` depends **only on `base`** and builds cleanly under `--total -Werror` on both upstream Idris 2 (`0.8.0`) and `idris-llvm`:

```bash
# Upstream stock Idris 2 (--total -Werror, all 23 modules)
(cd idris && idris2 --build typecomb.ipkg)

# Full dual-Idris + freestanding Wasm64 + native tests + AOT JsonBench pipeline (requires idris-llvm)
./scripts/build-idris.sh all        # or: upstream | pkg | wasm | test | bench
```

See [idris/examples/BakeJsonBench.idr](./idris/examples/BakeJsonBench.idr) and [idris/examples/JsonBench.idr](./idris/examples/JsonBench.idr) for a complete AOT-baked native parser example, and [idris/test/HadalParity.idr](./idris/test/HadalParity.idr) for multi-engine (`Det` == `GllBatch` == `GllStream`) `"HDT1"` + certified Lark usage.

---

## Development

Requires **Node >= 26** and **pnpm 12+** (plus **Idris 2 0.8.0** / **`idris-llvm`** to rebuild `src/wasm/Kernel.idr.wasm` or run native Idris benchmarks).

```bash
pnpm install
pnpm check                 # tsc --noEmit + oxlint + oxfmt --check + vitest run
pnpm build                 # emit dist/ ESM + .d.ts + dist/wasm/Kernel.idr.wasm
pnpm bench                 # run Vitest Wasm64 + HDT1 benchmark suite
./scripts/build-idris.sh all
```
