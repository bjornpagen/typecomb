# Typecomb 3

Typecomb compiles typed parser combinators for local parsing, hosted OpenAI Lark and Hadal constrained decoding. The Idris package depends on `base`. The TypeScript package runs the same compiler as a zero-import Wasm64 library, with user actions retained in the host.

## How it works

- The lexer compiler constructs a global byte DFA with declaration-order priority and longest match. The grammar compiler specializes precedence, associativity and lookahead before selecting a deterministic LL(1)/Pratt or generalized GLL engine.
- Native Idris supports batch and streaming parser states, semantic event folds and AOT generation of specialized recognizers and evaluators. In TypeScript, the host checks local post-order event spans, symbol kinds, branch arities and the root before calling semantic actions.
- The [TCB1 exporter](./idris/src/Typecomb/Compile/ByteGrammar.idr) projects the token grammar and its scanner into a context-free grammar over bytes. Hadal checks and registers this binary artifact once. Completed calls carry their original UTF-8 text. The prepared entry parses that text locally and returns typed results.
- The [Lark exporter](./idris/src/Typecomb/Lark/Emit.idr) handles the hosted text interface independently. Check its guarantees before trusting constrained text. Explicitly unsafe lexical emission disables exact certification.
- For JSON predicates such as numeric bounds, use JSON Schema output. TCB1 refuses local JSON validators, unsupported layouts, unresolved selection and overlapping tokens. Ambiguous parses return a classified result without invoking semantic actions.

## TypeScript quick start

```ts
import { alt, branches, compile, grammar, prec, sepBy, seq, tokens } from "typecomb"
import { prepareTool, registerTool, decodeCalls, decodeCallStream, toCustomTool } from "typecomb/hadal"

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

const res = Calc.parse("1 + 2 * 3 + f(4, 5)")

const prepared = prepareTool(Calc, "calc", "Emit an arithmetic expression")
const tool = await registerTool("http://127.0.0.1:8080", prepared)

// Include tool in POST /v1/responses, then decode the completed response.
// const decoded = decodeCalls(response, prepared)
// const specific = decodeCalls(response, prepared, callId)
// const streamed = await decodeCallStream(events, prepared, callId)

const hosted = Calc.toLark()
if (hosted._tag === "Ok") {
  const hostedTool = toCustomTool("calc", "Emit an expression", hosted.artifact)
}
```

Keep the prepared entry for the request lifetime. Each tool references the lowercase SHA-256 of the exact grammar bytes. On eviction or restart, explicitly register the same bytes before submitting a new request. The client never silently retries generation. A repeated tool name in the output is valid when each call has a distinct ID. For streaming responses, pass an iterable of parsed event objects to `decodeCallStream`. It checks event order, item boundaries and the final response before running the retained parser actions.

Hadal applies its own UTF-8 and conversation-framing restrictions in addition to the body grammar. See [the wire contract](./SPEC.md#12-byte-grammars-and-responses) for the byte layout, lexer product and budget rules.

### Trusted JSON Schema output (`json.*` + `typecomb/hadal`)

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
// On completed hadal / OpenAI response: explicitly trust a schema-enforcing producer
// const plan = decodeJsonTrusted(PlanSchema, response)
```

---

## Quick Start (Idris 2)

`idris/typecomb.ipkg` depends **only on `base`** and builds cleanly under `--total -Werror` on both upstream Idris 2 (`0.8.0`) and `idris-llvm`:

```bash
# Upstream stock Idris 2 (--total -Werror)
(cd idris && idris2 --build typecomb.ipkg)

# Full dual-Idris + freestanding Wasm64 + native tests + AOT JsonBench pipeline (requires idris-llvm)
./scripts/build-idris.sh all        # or: upstream | pkg | wasm | test | bench
```

See [idris/examples/BakeJsonBench.idr](./idris/examples/BakeJsonBench.idr) and [idris/examples/JsonBench.idr](./idris/examples/JsonBench.idr) for a complete AOT-baked native parser example, and [idris/test/HadalParity.idr](./idris/test/HadalParity.idr) for multi-engine (`Det` == `GllBatch` == `GllStream`) event parity, TCB1 and hosted Lark usage.

---

## Development

Requires **Node >= 26** and **pnpm 12+** (plus **Idris 2 0.8.0** / **`idris-llvm`** to rebuild `src/wasm/Kernel.idr.wasm` or run native Idris benchmarks).

```bash
pnpm install
pnpm check                 # tsc --noEmit + oxlint + oxfmt --check + vitest run
pnpm build                 # emit dist/ ESM + .d.ts + dist/wasm/Kernel.idr.wasm
pnpm bench                 # run Vitest Wasm64 benchmark suite
./scripts/build-idris.sh all
```

## Paired interoperability

Build Hadal's `engine_oracle_grammar` CMake target and point the test suite at the resulting executable. The standalone tests exercise native and Wasm export separately. A release requires both and the paired run.

```sh
HADAL_GRAMMAR_ORACLE=/absolute/path/to/engine_oracle_grammar pnpm check
```

## Migration

Version 3 replaces the private grammar dialect and remote derivation APIs. Recompile each tool, register its byte grammar and consume calls through `decodeCalls`. For streaming, pass the complete sequence of parsed SSE data events to `await decodeCallStream(events, prepared, callId)`. It checks the response ID, sequence numbers, item identities and exact input deltas against the final response before any local action runs. Existing archived binary responses require their original reader. Start a fresh session after a coordinated server upgrade. For hosted Lark use `toLark()` without a dialect parameter. For local values call `parse` on the original source.
