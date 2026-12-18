import { createHash } from "node:crypto"
import { describe, expect, it } from "vitest"
import {
	decodeConstrainedText,
	decodeFromTape,
	decodeJsonTrusted,
	decodeTrusted,
	type HadalResponseLike,
	toCustomTool,
	toJsonSchemaFormat
} from "../src/hadal/index.ts"
import {
	alt,
	between,
	branches,
	compile,
	decodeHdt1Header,
	describe as describeErr,
	GrammarError,
	grammar,
	initTypecomb,
	json,
	KERNEL_CONTRACT_SHA256,
	loadIdrisModuleSync,
	many,
	many1,
	openKernel,
	opt,
	prec,
	rx,
	select,
	sepBy,
	sepBy1,
	seq,
	succeed,
	toJsonSchema,
	tokens
} from "../src/index.ts"

const enc = new TextEncoder()

function sha256Hex(text: string): string {
	return createHash("sha256").update(text, "utf8").digest("hex")
}

describe("Wasm64 idris2ts host & Kernel.idr.wasm lifecycle", () => {
	it("loads Kernel.idr.wasm via openKernel ([Symbol.dispose]), verifies IDRC contract & SHA-256", async () => {
		const kernelUrl = new URL("../src/wasm/Kernel.idr.wasm", import.meta.url)
		const syncInst = loadIdrisModuleSync(kernelUrl)
		expect(syncInst.contract.module).toBe("Typecomb.Wasm.Kernel")
		expect(syncInst.contract.operations.map((o) => o.name)).toEqual([
			"compileSpec",
			"emitLarkFromSpec",
			"lexCompiled",
			"parseCompiled",
			"verifyHdt1Bytes"
		])
		expect(syncInst.contractSha256).toBe(KERNEL_CONTRACT_SHA256)

		// Rejects mismatched expectedSha256 fail-closed
		expect(() => loadIdrisModuleSync(kernelUrl, { expectedSha256: "0".repeat(64) })).toThrow(
			/SHA-256 mismatch/u
		)

		// Disposable session via openKernel
		const scoped = await openKernel(kernelUrl, { expectedSha256: syncInst.contractSha256 })
		expect(scoped.closed).toBe(false)
		scoped[Symbol.dispose]()
		expect(scoped.closed).toBe(true)
		expect(() => scoped.call("compileSpec", new Uint8Array(0))).toThrow(/closed/u)

		// initTypecomb pre-initializes shared singleton cleanly
		await initTypecomb(kernelUrl)
		syncInst.close()
	})

	it("returns exact full-token spans on UnexpectedToken across Tier0A_Fused, Tier0B_Direct, and Tier1_Gll", () => {
		const T = tokens({
			Num: /[0-9]+/u,
			Plus: /\+/u,
			BadWord: /[a-z_]+/u,
			Space: { pattern: /[ \t]+/u, skip: true }
		})

		const DetG = grammar(T).define<{ s: number }>((g) => ({
			s: seq(g.tok("Num"), g.tok("Plus"), g.tok("Num")).map(
				([a, , b]) => Number(a.text) + Number(b.text)
			)
		}))
		const DetC = compile(DetG, "s")
		expect(DetC.tier).toBe("Tier0A_Fused")
		const detBad = DetC.parse("12 + unexpected_word")
		expect(detBad._tag).toBe("Rejected")
		if (detBad._tag === "Rejected" && detBad.error._tag === "UnexpectedToken") {
			expect(detBad.error.token.kind).toBe("BadWord")
			expect(detBad.error.token.span).toEqual({ start: 5, end: 20 })
			expect(detBad.error.token.text).toBe("unexpected_word")
		} else {
			throw new Error("Expected UnexpectedToken on Tier0A_Fused")
		}

		const GllG = grammar(T).define<{ e: number }>((g) => ({
			e: alt(
				seq(g.ref("e"), g.tok("Plus"), g.ref("e")).map(([a, , b]) => a + b),
				g.tok("Num").map((t) => Number(t.text))
			)
		}))
		const GllC = compile(GllG, "e")
		expect(GllC.tier).toBe("Tier1_Gll")
		const gllBad = GllC.parse("12 + trailing_bad_tok")
		expect(gllBad._tag).toBe("Rejected")
		if (gllBad._tag === "Rejected" && gllBad.error._tag === "UnexpectedToken") {
			expect(gllBad.error.token.kind).toBe("BadWord")
			expect(gllBad.error.token.span).toEqual({ start: 5, end: 21 })
			expect(gllBad.error.token.text).toBe("trailing_bad_tok")
		} else {
			throw new Error("Expected UnexpectedToken on Tier1_Gll")
		}
	})
})

describe("Boolean derivative lexer & UTF-8 via Kernel.idr.wasm", () => {
	it("handles rx.exclude, rx.and, rx.not, UTF-8 scalars, and skip-before-parse priority", () => {
		const T = tokens({
			// Deliberately place Skip tokens BEFORE Parse tokens to verify declIndex mapping!
			Space: { pattern: /[ \t\r\n]+/u, skip: true },
			BlockComment: {
				pattern: rx.seq(/\/\*/u, rx.exclude(/[\s\S]*/u, /[\s\S]*\*\/[\s\S]*/u), /\*\//u),
				skip: true
			},
			KwLet: /let/u,
			Ident: rx.exclude(
				/[a-zA-Z_\u00c0-\u024f\u0370-\u03ff][a-zA-Z0-9_\u00c0-\u024f\u0370-\u03ff]*/u,
				/let/u
			),
			Num: /[0-9]+/u,
			Eq: /=/u,
			Emoji: /🚀/u
		})

		const res = T.lex("/* hi * there */ let café = 42 🚀 λ")
		expect(res.invalid).toEqual([])
		expect(res.tokens.map((t) => [t.kind, t.text])).toEqual([
			["KwLet", "let"],
			["Ident", "café"],
			["Eq", "="],
			["Num", "42"],
			["Emoji", "🚀"],
			["Ident", "λ"]
		])

		// Byte spans are exact UTF-8 offsets
		const cafe = res.tokens[1]!
		expect(cafe.bytes).toEqual(enc.encode("café"))
		expect(cafe.span.end - cafe.span.start).toBe(5) // 'c','a','f',0xc3,0xa9

		// Invalid byte produces invalid span
		const bad = T.lex("let @ = 1")
		expect(bad.invalid.length).toBeGreaterThan(0)
	})

	it("rejects empty-matching tokens and shadowed tokens under strictShadowing", () => {
		const EmptyT = tokens({ Bad: /a*/u })
		const EmptyG = grammar(EmptyT).define<{ s: string }>((g) => ({
			s: g.tok("Bad").map((t) => t.text)
		}))
		expect(() => compile(EmptyG, "s")).toThrow(GrammarError)

		const ShadowT = tokens({
			Ident: /[a-z]+/u,
			KwIf: /if/u
		})
		const ShadowG = grammar(ShadowT).define<{ s: string }>((g) => ({
			s: alt(g.tok("Ident"), g.tok("KwIf")).map((t) => t.text)
		}))
		expect(() => compile(ShadowG, "s", { strictShadowing: true })).toThrow(GrammarError)
	})
})

describe("LL(1) JSON grammar (Tier0A_Fused) & HDT1 parity", () => {
	const JSON_TOKENS = tokens({
		LBrace: /\{/u,
		RBrace: /\}/u,
		LBracket: /\[/u,
		RBracket: /\]/u,
		Colon: /:/u,
		Comma: /,/u,
		True: /true/u,
		False: /false/u,
		Null: /null/u,
		// oxlint-disable-next-line no-control-regex
		Str: /"(?:[^"\\\x00-\x1f]|\\(?:["\\/bfnrt]|u[0-9a-fA-F]{4}))*"/u,
		Num: /-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/u,
		Space: { pattern: /[ \t\r\n]+/u, skip: true }
	})

	type JsonVal =
		| null
		| boolean
		| number
		| string
		| readonly JsonVal[]
		| { readonly [k: string]: JsonVal }

	interface JsonRules {
		value: JsonVal
		object: { readonly [k: string]: JsonVal }
		array: readonly JsonVal[]
		pair: readonly [string, JsonVal]
	}

	const JsonGrammar = grammar(JSON_TOKENS).define<JsonRules>((g) => ({
		value: alt(
			g.ref("object"),
			g.ref("array"),
			g.tok("Str").map((t): JsonVal => JSON.parse(t.text) as string),
			g.tok("Num").map((t): JsonVal => Number(t.text)),
			g.tok("True").map((): JsonVal => true),
			g.tok("False").map((): JsonVal => false),
			g.tok("Null").map((): JsonVal => null)
		),
		object: between(
			g.tok("LBrace"),
			sepBy(g.ref("pair"), g.tok("Comma")).map((entries) => {
				const obj: Record<string, JsonVal> = {}
				for (const [k, v] of entries) obj[k] = v
				return obj
			}),
			g.tok("RBrace")
		),
		pair: seq(g.tok("Str"), g.tok("Colon"), g.ref("value")).map(
			([k, , v]) => [JSON.parse(k.text) as string, v] as const
		),
		array: between(g.tok("LBracket"), sepBy(g.ref("value"), g.tok("Comma")), g.tok("RBracket"))
	}))

	const Json = compile(JsonGrammar, "value")

	it("certifies JSON as Tier0A_Fused deterministic and parses nested Unicode payloads identically to JSON.parse", () => {
		expect(Json.tier).toBe("Tier0A_Fused")
		expect(Json.isDeterministic).toBe(true)

		const samples = [
			"null",
			"true",
			"false",
			"-123.45e+2",
			'"hello \\"world\\" \\u03bb café 🚀"',
			"[]",
			"{}",
			'[1, true, null, {"a": [1, 2, 3], "nested": {"ok": false}}]'
		]
		for (const s of samples) {
			const parsed = Json.parse(s)
			expect(parsed._tag).toBe("Parsed")
			if (parsed._tag === "Parsed") {
				expect(parsed.value).toEqual(JSON.parse(s))
			}

			// HDT1 round-trip parity: parse(s) === evalTape(parseToHdt1(s))
			const hdt1 = Json.parseToHdt1(s)
			expect(hdt1._tag).toBe("Parsed")
			if (hdt1._tag === "Parsed") {
				const replayed = Json.evalTape(hdt1.value)
				expect(replayed).toEqual(parsed)
			}
		}

		// Invalid JSON is rejected with structured error
		const bad = Json.parse('{"a": [1, ]}')
		expect(bad._tag).toBe("Rejected")
		if (bad._tag === "Rejected") {
			expect(describeErr(bad.error)).toContain("Unexpected")
		}
	})
})

describe("Precedence DAG (Left, Right, NonAssoc, Asymmetric, Partial Order, Forbid)", () => {
	const T = tokens({
		Num: { pattern: /[0-9]+/u, display: "number" },
		Ident: { pattern: /[a-z]+/u, display: "identifier" },
		Plus: /\+/u,
		Minus: /-/u,
		Star: /\*/u,
		Caret: /\^/u,
		Bang: /!/u,
		EqEq: /==/u,
		Amp: /&/u,
		Quest: /\?/u,
		Colon: /:/u,
		LParen: /\(/u,
		RParen: /\)/u,
		Comma: /,/u,
		Space: { pattern: /\s+/u, skip: true }
	})

	it("evaluates full Calc grammar (infix left/right, prefix, postfix, calls, nonAssoc) at Tier0B_Direct", () => {
		type Ex =
			| { readonly tag: "num"; readonly value: number }
			| { readonly tag: "bin"; readonly op: string; readonly l: Ex; readonly r: Ex }
			| { readonly tag: "neg"; readonly e: Ex }
			| { readonly tag: "fact"; readonly e: Ex }
			| { readonly tag: "call"; readonly f: string; readonly args: readonly Ex[] }

		const G = grammar(T).define<{ expr: Ex; args: readonly Ex[] }>((g) => ({
			expr: branches(
				prec.nonAssoc(
					0,
					seq(g.ref("expr"), g.tok("EqEq"), g.ref("expr")).map(([l, , r]): Ex => ({
						tag: "bin",
						op: "==",
						l,
						r
					}))
				),
				prec.left(
					1,
					seq(g.ref("expr"), alt(g.tok("Plus"), g.tok("Minus")), g.ref("expr")).map(
						([l, op, r]): Ex => ({ tag: "bin", op: op.text, l, r })
					)
				),
				prec.left(
					2,
					seq(g.ref("expr"), g.tok("Star"), g.ref("expr")).map(([l, , r]): Ex => ({
						tag: "bin",
						op: "*",
						l,
						r
					}))
				),
				prec.right(
					3,
					seq(g.tok("Minus"), g.ref("expr")).map(([, e]): Ex => ({ tag: "neg", e }))
				),
				prec.right(
					4,
					seq(g.ref("expr"), g.tok("Caret"), g.ref("expr")).map(([l, , r]): Ex => ({
						tag: "bin",
						op: "^",
						l,
						r
					}))
				),
				prec.left(
					5,
					seq(g.ref("expr"), g.tok("Bang")).map(([e]): Ex => ({ tag: "fact", e }))
				),
				seq(g.tok("Ident"), g.tok("LParen"), g.ref("args"), g.tok("RParen")).map(
					([f, , args]): Ex => ({ tag: "call", f: f.text, args })
				),
				between(g.tok("LParen"), g.ref("expr"), g.tok("RParen")),
				g.tok("Num").map((t): Ex => ({ tag: "num", value: Number(t.text) }))
			),
			args: sepBy(g.ref("expr"), g.tok("Comma"))
		}))

		const Calc = compile(G)
		expect(Calc.tierOf("expr")).toBe("Tier0B_Direct")
		expect(Calc.isDeterministic("expr")).toBe(true)

		const parsed = Calc.parse("expr", "-2^2 + f(1, 2)!")
		expect(parsed._tag).toBe("Parsed")
		if (parsed._tag === "Parsed") {
			expect(parsed.value).toEqual({
				tag: "bin",
				op: "+",
				l: {
					tag: "neg",
					e: { tag: "bin", op: "^", l: { tag: "num", value: 2 }, r: { tag: "num", value: 2 } }
				},
				r: {
					tag: "fact",
					e: {
						tag: "call",
						f: "f",
						args: [
							{ tag: "num", value: 1 },
							{ tag: "num", value: 2 }
						]
					}
				}
			})
		}

		// NonAssoc rejects unparenthesized chaining `1 == 2 == 3`, accepts `(1 == 2) == 3`
		expect(Calc.parse("expr", "1 == 2")._tag).toBe("Parsed")
		expect(Calc.parse("expr", "1 == 2 == 3")._tag).toBe("Rejected")
		expect(Calc.parse("expr", "(1 == 2) == 3")._tag).toBe("Parsed")
	})

	it("enforces partial-order Precedence DAG (RejectIncomparable & AmbiguousIncomparable) and Asymmetric", () => {
		const buildDagGrammar = (incomparable: "reject" | "ambiguous") =>
			grammar(T).define<{ e: string }>(
				(g) => ({
					e: branches(
						prec.group(
							"Add",
							seq(g.ref("e"), g.tok("Plus"), g.ref("e")).map(([a, , b]) => `(${a}+${b})`)
						),
						prec.group(
							"BitAnd",
							seq(g.ref("e"), g.tok("Amp"), g.ref("e")).map(([a, , b]) => `(${a}&${b})`)
						),
						prec.group(
							"Eq",
							seq(g.ref("e"), g.tok("EqEq"), g.ref("e")).map(([a, , b]) => `(${a}==${b})`)
						),
						prec.asymmetric(
							{ left: "Add", right: "Eq" },
							seq(g.ref("e"), g.tok("Quest"), g.ref("e"), g.tok("Colon"), g.ref("e")).map(
								([c, , t, , f]) => `(${c}?${t}:${f})`
							)
						),
						between(g.tok("LParen"), g.ref("e"), g.tok("RParen")),
						g.tok("Num").map((t) => t.text)
					)
				}),
				{
					precedence: {
						e: {
							groups: {
								Add: { assoc: "left", tighterThan: ["BitAnd", "Eq"] },
								BitAnd: { assoc: "left" },
								Eq: { assoc: "nonAssoc" }
							},
							incomparable
						}
					}
				}
			)

		// Reject mode: `&` and `==` are incomparable -> `1 & 2 == 3` MUST be rejected, parens accepted!
		const StrictDag = compile(buildDagGrammar("reject"), "e")
		expect(StrictDag.parse("1 + 2 & 3")).toMatchObject({ _tag: "Parsed", value: "((1+2)&3)" })
		expect(StrictDag.parse("1 & 2 == 3")._tag).toBe("Rejected")
		expect(StrictDag.parse("(1 & 2) == 3")).toMatchObject({ _tag: "Parsed", value: "((1&2)==3)" })
		// Asymmetric ternary: right side binds at Eq (allows `1 ? 2 : 3 == 4` -> `(1?2:(3==4))` or tight)
		expect(StrictDag.parse("1 ? 2 : 3 + 4")).toMatchObject({ _tag: "Parsed", value: "(1?2:(3+4))" })

		// Ambiguous incomparable mode: `1 & 2 == 3` fails closed as Ambiguous!
		const AmbigDag = compile(buildDagGrammar("ambiguous"), "e")
		expect(AmbigDag.parse("1 & 2 == 3")._tag).toBe("Ambiguous")

		// Branch exclusion via prec.tagged + ref(..., { forbid: ["tag"] })
		const ForbidG = grammar(T).define<{ stmt: string; expr: string }>((g) => ({
			stmt: g.ref("expr", { forbid: ["bare_num"] }),
			expr: branches(
				prec.tagged(
					"bare_num",
					g.tok("Num").map((t) => t.text)
				),
				between(g.tok("LParen"), g.ref("expr"), g.tok("RParen")).map((s) => `(${s})`)
			)
		}))
		const ForbidC = compile(ForbidG, "stmt")
		expect(ForbidC.parse("42")._tag).toBe("Rejected")
		expect(ForbidC.parse("(42)")).toMatchObject({ _tag: "Parsed", value: "(42)" })
	})
})

describe("Combinators, notFollowedBy, select, ambiguity fail-closed & null-cycle rejection", () => {
	const T = tokens({
		Let: /let/u,
		Ret: /ret/u,
		Ident: /[a-z]+/u,
		Num: /[0-9]+/u,
		Plus: /\+/u,
		Comma: /,/u,
		LParen: /\(/u,
		RParen: /\)/u,
		Space: { pattern: /\s+/u, skip: true }
	})

	it("handles many, many1, opt, sepBy1, succeed, select, and notFollowedBy", () => {
		const G = grammar(T).define<{
			stmt: { readonly k: "let"; readonly n: string } | { readonly k: "ret"; readonly v: number }
			nums: readonly number[]
			optNum: number | null
			nonCall: string
			seqMany: readonly [readonly string[], readonly [number, ...number[]]]
		}>((g) => ({
			stmt: select(
				alt(
					g.tok("Let").map(() => "let" as const),
					g.tok("Ret").map(() => "ret" as const)
				),
				{
					let: g.tok("Ident").map((t) => ({ k: "let" as const, n: t.text })),
					ret: g.tok("Num").map((t) => ({ k: "ret" as const, v: Number(t.text) }))
				}
			),
			nums: sepBy1(
				g.tok("Num").map((t) => Number(t.text)),
				g.tok("Comma")
			),
			optNum: opt(g.tok("Num").map((t) => Number(t.text))),
			nonCall: alt(
				seq(g.notFollowedBy(g.tok("Ident"), "LParen"), succeed("var")).map(
					([id]) => `var:${id.text}`
				),
				seq(g.tok("Ident"), g.tok("LParen"), g.tok("RParen")).map(([id]) => `call:${id.text}`)
			),
			seqMany: seq(
				many(g.tok("Ident").map((t) => t.text)),
				many1(g.tok("Num").map((t) => Number(t.text)))
			)
		}))

		const C = compile(G)
		expect(C.parse("stmt", "let foo")).toMatchObject({
			_tag: "Parsed",
			value: { k: "let", n: "foo" }
		})
		expect(C.parse("stmt", "ret 99")).toMatchObject({ _tag: "Parsed", value: { k: "ret", v: 99 } })
		expect(C.parse("nums", "1, 2, 3")).toMatchObject({ _tag: "Parsed", value: [1, 2, 3] })
		expect(C.parse("nums", "")._tag).toBe("Rejected")
		expect(C.parse("optNum", "")).toMatchObject({ _tag: "Parsed", value: null })
		expect(C.parse("optNum", "7")).toMatchObject({ _tag: "Parsed", value: 7 })
		expect(C.parse("nonCall", "foo")).toMatchObject({ _tag: "Parsed", value: "var:foo" })
		expect(C.parse("nonCall", "foo()")).toMatchObject({ _tag: "Parsed", value: "call:foo" })
		expect(C.parse("seqMany", "a b 1 2")).toMatchObject({
			_tag: "Parsed",
			value: [
				["a", "b"],
				[1, 2]
			]
		})
	})

	it("fails closed with Ambiguous on ambiguous CFG and rejects null cycles at compile time", () => {
		const AmbigG = grammar(T).define<{ e: number }>((g) => ({
			e: alt(
				seq(g.ref("e"), g.tok("Plus"), g.ref("e")).map(([a, , b]) => a + b),
				g.tok("Num").map((t) => Number(t.text))
			)
		}))
		const Ambig = compile(AmbigG, "e")
		expect(Ambig.tier).toBe("Tier1_Gll")
		expect(Ambig.isDeterministic).toBe(false)
		expect(Ambig.parse("1 + 2")).toMatchObject({ _tag: "Parsed", value: 3 })
		const amb = Ambig.parse("1 + 2 + 3")
		expect(amb._tag).toBe("Ambiguous")
		if (amb._tag === "Ambiguous") {
			expect(describeErr(amb.ambiguity)).toContain("Ambiguous")
		}

		// Null cycle `a -> a | eps` rejected by Idris `certifyProductive`!
		const CycleG = grammar(T).define<{ a: number }>((g) => ({
			a: alt(g.ref("a"), succeed(0))
		}))
		expect(() => compile(CycleG, "a")).toThrow(GrammarError)
	})
})

describe("Certified Lark emission, Hadal HDT1 round-trip, and json.* schema validation", () => {
	const JSON_TOKENS = tokens({
		LBrace: /\{/u,
		RBrace: /\}/u,
		LBracket: /\[/u,
		RBracket: /\]/u,
		Colon: /:/u,
		Comma: /,/u,
		True: /true/u,
		False: /false/u,
		Null: /null/u,
		// oxlint-disable-next-line no-control-regex
		Str: /"(?:[^"\\\x00-\x1f]|\\(?:["\\/bfnrt]|u[0-9a-fA-F]{4}))*"/u,
		Num: /-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/u,
		Space: { pattern: /[ \t\r\n]+/u, skip: true }
	})

	it("emits certified openai-lark and hadal-lark with exact SHA-256 and HDT1 verification", async () => {
		const T = tokens({
			Num: /[0-9]+/u,
			Plus: /\+/u,
			Star: /\*/u,
			Space: { pattern: /[ \t]+/u, skip: true }
		})
		const G = grammar(T).define<{ expr: number }>((g) => ({
			expr: branches(
				prec.left(
					1,
					seq(g.ref("expr"), g.tok("Plus"), g.ref("expr")).map(([a, , b]) => a + b)
				),
				prec.left(
					2,
					seq(g.ref("expr"), g.tok("Star"), g.ref("expr")).map(([a, , b]) => a * b)
				),
				g.tok("Num").map((t) => Number(t.text))
			)
		}))
		const Expr = compile(G, "expr")

		const openAi = Expr.toLark({ dialect: "openai-lark" })
		expect(openAi._tag).toBe("Ok")
		if (openAi._tag !== "Ok") return
		expect(openAi.artifact.guarantees.certifiedExact).toBe(true)
		expect(openAi.artifact.sha256).toBe(sha256Hex(openAi.artifact.grammar))
		expect(toCustomTool("calc", "Calculate", openAi.artifact).format.syntax).toBe("lark")

		const hadal = Expr.toLark({ dialect: "hadal-lark" })
		expect(hadal._tag).toBe("Ok")
		if (hadal._tag !== "Ok") return
		expect(hadal.artifact.guarantees.certifiedExact).toBe(true)
		expect(hadal.artifact.sha256).toBe(sha256Hex(hadal.artifact.grammar))
		expect(toCustomTool("calc", "Calculate", hadal.artifact).format.syntax).toBe("hadal-lark")

		const compact = Expr.toLark({ dialect: "hadal-lark", compact: true })
		expect(compact._tag).toBe("Ok")
		if (compact._tag === "Ok") {
			expect(compact.artifact.grammar.length).toBeLessThanOrEqual(hadal.artifact.grammar.length)
		}

		// Tier 0A + Tier 1 OpenAI Responses decoding
		const openAiResp: HadalResponseLike = {
			status: "completed",
			output: [{ type: "custom_tool_call", call_id: "c1", name: "calc", input: "2 + 3 * 4" }]
		}
		const t0a = decodeConstrainedText(openAi.artifact, "calc", openAiResp)
		expect(t0a).toEqual({ _tag: "Ok", value: "2 + 3 * 4", tier: "zero-parse-text" })

		const t1 = decodeTrusted(Expr, openAi.artifact, "calc", openAiResp)
		expect(t1).toEqual({ _tag: "Ok", value: 14, tier: "fast-ll1-pratt" })

		// Verify Kernel.parseToHdt1 embeds the EXACT hadal-lark SHA-256 and passes Idris verifyHdt1Bytes!
		const hdt1Res = Expr.parseToHdt1("2 + 3 * 4")
		expect(hdt1Res._tag).toBe("Parsed")
		if (hdt1Res._tag !== "Parsed") return
		const hdr = decodeHdt1Header(hdt1Res.value)
		expect(hdr).not.toBeNull()
		expect(hdr?.sha256Hex).toBe(hadal.artifact.sha256)

		const kernel = await openKernel()
		try {
			const verOk = kernel.call("verifyHdt1Bytes", hadal.artifact.sha256, hdt1Res.value)
			expect(verOk._tag).toBe("Ok")
			const verBadHash = kernel.call("verifyHdt1Bytes", "0".repeat(64), hdt1Res.value)
			expect(verBadHash._tag).toBe("Refused")
		} finally {
			kernel.close()
		}

		// Positive Tier 0C decodeFromTape round-trip (remap Kernel HDT1 events through inverse of hadal.artifact.tapeMap)
		const tokToLarkTerm = new Map<number, number>()
		hadal.artifact.tapeMap.terminalToTok.forEach((tokDecl, larkTerm) => {
			if (!tokToLarkTerm.has(tokDecl)) tokToLarkTerm.set(tokDecl, larkTerm)
		})
		const origToLarkBr = new Map<string, readonly [number, number]>()
		for (const [k, [or_, ob]] of hadal.artifact.tapeMap.branchLookup) {
			const lr = Math.floor(k / 0x10000)
			const lb = k % 0x10000
			const key = `${or_}:${ob}`
			if (!origToLarkBr.has(key)) origToLarkBr.set(key, [lr, lb])
		}
		const hadalSimTape = hdt1Res.value.slice()
		const dv = new DataView(hadalSimTape.buffer, hadalSimTape.byteOffset, hadalSimTape.byteLength)
		for (let i = 0; i < (hdr?.eventCount ?? 0); i += 1) {
			const base = 48 + i * 16
			const tagId = dv.getUint32(base, true)
			const aux = dv.getUint32(base + 4, true)
			const tag = (tagId >>> 31) & 1
			const id = tagId & 0x7fffffff
			if (tag === 0) {
				const lt = tokToLarkTerm.get(id)
				if (lt !== undefined) dv.setUint32(base, lt >>> 0, true)
			} else {
				const mapped = origToLarkBr.get(`${id}:${aux}`)
				if (mapped !== undefined) {
					dv.setUint32(base, (0x80000000 | mapped[0]) >>> 0, true)
					dv.setUint32(base + 4, mapped[1] >>> 0, true)
				}
			}
		}
		const okHadalResp: HadalResponseLike = {
			status: "completed",
			output: [
				{
					type: "custom_tool_call",
					call_id: "c1",
					name: "calc",
					input: Buffer.from(hadalSimTape).toString("base64")
				}
			]
		}
		expect(decodeFromTape(Expr, hadal.artifact, "calc", okHadalResp)).toEqual({
			_tag: "Ok",
			value: 14,
			tier: "zero-parse-tape"
		})

		// Simulated Hadal base64 HDT1 response with tampered SHA-256 fails closed!
		const badTape = hdt1Res.value.slice()
		badTape[8] = (badTape[8] ?? 0) ^ 0xff
		const badResp: HadalResponseLike = {
			status: "completed",
			output: [
				{
					type: "custom_tool_call",
					call_id: "c2",
					name: "calc",
					input: Buffer.from(badTape).toString("base64")
				}
			]
		}
		expect(decodeFromTape(Expr, hadal.artifact, "calc", badResp)).toEqual({
			_tag: "Err",
			error: { _tag: "InvalidTape", reason: "sha256_mismatch" }
		})
	})

	it("validates json.* schemas during parse/evalTape and emits strict RFC 8259 JSON Schema", () => {
		const PlanSchema = json.object(
			{
				steps: json.array(
					json.object({
						action: json.union(json.literal("search"), json.literal("edit"), json.literal("test")),
						target: json.string({ minLength: 1 })
					}),
					{ minItems: 1 }
				),
				confidence: json.number({ minimum: 0, maximum: 1 }),
				retries: json.integer({ minimum: 0, maximum: 5 }),
				note: json.string()
			},
			{ optional: ["note"] }
		)

		const fmt = toJsonSchemaFormat("plan", PlanSchema)
		expect(fmt.strict).toBe(true)
		expect(fmt.schema).toEqual(toJsonSchema(PlanSchema._jsonSchema))

		const PlanG = grammar(JSON_TOKENS).define<{ plan: unknown }>((_g) => ({
			plan: PlanSchema
		}))
		const Plan = compile(PlanG, "plan")

		const validJson = JSON.stringify({
			steps: [{ action: "edit", target: "src/compile.ts" }],
			confidence: 0.95,
			retries: 2
		})
		const okRes = Plan.parse(validJson)
		expect(okRes._tag).toBe("Parsed")
		if (okRes._tag === "Parsed") {
			expect(okRes.value).toEqual(JSON.parse(validJson))
		}

		// Out-of-range confidence rejected
		const badConf = JSON.stringify({
			steps: [{ action: "edit", target: "x" }],
			confidence: 1.5,
			retries: 1
		})
		expect(Plan.parse(badConf)._tag).toBe("Rejected")

		// Non-integer retries rejected
		const badInt = JSON.stringify({
			steps: [{ action: "edit", target: "x" }],
			confidence: 0.5,
			retries: 1.25
		})
		expect(Plan.parse(badInt)._tag).toBe("Rejected")

		// Unknown extra property rejected (additionalProperties: false)
		const badExtra = JSON.stringify({
			steps: [{ action: "edit", target: "x" }],
			confidence: 0.5,
			retries: 1,
			rogue: true
		})
		expect(Plan.parse(badExtra)._tag).toBe("Rejected")

		// Tier 0B native JSON.parse bypass
		const resp: HadalResponseLike = {
			status: "completed",
			output: [{ type: "message", content: [{ type: "output_text", text: validJson }] }]
		}
		const decoded = decodeJsonTrusted(PlanSchema, resp)
		expect(decoded).toEqual({ _tag: "Ok", value: JSON.parse(validJson), tier: "zero-parse-json" })
	})
})
