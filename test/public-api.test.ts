import { afterAll, beforeAll, describe, expect, it } from "vitest"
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
	branches,
	compile,
	describe as describeErr,
	grammar,
	json,
	prec,
	rx,
	sepBy,
	seq,
	tokens
} from "../src/index.ts"
import { HadalOracle } from "./reference/hadal-oracle.ts"

const enc = new TextEncoder()

describe("Public API end-to-end integration (typecomb + typecomb/hadal)", () => {
	let oracle: HadalOracle | null = null

	beforeAll(() => {
		if (HadalOracle.isAvailable()) {
			oracle = new HadalOracle()
		}
	})

	afterAll(async () => {
		if (oracle !== null) {
			await oracle.close()
		}
	})

	it("SPEC §3.8 Example A: Calc -> certifyDeterministic -> parse -> toLark -> live hadal -> decodeFromTape", async () => {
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

		interface CalcRules {
			expr: Ex
			args: readonly Ex[]
		}

		const Calc = compile(
			grammar(T).define<CalcRules>(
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
						seq(g.tok("LParen"), g.ref("expr"), g.tok("RParen")).map(([, e]) => e),
						g.tok("Num").map((t): Ex => ({ tag: "num", value: Number(t.text) }))
					),
					args: sepBy(g.ref("expr"), g.tok("Comma"))
				}),
				{ labels: { expr: "expression" } }
			)
		)

		expect(Calc.tierOf("expr")).toBe("PRATT_CLEAN")
		const DetCalc = Calc.certifyDeterministic("expr")
		expect(DetCalc).not.toBeNull()
		if (DetCalc === null) return

		const exprStr = "-2^2 + f(1, 2)!"
		const input = enc.encode(exprStr)
		const parsed = DetCalc.parse(input)
		expect(parsed._tag).toBe("Parsed")
		const expectedAst: Ex = {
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
		}
		if (parsed._tag === "Parsed") {
			expect(parsed.value).toEqual(expectedAst)
		}

		// Recovery + lossless CST round-trip
		const broken = enc.encode("-2^2 + f(1 2!")
		const recCst = Calc.parseRecoveringCst("expr", broken)
		expect(recCst._tag).toBe("Recovered")
		if (recCst._tag === "Recovered") {
			expect(recCst.cst.toBytes()).toEqual(broken)
		}

		// Incremental session
		const s0 = Calc.openIncremental("expr", enc.encode("1 + 2"))
		expect(s0.result._tag).toBe("Parsed")
		const s1 = s0.applyEdit(enc.encode("1 + 20 * 3"), {
			startByte: 4,
			oldEndByte: 5,
			newEndByte: 10
		})
		expect(s1.result._tag).toBe("Parsed")

		// Certified Lark + OpenAI (`openai-lark` -> `syntax: "lark"`) and Hadal (`hadal-lark` -> `syntax: "hadal-lark"`)
		const openaiLarkRes = Calc.toLark("expr", { dialect: "openai-lark" })
		expect(openaiLarkRes._tag).toBe("Ok")
		if (openaiLarkRes._tag !== "Ok") return
		expect(openaiLarkRes.artifact.guarantees.certifiedExact).toBe(true)

		const openaiTool = toCustomTool(
			"calc",
			"Evaluate arithmetic expression",
			openaiLarkRes.artifact
		)
		expect(openaiTool.format.syntax).toBe("lark")

		const mockOpenAiResp: HadalResponseLike = {
			status: "completed",
			output: [{ type: "custom_tool_call", call_id: "c1", name: "calc", input: exprStr }]
		}

		// Tier 0A zero-parse text (openai-lark)
		const t0a = decodeConstrainedText(openaiLarkRes.artifact, "calc", mockOpenAiResp)
		expect(t0a._tag).toBe("Ok")
		if (t0a._tag === "Ok") {
			expect(t0a.tier).toBe("zero-parse-text")
			expect(t0a.value).toBe(exprStr)
		}

		// Tier 1 fast-path decode (openai-lark)
		const t1 = decodeTrusted(Calc, openaiLarkRes.artifact, "calc", mockOpenAiResp)
		expect(t1._tag).toBe("Ok")
		if (t1._tag === "Ok") {
			expect(t1.tier).toBe("fast-ll1-pratt")
			expect(t1.value).toEqual(expectedAst)
		}

		// Tier 0C live hadal self-contained HDT1 zero-parse tape (`hadal-lark`, binary-only in custom_tool_call.input)
		const hadalLarkRes = Calc.toLark("expr", { dialect: "hadal-lark" })
		expect(hadalLarkRes._tag).toBe("Ok")
		if (hadalLarkRes._tag !== "Ok") return
		expect(hadalLarkRes.artifact.guarantees.certifiedExact).toBe(true)
		expect(
			toCustomTool("calc", "Evaluate arithmetic expression", hadalLarkRes.artifact).format.syntax
		).toBe("hadal-lark")

		if (oracle !== null) {
			const res = await oracle.query({
				lark: hadalLarkRes.artifact.grammar,
				inputs: [exprStr],
				tape: true
			})
			expect(res.compiled).toBe(true)
			if (res.compiled) {
				const tapeB64 = res.results[0]?.tapeBase64
				expect(tapeB64).toBeDefined()
				const mockHadalResp: HadalResponseLike = {
					status: "completed",
					output: [{ type: "custom_tool_call", call_id: "c1", name: "calc", input: tapeB64 ?? "" }]
				}
				const t0c = decodeFromTape(Calc, hadalLarkRes.artifact, "calc", mockHadalResp)
				expect(t0c._tag).toBe("Ok")
				if (t0c._tag === "Ok") {
					expect(t0c.tier).toBe("zero-parse-tape")
					expect(t0c.value).toEqual(expectedAst)
				}
			}
		}
	})

	it("SPEC §3.8 Example B: json.* -> toJsonSchemaFormat -> Tier 0B decodeJsonTrusted", () => {
		const PlanSchema = json.object(
			{
				steps: json.array(
					json.object({
						action: json.union(json.literal("search"), json.literal("edit"), json.literal("test")),
						target: json.string({ minLength: 1 })
					})
				),
				confidence: json.number({ minimum: 0, maximum: 1 }),
				note: json.string()
			},
			{ optional: ["note"] }
		)

		const format = toJsonSchemaFormat("plan", PlanSchema)
		expect(format.type).toBe("json_schema")
		expect(format.strict).toBe(true)

		const response: HadalResponseLike = {
			status: "completed",
			output: [
				{
					type: "message",
					content: [
						{
							type: "output_text",
							text: JSON.stringify({
								steps: [{ action: "edit", target: "src/index.ts" }],
								confidence: 0.98
							})
						}
					]
				}
			]
		}

		const decoded = decodeJsonTrusted(PlanSchema, response)
		expect(decoded._tag).toBe("Ok")
		if (decoded._tag === "Ok") {
			expect(decoded.tier).toBe("zero-parse-json")
			expect(decoded.value.confidence).toBe(0.98)
			expect(decoded.value.steps[0]?.action).toBe("edit")
		}
	})

	it("Boolean rx.* tokens, ambiguity analysis, and describe() through public barrel", () => {
		const T = tokens({
			Ident: rx.exclude(/[a-z]+/u, /if|else/u),
			Plus: { pattern: /\+/u, display: "'+'" },
			WS: { pattern: /\s+/u, skip: true }
		})

		const G = compile(
			grammar(T).define<{ expr: string }>((g) => ({
				expr: alt(
					seq(g.ref("expr"), g.tok("Plus"), g.ref("expr")).map(([l, , r]) => `(${l}+${r})`),
					g.tok("Ident").map((t) => t.text)
				)
			}))
		)

		const warnings = G.analyze({ checkAmbiguity: true })
		expect(warnings.some((w) => w._tag === "AmbiguityWitness")).toBe(true)

		const bad = G.parse("expr", enc.encode("a +"))
		expect(bad._tag).toBe("Rejected")
		if (bad._tag === "Rejected") {
			expect(describeErr(bad.error)).toContain("Unexpected end")
		}
	})
})
