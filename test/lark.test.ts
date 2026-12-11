import { execFileSync } from "node:child_process"
import { createHash } from "node:crypto"
import { existsSync } from "node:fs"
import { describe, expect, it } from "vitest"
import { type CompiledIR, evalBuild } from "../src/compile/ir.ts"
import { buildCompiledIR } from "../src/compile/pipeline.ts"
import type { LarkTapeMap } from "../src/compile/types.ts"
import type { Token } from "../src/errors.ts"
import { branches, grammar, prec } from "../src/grammar.ts"
import { json } from "../src/json.ts"
import { emitLark } from "../src/lark/emit.ts"
import { formatLarkString } from "../src/lark/regex-emit.ts"
import { alt, many, opt, sepBy, seq, succeed } from "../src/parser.ts"
import { rx, tokens } from "../src/tokens.ts"

import { resolveHadalOracleBin } from "./reference/hadal-oracle.ts"

const HADAL_ORACLE_PATH = resolveHadalOracleBin()
const HAS_HADAL_ORACLE = existsSync(HADAL_ORACLE_PATH)

interface OracleResponse {
	readonly compiled: boolean
	readonly code?: string
	readonly message?: string
	readonly sha256?: string
	readonly results?: readonly {
		readonly accepted: boolean
		readonly tapeBase64?: string
	}[]
}

function runHadalOracle(lark: string, inputs: readonly string[], tape = false): OracleResponse {
	const req = `${JSON.stringify({ lark, inputs, tape })}\n`
	const stdout = execFileSync(HADAL_ORACLE_PATH, [], {
		input: req,
		encoding: "utf8",
		maxBuffer: 16 * 1024 * 1024
	})
	const line = stdout.trim()
	return JSON.parse(line) as OracleResponse
}

/** Reference post-order self-contained HDT1 tape evaluator proving `LarkTapeMap` 1-to-1 soundness against live hadal tapes. */
function evalHdt1WithTapeMap(
	ir: CompiledIR,
	tapeMap: LarkTapeMap,
	expectedInputText: string,
	tapeBase64: string
): unknown {
	const buf = Buffer.from(tapeBase64, "base64")
	expect(buf.subarray(0, 4).toString("ascii")).toBe("HDT1")
	expect(buf.readUInt32LE(4) & 1).toBe(1)
	const count = buf.readUInt32LE(40)
	const textByteLen = buf.readUInt32LE(44)
	const eventsEnd = 48 + count * 16
	expect(buf.length).toBe(eventsEnd + textByteLen)
	const inputBytes = buf.subarray(eventsEnd, eventsEnd + textByteLen)
	expect(inputBytes.toString("utf8")).toBe(expectedInputText)
	const stack: unknown[] = []

	for (let i = 0; i < count; i += 1) {
		const off = 48 + i * 16
		const w0 = buf.readUInt32LE(off)
		const w1 = buf.readUInt32LE(off + 4)
		const start = buf.readUInt32LE(off + 8)
		const end = buf.readUInt32LE(off + 12)
		const isReduce = (w0 & 0x8000_0000) !== 0
		if (!isReduce) {
			const kindId = tapeMap.terminalToKind[w0] ?? -1
			if (kindId < 0) continue
			const meta = ir.tokens.parseTokens[kindId]!
			const slice = new Uint8Array(inputBytes.buffer, inputBytes.byteOffset + start, end - start)
			const tok: Token<string> = {
				kind: meta.name,
				span: { start, end },
				origin: "source",
				bytes: slice,
				text: Buffer.from(slice).toString("utf8")
			}
			stack.push(tok)
		} else {
			const ruleId = w0 & 0x7fff_ffff
			const irRule = tapeMap.ruleToIrRule[ruleId] ?? -1
			if (irRule < 0) continue
			const branchIdx = w1
			const branchId = tapeMap.branchMap[(tapeMap.ruleBranchOffset[ruleId] ?? 0) + branchIdx] ?? -1
			if (branchId < 0) continue
			const branch = ir.branches[branchId]!
			const arity = branch.items.length
			const args = stack.splice(stack.length - arity, arity)
			for (let j = 0; j < arity; j += 1) {
				const item = branch.items[j]
				if (item?.tag === "Tok" && item.mapFn !== null) {
					const t = args[j] as Token<string>
					args[j] = item.mapFn(t, t.span)
				}
			}
			stack.push(evalBuild(branch.build, args, { start, end }))
		}
	}
	expect(stack.length).toBe(1)
	return stack[0]
}

describe("T-LARK-SYNTAX — OpenAI-upstream / hadal Lark structure, mangling, determinism & tapeMap", () => {
	it("emits identical OpenAI-upstream syntax for openai-lark and hadal-lark with valid mangling and exact SHA-256", () => {
		const T = tokens({
			Num: /[0-9]+/u,
			Plus: /\+/u,
			LParen: /\(/u,
			RParen: /\)/u,
			_1bad: /!/u,
			Space: { pattern: /\s+/u, skip: true }
		})

		interface Rules {
			expr: number
			fooBar: number
			foo_bar: number
		}

		const g = grammar(T).define<Rules>((b) => ({
			expr: alt(
				seq(b.tok("LParen"), b.ref("fooBar"), b.tok("RParen")).map(([, v]) => v),
				seq(b.ref("foo_bar"), b.tok("_1bad")).map(([v]) => v)
			),
			fooBar: b.tok("Num").map((t) => Number(t.text)),
			foo_bar: seq(b.tok("Num"), b.tok("Plus"), b.tok("Num")).map(
				([a, , c]) => Number(a.text) + Number(c.text)
			)
		}))

		const ir = buildCompiledIR(g)
		const rOpenAi = emitLark<(typeof T.kinds)[number], number>(ir, "expr", {
			dialect: "openai-lark"
		})
		const rHadal = emitLark<(typeof T.kinds)[number], number>(ir, "expr", { dialect: "hadal-lark" })

		expect(rOpenAi._tag).toBe("Ok")
		expect(rHadal._tag).toBe("Ok")
		if (rOpenAi._tag !== "Ok" || rHadal._tag !== "Ok") return

		// Zero proprietary dialect: exact byte-for-byte identical Lark syntax!
		expect(rOpenAi.artifact.grammar).toBe(rHadal.artifact.grammar)
		expect(rOpenAi.artifact.sha256).toBe(rHadal.artifact.sha256)

		const expectedSha = createHash("sha256").update(rOpenAi.artifact.grammar, "utf8").digest("hex")
		expect(rOpenAi.artifact.sha256).toBe(expectedSha)
		expect(rOpenAi.artifact.guarantees.certifiedExact).toBe(true)

		// Entry rule is `start: r_expr`
		expect(rOpenAi.artifact.grammar).toMatch(/^start: r_expr\n/)
		// Collision-free lowercase rule names (`r_foobar` vs `r_foo_bar`)
		expect(rOpenAi.artifact.grammar).toContain("r_foobar:")
		expect(rOpenAi.artifact.grammar).toContain("r_foo_bar:")
		// Uppercase terminal mangling (zero lowercase letters, never leading `_`+digit)
		expect(rOpenAi.artifact.grammar).toContain('T_PLUS: "+"')
		expect(rOpenAi.artifact.grammar).toContain('T__1BAD: "!"')
		expect(rOpenAi.artifact.grammar).toContain("%ignore T_SPACE")

		// Determinism (G7)
		const rAgain = emitLark<(typeof T.kinds)[number], number>(ir, "expr", {
			dialect: "openai-lark"
		})
		expect(rAgain._tag).toBe("Ok")
		if (rAgain._tag === "Ok") {
			expect(rAgain.artifact.grammar).toBe(rOpenAi.artifact.grammar)
			expect(rAgain.artifact.sha256).toBe(rOpenAi.artifact.sha256)
		}

		// LarkTapeMap structural alignment
		const tm = rOpenAi.artifact.tapeMap
		expect(tm.terminalToKind.length).toBe(rOpenAi.artifact.stats.terminals)
		expect(tm.ruleToIrRule.length).toBe(rOpenAi.artifact.stats.rules)
		expect(tm.ruleBranchOffset.length).toBe(rOpenAi.artifact.stats.rules)
		expect(tm.ruleBranchCount.length).toBe(rOpenAi.artifact.stats.rules)
		expect(tm.ruleToIrRule[0]).toBe(-1) // `start` is synthetic wrapper
		expect(tm.ruleToIrRule[1]).toBe(ir.userRuleIds.get("expr"))

		if (HAS_HADAL_ORACLE) {
			const oracle = runHadalOracle(rHadal.artifact.grammar, ["(42)", "1 + 2!", "bad"], true)
			expect(oracle.compiled).toBe(true)
			expect(oracle.sha256).toBe(rHadal.artifact.sha256)
			expect(oracle.results?.[0]?.accepted).toBe(true)
			expect(oracle.results?.[1]?.accepted).toBe(true)
			expect(oracle.results?.[2]?.accepted).toBe(false)
		}
	})

	it("supports compact rule renaming (r0, r1, ...) and formats constant string escapes properly", () => {
		expect(formatLarkString('a"b\\c\n\r\t\x00\x1f')).toBe('"a\\"b\\\\c\\n\\r\\t\\x00\\x1f"')

		const T = tokens({
			Lit: /a"b\nc/u,
			Num: /[0-9]+/u
		})
		const g = grammar(T).define<{ root: unknown; sub: unknown }>((b) => ({
			root: seq(b.tok("Lit"), b.ref("sub")),
			sub: b.tok("Num")
		}))
		const ir = buildCompiledIR(g)
		const res = emitLark(ir, "root", { compact: true })
		expect(res._tag).toBe("Ok")
		if (res._tag !== "Ok") return
		expect(res.artifact.grammar).toContain("start: r0")
		expect(res.artifact.grammar).toContain("r0: T_LIT r1")
		expect(res.artifact.grammar).toContain('T_LIT: "a\\"b\\nc"')

		if (HAS_HADAL_ORACLE) {
			const oracle = runHadalOracle(res.artifact.grammar, ['a"b\nc123', "abc"], false)
			expect(oracle.compiled).toBe(true)
			expect(oracle.results?.[0]?.accepted).toBe(true)
			expect(oracle.results?.[1]?.accepted).toBe(false)
		}
	})

	it("emits %json directly for json.* rules and populates artifact.jsonSchema", () => {
		const T = tokens({
			LBrace: /\{/u,
			RBrace: /\}/u,
			LBracket: /\[/u,
			RBracket: /\]/u,
			Colon: /:/u,
			Comma: /,/u,
			True: /true/u,
			False: /false/u,
			Null: /null/u,
			String: /"(?:[^"\\]|\\.)*"/u,
			Number: /-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/u,
			Space: { pattern: /\s+/u, skip: true }
		})

		const Plan = json.object({
			action: json.union(json.literal("search"), json.literal("edit")),
			count: json.integer({ minimum: 0 })
		})

		const g = grammar(T).define<{ plan: unknown }>((_b) => ({
			plan: Plan
		}))
		const ir = buildCompiledIR(g)
		const res = emitLark(ir, "plan", { dialect: "hadal-lark" })
		expect(res._tag).toBe("Ok")
		if (res._tag !== "Ok") return
		expect(res.artifact.guarantees.isJsonIsomorphic).toBe(true)
		expect(res.artifact.guarantees.certifiedExact).toBe(true)
		expect(res.artifact.grammar).toContain("%json ")
		expect(res.artifact.jsonSchema).toEqual({
			type: "object",
			properties: {
				action: { anyOf: [{ const: "search" }, { const: "edit" }] },
				count: { type: "integer", minimum: 0 }
			},
			required: ["action", "count"],
			additionalProperties: false
		})

		// `emitEmbeddedJson: false` disables `%json` emission
		const noJsonRes = emitLark(ir, "plan", {
			dialect: "openai-lark",
			emitEmbeddedJson: false,
			gluingStrategy: "allow-unsafe"
		})
		expect(noJsonRes._tag).toBe("Ok")
		if (noJsonRes._tag === "Ok") {
			expect(noJsonRes.artifact.grammar).not.toContain("%json")
			expect(noJsonRes.artifact.guarantees.isJsonIsomorphic).toBe(true)
			expect(noJsonRes.artifact.jsonSchema).toBeDefined()
		}

		if (HAS_HADAL_ORACLE) {
			const oracle = runHadalOracle(
				res.artifact.grammar,
				['{"action":"search","count":3}', '{"action":"bad","count":3}'],
				false
			)
			expect(oracle.compiled).toBe(true)
			expect(oracle.results?.[0]?.accepted).toBe(true)
			expect(oracle.results?.[1]?.accepted).toBe(false)
		}
	})
})

describe("T-LARK-REGEX — Portable normalized CharClass emission & shared large-class factoring", () => {
	it("rewrites \\D, \\W, \\s, \\S, \\0, [\\b], /, class metachars, non-ASCII asciiCaseInsensitive, and valid-UTF-8 rx.not", () => {
		const T = tokens({
			NonDigit: /\D+/u,
			NonWord: /\W+/u,
			SpaceTok: /\s+/u,
			NonSpace: /\S+/u,
			Nul: /\0/u,
			Backspace: /[\b\t]/u,
			Slash: /a\/[b/c]/u,
			ClassMeta: /[\\\][\-^&~/]+/u,
			AsciiFoldUnicode: { pattern: /café[a-z]/u, asciiCaseInsensitive: true },
			DotLine: /./u,
			DotAll: /./su,
			Emoji: /[\u{1f600}-\u{1f605}]/u,
			BlockComment: rx.seq(/\/\*/u, rx.not(rx.seq(/.*/su, /\*\//u, /.*/su)), /\*\//u),
			NoKeyword: rx.exclude(/[a-z]+/u, /if|else/u),
			BothPat: rx.and(/[a-z]{3}/u, /a[a-z]*/u)
		})

		const g = grammar(T).define<{ root: unknown }>((b) => ({
			root: alt(
				b.tok("NonDigit"),
				b.tok("NonWord"),
				b.tok("SpaceTok"),
				b.tok("NonSpace"),
				b.tok("Nul"),
				b.tok("Backspace"),
				b.tok("Slash"),
				b.tok("ClassMeta"),
				b.tok("AsciiFoldUnicode"),
				b.tok("DotLine"),
				b.tok("DotAll"),
				b.tok("Emoji"),
				b.tok("BlockComment"),
				b.tok("NoKeyword"),
				b.tok("BothPat")
			)
		}))

		const ir = buildCompiledIR(g)
		const res = emitLark(ir, "root", { dialect: "hadal-lark" })
		expect(res._tag).toBe("Ok")
		if (res._tag !== "Ok") return

		const lark = res.artifact.grammar
		// Forbidden hadal-divergent regex escapes must NEVER appear
		expect(lark).not.toMatch(/\\[DWsS0]/)
		expect(lark).not.toContain("[\\b]")
		expect(lark).not.toMatch(/\/[^/\n]+\/i\b/)
		expect(lark).not.toMatch(/"[^"\n]*"i\b/)

		// Positive verification of exact rewrites
		expect(lark).toContain("T_NONDIGIT: /[^0-9]+/")
		expect(lark).toContain("T_NONWORD: /[^0-9A-Z_a-z]+/")
		expect(lark).toContain("\\ufeff") // ECMAScript \s / \S includes U+FEFF
		expect(lark).toContain('T_NUL: "\\x00"')
		expect(lark).toContain("T_BACKSPACE: /[\\x08\\t]/")
		expect(lark).toContain("T_SLASH: /a\\/[\\/bc]/")
		expect(lark).toContain("T_CLASSMETA: /[\\&\\-\\/\\[-\\^\\~]+/")
		expect(lark).toContain("T_ASCIIFOLDUNICODE: /[Cc][Aa][Ff]\\u00e9[A-Za-z]/")
		expect(lark).toContain("T_DOTLINE: /[^\\n\\r\\u2028\\u2029]/")
		expect(lark).toContain("T_DOTALL: /(?s:.)/")
		expect(lark).toContain("T_EMOJI: /[\\u{1f600}-\\u{1f605}]/")
		// Valid-UTF-8 base for rx.not and parenthesized ~(...)
		expect(lark).toContain('"/*" (/(?s:.*)/ & ~(')
		expect(lark).toContain("/[a-z]+/ & ~(/if|else/)")

		if (HAS_HADAL_ORACLE) {
			// Verify the combined grammar compiles cleanly in hadal
			const combined = runHadalOracle(
				lark,
				["CAFéZ", "/* hello */", "\x00", "\x08", "a/b", "😀"],
				false
			)
			expect(combined.compiled).toBe(true)

			// Verify exact per-feature semantics against hadal (no shadowing!)
			const verifySingle = (
				spec: Parameters<typeof tokens>[0]["Tok"],
				accepts: readonly string[],
				rejects: readonly string[]
			): void => {
				const ts = tokens({ Tok: spec })
				const gr = grammar(ts).define<{ root: unknown }>((b) => ({ root: b.tok("Tok") }))
				const out = emitLark(buildCompiledIR(gr), "root", { dialect: "hadal-lark" })
				expect(out._tag).toBe("Ok")
				if (out._tag !== "Ok") return
				const o = runHadalOracle(out.artifact.grammar, [...accepts, ...rejects], false)
				expect(o.compiled).toBe(true)
				for (let i = 0; i < accepts.length; i += 1) {
					expect(
						o.results?.[i]?.accepted,
						`expected accept for ${JSON.stringify(accepts[i])}`
					).toBe(true)
				}
				for (let i = 0; i < rejects.length; i += 1) {
					expect(
						o.results?.[accepts.length + i]?.accepted,
						`expected reject for ${JSON.stringify(rejects[i])}`
					).toBe(false)
				}
			}

			// \D and \W must match non-ASCII Unicode (unlike hadal's built-in ASCII-only \D/\W)
			verifySingle(/\D+/u, ["abc", "é", "😀"], ["0", "a1"])
			verifySingle(/\W+/u, ["!@#", "é", "😀"], ["a", "0", "_"])
			// \s and \S must match exact ECMAScript (include U+FEFF, exclude U+0085)
			verifySingle(/\s+/u, [" ", "\t\r\n", "\ufeff", "\u00a0"], ["\u0085", "a"])
			verifySingle(/\S+/u, ["a", "\u0085", "é"], [" ", "\ufeff", "\n"])
			// \0 and [\b]
			verifySingle(/\0/u, ["\x00"], ["0", "a"])
			verifySingle(/[\b]/u, ["\x08"], ["b", " "])
			// asciiCaseInsensitive folds ASCII only, leaves non-ASCII é untouched (never Fault::UnicodeCase)
			verifySingle(
				{ pattern: /café[a-z]/u, asciiCaseInsensitive: true },
				["caféa", "CAFéZ"],
				["cafÉa", "CAFÉZ"]
			)
			// / escaping inside and outside [...]
			verifySingle(/a\/[b/c]/u, ["a/b", "a//", "a/c"], ["ab", "a/d"])
			// [...] class metachars
			verifySingle(/[\\\][\-^&~/]+/u, ["\\", "]", "[", "-", "^", "&", "~", "/", "&&--~~"], ["a"])
			// rx.exclude & block comment rx.not
			verifySingle(rx.exclude(/[a-z]+/u, /if|else/u), ["hello", "iff"], ["if", "else", "123"])
			verifySingle(
				rx.seq(/\/\*/u, rx.not(rx.seq(/.*/su, /\*\//u, /.*/su)), /\*\//u),
				["/* hello\nworld */", "/**/"],
				["/* a */ b */", "/* unclosed"]
			)
		}
	})

	it("expands \\p{ID_Start} / \\p{ID_Continue} and factors repeated large classes into shared U_k helpers", () => {
		const T = tokens({
			Ident1: /\p{ID_Start}\p{ID_Continue}*/u,
			Ident2: /_\p{ID_Start}\p{ID_Continue}*/u,
			Space: { pattern: /\s+/u, skip: true }
		})

		const g = grammar(T).define<{ root: unknown }>((b) => ({
			root: alt(b.tok("Ident1"), b.tok("Ident2"))
		}))
		const ir = buildCompiledIR(g)
		const res = emitLark(ir, "root", { dialect: "hadal-lark" })
		expect(res._tag).toBe("Ok")
		if (res._tag !== "Ok") return

		const lark = res.artifact.grammar
		expect(lark).not.toContain("\\p{")
		// Both Ident1 and Ident2 share the same factored U_0 and U_1 helpers!
		expect(lark).toContain("U_0: /[")
		expect(lark).toContain("U_1: /[")
		expect(lark).not.toContain("U_2:")
		expect(lark).toContain("T_IDENT1: U_0 U_1*")
		expect(lark).toContain('T_IDENT2: "_" U_0 U_1*')
		expect(res.artifact.stats.maxRegexBytes).toBeLessThanOrEqual(16_384)

		if (HAS_HADAL_ORACLE) {
			const oracle = runHadalOracle(lark, ["hello_1", "αβγ", "_Ω9", "123bad"], false)
			expect(oracle.compiled).toBe(true)
			expect(oracle.results?.[0]?.accepted).toBe(true)
			expect(oracle.results?.[1]?.accepted).toBe(true)
			expect(oracle.results?.[2]?.accepted).toBe(true)
			expect(oracle.results?.[3]?.accepted).toBe(false)
		}
	})
})

describe("Precedence DAG, nonAssoc, notFollowedBy, Priority Subtraction, Gluing & Rollback", () => {
	it("expands Calc precedence + nonAssoc + sepBy cleanly with identity Alt inlining", () => {
		const T = tokens({
			Num: /[0-9]+/u,
			Ident: /[a-z]+/u,
			Plus: /\+/u,
			Minus: /-/u,
			Star: /\*/u,
			Caret: /\^/u,
			Lt: /</u,
			LParen: /\(/u,
			RParen: /\)/u,
			Comma: /,/u,
			Space: { pattern: /\s+/u, skip: true }
		})

		interface Rules {
			expr: string
			args: readonly string[]
		}

		const g = grammar(T).define<Rules>((b) => ({
			expr: branches(
				prec.nonAssoc(
					0,
					seq(b.ref("expr"), b.tok("Lt"), b.ref("expr")).map(([l, , r]) => `(${l}<${r})`)
				),
				prec.left(
					1,
					seq(b.ref("expr"), alt(b.tok("Plus"), b.tok("Minus")), b.ref("expr")).map(
						([l, op, r]) => `(${l}${op.text}${r})`
					)
				),
				prec.left(
					2,
					seq(b.ref("expr"), b.tok("Star"), b.ref("expr")).map(([l, , r]) => `(${l}*${r})`)
				),
				prec.right(
					3,
					seq(b.ref("expr"), b.tok("Caret"), b.ref("expr")).map(([l, , r]) => `(${l}^${r})`)
				),
				seq(b.tok("Ident"), b.tok("LParen"), b.ref("args"), b.tok("RParen")).map(
					([f, , a]) => `${f.text}(${a.join(",")})`
				),
				seq(b.tok("LParen"), b.ref("expr"), b.tok("RParen")).map(([, e]) => e),
				b.tok("Num").map((t) => t.text)
			),
			args: sepBy(b.ref("expr"), b.tok("Comma"))
		}))

		const ir = buildCompiledIR(g)
		const res = emitLark(ir, "expr", { dialect: "hadal-lark" })
		expect(res._tag).toBe("Ok")
		if (res._tag !== "Ok") return

		expect(res.artifact.guarantees.precedenceExact).toBe(true)
		expect(res.artifact.guarantees.certifiedExact).toBe(true)
		// Multiple precedence states emitted (`r_expr__s1`, ...)
		expect(res.artifact.grammar).toContain("r_expr__s1:")
		// Identity pass-through `alt(Plus, Minus)` inlined cleanly!
		expect(res.artifact.grammar).toContain("(T_PLUS | T_MINUS)")

		if (HAS_HADAL_ORACLE) {
			const oracle = runHadalOracle(
				res.artifact.grammar,
				["1 + 2 * 3 ^ 4", "1 < 2", "1 < 2 < 3", "f(1, 2 + 3)", "f()"],
				true
			)
			expect(oracle.compiled).toBe(true)
			expect(oracle.results?.[0]?.accepted).toBe(true)
			expect(oracle.results?.[1]?.accepted).toBe(true)
			// nonAssoc rejects `1 < 2 < 3` directly inside hadal!
			expect(oracle.results?.[2]?.accepted).toBe(false)
			expect(oracle.results?.[3]?.accepted).toBe(true)
			expect(oracle.results?.[4]?.accepted).toBe(true)
			// Verify emitted Derivation Tapes are unambiguous AND evaluate via `tapeMap` to exact ASTs!
			expect(
				evalHdt1WithTapeMap(
					ir,
					res.artifact.tapeMap,
					"1 + 2 * 3 ^ 4",
					oracle.results![0]!.tapeBase64!
				)
			).toBe("(1+(2*(3^4)))")
			expect(
				evalHdt1WithTapeMap(ir, res.artifact.tapeMap, "1 < 2", oracle.results![1]!.tapeBase64!)
			).toBe("(1<2)")
			expect(
				evalHdt1WithTapeMap(
					ir,
					res.artifact.tapeMap,
					"f(1, 2 + 3)",
					oracle.results![3]!.tapeBase64!
				)
			).toBe("f(1,(2+3))")
			expect(
				evalHdt1WithTapeMap(ir, res.artifact.tapeMap, "f()", oracle.results![4]!.tapeBase64!)
			).toBe("f()")
		}
	})

	it("expands partial-order Precedence DAG (incomparable: reject) and notFollowedBy dangling-else", () => {
		const T = tokens({
			Num: /[0-9]+/u,
			Amp: /&/u,
			Eq: /==/u,
			LParen: /\(/u,
			RParen: /\)/u,
			Space: { pattern: /\s+/u, skip: true }
		})

		const dagGrammar = grammar(T).define<{ expr: string }>(
			(b) => ({
				expr: branches(
					prec.group(
						"bitAnd",
						seq(b.ref("expr"), b.tok("Amp"), b.ref("expr")).map(([l, , r]) => `(${l}&${r})`)
					),
					prec.group(
						"eq",
						seq(b.ref("expr"), b.tok("Eq"), b.ref("expr")).map(([l, , r]) => `(${l}==${r})`)
					),
					seq(b.tok("LParen"), b.ref("expr"), b.tok("RParen")).map(([, e]) => e),
					b.tok("Num").map((t) => t.text)
				)
			}),
			{
				precedence: {
					expr: {
						groups: {
							bitAnd: { assoc: "left" },
							eq: { assoc: "nonAssoc" }
						},
						incomparable: "reject"
					}
				}
			}
		)

		const dagRes = emitLark(buildCompiledIR(dagGrammar), "expr", { dialect: "hadal-lark" })
		expect(dagRes._tag).toBe("Ok")
		if (dagRes._tag === "Ok" && HAS_HADAL_ORACLE) {
			const oracle = runHadalOracle(
				dagRes.artifact.grammar,
				["1 & 2", "1 == 2", "1 & 2 == 3", "(1 & 2) == 3", "1 & (2 == 3)"],
				true
			)
			expect(oracle.compiled).toBe(true)
			expect(oracle.results?.[0]?.accepted).toBe(true)
			expect(oracle.results?.[1]?.accepted).toBe(true)
			expect(oracle.results?.[2]?.accepted).toBe(false)
			expect(oracle.results?.[3]?.accepted).toBe(true)
			expect(oracle.results?.[4]?.accepted).toBe(true)
		}

		// Dangling-else via notFollowedBy("Else")
		const TIf = tokens({
			If: /if/u,
			Then: /then/u,
			Else: /else/u,
			Atom: /x/u,
			Space: { pattern: /\s+/u, skip: true }
		})

		const ifGrammar = grammar(TIf).define<{ stmt: string }>((b) => ({
			stmt: alt(
				b.notFollowedBy(
					seq(b.tok("If"), b.tok("Atom"), b.tok("Then"), b.ref("stmt")).map(
						([, , , s]) => `if(${s})`
					),
					"Else"
				),
				seq(
					b.tok("If"),
					b.tok("Atom"),
					b.tok("Then"),
					b.ref("stmt"),
					b.tok("Else"),
					b.ref("stmt")
				).map(([, , , t, , e]) => `if(${t},${e})`),
				b.tok("Atom").map((t) => t.text)
			)
		}))

		const ifIr = buildCompiledIR(ifGrammar)
		const ifRes = emitLark(ifIr, "stmt", { dialect: "hadal-lark" })
		expect(ifRes._tag).toBe("Ok")
		if (ifRes._tag === "Ok") {
			expect(ifRes.artifact.guarantees.precedenceExact).toBe(true)
			expect(ifRes.artifact.guarantees.certifiedExact).toBe(true)
			if (HAS_HADAL_ORACLE) {
				const oracle = runHadalOracle(
					ifRes.artifact.grammar,
					["if x then if x then x else x", "if x then x"],
					true
				)
				expect(oracle.compiled).toBe(true)
				expect(oracle.results?.[0]?.accepted).toBe(true)
				expect(oracle.results?.[1]?.accepted).toBe(true)
				// Dangling-else is UNAMBIGUOUS in hadal and binds `else` to innermost `if`!
				expect(
					evalHdt1WithTapeMap(
						ifIr,
						ifRes.artifact.tapeMap,
						"if x then if x then x else x",
						oracle.results![0]!.tapeBase64!
					)
				).toBe("if(if(x,x))")
				expect(
					evalHdt1WithTapeMap(
						ifIr,
						ifRes.artifact.tapeMap,
						"if x then x",
						oracle.results![1]!.tapeBase64!
					)
				).toBe("if(x)")
			}
		}
	})

	it("Theorem 1: subtracts only overlapping higher-priority tokens via & ~(...) and rejects overlap:true", () => {
		const T = tokens({
			If: /if/u,
			Else: /else/u,
			Num: /[0-9]+/u,
			Ident: /[a-z]+/u,
			Space: { pattern: /\s+/u, skip: true }
		})

		const g = grammar(T).define<{ stmt: unknown }>((b) => ({
			stmt: alt(seq(b.tok("If"), b.tok("Ident")), seq(b.tok("Else"), b.tok("Num")))
		}))
		const ir = buildCompiledIR(g)
		const res = emitLark(ir, "stmt", { dialect: "hadal-lark" })
		expect(res._tag).toBe("Ok")
		if (res._tag !== "Ok") return

		// `Ident` overlaps `If` and `Else`, NOT `Num`!
		expect(res.artifact.grammar).toContain("T_IDENT: /[a-z]+/ & ~(T_IF | T_ELSE)")
		expect(res.artifact.guarantees.priorityExact).toBe(true)

		// `openai-lark` supports the exact same `& ~(...)` subtraction!
		const oaiRes = emitLark(ir, "stmt", { dialect: "openai-lark" })
		expect(oaiRes._tag).toBe("Ok")
		if (oaiRes._tag === "Ok") {
			expect(oaiRes.artifact.grammar).toBe(res.artifact.grammar)
			expect(oaiRes.artifact.guarantees.priorityExact).toBe(true)
		}

		// Schrödinger `overlap: true` token that co-accepts -> UnsupportedOverlapToken
		const TOv = tokens({
			Async: { pattern: /async/u, overlap: true },
			Ident: /[a-z]+/u,
			Space: { pattern: /\s+/u, skip: true }
		})
		const gOv = grammar(TOv).define<{ root: unknown }>((b) => ({
			root: seq(b.tok("Async"), b.tok("Ident"))
		}))
		const ovRes = emitLark(buildCompiledIR(gOv), "root")
		expect(ovRes._tag).toBe("Err")
		if (ovRes._tag === "Err") {
			expect(ovRes.problems).toContainEqual({
				_tag: "UnsupportedOverlapToken",
				kind: "Async"
			})
		}
	})

	it("Theorem 2: detects gluing, inserts mandatory WS+ (including across nullable opt), and rejects unavoidable gluing", () => {
		const T = tokens({
			Return: /return/u,
			Ident: /[a-z]+/u,
			Semi: /;/u,
			Space: { pattern: /\s+/u, skip: true }
		})

		const g = grammar(T).define<{ stmt: unknown }>((b) => ({
			stmt: seq(b.tok("Return"), opt(b.tok("Ident")), b.tok("Semi"))
		}))
		const ir = buildCompiledIR(g)

		// 1. Default `"auto-separate"` inserts `ws_req` (WS+) and omits `%ignore`!
		const autoRes = emitLark(ir, "stmt", { dialect: "hadal-lark" })
		expect(autoRes._tag).toBe("Ok")
		if (autoRes._tag !== "Ok") return
		expect(autoRes.artifact.guarantees.gluingFree).toBe(true)
		expect(autoRes.artifact.guarantees.certifiedExact).toBe(true)
		expect(autoRes.artifact.grammar).not.toContain("%ignore")
		expect(autoRes.artifact.grammar).toContain("ws_opt: T_SPACE*")
		expect(autoRes.artifact.grammar).toContain("ws_req: T_SPACE+")
		expect(autoRes.artifact.warnings.some((w) => w._tag === "GluingSeparatorInserted")).toBe(true)

		if (HAS_HADAL_ORACLE) {
			const oracle = runHadalOracle(
				autoRes.artifact.grammar,
				["return x;", "return;", "  return   x ;  ", "returnx;"],
				true
			)
			expect(oracle.compiled).toBe(true)
			expect(oracle.results?.[0]?.accepted).toBe(true)
			expect(oracle.results?.[1]?.accepted).toBe(true)
			expect(oracle.results?.[2]?.accepted).toBe(true)
			// Glued `"returnx;"` is REJECTED by hadal!
			expect(oracle.results?.[3]?.accepted).toBe(false)
			// Both `"return x;"` and `"return;"` are UNAMBIGUOUS and evaluate via `tapeMap` to exact ASTs!
			const val0 = evalHdt1WithTapeMap(
				ir,
				autoRes.artifact.tapeMap,
				"return x;",
				oracle.results![0]!.tapeBase64!
			) as readonly [Token<string>, Token<string> | null, Token<string>]
			expect(val0[0].text).toBe("return")
			expect(val0[1]?.text).toBe("x")
			expect(val0[2].text).toBe(";")

			const val1 = evalHdt1WithTapeMap(
				ir,
				autoRes.artifact.tapeMap,
				"return;",
				oracle.results![1]!.tapeBase64!
			) as readonly [Token<string>, Token<string> | null, Token<string>]
			expect(val1[0].text).toBe("return")
			expect(val1[1]).toBeNull()
			expect(val1[2].text).toBe(";")
		}

		// 2. `gluingStrategy: "strict"` fails with `reason: "strict_mode"`
		const strictRes = emitLark(ir, "stmt", { dialect: "hadal-lark", gluingStrategy: "strict" })
		expect(strictRes._tag).toBe("Err")
		if (strictRes._tag === "Err") {
			expect(strictRes.problems[0]?._tag).toBe("TokenGluingUnavoidable")
			if (strictRes.problems[0]?._tag === "TokenGluingUnavoidable") {
				expect(strictRes.problems[0].reason).toBe("strict_mode")
			}
		}

		// 3. `gluingStrategy: "allow-unsafe"` emits `%ignore` with `gluingFree: false` + `UnsafeGluing`
		const unsafeRes = emitLark(ir, "stmt", {
			dialect: "hadal-lark",
			gluingStrategy: "allow-unsafe"
		})
		expect(unsafeRes._tag).toBe("Ok")
		if (unsafeRes._tag === "Ok") {
			expect(unsafeRes.artifact.guarantees.gluingFree).toBe(false)
			expect(unsafeRes.artifact.guarantees.certifiedExact).toBe(false)
			expect(unsafeRes.artifact.grammar).toContain("%ignore T_SPACE")
			expect(unsafeRes.artifact.warnings.some((w) => w._tag === "UnsafeGluing")).toBe(true)
		}

		// 4. Gluing with NO skip token -> `TokenGluingUnavoidable { reason: "no_skip_token" }`
		const TNoSkip = tokens({
			Plus: /\+/u,
			PlusPlus: /\+\+/u
		})
		const gNoSkip = grammar(TNoSkip).define<{ s: unknown }>((b) => ({
			s: seq(b.tok("Plus"), b.tok("Plus"))
		}))
		const noSkipRes = emitLark(buildCompiledIR(gNoSkip), "s")
		expect(noSkipRes._tag).toBe("Err")
		if (noSkipRes._tag === "Err") {
			expect(noSkipRes.problems[0]?._tag).toBe("TokenGluingUnavoidable")
			if (noSkipRes.problems[0]?._tag === "TokenGluingUnavoidable") {
				expect(noSkipRes.problems[0].reason).toBe("no_skip_token")
				expect(noSkipRes.problems[0].witness).toBe("++")
			}
		}

		// 5. Gluing where ONLY skip token glues -> `TokenGluingUnavoidable { reason: "skip_not_universal" }`
		const TBadSkip = tokens({
			Ident: /[a-z]+/u,
			UnderIdent: /[a-z]+_[a-z]+/u,
			BadSkip: { pattern: /_/u, skip: true }
		})
		const gBadSkip = grammar(TBadSkip).define<{ s: unknown }>((b) => ({
			s: seq(b.tok("Ident"), b.tok("Ident"))
		}))
		const badSkipRes = emitLark(buildCompiledIR(gBadSkip), "s")
		expect(badSkipRes._tag).toBe("Err")
		if (badSkipRes._tag === "Err") {
			expect(badSkipRes.problems[0]?._tag).toBe("TokenGluingUnavoidable")
			if (badSkipRes.problems[0]?._tag === "TokenGluingUnavoidable") {
				expect(badSkipRes.problems[0].reason).toBe("skip_not_universal")
			}
		}
	})

	it("Theorem 3: detects RollbackHazard on 12.foo (Num/Float/Dot/Ident) under openai-lark and clears under hadal-lark", () => {
		const T = tokens({
			Float: /[0-9]+\.[0-9]+/u,
			Num: /[0-9]+/u,
			Dot: /\./u,
			Ident: /[a-z]+/u,
			Space: { pattern: /\s+/u, skip: true }
		})

		const g = grammar(T).define<{ expr: string }>((b) => ({
			expr: alt(
				b.tok("Float").map((t) => t.text),
				b.tok("Num").map((t) => t.text),
				seq(b.ref("expr"), b.tok("Dot"), b.tok("Ident")).map(([e, , id]) => `${e}.${id.text}`)
			)
		}))
		const ir = buildCompiledIR(g)

		// Under `openai-lark` (warn): detects RollbackHazard with `trapToken: "Float"`!
		const warnRes = emitLark(ir, "expr", { dialect: "openai-lark" })
		expect(warnRes._tag).toBe("Ok")
		if (warnRes._tag === "Ok") {
			expect(warnRes.artifact.guarantees.rollbackFree).toBe(false)
			expect(warnRes.artifact.guarantees.certifiedExact).toBe(false)
			const hazard = warnRes.artifact.warnings.find((w) => w._tag === "RollbackHazard")
			expect(hazard).toBeDefined()
			if (hazard?._tag === "RollbackHazard") {
				expect(hazard.left).toBe("Num")
				expect(hazard.right).toBe("Dot")
				expect(hazard.trapToken).toBe("Float")
				expect(hazard.witness).toContain(".")
			}
		}

		// Under `openai-lark` (strict): fails with RollbackHazardError!
		const strictRes = emitLark(ir, "expr", {
			dialect: "openai-lark",
			rollbackStrategy: "strict"
		})
		expect(strictRes._tag).toBe("Err")
		if (strictRes._tag === "Err") {
			const err = strictRes.problems.find((p) => p._tag === "RollbackHazardError")
			expect(err).toBeDefined()
			if (err?._tag === "RollbackHazardError") {
				expect(err.trapToken).toBe("Float")
			}
		}

		// Under `hadal-lark`: bounded last-accept rollback => `rollbackFree: true`!
		const hadalRes = emitLark(ir, "expr", { dialect: "hadal-lark" })
		expect(hadalRes._tag).toBe("Ok")
		if (hadalRes._tag === "Ok") {
			expect(hadalRes.artifact.guarantees.rollbackFree).toBe(true)
			expect(hadalRes.artifact.guarantees.certifiedExact).toBe(true)
		}
	})
})

describe("T-LARK-BUDGETS — Pre-flight budget errors and >85% headroom warnings", () => {
	it("enforces maxBytes and maxDefinitions and emits BudgetHeadroomLow above 85%", () => {
		const T = tokens({
			A: /a+/u,
			B: /b+/u,
			C: /c+/u,
			Space: { pattern: /\s+/u, skip: true }
		})

		const g = grammar(T).define<{ root: unknown }>((b) => ({
			root: seq(b.tok("A"), b.tok("B"), many(b.tok("C")))
		}))
		const ir = buildCompiledIR(g)

		const baseline = emitLark(ir, "root", { dialect: "hadal-lark" })
		expect(baseline._tag).toBe("Ok")
		if (baseline._tag !== "Ok") return
		const usedBytes = baseline.artifact.stats.bytes
		const usedDefs = baseline.artifact.stats.rules + baseline.artifact.stats.terminals

		// Tight `maxBytes` triggers BudgetExceeded
		const tooBigBytes = emitLark(ir, "root", {
			dialect: "hadal-lark",
			maxBytes: 10,
			compact: false
		})
		expect(tooBigBytes._tag).toBe("Err")
		if (tooBigBytes._tag === "Err") {
			expect(tooBigBytes.problems).toContainEqual({
				_tag: "BudgetExceeded",
				metric: "bytes",
				used: usedBytes,
				limit: 10
			})
		}

		// `maxBytes` where used is ~90% triggers BudgetHeadroomLow (no error)
		const headroomLimit = Math.ceil(usedBytes / 0.9)
		const headroomBytes = emitLark(ir, "root", {
			dialect: "hadal-lark",
			maxBytes: headroomLimit,
			compact: false
		})
		expect(headroomBytes._tag).toBe("Ok")
		if (headroomBytes._tag === "Ok") {
			expect(headroomBytes.artifact.warnings).toContainEqual({
				_tag: "BudgetHeadroomLow",
				metric: "bytes",
				used: usedBytes,
				limit: headroomLimit
			})
		}

		// Tight `maxDefinitions` triggers BudgetExceeded
		const tooManyDefs = emitLark(ir, "root", {
			dialect: "hadal-lark",
			maxDefinitions: usedDefs - 1,
			compact: false
		})
		expect(tooManyDefs._tag).toBe("Err")
		if (tooManyDefs._tag === "Err") {
			expect(tooManyDefs.problems).toContainEqual({
				_tag: "BudgetExceeded",
				metric: "definitions",
				used: usedDefs,
				limit: usedDefs - 1
			})
		}

		// Headroom warning on definitions (`usedDefs > limit * 0.85`)
		const defHeadroomLimit = Math.ceil(usedDefs / 0.9)
		if (usedDefs > defHeadroomLimit * 0.85 && usedDefs <= defHeadroomLimit) {
			const defWarn = emitLark(ir, "root", {
				dialect: "hadal-lark",
				maxDefinitions: defHeadroomLimit,
				compact: false
			})
			expect(defWarn._tag).toBe("Ok")
			if (defWarn._tag === "Ok") {
				expect(defWarn.artifact.warnings).toContainEqual({
					_tag: "BudgetHeadroomLow",
					metric: "definitions",
					used: usedDefs,
					limit: defHeadroomLimit
				})
			}
		}
	})

	it("enforces hadal regexBytes (16,384) and lexemeStates (10,000) budgets", () => {
		// 1. Construct a > 16,384 byte non-class regex via alternation of distinct 20-char literals
		const alts: string[] = []
		for (let i = 0; i < 900; i += 1) {
			alts.push(`tok_${String(i).padStart(4, "0")}_abcdefghijk`)
		}
		const hugeRegex = new RegExp(alts.join("|"), "u")
		const TBigRegex = tokens({ Big: hugeRegex })
		const gBigRegex = grammar(TBigRegex).define<{ root: unknown }>((b) => ({
			root: b.tok("Big")
		}))
		const bigRegexRes = emitLark(buildCompiledIR(gBigRegex), "root", { dialect: "hadal-lark" })
		expect(bigRegexRes._tag).toBe("Err")
		if (bigRegexRes._tag === "Err") {
			const p = bigRegexRes.problems.find(
				(x) => x._tag === "BudgetExceeded" && x.metric === "regexBytes"
			)
			expect(p).toBeDefined()
			if (p?._tag === "BudgetExceeded") {
				expect(p.limit).toBe(16_384)
				expect(p.used).toBeGreaterThan(16_384)
			}
		}

		// 2. Construct a token with > 10,000 individual DFA states (`/(?:0|1)*1(?:0|1){13}/u` has 2^14 = 16,384 states)
		const TManyStates = tokens({
			Deep: /(?:0|1)*1(?:0|1){13}/u
		})
		const gManyStates = grammar(TManyStates).define<{ root: unknown }>((b) => ({
			root: b.tok("Deep")
		}))
		const manyStatesRes = emitLark(buildCompiledIR(gManyStates), "root", { dialect: "hadal-lark" })
		expect(manyStatesRes._tag).toBe("Err")
		if (manyStatesRes._tag === "Err") {
			const p = manyStatesRes.problems.find(
				(x) => x._tag === "BudgetExceeded" && x.metric === "lexemeStates"
			)
			expect(p).toBeDefined()
			if (p?._tag === "BudgetExceeded") {
				expect(p.limit).toBe(10_000)
				expect(p.used).toBeGreaterThan(10_000)
			}
		}

		// 3. Emit PotentialAmbiguity warning on rules with resolvers / EmptyAmbiguity
		const TAmb = tokens({ A: /a/u })
		const gAmb = grammar(TAmb).define<{ root: number }>(
			(b) => ({
				root: alt(
					succeed(1),
					succeed(2),
					b.tok("A").map(() => 3)
				)
			}),
			{
				resolve: {
					root: (cands) => cands[0]
				}
			}
		)
		const ambRes = emitLark(buildCompiledIR(gAmb), "root", { dialect: "hadal-lark" })
		expect(ambRes._tag).toBe("Ok")
		if (ambRes._tag === "Ok") {
			expect(ambRes.artifact.warnings).toContainEqual({
				_tag: "PotentialAmbiguity",
				rule: "root"
			})
		}
	})
})
