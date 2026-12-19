import { execFileSync } from "node:child_process"
import { createHash } from "node:crypto"
import { readFileSync } from "node:fs"
import * as fc from "fast-check"
import { expect, it } from "vitest"
import {
	alt,
	between,
	branches,
	compile,
	grammar,
	many,
	many1,
	opt,
	prec,
	sepBy,
	seq,
	tokens,
	type ByteGrammar
} from "../src/index.ts"

type Exported = {
	toByteGrammar(): ByteGrammar
	recognize(input: string): boolean
}

function arithmetic() {
	const t = tokens({
		INT: /[0-9]+/u,
		PLUS: /\+/u,
		STAR: /\*/u,
		LPAREN: /\(/u,
		RPAREN: /\)/u,
		WS: { pattern: /[ \t\n\r]+/u, skip: true }
	})
	return compile(
		grammar(t).define<{ expr: number }>((g) => ({
			expr: branches(
				prec.left(
					1,
					seq(g.ref("expr"), g.tok("PLUS"), g.ref("expr")).map(([l, , r]) => l + r)
				),
				prec.left(
					2,
					seq(g.ref("expr"), g.tok("STAR"), g.ref("expr")).map(([l, , r]) => l * r)
				),
				g.tok("INT").map((token) => Number(token.text)),
				seq(g.tok("LPAREN"), g.ref("expr"), g.tok("RPAREN")).map(([, x]) => x)
			)
		})),
		"expr"
	)
}

function lexical() {
	const t = tokens({
		Return: /return/u,
		Ident: /[a-z]+/u,
		Num: /[0-9]+/u,
		Float: /[0-9]+\.[0-9]+/u,
		Dot: /\./u,
		Inc: /\+\+/u,
		Plus: /\+/u,
		Spaces: { pattern: /[ ]+/u, skip: true }
	})
	return compile(
		grammar(t).define<{ body: string }>((g) => ({
			body: alt(
				seq(g.tok("Return"), g.tok("Ident")).map(([, id]) => id.text),
				seq(g.tok("Num"), g.tok("Dot"), g.tok("Ident")).map(([num]) => num.text),
				seq(g.tok("Plus"), g.tok("Plus")).map(() => "+ +")
			)
		})),
		"body"
	)
}

function guarded() {
	const t = tokens({ A: /a/u, B: /b/u, C: /c/u, Skip: { pattern: / +/u, skip: true } })
	return compile(
		grammar(t).define<{ word: string }>((g) => ({
			word: seq(g.notFollowedBy(g.tok("A"), "B"), opt(alt(g.tok("B"), g.tok("C")))).map(
				([a, tail]) => a.text + (tail?.text ?? "")
			)
		})),
		"word"
	)
}

function finite() {
	const t = tokens({ A: /a/u, B: /b/u, Cat: /猫/u })
	return compile(
		grammar(t).define<{ word: string }>((g) => ({
			word: seq(opt(g.tok("A")), alt(g.tok("B"), g.tok("Cat"))).map(
				([a, b]) => (a?.text ?? "") + b.text
			)
		})),
		"word"
	)
}

it("exports deterministic native-compatible TCB1 for a recursive precedence grammar", () => {
	const expr = arithmetic()
	const { id, bytes } = expr.toByteGrammar()
	expect(Buffer.from(bytes)).toEqual(readFileSync(new URL("./fixtures/expr.tcb1", import.meta.url)))
	expect(expr.parse("2 + (3 + 4) * 5")).toMatchObject({ value: 37 })
	expect(createHash("sha256").update(bytes).digest("hex")).toBe(id)
	const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength)
	const count = (offset: number) => view.getUint32(offset, true)
	expect(count(0)).toBe(0x31424354)
	expect(bytes.byteLength).toBe(20 + 4 * (count(4) + count(8) + count(12)) + 32 * count(16))
	expect(arithmetic().toByteGrammar()).toEqual({ id, bytes })
})

it("rejects an empty longest-match language without inserting a separator", () => {
	const t = tokens({ ID: /[a-z]+/u })
	const entry = compile(
		grammar(t).define<{ x: string }>((g) => ({ x: seq(g.tok("ID"), g.tok("ID")).map(() => "") })),
		"x"
	)
	expect(() => entry.toByteGrammar()).toThrow(/empty/u)
})

const oracle = process.env["HADAL_GRAMMAR_ORACLE"]

function run(entry: Exported, inputs: string[]) {
	const { bytes, id } = entry.toByteGrammar()
	const request = { typecomb_hex: Buffer.from(bytes).toString("hex"), inputs }
	const raw = execFileSync(oracle!, [], {
		input: JSON.stringify(request) + "\n",
		encoding: "utf8",
		timeout: 30000
	})
	const reply = JSON.parse(raw) as {
		compiled: boolean
		sha256: string
		results: { accepted: boolean; next: number[] }[]
	}
	expect(reply, raw.slice(0, 160)).toMatchObject({ compiled: true, sha256: id })
	expect(reply.results.length).toBe(inputs.length)
	for (const [i, input] of inputs.entries()) {
		const result = reply.results[i]!
		expect(result.accepted, input).toBe(entry.recognize(input))
		expect(result.next.includes(256), input).toBe(result.accepted)
	}
	return reply.results
}

it.runIf(oracle)(
	"compares real Hadal acceptance, lexical rollback and precedence with the Wasm parser",
	() => {
		run(lexical(), [
			"",
			"return",
			"return a",
			"returnx",
			"return return",
			"returnx x",
			"12.foo",
			"12.3foo",
			"12.3",
			"++",
			"+ +",
			" + + "
		])
		const guardedResults = run(guarded(), ["a", "a  ", "ab", "a b", "ac", "a c", " a c "])
		expect(guardedResults.map((r) => r.accepted)).toEqual([
			true,
			true,
			false,
			false,
			true,
			true,
			true
		])
		expect(guardedResults[1]!.next).toEqual([32, 99, 256])
		const inputs = ["2*(2+4)", "()", "1+23+4", "1 2", "( 1 ) ", "12+", "  ", ""]
		let layer = [""]
		for (let i = 0; i < 4; i++) {
			layer = layer.flatMap((s) => ["1", "+", "*", "(", ")"].map((c) => s + c))
			inputs.push(...layer)
		}
		run(arithmetic(), inputs)
	}
)

it.runIf(oracle)("checks global scanner decisions against independent text languages", () => {
	const part = fc.constantFrom("return", "x", "1", "23", ".", "+", " ", "  ", "foo", "returnx")
	const examples = fc.sample(fc.array(part, { minLength: 1, maxLength: 5 }), {
		seed: 123455,
		numRuns: 300
	})
	const inputs = [
		...new Set(
			examples.flatMap((parts) => {
				const text = parts.join("")
				return [text, "return " + text, "12." + text, "+" + text + "+"]
			})
		)
	]
	const results = run(lexical(), inputs)
	const expected = /^ *(?:(?:return +|[0-9]+ *\. *)(?!return *$)[a-z]+|\+ +\+) *$/u
	for (const [i, input] of inputs.entries())
		expect(results[i]!.accepted, input).toBe(expected.test(input))

	const prefixes = [""]
	let layer = [""]
	for (let length = 1; length <= 4; length++) {
		layer = layer.flatMap((prefix) => [" ", "a", "b", "c", "x"].map((c) => prefix + c))
		prefixes.push(...layer)
	}
	const actual = run(guarded(), prefixes)
	for (const [i, input] of prefixes.entries()) {
		const legal = /^ *$/u.test(input)
			? [32, 97]
			: /^ *a *$/u.test(input)
				? [32, 99, 256]
				: /^ *a *c *$/u.test(input)
					? [32, 256]
					: []
		expect(actual[i]!.next, JSON.stringify(input)).toEqual(legal)
	}
})

it.runIf(oracle)("checks every legal next byte and EOS for a finite UTF-8 language", () => {
	const words = ["b", "ab", "猫", "a猫"]
	const probes = ["", "a", "ab", "a猫", "b", "猫", "aa", "ba", "x"]
	const results = run(finite(), probes)
	for (const [i, input] of probes.entries()) {
		const legal = words
			.filter((w) => w.startsWith(input))
			.map((w) => Buffer.from(w.slice(input.length))[0] ?? 256)
		expect(results[i]!.next).toEqual([...new Set(legal)].toSorted((a, b) => a - b))
	}
})

it("keeps large flat sequences stack safe during export", () => {
	const entry = compile(
		grammar(tokens({ A: /a/u })).define<{ body: string }>((g) => ({
			body: seq(g.tok("A"), ...Array.from({ length: 32767 }, () => g.tok("A"))).map(() => "ok")
		})),
		"body"
	)
	const { bytes } = entry.toByteGrammar()
	expect(new DataView(bytes.buffer, bytes.byteOffset).getUint32(12, true)).toBeGreaterThanOrEqual(
		32768
	)
})

const codeFunction = (i: number) =>
	`fn calc${i}(x,y) { // compute\n let t = x * (y + 2); return t - 1; }\n`

it("exports long productions with keyword priority, whitespace and line comments", () => {
	const code = grammar(
		tokens({
			Fn: /fn/u,
			Let: /let/u,
			Return: /return/u,
			Name: /[a-zA-Z_][a-zA-Z0-9_]*/u,
			Num: /[0-9]+/u,
			LP: /\(/u,
			RP: /\)/u,
			LC: /\{/u,
			RC: /\}/u,
			Sep: /,/u,
			Eq: /=/u,
			End: /;/u,
			Op: /[+*-]/u,
			Comment: { pattern: /\/\/[^\n]*/u, skip: true },
			space: { pattern: /[ \t\r\n]+/u, skip: true }
		})
	).define<{ program: number; fn: unknown; assign: unknown; expr: unknown; atom: unknown }>(
		(g) => ({
			program: many1(g.ref("fn")).map((list) => list.length),
			fn: seq(
				g.tok("Fn"),
				g.tok("Name"),
				between(g.tok("LP"), sepBy(g.tok("Name"), g.tok("Sep")), g.tok("RP")),
				g.tok("LC"),
				many(g.ref("assign")),
				g.tok("Return"),
				g.ref("expr"),
				g.tok("End"),
				g.tok("RC")
			),
			assign: seq(g.tok("Let"), g.tok("Name"), g.tok("Eq"), g.ref("expr"), g.tok("End")),
			expr: seq(g.ref("atom"), many(seq(g.tok("Op"), g.ref("atom")))),
			atom: alt(g.tok("Name"), g.tok("Num"), between(g.tok("LP"), g.ref("expr"), g.tok("RP")))
		})
	)

	const entry = compile(code, "program")
	const { bytes } = entry.toByteGrammar()
	const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength)
	expect(view.getUint32(8, true) + view.getUint32(12, true)).toBeLessThanOrEqual(400000)
	const source = Array.from({ length: 1000 }, (_, i) => codeFunction(i)).join("")
	expect(entry.parse(source)).toMatchObject({ _tag: "Parsed", value: 1000 })
	const valid = [
		codeFunction(1),
		codeFunction(1) + codeFunction(2),
		"fn// comment\nf() {return 1;}"
	]
	const invalid = [
		"fnx calc() { return 1; }",
		"fn x() { return; }",
		"fn f(a) { let x = 1 return x; }"
	]
	for (const input of invalid) expect(entry.recognize(input)).toBe(false)
	if (oracle) {
		const results = run(entry, [...valid, ...invalid])
		expect(results.map((r) => r.accepted)).toEqual([true, true, true, false, false, false])
	}
})
