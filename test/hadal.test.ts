import { execFileSync } from "node:child_process"
import { existsSync } from "node:fs"
import { describe, expect, it } from "vitest"
import type { ExecutionTier } from "../src/compile/ir.ts"
import { buildCompiledIR } from "../src/compile/pipeline.ts"
import type { Compiled, LarkArtifact, LarkTapeMap } from "../src/compile/types.ts"
import { grammar } from "../src/grammar.ts"
import {
	type ConstrainedText,
	decodeConstrainedText,
	decodeFromTape,
	decodeJsonTrusted,
	decodeTrusted,
	HADAL_DERIVATION_HEADERS,
	type HadalResponseLike,
	toCustomTool,
	toJsonSchemaFormat
} from "../src/hadal/index.ts"
import { json } from "../src/json.ts"
import { emitLark } from "../src/lark/emit.ts"
import { seq } from "../src/parser.ts"
import type { ParseResult } from "../src/results.ts"
import { tokens } from "../src/tokens.ts"

import { resolveHadalOracleBin } from "./reference/hadal-oracle.ts"

const HADAL_ORACLE_PATH = resolveHadalOracleBin()
const HAS_HADAL_ORACLE = existsSync(HADAL_ORACLE_PATH)

/** Encodes a synthetic HDT1 binary derivation tape matching `hadal/src/grammar/tape.cc`. */
function encodeHdt1Tape(
	sha256Hex: string,
	unambiguous: boolean,
	events: readonly (readonly [number, number, number, number])[],
	magic = "HDT1"
): string {
	const buf = Buffer.alloc(44 + events.length * 16)
	buf.write(magic, 0, 4, "ascii")
	buf.writeUInt32LE(unambiguous ? 1 : 0, 4)
	Buffer.from(sha256Hex, "hex").copy(buf, 8, 0, 32)
	buf.writeUInt32LE(events.length, 40)
	for (let i = 0; i < events.length; i += 1) {
		const ev = events[i]
		if (ev === undefined) continue
		const off = 44 + i * 16
		buf.writeUInt32LE(ev[0] >>> 0, off)
		buf.writeUInt32LE(ev[1] >>> 0, off + 4)
		buf.writeUInt32LE(ev[2] >>> 0, off + 8)
		buf.writeUInt32LE(ev[3] >>> 0, off + 12)
	}
	return buf.toString("base64")
}

interface StubCallbacks<K extends string, Rules> {
	readonly tier: ExecutionTier
	readonly onParse: (entry: string, input: Uint8Array) => ParseResult<K, Rules[keyof Rules]>
	readonly onEvalTape: (
		entry: string,
		input: Uint8Array,
		tape: Uint32Array,
		tapeMap: LarkTapeMap
	) => ParseResult<K, Rules[keyof Rules]>
}

function createStubCompiled<K extends string, Rules>(
	tokSet: Compiled<K, Rules>["tokens"],
	cb: StubCallbacks<K, Rules>
): Compiled<K, Rules> {
	return {
		tokens: tokSet,
		parse(entry, input) {
			return cb.onParse(entry, input) as ParseResult<K, Rules[typeof entry]>
		},
		parseTokens() {
			throw new Error("not used")
		},
		recognize() {
			return true
		},
		recognizeTokens() {
			return true
		},
		parseRecovering() {
			throw new Error("not used")
		},
		parseCst() {
			throw new Error("not used")
		},
		parseRecoveringCst() {
			throw new Error("not used")
		},
		start() {
			throw new Error("not used")
		},
		openIncremental() {
			throw new Error("not used")
		},
		tierOf() {
			return cb.tier
		},
		certifyDeterministic() {
			return null
		},
		analyze() {
			return []
		},
		evalTape(entry, input, tape, tapeMap) {
			return cb.onEvalTape(entry, input, tape, tapeMap) as ParseResult<K, Rules[typeof entry]>
		},
		toLark() {
			throw new Error("not used")
		}
	}
}

describe("T-JSON-BYPASS & T-HADAL — OpenAI / hadal payload builders & 4-tier extraction", () => {
	const T = tokens({
		Num: /[0-9]+/u,
		Plus: /\+/u,
		Space: { pattern: /\s+/u, skip: true }
	})

	interface AddRules {
		add: number
	}

	const addGrammar = grammar(T).define<AddRules>((b) => ({
		add: seq(b.tok("Num"), b.tok("Plus"), b.tok("Num")).map(
			([a, , c]) => Number(a.text) + Number(c.text)
		)
	}))
	const addIr = buildCompiledIR(addGrammar)

	function getAddArtifact(): LarkArtifact<"Num" | "Plus", number> {
		const res = emitLark<"Num" | "Plus", number>(addIr, "add", { dialect: "hadal" })
		if (res._tag !== "Ok") throw new Error("expected Ok")
		return res.artifact
	}

	it("builds HADAL_DERIVATION_HEADERS, toCustomTool, and toJsonSchemaFormat payloads", () => {
		expect(HADAL_DERIVATION_HEADERS).toEqual({ "X-Hadal-Derivation": "1" })

		const artifact = getAddArtifact()
		const tool = toCustomTool("calc_add", "Adds two numbers", artifact)
		expect(tool).toEqual({
			type: "custom",
			name: "calc_add",
			description: "Adds two numbers",
			format: {
				type: "grammar",
				syntax: "lark",
				definition: artifact.grammar
			}
		})

		const PlanSchema = json.object(
			{
				steps: json.array(
					json.object({
						action: json.union(json.literal("search"), json.literal("edit")),
						target: json.string({ minLength: 1 })
					})
				),
				note: json.string()
			},
			{ optional: ["note"] }
		)

		const fmt = toJsonSchemaFormat("plan", PlanSchema)
		expect(fmt).toEqual({
			type: "json_schema",
			name: "plan",
			strict: true,
			schema: {
				type: "object",
				properties: {
					steps: {
						type: "array",
						items: {
							type: "object",
							properties: {
								action: { anyOf: [{ const: "search" }, { const: "edit" }] },
								target: { type: "string", minLength: 1 }
							},
							required: ["action", "target"],
							additionalProperties: false
						}
					},
					note: { type: "string" }
				},
				required: ["steps"],
				additionalProperties: false
			}
		})
	})

	it("Tier 0A decodeConstrainedText verifies completion + certifiedExact and brands text", () => {
		const artifact = getAddArtifact()
		const okResp: HadalResponseLike = {
			status: "completed",
			output: [{ type: "custom_tool_call", call_id: "c1", name: "calc_add", input: "1 + 2" }]
		}

		const ok = decodeConstrainedText(artifact, "calc_add", okResp)
		expect(ok._tag).toBe("Ok")
		if (ok._tag === "Ok") {
			expect(ok.tier).toBe("zero-parse-text")
			const branded: ConstrainedText<string> = ok.value
			expect(branded).toBe("1 + 2")
		}

		// Rejects incomplete response with partial rawText
		const incomplete = decodeConstrainedText(artifact, "calc_add", {
			status: "incomplete",
			incomplete_details: { reason: "max_output_tokens" },
			output: [{ type: "custom_tool_call", call_id: "c1", name: "calc_add", input: "1 +" }]
		})
		expect(incomplete).toEqual({
			_tag: "Err",
			error: { _tag: "IncompleteResponse", reason: "max_output_tokens", rawText: "1 +" }
		})

		// Rejects failed / in_progress
		expect(decodeConstrainedText(artifact, "calc_add", { status: "failed", output: [] })).toEqual({
			_tag: "Err",
			error: { _tag: "FailedResponse" }
		})
		expect(
			decodeConstrainedText(artifact, "calc_add", { status: "in_progress", output: [] })
		).toEqual({ _tag: "Err", error: { _tag: "FailedResponse" } })

		// Rejects missing tool output
		expect(decodeConstrainedText(artifact, "other_tool", okResp)).toEqual({
			_tag: "Err",
			error: { _tag: "MissingOutput", toolName: "other_tool" }
		})

		// Rejects uncertified grammar
		const uncertifiedArtifact: LarkArtifact<"Num" | "Plus", number> = {
			...artifact,
			guarantees: { ...artifact.guarantees, certifiedExact: false, gluingFree: false }
		}
		const uncert = decodeConstrainedText(uncertifiedArtifact, "calc_add", okResp)
		expect(uncert._tag).toBe("Err")
		if (uncert._tag === "Err") {
			expect(uncert.error._tag).toBe("UncertifiedGrammar")
		}
	})

	it("Tier 0B decodeJsonTrusted extracts message/tool JSON via JSON.parse and rejects incomplete/malformed payloads", () => {
		const Schema = json.object({
			ok: json.boolean(),
			value: json.integer()
		})

		// 1. From message `output_text`
		const msgRes = decodeJsonTrusted(Schema, {
			status: "completed",
			output: [
				{
					type: "message",
					content: [{ type: "output_text", text: '{"ok":true,"value":42}' }]
				}
			]
		})
		expect(msgRes).toEqual({
			_tag: "Ok",
			value: { ok: true, value: 42 },
			tier: "zero-parse-json"
		})

		// 2. From `function_call.arguments` with `toolName`
		const fnRes = decodeJsonTrusted(
			Schema,
			{
				status: "completed",
				output: [
					{
						type: "function_call",
						call_id: "fc1",
						name: "emit_result",
						arguments: '{"ok":false,"value":7}'
					}
				]
			},
			{ toolName: "emit_result" }
		)
		expect(fnRes).toEqual({
			_tag: "Ok",
			value: { ok: false, value: 7 },
			tier: "zero-parse-json"
		})

		// 3. From `custom_tool_call.input` with `toolName`
		const customRes = decodeJsonTrusted(
			Schema,
			{
				status: "completed",
				output: [
					{
						type: "custom_tool_call",
						call_id: "ct1",
						name: "json_tool",
						input: '{"ok":true,"value":9}'
					}
				]
			},
			{ toolName: "json_tool" }
		)
		expect(customRes).toEqual({
			_tag: "Ok",
			value: { ok: true, value: 9 },
			tier: "zero-parse-json"
		})

		// 4. NEVER casts when `status: "incomplete"`!
		const incRes = decodeJsonTrusted(Schema, {
			status: "incomplete",
			incomplete_details: { reason: "max_output_tokens" },
			output: [
				{
					type: "message",
					content: [{ type: "output_text", text: '{"ok":true,"val' }]
				}
			]
		})
		expect(incRes).toEqual({
			_tag: "Err",
			error: {
				_tag: "IncompleteResponse",
				reason: "max_output_tokens",
				rawText: '{"ok":true,"val'
			}
		})

		// 5. Rejects malformed JSON
		const badJson = decodeJsonTrusted(Schema, {
			status: "completed",
			output: [
				{
					type: "message",
					content: [{ type: "output_text", text: "{not valid json" }]
				}
			]
		})
		expect(badJson._tag).toBe("Err")
		if (badJson._tag === "Err") {
			expect(badJson.error._tag).toBe("InvalidJsonPayload")
		}

		// 6. Rejects missing output
		expect(decodeJsonTrusted(Schema, { status: "completed", output: [] })).toEqual({
			_tag: "Err",
			error: { _tag: "MissingOutput" }
		})
	})

	it("Tier 0C decodeFromTape validates HDT1 magic/sha256, dispatches evalTape, and falls back on absent or ambiguous tapes", () => {
		const artifact = getAddArtifact()
		const response: HadalResponseLike = {
			status: "completed",
			output: [{ type: "custom_tool_call", call_id: "c1", name: "calc_add", input: "10 + 32" }]
		}

		let parseCalls = 0
		let tapeCalls = 0
		let seenEvents: Uint32Array | null = null
		let seenBytes: Uint8Array | null = null

		const stub = createStubCompiled<"Num" | "Plus", AddRules>(T, {
			tier: "LL1_CLEAN",
			onParse(_entry, input) {
				parseCalls += 1
				const txt = Buffer.from(input).toString("utf8")
				const [a, b] = txt.split("+").map((s) => Number(s.trim()))
				return {
					_tag: "Parsed",
					value: (a ?? 0) + (b ?? 0),
					span: { start: 0, end: input.length }
				}
			},
			onEvalTape(_entry, input, tape, tapeMap) {
				tapeCalls += 1
				seenEvents = tape
				seenBytes = input
				expect(tapeMap).toBe(artifact.tapeMap)
				return {
					_tag: "Parsed",
					value: 42,
					span: { start: 0, end: input.length }
				}
			}
		})

		// 1. Valid unambiguous HDT1 tape -> zero-parse-tape!
		const validTape = encodeHdt1Tape(artifact.sha256, true, [
			[0, 0, 0, 2],
			[1, 0, 3, 4],
			[0, 0, 5, 7],
			[0x8000_0001, 0, 0, 7]
		])
		const okTape = decodeFromTape(stub, artifact, "calc_add", response, validTape)
		expect(okTape).toEqual({ _tag: "Ok", value: 42, tier: "zero-parse-tape" })
		expect(tapeCalls).toBe(1)
		expect(parseCalls).toBe(0)
		expect(seenEvents).toEqual(
			new Uint32Array([0, 0, 0, 2, 1, 0, 3, 4, 0, 0, 5, 7, 0x8000_0001, 0, 0, 7])
		)
		expect(seenBytes !== null ? Buffer.from(seenBytes).toString("utf8") : "").toBe("10 + 32")

		// 2. Cryptographic SHA-256 mismatch -> rejected with InvalidTape("sha256_mismatch")!
		const wrongSha = "00".repeat(32)
		const badShaTape = encodeHdt1Tape(wrongSha, true, [[0, 0, 0, 2]])
		expect(decodeFromTape(stub, artifact, "calc_add", response, badShaTape)).toEqual({
			_tag: "Err",
			error: { _tag: "InvalidTape", reason: "sha256_mismatch" }
		})

		// 3. Bad magic -> rejected with InvalidTape("bad_magic")!
		const badMagicTape = encodeHdt1Tape(artifact.sha256, true, [], "BAD1")
		expect(decodeFromTape(stub, artifact, "calc_add", response, badMagicTape)).toEqual({
			_tag: "Err",
			error: { _tag: "InvalidTape", reason: "bad_magic" }
		})

		// 4. Truncated header / payload -> rejected with InvalidTape("truncated")!
		const shortHeader = Buffer.from("HDT1short", "ascii").toString("base64")
		expect(decodeFromTape(stub, artifact, "calc_add", response, shortHeader)).toEqual({
			_tag: "Err",
			error: { _tag: "InvalidTape", reason: "truncated" }
		})
		const truncatedPayloadBuf = Buffer.from(validTape, "base64").subarray(0, 44 + 8)
		expect(
			decodeFromTape(stub, artifact, "calc_add", response, truncatedPayloadBuf.toString("base64"))
		).toEqual({
			_tag: "Err",
			error: { _tag: "InvalidTape", reason: "truncated" }
		})

		// 5. Ambiguous tape (`flags & 1 === 0`, valid sha256) -> transparent fallback to Tier 1 `decodeTrusted`!
		const ambigTape = encodeHdt1Tape(artifact.sha256, false, [])
		const ambigRes = decodeFromTape(stub, artifact, "calc_add", response, ambigTape)
		expect(ambigRes).toEqual({ _tag: "Ok", value: 42, tier: "fast-ll1-pratt" })
		expect(parseCalls).toBe(1)
		expect(tapeCalls).toBe(1)

		// 6. Absent tape (`undefined` / `null`) -> transparent fallback to Tier 1 `decodeTrusted`!
		const noTapeRes = decodeFromTape(stub, artifact, "calc_add", response, null)
		expect(noTapeRes).toEqual({ _tag: "Ok", value: 42, tier: "fast-ll1-pratt" })
		expect(parseCalls).toBe(2)

		// 7. Live hadal oracle HDT1 tape verified end-to-end through `decodeFromTape`!
		if (HAS_HADAL_ORACLE) {
			const req = `${JSON.stringify({ lark: artifact.grammar, inputs: ["10 + 32"], tape: true })}\n`
			const stdout = execFileSync(HADAL_ORACLE_PATH, [], { input: req, encoding: "utf8" })
			const oracle = JSON.parse(stdout.trim()) as {
				readonly compiled: boolean
				readonly results: readonly { readonly accepted: boolean; readonly tapeBase64?: string }[]
			}
			expect(oracle.compiled).toBe(true)
			const liveTape = oracle.results[0]?.tapeBase64
			expect(liveTape).toBeDefined()
			const liveRes = decodeFromTape(stub, artifact, "calc_add", response, liveTape)
			expect(liveRes).toEqual({ _tag: "Ok", value: 42, tier: "zero-parse-tape" })
			expect(tapeCalls).toBe(2)
		}
	})

	it("Tier 1 decodeTrusted reports fast-ll1-pratt vs gll and propagates ParseFailed cleanly", () => {
		const artifact = getAddArtifact()
		const response: HadalResponseLike = {
			status: "completed",
			output: [{ type: "custom_tool_call", call_id: "c1", name: "calc_add", input: "3 + 4" }]
		}

		const fastStub = createStubCompiled<"Num" | "Plus", AddRules>(T, {
			tier: "PRATT_CLEAN",
			onParse() {
				return { _tag: "Parsed", value: 7, span: { start: 0, end: 5 } }
			},
			onEvalTape() {
				throw new Error("not used")
			}
		})
		expect(decodeTrusted(fastStub, artifact, "calc_add", response)).toEqual({
			_tag: "Ok",
			value: 7,
			tier: "fast-ll1-pratt"
		})

		const gllStub = createStubCompiled<"Num" | "Plus", AddRules>(T, {
			tier: "GENERAL",
			onParse() {
				return { _tag: "Parsed", value: 7, span: { start: 0, end: 5 } }
			},
			onEvalTape() {
				throw new Error("not used")
			}
		})
		expect(decodeTrusted(gllStub, artifact, "calc_add", response)).toEqual({
			_tag: "Ok",
			value: 7,
			tier: "gll"
		})

		const ambigStub = createStubCompiled<"Num" | "Plus", AddRules>(T, {
			tier: "GENERAL",
			onParse() {
				return {
					_tag: "Ambiguous",
					ambiguity: { rule: "add", span: { start: 0, end: 5 }, reason: "no_resolver" }
				}
			},
			onEvalTape() {
				throw new Error("not used")
			}
		})
		expect(decodeTrusted(ambigStub, artifact, "calc_add", response)).toEqual({
			_tag: "Err",
			error: {
				_tag: "ParseFailed",
				result: {
					_tag: "Ambiguous",
					ambiguity: { rule: "add", span: { start: 0, end: 5 }, reason: "no_resolver" }
				}
			}
		})
	})
})
