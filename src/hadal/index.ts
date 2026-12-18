import type {
	Compiled,
	CompiledEntry,
	LarkArtifact,
	LarkDialect,
	LarkGuarantees
} from "../compile.ts"
import { assertNever } from "../errors.ts"
import { decodeHdt1Header, extractHdt1Text, HDT1_HEADER_BYTES } from "../eval/tape.ts"
import {
	brandConstrainedText,
	recoverKind,
	recoverTrustedJson,
	recoverValue
} from "../internal/erased.ts"
import { type JsonParser, toJsonSchema } from "../json.ts"
import type { ParseResult } from "../results.ts"

export interface HadalResponseLike {
	readonly status: "completed" | "incomplete" | "failed" | "in_progress"
	readonly incomplete_details?: { readonly reason?: string | null } | null
	readonly output: readonly (
		| {
				readonly type: "custom_tool_call"
				readonly call_id: string
				readonly name: string
				readonly input: string
		  }
		| {
				readonly type: "function_call"
				readonly call_id?: string
				readonly name: string
				readonly arguments: string
		  }
		| {
				readonly type: "message"
				readonly content: readonly { readonly type: string; readonly text?: string }[]
		  }
		| { readonly type: string }
	)[]
}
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
	| {
			readonly _tag: "Ok"
			readonly value: T
			readonly tier:
				| "zero-parse-text"
				| "zero-parse-json"
				| "zero-parse-tape"
				| "fast-ll1-pratt"
				| "gll"
	  }
	| { readonly _tag: "Err"; readonly error: DecodeError<K> }

type OutputItem = HadalResponseLike["output"][number]
const isTool = (
	x: OutputItem
): x is {
	readonly type: "custom_tool_call"
	readonly call_id: string
	readonly name: string
	readonly input: string
} =>
	x.type === "custom_tool_call" &&
	"name" in x &&
	typeof x.name === "string" &&
	"input" in x &&
	typeof x.input === "string"
const isFnCall = (
	x: OutputItem
): x is { readonly type: "function_call"; readonly name: string; readonly arguments: string } =>
	x.type === "function_call" &&
	"name" in x &&
	typeof x.name === "string" &&
	"arguments" in x &&
	typeof x.arguments === "string"
const isMsg = (
	x: OutputItem
): x is {
	readonly type: "message"
	readonly content: readonly { readonly type: string; readonly text?: string }[]
} => x.type === "message" && "content" in x && Array.isArray(x.content)

function findToolInput(res: HadalResponseLike, name: string): string | null {
	for (const item of res.output) if (isTool(item) && item.name === name) return item.input
	return null
}

function findJsonText(res: HadalResponseLike, toolName?: string): string | null {
	if (toolName !== undefined) {
		for (const item of res.output) {
			if (isTool(item) && item.name === toolName) return item.input
			if (isFnCall(item) && item.name === toolName) return item.arguments
		}
		return null
	}
	for (const item of res.output) {
		if (!isMsg(item)) continue
		for (const p of item.content)
			if (p.type === "output_text" && typeof p.text === "string") return p.text
	}
	for (const item of res.output) {
		if (isFnCall(item)) return item.arguments
		if (isTool(item)) return item.input
	}
	return null
}

function checkStatus<K extends string>(
	res: HadalResponseLike,
	fallback: () => string
): DecodeError<K> | null {
	if (res.status === "completed") return null
	if (res.status === "incomplete") {
		return {
			_tag: "IncompleteResponse",
			reason: res.incomplete_details?.reason ?? "incomplete",
			rawText: fallback()
		}
	}
	if (res.status === "failed" || res.status === "in_progress") return { _tag: "FailedResponse" }
	return assertNever(res.status)
}

function checkedToolInput<K extends string, T>(
	artifact: LarkArtifact<K, T>,
	expectedDialect: LarkDialect,
	toolName: string,
	response: HadalResponseLike
):
	| { readonly ok: true; readonly raw: string }
	| { readonly ok: false; readonly error: DecodeError<K> } {
	const err = checkStatus<K>(response, () => findToolInput(response, toolName) ?? "")
	if (err !== null) return { ok: false, error: err }
	if (artifact.dialect !== expectedDialect) {
		return {
			ok: false,
			error: { _tag: "WrongDialect", expected: expectedDialect, actual: artifact.dialect }
		}
	}
	const raw = findToolInput(response, toolName)
	return raw === null
		? { ok: false, error: { _tag: "MissingOutput", toolName } }
		: { ok: true, raw }
}

function wrapParsed<K extends string, T>(
	handle: CompiledEntry<K, T, string>,
	res: ParseResult<K, T>,
	tapeTier?: "zero-parse-tape"
): DecodeResult<K, T> {
	if (res._tag === "Parsed") {
		return {
			_tag: "Ok",
			value: res.value,
			tier: tapeTier ?? (handle.tier === "Tier1_Gll" ? "gll" : "fast-ll1-pratt")
		}
	}
	return {
		_tag: "Err",
		error: {
			_tag: "ParseFailed",
			result:
				res._tag === "Rejected"
					? { _tag: "Rejected", error: res.error }
					: { _tag: "Ambiguous", ambiguity: res.ambiguity }
		}
	}
}

function decodeBase64(b64: string): Uint8Array {
	if (typeof Buffer !== "undefined") {
		const buf = Buffer.from(b64, "base64")
		return new Uint8Array(buf.buffer, buf.byteOffset, buf.byteLength)
	}
	return Uint8Array.from(atob(b64), (c) => c.charCodeAt(0))
}

function resolveEntry<K extends string, T>(
	compiled: Compiled<K, unknown, string> | CompiledEntry<K, T, string>,
	entry: string
): CompiledEntry<K, T, string> {
	return "tier" in compiled && "specBytes" in compiled
		? compiled
		: recoverValue<CompiledEntry<K, T, string>>(compiled.entry(recoverKind<never>(entry)))
}

/** Builds an OpenAI / `hadal` custom tool carrying a certified `"openai-lark"` or `"hadal-lark"` grammar. */
export const toCustomTool = <K extends string, T>(
	name: string,
	description: string,
	artifact: LarkArtifact<K, T>
): {
	readonly type: "custom"
	readonly name: string
	readonly description: string
	readonly format: {
		readonly type: "grammar"
		readonly syntax: "lark" | "hadal-lark"
		readonly definition: string
	}
} => ({
	type: "custom",
	name,
	description,
	format: {
		type: "grammar",
		syntax: artifact.dialect === "hadal-lark" ? "hadal-lark" : "lark",
		definition: artifact.grammar
	}
})

/** Builds an OpenAI / `hadal` strict `json_schema` response format from a `JsonParser<T>`. */
export const toJsonSchemaFormat = <T>(
	name: string,
	schema: JsonParser<T>
): {
	readonly type: "json_schema"
	readonly name: string
	readonly strict: true
	readonly schema: Readonly<Record<string, unknown>>
} => ({
	type: "json_schema",
	name,
	strict: true,
	schema: toJsonSchema(schema._jsonSchema)
})

/** TIER 0A — Zero-parse branded text extraction for certified `"openai-lark"` responses. */
export function decodeConstrainedText<K extends string, T>(
	artifact: LarkArtifact<K, T>,
	toolName: string,
	response: HadalResponseLike
): DecodeResult<K, ConstrainedText<string>> {
	const check = checkedToolInput(artifact, "openai-lark", toolName, response)
	if (!check.ok) return { _tag: "Err", error: check.error }
	if (!artifact.guarantees.certifiedExact) {
		return { _tag: "Err", error: { _tag: "UncertifiedGrammar", guarantees: artifact.guarantees } }
	}
	return { _tag: "Ok", value: brandConstrainedText<string>(check.raw), tier: "zero-parse-text" }
}

/** TIER 0B — Zero-parser native `JSON.parse` bypass for strict `json_schema` responses. */
export function decodeJsonTrusted<T>(
	schema: JsonParser<T>,
	response: HadalResponseLike,
	options?: { readonly toolName?: string }
): DecodeResult<never, T> {
	void schema
	const toolName = options?.toolName
	const err = checkStatus<never>(response, () => findJsonText(response, toolName) ?? "")
	if (err !== null) return { _tag: "Err", error: err }
	const raw = findJsonText(response, toolName)
	if (raw === null) {
		return {
			_tag: "Err",
			error:
				toolName !== undefined ? { _tag: "MissingOutput", toolName } : { _tag: "MissingOutput" }
		}
	}
	try {
		return { _tag: "Ok", value: recoverTrustedJson<T>(JSON.parse(raw)), tier: "zero-parse-json" }
	} catch (e) {
		return {
			_tag: "Err",
			error: { _tag: "InvalidJsonPayload", message: e instanceof Error ? e.message : String(e) }
		}
	}
}

/** TIER 0C — Zero-parse self-contained base64 `"HDT1"` binary tape decoding (`"hadal-lark"`). */
export function decodeFromTape<K extends string, T, SK extends string = string>(
	compiled: CompiledEntry<K, T, SK>,
	artifact: LarkArtifact<K, T>,
	toolName: string,
	response: HadalResponseLike
): DecodeResult<K, T>
export function decodeFromTape<
	K extends string,
	Rules,
	N extends keyof Rules & string,
	SK extends string = string
>(
	compiled: Compiled<K, Rules, SK>,
	artifact: LarkArtifact<K, Rules[N]>,
	toolName: string,
	response: HadalResponseLike
): DecodeResult<K, Rules[N]>
export function decodeFromTape<K extends string, T>(
	compiled: Compiled<K, unknown, string> | CompiledEntry<K, T, string>,
	artifact: LarkArtifact<K, T>,
	toolName: string,
	response: HadalResponseLike
): DecodeResult<K, T> {
	const check = checkedToolInput(artifact, "hadal-lark", toolName, response)
	if (!check.ok) return { _tag: "Err", error: check.error }
	const tape = decodeBase64(check.raw)
	if (tape.byteLength < HDT1_HEADER_BYTES)
		return { _tag: "Err", error: { _tag: "InvalidTape", reason: "truncated" } }
	if (tape[0] !== 0x48 || tape[1] !== 0x44 || tape[2] !== 0x54 || tape[3] !== 0x31) {
		return { _tag: "Err", error: { _tag: "InvalidTape", reason: "bad_magic" } }
	}
	const hdr = decodeHdt1Header(tape)
	if (hdr === null) return { _tag: "Err", error: { _tag: "InvalidTape", reason: "truncated" } }
	if (hdr.sha256Hex !== artifact.sha256.toLowerCase()) {
		return { _tag: "Err", error: { _tag: "InvalidTape", reason: "sha256_mismatch" } }
	}
	const handle = resolveEntry(compiled, artifact.entry)
	return hdr.ambiguous
		? wrapParsed(handle, handle.parse(extractHdt1Text(tape, hdr)))
		: wrapParsed(handle, handle.evalTape(tape, artifact.tapeMap), "zero-parse-tape")
}

/** TIER 1 — Verified Idris kernel parsing for `"openai-lark"` plain-text responses. */
export function decodeTrusted<K extends string, T, SK extends string = string>(
	compiled: CompiledEntry<K, T, SK>,
	artifact: LarkArtifact<K, T>,
	toolName: string,
	response: HadalResponseLike
): DecodeResult<K, T>
export function decodeTrusted<
	K extends string,
	Rules,
	N extends keyof Rules & string,
	SK extends string = string
>(
	compiled: Compiled<K, Rules, SK>,
	artifact: LarkArtifact<K, Rules[N]>,
	toolName: string,
	response: HadalResponseLike
): DecodeResult<K, Rules[N]>
export function decodeTrusted<K extends string, T>(
	compiled: Compiled<K, unknown, string> | CompiledEntry<K, T, string>,
	artifact: LarkArtifact<K, T>,
	toolName: string,
	response: HadalResponseLike
): DecodeResult<K, T> {
	const check = checkedToolInput(artifact, "openai-lark", toolName, response)
	if (!check.ok) return { _tag: "Err", error: check.error }
	const handle = resolveEntry(compiled, artifact.entry)
	return wrapParsed(handle, handle.parse(check.raw))
}
