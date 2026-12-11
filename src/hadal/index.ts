import type { Compiled, LarkArtifact, LarkGuarantees } from "../compile/types.ts"
import { assertNever } from "../errors.ts"
import { brandConstrainedText, recoverKind, recoverTrustedJson } from "../internal/erased.ts"
import { type JsonParser, toJsonSchema } from "../json.ts"
import type { ParseResult } from "../results.ts"

const HDT1_HEADER_BYTES = 44
const HDT1_RECORD_BYTES = 16
const HDT1_MAGIC_0 = 0x48 // 'H'
const HDT1_MAGIC_1 = 0x44 // 'D'
const HDT1_MAGIC_2 = 0x54 // 'T'
const HDT1_MAGIC_3 = 0x31 // '1'
const HDT1_FLAG_UNAMBIGUOUS = 1

/** HTTP headers opting into `hadal`'s post-EOS Derivation Tape (ignored/omitted for hosted OpenAI). */
export const HADAL_DERIVATION_HEADERS = {
	"X-Hadal-Derivation": "1"
} as const

/** Minimal structural view of an OpenAI / `hadal` Responses API reply (zero SDK dependency). */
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

/** Branded zero-copy UTF-8 text statically witnessed as belonging to L(entry). */
export type ConstrainedText<Entry extends string = string> = string & {
	readonly __typecomb_constrained: Entry
}

export type DecodeError<K extends string> =
	| { readonly _tag: "IncompleteResponse"; readonly reason: string; readonly rawText: string }
	| { readonly _tag: "FailedResponse" }
	| { readonly _tag: "MissingOutput"; readonly toolName?: string }
	| { readonly _tag: "UncertifiedGrammar"; readonly guarantees: LarkGuarantees }
	| { readonly _tag: "InvalidJsonPayload"; readonly message: string }
	| {
			readonly _tag: "InvalidTape"
			readonly reason: "bad_magic" | "truncated" | "sha256_mismatch"
	  }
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

interface CustomToolCallItem {
	readonly type: "custom_tool_call"
	readonly call_id: string
	readonly name: string
	readonly input: string
}

interface FunctionCallItem {
	readonly type: "function_call"
	readonly call_id?: string
	readonly name: string
	readonly arguments: string
}

interface MessageContentPart {
	readonly type: string
	readonly text?: string
}

interface MessageItem {
	readonly type: "message"
	readonly content: readonly MessageContentPart[]
}

function isCustomToolCall(item: OutputItem): item is CustomToolCallItem {
	return (
		item.type === "custom_tool_call" &&
		"name" in item &&
		typeof item.name === "string" &&
		"input" in item &&
		typeof item.input === "string"
	)
}

function isFunctionCall(item: OutputItem): item is FunctionCallItem {
	return (
		item.type === "function_call" &&
		"name" in item &&
		typeof item.name === "string" &&
		"arguments" in item &&
		typeof item.arguments === "string"
	)
}

function isMessageItem(item: OutputItem): item is MessageItem {
	return item.type === "message" && "content" in item && Array.isArray(item.content)
}

function extractCustomToolInput(response: HadalResponseLike, toolName: string): string | null {
	for (let i = 0; i < response.output.length; i += 1) {
		const item = response.output[i]
		if (item !== undefined && isCustomToolCall(item) && item.name === toolName) {
			return item.input
		}
	}
	return null
}

function extractJsonText(response: HadalResponseLike, toolName?: string): string | null {
	if (toolName !== undefined) {
		for (let i = 0; i < response.output.length; i += 1) {
			const item = response.output[i]
			if (item === undefined) continue
			if (isCustomToolCall(item) && item.name === toolName) {
				return item.input
			}
			if (isFunctionCall(item) && item.name === toolName) {
				return item.arguments
			}
		}
		return null
	}

	// Prefer assistant message `output_text` parts first.
	for (let i = 0; i < response.output.length; i += 1) {
		const item = response.output[i]
		if (item === undefined || !isMessageItem(item)) continue
		for (let j = 0; j < item.content.length; j += 1) {
			const part = item.content[j]
			if (part !== undefined && part.type === "output_text" && typeof part.text === "string") {
				return part.text
			}
		}
	}

	// Fall back to first function_call arguments or custom_tool_call input.
	for (let i = 0; i < response.output.length; i += 1) {
		const item = response.output[i]
		if (item === undefined) continue
		if (isFunctionCall(item)) return item.arguments
		if (isCustomToolCall(item)) return item.input
	}
	return null
}

function checkResponseCompleted<K extends string>(
	response: HadalResponseLike,
	rawTextFallback: () => string
): DecodeError<K> | null {
	switch (response.status) {
		case "completed":
			return null
		case "incomplete":
			return {
				_tag: "IncompleteResponse",
				reason: response.incomplete_details?.reason ?? "incomplete",
				rawText: rawTextFallback()
			}
		case "failed":
		case "in_progress":
			return { _tag: "FailedResponse" }
		default:
			return assertNever(response.status)
	}
}

function encodeUtf8Bytes(text: string): Uint8Array {
	const buf = Buffer.from(text, "utf8")
	return new Uint8Array(buf.buffer, buf.byteOffset, buf.byteLength)
}

function toParseFailedError<K extends string, T>(
	res: Exclude<ParseResult<K, T>, { readonly _tag: "Parsed" }>
): DecodeError<K> {
	switch (res._tag) {
		case "Rejected":
			return { _tag: "ParseFailed", result: { _tag: "Rejected", error: res.error } }
		case "Ambiguous":
			return { _tag: "ParseFailed", result: { _tag: "Ambiguous", ambiguity: res.ambiguity } }
		default:
			return assertNever(res)
	}
}

/** Builds an OpenAI / `hadal` `POST /v1/responses` custom tool carrying the certified Lark grammar. */
export function toCustomTool<K extends string, T>(
	name: string,
	description: string,
	artifact: LarkArtifact<K, T>
): {
	readonly type: "custom"
	readonly name: string
	readonly description: string
	readonly format: {
		readonly type: "grammar"
		readonly syntax: "lark"
		readonly definition: string
	}
} {
	return {
		type: "custom",
		name,
		description,
		format: {
			type: "grammar",
			syntax: "lark",
			definition: artifact.grammar
		}
	}
}

/** Builds an OpenAI / `hadal` `text.format` (`json_schema`) payload directly from a `JsonParser<T>`. */
export function toJsonSchemaFormat<T>(
	name: string,
	schema: JsonParser<T>
): {
	readonly type: "json_schema"
	readonly name: string
	readonly strict: true
	readonly schema: Readonly<Record<string, unknown>>
} {
	return {
		type: "json_schema",
		name,
		strict: true,
		schema: toJsonSchema(schema._jsonSchema)
	}
}

/**
 * TIER 0A — ZERO-PARSE BRANDED EXTRACTION (O(1) CPU, zero lexing, zero parsing):
 * Verifies `response.status === "completed"` and `artifact.guarantees.certifiedExact`,
 * then brands `custom_tool_call.input` as `ConstrainedText<string>`.
 */
export function decodeConstrainedText<K extends string, T>(
	artifact: LarkArtifact<K, T>,
	toolName: string,
	response: HadalResponseLike
): DecodeResult<K, ConstrainedText<string>> {
	const statusErr = checkResponseCompleted<K>(
		response,
		() => extractCustomToolInput(response, toolName) ?? ""
	)
	if (statusErr !== null) {
		return { _tag: "Err", error: statusErr }
	}
	if (!artifact.guarantees.certifiedExact) {
		return {
			_tag: "Err",
			error: { _tag: "UncertifiedGrammar", guarantees: artifact.guarantees }
		}
	}
	const raw = extractCustomToolInput(response, toolName)
	if (raw === null) {
		return { _tag: "Err", error: { _tag: "MissingOutput", toolName } }
	}
	return {
		_tag: "Ok",
		value: brandConstrainedText<string>(raw),
		tier: "zero-parse-text"
	}
}

/**
 * TIER 0B — ZERO-GLL NATIVE `JSON.parse` BYPASS:
 * Verifies `response.status === "completed"`, extracts message `output_text` or tool `arguments`/`input`,
 * runs V8 native `JSON.parse`, and recovers `T` through `src/internal/erased.ts`.
 */
export function decodeJsonTrusted<T>(
	schema: JsonParser<T>,
	response: HadalResponseLike,
	options?: { readonly toolName?: string }
): DecodeResult<never, T> {
	void schema
	const toolName = options?.toolName
	const statusErr = checkResponseCompleted<never>(
		response,
		() => extractJsonText(response, toolName) ?? ""
	)
	if (statusErr !== null) {
		return { _tag: "Err", error: statusErr }
	}
	const raw = extractJsonText(response, toolName)
	if (raw === null) {
		return {
			_tag: "Err",
			error:
				toolName !== undefined ? { _tag: "MissingOutput", toolName } : { _tag: "MissingOutput" }
		}
	}
	try {
		const parsed: unknown = JSON.parse(raw)
		return {
			_tag: "Ok",
			value: recoverTrustedJson<T>(parsed),
			tier: "zero-parse-json"
		}
	} catch (err) {
		const message = err instanceof Error ? err.message : String(err)
		return {
			_tag: "Err",
			error: { _tag: "InvalidJsonPayload", message }
		}
	}
}

/**
 * TIER 0C — ZERO-PARSE DERIVATION TAPE EXTRACTION (for co-designed `hadal`):
 * Validates `status === "completed"`, `"HDT1"` magic, and cryptographic `sha256 === artifact.sha256`.
 * - If valid and `unambiguous` bit set: runs `compiled.evalTape()` with zero lexing and zero parsing.
 * - If tape is absent or marked ambiguous: transparently falls back to Tier 1 `decodeTrusted()`.
 */
export function decodeFromTape<K extends string, Rules, N extends keyof Rules & string>(
	compiled: Compiled<K, Rules>,
	artifact: LarkArtifact<K, Rules[N]>,
	toolName: string,
	response: HadalResponseLike,
	tapeBase64?: string | null
): DecodeResult<K, Rules[N]> {
	const statusErr = checkResponseCompleted<K>(
		response,
		() => extractCustomToolInput(response, toolName) ?? ""
	)
	if (statusErr !== null) {
		return { _tag: "Err", error: statusErr }
	}
	const raw = extractCustomToolInput(response, toolName)
	if (raw === null) {
		return { _tag: "Err", error: { _tag: "MissingOutput", toolName } }
	}

	if (tapeBase64 === undefined || tapeBase64 === null || tapeBase64.length === 0) {
		return decodeTrusted<K, Rules, N>(compiled, artifact, toolName, response)
	}

	const buf = Buffer.from(tapeBase64, "base64")
	if (buf.length < HDT1_HEADER_BYTES) {
		return { _tag: "Err", error: { _tag: "InvalidTape", reason: "truncated" } }
	}
	if (
		buf[0] !== HDT1_MAGIC_0 ||
		buf[1] !== HDT1_MAGIC_1 ||
		buf[2] !== HDT1_MAGIC_2 ||
		buf[3] !== HDT1_MAGIC_3
	) {
		return { _tag: "Err", error: { _tag: "InvalidTape", reason: "bad_magic" } }
	}

	const tapeSha256 = buf.subarray(8, 40).toString("hex")
	if (tapeSha256 !== artifact.sha256.toLowerCase()) {
		return { _tag: "Err", error: { _tag: "InvalidTape", reason: "sha256_mismatch" } }
	}

	const view = new DataView(buf.buffer, buf.byteOffset, buf.byteLength)
	const flags = view.getUint32(4, true)
	if ((flags & HDT1_FLAG_UNAMBIGUOUS) === 0) {
		// Ambiguous derivation tape (e.g. grammar has user resolvers): fall back cleanly to Tier 1.
		return decodeTrusted<K, Rules, N>(compiled, artifact, toolName, response)
	}

	const eventCount = view.getUint32(40, true)
	const expectedBytes = HDT1_HEADER_BYTES + eventCount * HDT1_RECORD_BYTES
	if (buf.length !== expectedBytes) {
		return { _tag: "Err", error: { _tag: "InvalidTape", reason: "truncated" } }
	}

	const wordCount = eventCount * 4
	const events = new Uint32Array(wordCount)
	for (let i = 0; i < wordCount; i += 1) {
		events[i] = view.getUint32(HDT1_HEADER_BYTES + i * 4, true)
	}

	const entryName = recoverKind<N>(artifact.entry)
	const utf8Bytes = encodeUtf8Bytes(raw)
	const parsed = compiled.evalTape(entryName, utf8Bytes, events, artifact.tapeMap)
	if (parsed._tag === "Parsed") {
		return {
			_tag: "Ok",
			value: parsed.value,
			tier: "zero-parse-tape"
		}
	}
	return { _tag: "Err", error: toParseFailedError(parsed) }
}

/**
 * TIER 1 — CERTIFIED ZERO-SPPF FAST-PATH DECODING (for hosted OpenAI or non-tape callers):
 * Verifies `response.status === "completed"`, encodes `custom_tool_call.input` as UTF-8 bytes,
 * and parses via `compiled.parse()` (reporting `"fast-ll1-pratt"` or `"gll"`).
 */
export function decodeTrusted<K extends string, Rules, N extends keyof Rules & string>(
	compiled: Compiled<K, Rules>,
	artifact: LarkArtifact<K, Rules[N]>,
	toolName: string,
	response: HadalResponseLike
): DecodeResult<K, Rules[N]> {
	const statusErr = checkResponseCompleted<K>(
		response,
		() => extractCustomToolInput(response, toolName) ?? ""
	)
	if (statusErr !== null) {
		return { _tag: "Err", error: statusErr }
	}
	const raw = extractCustomToolInput(response, toolName)
	if (raw === null) {
		return { _tag: "Err", error: { _tag: "MissingOutput", toolName } }
	}
	const entryName = recoverKind<N>(artifact.entry)
	const utf8Bytes = encodeUtf8Bytes(raw)
	const parsed = compiled.parse(entryName, utf8Bytes)
	if (parsed._tag === "Parsed") {
		const tier = compiled.tierOf(entryName) === "GENERAL" ? "gll" : "fast-ll1-pratt"
		return {
			_tag: "Ok",
			value: parsed.value,
			tier
		}
	}
	return { _tag: "Err", error: toParseFailedError(parsed) }
}
