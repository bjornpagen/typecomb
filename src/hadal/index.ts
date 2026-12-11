import type { Compiled, LarkArtifact, LarkDialect, LarkGuarantees } from "../compile/types.ts"
import { assertNever } from "../errors.ts"
import { decodeHdt1Header, extractHdt1Text, HDT1_HEADER_BYTES } from "../eval/tape.ts"
import { brandConstrainedText, recoverKind, recoverTrustedJson } from "../internal/erased.ts"
import { type JsonParser, toJsonSchema } from "../json.ts"
import type { ParseResult } from "../results.ts"

const HDT1_MAGIC_0 = 0x48 // 'H'
const HDT1_MAGIC_1 = 0x44 // 'D'
const HDT1_MAGIC_2 = 0x54 // 'T'
const HDT1_MAGIC_3 = 0x31 // '1'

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
	| {
			readonly _tag: "WrongDialect"
			readonly expected: LarkDialect
			readonly actual: LarkDialect
	  }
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

/**
 * Builds an OpenAI / `hadal` `POST /v1/responses` custom tool carrying the certified Lark grammar:
 * - `"openai-lark"` emits `syntax: "lark"` (OpenAI upstream plain UTF-8 `custom_tool_call.input`).
 * - `"hadal-lark"` emits `syntax: "hadal-lark"` (self-contained base64 `"HDT1"` binary derivation tape in `custom_tool_call.input`).
 */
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
		readonly syntax: "lark" | "hadal-lark"
		readonly definition: string
	}
} {
	return {
		type: "custom",
		name,
		description,
		format: {
			type: "grammar",
			syntax: artifact.dialect === "hadal-lark" ? "hadal-lark" : "lark",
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
 * TIER 0A — ZERO-PARSE BRANDED EXTRACTION (for `"openai-lark"` plain-text responses):
 * Verifies `response.status === "completed"`, `artifact.dialect === "openai-lark"`, and
 * `artifact.guarantees.certifiedExact`, then brands `custom_tool_call.input` as `ConstrainedText<string>`.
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
	if (artifact.dialect !== "openai-lark") {
		return {
			_tag: "Err",
			error: { _tag: "WrongDialect", expected: "openai-lark", actual: artifact.dialect }
		}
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
 * TIER 0C — ZERO-PARSE BINARY `"HDT1"` DERIVATION TAPE EXTRACTION (for `"hadal-lark"`):
 * `syntax: "hadal-lark"` exclusively returns a self-contained base64 `"HDT1"` binary tape directly in
 * `custom_tool_call.input` (48-byte header + post-order events + embedded UTF-8 source bytes; zero custom HTTP headers).
 * - Validates `status === "completed"`, `artifact.dialect === "hadal-lark"`, `"HDT1"` magic, exact byte length,
 *   and cryptographic `sha256 === artifact.sha256`.
 * - If unambiguous: runs `compiled.evalTape()` with zero lexing and zero parsing (`tier: "zero-parse-tape"`).
 * - If the validated binary `"HDT1"` tape is marked ambiguous (e.g., grammar uses user resolvers): parses the
 *   embedded UTF-8 source bytes from the binary tape via `compiled.parse()`.
 */
export function decodeFromTape<K extends string, Rules, N extends keyof Rules & string>(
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
	if (artifact.dialect !== "hadal-lark") {
		return {
			_tag: "Err",
			error: { _tag: "WrongDialect", expected: "hadal-lark", actual: artifact.dialect }
		}
	}
	const rawBase64 = extractCustomToolInput(response, toolName)
	if (rawBase64 === null) {
		return { _tag: "Err", error: { _tag: "MissingOutput", toolName } }
	}

	const buf = Buffer.from(rawBase64, "base64")
	const tapeBytes = new Uint8Array(buf.buffer, buf.byteOffset, buf.byteLength)
	if (tapeBytes.byteLength < HDT1_HEADER_BYTES) {
		return { _tag: "Err", error: { _tag: "InvalidTape", reason: "truncated" } }
	}
	if (
		tapeBytes[0] !== HDT1_MAGIC_0 ||
		tapeBytes[1] !== HDT1_MAGIC_1 ||
		tapeBytes[2] !== HDT1_MAGIC_2 ||
		tapeBytes[3] !== HDT1_MAGIC_3
	) {
		return { _tag: "Err", error: { _tag: "InvalidTape", reason: "bad_magic" } }
	}

	const header = decodeHdt1Header(tapeBytes)
	if (header === null) {
		return { _tag: "Err", error: { _tag: "InvalidTape", reason: "truncated" } }
	}
	if (header.sha256Hex !== artifact.sha256.toLowerCase()) {
		return { _tag: "Err", error: { _tag: "InvalidTape", reason: "sha256_mismatch" } }
	}

	const entryName = recoverKind<N>(artifact.entry)
	if (header.ambiguous) {
		const embeddedUtf8 = extractHdt1Text(tapeBytes, header)
		const parsed = compiled.parse(entryName, embeddedUtf8)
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

	const parsed = compiled.evalTape(entryName, tapeBytes, artifact.tapeMap)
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
 * TIER 1 — CERTIFIED ZERO-SPPF FAST-PATH DECODING (for `"openai-lark"` plain-text responses):
 * Verifies `response.status === "completed"` and `artifact.dialect === "openai-lark"`, encodes
 * `custom_tool_call.input` as UTF-8 bytes, and parses via `compiled.parse()` (reporting `"fast-ll1-pratt"` or `"gll"`).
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
	if (artifact.dialect !== "openai-lark") {
		return {
			_tag: "Err",
			error: { _tag: "WrongDialect", expected: "openai-lark", actual: artifact.dialect }
		}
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
