import {
	deferParse,
	type Compiled,
	type CompiledEntry,
	type LarkArtifact,
	type LarkGuarantees
} from "../compile.ts"
import { assertNever } from "../errors.ts"
import {
	brandConstrainedText,
	recoverKind,
	recoverTrustedJson,
	recoverValue
} from "../internal/erased.ts"
import { type JsonParser, toJsonSchema } from "../json.ts"
import type { ParseResult } from "../results.ts"

export interface HadalResponseLike {
	readonly tools?: readonly {
		readonly type: string
		readonly name: string
		readonly format?: {
			readonly type: string
			readonly syntax?: string
			readonly definition?: string
		}
	}[]
	readonly status: "completed" | "incomplete" | "failed" | "in_progress"
	readonly incomplete_details?: { readonly reason?: string | null } | null
	readonly output: readonly (
		| {
				readonly type: "custom_tool_call"
				readonly status?: string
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
	| { readonly _tag: "MultipleCalls"; readonly toolName: string }
	| { readonly _tag: "BindingMismatch"; readonly toolName: string }
	| { readonly _tag: "InvalidCall"; readonly reason: string }
	| { readonly _tag: "IncompleteResponse"; readonly reason: string; readonly rawText: string }
	| { readonly _tag: "FailedResponse"; readonly rawText: string }
	| { readonly _tag: "MissingOutput"; readonly toolName?: string }
	| { readonly _tag: "UncertifiedGrammar"; readonly guarantees: LarkGuarantees }
	| { readonly _tag: "InvalidJsonPayload"; readonly message: string }
	| { readonly _tag: "ParseFailed"; readonly result: ParseResult<K, never> }

export type DecodeResult<K extends string, T> =
	| {
			readonly _tag: "Ok"
			readonly value: T
			readonly tier: "zero-parse-text" | "zero-parse-json" | "fast-ll1-pratt" | "gll"
	  }
	| { readonly _tag: "Err"; readonly error: DecodeError<K> }

type OutputItem = HadalResponseLike["output"][number]
const isTool = (
	x: OutputItem
): x is {
	readonly type: "custom_tool_call"
	readonly status?: string
	readonly call_id: string
	readonly name: string
	readonly input: string
} =>
	x.type === "custom_tool_call" &&
	"call_id" in x &&
	typeof x.call_id === "string" &&
	x.call_id.length > 0 &&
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
	if (res.status === "failed" || res.status === "in_progress")
		return { _tag: "FailedResponse", rawText: fallback() }
	return assertNever(res.status)
}

function checkedToolInput<K extends string>(
	toolName: string,
	response: HadalResponseLike
):
	| { readonly ok: true; readonly raw: string }
	| { readonly ok: false; readonly error: DecodeError<K> } {
	const err = checkStatus<K>(response, () => findToolInput(response, toolName) ?? "")
	if (err !== null) return { ok: false, error: err }
	const calls = response.output.filter(isTool).filter((item) => item.name === toolName)
	const call = calls[0]
	if (!call) return { ok: false, error: { _tag: "MissingOutput", toolName } }
	if (calls.length !== 1) return { ok: false, error: { _tag: "MultipleCalls", toolName } }
	if (call.status !== undefined && call.status !== "completed")
		return {
			ok: false,
			error: { _tag: "IncompleteResponse", reason: call.status, rawText: call.input }
		}
	return { ok: true, raw: call.input }
}

function wrapParsed<K extends string, T>(
	handle: CompiledEntry<K, T, string>,
	res: ParseResult<K, T>
): DecodeResult<K, T> {
	if (res._tag === "Parsed") {
		return {
			_tag: "Ok",
			value: res.value,
			tier: handle.tier === "Tier1_Gll" ? "gll" : "fast-ll1-pratt"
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

function resolveEntry<K extends string, T>(
	compiled: Compiled<K, unknown, string> | CompiledEntry<K, T, string>,
	entry: string
): CompiledEntry<K, T, string> {
	return "tier" in compiled
		? compiled
		: recoverValue<CompiledEntry<K, T, string>>(compiled.entry(recoverKind<never>(entry)))
}

/** Build a hosted OpenAI Lark tool. */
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
		readonly syntax: "lark"
		readonly definition: string
	}
} => ({
	type: "custom",
	name,
	description,
	format: {
		type: "grammar",
		syntax: "lark",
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
	const check = checkedToolInput<K>(toolName, response)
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
	const check = checkedToolInput<K>(toolName, response)
	if (!check.ok) return { _tag: "Err", error: check.error }
	const handle = resolveEntry(compiled, artifact.entry)
	return wrapParsed(handle, handle.parse(check.raw))
}

export interface PreparedTool<K extends string, T, SK extends string = string> {
	readonly id: string
	readonly bytes: Uint8Array
	readonly entry: CompiledEntry<K, T, SK>
	readonly tool: {
		readonly name: string
		readonly type: "custom"
		readonly description?: string
		readonly format: {
			readonly type: "grammar"
			readonly syntax: "typecomb"
			readonly definition: string
		}
	}
}

/** Keep the local action table paired with the exact entry exported to Hadal. */
export function prepareTool<K extends string, T, SK extends string>(
	entry: CompiledEntry<K, T, SK>,
	name: string,
	description?: string
): PreparedTool<K, T, SK> {
	if (!/^[A-Za-z0-9_-]{1,64}$/.test(name)) throw new Error("Invalid tool name")
	const { id, bytes } = entry.toByteGrammar()
	if (!/^[0-9a-f]{64}$/.test(id)) throw new Error("Invalid grammar ID from compiler")
	const tool: PreparedTool<K, T, SK>["tool"] = {
		type: "custom",
		name,
		...(description === undefined ? {} : { description }),
		format: { type: "grammar", syntax: "typecomb", definition: id }
	}
	Object.freeze(tool.format)
	return Object.freeze({ id, bytes, entry, tool: Object.freeze(tool) })
}

/** Registration is idempotent. A failed generation is never automatically resubmitted. */
export async function registerTool<K extends string, T, SK extends string>(
	baseUrl: string | URL,
	prepared: PreparedTool<K, T, SK>,
	fetcher: typeof fetch = fetch
): Promise<PreparedTool<K, T, SK>["tool"]> {
	const response = await fetcher(new URL("/v1/grammars", baseUrl), {
		method: "POST",
		headers: { "Content-Type": "application/octet-stream" },
		body: new Uint8Array(prepared.bytes),
		redirect: "error"
	})
	if (!response.ok)
		throw new Error(`Grammar registration failed (${response.status}): ${await response.text()}`)
	const result: unknown = await response.json()
	if (
		typeof result !== "object" ||
		result === null ||
		!("id" in result) ||
		result.id !== prepared.id
	)
		throw new Error("Registered grammar ID does not match the compiled entry")
	return prepared.tool
}

export interface DecodedCall<T> {
	readonly callId: string
	readonly input: string
	readonly value: T
}

export function decodeCalls<K extends string, T, SK extends string>(
	response: HadalResponseLike,
	prepared: PreparedTool<K, T, SK>,
	callId?: string
):
	| { readonly ok: true; readonly value: readonly DecodedCall<T>[] }
	| { readonly ok: false; readonly error: DecodeError<K> } {
	const toolName = prepared.tool.name
	const failure = (
		error: DecodeError<K>
	): { readonly ok: false; readonly error: DecodeError<K> } => ({ ok: false, error })
	const status = checkStatus<K>(
		response,
		() =>
			response.output
				.filter(isTool)
				.find((item) => item.name === toolName && (callId === undefined || item.call_id === callId))
				?.input ?? ""
	)
	if (status) return failure(status)
	const bindings = response.tools?.filter((t) => t.name === toolName)
	const binding = bindings?.[0]
	if (
		bindings?.length !== 1 ||
		binding?.type !== "custom" ||
		binding.format?.type !== "grammar" ||
		binding.format.syntax !== "typecomb" ||
		binding.format.definition !== prepared.id
	)
		return failure({ _tag: "BindingMismatch", toolName })

	const seen = new Set<string>()
	const selected: { callId: string; input: string }[] = []
	for (const item of response.output) {
		if (item.type !== "custom_tool_call" && item.type !== "function_call") continue
		if (
			!("call_id" in item) ||
			typeof item.call_id !== "string" ||
			!item.call_id ||
			seen.has(item.call_id)
		)
			return failure({ _tag: "InvalidCall", reason: "Missing or repeated call ID" })
		seen.add(item.call_id)
		if (item.type !== "custom_tool_call") continue
		if (!isTool(item) || !item.input.isWellFormed())
			return failure({ _tag: "InvalidCall", reason: "Malformed custom call" })
		if (item.name !== toolName || (callId !== undefined && item.call_id !== callId)) continue
		if (item.status !== undefined && item.status !== "completed")
			return failure({ _tag: "IncompleteResponse", reason: item.status, rawText: item.input })
		selected.push({ callId: item.call_id, input: item.input })
	}
	if (!selected.length) return failure({ _tag: "MissingOutput", toolName })
	const pending: { callId: string; input: string; evaluate: () => ParseResult<K, T> }[] = []
	for (const call of selected) {
		const result = prepared.entry[deferParse](call.input)
		if (result._tag !== "Parsed") return failure({ _tag: "ParseFailed", result })
		pending.push({ ...call, evaluate: result.value })
	}
	const decoded: DecodedCall<T>[] = []
	for (const { callId: id, input, evaluate } of pending) {
		const result = evaluate()
		if (result._tag !== "Parsed") return failure({ _tag: "ParseFailed", result })
		decoded.push({ callId: id, input, value: result.value })
	}
	return { ok: true, value: decoded }
}

/** Parsed Responses SSE data events, including the lifecycle events. */
export interface HadalStreamEvent {
	readonly type: string
	readonly sequence_number: number
	readonly response?: HadalResponseLike & { readonly id: string }
	readonly item?: OutputItem & { readonly id: string }
	readonly output_index?: number
	readonly item_id?: string
	readonly delta?: string
	readonly input?: string
}

function invalidStream(reason: string) {
	return { ok: false, error: { _tag: "InvalidCall", reason } } as const
}

/** Verify the streamed text and both item boundaries before running the local actions. */
export async function decodeCallStream<K extends string, T, SK extends string>(
	events: AsyncIterable<HadalStreamEvent> | Iterable<HadalStreamEvent>,
	prepared: PreparedTool<K, T, SK>,
	callId?: string
): Promise<ReturnType<typeof decodeCalls<K, T, SK>>> {
	type Call = {
		id: string
		name: string
		callId: string
		text: string
		phase: "open" | "input_done" | "closed"
	}
	const calls = new Map<number, Call>()
	const ids = new Set<string>()
	const raw = () =>
		Array.from(calls.values()).find(
			(c) => c.name === prepared.tool.name && (callId === undefined || c.callId === callId)
		)?.text ?? ""
	function matches(call: Call, item: OutputItem) {
		return (
			isTool(item) &&
			"id" in item &&
			item.id === call.id &&
			item.call_id === call.callId &&
			item.name === call.name &&
			item.input === call.text
		)
	}
	let requestId: string | undefined
	let sequence = 0
	let completed: HadalResponseLike | undefined
	for await (const event of events) {
		if (completed || event.sequence_number !== sequence++)
			return invalidStream("Out-of-order event")
		if (event.type === "response.created") {
			if (sequence !== 1 || !event.response?.id) return invalidStream("Invalid response creation")
			requestId = event.response.id
			continue
		}
		if (!requestId || (event.response && event.response.id !== requestId))
			return invalidStream("Response identity changed")
		if (event.type === "error" || event.type === "response.failed")
			return { ok: false, error: { _tag: "FailedResponse", rawText: raw() } }
		if (event.type === "response.incomplete")
			return {
				ok: false,
				error: {
					_tag: "IncompleteResponse",
					reason: event.response?.incomplete_details?.reason ?? "incomplete",
					rawText: raw()
				}
			}
		if (event.type === "response.completed") {
			if (event.response?.status !== "completed") return invalidStream("Missing final response")
			completed = event.response
			continue
		}
		const index = event.output_index
		if (event.type === "response.output_item.added" || event.type === "response.output_item.done") {
			const item = event.item
			if (!item || index === undefined || !Number.isSafeInteger(index) || index < 0)
				return invalidStream("Missing item identity")
			if (item.type !== "custom_tool_call") {
				if (calls.has(index)) return invalidStream("Item type changed")
				continue
			}
			if (!isTool(item) || !item.id) return invalidStream("Malformed stream item")
			const call = calls.get(index)
			if (event.type === "response.output_item.added") {
				if (call || ids.has(item.id) || item.input !== "")
					return invalidStream("Invalid call opening")
				ids.add(item.id)
				calls.set(index, {
					id: item.id,
					name: item.name,
					callId: item.call_id,
					text: "",
					phase: "open"
				})
			} else {
				if (
					call?.phase !== "input_done" ||
					(item.status !== undefined && item.status !== "completed") ||
					!matches(call, item)
				)
					return invalidStream("Invalid call closure")
				call.phase = "closed"
			}
		} else if (
			event.type === "response.custom_tool_call_input.delta" ||
			event.type === "response.custom_tool_call_input.done"
		) {
			const call = index === undefined ? undefined : calls.get(index)
			if (call?.phase !== "open" || call.id !== event.item_id)
				return invalidStream("Unexpected input event")
			if (event.type === "response.custom_tool_call_input.delta") {
				if (typeof event.delta !== "string" || !event.delta.isWellFormed())
					return invalidStream("Invalid text delta")
				call.text += event.delta
			} else {
				if (call.text !== event.input) return invalidStream("Input differs from deltas")
				call.phase = "input_done"
			}
		}
	}
	if (!completed)
		return {
			ok: false,
			error: { _tag: "IncompleteResponse", reason: "stream ended", rawText: raw() }
		}
	for (const [index, item] of completed.output.entries()) {
		if (item.type !== "custom_tool_call") continue
		const call = calls.get(index)
		if (call?.phase !== "closed" || !matches(call, item))
			return invalidStream("Final call differs from stream")
		calls.delete(index)
	}
	if (calls.size) return invalidStream("Missing final call")
	return decodeCalls(completed, prepared, callId)
}
