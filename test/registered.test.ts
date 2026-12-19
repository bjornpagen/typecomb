import { createHash } from "node:crypto"
import { expect, it } from "vitest"
import {
	decodeCalls,
	decodeCallStream,
	prepareTool,
	registerTool,
	type HadalResponseLike
} from "../src/hadal/index.ts"
import { compile, grammar, seq, tokens } from "../src/index.ts"

const call = (call_id: string, input: string) => ({
	type: "custom_tool_call" as const,
	call_id,
	name: "add",
	input
})

function setup(onAction?: () => void) {
	const vocabulary = tokens({ Digit: /[0-9]/u, Plus: /\+/u })
	const entry = compile(
		grammar(vocabulary).define<{ calc: number }>((g) => ({
			calc: seq(g.tok("Digit"), g.tok("Plus"), g.tok("Digit")).map(([a, , b]) => {
				onAction?.()
				return Number(a.text) + Number(b.text)
			})
		})),
		"calc"
	)
	const prepared = prepareTool(entry, "add")
	const response: HadalResponseLike = {
		status: "completed",
		tools: [prepared.tool],
		output: [call("a", "1+2"), call("b", "2+3")]
	}
	return { prepared, response }
}

it("uploads the exact binary image and checks the returned content ID", async () => {
	const { prepared } = setup()
	expect(new TextDecoder().decode(prepared.bytes.slice(0, 4))).toBe("TCB1")
	expect(createHash("sha256").update(prepared.bytes).digest("hex")).toBe(prepared.id)
	const tool = await registerTool("http://localhost:8080", prepared, async (url, init) => {
		expect(String(url)).toBe("http://localhost:8080/v1/grammars")
		expect(init?.method).toBe("POST")
		expect(init?.body).toEqual(prepared.bytes)
		expect(new Headers(init?.headers).get("Content-Type")).toBe("application/octet-stream")
		return Response.json({ id: prepared.id })
	})
	expect(tool.format).toEqual({ type: "grammar", syntax: "typecomb", definition: prepared.id })
	await expect(
		registerTool("http://localhost", prepared, async () => Response.json({ id: "wrong" }))
	).rejects.toThrow("does not match")
	await expect(
		registerTool("http://localhost", prepared, async () => new Response("bad", { status: 400 }))
	).rejects.toThrow("400")
})

it("returns ordered calls by ID, including repeated tool names", () => {
	const { prepared, response } = setup()
	expect(decodeCalls(response, prepared)).toEqual({
		ok: true,
		value: [
			{ callId: "a", input: "1+2", value: 3 },
			{ callId: "b", input: "2+3", value: 5 }
		]
	})
	expect(decodeCalls(response, prepared, "b")).toEqual({
		ok: true,
		value: [{ callId: "b", input: "2+3", value: 5 }]
	})
	expect(decodeCalls(response, prepared, "c")).toMatchObject({
		ok: false,
		error: { _tag: "MissingOutput" }
	})
})

it("rejects mismatched, duplicate, incomplete and malformed inputs", () => {
	const { prepared, response } = setup()
	const bad = { ...prepared.tool, format: { ...prepared.tool.format, definition: "0".repeat(64) } }
	for (const tools of [[], [bad], [prepared.tool, prepared.tool]]) {
		expect(decodeCalls({ ...response, tools }, prepared)).toMatchObject({
			ok: false,
			error: { _tag: "BindingMismatch" }
		})
	}
	expect(decodeCalls({ ...response, status: "incomplete" }, prepared, "b")).toMatchObject({
		ok: false,
		error: { _tag: "IncompleteResponse", rawText: "2+3" }
	})
	expect(
		decodeCalls({ ...response, output: [{ ...call("a", "1+2"), status: "incomplete" }] }, prepared)
	).toMatchObject({ ok: false, error: { _tag: "IncompleteResponse" } })
	for (const output of [
		[call("a", "1+2"), call("a", "3+4")],
		[call("", "1+2")],
		[call("a", "\ud800")]
	]) {
		expect(decodeCalls({ ...response, output }, prepared)).toMatchObject({
			ok: false,
			error: { _tag: "InvalidCall" }
		})
	}
	expect(decodeCalls({ ...response, output: [call("b", "1+")] }, prepared)).toMatchObject({
		ok: false,
		error: { _tag: "ParseFailed" }
	})
})

it("defers every action until the entire selected batch parses", () => {
	let actions = 0
	const { prepared, response } = setup(() => {
		actions++
	})
	const batch = { ...response, output: [call("a", "1+2"), call("b", "3+")] }
	expect(decodeCalls(batch, prepared)).toMatchObject({ ok: false, error: { _tag: "ParseFailed" } })
	expect(actions).toBe(0)
	expect(decodeCalls(batch, prepared, "a").ok).toBe(true)
	expect(actions).toBe(1)
	expect(decodeCalls(response, prepared).ok).toBe(true)
	expect(actions).toBe(3)
})

it("checks every delta, item, sequence and terminal response before decoding", async () => {
	const { prepared, response } = setup()
	const item = { ...call("a", "1+2"), id: "item" }
	const final = { ...response, id: "resp", output: [item] }
	const ref = { item_id: "item", output_index: 0 }
	const events = [
		{
			type: "response.created",
			response: { ...final, status: "in_progress" as const, output: [] }
		},
		{ type: "response.output_item.added", output_index: 0, item: { ...item, input: "" } },
		...["1", "+2"].map((delta) => ({
			type: "response.custom_tool_call_input.delta",
			...ref,
			delta
		})),
		{ type: "response.custom_tool_call_input.done", ...ref, input: item.input },
		{ type: "response.output_item.done", output_index: 0, item },
		{ type: "response.completed", response: final }
	].map((event, sequence_number) => ({ ...event, sequence_number }))
	expect(await decodeCallStream(events, prepared)).toEqual(decodeCalls(final, prepared))
	for (const bad of [
		events.slice(0, -1),
		events.slice(1),
		events.concat(events),
		events.map((e) => (e.sequence_number === 2 ? { ...e, delta: "2" } : e)),
		events.map((e) =>
			e.sequence_number === 5 ? { ...e, item: { ...item, status: "incomplete" } } : e
		),
		events.map((e) => (e.sequence_number === 4 ? { ...e, item_id: "other" } : e)),
		events.map((e) => (e.sequence_number === 6 ? { ...e, response: { ...final, id: "other" } } : e))
	])
		expect((await decodeCallStream(bad, prepared)).ok).toBe(false)
})
