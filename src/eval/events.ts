import { recoverKind, recoverValue } from "../internal/erased.ts"
import type { ParseResult } from "../results.ts"
import type { Span } from "../span.ts"
import { createToken, type TokenSetInternal } from "../tokens.ts"
import type { EncodedGrammar } from "../wire-tgs1.ts"

const rejectEnd = <K extends string>(offset: number): ParseResult<K, never> => ({
	_tag: "Rejected",
	error: { _tag: "UnexpectedEnd", offset, expected: [], context: [] }
})

/** Validate the entire local event tree before calling any user action. */
export function evalEvents<K extends string, T>(
	tokens: TokenSetInternal,
	grammar: EncodedGrammar,
	events: readonly number[],
	input: Uint8Array
): ParseResult<K, T> {
	if (events.length % 4 !== 0) return rejectEnd<K>(0)
	const stack: number[] = []
	let depth = 0
	for (let i = 0; i < events.length; i += 4) {
		const tag = events[i],
			aux = events[i + 1],
			start = events[i + 2],
			end = events[i + 3]
		if (
			tag === undefined ||
			aux === undefined ||
			start === undefined ||
			end === undefined ||
			tag !== tag >>> 0 ||
			aux !== aux >>> 0 ||
			start !== start >>> 0 ||
			end !== end >>> 0 ||
			start > end ||
			end > input.length
		)
			return rejectEnd<K>(0)
		if (tag < 0x80000000) {
			const token = tokens.allTokens[tag]
			if (token === undefined || token.isSkip || aux !== 0 || start === end)
				return rejectEnd<K>(start)
		} else {
			const rule = tag & 0x7fffffff
			const kinds = grammar.childKinds[rule]?.[aux]
			const action = grammar.actions[rule]?.[aux]
			if (
				kinds === undefined ||
				action === undefined ||
				kinds.length !== action.arity ||
				depth < action.arity
			)
				return rejectEnd<K>(start)
			depth -= action.arity
			for (let j = 0; j < kinds.length; j++) {
				const child = stack[depth + j]
				if (child === undefined || events[child] !== kinds[j]) return rejectEnd<K>(start)
			}
		}
		stack[depth++] = i
	}
	const root = stack[0]
	if (
		depth !== 1 ||
		root === undefined ||
		events[root] !== (grammar.entryRuleId | 0x80000000) >>> 0
	)
		return rejectEnd<K>(input.length)
	const vals: unknown[] = []
	const spans: Span[] = []
	depth = 0
	for (let i = 0; i < events.length; i += 4) {
		const tag = events[i] ?? 0,
			aux = events[i + 1] ?? 0
		const span = { start: events[i + 2] ?? 0, end: events[i + 3] ?? 0 }
		if (tag < 0x80000000) {
			const token = tokens.allTokens[tag]
			if (token === undefined) return rejectEnd<K>(span.start)
			vals[depth] = createToken(
				recoverKind<K>(token.name),
				span,
				input.subarray(span.start, span.end)
			)
		} else {
			const action = grammar.actions[tag & 0x7fffffff]?.[aux]
			if (action === undefined) return rejectEnd<K>(span.start)
			const top = depth
			depth -= action.arity
			vals[depth] = action.run(vals.slice(depth, top), spans.slice(depth, top), span)
		}
		spans[depth++] = span
	}
	return {
		_tag: "Parsed",
		value: recoverValue<T>(vals[0]),
		span: spans[0] ?? { start: 0, end: input.length }
	}
}
