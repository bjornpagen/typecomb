import { assertNever } from "./errors.ts"
import { eraseMap } from "./internal/erased.ts"
import {
	createParser,
	type JsonObjectField,
	type JsonSchemaNode,
	type Parser,
	type PNode,
	registerParserNode,
	type ValueOf
} from "./parser.ts"
import type { Span } from "./span.ts"

export type { JsonObjectField, JsonSchemaNode }

export interface JsonParser<T> extends Parser<T, "nonempty"> {
	readonly _jsonSchema: JsonSchemaNode
}

export class JsonSchemaViolation extends Error {
	readonly span: Span
	readonly expectedLabel: string
	constructor(message: string, expectedLabel: string, span: Span) {
		super(message)
		this.name = "JsonSchemaViolation"
		this.span = span
		this.expectedLabel = expectedLabel
	}
}

type JsonValidator = (value: unknown) => string | null

function cpLen(s: string): number {
	let n = 0
	for (const _ of s) n += 1
	return n
}

export function compileJsonValidator(schema: JsonSchemaNode): JsonValidator {
	switch (schema.tag) {
		case "String": {
			const re = schema.pattern !== undefined ? new RegExp(schema.pattern, "u") : null
			return (v) => {
				if (typeof v !== "string") return "expected JSON string"
				if (schema.minLength !== undefined || schema.maxLength !== undefined) {
					const len = cpLen(v)
					if (schema.minLength !== undefined && len < schema.minLength)
						return `string length ${len} < minLength ${schema.minLength}`
					if (schema.maxLength !== undefined && len > schema.maxLength)
						return `string length ${len} > maxLength ${schema.maxLength}`
				}
				return re !== null && !re.test(v) ? `string does not match /${schema.pattern}/u` : null
			}
		}
		case "Number":
			return (v) => {
				if (typeof v !== "number" || !Number.isFinite(v)) return "expected finite number"
				if (schema.minimum !== undefined && v < schema.minimum)
					return `number ${v} < minimum ${schema.minimum}`
				if (schema.maximum !== undefined && v > schema.maximum)
					return `number ${v} > maximum ${schema.maximum}`
				if (schema.exclusiveMinimum !== undefined && v <= schema.exclusiveMinimum)
					return `number ${v} <= exclusiveMinimum ${schema.exclusiveMinimum}`
				if (schema.exclusiveMaximum !== undefined && v >= schema.exclusiveMaximum)
					return `number ${v} >= exclusiveMaximum ${schema.exclusiveMaximum}`
				return null
			}
		case "Integer":
			return (v) => {
				if (typeof v !== "number" || !Number.isInteger(v)) return "expected JSON integer"
				if (schema.minimum !== undefined && v < schema.minimum)
					return `integer ${v} < minimum ${schema.minimum}`
				if (schema.maximum !== undefined && v > schema.maximum)
					return `integer ${v} > maximum ${schema.maximum}`
				return null
			}
		case "Boolean":
			return (v) => (typeof v === "boolean" ? null : "expected JSON boolean")
		case "Null":
			return (v) => (v === null ? null : "expected JSON null")
		case "Literal":
			return (v) =>
				v === schema.value ? null : `expected JSON literal ${JSON.stringify(schema.value)}`
		case "Array": {
			const itemVal = compileJsonValidator(schema.item)
			return (v) => {
				if (!Array.isArray(v)) return "expected JSON array"
				if (schema.minItems !== undefined && v.length < schema.minItems)
					return `array length ${v.length} < minItems ${schema.minItems}`
				if (schema.maxItems !== undefined && v.length > schema.maxItems)
					return `array length ${v.length} > maxItems ${schema.maxItems}`
				for (let i = 0; i < v.length; i += 1) {
					const err = itemVal(v[i])
					if (err !== null) return `array[${i}]: ${err}`
				}
				return null
			}
		}
		case "Object": {
			const fields = new Map(schema.fields.map((f) => [f.key, compileJsonValidator(f.schema)]))
			const required = schema.fields.filter((f) => !f.optional).map((f) => f.key)
			return (v) => {
				if (typeof v !== "object" || v === null || Array.isArray(v)) return "expected JSON object"
				const seen = new Set<string>()
				for (const [k, fv] of Object.entries(v)) {
					const check = fields.get(k)
					if (check === undefined) return `unexpected JSON property "${k}"`
					const err = check(fv)
					if (err !== null) return `property "${k}": ${err}`
					seen.add(k)
				}
				for (const rk of required)
					if (!seen.has(rk)) return `missing required JSON property "${rk}"`
				return null
			}
		}
		case "Union": {
			const vals = schema.options.map(compileJsonValidator)
			return (v) => {
				let firstErr = "value does not match any JSON union option"
				for (let i = 0; i < vals.length; i += 1) {
					const err = vals[i]?.(v) ?? null
					if (err === null) return null
					if (i === 0) firstErr = err
				}
				return firstErr
			}
		}
		default:
			return assertNever(schema)
	}
}

function makeJson<T>(schema: JsonSchemaNode): JsonParser<T> {
	const node: PNode = { tag: "Json", schema }
	const p: JsonParser<T> = {
		_jsonSchema: schema,
		map: <U>(fn: (value: T, span: Span) => U) =>
			createParser<U, "nonempty">({ tag: "Map", inner: node, fn: eraseMap(fn) })
	}
	registerParserNode(p, node)
	return p
}

export const json = {
	string: (o?: {
		readonly pattern?: RegExp
		readonly minLength?: number
		readonly maxLength?: number
	}): JsonParser<string> =>
		makeJson({
			tag: "String",
			...(o?.pattern !== undefined ? { pattern: o.pattern.source } : {}),
			...(o?.minLength !== undefined ? { minLength: o.minLength } : {}),
			...(o?.maxLength !== undefined ? { maxLength: o.maxLength } : {})
		}),
	number: (o?: {
		readonly minimum?: number
		readonly maximum?: number
		readonly exclusiveMinimum?: number
		readonly exclusiveMaximum?: number
	}): JsonParser<number> =>
		makeJson({
			tag: "Number",
			...(o?.minimum !== undefined ? { minimum: o.minimum } : {}),
			...(o?.maximum !== undefined ? { maximum: o.maximum } : {}),
			...(o?.exclusiveMinimum !== undefined ? { exclusiveMinimum: o.exclusiveMinimum } : {}),
			...(o?.exclusiveMaximum !== undefined ? { exclusiveMaximum: o.exclusiveMaximum } : {})
		}),
	integer: (o?: { readonly minimum?: number; readonly maximum?: number }): JsonParser<number> =>
		makeJson({
			tag: "Integer",
			...(o?.minimum !== undefined ? { minimum: o.minimum } : {}),
			...(o?.maximum !== undefined ? { maximum: o.maximum } : {})
		}),
	boolean: (): JsonParser<boolean> => makeJson({ tag: "Boolean" }),
	null: (): JsonParser<null> => makeJson({ tag: "Null" }),
	literal: <const V extends string | number | boolean>(value: V): JsonParser<V> =>
		makeJson({ tag: "Literal", value }),
	array: <T>(
		item: JsonParser<T>,
		o?: { readonly minItems?: number; readonly maxItems?: number }
	): JsonParser<readonly T[]> =>
		makeJson({
			tag: "Array",
			item: item._jsonSchema,
			...(o?.minItems !== undefined ? { minItems: o.minItems } : {}),
			...(o?.maxItems !== undefined ? { maxItems: o.maxItems } : {})
		}),
	object: <
		const Fields extends Readonly<Record<string, JsonParser<unknown>>>,
		const Opt extends keyof Fields & string = never
	>(
		fields: Fields,
		options?: { readonly optional?: readonly Opt[] }
	): JsonParser<
		{ readonly [K in Exclude<keyof Fields, Opt>]: ValueOf<Fields[K]> } & {
			readonly [K in Opt]?: ValueOf<Fields[K]>
		}
	> => {
		const optSet = new Set<string>(options?.optional ?? [])
		const fieldList: JsonObjectField[] = Object.entries(fields).map(([key, p]) => ({
			key,
			schema: p._jsonSchema,
			optional: optSet.has(key)
		}))
		return makeJson({ tag: "Object", fields: fieldList })
	},
	union: <const Options extends readonly [JsonParser<unknown>, ...JsonParser<unknown>[]]>(
		...options: Options
	): JsonParser<ValueOf<Options[number]>> =>
		makeJson({ tag: "Union", options: options.map((o) => o._jsonSchema) })
} as const

/** Emits a strict RFC 8259 JSON Schema object for OpenAI `json_schema` / hadal `%json`. */
export function toJsonSchema(node: JsonSchemaNode): Readonly<Record<string, unknown>> {
	switch (node.tag) {
		case "String":
			return {
				type: "string",
				...(node.pattern !== undefined ? { pattern: node.pattern } : {}),
				...(node.minLength !== undefined ? { minLength: node.minLength } : {}),
				...(node.maxLength !== undefined ? { maxLength: node.maxLength } : {})
			}
		case "Number":
			return {
				type: "number",
				...(node.minimum !== undefined ? { minimum: node.minimum } : {}),
				...(node.maximum !== undefined ? { maximum: node.maximum } : {}),
				...(node.exclusiveMinimum !== undefined ? { exclusiveMinimum: node.exclusiveMinimum } : {}),
				...(node.exclusiveMaximum !== undefined ? { exclusiveMaximum: node.exclusiveMaximum } : {})
			}
		case "Integer":
			return {
				type: "integer",
				...(node.minimum !== undefined ? { minimum: node.minimum } : {}),
				...(node.maximum !== undefined ? { maximum: node.maximum } : {})
			}
		case "Boolean":
			return { type: "boolean" }
		case "Null":
			return { type: "null" }
		case "Literal":
			return { const: node.value }
		case "Array":
			return {
				type: "array",
				items: toJsonSchema(node.item),
				...(node.minItems !== undefined ? { minItems: node.minItems } : {}),
				...(node.maxItems !== undefined ? { maxItems: node.maxItems } : {})
			}
		case "Object": {
			const properties: Record<string, Readonly<Record<string, unknown>>> = {}
			const required: string[] = []
			for (const f of node.fields) {
				properties[f.key] = toJsonSchema(f.schema)
				if (!f.optional) required.push(f.key)
			}
			return { type: "object", properties, required, additionalProperties: false }
		}
		case "Union":
			return { anyOf: node.options.map(toJsonSchema) }
		default:
			return assertNever(node)
	}
}
