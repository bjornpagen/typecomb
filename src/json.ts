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

function createJsonParser<T>(schema: JsonSchemaNode): JsonParser<T> {
	const node: PNode = { tag: "Json", schema }
	const parser: JsonParser<T> = {
		_jsonSchema: schema,
		map<U>(fn: (value: T, span: Span) => U): Parser<U, "nonempty"> {
			return createParser<U, "nonempty">({ tag: "Map", inner: node, fn: eraseMap(fn) })
		}
	}
	registerParserNode(parser, node)
	return parser
}

export const json = {
	string(options?: {
		readonly pattern?: RegExp
		readonly minLength?: number
		readonly maxLength?: number
	}): JsonParser<string> {
		const schema: JsonSchemaNode = {
			tag: "String",
			...(options?.pattern !== undefined ? { pattern: options.pattern.source } : {}),
			...(options?.minLength !== undefined ? { minLength: options.minLength } : {}),
			...(options?.maxLength !== undefined ? { maxLength: options.maxLength } : {})
		}
		return createJsonParser<string>(schema)
	},

	number(options?: {
		readonly minimum?: number
		readonly maximum?: number
		readonly exclusiveMinimum?: number
		readonly exclusiveMaximum?: number
	}): JsonParser<number> {
		const schema: JsonSchemaNode = {
			tag: "Number",
			...(options?.minimum !== undefined ? { minimum: options.minimum } : {}),
			...(options?.maximum !== undefined ? { maximum: options.maximum } : {}),
			...(options?.exclusiveMinimum !== undefined
				? { exclusiveMinimum: options.exclusiveMinimum }
				: {}),
			...(options?.exclusiveMaximum !== undefined
				? { exclusiveMaximum: options.exclusiveMaximum }
				: {})
		}
		return createJsonParser<number>(schema)
	},

	integer(options?: { readonly minimum?: number; readonly maximum?: number }): JsonParser<number> {
		const schema: JsonSchemaNode = {
			tag: "Integer",
			...(options?.minimum !== undefined ? { minimum: options.minimum } : {}),
			...(options?.maximum !== undefined ? { maximum: options.maximum } : {})
		}
		return createJsonParser<number>(schema)
	},

	boolean(): JsonParser<boolean> {
		return createJsonParser<boolean>({ tag: "Boolean" })
	},

	null(): JsonParser<null> {
		return createJsonParser<null>({ tag: "Null" })
	},

	literal<const V extends string | number | boolean>(value: V): JsonParser<V> {
		return createJsonParser<V>({ tag: "Literal", value })
	},

	array<T>(
		item: JsonParser<T>,
		options?: { readonly minItems?: number; readonly maxItems?: number }
	): JsonParser<readonly T[]> {
		const schema: JsonSchemaNode = {
			tag: "Array",
			item: item._jsonSchema,
			...(options?.minItems !== undefined ? { minItems: options.minItems } : {}),
			...(options?.maxItems !== undefined ? { maxItems: options.maxItems } : {})
		}
		return createJsonParser<readonly T[]>(schema)
	},

	object<
		const Fields extends Readonly<Record<string, JsonParser<unknown>>>,
		const Opt extends keyof Fields & string = never
	>(
		fields: Fields,
		options?: { readonly optional?: readonly Opt[] }
	): JsonParser<
		{ readonly [K in Exclude<keyof Fields, Opt>]: ValueOf<Fields[K]> } & {
			readonly [K in Opt]?: ValueOf<Fields[K]>
		}
	> {
		const optionalSet = new Set<string>(options?.optional ?? [])
		const fieldList: JsonObjectField[] = []
		for (const key in fields) {
			if (Object.hasOwn(fields, key)) {
				const fieldParser = fields[key]
				if (fieldParser !== undefined) {
					fieldList.push({
						key,
						schema: fieldParser._jsonSchema,
						optional: optionalSet.has(key)
					})
				}
			}
		}
		return createJsonParser<
			{ readonly [K in Exclude<keyof Fields, Opt>]: ValueOf<Fields[K]> } & {
				readonly [K in Opt]?: ValueOf<Fields[K]>
			}
		>({
			tag: "Object",
			fields: fieldList
		})
	},

	union<const Options extends readonly [JsonParser<unknown>, ...JsonParser<unknown>[]]>(
		...options: Options
	): JsonParser<ValueOf<Options[number]>> {
		const schemas: JsonSchemaNode[] = []
		for (const opt of options) {
			schemas.push(opt._jsonSchema)
		}
		return createJsonParser<ValueOf<Options[number]>>({
			tag: "Union",
			options: schemas
		})
	}
} as const

/** Emits a strict RFC 8259 JSON Schema object suitable for OpenAI `json_schema` / hadal `%json`. */
export function toJsonSchema(node: JsonSchemaNode): Readonly<Record<string, unknown>> {
	switch (node.tag) {
		case "String": {
			const out: Record<string, unknown> = { type: "string" }
			if (node.pattern !== undefined) out["pattern"] = node.pattern
			if (node.minLength !== undefined) out["minLength"] = node.minLength
			if (node.maxLength !== undefined) out["maxLength"] = node.maxLength
			return out
		}
		case "Number": {
			const out: Record<string, unknown> = { type: "number" }
			if (node.minimum !== undefined) out["minimum"] = node.minimum
			if (node.maximum !== undefined) out["maximum"] = node.maximum
			if (node.exclusiveMinimum !== undefined) out["exclusiveMinimum"] = node.exclusiveMinimum
			if (node.exclusiveMaximum !== undefined) out["exclusiveMaximum"] = node.exclusiveMaximum
			return out
		}
		case "Integer": {
			const out: Record<string, unknown> = { type: "integer" }
			if (node.minimum !== undefined) out["minimum"] = node.minimum
			if (node.maximum !== undefined) out["maximum"] = node.maximum
			return out
		}
		case "Boolean":
			return { type: "boolean" }
		case "Null":
			return { type: "null" }
		case "Literal":
			return { const: node.value }
		case "Array": {
			const out: Record<string, unknown> = {
				type: "array",
				items: toJsonSchema(node.item)
			}
			if (node.minItems !== undefined) out["minItems"] = node.minItems
			if (node.maxItems !== undefined) out["maxItems"] = node.maxItems
			return out
		}
		case "Object": {
			const properties: Record<string, Readonly<Record<string, unknown>>> = {}
			const required: string[] = []
			for (const field of node.fields) {
				properties[field.key] = toJsonSchema(field.schema)
				if (!field.optional) {
					required.push(field.key)
				}
			}
			return {
				type: "object",
				properties,
				required,
				additionalProperties: false
			}
		}
		case "Union":
			return {
				anyOf: node.options.map((opt) => toJsonSchema(opt))
			}
		default:
			return assertNever(node)
	}
}
