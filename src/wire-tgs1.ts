// Canonical TGS1 binary grammar encoder + JS semantic ActionTable builder.
import { assertNever, GrammarError, type GrammarProblem, type Token } from "./errors.ts"
import type { GrammarDef, PrecDagSpec } from "./grammar.ts"
import { eraseMap, type ErasedMapFn } from "./internal/erased.ts"
import { compileJsonValidator, JsonSchemaViolation } from "./json.ts"
import type { JsonSchemaNode, PNode, PrecAnnotation } from "./parser.ts"
import type { Span } from "./span.ts"
import type { EncRx, TokenSetInternal } from "./tokens.ts"

const UTF8_ENC = new TextEncoder()
const EMPTY_ARR: readonly unknown[] = []
const EMPTY_BYTES = new Uint8Array(0)
const ZERO_SPAN: Span = { start: 0, end: 0 }

export interface BranchAction {
	readonly arity: number
	readonly run: (args: readonly unknown[], itemSpans: readonly Span[], span: Span) => unknown
}
export interface EncodedGrammar {
	readonly specBytes: Uint8Array
	readonly entryRuleId: number
	readonly entryName: string
	readonly entryLabel: string | null
	readonly ruleNames: readonly string[]
	readonly actions: readonly (readonly BranchAction[])[]
	readonly jsonRootSchema: JsonSchemaNode | null
	readonly hasJsonValidator: boolean
	readonly childKinds: readonly (readonly (readonly number[])[])[]
}

class BinWriter {
	private buf = new Uint8Array(256)
	private view = new DataView(this.buf.buffer)
	private pos = 0
	private take(extra: number): number {
		const start = this.pos
		const need = start + extra
		if (need > this.buf.byteLength) {
			const next = new Uint8Array(Math.max(need, this.buf.byteLength * 2))
			next.set(this.buf.subarray(0, this.pos))
			this.buf = next
			this.view = new DataView(next.buffer)
		}
		this.pos = need
		return start
	}
	u8(v: number): void {
		const i = this.take(1)
		this.view.setUint8(i, v & 0xff)
	}
	u32(v: number): void {
		const i = this.take(4)
		this.view.setUint32(i, v >>> 0, true)
	}
	u64(v: bigint): void {
		const i = this.take(8)
		this.view.setBigUint64(i, BigInt.asUintN(64, v), true)
	}
	str(s: string): void {
		const b = UTF8_ENC.encode(s)
		this.u32(b.byteLength)
		const i = this.take(b.byteLength)
		this.buf.set(b, i)
	}
	finish(): Uint8Array {
		return this.buf.slice(0, this.pos)
	}
}

function writeEncRx(w: BinWriter, rx: EncRx): void {
	switch (rx.tag) {
		case "Empty":
			return w.u8(0)
		case "Eps":
			return w.u8(1)
		case "Bytes":
			w.u8(2)
			w.u64(rx.w0)
			w.u64(rx.w1)
			w.u64(rx.w2)
			return w.u64(rx.w3)
		case "Seq":
		case "Alt":
		case "And":
			w.u8(rx.tag === "Seq" ? 3 : rx.tag === "Alt" ? 4 : 6)
			writeEncRx(w, rx.a)
			return writeEncRx(w, rx.b)
		case "Star":
		case "Not":
			w.u8(rx.tag === "Star" ? 5 : 7)
			return writeEncRx(w, rx.inner)
		case "UnicodeRange":
			w.u8(8)
			w.u32(rx.lo)
			return w.u32(rx.hi)
		default:
			assertNever(rx)
	}
}

type EncSynAst =
	| { readonly tag: "Fail" }
	| { readonly tag: "Pure" }
	| { readonly tag: "Tok"; readonly tokIdx: number }
	| { readonly tag: "Seq"; readonly a: EncSynAst; readonly b: EncSynAst }
	| { readonly tag: "Alt"; readonly a: EncSynAst; readonly b: EncSynAst }
	| {
			readonly tag: "Ref"
			readonly ruleIdx: number
			readonly forbidLo: number
			readonly forbidHi: number
	  }
	| {
			readonly tag: "Guard"
			readonly positive: 0 | 1
			readonly words: readonly bigint[]
			readonly sub: EncSynAst
	  }

/** Parser events carry a high bit on reductions. Derive expected children before erasing the AST. */
function childKinds(ast: EncSynAst): number[] {
	switch (ast.tag) {
		case "Tok":
			return [ast.tokIdx]
		case "Ref":
			return [(ast.ruleIdx | 0x80000000) >>> 0]
		case "Guard":
			return childKinds(ast.sub)
		case "Seq":
			return [...childKinds(ast.a), ...childKinds(ast.b)]
		case "Fail":
		case "Pure":
			return []
		case "Alt":
			throw new Error("Unlowered alternative in branch action")
		default:
			return assertNever(ast)
	}
}

function writeEncSynAst(w: BinWriter, ast: EncSynAst): void {
	switch (ast.tag) {
		case "Fail":
			return w.u8(0)
		case "Pure":
			return w.u8(1)
		case "Tok":
			w.u8(2)
			return w.u32(ast.tokIdx)
		case "Seq":
		case "Alt":
			w.u8(ast.tag === "Seq" ? 3 : 4)
			writeEncSynAst(w, ast.a)
			return writeEncSynAst(w, ast.b)
		case "Ref":
			w.u8(6)
			w.u32(ast.ruleIdx)
			w.u32(ast.forbidLo)
			return w.u32(ast.forbidHi)
		case "Guard":
			w.u8(7)
			w.u8(ast.positive)
			w.u32(ast.words.length)
			for (const word of ast.words) w.u64(word)
			return writeEncSynAst(w, ast.sub)
		default:
			assertNever(ast)
	}
}

function writeTokensHeader(w: BinWriter, tokens: TokenSetInternal, flags: number): void {
	w.u8(0x54)
	w.u8(0x47)
	w.u8(0x53)
	w.u8(0x31) // "TGS1"
	w.u32(flags)
	w.u32(tokens.allTokens.length)
	for (const t of tokens.allTokens) {
		w.str(t.name)
		w.u8(t.isSkip ? 1 : 0)
		w.u8(t.overlap ? 1 : 0)
		writeEncRx(w, t.rx)
	}
}

/** Encodes a minimal 1-rule `TGS1` spec so standalone `TokenSet.lex()` uses the Idris kernel lexer. */
export function encodeTokensOnlyTgs1(tokens: TokenSetInternal): Uint8Array {
	const w = new BinWriter()
	writeTokensHeader(w, tokens, 0)
	w.u32(0)
	w.u32(1)
	w.str("_lex")
	w.u8(0)
	const first = tokens.parseTokens[0]
	writeEncSynAst(w, first !== undefined ? { tag: "Tok", tokIdx: first.declIndex } : { tag: "Pure" })
	return w.finish()
}

interface ConsCell {
	readonly head: unknown
	readonly tail: ConsCell | null
}
const isCons = (x: unknown): x is ConsCell =>
	x !== null && typeof x === "object" && Object.hasOwn(x, "head") && Object.hasOwn(x, "tail")

function unwindCons(first: unknown, tail: unknown): readonly unknown[] {
	const out: unknown[] = [first]
	for (let cur = tail; isCons(cur); cur = cur.tail) out.push(cur.head)
	return out
}

const parseJsonStr = eraseMap<Token<string>, unknown>((t) => {
	try {
		return JSON.parse(t.text)
	} catch {
		return t.text
	}
})
const parseJsonNum = eraseMap<Token<string>, number>((t) => Number(t.text))

function withJsonValidator(schema: JsonSchemaNode, inner: BranchAction): BranchAction {
	const validate = compileJsonValidator(schema)
	return {
		arity: inner.arity,
		run(args, spans, span) {
			const val = inner.run(args, spans, span)
			const err = validate(val)
			if (err !== null) throw new JsonSchemaViolation(`JSON schema violated: ${err}`, err, span)
			return val
		}
	}
}

function findTokDecl(
	tokens: TokenSetInternal,
	lit: string | null,
	names: readonly string[]
): number {
	if (lit !== null)
		for (const m of tokens.parseTokens) if (m.constantString === lit) return m.declIndex
	for (const name of names) {
		const pid = tokens.kindToId.get(name)
		if (pid !== undefined) return tokens.declByParseId[pid] ?? -1
	}
	return -1
}

function extractStaticTags(
	node: PNode,
	def: GrammarDef,
	visited: Set<string>
): readonly { readonly tagValue: string; readonly parserNode: PNode }[] | null {
	if (node.tag === "Succeed")
		return typeof node.value === "string" ? [{ tagValue: node.value, parserNode: node }] : null
	if (node.tag === "Alt") {
		const out: { readonly tagValue: string; readonly parserNode: PNode }[] = []
		for (const opt of node.options) {
			const sub = extractStaticTags(opt, def, visited)
			if (sub === null) return null
			out.push(...sub)
		}
		return out
	}
	if (node.tag === "Label" || node.tag === "Hide")
		return extractStaticTags(node.inner, def, visited)
	if (node.tag === "NotFollowedBy") {
		return (
			extractStaticTags(node.inner, def, visited)?.map((e) => ({
				tagValue: e.tagValue,
				parserNode: { tag: "NotFollowedBy", inner: e.parserNode, kinds: node.kinds }
			})) ?? null
		)
	}
	if (node.tag === "Map") {
		let arg: unknown
		if (node.fn.length === 0) arg = undefined
		else if (node.inner.tag === "Succeed") arg = node.inner.value
		else if (node.inner.tag === "Tok") {
			const pid = def.tokens.kindToId.get(node.inner.kind)
			const meta = pid !== undefined ? def.tokens.parseTokens[pid] : undefined
			if (meta === undefined || meta.constantString === null) return null
			arg = {
				kind: node.inner.kind,
				span: ZERO_SPAN,
				origin: "source",
				bytes: EMPTY_BYTES,
				text: meta.constantString
			}
		} else return null
		try {
			const r = node.fn(arg, ZERO_SPAN)
			return typeof r === "string" ? [{ tagValue: r, parserNode: node.inner }] : null
		} catch {
			return null
		}
	}
	if (node.tag === "Ref") {
		if (node.grammar !== def.id || node.refOpts !== null || visited.has(node.rule)) return null
		const body = def.rules.get(node.rule)
		return body?.tag === "Plain"
			? extractStaticTags(body.node, def, new Set([...visited, node.rule]))
			: null
	}
	return null
}

type EncPrecTag =
	| { readonly tag: "Closed" }
	| { readonly tag: "InGroup"; readonly g: number }
	| { readonly tag: "Asymmetric"; readonly l: number; readonly r: number }
interface EncPrecBranch {
	readonly origBranch: number
	readonly prec: EncPrecTag
	readonly ast: EncSynAst
}
type EncRuleBody =
	| { readonly tag: "Plain"; readonly branches: readonly EncSynAst[] }
	| {
			readonly tag: "Prec"
			readonly nGroups: number
			readonly incomp: 0 | 1
			readonly assocs: readonly (0 | 1 | 2)[]
			readonly edges: readonly (readonly [number, number])[]
			readonly branches: readonly EncPrecBranch[]
	  }
interface FlatBranch {
	readonly ast: EncSynAst
	readonly action: BranchAction
}

const assocCode = (a: "left" | "right" | "nonAssoc" | undefined): 0 | 1 | 2 =>
	a === "right" ? 1 : a === "nonAssoc" ? 2 : 0
const tokAst = (tokIdx: number): EncSynAst => ({ tag: "Tok", tokIdx })
const refAst = (ruleIdx: number, forbidLo = 0, forbidHi = 0): EncSynAst => ({
	tag: "Ref",
	ruleIdx,
	forbidLo,
	forbidHi
})
// Keep depth logarithmic through both host traversal and the kernel's prefix decoder.
function balancedAst(tag: "Seq" | "Alt", parts: readonly EncSynAst[]): EncSynAst {
	const combine = (start: number, end: number): EncSynAst => {
		if (end - start < 2) return parts[start] ?? (tag === "Seq" ? { tag: "Pure" } : { tag: "Fail" })
		const mid = Math.floor((start + end) / 2)
		return { tag, a: combine(start, mid), b: combine(mid, end) }
	}
	return combine(0, parts.length)
}
const seqAst = (parts: readonly EncSynAst[]): EncSynAst => balancedAst("Seq", parts)
const altAst = (parts: readonly EncSynAst[]): EncSynAst => balancedAst("Alt", parts)
const composeMap = (outer: ErasedMapFn, inner: ErasedMapFn | null): ErasedMapFn =>
	inner === null ? outer : (v, span) => outer(inner(v, span), span)

function detectDagCycle(
	nG: number,
	edges: readonly (readonly [number, number])[],
	names: readonly string[]
): readonly string[] | null {
	const adj: number[][] = Array.from({ length: nG }, () => [])
	for (const [u, v] of edges) adj[u]?.push(v)
	const color = new Uint8Array(nG)
	const stack: number[] = []
	const dfs = (u: number): readonly string[] | null => {
		color[u] = 1
		stack.push(u)
		for (const v of adj[u] ?? []) {
			if (color[v] === 1)
				return [...stack.slice(stack.indexOf(v)), v].map((i) => names[i] ?? String(i))
			if (color[v] === 0) {
				const hit = dfs(v)
				if (hit !== null) return hit
			}
		}
		stack.pop()
		color[u] = 2
		return null
	}
	for (let i = 0; i < nG; i += 1)
		if (color[i] === 0) {
			const hit = dfs(i)
			if (hit !== null) return hit
		}
	return null
}

/** Lowers `GrammarDef` + `entry` into canonical `TGS1` binary bytes + JS `ActionTable`. */
export function encodeGrammarToTgs1(
	def: GrammarDef,
	entry: string,
	options?: { readonly strictShadowing?: boolean }
): EncodedGrammar {
	const problems: GrammarProblem[] = []
	const nWords = Math.max(1, Math.ceil(def.tokens.allTokens.length / 64))
	const userRuleIds = new Map<string, number>()
	const ruleNames: string[] = []
	const ruleBodies: (EncRuleBody | null)[] = []
	const ruleActions: BranchAction[][] = []
	const jsonRoots = new Map<string, JsonSchemaNode>()

	for (const name of def.ruleOrder) {
		userRuleIds.set(name, ruleNames.length)
		ruleNames.push(name)
		if (def.labels.get(name) === "") problems.push({ _tag: "EmptyLabel", rule: name })
		ruleBodies.push(null)
		ruleActions.push([])
		const body = def.rules.get(name)
		if (body?.tag === "Plain" && body.node.tag === "Json") jsonRoots.set(name, body.node.schema)
	}
	const entryRuleId = userRuleIds.get(entry)
	if (entryRuleId === undefined) throw new RangeError(`Unknown entry rule "${entry}"`)

	const ruleForbidMasks = new Map<string, Map<string, bigint>>()
	for (const name of def.ruleOrder) {
		const body = def.rules.get(name)
		if (body?.tag !== "Branches") continue
		const tagMap = new Map<string, bigint>()
		for (let i = 0; i < Math.min(body.branches.length, 64); i += 1) {
			const br = body.branches[i]
			if (br === undefined) continue
			const bit = 1n << BigInt(i)
			if (br.branchTag !== null) tagMap.set(br.branchTag, (tagMap.get(br.branchTag) ?? 0n) | bit)
			if (br.prec?.tag === "Group")
				tagMap.set(br.prec.group, (tagMap.get(br.prec.group) ?? 0n) | bit)
		}
		ruleForbidMasks.set(name, tagMap)
	}

	let auxId = 0
	let sharedJsonValRuleId: number | null = null
	const reserveRule = (prefix: string): number => {
		const id = ruleNames.length
		ruleNames.push(`${prefix}#${auxId++}`)
		ruleBodies.push(null)
		ruleActions.push([])
		return id
	}
	const setPlain = (id: number, bs: readonly FlatBranch[]): number => {
		ruleBodies[id] = { tag: "Plain", branches: bs.map((b) => b.ast) }
		ruleActions[id] = bs.map((b) => b.action)
		return id
	}
	const allocPlain = (prefix: string, bs: readonly FlatBranch[]): number =>
		setPlain(reserveRule(prefix), bs)
	const tokDecl = (kind: string, owner: string): number => {
		const pid = def.tokens.kindToId.get(kind)
		if (pid !== undefined) return def.tokens.declByParseId[pid] ?? 0
		problems.push({ _tag: "UnknownTokenKind", rule: owner, kind })
		return 0
	}
	const reqJsonTok = (lit: string | null, names: readonly string[], owner: string): number => {
		const d = findTokDecl(def.tokens, lit, names)
		if (d >= 0) return d
		problems.push({ _tag: "UnknownTokenKind", rule: owner, kind: names[0] ?? lit ?? "JsonTok" })
		return 0
	}
	const makeGuard = (kinds: readonly string[], owner: string): EncSynAst => {
		const words = Array.from({ length: nWords }, () => 0n)
		for (const k of kinds) {
			const d = tokDecl(k, owner)
			if (words[d >>> 6] !== undefined)
				words[d >>> 6] = (words[d >>> 6] ?? 0n) | (1n << BigInt(d & 63))
		}
		return { tag: "Guard", positive: 0, words, sub: { tag: "Pure" } }
	}

	interface Atom {
		readonly ast: EncSynAst | null
		readonly constVal?: unknown
		readonly mapFn: ErasedMapFn | null
	}

	function lowerListBranches(
		owner: string,
		item: Atom,
		sep: Atom | null,
		allowEmpty: boolean
	): FlatBranch[] {
		const iA = item.ast !== null ? 1 : 0
		const sA = sep !== null && sep.ast !== null ? 1 : 0
		const tailId = reserveRule(`${owner}#t`)
		const tRef = refAst(tailId)
		const stepParts = [sep?.ast ?? null, item.ast, tRef].filter((x): x is EncSynAst => x !== null)
		const readItem = (a: readonly unknown[], s: readonly Span[], sp: Span, idx: number): unknown =>
			iA === 0 ? item.constVal : item.mapFn !== null ? item.mapFn(a[idx], s[idx] ?? sp) : a[idx]
		setPlain(tailId, [
			{
				ast: seqAst(stepParts),
				action: {
					arity: sA + iA + 1,
					run: (a, s, sp) => ({ head: readItem(a, s, sp, sA), tail: a[sA + iA] })
				}
			},
			{ ast: { tag: "Pure" }, action: { arity: 0, run: () => null } }
		])
		const head: FlatBranch = {
			ast: item.ast !== null ? seqAst([item.ast, tRef]) : tRef,
			action: { arity: iA + 1, run: (a, s, sp) => unwindCons(readItem(a, s, sp, 0), a[iA]) }
		}
		return allowEmpty
			? [head, { ast: { tag: "Pure" }, action: { arity: 0, run: () => EMPTY_ARR } }]
			: [head]
	}

	function getJsonValueRule(owner: string): number {
		if (sharedJsonValRuleId !== null) return sharedJsonValRuleId
		const valId = reserveRule("json#val")
		sharedJsonValRuleId = valId
		const t = (lit: string | null, names: readonly string[]) =>
			tokAst(reqJsonTok(lit, names, owner))
		const [lBrace, rBrace, lBrack, rBrack, colon, comma, str, num, tr, fa, nl] = [
			t("{", ["LBrace", "LBRACE"]),
			t("}", ["RBrace", "RBRACE"]),
			t("[", ["LBracket", "LBRACKET"]),
			t("]", ["RBracket", "RBRACKET"]),
			t(":", ["Colon", "COLON"]),
			t(",", ["Comma", "COMMA"]),
			t(null, ["String", "Str", "JsonString", "STRING"]),
			t(null, ["Number", "Num", "JsonNumber", "NUMBER", "Int"]),
			t("true", ["True", "TRUE"]),
			t("false", ["False", "FALSE"]),
			t("null", ["Null", "NULL"])
		]
		const commaAtom: Atom = { ast: comma ?? { tag: "Fail" }, mapFn: null }
		const pairId = allocPlain("json#pair", [
			{
				ast: seqAst([str ?? { tag: "Fail" }, colon ?? { tag: "Fail" }, refAst(valId)]),
				action: {
					arity: 3,
					run: (a, _s, sp) => {
						const k = parseJsonStr(a[0], sp)
						return [typeof k === "string" ? k : String(k), a[2]]
					}
				}
			}
		])
		const pairsId = allocPlain(
			"json#pairs",
			lowerListBranches("json", { ast: refAst(pairId), mapFn: null }, commaAtom, true)
		)
		const itemsId = allocPlain(
			"json#items",
			lowerListBranches("json", { ast: refAst(valId), mapFn: null }, commaAtom, true)
		)
		return setPlain(valId, [
			{
				ast: seqAst([lBrace ?? { tag: "Fail" }, refAst(pairsId), rBrace ?? { tag: "Fail" }]),
				action: {
					arity: 3,
					run: (a) => {
						const obj: Record<string, unknown> = {}
						if (Array.isArray(a[1]))
							for (const p of a[1])
								if (Array.isArray(p) && typeof p[0] === "string") obj[p[0]] = p[1]
						return obj
					}
				}
			},
			{
				ast: seqAst([lBrack ?? { tag: "Fail" }, refAst(itemsId), rBrack ?? { tag: "Fail" }]),
				action: { arity: 3, run: (a) => a[1] }
			},
			{
				ast: str ?? { tag: "Fail" },
				action: { arity: 1, run: (a, _s, sp) => parseJsonStr(a[0], sp) }
			},
			{
				ast: num ?? { tag: "Fail" },
				action: { arity: 1, run: (a, _s, sp) => parseJsonNum(a[0], sp) }
			},
			{ ast: tr ?? { tag: "Fail" }, action: { arity: 1, run: () => true } },
			{ ast: fa ?? { tag: "Fail" }, action: { arity: 1, run: () => false } },
			{ ast: nl ?? { tag: "Fail" }, action: { arity: 1, run: () => null } }
		])
	}

	function lowerAtom(node: PNode, owner: string): Atom {
		switch (node.tag) {
			case "Tok":
				return { ast: tokAst(tokDecl(node.kind, owner)), mapFn: null }
			case "Ref": {
				if (node.grammar !== def.id) {
					problems.push({ _tag: "ForeignRule", from: owner, name: node.rule })
					return { ast: { tag: "Pure" }, mapFn: null }
				}
				const targetId = userRuleIds.get(node.rule)
				if (targetId === undefined) {
					problems.push({ _tag: "UndefinedRule", from: owner, name: node.rule })
					return { ast: { tag: "Pure" }, mapFn: null }
				}
				let mask = 0n
				for (const tag of node.refOpts?.forbid ?? []) {
					const bits = ruleForbidMasks.get(node.rule)?.get(tag)
					if (bits === undefined)
						problems.push({ _tag: "UnknownForbidTag", from: owner, target: node.rule, tag })
					else mask |= bits
				}
				return {
					ast: refAst(targetId, Number(mask & 0xffff_ffffn), Number((mask >> 32n) & 0xffff_ffffn)),
					mapFn: null
				}
			}
			case "Succeed":
				return { ast: null, constVal: node.value, mapFn: null }
			case "Map": {
				const inner = lowerAtom(node.inner, owner)
				return inner.ast === null
					? { ast: null, constVal: node.fn(inner.constVal, ZERO_SPAN), mapFn: null }
					: { ast: inner.ast, mapFn: composeMap(node.fn, inner.mapFn) }
			}
			case "Label":
			case "Hide":
				return lowerAtom(node.inner, owner)
			case "NotFollowedBy": {
				const inner = lowerAtom(node.inner, owner)
				const g = makeGuard(node.kinds, owner)
				return inner.ast === null
					? {
							ast: refAst(
								allocPlain(owner, [{ ast: g, action: { arity: 0, run: () => inner.constVal } }])
							),
							mapFn: null
						}
					: { ast: { tag: "Seq", a: inner.ast, b: g }, mapFn: inner.mapFn }
			}
			default:
				return { ast: refAst(allocPlain(owner, lowerBranches(node, owner))), mapFn: null }
		}
	}

	function lowerBranches(node: PNode, owner: string): FlatBranch[] {
		switch (node.tag) {
			case "Tok":
			case "Ref":
			case "Succeed": {
				const atom = lowerAtom(node, owner)
				return [
					{
						ast: atom.ast ?? { tag: "Pure" },
						action:
							atom.ast !== null
								? { arity: 1, run: (a) => a[0] }
								: { arity: 0, run: () => atom.constVal }
					}
				]
			}
			case "Map":
				return lowerBranches(node.inner, owner).map((b) => ({
					ast: b.ast,
					action: { arity: b.action.arity, run: (a, s, sp) => node.fn(b.action.run(a, s, sp), sp) }
				}))
			case "Label":
			case "Hide":
				return lowerBranches(node.inner, owner)
			case "NotFollowedBy": {
				const g = makeGuard(node.kinds, owner)
				return lowerBranches(node.inner, owner).map((b) => ({
					ast: b.ast.tag === "Pure" ? g : { tag: "Seq", a: b.ast, b: g },
					action: b.action
				}))
			}
			case "Alt":
				return node.options.flatMap((o) => lowerBranches(o, owner))
			case "Seq": {
				const asts: EncSynAst[] = []
				const slots: (
					| { readonly k: "arg"; readonly i: number; readonly fn: ErasedMapFn | null }
					| { readonly k: "const"; readonly v: unknown }
				)[] = []
				let arity = 0
				for (const part of node.parts) {
					const atom = lowerAtom(part, owner)
					if (atom.ast === null) slots.push({ k: "const", v: atom.constVal })
					else {
						asts.push(atom.ast)
						slots.push({ k: "arg", i: arity++, fn: atom.mapFn })
					}
				}
				return [
					{
						ast: seqAst(asts),
						action: {
							arity,
							run: (a, s, sp) =>
								slots.map((sl) =>
									sl.k === "const" ? sl.v : sl.fn !== null ? sl.fn(a[sl.i], s[sl.i] ?? sp) : a[sl.i]
								)
						}
					}
				]
			}
			case "Opt":
				return [
					...lowerBranches(node.inner, owner),
					{ ast: { tag: "Pure" }, action: { arity: 0, run: () => null } }
				]
			case "Many":
				return lowerListBranches(owner, lowerAtom(node.inner, owner), null, node.min === 0)
			case "SepBy":
				return lowerListBranches(
					owner,
					lowerAtom(node.item, owner),
					lowerAtom(node.sep, owner),
					node.min === 0
				)
			case "Select": {
				const tags = extractStaticTags(node.tagNode, def, new Set())
				if (tags === null) {
					problems.push({
						_tag: "KernelError",
						message: `Rule "${owner}": select() tag must be statically enumerable`
					})
					return [{ ast: { tag: "Fail" }, action: { arity: 0, run: () => undefined } }]
				}
				return tags.flatMap((tb) => {
					const c = node.cases.get(tb.tagValue)
					if (c === undefined) return []
					return lowerBranches(
						{
							tag: "Map",
							inner: { tag: "Seq", parts: [tb.parserNode, c] },
							fn: eraseMap<readonly [unknown, unknown], unknown>(([, v]) => v)
						},
						owner
					)
				})
			}
			case "Json":
				return [
					{
						ast: refAst(getJsonValueRule(owner)),
						action: withJsonValidator(node.schema, { arity: 1, run: (a) => a[0] })
					}
				]
			default:
				return assertNever(node)
		}
	}

	function lowerPrecRule(
		ruleName: string,
		dagSpec: PrecDagSpec | undefined,
		rawBranches: readonly { readonly node: PNode; readonly prec: PrecAnnotation | null }[]
	): { readonly body: EncRuleBody; readonly actions: BranchAction[] } {
		if (!rawBranches.some((b) => b.prec !== null) && dagSpec === undefined) {
			const flat = rawBranches.flatMap((b) => lowerBranches(b.node, ruleName))
			return {
				body: { tag: "Plain", branches: flat.map((b) => b.ast) },
				actions: flat.map((b) => b.action)
			}
		}
		let usesNum = false
		let usesGrp = dagSpec !== undefined
		for (let i = 0; i < rawBranches.length; i += 1) {
			const p = rawBranches[i]?.prec
			if (p === null || p === undefined) continue
			if (p.tag === "Numeric") {
				usesNum = true
				if (!Number.isFinite(p.level))
					problems.push({ _tag: "PrecLevelNotFinite", rule: ruleName, branch: i })
			} else if (p.tag === "Group") usesGrp = true
			else {
				if (typeof p.left === "number" || typeof p.right === "number") usesNum = true
				if (typeof p.left === "string" || typeof p.right === "string") usesGrp = true
			}
		}
		if (usesNum && usesGrp) problems.push({ _tag: "PrecMixedNumericAndDag", rule: ruleName })

		const gNames: string[] = []
		const gIdx = new Map<string, number>()
		const assocs: (0 | 1 | 2)[] = []
		const edges: (readonly [number, number])[] = []
		const incomp: 0 | 1 = usesGrp && !usesNum && dagSpec?.incomparable === "ambiguous" ? 1 : 0

		if (usesGrp && !usesNum && dagSpec !== undefined) {
			for (const [nm, sp] of Object.entries(dagSpec.groups)) {
				gIdx.set(nm, gNames.length)
				gNames.push(nm)
				assocs.push(assocCode(sp.assoc))
			}
			for (const [nm, sp] of Object.entries(dagSpec.groups)) {
				const u = gIdx.get(nm)
				if (u === undefined) continue
				for (const looser of sp.tighterThan ?? []) {
					const v = gIdx.get(looser)
					if (v === undefined)
						problems.push({ _tag: "PrecUnknownGroup", rule: ruleName, group: looser })
					else edges.push([u, v])
				}
			}
			const cyc = detectDagCycle(gNames.length, edges, gNames)
			if (cyc !== null) problems.push({ _tag: "PrecDagCycle", rule: ruleName, cycle: cyc })
		} else {
			const lvlAssoc = new Map<number, "left" | "right" | "nonAssoc">()
			const lvls = new Set<number>()
			for (const { prec: p } of rawBranches) {
				if (p?.tag === "Numeric") {
					lvls.add(p.level)
					const prev = lvlAssoc.get(p.level)
					if (prev !== undefined && prev !== p.assoc)
						problems.push({ _tag: "PrecMixedAssoc", rule: ruleName, level: p.level })
					else lvlAssoc.set(p.level, p.assoc)
				} else if (p?.tag === "Asymmetric") {
					if (typeof p.left === "number") lvls.add(p.left)
					if (typeof p.right === "number") lvls.add(p.right)
				}
			}
			const sorted = [...lvls].toSorted((a, b) => a - b)
			for (let i = 0; i < sorted.length; i += 1) {
				const l = sorted[i]
				if (l === undefined) continue
				gIdx.set(String(l), i)
				gNames.push(String(l))
				assocs.push(assocCode(lvlAssoc.get(l)))
				if (i > 0) edges.push([i, i - 1])
			}
		}

		const lookup = (k: number | string): number => {
			const idx = gIdx.get(String(k))
			if (idx !== undefined) return idx
			problems.push({ _tag: "PrecUnknownGroup", rule: ruleName, group: String(k) })
			return 0
		}
		const encBranches: EncPrecBranch[] = []
		const actions: BranchAction[] = []
		for (const br of rawBranches) {
			const p = br.prec
			const precTag: EncPrecTag =
				p === null
					? { tag: "Closed" }
					: p.tag === "Numeric"
						? { tag: "InGroup", g: lookup(p.level) }
						: p.tag === "Group"
							? { tag: "InGroup", g: lookup(p.group) }
							: { tag: "Asymmetric", l: lookup(p.left), r: lookup(p.right) }
			const lowered = lowerBranches(br.node, ruleName)
			const origBranch = actions.length
			if (lowered.length === 1 && lowered[0] !== undefined) {
				actions.push(lowered[0].action)
				encBranches.push({ origBranch, prec: precTag, ast: lowered[0].ast })
			} else {
				actions.push({ arity: 1, run: (a) => a[0] })
				encBranches.push({ origBranch, prec: precTag, ast: refAst(allocPlain(ruleName, lowered)) })
			}
		}
		return {
			body: { tag: "Prec", nGroups: gNames.length, incomp, assocs, edges, branches: encBranches },
			actions
		}
	}

	for (let i = 0; i < def.ruleOrder.length; i += 1) {
		const name = def.ruleOrder[i]
		const body = name !== undefined ? def.rules.get(name) : undefined
		if (name === undefined || body === undefined) continue
		if (body.tag === "Plain") setPlain(i, lowerBranches(body.node, name))
		else {
			const res = lowerPrecRule(name, def.precedence.get(name), body.branches)
			ruleBodies[i] = res.body
			ruleActions[i] = res.actions
		}
	}
	const firstProb = problems[0]
	if (firstProb !== undefined) throw new GrammarError([firstProb, ...problems.slice(1)])

	const w = new BinWriter()
	writeTokensHeader(w, def.tokens, options?.strictShadowing === true ? 2 : 0)
	w.u32(entryRuleId)
	w.u32(ruleNames.length)
	for (let i = 0; i < ruleNames.length; i += 1) {
		w.str(ruleNames[i] ?? `r${i}`)
		const body = ruleBodies[i]
		if (body === undefined || body === null) {
			w.u8(0)
			w.u8(0)
		} else if (body.tag === "Plain") {
			w.u8(0)
			writeEncSynAst(w, altAst(body.branches))
		} else {
			w.u8(1)
			w.u32(body.nGroups)
			w.u8(body.incomp)
			for (const a of body.assocs) w.u8(a)
			w.u32(body.edges.length)
			for (const [t, l] of body.edges) {
				w.u32(t)
				w.u32(l)
			}
			w.u32(body.branches.length)
			for (const br of body.branches) {
				w.u32(br.origBranch)
				if (br.prec.tag === "Closed") w.u8(0)
				else if (br.prec.tag === "InGroup") {
					w.u8(1)
					w.u32(br.prec.g)
				} else {
					w.u8(2)
					w.u32(br.prec.l)
					w.u32(br.prec.r)
				}
				writeEncSynAst(w, br.ast)
			}
		}
	}

	const children = ruleBodies.map((body) =>
		body === null
			? []
			: body.tag === "Plain"
				? body.branches.map(childKinds)
				: body.branches.map((br) => childKinds(br.ast))
	)
	const reachable = new Set([entryRuleId])
	if (sharedJsonValRuleId !== null) {
		for (const ruleId of reachable) {
			for (const kinds of children[ruleId] ?? []) {
				for (const child of kinds) {
					if (child >= 0x80000000) reachable.add(child & 0x7fffffff)
				}
			}
		}
	}
	return {
		specBytes: w.finish(),
		entryRuleId,
		entryName: entry,
		entryLabel: def.labels.get(entry) ?? null,
		ruleNames,
		actions: ruleActions,
		hasJsonValidator: sharedJsonValRuleId !== null && reachable.has(sharedJsonValRuleId),
		childKinds: children,
		jsonRootSchema: jsonRoots.get(entry) ?? null
	}
}
