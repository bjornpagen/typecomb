import { assertNever } from "../errors.ts"
import { effectiveCharClass } from "./regex-parse.ts"
import type { CharClass, RegexAst } from "./types.ts"
import { charClassToUtf8Sequences, encodeScalarUtf8, VALID_UTF8_SEQUENCES } from "./utf8-ranges.ts"
import type { ByteRange, Utf8ByteSequence } from "./utf8-ranges.ts"

export const MAX_EXPR_NODES = 1_048_576 // 2^20

export const EMPTY_ID = 0
export const NOTHING_ID = 1
export const ANY_STAR_ID = 2

export class AutomatonTooLargeError extends Error {
	readonly kind: string | null
	readonly exprNodes: number
	readonly dfaStates: number

	constructor(kind: string | null, exprNodes: number, dfaStates: number) {
		super(`Token automaton too large (exprNodes=${exprNodes}, dfaStates=${dfaStates})`)
		this.name = "AutomatonTooLargeError"
		this.kind = kind
		this.exprNodes = exprNodes
		this.dfaStates = dfaStates
	}
}

export type ExprNode =
	| { readonly tag: "Empty" }
	| { readonly tag: "Nothing" }
	| { readonly tag: "AnyStar" }
	| { readonly tag: "Bytes"; readonly byteSetId: number }
	| { readonly tag: "Concat"; readonly head: number; readonly tail: number }
	| { readonly tag: "Or"; readonly children: readonly number[] }
	| { readonly tag: "And"; readonly children: readonly number[] }
	| { readonly tag: "Not"; readonly inner: number }
	| { readonly tag: "Star"; readonly inner: number }

export interface ByteMinterms {
	readonly classes: number
	readonly byteClass: Uint8Array
	readonly classRep: Uint8Array
}

function byteSetKey(words: Uint32Array): string {
	return `${words[0] ?? 0}:${words[1] ?? 0}:${words[2] ?? 0}:${words[3] ?? 0}:${words[4] ?? 0}:${words[5] ?? 0}:${words[6] ?? 0}:${words[7] ?? 0}`
}

function byteSetFirstByteWords(words: Uint32Array): number {
	for (let w = 0; w < 8; w += 1) {
		const val = words[w] ?? 0
		if (val !== 0) {
			for (let bit = 0; bit < 32; bit += 1) {
				if (((val >>> bit) & 1) !== 0) {
					return (w << 5) | bit
				}
			}
		}
	}
	return -1
}

function byteSetIsEmptyWords(words: Uint32Array): boolean {
	return (
		(words[0] ?? 0) === 0 &&
		(words[1] ?? 0) === 0 &&
		(words[2] ?? 0) === 0 &&
		(words[3] ?? 0) === 0 &&
		(words[4] ?? 0) === 0 &&
		(words[5] ?? 0) === 0 &&
		(words[6] ?? 0) === 0 &&
		(words[7] ?? 0) === 0
	)
}

function byteSetIsFullWords(words: Uint32Array): boolean {
	return (
		(words[0] ?? 0) === 0xffffffff &&
		(words[1] ?? 0) === 0xffffffff &&
		(words[2] ?? 0) === 0xffffffff &&
		(words[3] ?? 0) === 0xffffffff &&
		(words[4] ?? 0) === 0xffffffff &&
		(words[5] ?? 0) === 0xffffffff &&
		(words[6] ?? 0) === 0xffffffff &&
		(words[7] ?? 0) === 0xffffffff
	)
}

function addRangeToWords(words: Uint32Array, lo: number, hi: number): void {
	const start = Math.max(0, lo)
	const end = Math.min(255, hi)
	for (let b = start; b <= end; b += 1) {
		const w = b >>> 5
		words[w] = ((words[w] ?? 0) | (1 << (b & 31))) >>> 0
	}
}

export class ExprStore {
	private readonly byteSets: Uint32Array[] = []
	private readonly byteSetMap = new Map<string, number>()
	private readonly emptyByteSetId: number
	private readonly allByteSetId: number

	private readonly nodes: ExprNode[] = []
	private readonly nullableFlags: boolean[] = []
	private readonly internMap = new Map<string, number>()

	private readonly derivByClassCache = new Map<number, Int32Array>()
	private classRep: Uint8Array | null = null
	private currentKind: string | null = null

	readonly utf8StarId: number

	constructor() {
		const emptyWords = new Uint32Array(8)
		this.emptyByteSetId = this.internByteSet(emptyWords)
		const allWords = new Uint32Array(8)
		allWords.fill(0xffffffff)
		this.allByteSetId = this.internByteSet(allWords)

		// Pre-register canonical constants at IDs 0, 1, 2
		this.nodes.push({ tag: "Empty" })
		this.nullableFlags.push(true)
		this.nodes.push({ tag: "Nothing" })
		this.nullableFlags.push(false)
		this.nodes.push({ tag: "AnyStar" })
		this.nullableFlags.push(true)

		// Exact valid-UTF-8 byte language (UTF8*)
		const utf8ScalarExpr = this.compileUtf8Sequences(VALID_UTF8_SEQUENCES)
		this.utf8StarId = this.mkStar(utf8ScalarExpr)
	}

	get nodeCount(): number {
		return this.nodes.length
	}

	setCurrentKind(kind: string | null): void {
		this.currentKind = kind
	}

	getNode(id: number): ExprNode {
		const node = this.nodes[id]
		if (node === undefined) {
			throw new RangeError(`Invalid ExprId ${id}`)
		}
		return node
	}

	isNullable(id: number): boolean {
		return this.nullableFlags[id] === true
	}

	getByteSetWords(bsId: number): Uint32Array {
		const words = this.byteSets[bsId]
		if (words === undefined) {
			throw new RangeError(`Invalid ByteSetId ${bsId}`)
		}
		return words
	}

	internByteSet(words: Uint32Array): number {
		const key = byteSetKey(words)
		const existing = this.byteSetMap.get(key)
		if (existing !== undefined) return existing
		const id = this.byteSets.length
		this.byteSets.push(words)
		this.byteSetMap.set(key, id)
		return id
	}

	byteSetFromRange(lo: number, hi: number): number {
		const words = new Uint32Array(8)
		addRangeToWords(words, lo, hi)
		return this.internByteSet(words)
	}

	byteSetHas(bsId: number, byte: number): boolean {
		const words = this.byteSets[bsId]
		if (words === undefined) return false
		return (((words[byte >>> 5] ?? 0) >>> (byte & 31)) & 1) !== 0
	}

	byteSetUnion(a: number, b: number): number {
		if (a === b) return a
		if (a === this.emptyByteSetId) return b
		if (b === this.emptyByteSetId) return a
		if (a === this.allByteSetId || b === this.allByteSetId) return this.allByteSetId
		const wa = this.getByteSetWords(a)
		const wb = this.getByteSetWords(b)
		const out = new Uint32Array(8)
		for (let i = 0; i < 8; i += 1) {
			out[i] = ((wa[i] ?? 0) | (wb[i] ?? 0)) >>> 0
		}
		return this.internByteSet(out)
	}

	byteSetIntersect(a: number, b: number): number {
		if (a === b) return a
		if (a === this.emptyByteSetId || b === this.emptyByteSetId) return this.emptyByteSetId
		if (a === this.allByteSetId) return b
		if (b === this.allByteSetId) return a
		const wa = this.getByteSetWords(a)
		const wb = this.getByteSetWords(b)
		const out = new Uint32Array(8)
		for (let i = 0; i < 8; i += 1) {
			out[i] = ((wa[i] ?? 0) & (wb[i] ?? 0)) >>> 0
		}
		return this.internByteSet(out)
	}

	private internNode(key: string, node: ExprNode, nullable: boolean): number {
		const existing = this.internMap.get(key)
		if (existing !== undefined) return existing
		if (this.nodes.length >= MAX_EXPR_NODES) {
			throw new AutomatonTooLargeError(this.currentKind, this.nodes.length, 0)
		}
		const id = this.nodes.length
		this.nodes.push(node)
		this.nullableFlags.push(nullable)
		this.internMap.set(key, id)
		return id
	}

	mkBytes(bsId: number): number {
		if (bsId === this.emptyByteSetId) return NOTHING_ID
		return this.internNode(`B:${bsId}`, { tag: "Bytes", byteSetId: bsId }, false)
	}

	mkNot(r: number): number {
		if (r === NOTHING_ID) return ANY_STAR_ID
		if (r === ANY_STAR_ID) return NOTHING_ID
		const node = this.getNode(r)
		if (node.tag === "Not") return node.inner
		return this.internNode(`!:${r}`, { tag: "Not", inner: r }, !this.isNullable(r))
	}

	mkStar(r: number): number {
		if (r === EMPTY_ID || r === NOTHING_ID) return EMPTY_ID
		if (r === ANY_STAR_ID) return ANY_STAR_ID
		const node = this.getNode(r)
		if (node.tag === "Star") return r
		if (node.tag === "Bytes" && node.byteSetId === this.allByteSetId) return ANY_STAR_ID
		if (node.tag === "Or" && node.children[0] === EMPTY_ID) {
			const stripped = node.children.slice(1)
			const withoutEmpty = stripped.length === 1 ? (stripped[0] ?? NOTHING_ID) : this.mkOr(stripped)
			return this.mkStar(withoutEmpty)
		}
		return this.internNode(`*:${r}`, { tag: "Star", inner: r }, true)
	}

	mkConcat(a: number, b: number): number {
		if (a === NOTHING_ID || b === NOTHING_ID) return NOTHING_ID
		if (a === EMPTY_ID) return b
		if (b === EMPTY_ID) return a

		// Iteratively right-associate nested left Concats
		const leftParts: number[] = []
		let cur = a
		while (true) {
			const node = this.getNode(cur)
			if (node.tag === "Concat") {
				leftParts.push(node.head)
				cur = node.tail
			} else {
				leftParts.push(cur)
				break
			}
		}

		let acc = b
		for (let i = leftParts.length - 1; i >= 0; i -= 1) {
			const head = leftParts[i]
			if (head === undefined) continue
			acc = this.mkConcatDirect(head, acc)
			if (acc === NOTHING_ID) return NOTHING_ID
		}
		return acc
	}

	private mkConcatDirect(head: number, tail: number): number {
		if (head === NOTHING_ID || tail === NOTHING_ID) return NOTHING_ID
		if (head === EMPTY_ID) return tail
		if (tail === EMPTY_ID) return head
		if (head === ANY_STAR_ID && tail === ANY_STAR_ID) return ANY_STAR_ID
		if (head === tail) {
			const hn = this.getNode(head)
			if (hn.tag === "Star") return head
		}
		const tailNode = this.getNode(tail)
		if (tailNode.tag === "Concat" && head === tailNode.head) {
			const hn = this.getNode(head)
			if (hn.tag === "Star" || hn.tag === "AnyStar") return tail
		}
		const nullable = this.isNullable(head) && this.isNullable(tail)
		return this.internNode(`C:${head},${tail}`, { tag: "Concat", head, tail }, nullable)
	}

	mkOr(inputIds: readonly number[]): number {
		const flat: number[] = []
		let mergedBytes = this.emptyByteSetId
		let hasMergedBytes = false

		for (let i = 0; i < inputIds.length; i += 1) {
			const id = inputIds[i]
			if (id === undefined || id === NOTHING_ID) continue
			if (id === ANY_STAR_ID) return ANY_STAR_ID
			const node = this.getNode(id)
			if (node.tag === "Or") {
				for (let j = 0; j < node.children.length; j += 1) {
					const ch = node.children[j]
					if (ch === undefined || ch === NOTHING_ID) continue
					if (ch === ANY_STAR_ID) return ANY_STAR_ID
					const cn = this.getNode(ch)
					if (cn.tag === "Bytes") {
						mergedBytes = hasMergedBytes
							? this.byteSetUnion(mergedBytes, cn.byteSetId)
							: cn.byteSetId
						hasMergedBytes = true
					} else {
						flat.push(ch)
					}
				}
			} else if (node.tag === "Bytes") {
				mergedBytes = hasMergedBytes
					? this.byteSetUnion(mergedBytes, node.byteSetId)
					: node.byteSetId
				hasMergedBytes = true
			} else {
				flat.push(id)
			}
		}

		if (hasMergedBytes && mergedBytes !== this.emptyByteSetId) {
			flat.push(this.mkBytes(mergedBytes))
		}
		if (flat.length === 0) return NOTHING_ID
		if (flat.length === 1) return flat[0] ?? NOTHING_ID

		// Sort and deduplicate
		flat.sort((x, y) => x - y)
		const unique: number[] = []
		let prev = -1
		for (let i = 0; i < flat.length; i += 1) {
			const id = flat[i]
			if (id !== undefined && id !== prev) {
				unique.push(id)
				prev = id
			}
		}
		if (unique.length === 1) return unique[0] ?? NOTHING_ID

		// Right-factor Concat(Bytes(bs_i), tail) sharing identical tailId
		const tailBytes = new Map<number, number>()
		let canRightFactor = false
		for (let i = 0; i < unique.length; i += 1) {
			const id = unique[i]
			if (id === undefined) continue
			const node = this.getNode(id)
			if (node.tag === "Concat") {
				const headNode = this.getNode(node.head)
				if (headNode.tag === "Bytes") {
					const prevBs = tailBytes.get(node.tail)
					if (prevBs !== undefined) {
						tailBytes.set(node.tail, this.byteSetUnion(prevBs, headNode.byteSetId))
						canRightFactor = true
					} else {
						tailBytes.set(node.tail, headNode.byteSetId)
					}
				}
			}
		}
		if (canRightFactor) {
			const factored: number[] = []
			const emittedTails = new Set<number>()
			for (let i = 0; i < unique.length; i += 1) {
				const id = unique[i]
				if (id === undefined) continue
				const node = this.getNode(id)
				if (node.tag === "Concat") {
					const headNode = this.getNode(node.head)
					if (headNode.tag === "Bytes") {
						if (!emittedTails.has(node.tail)) {
							emittedTails.add(node.tail)
							const bs = tailBytes.get(node.tail)
							if (bs !== undefined) {
								factored.push(this.mkConcat(this.mkBytes(bs), node.tail))
							}
						}
						continue
					}
				}
				factored.push(id)
			}
			return this.mkOr(factored)
		}

		// Drop EMPTY_ID if any other disjunct is already nullable (ε | r === r when nullable(r))
		let hasEmpty = unique[0] === EMPTY_ID
		let otherNullable = false
		for (let i = hasEmpty ? 1 : 0; i < unique.length; i += 1) {
			const id = unique[i]
			if (id !== undefined && this.isNullable(id)) {
				otherNullable = true
				break
			}
		}

		const idSet = new Set<number>()
		const filtered: number[] = []
		for (let i = 0; i < unique.length; i += 1) {
			const id = unique[i]
			if (id === undefined) continue
			if (id === EMPTY_ID && otherNullable) {
				hasEmpty = false
				continue
			}
			idSet.add(id)
			filtered.push(id)
		}

		// Complementation (r | ~r -> Σ*) & absorption (r | (r & s) -> r)
		const finalChildren: number[] = []
		for (let i = 0; i < filtered.length; i += 1) {
			const id = filtered[i]
			if (id === undefined) continue
			const node = this.getNode(id)
			if (node.tag === "Not" && idSet.has(node.inner)) {
				return ANY_STAR_ID
			}
			if (node.tag === "And") {
				let absorbed = false
				for (let j = 0; j < node.children.length; j += 1) {
					const sub = node.children[j]
					if (sub !== undefined && idSet.has(sub)) {
						absorbed = true
						break
					}
				}
				if (absorbed) continue
			}
			finalChildren.push(id)
		}

		if (finalChildren.length === 0) return NOTHING_ID
		if (finalChildren.length === 1) return finalChildren[0] ?? NOTHING_ID

		const nullable = hasEmpty || otherNullable
		const key = `|:${finalChildren.join(",")}`
		return this.internNode(key, { tag: "Or", children: finalChildren }, nullable)
	}

	mkAnd(inputIds: readonly number[]): number {
		const flat: number[] = []
		let mergedBytes = this.allByteSetId
		let hasMergedBytes = false

		for (let i = 0; i < inputIds.length; i += 1) {
			const id = inputIds[i]
			if (id === undefined || id === ANY_STAR_ID) continue
			if (id === NOTHING_ID) return NOTHING_ID
			const node = this.getNode(id)
			if (node.tag === "And") {
				for (let j = 0; j < node.children.length; j += 1) {
					const ch = node.children[j]
					if (ch === undefined || ch === ANY_STAR_ID) continue
					if (ch === NOTHING_ID) return NOTHING_ID
					const cn = this.getNode(ch)
					if (cn.tag === "Bytes") {
						mergedBytes = hasMergedBytes
							? this.byteSetIntersect(mergedBytes, cn.byteSetId)
							: cn.byteSetId
						hasMergedBytes = true
						if (mergedBytes === this.emptyByteSetId) return NOTHING_ID
					} else {
						flat.push(ch)
					}
				}
			} else if (node.tag === "Bytes") {
				mergedBytes = hasMergedBytes
					? this.byteSetIntersect(mergedBytes, node.byteSetId)
					: node.byteSetId
				hasMergedBytes = true
				if (mergedBytes === this.emptyByteSetId) return NOTHING_ID
			} else {
				flat.push(id)
			}
		}

		if (hasMergedBytes) {
			flat.push(this.mkBytes(mergedBytes))
		}
		if (flat.length === 0) return ANY_STAR_ID
		if (flat.length === 1) return flat[0] ?? ANY_STAR_ID

		flat.sort((x, y) => x - y)
		const unique: number[] = []
		let prev = -1
		for (let i = 0; i < flat.length; i += 1) {
			const id = flat[i]
			if (id !== undefined && id !== prev) {
				unique.push(id)
				prev = id
			}
		}
		if (unique.length === 1) return unique[0] ?? ANY_STAR_ID

		// ε & r === (nullable(r) ? ε : ∅)
		if (unique[0] === EMPTY_ID) {
			for (let i = 1; i < unique.length; i += 1) {
				const id = unique[i]
				if (id !== undefined && !this.isNullable(id)) return NOTHING_ID
			}
			return EMPTY_ID
		}

		const idSet = new Set<number>(unique)
		const finalChildren: number[] = []
		let allNullable = true
		for (let i = 0; i < unique.length; i += 1) {
			const id = unique[i]
			if (id === undefined) continue
			const node = this.getNode(id)
			if (node.tag === "Not" && idSet.has(node.inner)) {
				return NOTHING_ID
			}
			if (node.tag === "Or") {
				let absorbed = false
				for (let j = 0; j < node.children.length; j += 1) {
					const sub = node.children[j]
					if (sub !== undefined && idSet.has(sub)) {
						absorbed = true
						break
					}
				}
				if (absorbed) continue
			}
			if (!this.isNullable(id)) allNullable = false
			finalChildren.push(id)
		}

		if (finalChildren.length === 0) return ANY_STAR_ID
		if (finalChildren.length === 1) return finalChildren[0] ?? ANY_STAR_ID

		const key = `&:${finalChildren.join(",")}`
		return this.internNode(key, { tag: "And", children: finalChildren }, allNullable)
	}

	/**
	 * Compiles a list of UTF-8 byte-range sequences (length 1..4) with prefix & suffix factoring
	 * so large Unicode character classes collapse into a tiny hash-consed DAG.
	 */
	compileUtf8Sequences(seqs: readonly Utf8ByteSequence[]): number {
		if (seqs.length === 0) return NOTHING_ID
		return this.compileUtf8SeqAt(seqs, 0)
	}

	private compileUtf8SeqAt(seqs: readonly Utf8ByteSequence[], depth: number): number {
		// Depth is bounded by 4 (maximum UTF-8 byte length)
		const singleWords = new Uint32Array(8)
		let hasSingle = false
		const byHeadRange = new Map<
			number,
			{ readonly range: ByteRange; readonly list: Utf8ByteSequence[] }
		>()

		for (let i = 0; i < seqs.length; i += 1) {
			const seq = seqs[i]
			if (seq === undefined) continue
			const head = seq[depth]
			if (head === undefined) continue
			if (depth + 1 === seq.length) {
				addRangeToWords(singleWords, head.lo, head.hi)
				hasSingle = true
			} else {
				const rangeKey = (head.lo << 8) | head.hi
				const bucket = byHeadRange.get(rangeKey)
				if (bucket !== undefined) {
					bucket.list.push(seq)
				} else {
					byHeadRange.set(rangeKey, { range: head, list: [seq] })
				}
			}
		}

		const parts: number[] = []
		if (hasSingle) {
			parts.push(this.mkBytes(this.internByteSet(singleWords)))
		}

		// Left-factor by head range, then right-factor by identical compiled tailId
		const byTailId = new Map<number, Uint32Array>()
		for (const entry of byHeadRange.values()) {
			const tailId = this.compileUtf8SeqAt(entry.list, depth + 1)
			if (tailId === NOTHING_ID) continue
			let headWords = byTailId.get(tailId)
			if (headWords === undefined) {
				headWords = new Uint32Array(8)
				byTailId.set(tailId, headWords)
			}
			addRangeToWords(headWords, entry.range.lo, entry.range.hi)
		}

		for (const [tailId, headWords] of byTailId.entries()) {
			const headId = this.mkBytes(this.internByteSet(headWords))
			parts.push(this.mkConcat(headId, tailId))
		}

		return this.mkOr(parts)
	}

	compileCharClass(ranges: CharClass): number {
		if (ranges.length === 0) return NOTHING_ID
		const seqs = charClassToUtf8Sequences(ranges)
		return this.compileUtf8Sequences(seqs)
	}

	compileAst(ast: RegexAst): number {
		switch (ast.tag) {
			case "Empty":
				return EMPTY_ID
			case "Literal": {
				const bytes = encodeScalarUtf8(ast.codePoint)
				let acc = EMPTY_ID
				for (let i = bytes.length - 1; i >= 0; i -= 1) {
					const b = bytes[i]
					if (b === undefined) continue
					acc = this.mkConcat(this.mkBytes(this.byteSetFromRange(b, b)), acc)
				}
				return acc
			}
			case "Class": {
				const eff = effectiveCharClass(ast.ranges, ast.negated)
				return this.compileCharClass(eff)
			}
			case "Concat": {
				let acc = EMPTY_ID
				for (let i = ast.parts.length - 1; i >= 0; i -= 1) {
					const part = ast.parts[i]
					if (part === undefined) continue
					const partId = this.compileAst(part)
					acc = this.mkConcat(partId, acc)
					if (acc === NOTHING_ID) return NOTHING_ID
				}
				return acc
			}
			case "Alt": {
				const ids: number[] = []
				for (let i = 0; i < ast.options.length; i += 1) {
					const opt = ast.options[i]
					if (opt !== undefined) ids.push(this.compileAst(opt))
				}
				return this.mkOr(ids)
			}
			case "Repeat": {
				const innerId = this.compileAst(ast.inner)
				if (ast.min === 0 && ast.max === null) {
					return this.mkStar(innerId)
				}
				if (ast.min === 1 && ast.max === null) {
					return this.mkConcat(innerId, this.mkStar(innerId))
				}
				if (ast.min === 0 && ast.max === 1) {
					return this.mkOr([EMPTY_ID, innerId])
				}
				if (ast.max === null) {
					let acc = this.mkStar(innerId)
					for (let i = 0; i < ast.min; i += 1) {
						const next = this.mkConcat(innerId, acc)
						if (next === acc) break
						acc = next
					}
					return acc
				}
				// Finite bounded repeat {min, max} using Horner's scheme for optional tail:
				// H_0 = ε, H_{k+1} = ε | inner · H_k, then inner^min · H_{max - min}
				const optCount = ast.max - ast.min
				let acc = EMPTY_ID
				for (let i = 0; i < optCount; i += 1) {
					const next = this.mkOr([EMPTY_ID, this.mkConcat(innerId, acc)])
					if (next === acc) break
					acc = next
				}
				for (let i = 0; i < ast.min; i += 1) {
					const next = this.mkConcat(innerId, acc)
					if (next === acc) break
					acc = next
				}
				return acc
			}
			case "And": {
				const leftId = this.compileAst(ast.left)
				const rightId = this.compileAst(ast.right)
				return this.mkAnd([leftId, rightId])
			}
			case "Not": {
				const innerId = this.compileAst(ast.inner)
				// Valid-UTF-8 complement: always intersected with UTF8* so ill-formed bytes never match
				return this.mkAnd([this.utf8StarId, this.mkNot(innerId)])
			}
			default:
				return assertNever(ast)
		}
	}

	/**
	 * Computes the global byte minterm partition over `0..255` from all `ByteSet` leaves reachable
	 * from `rootIds`, and configures per-class derivative memoization.
	 */
	computeGlobalMinterms(rootIds: readonly number[]): ByteMinterms {
		const visitedExprs = new Set<number>()
		const work: number[] = []
		for (let i = 0; i < rootIds.length; i += 1) {
			const id = rootIds[i]
			if (id !== undefined && !visitedExprs.has(id)) {
				visitedExprs.add(id)
				work.push(id)
			}
		}

		const seenByteSets = new Set<number>()
		const usedByteSets: Uint32Array[] = []

		while (work.length > 0) {
			const id = work.pop()
			if (id === undefined) break
			const node = this.getNode(id)
			switch (node.tag) {
				case "Empty":
				case "Nothing":
				case "AnyStar":
					break
				case "Bytes": {
					if (!seenByteSets.has(node.byteSetId)) {
						seenByteSets.add(node.byteSetId)
						const words = this.getByteSetWords(node.byteSetId)
						if (!byteSetIsEmptyWords(words) && !byteSetIsFullWords(words)) {
							usedByteSets.push(words)
						}
					}
					break
				}
				case "Concat": {
					if (!visitedExprs.has(node.head)) {
						visitedExprs.add(node.head)
						work.push(node.head)
					}
					if (!visitedExprs.has(node.tail)) {
						visitedExprs.add(node.tail)
						work.push(node.tail)
					}
					break
				}
				case "Or":
				case "And": {
					for (let i = 0; i < node.children.length; i += 1) {
						const ch = node.children[i]
						if (ch !== undefined && !visitedExprs.has(ch)) {
							visitedExprs.add(ch)
							work.push(ch)
						}
					}
					break
				}
				case "Not":
				case "Star": {
					if (!visitedExprs.has(node.inner)) {
						visitedExprs.add(node.inner)
						work.push(node.inner)
					}
					break
				}
				default:
					assertNever(node)
			}
		}

		const initAll = new Uint32Array(8)
		initAll.fill(0xffffffff)
		let blocks: Uint32Array[] = [initAll]

		for (let i = 0; i < usedByteSets.length; i += 1) {
			const splitter = usedByteSets[i]
			if (splitter === undefined) continue
			const nextBlocks: Uint32Array[] = []
			for (let j = 0; j < blocks.length; j += 1) {
				const block = blocks[j]
				if (block === undefined) continue
				const inSplit = new Uint32Array(8)
				const outSplit = new Uint32Array(8)
				let hasIn = false
				let hasOut = false
				for (let w = 0; w < 8; w += 1) {
					const bw = block[w] ?? 0
					const sw = splitter[w] ?? 0
					const iv = (bw & sw) >>> 0
					const ov = (bw & ~sw) >>> 0
					inSplit[w] = iv
					outSplit[w] = ov
					if (iv !== 0) hasIn = true
					if (ov !== 0) hasOut = true
				}
				if (hasIn && hasOut) {
					nextBlocks.push(inSplit, outSplit)
				} else {
					nextBlocks.push(block)
				}
			}
			blocks = nextBlocks
			if (blocks.length === 256) break
		}

		// Sort deterministically by lowest member byte ascending
		blocks.sort((a, b) => byteSetFirstByteWords(a) - byteSetFirstByteWords(b))

		const classes = blocks.length
		const byteClass = new Uint8Array(256)
		const classRep = new Uint8Array(classes)
		for (let c = 0; c < classes; c += 1) {
			const block = blocks[c]
			if (block === undefined) continue
			const rep = byteSetFirstByteWords(block)
			classRep[c] = rep >= 0 ? rep : 0
			for (let w = 0; w < 8; w += 1) {
				let bits = block[w] ?? 0
				while (bits !== 0) {
					const lsb = bits & -bits
					const bit = 31 - Math.clz32(lsb)
					byteClass[(w << 5) | bit] = c
					bits = (bits ^ lsb) >>> 0
				}
			}
		}

		this.classRep = classRep
		this.derivByClassCache.clear()
		return { classes, byteClass, classRep }
	}

	/** Iterative memoized Brzozowski derivative with respect to minterm `classId`. */
	derivativeByClass(rootExprId: number, classId: number): number {
		const classRep = this.classRep
		if (classRep === null) {
			throw new Error("computeGlobalMinterms must be called before derivativeByClass")
		}
		const byte = classRep[classId] ?? 0
		const numClasses = classRep.length

		const cachedRoot = this.getCachedDeriv(rootExprId, classId)
		if (cachedRoot >= 0) return cachedRoot

		// Fast path for atomic nodes
		const rootNode = this.getNode(rootExprId)
		if (rootNode.tag === "Empty" || rootNode.tag === "Nothing") return NOTHING_ID
		if (rootNode.tag === "AnyStar") return ANY_STAR_ID
		if (rootNode.tag === "Bytes") {
			return this.byteSetHas(rootNode.byteSetId, byte) ? EMPTY_ID : NOTHING_ID
		}

		interface Frame {
			readonly exprId: number
			childIdx: number
			readonly results: number[]
		}

		const stack: Frame[] = [{ exprId: rootExprId, childIdx: 0, results: [] }]

		while (stack.length > 0) {
			const frame = stack[stack.length - 1]
			if (frame === undefined) break
			const id = frame.exprId
			const node = this.getNode(id)

			const finish = (res: number): void => {
				this.setCachedDeriv(id, classId, numClasses, res)
				stack.pop()
				const parent = stack[stack.length - 1]
				if (parent !== undefined) {
					parent.results.push(res)
				}
			}

			const pushOrConsume = (childId: number): boolean => {
				const hit = this.getCachedDeriv(childId, classId)
				if (hit >= 0) {
					frame.results.push(hit)
					return false
				}
				const cn = this.getNode(childId)
				if (cn.tag === "Empty" || cn.tag === "Nothing") {
					frame.results.push(NOTHING_ID)
					return false
				}
				if (cn.tag === "AnyStar") {
					frame.results.push(ANY_STAR_ID)
					return false
				}
				if (cn.tag === "Bytes") {
					frame.results.push(this.byteSetHas(cn.byteSetId, byte) ? EMPTY_ID : NOTHING_ID)
					return false
				}
				stack.push({ exprId: childId, childIdx: 0, results: [] })
				return true
			}

			switch (node.tag) {
				case "Empty":
				case "Nothing":
					finish(NOTHING_ID)
					break
				case "AnyStar":
					finish(ANY_STAR_ID)
					break
				case "Bytes":
					finish(this.byteSetHas(node.byteSetId, byte) ? EMPTY_ID : NOTHING_ID)
					break
				case "Not": {
					if (frame.childIdx === 0) {
						frame.childIdx = 1
						if (pushOrConsume(node.inner)) break
					}
					const dInner = frame.results[0] ?? NOTHING_ID
					finish(this.mkNot(dInner))
					break
				}
				case "Star": {
					if (frame.childIdx === 0) {
						frame.childIdx = 1
						if (pushOrConsume(node.inner)) break
					}
					const dInner = frame.results[0] ?? NOTHING_ID
					finish(this.mkConcat(dInner, id))
					break
				}
				case "Concat": {
					if (frame.childIdx === 0) {
						frame.childIdx = 1
						if (pushOrConsume(node.head)) break
					}
					const headNullable = this.isNullable(node.head)
					if (headNullable && frame.childIdx === 1) {
						frame.childIdx = 2
						if (pushOrConsume(node.tail)) break
					}
					const dHead = frame.results[0] ?? NOTHING_ID
					const first = this.mkConcat(dHead, node.tail)
					if (headNullable) {
						const dTail = frame.results[1] ?? NOTHING_ID
						finish(this.mkOr([first, dTail]))
					} else {
						finish(first)
					}
					break
				}
				case "Or": {
					let pushed = false
					while (frame.childIdx < node.children.length) {
						const childId = node.children[frame.childIdx]
						frame.childIdx += 1
						if (childId !== undefined && pushOrConsume(childId)) {
							pushed = true
							break
						}
					}
					if (!pushed) {
						finish(this.mkOr(frame.results))
					}
					break
				}
				case "And": {
					let pushed = false
					while (frame.childIdx < node.children.length) {
						const childId = node.children[frame.childIdx]
						frame.childIdx += 1
						if (childId !== undefined && pushOrConsume(childId)) {
							pushed = true
							break
						}
					}
					if (!pushed) {
						finish(this.mkAnd(frame.results))
					}
					break
				}
				default:
					assertNever(node)
			}
		}

		const finalVal = this.getCachedDeriv(rootExprId, classId)
		return finalVal >= 0 ? finalVal : NOTHING_ID
	}

	private getCachedDeriv(exprId: number, classId: number): number {
		const row = this.derivByClassCache.get(exprId)
		if (row === undefined) return -1
		return row[classId] ?? -1
	}

	private setCachedDeriv(exprId: number, classId: number, numClasses: number, value: number): void {
		let row = this.derivByClassCache.get(exprId)
		if (row === undefined) {
			row = new Int32Array(numClasses)
			row.fill(-1)
			this.derivByClassCache.set(exprId, row)
		}
		row[classId] = value
	}
}
