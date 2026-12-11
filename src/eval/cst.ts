import { type CompiledIR, evalBuild } from "../compile/ir.ts"
import type { Forest, LeoFrame, NontermNode, Packed } from "../engine/structures.ts"
import { assertNever, type Ambiguity, type Diagnostic, type Token } from "../errors.ts"
import { recoverKind, recoverSkipKind, recoverValue } from "../internal/erased.ts"
import type { LexResult, TriviaPiece, TriviaTable } from "../lex/types.ts"
import { EMPTY_BYTES } from "../lex/utf8.ts"
import type {
	CstNode,
	CstResult,
	GreenChild,
	GreenError,
	GreenNode,
	GreenToken,
	GreenTrivia
} from "../results.ts"
import { spanOf } from "../span.ts"
import {
	createVirtualIdCounter,
	getCanonicalNontermAlts,
	getSortedInterAlts,
	unrollLeoChainOutsideIn,
	type VirtualIdCounter
} from "./ambiguity.ts"
import { countCandidates, countTransparentSubtree } from "./count.ts"
import { arrayTokenAccessor, type TokenAccessor } from "./evaluate.ts"

// ---- Ephemeral Red CstNode facade (§9.5) ----

function createRedNode<K extends string, SK extends string>(
	green: GreenNode<K, SK>,
	offset: number,
	parent: CstNode<K, SK> | null
): CstNode<K, SK> {
	let cachedChildren:
		| readonly (CstNode<K, SK> | GreenToken<K> | GreenTrivia<SK> | GreenError)[]
		| null = null

	const self: CstNode<K, SK> = {
		green,
		rule: green.rule,
		span: { start: offset, end: offset + green.byteWidth },
		parent,
		children() {
			if (cachedChildren !== null) return cachedChildren
			const out: (CstNode<K, SK> | GreenToken<K> | GreenTrivia<SK> | GreenError)[] = []
			let curOff = offset
			for (let i = 0; i < green.children.length; i += 1) {
				const ch = green.children[i]
				if (ch === undefined) continue
				if (ch._tag === "GreenNode") {
					out.push(createRedNode(ch, curOff, self))
				} else {
					out.push(ch)
				}
				curOff += ch.byteWidth
			}
			cachedChildren = out
			return out
		},
		toBytes(): Uint8Array {
			const out = new Uint8Array(green.byteWidth)
			let writePos = 0
			// Iterative DFS over GreenNode tree (O(1) JS call stack!)
			const stack: GreenChild<K, SK>[] = [green]
			while (stack.length > 0) {
				const item = stack.pop()
				if (item === undefined) break
				switch (item._tag) {
					case "GreenNode": {
						const ch = item.children
						for (let i = ch.length - 1; i >= 0; i -= 1) {
							const c = ch[i]
							if (c !== undefined) stack.push(c)
						}
						break
					}
					case "GreenToken":
					case "GreenTrivia":
					case "GreenError":
						out.set(item.bytes, writePos)
						writePos += item.bytes.length
						break
					default:
						assertNever(item)
				}
			}
			return out
		}
	}

	return self
}

// ---- Orphan/gap piece interleaver guaranteeing G11 byte-for-byte round-trip ----

interface PositionedChild<K extends string, SK extends string> {
	readonly start: number
	readonly end: number
	readonly child: GreenChild<K, SK>
}

interface LeafTokenMeta {
	readonly tokenIndex: number
	readonly token: Token<string>
}

interface CstByteStream<K extends string, SK extends string> {
	readonly input: Uint8Array
	readonly trivia: TriviaTable<SK> | undefined
	/** Maps parsed token index `i` -> original `lexed.tokens` index, or `-1` for inserted tokens. */
	readonly parsedToOrigIdx: Int32Array
	/** Sorted orphan pieces (invalid byte runs, deleted tokens, trivia of deleted tokens). */
	readonly orphans: readonly PositionedChild<K, SK>[]
	readonly leafMeta: WeakMap<object, LeafTokenMeta>
	orphanCursor: number
}

function buildCstByteStream<K extends string, SK extends string>(
	input: Uint8Array,
	parsedTokens: readonly Token<string>[],
	lexed: LexResult<string, string>,
	diagnostics: readonly Diagnostic<string>[]
): CstByteStream<K, SK> {
	const origTokens = lexed.tokens
	const parsedToOrigIdx = new Int32Array(parsedTokens.length).fill(-1)
	const survivedOrig = new Uint8Array(origTokens.length)

	let origCursor = 0
	for (let i = 0; i < parsedTokens.length; i += 1) {
		const pt = parsedTokens[i]
		if (pt === undefined || pt.origin === "inserted") continue
		while (origCursor < origTokens.length) {
			const ot = origTokens[origCursor]
			if (ot !== undefined && ot.span.start === pt.span.start && ot.span.end === pt.span.end) {
				parsedToOrigIdx[i] = origCursor
				survivedOrig[origCursor] = 1
				origCursor += 1
				break
			}
			if (ot !== undefined && ot.span.start > pt.span.start) {
				break
			}
			origCursor += 1
		}
	}

	const orphans: PositionedChild<K, SK>[] = []

	// 1. All invalid byte spans from lex()
	for (let i = 0; i < lexed.invalid.length; i += 1) {
		const sp = lexed.invalid[i]
		if (sp === undefined || sp.end <= sp.start) continue
		const bytes = input.subarray(sp.start, sp.end)
		const err: GreenError = {
			_tag: "GreenError",
			reason: "invalid",
			byteWidth: bytes.length,
			bytes
		}
		orphans.push({ start: sp.start, end: sp.end, child: err })
	}

	// 2. Deleted tokens (either from diagnostics or any origToken not in survivedOrig)
	const deletedStarts = new Set<number>()
	for (let i = 0; i < diagnostics.length; i += 1) {
		const d = diagnostics[i]
		if (d !== undefined && d._tag === "Deleted") {
			const sp = d.token.span
			if (sp.end > sp.start && !deletedStarts.has(sp.start)) {
				deletedStarts.add(sp.start)
				const bytes = input.subarray(sp.start, sp.end)
				const err: GreenError = {
					_tag: "GreenError",
					reason: "deleted",
					byteWidth: bytes.length,
					bytes
				}
				orphans.push({ start: sp.start, end: sp.end, child: err })
			}
		}
	}
	for (let oi = 0; oi < origTokens.length; oi += 1) {
		if (survivedOrig[oi] === 1) continue
		const ot = origTokens[oi]
		if (ot !== undefined && ot.span.end > ot.span.start && !deletedStarts.has(ot.span.start)) {
			deletedStarts.add(ot.span.start)
			const bytes = input.subarray(ot.span.start, ot.span.end)
			const err: GreenError = {
				_tag: "GreenError",
				reason: "deleted",
				byteWidth: bytes.length,
				bytes
			}
			orphans.push({ start: ot.span.start, end: ot.span.end, child: err })
		}
		// Any trivia attached to a deleted original token also becomes an orphan piece at its exact byte position!
		if (lexed.trivia !== undefined) {
			const lead = lexed.trivia.leading[oi]
			if (lead !== undefined) {
				for (let j = 0; j < lead.length; j += 1) {
					const piece = lead[j]
					if (piece !== undefined) {
						orphans.push({
							start: piece.span.start,
							end: piece.span.end,
							child: makeGreenTrivia<SK>(piece)
						})
					}
				}
			}
			const trail = lexed.trivia.trailing[oi]
			if (trail !== undefined) {
				for (let j = 0; j < trail.length; j += 1) {
					const piece = trail[j]
					if (piece !== undefined) {
						orphans.push({
							start: piece.span.start,
							end: piece.span.end,
							child: makeGreenTrivia<SK>(piece)
						})
					}
				}
			}
		}
	}

	// Sort orphans strictly by start byte offset ascending
	orphans.sort((a, b) => a.start - b.start || a.end - b.end)

	// Narrow trivia table types safely through `makeGreenTrivia` at emission time
	const typedTrivia: TriviaTable<SK> | undefined =
		lexed.trivia !== undefined
			? {
					leading: lexed.trivia.leading.map((list) =>
						list.map((p) => ({
							kind: recoverSkipKind<SK>(p.kind),
							span: p.span,
							bytes: p.bytes,
							get text(): string {
								return p.text
							}
						}))
					),
					trailing: lexed.trivia.trailing.map((list) =>
						list.map((p) => ({
							kind: recoverSkipKind<SK>(p.kind),
							span: p.span,
							bytes: p.bytes,
							get text(): string {
								return p.text
							}
						}))
					),
					eof: lexed.trivia.eof.map((p) => ({
						kind: recoverSkipKind<SK>(p.kind),
						span: p.span,
						bytes: p.bytes,
						get text(): string {
							return p.text
						}
					}))
				}
			: undefined

	return {
		input,
		trivia: typedTrivia,
		parsedToOrigIdx,
		orphans,
		leafMeta: new WeakMap<object, LeafTokenMeta>(),
		orphanCursor: 0
	}
}

function makeGreenTrivia<SK extends string>(piece: TriviaPiece<string>): GreenTrivia<SK> {
	return {
		_tag: "GreenTrivia",
		kind: recoverSkipKind<SK>(piece.kind),
		byteWidth: piece.bytes.length,
		bytes: piece.bytes
	}
}

function flushOrphansBefore<K extends string, SK extends string>(
	stream: CstByteStream<K, SK>,
	limitByte: number,
	out: GreenChild<K, SK>[]
): void {
	while (stream.orphanCursor < stream.orphans.length) {
		const entry = stream.orphans[stream.orphanCursor]
		if (entry === undefined || entry.start >= limitByte) break
		out.push(entry.child)
		stream.orphanCursor += 1
	}
}

function emitLeafWithTrivia<K extends string, SK extends string>(
	stream: CstByteStream<K, SK>,
	tokenIndex: number,
	token: Token<string>,
	out: GreenChild<K, SK>[]
): void {
	if (token.origin === "inserted") {
		const greenTok: GreenToken<K> = {
			_tag: "GreenToken",
			kind: recoverKind<K>(token.kind),
			origin: "inserted",
			byteWidth: 0,
			bytes: EMPTY_BYTES
		}
		stream.leafMeta.set(greenTok, { tokenIndex, token })
		out.push(greenTok)
		return
	}

	const tokBytes =
		token.span.end > token.span.start
			? stream.input.subarray(token.span.start, token.span.end)
			: token.bytes
	const greenTok: GreenToken<K> = {
		_tag: "GreenToken",
		kind: recoverKind<K>(token.kind),
		origin: token.origin,
		byteWidth: tokBytes.length,
		bytes: tokBytes
	}
	stream.leafMeta.set(greenTok, { tokenIndex, token })
	out.push(greenTok)
}

/**
 * Single iterative left-to-right pass over the finished winning GreenNode tree.
 * Visits every GreenToken in guaranteed monotonic source byte order so trivia, deleted tokens,
 * and invalid UTF-8 byte runs always land at their exact original byte offsets (G11).
 */
function spliceTriviaAndOrphans<K extends string, SK extends string>(
	root: GreenNode<K, SK>,
	stream: CstByteStream<K, SK>
): GreenNode<K, SK> {
	interface Frame {
		readonly node: GreenNode<K, SK>
		childIdx: number
		readonly out: GreenChild<K, SK>[]
	}

	const stack: Frame[] = [{ node: root, childIdx: 0, out: [] }]
	let result: GreenNode<K, SK> = root

	while (stack.length > 0) {
		const frame = stack[stack.length - 1]
		if (frame === undefined) break

		if (frame.childIdx < frame.node.children.length) {
			const ch = frame.node.children[frame.childIdx]
			frame.childIdx += 1
			if (ch === undefined) continue
			if (ch._tag === "GreenNode") {
				stack.push({ node: ch, childIdx: 0, out: [] })
			} else if (ch._tag === "GreenToken") {
				const meta = stream.leafMeta.get(ch)
				if (meta === undefined || ch.origin === "inserted") {
					frame.out.push(ch)
				} else {
					const origIdx = stream.parsedToOrigIdx[meta.tokenIndex] ?? -1
					if (origIdx >= 0 && stream.trivia !== undefined) {
						const lead = stream.trivia.leading[origIdx]
						if (lead !== undefined) {
							for (let i = 0; i < lead.length; i += 1) {
								const tr = lead[i]
								if (tr === undefined) continue
								flushOrphansBefore(stream, tr.span.start, frame.out)
								frame.out.push(makeGreenTrivia<SK>(tr))
							}
						}
					}
					flushOrphansBefore(stream, meta.token.span.start, frame.out)
					frame.out.push(ch)
					if (origIdx >= 0 && stream.trivia !== undefined) {
						const trail = stream.trivia.trailing[origIdx]
						if (trail !== undefined) {
							for (let i = 0; i < trail.length; i += 1) {
								const tr = trail[i]
								if (tr === undefined) continue
								flushOrphansBefore(stream, tr.span.start, frame.out)
								frame.out.push(makeGreenTrivia<SK>(tr))
							}
						}
					}
				}
			} else {
				frame.out.push(ch)
			}
			continue
		}

		stack.pop()
		if (stack.length === 0) {
			flushEofTriviaAndOrphans(stream, frame.out)
		}
		const rebuilt: GreenNode<K, SK> = {
			_tag: "GreenNode",
			rule: frame.node.rule,
			byteWidth: computeByteWidth(frame.out),
			children: frame.out
		}
		const parent = stack[stack.length - 1]
		if (parent !== undefined) {
			parent.out.push(rebuilt)
		} else {
			result = rebuilt
		}
	}

	return result
}

function flushEofTriviaAndOrphans<K extends string, SK extends string>(
	stream: CstByteStream<K, SK>,
	out: GreenChild<K, SK>[]
): void {
	if (stream.trivia !== undefined) {
		for (let i = 0; i < stream.trivia.eof.length; i += 1) {
			const tr = stream.trivia.eof[i]
			if (tr === undefined) continue
			flushOrphansBefore(stream, tr.span.start, out)
			out.push(makeGreenTrivia<SK>(tr))
		}
	}
	flushOrphansBefore(stream, stream.input.length + 1, out)
}

function computeByteWidth<K extends string, SK extends string>(
	children: readonly GreenChild<K, SK>[]
): number {
	let w = 0
	for (let i = 0; i < children.length; i += 1) {
		w += children[i]?.byteWidth ?? 0
	}
	return w
}

// ---- Joint AST + Winning-Derivation GreenNode Evaluator (§9.5) ----

function applyTokMaps(ir: CompiledIR, branchId: number, values: unknown[]): void {
	const branch = ir.branches[branchId]
	if (branch === undefined) return
	for (let i = 0; i < branch.items.length; i += 1) {
		const item = branch.items[i]
		if (item !== undefined && item.tag === "Tok" && item.mapFn !== null) {
			const tok = values[i]
			if (typeof tok === "object" && tok !== null && "span" in tok) {
				const sp = tok.span
				if (
					typeof sp === "object" &&
					sp !== null &&
					"start" in sp &&
					"end" in sp &&
					typeof sp.start === "number" &&
					typeof sp.end === "number"
				) {
					values[i] = item.mapFn(tok, { start: sp.start, end: sp.end })
				}
			}
		}
	}
}

interface CstCand<K extends string, SK extends string> {
	readonly value: unknown
	readonly greenChildren: readonly GreenChild<K, SK>[]
}

function evalUniqueCstSubtree<K extends string, SK extends string>(
	startNode: Forest,
	rootIsBoundary: boolean,
	ir: CompiledIR,
	tokens: TokenAccessor,
	endOffset: number,
	stream: CstByteStream<K, SK>,
	userValMemo: ReadonlyMap<number, unknown>,
	userGreenMemo: ReadonlyMap<number, GreenNode<K, SK>>,
	nestedValMemo: ReadonlyMap<string, unknown>,
	nestedGreenMemo: ReadonlyMap<string, GreenNode<K, SK>>,
	virtualCounter: VirtualIdCounter
): CstCand<K, SK> {
	type Task =
		| { readonly tag: "Eval"; readonly node: Forest; readonly isRoot: boolean }
		| {
				readonly tag: "Build"
				readonly branchId: number
				readonly arity: number
				readonly startPos: number
				readonly endPos: number
		  }
		| {
				readonly tag: "BuildLeo"
				readonly frames: readonly LeoFrame[]
				readonly stopAtUserIdx: number
				readonly endPos: number
				readonly itemCounts: readonly number[]
		  }

	const tasks: Task[] = [{ tag: "Eval", node: startNode, isRoot: rootIsBoundary }]
	const valStack: unknown[] = []
	const greenStack: (readonly GreenChild<K, SK>[])[] = []

	function pushLeftItems(left: Forest | null): number {
		if (left === null) return 0
		const nodes: Forest[] = []
		let cur: Forest | null = left
		while (cur !== null && cur.tag === "Inter") {
			if (cur.right0 !== null) nodes.push(cur.right0)
			cur = cur.left0
		}
		if (cur !== null) nodes.push(cur)
		for (let i = 0; i < nodes.length; i += 1) {
			const n = nodes[i]
			if (n !== undefined) tasks.push({ tag: "Eval", node: n, isRoot: false })
		}
		return nodes.length
	}

	while (tasks.length > 0) {
		const t = tasks.pop()
		if (t === undefined) break

		switch (t.tag) {
			case "Eval": {
				const n = t.node
				if (n.tag === "Leaf") {
					valStack.push(n.token)
					const buf: GreenChild<K, SK>[] = []
					emitLeafWithTrivia(stream, n.pos, n.token, buf)
					greenStack.push(buf)
					break
				}
				if (n.tag === "Inter") {
					if (n.right0 !== null) tasks.push({ tag: "Eval", node: n.right0, isRoot: false })
					if (n.left0 !== null) tasks.push({ tag: "Eval", node: n.left0, isRoot: false })
					break
				}
				if (!t.isRoot && (ir.rules[n.gss.rule]?.isUser ?? false)) {
					valStack.push(userValMemo.get(n.id))
					const gn = userGreenMemo.get(n.id)
					greenStack.push(gn !== undefined ? [gn] : [])
					break
				}
				const { node: norm, alts } = getCanonicalNontermAlts(n, ir, virtualCounter)
				const sole = alts[0]
				if (sole === undefined) {
					valStack.push(undefined)
					greenStack.push([])
					break
				}
				if (sole.tag === "Packed") {
					const arity = ir.branches[sole.branch]?.items.length ?? 0
					tasks.push({
						tag: "Build",
						branchId: sole.branch,
						arity,
						startPos: norm.gss.startPos,
						endPos: norm.endPos
					})
					if (arity === 1) {
						if (sole.right !== null) tasks.push({ tag: "Eval", node: sole.right, isRoot: false })
					} else if (arity >= 2) {
						if (sole.right !== null) tasks.push({ tag: "Eval", node: sole.right, isRoot: false })
						pushLeftItems(sole.left)
					}
				} else {
					const frames = unrollLeoChainOutsideIn(sole.chain)
					let stopAtUserIdx = frames.length
					for (let k = 1; k < frames.length; k += 1) {
						const fk = frames[k]
						if (fk !== undefined && (ir.rules[fk.gss.rule]?.isUser ?? false)) {
							stopAtUserIdx = k
							break
						}
					}
					const itemCounts: number[] = Array.from({ length: stopAtUserIdx }, () => 0)
					tasks.push({
						tag: "BuildLeo",
						frames,
						stopAtUserIdx,
						endPos: norm.endPos,
						itemCounts
					})
					if (stopAtUserIdx === frames.length) {
						tasks.push({ tag: "Eval", node: sole.tail, isRoot: false })
					}
					for (let k = stopAtUserIdx - 1; k >= 0; k -= 1) {
						const fk = frames[k]
						if (fk !== undefined) itemCounts[k] = pushLeftItems(fk.left)
					}
				}
				break
			}
			case "Build": {
				const values = valStack.splice(valStack.length - t.arity, t.arity)
				const childGroups = greenStack.splice(greenStack.length - t.arity, t.arity)
				const flatChildren: GreenChild<K, SK>[] = []
				for (let i = 0; i < childGroups.length; i += 1) {
					const grp = childGroups[i]
					if (grp !== undefined) {
						for (let j = 0; j < grp.length; j += 1) {
							const c = grp[j]
							if (c !== undefined) flatChildren.push(c)
						}
					}
				}
				applyTokMaps(ir, t.branchId, values)
				const span = spanOf(tokens, t.startPos, t.endPos, endOffset)
				valStack.push(evalBuild(ir.branches[t.branchId]?.build ?? { tag: "Single" }, values, span))
				greenStack.push(flatChildren)
				break
			}
			case "BuildLeo": {
				let curVal: unknown
				let curChildren: GreenChild<K, SK>[]
				if (t.stopAtUserIdx < t.frames.length) {
					const innerFrame = t.frames[t.stopAtUserIdx]
					const key = `u:${innerFrame?.gss.id ?? -1}:${t.endPos}`
					curVal = nestedValMemo.get(key)
					const gn = nestedGreenMemo.get(key)
					curChildren = gn !== undefined ? [gn] : []
				} else {
					curVal = valStack.pop()
					curChildren = [...(greenStack.pop() ?? [])]
				}
				for (let k = t.stopAtUserIdx - 1; k >= 0; k -= 1) {
					const f = t.frames[k]
					const cnt = t.itemCounts[k] ?? 0
					if (f === undefined) continue
					const leftVals = cnt > 0 ? valStack.splice(valStack.length - cnt, cnt) : []
					const leftGroups = cnt > 0 ? greenStack.splice(greenStack.length - cnt, cnt) : []
					const combined: GreenChild<K, SK>[] = []
					for (let i = 0; i < leftGroups.length; i += 1) {
						const grp = leftGroups[i]
						if (grp !== undefined) {
							for (let j = 0; j < grp.length; j += 1) {
								const c = grp[j]
								if (c !== undefined) combined.push(c)
							}
						}
					}
					for (let i = 0; i < curChildren.length; i += 1) {
						const c = curChildren[i]
						if (c !== undefined) combined.push(c)
					}
					leftVals.push(curVal)
					applyTokMaps(ir, f.branch, leftVals)
					const span = spanOf(tokens, f.gss.startPos, t.endPos, endOffset)
					curVal = evalBuild(ir.branches[f.branch]?.build ?? { tag: "Single" }, leftVals, span)
					curChildren = combined
				}
				valStack.push(curVal)
				greenStack.push(curChildren)
				break
			}
			default:
				assertNever(t)
		}
	}

	return {
		value: valStack[0],
		greenChildren: greenStack[0] ?? []
	}
}

function enumerateCstCandidates<K extends string, SK extends string>(
	rootNode: NontermNode,
	ir: CompiledIR,
	tokens: TokenAccessor,
	endOffset: number,
	stream: CstByteStream<K, SK>,
	userValMemo: ReadonlyMap<number, unknown>,
	userGreenMemo: ReadonlyMap<number, GreenNode<K, SK>>,
	virtualCounter: VirtualIdCounter
): readonly CstCand<K, SK>[] {
	// Capture the byte stream orphan cursor before enumeration so every alternative sees the exact
	// same orphan state, then advance to the winning candidate's end cursor after selection!
	const savedOrphanCursor = stream.orphanCursor

	const valueMemo = new Map<number, readonly CstCand<K, SK>[]>()
	const tupleMemo = new Map<
		number,
		readonly { readonly vals: readonly unknown[]; readonly greens: readonly GreenChild<K, SK>[] }[]
	>()
	const leafGreenCache = new Map<number, readonly GreenChild<K, SK>[]>()

	function leafGreens(pos: number, token: Token<string>): readonly GreenChild<K, SK>[] {
		const cached = leafGreenCache.get(pos)
		if (cached !== undefined) return cached
		// Restore orphan cursor to build leaves independently; final CST will re-emit cleanly via winning path!
		const buf: GreenChild<K, SK>[] = []
		emitLeafWithTrivia(stream, pos, token, buf)
		leafGreenCache.set(pos, buf)
		return buf
	}

	function isTransparentChild(f: Forest | null): f is NontermNode | (Forest & { tag: "Inter" }) {
		if (f === null || f.tag === "Leaf") return false
		if (f.tag === "Nonterm" && f.id !== rootNode.id && (ir.rules[f.gss.rule]?.isUser ?? false)) {
			return false
		}
		return true
	}

	function getNodeCands(f: Forest): readonly CstCand<K, SK>[] {
		if (f.tag === "Leaf") {
			return [{ value: f.token, greenChildren: leafGreens(f.pos, f.token) }]
		}
		if (f.tag === "Nonterm" && f.id !== rootNode.id && (ir.rules[f.gss.rule]?.isUser ?? false)) {
			const gn = userGreenMemo.get(f.id)
			return [{ value: userValMemo.get(f.id), greenChildren: gn !== undefined ? [gn] : [] }]
		}
		return valueMemo.get(f.id) ?? []
	}

	interface EnumFrame {
		readonly node: NontermNode | (Forest & { tag: "Inter" })
		readonly alts: readonly Packed[]
		readonly deps: readonly (NontermNode | (Forest & { tag: "Inter" }))[]
		depIdx: number
	}

	const stack: EnumFrame[] = []
	function pushNode(n: NontermNode | (Forest & { tag: "Inter" })): void {
		const alts: Packed[] = []
		if (n.tag === "Inter") {
			for (const a of getSortedInterAlts(n, ir)) alts.push(a)
		} else {
			for (const a of getCanonicalNontermAlts(n, ir, virtualCounter).alts) {
				if (a.tag === "Packed") alts.push(a)
			}
		}
		const deps: (NontermNode | (Forest & { tag: "Inter" }))[] = []
		for (const a of alts) {
			if (isTransparentChild(a.left)) deps.push(a.left)
			if (isTransparentChild(a.right)) deps.push(a.right)
		}
		stack.push({ node: n, alts, deps, depIdx: 0 })
	}

	pushNode(rootNode)

	while (stack.length > 0) {
		const top = stack[stack.length - 1]
		if (top === undefined) break
		if (top.depIdx < top.deps.length) {
			const dep = top.deps[top.depIdx++]
			if (dep !== undefined) {
				const done = dep.tag === "Inter" ? tupleMemo.has(dep.id) : valueMemo.has(dep.id)
				if (!done) pushNode(dep)
			}
			continue
		}
		stack.pop()
		const n = top.node
		if (n.tag === "Inter") {
			const tuples: {
				readonly vals: readonly unknown[]
				readonly greens: readonly GreenChild<K, SK>[]
			}[] = []
			for (const alt of top.alts) {
				if (alt.left === null || alt.right === null) continue
				const rCands = getNodeCands(alt.right)
				if (alt.left.tag === "Inter") {
					const lTuples = tupleMemo.get(alt.left.id) ?? []
					for (const lt of lTuples) {
						for (const rc of rCands) {
							tuples.push({
								vals: [...lt.vals, rc.value],
								greens: [...lt.greens, ...rc.greenChildren]
							})
						}
					}
				} else {
					const lCands = getNodeCands(alt.left)
					for (const lc of lCands) {
						for (const rc of rCands) {
							tuples.push({
								vals: [lc.value, rc.value],
								greens: [...lc.greenChildren, ...rc.greenChildren]
							})
						}
					}
				}
			}
			tupleMemo.set(n.id, tuples)
		} else {
			const out: CstCand<K, SK>[] = []
			const span = spanOf(tokens, n.gss.startPos, n.endPos, endOffset)
			for (const alt of top.alts) {
				const branch = ir.branches[alt.branch]
				if (branch === undefined) continue
				const arity = branch.items.length
				if (arity === 0) {
					out.push({ value: evalBuild(branch.build, [], span), greenChildren: [] })
				} else if (arity === 1) {
					if (alt.right === null) continue
					for (const rc of getNodeCands(alt.right)) {
						const vals = [rc.value]
						applyTokMaps(ir, alt.branch, vals)
						out.push({
							value: evalBuild(branch.build, vals, span),
							greenChildren: rc.greenChildren
						})
					}
				} else if (alt.left !== null && alt.right !== null) {
					const rCands = getNodeCands(alt.right)
					if (alt.left.tag === "Inter") {
						const lTuples = tupleMemo.get(alt.left.id) ?? []
						for (const lt of lTuples) {
							for (const rc of rCands) {
								const vals = [...lt.vals, rc.value]
								applyTokMaps(ir, alt.branch, vals)
								out.push({
									value: evalBuild(branch.build, vals, span),
									greenChildren: [...lt.greens, ...rc.greenChildren]
								})
							}
						}
					} else {
						const lCands = getNodeCands(alt.left)
						for (const lc of lCands) {
							for (const rc of rCands) {
								const vals = [lc.value, rc.value]
								applyTokMaps(ir, alt.branch, vals)
								out.push({
									value: evalBuild(branch.build, vals, span),
									greenChildren: [...lc.greenChildren, ...rc.greenChildren]
								})
							}
						}
					}
				}
			}
			valueMemo.set(n.id, out)
		}
	}

	// Ensure orphan cursor advanced monotonically across rootNode's byte range
	const endByte =
		rootNode.endPos > 0 && rootNode.endPos <= tokens.length
			? tokens.get(rootNode.endPos - 1).span.end
			: savedOrphanCursor
	while (stream.orphanCursor < stream.orphans.length) {
		const o = stream.orphans[stream.orphanCursor]
		if (o === undefined || o.start >= endByte) break
		stream.orphanCursor += 1
	}

	return valueMemo.get(rootNode.id) ?? []
}

type CstEvalFrame =
	| { readonly tag: "EvalUser"; readonly origNode: NontermNode }
	| {
			readonly tag: "FinishPackedUser"
			readonly origNode: NontermNode
			readonly normNode: NontermNode
	  }
	| {
			readonly tag: "ScanTrans"
			readonly stack: Forest[]
			readonly visited: Set<number>
			readonly boundaryId: number
	  }
	| {
			readonly tag: "LeoChain"
			readonly origNode: NontermNode | null
			readonly normNode: NontermNode | null
			readonly nestedKey: string | null
			readonly frames: readonly LeoFrame[]
			readonly startFrameIdx: number
			readonly tail: NontermNode
			readonly endPos: number
			frameIdx: number
			scannedTail: boolean
	  }

/**
 * Evaluates a Tier 3 `NontermNode` into both the typed semantic AST value and a lossless Red-Green
 * `CstNode` satisfying G11 (`cst.toBytes()` === `input` byte-for-byte, §9.5).
 */
export function evaluateCst<K extends string, T, SK extends string = string>(
	ir: CompiledIR,
	root: NontermNode,
	input: Uint8Array,
	parsedTokens: readonly Token<string>[],
	lexed: LexResult<string, string>,
	diagnostics: readonly Diagnostic<string>[] = []
): CstResult<K, T, SK> {
	const tokens = arrayTokenAccessor(parsedTokens)
	const endOffset = input.length
	const stream = buildCstByteStream<K, SK>(input, parsedTokens, lexed, diagnostics)
	const virtualCounter = createVirtualIdCounter()

	const userValMemo = new Map<number, unknown>()
	const userGreenMemo = new Map<number, GreenNode<K, SK>>()
	const nestedValMemo = new Map<string, unknown>()
	const nestedGreenMemo = new Map<string, GreenNode<K, SK>>()

	const evalStack: CstEvalFrame[] = [{ tag: "EvalUser", origNode: root }]
	let ambiguity: Ambiguity | null = null

	function pushScanTrans(forest: Forest | null, boundaryId: number): void {
		if (forest === null || forest.tag === "Leaf") return
		evalStack.push({
			tag: "ScanTrans",
			stack: [forest],
			visited: new Set(),
			boundaryId
		})
	}

	while (evalStack.length > 0 && ambiguity === null) {
		const top = evalStack[evalStack.length - 1]
		if (top === undefined) break

		switch (top.tag) {
			case "EvalUser": {
				evalStack.pop()
				const orig = top.origNode
				if (userValMemo.has(orig.id)) break

				const { node: norm, alts } = getCanonicalNontermAlts(orig, ir, virtualCounter)
				const soleAlt = alts.length === 1 ? alts[0] : undefined
				if (soleAlt !== undefined && soleAlt.tag === "LeoPacked") {
					const frames = unrollLeoChainOutsideIn(soleAlt.chain)
					evalStack.push({
						tag: "LeoChain",
						origNode: orig,
						normNode: norm,
						nestedKey: null,
						frames,
						startFrameIdx: 0,
						tail: soleAlt.tail,
						endPos: norm.endPos,
						frameIdx: 0,
						scannedTail: false
					})
					break
				}

				evalStack.push({ tag: "FinishPackedUser", origNode: orig, normNode: norm })
				const scanNodes: Forest[] = []
				for (let i = alts.length - 1; i >= 0; i -= 1) {
					const a = alts[i]
					if (a !== undefined && a.tag === "Packed") {
						if (a.right !== null) scanNodes.push(a.right)
						if (a.left !== null) scanNodes.push(a.left)
					}
				}
				if (scanNodes.length > 0) {
					evalStack.push({
						tag: "ScanTrans",
						stack: scanNodes,
						visited: new Set(),
						boundaryId: norm.id
					})
				}
				break
			}

			case "ScanTrans": {
				if (top.stack.length === 0) {
					evalStack.pop()
					break
				}
				const node = top.stack.pop()
				if (node === undefined || node.tag === "Leaf") break
				if (top.visited.has(node.id)) break
				top.visited.add(node.id)

				if (node.tag === "Nonterm") {
					if (node.id !== top.boundaryId && (ir.rules[node.gss.rule]?.isUser ?? false)) {
						if (!userValMemo.has(node.id)) {
							evalStack.push({ tag: "EvalUser", origNode: node })
						}
						break
					}
					const { node: norm, alts } = getCanonicalNontermAlts(node, ir, virtualCounter)
					if (alts.length === 1 && alts[0]?.tag === "LeoPacked") {
						const leoAlt = alts[0]
						const frames = unrollLeoChainOutsideIn(leoAlt.chain)
						let firstUserIdx = frames.length
						for (let k = 1; k < frames.length; k += 1) {
							const fk = frames[k]
							if (fk !== undefined && (ir.rules[fk.gss.rule]?.isUser ?? false)) {
								firstUserIdx = k
								break
							}
						}
						if (firstUserIdx < frames.length) {
							const innerFrame = frames[firstUserIdx]
							const nestedKey = `u:${innerFrame?.gss.id ?? -1}:${norm.endPos}`
							if (!nestedValMemo.has(nestedKey)) {
								evalStack.push({
									tag: "LeoChain",
									origNode: null,
									normNode: null,
									nestedKey,
									frames,
									startFrameIdx: firstUserIdx,
									tail: leoAlt.tail,
									endPos: norm.endPos,
									frameIdx: firstUserIdx,
									scannedTail: false
								})
								const prefixNodes: Forest[] = []
								for (let k = firstUserIdx - 1; k >= 0; k -= 1) {
									const fl = frames[k]?.left ?? null
									if (fl !== null) prefixNodes.push(fl)
								}
								if (prefixNodes.length > 0) {
									evalStack.push({
										tag: "ScanTrans",
										stack: prefixNodes,
										visited: new Set(),
										boundaryId: top.boundaryId
									})
								}
								break
							}
						} else {
							top.stack.push(leoAlt.tail)
						}
						for (let k = firstUserIdx - 1; k >= 0; k -= 1) {
							const fl = frames[k]?.left ?? null
							if (fl !== null) top.stack.push(fl)
						}
						break
					}
					for (let i = alts.length - 1; i >= 0; i -= 1) {
						const a = alts[i]
						if (a !== undefined && a.tag === "Packed") {
							if (a.right !== null) top.stack.push(a.right)
							if (a.left !== null) top.stack.push(a.left)
						}
					}
				} else {
					const alts = getSortedInterAlts(node, ir)
					for (let i = alts.length - 1; i >= 0; i -= 1) {
						const a = alts[i]
						if (a !== undefined) {
							if (a.right !== null) top.stack.push(a.right)
							if (a.left !== null) top.stack.push(a.left)
						}
					}
				}
				break
			}

			case "FinishPackedUser": {
				evalStack.pop()
				const { origNode, normNode } = top
				const count = countCandidates(normNode, ir, ir.maxCandidates, virtualCounter)
				const rule = ir.rules[normNode.gss.rule]
				const ruleName = rule?.name ?? ""
				const span = spanOf(tokens, normNode.gss.startPos, normNode.endPos, endOffset)

				if (count === 1) {
					const res = evalUniqueCstSubtree<K, SK>(
						normNode,
						true,
						ir,
						tokens,
						endOffset,
						stream,
						userValMemo,
						userGreenMemo,
						nestedValMemo,
						nestedGreenMemo,
						virtualCounter
					)
					const children = [...res.greenChildren]
					const green: GreenNode<K, SK> = {
						_tag: "GreenNode",
						rule: ruleName,
						byteWidth: computeByteWidth(children),
						children
					}
					userValMemo.set(origNode.id, res.value)
					userValMemo.set(normNode.id, res.value)
					userGreenMemo.set(origNode.id, green)
					userGreenMemo.set(normNode.id, green)
				} else if (rule === undefined || rule.resolver === null) {
					ambiguity = { rule: ruleName, span, reason: "no_resolver" }
				} else if (count > ir.maxCandidates) {
					ambiguity = { rule: ruleName, span, reason: "too_many_candidates" }
				} else {
					const cands = enumerateCstCandidates<K, SK>(
						normNode,
						ir,
						tokens,
						endOffset,
						stream,
						userValMemo,
						userGreenMemo,
						virtualCounter
					)
					const vals = cands.map((c) => c.value)
					const val = rule.resolver([vals[0], vals[1], ...vals.slice(2)], span)
					let winIdx = 0
					for (let i = 0; i < vals.length; i += 1) {
						if (Object.is(vals[i], val)) {
							winIdx = i
							break
						}
					}
					const children = [...(cands[winIdx]?.greenChildren ?? [])]
					const green: GreenNode<K, SK> = {
						_tag: "GreenNode",
						rule: ruleName,
						byteWidth: computeByteWidth(children),
						children
					}
					userValMemo.set(origNode.id, val)
					userValMemo.set(normNode.id, val)
					userGreenMemo.set(origNode.id, green)
					userGreenMemo.set(normNode.id, green)
				}
				break
			}

			case "LeoChain": {
				if (top.frameIdx < top.frames.length) {
					const f = top.frames[top.frameIdx++]
					if (f !== undefined && f.left !== null) {
						pushScanTrans(f.left, -999999998)
					}
					break
				}
				if (!top.scannedTail) {
					top.scannedTail = true
					const tail = top.tail
					if (ir.rules[tail.gss.rule]?.isUser ?? false) {
						if (!userValMemo.has(tail.id)) {
							evalStack.push({ tag: "EvalUser", origNode: tail })
						}
					} else {
						pushScanTrans(tail, -999999998)
					}
					break
				}

				evalStack.pop()
				const { frames, startFrameIdx, tail, endPos } = top
				const segStarts: number[] = [startFrameIdx]
				for (let k = startFrameIdx + 1; k < frames.length; k += 1) {
					const fk = frames[k]
					if (fk !== undefined && (ir.rules[fk.gss.rule]?.isUser ?? false)) {
						segStarts.push(k)
					}
				}

				const countMemo = new Map<number, number>()
				// To emit trivia/orphans strictly left-to-right across the entire Leo chain,
				// first check transparent ambiguity across ALL segments (inside-out for innermost rule!),
				// then materialize left children OUTSIDE-IN (left-to-right byte order!), then assemble GreenNodes INSIDE-OUT!
				const tailIsUser = ir.rules[tail.gss.rule]?.isUser ?? false
				if (!tailIsUser) {
					const tailCount = countTransparentSubtree(tail, ir, 1, virtualCounter, countMemo)
					if (tailCount > 1) {
						const lastSegStart = segStarts[segStarts.length - 1] ?? startFrameIdx
						const uFrame = frames[lastSegStart]
						const uRule = uFrame !== undefined ? ir.rules[uFrame.gss.rule] : undefined
						const ownerRule = uRule !== undefined ? ir.rules[uRule.owner] : undefined
						const reportStart = uFrame !== undefined ? uFrame.gss.startPos : tail.gss.startPos
						ambiguity = {
							rule: ownerRule?.name ?? uRule?.name ?? "",
							span: spanOf(tokens, reportStart, endPos, endOffset),
							reason: "no_resolver"
						}
						break
					}
				}
				for (let s = segStarts.length - 1; s >= 0 && ambiguity === null; s -= 1) {
					const segStart = segStarts[s] ?? startFrameIdx
					const segEnd =
						s + 1 < segStarts.length ? (segStarts[s + 1] ?? frames.length) : frames.length
					const uFrame = frames[segStart]
					for (let k = segStart; k < segEnd; k += 1) {
						const fk = frames[k]
						if (fk !== undefined && fk.left !== null) {
							if (countTransparentSubtree(fk.left, ir, 1, virtualCounter, countMemo) > 1) {
								const uRule = uFrame !== undefined ? ir.rules[uFrame.gss.rule] : undefined
								const ownerRule = uRule !== undefined ? ir.rules[uRule.owner] : undefined
								const reportStart = uFrame !== undefined ? uFrame.gss.startPos : 0
								ambiguity = {
									rule: ownerRule?.name ?? uRule?.name ?? "",
									span: spanOf(tokens, reportStart, endPos, endOffset),
									reason: "no_resolver"
								}
								break
							}
						}
					}
				}
				if (ambiguity !== null) break

				// Evaluate left item groups OUTSIDE-IN (strictly left-to-right byte order for CstByteStream!)
				const frameLeftVals: unknown[][] = []
				const frameLeftGreens: GreenChild<K, SK>[][] = []
				for (let k = startFrameIdx; k < frames.length; k += 1) {
					const fk = frames[k]
					const vals: unknown[] = []
					const greens: GreenChild<K, SK>[] = []
					if (fk !== undefined && fk.left !== null) {
						const leftNodes: Forest[] = []
						let cur: Forest | null = fk.left
						while (cur !== null && cur.tag === "Inter") {
							if (cur.right0 !== null) leftNodes.push(cur.right0)
							cur = cur.left0
						}
						if (cur !== null) leftNodes.push(cur)
						for (let li = leftNodes.length - 1; li >= 0; li -= 1) {
							const ln = leftNodes[li]
							if (ln !== undefined) {
								const res = evalUniqueCstSubtree<K, SK>(
									ln,
									false,
									ir,
									tokens,
									endOffset,
									stream,
									userValMemo,
									userGreenMemo,
									nestedValMemo,
									nestedGreenMemo,
									virtualCounter
								)
								vals.push(res.value)
								for (let gi = 0; gi < res.greenChildren.length; gi += 1) {
									const gc = res.greenChildren[gi]
									if (gc !== undefined) greens.push(gc)
								}
							}
						}
					}
					frameLeftVals.push(vals)
					frameLeftGreens.push(greens)
				}

				// Evaluate tail
				let curVal: unknown
				let curChildren: GreenChild<K, SK>[]
				if (tailIsUser) {
					curVal = userValMemo.get(tail.id)
					const gn = userGreenMemo.get(tail.id)
					curChildren = gn !== undefined ? [gn] : []
				} else {
					const res = evalUniqueCstSubtree<K, SK>(
						tail,
						false,
						ir,
						tokens,
						endOffset,
						stream,
						userValMemo,
						userGreenMemo,
						nestedValMemo,
						nestedGreenMemo,
						virtualCounter
					)
					curVal = res.value
					curChildren = [...res.greenChildren]
				}

				// Assemble values & user-rule GreenNodes INSIDE-OUT
				let topGreen: GreenNode<K, SK> | null = null
				for (let s = segStarts.length - 1; s >= 0; s -= 1) {
					const segStart = segStarts[s] ?? startFrameIdx
					const segEnd =
						s + 1 < segStarts.length ? (segStarts[s + 1] ?? frames.length) : frames.length
					for (let k = segEnd - 1; k >= segStart; k -= 1) {
						const fk = frames[k]
						if (fk === undefined) continue
						const branch = ir.branches[fk.branch]
						if (branch === undefined) continue
						const localIdx = k - startFrameIdx
						const itemVals = [...(frameLeftVals[localIdx] ?? []), curVal]
						applyTokMaps(ir, fk.branch, itemVals)
						const span = spanOf(tokens, fk.gss.startPos, endPos, endOffset)
						curVal = evalBuild(branch.build, itemVals, span)

						const leftG = frameLeftGreens[localIdx] ?? []
						const combined: GreenChild<K, SK>[] = []
						for (let gi = 0; gi < leftG.length; gi += 1) {
							const gc = leftG[gi]
							if (gc !== undefined) combined.push(gc)
						}
						for (let gi = 0; gi < curChildren.length; gi += 1) {
							const gc = curChildren[gi]
							if (gc !== undefined) combined.push(gc)
						}
						curChildren = combined
					}
					const uFrame = frames[segStart]
					const uRule = uFrame !== undefined ? ir.rules[uFrame.gss.rule] : undefined
					const segGreen: GreenNode<K, SK> = {
						_tag: "GreenNode",
						rule: uRule?.name ?? "",
						byteWidth: computeByteWidth(curChildren),
						children: curChildren
					}
					topGreen = segGreen
					curChildren = [segGreen]
				}

				if (top.origNode !== null) {
					userValMemo.set(top.origNode.id, curVal)
					if (topGreen !== null) userGreenMemo.set(top.origNode.id, topGreen)
				}
				if (top.normNode !== null) {
					userValMemo.set(top.normNode.id, curVal)
					if (topGreen !== null) userGreenMemo.set(top.normNode.id, topGreen)
				}
				if (top.nestedKey !== null) {
					nestedValMemo.set(top.nestedKey, curVal)
					if (topGreen !== null) nestedGreenMemo.set(top.nestedKey, topGreen)
				}
				break
			}

			default:
				assertNever(top)
		}
	}

	if (ambiguity !== null) {
		return { _tag: "Ambiguous", ambiguity }
	}

	const rootVal = userValMemo.get(root.id)
	const rootGreen = userGreenMemo.get(root.id)
	if (rootGreen === undefined) {
		const fallbackChildren: GreenChild<K, SK>[] = []
		flushEofTriviaAndOrphans(stream, fallbackChildren)
		const green: GreenNode<K, SK> = {
			_tag: "GreenNode",
			rule: ir.rules[root.gss.rule]?.name ?? "",
			byteWidth: computeByteWidth(fallbackChildren),
			children: fallbackChildren
		}
		return {
			_tag: "Parsed",
			value: recoverValue<T>(rootVal),
			cst: createRedNode<K, SK>(green, 0, null),
			span: spanOf(tokens, root.gss.startPos, root.endPos, endOffset)
		}
	}

	const finalGreen = spliceTriviaAndOrphans<K, SK>(rootGreen, stream)

	return {
		_tag: "Parsed",
		value: recoverValue<T>(rootVal),
		cst: createRedNode<K, SK>(finalGreen, 0, null),
		span: spanOf(tokens, root.gss.startPos, root.endPos, endOffset)
	}
}
