import type { BranchId, CompiledIR, KindId, RuleId, SlotId } from "../compile/ir.ts"
import { assertNever, type ParseError, type Token } from "../errors.ts"
import { TESTING_CONFIG } from "../internal/testing.ts"
import { createToken } from "../lex/utf8.ts"
import { TokenLog } from "../token-log.ts"
import { computeExpected, extractErrorContext } from "./expected.ts"
import { finalizeLeo } from "./leo.ts"
import {
	createSession,
	type DeadStateImpl,
	type Forest,
	type FrontierItem,
	type GssEdge,
	type GssNode,
	type InterNode,
	type LeafNode,
	type LeoLink,
	type LiveStateImpl,
	MAX_NODE_ID,
	type NontermAlt,
	type NontermNode,
	type Packed,
	type Session,
	type StateImpl
} from "./structures.ts"

type WorkItem =
	| {
			readonly tag: "Desc"
			readonly slot: SlotId
			readonly left: Forest | null
			readonly gss: GssNode
	  }
	| {
			readonly tag: "Complete"
			readonly branch: BranchId
			readonly left: Forest | null
			readonly right: Forest | null
			readonly gss: GssNode
	  }
	| { readonly tag: "Leo"; readonly link: LeoLink; readonly tail: NontermNode }

interface StepContext {
	readonly session: Session
	readonly ir: CompiledIR
	readonly pos: number
	readonly work: WorkItem[]
	workHead: number
	readonly gssHere: Map<number, GssNode>
	readonly popped: Map<number, NontermNode>
	readonly interHere: Map<number, Map<SlotId, InterNode>>
	readonly frontier: Map<KindId, FrontierItem[]>
	readonly newEdges: GssEdge[]
	accept: NontermNode | null
}

function newStepContext(session: Session, pos: number): StepContext {
	session.seen.clear()
	return {
		session,
		ir: session.ir,
		pos,
		work: [],
		workHead: 0,
		gssHere: new Map(),
		popped: new Map(),
		interHere: new Map(),
		frontier: new Map(),
		newEdges: [],
		accept: null
	}
}

function allocGssId(session: Session): number {
	const id = session.nextGssId
	if (id >= MAX_NODE_ID) {
		session.capacityExceeded = true
		return 0
	}
	session.nextGssId = id + 1
	return id
}

function allocNodeId(session: Session): number {
	const id = session.nextNodeId
	if (id >= MAX_NODE_ID) {
		session.capacityExceeded = true
		return 0
	}
	session.nextNodeId = id + 1
	return id
}

function addFrontier(ctx: StepContext, kind: KindId, item: FrontierItem): void {
	let bucket = ctx.frontier.get(kind)
	if (bucket === undefined) {
		bucket = [item]
		ctx.frontier.set(kind, bucket)
		return
	}
	if (TESTING_CONFIG.debugAssertDedup) {
		for (let i = 0; i < bucket.length; i += 1) {
			const existing = bucket[i]
			if (
				existing !== undefined &&
				existing.slot === item.slot &&
				existing.left === item.left &&
				existing.gss === item.gss
			) {
				throw new Error("debugAssertDedup: duplicate FrontierItem")
			}
		}
	}
	bucket.push(item)
}

function enqueueDesc(ctx: StepContext, slot: SlotId, left: Forest | null, gss: GssNode): void {
	const leftKey = left !== null ? left.id + 1 : 0
	if (!ctx.session.seen.add(gss.id, slot, leftKey)) return
	ctx.work.push({ tag: "Desc", slot, left, gss })
}

function internInter(
	ctx: StepContext,
	slot: SlotId,
	gss: GssNode,
	branch: BranchId,
	left: Forest | null,
	right: Forest | null
): InterNode {
	let bySlot = ctx.interHere.get(gss.id)
	if (bySlot === undefined) {
		bySlot = new Map()
		ctx.interHere.set(gss.id, bySlot)
	}
	const existing = bySlot.get(slot)
	if (existing !== undefined) {
		if (ctx.session.buildForest) {
			if (TESTING_CONFIG.debugAssertDedup) {
				if (existing.branch0 === branch && existing.left0 === left && existing.right0 === right) {
					throw new Error("debugAssertDedup: duplicate InterNode primary alt")
				}
				if (existing.extraAlts !== null) {
					for (let i = 0; i < existing.extraAlts.length; i += 1) {
						const alt = existing.extraAlts[i]
						if (
							alt !== undefined &&
							alt.branch === branch &&
							alt.left === left &&
							alt.right === right
						) {
							throw new Error("debugAssertDedup: duplicate InterNode extra alt")
						}
					}
				}
			}
			const packed: Packed = { tag: "Packed", branch, left, right }
			if (existing.extraAlts === null) {
				existing.extraAlts = [packed]
			} else {
				existing.extraAlts.push(packed)
			}
			if (TESTING_CONFIG.counters !== null) {
				TESTING_CONFIG.counters.packedAlts += 1
			}
		}
		return existing
	}

	const id = allocNodeId(ctx.session)
	const node: InterNode = {
		tag: "Inter",
		id,
		slot,
		gss,
		endPos: ctx.pos,
		branch0: branch,
		left0: ctx.session.buildForest ? left : null,
		right0: ctx.session.buildForest ? right : null,
		extraAlts: null
	}
	bySlot.set(slot, node)
	if (TESTING_CONFIG.counters !== null) {
		TESTING_CONFIG.counters.sppfNodes += 1
		if (ctx.session.buildForest) {
			TESTING_CONFIG.counters.packedAlts += 1
		}
	}
	return node
}

function pushContinuation(
	ctx: StepContext,
	nextSlot: SlotId,
	left: Forest | null,
	parent: GssNode,
	child: Forest | null
): void {
	const ir = ctx.ir
	if (ir.isEnd[nextSlot] === 1) {
		ctx.work.push({
			tag: "Complete",
			branch: ir.slotBranch[nextSlot] ?? 0,
			left,
			right: child,
			gss: parent
		})
		return
	}
	if (ir.slotDot[nextSlot] === 1) {
		enqueueDesc(ctx, nextSlot, child, parent)
		return
	}
	const inter = internInter(ctx, nextSlot, parent, ir.slotBranch[nextSlot] ?? 0, left, child)
	enqueueDesc(ctx, nextSlot, inter, parent)
}

function gssFor(
	ctx: StepContext,
	rule: RuleId,
	state: number
): { readonly node: GssNode; readonly created: boolean } {
	const ir = ctx.ir
	const rsId = (ir.ruleStateOffset[rule] ?? 0) + state
	const existing = ctx.gssHere.get(rsId)
	if (existing !== undefined) {
		return { node: existing, created: false }
	}

	const id = allocGssId(ctx.session)
	const v: GssNode = {
		id,
		rule,
		state,
		startPos: ctx.pos,
		edges: []
	}
	ctx.gssHere.set(rsId, v)
	if (TESTING_CONFIG.counters !== null) {
		TESTING_CONFIG.counters.gssNodes += 1
	}

	const adm = ir.admitted[rsId] ?? []
	const slotItem = ir.slotItem
	for (let i = 0; i < adm.length; i += 1) {
		const bid = adm[i]
		if (bid === undefined) continue
		const branch = ir.branches[bid]
		if (branch === undefined) continue
		const s0 = branch.firstSlot
		const item0 = slotItem[s0] ?? -1
		if (item0 >= 0) {
			// Deferred Tok-initial branch dispatch (§7.3–§7.4): bypass Desc/seen
			addFrontier(ctx, item0, { slot: s0, left: null, gss: v })
		} else {
			enqueueDesc(ctx, s0, null, v)
		}
	}

	return { node: v, created: true }
}

function processDesc(ctx: StepContext, slot: SlotId, left: Forest | null, gss: GssNode): void {
	if (TESTING_CONFIG.counters !== null) {
		TESTING_CONFIG.counters.descriptors += 1
	}
	const ir = ctx.ir
	const itemVal = ir.slotItem[slot] ?? -1
	if (itemVal === -1) {
		// End slot (only epsilon dot=0 branches reach this via Desc)
		ctx.work.push({
			tag: "Complete",
			branch: ir.slotBranch[slot] ?? 0,
			left: null,
			right: null,
			gss
		})
		return
	}
	if (itemVal >= 0) {
		addFrontier(ctx, itemVal, { slot, left, gss })
		return
	}
	// Ref item: rule = -2 - itemVal
	const childRule = -2 - itemVal
	const site = ir.slotSite[slot] ?? -1
	const childState = site < 0 ? 0 : (ir.transitions[site]?.[gss.state] ?? 0)
	const { node: v, created } = gssFor(ctx, childRule, childState)
	const nextSlot = slot + 1
	if (TESTING_CONFIG.debugAssertDedup) {
		for (let i = 0; i < v.edges.length; i += 1) {
			const ex = v.edges[i]
			if (ex !== undefined && ex.nextSlot === nextSlot && ex.left === left && ex.parent === gss) {
				throw new Error("debugAssertDedup: duplicate GssEdge")
			}
		}
	}
	const edge: GssEdge = {
		nextSlot,
		left,
		parent: gss,
		leo: null
	}
	v.edges.push(edge)
	ctx.newEdges.push(edge)
	if (TESTING_CONFIG.counters !== null) {
		TESTING_CONFIG.counters.gssEdges += 1
	}
	if (!created) {
		const poppedNode = ctx.popped.get(v.id)
		if (poppedNode !== undefined) {
			pushContinuation(ctx, edge.nextSlot, edge.left, edge.parent, poppedNode)
		}
	}
}

function nontermAltsEqual(a: NontermAlt, b: NontermAlt): boolean {
	if (a.tag !== b.tag) return false
	if (a.tag === "Packed" && b.tag === "Packed") {
		return a.branch === b.branch && a.left === b.left && a.right === b.right
	}
	if (a.tag === "LeoPacked" && b.tag === "LeoPacked") {
		return a.chain === b.chain && a.tail === b.tail
	}
	return false
}

function completeWith(ctx: StepContext, gss: GssNode, alt: NontermAlt | null): void {
	const existing = ctx.popped.get(gss.id)
	if (existing !== undefined) {
		if (ctx.session.buildForest && alt !== null) {
			if (TESTING_CONFIG.debugAssertDedup) {
				if (existing.firstAlt !== null && nontermAltsEqual(existing.firstAlt, alt)) {
					throw new Error("debugAssertDedup: duplicate NontermNode primary alt")
				}
				if (existing.extraAlts !== null) {
					for (let i = 0; i < existing.extraAlts.length; i += 1) {
						const ea = existing.extraAlts[i]
						if (ea !== undefined && nontermAltsEqual(ea, alt)) {
							throw new Error("debugAssertDedup: duplicate NontermNode extra alt")
						}
					}
				}
			}
			if (existing.firstAlt === null) {
				existing.firstAlt = alt
			} else if (existing.extraAlts === null) {
				existing.extraAlts = [alt]
			} else {
				existing.extraAlts.push(alt)
			}
			if (TESTING_CONFIG.counters !== null) {
				TESTING_CONFIG.counters.packedAlts += 1
			}
		}
		return
	}

	const id = allocNodeId(ctx.session)
	const node: NontermNode = {
		tag: "Nonterm",
		id,
		gss,
		endPos: ctx.pos,
		firstAlt: ctx.session.buildForest ? alt : null,
		extraAlts: null
	}
	ctx.popped.set(gss.id, node)
	if (TESTING_CONFIG.counters !== null) {
		TESTING_CONFIG.counters.sppfNodes += 1
		if (ctx.session.buildForest && alt !== null) {
			TESTING_CONFIG.counters.packedAlts += 1
		}
	}
	if (gss === ctx.session.root) {
		ctx.accept = node
	}

	const edges = gss.edges
	for (let i = 0; i < edges.length; i += 1) {
		const e = edges[i]
		if (e === undefined) continue
		if (e.leo !== null) {
			ctx.work.push({ tag: "Leo", link: e.leo, tail: node })
		} else {
			pushContinuation(ctx, e.nextSlot, e.left, e.parent, node)
		}
	}
}

function runClosure(ctx: StepContext): void {
	const buildForest = ctx.session.buildForest
	while (ctx.workHead < ctx.work.length) {
		if (ctx.session.capacityExceeded) return
		const w = ctx.work[ctx.workHead++]
		if (w === undefined) continue
		switch (w.tag) {
			case "Desc":
				processDesc(ctx, w.slot, w.left, w.gss)
				break
			case "Complete": {
				const alt: NontermAlt | null = buildForest
					? { tag: "Packed", branch: w.branch, left: w.left, right: w.right }
					: null
				completeWith(ctx, w.gss, alt)
				break
			}
			case "Leo": {
				const alt: NontermAlt | null =
					buildForest && w.link.chain !== null
						? { tag: "LeoPacked", chain: w.link.chain, tail: w.tail }
						: null
				completeWith(ctx, w.link.target, alt)
				break
			}
			default:
				assertNever(w)
		}
	}
}

function finishStep(
	ctx: StepContext,
	tokens: TokenLog<Token<string>> | null
): LiveStateImpl | DeadStateImpl {
	if (ctx.session.capacityExceeded) {
		return {
			tag: "Dead",
			session: ctx.session,
			pos: ctx.pos,
			failure: { _tag: "CapacityExceeded" }
		}
	}
	finalizeLeo(ctx.newEdges, ctx.ir, ctx.session.buildForest, ctx.session.root)
	return {
		tag: "Live",
		session: ctx.session,
		pos: ctx.pos,
		tokens,
		frontier: ctx.frontier,
		accept: ctx.accept
	}
}

function narrowTokenKind(token: Token<string>, kind: string): Token<string> {
	return createToken(kind, token.span, token.origin, token.bytes)
}

/** Starts a Tier 3 persistent lockstep streaming GLL state at position 0. */
export function startGllImpl(ir: CompiledIR, entry: string, buildForest: boolean): StateImpl {
	const session = createSession(ir, entry, buildForest)
	const ctx = newStepContext(session, 0)
	const { node: root } = gssFor(ctx, session.entryRule, 0)
	session.root = root
	runClosure(ctx)
	const initTokens: TokenLog<Token<string>> | null = buildForest
		? TokenLog.ofEmpty<Token<string>>()
		: null
	return finishStep(ctx, initTokens)
}

/** Pure persistent step: returns a new `StateImpl` without mutating `state`. */
export function feedGllImpl(state: StateImpl, token: Token<string>): StateImpl {
	if (state.tag === "Dead") {
		return {
			tag: "Dead",
			session: state.session,
			pos: state.pos + 1,
			failure: state.failure
		}
	}

	const session = state.session
	const ir = session.ir
	const kindToId = ir.tokens.kindToId
	const kinds = token.altKinds !== undefined ? token.altKinds : [token.kind]

	const matched: { readonly kindName: string; readonly items: readonly FrontierItem[] }[] = []
	for (let i = 0; i < kinds.length; i += 1) {
		const kName = kinds[i]
		if (kName === undefined) continue
		const kId = kindToId.get(kName)
		if (kId === undefined) continue
		const items = state.frontier.get(kId)
		if (items !== undefined && items.length > 0) {
			matched.push({ kindName: kName, items })
		}
	}

	if (matched.length === 0) {
		const expected = computeExpected<string>(
			state.frontier,
			state.accept,
			session.root,
			state.pos,
			ir
		)
		const context = extractErrorContext(state.frontier, state.pos, state.tokens, ir)
		const failure: ParseError<string> = {
			_tag: "UnexpectedToken",
			token,
			tokenIndex: state.pos,
			expected,
			context
		}
		return {
			tag: "Dead",
			session,
			pos: state.pos + 1,
			failure
		}
	}

	const ctx = newStepContext(session, state.pos + 1)
	const buildForest = session.buildForest

	for (let m = 0; m < matched.length; m += 1) {
		const entry = matched[m]
		if (entry === undefined) continue
		const tok = entry.kindName === token.kind ? token : narrowTokenKind(token, entry.kindName)
		let leaf: LeafNode | null = null
		if (buildForest) {
			const leafId = allocNodeId(session)
			leaf = { tag: "Leaf", id: leafId, pos: state.pos, token: tok }
			if (TESTING_CONFIG.counters !== null) {
				TESTING_CONFIG.counters.sppfNodes += 1
			}
		}
		const items = entry.items
		for (let i = 0; i < items.length; i += 1) {
			const it = items[i]
			if (it === undefined) continue
			pushContinuation(ctx, it.slot + 1, it.left, it.gss, leaf)
		}
	}

	runClosure(ctx)
	const nextTokens = state.tokens !== null ? state.tokens.append(token) : null
	return finishStep(ctx, nextTokens)
}

/**
 * Lightweight recognize-mode step feeding raw token kind IDs directly without allocating `Token` objects.
 * Used for `recognizeBatch` fallback and zero-allocation error diagnostics.
 */
export function feedGllKindIds(
	state: StateImpl,
	kindId: KindId,
	altKindIds: readonly KindId[] | null
): StateImpl {
	if (state.tag === "Dead") {
		return {
			tag: "Dead",
			session: state.session,
			pos: state.pos + 1,
			failure: state.failure
		}
	}

	const session = state.session
	const matchedItems: (readonly FrontierItem[])[] = []
	if (altKindIds !== null) {
		for (let i = 0; i < altKindIds.length; i += 1) {
			const k = altKindIds[i]
			if (k === undefined) continue
			const items = state.frontier.get(k)
			if (items !== undefined && items.length > 0) {
				matchedItems.push(items)
			}
		}
	} else {
		const items = state.frontier.get(kindId)
		if (items !== undefined && items.length > 0) {
			matchedItems.push(items)
		}
	}

	if (matchedItems.length === 0) {
		return {
			tag: "Dead",
			session,
			pos: state.pos + 1,
			failure: { _tag: "CapacityExceeded" }
		}
	}

	const ctx = newStepContext(session, state.pos + 1)
	for (let m = 0; m < matchedItems.length; m += 1) {
		const items = matchedItems[m]
		if (items === undefined) continue
		for (let i = 0; i < items.length; i += 1) {
			const it = items[i]
			if (it === undefined) continue
			pushContinuation(ctx, it.slot + 1, it.left, it.gss, null)
		}
	}

	runClosure(ctx)
	return finishStep(ctx, null)
}
