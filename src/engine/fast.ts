import { bitsetHas, type CompiledIR, evalBuild } from "../compile/ir.ts"
import type { ParseError, Token } from "../errors.ts"
import { recoverKind, recoverToken, recoverValue } from "../internal/erased.ts"
import { TESTING_CONFIG } from "../internal/testing.ts"
import type { ParseResult } from "../results.ts"
import { spanOfArray, type Span } from "../span.ts"
import { computeExpected, extractErrorContext } from "./expected.ts"
import { feedGllImpl, startGllImpl } from "./step.ts"
import type { LiveStateImpl, StateImpl } from "./structures.ts"

const FRAME_BRANCH = 0
const FRAME_LIST_BASE = 1
const FRAME_LIST_STEP = 2
const FRAME_PRATT_NUD = 3
const FRAME_PRATT_LED = 4

function narrowError<K extends string>(error: ParseError<string>): ParseError<K> {
	switch (error._tag) {
		case "InvalidCharacters":
		case "CapacityExceeded":
			return error
		case "UnexpectedToken":
			return {
				_tag: "UnexpectedToken",
				token: recoverToken<K>(error.token),
				tokenIndex: error.tokenIndex,
				expected: error.expected.map((e) =>
					e._tag === "Token"
						? e.display !== undefined
							? { _tag: "Token", kind: recoverKind<K>(e.kind), display: e.display }
							: { _tag: "Token", kind: recoverKind<K>(e.kind) }
						: e
				),
				context: error.context,
				...(error.hint !== undefined ? { hint: error.hint } : {})
			}
		case "UnexpectedEnd":
			return {
				_tag: "UnexpectedEnd",
				offset: error.offset,
				expected: error.expected.map((e) =>
					e._tag === "Token"
						? e.display !== undefined
							? { _tag: "Token", kind: recoverKind<K>(e.kind), display: e.display }
							: { _tag: "Token", kind: recoverKind<K>(e.kind) }
						: e
				),
				context: error.context,
				...(error.hint !== undefined ? { hint: error.hint } : {})
			}
	}
}

function attachDiagnoseHint(
	ir: CompiledIR,
	error: ParseError<string>,
	tokens: readonly Token<string>[],
	live: LiveStateImpl
): ParseError<string> {
	if (ir.diagnoseHooks.length === 0) return error
	if (error._tag !== "UnexpectedToken" && error._tag !== "UnexpectedEnd") return error

	// Minimal ParseState facade over `live` for post-failure diagnose hooks (§10.3)
	const makeFacade = (st: StateImpl) => {
		const obj = {
			get position(): number {
				return st.pos
			},
			get canFinish(): boolean {
				return st.tag === "Live" && st.accept !== null
			},
			get alive(): boolean {
				return st.tag === "Live"
			},
			expected() {
				if (st.tag === "Dead") return []
				return computeExpected<string>(st.frontier, st.accept, st.session.root, st.pos, ir)
			},
			feed(tok: Token<string>) {
				return makeFacade(feedGllImpl(st, tok))
			},
			finish(endOff: number): ParseResult<string, unknown> {
				if (st.tag === "Dead") return { _tag: "Rejected", error: st.failure }
				return {
					_tag: "Rejected",
					error: {
						_tag: "UnexpectedEnd",
						offset: endOff,
						expected: computeExpected<string>(st.frontier, st.accept, st.session.root, st.pos, ir),
						context: extractErrorContext(st.frontier, st.pos, tokens, ir)
					}
				}
			}
		}
		return obj
	}

	const facade = makeFacade(live)
	for (let i = 0; i < ir.diagnoseHooks.length; i += 1) {
		const hook = ir.diagnoseHooks[i]
		if (hook === undefined) continue
		const hint = hook(error, tokens, facade)
		if (hint !== null) {
			return { ...error, hint }
		}
	}
	return error
}

/**
 * Shared exact failure-diagnostics builder used ONLY on syntax errors in Tier 1 (`fast.ts`) and
 * Tier 2 (`batch-gll.ts`). Runs recognize-mode Tier 3 GLL up to the error token (zero SPPF,
 * zero TokenLog, counters paused) so `expected()`, `context`, and `diagnose` hooks are guaranteed
 * bit-for-bit identical to Tier 3 (G6, G9).
 */
export function buildExactParseError<K extends string>(
	ir: CompiledIR,
	entry: string,
	tokens: readonly Token<string>[],
	endOffset: number
): ParseError<K> {
	const savedCounters = TESTING_CONFIG.counters
	TESTING_CONFIG.counters = null
	try {
		let st = startGllImpl(ir, entry, false)
		let lastLive: LiveStateImpl | null = st.tag === "Live" ? st : null
		for (let i = 0; i < tokens.length; i += 1) {
			const tok = tokens[i]
			if (tok === undefined) break
			const next = feedGllImpl(st, tok)
			if (next.tag === "Dead") {
				let failure = next.failure
				if (failure._tag === "UnexpectedToken" && lastLive !== null) {
					const ctx = extractErrorContext(lastLive.frontier, lastLive.pos, tokens, ir)
					failure = { ...failure, context: ctx }
					failure = attachDiagnoseHint(ir, failure, tokens, lastLive)
				}
				return narrowError<K>(failure)
			}
			st = next
			lastLive = next
		}
		if (st.tag === "Live") {
			let err: ParseError<string> = {
				_tag: "UnexpectedEnd",
				offset: endOffset,
				expected: computeExpected<string>(st.frontier, st.accept, st.session.root, st.pos, ir),
				context: extractErrorContext(st.frontier, st.pos, tokens, ir)
			}
			err = attachDiagnoseHint(ir, err, tokens, st)
			return narrowError<K>(err)
		}
		return narrowError<K>(st.failure)
	} finally {
		TESTING_CONFIG.counters = savedCounters
	}
}

/**
 * Tier 1 Batch Certified Deterministic Engine (`LL1_CLEAN` + `PRATT_CLEAN`, §7.1):
 * Strictly iterative flat-`Int32Array` stack machine with ZERO GSS, ZERO SPPF, ZERO `Map`/`Set`
 * allocations, and ZERO second evaluation pass.
 */
export function parseTokensFast<K extends string, T>(
	ir: CompiledIR,
	entry: string,
	tokens: readonly Token<K>[],
	endOffset: number
): ParseResult<K, T> {
	const entryRule = ir.userRuleIds.get(entry)
	if (entryRule === undefined) {
		throw new Error(`Unknown entry rule "${entry}"`)
	}

	const numKinds = ir.numKinds
	const eofKind = ir.eofKind
	const laCount = numKinds + 1
	const kindToId = ir.tokens.kindToId
	const tokenCount = tokens.length

	// Pre-map token kinds into a flat Int32Array once (eliminates repeated Map.get in the hot loop)
	const kindIds = new Int32Array(tokenCount)
	for (let i = 0; i < tokenCount; i += 1) {
		const tok = tokens[i]
		kindIds[i] = tok !== undefined ? (kindToId.get(tok.kind) ?? -1) : -1
	}

	const {
		slotBranch,
		slotItem,
		slotSite,
		slotMapFn,
		isEnd,
		ruleStateOffset,
		transitions,
		branches
	} = ir
	const { ll1Table, ll1Lists, prattTables } = ir.fast
	const counters = TESTING_CONFIG.counters

	// Flat growable Int32Array frame stack
	let cap = 64
	let sp = -1
	let fKind = new Uint8Array(cap)
	let fSlot = new Int32Array(cap)
	let fState = new Int32Array(cap)
	let fStartPos = new Int32Array(cap)
	let fValBase = new Int32Array(cap)
	let fExtra = new Int32Array(cap)

	function pushFrame(
		kind: number,
		slot: number,
		state: number,
		startPos: number,
		valBase: number,
		extra: number
	): void {
		sp += 1
		if (sp === cap) {
			const nextCap = cap << 1
			const nk = new Uint8Array(nextCap)
			nk.set(fKind)
			fKind = nk
			const ns = new Int32Array(nextCap)
			ns.set(fSlot)
			fSlot = ns
			const nst = new Int32Array(nextCap)
			nst.set(fState)
			fState = nst
			const nsp = new Int32Array(nextCap)
			nsp.set(fStartPos)
			fStartPos = nsp
			const nvb = new Int32Array(nextCap)
			nvb.set(fValBase)
			fValBase = nvb
			const nex = new Int32Array(nextCap)
			nex.set(fExtra)
			fExtra = nex
			cap = nextCap
		}
		fKind[sp] = kind
		fSlot[sp] = slot
		fState[sp] = state
		fStartPos[sp] = startPos
		fValBase[sp] = valBase
		fExtra[sp] = extra
	}

	const valStack: unknown[] = []
	let pos = 0
	let lastPrattOpenRMask = 0n
	let failed = false

	function callRule(ruleId: number, localState: number): boolean {
		const la = pos < tokenCount ? (kindIds[pos] ?? -1) : eofKind
		if (la < 0) return false

		const pratt = prattTables.get(ruleId)
		if (pratt !== undefined) {
			if (la >= numKinds) return false
			const nudBid = pratt.nudTable[localState * numKinds + la] ?? -1
			if (nudBid < 0) return false
			const b = branches[nudBid]
			if (b === undefined) return false
			pushFrame(FRAME_PRATT_NUD, b.firstSlot, localState, pos, valStack.length, ruleId)
			return true
		}

		const rsId = (ruleStateOffset[ruleId] ?? 0) + localState
		const listSpec = ll1Lists.get(rsId)
		if (listSpec !== undefined) {
			const b = branches[listSpec.baseBranch]
			if (b === undefined) return false
			pushFrame(FRAME_LIST_BASE, b.firstSlot, localState, pos, valStack.length, rsId)
			return true
		}

		const bid = ll1Table[rsId * laCount + la] ?? -1
		if (bid < 0) return false
		const b = branches[bid]
		if (b === undefined) return false
		pushFrame(FRAME_BRANCH, b.firstSlot, localState, pos, valStack.length, 0)
		return true
	}

	if (!callRule(entryRule, 0)) {
		failed = true
	}

	while (!failed && sp >= 0) {
		if (counters !== null) counters.descriptors += 1
		const slot = fSlot[sp] ?? 0

		if (isEnd[slot] === 1) {
			const bid = slotBranch[slot] ?? 0
			const branch = branches[bid]
			const base = fValBase[sp] ?? 0
			const arity = valStack.length - base
			const values = arity > 0 ? valStack.splice(base, arity) : []
			const span: Span = spanOfArray(tokens, fStartPos[sp] ?? 0, pos, endOffset)
			const built = evalBuild(branch?.build ?? { tag: "Single" }, values, span)
			const kind = fKind[sp] ?? FRAME_BRANCH

			if (kind === FRAME_BRANCH) {
				sp -= 1
				valStack.push(built)
				continue
			}

			if (kind === FRAME_LIST_BASE || kind === FRAME_LIST_STEP) {
				const rsId = fExtra[sp] ?? 0
				const listSpec = ll1Lists.get(rsId)
				const la = pos < tokenCount ? (kindIds[pos] ?? -1) : eofKind
				if (
					listSpec !== undefined &&
					la >= 0 &&
					la < numKinds &&
					bitsetHas(listSpec.contFirst, 0, la)
				) {
					const stepBranch = branches[listSpec.stepBranch]
					if (stepBranch !== undefined) {
						valStack.push(built)
						fKind[sp] = FRAME_LIST_STEP
						fSlot[sp] = stepBranch.firstSlot + 1
						continue
					}
				}
				sp -= 1
				valStack.push(built)
				continue
			}

			// FRAME_PRATT_NUD or FRAME_PRATT_LED
			const ruleId = fExtra[sp] ?? 0
			const pratt = prattTables.get(ruleId)
			if (pratt === undefined) {
				sp -= 1
				valStack.push(built)
				continue
			}

			const shape = pratt.branchShape.get(bid)
			let openRMask = 0n
			let topPostfixBit = 0n
			if (shape === "postfix") {
				topPostfixBit = pratt.branchLeftBit.get(bid) ?? 0n
			} else if (shape === "prefix" || shape === "infix") {
				openRMask = (pratt.branchRightBit.get(bid) ?? 0n) | lastPrattOpenRMask
			}

			const callerState = fState[sp] ?? 0
			const la = pos < tokenCount ? (kindIds[pos] ?? -1) : eofKind
			if (la >= 0 && la < numKinds) {
				const ledBid = pratt.ledTable[callerState * numKinds + la] ?? -1
				if (ledBid >= 0) {
					const leftSite = pratt.branchLeftSite.get(ledBid) ?? -1
					const leftState = leftSite < 0 ? 0 : (transitions[leftSite]?.[callerState] ?? 0)
					const rMask = pratt.stateRMask[leftState] ?? 0n
					const noPostfix = pratt.stateNoPostfixMask[leftState] ?? 0n
					if ((openRMask & rMask) === 0n && (topPostfixBit & noPostfix) === 0n) {
						const ledBranch = branches[ledBid]
						if (ledBranch !== undefined) {
							valStack.push(built)
							fKind[sp] = FRAME_PRATT_LED
							fSlot[sp] = ledBranch.firstSlot + 1
							continue
						}
					}
				}
			}

			lastPrattOpenRMask = openRMask
			sp -= 1
			valStack.push(built)
			continue
		}

		const itemVal = slotItem[slot] ?? -1
		if (itemVal >= 0) {
			const la = pos < tokenCount ? (kindIds[pos] ?? -1) : eofKind
			if (la !== itemVal) {
				failed = true
				break
			}
			const tok = tokens[pos]
			const mapFn = slotMapFn[slot] ?? null
			if (tok !== undefined) {
				valStack.push(mapFn !== null ? mapFn(tok, tok.span) : tok)
			} else {
				valStack.push(undefined)
			}
			pos += 1
			fSlot[sp] = slot + 1
			continue
		}

		// Ref item
		const childRule = -2 - itemVal
		const site = slotSite[slot] ?? -1
		const childState = site < 0 ? 0 : (transitions[site]?.[fState[sp] ?? 0] ?? 0)
		fSlot[sp] = slot + 1
		if (!callRule(childRule, childState)) {
			failed = true
			break
		}
	}

	if (failed || pos !== tokenCount) {
		return {
			_tag: "Rejected",
			error: buildExactParseError<K>(ir, entry, tokens, endOffset)
		}
	}

	return {
		_tag: "Parsed",
		value: recoverValue<T>(valStack[0]),
		span: spanOfArray(tokens, 0, tokenCount, endOffset)
	}
}

/**
 * Tier 1 Zero-Value Recognizer over pre-lexed tokens (`LL1_CLEAN` + `PRATT_CLEAN`).
 */
export function recognizeTokensFast(
	ir: CompiledIR,
	entry: string,
	tokens: readonly Token<string>[]
): boolean {
	const kindToId = ir.tokens.kindToId
	const n = tokens.length
	const kindIds = new Int32Array(n)
	for (let i = 0; i < n; i += 1) {
		const tok = tokens[i]
		kindIds[i] = tok !== undefined ? (kindToId.get(tok.kind) ?? -1) : -1
	}
	return recognizeKindIdsFast(ir, entry, kindIds, n)
}

function recognizeKindIdsFast(
	ir: CompiledIR,
	entry: string,
	kindIds: Int32Array,
	tokenCount: number
): boolean {
	const entryRule = ir.userRuleIds.get(entry)
	if (entryRule === undefined) {
		throw new Error(`Unknown entry rule "${entry}"`)
	}

	const numKinds = ir.numKinds
	const eofKind = ir.eofKind
	const laCount = numKinds + 1
	const { slotBranch, slotItem, slotSite, isEnd, ruleStateOffset, transitions, branches } = ir
	const { ll1Table, ll1Lists, prattTables } = ir.fast
	const counters = TESTING_CONFIG.counters

	let cap = 64
	let sp = -1
	let fKind = new Uint8Array(cap)
	let fSlot = new Int32Array(cap)
	let fState = new Int32Array(cap)
	let fExtra = new Int32Array(cap)

	function pushFrame(kind: number, slot: number, state: number, extra: number): void {
		sp += 1
		if (sp === cap) {
			const nextCap = cap << 1
			const nk = new Uint8Array(nextCap)
			nk.set(fKind)
			fKind = nk
			const ns = new Int32Array(nextCap)
			ns.set(fSlot)
			fSlot = ns
			const nst = new Int32Array(nextCap)
			nst.set(fState)
			fState = nst
			const nex = new Int32Array(nextCap)
			nex.set(fExtra)
			fExtra = nex
			cap = nextCap
		}
		fKind[sp] = kind
		fSlot[sp] = slot
		fState[sp] = state
		fExtra[sp] = extra
	}

	let pos = 0
	let lastPrattOpenRMask = 0n

	function callRule(ruleId: number, localState: number): boolean {
		const la = pos < tokenCount ? (kindIds[pos] ?? -1) : eofKind
		if (la < 0) return false

		const pratt = prattTables.get(ruleId)
		if (pratt !== undefined) {
			if (la >= numKinds) return false
			const nudBid = pratt.nudTable[localState * numKinds + la] ?? -1
			if (nudBid < 0) return false
			const b = branches[nudBid]
			if (b === undefined) return false
			pushFrame(FRAME_PRATT_NUD, b.firstSlot, localState, ruleId)
			return true
		}

		const rsId = (ruleStateOffset[ruleId] ?? 0) + localState
		const listSpec = ll1Lists.get(rsId)
		if (listSpec !== undefined) {
			const b = branches[listSpec.baseBranch]
			if (b === undefined) return false
			pushFrame(FRAME_LIST_BASE, b.firstSlot, localState, rsId)
			return true
		}

		const bid = ll1Table[rsId * laCount + la] ?? -1
		if (bid < 0) return false
		const b = branches[bid]
		if (b === undefined) return false
		pushFrame(FRAME_BRANCH, b.firstSlot, localState, 0)
		return true
	}

	if (!callRule(entryRule, 0)) return false

	while (sp >= 0) {
		if (counters !== null) counters.descriptors += 1
		const slot = fSlot[sp] ?? 0

		if (isEnd[slot] === 1) {
			const kind = fKind[sp] ?? FRAME_BRANCH
			if (kind === FRAME_BRANCH) {
				sp -= 1
				continue
			}
			if (kind === FRAME_LIST_BASE || kind === FRAME_LIST_STEP) {
				const listSpec = ll1Lists.get(fExtra[sp] ?? 0)
				const la = pos < tokenCount ? (kindIds[pos] ?? -1) : eofKind
				if (
					listSpec !== undefined &&
					la >= 0 &&
					la < numKinds &&
					bitsetHas(listSpec.contFirst, 0, la)
				) {
					const stepBranch = branches[listSpec.stepBranch]
					if (stepBranch !== undefined) {
						fKind[sp] = FRAME_LIST_STEP
						fSlot[sp] = stepBranch.firstSlot + 1
						continue
					}
				}
				sp -= 1
				continue
			}

			const bid = slotBranch[slot] ?? 0
			const pratt = prattTables.get(fExtra[sp] ?? 0)
			if (pratt === undefined) {
				sp -= 1
				continue
			}
			const shape = pratt.branchShape.get(bid)
			let openRMask = 0n
			let topPostfixBit = 0n
			if (shape === "postfix") {
				topPostfixBit = pratt.branchLeftBit.get(bid) ?? 0n
			} else if (shape === "prefix" || shape === "infix") {
				openRMask = (pratt.branchRightBit.get(bid) ?? 0n) | lastPrattOpenRMask
			}

			const callerState = fState[sp] ?? 0
			const la = pos < tokenCount ? (kindIds[pos] ?? -1) : eofKind
			if (la >= 0 && la < numKinds) {
				const ledBid = pratt.ledTable[callerState * numKinds + la] ?? -1
				if (ledBid >= 0) {
					const leftSite = pratt.branchLeftSite.get(ledBid) ?? -1
					const leftState = leftSite < 0 ? 0 : (transitions[leftSite]?.[callerState] ?? 0)
					const rMask = pratt.stateRMask[leftState] ?? 0n
					const noPostfix = pratt.stateNoPostfixMask[leftState] ?? 0n
					if ((openRMask & rMask) === 0n && (topPostfixBit & noPostfix) === 0n) {
						const ledBranch = branches[ledBid]
						if (ledBranch !== undefined) {
							fKind[sp] = FRAME_PRATT_LED
							fSlot[sp] = ledBranch.firstSlot + 1
							continue
						}
					}
				}
			}

			lastPrattOpenRMask = openRMask
			sp -= 1
			continue
		}

		const itemVal = slotItem[slot] ?? -1
		if (itemVal >= 0) {
			const la = pos < tokenCount ? (kindIds[pos] ?? -1) : eofKind
			if (la !== itemVal) return false
			pos += 1
			fSlot[sp] = slot + 1
			continue
		}

		const childRule = -2 - itemVal
		const site = slotSite[slot] ?? -1
		const childState = site < 0 ? 0 : (transitions[site]?.[fState[sp] ?? 0] ?? 0)
		fSlot[sp] = slot + 1
		if (!callRule(childRule, childState)) return false
	}

	return pos === tokenCount
}

/**
 * Tier 1 Zero-Token-Allocation Pull-Lex Recognizer (`LL1_CLEAN` + `PRATT_CLEAN`, §3.2, §7.1).
 * Drives the stack machine incrementally one pulled token at a time with zero `Token[]` array!
 */
export function recognizeFast(ir: CompiledIR, entry: string, input: Uint8Array): boolean {
	const entryRule = ir.userRuleIds.get(entry)
	if (entryRule === undefined) {
		throw new Error(`Unknown entry rule "${entry}"`)
	}

	const numKinds = ir.numKinds
	const eofKind = ir.eofKind
	const laCount = numKinds + 1
	const { slotBranch, slotItem, slotSite, isEnd, ruleStateOffset, transitions, branches } = ir
	const { ll1Table, ll1Lists, prattTables } = ir.fast
	const counters = TESTING_CONFIG.counters

	let cap = 64
	let sp = -1
	let fKind = new Uint8Array(cap)
	let fSlot = new Int32Array(cap)
	let fState = new Int32Array(cap)
	let fExtra = new Int32Array(cap)

	function pushFrame(kind: number, slot: number, state: number, extra: number): void {
		sp += 1
		if (sp === cap) {
			const nextCap = cap << 1
			const nk = new Uint8Array(nextCap)
			nk.set(fKind)
			fKind = nk
			const ns = new Int32Array(nextCap)
			ns.set(fSlot)
			fSlot = ns
			const nst = new Int32Array(nextCap)
			nst.set(fState)
			fState = nst
			const nex = new Int32Array(nextCap)
			nex.set(fExtra)
			fExtra = nex
			cap = nextCap
		}
		fKind[sp] = kind
		fSlot[sp] = slot
		fState[sp] = state
		fExtra[sp] = extra
	}

	let started = false
	let failed = false
	let lastPrattOpenRMask = 0n

	function callRule(ruleId: number, localState: number, la: number): boolean {
		const pratt = prattTables.get(ruleId)
		if (pratt !== undefined) {
			if (la >= numKinds) return false
			const nudBid = pratt.nudTable[localState * numKinds + la] ?? -1
			if (nudBid < 0) return false
			const b = branches[nudBid]
			if (b === undefined) return false
			pushFrame(FRAME_PRATT_NUD, b.firstSlot, localState, ruleId)
			return true
		}

		const rsId = (ruleStateOffset[ruleId] ?? 0) + localState
		const listSpec = ll1Lists.get(rsId)
		if (listSpec !== undefined) {
			const b = branches[listSpec.baseBranch]
			if (b === undefined) return false
			pushFrame(FRAME_LIST_BASE, b.firstSlot, localState, rsId)
			return true
		}

		const bid = ll1Table[rsId * laCount + la] ?? -1
		if (bid < 0) return false
		const b = branches[bid]
		if (b === undefined) return false
		pushFrame(FRAME_BRANCH, b.firstSlot, localState, 0)
		return true
	}

	function driveToken(la: number): boolean {
		if (!started) {
			started = true
			if (!callRule(entryRule ?? 0, 0, la)) {
				failed = true
				return false
			}
		}

		while (sp >= 0) {
			if (counters !== null) counters.descriptors += 1
			const slot = fSlot[sp] ?? 0

			if (isEnd[slot] === 1) {
				const kind = fKind[sp] ?? FRAME_BRANCH
				if (kind === FRAME_BRANCH) {
					sp -= 1
					continue
				}
				if (kind === FRAME_LIST_BASE || kind === FRAME_LIST_STEP) {
					const listSpec = ll1Lists.get(fExtra[sp] ?? 0)
					if (listSpec !== undefined && la < numKinds && bitsetHas(listSpec.contFirst, 0, la)) {
						const stepBranch = branches[listSpec.stepBranch]
						if (stepBranch !== undefined) {
							fKind[sp] = FRAME_LIST_STEP
							fSlot[sp] = stepBranch.firstSlot + 1
							continue
						}
					}
					sp -= 1
					continue
				}

				const bid = slotBranch[slot] ?? 0
				const pratt = prattTables.get(fExtra[sp] ?? 0)
				if (pratt === undefined) {
					sp -= 1
					continue
				}
				const shape = pratt.branchShape.get(bid)
				let openRMask = 0n
				let topPostfixBit = 0n
				if (shape === "postfix") {
					topPostfixBit = pratt.branchLeftBit.get(bid) ?? 0n
				} else if (shape === "prefix" || shape === "infix") {
					openRMask = (pratt.branchRightBit.get(bid) ?? 0n) | lastPrattOpenRMask
				}

				const callerState = fState[sp] ?? 0
				if (la < numKinds) {
					const ledBid = pratt.ledTable[callerState * numKinds + la] ?? -1
					if (ledBid >= 0) {
						const leftSite = pratt.branchLeftSite.get(ledBid) ?? -1
						const leftState = leftSite < 0 ? 0 : (transitions[leftSite]?.[callerState] ?? 0)
						const rMask = pratt.stateRMask[leftState] ?? 0n
						const noPostfix = pratt.stateNoPostfixMask[leftState] ?? 0n
						if ((openRMask & rMask) === 0n && (topPostfixBit & noPostfix) === 0n) {
							const ledBranch = branches[ledBid]
							if (ledBranch !== undefined) {
								fKind[sp] = FRAME_PRATT_LED
								fSlot[sp] = ledBranch.firstSlot + 1
								continue
							}
						}
					}
				}

				lastPrattOpenRMask = openRMask
				sp -= 1
				continue
			}

			const itemVal = slotItem[slot] ?? -1
			if (itemVal >= 0) {
				if (la !== itemVal) {
					failed = true
					return false
				}
				fSlot[sp] = slot + 1
				return true // consumed `la`! Wait for next pulled token
			}

			const childRule = -2 - itemVal
			const site = slotSite[slot] ?? -1
			const childState = site < 0 ? 0 : (transitions[site]?.[fState[sp] ?? 0] ?? 0)
			fSlot[sp] = slot + 1
			if (!callRule(childRule, childState, la)) {
				failed = true
				return false
			}
		}

		// Stack emptied: valid ONLY if `la === eofKind`!
		if (la === eofKind) return true
		failed = true
		return false
	}

	const lexRes = ir.tokens.pullLex(input, (kindId) => driveToken(kindId))
	if (!lexRes.ok || failed) return false
	return driveToken(eofKind) && sp < 0
}
