import { createHash } from "node:crypto"
import {
	bitsetHas,
	type BranchId,
	type CompiledIR,
	type Item,
	type KindId,
	type RuleId,
	type RuleStateId
} from "../compile/ir.ts"
import type {
	LarkArtifact,
	LarkDialect,
	LarkGuarantees,
	LarkOptions,
	LarkProblem,
	LarkResult,
	LarkTapeMap,
	LarkWarning
} from "../compile/types.ts"
import { assertNever, GrammarError } from "../errors.ts"
import { toJsonSchema } from "../json.ts"
import { certifyLexicalEquivalence, type LexEquivResult } from "./lex-equiv.ts"
import { LarkRegexEmitter } from "./regex-emit.ts"

export type {
	LarkArtifact,
	LarkDialect,
	LarkGuarantees,
	LarkOptions,
	LarkProblem,
	LarkResult,
	LarkTapeMap,
	LarkWarning
}

const HEADROOM_RATIO = 0.85
const AUTO_COMPACT_RATIO = 0.8
const MAX_INLINE_BRANCHES = 8
const MAX_INLINE_CALLS = 4
const MAX_EXACT_MIXED_NULLABLE = 4
const MAX_EXACT_GLUING_CLASSES = 4
const MAX_BRANCH_EXPANSIONS = 48

interface DialectBudgets {
	readonly maxBytes: number
	readonly maxDefinitions: number
	readonly maxRegexBytes: number
	readonly maxLexemeStates: number
	readonly maxTotalStates: number
}

interface EmittedRuleDef {
	readonly name: string
	readonly alternatives: readonly string[]
	readonly irRule: RuleId
	readonly localState: number
	readonly branchIds: readonly BranchId[]
}

interface EmittedTerminalDef {
	readonly name: string
	readonly rhs: string
	readonly kindId: KindId
}

interface RenderedLark {
	readonly grammar: string
	readonly tapeMap: LarkTapeMap
	readonly rulesCount: number
	readonly terminalsCount: number
	readonly maxRegexBytes: number
	readonly bytes: number
}

function budgetsFor(dialect: LarkDialect, options?: LarkOptions): DialectBudgets {
	switch (dialect) {
		case "openai-lark":
			return {
				maxBytes: options?.maxBytes ?? 20_000,
				maxDefinitions: options?.maxDefinitions ?? Number.POSITIVE_INFINITY,
				maxRegexBytes: Number.POSITIVE_INFINITY,
				maxLexemeStates: Number.POSITIVE_INFINITY,
				maxTotalStates: Number.POSITIVE_INFINITY
			}
		case "hadal":
			return {
				maxBytes: options?.maxBytes ?? 65_536,
				maxDefinitions: options?.maxDefinitions ?? 1_000,
				maxRegexBytes: 16_384,
				maxLexemeStates: 10_000,
				maxTotalStates: 120_000
			}
		case "llguidance":
		case "standard-lark":
			return {
				maxBytes: options?.maxBytes ?? Number.POSITIVE_INFINITY,
				maxDefinitions: options?.maxDefinitions ?? Number.POSITIVE_INFINITY,
				maxRegexBytes: Number.POSITIVE_INFINITY,
				maxLexemeStates: Number.POSITIVE_INFINITY,
				maxTotalStates: Number.POSITIVE_INFINITY
			}
		default:
			return assertNever(dialect)
	}
}

function childRuleStateOf(
	ir: CompiledIR,
	callerLocalState: number,
	childRule: RuleId,
	site: number
): RuleStateId {
	const childLocal = site < 0 ? 0 : (ir.transitions[site]?.[callerLocalState] ?? 0)
	return (ir.ruleStateOffset[childRule] ?? 0) + childLocal
}

function sanitizeLowerIdentifier(raw: string): string {
	let out = ""
	for (let i = 0; i < raw.length; i += 1) {
		const ch = raw.charCodeAt(i)
		if (ch >= 0x61 && ch <= 0x7a) {
			out += String.fromCharCode(ch)
		} else if (ch >= 0x41 && ch <= 0x5a) {
			out += String.fromCharCode(ch + 32)
		} else if (ch >= 0x30 && ch <= 0x39) {
			out += String.fromCharCode(ch)
		} else {
			out += "_"
		}
	}
	return out.length > 0 ? out : "rule"
}

function sanitizeUpperIdentifier(raw: string): string {
	let out = ""
	for (let i = 0; i < raw.length; i += 1) {
		const ch = raw.charCodeAt(i)
		if (ch >= 0x41 && ch <= 0x5a) {
			out += String.fromCharCode(ch)
		} else if (ch >= 0x61 && ch <= 0x7a) {
			out += String.fromCharCode(ch - 32)
		} else if (ch >= 0x30 && ch <= 0x39) {
			out += String.fromCharCode(ch)
		} else {
			out += "_"
		}
	}
	return out.length > 0 ? out : "TOK"
}

function allocUniqueName(base: string, used: Set<string>): string {
	if (!used.has(base)) {
		used.add(base)
		return base
	}
	let n = 2
	while (used.has(`${base}_${n}`)) {
		n += 1
	}
	const unique = `${base}_${n}`
	used.add(unique)
	return unique
}

/** Computes reachability from `(entryRuleId, 0)` and collects used parse token kinds. */
function collectReachable(
	ir: CompiledIR,
	entryRuleId: RuleId,
	embeddedJsonRules: ReadonlySet<RuleId>
): {
	readonly entryRsId: RuleStateId
	readonly reachableRuleStates: readonly RuleStateId[]
	readonly usedParseKinds: ReadonlySet<KindId>
	readonly refCallCounts: Int32Array
} {
	const entryRsId = ir.ruleStateOffset[entryRuleId] ?? 0
	const reachableRuleStates: RuleStateId[] = [entryRsId]
	const seen = new Uint8Array(ir.totalRuleStates)
	const refCallCounts = new Int32Array(ir.totalRuleStates)
	const usedParseKinds = new Set<KindId>()
	seen[entryRsId] = 1

	let head = 0
	while (head < reachableRuleStates.length) {
		const rsId = reachableRuleStates[head]
		head += 1
		if (rsId === undefined) continue
		const ruleId = ir.rsRule[rsId] ?? 0
		if (embeddedJsonRules.has(ruleId)) continue

		const localState = ir.rsLocalState[rsId] ?? 0
		const adm = ir.admitted[rsId] ?? []
		for (let i = 0; i < adm.length; i += 1) {
			const bid = adm[i]
			if (bid === undefined) continue
			const branch = ir.branches[bid]
			if (branch === undefined) continue
			for (let j = 0; j < branch.items.length; j += 1) {
				const item = branch.items[j]
				if (item === undefined) continue
				if (item.tag === "Tok") {
					usedParseKinds.add(item.kind)
				} else {
					const childRs = childRuleStateOf(ir, localState, item.rule, item.site)
					refCallCounts[childRs] = (refCallCounts[childRs] ?? 0) + 1
					if (childRs < seen.length && seen[childRs] === 0) {
						seen[childRs] = 1
						reachableRuleStates.push(childRs)
					}
				}
			}
		}
	}

	return { entryRsId, reachableRuleStates, usedParseKinds, refCallCounts }
}

/**
 * Identifies non-recursive, non-nullable identity pass-through hidden rule-states
 * (every admitted branch has 1 item, `Build.Single`, and no `Tok.mapFn`).
 * Inlining them as `(a | b)` or `a` preserves 100% exact `LarkTapeMap` / `evalTape` semantics
 * because they pop 1 value and push that same value unchanged.
 */
function findInlineableIdentityStates(
	ir: CompiledIR,
	reachableRuleStates: readonly RuleStateId[],
	embeddedJsonRules: ReadonlySet<RuleId>,
	refCallCounts: Int32Array
): Set<RuleStateId> {
	const candidates = new Set<RuleStateId>()

	for (let i = 0; i < reachableRuleStates.length; i += 1) {
		const rsId = reachableRuleStates[i]
		if (rsId === undefined) continue
		const ruleId = ir.rsRule[rsId] ?? 0
		const rule = ir.rules[ruleId]
		if (rule === undefined || rule.isUser || embeddedJsonRules.has(ruleId)) continue
		if (ir.nullable[rsId] === 1) continue

		const adm = ir.admitted[rsId] ?? []
		if (adm.length === 0 || adm.length > MAX_INLINE_BRANCHES) continue
		if (adm.length > 1 && (refCallCounts[rsId] ?? 0) > MAX_INLINE_CALLS) continue

		let ok = true
		for (let bIdx = 0; bIdx < adm.length; bIdx += 1) {
			const bid = adm[bIdx]
			const branch = bid !== undefined ? ir.branches[bid] : undefined
			if (branch === undefined || branch.items.length !== 1 || branch.build.tag !== "Single") {
				ok = false
				break
			}
			const sole = branch.items[0]
			if (sole === undefined) {
				ok = false
				break
			}
			if (sole.tag === "Tok" && sole.mapFn !== null) {
				ok = false
				break
			}
		}
		if (ok) candidates.add(rsId)
	}

	// Remove any candidate that participates in a cycle within `candidates` (safety guard).
	const confirmed = new Set<RuleStateId>()
	const visiting = new Set<RuleStateId>()
	const cyclic = new Set<RuleStateId>()

	const checkAcyclic = (rsId: RuleStateId): boolean => {
		if (!candidates.has(rsId)) return true
		if (confirmed.has(rsId)) return true
		if (cyclic.has(rsId) || visiting.has(rsId)) {
			cyclic.add(rsId)
			return false
		}
		visiting.add(rsId)
		const localState = ir.rsLocalState[rsId] ?? 0
		const adm = ir.admitted[rsId] ?? []
		for (let i = 0; i < adm.length; i += 1) {
			const bid = adm[i]
			const branch = bid !== undefined ? ir.branches[bid] : undefined
			const sole = branch?.items[0]
			if (sole !== undefined && sole.tag === "Ref") {
				const childRs = childRuleStateOf(ir, localState, sole.rule, sole.site)
				if (candidates.has(childRs) && !checkAcyclic(childRs)) {
					visiting.delete(rsId)
					cyclic.add(rsId)
					return false
				}
			}
		}
		visiting.delete(rsId)
		confirmed.add(rsId)
		return true
	}

	for (const rsId of candidates) {
		checkAcyclic(rsId)
	}

	return confirmed
}

/** Computes which reachable rule-states can derive at least one non-empty string. */
function computeHasNonEmpty(
	ir: CompiledIR,
	reachableRuleStates: readonly RuleStateId[],
	embeddedJsonRules: ReadonlySet<RuleId>
): Uint8Array {
	const hasNonEmpty = new Uint8Array(ir.totalRuleStates)
	for (let i = 0; i < reachableRuleStates.length; i += 1) {
		const rsId = reachableRuleStates[i]
		if (rsId === undefined) continue
		const ruleId = ir.rsRule[rsId] ?? 0
		if (embeddedJsonRules.has(ruleId)) {
			hasNonEmpty[rsId] = 1
		}
	}

	let changed = true
	while (changed) {
		changed = false
		for (let i = 0; i < reachableRuleStates.length; i += 1) {
			const rsId = reachableRuleStates[i]
			if (rsId === undefined || hasNonEmpty[rsId] === 1) continue
			const localState = ir.rsLocalState[rsId] ?? 0
			const adm = ir.admitted[rsId] ?? []
			for (let bIdx = 0; bIdx < adm.length; bIdx += 1) {
				const bid = adm[bIdx]
				const branch = bid !== undefined ? ir.branches[bid] : undefined
				if (branch === undefined) continue
				for (let j = 0; j < branch.items.length; j += 1) {
					const item = branch.items[j]
					if (item === undefined) continue
					if (item.tag === "Tok") {
						hasNonEmpty[rsId] = 1
						changed = true
						break
					}
					const childRs = childRuleStateOf(ir, localState, item.rule, item.site)
					if (hasNonEmpty[childRs] === 1) {
						hasNonEmpty[rsId] = 1
						changed = true
						break
					}
				}
				if (hasNonEmpty[rsId] === 1) break
			}
		}
	}

	return hasNonEmpty
}

function pairGlues(
	ir: CompiledIR,
	gluingMatrix: Uint8Array,
	leftItem: BoundarySym,
	rightItem: BoundarySym
): boolean {
	const numKinds = ir.numKinds
	const words = ir.fast.bitsetWords
	if (leftItem.kind === "Tok") {
		if (rightItem.kind === "Tok") {
			return gluingMatrix[leftItem.kindId * numKinds + rightItem.kindId] === 1
		}
		const rowOff = leftItem.kindId * numKinds
		const rOff = rightItem.rsId * words
		for (let k = 0; k < numKinds; k += 1) {
			if (bitsetHas(ir.fast.firstRule, rOff, k) && gluingMatrix[rowOff + k] === 1) {
				return true
			}
		}
		return false
	}
	if (rightItem.kind === "Tok") {
		const lOff = leftItem.rsId * words
		for (let k = 0; k < numKinds; k += 1) {
			if (
				bitsetHas(ir.fast.lastRule, lOff, k) &&
				gluingMatrix[k * numKinds + rightItem.kindId] === 1
			) {
				return true
			}
		}
		return false
	}
	const lOff = leftItem.rsId * words
	const rOff = rightItem.rsId * words
	for (let lk = 0; lk < numKinds; lk += 1) {
		if (!bitsetHas(ir.fast.lastRule, lOff, lk)) continue
		const rowOff = lk * numKinds
		for (let rk = 0; rk < numKinds; rk += 1) {
			if (bitsetHas(ir.fast.firstRule, rOff, rk) && gluingMatrix[rowOff + rk] === 1) {
				return true
			}
		}
	}
	return false
}

type BoundarySym =
	| { readonly kind: "Tok"; readonly kindId: KindId }
	| { readonly kind: "Rs"; readonly rsId: RuleStateId }

interface GluingClassTable {
	readonly numLeftClasses: number
	readonly numRightClasses: number
	readonly leftClassOf: Int32Array
	readonly rightClassOf: Int32Array
	readonly classPairGlues: Uint8Array
	/** Per rule-state bitmask of derivable `(firstRightClass, lastLeftClass)` pairs (bit `f * (numLeftClasses + 1) + l`). */
	readonly pairMask: Uint32Array
}

function buildGluingClassTable(
	ir: CompiledIR,
	reachableRuleStates: readonly RuleStateId[],
	embeddedJsonRules: ReadonlySet<RuleId>,
	gluingMatrix: Uint8Array
): GluingClassTable | null {
	const numKinds = ir.numKinds
	const leftClassOf = new Int32Array(numKinds)
	const leftRowToClass = new Map<string, number>()
	let numLeftClasses = 0

	for (let a = 0; a < numKinds; a += 1) {
		const rowOff = a * numKinds
		let hasOne = false
		let sig = ""
		for (let b = 0; b < numKinds; b += 1) {
			if (gluingMatrix[rowOff + b] === 1) {
				hasOne = true
				sig += `${b},`
			}
		}
		if (!hasOne) {
			leftClassOf[a] = 0
			continue
		}
		let cls = leftRowToClass.get(sig)
		if (cls === undefined) {
			numLeftClasses += 1
			if (numLeftClasses > MAX_EXACT_GLUING_CLASSES) return null
			cls = numLeftClasses
			leftRowToClass.set(sig, cls)
		}
		leftClassOf[a] = cls
	}

	const rightClassOf = new Int32Array(numKinds)
	const rightColToClass = new Map<string, number>()
	let numRightClasses = 0

	for (let b = 0; b < numKinds; b += 1) {
		let hasOne = false
		let sig = ""
		for (let a = 0; a < numKinds; a += 1) {
			if (gluingMatrix[a * numKinds + b] === 1) {
				hasOne = true
				sig += `${a},`
			}
		}
		if (!hasOne) {
			rightClassOf[b] = 0
			continue
		}
		let cls = rightColToClass.get(sig)
		if (cls === undefined) {
			numRightClasses += 1
			if (numRightClasses > MAX_EXACT_GLUING_CLASSES) return null
			cls = numRightClasses
			rightColToClass.set(sig, cls)
		}
		rightClassOf[b] = cls
	}

	if (numLeftClasses === 0 || numRightClasses === 0) return null

	const lStride = numLeftClasses + 1
	const rStride = numRightClasses + 1
	const classPairGlues = new Uint8Array(lStride * rStride)
	for (let a = 0; a < numKinds; a += 1) {
		const cL = leftClassOf[a] ?? 0
		if (cL === 0) continue
		const rowOff = a * numKinds
		for (let b = 0; b < numKinds; b += 1) {
			if (gluingMatrix[rowOff + b] === 1) {
				const cR = rightClassOf[b] ?? 0
				classPairGlues[cL * rStride + cR] = 1
			}
		}
	}

	// Exact bottom-up fixpoint for derivable `(firstRightClass, lastLeftClass)` pairs per rule-state.
	// Since lStride <= 5 and rStride <= 5, lStride * rStride <= 25 fits in one unsigned 32-bit word!
	const pairMask = new Uint32Array(ir.totalRuleStates)
	for (let i = 0; i < reachableRuleStates.length; i += 1) {
		const rsId = reachableRuleStates[i]
		if (rsId === undefined) continue
		const ruleId = ir.rsRule[rsId] ?? 0
		if (embeddedJsonRules.has(ruleId)) {
			// Embedded JSON rules start/end with JSON delimiters/literals (non-gluing class 0).
			pairMask[rsId] = 1
		}
	}

	let changed = true
	while (changed) {
		changed = false
		for (let i = 0; i < reachableRuleStates.length; i += 1) {
			const rsId = reachableRuleStates[i]
			if (rsId === undefined) continue
			const ruleId = ir.rsRule[rsId] ?? 0
			if (embeddedJsonRules.has(ruleId)) continue
			const localState = ir.rsLocalState[rsId] ?? 0
			const adm = ir.admitted[rsId] ?? []
			let curMask = pairMask[rsId] ?? 0

			for (let bIdx = 0; bIdx < adm.length; bIdx += 1) {
				const bid = adm[bIdx]
				const branch = bid !== undefined ? ir.branches[bid] : undefined
				if (branch === undefined) continue

				let prefixEmpty = true
				let prefixNe = 0

				for (let j = 0; j < branch.items.length; j += 1) {
					const item = branch.items[j]
					if (item === undefined) continue
					let itEmpty = false
					let itNe = 0
					if (item.tag === "Tok") {
						const f = rightClassOf[item.kind] ?? 0
						const l = leftClassOf[item.kind] ?? 0
						itNe = (1 << (f * lStride + l)) >>> 0
					} else {
						const childRs = childRuleStateOf(ir, localState, item.rule, item.site)
						itEmpty = ir.nullable[childRs] === 1
						itNe = pairMask[childRs] ?? 0
					}

					let nextNe = 0
					if (itEmpty) nextNe = (nextNe | prefixNe) >>> 0
					if (prefixEmpty) nextNe = (nextNe | itNe) >>> 0
					if (prefixNe !== 0 && itNe !== 0) {
						// Extract present first-classes from prefixNe and present last-classes from itNe.
						let fBits = 0
						let lBits = 0
						for (let f = 0; f < rStride; f += 1) {
							for (let l = 0; l < lStride; l += 1) {
								if ((prefixNe & (1 << (f * lStride + l))) !== 0) {
									fBits |= 1 << f
									break
								}
							}
						}
						for (let l = 0; l < lStride; l += 1) {
							for (let f = 0; f < rStride; f += 1) {
								if ((itNe & (1 << (f * lStride + l))) !== 0) {
									lBits |= 1 << l
									break
								}
							}
						}
						for (let f = 0; f < rStride; f += 1) {
							if ((fBits & (1 << f)) === 0) continue
							for (let l = 0; l < lStride; l += 1) {
								if ((lBits & (1 << l)) !== 0) {
									nextNe = (nextNe | (1 << (f * lStride + l))) >>> 0
								}
							}
						}
					}
					prefixEmpty = prefixEmpty && itEmpty
					prefixNe = nextNe
				}

				const updated = (curMask | prefixNe) >>> 0
				if (updated !== curMask) {
					curMask = updated
					changed = true
				}
			}

			pairMask[rsId] = curMask
		}
	}

	return {
		numLeftClasses,
		numRightClasses,
		leftClassOf,
		rightClassOf,
		classPairGlues,
		pairMask
	}
}

function specKeyStr(rsId: RuleStateId, f: number, l: number): string {
	return `${rsId}:${f}:${l}`
}

function emitWsReqRule(
	lexEquiv: LexEquivResult<string>,
	declToTermName: ReadonlyMap<number, string>
): string {
	const nameOf = (d: number): string => declToTermName.get(d) ?? "T_WS"
	const groupOf = (decls: readonly number[]): string => {
		const names = decls.map(nameOf)
		return names.length === 1 ? (names[0] ?? "T_WS") : `(${names.join(" | ")})`
	}
	const uSet = new Set(lexEquiv.universalSepDecls)
	if (lexEquiv.allSkipDecls.length === lexEquiv.universalSepDecls.length) {
		return `${groupOf(lexEquiv.universalSepDecls)}+`
	}
	const lOnly = lexEquiv.leftSafeSkipDecls.filter((d) => !uSet.has(d))
	const rOnly = lexEquiv.rightSafeSkipDecls.filter((d) => !uSet.has(d))
	const uAtom = groupOf(lexEquiv.universalSepDecls)

	if (
		lOnly.length > 0 &&
		rOnly.length === 0 &&
		uSet.size + lOnly.length === lexEquiv.allSkipDecls.length
	) {
		// Unambiguous: optional non-right-safe left-safe skips (e.g. LaTeX `\,`) may precede `U`,
		// ending with universal separator `U` so right-side gluing (e.g. `\quad` + `x`) is impossible.
		const lAtom = groupOf(lOnly)
		return `(${uAtom}? ${lAtom}+)* ${uAtom}`
	}
	if (
		rOnly.length > 0 &&
		lOnly.length === 0 &&
		uSet.size + rOnly.length === lexEquiv.allSkipDecls.length
	) {
		const rAtom = groupOf(rOnly)
		return `${uAtom} (${rAtom}+ ${uAtom}?)*`
	}
	const leftAll = groupOf(lexEquiv.leftSafeSkipDecls)
	const rightAll = groupOf(lexEquiv.rightSafeSkipDecls)
	const anyAll = groupOf(lexEquiv.allSkipDecls)
	return `(${leftAll} ${anyAll}* ${rightAll} | ${uAtom})`
}

function joinParts(parts: readonly string[]): string {
	let out = ""
	for (let i = 0; i < parts.length; i += 1) {
		const p = parts[i]
		if (p === undefined || p.length === 0) continue
		out = out.length === 0 ? p : `${out} ${p}`
	}
	return out
}

function buildTapeMap(
	emittedRules: readonly EmittedRuleDef[],
	emittedTerminals: readonly EmittedTerminalDef[]
): LarkTapeMap {
	const terminalToKind = new Int32Array(emittedTerminals.length)
	for (let i = 0; i < emittedTerminals.length; i += 1) {
		terminalToKind[i] = emittedTerminals[i]?.kindId ?? -1
	}

	const ruleCount = emittedRules.length
	const ruleBranchOffset = new Int32Array(ruleCount)
	const ruleBranchCount = new Int32Array(ruleCount)
	const ruleToIrRule = new Int32Array(ruleCount)
	const ruleToLocalState = new Int32Array(ruleCount)

	let totalBranches = 0
	for (let i = 0; i < ruleCount; i += 1) {
		const r = emittedRules[i]
		if (r === undefined) continue
		ruleBranchOffset[i] = totalBranches
		ruleBranchCount[i] = r.branchIds.length
		ruleToIrRule[i] = r.irRule
		ruleToLocalState[i] = r.localState
		totalBranches += r.branchIds.length
	}

	const branchMap = new Int32Array(totalBranches)
	let cursor = 0
	for (let i = 0; i < ruleCount; i += 1) {
		const r = emittedRules[i]
		if (r === undefined) continue
		for (let j = 0; j < r.branchIds.length; j += 1) {
			branchMap[cursor] = r.branchIds[j] ?? -1
			cursor += 1
		}
	}

	return {
		terminalToKind,
		ruleBranchOffset,
		ruleBranchCount,
		branchMap,
		ruleToIrRule,
		ruleToLocalState
	}
}

function renderGrammarPass<K extends string>(
	ir: CompiledIR,
	entryRsId: RuleStateId,
	reachableRuleStates: readonly RuleStateId[],
	embeddedJsonRules: ReadonlySet<RuleId>,
	inlineableIdentity: ReadonlySet<RuleStateId>,
	hasNonEmpty: Uint8Array,
	lexEquiv: LexEquivResult<K>,
	compactRules: boolean,
	compactTerminals: boolean
): RenderedLark {
	const explicitSepMode = !lexEquiv.useIgnoreDirective && lexEquiv.universalSepDecls.length > 0
	const usedRuleNames = new Set<string>(["start"])
	const usedTermNames = new Set<string>()

	// 1. Assign terminal names for every emitted token in ascending declIndex order.
	const declToTermName = new Map<number, string>()
	for (let i = 0; i < lexEquiv.emittedDeclIndices.length; i += 1) {
		const declIdx = lexEquiv.emittedDeclIndices[i]
		if (declIdx === undefined) continue
		const meta = ir.tokens.allTokens[declIdx]
		if (meta === undefined) continue
		const base = compactTerminals ? `T${i}` : `T_${sanitizeUpperIdentifier(meta.name)}`
		declToTermName.set(declIdx, allocUniqueName(base, usedTermNames))
	}

	const kindToTermName = (kindId: KindId): string => {
		const meta = ir.tokens.parseTokens[kindId]
		if (meta === undefined) return "T_UNKNOWN"
		return declToTermName.get(meta.declIndex) ?? "T_UNKNOWN"
	}

	// 2. Assign rule names for every non-inlined reachable rule-state (splitting mixed nullable states in explicitSepMode).
	const wsOptName = explicitSepMode
		? allocUniqueName(compactRules ? "w0" : "ws_opt", usedRuleNames)
		: ""
	const wsReqName = explicitSepMode
		? allocUniqueName(compactRules ? "w1" : "ws_req", usedRuleNames)
		: ""

	const rsNameSingle = new Map<RuleStateId, string>()
	const rsNameNE = new Map<RuleStateId, string>()
	const rsNameEps = new Map<RuleStateId, string>()
	let compactRuleCounter = 0

	const nextCompactRuleName = (): string => {
		let name = `r${compactRuleCounter}`
		compactRuleCounter += 1
		while (usedRuleNames.has(name)) {
			name = `r${compactRuleCounter}`
			compactRuleCounter += 1
		}
		usedRuleNames.add(name)
		return name
	}

	const isMixedSplit = (rsId: RuleStateId): boolean =>
		explicitSepMode && ir.nullable[rsId] === 1 && hasNonEmpty[rsId] === 1

	for (let i = 0; i < reachableRuleStates.length; i += 1) {
		const rsId = reachableRuleStates[i]
		if (rsId === undefined) continue
		if (inlineableIdentity.has(rsId)) continue
		const ruleId = ir.rsRule[rsId] ?? 0
		const localState = ir.rsLocalState[rsId] ?? 0
		const rule = ir.rules[ruleId]
		const readableBase =
			rule !== undefined
				? `r_${sanitizeLowerIdentifier(rule.name)}${localState > 0 ? `__s${localState}` : ""}`
				: `r_${rsId}`

		if (isMixedSplit(rsId)) {
			rsNameNE.set(
				rsId,
				compactRules ? nextCompactRuleName() : allocUniqueName(`${readableBase}__ne`, usedRuleNames)
			)
			rsNameEps.set(
				rsId,
				compactRules
					? nextCompactRuleName()
					: allocUniqueName(`${readableBase}__eps`, usedRuleNames)
			)
		} else {
			rsNameSingle.set(
				rsId,
				compactRules ? nextCompactRuleName() : allocUniqueName(readableBase, usedRuleNames)
			)
		}
	}

	// Helper to render a non-nullable / identity-inlined reference or token atom.
	const renderAtom = (rsId: RuleStateId): string => {
		if (inlineableIdentity.has(rsId)) {
			const localState = ir.rsLocalState[rsId] ?? 0
			const adm = ir.admitted[rsId] ?? []
			const alts: string[] = []
			for (let i = 0; i < adm.length; i += 1) {
				const bid = adm[i]
				const sole = bid !== undefined ? ir.branches[bid]?.items[0] : undefined
				if (sole === undefined) continue
				if (sole.tag === "Tok") {
					alts.push(kindToTermName(sole.kind))
				} else {
					alts.push(renderAtom(childRuleStateOf(ir, localState, sole.rule, sole.site)))
				}
			}
			if (alts.length === 1 && alts[0] !== undefined) return alts[0]
			return `(${alts.join(" | ")})`
		}
		return rsNameSingle.get(rsId) ?? rsNameNE.get(rsId) ?? rsNameEps.get(rsId) ?? "r_unknown"
	}

	const renderItemSimple = (item: Item, callerLocalState: number): string => {
		if (item.tag === "Tok") {
			return kindToTermName(item.kind)
		}
		const childRs = childRuleStateOf(ir, callerLocalState, item.rule, item.site)
		return renderAtom(childRs)
	}

	const separatorBetween = (left: BoundarySym, right: BoundarySym): string =>
		pairGlues(ir, lexEquiv.gluingMatrix, left, right) ? wsReqName : wsOptName

	const boundarySymOf = (item: Item, callerLocalState: number): BoundarySym => {
		if (item.tag === "Tok") {
			return { kind: "Tok", kindId: item.kind }
		}
		return { kind: "Rs", rsId: childRuleStateOf(ir, callerLocalState, item.rule, item.site) }
	}

	/** Emits a branch sequence with exact unambiguous `ws_opt` / `ws_req` placement. */
	const renderGluingSeqExact = (
		items: readonly Item[],
		callerLocalState: number,
		idx: number,
		prev: BoundarySym | null,
		hasConsumedNE: boolean,
		mustBeNE: boolean
	): string | null => {
		if (idx === items.length) {
			if (mustBeNE && !hasConsumedNE) return null
			return ""
		}
		const item = items[idx]
		if (item === undefined) return mustBeNE && !hasConsumedNE ? null : ""

		if (item.tag === "Tok") {
			const curSym: BoundarySym = { kind: "Tok", kindId: item.kind }
			const rest = renderGluingSeqExact(items, callerLocalState, idx + 1, curSym, true, mustBeNE)
			if (rest === null) return null
			const sep = prev !== null ? separatorBetween(prev, curSym) : ""
			return joinParts([sep, kindToTermName(item.kind), rest])
		}

		const childRs = childRuleStateOf(ir, callerLocalState, item.rule, item.site)
		const childNull = ir.nullable[childRs] === 1
		const childHasNE = hasNonEmpty[childRs] === 1
		const curSym: BoundarySym = { kind: "Rs", rsId: childRs }

		if (!childNull) {
			const rest = renderGluingSeqExact(items, callerLocalState, idx + 1, curSym, true, mustBeNE)
			if (rest === null) return null
			const sep = prev !== null ? separatorBetween(prev, curSym) : ""
			return joinParts([sep, renderAtom(childRs), rest])
		}

		const placeEmptyBeforeRest = (epsRule: string, restStr: string): string => {
			if (prev !== null) {
				if (restStr.startsWith(`${wsOptName} `)) {
					return joinParts([wsOptName, epsRule, restStr.slice(wsOptName.length + 1)])
				}
				if (restStr.startsWith(`${wsReqName} `)) {
					return joinParts([wsReqName, epsRule, restStr.slice(wsReqName.length + 1)])
				}
			}
			return joinParts([epsRule, restStr])
		}

		if (!childHasNE) {
			// Exclusively empty child rule: consumes no tokens, does not change `prev`.
			const rest = renderGluingSeqExact(
				items,
				callerLocalState,
				idx + 1,
				prev,
				hasConsumedNE,
				mustBeNE
			)
			if (rest === null) return null
			const epsName = rsNameSingle.get(childRs) ?? rsNameEps.get(childRs) ?? "r_eps"
			return placeEmptyBeforeRest(epsName, rest)
		}

		// Mixed nullable + non-empty child rule: split cleanly into non-empty vs empty path.
		const restNE = renderGluingSeqExact(items, callerLocalState, idx + 1, curSym, true, mustBeNE)
		const sepNE = prev !== null ? separatorBetween(prev, curSym) : ""
		const neSym = rsNameNE.get(childRs) ?? "r_ne"
		const nePath = restNE !== null ? joinParts([sepNE, neSym, restNE]) : null

		const restEps = renderGluingSeqExact(
			items,
			callerLocalState,
			idx + 1,
			prev,
			hasConsumedNE,
			mustBeNE
		)
		const epsSym = rsNameEps.get(childRs) ?? "r_eps"
		const epsPath = restEps !== null ? placeEmptyBeforeRest(epsSym, restEps) : null

		if (nePath !== null && epsPath !== null) {
			return `(${nePath} | ${epsPath})`
		}
		return nePath ?? epsPath
	}

	/** Fallback for branches with > MAX_EXACT_MIXED_NULLABLE mixed-nullable items: linear size, conservative `ws_req`. */
	const renderGluingSeqConservative = (
		items: readonly Item[],
		callerLocalState: number
	): string => {
		const parts: string[] = []
		for (let i = 0; i < items.length; i += 1) {
			const item = items[i]
			if (item === undefined) continue
			if (i > 0) {
				// Check if ANY item at <= i - 1 (with nullable tail to i - 1) glues with ANY item >= i (with nullable prefix from i).
				let needsReq = false
				for (let l = i - 1; l >= 0 && !needsReq; l -= 1) {
					const lItem = items[l]
					if (lItem === undefined) break
					const lSym = boundarySymOf(lItem, callerLocalState)
					for (let r = i; r < items.length; r += 1) {
						const rItem = items[r]
						if (rItem === undefined) break
						const rSym = boundarySymOf(rItem, callerLocalState)
						if (pairGlues(ir, lexEquiv.gluingMatrix, lSym, rSym)) {
							needsReq = true
							break
						}
						if (rItem.tag === "Tok") break
						const rRs = childRuleStateOf(ir, callerLocalState, rItem.rule, rItem.site)
						if (ir.nullable[rRs] === 0) break
					}
					if (lItem.tag === "Tok") break
					const lRs = childRuleStateOf(ir, callerLocalState, lItem.rule, lItem.site)
					if (ir.nullable[lRs] === 0) break
				}
				parts.push(needsReq ? wsReqName : wsOptName)
			}
			if (item.tag === "Tok") {
				parts.push(kindToTermName(item.kind))
			} else {
				const childRs = childRuleStateOf(ir, callerLocalState, item.rule, item.site)
				if (isMixedSplit(childRs)) {
					const neSym = rsNameNE.get(childRs) ?? "r_ne"
					const epsSym = rsNameEps.get(childRs) ?? "r_eps"
					parts.push(`(${neSym} | ${epsSym})`)
				} else {
					parts.push(renderAtom(childRs))
				}
			}
		}
		return joinParts(parts)
	}

	const renderGluingBranch = (
		items: readonly Item[],
		callerLocalState: number,
		mustBeNE: boolean
	): string | null => {
		let mixedCount = 0
		for (let i = 0; i < items.length; i += 1) {
			const item = items[i]
			if (item !== undefined && item.tag === "Ref") {
				const childRs = childRuleStateOf(ir, callerLocalState, item.rule, item.site)
				if (ir.nullable[childRs] === 1 && hasNonEmpty[childRs] === 1) {
					mixedCount += 1
				}
			}
		}
		if (mixedCount <= MAX_EXACT_MIXED_NULLABLE) {
			return renderGluingSeqExact(items, callerLocalState, 0, null, false, mustBeNE)
		}
		return renderGluingSeqConservative(items, callerLocalState)
	}

	const exactGlue = explicitSepMode
		? buildGluingClassTable(ir, reachableRuleStates, embeddedJsonRules, lexEquiv.gluingMatrix)
		: null

	if (exactGlue !== null) {
		const lStride = exactGlue.numLeftClasses + 1
		const rStride = exactGlue.numRightClasses + 1

		const maskOfRs = (rsId: RuleStateId): number => exactGlue.pairMask[rsId] ?? 0

		const isProductiveSpec = (rsId: RuleStateId, f: number, l: number): boolean => {
			const m = maskOfRs(rsId)
			if (m === 0) return false
			if (f === -1 && l === -1) return true
			if (f !== -1 && l !== -1) return (m & (1 << (f * lStride + l))) !== 0
			if (f !== -1) {
				for (let li = 0; li < lStride; li += 1) {
					if ((m & (1 << (f * lStride + li))) !== 0) return true
				}
				return false
			}
			for (let fi = 0; fi < rStride; fi += 1) {
				if ((m & (1 << (fi * lStride + l))) !== 0) return true
			}
			return false
		}

		const canonicalizeSpec = (
			rsId: RuleStateId,
			fIn: number,
			lIn: number
		): readonly [number, number] => {
			let f = fIn
			let l = lIn
			const m = maskOfRs(rsId)
			for (let pass = 0; pass < 2; pass += 1) {
				if (f !== -1) {
					let onlyF = true
					for (let fi = 0; fi < rStride && onlyF; fi += 1) {
						if (fi === f) continue
						if (l !== -1) {
							if ((m & (1 << (fi * lStride + l))) !== 0) onlyF = false
						} else {
							for (let li = 0; li < lStride; li += 1) {
								if ((m & (1 << (fi * lStride + li))) !== 0) {
									onlyF = false
									break
								}
							}
						}
					}
					if (onlyF) f = -1
				}
				if (l !== -1) {
					let onlyL = true
					for (let li = 0; li < lStride && onlyL; li += 1) {
						if (li === l) continue
						if (f !== -1) {
							if ((m & (1 << (f * lStride + li))) !== 0) onlyL = false
						} else {
							for (let fi = 0; fi < rStride; fi += 1) {
								if ((m & (1 << (fi * lStride + li))) !== 0) {
									onlyL = false
									break
								}
							}
						}
					}
					if (onlyL) l = -1
				}
			}
			return [f, l]
		}

		const availableLastClasses = (
			item: Item,
			callerLocalState: number,
			f: number
		): readonly number[] => {
			if (item.tag === "Tok") {
				const rc = exactGlue.rightClassOf[item.kind] ?? 0
				if (f !== -1 && rc !== f) return []
				return [exactGlue.leftClassOf[item.kind] ?? 0]
			}
			const childRs = childRuleStateOf(ir, callerLocalState, item.rule, item.site)
			const m = maskOfRs(childRs)
			const out: number[] = []
			for (let li = 0; li < lStride; li += 1) {
				if (f !== -1) {
					if ((m & (1 << (f * lStride + li))) !== 0) out.push(li)
				} else {
					for (let fi = 0; fi < rStride; fi += 1) {
						if ((m & (1 << (fi * lStride + li))) !== 0) {
							out.push(li)
							break
						}
					}
				}
			}
			return out
		}

		const availableFirstClasses = (
			item: Item,
			callerLocalState: number,
			l: number
		): readonly number[] => {
			if (item.tag === "Tok") {
				const lc = exactGlue.leftClassOf[item.kind] ?? 0
				if (l !== -1 && lc !== l) return []
				return [exactGlue.rightClassOf[item.kind] ?? 0]
			}
			const childRs = childRuleStateOf(ir, callerLocalState, item.rule, item.site)
			const m = maskOfRs(childRs)
			const out: number[] = []
			for (let fi = 0; fi < rStride; fi += 1) {
				if (l !== -1) {
					if ((m & (1 << (fi * lStride + l))) !== 0) out.push(fi)
				} else {
					for (let li = 0; li < lStride; li += 1) {
						if ((m & (1 << (fi * lStride + li))) !== 0) {
							out.push(fi)
							break
						}
					}
				}
			}
			return out
		}

		interface SpecEntry {
			readonly rsId: RuleStateId
			readonly f: number
			readonly l: number
			readonly name: string
		}

		const specNameByKey = new Map<string, string>()
		const specQueue: SpecEntry[] = []
		const neededEpsSet = new Set<RuleStateId>()
		const epsQueue: RuleStateId[] = []

		const requestEps = (rsId: RuleStateId): string => {
			const name = rsNameEps.get(rsId) ?? rsNameSingle.get(rsId) ?? "r_eps"
			if (!neededEpsSet.has(rsId)) {
				neededEpsSet.add(rsId)
				epsQueue.push(rsId)
			}
			return name
		}

		const requestSpec = (rsId: RuleStateId, fIn: number, lIn: number): string => {
			const [f, l] = canonicalizeSpec(rsId, fIn, lIn)
			if (inlineableIdentity.has(rsId)) {
				const localState = ir.rsLocalState[rsId] ?? 0
				const adm = ir.admitted[rsId] ?? []
				const alts: string[] = []
				for (let i = 0; i < adm.length; i += 1) {
					const bid = adm[i]
					const sole = bid !== undefined ? ir.branches[bid]?.items[0] : undefined
					if (sole === undefined) continue
					if (sole.tag === "Tok") {
						const rc = exactGlue.rightClassOf[sole.kind] ?? 0
						const lc = exactGlue.leftClassOf[sole.kind] ?? 0
						if ((f === -1 || rc === f) && (l === -1 || lc === l)) {
							alts.push(kindToTermName(sole.kind))
						}
					} else {
						const childRs = childRuleStateOf(ir, localState, sole.rule, sole.site)
						if (isProductiveSpec(childRs, f, l)) {
							alts.push(requestSpec(childRs, f, l))
						}
					}
				}
				if (alts.length === 1 && alts[0] !== undefined) return alts[0]
				return `(${alts.join(" | ")})`
			}

			const key = specKeyStr(rsId, f, l)
			const existing = specNameByKey.get(key)
			if (existing !== undefined) return existing

			let name: string
			if (f === -1 && l === -1) {
				name = rsNameNE.get(rsId) ?? rsNameSingle.get(rsId) ?? "r_rule"
			} else if (compactRules) {
				name = nextCompactRuleName()
			} else {
				const base = rsNameNE.get(rsId) ?? rsNameSingle.get(rsId) ?? `r_${rsId}`
				const suffix = `${f !== -1 ? `__f${f}` : ""}${l !== -1 ? `__l${l}` : ""}`
				name = allocUniqueName(`${base}${suffix}`, usedRuleNames)
			}
			specNameByKey.set(key, name)
			specQueue.push({ rsId, f, l, name })
			return name
		}

		interface NonEmptySlot {
			readonly item: Item
			readonly leadingEps: readonly string[]
		}

		const renderItemSpec = (
			item: Item,
			callerLocalState: number,
			f: number,
			l: number
		): string | null => {
			if (item.tag === "Tok") {
				const rc = exactGlue.rightClassOf[item.kind] ?? 0
				const lc = exactGlue.leftClassOf[item.kind] ?? 0
				if ((f !== -1 && rc !== f) || (l !== -1 && lc !== l)) return null
				return kindToTermName(item.kind)
			}
			const childRs = childRuleStateOf(ir, callerLocalState, item.rule, item.site)
			if (!isProductiveSpec(childRs, f, l)) return null
			return requestSpec(childRs, f, l)
		}

		const expandSlotsExact = (
			slots: readonly NonEmptySlot[],
			trailingEps: readonly string[],
			callerLocalState: number,
			targetF: number,
			targetL: number
		): readonly string[] | null => {
			if (slots.length === 0) return []
			if (slots.length === 1) {
				const s0 = slots[0]
				if (s0 === undefined) return []
				const rendered = renderItemSpec(s0.item, callerLocalState, targetF, targetL)
				if (rendered === null) return []
				return [joinParts([...s0.leadingEps, rendered, ...trailingEps])]
			}

			const out: string[] = []
			let overflow = false

			const dfs = (slotIdx: number, fixedF: number, accParts: readonly string[]): void => {
				if (overflow) return
				const cur = slots[slotIdx]
				if (cur === undefined) return

				if (slotIdx === slots.length - 1) {
					const rendered = renderItemSpec(cur.item, callerLocalState, fixedF, targetL)
					if (rendered === null) return
					out.push(joinParts([...accParts, rendered, ...trailingEps]))
					if (out.length > MAX_BRANCH_EXPANSIONS) overflow = true
					return
				}

				const next = slots[slotIdx + 1]
				if (next === undefined) return
				const nextFixedL = slotIdx + 1 === slots.length - 1 ? targetL : -1

				const availL = availableLastClasses(cur.item, callerLocalState, fixedF)
				const availR = availableFirstClasses(next.item, callerLocalState, nextFixedL)
				if (availL.length === 0 || availR.length === 0) return

				let anyGlues = false
				let anyNonGlues = false
				for (let li = 0; li < availL.length; li += 1) {
					const cL = availL[li] ?? 0
					for (let ri = 0; ri < availR.length; ri += 1) {
						const cR = availR[ri] ?? 0
						if (exactGlue.classPairGlues[cL * rStride + cR] === 1) {
							anyGlues = true
						} else {
							anyNonGlues = true
						}
					}
				}

				if (!anyGlues || !anyNonGlues) {
					const rendered = renderItemSpec(cur.item, callerLocalState, fixedF, -1)
					if (rendered === null) return
					const sep = anyGlues ? wsReqName : wsOptName
					dfs(slotIdx + 1, -1, [...accParts, rendered, sep, ...next.leadingEps])
					return
				}

				// Mixed gluing boundary: partition cur by exact lastClass `cL` (strictly disjoint).
				for (let li = 0; li < availL.length; li += 1) {
					const cL = availL[li] ?? 0
					let cGlues = false
					let cNonGlues = false
					for (let ri = 0; ri < availR.length; ri += 1) {
						const cR = availR[ri] ?? 0
						if (exactGlue.classPairGlues[cL * rStride + cR] === 1) {
							cGlues = true
						} else {
							cNonGlues = true
						}
					}

					const rendered = renderItemSpec(cur.item, callerLocalState, fixedF, cL)
					if (rendered === null) continue

					if (!cGlues || !cNonGlues) {
						const sep = cGlues ? wsReqName : wsOptName
						dfs(slotIdx + 1, -1, [...accParts, rendered, sep, ...next.leadingEps])
					} else {
						// Partition next by exact firstClass `cR` (strictly disjoint).
						for (let ri = 0; ri < availR.length; ri += 1) {
							const cR = availR[ri] ?? 0
							const sep = exactGlue.classPairGlues[cL * rStride + cR] === 1 ? wsReqName : wsOptName
							dfs(slotIdx + 1, cR, [...accParts, rendered, sep, ...next.leadingEps])
							if (overflow) return
						}
					}
					if (overflow) return
				}
			}

			const firstSlot = slots[0]
			if (firstSlot === undefined) return []
			dfs(0, targetF, [...firstSlot.leadingEps])
			return overflow ? null : out
		}

		const expandBranchExact = (
			items: readonly Item[],
			callerLocalState: number,
			targetF: number,
			targetL: number
		): readonly string[] => {
			let mixedCount = 0
			for (let i = 0; i < items.length; i += 1) {
				const item = items[i]
				if (item !== undefined && item.tag === "Ref") {
					const childRs = childRuleStateOf(ir, callerLocalState, item.rule, item.site)
					if (ir.nullable[childRs] === 1 && hasNonEmpty[childRs] === 1) {
						mixedCount += 1
					}
				}
			}
			if (mixedCount > MAX_EXACT_MIXED_NULLABLE) {
				if (targetF === -1 && targetL === -1) {
					return [renderGluingSeqConservative(items, callerLocalState)]
				}
				return []
			}

			// Collect all combinations of empty vs non-empty choices for nullable items.
			const slotPlans: {
				readonly slots: readonly NonEmptySlot[]
				readonly trailingEps: readonly string[]
			}[] = []

			const collectPlans = (
				idx: number,
				slots: readonly NonEmptySlot[],
				pendingEps: readonly string[]
			): void => {
				if (idx === items.length) {
					if (slots.length > 0) {
						slotPlans.push({ slots, trailingEps: pendingEps })
					}
					return
				}
				const item = items[idx]
				if (item === undefined) return
				if (item.tag === "Tok") {
					collectPlans(idx + 1, [...slots, { item, leadingEps: pendingEps }], [])
					return
				}
				const childRs = childRuleStateOf(ir, callerLocalState, item.rule, item.site)
				const childNull = ir.nullable[childRs] === 1
				const childHasNE = hasNonEmpty[childRs] === 1
				if (childHasNE) {
					collectPlans(idx + 1, [...slots, { item, leadingEps: pendingEps }], [])
				}
				if (childNull) {
					const epsName = requestEps(childRs)
					collectPlans(idx + 1, slots, [...pendingEps, epsName])
				}
			}

			collectPlans(0, [], [])

			const results: string[] = []
			for (let p = 0; p < slotPlans.length; p += 1) {
				const plan = slotPlans[p]
				if (plan === undefined) continue
				const expanded = expandSlotsExact(
					plan.slots,
					plan.trailingEps,
					callerLocalState,
					targetF,
					targetL
				)
				if (expanded === null) {
					// Fallback for an unusually huge single branch.
					return [renderGluingSeqConservative(items, callerLocalState)]
				}
				for (let k = 0; k < expanded.length; k += 1) {
					const altStr = expanded[k]
					if (altStr !== undefined) results.push(altStr)
				}
			}
			return results
		}

		// 3. Emit start + demand-driven specialized non-empty rules + needed empty rules.
		const emittedRules: EmittedRuleDef[] = []
		const entryRuleId = ir.rsRule[entryRsId] ?? 0
		const entryIsPureJson = embeddedJsonRules.has(entryRuleId)

		if (entryIsPureJson) {
			const entryName = requestSpec(entryRsId, -1, -1)
			emittedRules.push({
				name: "start",
				alternatives: [entryName],
				irRule: -1,
				localState: 0,
				branchIds: [-1]
			})
		} else if (isMixedSplit(entryRsId)) {
			const neName = requestSpec(entryRsId, -1, -1)
			const epsName = requestEps(entryRsId)
			emittedRules.push({
				name: "start",
				alternatives: [`${wsOptName} ${neName} ${wsOptName}`, `${wsOptName} ${epsName}`],
				irRule: -1,
				localState: 0,
				branchIds: [-1, -1]
			})
		} else if (ir.nullable[entryRsId] === 1) {
			const epsName = requestEps(entryRsId)
			emittedRules.push({
				name: "start",
				alternatives: [`${wsOptName} ${epsName}`],
				irRule: -1,
				localState: 0,
				branchIds: [-1]
			})
		} else {
			const entryName = requestSpec(entryRsId, -1, -1)
			emittedRules.push({
				name: "start",
				alternatives: [`${wsOptName} ${entryName} ${wsOptName}`],
				irRule: -1,
				localState: 0,
				branchIds: [-1]
			})
		}

		let specCursor = 0
		while (specCursor < specQueue.length) {
			const spec = specQueue[specCursor]
			specCursor += 1
			if (spec === undefined) continue
			const ruleId = ir.rsRule[spec.rsId] ?? 0
			const localState = ir.rsLocalState[spec.rsId] ?? 0
			const rule = ir.rules[ruleId]
			if (rule === undefined) continue

			if (embeddedJsonRules.has(ruleId) && rule.jsonSchema !== null) {
				const jsonText = JSON.stringify(toJsonSchema(rule.jsonSchema))
				emittedRules.push({
					name: spec.name,
					alternatives: [`%json ${jsonText}`],
					irRule: -1,
					localState: 0,
					branchIds: [-1]
				})
				continue
			}

			const adm = ir.admitted[spec.rsId] ?? []
			const alts: string[] = []
			const branchIds: BranchId[] = []
			for (let bIdx = 0; bIdx < adm.length; bIdx += 1) {
				const bid = adm[bIdx]
				if (bid === undefined) continue
				const branch = ir.branches[bid]
				if (branch === undefined) continue
				const expanded = expandBranchExact(branch.items, localState, spec.f, spec.l)
				for (let eIdx = 0; eIdx < expanded.length; eIdx += 1) {
					const altStr = expanded[eIdx]
					if (altStr !== undefined) {
						alts.push(altStr)
						branchIds.push(bid)
					}
				}
			}
			emittedRules.push({
				name: spec.name,
				alternatives: alts,
				irRule: ruleId,
				localState,
				branchIds
			})
		}

		let epsCursor = 0
		while (epsCursor < epsQueue.length) {
			const rsId = epsQueue[epsCursor]
			epsCursor += 1
			if (rsId === undefined) continue
			const ruleId = ir.rsRule[rsId] ?? 0
			const localState = ir.rsLocalState[rsId] ?? 0
			const epsName = rsNameEps.get(rsId) ?? rsNameSingle.get(rsId) ?? "r_eps"
			const adm = ir.admitted[rsId] ?? []
			const epsAlts: string[] = []
			const epsBranchIds: BranchId[] = []
			for (let bIdx = 0; bIdx < adm.length; bIdx += 1) {
				const bid = adm[bIdx]
				if (bid === undefined) continue
				const branch = ir.branches[bid]
				if (branch === undefined) continue
				let allNullable = true
				const epsParts: string[] = []
				for (let j = 0; j < branch.items.length; j += 1) {
					const item = branch.items[j]
					if (item === undefined) continue
					if (item.tag === "Tok") {
						allNullable = false
						break
					}
					const childRs = childRuleStateOf(ir, localState, item.rule, item.site)
					if (ir.nullable[childRs] === 0) {
						allNullable = false
						break
					}
					epsParts.push(requestEps(childRs))
				}
				if (allNullable) {
					epsAlts.push(epsParts.join(" "))
					epsBranchIds.push(bid)
				}
			}
			emittedRules.push({
				name: epsName,
				alternatives: epsAlts,
				irRule: ruleId,
				localState,
				branchIds: epsBranchIds
			})
		}

		const allSkipNames = lexEquiv.allSkipDecls.map((d) => declToTermName.get(d) ?? "T_WS")
		const optAtom =
			allSkipNames.length === 1 ? (allSkipNames[0] ?? "T_WS") : `(${allSkipNames.join(" | ")})`
		emittedRules.push({
			name: wsOptName,
			alternatives: [`${optAtom}*`],
			irRule: -1,
			localState: 0,
			branchIds: [-1]
		})
		emittedRules.push({
			name: wsReqName,
			alternatives: [emitWsReqRule(lexEquiv, declToTermName)],
			irRule: -1,
			localState: 0,
			branchIds: [-1]
		})

		// 4. Emit token terminal expressions via `LarkRegexEmitter`.
		const regexEmitter = new LarkRegexEmitter()
		const tokenTermDefs: EmittedTerminalDef[] = []
		for (let i = 0; i < lexEquiv.emittedDeclIndices.length; i += 1) {
			const declIdx = lexEquiv.emittedDeclIndices[i]
			if (declIdx === undefined) continue
			const meta = ir.tokens.allTokens[declIdx]
			if (meta === undefined) continue
			const termName = declToTermName.get(declIdx) ?? "T_UNKNOWN"
			const subDecls = lexEquiv.subtractDecls.get(declIdx) ?? []
			const subNames: string[] = []
			for (let j = 0; j < subDecls.length; j += 1) {
				const sd = subDecls[j]
				if (sd !== undefined) {
					const sName = declToTermName.get(sd)
					if (sName !== undefined) subNames.push(sName)
				}
			}
			const rhs = regexEmitter.emitTokenRhs(meta.ast, meta.constantString, subNames)
			tokenTermDefs.push({
				name: termName,
				rhs,
				kindId: meta.isSkip ? -1 : meta.parseKindId
			})
		}

		const emittedTerminals: EmittedTerminalDef[] = []
		for (const helper of regexEmitter.helpers) {
			emittedTerminals.push({
				name: helper.name,
				rhs: `/${helper.regexBody}/`,
				kindId: -1
			})
		}
		for (const td of tokenTermDefs) {
			emittedTerminals.push(td)
		}

		const lines: string[] = []
		for (let i = 0; i < emittedRules.length; i += 1) {
			const r = emittedRules[i]
			if (r === undefined) continue
			if (r.alternatives.length === 0) {
				lines.push(`${r.name}:`)
			} else if (r.alternatives.length === 1) {
				const alt0 = r.alternatives[0] ?? ""
				lines.push(alt0.length > 0 ? `${r.name}: ${alt0}` : `${r.name}:`)
			} else if (compactRules) {
				const joined = r.alternatives.map((a) => (a.length > 0 ? a : "")).join(" | ")
				lines.push(`${r.name}: ${joined}`.trimEnd())
			} else {
				const first = r.alternatives[0] ?? ""
				lines.push(first.length > 0 ? `${r.name}: ${first}` : `${r.name}:`)
				for (let a = 1; a < r.alternatives.length; a += 1) {
					const altText = r.alternatives[a] ?? ""
					lines.push(altText.length > 0 ? `    | ${altText}` : "    |")
				}
			}
		}

		if (emittedTerminals.length > 0) {
			if (!compactRules) lines.push("")
			for (let i = 0; i < emittedTerminals.length; i += 1) {
				const t = emittedTerminals[i]
				if (t === undefined) continue
				lines.push(`${t.name}: ${t.rhs}`)
			}
		}

		const grammar = `${lines.join("\n")}\n`
		const bytes = Buffer.byteLength(grammar, "utf8")
		const tapeMap = buildTapeMap(emittedRules, emittedTerminals)

		return {
			grammar,
			tapeMap,
			rulesCount: emittedRules.length,
			terminalsCount: emittedTerminals.length,
			maxRegexBytes: regexEmitter.maxRegexBytes,
			bytes
		}
	}

	// 3. Build emitted rules list in exact definition order (starting with `start`).
	const emittedRules: EmittedRuleDef[] = []
	const entryRuleId = ir.rsRule[entryRsId] ?? 0
	const entryIsPureJson = embeddedJsonRules.has(entryRuleId)

	if (!explicitSepMode || entryIsPureJson) {
		const entryName = renderAtom(entryRsId)
		emittedRules.push({
			name: "start",
			alternatives: [entryName],
			irRule: -1,
			localState: 0,
			branchIds: [-1]
		})
	} else if (isMixedSplit(entryRsId)) {
		const neName = rsNameNE.get(entryRsId) ?? "r_entry__ne"
		const epsName = rsNameEps.get(entryRsId) ?? "r_entry__eps"
		emittedRules.push({
			name: "start",
			alternatives: [`${wsOptName} ${neName} ${wsOptName}`, `${wsOptName} ${epsName}`],
			irRule: -1,
			localState: 0,
			branchIds: [-1, -1]
		})
	} else if (ir.nullable[entryRsId] === 1) {
		const entryName = renderAtom(entryRsId)
		emittedRules.push({
			name: "start",
			alternatives: [`${wsOptName} ${entryName}`],
			irRule: -1,
			localState: 0,
			branchIds: [-1]
		})
	} else {
		const entryName = renderAtom(entryRsId)
		emittedRules.push({
			name: "start",
			alternatives: [`${wsOptName} ${entryName} ${wsOptName}`],
			irRule: -1,
			localState: 0,
			branchIds: [-1]
		})
	}

	for (let i = 0; i < reachableRuleStates.length; i += 1) {
		const rsId = reachableRuleStates[i]
		if (rsId === undefined || inlineableIdentity.has(rsId)) continue
		const ruleId = ir.rsRule[rsId] ?? 0
		const localState = ir.rsLocalState[rsId] ?? 0
		const rule = ir.rules[ruleId]
		if (rule === undefined) continue

		// Embedded `%json { ... }` rule
		if (embeddedJsonRules.has(ruleId) && rule.jsonSchema !== null) {
			const name = rsNameSingle.get(rsId) ?? "r_json"
			const jsonText = JSON.stringify(toJsonSchema(rule.jsonSchema))
			emittedRules.push({
				name,
				alternatives: [`%json ${jsonText}`],
				irRule: -1,
				localState: 0,
				branchIds: [-1]
			})
			continue
		}

		const adm = ir.admitted[rsId] ?? []

		if (!explicitSepMode) {
			const name = rsNameSingle.get(rsId) ?? "r_rule"
			const alts: string[] = []
			const branchIds: BranchId[] = []
			for (let bIdx = 0; bIdx < adm.length; bIdx += 1) {
				const bid = adm[bIdx]
				if (bid === undefined) continue
				const branch = ir.branches[bid]
				if (branch === undefined) continue
				const parts: string[] = []
				for (let j = 0; j < branch.items.length; j += 1) {
					const item = branch.items[j]
					if (item !== undefined) {
						parts.push(renderItemSimple(item, localState))
					}
				}
				alts.push(parts.join(" "))
				branchIds.push(bid)
			}
			emittedRules.push({ name, alternatives: alts, irRule: ruleId, localState, branchIds })
			continue
		}

		if (isMixedSplit(rsId)) {
			// Emit non-empty half `r__ne`
			const neName = rsNameNE.get(rsId) ?? "r_ne"
			const neAlts: string[] = []
			const neBranchIds: BranchId[] = []
			for (let bIdx = 0; bIdx < adm.length; bIdx += 1) {
				const bid = adm[bIdx]
				if (bid === undefined) continue
				const branch = ir.branches[bid]
				if (branch === undefined) continue
				const rendered = renderGluingBranch(branch.items, localState, true)
				if (rendered !== null) {
					neAlts.push(rendered)
					neBranchIds.push(bid)
				}
			}
			emittedRules.push({
				name: neName,
				alternatives: neAlts,
				irRule: ruleId,
				localState,
				branchIds: neBranchIds
			})

			// Emit empty half `r__eps`
			const epsName = rsNameEps.get(rsId) ?? "r_eps"
			const epsAlts: string[] = []
			const epsBranchIds: BranchId[] = []
			for (let bIdx = 0; bIdx < adm.length; bIdx += 1) {
				const bid = adm[bIdx]
				if (bid === undefined) continue
				const branch = ir.branches[bid]
				if (branch === undefined) continue
				let allNullable = true
				const epsParts: string[] = []
				for (let j = 0; j < branch.items.length; j += 1) {
					const item = branch.items[j]
					if (item === undefined) continue
					if (item.tag === "Tok") {
						allNullable = false
						break
					}
					const childRs = childRuleStateOf(ir, localState, item.rule, item.site)
					if (ir.nullable[childRs] === 0) {
						allNullable = false
						break
					}
					epsParts.push(rsNameEps.get(childRs) ?? rsNameSingle.get(childRs) ?? "r_eps")
				}
				if (allNullable) {
					epsAlts.push(epsParts.join(" "))
					epsBranchIds.push(bid)
				}
			}
			emittedRules.push({
				name: epsName,
				alternatives: epsAlts,
				irRule: ruleId,
				localState,
				branchIds: epsBranchIds
			})
		} else {
			// Strictly non-empty OR exclusively empty rule in explicitSepMode
			const name = rsNameSingle.get(rsId) ?? "r_rule"
			const alts: string[] = []
			const branchIds: BranchId[] = []
			for (let bIdx = 0; bIdx < adm.length; bIdx += 1) {
				const bid = adm[bIdx]
				if (bid === undefined) continue
				const branch = ir.branches[bid]
				if (branch === undefined) continue
				const rendered = renderGluingBranch(branch.items, localState, false)
				alts.push(rendered ?? "")
				branchIds.push(bid)
			}
			emittedRules.push({ name, alternatives: alts, irRule: ruleId, localState, branchIds })
		}
	}

	if (explicitSepMode) {
		const allSkipNames = lexEquiv.allSkipDecls.map((d) => declToTermName.get(d) ?? "T_WS")
		const optAtom =
			allSkipNames.length === 1 ? (allSkipNames[0] ?? "T_WS") : `(${allSkipNames.join(" | ")})`
		emittedRules.push({
			name: wsOptName,
			alternatives: [`${optAtom}*`],
			irRule: -1,
			localState: 0,
			branchIds: [-1]
		})
		emittedRules.push({
			name: wsReqName,
			alternatives: [emitWsReqRule(lexEquiv, declToTermName)],
			irRule: -1,
			localState: 0,
			branchIds: [-1]
		})
	}

	// 4. Emit token terminal expressions via `LarkRegexEmitter` (collects shared large-class `U_k` helpers).
	const regexEmitter = new LarkRegexEmitter()
	const tokenTermDefs: EmittedTerminalDef[] = []

	for (let i = 0; i < lexEquiv.emittedDeclIndices.length; i += 1) {
		const declIdx = lexEquiv.emittedDeclIndices[i]
		if (declIdx === undefined) continue
		const meta = ir.tokens.allTokens[declIdx]
		if (meta === undefined) continue
		const termName = declToTermName.get(declIdx) ?? "T_UNKNOWN"
		const subDecls = lexEquiv.subtractDecls.get(declIdx) ?? []
		const subNames: string[] = []
		for (let j = 0; j < subDecls.length; j += 1) {
			const sd = subDecls[j]
			if (sd !== undefined) {
				const sName = declToTermName.get(sd)
				if (sName !== undefined) subNames.push(sName)
			}
		}
		const rhs = regexEmitter.emitTokenRhs(meta.ast, meta.constantString, subNames)
		tokenTermDefs.push({
			name: termName,
			rhs,
			kindId: meta.isSkip ? -1 : meta.parseKindId
		})
	}

	// Shared large-class helpers (`U_0`, `U_1`, ...) come FIRST in terminal definition order.
	const emittedTerminals: EmittedTerminalDef[] = []
	for (const helper of regexEmitter.helpers) {
		emittedTerminals.push({
			name: helper.name,
			rhs: `/${helper.regexBody}/`,
			kindId: -1
		})
	}
	for (const td of tokenTermDefs) {
		emittedTerminals.push(td)
	}

	// 5. Serialize Lark text in exact definition order matching `emittedRules` & `emittedTerminals`.
	const lines: string[] = []
	for (let i = 0; i < emittedRules.length; i += 1) {
		const r = emittedRules[i]
		if (r === undefined) continue
		if (r.alternatives.length === 0) {
			lines.push(`${r.name}:`)
		} else if (r.alternatives.length === 1) {
			const alt0 = r.alternatives[0] ?? ""
			lines.push(alt0.length > 0 ? `${r.name}: ${alt0}` : `${r.name}:`)
		} else if (compactRules) {
			const joined = r.alternatives.map((a) => (a.length > 0 ? a : "")).join(" | ")
			lines.push(`${r.name}: ${joined}`.trimEnd())
		} else {
			const first = r.alternatives[0] ?? ""
			lines.push(first.length > 0 ? `${r.name}: ${first}` : `${r.name}:`)
			for (let a = 1; a < r.alternatives.length; a += 1) {
				const altText = r.alternatives[a] ?? ""
				lines.push(altText.length > 0 ? `    | ${altText}` : "    |")
			}
		}
	}

	if (emittedTerminals.length > 0) {
		if (!compactRules) lines.push("")
		for (let i = 0; i < emittedTerminals.length; i += 1) {
			const t = emittedTerminals[i]
			if (t === undefined) continue
			lines.push(`${t.name}: ${t.rhs}`)
		}
	}

	if (lexEquiv.useIgnoreDirective && lexEquiv.allSkipDecls.length > 0) {
		if (!compactRules) lines.push("")
		for (let i = 0; i < lexEquiv.allSkipDecls.length; i += 1) {
			const declIdx = lexEquiv.allSkipDecls[i]
			if (declIdx === undefined) continue
			const termName = declToTermName.get(declIdx)
			if (termName !== undefined) {
				lines.push(`%ignore ${termName}`)
			}
		}
	}

	const grammar = `${lines.join("\n")}\n`
	const bytes = Buffer.byteLength(grammar, "utf8")
	const tapeMap = buildTapeMap(emittedRules, emittedTerminals)

	return {
		grammar,
		tapeMap,
		rulesCount: emittedRules.length,
		terminalsCount: emittedTerminals.length,
		maxRegexBytes: regexEmitter.maxRegexBytes,
		bytes
	}
}

/**
 * Compiles a `typecomb` `CompiledIR` entry point into an OpenAI-upstream / `hadal`-compatible
 * Lark grammar with 3-theorem lexical equivalence certification, pre-flight budget verification,
 * SHA-256 binding, and exact `LarkTapeMap` metadata (SPEC §12.3–§12.4).
 *
 * TapeMap soundness invariant:
 * - Every emitted token reference uses a named terminal `T_*` (whose body uses quoted literals `"..."`
 *   for constant strings so `hadal` jump-forward remains active AND `tape.cc` emits `TOK` events).
 * - Only non-nullable identity pass-through hidden rules (`Build.Single`, `items.length === 1`,
 *   no `Tok.mapFn`) are inlined as `(a | b)`, so every IR reduction with semantic `Build` actions
 *   retains an exact 1-to-1 `REDUCE(ruleId, branchIdx) -> BranchId` mapping in `tapeMap`.
 */
export function emitLark<K extends string, T>(
	ir: CompiledIR,
	entry: string,
	options?: LarkOptions
): LarkResult<K, T> {
	const entryRuleId = ir.userRuleIds.get(entry)
	if (entryRuleId === undefined) {
		throw new GrammarError([{ _tag: "UndefinedRule", from: "<entry>", name: entry }])
	}

	const dialect: LarkDialect = options?.dialect ?? "openai-lark"
	const gluingStrategy = options?.gluingStrategy ?? "auto-separate"
	const rollbackStrategy = options?.rollbackStrategy ?? "warn"
	const emitEmbeddedJson = options?.emitEmbeddedJson ?? true
	const compactOption = options?.compact ?? "auto"
	const budgets = budgetsFor(dialect, options)

	// Stage 1: Identify `%json` rules and traverse reachable `(rule, localState)` states from `(entry, 0)`.
	const embeddedJsonRules = new Set<RuleId>()
	if (emitEmbeddedJson && dialect !== "standard-lark") {
		for (let i = 0; i < ir.rules.length; i += 1) {
			const r = ir.rules[i]
			if (r !== undefined && r.jsonSchema !== null) {
				embeddedJsonRules.add(r.id)
			}
		}
	}

	const { entryRsId, reachableRuleStates, usedParseKinds, refCallCounts } = collectReachable(
		ir,
		entryRuleId,
		embeddedJsonRules
	)
	const entryIsPureEmbeddedJson = embeddedJsonRules.has(entryRuleId)

	// Stage 4 (pre-emission): 3-theorem static lexical equivalence certification.
	const lexEquiv = certifyLexicalEquivalence<K>({
		ir,
		reachableRuleStates,
		embeddedJsonRules,
		usedParseKinds,
		entryIsPureEmbeddedJson,
		dialect,
		gluingStrategy,
		rollbackStrategy
	})

	if (lexEquiv.problems.length > 0) {
		return { _tag: "Err", problems: lexEquiv.problems }
	}

	// Stage 2 & 3: Compact EBNF identity-inlining, normalized regex emission, and optional auto-compaction.
	const inlineableIdentity = findInlineableIdentityStates(
		ir,
		reachableRuleStates,
		embeddedJsonRules,
		refCallCounts
	)
	const hasNonEmpty = computeHasNonEmpty(ir, reachableRuleStates, embeddedJsonRules)

	let rendered: RenderedLark
	if (compactOption === true) {
		rendered = renderGrammarPass(
			ir,
			entryRsId,
			reachableRuleStates,
			embeddedJsonRules,
			inlineableIdentity,
			hasNonEmpty,
			lexEquiv,
			true,
			false
		)
		if (rendered.bytes > budgets.maxBytes) {
			rendered = renderGrammarPass(
				ir,
				entryRsId,
				reachableRuleStates,
				embeddedJsonRules,
				inlineableIdentity,
				hasNonEmpty,
				lexEquiv,
				true,
				true
			)
		}
	} else if (compactOption === false) {
		rendered = renderGrammarPass(
			ir,
			entryRsId,
			reachableRuleStates,
			embeddedJsonRules,
			inlineableIdentity,
			hasNonEmpty,
			lexEquiv,
			false,
			false
		)
	} else {
		// "auto": start readable; compact automatically when approaching > 80% of byte/definition budget.
		rendered = renderGrammarPass(
			ir,
			entryRsId,
			reachableRuleStates,
			embeddedJsonRules,
			inlineableIdentity,
			hasNonEmpty,
			lexEquiv,
			false,
			false
		)
		const defs = rendered.rulesCount + rendered.terminalsCount
		if (
			rendered.bytes > budgets.maxBytes * AUTO_COMPACT_RATIO ||
			defs > budgets.maxDefinitions * AUTO_COMPACT_RATIO
		) {
			rendered = renderGrammarPass(
				ir,
				entryRsId,
				reachableRuleStates,
				embeddedJsonRules,
				inlineableIdentity,
				hasNonEmpty,
				lexEquiv,
				true,
				false
			)
			if (rendered.bytes > budgets.maxBytes) {
				rendered = renderGrammarPass(
					ir,
					entryRsId,
					reachableRuleStates,
					embeddedJsonRules,
					inlineableIdentity,
					hasNonEmpty,
					lexEquiv,
					true,
					true
				)
			}
		}
	}

	// Stage 5: Compute DFA stats, SHA-256 digest, PotentialAmbiguity warnings, and pre-flight budgets.
	let maxLexemeStates = 0
	let totalLexemeStates = 0
	for (let i = 0; i < lexEquiv.emittedDeclIndices.length; i += 1) {
		const declIdx = lexEquiv.emittedDeclIndices[i]
		if (declIdx === undefined) continue
		const meta = ir.tokens.allTokens[declIdx]
		if (meta === undefined) continue
		const states = meta.individualDfaStates
		if (states > maxLexemeStates) maxLexemeStates = states
		totalLexemeStates += states
	}

	const stats = {
		bytes: rendered.bytes,
		rules: rendered.rulesCount,
		terminals: rendered.terminalsCount,
		maxRegexBytes: rendered.maxRegexBytes,
		maxLexemeStates,
		totalLexemeStates
	}

	const warnings: LarkWarning<K>[] = [...lexEquiv.warnings]
	const budgetProblems: LarkProblem<K>[] = []

	// Surface PotentialAmbiguity warnings for reachable user rules with resolvers, EmptyAmbiguity, or ambiguous DAGs.
	const emptyAmbigSet = new Set<string>()
	for (const w of ir.warnings) {
		if (w._tag === "EmptyAmbiguity") emptyAmbigSet.add(w.rule)
	}
	const warnedAmbigRules = new Set<string>()
	for (let i = 0; i < reachableRuleStates.length; i += 1) {
		const rsId = reachableRuleStates[i]
		if (rsId === undefined) continue
		const ruleId = ir.rsRule[rsId] ?? 0
		const rule = ir.rules[ruleId]
		if (rule === undefined || !rule.isUser || warnedAmbigRules.has(rule.name)) continue
		const precMeta = ir.rulePrecMeta.get(ruleId)
		if (
			rule.resolver !== null ||
			emptyAmbigSet.has(rule.name) ||
			precMeta?.hasAmbiguousIncomparable === true
		) {
			warnedAmbigRules.add(rule.name)
			warnings.push({ _tag: "PotentialAmbiguity", rule: rule.name })
		}
	}

	const checkBudget = (
		used: number,
		limit: number,
		problemMetric: "bytes" | "definitions" | "regexBytes" | "lexemeStates" | "totalStates",
		warningMetric: "bytes" | "definitions" | "regexBytes" | "dfaStates"
	): void => {
		if (!Number.isFinite(limit)) return
		if (used > limit) {
			budgetProblems.push({ _tag: "BudgetExceeded", metric: problemMetric, used, limit })
		} else if (used > limit * HEADROOM_RATIO) {
			warnings.push({ _tag: "BudgetHeadroomLow", metric: warningMetric, used, limit })
		}
	}

	checkBudget(stats.bytes, budgets.maxBytes, "bytes", "bytes")
	checkBudget(stats.rules + stats.terminals, budgets.maxDefinitions, "definitions", "definitions")
	checkBudget(stats.maxRegexBytes, budgets.maxRegexBytes, "regexBytes", "regexBytes")
	checkBudget(stats.maxLexemeStates, budgets.maxLexemeStates, "lexemeStates", "dfaStates")
	checkBudget(stats.totalLexemeStates, budgets.maxTotalStates, "totalStates", "dfaStates")

	if (budgetProblems.length > 0) {
		return { _tag: "Err", problems: budgetProblems }
	}

	const rootJsonSchemaNode = ir.jsonRootSchemas.get(entry)
	const isJsonIsomorphic = rootJsonSchemaNode !== undefined
	const jsonSchemaObj =
		rootJsonSchemaNode !== undefined ? toJsonSchema(rootJsonSchemaNode) : undefined

	const precedenceExact = true
	const priorityExact = lexEquiv.priorityExact
	const gluingFree = lexEquiv.gluingFree
	const rollbackFree = lexEquiv.rollbackFree
	const certifiedExact = precedenceExact && priorityExact && gluingFree && rollbackFree

	const guarantees: LarkGuarantees = {
		certifiedExact,
		precedenceExact,
		priorityExact,
		gluingFree,
		rollbackFree,
		isJsonIsomorphic
	}

	const sha256 = createHash("sha256").update(rendered.grammar, "utf8").digest("hex")

	const artifact: LarkArtifact<K, T> = {
		entry,
		dialect,
		grammar: rendered.grammar,
		sha256,
		tapeMap: rendered.tapeMap,
		stats,
		guarantees,
		warnings,
		...(jsonSchemaObj !== undefined ? { jsonSchema: jsonSchemaObj } : {})
	}

	return { _tag: "Ok", artifact }
}
