import {
	bitsetAdd,
	bitsetHas,
	bitsetUnionInto,
	type CompiledIR,
	type KindId,
	type RuleId,
	type RuleStateId
} from "../compile/ir.ts"
import type { LarkDialect, LarkOptions, LarkProblem, LarkWarning } from "../compile/types.ts"
import { recoverKind } from "../internal/erased.ts"
import type { CompiledTokenMeta } from "../lex/types.ts"

export interface LexEquivInput {
	readonly ir: CompiledIR
	readonly reachableRuleStates: readonly RuleStateId[]
	readonly embeddedJsonRules: ReadonlySet<RuleId>
	readonly usedParseKinds: ReadonlySet<KindId>
	readonly entryIsPureEmbeddedJson: boolean
	readonly dialect: LarkDialect
	readonly gluingStrategy: NonNullable<LarkOptions["gluingStrategy"]>
	readonly rollbackStrategy: NonNullable<LarkOptions["rollbackStrategy"]>
}

export interface LexEquivResult<K extends string> {
	readonly problems: readonly LarkProblem<K>[]
	readonly warnings: readonly LarkWarning<K>[]
	readonly priorityExact: boolean
	readonly gluingFree: boolean
	readonly rollbackFree: boolean
	readonly useIgnoreDirective: boolean
	/** All token `declIndex`es that must be emitted as Lark terminals, in declaration order. */
	readonly emittedDeclIndices: readonly number[]
	/** For each emitted `declIndex` `i`, the sorted higher-priority `j < i` with `L(j) ∩ L(i) ≠ ∅`. */
	readonly subtractDecls: ReadonlyMap<number, readonly number[]>
	/** Flat `numKinds * numKinds` boolean matrix: `1` iff `(a, b)` can glue under maximal munch. */
	readonly gluingMatrix: Uint8Array
	/** Skip token `declIndex`es satisfying the Universal Separator Theorem when `!useIgnoreDirective`. */
	readonly universalSepDecls: readonly number[]
	/** Skip token `declIndex`es that never glue with any left token of a gluing pair. */
	readonly leftSafeSkipDecls: readonly number[]
	/** Skip token `declIndex`es that never glue with any right token of a gluing pair. */
	readonly rightSafeSkipDecls: readonly number[]
	/** All skip token `declIndex`es in declaration order (empty when pure embedded JSON). */
	readonly allSkipDecls: readonly number[]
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

function bitsetToDeclIndices(ir: CompiledIR, buf: Uint32Array, offset: number): readonly number[] {
	const out: number[] = []
	const numKinds = ir.numKinds
	for (let k = 0; k < numKinds; k += 1) {
		if (bitsetHas(buf, offset, k)) {
			const meta = ir.tokens.parseTokens[k]
			if (meta !== undefined) {
				out.push(meta.declIndex)
			}
		}
	}
	return out
}

function computeAdjacencyAndExpectedSets(
	ir: CompiledIR,
	reachableRuleStates: readonly RuleStateId[],
	embeddedJsonRules: ReadonlySet<RuleId>
): {
	readonly adjMatrix: Uint8Array
	readonly expectedSets: readonly (readonly number[])[]
} {
	const numKinds = ir.numKinds
	const words = ir.fast.bitsetWords
	const adjMatrix = new Uint8Array(numKinds * numKinds)
	const expectedSetMap = new Map<string, readonly number[]>()

	const recordExpected = (decls: readonly number[]): void => {
		if (decls.length === 0) return
		const key = decls.join(",")
		if (!expectedSetMap.has(key)) {
			expectedSetMap.set(key, decls)
		}
	}

	const leftKinds: number[] = []
	const rightKinds: number[] = []
	const dotFirstScratch = new Uint32Array(words)

	for (let rIdx = 0; rIdx < reachableRuleStates.length; rIdx += 1) {
		const rsId = reachableRuleStates[rIdx]
		if (rsId === undefined) continue
		const ruleId = ir.rsRule[rsId] ?? 0
		if (embeddedJsonRules.has(ruleId)) continue

		// Record FIRST(rsId) as a reachable Earley expected set.
		recordExpected(bitsetToDeclIndices(ir, ir.fast.firstRule, rsId * words))

		const localState = ir.rsLocalState[rsId] ?? 0
		const adm = ir.admitted[rsId] ?? []

		for (let bIdx = 0; bIdx < adm.length; bIdx += 1) {
			const bid = adm[bIdx]
			if (bid === undefined) continue
			const branch = ir.branches[bid]
			if (branch === undefined) continue
			const len = branch.items.length

			// Record expected set at every dot position 0 .. len - 1 of this branch.
			for (let dot = 0; dot < len; dot += 1) {
				dotFirstScratch.fill(0)
				let suffixNull = true
				for (let p = dot; p < len; p += 1) {
					const item = branch.items[p]
					if (item === undefined) break
					if (item.tag === "Tok") {
						bitsetAdd(dotFirstScratch, 0, item.kind)
						suffixNull = false
						break
					}
					const childRs = childRuleStateOf(ir, localState, item.rule, item.site)
					bitsetUnionInto(dotFirstScratch, 0, ir.fast.firstRule, childRs * words, words)
					if (ir.nullable[childRs] === 0) {
						suffixNull = false
						break
					}
				}
				if (suffixNull) {
					bitsetUnionInto(dotFirstScratch, 0, ir.fast.followRule, rsId * words, words)
				}
				recordExpected(bitsetToDeclIndices(ir, dotFirstScratch, 0))
			}

			// Compute exact grammar adjacency Adj(G) across items of this branch.
			if (len < 2) continue
			for (let i = 0; i < len - 1; i += 1) {
				const itemI = branch.items[i]
				if (itemI === undefined) continue
				leftKinds.length = 0
				if (itemI.tag === "Tok") {
					leftKinds.push(itemI.kind)
				} else {
					const lRs = childRuleStateOf(ir, localState, itemI.rule, itemI.site)
					const lOff = lRs * words
					for (let k = 0; k < numKinds; k += 1) {
						if (bitsetHas(ir.fast.lastRule, lOff, k)) leftKinds.push(k)
					}
				}
				if (leftKinds.length === 0) continue

				for (let j = i + 1; j < len; j += 1) {
					const itemJ = branch.items[j]
					if (itemJ === undefined) break
					rightKinds.length = 0
					let jNullable = false
					if (itemJ.tag === "Tok") {
						rightKinds.push(itemJ.kind)
					} else {
						const rRs = childRuleStateOf(ir, localState, itemJ.rule, itemJ.site)
						const rOff = rRs * words
						for (let k = 0; k < numKinds; k += 1) {
							if (bitsetHas(ir.fast.firstRule, rOff, k)) rightKinds.push(k)
						}
						jNullable = ir.nullable[rRs] === 1
					}
					for (let li = 0; li < leftKinds.length; li += 1) {
						const lk = leftKinds[li]
						if (lk === undefined) continue
						const rowOff = lk * numKinds
						for (let ri = 0; ri < rightKinds.length; ri += 1) {
							const rk = rightKinds[ri]
							if (rk === undefined) continue
							adjMatrix[rowOff + rk] = 1
						}
					}
					if (!jNullable) break
				}
			}
		}
	}

	return {
		adjMatrix,
		expectedSets: [...expectedSetMap.values()]
	}
}

/**
 * Runs the 3-theorem static lexical equivalence certifier (SPEC §12.4):
 * - Theorem 1 (`priorityExact`): exact-match priority subtraction `& ~(...)` and `overlap: true` check.
 * - Theorem 2 (`gluingFree`): exact adjacency gluing detection + Universal Separator `WS+` auto-fix.
 * - Theorem 3 (`rollbackFree`): 1-byte non-backtracking rollback hazard detection with BFS witness.
 */
export function certifyLexicalEquivalence<K extends string>(
	input: LexEquivInput
): LexEquivResult<K> {
	const {
		ir,
		reachableRuleStates,
		embeddedJsonRules,
		usedParseKinds,
		entryIsPureEmbeddedJson,
		dialect,
		gluingStrategy,
		rollbackStrategy
	} = input

	const tokens = ir.tokens
	const numKinds = ir.numKinds
	const problems: LarkProblem<K>[] = []
	const warnings: LarkWarning<K>[] = []

	// ---- Theorem 1: Exact-Match Priority Disjointness & Schrödinger overlap rejection ----
	const coAcceptingKinds = new Set<number>()
	if (tokens.overlapKinds !== null) {
		for (let q = 0; q < tokens.overlapKinds.length; q += 1) {
			const list = tokens.overlapKinds[q]
			if (list === null || list === undefined || list.length < 2) continue
			for (let i = 0; i < list.length; i += 1) {
				const k = list[i]
				if (k !== undefined) coAcceptingKinds.add(k)
			}
		}
	}

	for (let k = 0; k < tokens.parseTokens.length; k += 1) {
		const meta = tokens.parseTokens[k]
		if (meta === undefined) continue
		if (
			meta.overlap &&
			usedParseKinds.has(meta.parseKindId) &&
			coAcceptingKinds.has(meta.parseKindId)
		) {
			problems.push({
				_tag: "UnsupportedOverlapToken",
				kind: recoverKind<K>(meta.name)
			})
		}
	}

	const allSkipDecls: number[] = []
	if (!entryIsPureEmbeddedJson) {
		for (let i = 0; i < tokens.skipTokens.length; i += 1) {
			const skip = tokens.skipTokens[i]
			if (skip !== undefined) {
				allSkipDecls.push(skip.declIndex)
			}
		}
	}

	const neededDecls = new Set<number>()
	for (const kindId of usedParseKinds) {
		const meta = tokens.parseTokens[kindId]
		if (meta !== undefined) {
			neededDecls.add(meta.declIndex)
		}
	}
	for (const skipDecl of allSkipDecls) {
		neededDecls.add(skipDecl)
	}

	// Transitively compute exact priority subtractions `j < i` with `L(j) ∩ L(i) ≠ ∅`.
	const subtractDecls = new Map<number, readonly number[]>()
	const declQueue: number[] = [...neededDecls].toSorted((a, b) => a - b)
	const processedDecls = new Set<number>()
	let dqHead = 0
	while (dqHead < declQueue.length) {
		const declI = declQueue[dqHead]
		dqHead += 1
		if (declI === undefined || processedDecls.has(declI)) continue
		processedDecls.add(declI)

		const overlaps: number[] = []
		for (let declJ = 0; declJ < declI; declJ += 1) {
			if (tokens.tokensOverlap(declJ, declI)) {
				overlaps.push(declJ)
				if (!neededDecls.has(declJ)) {
					neededDecls.add(declJ)
					declQueue.push(declJ)
				}
			}
		}
		if (overlaps.length > 0) {
			subtractDecls.set(declI, overlaps)
		}
	}

	const emittedDeclIndices = [...neededDecls].toSorted((a, b) => a - b)

	let priorityExact = true
	if (dialect === "standard-lark" && subtractDecls.size > 0) {
		priorityExact = false
		const sortedOverlapped = [...subtractDecls.keys()].toSorted((a, b) => a - b)
		for (const declI of sortedOverlapped) {
			const meta = tokens.allTokens[declI]
			if (meta !== undefined) {
				problems.push({
					_tag: "UnsupportedPriorityOverlap",
					kind: recoverKind<K>(meta.name),
					dialect
				})
			}
		}
	}

	// ---- Theorem 2: Token-Gluing Freedom & Universal-Separator WS+ Auto-Fix ----
	const { adjMatrix, expectedSets } = computeAdjacencyAndExpectedSets(
		ir,
		reachableRuleStates,
		embeddedJsonRules
	)

	const gluingMatrix = new Uint8Array(numKinds * numKinds)
	const gluingPairs: {
		readonly leftMeta: CompiledTokenMeta
		readonly rightMeta: CompiledTokenMeta
		readonly witness: string
	}[] = []

	for (let a = 0; a < numKinds; a += 1) {
		const metaA = tokens.parseTokens[a]
		if (metaA === undefined) continue
		const rowOff = a * numKinds
		for (let b = 0; b < numKinds; b += 1) {
			if (adjMatrix[rowOff + b] === 0) continue
			const metaB = tokens.parseTokens[b]
			if (metaB === undefined) continue
			// Collect FOLLOW(B) parse + skip decl indices so non-accepting rollback prefixes
			// (e.g. `12.foo` where Dot is only followed by Ident, never digits) don't false-positive as gluing.
			const followDecls: number[] = [...allSkipDecls]
			const bRowOff = b * numKinds
			for (let c = 0; c < numKinds; c += 1) {
				if (adjMatrix[bRowOff + c] === 1) {
					const metaC = tokens.parseTokens[c]
					if (metaC !== undefined) followDecls.push(metaC.declIndex)
				}
			}
			const gw = tokens.checkGluing(metaA.declIndex, metaB.declIndex, followDecls)
			if (gw !== null) {
				gluingMatrix[rowOff + b] = 1
				gluingPairs.push({ leftMeta: metaA, rightMeta: metaB, witness: gw.witness })
			}
		}
	}

	let gluingFree = true
	let useIgnoreDirective = allSkipDecls.length > 0
	const universalSepDecls: number[] = []
	const leftSafeSkipDecls: number[] = []
	const rightSafeSkipDecls: number[] = []

	if (gluingPairs.length > 0) {
		if (gluingStrategy === "strict") {
			gluingFree = false
			for (const pair of gluingPairs) {
				problems.push({
					_tag: "TokenGluingUnavoidable",
					left: recoverKind<K>(pair.leftMeta.name),
					right: recoverKind<K>(pair.rightMeta.name),
					witness: pair.witness,
					reason: "strict_mode"
				})
			}
		} else if (gluingStrategy === "allow-unsafe") {
			gluingFree = false
			for (const pair of gluingPairs) {
				warnings.push({
					_tag: "UnsafeGluing",
					left: recoverKind<K>(pair.leftMeta.name),
					right: recoverKind<K>(pair.rightMeta.name),
					witness: pair.witness
				})
			}
		} else {
			// "auto-separate": check Universal Separator Theorem
			if (allSkipDecls.length === 0) {
				gluingFree = false
				useIgnoreDirective = false
				for (const pair of gluingPairs) {
					problems.push({
						_tag: "TokenGluingUnavoidable",
						left: recoverKind<K>(pair.leftMeta.name),
						right: recoverKind<K>(pair.rightMeta.name),
						witness: pair.witness,
						reason: "no_skip_token"
					})
				}
			} else {
				const shadowedNames = new Set<string>()
				for (const s of tokens.shadowed) {
					shadowedNames.add(s.kind)
				}

				for (let si = 0; si < tokens.skipTokens.length; si += 1) {
					const skip = tokens.skipTokens[si]
					if (skip === undefined) continue
					if (shadowedNames.has(skip.name)) continue
					let leftSafe = true
					let rightSafe = true
					for (let pi = 0; pi < gluingPairs.length; pi += 1) {
						const pair = gluingPairs[pi]
						if (pair === undefined) continue
						if (tokens.checkGluing(pair.leftMeta.declIndex, skip.declIndex) !== null) {
							leftSafe = false
						}
						if (tokens.checkGluing(skip.declIndex, pair.rightMeta.declIndex) !== null) {
							rightSafe = false
						}
						if (!leftSafe && !rightSafe) break
					}
					if (leftSafe) leftSafeSkipDecls.push(skip.declIndex)
					if (rightSafe) rightSafeSkipDecls.push(skip.declIndex)
					if (leftSafe && rightSafe) {
						universalSepDecls.push(skip.declIndex)
					}
				}

				if (universalSepDecls.length > 0) {
					gluingFree = true
					useIgnoreDirective = false
					for (const pair of gluingPairs) {
						warnings.push({
							_tag: "GluingSeparatorInserted",
							left: recoverKind<K>(pair.leftMeta.name),
							right: recoverKind<K>(pair.rightMeta.name),
							witness: pair.witness
						})
					}
				} else {
					gluingFree = false
					useIgnoreDirective = false
					for (const pair of gluingPairs) {
						problems.push({
							_tag: "TokenGluingUnavoidable",
							left: recoverKind<K>(pair.leftMeta.name),
							right: recoverKind<K>(pair.rightMeta.name),
							witness: pair.witness,
							reason: "skip_not_universal"
						})
					}
				}
			}
		}
	}

	// ---- Theorem 3: 1-Byte Non-Backtracking Rollback Freedom ----
	let rollbackFree = true
	if (dialect !== "hadal") {
		const reportedRollback = new Set<string>()
		for (let a = 0; a < numKinds; a += 1) {
			const metaA = tokens.parseTokens[a]
			if (metaA === undefined) continue
			const rowOff = a * numKinds
			for (let b = 0; b < numKinds; b += 1) {
				if (adjMatrix[rowOff + b] === 0) continue
				// If explicit `ws_req` already separates (a, b), `a` is never directly followed by `b`.
				if (gluingFree && !useIgnoreDirective && gluingMatrix[rowOff + b] === 1) continue
				const metaB = tokens.parseTokens[b]
				if (metaB === undefined) continue
				for (let ei = 0; ei < expectedSets.length; ei += 1) {
					const expectedDecls = expectedSets[ei]
					if (expectedDecls === undefined || !expectedDecls.includes(metaA.declIndex)) continue
					const rw = tokens.checkRollbackHazard(metaA.declIndex, metaB.declIndex, expectedDecls)
					if (rw === null) continue
					const dedupKey = `${metaA.name}\0${metaB.name}\0${rw.trapToken}`
					if (reportedRollback.has(dedupKey)) continue
					reportedRollback.add(dedupKey)
					rollbackFree = false
					if (rollbackStrategy === "strict") {
						problems.push({
							_tag: "RollbackHazardError",
							left: recoverKind<K>(metaA.name),
							right: recoverKind<K>(metaB.name),
							trapToken: recoverKind<K>(rw.trapToken),
							witness: rw.witness
						})
					} else {
						warnings.push({
							_tag: "RollbackHazard",
							left: recoverKind<K>(metaA.name),
							right: recoverKind<K>(metaB.name),
							trapToken: recoverKind<K>(rw.trapToken),
							witness: rw.witness
						})
					}
				}
			}
		}
	}

	return {
		problems,
		warnings,
		priorityExact,
		gluingFree,
		rollbackFree,
		useIgnoreDirective,
		emittedDeclIndices,
		subtractDecls,
		gluingMatrix,
		universalSepDecls,
		leftSafeSkipDecls,
		rightSafeSkipDecls,
		allSkipDecls
	}
}
