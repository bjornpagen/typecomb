import type { CompiledIR, KindId, RuleStateId } from "../../src/compile/ir.ts"
import type { Token } from "../../src/errors.ts"
import { createToken } from "../../src/lex/utf8.ts"

class SeededRng {
	private state: number
	constructor(seed: number) {
		this.state = seed >>> 0 || 0x12345678
	}
	nextU32(): number {
		let x = this.state
		x = (x ^ (x << 13)) >>> 0
		x = (x ^ (x >>> 17)) >>> 0
		x = (x ^ (x << 5)) >>> 0
		this.state = x
		return x
	}
	nextInt(bound: number): number {
		return bound <= 1 ? 0 : this.nextU32() % bound
	}
}

/** Creates synthetic `Token` array from token kind names (1 byte per token). */
export function makeTokensFromKinds<K extends string>(kinds: readonly K[]): readonly Token<K>[] {
	const enc = new TextEncoder()
	let offset = 0
	const out: Token<K>[] = []
	for (const k of kinds) {
		const text = k.length === 1 ? k : k
		const bytes = enc.encode(text)
		out.push(createToken(k, { start: offset, end: offset + bytes.length }, "source", bytes))
		offset += bytes.length + 1
	}
	return out
}

export function kindIdsOf<K extends string>(
	ir: CompiledIR,
	kinds: readonly K[]
): readonly KindId[] {
	return kinds.map((k) => ir.tokens.kindToId.get(k) ?? -1)
}

export function kindsFromIds(ir: CompiledIR, ids: readonly KindId[]): readonly string[] {
	return ids.map((id) => ir.tokens.parseTokens[id]?.name ?? "")
}

/**
 * Deterministically samples valid token-kind sequences derived from `(entry, 0)` up to `maxLen`,
 * plus mutated/corrupted variants to exercise both valid parses and syntax errors!
 */
export function sampleGrammarInputs(
	ir: CompiledIR,
	entry: string,
	seed: number,
	count = 12,
	maxLen = 10
): readonly (readonly KindId[])[] {
	const entryRule = ir.userRuleIds.get(entry)
	if (entryRule === undefined) return []
	const entryRs = ir.ruleStateOffset[entryRule] ?? 0
	const rng = new SeededRng(seed)
	const results: (readonly KindId[])[] = []
	const seen = new Set<string>()

	function pushSeq(seq: readonly KindId[]): void {
		const k = seq.join(",")
		if (!seen.has(k)) {
			seen.add(k)
			results.push(seq)
		}
	}

	// Always include empty input
	pushSeq([])

	for (let attempt = 0; attempt < count * 3 && results.length < count; attempt += 1) {
		const syms: (
			| { readonly t: "tok"; readonly k: KindId }
			| { readonly t: "rs"; readonly rs: RuleStateId }
		)[] = [{ t: "rs", rs: entryRs }]
		let steps = 0
		const targetSteps = 2 + rng.nextInt(Math.max(2, maxLen))
		while (steps < maxLen * 4) {
			const refIdxs: number[] = []
			for (let i = 0; i < syms.length; i += 1) {
				if (syms[i]?.t === "rs") refIdxs.push(i)
			}
			if (refIdxs.length === 0) break
			steps += 1
			const idx = refIdxs[rng.nextInt(refIdxs.length)]!
			const rs = (syms[idx] as { readonly t: "rs"; readonly rs: RuleStateId }).rs
			const localState = ir.rsLocalState[rs] ?? 0
			const adm = ir.admitted[rs] ?? []
			if (adm.length === 0) break

			const bid =
				steps >= targetSteps || syms.length >= maxLen
					? (ir.repair.minRuleBranch[rs] ?? adm[0]!)
					: adm[rng.nextInt(adm.length)]!
			const b = ir.branches[bid]!
			const repl: typeof syms = []
			for (const item of b.items) {
				if (item.tag === "Tok") {
					repl.push({ t: "tok", k: item.kind })
				} else {
					const cs = item.site < 0 ? 0 : (ir.transitions[item.site]?.[localState] ?? 0)
					repl.push({ t: "rs", rs: (ir.ruleStateOffset[item.rule] ?? 0) + cs })
				}
			}
			syms.splice(idx, 1, ...repl)
			if (syms.length > maxLen * 2) break
		}

		if (syms.every((s) => s.t === "tok") && syms.length <= maxLen) {
			const valid = syms.map((s) => (s as { readonly t: "tok"; readonly k: KindId }).k)
			pushSeq(valid)

			// Also emit one mutated variant (truncate, replace, or append random token)
			if (ir.numKinds > 0 && results.length < count) {
				const mut = [...valid]
				const mode = rng.nextInt(3)
				if (mode === 0 && mut.length > 0) {
					mut[rng.nextInt(mut.length)] = rng.nextInt(ir.numKinds)
				} else if (mode === 1 && mut.length > 0) {
					mut.pop()
				} else {
					mut.push(rng.nextInt(ir.numKinds))
				}
				pushSeq(mut)
			}
		}
	}

	return results
}

/** Generates random token-kind sequences of length `0 .. maxLen` over `0 .. numKinds - 1`. */
export function sampleRandomTokenSeqs(
	numKinds: number,
	seed: number,
	count: number,
	maxLen: number
): readonly (readonly KindId[])[] {
	const rng = new SeededRng(seed)
	const out: (readonly KindId[])[] = []
	for (let i = 0; i < count; i += 1) {
		const len = rng.nextInt(maxLen + 1)
		const seq: KindId[] = []
		for (let j = 0; j < len; j += 1) {
			seq.push(rng.nextInt(numKinds))
		}
		out.push(seq)
	}
	return out
}
