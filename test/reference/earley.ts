import type { BranchId, CompiledIR, KindId, RuleStateId } from "../../src/compile/ir.ts"

function childRsOf(
	ir: CompiledIR,
	callerRs: RuleStateId,
	childRule: number,
	site: number
): RuleStateId {
	const localState = ir.rsLocalState[callerRs] ?? 0
	const childLocal = site < 0 ? 0 : (ir.transitions[site]?.[localState] ?? 0)
	return (ir.ruleStateOffset[childRule] ?? 0) + childLocal
}

interface EarleyItem {
	readonly rs: RuleStateId
	readonly branch: BranchId
	readonly dot: number
	readonly origin: number
}

function runEarleyChart(
	ir: CompiledIR,
	entry: string,
	kindIds: readonly KindId[]
): {
	readonly entryRs: RuleStateId
	readonly chart: readonly (readonly EarleyItem[])[]
} {
	const entryRule = ir.userRuleIds.get(entry)
	if (entryRule === undefined) {
		throw new Error(`Unknown entry rule "${entry}"`)
	}
	const entryRs = ir.ruleStateOffset[entryRule] ?? 0
	const n = kindIds.length

	const chart: EarleyItem[][] = Array.from({ length: n + 1 }, () => [])
	const seen: Set<string>[] = Array.from({ length: n + 1 }, () => new Set<string>())

	function addItem(
		col: number,
		rs: RuleStateId,
		branch: BranchId,
		dot: number,
		origin: number
	): void {
		const key = `${rs}:${branch}:${dot}:${origin}`
		const s = seen[col]!
		if (s.has(key)) return
		s.add(key)
		chart[col]!.push({ rs, branch, dot, origin })
	}

	for (const bid of ir.admitted[entryRs] ?? []) {
		addItem(0, entryRs, bid, 0, 0)
	}

	for (let col = 0; col <= n; col += 1) {
		const items = chart[col]!
		const completedHere = new Map<string, boolean>()
		let idx = 0

		while (idx < items.length) {
			const it = items[idx++]!
			const b = ir.branches[it.branch]!
			if (it.dot === b.items.length) {
				// Complete
				const compKey = `${it.rs}:${it.origin}`
				if (!completedHere.has(compKey)) {
					completedHere.set(compKey, true)
					const originItems = chart[it.origin]!
					for (let j = 0; j < originItems.length; j += 1) {
						const waiting = originItems[j]!
						const wb = ir.branches[waiting.branch]!
						if (waiting.dot >= wb.items.length) continue
						const sym = wb.items[waiting.dot]!
						if (sym.tag !== "Ref") continue
						const targetRs = childRsOf(ir, waiting.rs, sym.rule, sym.site)
						if (targetRs === it.rs) {
							addItem(col, waiting.rs, waiting.branch, waiting.dot + 1, waiting.origin)
						}
					}
				}
			} else {
				const sym = b.items[it.dot]!
				if (sym.tag === "Tok") {
					// Scan
					if (col < n && kindIds[col] === sym.kind) {
						addItem(col + 1, it.rs, it.branch, it.dot + 1, it.origin)
					}
				} else {
					// Predict
					const childRs = childRsOf(ir, it.rs, sym.rule, sym.site)
					for (const bid of ir.admitted[childRs] ?? []) {
						addItem(col, childRs, bid, 0, col)
					}
					// Aycock-Horspool nullable advancement if childRs already completed empty at `col`
					if (completedHere.has(`${childRs}:${col}`)) {
						addItem(col, it.rs, it.branch, it.dot + 1, it.origin)
					}
				}
			}
		}
	}

	return { entryRs, chart }
}

/** Independent textbook Earley recognizer over `CompiledIR`. */
export function earleyRecognize(
	ir: CompiledIR,
	entry: string,
	kindIds: readonly KindId[]
): boolean {
	const { entryRs, chart } = runEarleyChart(ir, entry, kindIds)
	const finalCol = chart[kindIds.length]!
	for (const it of finalCol) {
		if (it.rs === entryRs && it.origin === 0) {
			const b = ir.branches[it.branch]!
			if (it.dot === b.items.length) return true
		}
	}
	return false
}

/**
 * Independent oracle for exact expected raw token kinds + EOF after `prefixKindIds` (G6).
 * Sound because `compile()` enforces productivity of every reachable `RuleStateId` (§5.2.6).
 */
export function earleyExpectedKinds(
	ir: CompiledIR,
	entry: string,
	prefixKindIds: readonly KindId[]
): { readonly kinds: readonly KindId[]; readonly canEnd: boolean; readonly alive: boolean } {
	const { entryRs, chart } = runEarleyChart(ir, entry, prefixKindIds)
	const col = chart[prefixKindIds.length]!
	const kindSet = new Set<KindId>()
	let canEnd = false

	for (const it of col) {
		const b = ir.branches[it.branch]!
		if (it.dot < b.items.length) {
			const sym = b.items[it.dot]!
			if (sym.tag === "Tok") {
				kindSet.add(sym.kind)
			}
		} else if (it.rs === entryRs && it.origin === 0) {
			canEnd = true
		}
	}

	const kinds = [...kindSet].toSorted((a, b) => a - b)
	return { kinds, canEnd, alive: kinds.length > 0 || canEnd }
}

function satAdd(a: number, b: number, cap: number): number {
	const s = a + b
	return s >= cap ? cap : s
}

function satMul(a: number, b: number, cap: number): number {
	if (a === 0 || b === 0) return 0
	const p = a * b
	return p >= cap ? cap : p
}

/**
 * Independent memoized derivation counter over `CompiledIR` (saturating at `cap`, default 1,000,000).
 * Completely independent of GLL, SPPF binarization, and Leo.
 */
export function earleyCountDerivations(
	ir: CompiledIR,
	entry: string,
	kindIds: readonly KindId[],
	cap = 1_000_000
): number {
	const entryRule = ir.userRuleIds.get(entry)
	if (entryRule === undefined) {
		throw new Error(`Unknown entry rule "${entry}"`)
	}
	const entryRs = ir.ruleStateOffset[entryRule] ?? 0
	const n = kindIds.length

	const ruleMemo = new Map<string, number>()
	const branchMemo = new Map<string, number>()

	function countRule(rs: RuleStateId, i: number, j: number): number {
		const key = `${rs}:${i}:${j}`
		const cached = ruleMemo.get(key)
		if (cached !== undefined) return cached
		// Guard against unexpected cycles (compiled IR is acyclic so this only guards invalid calls)
		ruleMemo.set(key, 0)
		let total = 0
		for (const bid of ir.admitted[rs] ?? []) {
			total = satAdd(total, countBranch(rs, bid, 0, i, j), cap)
			if (total >= cap) break
		}
		ruleMemo.set(key, total)
		return total
	}

	function countBranch(rs: RuleStateId, bid: BranchId, dot: number, i: number, j: number): number {
		const b = ir.branches[bid]!
		if (dot === b.items.length) {
			return i === j ? 1 : 0
		}
		const key = `${rs}:${bid}:${dot}:${i}:${j}`
		const cached = branchMemo.get(key)
		if (cached !== undefined) return cached

		const sym = b.items[dot]!
		let total = 0
		if (sym.tag === "Tok") {
			if (i < j && kindIds[i] === sym.kind) {
				total = countBranch(rs, bid, dot + 1, i + 1, j)
			}
		} else {
			const childRs = childRsOf(ir, rs, sym.rule, sym.site)
			for (let mid = i; mid <= j; mid += 1) {
				const leftCount = countRule(childRs, i, mid)
				if (leftCount === 0) continue
				const rightCount = countBranch(rs, bid, dot + 1, mid, j)
				if (rightCount === 0) continue
				total = satAdd(total, satMul(leftCount, rightCount, cap), cap)
				if (total >= cap) break
			}
		}
		branchMemo.set(key, total)
		return total
	}

	return countRule(entryRs, 0, n)
}
