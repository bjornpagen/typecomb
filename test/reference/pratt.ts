/**
 * Independent reference Pratt / precedence-climbing parser for random operator tables (`T-PREC-PRATT`).
 * Supports prefix, postfix, and infix operators with left / right / nonAssoc associativity and
 * numeric precedence levels, matching SPEC §6.3 bitset-automaton semantics.
 */

export type RefOpShape = "prefix" | "postfix" | "infix"
export type RefAssoc = "left" | "right" | "nonAssoc"

export interface RefOpSpec {
	readonly kind: string
	readonly shape: RefOpShape
	readonly level: number
	readonly assoc: RefAssoc
}

export interface RefExprAst {
	readonly sexp: string
	/** All open right-corner levels along the right spine (for deep conflict & nonAssoc checking). */
	readonly openRightLevels: readonly number[]
	/** Postfix level if root is a postfix operator, else null. */
	readonly topPostfixLevel: number | null
}

/**
 * Parses `tokens` (a sequence of token kind strings: `"Num"`, `"LParen"`, `"RParen"`, and operator kinds)
 * using the operator table `ops`. Returns canonical S-expression string or `null` if rejected.
 */
export function referencePrattParse(
	ops: readonly RefOpSpec[],
	tokens: readonly string[]
): string | null {
	const prefixMap = new Map<string, RefOpSpec>()
	const ledMap = new Map<string, RefOpSpec>()
	for (const op of ops) {
		if (op.shape === "prefix") {
			prefixMap.set(op.kind, op)
		} else {
			ledMap.set(op.kind, op)
		}
	}

	let pos = 0

	function parseExpr(
		forbidLeft: ReadonlySet<number>,
		forbidPrefix: ReadonlySet<number>
	): RefExprAst | null {
		if (pos >= tokens.length) return null
		const tok = tokens[pos]!

		let lhs: RefExprAst
		if (tok === "Num") {
			pos += 1
			lhs = { sexp: "n", openRightLevels: [], topPostfixLevel: null }
		} else if (tok === "LParen") {
			pos += 1
			const inner = parseExpr(new Set(), new Set())
			if (inner === null || tokens[pos] !== "RParen") return null
			pos += 1
			lhs = { sexp: `(${inner.sexp})`, openRightLevels: [], topPostfixLevel: null }
		} else {
			const pre = prefixMap.get(tok)
			if (pre === undefined) return null
			if (forbidPrefix.has(pre.level)) return null
			pos += 1
			// Right corner transition of prefix operator:
			// lMask = looser(level) U (assoc !== "right" ? {level} : {})
			// noPrefixMask = (assoc === "nonAssoc" ? {level} : {})
			const nextForbidLeft = new Set<number>()
			for (const o of ops) {
				if (o.level < pre.level) nextForbidLeft.add(o.level)
			}
			if (pre.assoc !== "right") nextForbidLeft.add(pre.level)
			const nextForbidPrefix = new Set<number>()
			if (pre.assoc === "nonAssoc") nextForbidPrefix.add(pre.level)

			const rhs = parseExpr(nextForbidLeft, nextForbidPrefix)
			if (rhs === null) return null
			lhs = {
				sexp: `(${pre.kind} ${rhs.sexp})`,
				openRightLevels: [pre.level, ...rhs.openRightLevels],
				topPostfixLevel: null
			}
		}

		while (pos < tokens.length) {
			const nextTok = tokens[pos]!
			const op = ledMap.get(nextTok)
			if (op === undefined) break
			if (forbidLeft.has(op.level)) break

			// Check left-corner transition of `op`:
			// rMask = looser(op.level) U (op.assoc !== "left" ? {op.level} : {})
			// noPostfixMask = (op.shape === "postfix" && op.assoc === "nonAssoc") ? {op.level} : {}
			let leftConflict = false
			for (const rl of lhs.openRightLevels) {
				if (rl < op.level || (rl === op.level && op.assoc !== "left")) {
					leftConflict = true
					break
				}
			}
			if (
				!leftConflict &&
				op.shape === "postfix" &&
				op.assoc === "nonAssoc" &&
				lhs.topPostfixLevel === op.level
			) {
				leftConflict = true
			}
			if (leftConflict) break

			pos += 1
			if (op.shape === "postfix") {
				lhs = {
					sexp: `(${lhs.sexp} ${op.kind})`,
					openRightLevels: [],
					topPostfixLevel: op.level
				}
			} else {
				const nextForbidLeft = new Set<number>()
				for (const o of ops) {
					if (o.level < op.level) nextForbidLeft.add(o.level)
				}
				if (op.assoc !== "right") nextForbidLeft.add(op.level)

				const rhs = parseExpr(nextForbidLeft, new Set())
				if (rhs === null) return null
				lhs = {
					sexp: `(${op.kind} ${lhs.sexp} ${rhs.sexp})`,
					openRightLevels: [op.level, ...rhs.openRightLevels],
					topPostfixLevel: null
				}
			}
		}

		return lhs
	}

	const ast = parseExpr(new Set(), new Set())
	if (ast === null || pos !== tokens.length) return null
	return ast.sexp
}
