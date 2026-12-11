import { GrammarError, type GrammarProblem } from "../errors.ts"
import { getGrammarDef, type Grammar } from "../grammar.ts"
import { analyzeGrammar, computeDefaultWarnings } from "./analyze.ts"
import { buildFastTables, certifyEntryDeterministic } from "./certify.ts"
import { specializeFollowStates } from "./follow-state.ts"
import {
	type CompiledIR,
	type CompileOptions,
	type DeterministicCertificate,
	evalBuild,
	type ExecutionTier
} from "./ir.ts"
import { lowerGrammar } from "./lower.ts"
import { optimizeIR } from "./optimize.ts"
import { compilePrecedence } from "./precedence.ts"
import { computeRepairTables } from "./repair-tables.ts"

export {
	certifyEntryDeterministic,
	evalBuild,
	type CompiledIR,
	type CompileOptions,
	type DeterministicCertificate,
	type ExecutionTier
}

function throwIfProblems(problems: readonly GrammarProblem[]): void {
	const first = problems[0]
	if (first !== undefined) {
		throw new GrammarError([first, ...problems.slice(1)])
	}
}

export function buildCompiledIR<K extends string, Rules, SK extends string = string>(
	g: Grammar<K, Rules, SK>,
	options?: CompileOptions
): CompiledIR {
	const def = getGrammarDef(g)
	const allProblems: GrammarProblem[] = []

	// Early option check so InvalidMaxCandidates is reported alongside any lowering/precedence errors.
	const optMaxCandidates = options?.maxCandidates
	const optionInvalid =
		optMaxCandidates !== undefined && (!Number.isInteger(optMaxCandidates) || optMaxCandidates < 2)

	// 1. Lowering (§4.3)
	const lowered = lowerGrammar(def)
	for (const p of lowered.problems) allProblems.push(p)

	if (lowered.hasFatalRefErrors) {
		if (optionInvalid && optMaxCandidates !== undefined) {
			allProblems.push({ _tag: "InvalidMaxCandidates", value: optMaxCandidates })
		}
		throwIfProblems(allProblems)
	}

	// 2. Semantics-preserving IR optimization (§4.4)
	const optimized = optimizeIR(lowered.ir, def)

	// 3. Precedence DAG, cliques, indexed exclusions (§6.1-§6.3)
	const prec = compilePrecedence(optimized, def)
	for (const p of prec.problems) allProblems.push(p)

	if (prec.problems.length > 0) {
		if (optionInvalid && optMaxCandidates !== undefined) {
			allProblems.push({ _tag: "InvalidMaxCandidates", value: optMaxCandidates })
		}
		throwIfProblems(allProblems)
	}

	// 4. Finite-state `notFollowedBy` specialization (§6.4)
	const spec = specializeFollowStates(optimized, prec)
	for (const p of spec.problems) allProblems.push(p)

	// 5. Static analysis: nullable, Tarjan SCC cycles, productivity, limits (§5.2)
	const analysis = analyzeGrammar(spec, options)
	for (const p of analysis.problems) allProblems.push(p)

	throwIfProblems(allProblems)

	// 6. Knuth shortest-derivation repair tables (§5.3)
	const repair = computeRepairTables(spec, def.tokens)

	// 7. FIRST/FOLLOW bitsets, predictBranches, LL1/Pratt tables (§5.4)
	const fast = buildFastTables(spec, def.tokens, analysis.nullable, analysis.enableFastPath)

	// 8. Default O(|G|) static warnings (§5.5)
	const warnings = computeDefaultWarnings(
		spec,
		def.tokens,
		analysis.reachable,
		analysis.nullable,
		fast.firstRule,
		fast.lastRule,
		fast.bitsetWords
	)

	const numKinds = def.tokens.parseTokens.length

	return {
		tokens: def.tokens,
		numKinds,
		eofKind: numKinds,
		rules: spec.rules,
		branches: spec.branches,
		userRuleIds: spec.userRuleIds,
		userRuleNames: spec.userRuleNames,
		sourceRules: optimized.sourceRules,
		jsonRootSchemas: optimized.jsonRootSchemas,
		slotCount: spec.slotCount,
		slotBranch: spec.slotBranch,
		slotRule: spec.slotRule,
		slotDot: spec.slotDot,
		slotItem: spec.slotItem,
		slotSite: spec.slotSite,
		slotMapFn: spec.slotMapFn,
		isEnd: spec.isEnd,
		ruleStateCount: spec.ruleStateCount,
		ruleStateOffset: spec.ruleStateOffset,
		totalRuleStates: spec.totalRuleStates,
		rsRule: spec.rsRule,
		rsLocalState: spec.rsLocalState,
		rsLabel: spec.rsLabel,
		slotStateOffset: spec.slotStateOffset,
		totalSlotStates: spec.totalSlotStates,
		transitions: spec.transitions,
		admitted: spec.admitted,
		rulePrecMeta: spec.rulePrecMeta,
		nullable: analysis.nullable,
		leoAllowed: analysis.leoAllowed,
		repair,
		fast,
		warnings,
		maxCandidates: analysis.maxCandidates,
		enableFastPath: analysis.enableFastPath,
		diagnoseHooks: def.diagnose
	}
}
