// Internal test/instrumentation hooks — NEVER exported from `src/index.ts`.

export interface ParseCounters {
	descriptors: number
	gssNodes: number
	gssEdges: number
	sppfNodes: number
	packedAlts: number
	dfaSteps: number
}

export interface TestingConfig {
	enableLeo: boolean
	enableFastPath: boolean
	enableOptimize: boolean
	debugAssertDedup: boolean
	counters: ParseCounters | null
}

export function createCounters(): ParseCounters {
	return {
		descriptors: 0,
		gssNodes: 0,
		gssEdges: 0,
		sppfNodes: 0,
		packedAlts: 0,
		dfaSteps: 0
	}
}

export const TESTING_CONFIG: TestingConfig = {
	enableLeo: true,
	enableFastPath: true,
	enableOptimize: true,
	debugAssertDedup: false,
	counters: null
}
