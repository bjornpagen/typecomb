import { defineConfig } from "oxlint"

export default defineConfig({
	plugins: ["typescript", "unicorn", "oxc"],
	categories: {
		correctness: "error",
		suspicious: "error"
	},
	rules: {
		"typescript/no-explicit-any": "error",
		"typescript/no-non-null-assertion": "error",
		"typescript/consistent-type-assertions": ["error", { assertionStyle: "never" }],
		"typescript/consistent-type-imports": "error",
		"no-eval": "error",
		"no-new-func": "error",
		"no-console": "off",
		"no-underscore-dangle": "off"
	},
	overrides: [
		{
			files: ["src/internal/erased.ts"],
			rules: {
				"typescript/consistent-type-assertions": "off"
			}
		},
		{
			files: ["test/**/*.ts", "bench/**/*.ts", "scripts/**/*.ts"],
			rules: {
				"typescript/consistent-type-assertions": "off",
				"typescript/no-non-null-assertion": "off"
			}
		}
	],
	ignorePatterns: ["dist/**", "node_modules/**", "src/lex/unicode-tables.ts"]
})
