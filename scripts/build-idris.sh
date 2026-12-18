#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
set -euo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd -- "${SCRIPT_DIR}/.." && pwd)"
IDRIS_LLVM_ROOT="${IDRIS_LLVM_ROOT:-/Users/bjorn/Documents/idris-llvm}"

PREFIX_DIR="${REPO_ROOT}/.build/prefix"
RUNTIME_DIR="${REPO_ROOT}/.build/runtime"
BUILD_DIR="${REPO_ROOT}/.build"
BENCH_DIR="${BUILD_DIR}/bench"
WASM_OUT="${REPO_ROOT}/src/wasm/Kernel.idr.wasm"
SHA_OUT="${REPO_ROOT}/src/wasm/Kernel.idr.sha256"

UPSTREAM_IDRIS2="${IDRIS_LLVM_ROOT}/.toolchain/idris2/bin/idris2"
FRONT="${IDRIS_LLVM_ROOT}/compiler/front/build/exec/idris-llvm-front"
UOP="${IDRIS_LLVM_ROOT}/compiler/uop/build/exec/idris-llvm"
export PATH="${IDRIS_LLVM_ROOT}/.toolchain/chez/bin:${PATH}"
export IDRIS_LLVM_ROOT
export IDRIS_LLVM_RUNTIME_DIR="${RUNTIME_DIR}"

MODE="${1:-all}"

build_upstream() {
  echo "[build-idris] Building idris/typecomb.ipkg with upstream stock Idris 2 (--total -Werror)..."
  (cd "${REPO_ROOT}/idris" && rm -rf build && "${UPSTREAM_IDRIS2}" --build typecomb.ipkg)
}

build_pkg() {
  echo "[build-idris] Installing idris/typecomb.ipkg into ${PREFIX_DIR} with idris-llvm-front (--total -Werror)..."
  mkdir -p "${PREFIX_DIR}" "${BUILD_DIR}"
  rm -rf "${REPO_ROOT}/idris/build"
  "${FRONT}" \
    --install-pkg "${REPO_ROOT}/idris/typecomb.ipkg" \
    --prefix "${PREFIX_DIR}"
}

build_wasm() {
  echo "[build-idris] Compiling freestanding Wasm64+SIMD128 Typecomb.Wasm.Kernel..."
  mkdir -p "${BUILD_DIR}" "$(dirname -- "${WASM_OUT}")"
  "${FRONT}" \
    --library --target wasm64-unknown-unknown --total \
    --source-dir "${REPO_ROOT}/idris/wasm" \
    -p typecomb -p idris-linear -p idris-array \
    --prefix "${PREFIX_DIR}" \
    "${REPO_ROOT}/idris/wasm/Typecomb/Wasm/Kernel.idr" \
    -o "${BUILD_DIR}/Kernel.uir"

  "${UOP}" \
    --target=wasm64-unknown-unknown \
    "${BUILD_DIR}/Kernel.uir" \
    -o "${WASM_OUT}"

  node --input-type=module -e '
    import assert from "node:assert/strict";
    import { createHash } from "node:crypto";
    import { readFileSync, writeFileSync } from "node:fs";
    import { section, parseSection } from "'"${IDRIS_LLVM_ROOT}"'/packages/idris2ts/dist/contract.js";

    const wasmBytes = readFileSync("'"${WASM_OUT}"'");
    const mod = new WebAssembly.Module(wasmBytes);
    assert.equal(WebAssembly.Module.imports(mod).length, 0, "Kernel.idr.wasm must have zero Wasm imports");
    const sec = section(mod);
    const contract = parseSection(sec);
    const digest = createHash("sha256").update(new Uint8Array(sec)).digest("hex");
    writeFileSync("'"${SHA_OUT}"'", digest + "\n", "utf8");
    console.log(`[build-idris] Kernel.idr.wasm: ${wasmBytes.byteLength} bytes, 0 imports, ${contract.operations.length} ops, IDRC SHA-256=${digest}`);
  '
}

run_tests() {
  echo "[build-idris] Building and running Hygiene.idr..."
  "${FRONT}" \
    --total \
    -p typecomb \
    --prefix "${PREFIX_DIR}" \
    "${REPO_ROOT}/idris/test/Hygiene.idr" \
    -o "${BUILD_DIR}/Hygiene.uir"
  "${UOP}" \
    "${BUILD_DIR}/Hygiene.uir" \
    -o "${BUILD_DIR}/hygiene"
  (cd "${REPO_ROOT}" && "${BUILD_DIR}/hygiene")

  echo "[build-idris] Building and running HadalParity.idr..."
  "${FRONT}" \
    --total \
    -p typecomb \
    --prefix "${PREFIX_DIR}" \
    "${REPO_ROOT}/idris/test/HadalParity.idr" \
    -o "${BUILD_DIR}/HadalParity.uir"
  "${UOP}" \
    "${BUILD_DIR}/HadalParity.uir" \
    -o "${BUILD_DIR}/hadal-parity"
  (cd "${REPO_ROOT}" && "${BUILD_DIR}/hadal-parity")
}

run_bench() {
  echo "[build-idris] Baking JSON + Expr evaluators via Typecomb.Compile.Bake..."
  mkdir -p "${BENCH_DIR}"
  "${FRONT}" \
    --total \
    -p typecomb \
    --prefix "${PREFIX_DIR}" \
    "${REPO_ROOT}/idris/examples/BakeJsonBench.idr" \
    -o "${BUILD_DIR}/BakeJsonBench.uir"
  "${UOP}" \
    "${BUILD_DIR}/BakeJsonBench.uir" \
    -o "${BUILD_DIR}/bake-json-bench"
  "${BUILD_DIR}/bake-json-bench" "${BENCH_DIR}"

  echo "[build-idris] Verifying generated BakedJsonEval.idr & BakedExprEval.idr on upstream Idris 2 (--total -Werror)..."
  (cd "${BENCH_DIR}" && "${UPSTREAM_IDRIS2}" --total -Werror --check BakedJsonEval.idr && "${UPSTREAM_IDRIS2}" --total -Werror --check BakedExprEval.idr)

  echo "[build-idris] Compiling native ARM64 JsonBench (release + --checked)..."
  cp "${REPO_ROOT}/idris/examples/JsonBench.idr" "${BENCH_DIR}/JsonBench.idr"
  "${FRONT}" \
    --total \
    --source-dir "${BENCH_DIR}" \
    -p typecomb \
    --prefix "${PREFIX_DIR}" \
    "${BENCH_DIR}/JsonBench.idr" \
    -o "${BUILD_DIR}/JsonBench.uir"
  "${UOP}" \
    "${BUILD_DIR}/JsonBench.uir" \
    -o "${BUILD_DIR}/json-bench"
  "${UOP}" \
    --checked \
    "${BUILD_DIR}/JsonBench.uir" \
    -o "${BUILD_DIR}/json-bench-checked"

  if [[ -f /tmp/tc_baselines/lines.txt ]]; then
    echo "[build-idris] Verifying --checked zero-leak/zero-UAF run on /tmp/tc_baselines/lines.txt..."
    "${BUILD_DIR}/json-bench-checked" /tmp/tc_baselines/lines.txt
    echo "[build-idris] Timing 5 runs of native release json-bench on /tmp/tc_baselines/lines.txt..."
    python3 -c '
import subprocess, time
times = []
out = ""
for _ in range(5):
    t0 = time.perf_counter()
    res = subprocess.run(["'"${BUILD_DIR}"'/json-bench", "/tmp/tc_baselines/lines.txt"], capture_output=True, text=True, check=True)
    times.append((time.perf_counter() - t0) * 1000.0)
    out = res.stdout.strip()
print(out)
print(f"native json-bench (5 runs ms): {[round(t, 2) for t in times]} | min={min(times):.2f} ms | median={sorted(times)[2]:.2f} ms")
'
  else
    echo "[build-idris] /tmp/tc_baselines/lines.txt not present; built ${BUILD_DIR}/json-bench cleanly."
  fi
}

case "${MODE}" in
  upstream) build_upstream ;;
  pkg)      build_pkg ;;
  wasm)     build_wasm ;;
  test)     run_tests ;;
  bench)    run_bench ;;
  all)
    build_upstream
    build_pkg
    build_wasm
    run_tests
    run_bench
    ;;
  *)
    echo "usage: $0 [all|upstream|pkg|wasm|test|bench]" >&2
    exit 2
    ;;
esac
