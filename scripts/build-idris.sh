#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
set -euo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd -- "${SCRIPT_DIR}/.." && pwd)"
IDRIS_LLVM_ROOT="${IDRIS_LLVM_ROOT:-/Users/bjorn/Documents/idris-llvm}"

PREFIX_DIR="${REPO_ROOT}/.build/prefix"
BUILD_DIR="${REPO_ROOT}/.build"
BENCH_DIR="${BUILD_DIR}/bench"
WASM_OUT="${REPO_ROOT}/src/wasm/Kernel.idr.wasm"
SHA_OUT="${REPO_ROOT}/src/wasm/Kernel.idr.sha256"

UPSTREAM_IDRIS2="${IDRIS_LLVM_ROOT}/.toolchain/idris2/bin/idris2"
if [[ -z "${UNIFIED_COMPILER:-}" ]]; then
  if [[ -x "${IDRIS_LLVM_ROOT}/build/self/native/idris-llvm" ]]; then
    UNIFIED_COMPILER="${IDRIS_LLVM_ROOT}/build/self/native/idris-llvm"
  else
    UNIFIED_COMPILER="${IDRIS_LLVM_ROOT}/build/hosted/current/exec/idris-llvm"
  fi
fi
HOST_PKG_PATH="${IDRIS_LLVM_ROOT}/build/hosted/current/prefix/idris2-0.8.0"
PKG_PATH="${PREFIX_DIR}/idris2-0.8.0"
export PATH="${IDRIS_LLVM_ROOT}/.toolchain/chez/bin:${PATH}"
export IDRIS_LLVM_ROOT
export IDRIS_LLVM_RUNTIME_DIR="${IDRIS_LLVM_RUNTIME_DIR:-${IDRIS_LLVM_ROOT}/build/hosted/current/runtime}"

sync_host_pkgs() {
  mkdir -p "${PKG_PATH}"
  for dep in "${HOST_PKG_PATH}"/*; do
    local base_name
    base_name="$(basename -- "${dep}")"
    if [[ "${base_name}" != typecomb-* ]]; then
      ln -sfn "${dep}" "${PKG_PATH}/${base_name}"
    fi
  done
}

MODE="${1:-all}"

build_upstream() {
  echo "[build-idris] Building idris/typecomb.ipkg with upstream stock Idris 2 (--total -Werror)..."
  (cd "${REPO_ROOT}/idris" && rm -rf build && "${UPSTREAM_IDRIS2}" --build typecomb.ipkg)
  echo "[build-idris] Checking native TCB1 bytes on upstream Idris 2..."
  mkdir -p "${BUILD_DIR}/upstream"
  (cd "${REPO_ROOT}" && "${UPSTREAM_IDRIS2}" --total -Werror \
    --source-dir idris/test --build-dir idris/build --output-dir "${BUILD_DIR}/upstream" \
    -o hadal-parity idris/test/HadalParity.idr && "${BUILD_DIR}/upstream/hadal-parity")
}

build_pkg() {
  echo "[build-idris] Installing idris/typecomb.ipkg into ${PREFIX_DIR} with idris-llvm (--total -Werror)..."
  mkdir -p "${PREFIX_DIR}" "${BUILD_DIR}"
  sync_host_pkgs
  rm -rf "${REPO_ROOT}/idris/build"
  "${UNIFIED_COMPILER}" \
    --install-pkg "${REPO_ROOT}/idris/typecomb.ipkg" \
    --prefix "${PREFIX_DIR}" \
    --package-path "${PKG_PATH}"
}

build_wasm() {
  echo "[build-idris] Compiling freestanding Wasm64+SIMD128 Typecomb.Wasm.Kernel..."
  mkdir -p "${BUILD_DIR}" "$(dirname -- "${WASM_OUT}")"
  sync_host_pkgs
  "${UNIFIED_COMPILER}" \
    --library --target=wasm64-unknown-unknown --total \
    --source-dir "${REPO_ROOT}/idris/wasm" \
    -p typecomb -p idris-linear -p idris-array \
    --prefix "${PREFIX_DIR}" \
    --package-path "${PKG_PATH}" \
    "${REPO_ROOT}/idris/wasm/Typecomb/Wasm/Kernel.idr" \
    -o "${WASM_OUT}"

  node --input-type=module -e '
    import assert from "node:assert/strict";
    import { createHash } from "node:crypto";
    import { readFileSync, writeFileSync } from "node:fs";
    import { extractIdrcSection, parseIdrcSection } from "'"${REPO_ROOT}"'/src/wasm-host.ts";

    const wasmBytes = readFileSync("'"${WASM_OUT}"'");
    const mod = new WebAssembly.Module(wasmBytes);
    assert.equal(WebAssembly.Module.imports(mod).length, 0, "Kernel.idr.wasm must have zero Wasm imports");
    const sec = extractIdrcSection(mod);
    const contract = parseIdrcSection(sec);
    const digest = createHash("sha256").update(new Uint8Array(sec)).digest("hex");
    writeFileSync("'"${SHA_OUT}"'", digest + "\n", "utf8");
    console.log(`[build-idris] Kernel.idr.wasm: ${wasmBytes.byteLength} bytes, 0 imports, ${contract.operations.length} ops, IDRC SHA-256=${digest}`);
  '
}

run_tests() {
  echo "[build-idris] Building and running Hygiene.idr..."
  "${UNIFIED_COMPILER}" \
    --total \
    -p typecomb \
    --prefix "${PREFIX_DIR}" \
    --package-path "${PKG_PATH}" \
    "${REPO_ROOT}/idris/test/Hygiene.idr" \
    -o "${BUILD_DIR}/hygiene"
  (cd "${REPO_ROOT}" && "${BUILD_DIR}/hygiene")

  echo "[build-idris] Building and running HadalParity.idr..."
  "${UNIFIED_COMPILER}" \
    --total \
    -p typecomb \
    --prefix "${PREFIX_DIR}" \
    --package-path "${PKG_PATH}" \
    "${REPO_ROOT}/idris/test/HadalParity.idr" \
    -o "${BUILD_DIR}/hadal-parity"
  (cd "${REPO_ROOT}" && "${BUILD_DIR}/hadal-parity")
}

run_bench() {
  echo "[build-idris] Baking JSON + Expr evaluators via Typecomb.Compile.Bake..."
  mkdir -p "${BENCH_DIR}"
  "${UNIFIED_COMPILER}" \
    --total \
    -p typecomb \
    --prefix "${PREFIX_DIR}" \
    --package-path "${PKG_PATH}" \
    "${REPO_ROOT}/idris/examples/BakeJsonBench.idr" \
    -o "${BUILD_DIR}/bake-json-bench"
  "${BUILD_DIR}/bake-json-bench" "${BENCH_DIR}"

  echo "[build-idris] Verifying generated BakedJsonEval.idr & BakedExprEval.idr on upstream Idris 2 (--total -Werror)..."
  (cd "${BENCH_DIR}" && "${UPSTREAM_IDRIS2}" --total -Werror --check BakedJsonEval.idr && "${UPSTREAM_IDRIS2}" --total -Werror --check BakedExprEval.idr)

  echo "[build-idris] Compiling native ARM64 JsonBench (release + --checked)..."
  cp "${REPO_ROOT}/idris/examples/JsonBench.idr" "${BENCH_DIR}/JsonBench.idr"
  "${UNIFIED_COMPILER}" \
    --total \
    --source-dir "${BENCH_DIR}" \
    -p typecomb \
    --prefix "${PREFIX_DIR}" \
    --package-path "${PKG_PATH}" \
    "${BENCH_DIR}/JsonBench.idr" \
    -o "${BUILD_DIR}/json-bench"
  "${UNIFIED_COMPILER}" \
    --total --checked \
    --source-dir "${BENCH_DIR}" \
    -p typecomb \
    --prefix "${PREFIX_DIR}" \
    --package-path "${PKG_PATH}" \
    "${BENCH_DIR}/JsonBench.idr" \
    -o "${BUILD_DIR}/json-bench-checked"

  if [[ -f /tmp/tc_baselines/lines.txt ]]; then
    echo "[build-idris] Verifying --checked zero-leak/zero-UAF run on /tmp/tc_baselines/lines.txt..."
    "${BUILD_DIR}/json-bench-checked" /tmp/tc_baselines/lines.txt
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
