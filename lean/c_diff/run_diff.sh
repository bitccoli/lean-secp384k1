#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
REPO_DIR="$(cd "${LEAN_DIR}/.." && pwd)"
LEAN_BIN="${LEAN_DIR}/.lake/build/bin/secp384k1_diff"
C_BIN="${SCRIPT_DIR}/diff_test"

if [[ ! -x "${LEAN_BIN}" ]]; then
  echo "Lean executable not found at ${LEAN_BIN}; run 'lake build' in ${LEAN_DIR} first." >&2
  exit 1
fi

SANITIZERS="${SANITIZERS:-undefined}"

echo "Compiling C90 differential harness with -DVERIFY -DSECP384K1_WIDEMUL_INT128 -fsanitize=${SANITIZERS} ..."
clang -O2 -Wall -Wextra -Wno-unused-function \
  -DVERIFY -DSECP384K1_WIDEMUL_INT128 \
  -DECMULT_WINDOW_SIZE=15 -DECMULT_GEN_PREC_BITS=4 \
  -fsanitize="${SANITIZERS}" \
  -I"${REPO_DIR}/src" -I"${REPO_DIR}/include" \
  "${SCRIPT_DIR}/diff_test.c" \
  "${REPO_DIR}/src/precomputed_ecmult.c" \
  "${REPO_DIR}/src/precomputed_ecmult_gen.c" \
  -o "${C_BIN}"

echo "Running Lean 4 verified reference -> C90 differential test..."
"${LEAN_BIN}" | "${C_BIN}"
rm -f "${C_BIN}"
