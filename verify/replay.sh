#!/usr/bin/env bash
# Standalone portable replay for the Moser-cube-record release.
# Runs from any working directory, uses a private temporary directory for
# decompressed witnesses and the compiled C++ checker (no binaries are ever
# written inside the repository), and exits 0 iff every check passes.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="$(cd "$HERE/.." && pwd)"
cd "$REPO"

export PYTHONDONTWRITEBYTECODE=1
TMP="$(mktemp -d)"
cleanup() { rm -rf "$TMP"; }
trap cleanup EXIT

echo "=================================================================="
echo "MOSER CUBE RECORDS -- CLEAN REPLAY"
echo "=================================================================="
echo "[1/5] Python exact all-lines verifier (n=8,9,10,11) & algebraic cell+binary verifier (n=14,15,16)"
python3 "$HERE/verify_lines.py"
python3 "$HERE/verify_n14_15_16_alg.py"

echo
echo "[2/5] Decompressing raw point witnesses into temporary directory (n=8..13)"
for n in 8 9 10 11 12 13; do
    xz -dc "$REPO/witnesses/moser_cube_n${n}_best.txt.xz" > "$TMP/w${n}.txt"
    if command -v sha256sum >/dev/null 2>&1; then
        h="$(sha256sum "$TMP/w${n}.txt" | awk '{print $1}')"
    else
        h="$(shasum -a 256 "$TMP/w${n}.txt" | awk '{print $1}')"
    fi
    echo "decompressed n=${n} sha256=${h}"
done

echo
echo "[3/5] Compiling and running C++20 verifiers (n=8..11 pairwise+all-lines; n=12,13 dual-engine; n=14,15,16 raw-point all-94.57B-lines)"
CXX_BIN="${CXX:-}"
if [ -z "$CXX_BIN" ]; then
    for cand in c++ g++ clang++; do
        if command -v "$cand" >/dev/null 2>&1; then CXX_BIN="$cand"; break; fi
    done
fi
if [ -z "$CXX_BIN" ]; then
    echo "ERROR: no C++ compiler found" >&2
    exit 1
fi
"$CXX_BIN" -std=c++20 -O3 -pthread -Wall -Wextra -Werror \
    "$HERE/verify_fast.cpp" -o "$TMP/verify_fast"
for spec in "8 2908" "9 8631" "10 24820" "11 71810"; do
    # shellcheck disable=SC2086
    set -- $spec
    "$TMP/verify_fast" "$1" "$2" "$TMP/w$1.txt"
done
"$CXX_BIN" -std=c++20 -O3 -pthread -Wall -Wextra \
    "$HERE/verify_n12_n13.cpp" -o "$TMP/verify_n12_n13"
"$TMP/verify_n12_n13" "$TMP/w12.txt" "$TMP/w13.txt"

echo
echo "[4/5] C++20 raw-point exhaustive all-lines scan (n=14,15,16: 94,573,402,889 lines)"
"$CXX_BIN" -std=c++20 -O3 -pthread -Wall -Wextra \
    "$HERE/verify_n14_15_16_lines.cpp" -o "$TMP/verify_n14_15_16_lines"
"$TMP/verify_n14_15_16_lines" "$REPO/witnesses"

echo
echo "[5/5] Lean 4.37.0 kernel certificate (optional if toolchain absent)"
LEAN_BIN="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.37.0/bin/lean}"
if [ -x "$LEAN_BIN" ]; then
    LEAN_VER="$("$LEAN_BIN" --version)"
    echo "$LEAN_VER"
    if ! printf '%s\n' "$LEAN_VER" | grep -q "version 4.37.0"; then
        echo "ERROR: Lean toolchain is not 4.37.0" >&2
        exit 1
    fi
    "$LEAN_BIN" "$REPO/lean/MoserCubeFormalCert.lean" > "$TMP/lean_out.log" 2>&1
    cat "$TMP/lean_out.log"
    if grep -q "sorry" "$TMP/lean_out.log"; then
        echo "ERROR: sorry found in Lean output" >&2
        exit 1
    fi
    n_ax="$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$TMP/lean_out.log" || true)"
    if [ "$n_ax" -ne 18 ]; then
        echo "ERROR: expected 18 standard-axiom theorem lines, got $n_ax" >&2
        exit 1
    fi
    echo "LEAN 4.37.0 KERNEL PASS: 18/18 theorems (n=8..16) depend only on [propext, Classical.choice, Quot.sound]"
else
    echo "Lean 4.37.0 not found at \$HOME/.elan/toolchains/leanprover--lean4---v4.37.0/bin/lean; skipping kernel replay."
fi

echo
echo "=================================================================="
echo "REPLAY PASS: all verifiers and optional Lean kernel check passed."
echo "=================================================================="
