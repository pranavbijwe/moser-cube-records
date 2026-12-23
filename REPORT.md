# Release Report — Moser Cube Records (Github + Palomar Package)

**Status:** Verified release ready to push.
**Sole human author:** Pranav Bijwe (2026). **License:** MIT.

## Certified claims

For Moser's 1966 geometric cube problem (OEIS A003142, Erdős #185), the
repository ships exact, saturated, geometric-line-free subsets of
$\{0,1,2\}^n$:

| $n$ | Witness size | Polymath1 2010 | Improvement | Lines checked |
|---:|---:|---:|---:|---:|
| 8  | 2,908  | 2,902  | +6  | 192,032 |
| 9  | 8,631  | 8,622  | +9  | 966,721 |
| 10 | 24,820 | 24,798 | +22 | 4,853,288 |
| 11 | 71,810 | 71,766 | +44 | 24,325,489 |

(At $n=10$, Polymath1 Figure 6 pure-$A_B$ is 24,786, improved in
`moser-lower.tex` by $+12$ to 24,798; our witness beats both.)

## Verification completed

- `verify/verify_lines.py`: stdlib-only Python, exhaustive all-lines scan of
  all 30,337,530 lines across $n=8,9,10,11$: 0 violations, 0 addable points,
  4/4 negative controls caught; exact point-for-point reconstruction from
  `witnesses/CELLS_BINS.json`.
- `verify/verify_fast.cpp`: C++20 `-O3 -pthread -Wall -Wextra -Werror`,
  compiled cleanly; 2,923,775,478 unordered pairs checked across four
  dimensions: 0 midpoint/extension violations; independent all-lines scan:
  0 full lines; saturation: 0 addable points; 2 negative controls per
  dimension all caught.
- `lean/MoserCubeFormalCert.lean`: standalone zero-Mathlib Lean 4.37.0,
  exit 0, 0 errors/warnings, 0 `sorry`, 0 `native_decide`; 8/8 theorems
  depend only on `[propext, Classical.choice, Quot.sound]`.
- `bash verify/replay.sh`: exit 0, `REPLAY PASS`; transcript at
  `replay_logs/replay_clean.log`.
- Hygiene: zero absolute user-home paths in `repo/`, no precompiled binaries,
  no pickles/bytecode caches; witnesses xz-compressed (~68 KB total).

## Scope

Proves lower bounds and maximality (single-point saturation) only. Does not
claim exact values, optimality, or upper bounds. Distinguishes geometric
Moser sets $c'_{n,3}$ (A003142) from combinatorial DHJ $c_{n,3}$ (A156989)
and affine caps $c''_{n,3}$ (A090245).

## AI disclosure

Gemini 4 Neon: orchestration, priority/novelty audit, independent blind
verification, Lean 4 formalization. DeepSeek: combinatorial search and
CP-SAT / simulated-annealing optimization.
