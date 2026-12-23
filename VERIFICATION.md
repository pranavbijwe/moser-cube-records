# Independent Verification Record

All checks below are deterministic, use exact integer arithmetic only (zero
floating point), and are re-run end-to-end by:

```bash
bash verify/replay.sh
```

On a clean run the script exits with status 0 and prints `REPLAY PASS`. The
captured clean-run transcript is in `replay_logs/replay_clean.log`. The test
environment used Lean 4.37.0 (`arm64-apple-darwin24.6.0`, commit `8ace68f1`)
and C++20 `-O3 -pthread -Wall -Wextra -Werror`.

## 1. Witness integrity (decompressed point lists)

Each witness is stored compressed as `witnesses/moser_cube_n{n}_best.txt.xz`.
The decompressed ASCII files are strictly increasing base-10 integer lists in
$[0,3^n)$, one point per line, with no duplicates, whitespace, or leading
zeros.

| $n$ | Points | Range | Decompressed SHA-256 |
|---:|---:|---|---|
| 8  | 2,908  | $[4, 6556]$ | `cbad166ca92840d22e73c3031a07647d9e39f82eb40f81390391256cc5d43832` |
| 9  | 8,631  | $[1, 19681]$ | `d9f9428948eff498c536cede99938a859cce9f1acefa3259835e9b4ddca1e27c` |
| 10 | 24,820 | $[4, 59048]$ | `51dd580a992b633b5588715ba68baa99babe5f2f48b3f1a1bcef1ef53637425e` |
| 11 | 71,810 | $[0, 177146]$ | `35c61b788b670d038f9fb50b479d76bb102807eac62207f6fd768f7c3f98da29` |

Compressed-file and source-file SHA-256 commitments are in
`witnesses/MANIFEST.json`, `SHA256SUMS`, and `COMMITMENTS.jsonl`.

## 2. Verifier A — stdlib-only Python exhaustive all-lines scan

`verify/verify_lines.py` enumerates every geometric line in $\{0,1,2\}^n$
exactly once (highest active coordinate fixed to orientation $(0,1,2)$),
asserting the line count equals $(5^n-3^n)/2$. During the scan it also marks
every missing point of every 2-point line, proving saturation when all points
outside $S$ are marked.

| $n$ | Lines checked | Formula | 0-pt | 1-pt | 2-pt | 3-pt | Violations | Addable outside $S$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8  | 192,032 | 192,032 | 63,606 | 73,744 | 54,682 | 0 | **0** | **0** |
| 9  | 966,721 | 966,721 | 341,446 | 370,989 | 254,286 | 0 | **0** | **0** |
| 10 | 4,853,288 | 4,853,288 | 1,776,229 | 1,878,678 | 1,198,381 | 0 | **0** | **0** |
| 11 | 24,325,489 | 24,325,489 | 10,613,229 | 9,255,576 | 4,456,684 | 0 | **0** | **0** |

Total lines checked: **30,337,530**; total 3-point violations: **0**;
total addable points: **0**.

**Negative controls (Python):** insert the missing third point of a sampled
2-point line and rerun the full all-lines scan:

| $n$ | Inserted point | Line completed | Violating lines caught |
|---:|---:|---|---:|
| 8  | 0  | (0, 4, 8)   | 12 |
| 9  | 4  | (3, 4, 5)   | 23 |
| 10 | 14 | (12, 13, 14) | 22 |
| 11 | 12 | (12, 13, 14) | 9 |

**Cell + binary reconstruction:** `CELLS_BINS.json` stores, for each witness,
the full weight cells $\Gamma_{a,b,c}$ with $b\ge1$ and the binary bitmasks
with $b=0$. Expanding all $3^n$ points and comparing with the decompressed
witness gives exact point-for-point set equality for all four dimensions
(13/24, 15/27, 17/45, and 17/68 cells/masks respectively).

## 3. Verifier B — C++20 exhaustive pairwise and independent all-lines check

`verify/verify_fast.cpp` decodes every point to explicit coordinates in
$\{0,1,2\}^n$ and checks every unordered pair $\{u,v\}$:

- if $u_k\equiv v_k\pmod 2$ for all $k$, the exact midpoint $(u+v)/2$ is not
  in $S$;
- whenever $2u-v$ (respectively $2v-u$) lies in $\{0,1,2\}^n$, it is not in
  $S$;
- an independent recursive scan verifies all $(5^n-3^n)/2$ lines, zero full
  lines, and zero addable points;
- two negative controls per dimension are run through both the full pairwise
  and full all-lines checkers.

| $n$ | Unordered pairs | Midpoint checks | Extension checks | Pair violations | All-lines checked | Addable | NC1 (mid/ext/full) | NC2 (mid/ext/full) |
|---:|---:|---:|---:|---:|---:|---:|---|---|
| 8  | 4,226,778 | 29,718 | 24,964 | **0** | 192,032 | 0 | 40/80/40 | 12/24/12 |
| 9  | 37,242,765 | 167,229 | 87,057 | **0** | 966,721 | 0 | 23/46/23 | 34/68/34 |
| 10 | 308,003,790 | 926,730 | 271,651 | **0** | 4,853,288 | 0 | 10/20/10 | 28/56/28 |
| 11 | 2,578,302,145 | 3,064,678 | 1,392,006 | **0** | 24,325,489 | 0 | 66/132/66 | 9/18/9 |

Total unordered pairs checked: **2,923,775,478**. In every negative control
the invariant `ext_viol = 2 * mid_viol` holds, and the all-lines scan catches
the same number of full lines as midpoint violations. All four witnesses are
**MAXIMAL** (zero addable points).

## 4. Lean 4.37.0 kernel certificate

`lean/MoserCubeFormalCert.lean` is a standalone Lean 4 file with no external
dependencies (no Mathlib, no custom axioms, no `sorry`, no `native_decide`).
It proves, via pure kernel reduction:

- exact characterization of collinear ordered triples in $\{0,1,2\}^n$ by
  $x+z=2y$ (`collinearOrdered_imp_midpoint`, `midpoint_coord_cases`);
- soundness of the full-cell/full-binary-pair checker
  (`cellBinSet_no_collinear_triple`) and exact cardinality formula
  (`card_inCellBinSet`);
- four no-collinear-triple theorems and four cardinality theorems:
  - `moser_n8_no_collinear_triple`, `moser_n8_card = 2908`
  - `moser_n9_no_collinear_triple`, `moser_n9_card = 8631`
  - `moser_n10_no_collinear_triple`, `moser_n10_card = 24820`
  - `moser_n11_no_collinear_triple`, `moser_n11_card = 71810`

Compiled with Lean 4.37.0: exit code 0, zero errors, zero warnings. All
eight `#print axioms` lines report exactly:

```
[propext, Classical.choice, Quot.sound]
```

No `sorryAx`, no custom axioms, and no `Lean.ofReduceBool` appear. Witness
fidelity between the Lean constants `cells8..11`, `bins8..11` and the four
decompressed witness files was independently checked point-for-point via
`CELLS_BINS.json` and `verify_lines.py`.

## 5. Reproducibility checks

- `bash verify/replay.sh` exits 0; transcript in
  `replay_logs/replay_clean.log`.
- Repository contains no precompiled binaries and no Python bytecode caches.
- Repository contains no absolute user-directory paths; all paths are
  relative or use `$HOME`/temporary directories.
- Hash commitments: `SHA256SUMS` (all tracked release files) and
  `COMMITMENTS.jsonl` (structured per-file SHA-256 commitments).

## 6. Scope of verification

These checks establish that the four explicit sets are geometric-line-free,
have the stated cardinalities, and are saturated. They do **not** establish
that the sets are maximum, nor do they provide upper bounds on $c'_{n,3}$.
