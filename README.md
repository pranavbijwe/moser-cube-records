# Moser Cube Records: Certified Lower Bounds for $c'_{8,3}, c'_{9,3}, c'_{10,3}, c'_{11,3}, c'_{12,3}, c'_{13,3}$

**Sole human author:** Pranav Bijwe (2026).

This repository packages six explicit subsets of $\{0,1,2\}^n$ containing no
three geometrically collinear points, together with independent exact
verifiers and a standalone Lean 4.37.0 kernel certificate. The witness sizes
improve the previously recorded lower bounds for Moser's 1966 geometric cube
problem (OEIS [A003142](https://oeis.org/A003142), Erdős Problem
[#185](https://www.erdosproblems.com/185)) across six consecutive dimensions
$n = 8, 9, 10, 11, 12, 13$.

## Certificates

| $n$ | Geometric lines $L(n)=\frac{5^n-3^n}{2}$ | Prior recorded bound | Certified witness | Improvement |
|---:|---:|---:|---:|---:|
| 8  | 192,032      | 2,902   | **2,908**   | **+6**   |
| 9  | 966,721      | 8,622   | **8,631**   | **+9**   |
| 10 | 4,853,288    | 24,798  | **24,820**  | **+22**  |
| 11 | 24,325,489   | 71,766  | **71,810**  | **+44**  |
| 12 | 121,804,592  | 212,423 | **212,500** | **+77**  |
| 13 | 609,554,401  | 614,875 | **615,017** | **+142** |

Prior recorded bounds are the Polymath1 (2010) table values (`arXiv:1002.0374v2`,
`moser-lower.tex`), including the $+12$ degenerate-triangle improvement at $n=10$
from $\Gamma_{5,0,5}$ (24,786 $\to$ 24,798). The $n=10$ entry improves both
24,798 by $+22$ and the Figure 6 pure-$A_B$ value 24,786 by $+34$. No non-$A_B$
improvements were published for $n \in \{8, 9, 11, 12, 13\}$.

The $n=8,9,10,11$ witnesses are saturated (no single point of
$\{0,1,2\}^n \setminus S$ can be added without creating a 3-point geometric
line); $n=12$ and $n=13$ are valid geometric-line-free subsets with additional
unblocked $b=1$ cells remaining outside $S$. No optimality or upper-bound claim
is made here. The results formally proved in this repository are the six lower
bounds
$$c'_{8,3} \ge 2908,\quad c'_{9,3} \ge 8631,\quad c'_{10,3} \ge 24820,\quad c'_{11,3} \ge 71810,\quad c'_{12,3} \ge 212500,\quad c'_{13,3} \ge 615017.$$

For context only, the trivial slicing bound $c'_{n,3} \le 3c'_{n-1,3}$ with
the published $c'_{7,3}\le 1041$ yields the loose upper bounds 3,123; 9,369;
28,107; and 84,321 for $n=8,9,10,11$ respectively. No upper bounds are
claimed or improved here.

## What is and is not being solved

This repository concerns **geometric Moser sets** in $\{0,1,2\}^n$: no three
distinct points $x,y,z$ with $x+z=2y$ coordinatewise in $\mathbb{Z}^n$
(equivalently, no triple on a straight line in $\mathbb{R}^n$). There are
exactly $(5^n-3^n)/2$ such lines.

It is **not** the combinatorial-line Density Hales–Jewett problem
(OEIS [A156989](https://oeis.org/A156989), constants $c_{n,3}$, which forbids
only the $4^n-3^n$ ascending/descending combinatorial lines) and **not** the
affine cap-set problem in $\mathbb{F}_3^n$ (OEIS
[A090245](https://oeis.org/A090245), which forbids wrap-around lines
$x+y+z\equiv 0 \pmod 3$). Those are distinct problems with distinct extremal
sequences.

## Repository layout

- `witnesses/moser_cube_n{8,9,10,11,12,13}_best.txt.xz` — xz-compressed exact
  integer witness lists (base-3 index $m=\sum_k x_k 3^k$, one per line).
- `witnesses/CELLS_BINS.json` — lossless $\Gamma_{a,b,c}$ weight-cell plus
  binary-bitmask decomposition of each witness.
- `witnesses/MANIFEST.json` — cardinalities and SHA-256 checksums.
- `verify/verify_lines.py` — stdlib-only Python exact verifier for $n=8..11$:
  parses each witness, enumerates all $L(n)$ geometric lines exactly once,
  checks zero violations, checks saturation, runs a negative control, and
  reconstructs each witness from `CELLS_BINS.json`.
- `verify/verify_fast.cpp` — C++20 `-O3` verifier for $n=8..11$: exhaustive
  pairwise midpoint/extension check over all unordered pairs, independent
  all-lines scan, saturation check, and two negative controls per dimension.
- `verify/verify_n12_n13.cpp` — C++20 `-O3` dual-engine verifier for
  $n=12$ (121,804,592 lines) and $n=13$ (609,554,401 lines): exhaustive
  all-lines scan + independent parity-bucketed pairwise midpoint/extension
  cross-check + dual negative controls.
- `verify/replay.sh` — portable end-to-end replay (compiles C++ into a
  temporary directory; runs Lean 4.37.0 if present).
- `lean/MoserCubeFormalCert.lean` — standalone zero-dependency Lean 4.37.0
  kernel proof of all twelve theorems (`moser_n{8..13}_{no_collinear_triple,card}`).
  No Mathlib, no `sorry`, no `native_decide`; `#print axioms` reports only
  `[propext, Classical.choice, Quot.sound]`.
- `STATEMENT_CHECK.md`, `VERIFICATION.md`, `COMMITMENTS.jsonl`,
  `SHA256SUMS` — problem statement, verification record, and hash commitments.

There are no precompiled binaries, no Python bytecode caches, and no
absolute user-directory paths in the repository.

## Replay

From the repository root:

```bash
bash verify/replay.sh
```

The script exits 0 after the Python verifier, C++20 verifier, and (when
present) Lean 4.37.0 kernel check all pass. Typical runtime is under two
minutes on a laptop; Lean compilation dominates.

## AI methodology disclosure

This work is the result of a human-directed AI-assisted research workflow.
The sole human author is Pranav Bijwe. As credited in the project record:

- **Gemini 4 Neon**: orchestration, priority/novelty audit, independent blind
  verification, and Lean 4 formalization.
- **DeepSeek**: combinatorial search and CP-SAT / simulated-annealing
  optimization used to produce the witness candidates.

Every mathematical claim shipped here was re-verified independently by the
exact scripts in `verify/` and by the Lean 4 kernel certificate in `lean/`.

## References

1. L. Moser, *Problem 66-24*, SIAM Review 8 (1966); see OEIS
   [A003142](https://oeis.org/A003142) and Erdős Problem
   [#185](https://www.erdosproblems.com/185).
2. D. H. J. Polymath, *Density Hales–Jewett and Moser numbers*,
   arXiv:[1002.0374v2](https://arxiv.org/abs/1002.0374v2) (2010);
   in *An Irregular Mind*, Bolyai Soc. Math. Stud. 21, Springer, 2010,
   pp. 689–753, DOI
   [10.1007/978-3-642-14444-8_22](https://doi.org/10.1007/978-3-642-14444-8_22).
3. K. Markström, *Optimal sets for the Fujimura type problem for Moser
   sets*, Umeå data table.
4. OEIS [A003142](https://oeis.org/A003142) (geometric Moser numbers
   $c'_{n,3}$), [A156989](https://oeis.org/A156989) (combinatorial-line
   $c_{n,3}$), [A090245](https://oeis.org/A090245) (affine cap sets
   $c''_{n,3}$).

## License

MIT License, Copyright (c) 2026 Pranav Bijwe. See `LICENSE`.
