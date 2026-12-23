# Formal Statement Check — Moser's Geometric Cube Problem

## Definition

For $n \ge 1$, define the **geometric Moser number** $c'_{n,3}$ as the
maximum cardinality of a subset $S \subseteq \{0,1,2\}^n \subset \mathbb{R}^n$
containing no three pairwise distinct points $x,y,z$ that are collinear in
$\mathbb{R}^n$. This is OEIS A003142 (the sequence begins
$1,2,6,16,43,124,353$ for $n=0,\dots,6$) and Erdős Problem #185.

## Exact algebraic equivalence on $\{0,1,2\}^n$

**Lemma.** Let $x,y,z\in\{0,1,2\}^n$ be pairwise distinct. Then $x,y,z$ are
collinear in $\mathbb{R}^n$ if and only if, after relabeling the three points,
$$x+z = 2y \quad\text{coordinatewise in }\mathbb{Z}^n.$$

**Proof.** If $x+z=2y$, then $z-x=2(y-x)$, so the points lie at parameters
$t=0,1,2$ on the line $x+t(y-x)$.

Conversely, suppose the points are pairwise distinct and collinear. Order
them along their affine line and write $z-x=\lambda(y-x)$ for some real
$\lambda>1$. Choose a coordinate $i$ with $y_i\ne x_i$. Since
$x_i,y_i,z_i\in\{0,1,2\}$, we have $|y_i-x_i|\in\{1,2\}$ and
$|z_i-x_i|\le 2$. On the other hand,
$|z_i-x_i|=\lambda|y_i-x_i|>|y_i-x_i|\ge 1$. Since $|z_i-x_i|$ is an integer
in $(1,2]$, it equals $2$. Then $|y_i-x_i|=2$ would force
$|z_i-x_i|=2\lambda>2$, impossible; hence $|y_i-x_i|=1$ and $\lambda=2$.
Therefore $z_j-x_j=2(y_j-x_j)$ for every coordinate $j$, i.e. $x+z=2y$.
$\square$

Equivalently, every geometric line in $\{0,1,2\}^n$ has a nonempty active
coordinate set $I$ such that on $I$ the three points are $(0,1,2)$ or
$(2,1,0)$ in each coordinate, and on the complement of $I$ all three points
share the same constant coordinate in $\{0,1,2\}$.

## Exact line count

An ordered pair $(x,z)\in\{0,1,2\}^n\times\{0,1,2\}^n$ determines its midpoint
$y$ iff each coordinate pair $(x_i,z_i)$ is one of
$(0,0),(1,1),(2,2),(0,2),(2,0)$: there are $5^n$ such ordered pairs. Excluding
the $3^n$ diagonal pairs $x=z$ and dividing by $2$ for $(x,z)\leftrightarrow(z,x)$
gives
$$L(n)=\frac{5^n-3^n}{2}.$$
Thus $L(8)=192{,}032$, $L(9)=966{,}721$, $L(10)=4{,}853{,}288$,
$L(11)=24{,}325{,}489$, $L(12)=121{,}804{,}592$, $L(13)=609{,}554{,}401$,
$L(14)=3{,}049{,}366{,}328$, $L(15)=15{,}251{,}614{,}609$, and
$L(16)=76{,}272{,}421{,}952$. No geometric line in $\mathbb{R}^n$ meets
$\{0,1,2\}^n$ in four or more points, because along any active coordinate
the three points already span the full diameter $[0,2]$ at parameters
$0,1,2$.

## Witness encoding

Each integer $m\in[0,3^n)$ encodes the point
$$(m\bmod 3,\ \lfloor m/3\rfloor\bmod 3,\ \dots,\ \lfloor m/3^{n-1}\rfloor\bmod 3)\in\{0,1,2\}^n.$$
The witness files are strictly increasing lists of such integers. The Lean
formalization uses `Point n := Fin n → Fin 3` with the same least-significant
coordinate convention for `binMask`; the cell/binary set definitions depend
only on coordinate counts and the binary bitmask, so coordinate ordering
does not affect membership.

The lossless compression in `witnesses/CELLS_BINS.json` writes every witness
as a union of full weight cells $\Gamma_{a,b,c}$ with $b=\#1\text{s}\ge 1$
plus an explicit list of binary points ($b=0$) encoded by the bitmask
$\sum_{k:x_k=2} 2^k$. `verify/verify_lines.py` expands this representation
over all $3^n$ indices and asserts exact point-for-point set equality with
the uncompressed witness.

## Comparison with the literature

- **Baseline (Polymath1 2010, arXiv:1002.0374v2):** Figure 6 (`nlow-moser`)
  records pure-$A_B$ lower bounds $1{,}017$ ($n=7$), $2{,}902$ ($n=8$),
  $8{,}622$ ($n=9$), $24{,}786$ ($n=10$), $71{,}766$ ($n=11$), $212{,}423$
  ($n=12$), $614{,}875$ ($n=13$), $1{,}794{,}212$ ($n=14$), $5{,}321{,}796$
  ($n=15$), and $15{,}455{,}256$ ($n=16$). `moser-lower.tex` adds 12 points
  from $\Gamma_{5,0,5}$ at $n=10$, giving $24{,}798$; no non-$A_B$ bumps were
  published for $n\in\{8,9,11,12,13,14,15,16\}$. Markström's Umeå table records
  the same values. No later improvement to $c'_{n,3}$ for $n\ge 7$ was found
  in the live source audit.

- **This repository:** $c'_{8,3}\ge 2908$ ($+6$), $c'_{9,3}\ge 8631$ ($+9$),
  $c'_{10,3}\ge 24820$ ($+22$ over 24,798; $+34$ over 24,786),
  $c'_{11,3}\ge 71810$ ($+44$), $c'_{12,3}\ge 212500$ ($+77$),
  $c'_{13,3}\ge 615017$ ($+142$), $c'_{14,3}\ge 1794388$ ($+176$),
  $c'_{15,3}\ge 5322050$ ($+254$), and $c'_{16,3}\ge 15455606$ ($+350$).

- **Different problems (not claimed here):** Combinatorial-line DHJ numbers
  $c_{n,3}$ (OEIS A156989, $4^n-3^n$ lines) and affine cap-set numbers
  $c''_{n,3}$ in $\mathbb{F}_3^n$ (OEIS A090245, wrap-around lines
  $x+y+z\equiv 0\pmod 3$) are strictly distinct from $c'_{n,3}$. In
  particular, late-2026 exact computations for $c_{7,3},\dots,c_{10,3}$
  concern the combinatorial-line problem, not geometric Moser sets.

## Scope and non-claims

Proved by this release: exact cardinalities of all nine explicit sets
($n=8..16$), absence of any geometric collinear triple in each set,
saturation for $n=8,9,10,11$, and the resulting lower bounds above.

Not proved or claimed: exact values of $c'_{n,3}$, upper bounds, optimality
of the witnesses, or priority beyond the cited live literature audit of
December 2026.
