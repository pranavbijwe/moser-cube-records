#!/usr/bin/env python3
"""
Standalone exact verifier A for Moser's 1966 geometric cube problem
(OEIS A003142, c'_{n,3}; no three distinct points x,y,z in {0,1,2}^n
with x + z = 2y).

Stdlib-only. For n = 8, 9, 10, 11 it:
  1. Decompresses witnesses/moser_cube_n{n}_best.txt.xz and validates the
     exact strict point-list format (digits only, no leading/trailing
     whitespace, in [0, 3^n), strictly increasing, expected cardinality).
  2. Exhaustively enumerates every geometric line in {0,1,2}^n exactly once:
        L(n) = (5^n - 3^n) / 2.
     Each line is encoded by per-coordinate choices:
        0 -> (0,0,0), 1 -> (1,1,1), 2 -> (2,2,2),
        3 -> (0,1,2), 4 -> (2,1,0),
     with the highest active coordinate forced to type 3 so that the active
     set is nonempty and x <-> z reversal is eliminated uniquely.
  3. Asserts zero 3-point lines, and records every missing third point of a
     2-point line (blocked set) to prove saturation / maximality: every point
     outside S is blocked, so zero points are addable.
  4. Runs a negative control: inserts the missing third point of a sampled
     2-point line and asserts the violation count becomes positive.
  5. Reconstructs each witness point-for-point from witnesses/CELLS_BINS.json
     (full Gamma_{a,b,c} weight cells with b >= 1, plus binary bitmasks with
     b = 0) and asserts exact set equality.
"""

import hashlib
import json
import lzma
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
WITNESS_DIR = HERE.parent / "witnesses"

TARGETS = [
    (8, 2908),
    (9, 8631),
    (10, 24820),
    (11, 71810),
]


def load_strict_xz(path: Path, n: int) -> tuple[list[int], str]:
    raw = lzma.decompress(path.read_bytes())
    sha = hashlib.sha256(raw).hexdigest()
    text = raw.decode("ascii")
    lines = text.splitlines()
    limit = 3 ** n
    vals: list[int] = []
    for lineno, line in enumerate(lines, 1):
        if not line or not line.isdigit() or line != str(int(line)):
            raise ValueError(f"{path}:{lineno}: invalid strict integer line {line!r}")
        v = int(line)
        if not (0 <= v < limit):
            raise ValueError(f"{path}:{lineno}: value {v} outside [0, {limit})")
        vals.append(v)
    if len(vals) != len(set(vals)):
        raise ValueError(f"{path}: duplicate points detected")
    if any(vals[i] >= vals[i + 1] for i in range(len(vals) - 1)):
        raise ValueError(f"{path}: values not strictly increasing")
    return vals, sha


def exhaustive_all_lines_check(n: int, present: bytearray, blocked: bytearray | None = None):
    """Enumerate all (5^n - 3^n)/2 geometric lines exactly once."""
    pow3 = [3 ** i for i in range(n)]
    hist = [0, 0, 0, 0]
    sample_2pt = None
    first_violation = None
    line_count = 0

    def rec(pos: int, x: int, y: int, z: int, active: bool):
        nonlocal line_count, sample_2pt, first_violation
        if pos == 0:
            if active:
                choices = ((0, 0, 0), (1, 1, 1), (2, 2, 2), (0, 1, 2), (2, 1, 0))
            else:
                choices = ((0, 1, 2),)
            for dx, dy, dz in choices:
                ax, ay, az = x + dx, y + dy, z + dz
                c = present[ax] + present[ay] + present[az]
                hist[c] += 1
                line_count += 1
                if c == 3:
                    if first_violation is None:
                        first_violation = (ax, ay, az)
                elif c == 2:
                    if sample_2pt is None:
                        sample_2pt = (ax, ay, az)
                    if blocked is not None:
                        if not present[ax]:
                            blocked[ax] = 1
                        elif not present[ay]:
                            blocked[ay] = 1
                        else:
                            blocked[az] = 1
            return

        p = pow3[pos]
        rec(pos - 1, x, y, z, active)
        rec(pos - 1, x + p, y + p, z + p, active)
        rec(pos - 1, x + 2 * p, y + 2 * p, z + 2 * p, active)
        rec(pos - 1, x, y + p, z + 2 * p, True)
        if active:
            rec(pos - 1, x + 2 * p, y + p, z, True)

    rec(n - 1, 0, 0, 0, False)
    return line_count, hist, first_violation, sample_2pt


def decode_coords(idx: int, n: int) -> tuple[int, ...]:
    c = []
    v = idx
    for _ in range(n):
        c.append(v % 3)
        v //= 3
    if v != 0:
        raise ValueError("decode overflow")
    return tuple(c)


def check_cells_bins(n: int, vals: list[int], db: dict) -> None:
    entry = db[f"n{n}"]
    cells = {tuple(t) for t in entry["cells"]}
    bins = set(entry["bins"])
    recon = set()
    for idx in range(3 ** n):
        c = decode_coords(idx, n)
        a = c.count(0)
        b = c.count(1)
        d = c.count(2)
        if b >= 1:
            if (a, b, d) in cells:
                recon.add(idx)
        else:
            mask = 0
            for k in range(n):
                if c[k] == 2:
                    mask |= 1 << k
            if mask in bins:
                recon.add(idx)
    if recon != set(vals):
        raise AssertionError(f"CELLS_BINS reconstruction mismatch for n={n}")
    print(f"  CELLS_BINS.json exact point-for-point reconstruction: TRUE "
          f"({len(cells)} full b>=1 cells, {len(bins)} binary masks)")


def main() -> int:
    db = json.loads((WITNESS_DIR / "CELLS_BINS.json").read_text())
    total_checked = 0
    for n, expected_size in TARGETS:
        path = WITNESS_DIR / f"moser_cube_n{n}_best.txt.xz"
        print("=" * 78)
        print(f"VERIFIER A (Pure Python Exact All-Lines Scan) -- n = {n}")
        print(f"Witness: {path.relative_to(HERE.parent)}")
        vals, sha = load_strict_xz(path, n)
        if len(vals) != expected_size:
            raise AssertionError(f"n={n}: size {len(vals)} != expected {expected_size}")
        print(f"Decompressed SHA-256: {sha}")
        print(f"Points parsed: {len(vals):,} distinct, strictly increasing, "
              f"range [{vals[0]}, {vals[-1]}] subset [0, {3 ** n})")

        present = bytearray(3 ** n)
        for v in vals:
            present[v] = 1
        blocked = bytearray(3 ** n)

        t0 = time.time()
        line_count, hist, viol, sample_2pt = exhaustive_all_lines_check(n, present, blocked)
        dt = time.time() - t0
        expected_lines = (5 ** n - 3 ** n) // 2
        if line_count != expected_lines or sum(hist) != expected_lines:
            raise AssertionError(f"n={n}: line count {line_count} != {expected_lines}")
        print(f"All-lines scan: {line_count:,} geometric lines in {dt:.2f}s "
              f"(= (5^{n} - 3^{n})/2)")
        print(f"Histogram: 0-pt={hist[0]:,} 1-pt={hist[1]:,} "
              f"2-pt={hist[2]:,} 3-pt={hist[3]:,}")
        if hist[3] != 0:
            raise AssertionError(f"n={n}: {hist[3]} collinear violations, first={viol}")
        print("Collinear 3-point violations: 0")

        addable = sum(1 for i in range(3 ** n) if not present[i] and not blocked[i])
        print(f"Saturation check: {3 ** n - len(vals):,} points outside S, "
              f"addable = {addable}")
        if addable != 0:
            raise AssertionError(f"n={n}: witness not maximal; {addable} addable points")

        # Negative control: insert the missing third point of a 2-point line.
        if sample_2pt is None:
            raise AssertionError(f"n={n}: no 2-point line found for negative control")
        missing = [p for p in sample_2pt if not present[p]]
        if len(missing) != 1:
            raise AssertionError("malformed sample 2-point line")
        synth = missing[0]
        present[synth] = 1
        lc_nc, hist_nc, viol_nc, _ = exhaustive_all_lines_check(n, present)
        present[synth] = 0
        if lc_nc != expected_lines or hist_nc[3] <= 0 or viol_nc is None:
            raise AssertionError("negative control failed to trigger")
        print(f"Negative control: insert {synth} completing {sample_2pt} -> "
              f"caught {hist_nc[3]} violating line(s), first={viol_nc}")
        total_checked += line_count

    print("=" * 78)
    print(f"VERIFIER A PASS: all four witnesses verified; {total_checked:,} total lines checked, "
          f"0 violations, 0 addable points.")
    print("--- CELLS_BINS reconstruction cross-check ---")
    for n, expected_size in TARGETS:
        path = WITNESS_DIR / f"moser_cube_n{n}_best.txt.xz"
        vals, sha = load_strict_xz(path, n)
        if len(vals) != expected_size:
            raise AssertionError(f"n={n}: size mismatch")
        check_cells_bins(n, vals, db)
    print("VERIFIER A + RECONSTRUCTION PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
