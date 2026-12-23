#!/usr/bin/env python3
"""
Independent Verifier A (Pure Python, Exact Integer Arithmetic, Zero Floats)
for n = 14 (1,794,388), n = 15 (5,322,050), and n = 16 (15,455,606).
Strictly validates cell & binary mask files, checks distinctness and bounds,
verifies exact multinomial cardinality, exhaustively checks ALL cell-lines (b0 >= 1)
and ALL binary mask pairs (b0 == 0), and runs dual negative controls.
"""

import ast
import hashlib
import math
from collections import Counter

TARGETS = [
    (14, 1794388, 1794184, 204,
     "witnesses/moser_cube_n14_cells.txt",
     "witnesses/moser_cube_n14_masks.txt"),
    (15, 5322050, 5321766, 284,
     "witnesses/moser_cube_n15_cells.txt",
     "witnesses/moser_cube_n15_masks.txt"),
    (16, 15455606, 15455224, 382,
     "witnesses/moser_cube_n16_cells.txt",
     "witnesses/moser_cube_n16_masks.txt"),
]


def sha256_file(path: str) -> str:
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def check_cell_lines(n: int, cell_set: set[tuple[int, int, int]]) -> tuple[int, tuple | None]:
    viols = 0
    first = None
    for a0 in range(n + 1):
        for b0 in range(1, n + 1 - a0):
            for c0 in range(n + 1 - a0 - b0):
                k = n - a0 - b0 - c0
                if k < 1:
                    continue
                mid = (a0, b0 + k, c0)
                if mid not in cell_set:
                    continue
                for k0 in range(k + 1):
                    k2 = k - k0
                    e1 = (a0 + k0, b0, c0 + k2)
                    e2 = (a0 + k2, b0, c0 + k0)
                    if e1 in cell_set and e2 in cell_set:
                        viols += 1
                        if first is None:
                            first = (e1, mid, e2)
    return viols, first


def check_bin_pairs(n: int, cell_set: set[tuple[int, int, int]], masks: list[int]) -> tuple[int, tuple | None]:
    viols = 0
    first = None
    M = len(masks)
    for i in range(M):
        m1 = masks[i]
        for j in range(i + 1, M):
            m2 = masks[j]
            b_y = (m1 ^ m2).bit_count()
            c_y = (m1 & m2).bit_count()
            a_y = n - b_y - c_y
            if (a_y, b_y, c_y) in cell_set:
                viols += 1
                if first is None:
                    first = (m1, m2, (a_y, b_y, c_y))
    return viols, first


def main():
    for n, exp_total, exp_bge1, exp_bin, cpath, bpath in TARGETS:
        print("=" * 78)
        print(f"VERIFIER A (Exact Algebraic Cell+Binary Audit) — n = {n}")
        print(f"Cells file: {cpath} (SHA-256: {sha256_file(cpath)})")
        print(f"Bins  file: {bpath} (SHA-256: {sha256_file(bpath)})")

        with open(cpath) as f:
            raw_cells = ast.literal_eval(f.read().strip())
        ignored_b0 = [t for t in raw_cells if t[1] == 0]
        cells = [tuple(t) for t in raw_cells if t[1] >= 1]
        assert len(cells) == len(set(cells)), "Duplicate cell!"
        for a, b, c in cells:
            assert isinstance(a, int) and isinstance(b, int) and isinstance(c, int)
            assert a >= 0 and b >= 1 and c >= 0 and a + b + c == n
        bge1_pts = sum(math.factorial(n) // (math.factorial(a) * math.factorial(b) * math.factorial(c))
                       for a, b, c in cells)
        assert bge1_pts == exp_bge1, f"b>=1 count mismatch: {bge1_pts} != {exp_bge1}"

        with open(bpath) as f:
            lines = f.read().splitlines()
        masks = []
        for lineno, line in enumerate(lines, 1):
            s = line.strip()
            if not s or not s.isdigit() or s != line:
                raise ValueError(f"{bpath}:{lineno}: invalid mask {line!r}")
            m = int(s)
            if not (0 <= m < (1 << n)):
                raise ValueError(f"{bpath}:{lineno}: mask {m} out of [0, 2^{n})")
            masks.append(m)
        assert len(masks) == len(set(masks)), f"Duplicate binary masks in {bpath}!"
        assert len(masks) == exp_bin, f"Binary count mismatch: {len(masks)} != {exp_bin}"
        is_sorted = all(masks[i] < masks[i + 1] for i in range(len(masks) - 1))
        total = bge1_pts + len(masks)
        assert total == exp_total, f"Total mismatch: {total} != {exp_total}"

        print(f"Ignored b=0 entries in cells file: {ignored_b0}")
        print(f"Full b >= 1 cells: {len(cells)} cells, exact multinomial sum = {bge1_pts:,}")
        print(f"Binary b == 0 masks: {len(masks)} distinct in [0, 2^{n}), strictly sorted={is_sorted}")
        print(f"Binary weight distribution (#2s): {dict(sorted(Counter(m.bit_count() for m in masks).items()))}")
        print(f"TOTAL |S_{n}| = {bge1_pts:,} + {len(masks)} = {total:,} (expected {exp_total:,})")

        cell_set = set(cells)
        cv, cfirst = check_cell_lines(n, cell_set)
        bv, bfirst = check_bin_pairs(n, cell_set, masks)
        print(f"Cell-line violations (all b0 >= 1 5-tuples): {cv}")
        print(f"Binary-pair midpoint violations (all C({len(masks)},2) = {len(masks)*(len(masks)-1)//2:,} pairs): {bv}")
        assert cv == 0 and bv == 0, f"VIOLATIONS FOUND: cell={cfirst}, bin={bfirst}"

        # Negative Control 1: add a cell that completes a 3-point cell line
        nc1_added = None
        for a in range(n + 1):
            for b in range(1, n + 1 - a):
                c = n - a - b
                if (a, b, c) not in cell_set:
                    v_nc, f_nc = check_cell_lines(n, cell_set | {(a, b, c)})
                    if v_nc > 0:
                        nc1_added = ((a, b, c), v_nc, f_nc)
                        break
            if nc1_added:
                break
        assert nc1_added is not None
        print(f"Negative Control 1 (add forbidden cell {nc1_added[0]}): caught {nc1_added[1]} violation(s), first={nc1_added[2]}")

        # Negative Control 2: add a synthetic binary mask whose midpoint with masks[0] lands in cell_set
        m0 = masks[0]
        # Find a mask m_syn not in masks such that (m0, m_syn) has midpoint in cell_set
        mask_set = set(masks)
        nc2_found = None
        for m_syn in range(1 << n):
            if m_syn in mask_set:
                continue
            b_y = (m0 ^ m_syn).bit_count()
            c_y = (m0 & m_syn).bit_count()
            a_y = n - b_y - c_y
            if (a_y, b_y, c_y) in cell_set:
                v2, f2 = check_bin_pairs(n, cell_set, masks + [m_syn])
                assert v2 >= 1
                nc2_found = (m_syn, v2, f2)
                break
        assert nc2_found is not None
        print(f"Negative Control 2 (add forbidden mask {nc2_found[0]}): caught {nc2_found[1]} violation(s), first={nc2_found[2]}")


if __name__ == "__main__":
    main()
