#!/usr/bin/env python3
"""Exact rational generator and verifier for T7 (AllOK) and R++ (RppAllOK) budget tables.

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24662550`), specifically `audit/t7_tables.py` and
`lean/LRC17/LonelyRunner/BudgetTables.lean`, extended across `n = 15..20` (`k = 16..21`)
and upgraded with Lemma R++ (`phiUpQ`, `rppRadQ`, `withinRppQ`, `RppAllOK`).

Uses exact `fractions.Fraction` arithmetic throughout (no floating-point rounding).
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import os
from pathlib import Path
import re
import time
from typing import Dict, List, Sequence, Tuple

DEFAULT_WORKERS = min(4, max(1, (os.cpu_count() or 4) // 2))


def gq(n: int) -> Fraction:
    return Fraction(1, n + 1)


def den(n: int, j: int, a: int) -> Fraction:
    return Fraction(n + 1 - j) - Fraction(a, 8)


def Rq(n: int, j: int, a: int) -> Fraction:
    return Fraction(1, 1) / den(n, j, a) - gq(n)


def withinQ(g: Fraction, R: Fraction, k: int, rho: int, m: int) -> bool:
    if 2 * g * k > rho:
        return False
    rhs = (rho - 2 * g * k) ** 2
    return 8 * (R ** 2) * k * m <= rhs


def all_ok(rho_min: int, n: int, j: int, s: int, a: int) -> bool:
    if den(n, j, a) <= 2:
        return False
    g = gq(n)
    R = Rq(n, j, a)
    for rho in range(rho_min, j - s + 2):
        for k in range(1, n - j - 2 + rho + 1):
            if not withinQ(g, R, k, rho, min(rho, j)):
                return False
    if not withinQ(g, R, n - s, j - s + 1, min(j - s + 1, j)):
        return False
    if s >= 1 and 2 * (R ** 2) > (Fraction(1, 2) - g) ** 2:
        return False
    return True


def speed_weight_q(t: Fraction) -> Fraction:
    return 1 + 2 * t - t * t


def rpp_g_q(n: int, k: int, t: Fraction) -> Fraction:
    num = 2 * k * t * t
    return num / (num + (n - k) * speed_weight_q(t))


def phi_cell_q(n: int, j: int, k: int, rho: int, M: int, m: int) -> Fraction:
    a = Fraction(m, M)
    b = Fraction(m + 1, M)
    return k * speed_weight_q(b) * min(Fraction(rho) - rpp_g_q(n, k, a), Fraction(j))


def phi_up_q(n: int, j: int, k: int, rho: int, M: int) -> Fraction:
    if n <= k:
        return Fraction(2 * k * min(rho, j))
    best = Fraction(0)
    for m in range(M):
        val = phi_cell_q(n, j, k, rho, M, m)
        if val > best:
            best = val
    return best


def rpp_rad_q(n: int, j: int, k: int, rho: int, M: int) -> Fraction:
    return min(Fraction(2 * k * min(rho, j)), phi_up_q(n, j, k, rho, M))


def precompute_rpp_rad(n: int, M: int) -> Dict[Tuple[int, int, int], Fraction]:
    cache: Dict[Tuple[int, int, int], Fraction] = {}
    for j in range(1, n - 1):
        for rho in range(1, j + 2):
            for k in range(1, n + 1):
                if k <= n - j - 2 + rho or k >= n - j:
                    cache[(j, k, rho)] = rpp_rad_q(n, j, k, rho, M)
    return cache


def rpp_all_ok(
    rho_min: int,
    n: int,
    j: int,
    s: int,
    a: int,
    M: int,
    rad_cache: Dict[Tuple[int, int, int], Fraction] | None = None,
) -> bool:
    if M <= 0 or den(n, j, a) <= 2:
        return False
    g = gq(n)
    R = Rq(n, j, a)
    R2_4 = 4 * (R ** 2)

    def get_rad(k: int, rho: int) -> Fraction:
        if rad_cache is not None and (j, k, rho) in rad_cache:
            return rad_cache[(j, k, rho)]
        return rpp_rad_q(n, j, k, rho, M)

    for rho in range(rho_min, j - s + 2):
        for k in range(1, n - j - 2 + rho + 1):
            if 2 * g * k > rho or R2_4 * get_rad(k, rho) > (rho - 2 * g * k) ** 2:
                return False
    rho_e = j - s + 1
    k_e = n - s
    if 2 * g * k_e > rho_e or R2_4 * get_rad(k_e, rho_e) > (rho_e - 2 * g * k_e) ** 2:
        return False
    if s >= 1 and 2 * (R ** 2) > (Fraction(1, 2) - g) ** 2:
        return False
    return True


def compute_n_tables(
    n: int, rho_min: int, M: int | None = None, a_max: int = 24
) -> Tuple[List[Tuple[int, int, int, int]], List[Tuple[int, int, int]]]:
    rad_cache = precompute_rpp_rad(n, M) if M is not None else None
    passing: List[Tuple[int, int, int, int]] = []
    none_list: List[Tuple[int, int, int]] = []
    for j in range(1, n - 1):
        for s in range(0, j + 1):
            ok_flags = []
            for a in range(a_max + 1):
                if M is None:
                    ok = all_ok(rho_min, n, j, s, a)
                else:
                    ok = rpp_all_ok(rho_min, n, j, s, a, M, rad_cache)
                ok_flags.append(ok)
            # Verify downward closure in a
            seen_false = False
            for a, ok in enumerate(ok_flags):
                if seen_false and ok:
                    raise AssertionError(
                        f"Non-monotone a for n={n}, j={j}, s={s}, rho_min={rho_min}, M={M}, a={a}"
                    )
                if not ok:
                    seen_false = True
            best = max((a for a, ok in enumerate(ok_flags) if ok), default=-1)
            if best >= 0:
                passing.append((n, j, s, best))
            else:
                none_list.append((n, j, s))
    return passing, none_list


# Exact Silver BudgetTables.lean reference data for n = 16, 17 (MIT-licensed, Zenodo 24662550)
SILVER_TABLE_A_16_17: List[Tuple[int, int, int, int]] = [
    (16, 13, 0, 0), (16, 13, 1, 0), (16, 13, 2, 0), (16, 13, 3, 0), (16, 13, 4, 0),
    (16, 13, 5, 0), (16, 13, 6, 0), (16, 13, 7, 0), (16, 13, 8, 0), (16, 13, 9, 0),
    (16, 13, 10, 0), (16, 13, 11, 0), (16, 13, 12, 0), (16, 14, 0, 2), (16, 14, 1, 1),
    (16, 14, 2, 1), (16, 14, 3, 1), (16, 14, 4, 1), (16, 14, 5, 1), (16, 14, 6, 1),
    (16, 14, 7, 1), (16, 14, 8, 0), (16, 14, 9, 0), (16, 14, 10, 0), (17, 14, 0, 0),
    (17, 14, 1, 0), (17, 14, 2, 0), (17, 14, 3, 0), (17, 14, 4, 0), (17, 14, 5, 0),
    (17, 14, 6, 0), (17, 14, 7, 0), (17, 14, 8, 0), (17, 14, 9, 0), (17, 14, 10, 0),
    (17, 14, 11, 0), (17, 14, 12, 0), (17, 14, 13, 0), (17, 15, 0, 2), (17, 15, 1, 1),
    (17, 15, 2, 1), (17, 15, 3, 1), (17, 15, 4, 1), (17, 15, 5, 1), (17, 15, 6, 1),
    (17, 15, 7, 1), (17, 15, 8, 0), (17, 15, 9, 0), (17, 15, 10, 0), (17, 15, 11, 0),
]

SILVER_TABLE_B_16_17: List[Tuple[int, int, int, int]] = [
    (16, 1, 0, 12), (16, 2, 0, 22), (16, 2, 1, 11), (16, 3, 0, 24), (16, 3, 1, 24),
    (16, 3, 2, 14), (16, 4, 0, 24), (16, 4, 1, 24), (16, 4, 2, 24), (16, 4, 3, 16),
    (16, 5, 0, 24), (16, 5, 1, 24), (16, 5, 2, 24), (16, 5, 3, 24), (16, 5, 4, 17),
    (16, 6, 0, 23), (16, 6, 1, 23), (16, 6, 2, 23), (16, 6, 3, 23), (16, 6, 4, 23),
    (16, 6, 5, 16), (16, 7, 0, 21), (16, 7, 1, 21), (16, 7, 2, 21), (16, 7, 3, 21),
    (16, 7, 4, 21), (16, 7, 5, 21), (16, 7, 6, 15), (16, 8, 0, 19), (16, 8, 1, 19),
    (16, 8, 2, 19), (16, 8, 3, 19), (16, 8, 4, 19), (16, 8, 5, 19), (16, 8, 6, 19),
    (16, 8, 7, 13), (16, 9, 0, 16), (16, 9, 1, 16), (16, 9, 2, 16), (16, 9, 3, 16),
    (16, 9, 4, 16), (16, 9, 5, 16), (16, 9, 6, 16), (16, 9, 7, 16), (16, 9, 8, 11),
    (16, 10, 0, 14), (16, 10, 1, 14), (16, 10, 2, 14), (16, 10, 3, 14), (16, 10, 4, 14),
    (16, 10, 5, 14), (16, 10, 6, 14), (16, 10, 7, 14), (16, 10, 8, 14), (16, 10, 9, 8),
    (16, 11, 0, 11), (16, 11, 1, 11), (16, 11, 2, 11), (16, 11, 3, 11), (16, 11, 4, 11),
    (16, 11, 5, 11), (16, 11, 6, 11), (16, 11, 7, 11), (16, 11, 8, 11), (16, 11, 9, 11),
    (16, 11, 10, 6), (16, 12, 0, 8), (16, 12, 1, 8), (16, 12, 2, 8), (16, 12, 3, 8),
    (16, 12, 4, 8), (16, 12, 5, 8), (16, 12, 6, 8), (16, 12, 7, 8), (16, 12, 8, 8),
    (16, 12, 9, 8), (16, 12, 10, 8), (16, 12, 11, 3), (16, 13, 0, 5), (16, 13, 1, 5),
    (16, 13, 2, 5), (16, 13, 3, 5), (16, 13, 4, 5), (16, 13, 5, 5), (16, 13, 6, 5),
    (16, 13, 7, 5), (16, 13, 8, 5), (16, 13, 9, 5), (16, 13, 10, 5), (16, 13, 11, 3),
    (16, 13, 12, 0), (16, 14, 0, 2), (16, 14, 1, 1), (16, 14, 2, 1), (16, 14, 3, 1),
    (16, 14, 4, 1), (16, 14, 5, 1), (16, 14, 6, 1), (16, 14, 7, 1), (16, 14, 8, 0),
    (16, 14, 9, 0), (16, 14, 10, 0), (17, 1, 0, 13), (17, 2, 0, 24), (17, 2, 1, 12),
    (17, 3, 0, 24), (17, 3, 1, 24), (17, 3, 2, 16), (17, 4, 0, 24), (17, 4, 1, 24),
    (17, 4, 2, 24), (17, 4, 3, 18), (17, 5, 0, 24), (17, 5, 1, 24), (17, 5, 2, 24),
    (17, 5, 3, 24), (17, 5, 4, 18), (17, 6, 0, 24), (17, 6, 1, 24), (17, 6, 2, 24),
    (17, 6, 3, 24), (17, 6, 4, 24), (17, 6, 5, 18), (17, 7, 0, 24), (17, 7, 1, 24),
    (17, 7, 2, 24), (17, 7, 3, 24), (17, 7, 4, 24), (17, 7, 5, 24), (17, 7, 6, 17),
    (17, 8, 0, 22), (17, 8, 1, 22), (17, 8, 2, 22), (17, 8, 3, 22), (17, 8, 4, 22),
    (17, 8, 5, 22), (17, 8, 6, 22), (17, 8, 7, 16), (17, 9, 0, 19), (17, 9, 1, 19),
    (17, 9, 2, 19), (17, 9, 3, 19), (17, 9, 4, 19), (17, 9, 5, 19), (17, 9, 6, 19),
    (17, 9, 7, 19), (17, 9, 8, 14), (17, 10, 0, 17), (17, 10, 1, 17), (17, 10, 2, 17),
    (17, 10, 3, 17), (17, 10, 4, 17), (17, 10, 5, 17), (17, 10, 6, 17), (17, 10, 7, 17),
    (17, 10, 8, 17), (17, 10, 9, 11), (17, 11, 0, 14), (17, 11, 1, 14), (17, 11, 2, 14),
    (17, 11, 3, 14), (17, 11, 4, 14), (17, 11, 5, 14), (17, 11, 6, 14), (17, 11, 7, 14),
    (17, 11, 8, 14), (17, 11, 9, 14), (17, 11, 10, 9), (17, 12, 0, 11), (17, 12, 1, 11),
    (17, 12, 2, 11), (17, 12, 3, 11), (17, 12, 4, 11), (17, 12, 5, 11), (17, 12, 6, 11),
    (17, 12, 7, 11), (17, 12, 8, 11), (17, 12, 9, 11), (17, 12, 10, 11), (17, 12, 11, 6),
    (17, 13, 0, 8), (17, 13, 1, 8), (17, 13, 2, 8), (17, 13, 3, 8), (17, 13, 4, 8),
    (17, 13, 5, 8), (17, 13, 6, 8), (17, 13, 7, 8), (17, 13, 8, 8), (17, 13, 9, 8),
    (17, 13, 10, 8), (17, 13, 11, 8), (17, 13, 12, 3), (17, 14, 0, 4), (17, 14, 1, 4),
    (17, 14, 2, 4), (17, 14, 3, 4), (17, 14, 4, 4), (17, 14, 5, 4), (17, 14, 6, 4),
    (17, 14, 7, 4), (17, 14, 8, 4), (17, 14, 9, 4), (17, 14, 10, 4), (17, 14, 11, 4),
    (17, 14, 12, 3), (17, 14, 13, 0), (17, 15, 0, 2), (17, 15, 1, 1), (17, 15, 2, 1),
    (17, 15, 3, 1), (17, 15, 4, 1), (17, 15, 5, 1), (17, 15, 6, 1), (17, 15, 7, 1),
    (17, 15, 8, 0), (17, 15, 9, 0), (17, 15, 10, 0), (17, 15, 11, 0),
]


def verify_silver_16_17() -> None:
    a16, _ = compute_n_tables(16, 1, None)
    a17, _ = compute_n_tables(17, 1, None)
    b16, _ = compute_n_tables(16, 2, None)
    b17, _ = compute_n_tables(17, 2, None)
    assert a16 + a17 == SILVER_TABLE_A_16_17, "Mismatch against Silver tableA!"
    assert b16 + b17 == SILVER_TABLE_B_16_17, "Mismatch against Silver tableB!"


def _compute_tables_for_n(args: Tuple[int, int]) -> Tuple[
    int,
    List[Tuple[int, int, int, int]], List[Tuple[int, int, int]],
    List[Tuple[int, int, int, int]], List[Tuple[int, int, int]],
    List[Tuple[int, int, int, int]], List[Tuple[int, int, int]],
    List[Tuple[int, int, int, int]], List[Tuple[int, int, int]],
]:
    n, M = args
    tA, tA_none = compute_n_tables(n, 1, None)
    tB, tB_none = compute_n_tables(n, 2, None)
    tRA, tRA_none = compute_n_tables(n, 1, M)
    tRB, tRB_none = compute_n_tables(n, 2, M)
    return n, tA, tA_none, tB, tB_none, tRA, tRA_none, tRB, tRB_none


def compute_tables_range(
    n_values: Sequence[int], M: int = 16, workers: int = DEFAULT_WORKERS
) -> List[Tuple[
    int,
    List[Tuple[int, int, int, int]], List[Tuple[int, int, int]],
    List[Tuple[int, int, int, int]], List[Tuple[int, int, int]],
    List[Tuple[int, int, int, int]], List[Tuple[int, int, int]],
    List[Tuple[int, int, int, int]], List[Tuple[int, int, int]],
]]:
    tasks = [(n, M) for n in sorted(n_values)]
    if workers > 1 and len(tasks) > 1:
        with ProcessPoolExecutor(max_workers=workers) as executor:
            results = list(executor.map(_compute_tables_for_n, tasks))
    else:
        results = [_compute_tables_for_n(t) for t in tasks]
    results.sort(key=lambda row: row[0])
    return results


def verify_silver_16_17_from_results(
    results: Sequence[Tuple[int, ...]] | None = None
) -> None:
    if results is not None:
        by_n = {row[0]: row for row in results}
        if 16 in by_n and 17 in by_n:
            assert by_n[16][1] + by_n[17][1] == SILVER_TABLE_A_16_17, "Mismatch against Silver tableA!"
            assert by_n[16][3] + by_n[17][3] == SILVER_TABLE_B_16_17, "Mismatch against Silver tableB!"
            return
    verify_silver_16_17()


def format_list(items: List[Tuple[int, ...]], per_line: int = 5, indent: str = "  ") -> str:
    if not items:
        return "[]"
    lines = []
    for i in range(0, len(items), per_line):
        chunk = ", ".join(str(x) for x in items[i : i + per_line])
        lines.append(chunk)
    body = (",\n" + indent + " ").join(lines)
    return f"[{body}]"


def emit_lean_tables(M: int = 16, n_values: Sequence[int] = tuple(range(15, 21)), workers: int = DEFAULT_WORKERS) -> str:
    chunks: List[str] = []
    results = compute_tables_range(n_values, M=M, workers=workers)
    verify_silver_16_17_from_results(results)
    for n, tA, tA_none, tB, tB_none, tRA, tRA_none, tRB, tRB_none in results:
        k_val = n + 1

        chunks.append(f"/-! ### Tables for `n = {n}` (`k = {k_val}`, `M = {M}`) -/")
        chunks.append("")
        chunks.append(f"/-- Standard T7 Table A (`ρmin = 1`, `n = {n}`): `(n, j, s, 8σ_max)`. -/")
        chunks.append(f"def tableA_{n} : List (ℕ × ℕ × ℕ × ℕ) :=\n  {format_list(tA)}")
        chunks.append("")
        chunks.append(f"/-- Triples failing standard T7 Table A at `σ = 0` (`n = {n}`). -/")
        chunks.append(f"def tableA_{n}_none : List (ℕ × ℕ × ℕ) :=\n  {format_list(tA_none, per_line=7)}")
        chunks.append("")
        chunks.append(f"/-- Standard T7 Table B (`ρmin = 2`, `n = {n}`): `(n, j, s, 8σ_max)`. -/")
        chunks.append(f"def tableB_{n} : List (ℕ × ℕ × ℕ × ℕ) :=\n  {format_list(tB)}")
        chunks.append("")
        chunks.append(f"/-- Triples failing standard T7 Table B at `σ = 0` (`n = {n}`). -/")
        chunks.append(f"def tableB_{n}_none : List (ℕ × ℕ × ℕ) :=\n  {format_list(tB_none, per_line=7)}")
        chunks.append("")
        chunks.append(f"/-- Lemma R++ Table A (`ρmin = 1`, `n = {n}`, `M = {M}`): `(n, j, s, 8σ_max)`. -/")
        chunks.append(f"def tableRppA_{n} : List (ℕ × ℕ × ℕ × ℕ) :=\n  {format_list(tRA)}")
        chunks.append("")
        chunks.append(f"/-- Triples failing R++ Table A at `σ = 0` (`n = {n}`, `M = {M}`). -/")
        chunks.append(f"def tableRppA_{n}_none : List (ℕ × ℕ × ℕ) :=\n  {format_list(tRA_none, per_line=7)}")
        chunks.append("")
        chunks.append(f"/-- Lemma R++ Table B (`ρmin = 2`, `n = {n}`, `M = {M}`): `(n, j, s, 8σ_max)`. -/")
        chunks.append(f"def tableRppB_{n} : List (ℕ × ℕ × ℕ × ℕ) :=\n  {format_list(tRB)}")
        chunks.append("")
        chunks.append(f"/-- Triples failing R++ Table B at `σ = 0` (`n = {n}`, `M = {M}`). -/")
        chunks.append(f"def tableRppB_{n}_none : List (ℕ × ℕ × ℕ) :=\n  {format_list(tRB_none, per_line=7)}")
        chunks.append("")
        # Kernel-verified theorems for this n
        chunks.extend([
            f"set_option maxRecDepth 200000 in",
            f"theorem tableA_{n}_pass :",
            f"    ∀ e ∈ tableA_{n}, WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 := by",
            f"  refine allOKPassTableFast_sound 1 tableA_{n} ?_",
            f"  decide +kernel",
            "",
            f"set_option maxRecDepth 200000 in",
            f"theorem tableA_{n}_max :",
            f"    ∀ e ∈ tableA_{n},",
            f"      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by",
            f"  refine allOK_max_sound 1 tableA_{n} ?_",
            f"  decide +kernel",
            "",
            f"set_option maxRecDepth 200000 in",
            f"theorem tableA_{n}_none_fails :",
            f"    ∀ e ∈ tableA_{n}_none, ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2 0 := by",
            f"  refine allOK_none_sound 1 tableA_{n}_none ?_",
            f"  decide +kernel",
            "",
            f"set_option maxRecDepth 200000 in",
            f"theorem tableB_{n}_pass :",
            f"    ∀ e ∈ tableB_{n}, WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 := by",
            f"  refine allOKPassTableFast_sound 2 tableB_{n} ?_",
            f"  decide +kernel",
            "",
            f"set_option maxRecDepth 200000 in",
            f"theorem tableB_{n}_max :",
            f"    ∀ e ∈ tableB_{n},",
            f"      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by",
            f"  refine allOK_max_sound 2 tableB_{n} ?_",
            f"  decide +kernel",
            "",
            f"set_option maxRecDepth 200000 in",
            f"theorem tableB_{n}_none_fails :",
            f"    ∀ e ∈ tableB_{n}_none, ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2 0 := by",
            f"  refine allOK_none_sound 2 tableB_{n}_none ?_",
            f"  decide +kernel",
            "",
            f"set_option maxRecDepth 200000 in",
            f"theorem tableRppA_{n}_pass :",
            f"    ∀ e ∈ tableRppA_{n}, RppAllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 {M} := by",
            f"  refine rppPassTableFast_sound 1 {M} (by norm_num) tableRppA_{n} ?_",
            f"  decide +kernel",
            "",
            f"set_option maxRecDepth 200000 in",
            f"theorem tableRppA_{n}_max :",
            f"    ∀ e ∈ tableRppA_{n},",
            f"      e.2.2.2 = 24 ∨ ¬ RppAllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) {M} := by",
            f"  refine rppAllOK_max_sound 1 {M} (by norm_num) tableRppA_{n} ?_",
            f"  decide +kernel",
            "",
            f"set_option maxRecDepth 200000 in",
            f"theorem tableRppA_{n}_none_fails :",
            f"    ∀ e ∈ tableRppA_{n}_none, ¬ RppAllOK 1 e.1 e.2.1 e.2.2 0 {M} := by",
            f"  refine rppAllOK_none_sound 1 {M} (by norm_num) tableRppA_{n}_none ?_",
            f"  decide +kernel",
            "",
            f"set_option maxRecDepth 200000 in",
            f"theorem tableRppB_{n}_pass :",
            f"    ∀ e ∈ tableRppB_{n}, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 {M} := by",
            f"  refine rppPassTableFast_sound 2 {M} (by norm_num) tableRppB_{n} ?_",
            f"  decide +kernel",
            "",
            f"set_option maxRecDepth 200000 in",
            f"theorem tableRppB_{n}_max :",
            f"    ∀ e ∈ tableRppB_{n},",
            f"      e.2.2.2 = 24 ∨ ¬ RppAllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) {M} := by",
            f"  refine rppAllOK_max_sound 2 {M} (by norm_num) tableRppB_{n} ?_",
            f"  decide +kernel",
            "",
            f"set_option maxRecDepth 200000 in",
            f"theorem tableRppB_{n}_none_fails :",
            f"    ∀ e ∈ tableRppB_{n}_none, ¬ RppAllOK 2 e.1 e.2.1 e.2.2 0 {M} := by",
            f"  refine rppAllOK_none_sound 2 {M} (by norm_num) tableRppB_{n}_none ?_",
            f"  decide +kernel",
            "",
        ])
    return "\n".join(chunks)


def print_summary(
    M: int = 16, n_values: Sequence[int] = tuple(range(15, 21)), workers: int = DEFAULT_WORKERS
) -> None:
    t0 = time.time()
    results = compute_tables_range(n_values, M=M, workers=workers)
    verify_silver_16_17_from_results(results)
    print("Silver BudgetTables.lean exact match (n = 16, 17): VERIFIED")
    print(f"Grid resolution comparison (M = {M} vs standard AllOK, n = {n_values[0]}..{n_values[-1]}):")
    print("n  | k  | A pass/none | RppA pass/none | sum_a A->RppA | B pass/none | RppB pass/none | sum_a B->RppB | max_lift_B")
    print("-" * 112)
    tot_a_pass = tot_ra_pass = tot_b_pass = tot_rb_pass = 0
    tot_a_sum = tot_ra_sum = tot_b_sum = tot_rb_sum = 0
    for n, tA, tA_n, tB, tB_n, tRA, tRA_n, tRB, tRB_n in results:
        sA = sum(x[3] for x in tA)
        sRA = sum(x[3] for x in tRA)
        sB = sum(x[3] for x in tB)
        sRB = sum(x[3] for x in tRB)
        tot_a_pass += len(tA); tot_ra_pass += len(tRA)
        tot_b_pass += len(tB); tot_rb_pass += len(tRB)
        tot_a_sum += sA; tot_ra_sum += sRA
        tot_b_sum += sB; tot_rb_sum += sRB
        dB = {(x[1], x[2]): x[3] for x in tB}
        max_lift = max((x[3] - dB.get((x[1], x[2]), -1)) for x in tRB)
        print(
            f"{n:2d} | {n+1:2d} | {len(tA):3d}/{len(tA_n):3d}     | {len(tRA):3d}/{len(tRA_n):3d}        |"
            f" {sA:3d} -> {sRA:3d}    | {len(tB):3d}/{len(tB_n):3d}     | {len(tRB):3d}/{len(tRB_n):3d}        |"
            f" {sB:4d} -> {sRB:4d}  | +{max_lift} (a)"
        )
    print("-" * 112)
    print(
        f"TOT| -- | {tot_a_pass:3d}/--      | {tot_ra_pass:3d}/--         |"
        f" {tot_a_sum:3d} -> {tot_ra_sum:3d}    | {tot_b_pass:3d}/--      | {tot_rb_pass:3d}/--         |"
        f" {tot_b_sum:4d} -> {tot_rb_sum:4d}  | ({time.time()-t0:.2f}s)"
    )


def verify_lean_file(
    lean_path: Path, M: int = 16, n_values: Sequence[int] = tuple(range(15, 21)), workers: int = DEFAULT_WORKERS
) -> None:
    txt = lean_path.read_text()
    results = compute_tables_range(n_values, M=M, workers=workers)
    verify_silver_16_17_from_results(results)

    def parse_list(name: str) -> List[Tuple[int, ...]]:
        m = re.search(rf"def {re.escape(name)} : List [^\n]+:=\s*\[(.*?)\]", txt, re.S)
        if not m:
            raise AssertionError(f"Missing table {name} in {lean_path}")
        body = m.group(1).strip()
        if not body:
            return []
        return [tuple(int(v.strip()) for v in t.split(",")) for t in re.findall(r"\(([^)]+)\)", body)]

    for n, tA, tA_n, tB, tB_n, tRA, tRA_n, tRB, tRB_n in results:
        assert parse_list(f"tableA_{n}") == tA, f"Mismatch in tableA_{n}"
        assert parse_list(f"tableA_{n}_none") == tA_n, f"Mismatch in tableA_{n}_none"
        assert parse_list(f"tableB_{n}") == tB, f"Mismatch in tableB_{n}"
        assert parse_list(f"tableB_{n}_none") == tB_n, f"Mismatch in tableB_{n}_none"
        assert parse_list(f"tableRppA_{n}") == tRA, f"Mismatch in tableRppA_{n}"
        assert parse_list(f"tableRppA_{n}_none") == tRA_n, f"Mismatch in tableRppA_{n}_none"
        assert parse_list(f"tableRppB_{n}") == tRB, f"Mismatch in tableRppB_{n}"
        assert parse_list(f"tableRppB_{n}_none") == tRB_n, f"Mismatch in tableRppB_{n}_none"
    print(f"Verified all {8 * len(results)} tables in {lean_path} against exact Fraction arithmetic (M={M})!")


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate/verify T7 and R++ budget tables for n=15..20 (or n=6..14 with --low).")
    parser.add_argument("--M", type=int, default=16, help="Grid resolution M for R++ (default: 16)")
    parser.add_argument("--low", action="store_true", help="Use lower range n = 6..14 instead of n = 15..20")
    parser.add_argument("--dry-run", action="store_true", help="Compute tables in memory and report count/timing without emitting Lean")
    parser.add_argument("--emit-lean", action="store_true", help="Print Lean table definitions & theorems")
    parser.add_argument("--verify-lean", type=Path, help="Verify all tables inside a BudgetTablesExt.lean or BudgetTablesLow.lean file")
    parser.add_argument(
        "--workers",
        type=int,
        default=DEFAULT_WORKERS,
        help=f"Max worker processes across n (default: {DEFAULT_WORKERS}; 1 runs sequentially)",
    )
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be >= 1")

    n_values = tuple(range(6, 15)) if args.low else tuple(range(15, 21))

    if args.verify_lean is not None:
        verify_lean_file(args.verify_lean, M=args.M, n_values=n_values, workers=args.workers)
    elif args.dry_run:
        t0 = time.time()
        results = compute_tables_range(n_values, M=args.M, workers=args.workers)
        verify_silver_16_17_from_results(results)
        print(f"Dry-run computed {8 * len(results)} tables for n={n_values[0]}..{n_values[-1]} (M={args.M}, workers={args.workers}) in {time.time() - t0:.2f}s")
    elif args.emit_lean:
        print(emit_lean_tables(M=args.M, n_values=n_values, workers=args.workers))
    else:
        print_summary(M=args.M, n_values=n_values, workers=args.workers)


if __name__ == "__main__":
    main()
