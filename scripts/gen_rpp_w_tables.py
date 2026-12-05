#!/usr/bin/env python3
"""Exact rational generator and verifier for W-sliced R++ budget tables (`BudgetTablesW.lean`).

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`).

Computes maximal `RppAllOKW` shifts `a(n, j, s, W_hi)` at grid resolution `M = 64` for
`n ∈ {17, 18, 19, 20}`, `ρmin = 2`, across the adaptive rational `W_hi` grid covering `(1/2, n/2]`.
Uses exact `fractions.Fraction` arithmetic throughout (no floating-point rounding) and
parallelizes across `(n, W_hi)` slices with bounded `ProcessPoolExecutor`.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import os
from pathlib import Path
import time
from typing import Dict, List, Sequence, Tuple

DEFAULT_WORKERS = min(8, max(1, (os.cpu_count() or 2) // 2))

BASE_W_GRID: List[Fraction] = [
    Fraction(5, 8),
    Fraction(3, 4),
    Fraction(7, 8),
    Fraction(1, 1),
    Fraction(9, 8),
    Fraction(5, 4),
    Fraction(11, 8),
    Fraction(3, 2),
    Fraction(13, 8),
    Fraction(7, 4),
    Fraction(15, 8),
    Fraction(2, 1),
    Fraction(17, 8),
    Fraction(9, 4),
    Fraction(19, 8),
    Fraction(5, 2),
    Fraction(21, 8),
    Fraction(11, 4),
    Fraction(23, 8),
    Fraction(3, 1),
    Fraction(13, 4),
    Fraction(7, 2),
    Fraction(15, 4),
    Fraction(4, 1),
    Fraction(9, 2),
    Fraction(5, 1),
    Fraction(11, 2),
    Fraction(6, 1),
    Fraction(7, 1),
    Fraction(9, 1),
]


def w_grid_for_n(n: int) -> List[Fraction]:
    grid = list(BASE_W_GRID)
    if n == 19:
        grid.append(Fraction(19, 2))
    elif n == 20:
        grid.append(Fraction(19, 2))
        grid.append(Fraction(10, 1))
    return grid


def gq(n: int) -> Fraction:
    return Fraction(1, n + 1)


def den(n: int, j: int, a: int) -> Fraction:
    return Fraction(n + 1 - j) - Fraction(a, 8)


def Rq(n: int, j: int, a: int) -> Fraction:
    return Fraction(1, 1) / den(n, j, a) - gq(n)


def speed_weight_q(t: Fraction) -> Fraction:
    return 1 + 2 * t - t * t


def rpp_gw_q(n: int, k: int, W_hi: Fraction, t: Fraction) -> Fraction:
    if W_hi <= 0:
        return Fraction(0)
    wF = Fraction(k) * (t * t / speed_weight_q(t))
    return wF / min(W_hi, wF + Fraction(n - k, 2))


def phi_cell_w_q(n: int, j: int, k: int, rho: int, M: int, W_hi: Fraction, m: int) -> Fraction:
    a = Fraction(m, M)
    b = Fraction(m + 1, M)
    if Fraction(k) * a * a > W_hi * speed_weight_q(a):
        return Fraction(0)
    return k * speed_weight_q(b) * min(Fraction(rho) - rpp_gw_q(n, k, W_hi, a), Fraction(j))


def phi_up_w_q(n: int, j: int, k: int, rho: int, M: int, W_hi: Fraction) -> Fraction:
    if n <= k:
        return Fraction(2 * k * min(rho, j))
    best = Fraction(0)
    for m in range(M):
        val = phi_cell_w_q(n, j, k, rho, M, W_hi, m)
        if val > best:
            best = val
    return best


def rpp_rad_w_q(n: int, j: int, k: int, rho: int, M: int, W_hi: Fraction) -> Fraction:
    return min(Fraction(2 * k * min(rho, j)), phi_up_w_q(n, j, k, rho, M, W_hi))


def precompute_rpp_rad_w(n: int, M: int, W_hi: Fraction) -> Dict[Tuple[int, int, int], Fraction]:
    cache: Dict[Tuple[int, int, int], Fraction] = {}
    for j in range(1, n - 1):
        for rho in range(2, j + 2):
            for k in range(1, n + 1):
                if k <= n - j - 2 + rho or k >= n - j:
                    cache[(j, k, rho)] = rpp_rad_w_q(n, j, k, rho, M, W_hi)
    return cache


def rpp_all_ok_w(
    rho_min: int,
    n: int,
    j: int,
    s: int,
    a: int,
    M: int,
    W_hi: Fraction,
    rad_cache: Dict[Tuple[int, int, int], Fraction] | None = None,
) -> bool:
    if M <= 0 or den(n, j, a) <= 2:
        return False
    g = gq(n)
    R = Rq(n, j, a)
    R2_4 = 4 * (R * R)

    def get_rad(k: int, rho: int) -> Fraction:
        if rad_cache is not None and (j, k, rho) in rad_cache:
            return rad_cache[(j, k, rho)]
        return rpp_rad_w_q(n, j, k, rho, M, W_hi)

    for rho in range(rho_min, j - s + 2):
        for k in range(1, n - j - 2 + rho + 1):
            if 2 * g * k > rho or R2_4 * get_rad(k, rho) > (rho - 2 * g * k) ** 2:
                return False
    rho_e = j - s + 1
    k_e = n - s
    if 2 * g * k_e > rho_e or R2_4 * get_rad(k_e, rho_e) > (rho_e - 2 * g * k_e) ** 2:
        return False
    if s >= 1 and 2 * (R * R) > (Fraction(1, 2) - g) ** 2:
        return False
    return True


def compute_slice(task: Tuple[int, int, int, Fraction]) -> Tuple[int, Fraction, List[Tuple[int, int, int, int]]]:
    n, rho_min, M, W_hi = task
    rad_cache = precompute_rpp_rad_w(n, M, W_hi)
    passing: List[Tuple[int, int, int, int]] = []
    for j in range(1, n - 1):
        # Upper bound from 2 < den(n, j, a) = n + 1 - j - a/8 -> a <= 8*(n - j) - 9
        a_max = max(0, 8 * (n - j) - 9)
        prev_best = a_max
        for s in range(0, j):
            # Binary search or scan downward from prev_best (monotone in s and a)
            # First verify monotonicity & find max a <= a_max (using prev_best as hint, check prev_best+1 fails if < a_max)
            best = -1
            # Scan down from min(a_max, prev_best) first; if a == prev_best passes, check upward just in case
            hi = min(a_max, prev_best)
            if hi >= 0 and rpp_all_ok_w(rho_min, n, j, s, hi, M, W_hi, rad_cache):
                best = hi
                while best + 1 <= a_max and rpp_all_ok_w(rho_min, n, j, s, best + 1, M, W_hi, rad_cache):
                    best += 1
            else:
                # Binary search in [0, hi - 1]
                lo, r = 0, hi - 1
                while lo <= r:
                    mid = (lo + r) // 2
                    if rpp_all_ok_w(rho_min, n, j, s, mid, M, W_hi, rad_cache):
                        best = mid
                        lo = mid + 1
                    else:
                        r = mid - 1
            if best >= 0:
                passing.append((n, j, s, best))
                prev_best = best
            else:
                break
    return (n, W_hi, passing)


def sanity_check_18_unconstrained(M: int = 64) -> None:
    """Verify RppAllOKW at W_hi = 9 for n = 18 matches unconstrained RppAllOK (BudgetTablesExt)."""
    W_hi = Fraction(9, 1)
    rad_w = precompute_rpp_rad_w(18, M, W_hi)
    # Unconstrained rpp_g_q(n, k, t)
    for j in range(1, 17):
        for rho in range(2, j + 2):
            for k in range(1, 19):
                if k <= 18 - j - 2 + rho or k >= 18 - j:
                    # Compare rpp_rad_w_q against unconstrained rpp_rad_q
                    best_u = Fraction(0)
                    if 18 <= k:
                        best_u = Fraction(2 * k * min(rho, j))
                    else:
                        for m in range(M):
                            a = Fraction(m, M)
                            b = Fraction(m + 1, M)
                            num = 2 * k * a * a
                            gq_u = num / (num + (18 - k) * speed_weight_q(a))
                            val = k * speed_weight_q(b) * min(Fraction(rho) - gq_u, Fraction(j))
                            if val > best_u:
                                best_u = val
                    rad_u = min(Fraction(2 * k * min(rho, j)), best_u)
                    assert rad_w[(j, k, rho)] == rad_u, f"Mismatch at (18, j={j}, k={k}, rho={rho})"
    # Check tableRppB_M64_18 upgrades pass at M = 64, W_hi = 9, and check M = 16 at (18, 2, 1)
    assert rpp_all_ok_w(2, 18, 2, 0, 21, M, W_hi, rad_w)
    assert rpp_all_ok_w(2, 18, 2, 1, 21, M, W_hi, rad_w)
    assert not rpp_all_ok_w(2, 18, 2, 1, 21, 16, W_hi)


def format_tuples(rows: Sequence[Tuple[int, int, int, int]], indent: str = "  ") -> str:
    items = [f"({n}, {j}, {s}, {a})" for (n, j, s, a) in rows]
    lines: List[str] = []
    cur = indent + "["
    for idx, item in enumerate(items):
        sep = ", " if idx > 0 else ""
        if len(cur) + len(sep) + len(item) > 98:
            lines.append(cur + ",")
            cur = indent + " " + item
        else:
            cur += sep + item
    cur += "]"
    lines.append(cur)
    return "\n".join(lines)


def rat_lit(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"({q.numerator} : ℚ) / {q.denominator}"


def emit_lean(
    slices: List[Tuple[int, Fraction, List[Tuple[int, int, int, int]]]],
    M: int,
    rho_min: int,
) -> str:
    out: List[str] = []
    out.append("module")
    out.append("")
    out.append("public import LonelyRunner.Sieve.RppWSlice")
    out.append("")
    out.append("@[expose] public section")
    out.append("")
    out.append("/-!")
    out.append(f"# Kernel-Verified W-Sliced Lemma R++ Budget Tables (`n = 17..20`, `ρmin = {rho_min}`, `M = {M}`)")
    out.append("")
    out.append("Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`")
    out.append("(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`), generated")
    out.append("deterministically by `scripts/gen_rpp_w_tables.py`.")
    out.append("")
    out.append(f"Certifies maximal `RppAllOKW {rho_min} n j s a {M} W_hi` shifts across `n ∈ {{17, 18, 19, 20}}`")
    out.append("and the adaptive rational `W_hi` grid covering `(1/2, n/2]` via `rppPassTableFastW`,")
    out.append("`rppAllOKW_mono_W_hi`, and `decide +kernel`.")
    out.append("")
    out.append("All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,")
    out.append("zero `sorry`, and zero `native_decide`.")
    out.append("-/")
    out.append("")
    out.append("namespace LonelyRunner.BudgetTablesW")
    out.append("")
    out.append("open LonelyRunner.RppWSlice")
    out.append("")

    # Group slices by n
    by_n: Dict[int, List[Tuple[Fraction, List[Tuple[int, int, int, int]]]]] = {}
    for n, W_hi, rows in slices:
        by_n.setdefault(n, []).append((W_hi, rows))

    slice_names: List[Tuple[int, Fraction, str, str]] = []

    for n in sorted(by_n.keys()):
        n_slices = by_n[n]
        # Compute maximal W_hi for each distinct (n, j, s, a) row
        max_w_for_row: Dict[Tuple[int, int, int, int], Fraction] = {}
        for W_hi, rows in n_slices:
            for row in rows:
                if row not in max_w_for_row or W_hi > max_w_for_row[row]:
                    max_w_for_row[row] = W_hi

        # Bucket rows by their maximal W_hi, sorted by (j, s)
        by_wmax: Dict[Fraction, List[Tuple[int, int, int, int]]] = {}
        for row, wmax in max_w_for_row.items():
            by_wmax.setdefault(wmax, []).append(row)

        out.append(f"/-! ## Kernel-Certified Maximal-`W_hi` Base Chunks (`n = {n}`) -/")
        out.append("")

        cert_chunks: List[Tuple[Fraction, str, str]] = []
        for wmax in sorted(by_wmax.keys()):
            wrows = sorted(by_wmax[wmax])
            wp, wq = wmax.numerator, wmax.denominator
            # Split by groups of <= 2 distinct j values so each decide +kernel is fast
            by_j: Dict[int, List[Tuple[int, int, int, int]]] = {}
            for r in wrows:
                by_j.setdefault(r[1], []).append(r)
            j_keys = sorted(by_j.keys())
            chunks: List[List[Tuple[int, int, int, int]]] = []
            cur_chunk: List[Tuple[int, int, int, int]] = []
            cur_j_cnt = 0
            for j in j_keys:
                if cur_j_cnt >= 2 and cur_chunk:
                    chunks.append(cur_chunk)
                    cur_chunk = []
                    cur_j_cnt = 0
                cur_chunk.extend(by_j[j])
                cur_j_cnt += 1
            if cur_chunk:
                chunks.append(cur_chunk)

            for cidx, chunk in enumerate(chunks):
                cname = f"certRowsW_{n}_{wp}_{wq}_c{cidx}"
                cthm = f"{cname}_pass"
                cert_chunks.append((wmax, cname, cthm))
                out.append(f"def {cname} : List (ℕ × ℕ × ℕ × ℕ) :=")
                out.append(format_tuples(chunk))
                out.append("")
                out.append("set_option maxRecDepth 400000 in")
                out.append("set_option maxHeartbeats 800000 in")
                out.append(f"theorem {cthm} :")
                out.append(f"    ∀ e ∈ {cname}, RppAllOKW {rho_min} e.1 e.2.1 e.2.2.1 e.2.2.2 {M} ({rat_lit(wmax)}) := by")
                out.append(f"  have h := rppPassTableFastW_sound {rho_min} {M} {wp} {wq} (by norm_num) (by norm_num) (by norm_num) {cname} (by decide +kernel)")
                out.append(f"  rwa [show ((({wp} : ℕ) : ℚ) / (({wq} : ℕ) : ℚ)) = ({rat_lit(wmax)}) by norm_num] at h")
                out.append("")

        cert_list_name = f"certTableW_{n}"
        cert_thm_name = f"{cert_list_name}_pass"
        out.append(f"def {cert_list_name} : List (ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [")
        for idx, (wmax, cname, _) in enumerate(cert_chunks):
            comma = "," if idx + 1 < len(cert_chunks) else ""
            out.append(f"  ({rat_lit(wmax)}, {cname}){comma}")
        out.append("]")
        out.append("")
        out.append(f"theorem {cert_thm_name} :")
        out.append(f"    ∀ p ∈ {cert_list_name}, ∀ e ∈ p.2, RppAllOKW {rho_min} e.1 e.2.1 e.2.2.1 e.2.2.2 {M} p.1 := by")
        out.append("  intro p hp e he")
        out.append(f"  simp only [{cert_list_name}, List.mem_cons, List.not_mem_nil, or_false] at hp")
        out.append("  rcases hp with " + " | ".join("rfl" for _ in cert_chunks))
        for _, _, cthm in cert_chunks:
            out.append(f"  · exact {cthm} e he")
        out.append("")

        out.append(f"/-! ## Per-Slice Tables (`n = {n}`) -/")
        out.append("")
        for W_hi, rows in n_slices:
            wp, wq = W_hi.numerator, W_hi.denominator
            tbl_name = f"tableRppW_{n}_{wp}_{wq}"
            thm_name = f"{tbl_name}_pass"
            slice_names.append((n, W_hi, tbl_name, thm_name))

            out.append(f"/-- Maximal `RppAllOKW {rho_min}` shifts `(n, j, s, 8σ_max)` for `n = {n}`, `W_hi = {W_hi}`, `M = {M}`. -/")
            out.append(f"def {tbl_name} : List (ℕ × ℕ × ℕ × ℕ) :=")
            out.append(format_tuples(rows))
            out.append("")
            out.append(f"theorem {thm_name} :")
            out.append(f"    ∀ e ∈ {tbl_name}, RppAllOKW {rho_min} e.1 e.2.1 e.2.2.1 e.2.2.2 {M} ({rat_lit(W_hi)}) := by")
            out.append(f"  refine checkSliceFromCert_sound (by norm_num) {cert_thm_name} ?_")
            out.append("  decide +kernel")
            out.append("")

    # Master list of (n, W_hi, rows)
    out.append("/-- Master list of all verified `(n, W_hi, rows)` slices (`n = 17..20`, `M = 64`). -/")
    out.append("def rppWSliceTables : List (ℕ × ℚ × List (ℕ × ℕ × ℕ × ℕ)) := [")
    for idx, (n, W_hi, tbl_name, _) in enumerate(slice_names):
        comma = "," if idx + 1 < len(slice_names) else ""
        out.append(f"  ({n}, {rat_lit(W_hi)}, {tbl_name}){comma}")
    out.append("]")
    out.append("")
    out.append("/-- Global soundness of `rppWSliceTables`: every certified row satisfies `RppAllOKW`. -/")
    out.append("theorem rppAllOKW_table_sound :")
    out.append("    ∀ entry ∈ rppWSliceTables, ∀ e ∈ entry.2.2,")
    out.append(f"      RppAllOKW {rho_min} e.1 e.2.1 e.2.2.1 e.2.2.2 {M} entry.2.1 := by")
    out.append("  intro entry hentry e he")
    out.append("  simp only [rppWSliceTables, List.mem_cons, List.not_mem_nil, or_false] at hentry")
    out.append("  rcases hentry with " + " | ".join("rfl" for _ in slice_names))
    for _, _, _, thm_name in slice_names:
        out.append(f"  · exact {thm_name} e he")
    out.append("")
    out.append("/-- Lookup maximal shift `a` for `(n, j, s, W_hi)` in `rppWSliceTables`. -/")
    out.append("def lookupRppWShift (n j s : ℕ) (W_hi : ℚ) : Option ℕ :=")
    out.append("  match rppWSliceTables.find? (fun entry => entry.1 == n && entry.2.1 == W_hi) with")
    out.append("  | none => none")
    out.append("  | some entry =>")
    out.append("    match entry.2.2.find? (fun e => e.1 == n && e.2.1 == j && e.2.2.1 == s) with")
    out.append("    | none => none")
    out.append("    | some e => some e.2.2.2")
    out.append("")
    out.append("/-- Soundness of `lookupRppWShift`: any `some a` yields `RppAllOKW 2 n j s a 64 W_hi`. -/")
    out.append("theorem rppAllOKW_of_lookup {n j s a : ℕ} {W_hi : ℚ}")
    out.append("    (h : lookupRppWShift n j s W_hi = some a) :")
    out.append(f"    RppAllOKW {rho_min} n j s a {M} W_hi := by")
    out.append("  unfold lookupRppWShift at h")
    out.append("  cases hfind1 : rppWSliceTables.find? (fun entry => entry.1 == n && entry.2.1 == W_hi) with")
    out.append("  | none => rw [hfind1] at h; dsimp only at h; cases h")
    out.append("  | some entry =>")
    out.append("    rw [hfind1] at h")
    out.append("    dsimp only at h")
    out.append("    have hentry_mem : entry ∈ rppWSliceTables := List.mem_of_find?_eq_some hfind1")
    out.append("    have hentry_pred := List.find?_some hfind1")
    out.append("    simp only [Bool.and_eq_true, beq_iff_eq] at hentry_pred")
    out.append("    cases hfind2 : entry.2.2.find? (fun e => e.1 == n && e.2.1 == j && e.2.2.1 == s) with")
    out.append("    | none => rw [hfind2] at h; dsimp only at h; cases h")
    out.append("    | some e =>")
    out.append("      rw [hfind2] at h")
    out.append("      dsimp only at h")
    out.append("      simp only [Option.some.injEq] at h")
    out.append("      have he_mem : e ∈ entry.2.2 := List.mem_of_find?_eq_some hfind2")
    out.append("      have he_pred := List.find?_some hfind2")
    out.append("      simp only [Bool.and_eq_true, beq_iff_eq] at he_pred")
    out.append("      have hok := rppAllOKW_table_sound entry hentry_mem e he_mem")
    out.append("      rw [← hentry_pred.2, ← he_pred.1.1, ← he_pred.1.2, ← he_pred.2, ← h]")
    out.append("      exact hok")
    out.append("")
    out.append("/-- Specialization of `rppAllOKW_of_lookup` at `s = 0`. -/")
    out.append("theorem rppAllOKW_s0_of_lookup {n j a : ℕ} {W_hi : ℚ}")
    out.append("    (h : lookupRppWShift n j 0 W_hi = some a) :")
    out.append(f"    RppAllOKW {rho_min} n j 0 a {M} W_hi :=")
    out.append("  rppAllOKW_of_lookup h")
    out.append("")
    out.append("end LonelyRunner.BudgetTablesW")
    out.append("")
    return "\n".join(out)


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate W-sliced R++ budget tables.")
    parser.add_argument("--workers", type=int, default=DEFAULT_WORKERS, help="Parallel worker count")
    parser.add_argument("--M", type=int, default=64, help="Grid resolution M")
    parser.add_argument("--rho-min", type=int, default=2, help="Minimum non-coloop rank rho_min")
    parser.add_argument(
        "--out",
        type=Path,
        default=Path("LonelyRunner/Sieve/BudgetTablesW.lean"),
        help="Output Lean file path",
    )
    args = parser.parse_args()

    t0 = time.perf_counter()
    sanity_check_18_unconstrained(args.M)
    t_san = time.perf_counter() - t0
    print(f"[sanity] n=18, W_hi=9, M={args.M} matches unconstrained RppAllOK ({t_san:.2f}s)")

    tasks: List[Tuple[int, int, int, Fraction]] = []
    for n in (17, 18, 19, 20):
        for W_hi in w_grid_for_n(n):
            tasks.append((n, args.rho_min, args.M, W_hi))

    t1 = time.perf_counter()
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        results = list(pool.map(compute_slice, tasks))
    t_comp = time.perf_counter() - t1

    total_rows = sum(len(r[2]) for r in results)
    print(f"[compute] {len(results)} slices, {total_rows} total rows computed in {t_comp:.2f}s using {args.workers} workers")

    lean_src = emit_lean(results, args.M, args.rho_min)
    args.out.write_text(lean_src, encoding="utf-8")
    print(f"[emit] Wrote {args.out} ({len(lean_src.splitlines())} lines)")


if __name__ == "__main__":
    main()
