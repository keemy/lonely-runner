#!/usr/bin/env python3
"""
Exact Rational Generator & Verifier for W-Parameterized Schur-Shape Certificates
================================================================================

Generates kernel-verified `direct_W_cert` and `schur_W_jensen_cert` certificates
across `n ∈ {17, 18, 19, 20}`, `r ∈ {4, 5, 6, 7, 8, 9, 10, 11}`, and `W_lo` grid
endpoints covering `[1.25, n/2]`, emitting `LonelyRunner/Sieve/SchurShapeWCerts.lean`.

Attribution:
    Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
    (Zenodo `10.5281/zenodo.24822932`), integrated with `LonelyRunner.Sieve.SchurShapeW`,
    `FlagGeometry`, `RelationRankSchur`, `StagedClosure`, and `TorusRppClosure`.

Usage:
    python3 scripts/gen_schur_w_certs.py [--workers N] [--verify-only]
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import math
import os
from pathlib import Path
import time
from typing import Any, Dict, List, Optional, Tuple

DEFAULT_WORKERS = min(4, max(1, (os.cpu_count() or 4) // 2))

ROOT = Path(__file__).resolve().parent.parent
OUT_LEAN = ROOT / "LonelyRunner" / "Sieve" / "SchurShapeWCerts.lean"

# Pre-proved global H(n, r) bounds from RelationRankSchur.lean & StagedCells.lean
HTAB_GLOBAL: Dict[int, Dict[int, Fraction]] = {
    17: {
        4: Fraction(4863, 10),
        5: Fraction(3832, 10),
        6: Fraction(3006, 10),
        7: Fraction(2347, 10),
        8: Fraction(1822, 10),
        9: Fraction(3519, 25),
    },
    18: {
        4: Fraction(5808, 10),
        5: Fraction(4627, 10),
        6: Fraction(3671, 10),
        7: Fraction(2900, 10),
        8: Fraction(2281, 10),
        9: Fraction(8931, 50),
    },
    19: {
        4: Fraction(2747, 4),
        5: Fraction(55229, 100),
        6: Fraction(44261, 100),
        7: Fraction(35347, 100),
        8: Fraction(2811, 10),
        9: Fraction(11127, 50),
    },
    20: {
        4: Fraction(802, 1),
        5: Fraction(65073, 100),
        6: Fraction(10529, 20),
        7: Fraction(2122, 5),
        8: Fraction(6819, 20),
        9: Fraction(13643, 50),
    },
}

# Optimal exponential bases C*(n) = round(exp(lambda*(n)), 2) alongside C = 1
C_BASES: Dict[int, List[Tuple[str, Fraction]]] = {
    17: [("c1", Fraction(1, 1)), ("copt", Fraction(167, 100))],
    18: [("c1", Fraction(1, 1)), ("copt", Fraction(173, 100))],
    19: [("c1", Fraction(1, 1)), ("copt", Fraction(89, 50))],
    20: [("c1", Fraction(1, 1)), ("copt", Fraction(183, 100))],
}


def q_f(x: float) -> float:
    return 1.0 + 2.0 * x - x * x


def w_f(x: float) -> float:
    return (x * x) / q_f(x)


def q_rat(x: Fraction) -> Fraction:
    return 1 + 2 * x - x * x


def w_rat(x: Fraction) -> Fraction:
    return (x * x) / q_rat(x)


def jensen_alpha_rat(u0: Fraction) -> Fraction:
    q0 = q_rat(u0)
    return (q0 * q0) / (1 + u0)


def jensen_beta_rat(u0: Fraction) -> Fraction:
    return (u0 ** 3) * (1 - u0) / (1 + u0)


# ==============================================================================
# Exact Kernel-Replica Checkers (mirroring SchurShapeW.lean line-for-line)
# ==============================================================================


def check_grid_pt_exp(c_num: int, c_den: int, g: Dict[str, int]) -> bool:
    a_num, a_den = g["aNum"], g["aDen"]
    w_num, w_den = g["wNum"], g["wDen"]
    r_num, r_den = g["rNum"], g["rDen"]
    if not (0 < a_num <= a_den and 0 < w_den and 0 < r_num and 0 < r_den):
        return False
    if a_num * a_num * w_den + w_num * a_num * a_num > w_num * (a_den * a_den + 2 * a_num * a_den):
        return False
    if (c_num ** w_num) * (r_den ** w_den) > (r_num ** w_den) * (c_den ** w_num):
        return False
    return True


def check_bot_grid_ok(
    n: int, c_num: int, c_den: int, cb_num: int, cb_den: int, grid: List[Dict[str, int]]
) -> bool:
    if not (0 < c_den <= c_num and 0 < cb_num and 0 < cb_den and len(grid) > 0):
        return False
    for g in grid:
        if not check_grid_pt_exp(c_num, c_den, g):
            return False
    for i in range(len(grid) - 1):
        if grid[i]["aNum"] * grid[i + 1]["aDen"] >= grid[i + 1]["aNum"] * grid[i]["aDen"]:
            return False
    if grid[-1]["aNum"] != grid[-1]["aDen"]:
        return False
    g0 = grid[0]
    if (cb_num ** n) * (g0["aNum"] ** 2) * (g0["rNum"] ** n) > (cb_den ** n) * (
        g0["aDen"] ** 2
    ) * (g0["rDen"] ** n):
        return False
    for i in range(len(grid) - 1):
        gk = grid[i]
        gk1 = grid[i + 1]
        q_num = gk["aDen"] ** 2 + 2 * gk["aNum"] * gk["aDen"] - gk["aNum"] ** 2
        lhs = (cb_num ** n) * (gk1["aNum"] ** 2) * (gk1["rNum"] ** n) * ((gk["aDen"] ** 2) ** n)
        rhs = (cb_den ** n) * (gk1["aDen"] ** 2) * (gk1["rDen"] ** n) * (q_num ** n)
        if lhs > rhs:
            return False
    return True


def check_r_lo_bound(c_num: int, c_den: int, r_lo_num: int, r_lo_den: int, w_lo: Fraction) -> bool:
    if not (0 < r_lo_num and 0 < r_lo_den and w_lo >= Fraction(1, 2)):
        return False
    w_diff = w_lo - Fraction(1, 2)
    wd_num = w_diff.numerator
    wd_den = w_diff.denominator
    return (r_lo_num ** wd_den) * (c_den ** wd_num) <= (c_num ** wd_num) * (r_lo_den ** wd_den)


def check_direct_w_tail(
    n: int,
    r: int,
    w_lo: Fraction,
    h_val: Fraction,
    c_num: int,
    c_den: int,
    r_lo_num: int,
    r_lo_den: int,
    cb_num: int,
    cb_den: int,
) -> bool:
    if not (3 <= n and 1 <= r < n and w_lo >= Fraction(1, 2) and h_val > 0):
        return False
    if not (0 < c_den <= c_num and 0 < cb_num and 0 < cb_den):
        return False
    if not check_r_lo_bound(c_num, c_den, r_lo_num, r_lo_den, w_lo):
        return False
    h_num, h_den = h_val.numerator, h_val.denominator
    w_num, w_den = w_lo.numerator, w_lo.denominator
    lhs = (h_num ** 2) * (c_num ** (r - 1)) * ((w_den ** 2) * (r_lo_den ** 2) * (cb_den ** (2 * (n - r))))
    rhs = ((w_num ** 2) * (r_lo_num ** 2) * (cb_num ** (2 * (n - r)))) * ((h_den ** 2) * (c_den ** (r - 1)))
    return lhs <= rhs


def check_schur_w_jensen_tail(
    n: int,
    r: int,
    w_lo: Fraction,
    h_val: Fraction,
    u0_num: int,
    u0_den: int,
    s2_num: int,
    s2_den: int,
    c_num: int,
    c_den: int,
    r_lo_num: int,
    r_lo_den: int,
    cb_num: int,
    cb_den: int,
) -> bool:
    if not (3 <= n and 1 <= r < n and w_lo >= Fraction(1, 2) and h_val > 0):
        return False
    if not (0 < c_den <= c_num and 0 < u0_den and 3 * u0_num * u0_num <= u0_den * u0_den):
        return False
    if not (0 < s2_num and 0 < s2_den and 0 < cb_num and 0 < cb_den):
        return False
    u0 = Fraction(u0_num, u0_den)
    s2_lo = Fraction(s2_num, s2_den)
    if s2_lo > 1 + jensen_alpha_rat(u0) * (w_lo - Fraction(1, 2)) - (n - 1) * jensen_beta_rat(u0):
        return False
    if not check_r_lo_bound(c_num, c_den, r_lo_num, r_lo_den, w_lo):
        return False
    h_num, h_den = h_val.numerator, h_val.denominator
    lhs = (h_num ** 2) * (c_num ** r) * ((s2_den ** 2) * (r_lo_den ** 2) * (cb_den ** (2 * (n - 1 - r))))
    rhs = ((s2_num ** 2) * (r_lo_num ** 2) * (cb_num ** (2 * (n - 1 - r)))) * ((h_den ** 2) * (c_den ** r))
    return lhs <= rhs


# ==============================================================================
# Adaptive Grid Builder
# ==============================================================================


def build_grid_for_base(n: int, ctag: str, c_rat: Fraction, target_g: int = 24) -> Dict[str, Any]:
    c_num, c_den = c_rat.numerator, c_rat.denominator
    lam = math.log(float(c_rat))

    # Fine minimum for adaptive placement
    us_fine = [i / 8000.0 for i in range(1, 8001)]
    cbot_true = min(q_f(u) * (u ** (-2.0 / n)) * math.exp(-lam * w_f(u)) for u in us_fine)

    lo, hi = 0.90 * cbot_true, cbot_true
    best_pts: Optional[List[float]] = None
    for _ in range(36):
        mid = 0.5 * (lo + hi)
        a_lo, a_hi = 1e-6, 1.0
        for _ in range(40):
            am = 0.5 * (a_lo + a_hi)
            if (am ** (-2.0 / n)) * math.exp(-lam * w_f(am)) >= mid:
                a_lo = am
            else:
                a_hi = am
        pts = [a_lo]
        cur = a_lo
        ok = False
        for _ in range(target_g - 1):
            if q_f(cur) * math.exp(-lam * 0.5) >= mid:
                pts.append(1.0)
                ok = True
                break
            x_lo, x_hi = cur, 1.0
            for _ in range(40):
                xm = 0.5 * (x_lo + x_hi)
                if q_f(cur) * (xm ** (-2.0 / n)) * math.exp(-lam * w_f(xm)) >= mid:
                    x_lo = xm
                else:
                    x_hi = xm
            if x_lo <= cur + 1e-9:
                break
            pts.append(x_lo)
            cur = x_lo
            if cur >= 1.0 - 1e-9:
                pts[-1] = 1.0
                ok = True
                break
        if ok:
            lo = mid
            best_pts = pts
        else:
            hi = mid

    assert best_pts is not None and len(best_pts) >= 2

    # Quantize grid points strictly increasing in (0, 1] ending at 1/1
    a_rats: List[Fraction] = []
    a_scale = 4096
    for idx, x in enumerate(best_pts[:-1]):
        cand = Fraction(max(1, min(a_scale - 1, round(x * a_scale))), a_scale)
        while a_rats and cand <= a_rats[-1]:
            cand += Fraction(1, a_scale)
        if cand >= 1:
            cand = Fraction(a_scale - (len(best_pts) - 1 - idx), a_scale)
        a_rats.append(cand)
    a_rats.append(Fraction(1, 1))
    for i in range(len(a_rats) - 1):
        assert 0 < a_rats[i] < a_rats[i + 1] <= 1

    grid: List[Dict[str, int]] = []
    w_scale = 4000
    r_scale = 50000
    for a_q in a_rats:
        if c_rat == 1:
            w_q = Fraction(1, 2)
            r_q = Fraction(1, 1)
        else:
            w_ex = w_rat(a_q)
            if a_q == 1:
                w_q = Fraction(1, 2)
            else:
                w_num_ceil = (w_ex.numerator * w_scale + w_ex.denominator - 1) // w_ex.denominator
                w_q = Fraction(w_num_ceil, w_scale)
            r_approx = (float(c_rat)) ** (float(w_q))
            r_q = Fraction(math.ceil(r_approx * r_scale), r_scale)
            while (c_num ** w_q.numerator) * (r_q.denominator ** w_q.denominator) > (
                r_q.numerator ** w_q.denominator
            ) * (c_den ** w_q.numerator):
                r_q += Fraction(1, r_scale)
        grid.append(
            {
                "aNum": a_q.numerator,
                "aDen": a_q.denominator,
                "wNum": w_q.numerator,
                "wDen": w_q.denominator,
                "rNum": r_q.numerator,
                "rDen": r_q.denominator,
            }
        )

    # Compute sharpest verified C_bot
    g0 = grid[0]
    a0_q = Fraction(g0["aNum"], g0["aDen"])
    r0_q = Fraction(g0["rNum"], g0["rDen"])
    cb_lim = (1.0 / (float(a0_q) ** 2)) ** (1.0 / n) / float(r0_q)
    for i in range(len(grid) - 1):
        gk = grid[i]
        gk1 = grid[i + 1]
        ak_q = Fraction(gk["aNum"], gk["aDen"])
        ak1_q = Fraction(gk1["aNum"], gk1["aDen"])
        rk1_q = Fraction(gk1["rNum"], gk1["rDen"])
        val = float(q_rat(ak_q)) / (float(ak1_q) ** (2.0 / n)) / float(rk1_q)
        if val < cb_lim:
            cb_lim = val

    cb_scale = 50000
    cb_q = Fraction(math.floor(cb_lim * cb_scale), cb_scale)
    while not check_bot_grid_ok(n, c_num, c_den, cb_q.numerator, cb_q.denominator, grid):
        cb_q -= Fraction(1, cb_scale)
        assert cb_q > 0

    return {
        "n": n,
        "ctag": ctag,
        "cNum": c_num,
        "cDen": c_den,
        "cbNum": cb_q.numerator,
        "cbDen": cb_q.denominator,
        "grid": grid,
        "cbot_true": cbot_true,
    }


def _grid_worker(args: Tuple[int, str, Fraction]) -> Dict[str, Any]:
    n, ctag, c_rat = args
    return build_grid_for_base(n, ctag, c_rat, target_g=24)


# ==============================================================================
# Certificate Optimization per (n, r, W_lo)
# ==============================================================================


def solve_r_lo(c_num: int, c_den: int, w_lo: Fraction) -> Fraction:
    if c_num == c_den:
        return Fraction(1, 1)
    w_diff = w_lo - Fraction(1, 2)
    r_approx = (c_num / c_den) ** float(w_diff)
    r_scale = 10000
    r_q = Fraction(math.floor(r_approx * r_scale), r_scale)
    if r_q <= 0:
        r_q = Fraction(1, r_scale)
    while not check_r_lo_bound(c_num, c_den, r_q.numerator, r_q.denominator, w_lo):
        r_q -= Fraction(1, r_scale)
        assert r_q > 0
    return r_q


def w_lo_schedule(n: int) -> List[Fraction]:
    pts: List[Fraction] = []
    # 1/8 steps on [1.25, 2.875] (matching BudgetTablesW BASE_W_GRID)
    for num in range(10, 24):
        pts.append(Fraction(num, 8))
    # 1/4 steps on [3.00, 4.00]
    for num in range(12, 17):
        pts.append(Fraction(num, 4))
    # 1/2 steps on [4.50, n/2 - 0.5]
    cur = Fraction(9, 2)
    lim = Fraction(n, 2)
    while cur < lim:
        pts.append(cur)
        cur += Fraction(1, 2)
    return pts


def solve_for_nr_worker(
    args: Tuple[int, int, Dict[str, Dict[str, Any]]]
) -> List[Dict[str, Any]]:
    n, r, grids_for_n = args
    h_base = HTAB_GLOBAL.get(n, {}).get(r, Fraction(0))
    entries: List[Dict[str, Any]] = []

    for w_lo in w_lo_schedule(n):
        # 1. Best direct_W_cert across C bases
        best_dir: Optional[Tuple[Fraction, Dict[str, Any]]] = None
        for ctag, gdata in grids_for_n.items():
            c_num, c_den = gdata["cNum"], gdata["cDen"]
            cb_num, cb_den = gdata["cbNum"], gdata["cbDen"]
            r_lo = solve_r_lo(c_num, c_den, w_lo)
            h_approx = (
                float(w_lo)
                * float(r_lo)
                * ((c_num / c_den) ** (-0.5 * (r - 1)))
                * ((cb_num / cb_den) ** (n - r))
            )
            h_scale = 20 if h_approx >= 1000 else 100
            h_q = Fraction(math.floor(h_approx * h_scale), h_scale)
            if h_q <= 0:
                continue
            while not check_direct_w_tail(
                n, r, w_lo, h_q, c_num, c_den, r_lo.numerator, r_lo.denominator, cb_num, cb_den
            ):
                h_q -= Fraction(1, h_scale)
                if h_q <= 0:
                    break
            if h_q > 0 and (best_dir is None or h_q > best_dir[0]):
                best_dir = (
                    h_q,
                    {
                        "kind": "directW",
                        "n": n,
                        "r": r,
                        "w_lo": w_lo,
                        "h_val": h_q,
                        "ctag": ctag,
                        "cNum": c_num,
                        "cDen": c_den,
                        "cbNum": cb_num,
                        "cbDen": cb_den,
                        "rLoNum": r_lo.numerator,
                        "rLoDen": r_lo.denominator,
                    },
                )

        # 2. Best schur_W_jensen_cert on [1.25, 2.75]
        best_jen: Optional[Tuple[Fraction, Dict[str, Any]]] = None
        if Fraction(5, 4) <= w_lo <= Fraction(11, 4):
            # Optimal tangent u0 in (0, 1/sqrt(3)]
            u0_cands: List[Fraction] = []
            for k in range(1, 38):
                u0_q = Fraction(k, 64)
                if 3 * u0_q * u0_q <= 1:
                    u0_cands.append(u0_q)
            best_u0 = max(
                u0_cands,
                key=lambda u0q: 1
                + jensen_alpha_rat(u0q) * (w_lo - Fraction(1, 2))
                - (n - 1) * jensen_beta_rat(u0q),
            )
            s2_ex = 1 + jensen_alpha_rat(best_u0) * (w_lo - Fraction(1, 2)) - (n - 1) * jensen_beta_rat(best_u0)
            s2_scale = 10000
            s2_lo = Fraction(math.floor(float(s2_ex) * s2_scale), s2_scale)
            while s2_lo > s2_ex:
                s2_lo -= Fraction(1, s2_scale)
            if s2_lo > 0:
                for ctag, gdata in grids_for_n.items():
                    c_num, c_den = gdata["cNum"], gdata["cDen"]
                    cb_num, cb_den = gdata["cbNum"], gdata["cbDen"]
                    r_lo = solve_r_lo(c_num, c_den, w_lo)
                    h_approx = (
                        float(s2_lo)
                        * float(r_lo)
                        * ((c_num / c_den) ** (-0.5 * r))
                        * ((cb_num / cb_den) ** (n - 1 - r))
                    )
                    h_scale = 20 if h_approx >= 1000 else 100
                    h_q = Fraction(math.floor(h_approx * h_scale), h_scale)
                    if h_q <= 0:
                        continue
                    while not check_schur_w_jensen_tail(
                        n,
                        r,
                        w_lo,
                        h_q,
                        best_u0.numerator,
                        best_u0.denominator,
                        s2_lo.numerator,
                        s2_lo.denominator,
                        c_num,
                        c_den,
                        r_lo.numerator,
                        r_lo.denominator,
                        cb_num,
                        cb_den,
                    ):
                        h_q -= Fraction(1, h_scale)
                        if h_q <= 0:
                            break
                    if h_q > 0 and (best_jen is None or h_q > best_jen[0]):
                        best_jen = (
                            h_q,
                            {
                                "kind": "schurWJensen",
                                "n": n,
                                "r": r,
                                "w_lo": w_lo,
                                "h_val": h_q,
                                "ctag": ctag,
                                "cNum": c_num,
                                "cDen": c_den,
                                "cbNum": cb_num,
                                "cbDen": cb_den,
                                "u0Num": best_u0.numerator,
                                "u0Den": best_u0.denominator,
                                "s2Num": s2_lo.numerator,
                                "s2Den": s2_lo.denominator,
                                "rLoNum": r_lo.numerator,
                                "rLoDen": r_lo.denominator,
                            },
                        )

        # Selection policy matching task spec:
        # - direct_W_cert for ALL W_lo >= 2.5 and wherever tighter than schur_W_jensen & HTAB
        # - schur_W_jensen_cert for W_lo in [1.25, 2.75] where sharper than HTAB (and sharper than direct_W or alongside it)
        emit_dir = False
        emit_jen = False
        h_dir = best_dir[0] if best_dir is not None else Fraction(-1)
        h_jen = best_jen[0] if best_jen is not None else Fraction(-1)

        if best_dir is not None and (w_lo >= Fraction(5, 2) or (h_dir >= h_jen and h_dir > h_base)):
            emit_dir = True
        if best_jen is not None and Fraction(5, 4) <= w_lo <= Fraction(11, 4) and h_jen > h_base and h_jen > h_dir:
            emit_jen = True

        if emit_dir and best_dir is not None:
            entries.append(best_dir[1])
        if emit_jen and best_jen is not None:
            entries.append(best_jen[1])

    return entries


# ==============================================================================
# Lean Code Emission
# ==============================================================================


def fmt_rat(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"({q.numerator} / {q.denominator} : ℚ)"


def fmt_wtag(w: Fraction) -> str:
    return f"w{w.numerator}_{w.denominator}"


def emit_lean(
    grids: Dict[Tuple[int, str], Dict[str, Any]],
    entries: List[Dict[str, Any]],
) -> str:
    lines: List[str] = []
    lines.append("module")
    lines.append("")
    lines.append("public import LonelyRunner.Sieve.SchurShapeW")
    lines.append("")
    lines.append("@[expose] public section")
    lines.append("")
    lines.append("/-!")
    lines.append("# Kernel-Verified W-Parameterized Schur-Shape Certificates (`n = 17..20`, `r = 4..11`)")
    lines.append("")
    lines.append("Generated deterministically by `scripts/gen_schur_w_certs.py`.")
    lines.append("")
    lines.append("Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`")
    lines.append("(Zenodo `10.5281/zenodo.24822932`).")
    lines.append("")
    lines.append("All theorems are verified purely in the Lean kernel (`by decide +kernel`), with")
    lines.append("zero `sorry`, zero `native_decide`, zero warnings, and strictly standard axioms")
    lines.append("`[propext, Classical.choice, Quot.sound]`.")
    lines.append("-/")
    lines.append("")
    lines.append("namespace LonelyRunner.SchurShapeWCerts")
    lines.append("")
    lines.append("open scoped BigOperators")
    lines.append("open LonelyRunner.SchurShapeW")
    lines.append("")
    lines.append("/-! ## §1  Pre-Verified 1D Exponential Grids (`checkBotGridOk`) -/")
    lines.append("")
    lines.append("section Grids")
    lines.append("")

    for (n, ctag), gd in sorted(grids.items()):
        g_name = f"botGrid_{n}_{ctag}"
        ok_name = f"botGridOk_{n}_{ctag}"
        pts_str = ",\n    ".join(
            f"⟨{g['aNum']}, {g['aDen']}, {g['wNum']}, {g['wDen']}, {g['rNum']}, {g['rDen']}⟩"
            for g in gd["grid"]
        )
        lines.append(f"def {g_name} : List GridPt := [")
        lines.append(f"    {pts_str}")
        lines.append("  ]")
        lines.append("")
        lines.append(
            f"theorem {ok_name} : checkBotGridOk {n} {gd['cNum']} {gd['cDen']} "
            f"{gd['cbNum']} {gd['cbDen']} {g_name} = true := by"
        )
        lines.append("  decide +kernel")
        lines.append("")

    lines.append("end Grids")
    lines.append("")
    lines.append("/-! ## §2  Active `(n, r, W_lo)` Certificates (`directW_*` & `schurWJensen_*`) -/")
    lines.append("")
    lines.append("section CertTheorems")
    lines.append("")

    for e in entries:
        n = e["n"]
        r = e["r"]
        w_lo = e["w_lo"]
        h_val = e["h_val"]
        wtag = fmt_wtag(w_lo)
        ok_name = f"botGridOk_{n}_{e['ctag']}"
        w_str = fmt_rat(w_lo)
        h_str = fmt_rat(h_val)

        if e["kind"] == "directW":
            thm_name = f"directW_{n}_r{r}_{wtag}"
            lines.append(f"theorem {thm_name} :")
            lines.append(f"    ∀ (u : Fin {n} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →")
            lines.append(f"      ({w_str} : ℝ) ≤ totalW u →")
            lines.append(
                f"      ({h_str} : ℝ) * (∏ i : Fin {n}, u i) ^ ((2 : ℝ) / {n}) ≤"
            )
            lines.append(
                f"        totalW u * ∏ j : Fin {n - r}, shapeQ (u ⟨{r} + j.1, by omega⟩) := by"
            )
            lines.append("  intro u hu0 hu hW")
            lines.append(
                f"  exact direct_W_cert_of_grid (n := {n}) (r := {r}) "
                f"(by omega) (by omega) (by omega)"
            )
            lines.append(f"    (W_lo := {w_str}) (H_val := {h_str})")
            lines.append(f"    (R_lo_num := {e['rLoNum']}) (R_lo_den := {e['rLoDen']})")
            lines.append(f"    {ok_name} (by decide +kernel) u hu0 hu hW")
            lines.append("")
        else:
            thm_name = f"schurWJensen_{n}_r{r}_{wtag}"
            lines.append(f"theorem {thm_name} :")
            lines.append(f"    ∀ (u : Fin {n} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →")
            lines.append(f"      ({w_str} : ℝ) ≤ totalW u →")
            lines.append(
                f"      ({h_str} : ℝ) * (∏ i : Fin {n}, u i) ^ ((2 : ℝ) / {n}) ≤"
            )
            lines.append(
                f"        (∑ i : Fin {n}, u i ^ 2) * "
                f"∏ j : Fin {n - 1 - r}, shapeQ (u ⟨{r} + 1 + j.1, by omega⟩) := by"
            )
            lines.append("  intro u hu0 hu hW")
            lines.append(
                f"  exact schur_W_jensen_cert_of_grid (n := {n}) (r := {r}) "
                f"(by omega) (by omega) (by omega)"
            )
            lines.append(f"    (W_lo := {w_str}) (H_val := {h_str})")
            lines.append(f"    (u0Num := {e['u0Num']}) (u0Den := {e['u0Den']})")
            lines.append(f"    (s2_lo_num := {e['s2Num']}) (s2_lo_den := {e['s2Den']})")
            lines.append(f"    (R_lo_num := {e['rLoNum']}) (R_lo_den := {e['rLoDen']})")
            lines.append(f"    {ok_name} (by decide +kernel) u hu0 hu hW")
            lines.append("")

    lines.append("end CertTheorems")
    lines.append("")
    lines.append("/-! ## §3  Structured Lookup Interface (`SchurWEntry`, `schurWTable`, `bestSchurWEntry`) -/")
    lines.append("")
    lines.append("section LookupInterface")
    lines.append("")
    lines.append("/-- Certificate family for a `(n, r, W_lo)` entry. -/")
    lines.append("inductive SchurWKind")
    lines.append("  | directW")
    lines.append("  | schurWJensen")
    lines.append("  deriving DecidableEq, Repr")
    lines.append("")
    lines.append("/-- Certified `(n, r, W_lo, H_val, kind)` entry in `schurWTable`. -/")
    lines.append("structure SchurWEntry where")
    lines.append("  n : ℕ")
    lines.append("  r : ℕ")
    lines.append("  W_lo : ℚ")
    lines.append("  H_val : ℚ")
    lines.append("  kind : SchurWKind")
    lines.append("  deriving DecidableEq, Repr")
    lines.append("")
    lines.append("/-- Complete table of all verified `(n, r, W_lo)` certificates. -/")
    lines.append("def schurWTable : List SchurWEntry := [")
    tbl_rows = []
    for e in entries:
        k_str = ".directW" if e["kind"] == "directW" else ".schurWJensen"
        tbl_rows.append(
            f"    ⟨{e['n']}, {e['r']}, {fmt_rat(e['w_lo'])}, {fmt_rat(e['h_val'])}, {k_str}⟩"
        )
    lines.append(",\n".join(tbl_rows))
    lines.append("  ]")
    lines.append("")
    lines.append("/-- Sharpest verified `SchurWEntry` for `(n, r)` valid on `[W_lo, ∞)`. -/")
    lines.append("def bestSchurWEntry (n r : ℕ) (W_lo : ℚ) : Option SchurWEntry :=")
    lines.append("  (schurWTable.filter (fun e => decide (e.n = n ∧ e.r = r ∧ e.W_lo ≤ W_lo))).foldl")
    lines.append("    (fun acc e => match acc with | none => some e | some b => if b.H_val ≤ e.H_val then some e else some b)")
    lines.append("    none")
    lines.append("")
    lines.append("/-- Best certified `H_val` for `(n, r)` at energy floor `W_lo` (or `0` if none). -/")
    lines.append("def bestSchurWH (n r : ℕ) (W_lo : ℚ) : ℚ :=")
    lines.append("  match bestSchurWEntry n r W_lo with")
    lines.append("  | none => 0")
    lines.append("  | some e => e.H_val")
    lines.append("")
    lines.append("end LookupInterface")
    lines.append("")
    lines.append("end LonelyRunner.SchurShapeWCerts")
    lines.append("")
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate SchurShapeWCerts.lean")
    parser.add_argument("--workers", type=int, default=DEFAULT_WORKERS)
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()

    t0 = time.time()
    grid_tasks: List[Tuple[int, str, Fraction]] = []
    for n in [17, 18, 19, 20]:
        for ctag, c_rat in C_BASES[n]:
            grid_tasks.append((n, ctag, c_rat))

    grids: Dict[Tuple[int, str], Dict[str, Any]] = {}
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        for gd in ex.map(_grid_worker, grid_tasks):
            assert check_bot_grid_ok(
                gd["n"], gd["cNum"], gd["cDen"], gd["cbNum"], gd["cbDen"], gd["grid"]
            )
            grids[(gd["n"], gd["ctag"])] = gd

    nr_tasks: List[Tuple[int, int, Dict[str, Dict[str, Any]]]] = []
    for n in [17, 18, 19, 20]:
        g_for_n = {ctag: grids[(n, ctag)] for ctag, _ in C_BASES[n]}
        for r in range(4, 12):
            nr_tasks.append((n, r, g_for_n))

    all_entries: List[Dict[str, Any]] = []
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        for sub in ex.map(solve_for_nr_worker, nr_tasks):
            all_entries.extend(sub)

    # Verify every entry again
    n_dir = sum(1 for e in all_entries if e["kind"] == "directW")
    n_jen = sum(1 for e in all_entries if e["kind"] == "schurWJensen")
    for e in all_entries:
        if e["kind"] == "directW":
            assert check_direct_w_tail(
                e["n"], e["r"], e["w_lo"], e["h_val"],
                e["cNum"], e["cDen"], e["rLoNum"], e["rLoDen"], e["cbNum"], e["cbDen"]
            )
        else:
            assert check_schur_w_jensen_tail(
                e["n"], e["r"], e["w_lo"], e["h_val"],
                e["u0Num"], e["u0Den"], e["s2Num"], e["s2Den"],
                e["cNum"], e["cDen"], e["rLoNum"], e["rLoDen"], e["cbNum"], e["cbDen"]
            )

    dt = time.time() - t0
    print(f"Computed & verified {len(all_entries)} certs ({n_dir} directW, {n_jen} schurWJensen) in {dt:.2f}s (workers={args.workers})")

    if not args.verify_only:
        src = emit_lean(grids, all_entries)
        OUT_LEAN.write_text(src)
        print(f"Wrote {OUT_LEAN} ({len(src.splitlines())} lines)")


if __name__ == "__main__":
    main()
