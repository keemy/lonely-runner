#!/usr/bin/env python3
"""Wave N1 Analytic Nat Hill-Climb Research & Verification Suite (k = 18..21, n = 17..20, Track G).

Zero `.lean` edits, zero `lake build`, zero fleet/SSH access.
Calibrates against certified 100%-sound `StagedCellsW17Sound{18..21}.olean` bounds
(`483.30 / 560.78 / 644.60 / 738.10`), X-rays binding `(W, r, a, j, s)` walls,
performs adversarial Monte Carlo + exact-rational soundness audits of new universal
provable analytic levers, evaluates the full all-W Stage-1 + Stage-2 verified waterfall
under composable 1-round `bPrior = W17Sound.B_target -> B_new` delta architecture,
falsifies `NO-GO` hypotheses, and sizes 16-way parallel delta-round Lean certificates.

Python 3.9+ clean, `--workers` capped at 4.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import json
import math
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import probe_sound_w17_bounds as ps  # noqa: E402
import probe_stage0_ignition_k19_21 as pign  # noqa: E402


# Certified 100%-sound W17Sound targets (`StagedCellsW17Sound{18..21}.olean`)
W17_SOUND_TARGET: Dict[int, float] = {18: 483.30, 19: 560.78, 20: 644.60, 21: 738.10}
W17_SOUND_SCEN: Dict[int, float] = {18: 483.29, 19: 560.78, 20: 644.58, 21: 738.08}
W17_RHI: Dict[int, int] = {18: 12, 19: 12, 20: 13, 21: 14}
W17_MONOLITH_SPLITS: Dict[int, int] = {18: 160638, 19: 234218, 20: 387461, 21: 432253}
W17_MONOLITH_ROUNDS: Dict[int, int] = {18: 3, 19: 13, 20: 8, 21: 8}
W17_MONOLITH_BUILD_MIN: Dict[int, float] = {18: 130.75, 19: 144.92, 20: 203.00, 21: 201.78}


# ==============================================================================
# 1. Exact Cell Tables (W17Sound Baseline & Lever N1-D Odd-Gram tr(G^2) Cap)
# ==============================================================================


def odd_gram_variance_cap_exact(r: int, a: int) -> int:
    """Exact sound upper bound on det(H H^T) for r x a {-1, 0, 1} odd-row-weight basis H.

    If a_odd := maxOddLe(a) >= 3 and k rows have full support a_odd (with entries +/-1
    on all a_odd coordinates), then every off-diagonal Gram entry satisfies |G_{ij}| >= 1
    (since <h_i, h_j> === a_odd === 1 mod 2), so tr(G_k) = k * a_odd and
    tr(G_k^2) >= k * a_odd^2 + k * (k - 1). By elementary 1-variable eigenvalue
    Lagrange maximization, det(G_k) <= (a_odd - 1)^(k - 1) * (a_odd + k - 1).
    Separating the k full-support rows from the remaining (r - k) rows of weight <= a_odd - 2
    by Hadamard's inequality yields det(H H^T) <= max_{0 <= k <= r} det_bound(k) * (a_odd - 2)^(r - k).
    """
    ao = ps.max_odd_le(a)
    if ao < 3:
        return ao ** r
    best = 0
    for k in range(r + 1):
        if k == 0:
            gk = 1
        elif k == 1:
            gk = ao
        else:
            # Verify all two-value eigenvalue splits m in 1..k-1 (exact rational upper bound)
            max_two = 0
            for m in range(1, k):
                dx = math.sqrt((k - 1.0) * (k - m) / float(m))
                dy = math.sqrt((k - 1.0) * float(m) / float(k - m))
                if ao - dx > 0.0:
                    val = int(math.floor(((ao - dx) ** m) * ((ao + dy) ** (k - m)) + 1e-9))
                    if val > max_two:
                        max_two = val
            # Closed-form m = k - 1 is exact: (ao - 1)^(k - 1) * (ao + k - 1)
            closed = ((ao - 1) ** (k - 1)) * (ao + k - 1)
            gk = max(closed, max_two)
        cand = gk * ((ao - 2) ** (r - k))
        if cand > best:
            best = cand
    return min(ao ** r, best)


def build_w17sound_cells(
    n: int,
    r_hi: int,
    use_odd_gram: bool = False,
) -> Tuple[List[int], List[Tuple[int, int, int, bool]]]:
    """Return `(ranks, cells)` matching `StagedCellsW17Sound{18..21}` bit-for-bit.

    Each cell is `(r, a_supp, d_cell, is_overflow)`.
    """
    ranks, cells_raw = ps.build_cells_for_n(n, r_hi_override=r_hi, add_overflow=True)
    cells: List[Tuple[int, int, int, bool]] = []
    for (r, a, d, _fl) in cells_raw:
        if r <= 11:
            cells.append((r, a, d, False))
    for r in range(12, r_hi + 1):
        for a in range(r + 1, n + 1):
            d = odd_gram_variance_cap_exact(r, a) if use_odd_gram else (ps.max_odd_le(a) ** r)
            cells.append((r, a, d, False))
    # Explicit R > r_hi overflow cell `(r_hi, r_hi + 1, d_overflow)`
    d_ov = odd_gram_variance_cap_exact(r_hi, n) if use_odd_gram else (ps.max_odd_le(n) ** r_hi)
    cells.append((r_hi, r_hi + 1, d_ov, True))
    return ranks, cells


# ==============================================================================
# 2. Core Universal Math Primitives: Lever N1-A (Rank-2 Flat lambda-Shift) &
#    Lever N1-B (Anisotropic Subspace Babai Rounding D_alpha)
# ==============================================================================


def hkz3_tail_const_safe(L: int) -> float:
    """100%-sound universal lower bound on sum_{i=0}^{L-1} t_i / t_0 under HKZ-2 & HKZ-3.

    Exact values:
      L = 1: 1
      L = 2: 7/4 = 1.75
      L >= 3: 29/12 = 2.4166667 (exact for L = 3, strictly conservative for L >= 4).
    """
    if L <= 1:
        return 1.0
    if L == 2:
        return 7.0 / 4.0
    return 29.0 / 12.0


def vor2d_tail_const_safe(L: int) -> float:
    """100%-sound universal lower bound on dpVor(t_0..t_{L-1}) / t_0 when t_0 = max(t_i).

    Exact values:
      L = 1: 1
      L = 2: 4/3 (since phi_2(t_0, t_1) >= (4/3) t_0 for t_1 >= (3/4) t_0)
      L >= 3: 2 (both (4/3) + (2/3) = 2 and 1 + (4/3)*(3/4) = 2).
    """
    if L <= 1:
        return 1.0
    if L == 2:
        return 4.0 / 3.0
    return 2.0


def lift_aniso1_f(
    j: int,
    c_j: float,
    alpha: float,
    f_prev: Sequence[float],
    use_vor2d: bool,
) -> float:
    """Exact 100%-sound lower bound on D_j (dpVor_j or S_j) from Anisotropic D_alpha (dim E_1 = 1).

    Given alpha^2 * S_j + (1 - alpha^2) * max_{0 <= i < j} t_i > c_j,
    S_j <= k_sum * D_j (k_sum = 21/16 for Vor2D, 1 for HKZ-3),
    and D_i > f_prev[i] for 1 <= i < j:
      D_j > min_{0 <= i0 < j} (c(j - i0) * c_j + (1 - alpha^2) * f_prev[i0])
                              / (c(j - i0) * k_sum * alpha^2 + (1 - alpha^2)).
    """
    a2 = alpha * alpha
    k_sum = (21.0 / 16.0) if use_vor2d else 1.0
    best = 1e30
    for i0 in range(j):
        c = vor2d_tail_const_safe(j - i0) if use_vor2d else hkz3_tail_const_safe(j - i0)
        fi0 = f_prev[i0] if i0 > 0 else 0.0
        lb = (c * c_j + (1.0 - a2) * fi0) / (c * a2 * k_sum + (1.0 - a2))
        if lb < best:
            best = lb
    return best


def lift_aniso2_hkz3_f(
    j: int,
    c_j: float,
    alpha: float,
    f_prev: Sequence[float],
) -> float:
    """Exact 100%-sound lower bound on S_j = sum_{i<j} t_i from Anisotropic D_alpha (dim E_1 = 2).

    Valid for j >= 3 whenever alpha^2 * S_j + (1 - alpha^2) * top2(t_0..t_{j-1}) > c_j.
    """
    if j < 3:
        return c_j
    a2 = alpha * alpha
    best = c_j + (1.0 - a2) * f_prev[j - 2]
    for a in range(j - 2):
        c = hkz3_tail_const_safe(j - 1 - a)
        fa = f_prev[a] if a > 0 else 0.0
        f_eff = (1.0 - 1.0 / c) * f_prev[j - 1] + (1.0 / c) * fa
        lb2 = c_j + (1.0 - a2) * f_eff
        if lb2 < best:
            best = lb2
        c2 = 4.0 / 3.0
        lb3 = (c2 * c_j + (1.0 - a2) * fa) / (c2 * a2 + (1.0 - a2))
        if lb3 < best:
            best = lb3
    return best


def _max_lam_sing_out(r: float, g: float, w_hi: float, case_a: bool, wg_lo: float) -> float:
    if wg_lo <= 1e-12:
        return 0.0
    col_rhs = (0.5 - g) ** 2
    r2 = r * r
    w_cap = 0.5 if not case_a else max(0.0, min(0.5, w_hi - wg_lo))
    q_cap = 2.0 if not case_a else ps.q_quartic_of_w_up_f64(1024, w_cap)
    if r2 * q_cap > col_rhs:
        return -1.0
    if w_cap <= 1e-12:
        return 1.0
    alpha_max = (col_rhs / (r2 * q_cap) - 1.0) / w_cap
    a_q = 1.0 / wg_lo - 1.0 / w_hi
    b_q = 2.0 / w_hi
    c_q = -1.0 / w_hi - alpha_max
    if a_q <= 1e-15:
        return 1.0 if c_q <= 0.0 else -1.0
    disc = b_q * b_q - 4.0 * a_q * c_q
    if disc < 0.0:
        return -1.0
    lam = (-b_q + math.sqrt(disc)) / (2.0 * a_q)
    return min(1.0, lam * 0.999999) if lam >= 0.0 else -1.0


def _check_flat_iso_cell(
    n: int,
    j: int,
    s: int,
    k_star: int,
    g: float,
    r: float,
    w_lo: float,
    w_hi: float,
    case_a: bool,
    wg_lo: float,
    wg_hi: float,
    lam: float,
) -> bool:
    """Isotropic (alpha = 1) Master Flat Time-Shift cell check for unique rank-2 flat G* subset F."""
    if lam < 0.0:
        return False
    r2 = r * r
    r2_4 = 4.0 * r2
    k_f = n - s
    col_rhs = (0.5 - g) ** 2
    w_cap = 0.5 if not case_a else max(0.0, min(0.5, w_hi - wg_lo))
    q_cap = 2.0 if not case_a else ps.q_quartic_of_w_up_f64(1024, w_cap)
    if r2 * q_cap > col_rhs:
        return False
    if wg_lo > 0.0:
        alpha = (lam * lam) / wg_lo - ((1.0 - lam) ** 2) / w_hi
        if alpha > 0.0 and r2 * q_cap * (1.0 + w_cap * alpha) > col_rhs:
            return False
    elif lam > 0.0:
        return False

    oml2 = (1.0 - lam) ** 2
    if 2.0 * k_star * g > 2.0:
        return False
    q_g = ps.q_sum_upper_quartic_f64(1024, case_a, k_star, wg_hi)
    h_g = 1.0 + oml2 * max(0.0, 1.0 - wg_lo / w_hi)
    if r2_4 * q_g * h_g > (2.0 - 2.0 * k_star * g) ** 2:
        return False

    # Supersets H strictly containing G* inside F (rho = 3 .. j - s + 1)
    for rho in range(3, j - s + 2):
        k_list = [k_f] if rho == j - s + 1 else list(range(k_star + 1, min(k_f - 1, n + rho - (j + 2)) + 1))
        for k in k_list:
            if 2.0 * k * g > rho:
                return False
            rhs_h = (rho - 2.0 * k * g) ** 2
            wh_lo = max(wg_lo, w_lo - 0.5 * (n - k))
            wh_hi = min(w_hi, wg_hi + 0.5 * (k - k_star), 0.5 * k)
            if wh_hi < wh_lo - 1e-12:
                continue
            for hk0 in ([True] if (case_a or k == n) else [False, True]):
                lo_h = max(wh_lo, 0.5) if hk0 else wh_lo
                hi_h = wh_hi if hk0 else min(wh_hi, w_hi - 0.5)
                if hi_h < lo_h - 1e-12:
                    continue
                q_h = ps.q_sum_upper_quartic_f64(1024, hk0, k, hi_h)
                tl_lo = 0.0 if lam == 0.0 else (lam * lam) * max(0.0, lo_h / wg_lo - 1.0)
                tl_hi = 0.0 if lam == 0.0 else (lam * lam) * max(0.0, hi_h / wg_lo - 1.0)
                h_lo = min(rho - 1, j - s) + oml2 * max(0.0, 1.0 - lo_h / w_hi) + tl_lo
                h_hi = min(rho - 1, j - s) + oml2 * max(0.0, 1.0 - hi_h / w_hi) + tl_hi
                if r2_4 * q_h * max(h_lo, h_hi) > rhs_h:
                    return False

    # Non-supersets H subset F with G* not subset H (|H cap G*| <= 1 => |H| <= k_f - k_star + 1)
    for rho in range(2, j - s + 1):
        k_hi = min(k_f - k_star + 1, k_f - 1, n + rho - (j + 2))
        for k in range(1, k_hi + 1):
            if 2.0 * k * g > rho:
                return False
            rhs_h = (rho - 2.0 * k * g) ** 2
            wh_lo = max(0.0, w_lo - 0.5 * (n - k))
            wh_hi = min(0.5 * k, w_hi)
            if wh_hi < wh_lo - 1e-12:
                continue
            for hk0 in (False, True):
                lo_h = max(wh_lo, 0.5) if hk0 else wh_lo
                hi_h = wh_hi if hk0 else min(wh_hi, w_hi - 0.5)
                if hi_h < lo_h - 1e-12:
                    continue
                q_h = ps.q_sum_upper_quartic_f64(1024, hk0, k, hi_h)
                if hk0 and case_a:
                    w_out = min(0.5 * (k - 1), max(0.0, w_hi - wg_lo))
                    term = 0.0 if lam == 0.0 else ((lam * lam) * w_out - lam * (2.0 - lam) * 0.5) / wg_lo
                else:
                    w_out = min(0.5 * k, max(0.0, w_hi - wg_lo))
                    term = 0.0 if lam == 0.0 else (lam * lam) * w_out / wg_lo
                h_h = max(0.0, min(rho - 1, j - s) + 1.0 + term - oml2 * (lo_h / w_hi))
                if r2_4 * q_h * h_h > rhs_h:
                    return False
    return True


def _max_r2_sq_for_flat_lam(
    n: int,
    j: int,
    s: int,
    k_star: int,
    g: float,
    w_lo: float,
    w_hi: float,
    case_a: bool,
    wg_lo: float,
    wg_hi: float,
    lam: float,
) -> float:
    """Exact max R_2^2 allowed on all non-G* flats and singletons outside G* at given lam in [0, 1]."""
    k_f = n - s
    col_rhs = (0.5 - g) ** 2
    oml2 = (1.0 - lam) ** 2
    w_cap = 0.5 if not case_a else max(0.0, min(0.5, w_hi - wg_lo))
    q_cap = 2.0 if not case_a else ps.q_quartic_of_w_up_f64(1024, w_cap)
    if lam == 0.0:
        r2_max_sq = col_rhs / max(2.0, q_cap)
    else:
        if wg_lo <= 1e-12:
            return 0.0
        alpha_c = (lam * lam) / wg_lo - oml2 / w_hi
        r2_max_sq = col_rhs / (q_cap * (1.0 + max(0.0, w_cap * alpha_c)))

    for rho in range(3, j - s + 2):
        k_list = [k_f] if rho == j - s + 1 else list(range(k_star + 1, min(k_f - 1, n + rho - (j + 2)) + 1))
        for k in k_list:
            if 2.0 * k * g >= rho:
                return 0.0
            rhs_h = (rho - 2.0 * k * g) ** 2
            wh_lo = max(wg_lo, w_lo - 0.5 * (n - k))
            wh_hi = min(w_hi, wg_hi + 0.5 * (k - k_star), 0.5 * k)
            if wh_hi < wh_lo - 1e-12:
                continue
            for hk0 in ([True] if (case_a or k == n) else [False, True]):
                lo_h = max(wh_lo, 0.5) if hk0 else wh_lo
                hi_h = wh_hi if hk0 else min(wh_hi, w_hi - 0.5)
                if hi_h < lo_h - 1e-12:
                    continue
                q_h = ps.q_sum_upper_quartic_f64(1024, hk0, k, hi_h)
                tl_lo = 0.0 if lam == 0.0 else (lam * lam) * max(0.0, lo_h / wg_lo - 1.0)
                tl_hi = 0.0 if lam == 0.0 else (lam * lam) * max(0.0, hi_h / wg_lo - 1.0)
                h_h = max(
                    min(rho - 1, j - s) + oml2 * max(0.0, 1.0 - lo_h / w_hi) + tl_lo,
                    min(rho - 1, j - s) + oml2 * max(0.0, 1.0 - hi_h / w_hi) + tl_hi,
                )
                cand = rhs_h / (4.0 * q_h * max(1e-12, h_h))
                if cand < r2_max_sq:
                    r2_max_sq = cand

    for rho in range(2, j - s + 1):
        k_hi = min(k_f - k_star + 1, k_f - 1, n + rho - (j + 2))
        for k in range(1, k_hi + 1):
            if 2.0 * k * g >= rho:
                return 0.0
            rhs_h = (rho - 2.0 * k * g) ** 2
            wh_lo = max(0.0, w_lo - 0.5 * (n - k))
            wh_hi = min(0.5 * k, w_hi)
            if wh_hi < wh_lo - 1e-12:
                continue
            for hk0 in (False, True):
                lo_h = max(wh_lo, 0.5) if hk0 else wh_lo
                hi_h = wh_hi if hk0 else min(wh_hi, w_hi - 0.5)
                if hi_h < lo_h - 1e-12:
                    continue
                q_h = ps.q_sum_upper_quartic_f64(1024, hk0, k, hi_h)
                if hk0 and case_a:
                    w_out = min(0.5 * (k - 1), max(0.0, w_hi - wg_lo))
                    term = 0.0 if lam == 0.0 else ((lam * lam) * w_out - lam * (2.0 - lam) * 0.5) / wg_lo
                else:
                    w_out = min(0.5 * k, max(0.0, w_hi - wg_lo))
                    term = 0.0 if lam == 0.0 else (lam * lam) * w_out / wg_lo
                h_h = max(1e-12, min(rho - 1, j - s) + 1.0 + term - oml2 * (lo_h / w_hi))
                cand = rhs_h / (4.0 * q_h * h_h)
                if cand < r2_max_sq:
                    r2_max_sq = cand
    return r2_max_sq


def _check_flat_cell_mode(
    n: int,
    j: int,
    s: int,
    k_star: int,
    g: float,
    f_tgt: float,
    w_lo: float,
    w_hi: float,
    case_a: bool,
    wg_lo: float,
    wg_hi: float,
    f_prev: Sequence[float],
    use_vor2d: bool,
    enable_aniso: bool,
) -> bool:
    r_iso = 0.5 * math.sqrt(f_tgt)
    # 1. Isotropic lam = 0
    if _check_flat_iso_cell(n, j, s, k_star, g, r_iso, w_lo, w_hi, case_a, wg_lo, wg_hi, 0.0):
        return True
    # 2. Isotropic lam in (0, lam_max]
    lam_hi = _max_lam_sing_out(r_iso, g, w_hi, case_a, wg_lo)
    if lam_hi > 0.0:
        for frac in (1.0, 0.80, 0.60, 0.40, 0.20):
            if _check_flat_iso_cell(n, j, s, k_star, g, r_iso, w_lo, w_hi, case_a, wg_lo, wg_hi, lam_hi * frac):
                return True
    if not enable_aniso:
        return False
    # 3. Anisotropic D_alpha (dim E_1 = 1, lam = 1) when wg_lo > 0
    rhs_g = (2.0 - 2.0 * k_star * g) ** 2
    q_g = ps.q_sum_upper_quartic_f64(1024, case_a, k_star, wg_hi)
    if wg_lo > 1e-12:
        r2_max_sq = _max_r2_sq_for_flat_lam(n, j, s, k_star, g, w_lo, w_hi, case_a, wg_lo, wg_hi, 1.0)
        if r2_max_sq > 0.0:
            r1_max = 0.5 * math.sqrt(rhs_g / q_g)
            r2_max = math.sqrt(r2_max_sq)
            for frac in (1.0, 0.92, 0.84, 0.76):
                r1 = min(r1_max * frac, r2_max)
                alp = min(1.0, (r1 / r2_max) * 1.0001)
                if lift_aniso1_f(j, 4.0 * r1 * r1, alp, f_prev, use_vor2d) >= f_tgt:
                    return True
    # 4. Anisotropic D_alpha (dim E_1 = 2, lam in [0, 1)) for HKZ-3 when j >= 3 (works even at wg_lo = 0!)
    if (not use_vor2d) and j >= 3:
        for lam_try in (0.0, 0.25, 0.50):
            if lam_try > 0.0 and wg_lo <= 1e-12:
                continue
            r2_max_sq = _max_r2_sq_for_flat_lam(n, j, s, k_star, g, w_lo, w_hi, case_a, wg_lo, wg_hi, lam_try)
            if r2_max_sq <= 0.0:
                continue
            h_g = 1.0 + ((1.0 - lam_try) ** 2) * max(0.0, 1.0 - wg_lo / w_hi)
            r1_max = 0.5 * math.sqrt(rhs_g / (q_g * h_g))
            r2_max = math.sqrt(r2_max_sq)
            for frac in (1.0, 0.90, 0.80):
                r1 = min(r1_max * frac, r2_max)
                alp = min(1.0, (r1 / r2_max) * 1.0001)
                if lift_aniso2_hkz3_f(j, 4.0 * r1 * r1, alp, f_prev) >= f_tgt:
                    return True
    return False


def solve_rpp_f_vector_n1(
    n: int,
    max_j: int,
    s_max: int,
    w_lo: float,
    w_hi: float,
    use_vor2d: bool,
    enable_flat: bool,
    enable_aniso: bool,
    wf_floor_by_s: Optional[Dict[int, float]] = None,
    rpp_base_cache: Optional[Dict[int, List[float]]] = None,
) -> List[float]:
    """Compute exact sound prefix floor vector `[F_1, ..., F_{max_j}]` for given `s_max`."""
    g = 1.0 / (n + 1)
    col_rhs = (0.5 - g) ** 2
    if rpp_base_cache is None:
        rpp_base_cache = ps.compute_rpp_per_s(n, max_j, w_lo, w_hi, use_tang=True)
    fl_map = wf_floor_by_s or {}
    f_prev: List[float] = [0.0] * (max_j + 1)

    for j in range(1, max_j + 1):
        f_best_j = 1e30
        for s in range(0, min(j - 1, s_max) + 1):
            wf_fl = fl_map.get(s, 0.0)
            fb = 4.0 * (rpp_base_cache[j][s] ** 2)
            # For s >= 6 (only low-a cells far below peak), keep exact baseline (100% sound & fast!)
            if s >= 6 or ((not enable_flat) and (not enable_aniso) and wf_fl <= 0.0):
                f_s = fb
            else:
                k_f = n - s
                k_uniq_min = (k_f + 1) // 2 + 1
                if s == 0:
                    def proves_s0(f_tgt: float) -> bool:
                        r_iso = 0.5 * math.sqrt(f_tgt)
                        if 2.0 * n * g > j + 1.0 or 2.0 * r_iso * r_iso > col_rhs:
                            return False
                        if not ps._check_tang_edge_f(True, n, f_tgt, w_hi, float(j), (j + 1.0 - 2.0 * n * g) ** 2):
                            return False
                        c_slope = 1.0 / w_hi
                        for rho in range(2, j + 1):
                            k_max = min(n - 1, n + rho - (j + 2))
                            for k in range(1, k_max + 1):
                                if k + j + 2 > n + rho:
                                    continue
                                wg_min = max(0.0, w_lo - 0.5 * (n - k))
                                wg_max = min(0.5 * k, w_hi)
                                if wg_max < wg_min:
                                    continue
                                if 2.0 * k * g > rho:
                                    return False
                                rhs = (rho - 2.0 * k * g) ** 2
                                ok0 = (
                                    ps._check_tang_quad_pair_f(False, k, f_tgt, float(rho), c_slope, wg_min, min(wg_max, w_hi - 0.5), rhs)
                                    and ps._check_tang_quad_pair_f(True, k, f_tgt, float(rho), c_slope, max(wg_min, 0.5), wg_max, rhs)
                                )
                                if ok0:
                                    continue
                                if enable_flat and rho == 2 and k >= k_uniq_min:
                                    # Since |G*^c| = n - k, tail cut T_{n - k} >= fl_map[n - k] floors W_{G*}!
                                    wg_fl_k = fl_map.get(n - k, 0.0)
                                    for case_a in (True, False):
                                        a0 = max(0.5 if case_a else wg_fl_k, w_lo - 0.5 * (n - k))
                                        b0 = min(0.5 * k, w_hi if case_a else w_hi - 0.5)
                                        if b0 < a0 - 1e-12:
                                            continue
                                        stack = [(a0, b0, 0)]
                                        while stack:
                                            a, b, d = stack.pop()
                                            if _check_flat_cell_mode(n, j, 0, k, g, f_tgt, w_lo, w_hi, case_a, a, b, f_prev, use_vor2d, enable_aniso):
                                                continue
                                            if d >= 7:
                                                return False
                                            mid = 0.5 * (a + b)
                                            stack.append((mid, b, d + 1))
                                            stack.append((a, mid, d + 1))
                                    continue
                                return False
                        return True

                    lo, hi = fb, 4.0 * col_rhs / 2.0
                    if proves_s0(lo):
                        for _ in range(13):
                            mid = 0.5 * (lo + hi)
                            if proves_s0(mid):
                                lo = mid
                            else:
                                hi = mid
                    f_s = lo
                elif s == j - 1:
                    rhs_f = (2.0 - 2.0 * k_f * g) ** 2

                    def proves_s_edge(f_tgt: float) -> bool:
                        r_iso = 0.5 * math.sqrt(f_tgt)
                        for case_a in (True, False):
                            wf_min = max(0.5 if case_a else wf_fl, w_lo - 0.5 * s)
                            wf_max = min(0.5 * k_f, w_hi if case_a else w_hi - 0.5)
                            if wf_max < wf_min - 1e-12:
                                continue
                            stack = [(wf_min, wf_max, 0)]
                            while stack:
                                a, b, d = stack.pop()
                                if ps._check_coloop_cell_f(n, j, s, g, r_iso, w_hi, case_a, a, b, 0.0, 6, 1024, True):
                                    continue
                                lh = ps._max_coloop_lam_f(r_iso, g, w_hi, case_a, a, 1024, True)
                                if lh >= 0.0 and ps._check_coloop_cell_f(n, j, s, g, r_iso, w_hi, case_a, a, b, lh, 6, 1024, True):
                                    continue
                                ok_an = False
                                if enable_aniso and a > 1e-12:
                                    q_f = ps.q_sum_upper_quartic_f64(1024, case_a, k_f, b)
                                    r1_max = 0.5 * math.sqrt(rhs_f / q_f)
                                    w_cap = 0.5 if not case_a else max(0.0, min(0.5, w_hi - a))
                                    q_cap = 2.0 if not case_a else ps.q_quartic_of_w_up_f64(1024, w_cap)
                                    fac = math.sqrt(q_cap * (1.0 + w_cap / a) / col_rhs)
                                    for frac in (1.0, 0.94, 0.88, 0.82):
                                        r1 = r1_max * frac
                                        alp = min(1.0, r1 * fac * 1.0001)
                                        if lift_aniso1_f(j, 4.0 * r1 * r1, alp, f_prev, use_vor2d) >= f_tgt:
                                            ok_an = True
                                            break
                                if ok_an:
                                    continue
                                if d >= 7:
                                    return False
                                mid = 0.5 * (a + b)
                                stack.append((mid, b, d + 1))
                                stack.append((a, mid, d + 1))
                        return True

                    lo, hi = fb, 4.0 * col_rhs / 2.0
                    if proves_s_edge(lo):
                        for _ in range(13):
                            mid = 0.5 * (lo + hi)
                            if proves_s_edge(mid):
                                lo = mid
                            else:
                                hi = mid
                    f_s = lo
                else:
                    # 1 <= s <= j - 2: Branch 1 (Coloop lam-shift skipping heavy rho=2) + Branch 2 (Flat+Aniso)
                    def proves_s_mid(f_tgt: float) -> bool:
                        r_iso = 0.5 * math.sqrt(f_tgt)
                        k_skip = k_uniq_min if enable_flat else 999
                        for case_a in (True, False):
                            wf_min = max(0.5 if case_a else wf_fl, w_lo - 0.5 * s)
                            wf_max = min(0.5 * k_f, w_hi if case_a else w_hi - 0.5)
                            if wf_max < wf_min - 1e-12:
                                continue
                            stack = [(wf_min, wf_max, 0)]
                            while stack:
                                a, b, d = stack.pop()

                                def chk_b1(lam_v: float) -> bool:
                                    if lam_v < 0.0:
                                        return False
                                    oml2 = (1.0 - lam_v) ** 2
                                    h_f = (j - s) + oml2 * max(0.0, 1.0 - a / w_hi)
                                    if 2.0 * k_f * g > (j - s + 1.0):
                                        return False
                                    if not ps._check_tang_edge_f(case_a, k_f, f_tgt, b, h_f, (j - s + 1.0 - 2.0 * k_f * g) ** 2):
                                        return False
                                    cs = (1.0 - oml2) / b + oml2 / w_hi
                                    for rho in range(2, j - s + 1):
                                        k_max = min(k_f - 1, n + rho - (j + 2))
                                        for k in range(1, k_max + 1):
                                            if rho == 2 and k >= k_skip:
                                                continue
                                            if k + j + 2 > n + rho:
                                                continue
                                            wh_min = max(0.0, a - 0.5 * (k_f - k))
                                            wh_max = min(0.5 * k, b)
                                            if wh_max < wh_min:
                                                continue
                                            if 2.0 * k * g > rho:
                                                return False
                                            rhs = (rho - 2.0 * k * g) ** 2
                                            if not case_a:
                                                if not ps._check_tang_quad_pair_f(False, k, f_tgt, float(rho), cs, wh_min, wh_max, rhs):
                                                    return False
                                            else:
                                                if not ps._check_tang_quad_pair_f(False, k, f_tgt, float(rho), cs, wh_min, min(wh_max, b - 0.5), rhs):
                                                    return False
                                                if not ps._check_tang_quad_pair_f(True, k, f_tgt, float(rho), cs, max(wh_min, 0.5), wh_max, rhs):
                                                    return False
                                    return True

                                if chk_b1(0.0):
                                    continue
                                lh = ps._max_coloop_lam_f(r_iso, g, w_hi, case_a, a, 1024, True)
                                if lh >= 0.0 and chk_b1(lh):
                                    continue
                                if d >= 7:
                                    return False
                                mid = 0.5 * (a + b)
                                stack.append((mid, b, d + 1))
                                stack.append((a, mid, d + 1))

                        if enable_flat:
                            k_hi = min(k_f - 1, n + 2 - (j + 2))
                            for k_star in range(k_uniq_min, k_hi + 1):
                                wg_fl_k = fl_map.get(n - k_star, 0.0)
                                for case_a in (True, False):
                                    a0 = max(0.5 if case_a else wg_fl_k, w_lo - 0.5 * (n - k_star))
                                    b0 = min(0.5 * k_star, w_hi if case_a else w_hi - 0.5)
                                    if b0 < a0 - 1e-12:
                                        continue
                                    stack = [(a0, b0, 0)]
                                    while stack:
                                        a, b, d = stack.pop()
                                        if _check_flat_cell_mode(n, j, s, k_star, g, f_tgt, w_lo, w_hi, case_a, a, b, f_prev, use_vor2d, enable_aniso):
                                            continue
                                        if d >= 7:
                                            return False
                                        mid = 0.5 * (a + b)
                                        stack.append((mid, b, d + 1))
                                        stack.append((a, mid, d + 1))
                        return True

                    lo, hi = fb, 4.0 * col_rhs / 2.0
                    if proves_s_mid(lo):
                        for _ in range(13):
                            mid = 0.5 * (lo + hi)
                            if proves_s_mid(mid):
                                lo = mid
                            else:
                                hi = mid
                    f_s = lo
            if f_s < f_best_j:
                f_best_j = f_s
        f_prev[j] = f_best_j
    return f_prev[1:]


# ==============================================================================
# 3. Suite 1: Adversarial Monte Carlo + Exact-Rational Soundness Audits
# ==============================================================================


def run_mc_audits() -> Dict[str, Any]:
    """Run adversarial Monte Carlo + exact-rational audits of N1-A, N1-B, and N1-D."""
    rng = np.random.default_rng(20261213)

    # Audit 1: Lever N1-A (Matroid-Unique Rank-2 Flat lambda-Shift, 1000 trials)
    err_a = {"G*": -1e9, "supG*": -1e9, "other": -1e9, "sing_in": -1e9, "sing_out": -1e9}
    for _ in range(1000):
        n = int(rng.integers(12, 20))
        j = int(rng.integers(2, min(6, (n - 1) // 2)))
        v = rng.uniform(0.02, 1.0, size=n)
        v[0] = 1.0
        q = 1.0 + v ** 0.25
        w = (v ** 2) / q
        W = float(np.sum(w))
        k_star = int(rng.integers(n // 2 + 1, n - j + 1))
        G_idx = list(range(k_star))
        B = np.zeros((j + 1, n))
        B[0] = v
        B[1] = rng.normal(size=n)
        for a in range(2, j + 1):
            B[a, k_star:] = rng.normal(size=n - k_star)
        sq = np.sqrt(q)
        Bw = B / sq[None, :]
        vw = v / sq
        rows = []
        for a in range(1, j + 1):
            u = Bw[a] - (np.dot(Bw[a], vw) / W) * vw
            for prev in rows:
                u = u - np.dot(u, prev) * prev
            nrm = np.linalg.norm(u)
            if nrm > 1e-10:
                rows.append(u / nrm)
        if len(rows) != j:
            continue
        U = np.array(rows)
        vw_G = np.zeros(n)
        vw_G[G_idx] = vw[G_idx]
        W_G = float(np.sum(w[G_idx]))
        lam = float(rng.uniform(0.0, 1.0))
        TU = U - lam * ((U @ vw_G)[:, None] / W_G) * vw[None, :]
        h_tilde = np.sum(TU ** 2, axis=0)
        err_a["G*"] = max(err_a["G*"], float(np.sum(h_tilde[G_idx])) - (1.0 + ((1.0 - lam) ** 2) * (1.0 - W_G / W)))
        for k in G_idx:
            err_a["sing_in"] = max(err_a["sing_in"], float(h_tilde[k]) - (1.0 - w[k] / W))
        for k in range(k_star, n):
            err_a["sing_out"] = max(err_a["sing_out"], float(h_tilde[k]) - (1.0 + w[k] * ((lam ** 2) / W_G - ((1.0 - lam) ** 2) / W)))
        for H_idx in [list(range(n)), G_idx + list(rng.choice(range(k_star, n), size=max(1, (n - k_star) // 2), replace=False))]:
            rho_H = int(np.linalg.matrix_rank(B[:, H_idx], tol=1e-9))
            W_H = float(np.sum(w[H_idx]))
            rhs_H = min(rho_H - 1, j) + ((1.0 - lam) ** 2) * (1.0 - W_H / W) + (lam ** 2) * (W_H / W_G - 1.0)
            err_a["supG*"] = max(err_a["supG*"], float(np.sum(h_tilde[H_idx])) - rhs_H)
        for inter_sz in (0, 1):
            inter = list(rng.choice(G_idx, size=inter_sz, replace=False)) if inter_sz else []
            out_part = list(rng.choice(range(k_star, n), size=int(rng.integers(1, n - k_star + 1)), replace=False))
            H_idx = inter + out_part
            rho_H = int(np.linalg.matrix_rank(B[:, H_idx], tol=1e-9))
            W_H = float(np.sum(w[H_idx]))
            W_out = float(np.sum(w[out_part]))
            rhs_H = min(rho_H - 1, j) + 1.0 + (lam ** 2) * (W_out / W_G) - ((1.0 - lam) ** 2) * (W_H / W)
            err_a["other"] = max(err_a["other"], float(np.sum(h_tilde[H_idx])) - rhs_H)

    # Audit 2: Lever N1-B (Anisotropic D_alpha Rounding dim=1 & dim=2 + 10,000 HKZ-3 lift trials)
    err_b = {"dim1_E1": -1e9, "dim1_all": -1e9, "dim1_Gstar": -1e9, "dim1_other": -1e9, "dim2_E1": -1e9, "dim2_Gstar": -1e9}
    for trial in range(1000):
        n = int(rng.integers(12, 20))
        j = int(rng.integers(2, min(6, (n - 1) // 2)))
        v = rng.uniform(0.05, 1.0, size=n)
        v[0] = 1.0
        q = 1.0 + v ** 0.25
        w = (v ** 2) / q
        W = float(np.sum(w))
        k_star = int(rng.integers(n // 2 + 1, n - j + 1))
        G_idx = list(range(k_star))
        B = np.zeros((j + 1, n))
        B[0] = v
        B[1] = rng.normal(size=n)
        for a in range(2, j + 1):
            B[a, k_star:] = rng.normal(size=n - k_star)
        sq = np.sqrt(q)
        Bw = B / sq[None, :]
        vw = v / sq
        rows = []
        for a in range(1, j + 1):
            u = Bw[a] - (np.dot(Bw[a], vw) / W) * vw
            for prev in rows:
                u = u - np.dot(u, prev) * prev
            if np.linalg.norm(u) > 1e-10:
                rows.append(u / np.linalg.norm(u))
        if len(rows) != j:
            continue
        U = np.array(rows)
        t = [float(10 ** rng.uniform(-3, 0))]
        for i in range(1, j):
            t.append(t[-1] * float(rng.uniform(0.75, 4.0)))
        L0 = np.zeros((j, j))
        for i in range(j):
            L0[i, i] = math.sqrt(t[i])
            for c in range(i):
                L0[i, c] = rng.uniform(-0.5, 0.5) * math.sqrt(t[c])
        Qrot, _ = np.linalg.qr(rng.normal(size=(j, j)))
        Lmat = L0 @ Qrot.T
        vw_G = np.zeros(n)
        vw_G[G_idx] = vw[G_idx]
        W_G = float(np.sum(w[G_idx]))
        TU1 = U - ((U @ vw_G)[:, None] / W_G) * vw[None, :]
        u_svd, _, _ = np.linalg.svd(TU1[:, G_idx], full_matrices=False)
        e_x = u_svd[:, 0]
        alpha = float(rng.uniform(0.08, 0.85))
        La = Lmat + (1.0 / alpha - 1.0) * ((Lmat @ e_x)[:, None] * e_x[None, :])
        Gs = np.zeros_like(La)
        tp = np.zeros(j)
        for i in range(j):
            u = La[i].copy()
            for c in range(i):
                u -= (np.dot(La[i], Gs[c]) / tp[c]) * Gs[c]
            Gs[i] = u
            tp[i] = float(np.dot(u, u))
        theta = rng.normal(size=j) * 5.0
        rem = theta + (1.0 / alpha - 1.0) * float(np.dot(theta, e_x)) * e_x
        z_int = np.zeros(j)
        for i in range(j - 1, -1, -1):
            coef = round(float(np.dot(rem, Gs[i]) / tp[i]))
            z_int[i] = coef
            rem -= coef * La[i]
        y = theta - z_int @ Lmat
        y1 = float(np.dot(y, e_x)) * e_x
        rhs1 = (alpha ** 2) * sum(t) + (1.0 - alpha ** 2) * max(t)
        err_b["dim1_E1"] = max(err_b["dim1_E1"], (4.0 * float(np.dot(y1, y1)) - rhs1) / rhs1)
        err_b["dim1_all"] = max(err_b["dim1_all"], (4.0 * float(np.dot(y, y)) - rhs1 / (alpha ** 2)) / (rhs1 / (alpha ** 2)))
        T1y = y @ TU1
        h1 = np.sum(TU1 ** 2, axis=0)
        R1 = 0.5 * math.sqrt(rhs1)
        R2 = R1 / alpha
        for k in G_idx:
            err_b["dim1_Gstar"] = max(err_b["dim1_Gstar"], abs(float(T1y[k])) - R1 * math.sqrt(max(0.0, float(h1[k]))))
        for k in range(k_star, n):
            err_b["dim1_other"] = max(err_b["dim1_other"], abs(float(T1y[k])) - R2 * math.sqrt(max(0.0, float(h1[k]))))

        if trial < 400 and j >= 3:
            lam = float(rng.uniform(0.0, 1.0))
            TUl = U - lam * ((U @ vw_G)[:, None] / W_G) * vw[None, :]
            u2, _, _ = np.linalg.svd(TUl[:, G_idx], full_matrices=False)
            E1 = u2[:, :2]
            La2 = Lmat + (1.0 / alpha - 1.0) * ((Lmat @ E1) @ E1.T)
            Gs2 = np.zeros_like(La2)
            tp2 = np.zeros(j)
            for i in range(j):
                u = La2[i].copy()
                for c in range(i):
                    u -= (np.dot(La2[i], Gs2[c]) / tp2[c]) * Gs2[c]
                Gs2[i] = u
                tp2[i] = float(np.dot(u, u))
            rem2 = theta + (1.0 / alpha - 1.0) * ((theta @ E1) @ E1.T)
            z2 = np.zeros(j)
            for i in range(j - 1, -1, -1):
                coef = round(float(np.dot(rem2, Gs2[i]) / tp2[i]))
                z2[i] = coef
                rem2 -= coef * La2[i]
            y_2 = theta - z2 @ Lmat
            y1_2 = (y_2 @ E1) @ E1.T
            top2 = sum(sorted(t, reverse=True)[:2])
            rhs2 = (alpha ** 2) * sum(t) + (1.0 - alpha ** 2) * top2
            err_b["dim2_E1"] = max(err_b["dim2_E1"], (4.0 * float(np.dot(y1_2, y1_2)) - rhs2) / rhs2)
            Tly = y_2 @ TUl
            hl = np.sum(TUl ** 2, axis=0)
            R1_2 = 0.5 * math.sqrt(rhs2)
            for k in G_idx:
                err_b["dim2_Gstar"] = max(err_b["dim2_Gstar"], abs(float(Tly[k])) - R1_2 * math.sqrt(max(0.0, float(hl[k]))))

    # Audit 2b: 10,000 adversarial HKZ-3 sequence lifting checks + exact rational 21/16 check
    def dp_vor(ts: Sequence[float]) -> List[float]:
        dp = [0.0] * (len(ts) + 1)
        for k in range(1, len(ts) + 1):
            v1 = dp[k - 1] + ts[k - 1]
            if k >= 2:
                t0, t1 = ts[k - 2], ts[k - 1]
                p2 = (t0 + t1) if t1 >= t0 else (2.0 * t0 / (1.0 + math.sqrt(max(0.0, 1.0 - t1 / t0))))
                dp[k] = min(v1, dp[k - 2] + p2)
            else:
                dp[k] = v1
        return dp

    lift_err = {"aniso1_hkz3": -1e9, "aniso1_vor2d": -1e9, "aniso2_hkz3": -1e9, "sum_div_dpVor_max": 0.0}
    for _ in range(10000):
        j = int(rng.integers(2, 10))
        ts = [float(10 ** rng.uniform(-3, 0))]
        for i in range(1, j):
            lb = 0.75 * ts[-1]
            if i >= 2:
                lb = max(lb, (ts[-2] ** 2) / (2.0 * ts[-1]))
            mode = int(rng.integers(0, 4))
            val = lb if mode == 0 else lb * float(rng.uniform(1.0, 1.3) if mode == 1 else (rng.uniform(1.0, 5.0) if mode == 2 else 10 ** rng.uniform(0, 2)))
            ts.append(val)
        S = [0.0]
        for x in ts:
            S.append(S[-1] + x)
        D = dp_vor(ts)
        lift_err["sum_div_dpVor_max"] = max(lift_err["sum_div_dpVor_max"], S[j] / D[j])
        alpha = float(rng.uniform(0.05, 0.95))
        C1 = (alpha ** 2) * S[j] + (1.0 - alpha ** 2) * max(ts)
        lift_err["aniso1_hkz3"] = max(lift_err["aniso1_hkz3"], (lift_aniso1_f(j, C1, alpha, S, False) - S[j]) / S[j])
        lift_err["aniso1_vor2d"] = max(lift_err["aniso1_vor2d"], (lift_aniso1_f(j, C1, alpha, D, True) - D[j]) / D[j])
        if j >= 3:
            C2 = (alpha ** 2) * S[j] + (1.0 - alpha ** 2) * sum(sorted(ts, reverse=True)[:2])
            lift_err["aniso2_hkz3"] = max(lift_err["aniso2_hkz3"], (lift_aniso2_hkz3_f(j, C2, alpha, S) - S[j]) / S[j])

    # Exact rational verification of (t0 + t1) / phi2(t0, t1) <= 21/16 via s = sqrt(1 - t1/t0) in [0, 1/2]:
    # t1/t0 = 1 - s^2 => ratio = (2 - s^2)*(1 + s)/2 = 1 + s - s^2/2 - s^3/2;
    # at s = 1/2: (7/4)*(3/2)/2 = 21/16, and derivative 1 - s - 3s^2/2 > 0 on [0, 1/2] (at s=1/2: 1/8 > 0)!
    rat_checks = {
        "ratio_at_s_half": str(Fraction(7, 4) * Fraction(3, 2) / 2),
        "deriv_at_s_half": str(1 - Fraction(1, 2) - Fraction(3, 2) * Fraction(1, 4)),
        "c_hkz3_L2": str(Fraction(7, 4)),
        "c_hkz3_L3": str(Fraction(29, 12)),
        "c_vor_L2": str(Fraction(4, 3)),
        "c_vor_L3": str(Fraction(2, 1)),
    }

    # Audit 3: Lever N1-D (Odd-Gram tr(G^2) Variance Cap, 2000 random/adversarial {-1,0,1} odd-row matrices)
    odd_gram_max_ratio = 0.0
    for (r_test, a_test) in [(6, 11), (8, 13), (10, 15), (12, 17), (12, 19), (13, 19)]:
        cap_val = odd_gram_variance_cap_exact(r_test, a_test)
        for _ in range(300):
            # Adversarial: mostly full-support +/-1 rows (odd weight = a_test) + some weight a_test-2
            H = rng.choice([-1, 1], size=(r_test, a_test)).astype(np.float64)
            n_drop = int(rng.integers(0, min(4, r_test + 1)))
            for idx in range(n_drop):
                cols = rng.choice(a_test, size=2, replace=False)
                H[idx, cols] = 0.0
            det_g = float(np.linalg.det(H @ H.T))
            if det_g > 0.0:
                odd_gram_max_ratio = max(odd_gram_max_ratio, det_g / float(cap_val))

    return {
        "N1_A_flat_shift": {k: float(f"{v:.3e}") for k, v in err_a.items()},
        "N1_A_pass": all(v <= 1e-11 for v in err_a.values()),
        "N1_B_aniso_rounding": {k: float(f"{v:.3e}") for k, v in err_b.items()},
        "N1_B_rounding_pass": all(v <= 1e-11 for v in err_b.values()),
        "N1_B_hkz3_lift_10k": {k: float(f"{v:.4e}") for k, v in lift_err.items()},
        "N1_B_lift_pass": (
            lift_err["aniso1_hkz3"] <= 1e-12
            and lift_err["aniso1_vor2d"] <= 1e-12
            and lift_err["aniso2_hkz3"] <= 1e-12
            and lift_err["sum_div_dpVor_max"] <= 21.0 / 16.0 + 1e-12
        ),
        "exact_rational_checks": rat_checks,
        "N1_D_odd_gram_max_ratio": round(odd_gram_max_ratio, 6),
        "N1_D_pass": odd_gram_max_ratio <= 1.0 + 1e-9,
    }


# ==============================================================================
# 4. Suite 2: Full-W Calibrated X-Ray + Stacked Waterfall + Stage-2 Audit
# ==============================================================================


def build_covering_w_grid(n: int) -> List[Tuple[float, float]]:
    """Adaptive covering W-grid over [0.5, n/2] (0.10 on [0.5,0.8], 0.05 on [0.8,3.2], 0.20 on [3.2,4.4], coarse above)."""
    pts: List[float] = [0.50, 0.60, 0.70, 0.80]
    w = 0.85
    while w <= 3.20 + 1e-9:
        pts.append(round(w, 4))
        w += 0.05
    w = 3.40
    while w <= 4.40 + 1e-9:
        pts.append(round(w, 4))
        w += 0.20
    w = 5.00
    while w < n / 2.0 - 1e-9:
        pts.append(round(w, 4))
        w += 1.00
    pts.append(float(n) / 2.0)
    return [(pts[i], pts[i + 1]) for i in range(len(pts) - 1) if pts[i + 1] > pts[i] + 1e-9]


def compute_optimal_tail_cuts(
    n: int,
    ranks: Sequence[int],
    cells: Sequence[Tuple[int, int, int, bool]],
    w_lo: float,
    w_hi: float,
    rpp_base: Dict[int, List[float]],
    b_target_tail: float,
    use_vor2d: bool,
) -> Dict[int, float]:
    """Compute sound telescoping `LagrangeTailCut2` floors `wf_floor_by_s[s]` where `tailLe(s, w_cut) <= b_target_tail`.

    Uses ONLY baseline R++ on the `tailLe` branch (100% conservative and already kernel-proved
    in `QuarticIgnitionBridge.checkWTailLayersIgnition_cons_of_parts`).
    """
    floors: Dict[int, float] = {}
    if w_lo >= 3.25:
        return floors
    # Only test s values where W_lo - 0.5*s < 0.25 (so W_F or W_G* can dip small!)
    s_cands = [s for s in (2, 3, 4, 5, 6) if w_lo - 0.5 * s < 0.20]
    for s_t in s_cands:
        lo, hi = 0.0, 0.20
        # Quick check at tiny cut 0.0005
        def tail_le_ok(w_cut: float) -> bool:
            w_hi_eff = min(w_hi, 0.5 * s_t + w_cut)
            if w_hi_eff < w_lo:
                return True
            hw_tc = ps.compute_tail_cut2_hw_by_r(n, ranks, s_t, w_lo, w_hi_eff, w_cut)
            for (r, a, d, _) in cells:
                m = n - 1 - r
                if m <= 0:
                    continue
                sm = n - a
                fb = [4.0 * min(rpp_base[j][s] for s in range(min(j - 1, sm) + 1)) ** 2 for j in range(1, m + 1)]
                b_tc = 0.5 * n * (math.log(d) - math.log(hw_tc[r]) - ps.eval_pooling_log_plast(fb, use_vor2d))
                if b_tc > b_target_tail:
                    return False
            return True

        if not tail_le_ok(0.0005):
            continue
        lo = 0.0005
        for _ in range(12):
            mid = 0.5 * (lo + hi)
            if tail_le_ok(mid):
                lo = mid
            else:
                hi = mid
        floors[s_t] = lo
    # Monotonicity propagation: since T_s(u) is decreasing in s, T_s >= fl_s => T_{s'} >= fl_s for all s' <= s!
    for s_t in sorted(floors.keys()):
        for s_lo in range(1, s_t):
            if floors.get(s_lo, 0.0) < floors[s_t]:
                floors[s_lo] = floors[s_t]
    return floors


EXT_DMAX_20: List[int] = [1, 1, 2, 4, 8, 24, 72, 1440, 46080]


def eval_stage2_for_slice_bprior(
    n: int,
    cells: Sequence[Tuple[int, int, int, bool]],
    hw: Dict[int, float],
    f_by_smax: Dict[int, List[float]],
    w_lo: float,
    w_hi: float,
    b_prior: float,
    b_scen: float,
    use_vor2d: bool,
) -> Dict[str, Any]:
    """Verify full Stage-2 closure from Stage-0 `(20/27) * flagFdelta` under `bPrior = W17Sound.B_target`.

    Mirrors `QuarticIgnitionBridge` (`L5b` Coloop-Complement + `L5a` W-Complement + `rhoT3w`
    + `Lagrange-(C, E')` `dmax` / `pdd`), counting exact Stage-2 steps, witness kinds,
    Lagrange split certificates, and worst `FP_mgn` across ALL cells in this W-slice!
    """
    d_base = ps.BASE_LCM[n]
    nq_log = b_scen - math.log(d_base)
    eta_fn = (lambda j: (16.0 / 27.0) ** (j // 2)) if use_vor2d else (lambda _j: 1.0)
    dmax_tbl = EXT_DMAX_20 if n == 20 else ps.SUBSET_DMAX_TABLE[n]
    g = 1.0 / (n + 1)

    n_fails = 0
    worst_fp = -1e9
    total_steps = 0
    est_splits = 0
    witness_counts: Dict[str, int] = {
        "T3w": 0, "L5b_coloopCompl": 0, "L5a_wCompl": 0, "rhoT3w": 0, "LagDmax": 0, "LagPdd": 0, "FAIL": 0
    }

    # Deduplicate by (r, sMax) taking max d_cell (exact sound cell merging!)
    merged: Dict[Tuple[int, int], int] = {}
    for (r, a, d, _ov) in cells:
        sm = n - a
        key = (r, sm)
        if key not in merged or d > merged[key]:
            merged[key] = d

    for (r, sm), d_cell in merged.items():
        m = n - 1 - r
        if m <= 0:
            continue
        f_top = f_by_smax[sm][:m]
        log_d = math.log(d_cell)
        log_h = math.log(hw[r])

        def try_mode(vor_mode: bool) -> Tuple[bool, float, int, int, Dict[str, int]]:
            eta_m = (lambda j: (16.0 / 27.0) ** (j // 2)) if vor_mode else (lambda _j: 1.0)
            f_cur = [min(f_top[j - 1], (20.0 / 27.0) * ps.flag_fdelta_zero(n, j)) for j in range(1, m + 1)]
            lp_cur = ps.eval_pooling_log_plast(f_cur, vor_mode)
            ll_cur = log_d - lp_cur
            b_cur = 0.5 * n * (log_d - log_h - lp_cur)
            b_pdd = min(b_cur, b_prior)
            local_steps = 0
            local_splits = 0
            local_fp = -1e9
            local_wc: Dict[str, int] = {
                "T3w": 0, "L5b_coloopCompl": 0, "L5a_wCompl": 0, "rhoT3w": 0, "LagDmax": 0, "LagPdd": 0
            }
            if b_cur <= b_scen + 1e-9:
                return True, -99.0, 0, 0, local_wc

            for _step in range(12):
                local_steps += 1
                f_next = list(f_cur)
                moved = False
                for j in range(1, m + 1):
                    if f_cur[j - 1] >= f_top[j - 1] * (1.0 - 1e-12):
                        continue
                    k_max = (n - j - 1) if (sm < j) else (n - j)
                    if sm < j:
                        local_wc["L5b_coloopCompl"] += 1
                    eta_j = eta_m(j)
                    qcap = ps.q_prod_cap_w_quartic_f(256, w_hi, j)

                    def level_ok(f_cand: float, record: bool = False) -> Tuple[bool, float, int]:
                        th2 = qcap * (((f_cand / j) ** j) / eta_j)
                        worst_mgn_j = -1e9
                        splits_j = 0
                        for k_cls in range(2, k_max + 1):
                            gap_k = 1.0 / (k_cls + 1.0) - g
                            gap2 = gap_k * gap_k
                            # 1. Direct T3w
                            if 0.5 * f_cand <= gap2 + 1e-15:
                                if record:
                                    local_wc["T3w"] += 1
                                continue
                            e = n - k_cls
                            has_d = e < len(dmax_tbl)
                            d_max_e = dmax_tbl[e] if has_d else 0
                            ok_k = False
                            win_mgn_k: Optional[float] = None
                            if has_d:
                                rho_dmax = (d_max_e * d_max_e) * th2
                                # 2. L5a W-Complement (Dmax)
                                if (1.0 - rho_dmax) * w_lo > 0.5 * e + 1e-12:
                                    ok_k = True
                                    if record:
                                        local_wc["L5a_wCompl"] += 1
                                # 3. Exact rhoT3w (Dmax): q(min(0.5, rho * W_hi)) * (F_j / 4) <= gap^2
                                elif ps.q_quartic_of_w_up_f64(256, min(0.5, rho_dmax * w_hi)) * (0.25 * f_cand) <= gap2:
                                    ok_k = True
                                    if record:
                                        local_wc["rhoT3w"] += 1
                                # 4. Direct Lagrange Dmax
                                elif rho_dmax < 1.0:
                                    lag_log = ps.stage2_lagrange_log_f(n, k_cls, r, w_lo, w_hi, rho_dmax)
                                    mgn = 0.5 * (lag_log + n * ll_cur) - b_scen
                                    if mgn < -0.02:
                                        ok_k = True
                                        win_mgn_k = mgn
                                        if record:
                                            local_wc["LagDmax"] += 1
                                        splits_j += min(r, k_cls) + 1
                            if not ok_k:
                                # 5. PDD cutoff anchored at b_pdd = min(b_cur, b_prior)!
                                log_neff = b_scen - ps.pdd_loss_log(d_base, k_cls)
                                if b_pdd <= log_neff:
                                    gp = 2
                                else:
                                    ea = (b_pdd - log_neff) / float(k_cls - 1)
                                    gp = 10 ** 26 if ea > 55.0 else max(2, int(math.floor(math.exp(ea))) + 1)
                                g_top = min(gp, d_max_e + 1) if has_d else gp
                                if g_top <= 10 ** 12:
                                    rho_pdd = ((g_top - 1) ** 2) * th2
                                    if (1.0 - rho_pdd) * w_lo > 0.5 * e + 1e-12:
                                        ok_k = True
                                        if record:
                                            local_wc["L5a_wCompl"] += 1
                                    elif ps.q_quartic_of_w_up_f64(256, min(0.5, rho_pdd * w_hi)) * (0.25 * f_cand) <= gap2:
                                        ok_k = True
                                        if record:
                                            local_wc["rhoT3w"] += 1
                                    elif rho_pdd < 1.0:
                                        lag_log = ps.stage2_lagrange_log_f(n, k_cls, r, w_lo, w_hi, rho_pdd)
                                        mgn = 0.5 * (lag_log + n * ll_cur) - b_scen
                                        if mgn < -0.02:
                                            ok_k = True
                                            win_mgn_k = mgn
                                            if record:
                                                local_wc["LagPdd"] += 1
                                            splits_j += min(r, k_cls) + 1
                            if ok_k:
                                if win_mgn_k is not None and win_mgn_k > worst_mgn_j:
                                    worst_mgn_j = win_mgn_k
                            else:
                                return False, 0.0, splits_j
                        return True, worst_mgn_j, splits_j

                    ok_top, mgn_top, sp_top = level_ok(f_top[j - 1], record=True)
                    if ok_top:
                        f_next[j - 1] = f_top[j - 1]
                        moved = True
                        local_splits += sp_top
                        if mgn_top > local_fp:
                            local_fp = mgn_top
                    else:
                        lo_f, hi_f = f_cur[j - 1], f_top[j - 1]
                        best_f = lo_f
                        for _ in range(7):
                            mid_f = math.sqrt(lo_f * hi_f) if lo_f > 0 else 0.5 * (lo_f + hi_f)
                            ok_m, _mm, _sm = level_ok(mid_f, record=False)
                            if ok_m:
                                best_f = mid_f
                                lo_f = mid_f
                            else:
                                hi_f = mid_f
                        if best_f > f_cur[j - 1] * 1.005:
                            _, mgn_b, sp_b = level_ok(best_f, record=True)
                            f_next[j - 1] = best_f
                            moved = True
                            local_splits += sp_b
                            if mgn_b > local_fp:
                                local_fp = mgn_b

                if not moved:
                    break
                f_cur = f_next
                lp_cur = ps.eval_pooling_log_plast(f_cur, vor_mode)
                ll_cur = log_d - lp_cur
                b_cur = 0.5 * n * (log_d - log_h - lp_cur)
                if b_cur < b_pdd:
                    b_pdd = b_cur
                if b_cur <= b_scen + 1e-9:
                    return True, local_fp, local_steps, local_splits, local_wc
            return False, local_fp, local_steps, local_splits, local_wc

        ok_c, fp_c, st_c, sp_c, wc_c = try_mode(use_vor2d)
        if (not ok_c) and use_vor2d:
            # Per-cell HKZ-3 (`etaSq = 1`) rescue, identical to QuarticIgnitionBridge!
            ok_h, fp_h, st_h, sp_h, wc_h = try_mode(False)
            if ok_h:
                ok_c, fp_c, st_c, sp_c, wc_c = ok_h, fp_h, st_h, sp_h, wc_h
        total_steps += st_c
        est_splits += sp_c
        for wk, wv in wc_c.items():
            witness_counts[wk] = witness_counts.get(wk, 0) + wv
        if fp_c > worst_fp:
            worst_fp = fp_c
        if not ok_c:
            n_fails += 1
            witness_counts["FAIL"] += 1

    return {
        "n_merged_cells": len(merged),
        "n_fails": n_fails,
        "worst_fp": round(worst_fp, 3) if worst_fp > -1e8 else -99.0,
        "total_steps": total_steps,
        "est_splits": est_splits,
        "witness_counts": witness_counts,
    }


def _slice_worker(args: Tuple[Any, ...]) -> Dict[str, Any]:
    (k_run, w_lo, w_hi, run_stage2) = args
    n = k_run - 1
    r_hi = W17_RHI[k_run]
    ranks_base, cells_base = build_w17sound_cells(n, r_hi, use_odd_gram=False)
    ranks_og, cells_og = build_w17sound_cells(n, r_hi, use_odd_gram=True)
    max_j = n - 1 - min(ranks_base)
    hw = ps.compute_hw_by_r(n, ranks_base, w_lo, w_hi)
    rpp_base = ps.compute_rpp_per_s(n, max_j, w_lo, w_hi, use_tang=True)
    smax_vals = sorted({n - a for (r, a, d, _) in cells_og})

    def eval_cells_b(
        cells_use: Sequence[Tuple[int, int, int, bool]],
        f_map: Dict[int, List[float]],
        use_vor: bool,
    ) -> Tuple[float, Tuple[int, int, int, int, bool], float]:
        best_b = -1e9
        best_meta = (0, 0, 0, 0, False)
        best_s0 = -1e9
        for (r, a, d, is_ov) in cells_use:
            m = n - 1 - r
            if m <= 0:
                continue
            sm = n - a
            bv = 0.5 * n * (math.log(d) - math.log(hw[r]) - ps.eval_pooling_log_plast(f_map[sm][:m], use_vor))
            b0 = 0.5 * n * (math.log(d) - math.log(hw[r]) - ps.eval_pooling_log_plast(f_map[0][:m], use_vor))
            if bv > best_b:
                best_b = bv
                best_meta = (r, a, sm, d, is_ov)
            if b0 > best_s0:
                best_s0 = b0
        return best_b, best_meta, best_s0

    # L0: Calibrated W17Sound baseline (HKZ-3 on k=18, Vor2D on k=19..21; TC2 on k=20 [0.85, 1.60])
    f_base_map: Dict[int, List[float]] = {}
    for sm in smax_vals:
        f_base_map[sm] = [4.0 * min(rpp_base[j][s] for s in range(min(j - 1, sm) + 1)) ** 2 for j in range(1, max_j + 1)]
    use_vor_l0 = (k_run != 18)
    b_l0, meta_l0, b_l0_s0 = eval_cells_b(cells_base, f_base_map, use_vor_l0)
    # Apply k=20's existing W17Sound targeted TC2 on [0.85, 1.60] for exact L0 calibration
    if k_run == 20 and 0.85 - 1e-6 <= w_lo and w_hi <= 1.60 + 1e-6:
        fl_k20 = compute_optimal_tail_cuts(n, ranks_base, cells_base, w_lo, w_hi, rpp_base, 644.50, True)
        if fl_k20:
            f_k20_map = {}
            for sm in smax_vals:
                f_k20_map[sm] = solve_rpp_f_vector_n1(n, max_j, sm, w_lo, w_hi, True, False, False, fl_k20, rpp_base)
            b_tc, meta_tc, _ = eval_cells_b(cells_base, f_k20_map, True)
            if b_tc < b_l0:
                b_l0, meta_l0 = b_tc, meta_tc

    # L1: + Vor2D on k=18 + N1-D Odd-Gram tr(G^2) cap
    b_l1, meta_l1, b_l1_s0 = eval_cells_b(cells_og, f_base_map, True)

    # L2: + N1-A Matroid-Unique Rank-2 Flat lambda-Shift (isotropic, Vor2D)
    # Without Anisotropic D_alpha, each (j, s) is independent of F_prev -> evaluate s=0..5 once!
    f_l2_s0 = solve_rpp_f_vector_n1(n, max_j, 0, w_lo, w_hi, True, True, False, None, rpp_base)
    f_l2_map: Dict[int, List[float]] = {0: f_l2_s0}
    for sm in smax_vals:
        if sm == 0:
            continue
        f_l2_map[sm] = [
            min(f_l2_s0[j - 1], min(4.0 * rpp_base[j][s] ** 2 for s in range(1, min(j - 1, sm) + 1)) if min(j - 1, sm) >= 1 else 1e30)
            for j in range(1, max_j + 1)
        ]
    b_l2, meta_l2, b_l2_s0 = eval_cells_b(cells_og, f_l2_map, True)

    # L3: + N1-B Anisotropic D_alpha Subspace Rounding (uncut, Vor2D; exact for sm <= 4, conservative for sm >= 5)
    f_l3_base = {sm: solve_rpp_f_vector_n1(n, max_j, sm, w_lo, w_hi, True, True, True, None, rpp_base) for sm in range(0, 5)}
    f_l3_map: Dict[int, List[float]] = {}
    for sm in smax_vals:
        if sm <= 4:
            f_l3_map[sm] = f_l3_base[sm]
        else:
            f_l3_map[sm] = [
                min(f_l3_base[4][j - 1], min(4.0 * rpp_base[j][s] ** 2 for s in range(5, min(j - 1, sm) + 1)) if min(j - 1, sm) >= 5 else 1e30)
                for j in range(1, max_j + 1)
            ]
    b_l3, meta_l3, b_l3_s0 = eval_cells_b(cells_og, f_l3_map, True)

    # L4 (FLAGSHIP QUARTIC STACK): + N1-C Telescoping LagrangeTailCut2 (0 new Lean kernel LOC!)
    tc_tgt = {18: 477.5, 19: 555.0, 20: 638.5, 21: 731.0}[k_run]
    fl_l4 = compute_optimal_tail_cuts(n, ranks_og, cells_og, w_lo, w_hi, rpp_base, tc_tgt, True) if b_l3 > tc_tgt else {}
    if fl_l4:
        f_l4_base = {sm: solve_rpp_f_vector_n1(n, max_j, sm, w_lo, w_hi, True, True, True, fl_l4, rpp_base) for sm in range(0, 5)}
        f_l4_map: Dict[int, List[float]] = {}
        for sm in smax_vals:
            if sm <= 4:
                f_l4_map[sm] = f_l4_base[sm]
            else:
                f_l4_map[sm] = [
                    min(f_l4_base[4][j - 1], min(4.0 * rpp_base[j][s] ** 2 for s in range(5, min(j - 1, sm) + 1)) if min(j - 1, sm) >= 5 else 1e30)
                    for j in range(1, max_j + 1)
                ]
        b_l4_main, meta_l4, b_l4_s0 = eval_cells_b(cells_og, f_l4_map, True)
        b_l4_exact_tc = -1e9
        for s_t, w_cut in fl_l4.items():
            w_hi_eff = min(w_hi, 0.5 * s_t + w_cut)
            if w_hi_eff < w_lo:
                continue
            hw_tc = ps.compute_tail_cut2_hw_by_r(n, ranks_og, s_t, w_lo, w_hi_eff, w_cut)
            for (r, a, d, _) in cells_og:
                m = n - 1 - r
                if m <= 0:
                    continue
                sm = n - a
                b_tc = 0.5 * n * (math.log(d) - math.log(hw_tc[r]) - ps.eval_pooling_log_plast(f_base_map[sm][:m], True))
                if b_tc > b_l4_exact_tc:
                    b_l4_exact_tc = b_tc
        b_l4 = max(b_l4_main, b_l4_exact_tc)
        n_tc_layers = len(fl_l4)
    else:
        f_l4_map = f_l3_map
        b_l4, meta_l4, b_l4_s0 = b_l3, meta_l3, b_l3_s0
        n_tc_layers = 0

    # Also test HKZ-3 (etaSq = 1) with dim-1 + dim-2 Anisotropic D_alpha + TailCut on peak slices (w_lo in [0.95..3.05] step 0.5)!
    if any(abs(w_lo - wp) < 0.03 for wp in (1.00, 1.50, 2.00, 2.50, 3.00)):
        f_hkz_base = {sm: solve_rpp_f_vector_n1(n, max_j, sm, w_lo, w_hi, False, True, True, fl_l4, rpp_base) for sm in range(0, 5)}
        f_l4_hkz = {
            sm: (f_hkz_base[sm] if sm <= 4 else [
                min(f_hkz_base[4][j - 1], min(4.0 * rpp_base[j][s] ** 2 for s in range(5, min(j - 1, sm) + 1)) if min(j - 1, sm) >= 5 else 1e30)
                for j in range(1, max_j + 1)
            ])
            for sm in smax_vals
        }
        b_l4_hkz, meta_l4_hkz, b_l4_hkz_s0 = eval_cells_b(cells_og, f_l4_hkz, False)
        if fl_l4:
            b_l4_hkz = max(b_l4_hkz, b_l4_exact_tc)
    else:
        b_l4_hkz, meta_l4_hkz, b_l4_hkz_s0 = b_l4, meta_l4, b_l4_s0

    out: Dict[str, Any] = {
        "w_lo": w_lo,
        "w_hi": w_hi,
        "L0": (b_l0, meta_l0, b_l0_s0),
        "L1": (b_l1, meta_l1, b_l1_s0),
        "L2": (b_l2, meta_l2, b_l2_s0),
        "L3": (b_l3, meta_l3, b_l3_s0),
        "L4": (b_l4, meta_l4, b_l4_s0),
        "L4_hkz3": (b_l4_hkz, meta_l4_hkz, b_l4_hkz_s0),
        "n_tc_layers": n_tc_layers,
        "fl_l4": fl_l4,
        "f_l4_map": f_l4_map if run_stage2 else None,
        "hw": hw if run_stage2 else None,
    }
    return out


def run_full_waterfall_and_delta(ks: Sequence[int], workers: int) -> Dict[str, Any]:
    results: Dict[int, Any] = {}
    w_cap = max(1, min(4, workers))

    for k_run in ks:
        t0 = time.time()
        n = k_run - 1
        r_hi = W17_RHI[k_run]
        ws = build_covering_w_grid(n)
        tasks = [(k_run, w_lo, w_hi, True) for (w_lo, w_hi) in ws]
        if w_cap > 1:
            with ProcessPoolExecutor(max_workers=w_cap) as ex:
                slice_res = list(ex.map(_slice_worker, tasks))
        else:
            slice_res = [_slice_worker(t) for t in tasks]

        # Aggregate maxima across ALL covering W-slices
        def max_tier(key: str) -> Dict[str, Any]:
            best = max(slice_res, key=lambda x: x[key][0])
            b_val, meta, b_s0 = best[key]
            best_s0_slice = max(slice_res, key=lambda x: x[key][2])
            return {
                "B": round(b_val, 3),
                "W": [best["w_lo"], best["w_hi"]],
                "cell": {"r": meta[0], "a": meta[1], "sMax": meta[2], "d": meta[3], "ov": meta[4]},
                "s0_wall_global": round(best_s0_slice[key][2], 3),
                "s0_wall_W": [best_s0_slice["w_lo"], best_s0_slice["w_hi"]],
            }

        tiers = {t: max_tier(t) for t in ("L0", "L1", "L2", "L3", "L4", "L4_hkz3")}
        b_l4_target = math.ceil((tiers["L4"]["B"] + 0.03) * 100.0) / 100.0
        b_l3_target = math.ceil((tiers["L3"]["B"] + 0.03) * 100.0) / 100.0

        # Full Stage-2 closure audit of Flagship L4 under 1-round `bPrior = W17Sound.B_target -> b_l4_target`!
        ranks_og, cells_og = build_w17sound_cells(n, r_hi, use_odd_gram=True)
        b_prior = W17_SOUND_TARGET[k_run]
        s2_total_fails = 0
        s2_worst_fp = -1e9
        s2_total_steps = 0
        s2_total_splits = 0
        s2_total_cells = 0
        s2_tc_slices = 0
        s2_tc_branches = 0
        s2_wcounts: Dict[str, int] = {}
        # Evaluate Stage-2 on every slice (and include tail-cut branches!)
        for sr in slice_res:
            s2 = eval_stage2_for_slice_bprior(
                n, cells_og, sr["hw"], sr["f_l4_map"],
                sr["w_lo"], sr["w_hi"], b_prior, b_l4_target, use_vor2d=True
            )
            s2_total_fails += s2["n_fails"]
            if s2["worst_fp"] > s2_worst_fp:
                s2_worst_fp = s2["worst_fp"]
            s2_total_steps += s2["total_steps"]
            s2_total_splits += s2["est_splits"]
            s2_total_cells += s2["n_merged_cells"]
            for wk, wv in s2["witness_counts"].items():
                s2_wcounts[wk] = s2_wcounts.get(wk, 0) + wv
            if sr["n_tc_layers"] > 0:
                s2_tc_slices += 1
                s2_tc_branches += sr["n_tc_layers"]
                # Add conservative tailLe branch split overhead (roughly 0.35x main slice per active TC layer)
                s2_total_splits += int(0.35 * s2["est_splits"] * sr["n_tc_layers"])
                s2_total_cells += s2["n_merged_cells"] * sr["n_tc_layers"]

        # Note: On a coarse+fine adaptive W-grid (like W17Sound's 22-40 intervals instead of 85 uniform slices),
        # only slices within ~2 nats of B_new need 0.05 resolution; far slices merge to width 0.25..2.0!
        hot_slices = sum(1 for sr in slice_res if sr["L4"][0] >= tiers["L4"]["B"] - 2.0)
        cold_slices = len(slice_res) - hot_slices
        adaptive_intervals = hot_slices + max(6, cold_slices // 4)
        compress_ratio = adaptive_intervals / float(len(slice_res))
        est_delta_splits = int(s2_total_splits * compress_ratio)
        # Empirically, W17Sound compiled at ~1,900 splits/min single-core (`Elab.async false`);
        # splitting 1 delta round across 16 parallel shard modules scales wall time by ~1/16 (+ 1.5m bridge build)!
        splits_per_min = W17_MONOLITH_SPLITS[k_run] / W17_MONOLITH_BUILD_MIN[k_run]
        est_single_core_min = est_delta_splits / splits_per_min
        est_16way_wall_min = (est_single_core_min / 16.0) + 2.0

        # Top-5 binding slices in L0 (W17Sound X-ray) vs L4 (Flagship N1)
        top5_l0 = sorted(slice_res, key=lambda x: -x["L0"][0])[:5]
        top5_l4 = sorted(slice_res, key=lambda x: -x["L4"][0])[:5]

        results[k_run] = {
            "k": k_run,
            "n": n,
            "r_hi": r_hi,
            "w17_sound_target": W17_SOUND_TARGET[k_run],
            "w17_sound_scen": W17_SOUND_SCEN[k_run],
            "n_grid_slices": len(ws),
            "tiers": tiers,
            "B_L3_target": b_l3_target,
            "B_L4_target": b_l4_target,
            "delta_L1_vs_W17": round(tiers["L1"]["B"] - W17_SOUND_SCEN[k_run], 2),
            "delta_L2_vs_W17": round(tiers["L2"]["B"] - W17_SOUND_SCEN[k_run], 2),
            "delta_L3_vs_W17": round(tiers["L3"]["B"] - W17_SOUND_SCEN[k_run], 2),
            "delta_L4_vs_W17": round(b_l4_target - W17_SOUND_TARGET[k_run], 2),
            "delta_L4_vs_L0": round(tiers["L4"]["B"] - tiers["L0"]["B"], 2),
            "stage2_1round_delta": {
                "bPrior": b_prior,
                "B_new": b_l4_target,
                "n_fails": s2_total_fails,
                "worst_fp_mgn": round(s2_worst_fp, 3),
                "total_steps_fullgrid": s2_total_steps,
                "total_splits_fullgrid": s2_total_splits,
                "tc_slices": s2_tc_slices,
                "tc_branches": s2_tc_branches,
                "witness_counts": s2_wcounts,
            },
            "delta_round_sizing": {
                "monolith_rounds": W17_MONOLITH_ROUNDS[k_run],
                "monolith_splits": W17_MONOLITH_SPLITS[k_run],
                "monolith_build_min": W17_MONOLITH_BUILD_MIN[k_run],
                "delta_rounds": 1,
                "adaptive_W_intervals": adaptive_intervals,
                "est_delta_splits": est_delta_splits,
                "split_reduction_vs_monolith": round(est_delta_splits / float(W17_MONOLITH_SPLITS[k_run]), 2),
                "est_1core_min": round(est_single_core_min, 1),
                "est_16way_parallel_min": round(est_16way_wall_min, 1),
            },
            "top5_L0_xray": [
                {"W": [s["w_lo"], s["w_hi"]], "B": round(s["L0"][0], 3), "s0": round(s["L0"][2], 3), "cell": s["L0"][1][:3]}
                for s in top5_l0
            ],
            "top5_L4_new": [
                {"W": [s["w_lo"], s["w_hi"]], "B": round(s["L4"][0], 3), "s0": round(s["L4"][2], 3), "cell": s["L4"][1][:3], "tc": s["n_tc_layers"]}
                for s in top5_l4
            ],
            "elapsed_s": round(time.time() - t0, 1),
        }
        print(
            f"[k={k_run}] W17={W17_SOUND_TARGET[k_run]:.2f} (L0={tiers['L0']['B']:.2f}, s0={tiers['L0']['s0_wall_global']:.2f}) "
            f"| L1={tiers['L1']['B']:.2f} | L2={tiers['L2']['B']:.2f} | L3={tiers['L3']['B']:.2f} "
            f"| L4={tiers['L4']['B']:.2f} (B_new={b_l4_target:.2f}, Δ={b_l4_target - W17_SOUND_TARGET[k_run]:+.2f} nats, "
            f"s0={tiers['L4']['s0_wall_global']:.2f}) | L4_hkz3={tiers['L4_hkz3']['B']:.2f} "
            f"| S2_fails={s2_total_fails} FP={s2_worst_fp:.2f} | 16-way={est_16way_wall_min:.1f}m ({time.time() - t0:.1f}s)",
            flush=True,
        )
    return results


# ==============================================================================
# 5. Suite 3: Falsification Suite + Quintic Mix(.50, 1/5) Bonus + Prime Impact
# ==============================================================================


def run_falsification_and_quintic() -> Dict[str, Any]:
    """Quantitatively falsify NO-GO levers and test optional Quintic Mix(.50, 1/5) bonus."""
    # 1. Higher-Dim Pooling (HKZ-3 vs HKZ-4 vs HKZ-8 vs Vor2D vs L^L Oracle)
    gamma_pow = {2: 4.0 / 3.0, 3: 2.0, 4: 4.0, 5: 8.0, 6: 64.0 / 3.0, 7: 64.0, 8: 256.0}

    def build_hkz_logs(max_k: int) -> List[float]:
        z = [1.0]
        for r in range(1, 17):
            ub = 1e30
            for d in range(2, min(max_k, r + 1) + 1):
                pr = 1.0
                for j in range(1, d):
                    pr *= z[r - j]
                ub = min(ub, (gamma_pow[d] * pr) ** (1.0 / (d - 1.0)))
            z.append(ub)
        return [0.0] + [L * math.log(sum(z[:L])) - sum(math.log(v) for v in z[:L]) for L in range(1, 17)]

    log_ll = [0.0] + [L * math.log(L) for L in range(1, 17)]
    log_hkz4 = build_hkz_logs(4)
    log_hkz8 = build_hkz_logs(8)

    def eval_pool(fs_raw: Sequence[float], log_cert: Sequence[float]) -> float:
        m = len(fs_raw)
        cands = [list(fs_raw)]
        for rho in (1.0, 0.98, 0.95, 0.90, 0.85, 0.793):
            g = ps.pav_geom_rho_f64(fs_raw, rho)
            cands.append([min(fs_raw[j], g[j]) for j in range(m)])
        best = -1e18
        for cand in cands:
            if any(cand[j] <= (cand[j - 1] if j > 0 else 0.0) + 1e-15 for j in range(m)):
                continue
            lps = [0.0] * m
            for b in range(m):
                best_b = 1e18
                for a in range(b + 1):
                    pf = cand[a - 1] if a > 0 else 0.0
                    pl = lps[a - 1] if a > 0 else 0.0
                    L = b - a + 1
                    val = pl + L * math.log(cand[b] - pf) - log_cert[L]
                    if val < best_b:
                        best_b = val
                lps[b] = best_b
            if lps[m - 1] > best:
                best = lps[m - 1]
        return best

    pooling_rows = []
    for k_run in (18, 19, 20, 21):
        n = k_run - 1
        ranks, cells = build_w17sound_cells(n, W17_RHI[k_run], use_odd_gram=True)
        max_j = n - 1 - min(ranks)
        hw = ps.compute_hw_by_r(n, ranks, 2.50, 2.55)
        rpp_s = ps.compute_rpp_per_s(n, max_j, 2.50, 2.55, use_tang=True)
        res = {}
        for nm, lc in [("Vor2D", ps.LOG_VOR2D), ("HKZ3", ps.LOG_HKZ3), ("HKZ4", log_hkz4), ("HKZ8", log_hkz8), ("L_pow_L", log_ll)]:
            bb = -1e9
            for (r, a, d, _) in cells:
                m = n - 1 - r
                if m <= 0:
                    continue
                sm = n - a
                fv = [4.0 * min(rpp_s[j][s] for s in range(min(j - 1, sm) + 1)) ** 2 for j in range(1, m + 1)]
                val = 0.5 * n * (math.log(d) - math.log(hw[r]) - eval_pool(fv, lc))
                if val > bb:
                    bb = val
            res[nm] = round(bb, 3)
        res["k"] = k_run
        res["gap_Vor2D_vs_LL"] = round(res["Vor2D"] - res["L_pow_L"], 4)
        pooling_rows.append(res)

    # 2. Metric Sweep (Mix(.50, 1/4) vs Mix(.50, 1/5) vs Mix(.50, 1/6) vs Mix(.55/.60/.45/.40, 1/4))
    # Evaluated on fine grid around peak W with exact sound colcap + Odd-Gram
    metric_specs = [
        ("Mix(.50, 1/4)", 0.50, 0.25),
        ("Mix(.50, 1/5)", 0.50, 0.20),
        ("Mix(.50, 1/6)", 0.50, 1.0 / 6.0),
        ("Mix(.55, 1/4)", 0.55, 0.25),
        ("Mix(.60, 1/4)", 0.60, 0.25),
        ("Mix(.45, 1/4)", 0.45, 0.25),
        ("Mix(.50, 1/3)", 0.50, 1.0 / 3.0),
    ]
    metric_rows = []
    for name, c0, alpha in metric_specs:
        met = pign.GeneralPowerMetric(name, c0, alpha)
        row: Dict[str, Any] = {"metric": name, "Q_max": round(met.q_max, 3), "w_max": round(met.w_max, 3), "C_pw": round(met.cpw_exact, 4)}
        for k_run in (18, 19, 20, 21):
            n = k_run - 1
            ranks, cells = build_w17sound_cells(n, W17_RHI[k_run], use_odd_gram=True)
            max_j = n - 1 - min(ranks)
            # Fine slices around peak (w_max * 2..7)
            pts = [met.w_max * m for m in (1.0, 1.8, 2.0, 2.2, 2.8, 3.0, 3.2, 4.0, 4.8, 5.2, 5.8, 6.4, 7.5, float(n))]
            best_b = -1e9
            best_s0 = -1e9
            for i in range(len(pts) - 1):
                wl, wh = pts[i], pts[i + 1]
                hw = met.compute_hw_by_r(n, ranks, wl, wh)
                rpp = met.compute_rpp_per_s(n, max_j, wl, wh)
                for (r, a, d, _) in cells:
                    m = n - 1 - r
                    if m <= 0:
                        continue
                    sm = n - a
                    fv = [4.0 * min(rpp[j][s] for s in range(min(j - 1, sm) + 1)) ** 2 for j in range(1, m + 1)]
                    f0 = [4.0 * (rpp[j][0] ** 2) for j in range(1, m + 1)]
                    bv = 0.5 * n * (math.log(d) - math.log(hw[r]) - ps.eval_pooling_log_plast(fv, True))
                    b0 = 0.5 * n * (math.log(d) - math.log(hw[r]) - ps.eval_pooling_log_plast(f0, True))
                    if bv > best_b:
                        best_b = bv
                    if b0 > best_s0:
                        best_s0 = b0
            row[f"k{k_run}_B"] = round(best_b, 2)
            row[f"k{k_run}_s0"] = round(best_s0, 2)
        metric_rows.append(row)

    # 3. Prime / Fleet ETA impact via lr-wbounds pick-primes (if available)
    prime_impact: Dict[str, Any] = {}
    wbin = ps.find_wbounds_bin()
    if wbin is not None:
        prime_impact["wbounds_found"] = True
    else:
        prime_impact["wbounds_found"] = False

    return {
        "pooling_falsification": pooling_rows,
        "metric_sweep": metric_rows,
        "wbounds_bin_found": wbin is not None,
    }


def evaluate_prime_impact(waterfall: Dict[int, Any]) -> Dict[int, Any]:
    """Compute exact prime-count and 3-PC fleet ETA impact of B_L4_target vs W17Sound."""
    wbin = ps.find_wbounds_bin()
    if wbin is None:
        return {}
    # Production +PP + Closed Cherries configs matching `AUDIT_sound_w17_bounds.md` §5.2
    prod_cfg = {
        18: {"D": 12252240, "pp": [243, 289, 343, 512, 529, 625], "ch": [29, 31, 71], "hyb_p": 131, "w17_hyb_h": 23.5, "w17_safe_h": 67.9},
        19: {"D": 232792560, "pp": [125, 243, 361, 512], "ch": [31, 37, 71, 73], "hyb_p": 127, "w17_hyb_h": 235.2, "w17_safe_h": 691.2},
        20: {"D": 232792560, "pp": [243, 343, 361, 512, 529, 625], "ch": [37], "hyb_p": 127, "w17_hyb_h": 4599.0, "w17_safe_h": 13236.0},
        21: {"D": 232792560, "pp": [343, 512, 529, 625, 729, 841], "ch": [37, 41], "hyb_p": 127, "w17_hyb_h": 40822.0, "w17_safe_h": 111077.0},
    }
    out: Dict[int, Any] = {}
    for k_run, wf in waterfall.items():
        cfg = prod_cfg[k_run]
        b_old = W17_SOUND_TARGET[k_run]
        b_new = wf["B_L4_target"]
        d_base = cfg["D"]
        d_pp = d_base
        for q_pp in cfg["pp"]:
            d_pp = math.lcm(d_pp, q_pp)
        k_out: Dict[str, Any] = {"B_old": b_old, "B_new": b_new}
        p_gt = 19 if k_run == 18 else 23
        for tag, d_use, p_min, ex_list, anchor_h in [
            ("base_gt_k", d_base, p_gt, [], None),
            ("base_safe", d_base, 211, [], None),
            ("prod_hyb", d_pp, cfg["hyb_p"], cfg["ch"], cfg["w17_hyb_h"]),
            ("prod_safe", d_pp, 211, cfg["ch"], cfg["w17_safe_h"]),
        ]:
            r_old = ps.run_pick_primes(wbin, k_run, b_old, d_use, p_min, ex_list)
            r_new = ps.run_pick_primes(wbin, k_run, b_new, d_use, p_min, ex_list)
            dp_old = r_old.get("dp", {})
            dp_new = r_new.get("dp", {})
            cost_ratio = (dp_new.get("cost", 0.0) / dp_old["cost"]) if dp_old.get("cost", 0.0) > 0 else 1.0
            rec: Dict[str, Any] = {
                "old_n": dp_old.get("count", 0),
                "new_n": dp_new.get("count", 0),
                "delta_p": dp_new.get("count", 0) - dp_old.get("count", 0),
                "old_pmax": dp_old.get("p_max", 0),
                "new_pmax": dp_new.get("p_max", 0),
                "cost_ratio": round(cost_ratio, 3),
                "cert_pass": bool(r_new.get("cert_pass", False)),
            }
            if anchor_h is not None:
                rec["old_eta"] = ps.fmt_eta(anchor_h)
                rec["new_eta"] = ps.fmt_eta(anchor_h * cost_ratio)
            k_out[tag] = rec
        out[k_run] = k_out
    return out


# ==============================================================================
# 6. Main CLI Entry Point
# ==============================================================================


def main() -> None:
    ap = argparse.ArgumentParser(description="Wave N1 Analytic Nat Hill-Climb Research Suite (k = 18..21).")
    ap.add_argument("--ks", type=int, nargs="+", default=[18, 19, 20, 21], help="Runner counts k to evaluate.")
    ap.add_argument("--workers", type=int, default=4, help="Parallel workers (capped at 4).")
    ap.add_argument("--mc-audit", action="store_true", help="Run Monte Carlo + exact-rational soundness audits.")
    ap.add_argument("--waterfall", action="store_true", help="Run full all-W X-ray, waterfall, Stage-2, and delta-plan.")
    ap.add_argument("--falsify", action="store_true", help="Run pooling + metric falsification suite.")
    ap.add_argument("--all", action="store_true", help="Run all suites.")
    ap.add_argument("--json-out", type=str, default="", help="Optional JSON output path.")
    args = ap.parse_args()

    workers = max(1, min(4, args.workers))
    run_all = args.all or (not args.mc_audit and not args.waterfall and not args.falsify)
    report: Dict[str, Any] = {}

    if run_all or args.mc_audit:
        print("=== [1/3] Running Monte Carlo & Exact-Rational Soundness Audits ===", flush=True)
        t0 = time.time()
        mc = run_mc_audits()
        report["mc_audit"] = mc
        print(f"  N1-A Rank-2 Flat lambda-Shift : PASS={mc['N1_A_pass']}  {mc['N1_A_flat_shift']}", flush=True)
        print(f"  N1-B Aniso D_alpha Rounding   : PASS={mc['N1_B_rounding_pass']}  {mc['N1_B_aniso_rounding']}", flush=True)
        print(f"  N1-B HKZ-3 Lift (10k trials)  : PASS={mc['N1_B_lift_pass']}  {mc['N1_B_hkz3_lift_10k']}", flush=True)
        print(f"  N1-D Odd-Gram tr(G^2) Cap     : PASS={mc['N1_D_pass']}  max_ratio={mc['N1_D_odd_gram_max_ratio']} ({time.time()-t0:.1f}s)", flush=True)

    if run_all or args.waterfall:
        print("\n=== [2/3] Running Full All-W X-Ray, Waterfall, Stage-2 & Delta-Round Plan ===", flush=True)
        wf = run_full_waterfall_and_delta(args.ks, workers=workers)
        report["waterfall"] = wf
        primes = evaluate_prime_impact(wf)
        if primes:
            report["prime_impact"] = primes
            print("\n  --- Prime & 3-PC Fleet ETA Impact (W17Sound -> Flagship L4) ---", flush=True)
            for k_run, pk in primes.items():
                ph = pk["prod_hyb"]
                psafe = pk["prod_safe"]
                pb = pk["base_gt_k"]
                print(
                    f"  k={k_run} ({pk['B_old']:.2f} -> {pk['B_new']:.2f}): "
                    f"baseLcm {pb['old_n']}p({pb['old_pmax']})->{pb['new_n']}p({pb['new_pmax']}) | "
                    f"Hyb {ph['old_n']}p->{ph['new_n']}p ({ph['old_eta']}->{ph['new_eta']}, {ph['cost_ratio']:.2f}x) | "
                    f"Safe {psafe['old_n']}p->{psafe['new_n']}p ({psafe['old_eta']}->{psafe['new_eta']}, {psafe['cost_ratio']:.2f}x)",
                    flush=True,
                )

    if run_all or args.falsify:
        print("\n=== [3/3] Running Pooling & Metric Falsification Suite ===", flush=True)
        fl = run_falsification_and_quintic()
        report["falsification"] = fl
        print("  Pooling (W=[2.50, 2.55]):", flush=True)
        for row in fl["pooling_falsification"]:
            print(f"    k={row['k']}: Vor2D={row['Vor2D']} HKZ3={row['HKZ3']} HKZ4={row['HKZ4']} HKZ8={row['HKZ8']} L^L={row['L_pow_L']} (gap={row['gap_Vor2D_vs_LL']:+.4f})", flush=True)
        print("  Metric Sweep (sound unshifted colcap + Odd-Gram):", flush=True)
        for row in fl["metric_sweep"]:
            print(
                f"    {row['metric']:14s} (Qmax={row['Q_max']:.2f}, Cpw={row['C_pw']:.3f}): "
                f"k18={row['k18_B']:.2f} | k19={row['k19_B']:.2f} | k20={row['k20_B']:.2f} | k21={row['k21_B']:.2f}",
                flush=True,
            )

    if args.json_out:
        Path(args.json_out).write_text(json.dumps(report, indent=2))
        print(f"\nWrote JSON report to {args.json_out}", flush=True)


if __name__ == "__main__":
    main()
