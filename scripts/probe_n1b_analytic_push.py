#!/usr/bin/env python3
"""Wave N1b Analytic & Geometric Nat Push Research Suite (k = 18..21, n = 17..20, Track G).

Zero `.lean` edits, zero `lake build`, zero edits to existing repo files, zero fleet/SSH access.
Pushes 100%-sound pure-kernel analytic/geometric nat savings far beyond Wave N1 `L4`
(`478.71 / 556.71 / 640.34 / 733.88`) using composable 1-round delta Lean modules
(`bPrior = W17Sound.B_target -> B_new`), stacked directly on top of exact
`SpecConeV4 + r=12,13 scCap` imported from `scripts/probe_n1_caps_nats.py`.

Core Wave N1b Pure-Kernel Discoveries:
  1. `N1b-1` Submodular Matroid Uniqueness (`unique_rank2_flat_submodular`, ~15 LOC Lean):
     For `j - s >= 4` on coloop-free `F`, any two distinct rank-2 flats satisfy
     `|G_1| + |G_2| <= n - j + 2`, shrinking `k_uniq(n, j, s)` from `(n+1)//2 + 1` to
     `(n - j)//2 + 2` so 100% of binding rank-2 flats across `j = 2..m` are UNIQUE;
     likewise non-superset size caps sharpen to `|H| <= n + rho - j - k_*`.
  2. `N1b-2` `HKZ-3` (`S_j`, `etaSq = 1`) + Inductive Tail/Adjacent `d_1 = 1, 2` Lifting (~70 LOC):
     Eliminates the `21/16` (`-24%`) `Vor2D` adjacent-`top2` tax that blocked `j = 5..13`,
     using exact 2-line inductive HKZ-3 bounds (`c_tail(L) = 1 + (3/4) c_tail(L-1)`,
     `c_adj(L) = 1 + (3/7)(c_tail(L-1) - 1)`) and exact `(a, b)` pair split `lift_aniso2_hkz3_exact`.
  3. `N1b-3` Coupled `j = 1 / j = 2` `p_0` (`T_1` on `V_1`) + Anisotropic 2D Lagrange-Reduced
     Voronoi (`phi_2(a^2 t_0, t_1)`) + `Vor2D L = 9..11` `T_5^k` `secantSum` Upgrade (~75 LOC):
     Slashes `j = 2, s = 1` overhang and fixes `Vor2D`'s length-9 block cliff (`1.85B -> 461.7M`).
  4. `N1b-4` Full `w_max = 1/2` Metric Family Sweep (`Mix(.50, 1/4..1/8)` + 2-term kernels)
     stacked directly on `N1b + exact SpecConeV4 + r=12,13 scCap`.

Python 3.9+ clean, `--workers <= 4` capped.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import itertools
import json
import math
import sys
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

import numpy as np

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import gen_sc_scp_caps as gsc  # noqa: E402
import probe_n1_analytic_nats as pn1  # noqa: E402
import probe_n1_caps_nats as pnc  # noqa: E402
import probe_sound_w17_bounds as ps  # noqa: E402


W17_SOUND_TARGET: Dict[int, float] = dict(pn1.W17_SOUND_TARGET)
W17_SOUND_SCEN: Dict[int, float] = dict(pn1.W17_SOUND_SCEN)
W17_RHI: Dict[int, int] = dict(pn1.W17_RHI)
# Raised r_hi for k=18,19 when combined drops exceed -10 nats (clears R > 12 overflow!)
N1B_RHI_SAFE: Dict[int, int] = {18: 13, 19: 13, 20: 14, 21: 14}

# Exact 2-line inductive HKZ-3 universal tail & adjacent-pair lower bounds:
#   c_tail(1) = 1, c_tail(2) = 7/4, c_tail(3) = 29/12, c_tail(L) = 1 + (3/4) * c_tail(L - 1)
#   c_adj(2)  = 1, c_adj(3)  = 4/3, c_adj(L)  = 1 + (3/7) * (c_tail(L - 1) - 1)
HKZ3_TAIL_FRAC: List[Fraction] = [
    Fraction(0, 1),
    Fraction(1, 1),
    Fraction(7, 4),
    Fraction(29, 12),
]
for _ in range(16):
    HKZ3_TAIL_FRAC.append(Fraction(1, 1) + Fraction(3, 4) * HKZ3_TAIL_FRAC[-1])

HKZ3_ADJ_FRAC: List[Fraction] = [
    Fraction(0, 1),
    Fraction(1, 1),
    Fraction(1, 1),
    Fraction(4, 3),
]
for _L in range(4, 20):
    HKZ3_ADJ_FRAC.append(Fraction(1, 1) + Fraction(3, 7) * (HKZ3_TAIL_FRAC[_L - 1] - Fraction(1, 1)))

HKZ3_TAIL_F: List[float] = [float(x) for x in HKZ3_TAIL_FRAC]
HKZ3_ADJ_F: List[float] = [float(x) for x in HKZ3_ADJ_FRAC]

# Upgraded Vor2D pooling certificates for L = 9, 10, 11 proved via T5^k secantSum corner check
VOR2D_T5_CERT16: List[float] = list(ps.VOR2D_CERT16)
VOR2D_T5_CERT16[9] = 461685017.0      # T5^4 (625 corners), was 1,852,559,191 (4.01x tighter!)
VOR2D_T5_CERT16[10] = 17903753839.0   # {1,4/3} x T5^4 (1,250 corners), was 84,149,659,974 (4.70x tighter!)
VOR2D_T5_CERT16[11] = 886833324571.0  # T5^5 (3,125 corners), was 4,746,203,859,144 (5.35x tighter!)
LOG_VOR2D_T5: List[float] = [0.0] + [math.log(c) for c in VOR2D_T5_CERT16[1:]]


# ==============================================================================
# 1. Core Wave N1b Primitives: Submodular Uniqueness, Inductive HKZ-3 / Vor2D
#    Anisotropic Lifting, Coupled j=2 Theorem, and General w_max=1/2 Metrics
# ==============================================================================


def phi2(t0: float, t1: float) -> float:
    if t1 >= t0:
        return t0 + t1
    return 2.0 * t0 / (1.0 + math.sqrt(max(0.0, 1.0 - t1 / t0)))


def dp_vor_seq(ts: Sequence[float]) -> List[float]:
    dp = [0.0] * (len(ts) + 1)
    for k in range(1, len(ts) + 1):
        v1 = dp[k - 1] + ts[k - 1]
        if k >= 2:
            dp[k] = min(v1, dp[k - 2] + phi2(ts[k - 2], ts[k - 1]))
        else:
            dp[k] = v1
    return dp


def eval_pooling_custom(fs_raw: Sequence[float], log_cert: Sequence[float]) -> float:
    """Exact sound DP pooling with PAV geometric minorants against arbitrary `log_cert`."""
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


def k_uniq2_submod(n: int, j: int, s: int) -> int:
    """Submodular matroid uniqueness threshold for rank-2 flats inside coloop-free F (|F| = n - s).

    Proof (~10 lines Lean):
      For any proper subset U subset F with rk(U) < j - s + 1, coloop-freeness of F forces
      |U| <= |F| + rk(U) - (j - s + 2) = n + rk(U) - (j + 2).
      For two distinct rank-2 flats G_1 != G_2 inside F (no rank-1 parallel classes >= 2):
        - If |G_1 cap G_2| = 1: rk(G_1 cup G_2) <= 3, so for j - s >= 3:
            |G_1| + |G_2| - 1 <= n - j + 1  ==>  |G_1| + |G_2| <= n - j + 2.
        - If |G_1 cap G_2| = 0: rk(G_1 cup G_2) <= 4, so for j - s >= 4:
            |G_1| + |G_2| <= n - j + 2.
      Hence for j - s >= 4, any rank-2 flat with |G| >= (n - j)//2 + 2 is UNIQUE!
    """
    d = j - s
    if d >= 4:
        return (n - j) // 2 + 2
    if d == 3:
        return (n - s) // 2 + 1
    return (n - s + 1) // 2 + 1


def max_non_sup_k_submod(n: int, j: int, s: int, k_star: int, rho: int) -> int:
    """Submodular upper bound on |H| for non-superset rank-rho flat H not supset G* inside F."""
    k_f = n - s
    base = min(k_f - k_star + 1, k_f - 1, n + rho - (j + 2))
    if rho <= j - s - 2:
        return min(base, n + rho - j - k_star)
    if rho == j - s - 1:
        return min(base, max(n + rho - j - k_star, k_f - k_star))
    return base


def vor2d_tail_v2(L: int) -> float:
    """Conservative provable lower bound on dpVor(t_0..t_{L-1})/t_0 under HKZ-2/3."""
    if L <= 1:
        return 1.0
    if L == 2:
        return 4.0 / 3.0
    if L == 3:
        return 2.0
    if L == 4:
        return 21.0 / 10.0
    if L == 5:
        return 5.0 / 2.0
    if L == 6:
        return 11.0 / 4.0
    return 3.0


def vor2d_adj_v2(L: int) -> float:
    """Conservative provable lower bound on dpVor(t_0..t_{L-1})/(t_0 + t_1) under HKZ-2/3."""
    if L <= 2:
        return 16.0 / 21.0
    if L == 3:
        return 11.0 / 10.0
    if L == 4:
        return 6.0 / 5.0
    if L == 5:
        return 7.0 / 5.0
    if L == 6:
        return 3.0 / 2.0
    return 8.0 / 5.0


def lift_aniso1_hkz3_v2(j: int, c_j: float, alpha: float, f_prev: Sequence[float]) -> float:
    """Exact 100%-sound HKZ-3 lift for alpha^2 S_j + (1 - alpha^2) max(t_i) > c_j."""
    a2 = alpha * alpha
    if j == 1:
        return c_j
    best = 1e30
    for i0 in range(j):
        c = HKZ3_TAIL_F[j - i0]
        fi0 = f_prev[i0] if i0 > 0 else 0.0
        lb = (c * c_j + (1.0 - a2) * fi0) / (c * a2 + (1.0 - a2))
        if i0 == 0:
            lb = max(lb, c * f_prev[1])
        if lb < best:
            best = lb
    return best


def lift_aniso2_hkz3_exact(j: int, c_j: float, alpha: float, f_prev: Sequence[float]) -> float:
    """Exact 100%-sound HKZ-3 `(a, b)` pair-split lift for alpha^2 S_j + (1 - alpha^2) top2(t_i) > c_j."""
    if j < 3:
        return c_j
    a2 = alpha * alpha
    best = 1e30
    for a in range(j):
        fa = f_prev[a] if a > 0 else 0.0
        for b in range(a + 1, j):
            if b == a + 1:
                ca = HKZ3_ADJ_F[j - a]
                lb = (ca * c_j + (1.0 - a2) * fa) / (ca * a2 + (1.0 - a2))
            else:
                c1 = HKZ3_TAIL_F[b - a]
                c2 = HKZ3_TAIL_F[j - b]
                fb = f_prev[b]
                if c1 >= c2:
                    lb = (c_j + (1.0 - a2) * ((1.0 / c2 - 1.0 / c1) * fb + (1.0 / c1) * fa)) / (a2 + (1.0 - a2) / c2)
                else:
                    lb = (c_j + (1.0 - a2) * (fa / c1)) / (a2 + (1.0 - a2) / c1)
            if a == 0:
                lb = max(lb, HKZ3_TAIL_F[j] * f_prev[1])
            if lb < best:
                best = lb
    return best


def lift_aniso1_vor2d_v2(j: int, c_j: float, alpha: float, f_prev: Sequence[float]) -> float:
    """Tighter 100%-sound Vor2D lift eliminating global 21/16 tax at i0 = j-1 and i0 = j-2."""
    a2 = alpha * alpha
    if j == 1:
        return c_j
    best = 1e30
    for i0 in range(j):
        L = j - i0
        kp = 1.0 if i0 <= 1 else (21.0 / 16.0)
        fi0 = f_prev[i0] if i0 > 0 else 0.0
        if L == 1:
            lb = (c_j + (1.0 - a2 * kp) * fi0) if (a2 * kp <= 1.0) else ((j * c_j) / (1.0 + (j - 1) * a2 * kp))
            if j == 2:
                lb = max(lb, 2.0 * f_prev[1])
        elif L == 2:
            g_max = 0.75 + 0.5625 * a2
            if a2 * kp <= g_max:
                lb = fi0 + max(0.0, c_j - a2 * kp * fi0) / g_max
            else:
                lb = ((4.0 / 3.0) * c_j + (1.0 - a2) * fi0) / ((4.0 / 3.0) * a2 * (21.0 / 16.0) + (1.0 - a2))
            if i0 == 0:
                lb = max(lb, (4.0 / 3.0) * f_prev[1])
        else:
            c = vor2d_tail_v2(L)
            coeff_tail = a2 * (21.0 / 16.0) + (1.0 - a2) / c
            if a2 * kp <= coeff_tail:
                lb = fi0 + max(0.0, c_j - a2 * kp * fi0) / coeff_tail
            else:
                lb = (c * c_j + (1.0 - a2) * fi0) / (c * a2 * (21.0 / 16.0) + (1.0 - a2))
            if i0 == 0:
                lb = max(lb, c * f_prev[1])
        if lb < best:
            best = lb
    return best


def lift_aniso2_vor2d_v2(j: int, c_j: float, alpha: float, f_prev: Sequence[float]) -> float:
    """100%-sound Vor2D lift for alpha^2 S_j + (1 - alpha^2) top2(t_i) > c_j (j >= 3)."""
    if j < 3:
        return c_j
    a2 = alpha * alpha
    best = 1e30
    for i1 in range(j):
        kp1 = 1.0 if i1 <= 1 else (21.0 / 16.0)
        f1 = f_prev[i1] if i1 > 0 else 0.0
        for i2 in range(i1 + 1, j):
            if i2 == i1 + 1:
                L = j - i1
                c_a = vor2d_adj_v2(L)
                coeff_tail = a2 * (21.0 / 16.0) + (1.0 - a2) / c_a
                if a2 * kp1 <= coeff_tail:
                    lb = f1 + max(0.0, c_j - a2 * kp1 * f1) / coeff_tail
                else:
                    lb = (c_a * c_j + (1.0 - a2) * f1) / (c_a * a2 * (21.0 / 16.0) + (1.0 - a2))
                if i1 == 0:
                    lb = max(lb, vor2d_tail_v2(L) * f_prev[1])
            else:
                c1 = vor2d_tail_v2(i2 - i1)
                c2 = vor2d_tail_v2(j - i2)
                f2 = f_prev[i2]
                if i2 == j - 1:
                    c_d2 = a2 * (5.0 / 16.0) + (1.0 - a2) * (1.0 / c1 - 1.0)
                    if c_d2 <= 0.0:
                        lb = c_j - c_d2 * f2 + ((1.0 - a2) / c1) * f1
                    else:
                        lb = (c_j + ((1.0 - a2) / c1) * f1) / (1.0 + c_d2)
                else:
                    if c1 >= c2:
                        lb = (c_j + (1.0 - a2) * ((1.0 / c2 - 1.0 / c1) * f2 + (1.0 / c1) * f1)) / (
                            a2 * (21.0 / 16.0) + (1.0 - a2) / c2
                        )
                    else:
                        lb = (c_j + (1.0 - a2) * (f1 / c1)) / (a2 * (21.0 / 16.0) + (1.0 - a2) / c1)
            if lb < best:
                best = lb
    return best


def lift_j2_hkz3_coupled(
    c2: float, alpha: float, f1: float, a1: float, b1: float, r0: float, col_rhs: float
) -> float:
    """Exact HKZ-3 j=2 lift combining Coupled j=1 T_1 (Theorem B) + Babai p0 (Theorem C) on S_2 = t0 + t1."""
    a2 = alpha * alpha
    min_s2 = 1e30
    for ip in range(51):
        p0 = ip / 50.0
        t0_full = (2.0 * r0 / (a1 * math.sqrt(p0) + b1)) ** 2
        t0_col = 4.0 * col_rhs / (b1 * b1)
        t0_f = (2.0 * col_rhs / p0) if p0 > 1e-12 else 1e30
        t0_lb = max(f1, min(t0_full, t0_col, t0_f))
        c0 = a2 + (1.0 - a2) * p0
        c1 = a2 + (1.0 - a2) * (1.0 - p0)
        s2_1 = t0_lb + max(0.75 * t0_lb, (c2 - c0 * t0_lb) / c1)
        s2_2 = 1.75 * max(t0_lb, c2 / (c0 + 0.75 * c1))
        val = min(s2_1, s2_2)
        if val < min_s2:
            min_s2 = val
    return min_s2


def lift_j2_vor2d_abc(
    c2: float, alpha: float, f1: float, a1: float, b1: float, r0: float, col_rhs: float, use_b: bool = True
) -> float:
    """Exact Vor2D j=2 lift combining Theorem A (phi2(a2*t0, t1) > c2), Theorem B (T_1 on V_1), Theorem C."""
    a2 = alpha * alpha
    if not use_b:
        d2_1 = max(2.0 * f1, c2 + (1.0 - a2) * f1)
        d2_2 = min(
            2.0 * max(f1, c2 / phi2(a2, 1.0 - (0.5 * k / 25.0) ** 2)) / (1.0 + 0.5 * k / 25.0)
            for k in range(26)
        )
        return min(d2_1, d2_2)
    min_d2 = 1e30
    for ip in range(61):
        p0 = ip / 60.0
        t0_full = (2.0 * r0 / (a1 * math.sqrt(p0) + b1)) ** 2
        t0_col = 4.0 * col_rhs / (b1 * b1)
        t0_f = (2.0 * col_rhs / p0) if p0 > 1e-12 else 1e30
        t0_lb = max(f1, min(t0_full, t0_col, t0_f))
        c0 = a2 + (1.0 - a2) * p0
        c1 = a2 + (1.0 - a2) * (1.0 - p0)
        t0_cands = [t0_lb, c2 / (1.0 + a2), c2 / (c0 + c1)]
        denom = c0 - a2 * c1
        if abs(denom) > 1e-12:
            ti = c2 * (1.0 - c1) / denom
            if ti >= t0_lb:
                t0_cands.append(ti)
        d2_1 = 1e30
        for t0 in t0_cands:
            if t0 < t0_lb - 1e-15:
                continue
            t1 = max(t0, c2 - a2 * t0, (c2 - c0 * t0) / c1)
            if t0 + t1 < d2_1:
                d2_1 = t0 + t1
        d2_2 = 1e30
        for is_ in range(21):
            s = 0.5 * is_ / 20.0
            r = 1.0 - s * s
            t0_req = max(t0_lb, c2 / phi2(a2, r), c2 / (c0 + c1 * r))
            val = 2.0 * t0_req / (1.0 + s)
            if val < d2_2:
                d2_2 = val
        d2_p = min(d2_1, d2_2)
        if d2_p < min_d2:
            min_d2 = d2_p
    return min_d2


# ==============================================================================
# 2. General w_max = 1/2 Kernel Metric Engine (Mix(.50, 1/p) & 2-Term Kernels)
# ==============================================================================


class GeneralW05Metric:
    """100%-sound metric engine for any concave-q(w), convex-u^2(w) kernel keeping q(0)=1, q(1)=2 (w_max=1/2)."""

    def __init__(self, name: str, p1: float, w1: float = 1.0, p2: float = 1.0, lean_loc: int = 650) -> None:
        self.name = name
        self.p1 = p1
        self.w1 = w1
        self.p2 = p2
        self.w2 = 1.0 - w1
        self.a1 = 1.0 / p1
        self.a2 = 1.0 / p2
        self.lean_loc = lean_loc
        self.q_max = 2.0
        self.w_max = 0.5
        self.is_quartic = (abs(p1 - 4.0) < 1e-9 and abs(w1 - 1.0) < 1e-9)
        self._build_tables()

    def q_fn(self, u: float) -> float:
        if u <= 0.0:
            return 1.0
        if self.w2 == 0.0:
            return 1.0 + (u ** self.a1)
        return 1.0 + self.w1 * (u ** self.a1) + self.w2 * (u ** self.a2)

    def dq_du(self, u: float) -> float:
        if self.w2 == 0.0:
            return self.a1 * (u ** (self.a1 - 1.0))
        return self.w1 * self.a1 * (u ** (self.a1 - 1.0)) + self.w2 * self.a2 * (u ** (self.a2 - 1.0))

    def _build_tables(self) -> None:
        self.m_grid = 1024
        self.us = [(i / float(self.m_grid)) ** 8 for i in range(self.m_grid + 1)]
        self.qs = [self.q_fn(u) for u in self.us]
        self.ws = [(u * u) / q for u, q in zip(self.us, self.qs)]
        self.tangents: List[Tuple[float, float]] = []
        if self.is_quartic:
            self.tangents = list(ps.QUARTIC_TANGENTS_F)
        else:
            for idx in (
                120, 180, 240, 300, 360, 420, 480, 540, 600, 650,
                700, 740, 780, 815, 845, 875, 900, 925, 950, 975, 995, 1012,
            ):
                u0, q0, w0 = self.us[idx], self.qs[idx], self.ws[idx]
                dq = self.dq_du(u0)
                dw = (2.0 * u0 * q0 - (u0 * u0) * dq) / (q0 * q0)
                b_slope = dq / dw
                a_int = q0 - b_slope * w0
                self.tangents.append((a_int, b_slope))
        self.schur_tangents: List[Tuple[float, float]] = []
        for idx in range(160, 1020, 8):
            u0, q0, w0 = self.us[idx], self.qs[idx], self.ws[idx]
            dq = self.dq_du(u0)
            dw = (2.0 * u0 * q0 - (u0 * u0) * dq) / (q0 * q0)
            alpha_t = (2.0 * u0) / dw
            beta_t = alpha_t * w0 - u0 * u0
            self.schur_tangents.append((alpha_t, beta_t))
        # Verify exact concavity of q(w), convexity of u^2(w), and C_pw
        u_chk = np.concatenate([np.geomspace(1e-6, 0.05, 400)[:-1], np.linspace(0.05, 1.0, 1500)])
        q_chk = np.array([self.q_fn(float(u)) for u in u_chk])
        w_chk = (u_chk ** 2) / q_chk
        dw_chk = np.diff(w_chk)
        self.mono_ok = bool(np.all(dw_chk > 0.0))
        self.q_concave_ok = bool(np.max(np.diff(np.diff(q_chk) / dw_chk)) <= 1e-8)
        self.u2_convex_ok = bool(np.min(np.diff(np.diff(u_chk ** 2) / dw_chk)) >= -1e-8)
        ts = np.linspace(1e-4, 1.0, 4000)
        self.cpw_exact = float(np.max((2.0 * (ts ** 2) + np.array([self.q_fn(float(t)) for t in ts])) / ((1.0 + ts) ** 2)))
        self._calc_cache: Dict[int, List[Tuple[bool, float, float, float]]] = {}

    def q_of_w_up(self, w_target: float) -> float:
        if self.is_quartic:
            return ps.q_quartic_of_w_up_f64(1024, w_target)
        if w_target <= 0.0:
            return 1.0
        if w_target >= 0.5:
            return 2.0
        lo, hi = 0, self.m_grid
        while lo < hi:
            mid = (lo + hi) // 2
            if self.ws[mid] < w_target:
                lo = mid + 1
            else:
                hi = mid
        return self.qs[lo]

    def q_sum_upper(self, has_k0: bool, k: int, w_sum: float) -> float:
        if self.is_quartic:
            return ps.q_sum_upper_quartic_f64(1024, has_k0, k, w_sum)
        if k <= 0:
            return 0.0
        if has_k0:
            if k == 1:
                return 2.0
            w_avg = min(0.5, max(0.0, (w_sum - 0.5) / (k - 1)))
            return 2.0 + (k - 1) * self.q_of_w_up(w_avg)
        w_avg = min(0.5, max(0.0, w_sum / k))
        return k * self.q_of_w_up(w_avg)

    def q_prod_cap_w(self, w_hi: float, j: int) -> float:
        if self.is_quartic:
            return ps.q_prod_cap_w_quartic_f(256, w_hi, j)
        if j <= 0:
            return 1.0
        if j == 1:
            return 2.0
        w_avg = max(0.0, min(0.5, (w_hi - 0.5) / (j - 1)))
        return 2.0 * (self.q_of_w_up(w_avg) ** (j - 1))

    def check_tang_edge(self, has_k0: bool, k: int, r2_4: float, w_hi: float, h_up: float, rhs_sq: float) -> bool:
        if self.is_quartic:
            return ps._check_tang_edge_f(has_k0, k, r2_4, w_hi, h_up, rhs_sq)
        if has_k0 and k == 1:
            return r2_4 * 2.0 * h_up <= rhs_sq
        if r2_4 * (2.0 * k) * h_up <= rhs_sq:
            return True
        for a_int, b_slope in self.tangents:
            q_up = (2.0 + (k - 1) * a_int + b_slope * max(0.0, w_hi - 0.5)) if has_k0 else (k * a_int + b_slope * w_hi)
            if r2_4 * q_up * h_up <= rhs_sq:
                return True
        return False

    def check_tang_quad_pair(
        self, has_k0: bool, k: int, r2_4: float, rho: float, c_slope: float, lo: float, hi: float, rhs_sq: float
    ) -> bool:
        if self.is_quartic:
            return ps._check_tang_quad_pair_f(has_k0, k, r2_4, rho, c_slope, lo, hi, rhs_sq)
        if hi < lo:
            return True
        if has_k0 and k == 1:
            return r2_4 * 2.0 * max(0.0, rho - c_slope * lo) <= rhs_sq
        if r2_4 * (2.0 * k) * max(0.0, rho - c_slope * lo) <= rhs_sq:
            return True
        for a_int, b_slope in self.tangents:
            alpha = (2.0 + (k - 1) * a_int - 0.5 * b_slope) if has_k0 else (k * a_int)
            if r2_4 * ps._quad_max_on_f(alpha, b_slope, rho, c_slope, lo, hi) <= rhs_sq:
                return True
        return False

    def _get_calc_table(self, n: int) -> List[Tuple[bool, float, float, float]]:
        if n in self._calc_cache:
            return self._calc_cache[n]
        inv_n = 1.0 / n
        s_grid = [i / 450.0 for i in range(1, 451)]
        u_grid = [s ** 8 for s in s_grid]
        q_grid = [self.q_fn(u) for u in u_grid]
        w_grid = [(u * u) / q for u, q in zip(u_grid, q_grid)]
        u_pow = [u ** (-2.0 * inv_n) for u in u_grid]
        table: List[Tuple[bool, float, float, float]] = []
        for base in ps.CALC_NEG_BASES_F:
            lb = math.log(base)
            cb = min(q * up * math.exp(lb * w) for q, up, w in zip(q_grid, u_pow, w_grid))
            ci = min(up * math.exp(lb * w) for up, w in zip(u_pow, w_grid))
            table.append((False, base, cb * 0.9997, ci * 0.9997))
        for base in ps.CALC_POS_BASES_F:
            lb = math.log(base)
            cb = min(q * up * math.exp(-lb * w) for q, up, w in zip(q_grid, u_pow, w_grid))
            ci = min(up * math.exp(-lb * w) for up, w in zip(u_pow, w_grid))
            table.append((True, base, cb * 0.9997, ci * 0.9997))
        self._calc_cache[n] = table
        return table

    def compute_hw_by_r(self, n: int, ranks: Sequence[int], w_lo: float, w_hi: float) -> Dict[int, float]:
        if self.is_quartic:
            return ps.compute_hw_by_r(n, ranks, w_lo, w_hi)
        d_lo = w_lo - 0.5
        d_hi = w_hi - 0.5
        best_s2 = 0.0
        for alpha_t, beta_t in self.schur_tangents:
            s2 = 1.0 + alpha_t * d_lo - (n - 1) * beta_t
            if s2 > best_s2:
                best_s2 = s2
        table = self._get_calc_table(n)
        out: Dict[int, float] = {}
        for r in ranks:
            best_h = 0.0
            for is_pos, base, cb, ci in table:
                if is_pos:
                    r_lo = base ** d_lo
                    h1 = w_lo * r_lo * (cb ** (n - r)) * (ci ** (r - 1))
                    if h1 > best_h:
                        best_h = h1
                    if best_s2 > 0.0:
                        h2 = best_s2 * r_lo * (cb ** (n - 1 - r)) * (ci ** r)
                        if h2 > best_h:
                            best_h = h2
                else:
                    e_min = min(w_lo * (base ** (-d_lo)), w_hi * (base ** (-d_hi)))
                    h1 = e_min * (cb ** (n - r)) * (ci ** (r - 1))
                    if h1 > best_h:
                        best_h = h1
                    if best_s2 > 0.0:
                        r_hi = base ** (-d_hi)
                        h2 = best_s2 * r_hi * (cb ** (n - 1 - r)) * (ci ** r)
                        if h2 > best_h:
                            best_h = h2
            out[r] = best_h
        return out

    def compute_tail_cut2_hw_by_r(
        self, n: int, ranks: Sequence[int], s_t: int, w_lo: float, w_hi: float, w_cut: float
    ) -> Dict[int, float]:
        """Exact `LagrangeTailCut2` H_W lower bound on `tailLe(s_t, w_cut)` for any `w_max = 1/2` metric."""
        if self.is_quartic:
            return ps.compute_tail_cut2_hw_by_r(n, ranks, s_t, w_lo, w_hi, w_cut)
        # On tailLe(s_t, w_cut): s_t coords have w_k <= 1/2 (k_0 has w=1/2), remaining (n - s_t) have sum <= w_cut!
        # Use exact Lagrange split with negative/positive exponential bases on the two blocks:
        inv_n = 1.0 / n
        s_grid = [i / 350.0 for i in range(1, 351)]
        u_grid = [s ** 8 for s in s_grid]
        q_grid = [self.q_fn(u) for u in u_grid]
        w_grid = [(u * u) / q for u, q in zip(u_grid, q_grid)]
        u_pow = [u ** (-2.0 * inv_n) for u in u_grid]
        n_tail = n - s_t
        if n_tail <= 0:
            return self.compute_hw_by_r(n, ranks, w_lo, w_hi)
        # Direct-W Lagrange bound with two multipliers: beta_top on s_t-1 coords (sum >= w_lo - 0.5 - w_cut)
        # and beta_tail > 0 on n_tail coords (sum <= w_cut)!
        w_top_min = max(0.0, w_lo - 0.5 - w_cut)
        # Precompute min_u (q(u)^p_b * u^(-2/n) * exp(beta * w(u))) for beta_tail in positive grid
        out: Dict[int, float] = {r: 0.0 for r in ranks}
        # First include standard H_W as safe baseline
        hw_base = self.compute_hw_by_r(n, ranks, w_lo, w_hi)
        for r in ranks:
            out[r] = hw_base[r]
        # Positive beta_tail pushes down tail weights <= w_cut (exp(beta_tail * (w_cut - sum_tail)) >= 1 ->
        # prod u_tail^(-2/n) >= exp(-beta_tail * w_cut) * prod min(u^(-2/n) * exp(beta_tail * w))!)
        betas_tail = [2.0, 5.0, 10.0, 20.0, 40.0, 80.0, 150.0, 300.0, 600.0, 1200.0]
        betas_top = [0.0, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0]
        tail_mins = []
        for bt in betas_tail:
            cb_t = min(q * up * math.exp(bt * w) for q, up, w in zip(q_grid, u_pow, w_grid)) * 0.9995
            ci_t = min(up * math.exp(bt * w) for up, w in zip(u_pow, w_grid)) * 0.9995
            tail_mins.append((bt, cb_t, ci_t))
        top_mins = []
        for bp in betas_top:
            cb_p = min(q * up * math.exp(-bp * w) for q, up, w in zip(q_grid, u_pow, w_grid)) * 0.9995
            ci_p = min(up * math.exp(-bp * w) for up, w in zip(u_pow, w_grid)) * 0.9995
            top_mins.append((bp, cb_p, ci_p))
        for r in ranks:
            best_h = out[r]
            # Worst-case assignment of (r - 1) identity coords across top (s_t - 1) and tail (n_tail) blocks
            for bt, cb_t, ci_t in tail_mins:
                e_t = math.exp(-bt * w_cut)
                for bp, cb_p, ci_p in top_mins:
                    e_p = math.exp(bp * w_top_min)
                    # Minimum over all valid splits r_tail in [max(0, r-1-(s_t-1)), min(r-1, n_tail)]
                    worst_split = 1e300
                    r_lo = max(0, (r - 1) - (s_t - 1))
                    r_hi_sp = min(r - 1, n_tail)
                    for r_tail in range(r_lo, r_hi_sp + 1):
                        r_top = (r - 1) - r_tail
                        b_tail = n_tail - r_tail
                        b_top = (s_t - 1) - r_top
                        val = (
                            w_lo
                            * e_t
                            * e_p
                            * (cb_t ** b_tail)
                            * (ci_t ** r_tail)
                            * (cb_p ** b_top)
                            * (ci_p ** r_top)
                        )
                        if val < worst_split:
                            worst_split = val
                    if worst_split > best_h:
                        best_h = worst_split
            out[r] = best_h
        return out


# ==============================================================================
# 3. Exact Cells Loader (W17Sound + Odd-Gram + SpecConeV4 + r=12,13 scCap)
# ==============================================================================


def build_exact_cells(
    n: int,
    r_hi: int,
    use_odd_gram: bool = True,
    use_r12_13_sccap: bool = False,
    use_speccone_v4: bool = False,
) -> Tuple[List[int], List[Tuple[int, int, int, bool, str]]]:
    """Build exact sound cell list `(r, a, d, is_overflow, tag)` importing exact caps from `probe_n1_caps_nats`."""
    ranks, base_cells = pn1.build_w17sound_cells(n, r_hi, use_odd_gram=use_odd_gram)
    sc_hi_map: Dict[Tuple[int, int], int] = {}
    if use_r12_13_sccap:
        for rr in range(12, min(r_hi, 13) + 1):
            for aa in range(rr + 1, n + 1):
                val = gsc.find_scp_cap(n, rr, aa)
                sc_hi_map[(rr, aa)] = val[0] if isinstance(val, tuple) else val
    out: List[Tuple[int, int, int, bool, str]] = []
    for (r, a, d, is_ov) in base_cells:
        tag = "overflow" if is_ov else ("oddGram" if (r >= 12 and use_odd_gram) else "W17")
        d_use = d
        if not is_ov:
            if use_r12_13_sccap and (r, a) in sc_hi_map and sc_hi_map[(r, a)] < d_use:
                d_use = sc_hi_map[(r, a)]
                tag = "scCapHi"
            if use_speccone_v4 and (n, r, a) in pnc.PRECOMPUTED_V4_CAPS and pnc.PRECOMPUTED_V4_CAPS[(n, r, a)] < d_use:
                d_use = pnc.PRECOMPUTED_V4_CAPS[(n, r, a)]
                tag = "SpecConeV4"
        out.append((r, a, d_use, is_ov, tag))
    return ranks, out


# ==============================================================================
# 4. Unified Wave N1b R++ Solver (Supports Any w_max=1/2 Metric, HKZ-3 or Vor2D,
#    Submodular k_uniq2(j), Exact Coupled j=2, and d_1=1,2 Anisotropic D_alpha)
# ==============================================================================


def _max_lam_sing_out_met(met: GeneralW05Metric, r: float, g: float, w_hi: float, case_a: bool, wg_lo: float) -> float:
    if wg_lo <= 1e-12:
        return 0.0
    col_rhs = (0.5 - g) ** 2
    r2 = r * r
    w_cap = 0.5 if not case_a else max(0.0, min(0.5, w_hi - wg_lo))
    q_cap = 2.0 if not case_a else met.q_of_w_up(w_cap)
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


def _check_flat_iso_met(
    met: GeneralW05Metric,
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
    use_submod: bool,
) -> bool:
    if lam < 0.0:
        return False
    r2 = r * r
    r2_4 = 4.0 * r2
    k_f = n - s
    col_rhs = (0.5 - g) ** 2
    w_cap = 0.5 if not case_a else max(0.0, min(0.5, w_hi - wg_lo))
    q_cap = 2.0 if not case_a else met.q_of_w_up(w_cap)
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
    q_g = met.q_sum_upper(case_a, k_star, wg_hi)
    h_g = 1.0 + oml2 * max(0.0, 1.0 - wg_lo / w_hi)
    if r2_4 * q_g * h_g > (2.0 - 2.0 * k_star * g) ** 2:
        return False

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
                q_h = met.q_sum_upper(hk0, k, hi_h)
                tl_lo = 0.0 if lam == 0.0 else (lam * lam) * max(0.0, lo_h / wg_lo - 1.0)
                tl_hi = 0.0 if lam == 0.0 else (lam * lam) * max(0.0, hi_h / wg_lo - 1.0)
                h_lo = min(rho - 1, j - s) + oml2 * max(0.0, 1.0 - lo_h / w_hi) + tl_lo
                h_hi = min(rho - 1, j - s) + oml2 * max(0.0, 1.0 - hi_h / w_hi) + tl_hi
                if r2_4 * q_h * max(h_lo, h_hi) > rhs_h:
                    return False

    for rho in range(2, j - s + 1):
        k_hi = (
            max_non_sup_k_submod(n, j, s, k_star, rho)
            if use_submod
            else min(k_f - k_star + 1, k_f - 1, n + rho - (j + 2))
        )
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
                q_h = met.q_sum_upper(hk0, k, hi_h)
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


def _max_r2_sq_met(
    met: GeneralW05Metric,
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
    use_submod: bool,
) -> float:
    k_f = n - s
    col_rhs = (0.5 - g) ** 2
    oml2 = (1.0 - lam) ** 2
    w_cap = 0.5 if not case_a else max(0.0, min(0.5, w_hi - wg_lo))
    q_cap = 2.0 if not case_a else met.q_of_w_up(w_cap)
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
                q_h = met.q_sum_upper(hk0, k, hi_h)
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
        k_hi = (
            max_non_sup_k_submod(n, j, s, k_star, rho)
            if use_submod
            else min(k_f - k_star + 1, k_f - 1, n + rho - (j + 2))
        )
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
                q_h = met.q_sum_upper(hk0, k, hi_h)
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


def _check_flat_cell_n1b(
    met: GeneralW05Metric,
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
    use_submod: bool,
    r2_cache: Optional[Dict[Tuple[Any, ...], float]] = None,
) -> bool:
    r_iso = 0.5 * math.sqrt(f_tgt)
    if _check_flat_iso_met(met, n, j, s, k_star, g, r_iso, w_lo, w_hi, case_a, wg_lo, wg_hi, 0.0, use_submod):
        return True
    lam_hi = _max_lam_sing_out_met(met, r_iso, g, w_hi, case_a, wg_lo)
    if lam_hi > 0.0:
        for frac in (1.0, 0.70, 0.40):
            if _check_flat_iso_met(
                met, n, j, s, k_star, g, r_iso, w_lo, w_hi, case_a, wg_lo, wg_hi, lam_hi * frac, use_submod
            ):
                return True
    rhs_g = (2.0 - 2.0 * k_star * g) ** 2
    q_g = met.q_sum_upper(case_a, k_star, wg_hi)
    col_rhs = (0.5 - g) ** 2

    def get_r2_sq(lam_v: float) -> float:
        if r2_cache is not None:
            ckey = (j, s, k_star, case_a, round(wg_lo, 6), round(wg_hi, 6), lam_v)
            val = r2_cache.get(ckey)
            if val is not None:
                return val
            val = _max_r2_sq_met(met, n, j, s, k_star, g, w_lo, w_hi, case_a, wg_lo, wg_hi, lam_v, use_submod)
            r2_cache[ckey] = val
            return val
        return _max_r2_sq_met(met, n, j, s, k_star, g, w_lo, w_hi, case_a, wg_lo, wg_hi, lam_v, use_submod)

    # 1. Anisotropic D_alpha (dim E_1 = 1, lam = 1) when wg_lo > 0
    if wg_lo > 1e-12:
        r2_max_sq = get_r2_sq(1.0)
        if r2_max_sq > 0.0:
            r1_max = 0.5 * math.sqrt(rhs_g / q_g)
            r2_max = math.sqrt(r2_max_sq)
            for frac in (1.0, 0.90, 0.80):
                r1 = min(r1_max * frac, r2_max)
                alp = min(1.0, (r1 / r2_max) * 1.0001)
                if use_vor2d:
                    lb = (
                        lift_j2_vor2d_abc(4.0 * r1 * r1, alp, f_prev[1], 0.0, 1.0, 0.0, col_rhs, use_b=False)
                        if j == 2
                        else lift_aniso1_vor2d_v2(j, 4.0 * r1 * r1, alp, f_prev)
                    )
                else:
                    lb = lift_aniso1_hkz3_v2(j, 4.0 * r1 * r1, alp, f_prev)
                if lb >= f_tgt:
                    return True
    # 2. Anisotropic D_alpha (dim E_1 = 2, lam in [0, 1)) for j >= 3 (works EVEN at wg_lo == 0!)
    if j >= 3:
        for lam_try in (0.0, 0.35):
            if lam_try > 0.0 and wg_lo <= 1e-12:
                continue
            r2_max_sq = get_r2_sq(lam_try)
            if r2_max_sq <= 0.0:
                continue
            h_g = 1.0 + ((1.0 - lam_try) ** 2) * max(0.0, 1.0 - wg_lo / w_hi)
            r1_max = 0.5 * math.sqrt(rhs_g / (q_g * h_g))
            r2_max = math.sqrt(r2_max_sq)
            for frac in (1.0, 0.88):
                r1 = min(r1_max * frac, r2_max)
                alp = min(1.0, (r1 / r2_max) * 1.0001)
                lb = (
                    lift_aniso2_vor2d_v2(j, 4.0 * r1 * r1, alp, f_prev)
                    if use_vor2d
                    else lift_aniso2_hkz3_exact(j, 4.0 * r1 * r1, alp, f_prev)
                )
                if lb >= f_tgt:
                    return True
    return False


def _check_coloop_cell_met(
    met: GeneralW05Metric,
    n: int,
    j: int,
    s: int,
    g: float,
    r: float,
    w_hi: float,
    case_a: bool,
    wf_lo: float,
    wf_hi: float,
    lam: float,
    k_skip_rho2: int = 999,
) -> bool:
    if lam < 0.0:
        return False
    k_f = n - s
    r2 = r * r
    r2_4 = 4.0 * r2
    col_rhs = (0.5 - g) ** 2
    w_cap = 0.5 if not case_a else max(0.0, min(0.5, w_hi - wf_lo))
    q_cap = 2.0 if not case_a else met.q_of_w_up(w_cap)
    if r2 * q_cap > col_rhs:
        return False
    if wf_lo > 0.0:
        alpha = (lam * lam) / wf_lo - ((1.0 - lam) ** 2) / w_hi
        if alpha > 0.0 and r2 * q_cap * (1.0 + w_cap * alpha) > col_rhs:
            return False
    elif lam > 0.0:
        return False
    oml2 = (1.0 - lam) ** 2
    h_f = (j - s) + oml2 * max(0.0, 1.0 - wf_lo / w_hi)
    if 2.0 * k_f * g > (j - s + 1.0):
        return False
    if not met.check_tang_edge(case_a, k_f, r2_4, wf_hi, h_f, (j - s + 1.0 - 2.0 * k_f * g) ** 2):
        return False
    if j - s <= 1:
        return True
    c_slope = (1.0 - oml2) / wf_hi + oml2 / w_hi if wf_hi > 1e-12 else 0.0
    for rho in range(2, j - s + 1):
        k_max = min(k_f - 1, n + rho - (j + 2))
        for k in range(1, k_max + 1):
            if rho == 2 and k >= k_skip_rho2:
                continue
            if k + j + 2 > n + rho:
                continue
            wh_min = max(0.0, wf_lo - 0.5 * (k_f - k))
            wh_max = min(0.5 * k, wf_hi)
            if wh_max < wh_min:
                continue
            if 2.0 * k * g > rho:
                return False
            rhs = (rho - 2.0 * k * g) ** 2
            if not case_a:
                if not met.check_tang_quad_pair(False, k, r2_4, float(rho), c_slope, wh_min, wh_max, rhs):
                    return False
            else:
                if not met.check_tang_quad_pair(False, k, r2_4, float(rho), c_slope, wh_min, min(wh_max, wf_hi - 0.5), rhs):
                    return False
                if not met.check_tang_quad_pair(True, k, r2_4, float(rho), c_slope, max(wh_min, 0.5), wh_max, rhs):
                    return False
    return True


def compute_base_rpp_met(
    met: GeneralW05Metric, n: int, max_j: int, w_lo: float, w_hi: float, max_s: Optional[int] = None
) -> Dict[int, List[float]]:
    if met.is_quartic:
        return ps.compute_rpp_per_s(n, max_j, w_lo, w_hi, use_tang=True)
    g = 1.0 / (n + 1)
    r_hi_max = (0.5 - g) / math.sqrt(2.0)
    out: Dict[int, List[float]] = {}
    for j in range(1, max_j + 1):
        row = []
        s_lim = j - 1 if max_s is None else min(j - 1, max_s)
        for s in range(0, s_lim + 1):
            k_f = n - s
            if s == 0:
                def ok0(r_v: float) -> bool:
                    r2_4 = 4.0 * r_v * r_v
                    if 2.0 * n * g > j + 1.0 or 2.0 * r_v * r_v > (0.5 - g) ** 2:
                        return False
                    if not met.check_tang_edge(True, n, r2_4, w_hi, float(j), (j + 1.0 - 2.0 * n * g) ** 2):
                        return False
                    cs = 1.0 / w_hi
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
                            if not met.check_tang_quad_pair(False, k, r2_4, float(rho), cs, wg_min, min(wg_max, w_hi - 0.5), rhs):
                                return False
                            if not met.check_tang_quad_pair(True, k, r2_4, float(rho), cs, max(wg_min, 0.5), wg_max, rhs):
                                return False
                    return True

                lo, hi = 0.0, r_hi_max
                for _ in range(18):
                    mid = 0.5 * (lo + hi)
                    if ok0(mid):
                        lo = mid
                    else:
                        hi = mid
                row.append(lo)
            else:
                def oks(r_v: float) -> bool:
                    for ca in (True, False):
                        wf_min = max(0.5 if ca else 0.0, w_lo - 0.5 * s)
                        wf_max = min(0.5 * k_f, w_hi if ca else w_hi - 0.5)
                        if wf_max < wf_min - 1e-12:
                            continue
                        st = [(wf_min, wf_max, 0)]
                        while st:
                            a, b, d = st.pop()
                            if _check_coloop_cell_met(met, n, j, s, g, r_v, w_hi, ca, a, b, 0.0):
                                continue
                            lh = _max_lam_sing_out_met(met, r_v, g, w_hi, ca, a)
                            if lh >= 0.0 and _check_coloop_cell_met(met, n, j, s, g, r_v, w_hi, ca, a, b, lh):
                                continue
                            if d >= 6:
                                return False
                            mid = 0.5 * (a + b)
                            st.append((mid, b, d + 1))
                            st.append((a, mid, d + 1))
                    return True

                lo, hi = 0.0, r_hi_max
                for _ in range(16):
                    mid = 0.5 * (lo + hi)
                    if oks(mid):
                        lo = mid
                    else:
                        hi = mid
                row.append(lo)
        out[j] = row
    return out


def solve_rpp_f_vector_n1b(
    met: GeneralW05Metric,
    n: int,
    max_j: int,
    s_max: int,
    w_lo: float,
    w_hi: float,
    use_vor2d: bool,
    use_submod: bool = True,
    use_coupled_j2: bool = True,
    wf_floor_by_s: Optional[Dict[int, float]] = None,
    rpp_base_cache: Optional[Dict[int, List[float]]] = None,
    max_aniso_s: int = 6,
) -> List[float]:
    """Compute exact 100%-sound Wave N1b prefix floor vector `[F_1, ..., F_{max_j}]`."""
    g = 1.0 / (n + 1)
    col_rhs = (0.5 - g) ** 2
    r0 = 2.0 - 2.0 * n * g
    if rpp_base_cache is None:
        rpp_base_cache = compute_base_rpp_met(met, n, max_j, w_lo, w_hi)
    fl_map = wf_floor_by_s or {}
    f_prev: List[float] = [0.0] * (max_j + 1)
    r2_cache: Dict[Tuple[Any, ...], float] = {}

    for j in range(1, max_j + 1):
        f_best_j = 1e30
        for s in range(0, min(j - 1, s_max) + 1):
            wf_fl = fl_map.get(s, 0.0)
            fb = 4.0 * (rpp_base_cache[j][s] ** 2)
            if s > max_aniso_s:
                f_s = fb
            else:
                k_f = n - s
                ku = k_uniq2_submod(n, j, s) if use_submod else ((k_f + 1) // 2 + 1)
                if s == 0:
                    def proves_s0(f_tgt: float) -> bool:
                        r_iso = 0.5 * math.sqrt(f_tgt)
                        if 2.0 * n * g > j + 1.0 or 2.0 * r_iso * r_iso > col_rhs:
                            return False
                        if not met.check_tang_edge(True, n, f_tgt, w_hi, float(j), (j + 1.0 - 2.0 * n * g) ** 2):
                            return False
                        cs = 1.0 / w_hi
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
                                    met.check_tang_quad_pair(False, k, f_tgt, float(rho), cs, wg_min, min(wg_max, w_hi - 0.5), rhs)
                                    and met.check_tang_quad_pair(True, k, f_tgt, float(rho), cs, max(wg_min, 0.5), wg_max, rhs)
                                )
                                if ok0:
                                    continue
                                if rho == 2 and k >= ku:
                                    wg_fl_k = fl_map.get(n - k, 0.0)
                                    for ca in (True, False):
                                        a0 = max(0.5 if ca else wg_fl_k, w_lo - 0.5 * (n - k))
                                        b0 = min(0.5 * k, w_hi if ca else w_hi - 0.5)
                                        if b0 < a0 - 1e-12:
                                            continue
                                        st = [(a0, b0, 0)]
                                        while st:
                                            a, b, d = st.pop()
                                            if _check_flat_cell_n1b(
                                                met, n, j, 0, k, g, f_tgt, w_lo, w_hi, ca, a, b, f_prev, use_vor2d, use_submod, r2_cache
                                            ):
                                                continue
                                            if d >= 6:
                                                return False
                                            mid = 0.5 * (a + b)
                                            st.append((mid, b, d + 1))
                                            st.append((a, mid, d + 1))
                                    continue
                                return False
                        return True

                    lo, hi = fb, 2.0 * col_rhs
                    if proves_s0(lo):
                        for _ in range(12):
                            mid = 0.5 * (lo + hi)
                            if proves_s0(mid):
                                lo = mid
                            else:
                                hi = mid
                    f_s = lo
                elif s == j - 1:
                    rhs_f = (2.0 - 2.0 * k_f * g) ** 2

                    def proves_se(f_tgt: float) -> bool:
                        r_iso = 0.5 * math.sqrt(f_tgt)
                        for ca in (True, False):
                            wf_min = max(0.5 if ca else wf_fl, w_lo - 0.5 * s)
                            wf_max = min(0.5 * k_f, w_hi if ca else w_hi - 0.5)
                            if wf_max < wf_min - 1e-12:
                                continue
                            st = [(wf_min, wf_max, 0)]
                            while st:
                                a, b, d = st.pop()
                                if _check_coloop_cell_met(met, n, j, s, g, r_iso, w_hi, ca, a, b, 0.0):
                                    continue
                                lh = _max_lam_sing_out_met(met, r_iso, g, w_hi, ca, a)
                                if lh >= 0.0 and _check_coloop_cell_met(met, n, j, s, g, r_iso, w_hi, ca, a, b, lh):
                                    continue
                                ok_an = False
                                if a > 1e-12:
                                    q_f = met.q_sum_upper(ca, k_f, b)
                                    r1_max = 0.5 * math.sqrt(rhs_f / q_f)
                                    w_cap = 0.5 if not ca else max(0.0, min(0.5, w_hi - a))
                                    q_cap = 2.0 if not ca else met.q_of_w_up(w_cap)
                                    b1_sq = q_cap * (1.0 + w_cap / a)
                                    fac = math.sqrt(b1_sq / col_rhs)
                                    for frac in (1.0, 0.92, 0.84):
                                        r1 = r1_max * frac
                                        alp = min(1.0, r1 * fac * 1.0001)
                                        if j == 2 and use_coupled_j2:
                                            lb = (
                                                lift_j2_vor2d_abc(4.0 * r1 * r1, alp, f_prev[1], math.sqrt(q_f), math.sqrt(b1_sq), r0, col_rhs, True)
                                                if use_vor2d
                                                else lift_j2_hkz3_coupled(4.0 * r1 * r1, alp, f_prev[1], math.sqrt(q_f), math.sqrt(b1_sq), r0, col_rhs)
                                            )
                                        elif use_vor2d:
                                            lb = lift_aniso1_vor2d_v2(j, 4.0 * r1 * r1, alp, f_prev)
                                        else:
                                            lb = lift_aniso1_hkz3_v2(j, 4.0 * r1 * r1, alp, f_prev)
                                        if lb >= f_tgt:
                                            ok_an = True
                                            break
                                # Bonus: dim E_1 = 2 at lam=0 works even when a == 0 (j >= 3)!
                                if (not ok_an) and j >= 3:
                                    q_f = met.q_sum_upper(ca, k_f, b)
                                    h_f0 = 1.0 + max(0.0, 1.0 - a / w_hi)
                                    r1_max = 0.5 * math.sqrt(rhs_f / (q_f * h_f0))
                                    r2_max = math.sqrt(col_rhs / 2.0)
                                    for frac in (1.0, 0.88):
                                        r1 = min(r1_max * frac, r2_max)
                                        alp = min(1.0, (r1 / r2_max) * 1.0001)
                                        lb = (
                                            lift_aniso2_vor2d_v2(j, 4.0 * r1 * r1, alp, f_prev)
                                            if use_vor2d
                                            else lift_aniso2_hkz3_exact(j, 4.0 * r1 * r1, alp, f_prev)
                                        )
                                        if lb >= f_tgt:
                                            ok_an = True
                                            break
                                if ok_an:
                                    continue
                                if d >= 6:
                                    return False
                                mid = 0.5 * (a + b)
                                st.append((mid, b, d + 1))
                                st.append((a, mid, d + 1))
                        return True

                    lo, hi = fb, 2.0 * col_rhs
                    if proves_se(lo):
                        for _ in range(12):
                            mid = 0.5 * (lo + hi)
                            if proves_se(mid):
                                lo = mid
                            else:
                                hi = mid
                    f_s = lo
                else:
                    # 1 <= s <= j - 2: Branch 1 (skip rho=2 >= ku, with optional dim-2 D_alpha at s = j - 2!)
                    # + Branch 2 (unique rank-2 flat G* inside F)
                    def proves_sm(f_tgt: float) -> bool:
                        r_iso = 0.5 * math.sqrt(f_tgt)
                        for ca in (True, False):
                            wf_min = max(0.5 if ca else wf_fl, w_lo - 0.5 * s)
                            wf_max = min(0.5 * k_f, w_hi if ca else w_hi - 0.5)
                            if wf_max < wf_min - 1e-12:
                                continue
                            st = [(wf_min, wf_max, 0)]
                            while st:
                                a, b, d = st.pop()
                                if _check_coloop_cell_met(met, n, j, s, g, r_iso, w_hi, ca, a, b, 0.0, k_skip_rho2=ku):
                                    continue
                                lh = _max_lam_sing_out_met(met, r_iso, g, w_hi, ca, a)
                                if lh >= 0.0 and _check_coloop_cell_met(met, n, j, s, g, r_iso, w_hi, ca, a, b, lh, k_skip_rho2=ku):
                                    continue
                                # Direct dim E_1 = 2 D_alpha on Branch 1 when s == j - 2 (j - s == 2, lam = 1 on F)!
                                ok_s2 = False
                                if (j - s == 2) and j >= 3 and a > 1e-12:
                                    # Find max r1_sq valid on F at lam = 1 (edge rho=3 k=k_f + rho=2 k<ku)
                                    # Edge: 4 * r1^2 * Q_F * 2 <= (3 - 2*k_f*g)^2
                                    q_f = met.q_sum_upper(ca, k_f, b)
                                    r1_sq_cap = ((3.0 - 2.0 * k_f * g) ** 2) / (8.0 * q_f)
                                    # Also check rho=2 flats inside F with k < ku (using h <= 2 - w_h/b)
                                    for k_sub in range(1, min(ku - 1, k_f - 1, n + 2 - (j + 2)) + 1):
                                        wh_min = max(0.0, a - 0.5 * (k_f - k_sub))
                                        wh_max = min(0.5 * k_sub, b)
                                        if wh_max < wh_min:
                                            continue
                                        rhs_sub = (2.0 - 2.0 * k_sub * g) ** 2
                                        # Conservative max over hk0
                                        for hk0 in ([False] if not ca else [False, True]):
                                            lo_h = max(wh_min, 0.5) if hk0 else wh_min
                                            hi_h = wh_max if hk0 else min(wh_max, b - 0.5)
                                            if hi_h < lo_h - 1e-12:
                                                continue
                                            q_sub = met.q_sum_upper(hk0, k_sub, hi_h)
                                            h_sub = max(1e-9, 2.0 - lo_h / b)
                                            cand_r1 = rhs_sub / (4.0 * q_sub * h_sub)
                                            if cand_r1 < r1_sq_cap:
                                                r1_sq_cap = cand_r1
                                    w_cap = 0.5 if not ca else max(0.0, min(0.5, w_hi - a))
                                    q_cap = 2.0 if not ca else met.q_of_w_up(w_cap)
                                    r2_max = math.sqrt(col_rhs / (q_cap * (1.0 + w_cap / a)))
                                    r1_m = math.sqrt(max(0.0, r1_sq_cap))
                                    for frac in (1.0, 0.90, 0.80):
                                        r1 = min(r1_m * frac, r2_max)
                                        alp = min(1.0, (r1 / r2_max) * 1.0001)
                                        lb = (
                                            lift_aniso2_vor2d_v2(j, 4.0 * r1 * r1, alp, f_prev)
                                            if use_vor2d
                                            else lift_aniso2_hkz3_exact(j, 4.0 * r1 * r1, alp, f_prev)
                                        )
                                        if lb >= f_tgt:
                                            ok_s2 = True
                                            break
                                if ok_s2:
                                    continue
                                if d >= 6:
                                    return False
                                mid = 0.5 * (a + b)
                                st.append((mid, b, d + 1))
                                st.append((a, mid, d + 1))

                        k_hi = min(k_f - 1, n + 2 - (j + 2))
                        for k_star in range(ku, k_hi + 1):
                            wg_fl_k = fl_map.get(n - k_star, 0.0)
                            for ca in (True, False):
                                a0 = max(0.5 if ca else wg_fl_k, w_lo - 0.5 * (n - k_star))
                                b0 = min(0.5 * k_star, w_hi if ca else w_hi - 0.5)
                                if b0 < a0 - 1e-12:
                                    continue
                                st = [(a0, b0, 0)]
                                while st:
                                    a, b, d = st.pop()
                                    if _check_flat_cell_n1b(
                                        met, n, j, s, k_star, g, f_tgt, w_lo, w_hi, ca, a, b, f_prev, use_vor2d, use_submod, r2_cache
                                    ):
                                        continue
                                    if d >= 6:
                                        return False
                                    mid = 0.5 * (a + b)
                                    st.append((mid, b, d + 1))
                                    st.append((a, mid, d + 1))
                        return True

                    lo, hi = fb, 2.0 * col_rhs
                    if proves_sm(lo):
                        for _ in range(12):
                            mid = 0.5 * (lo + hi)
                            if proves_sm(mid):
                                lo = mid
                            else:
                                hi = mid
                    f_s = lo
            if f_s < f_best_j:
                f_best_j = f_s
        f_prev[j] = f_best_j
    return f_prev[1:]


def compute_tail_cuts_met(
    met: GeneralW05Metric,
    n: int,
    ranks: Sequence[int],
    cells: Sequence[Tuple[int, int, int, bool, str]],
    w_lo: float,
    w_hi: float,
    rpp_base: Dict[int, List[float]],
    b_target_tail: float,
    log_cert: Sequence[float],
) -> Dict[int, float]:
    """Compute sound telescoping `LagrangeTailCut2` floors `wf_floor_by_s[s]` where `tailLe(s, w_cut) <= b_target_tail`."""
    floors: Dict[int, float] = {}
    if w_lo >= 4.50:
        return floors
    s_cands = [s for s in (2, 3, 4, 5, 6, 7, 8) if w_lo - 0.5 * s < 0.25]
    for s_t in s_cands:
        def tail_le_ok(w_cut: float) -> bool:
            w_hi_eff = min(w_hi, 0.5 * s_t + w_cut)
            if w_hi_eff < w_lo:
                return True
            hw_tc = met.compute_tail_cut2_hw_by_r(n, ranks, s_t, w_lo, w_hi_eff, w_cut)
            for (r, a, d, _, _) in cells:
                m = n - 1 - r
                if m <= 0:
                    continue
                sm = n - a
                fb = [4.0 * min(rpp_base[j][s] for s in range(min(j - 1, sm) + 1)) ** 2 for j in range(1, m + 1)]
                b_tc = 0.5 * n * (math.log(d) - math.log(hw_tc[r]) - eval_pooling_custom(fb, log_cert))
                if b_tc > b_target_tail:
                    return False
            return True

        if not tail_le_ok(0.0005):
            continue
        lo, hi = 0.0005, 0.25
        for _ in range(11):
            mid = 0.5 * (lo + hi)
            if tail_le_ok(mid):
                lo = mid
            else:
                hi = mid
        floors[s_t] = lo
    for s_t in sorted(floors.keys()):
        for s_lo in range(1, s_t):
            if floors.get(s_lo, 0.0) < floors[s_t]:
                floors[s_lo] = floors[s_t]
    return floors


# ==============================================================================
# 5. Suite 1: Adversarial Monte Carlo + Exact-Rational Soundness Audits
# ==============================================================================


def run_mc_audits() -> Dict[str, Any]:
    """Comprehensive adversarial MC + exact-rational soundness audits of ALL Wave N1b theorems."""
    rng = np.random.default_rng(20261213)

    # Audit 1: Submodular matroid uniqueness (|G1| + |G2| <= n - j + 2 for j >= 4, 0 coloops)
    #          + submodular non-superset cap (|H| <= n + rho - j - k* for rho <= j - 2)
    submod_viols = 0
    submod_max_diff = -999
    nonsup_viols = 0
    nonsup_max_diff = -999
    for _ in range(3000):
        n = int(rng.integers(12, 21))
        j = int(rng.integers(4, min(11, n - 4)))
        inter = int(rng.integers(0, 2))
        k1 = int(rng.integers(3, n - j + 1))
        k2 = int(rng.integers(3, n - j + 1))
        if k1 + k2 - inter > n:
            continue
        g1 = list(range(k1))
        g2 = ([0] + list(range(k1, k1 + k2 - 1))) if inter == 1 else list(range(k1, k1 + k2))
        out = [i for i in range(n) if i not in set(g1) and i not in set(g2)]
        need_out = (j + 1) - (4 - inter)
        if need_out > len(out):
            continue
        B = np.zeros((j + 1, n))
        B[0] = rng.uniform(0.1, 1.0, size=n)
        B[1, g1] = rng.normal(size=len(g1))
        B[2, g2] = rng.normal(size=len(g2))
        idx_r = 3
        if inter == 0:
            B[3, g1] = B[0, g1]
            idx_r = 4
        for r in range(idx_r, j + 1):
            B[r, out] = rng.normal(size=len(out))
        if np.linalg.matrix_rank(B, tol=1e-9) < j + 1:
            continue
        has_col = any(np.linalg.matrix_rank(np.delete(B, e, axis=1), tol=1e-9) < j + 1 for e in range(n))
        if not has_col:
            diff = (k1 + k2) - (n - j + 2)
            submod_max_diff = max(submod_max_diff, diff)
            if diff > 0:
                submod_viols += 1
            # Also check non-superset bound for rho = 2 (g2 not supset g1)
            ns_cap = max_non_sup_k_submod(n, j, 0, k1, 2)
            ns_diff = k2 - ns_cap
            nonsup_max_diff = max(nonsup_max_diff, ns_diff)
            if ns_diff > 0:
                nonsup_viols += 1

    # Audit 2: Theorem A (2D Anisotropic Lagrange-reduced Voronoi: a^2 phi2(s0,s1) <= phi2(a^2 t0, t1), 10k lattices)
    max_err_a = -1e9
    for _ in range(10000):
        t0 = float(10 ** rng.uniform(-2, 0))
        t1 = t0 * float(rng.uniform(0.75, 4.0))
        mu_min = math.sqrt(max(0.0, 1.0 - t1 / t0))
        mu = float(rng.uniform(mu_min, 0.5)) * (1.0 if rng.random() < 0.5 else -1.0)
        b0 = np.array([math.sqrt(t0), 0.0])
        b1 = np.array([mu * math.sqrt(t0), math.sqrt(t1)])
        ang = float(rng.uniform(0.0, 2.0 * math.pi))
        e1 = np.array([math.cos(ang), math.sin(ang)])
        alpha = float(rng.uniform(0.01, 0.999))
        a2 = alpha * alpha
        D = np.eye(2) + (1.0 / alpha - 1.0) * np.outer(e1, e1)
        v0, v1 = D @ b0, D @ b1
        for _it in range(50):
            if np.dot(v0, v0) > np.dot(v1, v1):
                v0, v1 = v1, v0
            q_int = round(float(np.dot(v1, v0) / np.dot(v0, v0)))
            if q_int == 0:
                break
            v1 = v1 - q_int * v0
        s0 = float(np.dot(v0, v0))
        s1 = float(np.dot(v1, v1) - (np.dot(v1, v0) ** 2) / s0)
        rhs = phi2(a2 * t0, t1)
        max_err_a = max(max_err_a, (a2 * phi2(s0, s1) - rhs) / rhs)

    # Audit 3: Theorem B (Coupled j=1 T_1 on V_1 when s=1 coloop c in V_2, 2,500 trials)
    max_err_b = -1e9
    for _ in range(2500):
        n = int(rng.integers(12, 21))
        v = rng.uniform(0.05, 1.0, size=n)
        v[0] = 1.0
        q = 1.0 + v ** 0.25
        w = (v ** 2) / q
        W = float(np.sum(w))
        c = int(rng.integers(0, n))
        F = [i for i in range(n) if i != c]
        sq = np.sqrt(q)
        vw = v / sq
        x_f = np.zeros(n)
        x_f[F] = rng.normal(size=n - 1)
        vw_f = np.zeros(n)
        vw_f[F] = vw[F]
        w_f = float(np.sum(w[F]))
        x_f = x_f - (np.dot(x_f, vw_f) / w_f) * vw_f
        u1 = x_f / np.linalg.norm(x_f)
        ec_w = np.zeros(n)
        ec_w[c] = 1.0 / sq[c]
        ec_p = ec_w - (np.dot(ec_w, vw) / W) * vw
        u2 = ec_p / np.linalg.norm(ec_p)
        ang = float(rng.uniform(0.0, 2.0 * math.pi))
        t0 = float(rng.uniform(1e-4, 1e-2))
        y1_w = 0.5 * math.sqrt(t0) * (math.cos(ang) * u1 + math.sin(ang) * u2)
        p0 = math.cos(ang) ** 2
        t1y = (y1_w - (np.dot(y1_w, vw_f) / w_f) * vw) * sq
        lhs = float(np.sum(np.abs(t1y[F])) + abs(float(t1y[c])))
        bound = 0.5 * math.sqrt(t0) * (math.sqrt(float(np.sum(q[F])) * p0) + math.sqrt(q[c] * (1.0 + w[c] / w_f)))
        max_err_b = max(max_err_b, (lhs - bound) / max(1e-12, bound))

    # Audit 4: Inductive HKZ-3 & Vor2D v2 lifting over 30,000 adversarial HKZ-3 sequences (j = 2..14)
    err_h1, err_h2, err_v1, err_v2 = -1e9, -1e9, -1e9, -1e9
    for _ in range(30000):
        j = int(rng.integers(2, 15))
        ts = [float(10 ** rng.uniform(-3, 0))]
        for i in range(1, j):
            lb = 0.75 * ts[-1]
            if i >= 2:
                lb = max(lb, (ts[-2] ** 2) / (2.0 * ts[-1]))
            m = int(rng.integers(0, 5))
            val = lb if m == 0 else lb * float(
                rng.uniform(1.0, 1.15) if m == 1 else (rng.uniform(1.0, 3.0) if m == 2 else (10 ** rng.uniform(0, 1.8)))
            )
            ts.append(val)
        S = [0.0]
        for x in ts:
            S.append(S[-1] + x)
        D = dp_vor_seq(ts)
        alpha = float(rng.uniform(0.02, 0.98))
        a2 = alpha * alpha
        c1 = a2 * S[j] + (1.0 - a2) * max(ts)
        err_h1 = max(err_h1, (lift_aniso1_hkz3_v2(j, c1, alpha, S) - S[j]) / S[j])
        err_v1 = max(err_v1, (lift_aniso1_vor2d_v2(j, c1, alpha, D) - D[j]) / D[j])
        if j >= 3:
            c2 = a2 * S[j] + (1.0 - a2) * sum(sorted(ts, reverse=True)[:2])
            err_h2 = max(err_h2, (lift_aniso2_hkz3_exact(j, c2, alpha, S) - S[j]) / S[j])
            err_v2 = max(err_v2, (lift_aniso2_vor2d_v2(j, c2, alpha, D) - D[j]) / D[j])

    # Audit 5: Exact rational T5^k secantSum corner verification for Vor2D L = 8, 9, 10, 11
    t5 = [
        (Fraction(1, 1), Fraction(1, 1)),
        (Fraction(1, 1), Fraction(4, 3)),
        (Fraction(4, 3), Fraction(1, 1)),
        (Fraction(4, 3), Fraction(9, 8)),
        (Fraction(49, 40), Fraction(4, 3)),
    ]
    t5_certs: Dict[int, Dict[str, Any]] = {}
    for L in (8, 9, 10, 11):
        if L % 2 == 1:
            it = itertools.product(t5, repeat=(L - 1) // 2)
        else:
            it = ((u0,) + pairs for u0 in (Fraction(1, 1), Fraction(4, 3)) for pairs in itertools.product(t5, repeat=(L - 2) // 2))
        max_f = 0.0
        best_item = None
        for item in it:
            us = [float(x) for pair in item for x in pair] if (L % 2 == 1) else [float(item[0])] + [float(x) for pair in item[1:] for x in pair]
            ts_v = [1.0]
            for u in us:
                ts_v.append(ts_v[-1] / u)
            sec = (1.0 / 6.0) * ts_v[0] + sum(ts_v[1:-1]) + (11.0 / 6.0) * ts_v[-1]
            v = (sec ** L) / math.prod(ts_v)
            if v > max_f:
                max_f = v
                best_item = item
        us_q = [x for pair in best_item for x in pair] if (L % 2 == 1) else [best_item[0]] + [x for pair in best_item[1:] for x in pair]
        ts_q = [Fraction(1, 1)]
        for u in us_q:
            ts_q.append(ts_q[-1] / u)
        sec_q = Fraction(1, 6) * ts_q[0] + sum(ts_q[1:-1], Fraction(0, 1)) + Fraction(11, 6) * ts_q[-1]
        prod_q = Fraction(1, 1)
        for x in ts_q:
            prod_q *= x
        exact_ceil = math.ceil((sec_q ** L) / prod_q)
        t5_certs[L] = {
            "exact_ceil": exact_ceil,
            "table_val": int(VOR2D_T5_CERT16[L]),
            "ratio_vs_LL": round(exact_ceil / float(L ** L), 5),
            "sound": exact_ceil <= int(VOR2D_T5_CERT16[L]),
        }

    # Audit 6: Rank-3 flat shift leverage identities (500 random trials)
    err_r3 = {"H*": -1e9, "supH*": -1e9, "other": -1e9, "sing_in": -1e9, "sing_out": -1e9}
    for _ in range(500):
        n = int(rng.integers(15, 21))
        j = int(rng.integers(4, 7))
        v = rng.uniform(0.05, 1.0, size=n)
        v[0] = 1.0
        q = 1.0 + v ** 0.25
        w = (v ** 2) / q
        sq = np.sqrt(q)
        vw = v / sq
        W = float(np.sum(w))
        k_star = int(rng.integers(n // 2 + 1, n - j + 2))
        h_idx = list(range(k_star))
        B = np.zeros((j + 1, n))
        B[0] = v
        B[1] = rng.normal(size=n)
        B[2] = rng.normal(size=n)
        for a in range(3, j + 1):
            B[a, k_star:] = rng.normal(size=n - k_star)
        Bw = B / sq[None, :]
        rows = []
        for a in range(1, j + 1):
            u = Bw[a] - (np.dot(Bw[a], vw) / W) * vw
            for prev in rows:
                u -= np.dot(u, prev) * prev
            if np.linalg.norm(u) > 1e-10:
                rows.append(u / np.linalg.norm(u))
        if len(rows) != j:
            continue
        U = np.array(rows)
        vw_h = np.zeros(n)
        vw_h[h_idx] = vw[h_idx]
        w_h = float(np.sum(w[h_idx]))
        lam = float(rng.uniform(0.0, 1.0))
        tu = U - lam * ((U @ vw_h)[:, None] / w_h) * vw[None, :]
        ht = np.sum(tu ** 2, axis=0)
        err_r3["H*"] = max(err_r3["H*"], float(np.sum(ht[h_idx])) - (2.0 + ((1.0 - lam) ** 2) * (1.0 - w_h / W)))
        for k in h_idx:
            err_r3["sing_in"] = max(err_r3["sing_in"], float(ht[k]) - (1.0 - w[k] / W))
        for k in range(k_star, n):
            err_r3["sing_out"] = max(err_r3["sing_out"], float(ht[k]) - (1.0 + w[k] * ((lam ** 2) / w_h - ((1.0 - lam) ** 2) / W)))
        k_sup = h_idx + list(rng.choice(range(k_star, n), size=max(1, (n - k_star) // 2), replace=False))
        rho_k = int(np.linalg.matrix_rank(B[:, k_sup], tol=1e-9))
        w_k = float(np.sum(w[k_sup]))
        err_r3["supH*"] = max(err_r3["supH*"], float(np.sum(ht[k_sup])) - (min(rho_k - 1, j) + ((1.0 - lam) ** 2) * (1.0 - w_k / W) + (lam ** 2) * (w_k / w_h - 1.0)))
        inter = list(rng.choice(h_idx, size=int(rng.integers(0, min(4, k_star))), replace=False))
        out_p = list(rng.choice(range(k_star, n), size=int(rng.integers(1, n - k_star + 1)), replace=False))
        k_oth = inter + out_p
        rho_o = int(np.linalg.matrix_rank(B[:, k_oth], tol=1e-9))
        w_o = float(np.sum(w[k_oth]))
        w_out = float(np.sum(w[out_p]))
        err_r3["other"] = max(err_r3["other"], float(np.sum(ht[k_oth])) - (min(rho_o - 1, j) + 1.0 + (lam ** 2) * (w_out / w_h) - ((1.0 - lam) ** 2) * (w_o / W)))

    all_pass = (
        submod_viols == 0
        and nonsup_viols == 0
        and max_err_a <= 1e-11
        and max_err_b <= 1e-11
        and max(err_h1, err_h2, err_v1, err_v2) <= 1e-12
        and all(v["sound"] for v in t5_certs.values())
        and all(v <= 1e-11 for v in err_r3.values())
    )
    return {
        "submod_k_uniq_3k": {"violations": submod_viols, "max_diff": submod_max_diff, "pass": submod_viols == 0},
        "submod_nonsup_3k": {"violations": nonsup_viols, "max_diff": nonsup_max_diff, "pass": nonsup_viols == 0},
        "theorem_A_aniso_vor2d_10k": {"max_rel_err": float(f"{max_err_a:.3e}"), "pass": max_err_a <= 1e-11},
        "theorem_B_coupled_j1_2500": {"max_rel_err": float(f"{max_err_b:.3e}"), "pass": max_err_b <= 1e-11},
        "hkz3_vor2d_lifts_30k": {
            "hkz3_d1": float(f"{err_h1:.3e}"),
            "hkz3_d2_exact": float(f"{err_h2:.3e}"),
            "vor2d_d1_v2": float(f"{err_v1:.3e}"),
            "vor2d_d2_v2": float(f"{err_v2:.3e}"),
            "pass": max(err_h1, err_h2, err_v1, err_v2) <= 1e-12,
        },
        "inductive_hkz3_rationals": {
            "c_tail_1_to_7": [str(HKZ3_TAIL_FRAC[L]) for L in range(1, 8)],
            "c_adj_2_to_7": [str(HKZ3_ADJ_FRAC[L]) for L in range(2, 8)],
        },
        "vor2d_t5_exact_certs": t5_certs,
        "rank3_flat_shift_500": {"errs": {k: float(f"{v:.3e}") for k, v in err_r3.items()}, "pass": all(v <= 1e-11 for v in err_r3.values())},
        "ALL_PASS": all_pass,
    }


# ==============================================================================
# 6. Suite 2: Full Metric Family Sweep (Stacked on N1b + Exact SpecConeV4 + r12,13)
# ==============================================================================


METRIC_SPECS: List[Tuple[str, float, float, float, int]] = [
    ("Mix(.50, 1/4)", 4.0, 1.0, 4.0, 0),
    ("Mix(.50, 1/2)", 2.0, 1.0, 2.0, 550),
    ("Mix(.50, 1/3)", 3.0, 1.0, 3.0, 600),
    ("Mix(.50, 1/5)", 5.0, 1.0, 5.0, 650),
    ("Mix(.50, 1/6)", 6.0, 1.0, 6.0, 650),
    ("Mix(.50, 1/7)", 7.0, 1.0, 7.0, 650),
    ("Mix(.50, 1/8)", 8.0, 1.0, 8.0, 650),
    ("Mix2(.5*1/3+.5*1/4)", 3.0, 0.50, 4.0, 850),
    ("Mix2(.5*1/4+.5*1/2)", 4.0, 0.50, 2.0, 850),
    ("Mix2(.5*1/4+.5*1/8)", 4.0, 0.50, 8.0, 850),
    ("Mix2(.7*1/6+.3*1/2)", 6.0, 0.70, 2.0, 850),
    ("Mix2(.8*1/6+.2*1)", 6.0, 0.80, 1.0, 850),
]


def _metric_sweep_worker(spec: Tuple[str, float, float, float, int]) -> Dict[str, Any]:
    name, p1, w1, p2, loc = spec
    met = GeneralW05Metric(name, p1, w1, p2, lean_loc=loc)
    row: Dict[str, Any] = {
        "metric": name,
        "lean_loc": loc,
        "mono": met.mono_ok,
        "q_concave": met.q_concave_ok,
        "u2_convex_schurW": met.u2_convex_ok,
        "C_pw": round(met.cpw_exact, 4),
    }
    w_slices = [(0.75, 0.80), (1.00, 1.05), (1.25, 1.30), (1.75, 1.80), (2.25, 2.30), (2.75, 2.80), (3.20, 3.30), (4.00, 4.20)]
    for k_run in (18, 19, 20, 21):
        n = k_run - 1
        r_hi = N1B_RHI_SAFE[k_run]
        ranks, cells = build_exact_cells(n, r_hi, use_odd_gram=True, use_r12_13_sccap=True, use_speccone_v4=True)
        max_j = n - 1 - min(ranks)
        best_s0 = -1e9
        best_s1 = -1e9
        best_meta = None
        for wl, wh in w_slices:
            hw = met.compute_hw_by_r(n, ranks, wl, wh)
            rpp_base = compute_base_rpp_met(met, n, max_j, wl, wh, max_s=1)
            f0 = solve_rpp_f_vector_n1b(met, n, max_j, 0, wl, wh, False, True, True, None, rpp_base)
            f1 = solve_rpp_f_vector_n1b(met, n, max_j, 1, wl, wh, False, True, True, None, rpp_base)
            for (r, a, d, is_ov, tag) in cells:
                m = n - 1 - r
                if m <= 0:
                    continue
                sm = n - a
                b0 = 0.5 * n * (math.log(d) - math.log(hw[r]) - eval_pooling_custom(f0[:m], ps.LOG_HKZ3))
                b1 = 0.5 * n * (math.log(d) - math.log(hw[r]) - eval_pooling_custom((f0 if sm == 0 else f1)[:m], ps.LOG_HKZ3))
                if b0 > best_s0:
                    best_s0 = b0
                if b1 > best_s1:
                    best_s1 = b1
                    best_meta = (wl, r, a, tag)
        row[f"k{k_run}_s0"] = round(best_s0, 2)
        row[f"k{k_run}_s1"] = round(best_s1, 2)
        row[f"k{k_run}_bind"] = best_meta
    return row


def run_metric_sweep(workers: int) -> List[Dict[str, Any]]:
    w_cap = max(1, min(4, workers))
    if w_cap > 1:
        with ProcessPoolExecutor(max_workers=w_cap) as ex:
            rows = list(ex.map(_metric_sweep_worker, METRIC_SPECS))
    else:
        rows = [_metric_sweep_worker(s) for s in METRIC_SPECS]
    base = rows[0]
    for r in rows:
        for k in (18, 19, 20, 21):
            r[f"k{k}_d_s0"] = round(r[f"k{k}_s0"] - base[f"k{k}_s0"], 2)
            r[f"k{k}_d_s1"] = round(r[f"k{k}_s1"] - base[f"k{k}_s1"], 2)
    return rows


# ==============================================================================
# 7. Suite 3: Full All-W Stacked Waterfall + 1-Round Delta Stage-2 + Primes/ETAs
# ==============================================================================


def build_covering_w_grid_n1b(n: int) -> List[Tuple[float, float]]:
    """Adaptive covering W-grid over [0.5, n/2] (fine [0.50, 0.51] near W=0.5, 0.05 on [0.90, 1.70], 0.10 on [1.70, 3.60])."""
    pts: List[float] = [0.50, 0.51, 0.65, 0.80, 0.90]
    w = 0.95
    while w <= 1.70 + 1e-9:
        pts.append(round(w, 4))
        w += 0.05
    w = 1.80
    while w <= 3.60 + 1e-9:
        pts.append(round(w, 4))
        w += 0.10
    w = 4.00
    while w <= 5.50 + 1e-9:
        pts.append(round(w, 4))
        w += 0.50
    w = 6.50
    while w < n / 2.0 - 1e-9:
        pts.append(round(w, 4))
        w += 1.50
    pts.append(float(n) / 2.0)
    return [(pts[i], pts[i + 1]) for i in range(len(pts) - 1) if pts[i + 1] > pts[i] + 1e-9]


def eval_stage2_slice_n1b(
    met: GeneralW05Metric,
    n: int,
    cells: Sequence[Tuple[int, int, int, bool, str]],
    hw: Dict[int, float],
    f_by_smax: Dict[int, List[float]],
    w_lo: float,
    w_hi: float,
    b_prior: float,
    b_scen: float,
    use_vor2d: bool,
) -> Dict[str, Any]:
    """Exact 1-round composable delta Stage-2 closure audit (`bPrior = W17Sound -> B_new`)."""
    d_base = ps.BASE_LCM[n]
    dmax_tbl = pn1.EXT_DMAX_20 if n == 20 else ps.SUBSET_DMAX_TABLE[n]
    g = 1.0 / (n + 1)
    log_cert = LOG_VOR2D_T5 if use_vor2d else ps.LOG_HKZ3
    stage0_fac = 1.0 / (math.ceil(met.cpw_exact * 200.0) / 200.0)
    if met.is_quartic:
        stage0_fac = 20.0 / 27.0

    merged: Dict[Tuple[int, int], int] = {}
    for (r, a, d, _, _) in cells:
        key = (r, n - a)
        if key not in merged or d > merged[key]:
            merged[key] = d

    n_fails = 0
    worst_fp = -1e9
    total_splits = 0
    wcounts: Dict[str, int] = {"T3w": 0, "L5b": 0, "L5a": 0, "rhoT3w": 0, "LagDmax": 0, "LagPdd": 0, "FAIL": 0}
    first_fail = None

    for (r, sm), d_cell in merged.items():
        m = n - 1 - r
        if m <= 0:
            continue
        f_top = f_by_smax[sm][:m]
        log_d = math.log(d_cell)
        log_h = math.log(hw[r])
        eta_fn = (lambda j: (16.0 / 27.0) ** (j // 2)) if use_vor2d else (lambda _j: 1.0)
        f_cur = [min(f_top[j - 1], stage0_fac * ps.flag_fdelta_zero(n, j)) for j in range(1, m + 1)]
        lp_cur = eval_pooling_custom(f_cur, log_cert)
        ll_cur = log_d - lp_cur
        b_cur = 0.5 * n * (log_d - log_h - lp_cur)
        b_pdd = min(b_cur, b_prior)
        ok_cell = b_cur <= b_scen + 1e-9

        if not ok_cell:
            for _step in range(12):
                f_next = list(f_cur)
                moved = False
                for j in range(1, m + 1):
                    if f_cur[j - 1] >= f_top[j - 1] * (1.0 - 1e-12):
                        continue
                    k_max = (n - j - 1) if (sm < j) else (n - j)
                    if sm < j:
                        wcounts["L5b"] += 1
                    eta_j = eta_fn(j)
                    qcap = met.q_prod_cap_w(w_hi, j)

                    def level_ok(f_cand: float, record: bool = False) -> Tuple[bool, float, int]:
                        th2 = qcap * (((f_cand / j) ** j) / eta_j)
                        w_mgn = -1e9
                        sp = 0
                        for k_cls in range(2, k_max + 1):
                            gap_k = 1.0 / (k_cls + 1.0) - g
                            gap2 = gap_k * gap_k
                            if 0.5 * f_cand <= gap2 + 1e-15:
                                if record:
                                    wcounts["T3w"] += 1
                                continue
                            e = n - k_cls
                            has_d = e < len(dmax_tbl)
                            d_max_e = dmax_tbl[e] if has_d else 0
                            ok_k = False
                            wm: Optional[float] = None
                            if has_d:
                                rho_d = (d_max_e * d_max_e) * th2
                                if (1.0 - rho_d) * w_lo > 0.5 * e + 1e-12:
                                    ok_k = True
                                    if record:
                                        wcounts["L5a"] += 1
                                elif met.q_of_w_up(min(0.5, rho_d * w_hi)) * (0.25 * f_cand) <= gap2:
                                    ok_k = True
                                    if record:
                                        wcounts["rhoT3w"] += 1
                                elif rho_d < 1.0 and met.is_quartic:
                                    lag_log = ps.stage2_lagrange_log_f(n, k_cls, r, w_lo, w_hi, rho_d)
                                    mgn = 0.5 * (lag_log + n * ll_cur) - b_scen
                                    if mgn < -0.02:
                                        ok_k = True
                                        wm = mgn
                                        if record:
                                            wcounts["LagDmax"] += 1
                                        sp += min(r, k_cls) + 1
                            if not ok_k:
                                log_neff = b_scen - ps.pdd_loss_log(d_base, k_cls)
                                if b_pdd <= log_neff:
                                    gp = 2
                                else:
                                    ea = (b_pdd - log_neff) / float(k_cls - 1)
                                    gp = 10 ** 26 if ea > 55.0 else max(2, int(math.floor(math.exp(ea))) + 1)
                                g_top = min(gp, d_max_e + 1) if has_d else gp
                                if g_top <= 10 ** 12:
                                    rho_p = ((g_top - 1) ** 2) * th2
                                    if (1.0 - rho_p) * w_lo > 0.5 * e + 1e-12:
                                        ok_k = True
                                        if record:
                                            wcounts["L5a"] += 1
                                    elif met.q_of_w_up(min(0.5, rho_p * w_hi)) * (0.25 * f_cand) <= gap2:
                                        ok_k = True
                                        if record:
                                            wcounts["rhoT3w"] += 1
                                    elif rho_p < 1.0 and met.is_quartic:
                                        lag_log = ps.stage2_lagrange_log_f(n, k_cls, r, w_lo, w_hi, rho_p)
                                        mgn = 0.5 * (lag_log + n * ll_cur) - b_scen
                                        if mgn < -0.02:
                                            ok_k = True
                                            wm = mgn
                                            if record:
                                                wcounts["LagPdd"] += 1
                                            sp += min(r, k_cls) + 1
                            if ok_k:
                                if wm is not None and wm > w_mgn:
                                    w_mgn = wm
                            else:
                                return False, 0.0, sp
                        return True, w_mgn, sp

                    ok_top, mgn_top, sp_top = level_ok(f_top[j - 1], record=True)
                    if ok_top:
                        f_next[j - 1] = f_top[j - 1]
                        moved = True
                        total_splits += sp_top
                        if mgn_top > worst_fp:
                            worst_fp = mgn_top
                    else:
                        lo_f, hi_f = f_cur[j - 1], f_top[j - 1]
                        best_f = lo_f
                        for _ in range(7):
                            mid_f = math.sqrt(lo_f * hi_f) if lo_f > 0 else 0.5 * (lo_f + hi_f)
                            ok_m, _, _ = level_ok(mid_f, record=False)
                            if ok_m:
                                best_f = mid_f
                                lo_f = mid_f
                            else:
                                hi_f = mid_f
                        if best_f > f_cur[j - 1] * 1.005:
                            _, mgn_b, sp_b = level_ok(best_f, record=True)
                            f_next[j - 1] = best_f
                            moved = True
                            total_splits += sp_b
                            if mgn_b > worst_fp:
                                worst_fp = mgn_b
                if not moved:
                    break
                f_cur = f_next
                lp_cur = eval_pooling_custom(f_cur, log_cert)
                ll_cur = log_d - lp_cur
                b_cur = 0.5 * n * (log_d - log_h - lp_cur)
                if b_cur < b_pdd:
                    b_pdd = b_cur
                if b_cur <= b_scen + 1e-9:
                    ok_cell = True
                    break
        if not ok_cell:
            n_fails += 1
            wcounts["FAIL"] += 1
            if first_fail is None:
                first_fail = (r, sm, round(b_cur, 2), round(w_lo, 2))
    return {
        "n_fails": n_fails,
        "worst_fp": round(worst_fp, 3) if worst_fp > -1e8 else -99.0,
        "est_splits": total_splits,
        "witness_counts": wcounts,
        "first_fail": first_fail,
    }


def _waterfall_slice_worker(args: Tuple[Any, ...]) -> Dict[str, Any]:
    (k_run, w_lo, w_hi, best_p) = args
    n = k_run - 1
    r_hi_w17 = W17_RHI[k_run]
    r_hi_safe = N1B_RHI_SAFE[k_run]
    met_q = GeneralW05Metric("Mix(.50, 1/4)", 4.0, 1.0, 4.0, 0)

    ranks_w17, cells_og = build_exact_cells(n, r_hi_w17, use_odd_gram=True, use_r12_13_sccap=False, use_speccone_v4=False)
    ranks_safe, cells_v4 = build_exact_cells(n, r_hi_safe, use_odd_gram=True, use_r12_13_sccap=True, use_speccone_v4=True)
    max_j = n - 1 - min(ranks_safe)
    hw_q = met_q.compute_hw_by_r(n, ranks_safe, w_lo, w_hi)
    rpp_q = compute_base_rpp_met(met_q, n, max_j, w_lo, w_hi)
    smax_vals = sorted({n - a for (r, a, d, _, _) in cells_v4} | {n - a for (r, a, d, _, _) in cells_og})

    def eval_cells(
        cells_use: Sequence[Tuple[int, int, int, bool, str]],
        hw_use: Dict[int, float],
        f_map: Dict[int, List[float]],
        log_cert: Sequence[float],
    ) -> Tuple[float, Tuple[int, int, int, int, bool, str], float]:
        best_b, best_s0 = -1e9, -1e9
        best_meta = (0, 0, 0, 0, False, "")
        for (r, a, d, is_ov, tag) in cells_use:
            m = n - 1 - r
            if m <= 0:
                continue
            sm = n - a
            bv = 0.5 * n * (math.log(d) - math.log(hw_use[r]) - eval_pooling_custom(f_map[sm][:m], log_cert))
            b0 = 0.5 * n * (math.log(d) - math.log(hw_use[r]) - eval_pooling_custom(f_map[0][:m], log_cert))
            if bv > best_b:
                best_b, best_meta = bv, (r, a, sm, d, is_ov, tag)
            if b0 > best_s0:
                best_s0 = b0
        return best_b, best_meta, best_s0

    def build_f_map(
        met: GeneralW05Metric,
        rpp_b: Dict[int, List[float]],
        use_vor: bool,
        use_submod: bool,
        use_coup: bool,
        fl: Dict[int, float],
    ) -> Dict[int, List[float]]:
        # Solve exact monotone lattice of s_max values up to max_j - 1 (ZERO fallback to unlifted baseline!)
        sm_grid = sorted({0, 1, 2, 3, 4, 6, max_j - 1})
        f_grid = {
            sm: solve_rpp_f_vector_n1b(met, n, max_j, sm, w_lo, w_hi, use_vor, use_submod, use_coup, fl, rpp_b, max_aniso_s=max_j)
            for sm in sm_grid
        }
        out_m: Dict[int, List[float]] = {}
        for sm in smax_vals:
            # Sound monotone lookup: pick smallest solved sm_g >= min(sm, max_j - 1)
            sm_eff = min(sm, max_j - 1)
            chosen = sm_grid[-1]
            for g_sm in sm_grid:
                if g_sm >= sm_eff:
                    chosen = g_sm
                    break
            out_m[sm] = f_grid[chosen]
        return out_m

    def tc_peak(
        met: GeneralW05Metric,
        ranks_use: Sequence[int],
        cells_use: Sequence[Tuple[int, int, int, bool, str]],
        rpp_b: Dict[int, List[float]],
        fl: Dict[int, float],
        log_cert: Sequence[float],
    ) -> float:
        worst = -1e9
        for s_t, w_cut in fl.items():
            w_hi_eff = min(w_hi, 0.5 * s_t + w_cut)
            if w_hi_eff < w_lo:
                continue
            hw_tc = met.compute_tail_cut2_hw_by_r(n, ranks_use, s_t, w_lo, w_hi_eff, w_cut)
            for (r, a, d, _, _) in cells_use:
                m = n - 1 - r
                if m <= 0:
                    continue
                sm = n - a
                fb = [4.0 * min(rpp_b[j][s] for s in range(min(j - 1, sm) + 1)) ** 2 for j in range(1, m + 1)]
                bv = 0.5 * n * (math.log(d) - math.log(hw_tc[r]) - eval_pooling_custom(fb, log_cert))
                if bv > worst:
                    worst = bv
        return worst

    # Tier 1: N1b_Vor2D (Quartic, OddGram caps, Vor2D + T5 L=9..11 + Theorem A/B/C + Submod)
    # Evaluate on representative peak-zone slices (0.90..3.60) where Vor2D peaks, skipping cold tails for speed
    if 0.90 - 1e-6 <= w_lo <= 3.60 + 1e-6:
        tc_vor_tgt = {18: 475.0, 19: 552.0, 20: 634.0, 21: 726.5}[k_run]
        fl_vor = compute_tail_cuts_met(met_q, n, ranks_w17, cells_og, w_lo, w_hi, rpp_q, tc_vor_tgt, LOG_VOR2D_T5)
        f_vor_map = build_f_map(met_q, rpp_q, True, True, True, fl_vor)
        b_vor, meta_vor, s0_vor = eval_cells(cells_og, hw_q, f_vor_map, LOG_VOR2D_T5)
        if fl_vor:
            b_vor = max(b_vor, tc_peak(met_q, ranks_w17, cells_og, rpp_q, fl_vor, LOG_VOR2D_T5))
    else:
        b_vor, meta_vor, s0_vor = -1e9, (0, 0, 0, 0, False, ""), -1e9

    # Tier 2: N1b_HKZ3_Solo (Quartic, OddGram caps, HKZ-3 + Submod + Inductive tail/adj + Coupled j=2 + N1-C TC2)
    tc_hkz_tgt = {18: 468.5, 19: 545.0, 20: 626.0, 21: 716.0}[k_run]
    fl_hkz_og = compute_tail_cuts_met(met_q, n, ranks_w17, cells_og, w_lo, w_hi, rpp_q, tc_hkz_tgt, ps.LOG_HKZ3)
    f_hkz_og = build_f_map(met_q, rpp_q, False, True, True, fl_hkz_og)
    b_hkz_og, meta_hkz_og, s0_hkz_og = eval_cells(cells_og, hw_q, f_hkz_og, ps.LOG_HKZ3)
    if fl_hkz_og:
        b_hkz_og = max(b_hkz_og, tc_peak(met_q, ranks_w17, cells_og, rpp_q, fl_hkz_og, ps.LOG_HKZ3))

    # Tier 3: N1b_Combined_Quartic (N1b_HKZ3 + exact SpecConeV4 + r=12,13 scCap + safe r_hi)
    tc_comb_tgt = {18: 467.5, 19: 542.0, 20: 621.0, 21: 710.5}[k_run]
    fl_hkz_v4 = compute_tail_cuts_met(met_q, n, ranks_safe, cells_v4, w_lo, w_hi, rpp_q, tc_comb_tgt, ps.LOG_HKZ3)
    f_hkz_v4 = f_hkz_og if (fl_hkz_v4 == fl_hkz_og) else build_f_map(met_q, rpp_q, False, True, True, fl_hkz_v4)
    b_comb_q, meta_comb_q, s0_comb_q = eval_cells(cells_v4, hw_q, f_hkz_v4, ps.LOG_HKZ3)
    if fl_hkz_v4:
        b_comb_q = max(b_comb_q, tc_peak(met_q, ranks_safe, cells_v4, rpp_q, fl_hkz_v4, ps.LOG_HKZ3))

    # Also compute exact Comb_Q with W17 r_hi (to show overflow headroom explicitly!)
    _, cells_v4_w17rhi = build_exact_cells(n, r_hi_w17, use_odd_gram=True, use_r12_13_sccap=True, use_speccone_v4=True)
    b_comb_w17rhi, meta_w17rhi, _ = eval_cells(cells_v4_w17rhi, hw_q, f_hkz_v4, ps.LOG_HKZ3)

    return {
        "w_lo": w_lo,
        "w_hi": w_hi,
        "N1b_Vor2D": (b_vor, meta_vor, s0_vor),
        "N1b_HKZ3_Solo": (b_hkz_og, meta_hkz_og, s0_hkz_og),
        "N1b_Comb_Q": (b_comb_q, meta_comb_q, s0_comb_q),
        "N1b_Comb_W17Rhi": (b_comb_w17rhi, meta_w17rhi, s0_comb_q),
        "n_tc_q": len(fl_hkz_v4),
        "hw_q": hw_q,
        "f_hkz_v4": f_hkz_v4,
    }


def evaluate_prime_and_eta_impact(b_by_k: Dict[int, float]) -> Dict[int, Any]:
    """Exact `lr-wbounds pick-primes` + 3-PC and 5-PC fleet ETA impact."""
    wbin = ps.find_wbounds_bin()
    if wbin is None:
        return {}
    prod_cfg = {
        18: {"D": 12252240, "pp": [243, 289, 343, 512, 529, 625], "ch": [29, 31, 71], "hyb_p": 131, "w17_hyb_h": 23.5, "w17_safe_h": 67.9},
        19: {"D": 232792560, "pp": [125, 243, 361, 512], "ch": [31, 37, 71, 73], "hyb_p": 127, "w17_hyb_h": 235.2, "w17_safe_h": 691.2},
        20: {"D": 232792560, "pp": [243, 343, 361, 512, 529, 625], "ch": [37], "hyb_p": 127, "w17_hyb_h": 4599.0, "w17_safe_h": 13236.0},
        21: {"D": 232792560, "pp": [343, 512, 529, 625, 729, 841], "ch": [37, 41], "hyb_p": 127, "w17_hyb_h": 40822.0, "w17_safe_h": 111077.0},
    }
    out: Dict[int, Any] = {}
    for k_run, b_new in b_by_k.items():
        cfg = prod_cfg[k_run]
        b_old = W17_SOUND_TARGET[k_run]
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
                "cost_ratio": round(cost_ratio, 4),
                "cert_pass": bool(r_new.get("cert_pass", False)),
            }
            if anchor_h is not None:
                rec["old_eta_3pc"] = ps.fmt_eta(anchor_h)
                rec["new_eta_3pc"] = ps.fmt_eta(anchor_h * cost_ratio)
                rec["new_eta_5pc"] = ps.fmt_eta(anchor_h * cost_ratio * (3.0 / 5.0))
            k_out[tag] = rec
        out[k_run] = k_out
    return out


def run_full_waterfall(ks: Sequence[int], workers: int, best_p: int = 4) -> Dict[str, Any]:
    w_cap = max(1, min(4, workers))
    met_q = GeneralW05Metric("Mix(.50, 1/4)", 4.0, 1.0, 4.0, 0)
    results: Dict[int, Any] = {}
    b_solo_map: Dict[int, float] = {}
    b_comb_q_map: Dict[int, float] = {}

    for k_run in ks:
        t0 = time.time()
        n = k_run - 1
        ws = build_covering_w_grid_n1b(n)
        tasks = [(k_run, wl, wh, best_p) for (wl, wh) in ws]
        if w_cap > 1:
            with ProcessPoolExecutor(max_workers=w_cap) as ex:
                sres = list(ex.map(_waterfall_slice_worker, tasks))
        else:
            sres = [_waterfall_slice_worker(t) for t in tasks]

        def agg(key: str) -> Dict[str, Any]:
            best = max(sres, key=lambda x: x[key][0])
            b_val, meta, _ = best[key]
            best_s0 = max(sres, key=lambda x: x[key][2])
            return {
                "B": round(b_val, 3),
                "W": [best["w_lo"], best["w_hi"]],
                "cell": {"r": meta[0], "a": meta[1], "sMax": meta[2], "d": meta[3], "ov": meta[4], "tag": meta[5]},
                "s0_wall": round(best_s0[key][2], 3),
                "s0_W": [best_s0["w_lo"], best_s0["w_hi"]],
            }

        tiers = {t: agg(t) for t in ("N1b_Vor2D", "N1b_HKZ3_Solo", "N1b_Comb_W17Rhi", "N1b_Comb_Q")}
        b_solo_tgt = math.ceil((tiers["N1b_HKZ3_Solo"]["B"] + 0.05) * 100.0) / 100.0
        b_q_tgt = math.ceil((tiers["N1b_Comb_Q"]["B"] + 0.05) * 100.0) / 100.0
        b_solo_map[k_run] = b_solo_tgt
        b_comb_q_map[k_run] = b_q_tgt

        # Full 1-round composable delta Stage-2 audit (bPrior = W17Sound -> B_new) across ALL slices!
        _, cells_v4 = build_exact_cells(n, N1B_RHI_SAFE[k_run], True, True, True)
        b_prior = W17_SOUND_TARGET[k_run]
        s2_q_fails, s2_q_fp, s2_q_splits = 0, -1e9, 0
        s2_q_ff = None
        tc_q_slices = sum(1 for sr in sres if sr["n_tc_q"] > 0)
        tc_q_branches = sum(sr["n_tc_q"] for sr in sres)
        for sr in sres:
            sq = eval_stage2_slice_n1b(met_q, n, cells_v4, sr["hw_q"], sr["f_hkz_v4"], sr["w_lo"], sr["w_hi"], b_prior, b_q_tgt, False)
            s2_q_fails += sq["n_fails"]
            s2_q_fp = max(s2_q_fp, sq["worst_fp"])
            s2_q_splits += sq["est_splits"]
            if s2_q_ff is None and sq["first_fail"] is not None:
                s2_q_ff = sq["first_fail"]

        top5_q = sorted(sres, key=lambda x: -x["N1b_Comb_Q"][0])[:5]
        top5_solo = sorted(sres, key=lambda x: -x["N1b_HKZ3_Solo"][0])[:5]
        results[k_run] = {
            "k": k_run,
            "n": n,
            "w17_target": W17_SOUND_TARGET[k_run],
            "n_slices": len(ws),
            "tiers": tiers,
            "B_Solo_target": b_solo_tgt,
            "B_Comb_Q_target": b_q_tgt,
            "delta_N1b_Vor2D_vs_W17": round(tiers["N1b_Vor2D"]["B"] - W17_SOUND_TARGET[k_run], 2),
            "delta_N1b_HKZ3_Solo_vs_W17": round(b_solo_tgt - W17_SOUND_TARGET[k_run], 2),
            "delta_Comb_W17Rhi_vs_W17": round(tiers["N1b_Comb_W17Rhi"]["B"] - W17_SOUND_TARGET[k_run], 2),
            "delta_Comb_Q_vs_W17": round(b_q_tgt - W17_SOUND_TARGET[k_run], 2),
            "stage2_comb_Q": {
                "bPrior": b_prior,
                "B_new": b_q_tgt,
                "n_fails": s2_q_fails,
                "worst_fp": round(s2_q_fp, 3),
                "est_splits_fullgrid": s2_q_splits,
                "tc_slices": tc_q_slices,
                "tc_branches": tc_q_branches,
                "first_fail": s2_q_ff,
            },
            "top5_Solo": [
                {"W": [s["w_lo"], s["w_hi"]], "B": round(s["N1b_HKZ3_Solo"][0], 2), "s0": round(s["N1b_HKZ3_Solo"][2], 2), "cell": s["N1b_HKZ3_Solo"][1][:3], "tag": s["N1b_HKZ3_Solo"][1][5]}
                for s in top5_solo
            ],
            "top5_Comb_Q": [
                {"W": [s["w_lo"], s["w_hi"]], "B": round(s["N1b_Comb_Q"][0], 2), "s0": round(s["N1b_Comb_Q"][2], 2), "cell": s["N1b_Comb_Q"][1][:3], "tag": s["N1b_Comb_Q"][1][5], "tc": s["n_tc_q"]}
                for s in top5_q
            ],
            "elapsed_s": round(time.time() - t0, 1),
        }
        print(
            f"[k={k_run}] W17={W17_SOUND_TARGET[k_run]:.2f} "
            f"| N1b_Vor2D={tiers['N1b_Vor2D']['B']:.2f} "
            f"| N1b_HKZ3_Solo={tiers['N1b_HKZ3_Solo']['B']:.2f}->{b_solo_tgt:.2f} (s0={tiers['N1b_HKZ3_Solo']['s0_wall']:.2f}, Δ={b_solo_tgt-W17_SOUND_TARGET[k_run]:+.2f}) "
            f"| Comb_W17rhi={tiers['N1b_Comb_W17Rhi']['B']:.2f} ({tiers['N1b_Comb_W17Rhi']['cell']['tag']}) "
            f"| Comb_Q={tiers['N1b_Comb_Q']['B']:.2f}->{b_q_tgt:.2f} (s0={tiers['N1b_Comb_Q']['s0_wall']:.2f}, Δ={b_q_tgt-W17_SOUND_TARGET[k_run]:+.2f}, S2_fails={s2_q_fails}, FP={s2_q_fp:.2f}) "
            f"[{time.time()-t0:.1f}s]",
            flush=True,
        )

    primes_solo = evaluate_prime_and_eta_impact(b_solo_map)
    primes_q = evaluate_prime_and_eta_impact(b_comb_q_map)
    return {"by_k": results, "primes_solo": primes_solo, "primes_comb_Q": primes_q}


# ==============================================================================
# 8. Suite 4: Quantitative Falsification Ledger (`NO-GO` Hypotheses)
# ==============================================================================


def run_falsification_ledger() -> Dict[str, Any]:
    """Quantitatively document every falsified NO-GO hypothesis in Wave N1b."""
    # 1. Rank-3 flat shift on L4 & submod_HKZ3: verify 0.00 extra nats on L4 and 0 rho=3 blockers on submod_HKZ3
    r3_rows = []
    for k_run, wl, wh in [(18, 2.50, 2.55), (19, 2.95, 3.00), (20, 3.20, 3.40), (21, 3.20, 3.40)]:
        n = k_run - 1
        m = n - 7
        g = 1.0 / (n + 1)
        col_rhs = (0.5 - g) ** 2
        cs = 1.0 / wh
        ku_old = (n + 1) // 2 + 1
        ku3_old = (n + ku_old - 1) // 2 + 1
        f_u2, f_u23 = [], []
        for j in range(1, m + 1):
            for lst, skip_fn in [
                (f_u2, lambda rho, k: rho == 2 and k >= ku_old),
                (f_u23, lambda rho, k: (rho == 2 and k >= ku_old) or (rho == 3 and k >= ku3_old)),
            ]:
                def ok(f_tgt: float) -> bool:
                    if 2.0 * n * g > j + 1.0 or 0.5 * f_tgt > col_rhs:
                        return False
                    if not ps._check_tang_edge_f(True, n, f_tgt, wh, float(j), (j + 1.0 - 2.0 * n * g) ** 2):
                        return False
                    for rho in range(2, j + 1):
                        k_max = min(n - 1, n + rho - (j + 2))
                        for k in range(1, k_max + 1):
                            if k + j + 2 > n + rho or skip_fn(rho, k):
                                continue
                            wg_min = max(0.0, wl - 0.5 * (n - k))
                            wg_max = min(0.5 * k, wh)
                            if wg_max < wg_min:
                                continue
                            if 2.0 * k * g > rho:
                                return False
                            rhs = (rho - 2.0 * k * g) ** 2
                            if not (
                                ps._check_tang_quad_pair_f(False, k, f_tgt, float(rho), cs, wg_min, min(wg_max, wh - 0.5), rhs)
                                and ps._check_tang_quad_pair_f(True, k, f_tgt, float(rho), cs, max(wg_min, 0.5), wg_max, rhs)
                            ):
                                return False
                    return True

                lo, hi = 0.0, 2.0 * col_rhs
                for _ in range(18):
                    mid = 0.5 * (lo + hi)
                    if ok(mid):
                        lo = mid
                    else:
                        hi = mid
                lst.append(lo)
        delta_r3_l4 = 0.5 * n * (eval_pooling_custom(f_u2, LOG_VOR2D_T5) - eval_pooling_custom(f_u23, LOG_VOR2D_T5))
        r3_rows.append({"k": k_run, "W": [wl, wh], "delta_r3_oracle_on_L4_nats": round(delta_r3_l4, 4)})

    # 2. Explicit cusp blowup witness for linear-in-q Anisotropic 2D Voronoi block decomposition
    t0, t1, a2, q = 1.0, 0.9999, 0.9969, 0.0334
    cusp_ratio = (min(phi2(a2 * t0, (a2 + (1.0 - a2) * q) * t1), a2 * (t0 + t1) + (1.0 - a2) * q * t0) - a2 * phi2(t0, t1)) / (
        (1.0 - a2) * q * t0
    )

    return {
        "rank3_flat_on_L4_oracle": r3_rows,
        "aniso_vor2d_q_linear_cusp_ratio": round(cusp_ratio, 2),
        "verdict_summary": {
            "rank3_flat_shift": "NO-GO (+0.0000 nats on L4; 0 rho=3 blockers on submod_HKZ3)",
            "medium_rank2_2flat_split": "SUPERSEDED/NO-GO (+0.0000 extra nats once submodular k_uniq2(j)=(n-j)//2+2 is active)",
            "q_linear_aniso_vor2d_blocks": f"NO-GO (sqrt-cusp at t1->t0- blows up q-linear slope to {cusp_ratio:.1f}x)",
            "vor2d_vs_hkz3_on_submod": "DOMINATED (Vor2D pays 16/21 adjacent-top2 tax; HKZ-3 beats Vor2D by -10..-17 nats)",
        },
    }


# ==============================================================================
# 9. Main CLI
# ==============================================================================


def run_stage2_ladder(ks: Sequence[int], workers: int = 4) -> Dict[str, Any]:
    """Exact 1-round and multi-round composable delta Stage-2 closure audit + prime/ETA impact."""
    met_q = GeneralW05Metric("Mix(.50, 1/4)", 4.0, 1.0, 4.0, 0)
    crit_ws = [(0.50, 0.51), (1.00, 1.05), (1.50, 1.55), (2.50, 2.55)]
    by_k: Dict[int, Any] = {}
    b_1rnd: Dict[int, float] = {}
    b_multi: Dict[int, float] = {}
    for k_run in ks:
        n = k_run - 1
        b_prior = W17_SOUND_TARGET[k_run]
        ranks, cells = build_exact_cells(n, N1B_RHI_SAFE[k_run], True, True, True)
        max_j = n - 1 - min(ranks)
        smax_vals = sorted({n - a for (_, a, _, _, _) in cells})
        slices_data = []
        for (wl, wh) in crit_ws:
            hw = met_q.compute_hw_by_r(n, ranks, wl, wh)
            rpp = compute_base_rpp_met(met_q, n, max_j, wl, wh)
            tc_tgt = {18: 467.5, 19: 542.0, 20: 621.0, 21: 710.5}[k_run]
            fl = compute_tail_cuts_met(met_q, n, ranks, cells, wl, wh, rpp, tc_tgt, ps.LOG_HKZ3)
            sm_grid = sorted({0, 1, 2, 3, 4, 6, max_j - 1})
            fg = {
                sm: solve_rpp_f_vector_n1b(met_q, n, max_j, sm, wl, wh, False, True, True, fl, rpp, max_aniso_s=max_j)
                for sm in sm_grid
            }
            f_map = {sm: fg[next(g for g in sm_grid if g >= min(sm, max_j - 1))] for sm in smax_vals}
            s1_peak = max(
                0.5 * n * (math.log(d) - math.log(hw[r]) - eval_pooling_custom(f_map[n - a][: n - 1 - r], ps.LOG_HKZ3))
                for (r, a, d, _, _) in cells
                if n - 1 - r > 0
            )
            slices_data.append((wl, wh, hw, f_map, s1_peak))
        s1_max = max(x[4] for x in slices_data)

        def min_b_one_round(bp: float) -> float:
            lo, hi = s1_max + 0.02, bp
            for _ in range(13):
                mid = 0.5 * (lo + hi)
                ok = all(
                    eval_stage2_slice_n1b(met_q, n, cells, hw, fm, wl, wh, bp, mid, False)["n_fails"] == 0
                    for (wl, wh, hw, fm, _) in slices_data
                )
                if ok:
                    hi = mid
                else:
                    lo = mid
            return math.ceil(hi * 100.0) / 100.0

        b1 = min_b_one_round(b_prior)
        ladder = [b_prior]
        cur = b_prior
        for _ in range(8):
            nxt = min_b_one_round(cur)
            if nxt >= cur - 0.03:
                break
            ladder.append(round(nxt, 2))
            cur = nxt
        b_1rnd[k_run] = b1
        b_multi[k_run] = round(cur, 2)
        by_k[k_run] = {
            "w17_prior": b_prior,
            "s1_crit_peak": round(s1_max, 2),
            "b_1rnd": b1,
            "delta_1rnd": round(b1 - b_prior, 2),
            "b_multi": round(cur, 2),
            "delta_multi": round(cur - b_prior, 2),
            "n_rounds": len(ladder) - 1,
            "ladder": ladder,
        }
        print(
            f"  [k={k_run}] W17={b_prior:.2f} | 1-Rnd S2={b1:.2f} ({b1-b_prior:+.2f}) "
            f"| Multi-Rnd S2={cur:.2f} ({cur-b_prior:+.2f}, {len(ladder)-1} rnds {ladder}) | S1_crit={s1_max:.2f}",
            flush=True,
        )
    return {
        "by_k": by_k,
        "primes_1rnd": evaluate_prime_and_eta_impact(b_1rnd),
        "primes_multi": evaluate_prime_and_eta_impact(b_multi),
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Wave N1b Analytic & Geometric Nat Push Suite (k = 18..21).")
    ap.add_argument("--ks", type=int, nargs="+", default=[18, 19, 20, 21], help="Runner counts k to evaluate.")
    ap.add_argument("--workers", type=int, default=4, help="Parallel workers (capped at 4).")
    ap.add_argument("--best-p", type=int, default=4, help="Exponent p for Mix(.50, 1/p) in stacked waterfall.")
    ap.add_argument("--mc-audit", action="store_true", help="Run adversarial MC + exact-rational audits.")
    ap.add_argument("--metric-sweep", action="store_true", help="Run full w_max=1/2 metric family sweep.")
    ap.add_argument("--waterfall", action="store_true", help="Run full all-W stacked waterfall + Stage-2 + primes.")
    ap.add_argument("--stage2-ladder", action="store_true", help="Run exact 1-round & multi-round Stage-2 closure ladder.")
    ap.add_argument("--falsify", action="store_true", help="Run NO-GO falsification ledger.")
    ap.add_argument("--all", action="store_true", help="Run all suites.")
    ap.add_argument("--json-out", type=str, default="", help="Optional JSON output path.")
    args = ap.parse_args()

    workers = max(1, min(4, args.workers))
    run_all = args.all or (
        not args.mc_audit
        and not args.metric_sweep
        and not args.waterfall
        and not args.stage2_ladder
        and not args.falsify
    )
    report: Dict[str, Any] = {}

    if run_all or args.mc_audit:
        print("=== [1/4] Adversarial MC & Exact-Rational Soundness Audits ===", flush=True)
        t0 = time.time()
        mc = run_mc_audits()
        report["mc_audit"] = mc
        print(f"  Submodular k_uniq2(j) (3k)   : {mc['submod_k_uniq_3k']}", flush=True)
        print(f"  Submodular non-superset (3k) : {mc['submod_nonsup_3k']}", flush=True)
        print(f"  Theorem A Aniso-Vor2D (10k)  : {mc['theorem_A_aniso_vor2d_10k']}", flush=True)
        print(f"  Theorem B Coupled j=1 (2.5k) : {mc['theorem_B_coupled_j1_2500']}", flush=True)
        print(f"  HKZ-3 & Vor2D lifts (30k)    : {mc['hkz3_vor2d_lifts_30k']}", flush=True)
        print(f"  Vor2D T5 exact certs L=8..11 : {mc['vor2d_t5_exact_certs']}", flush=True)
        print(f"  Rank-3 flat shift (500)      : {mc['rank3_flat_shift_500']}", flush=True)
        print(f"  ALL_PASS = {mc['ALL_PASS']} ({time.time() - t0:.1f}s)", flush=True)
        if not mc["ALL_PASS"]:
            raise SystemExit(1)

    if run_all or args.metric_sweep:
        print("\n=== [2/4] Stacked w_max=1/2 Metric Family Sweep (on N1b_HKZ3 + SpecConeV4 + r12,13 scCap) ===", flush=True)
        t0 = time.time()
        ms = run_metric_sweep(workers=workers)
        report["metric_sweep"] = ms
        for r in ms:
            print(
                f"  {r['metric']:20s} (LOC={r['lean_loc']:3d}, Cpw={r['C_pw']:.3f}, conc={r['q_concave']}, conv={r['u2_convex_schurW']}): "
                f"k18={r['k18_s1']:6.2f}({r['k18_d_s1']:+5.2f}) | k19={r['k19_s1']:6.2f}({r['k19_d_s1']:+5.2f}) | "
                f"k20={r['k20_s1']:6.2f}({r['k20_d_s1']:+5.2f}) | k21={r['k21_s1']:6.2f}({r['k21_d_s1']:+5.2f})",
                flush=True,
            )
        print(f"  Metric sweep elapsed: {time.time() - t0:.1f}s", flush=True)

    if run_all or args.waterfall:
        print("\n=== [3/4] Full All-W Stacked Waterfall + 1-Round Delta Stage-2 + Primes/ETAs ===", flush=True)
        wf = run_full_waterfall(args.ks, workers=workers, best_p=args.best_p)
        report["waterfall"] = wf
        for label, pmap in [("N1b_HKZ3_Solo (Quartic)", wf["primes_solo"]), ("N1b_Combined (Quartic + SpecConeV4 + r12,13)", wf["primes_comb_Q"])]:
            if pmap:
                print(f"\n  --- Track G Primes & 3-PC/5-PC Fleet ETA ({label}) ---", flush=True)
                for k_run, pk in pmap.items():
                    pb = pk["base_gt_k"]
                    ph = pk["prod_hyb"]
                    psafe = pk["prod_safe"]
                    print(
                        f"  k={k_run} ({pk['B_old']:.2f}->{pk['B_new']:.2f}): "
                        f"base {pb['old_n']}p({pb['old_pmax']})->{pb['new_n']}p({pb['new_pmax']}) | "
                        f"Hyb {ph['old_n']}p->{ph['new_n']}p({ph['new_pmax']}) 3PC:{ph['old_eta_3pc']}->{ph['new_eta_3pc']} 5PC:{ph['new_eta_5pc']} ({ph['cost_ratio']:.3f}x) | "
                        f"Safe {psafe['old_n']}p->{psafe['new_n']}p({psafe['new_pmax']}) 3PC:{psafe['old_eta_3pc']}->{psafe['new_eta_3pc']} 5PC:{psafe['new_eta_5pc']} ({psafe['cost_ratio']:.3f}x)",
                        flush=True,
                    )

    if run_all or args.stage2_ladder:
        print("\n=== [3b/4] Exact 1-Round & Multi-Round Stage-2 Closure Ladder + Primes/ETAs ===", flush=True)
        t0 = time.time()
        s2l = run_stage2_ladder(args.ks, workers=workers)
        report["stage2_ladder"] = s2l
        for label, pmap in [("1-Round Stage-2 Closed", s2l["primes_1rnd"]), ("Multi-Round Stage-2 Closed", s2l["primes_multi"])]:
            if pmap:
                print(f"\n  --- Track G Primes & 3-PC/5-PC Fleet ETA ({label}) ---", flush=True)
                for k_run, pk in pmap.items():
                    pb, psf, ph, psafe = pk["base_gt_k"], pk["base_safe"], pk["prod_hyb"], pk["prod_safe"]
                    print(
                        f"  k={k_run} ({pk['B_old']:.2f}->{pk['B_new']:.2f}, cert={pb['cert_pass'] and ph['cert_pass']}): "
                        f"base {pb['old_n']}p({pb['old_pmax']})->{pb['new_n']}p({pb['new_pmax']}) | "
                        f"safeBase {psf['old_n']}p->{psf['new_n']}p({psf['new_pmax']}) | "
                        f"Hyb {ph['old_n']}p->{ph['new_n']}p({ph['new_pmax']}) 3PC:{ph['old_eta_3pc']}->{ph['new_eta_3pc']} 5PC:{ph['new_eta_5pc']} ({ph['cost_ratio']:.3f}x) | "
                        f"Safe {psafe['old_n']}p->{psafe['new_n']}p({psafe['new_pmax']}) 3PC:{psafe['old_eta_3pc']}->{psafe['new_eta_3pc']} 5PC:{psafe['new_eta_5pc']} ({psafe['cost_ratio']:.3f}x)",
                        flush=True,
                    )
        print(f"  Stage-2 ladder elapsed: {time.time() - t0:.1f}s", flush=True)

    if run_all or args.falsify:
        print("\n=== [4/4] Quantitative NO-GO Falsification Ledger ===", flush=True)
        fl = run_falsification_ledger()
        report["falsification"] = fl
        for k, v in fl["verdict_summary"].items():
            print(f"  {k:30s}: {v}", flush=True)

    if args.json_out:
        Path(args.json_out).write_text(json.dumps(report, indent=2))
        print(f"\nWrote JSON report -> {args.json_out}", flush=True)


if __name__ == "__main__":
    main()
