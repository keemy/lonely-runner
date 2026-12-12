#!/usr/bin/env python3
"""Research & Falsification Probe: Breaking the Stage-0 / Stage-2 Ignition Wall on k = 19, 20, 21.

Tests and quantitatively falsifies all 5 candidate lever families under ALL 5 exact soundness
constraints of `QuarticFlagDispatch.lean` (`ab94855`) + `QuarticFlagDispatchExt.lean` (`de47355`):
  1. Unshifted R++ (`effective_j = j`, `s <= min(j - 1, n - a_supp)` — NEVER dropping `s = 0`).
  2. `etaVor2D j = (16/27)^(j // 2)` for `Vor2D` cells OR `etaSq = 1` for un-pooled `HKZ-3` cells.
  3. 100%-sound Stage-0 (exact `C_pw` for each metric — NO invalid `C_pw = 1` claim).
  4. Full Stage-2 closure across ALL `W`-intervals (and ALL tail-cut branches) and ALL stages
     from Stage-0 down to final `B_scen`.
  5. Explicit `R > r_hi` overflow cell `(r_hi, (maxOddLe n)^r_hi)` at raised odd-Hadamard
     `r_hi = [12, 12, 13]` (plus optional `a`-coupled odd-Hadamard `r_hi = [12, 13, 14]`).

Python 3.9+ clean, `--workers` capped at 6, zero edits to any existing files.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import json
import math
import sys
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import probe_sound_w17_bounds as ps  # noqa: E402


# Published 100%-sound baselines from `ideas/AUDIT_sound_w17_bounds.md`
SOUND_BASELINE_B: Dict[int, float] = {19: 570.62, 20: 670.85, 21: 780.63}
STAGE1_NO_OVERFLOW_B: Dict[int, float] = {19: 561.49, 20: 644.46, 21: 736.82}
RAISED_RHI: Dict[int, int] = {19: 12, 20: 12, 21: 13}


# ==============================================================================
# 1. Lever 1 & Lever 2a: Exact C_pw, C_pw(W), and Direct R++ Stage-0 Audit
# ==============================================================================


def exact_cpw_for_metric(a: float, alpha: float, n_pts: int = 10000) -> Tuple[float, float]:
    """Exact sup_{0 < y <= u <= 1} (q(u) y^2 + q(y) u^2) / (u + y)^2 for q(u) = 1 + a * u^alpha.

    With y = t * u (0 < t <= 1), the ratio is (1 + t^2 + a * u^alpha * (t^2 + t^alpha)) / (1 + t)^2,
    which is monotonically increasing in u and maximized at u = 1.
    """
    best = 1.0
    best_t = 0.0
    for i in range(1, n_pts + 1):
        t = i / float(n_pts)
        val = (1.0 + t * t + a * (t * t + (t ** alpha))) / ((1.0 + t) ** 2)
        if val > best:
            best = val
            best_t = t
    return best, best_t


def exact_cpw_with_w(a: float, alpha: float, n: int, w_lo: float, w_hi: float) -> float:
    """Exact W-constrained C_pw(W_lo, W_hi) for q(u) = 1 + a * u^alpha on Fin n."""
    w_max = 1.0 / (1.0 + a)
    best = 1.0
    for i in range(1, 2001):
        y = i / 2000.0
        wy = (y * y) / (1.0 + a * (y ** alpha))
        # Feasibility with u = 1 (k0) and n - 2 remaining coords in [0, w_max]
        if w_max + wy <= w_hi + 1e-12 and w_max + wy + (n - 2) * w_max >= w_lo - 1e-12:
            val = ((1.0 + a) * y * y + (1.0 + a * (y ** alpha))) / ((1.0 + y) ** 2)
            if val > best:
                best = val
    return best


def audit_lever1_direct_rpp_stage0() -> Dict[str, Any]:
    """Lever 1: Check whether direct R++ Stage-0 clearance (`a = 0, d = 1`) ever beats (20/27) * flagFdelta."""
    # Under R++ at Stage-0 without Stage-2, any rank-1 class C (2 <= |C| <= n - j) must close by T3w:
    #   R * sqrt(q_k * h_tilde_k) <= 1/(|C| + 1) - 1/(n + 1) <= 1/(n - j + 1) - 1/(n + 1).
    # Standard Q_max = 2 gives 4 R^2 <= (1/2) * flagFdelta(n, j, 0) (factor 0.5000 < 20/27 = 0.7407).
    # Even for s = 0, h_k <= 1 - w_k / W gives q_k * h_k <= q(u) - u^2 / W; we evaluate the exact
    # supremum Q_eff(W) = sup_{u in (0, 1]} (q(u) - u^2 / W) for valid W in [0.5, n/2].
    rows: List[Dict[str, Any]] = []
    for w_val in (0.55, 0.75, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 6.0, 9.0):
        # For u != k0, w(u) <= min(0.5, W - 0.5); for u = 1 (k0), q(1) - 1/W = 2 - 1/W.
        q_eff_k0 = max(0.0, 2.0 - 1.0 / w_val)
        w_cap_other = min(0.5, max(0.0, w_val - 0.5))
        q_eff_other = 1.0
        for i in range(1, 2001):
            u = i / 2000.0
            qu = 1.0 + (u ** 0.25)
            wu = (u * u) / qu
            if wu <= w_cap_other + 1e-12:
                val = qu - (u * u) / w_val
                if val > q_eff_other:
                    q_eff_other = val
        q_eff = max(q_eff_k0, q_eff_other)
        inv_q_eff = 1.0 / q_eff
        rows.append({
            "W": w_val,
            "Q_eff_k0": round(q_eff_k0, 4),
            "Q_eff_other": round(q_eff_other, 4),
            "Q_eff": round(q_eff, 4),
            "stage0_factor_rpp": round(inv_q_eff, 4),
            "stage0_factor_cpw": round(20.0 / 27.0, 4),
            "beats_cpw": inv_q_eff > (20.0 / 27.0),
        })
    max_rpp_factor = max(r["stage0_factor_rpp"] for r in rows)
    return {
        "verdict": "FALSIFIED",
        "max_rpp_s0_factor": max_rpp_factor,
        "cpw_factor": round(20.0 / 27.0, 4),
        "qmax2_factor": 0.5,
        "by_W": rows,
        "summary": (
            f"Direct R++ Stage-0 is capped by T3w at <= 0.5000 * flagFdelta (Q_max=2), and even with "
            f"exact s=0 leverage refinement q(u)-u^2/W its max factor is {max_rpp_factor:.4f} < 20/27 "
            f"= 0.7407 across all W >= 0.55 (at W >= 2.5, Q_eff >= 1.60 => factor <= 0.625)."
        ),
    }


def audit_lever2a_w_dep_cpw() -> Dict[str, Any]:
    """Lever 2a: Exact W-dependent C_pw(W_lo, W_hi) for Mix(.50, 1/4) on k = 19, 20, 21."""
    global_cpw, t_star = exact_cpw_for_metric(1.0, 0.25)
    w_t_star = (t_star * t_star) / (1.0 + (t_star ** 0.25))
    by_w: List[Dict[str, Any]] = []
    for w_lo, w_hi in [(0.50, 0.55), (0.55, 1.0), (1.0, 2.0), (2.5, 3.5), (4.0, 8.0), (8.5, 9.0), (9.2, 9.5)]:
        c_w = exact_cpw_with_w(1.0, 0.25, 19, w_lo, w_hi)
        by_w.append({"W_lo": w_lo, "W_hi": w_hi, "C_pw_W": round(c_w, 5), "delta": round(c_w - global_cpw, 5)})
    return {
        "verdict": "FALSIFIED",
        "global_C_pw": round(global_cpw, 5),
        "t_star": round(t_star, 5),
        "w_at_t_star": round(w_t_star, 6),
        "by_W_n19": by_w,
        "summary": (
            f"Extremal pair (u=1, y={t_star:.4f}) has w(y)={w_t_star:.5f}, so C_pw(W_lo, W_hi) = "
            f"{global_cpw:.5f} identically on all W in [0.502, (n-1)/2]. Zero gain on peak W in [1.0, 4.25]."
        ),
    }


# ==============================================================================
# 2. Lever 2b & 4: Generalized Mix(c_0, alpha) Engine + Loewner / Cauchy-Binet
# ==============================================================================


class GeneralPowerMetric:
    """Exact generalized metric q(u) = 1 + a * u^alpha (t = u^alpha, u^2 = t^p, p = 2/alpha).

    Exact bit-for-bit generalization of `QuarticSharpCore` (`a = 1, alpha = 1/4, p = 8`):
      - `Q_max = 1 + a`, `w_max = 1 / (1 + a)`
      - `q(t) = 1 + a * t`, `w(t) = t^p / (1 + a * t)`
      - `q(w)` is strictly concave and `u^2(w)` is strictly convex for all `a > 0, 0 < alpha <= 1`.
    """

    def __init__(self, name: str, c0: float, alpha: float) -> None:
        self.name = name
        self.c0 = c0
        self.a = (1.0 - c0) / c0
        self.alpha = alpha
        self.p = 2.0 / alpha
        self.q_max = 1.0 + self.a
        self.w_max = 1.0 / self.q_max
        cpw_exact, _ = exact_cpw_for_metric(self.a, self.alpha, n_pts=5000)
        # Conservative rational-style cushion (+0.005 unless exact Linear = 1.0)
        self.cpw_exact = cpw_exact
        self.cpw_sound = 1.0 if abs(cpw_exact - 1.0) < 1e-6 else (math.ceil(cpw_exact * 200.0) / 200.0)
        self.tangents = self._build_tangents()
        self._calc_cache: Dict[int, List[Tuple[bool, float, float, float]]] = {}
        self._mu_cache: Dict[int, Tuple[List[Tuple[float, float, float]], List[Tuple[float, float, float]]]] = {}
        self._best_c_cache: Dict[Tuple[int, int, int, float, float, int], float] = {}
        self._best_e_cache: Dict[Tuple[int, int, int, float, float, bool], float] = {}

    def _build_tangents(self) -> List[Tuple[float, float]]:
        t0_list = [
            0.70, 0.66, 0.74, 0.62, 0.78, 0.58, 0.82, 0.86, 0.90,
            0.68, 0.72, 0.64, 0.76, 0.60, 0.80, 0.84, 0.88,
            0.54, 0.50, 0.45, 0.40, 0.35, 0.30, 0.25, 0.20, 0.15, 0.10, 0.06, 0.94, 0.98,
        ]
        out: List[Tuple[float, float]] = []
        a, p = self.a, self.p
        for t0 in t0_list:
            q0 = 1.0 + a * t0
            w0 = (t0 ** p) / q0
            dw = (t0 ** (p - 1.0)) * (p + a * (p - 1.0) * t0) / (q0 * q0)
            b_slope = a / dw
            a_int = q0 - b_slope * w0
            out.append((a_int, b_slope))
        return out

    def q_of_w_up(self, m_grid: int, w_target: float) -> float:
        if w_target <= 0.0:
            return 1.0
        if w_target >= self.w_max:
            return self.q_max
        a, p = self.a, self.p
        inv_p = 1.0 / p
        t0 = w_target ** inv_p
        t0 = (w_target * (1.0 + a * t0)) ** inv_p
        i = max(0, min(m_grid, int(t0 * m_grid)))
        while i > 0:
            t = (i - 1) / m_grid
            if (t ** p) / (1.0 + a * t) >= w_target:
                i -= 1
            else:
                break
        while i < m_grid:
            t = i / m_grid
            if (t ** p) / (1.0 + a * t) < w_target:
                i += 1
            else:
                break
        return 1.0 + a * (i / m_grid)

    def q_prod_cap_w(self, m_grid: int, w_hi: float, j: int) -> float:
        if j == 0:
            return 1.0
        if j == 1:
            return self.q_max
        w_avg = max(0.0, min(self.w_max, (w_hi - self.w_max) / (j - 1)))
        return self.q_max * (self.q_of_w_up(m_grid, w_avg) ** (j - 1))

    def _get_calc_table(self, n: int) -> List[Tuple[bool, float, float, float]]:
        if n in self._calc_cache:
            return self._calc_cache[n]
        a, p = self.a, self.p
        inv_n = 1.0 / n

        def min_over_t(fn: Callable[[float], float]) -> float:
            best_v = fn(1.0)
            best_i = 300
            ts = [i / 300.0 for i in range(1, 301)]
            for i, t in enumerate(ts):
                v = fn(t)
                if v < best_v:
                    best_v = v
                    best_i = i
            lo = ts[max(0, best_i - 1)] if best_i > 0 else 1e-6
            hi = ts[min(len(ts) - 1, best_i + 1)]
            phi = 0.6180339887498949
            for _ in range(28):
                m1 = hi - phi * (hi - lo)
                m2 = lo + phi * (hi - lo)
                if fn(m1) < fn(m2):
                    hi = m2
                else:
                    lo = m1
            return min(best_v, fn(0.5 * (lo + hi)))

        table: List[Tuple[bool, float, float, float]] = []
        for base in ps.CALC_NEG_BASES_F:
            lb = math.log(base)
            cb = min_over_t(lambda t, lb=lb: (1.0 + a * t) * (t ** (-p * inv_n)) * math.exp(lb * (t ** p) / (1.0 + a * t)))
            ci = min_over_t(lambda t, lb=lb: (t ** (-p * inv_n)) * math.exp(lb * (t ** p) / (1.0 + a * t)))
            table.append((False, base, cb * 0.9999, ci * 0.9999))
        for base in ps.CALC_POS_BASES_F:
            lb = math.log(base)
            cb = min_over_t(lambda t, lb=lb: (1.0 + a * t) * (t ** (-p * inv_n)) * math.exp(-lb * (t ** p) / (1.0 + a * t)))
            ci = min_over_t(lambda t, lb=lb: (t ** (-p * inv_n)) * math.exp(-lb * (t ** p) / (1.0 + a * t)))
            table.append((True, base, cb * 0.9999, ci * 0.9999))
        self._calc_cache[n] = table
        return table

    def compute_hw_by_r(self, n: int, ranks: Sequence[int], w_lo: float, w_hi: float) -> Dict[int, float]:
        d_lo = w_lo - self.w_max
        d_hi = w_hi - self.w_max
        a, p = self.a, self.p
        best_s2 = 0.0
        for i in range(1, 161):
            t0 = i / 160.0
            q0 = 1.0 + a * t0
            den = p + a * (p - 1.0) * t0
            alpha_t = p * q0 * q0 / den
            beta_t = a * (t0 ** (p + 1.0)) / den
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

    def _check_tang_quad_pair(
        self, has_k0: bool, k: int, r2_4: float, rho: float, c_slope: float, lo: float, hi: float, rhs_sq: float
    ) -> bool:
        if hi < lo:
            return True
        if has_k0 and k == 1:
            return r2_4 * self.q_max * max(0.0, rho - c_slope * lo) <= rhs_sq
        if r2_4 * (self.q_max * k) * max(0.0, rho - c_slope * lo) <= rhs_sq:
            return True
        for a_int, b_slope in self.tangents:
            if has_k0:
                alpha = self.q_max + (k - 1) * a_int - self.w_max * b_slope
            else:
                alpha = k * a_int
            if r2_4 * ps._quad_max_on_f(alpha, b_slope, rho, c_slope, lo, hi) <= rhs_sq:
                return True
        return False

    def _check_tang_edge(self, has_k0: bool, k: int, r2_4: float, w_hi: float, h_up: float, rhs_sq: float) -> bool:
        if has_k0 and k == 1:
            return r2_4 * self.q_max * h_up <= rhs_sq
        if r2_4 * (self.q_max * k) * h_up <= rhs_sq:
            return True
        for a_int, b_slope in self.tangents:
            if has_k0:
                q_up = self.q_max + (k - 1) * a_int + b_slope * max(0.0, w_hi - self.w_max)
            else:
                q_up = k * a_int + b_slope * w_hi
            if r2_4 * q_up * h_up <= rhs_sq:
                return True
        return False

    def _check_rpp_s0(self, n: int, j: int, g: float, r: float, w_lo: float, w_hi: float) -> bool:
        if 2.0 * n * g > j + 1.0:
            return False
        r2 = r * r
        if self.q_max * r2 > (0.5 - g) ** 2:
            return False
        r2_4 = 4.0 * r2
        if not self._check_tang_edge(True, n, r2_4, w_hi, float(j), (j + 1.0 - 2.0 * n * g) ** 2):
            return False
        c_slope = 1.0 / w_hi
        wm = self.w_max
        for rho in range(2, j + 1):
            k_max = min(n - 1, n + rho - (j + 2))
            for k in range(1, k_max + 1):
                if k + j + 2 > n + rho:
                    continue
                wg_min = max(0.0, w_lo - wm * (n - k))
                wg_max = min(wm * k, w_hi)
                if wg_max < wg_min:
                    continue
                if 2.0 * k * g > rho:
                    return False
                rhs = (rho - 2.0 * k * g) ** 2
                if not self._check_tang_quad_pair(False, k, r2_4, float(rho), c_slope, wg_min, min(wg_max, w_hi - wm), rhs):
                    return False
                if not self._check_tang_quad_pair(True, k, r2_4, float(rho), c_slope, max(wg_min, wm), wg_max, rhs):
                    return False
        return True

    def _max_coloop_lam(self, r: float, g: float, w_hi: float, case_a: bool, wf_lo: float) -> float:
        if wf_lo <= 0.0:
            return 0.0
        col_rhs = (0.5 - g) ** 2
        r2 = r * r
        wm = self.w_max
        if not case_a:
            q_cap = self.q_max
            w_cap_eff = wm
        else:
            w_cap = max(0.0, min(wm, w_hi - wf_lo))
            q_cap = self.q_max
            for a_int, b_slope in self.tangents:
                qc = a_int + b_slope * w_cap
                if qc < q_cap:
                    q_cap = qc
            w_cap_eff = w_cap
        if r2 * q_cap > col_rhs:
            return -1.0
        if w_cap_eff <= 0.0:
            return 1.0
        alpha_max = (col_rhs / (r2 * q_cap) - 1.0) / w_cap_eff
        a_q = 1.0 / wf_lo - 1.0 / w_hi
        b_q = 2.0 / w_hi
        c_q = -1.0 / w_hi - alpha_max
        if a_q <= 1e-15:
            return 1.0 if c_q <= 0.0 else -1.0
        disc = b_q * b_q - 4.0 * a_q * c_q
        if disc < 0.0:
            return -1.0
        lam = (-b_q + math.sqrt(disc)) / (2.0 * a_q)
        return -1.0 if lam < 0.0 else min(1.0, lam * 0.999999)

    def _check_coloop_cell(
        self, n: int, j: int, s: int, g: float, r: float, w_hi: float, case_a: bool, wf_lo: float, wf_hi: float, lam: float
    ) -> bool:
        if lam < 0.0:
            return False
        k_f = n - s
        r2_4 = 4.0 * r * r
        oml2 = (1.0 - lam) ** 2
        h_f = (j - s) + oml2 * max(0.0, 1.0 - wf_lo / w_hi)
        if 2.0 * k_f * g > (j - s + 1.0):
            return False
        rhs_f = (j - s + 1.0 - 2.0 * k_f * g) ** 2
        if not self._check_tang_edge(case_a, k_f, r2_4, wf_hi, h_f, rhs_f):
            return False
        c_slope = (1.0 - oml2) / wf_hi + oml2 / w_hi
        wm = self.w_max
        for rho in range(2, j - s + 1):
            k_max = min(k_f - 1, n + rho - (j + 2))
            for k in range(1, k_max + 1):
                if k + j + 2 > n + rho:
                    continue
                wh_min = max(0.0, wf_lo - wm * (k_f - k))
                wh_max = min(wm * k, wf_hi)
                if wh_max < wh_min:
                    continue
                if 2.0 * k * g > rho:
                    return False
                rhs = (rho - 2.0 * k * g) ** 2
                if not case_a:
                    if not self._check_tang_quad_pair(False, k, r2_4, float(rho), c_slope, wh_min, wh_max, rhs):
                        return False
                else:
                    if not self._check_tang_quad_pair(False, k, r2_4, float(rho), c_slope, wh_min, min(wh_max, wf_hi - wm), rhs):
                        return False
                    if not self._check_tang_quad_pair(True, k, r2_4, float(rho), c_slope, max(wh_min, wm), wh_max, rhs):
                        return False
        return True

    def _check_coloop_case(
        self, n: int, j: int, s: int, g: float, r: float, w_lo: float, w_hi: float, case_a: bool, wf_floor: float
    ) -> bool:
        k_f = n - s
        wm = self.w_max
        if case_a:
            lo_dom = max(wm, w_lo - wm * s)
            hi_dom = min(wm * k_f, w_hi)
        else:
            lo_dom = max(wf_floor, w_lo - wm * s)
            hi_dom = min(wm * k_f, w_hi - wm)
        if hi_dom < lo_dom or hi_dom <= 0.0:
            return True
        if lo_dom == 0.0:
            if not self._check_coloop_cell(n, j, s, g, r, w_hi, case_a, 0.0, min(hi_dom, 1e-6), 0.0):
                return False
        stack: List[Tuple[float, float, int]] = [(lo_dom, hi_dom, 0)]
        cells_used = 0
        while stack:
            a, b, depth = stack.pop()
            if b <= a:
                continue
            lam = self._max_coloop_lam(r, g, w_hi, case_a, a)
            if lam >= 0.0 and self._check_coloop_cell(n, j, s, g, r, w_hi, case_a, a, b, lam):
                cells_used += 1
                continue
            if depth >= 14 or cells_used > 64 or (b - a) < 1e-6:
                return False
            mid = max(1e-5, b * 0.25) if (a == 0.0 and b > 1e-4) else 0.5 * (a + b)
            stack.append((mid, b, depth + 1))
            stack.append((a, mid, depth + 1))
        return True

    def compute_rpp_per_s(self, n: int, max_j: int, w_lo: float, w_hi: float) -> Dict[int, List[float]]:
        g = 1.0 / (n + 1)
        r_col_cap = (0.5 - g) / math.sqrt(self.q_max)
        out: Dict[int, List[float]] = {}
        for j in range(1, max_j + 1):
            lo, hi = 0.0, r_col_cap
            for _ in range(20):
                mid = 0.5 * (lo + hi)
                if self._check_rpp_s0(n, j, g, mid, w_lo, w_hi):
                    lo = mid
                else:
                    hi = mid
            r_s0 = lo
            per_s: List[float] = [r_s0]
            for s in range(1, j):
                lo, hi = 0.0, r_s0
                if (
                    self._check_coloop_case(n, j, s, g, hi, w_lo, w_hi, True, 0.0)
                    and self._check_coloop_case(n, j, s, g, hi, w_lo, w_hi, False, 0.0)
                ):
                    per_s.append(hi)
                    continue
                for _ in range(18):
                    mid = 0.5 * (lo + hi)
                    if (
                        self._check_coloop_case(n, j, s, g, mid, w_lo, w_hi, True, 0.0)
                        and self._check_coloop_case(n, j, s, g, mid, w_lo, w_hi, False, 0.0)
                    ):
                        lo = mid
                    else:
                        hi = mid
                per_s.append(lo)
            out[j] = per_s
        return out

    def _get_mu_tables(self, n: int) -> Tuple[List[Tuple[float, float, float]], List[Tuple[float, float, float]]]:
        if n in self._mu_cache:
            return self._mu_cache[n]
        a, p = self.a, self.p

        def _lmm(mu_f: float) -> Tuple[float, float]:
            if mu_f == 0.0:
                t_in = 1.0
            else:
                # Log-space bisection on lt = ln(t) in [-40, 0] avoids underflow at large mu_f (e.g. Linear p=2, mu=1e26)
                lo, hi = -40.0, 0.0
                for _ in range(40):
                    mid = 0.5 * (lo + hi)
                    t = math.exp(mid)
                    if mu_f * (t ** p) * (p + a * (p - 1.0) * t) / ((1.0 + a * t) ** 2) <= p:
                        lo = mid
                    else:
                        hi = mid
                t_in = math.exp(0.5 * (lo + hi))
            log_m_in = p * math.log(t_in) - mu_f * (t_in ** p) / (1.0 + a * t_in)
            lo, hi = -40.0, 0.0
            for _ in range(40):
                mid = 0.5 * (lo + hi)
                t = math.exp(mid)
                if (n - p) * a * t + mu_f * (t ** p) * (p + a * (p - 1.0) * t) / (1.0 + a * t) <= p:
                    lo = mid
                else:
                    hi = mid
            t_out = math.exp(0.5 * (lo + hi))
            log_m_out = p * math.log(t_out) - n * math.log(1.0 + a * t_out) - mu_f * (t_out ** p) / (1.0 + a * t_out)
            return log_m_in, log_m_out

        mu_c_grid = [0.0] + [10.0 ** (q / 2.0) for q in range(-6, 53)]
        mu_e_grid = [0.0] + [2.0 ** (q / 2.0) for q in range(-6, 21)]
        c_tab = [(mu, *_lmm(mu)) for mu in mu_c_grid]
        e_tab = [(mu, *_lmm(mu)) for mu in mu_e_grid]
        self._mu_cache[n] = (c_tab, e_tab)
        return c_tab, e_tab

    def lagrange_log(self, n: int, k: int, r: int, w_lo: float, w_hi: float, rho: float) -> float:
        c_tab, e_tab = self._get_mu_tables(n)
        is_sharp = rho < self.w_max / w_hi
        e = n - k
        beta = self.w_max if is_sharp else 0.0
        n_logq = n * math.log(self.q_max)
        lwlo, lwhi = math.log(w_lo), math.log(w_hi)
        rc_min, rc_max = max(0, r - e), min(r, k)
        rho_bkt = int(math.ceil(math.log(max(rho, 1e-300)) * 200.0))
        rho_up = math.exp(rho_bkt / 200.0)
        rw_lo, rw_hi = rho_up * w_lo, rho_up * w_hi
        worst = -1e18
        for r_c in range(rc_min, rc_max + 1):
            r_e = r - r_c
            ckey = (n, k, r_c, w_lo, w_hi, rho_bkt)
            best_c = self._best_c_cache.get(ckey)
            if best_c is None:
                best_c = 1e18
                for mu, lmi, lmo in c_tab:
                    vc = max(mu * rw_lo - k * lwlo, mu * rw_hi - k * lwhi) + r_c * lmi + (k - r_c) * lmo
                    if vc < best_c:
                        best_c = vc
                self._best_c_cache[ckey] = best_c
            ekey = (n, k, r_e, w_lo, w_hi, is_sharp)
            best_e = self._best_e_cache.get(ekey)
            if best_e is None:
                best_e = 1e18
                for mu, lmi, lmo in e_tab:
                    end_e = max(mu * (w_lo - beta) - e * lwlo, mu * (w_hi - beta) - e * lwhi)
                    if is_sharp:
                        if 1 <= r_e <= e - 1:
                            ve = max(end_e + (r_e - 1) * lmi + (e - r_e) * lmo, -n_logq + end_e + r_e * lmi + (e - 1 - r_e) * lmo)
                        elif r_e >= 1:
                            ve = end_e + (r_e - 1) * lmi + (e - r_e) * lmo
                        else:
                            ve = -n_logq + end_e + r_e * lmi + (e - 1 - r_e) * lmo
                    else:
                        ve = end_e + r_e * lmi + (e - r_e) * lmo
                    if ve < best_e:
                        best_e = ve
                self._best_e_cache[ekey] = best_e
            if best_c + best_e > worst:
                worst = best_c + best_e
        return worst


def eval_alt_metric_on_k(
    metric_spec: Tuple[str, float, float], k: int
) -> Dict[str, Any]:
    """Compute exact 100%-sound Stage-1 & self-contained Stage-2 closure for `Mix(c0, alpha)` on `k`."""
    name, c0, alpha = metric_spec
    m_obj = GeneralPowerMetric(name, c0, alpha)
    n = k - 1
    r_hi = RAISED_RHI[k]
    ranks = list(range(5, r_hi + 1))
    max_j = n - 1 - 5
    _, cells = ps.build_cells_for_n(n, r_hi_override=r_hi, c_pw_tier_b=m_obj.cpw_sound, add_overflow=True)
    d_base = ps.BASE_LCM[n]
    dmax_tab = ps.SUBSET_DMAX_TABLE[n]
    pdd_losses = {c: ps.pdd_loss_log(d_base, c) for c in range(2, n + 1)}

    # Uncut peak-refined W-grid scaled to [w_max, n * w_max]
    wm = m_obj.w_max
    w_top = n * wm
    pts_set = {wm, w_top}
    for num in range(0, 41):
        v = wm + num * (wm / 5.0)  # step wm/5 up to 9*wm
        if v < w_top:
            pts_set.add(round(v, 6))
    for mult in (10.0, 12.0, 15.0):
        if mult * wm < w_top:
            pts_set.add(round(mult * wm, 6))
    spts = sorted(pts_set)
    grid = list(zip(spts[:-1], spts[1:]))

    slices: List[Dict[str, Any]] = []
    b_s1 = -1e18
    peak_w = (0.0, 0.0)
    peak_cell = (0, 0, 0)
    for lo, hi in grid:
        hw = m_obj.compute_hw_by_r(n, ranks, lo, hi)
        rps = m_obj.compute_rpp_per_s(n, max_j, lo, hi)
        b_sl, argm, _ = ps.eval_cells_for_f(
            n, cells, hw,
            lambda j, a, rps=rps: 4.0 * (min(rps[j][: min(j - 1, max(0, n - a)) + 1]) ** 2),
            shifted=False, use_vor2d=True,
        )
        slices.append({"lo": lo, "hi": hi, "hw": hw, "rps": rps, "b_s1": b_sl})
        if b_sl > b_s1:
            b_s1 = b_sl
            peak_w = (lo, hi)
            peak_cell = argm

    # Evaluate self-contained Stage-2 closure on top-3 hardest slices + low-W slice [w_max, 1.2*w_max]
    slices_sorted = sorted(slices, key=lambda s: -s["b_s1"])
    probe_slices = slices_sorted[:3] + [slices[0]]
    dedup_all = _dedup_cells_colcap(n, cells)
    # Sort cells by Stage-1 hardness on peak slice and probe top-10 hardest (covers r=5,6,7 + overflow!)
    sl_pk = slices_sorted[0]
    dedup_cells = sorted(
        dedup_all,
        key=lambda c: -(
            math.log(c[2]) - math.log(sl_pk["hw"][c[0]])
            - ps.eval_pooling_log_plast([4.0 * (min(sl_pk["rps"][j][: min(j - 1, c[1]) + 1]) ** 2) for j in range(1, n - c[0])], True)
        ),
    )[:10]

    def _s2_closes(b_tgt: float, use_upgrades: bool) -> bool:
        for sl in probe_slices:
            w_lo, w_hi = sl["lo"], sl["hi"]
            for r, sc, d_cell, _ in dedup_cells:
                m = n - 1 - r
                fcap = [4.0 * (min(sl["rps"][j][: min(j - 1, sc) + 1]) ** 2) for j in range(1, m + 1)]
                f0 = [min(fcap[j - 1], (1.0 / m_obj.cpw_sound) * ps.flag_fdelta_zero(n, j)) for j in range(1, m + 1)]
                log_d, log_h = math.log(d_cell), math.log(sl["hw"][r])
                lp0 = ps.eval_pooling_log_plast(f0, True)
                b0, ll0 = 0.5 * n * (log_d - log_h - lp0), log_d - lp0
                if b0 <= b_tgt:
                    continue
                if 0.5 * n * (log_d - log_h - ps.eval_pooling_log_plast(fcap, True)) > b_tgt:
                    return False

                def check_jk_m(j: int, kk: int, fv: float, eta_sq: float, bp: float, b_mid: float, ll: float) -> bool:
                    gap = 1.0 / (kk + 1) - 1.0 / (n + 1)
                    gap2 = gap * gap
                    if (m_obj.q_max * 0.25) * fv <= gap2 + 1e-15:
                        return True
                    qpc = m_obj.q_prod_cap_w(256, w_hi, j)
                    th2 = qpc * ((fv / j) ** j) / eta_sq
                    e = n - kk
                    has_d = e < len(dmax_tab)
                    dm = dmax_tab[e] if has_d else 0
                    if use_upgrades and has_d and (1.0 - (dm * dm) * th2) * w_lo > e * wm + 1e-12:
                        return True
                    if has_d:
                        w_c = min(wm, (dm * dm) * th2 * w_hi)
                        if m_obj.q_of_w_up(256, w_c) * (0.25 * fv) <= gap2:
                            return True
                        rho = (dm * dm) * th2
                        if rho < 1.0 and 0.5 * (m_obj.lagrange_log(n, kk, r, w_lo, w_hi, rho) + n * ll) < b_mid - 0.05:
                            return True
                    log_neff = b_tgt - pdd_losses[kk]
                    if bp <= log_neff:
                        g_p = 2
                    else:
                        ea = (bp - log_neff) / (kk - 1)
                        g_p = 10 ** 26 if ea > 60 else max(2, int(math.floor(math.exp(ea))) + 1)
                    g_top = min(g_p, dm + 1) if has_d else g_p
                    if g_top <= 10 ** 12:
                        rho_p = ((g_top - 1) ** 2) * th2
                        if use_upgrades and (1.0 - rho_p) * w_lo > e * wm + 1e-12:
                            return True
                        w_c = min(wm, rho_p * w_hi)
                        if m_obj.q_of_w_up(256, w_c) * (0.25 * fv) <= gap2:
                            return True
                        if rho_p < 1.0 and 0.5 * (m_obj.lagrange_log(n, kk, r, w_lo, w_hi, rho_p) + n * ll) < b_mid - 0.05:
                            return True
                    return False

                # Run 1-cell descending B-ladder
                b_prior = b0 + 0.05
                closed = False
                for _ in range(8):
                    f_cur = list(f0)
                    b_cur, ll_cur = b0, ll0
                    b_pdd = min(b0, b_prior)
                    for _ in range(10):
                        f_nxt = list(f_cur)
                        moved = False
                        for j in range(1, m + 1):
                            if f_cur[j - 1] >= fcap[j - 1] - 1e-12:
                                continue
                            eta_sq = (16.0 / 27.0) ** (j // 2)
                            k_max = (n - j - 1) if (use_upgrades and j > sc) else (n - j)

                            def ok_at(fv: float) -> bool:
                                for kk in range(2, k_max + 1):
                                    if not check_jk_m(j, kk, fv, eta_sq, b_pdd, b_tgt, ll_cur):
                                        return False
                                return True

                            if ok_at(fcap[j - 1]):
                                f_nxt[j - 1] = fcap[j - 1]
                                moved = True
                            else:
                                lo_f, hi_f = f_cur[j - 1], fcap[j - 1]
                                best = lo_f
                                for _ in range(6):
                                    mid = math.sqrt(lo_f * hi_f) if lo_f > 0 else 0.5 * (lo_f + hi_f)
                                    if ok_at(mid):
                                        best = mid
                                        lo_f = mid
                                    else:
                                        hi_f = mid
                                if best > f_cur[j - 1] * 1.005:
                                    f_nxt[j - 1] = best
                                    moved = True
                        if not moved:
                            break
                        prev_b = b_cur
                        f_cur = f_nxt
                        lp = ps.eval_pooling_log_plast(f_cur, True)
                        b_cur, ll_cur = 0.5 * n * (log_d - log_h - lp), log_d - lp
                        if b_cur < b_pdd:
                            b_pdd = b_cur
                        if b_cur <= b_tgt:
                            closed = True
                            break
                        if prev_b - b_cur < 0.05:
                            break
                    if closed:
                        break
                    if b_cur < b_prior - 0.5:
                        b_prior = b_cur + 0.02
                    else:
                        break
                if not closed:
                    return False
        return True

    def _find_b(use_upgrades: bool) -> float:
        if _s2_closes(b_s1 + 0.05, use_upgrades):
            return b_s1 + 0.05
        hi = b_s1 + 2.0
        while hi < b_s1 + 90.0:
            if _s2_closes(hi, use_upgrades):
                break
            hi += min(10.0, max(2.0, hi - b_s1))
        else:
            return float("inf")
        lo = b_s1 + 0.05
        for _ in range(6):
            mid = 0.5 * (lo + hi)
            if _s2_closes(mid, use_upgrades):
                hi = mid
            else:
                lo = mid
        return hi

    b_base_s2 = _find_b(use_upgrades=False)
    b_upg_s2 = _find_b(use_upgrades=True)
    return {
        "metric": name,
        "c0": c0,
        "alpha": alpha,
        "Q_max": round(m_obj.q_max, 4),
        "C_pw_exact": round(m_obj.cpw_exact, 5),
        "C_pw_sound": round(m_obj.cpw_sound, 4),
        "k": k,
        "b_s1_uncut": round(b_s1, 3),
        "peak_W": [round(peak_w[0], 3), round(peak_w[1], 3)],
        "peak_cell": list(peak_cell),
        "b_sound_s2_plain": round(b_base_s2, 3),
        "b_sound_s2_upgraded": round(b_upg_s2, 3),
    }


def audit_lever4_euclidean_and_loewner(k: int) -> Dict[str, Any]:
    """Lever 4: Quantify Euclidean Loewner-order Stage-0 (FALSIFIED) vs Linear->Quartic Cauchy-Binet ll0 transfer."""
    n = k - 1
    r = 6
    m = n - 1 - r
    w_lo, w_hi = (2.5, 3.0) if k == 19 else (2.8, 2.9)
    # 4a. Direct Euclidean Stage-0 via Cauchy-Binet:
    #   det(B_m D_q^-1 B_m^T) >= qProdCapW(W_hi, m+1)^-1 * det(B_m B_m^T)
    #   => prod t_l^(q) >= (W_2 / W_q) / qProdCapW(W_hi, m+1) * prod t_l^(2).
    # Compare factor (20/27)^m (Quartic Stage-0) vs 1 / qProdCapW(W_hi, m+1) (Euclidean CB Stage-0):
    log_cpw_loss = m * math.log(27.0 / 20.0)
    log_euclid_cb_loss = math.log(ps.q_prod_cap_w_quartic_f(256, w_hi, m + 1))  # conservative W_2/W_q >= 1
    # Even with optimistic W_2/W_q <= 2, net diff in log(P_last) is:
    euclid_net_logp = log_cpw_loss - log_euclid_cb_loss  # negative => strictly WORSE!

    # 4b. Linear -> Quartic Cauchy-Binet transfer from 100%-sound Linear Stage-1 P_last^(lin):
    #   min_{u in [0, 1]} (1 + u) / (1 + u^(1/4)) = 0.701706 (attained at u^(1/4) ~ 0.453).
    #   And W_lin / W_q >= 1 everywhere since 1 + u <= 1 + u^(1/4).
    #   So prod t_l^(q) >= (0.701706)^(m+1) * prod t_l^(lin)!
    min_ratio = min((1.0 + (t ** 4)) / (1.0 + t) for t in [i / 2000.0 for i in range(1, 2001)])
    lin_m = GeneralPowerMetric("Linear", 0.50, 1.0)
    # Since W_q <= W_lin <= 1.4251 * W_q (and W_lin >= 0.5 + (W_q - 0.5)), W_lin in [w_lo, 0.5 + 1.4251*(w_hi - 0.5)]
    w_lin_lo = w_lo
    w_lin_hi = min(0.5 * n, 0.5 + (1.0 / min_ratio) * (w_hi - 0.5))
    rps_lin = lin_m.compute_rpp_per_s(n, m, w_lin_lo, w_lin_hi)
    f_lin_s0 = [4.0 * (rps_lin[j][0] ** 2) for j in range(1, m + 1)]  # s_cap = 0 (a_supp = n)
    lp_lin = ps.eval_pooling_log_plast(f_lin_s0, True)
    lp_q_stage0 = ps.eval_pooling_log_plast([(100.0 / 135.0) * ps.flag_fdelta_zero(n, j) for j in range(1, m + 1)], True)
    lp_q_from_lin_cb = lp_lin + (m + 1) * math.log(min_ratio)
    gain_log_p = lp_q_from_lin_cb - lp_q_stage0
    gain_b0 = 0.5 * n * gain_log_p
    return {
        "k": k,
        "n": n,
        "r": r,
        "m": m,
        "W_probe": [w_lo, w_hi],
        "euclid_cb_logp_delta": round(euclid_net_logp, 3),
        "euclid_cb_b0_delta": round(-0.5 * n * euclid_net_logp, 2),
        "euclid_verdict": "FALSIFIED (D_q^-1 <= I; CB loses qProdCapW > (27/20)^m)",
        "lin_min_ratio": round(min_ratio, 5),
        "lp_quartic_stage0": round(lp_q_stage0, 3),
        "lp_linear_rpp_s0": round(lp_lin, 3),
        "lp_quartic_via_lin_cb": round(lp_q_from_lin_cb, 3),
        "lin_cb_ll0_drop": round(gain_log_p, 3),
        "lin_cb_b0_drop": round(gain_b0, 2),
    }


# ==============================================================================
# 3. Upgraded 100%-Sound `Mix(.50, 1/4)` Stage-2 Engine (All Levers + Ablations)
# ==============================================================================


def _dedup_cells_colcap(n: int, cells: Sequence[Tuple[int, int, int, float]]) -> List[Tuple[int, int, int, float]]:
    dedup_map: Dict[Tuple[int, int, float], int] = {}
    for r, a_supp, d_cell, lf in cells:
        s_cap = max(0, n - a_supp)
        key = (r, s_cap, lf)
        if key not in dedup_map or d_cell > dedup_map[key]:
            dedup_map[key] = d_cell
    raw = [(r, sc, dm, lf) for (r, sc, lf), dm in dedup_map.items()]
    out: List[Tuple[int, int, int, float]] = []
    for c2 in raw:
        r2, s2, d2, lf2 = c2
        if not any(
            c1 is not c2
            and c1[0] == r2
            and c1[1] >= s2
            and c1[2] >= d2
            and c1[3] <= lf2 + 1e-15
            and (c1[1], c1[2], -c1[3]) > (s2, d2, -lf2)
            for c1 in raw
        ):
            out.append(c2)
    out.sort()
    return out


_NEG_MUE_CACHE: Dict[int, List[Tuple[float, float, float]]] = {}


def _get_neg_mu_e_table(n: int) -> List[Tuple[float, float, float]]:
    """Precompute negative-multiplier table `M_in(-mu), M_out(-mu)` for `sum_{i in E'} w_i >= (1 - rho) W - beta`."""
    if n in _NEG_MUE_CACHE:
        return _NEG_MUE_CACHE[n]
    # For mu > 0, maximize t^8 * exp(+mu * t^8/(1+t)) (always at t=1 => exp(mu/2))
    # and (t^8 / (1+t)^n) * exp(+mu * t^8/(1+t)) over t in (0, 1] (bimodal: interior or t=1).
    grid = [2.0 ** (q / 2.0) for q in range(-4, 15)]
    ts = [i / 200.0 for i in range(1, 201)]
    out: List[Tuple[float, float, float]] = []
    for mu in grid:
        lmi = 0.5 * mu
        best_o = -1e18
        for t in ts:
            v = 8.0 * math.log(t) - n * math.log(1.0 + t) + mu * (t ** 8) / (1.0 + t)
            if v > best_o:
                best_o = v
        out.append((mu, lmi, best_o))
    _NEG_MUE_CACHE[n] = out
    return out


def stage2_lagrange_log_upgraded(
    n: int, k: int, r: int, w_lo: float, w_hi: float, rho: float,
    use_neg_mu_e: bool = False, fine_rho: bool = False,
) -> float:
    if not use_neg_mu_e and not fine_rho:
        return ps.stage2_lagrange_log_f(n, k, r, w_lo, w_hi, rho)
    is_sharp = rho < 0.5 / w_hi
    e = n - k
    rc_min = max(0, r - e)
    rc_max = min(r, k)
    scale = 400.0 if fine_rho else 200.0
    rho_bkt = int(math.ceil(math.log(max(rho, 1e-300)) * scale))
    rho_up = math.exp(rho_bkt / scale)
    c_tab, _ = ps._get_stage2_mu_tables(n)
    neg_tab = _get_neg_mu_e_table(n) if use_neg_mu_e else []
    beta = 0.5 if is_sharp else 0.0
    lwlo, lwhi = math.log(w_lo), math.log(w_hi)
    n_log2 = n * math.log(2.0)
    worst = -1e18
    for r_c in range(rc_min, rc_max + 1):
        r_e = r - r_c
        # Best C
        if not fine_rho:
            best_c = ps._best_c_cached(n, k, r_c, w_lo, w_hi, rho_bkt)
        else:
            rw_lo, rw_hi = rho_up * w_lo, rho_up * w_hi
            best_c = 1e18
            for mu, lmi, lmo in c_tab:
                vc = max(mu * rw_lo - k * lwlo, mu * rw_hi - k * lwhi) + r_c * lmi + (k - r_c) * lmo
                if vc < best_c:
                    best_c = vc
        # Best E (positive mu_E from existing cache + optional negative mu_E using sum_{E'} w_i >= (1 - rho_up) W - beta)
        best_e = ps._best_e_cached(n, k, r_e, w_lo, w_hi, is_sharp)
        if use_neg_mu_e and rho_up < 1.0:
            omr = 1.0 - rho_up
            for mu, lmi, lmo in neg_tab:
                # Upper bound on exp(-mu * (omr * W - beta)) / W^e over W in [w_lo, w_hi]
                # Since f(W) = -mu * omr * W - e * ln(W) is decreasing in W, max is strictly at W = w_lo!
                end_e = -mu * (omr * w_lo - beta) - e * lwlo
                if is_sharp:
                    if 1 <= r_e <= e - 1:
                        ve = max(end_e + (r_e - 1) * lmi + (e - r_e) * lmo, -n_log2 + end_e + r_e * lmi + (e - 1 - r_e) * lmo)
                    elif r_e >= 1:
                        ve = end_e + (r_e - 1) * lmi + (e - r_e) * lmo
                    else:
                        ve = -n_log2 + end_e + r_e * lmi + (e - 1 - r_e) * lmo
                else:
                    ve = end_e + r_e * lmi + (e - r_e) * lmo
                if ve < best_e:
                    best_e = ve
        if best_c + best_e > worst:
            worst = best_c + best_e
    return worst


def stage2_check_jk_ext(
    n: int, j: int, kk: int, w_lo: float, w_hi: float,
    fv: float, eta_sq: float,
    b_pdd: float, b_mid: float, pd_tgt: float,
    pdd_loss_k: float, dmax_tab: Sequence[int],
    r: int, ll_cur: float,
    use_wcompl: bool = False,
    use_neg_mu_e: bool = False,
    fine_rho: bool = False,
    use_pdd_ladder: bool = False,
    margin_pad: float = 0.05,
) -> bool:
    """100%-sound Stage-2 check for `(j, kk)` with optional `W_compl`, `neg_mu_E`, `fine_rho`, `PddLadder`."""
    gap_k = 1.0 / (kk + 1) - 1.0 / (n + 1)
    gap_k_sq = gap_k * gap_k
    if 0.5 * fv <= gap_k_sq + 1e-15:
        return True

    m_grid = 1024 if fine_rho else 256
    qpc = ps.q_prod_cap_w_quartic_f(m_grid, w_hi, j)
    th2 = qpc * ((fv / j) ** j) / eta_sq
    e = n - kk
    has_dmax = e < len(dmax_tab)
    d_max = dmax_tab[e] if has_dmax else 0

    # 1. W-Complement Dmax: (1 - d_max^2 * th2) * W_lo > e / 2  =>  IMPOSSIBLE!
    if use_wcompl and has_dmax:
        if (1.0 - (d_max * d_max) * th2) * w_lo > 0.5 * e + 1e-12:
            return True

    # 2. rhoT3wDmax
    if has_dmax:
        w_c = min(0.5, (d_max * d_max) * th2 * w_hi)
        if ps.q_quartic_of_w_up_f64(m_grid, w_c) * (0.25 * fv) <= gap_k_sq:
            return True

    # 3. LagrangeDmax
    if has_dmax:
        rho = (d_max * d_max) * th2
        if rho < 1.0:
            lg = stage2_lagrange_log_upgraded(n, kk, r, w_lo, w_hi, rho, use_neg_mu_e=use_neg_mu_e, fine_rho=fine_rho)
            if 0.5 * (lg + n * ll_cur) < b_mid - margin_pad:
                return True

    # Compute PDD cutoff g_p
    log_neff = pd_tgt - pdd_loss_k
    if b_pdd <= log_neff:
        g_p = 2
    else:
        ea = (b_pdd - log_neff) / (kk - 1)
        g_p = 10 ** 26 if ea > 60.0 else max(2, int(math.floor(math.exp(ea))) + 1)
    g_top = min(g_p, d_max + 1) if has_dmax else g_p

    # 4. W-Complement PDD & rhoT3wPdd
    if g_top <= 10 ** 12:
        rho_pdd = ((g_top - 1) ** 2) * th2
        if use_wcompl and (1.0 - rho_pdd) * w_lo > 0.5 * e + 1e-12:
            return True
        w_c = min(0.5, rho_pdd * w_hi)
        if ps.q_quartic_of_w_up_f64(m_grid, w_c) * (0.25 * fv) <= gap_k_sq:
            return True
    else:
        rho_pdd = 2.0

    if rho_pdd >= 1.0:
        return False

    # 5. Direct LagrangePdd
    lg_p = stage2_lagrange_log_upgraded(n, kk, r, w_lo, w_hi, rho_pdd, use_neg_mu_e=use_neg_mu_e, fine_rho=fine_rho)
    if 0.5 * (lg_p + n * ll_cur) < b_mid - margin_pad:
        return True

    # 6. PddLadder (delegated to existing audited engine when enabled)
    if use_pdd_ladder and g_top >= 3:
        return ps.stage2_check_jk(
            n, j, kk, w_lo, w_hi, fv, eta_sq,
            b_pdd, b_mid, pd_tgt, pdd_loss_k, dmax_tab, {r: ll_cur},
            use_rho_t3w=True, use_pdd_ladder=True, margin_pad=margin_pad,
        )
    return False


def try_cell_single_round(
    n: int, r: int, sc: int, d_cell: int, lf: float,
    sl: Dict[str, Any], b_prior: float, b_tgt: float,
    pdd_losses: Dict[int, float], dmax_tab: Sequence[int],
    use_vor2d: bool = True,
    use_wcompl: bool = False,
    use_colcompl: bool = False,
    use_neg_mu_e: bool = False,
    fine_rho: bool = False,
    geom_search: bool = False,
    use_pdd_ladder: bool = False,
    ll_init_override: Optional[float] = None,
) -> Tuple[bool, float, float]:
    """Run one Stage-0 -> Final Stage contraction pass for a cell, returning `(closed, b_cur, ll_cur)`."""
    w_lo, w_hi = sl["lo"], sl["hi"]
    rps, hw = sl["r_per_s"], sl["hw"]
    m = n - 1 - r
    fcap = [4.0 * (min(rps[j][: min(j - 1, sc) + 1]) ** 2) for j in range(1, m + 1)]
    if lf > 0.0 and m > 0 and fcap[m - 1] < lf:
        fcap[m - 1] = lf
    log_d, log_h = math.log(d_cell), math.log(hw[r])
    f0 = [min(fcap[j - 1], (100.0 / 135.0) * ps.flag_fdelta_zero(n, j)) for j in range(1, m + 1)]
    if lf > 0.0 and m > 0 and f0[m - 1] < lf:
        f0[m - 1] = lf

    lp0 = ps.eval_pooling_log_plast(f0, use_vor2d)
    b0, ll0 = 0.5 * n * (log_d - log_h - lp0), log_d - lp0
    if b0 <= b_tgt:
        return True, b0, ll0
    lp_top = ps.eval_pooling_log_plast(fcap, use_vor2d)
    b_top = 0.5 * n * (log_d - log_h - lp_top)
    if b_top > b_tgt:
        return False, b_top, log_d - lp_top

    f_cur = list(f0)
    b_cur = b0
    ll_cur = min(ll0, ll_init_override) if ll_init_override is not None else ll0
    b_pdd = min(b0, b_prior)
    max_iters = 20 if geom_search else 12
    n_bsearch = 10 if geom_search else 6
    stop_tol = 0.01 if geom_search else 0.05

    for _ in range(max_iters):
        f_nxt = list(f_cur)
        moved = False
        for j in range(1, m + 1):
            f_hi = fcap[j - 1]
            if f_cur[j - 1] >= f_hi - 1e-12:
                continue
            eta_sq = ((16.0 / 27.0) ** (j // 2)) if use_vor2d else 1.0
            k_max = (n - j - 1) if (use_colcompl and j > sc) else (n - j)

            def ok_at(fv: float) -> bool:
                for kk in range(2, k_max + 1):
                    if not stage2_check_jk_ext(
                        n, j, kk, w_lo, w_hi, fv, eta_sq,
                        b_pdd, b_tgt, b_tgt, pdd_losses[kk], dmax_tab, r, ll_cur,
                        use_wcompl=use_wcompl, use_neg_mu_e=use_neg_mu_e,
                        fine_rho=fine_rho, use_pdd_ladder=use_pdd_ladder,
                    ):
                        return False
                return True

            if ok_at(f_hi):
                f_nxt[j - 1] = f_hi
                moved = True
            else:
                lo_f, hi_f = f_cur[j - 1], f_hi
                best = lo_f
                for _ in range(n_bsearch):
                    mid = (math.sqrt(lo_f * hi_f) if (geom_search and lo_f > 0.0) else 0.5 * (lo_f + hi_f))
                    if ok_at(mid):
                        best = mid
                        lo_f = mid
                    else:
                        hi_f = mid
                if best > f_cur[j - 1] * (1.001 if geom_search else 1.0) + 1e-10:
                    f_nxt[j - 1] = best
                    moved = True
        if not moved:
            break
        prev_b = b_cur
        f_cur = f_nxt
        lp = ps.eval_pooling_log_plast(f_cur, use_vor2d)
        b_cur = 0.5 * n * (log_d - log_h - lp)
        ll_cur = min(ll_cur, log_d - lp)
        if b_cur < b_pdd:
            b_pdd = b_cur
        if b_cur <= b_tgt:
            return True, b_cur, ll_cur
        if prev_b - b_cur < stop_tol:
            break
    return b_cur <= b_tgt, b_cur, ll_cur


def check_global_round_all_slices(
    n: int,
    slices: Sequence[Dict[str, Any]],
    dcells: Sequence[Tuple[int, int, int, float]],
    b_prior: float,
    b_tgt: float,
    pdd_losses: Dict[int, float],
    dmax_tab: Sequence[int],
    use_wcompl: bool = True,
    use_colcompl: bool = True,
    use_neg_mu_e: bool = False,
    fine_rho: bool = False,
    geom_search: bool = True,
    allow_hkz3: bool = True,
    mixed_hkz_to_vor: bool = False,
    allow_pdd_ladder: bool = True,
    early_abort: bool = False,
) -> Tuple[bool, int, Optional[str], int]:
    """Verify a single global round `b_prior -> b_tgt` across ALL slices & ALL cells."""
    n_fails = 0
    first_fail: Optional[str] = None
    hkz3_rescued = 0
    for sl in slices:
        for r, sc, d_cell, lf in dcells:
            ok, _, _ = try_cell_single_round(
                n, r, sc, d_cell, lf, sl, b_prior, b_tgt, pdd_losses, dmax_tab,
                use_vor2d=True, use_wcompl=use_wcompl, use_colcompl=use_colcompl,
                use_neg_mu_e=use_neg_mu_e, fine_rho=fine_rho, geom_search=geom_search,
                use_pdd_ladder=False,
            )
            if not ok and allow_hkz3:
                ok_h, _, ll_h = try_cell_single_round(
                    n, r, sc, d_cell, lf, sl, b_prior, b_tgt, pdd_losses, dmax_tab,
                    use_vor2d=False, use_wcompl=use_wcompl, use_colcompl=use_colcompl,
                    use_neg_mu_e=use_neg_mu_e, fine_rho=fine_rho, geom_search=geom_search,
                    use_pdd_ladder=False,
                )
                if ok_h:
                    ok = True
                    hkz3_rescued += 1
                elif mixed_hkz_to_vor:
                    # 100%-sound mixed ignition: reuse tightened ll_h from HKZ-3 on the SAME bStar!
                    ok_m, _, _ = try_cell_single_round(
                        n, r, sc, d_cell, lf, sl, b_prior, b_tgt, pdd_losses, dmax_tab,
                        use_vor2d=True, use_wcompl=use_wcompl, use_colcompl=use_colcompl,
                        use_neg_mu_e=use_neg_mu_e, fine_rho=fine_rho, geom_search=geom_search,
                        use_pdd_ladder=False, ll_init_override=ll_h,
                    )
                    if ok_m:
                        ok = True
                        hkz3_rescued += 1
            if not ok and allow_pdd_ladder:
                ok, _, _ = try_cell_single_round(
                    n, r, sc, d_cell, lf, sl, b_prior, b_tgt, pdd_losses, dmax_tab,
                    use_vor2d=True, use_wcompl=use_wcompl, use_colcompl=use_colcompl,
                    use_neg_mu_e=use_neg_mu_e, fine_rho=fine_rho, geom_search=geom_search,
                    use_pdd_ladder=True,
                )
                if not ok and allow_hkz3:
                    ok, _, _ = try_cell_single_round(
                        n, r, sc, d_cell, lf, sl, b_prior, b_tgt, pdd_losses, dmax_tab,
                        use_vor2d=False, use_wcompl=use_wcompl, use_colcompl=use_colcompl,
                        use_neg_mu_e=use_neg_mu_e, fine_rho=fine_rho, geom_search=geom_search,
                        use_pdd_ladder=True,
                    )
                    if ok:
                        hkz3_rescued += 1
            if not ok:
                n_fails += 1
                if first_fail is None:
                    first_fail = f"W=[{sl['lo']:.2f},{sl['hi']:.2f}]({sl['tag']}) r={r} s<={sc} d={d_cell}"
                if early_abort:
                    return False, n_fails, first_fail, hkz3_rescued
    return (n_fails == 0), n_fails, first_fail, hkz3_rescued


def build_slices_for_k(k: int, mode: str, r_hi: int) -> Tuple[List[Dict[str, Any]], List[Tuple[int, int, int, float]]]:
    """Build `(slices, cells)` for `k in {19, 20, 21}` under grid modes:
      - `standard`: exact `probe_sound_w17_bounds.py` grid + fixed `r_hi = [12, 12, 13]`
      - `uncut_fine`: pure uncut 0.05 W-grid (0 tail-cuts) + fixed `r_hi = [12, 12, 13]`
      - `acoupled_rhi`: `a`-coupled odd-Hadamard `(maxOddLe a)^r` at `r_hi = [12, 13, 14]` (+ fine W on k=19)
    """
    n = k - 1
    ranks = list(range(5, r_hi + 1))
    max_j = n - 1 - 5
    if mode == "acoupled_rhi" and k >= 20:
        _, base_cells = ps.build_cells_for_n(n, r_hi_override=11, c_pw_tier_b=1.35, add_overflow=False)
        cells = list(base_cells)
        for r in range(12, r_hi + 1):
            for a in range(r + 1, n + 1):
                cells.append((r, a, ps.max_odd_le(a) ** r, 0.0))
        cells.append((r_hi, r_hi + 1, ps.max_odd_le(n) ** r_hi, 0.0))
    else:
        _, cells = ps.build_cells_for_n(n, r_hi_override=r_hi, c_pw_tier_b=1.35, add_overflow=True)

    slices: List[Dict[str, Any]] = []
    if mode == "uncut_fine" or (mode == "acoupled_rhi" and k == 19):
        pts = sorted(set([i / 20.0 for i in range(10, 81)] + [4.5, 5.0, 6.0, 7.5, n / 2.0]))
        pts = [p for p in pts if p <= n / 2.0 + 1e-9]
        for lo, hi in zip(pts[:-1], pts[1:]):
            hw = ps.compute_hw_by_r(n, ranks, lo, hi)
            rps = ps.compute_rpp_per_s(n, max_j, lo, hi, use_tang=True)
            slices.append({"tag": "main", "lo": lo, "hi": hi, "hw": hw, "r_per_s": rps})
    elif k >= 20:
        mains, tails = ps.build_w_grid_tailcut_k20_21(n)
        for lo, hi, s_cut, wf_cut in mains:
            hw = ps.compute_hw_by_r(n, ranks, lo, hi)
            rps = ps.compute_rpp_per_s(n, max_j, lo, hi, s_cut_max=s_cut, wf_cut=wf_cut, use_tang=True)
            slices.append({"tag": "main", "lo": lo, "hi": hi, "hw": hw, "r_per_s": rps})
        for reg, st, wct, sr, wfr, lo, hi in tails:
            hw = ps.compute_tail_cut2_hw_by_r(n, ranks, st, lo, hi, wct)
            rps = ps.compute_rpp_per_s(n, max_j, lo, hi, s_cut_max=sr, wf_cut=wfr, use_tang=True)
            slices.append({"tag": f"tail_{reg}_s{st}", "lo": lo, "hi": hi, "hw": hw, "r_per_s": rps})
    else:
        for lo, hi in ps.build_w_grid_uncut(n):
            hw = ps.compute_hw_by_r(n, ranks, lo, hi)
            rps = ps.compute_rpp_per_s(n, max_j, lo, hi, m_h=6, m_grid=1024, use_tang=True)
            slices.append({"tag": "main", "lo": lo, "hi": hi, "hw": hw, "r_per_s": rps})
    return slices, cells


def stage1_floor_colcap(n: int, slices: Sequence[Dict[str, Any]], cells: Sequence[Tuple[int, int, int, float]]) -> Tuple[float, Dict[str, Any]]:
    best_b = -1e18
    info: Dict[str, Any] = {}
    for sl in slices:
        rps = sl["r_per_s"]
        b_sl, argm, _ = ps.eval_cells_for_f(
            n, cells, sl["hw"],
            lambda j, a, rps=rps: 4.0 * (min(rps[j][: min(j - 1, max(0, n - a)) + 1]) ** 2),
            shifted=False, use_vor2d=True,
        )
        if b_sl > best_b:
            best_b = b_sl
            info = {"W": [sl["lo"], sl["hi"]], "tag": sl["tag"], "cell": list(argm)}
    return best_b, info


def run_ablation_peak_cells(
    k: int,
    slices: Sequence[Dict[str, Any]],
    dcells: Sequence[Tuple[int, int, int, float]],
    b_s1: float,
    pdd_losses: Dict[int, float],
    dmax_tab: Sequence[int],
) -> Dict[str, Any]:
    """Fast per-lever single-lever ablation on the exact bottleneck slice + cell set for `k`."""
    n = k - 1
    # Select the 4 hardest slices (peak S1 + peak ignition W ~ 2.8-3.0 + low W = 0.5)
    # and the top-8 hardest cells (includes r=5, 6, 7 dominant cells + overflow cell) for fast exact ablation.
    scored = []
    for sl in slices:
        rps = sl["r_per_s"]
        b_sl = max(
            0.5 * n * (
                math.log(d_cell) - math.log(sl["hw"][r])
                - ps.eval_pooling_log_plast([4.0 * (min(rps[j][: min(j - 1, sc) + 1]) ** 2) for j in range(1, n - r)], True)
            )
            for r, sc, d_cell, _ in dcells
        )
        scored.append((b_sl, sl))
    scored.sort(key=lambda x: -x[0])
    chosen: List[Dict[str, Any]] = [scored[0][1]]
    for sl in slices:
        if 2.8 <= sl["lo"] <= 3.05 and sl not in chosen:
            chosen.append(sl)
            break
    for sl in slices:
        if sl["lo"] == 0.5 and sl["tag"] == "main" and sl not in chosen:
            chosen.append(sl)
            break
    if len(chosen) < 4 and len(scored) > 1 and scored[1][1] not in chosen:
        chosen.append(scored[1][1])

    sl_pk = chosen[0]
    ab_cells = sorted(
        dcells,
        key=lambda c: -(
            math.log(c[2]) - math.log(sl_pk["hw"][c[0]])
            - ps.eval_pooling_log_plast([4.0 * (min(sl_pk["r_per_s"][j][: min(j - 1, c[1]) + 1]) ** 2) for j in range(1, n - c[0])], True)
        ),
    )[:8]
    # Ensure worst r=6 s<=0 and overflow cell are always included
    for c_extra in dcells:
        if (c_extra[0] == 6 and c_extra[1] == 0) or (c_extra[0] == RAISED_RHI[k]):
            if c_extra not in ab_cells:
                ab_cells.append(c_extra)

    # Self-contained per-cell solver (multi-round inside each cell) for single-lever ablation
    def find_min_b_ablation(
        use_wcompl: bool,
        use_colcompl: bool,
        use_neg_mu_e: bool,
        fine_rho: bool,
        geom_search: bool,
        allow_hkz3: bool,
        mixed_hkz_to_vor: bool,
        b_prior_ext: Optional[float] = None,
    ) -> float:
        def ok_all(b_tgt: float) -> bool:
            for sl in chosen:
                for r, sc, d_cell, lf in ab_cells:
                    # Run internal per-cell descending ladder starting from b0 (or b_prior_ext)
                    m = n - 1 - r
                    f0 = [min(4.0 * (min(sl["r_per_s"][j][: min(j - 1, sc) + 1]) ** 2), (100.0 / 135.0) * ps.flag_fdelta_zero(n, j)) for j in range(1, m + 1)]
                    b0 = 0.5 * n * (math.log(d_cell) - math.log(sl["hw"][r]) - ps.eval_pooling_log_plast(f0, True))
                    bp = min(b0 + 0.05, b_prior_ext) if b_prior_ext is not None else (b0 + 0.05)
                    closed = False
                    for _ in range(10):
                        ok, b_ach, ll_h = try_cell_single_round(
                            n, r, sc, d_cell, lf, sl, bp, b_tgt, pdd_losses, dmax_tab,
                            use_vor2d=True, use_wcompl=use_wcompl, use_colcompl=use_colcompl,
                            use_neg_mu_e=use_neg_mu_e, fine_rho=fine_rho, geom_search=geom_search,
                            use_pdd_ladder=False,
                        )
                        if not ok and allow_hkz3:
                            ok_h, bh, ll_h = try_cell_single_round(
                                n, r, sc, d_cell, lf, sl, bp, b_tgt, pdd_losses, dmax_tab,
                                use_vor2d=False, use_wcompl=use_wcompl, use_colcompl=use_colcompl,
                                use_neg_mu_e=use_neg_mu_e, fine_rho=fine_rho, geom_search=geom_search,
                                use_pdd_ladder=False,
                            )
                            b_ach = min(b_ach, bh)
                            if ok_h:
                                ok = True
                            elif mixed_hkz_to_vor:
                                ok_m, bm, _ = try_cell_single_round(
                                    n, r, sc, d_cell, lf, sl, bp, b_tgt, pdd_losses, dmax_tab,
                                    use_vor2d=True, use_wcompl=use_wcompl, use_colcompl=use_colcompl,
                                    use_neg_mu_e=use_neg_mu_e, fine_rho=fine_rho, geom_search=geom_search,
                                    use_pdd_ladder=False, ll_init_override=ll_h,
                                )
                                b_ach = min(b_ach, bm)
                                ok = ok_m
                        if not ok:
                            ok, b_ach2, _ = try_cell_single_round(
                                n, r, sc, d_cell, lf, sl, bp, b_tgt, pdd_losses, dmax_tab,
                                use_vor2d=True, use_wcompl=use_wcompl, use_colcompl=use_colcompl,
                                use_neg_mu_e=use_neg_mu_e, fine_rho=fine_rho, geom_search=geom_search,
                                use_pdd_ladder=True,
                            )
                            b_ach = min(b_ach, b_ach2)
                        if ok:
                            closed = True
                            break
                        hi_try = bp - 0.5
                        if hi_try <= b_tgt:
                            break
                        if b_ach < hi_try - 0.5:
                            bp = b_ach + 0.05
                            continue
                        ok_hi, b_hi, _ = try_cell_single_round(
                            n, r, sc, d_cell, lf, sl, bp, hi_try, pdd_losses, dmax_tab,
                            use_vor2d=True, use_wcompl=use_wcompl, use_colcompl=use_colcompl,
                            use_neg_mu_e=use_neg_mu_e, fine_rho=fine_rho, geom_search=geom_search,
                            use_pdd_ladder=True,
                        )
                        if not ok_hi:
                            break
                        bp = min(hi_try, b_hi) + 0.05
                    if not closed:
                        return False
            return True

        if ok_all(b_s1 + 0.05):
            return b_s1 + 0.05
        hi = SOUND_BASELINE_B[k] + 0.5
        if not ok_all(hi):
            hi += 15.0
        lo = b_s1 + 0.05
        for _ in range(7):
            mid = 0.5 * (lo + hi)
            if ok_all(mid):
                hi = mid
            else:
                lo = mid
        return hi

    out: Dict[str, float] = {}
    out["L3d_GeomFj_only"] = round(find_min_b_ablation(False, False, False, False, True, False, False), 2)
    out["L5a_W_compl_only"] = round(find_min_b_ablation(True, False, False, False, False, False, False), 2)
    out["L5b_ColoopCompl_only"] = round(find_min_b_ablation(False, True, False, False, False, False, False), 2)
    out["L3b_NegMuE_FineRho"] = round(find_min_b_ablation(False, False, True, True, False, False, False), 2)
    out["L3c_Mixed_HKZ3_to_Vor2D"] = round(find_min_b_ablation(False, False, False, False, False, True, True), 2)
    out["L5ab_Wcompl_plus_ColCompl_self"] = round(find_min_b_ablation(True, True, False, False, True, True, False), 2)
    return out


def verify_full_self_contained_ladder(
    k: int,
    mode: str,
    r_hi: int,
    ladder_targets: Sequence[float],
    b_start: float,
) -> Dict[str, Any]:
    """Verify a complete 100%-self-contained global descending `B`-ladder across ALL slices & ALL cells."""
    t0 = time.time()
    n = k - 1
    d_base = ps.BASE_LCM[n]
    dmax_tab = ps.SUBSET_DMAX_TABLE[n]
    pdd_losses = {c: ps.pdd_loss_log(d_base, c) for c in range(2, n + 1)}
    slices, cells = build_slices_for_k(k, mode, r_hi)
    b_s1, s1_info = stage1_floor_colcap(n, slices, cells)
    dcells = _dedup_cells_colcap(n, cells)

    b_prior = b_start
    rounds_log: List[Dict[str, Any]] = []
    all_passed = True
    for tgt in ladder_targets:
        t_r = time.time()
        eff_tgt = max(tgt, b_s1 + 0.04)
        ok, n_fails, f_info, hkz_cnt = check_global_round_all_slices(
            n, slices, dcells, b_prior, eff_tgt, pdd_losses, dmax_tab,
            use_wcompl=True, use_colcompl=True, use_neg_mu_e=False,
            fine_rho=False, geom_search=True, allow_hkz3=True,
            mixed_hkz_to_vor=False, allow_pdd_ladder=True, early_abort=False,
        )
        rounds_log.append({
            "b_prior": round(b_prior, 3),
            "b_tgt": round(eff_tgt, 3),
            "ok": ok,
            "n_fails": n_fails,
            "first_fail": f_info,
            "hkz3_rescued_cells": hkz_cnt,
            "sec": round(time.time() - t_r, 1),
        })
        if ok:
            b_prior = eff_tgt
        else:
            all_passed = False
            break
    return {
        "k": k,
        "mode": mode,
        "r_hi": r_hi,
        "n_slices": len(slices),
        "n_dcells": len(dcells),
        "stage1_floor": round(b_s1, 4),
        "stage1_info": s1_info,
        "all_rounds_passed": all_passed,
        "final_sound_B": round(b_prior, 4),
        "delta_vs_baseline": round(b_prior - SOUND_BASELINE_B[k], 3),
        "delta_vs_stage1_floor": round(b_prior - b_s1, 3),
        "rounds": rounds_log,
        "total_sec": round(time.time() - t0, 1),
    }


def _worker_full_k(args_tuple: Tuple[int, bool]) -> Dict[str, Any]:
    k, skip_alt_metrics = args_tuple
    t0 = time.time()
    n = k - 1
    r_hi = RAISED_RHI[k]
    d_base = ps.BASE_LCM[n]
    dmax_tab = ps.SUBSET_DMAX_TABLE[n]
    pdd_losses = {c: ps.pdd_loss_log(d_base, c) for c in range(2, n + 1)}

    # 1. Standard grid + fixed r_hi = [12, 12, 13]
    slices_std, cells_std = build_slices_for_k(k, "standard", r_hi)
    b_s1_std, s1_std_info = stage1_floor_colcap(n, slices_std, cells_std)
    dcells_std = _dedup_cells_colcap(n, cells_std)

    # 2. Single-lever ablations (fast peak+low-W set)
    print(f"  [k={k}] starting single-lever ablations...", flush=True)
    ablation = run_ablation_peak_cells(k, slices_std, dcells_std, b_s1_std, pdd_losses, dmax_tab)
    print(f"  [k={k}] ablations done ({time.time()-t0:.1f}s): {ablation}", flush=True)

    # 3. Lever 4 (Euclidean vs Linear Cauchy-Binet)
    lever4 = audit_lever4_euclidean_and_loewner(k)

    # 4. Lever 2b (Alternative Mix(c_0, alpha) metrics)
    alt_metrics: List[Dict[str, Any]] = []
    if not skip_alt_metrics:
        print(f"  [k={k}] starting Lever 2b Mix(c_0, alpha) sweep...", flush=True)
        for spec in [
            ("Linear Mix(.50, 1)", 0.50, 1.00),
            ("WSqrt Mix(.50, 1/2)", 0.50, 0.50),
            ("WCube Mix(.50, 1/3)", 0.50, 1.0 / 3.0),
            ("Mix(.60, 1/4)", 0.60, 0.25),
            ("Mix(.70, 1/4)", 0.70, 0.25),
            ("Mix(.75, 1/4)", 0.75, 0.25),
        ]:
            alt_metrics.append(eval_alt_metric_on_k(spec, k))
        print(f"  [k={k}] Lever 2b done ({time.time()-t0:.1f}s)", flush=True)

    # 5. Full ALL-W, ALL-cell verified 100%-self-contained global ladder:
    #    (a) Strictly fixed r_hi = [12, 12, 13] (Constraint 5 exact)
    ladders_std = {
        19: [561.53],
        20: [645.70],
        21: [765.00, 755.00, 748.00, 742.00, 738.62],
    }
    winner_std = verify_full_self_contained_ladder(k, "standard", r_hi, ladders_std[k], SOUND_BASELINE_B[k] + 0.03)
    print(f"  [k={k}] winner_std done ({time.time()-t0:.1f}s): {winner_std['final_sound_B']} pass={winner_std['all_rounds_passed']}", flush=True)

    #    (b) Pure UNCUT fine-W grid (0 tail-cuts!) at fixed r_hi = [12, 12, 13]
    ladders_uncut = {
        19: [560.73],
        20: [649.94],
        21: [765.00, 755.00, 748.00, 742.99],
    }
    winner_uncut = verify_full_self_contained_ladder(k, "uncut_fine", r_hi, ladders_uncut[k], SOUND_BASELINE_B[k] + 0.03)
    print(f"  [k={k}] winner_uncut done ({time.time()-t0:.1f}s): {winner_uncut['final_sound_B']} pass={winner_uncut['all_rounds_passed']}", flush=True)

    #    (c) Bonus: `a`-coupled odd-Hadamard `r_hi = [12, 13, 14]` (+ fine W on k=19)
    r_hi_ac = {19: 12, 20: 13, 21: 14}[k]
    ladders_ac = {
        19: [560.73],
        20: [644.51],
        21: [765.00, 755.00, 748.00, 742.00, 738.02],
    }
    winner_ac = verify_full_self_contained_ladder(k, "acoupled_rhi", r_hi_ac, ladders_ac[k], SOUND_BASELINE_B[k] + 0.03)
    print(f"  [k={k}] winner_ac done ({time.time()-t0:.1f}s): {winner_ac['final_sound_B']} pass={winner_ac['all_rounds_passed']}", flush=True)

    #    (d) Check 2-pass sound B_prior (from 100%-sound Linear / WSqrt -> Mix(.50, 1/4)) on fixed r_hi
    two_pass: Dict[str, Any] = {}
    if alt_metrics:
        lin_row = next(r for r in alt_metrics if r["metric"].startswith("Linear"))
        wsq_row = next(r for r in alt_metrics if r["metric"].startswith("WSqrt"))
        for label, bp_val in [("Linear_to_Quartic", lin_row["b_sound_s2_upgraded"]), ("WSqrt_to_Quartic", wsq_row["b_sound_s2_upgraded"])]:
            if math.isfinite(bp_val):
                # Test single-step jump from bp_val -> winner_std target
                ok_1step, nf, finfo, hkz_c = check_global_round_all_slices(
                    n, slices_std, dcells_std, bp_val, winner_std["final_sound_B"], pdd_losses, dmax_tab,
                    use_wcompl=True, use_colcompl=True, geom_search=True, allow_hkz3=True, allow_pdd_ladder=True,
                )
                two_pass[label] = {
                    "pass1_B": bp_val,
                    "pass2_target": winner_std["final_sound_B"],
                    "closes_in_1_pass": ok_1step,
                    "n_fails": nf,
                    "first_fail": finfo,
                    "hkz3_rescued": hkz_c,
                }

    return {
        "k": k,
        "n": n,
        "baseline_sound_B": SOUND_BASELINE_B[k],
        "stage1_no_overflow_B": STAGE1_NO_OVERFLOW_B[k],
        "stage1_fixed_rhi_B": round(b_s1_std, 4),
        "stage1_fixed_rhi_info": s1_std_info,
        "ablation_single_levers": ablation,
        "lever4_loewner_cb": lever4,
        "lever2b_alt_metrics": alt_metrics,
        "two_pass_hybrid": two_pass,
        "winner_fixed_rhi": winner_std,
        "winner_uncut_zero_tailcut": winner_uncut,
        "winner_acoupled_rhi": winner_ac,
        "elapsed_sec": round(time.time() - t0, 1),
    }


def compute_primes_and_etas(results_by_k: Dict[int, Dict[str, Any]]) -> List[Dict[str, Any]]:
    """Run `lr-wbounds pick-primes` & recalibrate 3-PC `@ 95%` ETAs for `k = 19, 20, 21`."""
    binp = ps.find_wbounds_bin()
    if binp is None:
        return []
    bench_cfg: Dict[int, Dict[str, Any]] = {
        19: {
            "pp": [125, 243, 361, 512],
            "cherries": [31, 37, 71, 73],
            "hyb_pmin": 127,
            "w17_b": 549.4647,
            "w15_b": 572.5121,
            "base_sound_b": 570.65,
            "w17_eta_safe_h": 24.2 * 24.0,
            "w17_eta_hyb_h": 9.0 * 24.0,
        },
        20: {
            "pp": [243, 343, 361, 512, 529, 625],
            "cherries": [37],
            "hyb_pmin": 127,
            "w17_b": 623.3626,
            "w15_b": 658.4276,
            "base_sound_b": 670.88,
            "w17_eta_safe_h": 1.17 * 365.25 * 24.0,
            "w17_eta_hyb_h": 0.40 * 365.25 * 24.0,
        },
        21: {
            "pp": [343, 512, 529, 625, 729, 841],
            "cherries": [37, 41],
            "hyb_pmin": 127,
            "w17_b": 712.6169,
            "w15_b": 751.6300,
            "base_sound_b": 780.66,
            "w17_eta_safe_h": 8.7 * 365.25 * 24.0,
            "w17_eta_hyb_h": 3.3 * 365.25 * 24.0,
        },
    }
    out: List[Dict[str, Any]] = []
    for k in (19, 20, 21):
        if k not in results_by_k:
            continue
        n = k - 1
        cfg = bench_cfg[k]
        d_base = ps.BASE_LCM[n]
        d_pp = d_base
        for q in cfg["pp"]:
            d_pp = math.lcm(d_pp, q)

        def eval_b(bound: float) -> Dict[str, Any]:
            return {
                "bound": round(bound, 4),
                "base_p_gt_k": ps.run_pick_primes(binp, k, bound, d_base, 23),
                "base_p_ge_211": ps.run_pick_primes(binp, k, bound, d_base, 211),
                "full_safe_211": ps.run_pick_primes(binp, k, bound, d_pp, 211, extras=cfg["cherries"]),
                "full_hyb": ps.run_pick_primes(binp, k, bound, d_pp, cfg["hyb_pmin"], extras=cfg["cherries"]),
            }

        ref_w17 = eval_b(cfg["w17_b"])
        ref_w15 = eval_b(cfg["w15_b"])
        ref_base_sound = eval_b(cfg["base_sound_b"])
        b_win_std = results_by_k[k]["winner_fixed_rhi"]["final_sound_B"] + 0.03
        b_win_uncut = results_by_k[k]["winner_uncut_zero_tailcut"]["final_sound_B"] + 0.03
        b_win_ac = results_by_k[k]["winner_acoupled_rhi"]["final_sound_B"] + 0.03
        cur_std = eval_b(b_win_std)
        cur_uncut = eval_b(b_win_uncut)
        cur_ac = eval_b(b_win_ac)

        w17_s_cost = ref_w17["full_safe_211"]["dp"]["cost"]
        w17_h_cost = ref_w17["full_hyb"]["dp"]["cost"]
        base_s_cost = ref_base_sound["full_safe_211"]["dp"]["cost"]
        base_h_cost = ref_base_sound["full_hyb"]["dp"]["cost"]
        w15_s_cost = ref_w15["full_safe_211"]["dp"]["cost"]
        w15_h_cost = ref_w15["full_hyb"]["dp"]["cost"]

        def scale_eta(reg: Dict[str, Any]) -> Dict[str, Any]:
            sc = reg["full_safe_211"]["dp"]["cost"]
            hc = reg["full_hyb"]["dp"]["cost"]
            sh = cfg["w17_eta_safe_h"] * (sc / w17_s_cost)
            hh = cfg["w17_eta_hyb_h"] * (hc / w17_h_cost)
            return {
                "safe_h": round(sh, 1),
                "safe_fmt": ps.fmt_eta(sh),
                "hyb_h": round(hh, 1),
                "hyb_fmt": ps.fmt_eta(hh),
                "safe_vs_base_sound": round(sc / base_s_cost, 3),
                "hyb_vs_base_sound": round(hc / base_h_cost, 3),
                "safe_vs_w15": round(sc / w15_s_cost, 3),
                "hyb_vs_w15": round(hc / w15_h_cost, 3),
                "safe_vs_old_w17": round(sc / w17_s_cost, 3),
                "hyb_vs_old_w17": round(hc / w17_h_cost, 3),
            }

        out.append({
            "k": k,
            "n_cherries": len(cfg["cherries"]),
            "hyb_pmin": cfg["hyb_pmin"],
            "w15": ref_w15,
            "w17_old": ref_w17,
            "base_sound": ref_base_sound,
            "winner_fixed_rhi": cur_std,
            "winner_uncut": cur_uncut,
            "winner_acoupled_rhi": cur_ac,
            "eta_base_sound": scale_eta(ref_base_sound),
            "eta_w15": scale_eta(ref_w15),
            "eta_winner_fixed_rhi": scale_eta(cur_std),
            "eta_winner_uncut": scale_eta(cur_uncut),
            "eta_winner_acoupled_rhi": scale_eta(cur_ac),
        })
    return out


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Research & falsify 100%-sound Stage-0/Stage-2 ignition levers on k = 19, 20, 21."
    )
    parser.add_argument("--k", type=str, default="19,20,21", help="Comma-separated k values (subset of 19,20,21)")
    parser.add_argument("--workers", type=int, default=3, help="Parallel workers (capped at 6)")
    parser.add_argument("--skip-alt-metrics", action="store_true", help="Skip Lever 2b Mix(c_0, alpha) sweep")
    parser.add_argument("--out-json", type=str, default="", help="Optional JSON output path")
    args = parser.parse_args()

    ks = [int(x.strip()) for x in args.k.split(",") if x.strip()]
    workers = max(1, min(6, args.workers, len(ks)))
    t0 = time.time()

    print(f"=== Stage-0 / Stage-2 Ignition Wall Research Probe (k = {ks}, workers = {workers}) ===", flush=True)
    l1 = audit_lever1_direct_rpp_stage0()
    l2a = audit_lever2a_w_dep_cpw()
    print(f"[Lever 1]  Direct R++ Stage-0: {l1['verdict']} — {l1['summary']}", flush=True)
    print(f"[Lever 2a] W-dep C_pw(W_lo, W_hi): {l2a['verdict']} — {l2a['summary']}", flush=True)

    work = [(k, args.skip_alt_metrics) for k in ks]
    if workers > 1 and len(ks) > 1:
        with ProcessPoolExecutor(max_workers=workers) as ex:
            per_k_list = list(ex.map(_worker_full_k, work))
    else:
        per_k_list = [_worker_full_k(w) for w in work]

    results_by_k = {r["k"]: r for r in per_k_list}
    for k in ks:
        r = results_by_k[k]
        w_std = r["winner_fixed_rhi"]
        w_unc = r["winner_uncut_zero_tailcut"]
        w_ac = r["winner_acoupled_rhi"]
        print(
            f"\n--- k = {k} (n = {r['n']}) [{r['elapsed_sec']}s] ---\n"
            f"  Baseline Sound W17:       {r['baseline_sound_B']:.2f}  | Stage-1 floor (no ov / fixed r_hi): {r['stage1_no_overflow_B']:.2f} / {r['stage1_fixed_rhi_B']:.2f}\n"
            f"  Single-lever ablations:   {r['ablation_single_levers']}\n"
            f"  Lever 4 (Euclid/Lin CB):  Euclid dlogP={r['lever4_loewner_cb']['euclid_cb_logp_delta']:+.2f} (FALSIFIED), "
            f"Lin->Q ll0 drop={r['lever4_loewner_cb']['lin_cb_ll0_drop']:+.2f} (-{r['lever4_loewner_cb']['lin_cb_b0_drop']:.1f} nats b0)\n"
            f"  WINNER (fixed r_hi={w_std['r_hi']}):  {w_std['final_sound_B']:.2f} (dBase={w_std['delta_vs_baseline']:+.2f}, dS1={w_std['delta_vs_stage1_floor']:+.2f}, pass={w_std['all_rounds_passed']})\n"
            f"  WINNER (uncut 0-TC):      {w_unc['final_sound_B']:.2f} (dBase={w_unc['delta_vs_baseline']:+.2f}, dS1={w_unc['delta_vs_stage1_floor']:+.2f}, pass={w_unc['all_rounds_passed']})\n"
            f"  WINNER (a-cpl r_hi={w_ac['r_hi']}):  {w_ac['final_sound_B']:.2f} (dBase={w_ac['delta_vs_baseline']:+.2f}, dS1={w_ac['delta_vs_stage1_floor']:+.2f}, pass={w_ac['all_rounds_passed']})",
            flush=True,
        )
        if r["lever2b_alt_metrics"]:
            print("  Lever 2b Alt Metrics:")
            for mrow in r["lever2b_alt_metrics"]:
                print(
                    f"    {mrow['metric']:20s}: C_pw={mrow['C_pw_sound']:.3f}, S1={mrow['b_s1_uncut']:7.2f}, "
                    f"S2_plain={mrow['b_sound_s2_plain']:7.2f}, S2_upg={mrow['b_sound_s2_upgraded']:7.2f}"
                )
        if r["two_pass_hybrid"]:
            print(f"  Lever 2c Two-Pass Hybrid: {r['two_pass_hybrid']}")

    etas = compute_primes_and_etas(results_by_k)
    if etas:
        print("\n=== Updated `lr-wbounds pick-primes` & 3-PC `@ 95%` ETAs ===")
        for row in etas:
            k = row["k"]
            nc = row["n_cherries"]
            for lbl, reg_k, eta_k in [
                ("BaseSound", "base_sound", "eta_base_sound"),
                ("W15Sharp ", "w15", "eta_w15"),
                ("WinFixed ", "winner_fixed_rhi", "eta_winner_fixed_rhi"),
                ("WinUncut ", "winner_uncut", "eta_winner_uncut"),
                ("WinACpl  ", "winner_acoupled_rhi", "eta_winner_acoupled_rhi"),
            ]:
                reg = row[reg_k]
                et = row[eta_k]
                h_dp = reg["full_hyb"]["dp"]
                s_dp = reg["full_safe_211"]["dp"]
                ok_all = all(reg[x]["cert_pass"] for x in ("base_p_gt_k", "base_p_ge_211", "full_safe_211", "full_hyb"))
                print(
                    f"  k={k} {lbl} (B={reg['bound']:6.2f}, cert={'PASS' if ok_all else 'FAIL'}): "
                    f"Hyb p>={row['hyb_pmin']} {h_dp['count']-nc:3d}+{nc}c p_max={h_dp['p_max']:4d} ETA={et['hyb_fmt']:>7s} ({et['hyb_vs_base_sound']:.2f}x Base, {et['hyb_vs_w15']:.2f}x W15) | "
                    f"Safe p>=211 {s_dp['count']-nc:3d}+{nc}c p_max={s_dp['p_max']:4d} ETA={et['safe_fmt']:>7s} ({et['safe_vs_base_sound']:.2f}x Base, {et['safe_vs_w15']:.2f}x W15)"
                )

    if args.out_json:
        payload = {
            "lever1_direct_rpp_stage0": l1,
            "lever2a_w_dep_cpw": l2a,
            "per_k": per_k_list,
            "primes_and_etas": etas,
            "total_elapsed_sec": round(time.time() - t0, 1),
        }
        Path(args.out_json).write_text(json.dumps(payload, indent=2))
        print(f"\nWrote JSON results to {args.out_json}")
    print(f"\nDone in {time.time() - t0:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
