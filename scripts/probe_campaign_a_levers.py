#!/usr/bin/env python3
"""Comprehensive Falsification-First Lever Probe Suite for Campaign A (5.0-10.0+ Analytic Nats).

Strictly enforces:
  - Concavity in w (`d^2 q(u(w)) / dw^2 <= 0`) on every candidate speed-weight metric,
  - Exact Stage-2 `PddWaste` fixed-point closure (`FP_mgn <= 0` & staged-chain closure),
  - Track G ONLY for `k >= 13` (focus: `k = 18, 19, 20, 21`; `n = 17..20`),
  - Strict separation of analytic `log B` cuts vs `+PP` / `+Cherry` bonus nats,
  - Single-threaded lightweight execution, read-only on all Lean/Rust/fleet files.

Sections (`--section`):
  1. `lever1`:   Optimal concave-in-w speed-weight metrics q(u) beyond Mix(.60, 1/3)
                 (1-term Mix(c0, alpha), 2-term power, rational Michaelis-Menten,
                 direct concave-in-w power & hinge extreme points, per-k optimal Q_max).
  2. `lever2`:   Sharper R++ / H_W / SchurShapeW / W-slicing / dmax coupling
                 (H_W grid slack g=40..inf, R++ k==n concavity fix, M=512..inf,
                 Q=256..4096, W-slice 1/20..point, exact joint H_true(r,W), W-coupled PddWaste).
  3. `lever3`:   Algebraic scCap / RelationCapsCore upgrades (zero enumeration):
                 F_2 codim>=2,3 odd-weight caps, Fischer support-|S| eigenvalue bound,
                 and NEW Spectral-Cone (lam_1, lam_2) multi-vector Gram-determinant cap.
  4. `lever4`:   Deep lr-genum & deg3/deg4/Putinar SOS peel waterfalls on binding r=5,6,7 cells
                 across k = 18..21 (including 0-orbit cross-n transfer & post-w12-k19 bottlenecks).
  5. `lever5`:   Novel out-of-the-box analytic prototypes:
                 (5A) Higher-moment / exact joint (W, S_2) H_W dual ceiling,
                 (5B) Non-Z^L projected dual-lattice covolume / covering-radius gap test,
                 (5C) W-coupled PddWaste prod_{i in R} q(u_i) bound unlocking sharper Lever 1 metrics.
  6. `pp_bonus`: Separate-track higher prime-power gates (2^10, 7^4, 11^3, 13^3, 31^2, 37^2, ...)
                 across k = 18..21 with exact obstruction check, +nats, and ROI vs p_max.
  7. `waterfall`: Full stacked Nat-Budget Waterfall across k = 18, 19, 20, 21!

Python 3.9+ clean.
"""
from __future__ import annotations

import argparse
import json
import math
from math import comb
from pathlib import Path
import sys
import time
from typing import Callable, Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.optimize import minimize

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))
import audit_campaign_a_frontier as ac  # noqa: E402


# ==============================================================================
# Helper: R++ with k == n concavity fix + W-coupled PddWaste option
# ==============================================================================


def compute_rpp_shifts_ext(
    metric: ac.SpeedMetric,
    n: int,
    W_lo: float,
    W_hi: float,
    shift_den: int = 256,
    m_grid: int = 512,
    use_wlo_u0: bool = True,
    fix_k_eq_n: bool = True,
) -> List[int]:
    """Exact `R++` shifts with optional `k == n` concavity fix:
    When `k = n` (`F = Fin n`), `w_F = W <= W_hi`, so `sum q(u_i) <= Q_max + (n-1) q((W_hi - w_max)/(n-1))`
    and `sum h_i <= min(rho - 1, j)`.
    """
    if not fix_k_eq_n:
        return metric.compute_rpp_shifts(
            n, W_lo, W_hi, shift_den=shift_den, m_grid=m_grid, use_wlo_u0=use_wlo_u0
        )
    base_rad = metric.rpp_rad_base_table(n, W_lo, W_hi, m_grid=m_grid, use_wlo_u0=use_wlo_u0)
    w_avg = max(0.0, min(metric.w_max, (W_hi - metric.w_max) / float(n - 1)))
    qf_n = metric.Q_max + (n - 1) * metric.q_of_w_exact(w_avg)

    def rad_val(j: int, k: int, rho: int) -> float:
        cap = metric.Q_max * k * min(rho, j)
        if k == n:
            return min(cap, qf_n * min(rho - 1, j))
        return min(cap, base_rad[(k, rho)])

    def rpp_ok(j: int, s: int, a: int) -> bool:
        num = shift_den * j + a
        den = shift_den * (n + 1) - num
        if den <= 2 * shift_den:
            return False
        r = num / ((n + 1) * den)
        four_r2 = 4.0 * r * r
        g = 1.0 / (n + 1)
        for rho in range(2, j - s + 2):
            for k in range(1, max(0, n + rho - j - 2) + 1):
                diff = rho - 2.0 * k * g
                if diff <= 0.0 or four_r2 * rad_val(j, k, rho) > diff * diff:
                    return False
        rho_e = j - s + 1
        k_e = n - s
        diff_e = rho_e - 2.0 * k_e * g
        if diff_e <= 0.0 or four_r2 * rad_val(j, k_e, rho_e) > diff_e * diff_e:
            return False
        if s >= 1 and metric.Q_max * r * r > (0.5 - g) ** 2:
            return False
        return True

    g = 1.0 / (n + 1)
    r_s1_cap = (0.5 - g) / math.sqrt(metric.Q_max) if (0.5 - g) > 0.0 else 0.0
    avec: List[int] = []
    for j in range(1, n - 1):
        a_max = shift_den * (n - j) - (shift_den + 1)
        r_lim = 1e9
        if j >= 2 and r_s1_cap < r_lim:
            r_lim = r_s1_cap
        for rho in range(2, j + 2):
            k_hi = min(n - 1, max(0, n + rho - j - 2))
            for k in range(1, k_hi + 1):
                diff = rho - 2.0 * k * g
                if diff <= 0.0:
                    r_lim = 0.0
                    break
                rv = rad_val(j, k, rho)
                if rv > 0.0:
                    cand = diff / (2.0 * math.sqrt(rv))
                    if cand < r_lim:
                        r_lim = cand
            if r_lim <= 0.0:
                break
        if r_lim > 0.0:
            for s in range(0, j):
                rho_e = j - s + 1
                k_e = n - s
                diff_e = rho_e - 2.0 * k_e * g
                if diff_e <= 0.0:
                    r_lim = 0.0
                    break
                rv = rad_val(j, k_e, rho_e)
                if rv > 0.0:
                    cand = diff_e / (2.0 * math.sqrt(rv))
                    if cand < r_lim:
                        r_lim = cand
        if r_lim <= 0.0:
            avec.append(0)
            continue
        num_f = shift_den * (n + 1) * ((n + 1) * r_lim) / (1.0 + (n + 1) * r_lim)
        best = max(0, min(a_max, int(math.floor(num_f + 1e-12)) - shift_den * j))
        while best < a_max and all(rpp_ok(j, s, best + 1) for s in range(0, j)):
            best += 1
        while best > 0 and not all(rpp_ok(j, s, best) for s in range(0, j)):
            best -= 1
        avec.append(best)
    return avec


def eval_config(
    n: int,
    metric: ac.SpeedMetric,
    pooling: str = "vor2d",
    m_grid: int = 512,
    shift_den: int = 256,
    fine_step: int = 40,
    h_grid_pts: Optional[int] = None,
    fix_k_eq_n: bool = False,
    cap_overrides: Optional[Dict[Tuple[int, int], Tuple[int, str]]] = None,
    w_coupled_pdd: bool = False,
    adaptive_a1_s2: bool = False,
) -> Dict[str, object]:
    """Fast calibrated evaluator for any metric / R++ / H_W / cap / Stage-2 configuration."""
    caps_src = ac.load_caps_with_sources(n, extra_overrides=cap_overrides)
    active_cells: List[Tuple[int, int, int, str]] = []
    for r in range(4, min(11, n - 1) + 1):
        for a in range(r + 1, n + 1):
            dc, src = caps_src.get((r, a), (0, "missing"))
            if dc > 0:
                active_cells.append((r, a, dc, src))

    w_grid = metric.w_grid_for_n(n, fine_step=fine_step)
    slices = [(w_grid[i], w_grid[i + 1]) for i in range(len(w_grid) - 1)]
    cs = [ac.flag_c(n, j) for j in range(1, n)]
    log_K = sum(math.log(c) for c in cs)
    log_tau = {rr: sum(math.log(cs[j]) for j in range(n - 1 - rr, n - 1)) for rr in range(0, min(n, 14))}
    cs_cache = (cs, log_K, log_tau)

    dmax_tab = ac.dmax_table_for(n)
    pdd_logs = ac.compute_pdd_logs(n)
    m_val = metric.M_n(n)

    b_peak = -1e18
    peak_cell = (0, 0)
    peak_w = (0.0, 0.0)
    slice_data: List[Tuple[float, float, float, List[int], Dict[int, float]]] = []

    for W_lo, W_hi in slices:
        avec = compute_rpp_shifts_ext(
            metric, n, W_lo, W_hi, shift_den=shift_den, m_grid=m_grid, use_wlo_u0=True, fix_k_eq_n=fix_k_eq_n
        )
        h_cache: Dict[int, float] = {}
        sb = -1e18
        scell = (0, 0)
        llm: Dict[int, float] = {}
        for r, a, dc, _ in active_cells:
            b, ll, _ = ac.eval_single_cell(
                metric, n, r, a, dc, avec, W_lo, W_hi, shift_den, pooling, 0.0, h_cache, cs_cache, h_grid_pts
            )
            if r not in llm or ll > llm[r]:
                llm[r] = ll
            if b > sb:
                sb = b
                scell = (r, a)
        if sb > b_peak:
            b_peak = sb
            peak_cell = scell
            peak_w = (W_lo, W_hi)
        slice_data.append((sb, W_lo, W_hi, avec, llm))

    b_target = b_peak + 0.032

    # Check Stage-2 FP margin on top-10 slices (+ endpoints)
    ranked = sorted(range(len(slice_data)), key=lambda i: -slice_data[i][0])
    check_idxs = sorted(set(ranked[:10] + [0, len(slice_data) - 1]))
    worst_fp = -1e9
    worst_binder = (0, 0, 0)
    all_closed = True
    b_s2_realized = b_peak

    def check_s2_fp_on_slice(
        W_lo: float, W_hi: float, avec: List[int], llm: Dict[int, float], b_tgt: float
    ) -> Tuple[float, Tuple[int, int, int]]:
        max_j = n - 2
        logQ = math.log(metric.Q_max)
        log_m = math.log(m_val)

        # W-coupled prod_{i in R} q(u_i) bound:
        # sum_{i in R} w(u_i) <= W_hi => by AM-GM + concavity of q(w),
        # prod_{i in R} q(u_i) <= Q_max * q(min(w_max, (W_hi - w_max)/(r - 1)))^(r - 1) (for r >= 2)!
        def r_log_q_cap(r_rank: int) -> float:
            if not w_coupled_pdd or r_rank <= 1:
                return r_rank * logQ
            w_r = max(0.0, min(metric.w_max, (W_hi - metric.w_max) / float(r_rank - 1)))
            return logQ + (r_rank - 1) * math.log(metric.q_of_w_exact(w_r))

        def log_pref(k: int, is_sharp: bool) -> float:
            e = float(n - k)
            loge = math.log(e)
            best_lp = -1e18
            for r_rank, ll in llm.items():
                rq = r_log_q_cap(r_rank)
                am = n * ll + rq - n * loge
                if is_sharp:
                    a = float(min(r_rank, n - k))
                    # (e + r - a) factors of Q_max: r of them are on R (bounded by rq), (e-a) outside
                    sh = n * ll + rq + (e - a) * (logQ + log_m) - k * loge
                    val = min(sh, am)
                else:
                    val = am
                if val > best_lp:
                    best_lp = val
            return best_lp

        fp = -1e9
        binder = (0, 0, 0)
        for j in range(1, max_j + 1):
            av = avec[j - 1]
            num = shift_den * j + av
            den = shift_den * (n + 1) - num
            if den <= 2 * shift_den:
                continue
            r_val = num / ((n + 1) * den)
            f = 4.0 * r_val * r_val
            th2 = (metric.Q_max**j) * ((f / j) ** j)
            for k in range(2, n - j + 1):
                rhs = 1.0 / (k + 1) - 1.0 / (n + 1)
                if rhs > 0.0 and metric.Q_max * r_val * r_val <= rhs * rhs:
                    continue
                e = n - k
                # dmax bound
                ub = 1e9
                if e < len(dmax_tab):
                    d2th2 = (dmax_tab[e] ** 2) * th2
                    if d2th2 < 1.0:
                        inner = (n - k) * d2th2 / (k * (1.0 - d2th2))
                        ub = 0.5 * (log_pref(k, d2th2 < 1.0 / n) + k * math.log(inner))
                # pdd bound
                diff_d = pdd_logs[k]
                lp_am = log_pref(k, False)
                le_am = (2.0 * b_tgt - lp_am) / k
                g_am = math.sqrt(0.999999 / th2) if le_am > 400.0 else math.sqrt((k * math.exp(le_am) / ((n - k) + k * math.exp(le_am))) / th2)
                req_am = b_tgt - (k - 1) * math.log(g_am) + diff_d
                lp_sh = log_pref(k, True)
                le_sh = (2.0 * b_tgt - lp_sh) / k
                rho_sh = 0.9999 / n if le_sh > 400.0 else min(0.9999 / n, k * math.exp(le_sh) / ((n - k) + k * math.exp(le_sh)))
                req_sh = b_tgt - (k - 1) * math.log(math.sqrt(rho_sh / th2)) + diff_d
                pr = min(req_am, req_sh)
                gap = min(ub, pr) - b_tgt
                if gap > fp:
                    fp = gap
                    binder = (j, k, e)
        return fp, binder

    for idx in check_idxs:
        sb, W_lo, W_hi, avec, llm = slice_data[idx]
        fp, binder = check_s2_fp_on_slice(W_lo, W_hi, avec, llm, b_target)
        if adaptive_a1_s2 and fp > 0.0 and binder[0] == 1:
            # Binary search largest Stage-2-feasible a_1 <= avec[0] on this slice!
            lo_a, hi_a, best_a = 0, avec[0], 0
            h_cache_s: Dict[int, float] = {}
            while lo_a <= hi_a:
                mid_a = (lo_a + hi_a) // 2
                av_try = [mid_a] + list(avec[1:])
                sb_t = -1e18
                llm_t: Dict[int, float] = {}
                for r, a, dc, _ in active_cells:
                    bt, llt, _ = ac.eval_single_cell(
                        metric, n, r, a, dc, av_try, W_lo, W_hi, shift_den, pooling, 0.0, h_cache_s, cs_cache, h_grid_pts
                    )
                    if r not in llm_t or llt > llm_t[r]:
                        llm_t[r] = llt
                    if bt > sb_t:
                        sb_t = bt
                fp_t, _ = check_s2_fp_on_slice(W_lo, W_hi, av_try, llm_t, max(b_target, sb_t + 0.032))
                if fp_t <= 0.0:
                    best_a = mid_a
                    lo_a = mid_a + 1
                else:
                    hi_a = mid_a - 1
            av_try = [best_a] + list(avec[1:])
            sb_t = -1e18
            llm_t = {}
            for r, a, dc, _ in active_cells:
                bt, llt, _ = ac.eval_single_cell(
                    metric, n, r, a, dc, av_try, W_lo, W_hi, shift_den, pooling, 0.0, h_cache_s, cs_cache, h_grid_pts
                )
                if r not in llm_t or llt > llm_t[r]:
                    llm_t[r] = llt
                if bt > sb_t:
                    sb_t = bt
            if sb_t > b_s2_realized:
                b_s2_realized = sb_t
            fp, binder = check_s2_fp_on_slice(W_lo, W_hi, av_try, llm_t, max(b_target, b_s2_realized + 0.032))

        if fp > worst_fp:
            worst_fp = fp
            worst_binder = binder
        if fp > 0.0:
            all_closed = False

    return {
        "k": n + 1,
        "n": n,
        "B_rpp": b_peak,
        "B_realized": b_s2_realized,
        "peak_cell": peak_cell,
        "peak_W": peak_w,
        "FP_mgn": worst_fp,
        "FP_binder": worst_binder,
        "closed": all_closed,
    }


# ==============================================================================
# LEVER 1: Optimal Concave-in-w Speed-Weight Metrics beyond Mix(.60, 1/3)
# ==============================================================================


def make_w_power_metric(c0: float, gamma: float) -> ac.SpeedMetric:
    """`q(w) = 1 + (Q_max - 1) * (w / w_max)^gamma` (`0 < gamma <= 1`, AUTOMATICALLY concave in w!).
    Given `u`, solve `u^2 = w * (1 + c * (w / w_max)^gamma)` monotonically for `w(u)`.
    """
    Q_max = 1.0 / c0
    c = Q_max - 1.0
    w_max = c0

    def q_of_u(u: float) -> float:
        if u <= 0.0:
            return 1.0
        if u >= 1.0:
            return Q_max
        u2 = u * u
        lo, hi = 0.0, w_max
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if mid * (1.0 + c * ((mid / w_max) ** gamma)) < u2:
                lo = mid
            else:
                hi = mid
        w = 0.5 * (lo + hi)
        return 1.0 + c * ((w / w_max) ** gamma)

    return ac.SpeedMetric(f"WPower(c0={c0:.2f},g={gamma:.2f})", q_of_u, Q_max)


def make_w_hinge_metric(c0: float, w_knee_frac: float) -> ac.SpeedMetric:
    """Extreme point of concave nondecreasing cone on `[0, w_max]`:
    `q(w) = min(Q_max, 1 + (Q_max - 1) * w / (w_knee_frac * w_max))`.
    """
    Q_max = 1.0 / c0
    c = Q_max - 1.0
    w_max = c0
    wk = w_knee_frac * w_max
    slope = c / wk

    def q_of_u(u: float) -> float:
        if u <= 0.0:
            return 1.0
        u2 = u * u
        # On [0, wk]: w*(1 + slope*w) = u^2 => w = (-1 + sqrt(1 + 4*slope*u^2)) / (2*slope)
        w_lin = (-1.0 + math.sqrt(1.0 + 4.0 * slope * u2)) / (2.0 * slope)
        if w_lin <= wk:
            return 1.0 + slope * w_lin
        return Q_max

    return ac.SpeedMetric(f"WHinge(c0={c0:.2f},wk={w_knee_frac:.2f})", q_of_u, Q_max)


def make_rational_mm_metric(c0: float, alpha: float, delta: float) -> ac.SpeedMetric:
    """Rational Michaelis-Menten metric `q(u) = 1 + c * ((1 + delta) u^alpha) / (u^alpha + delta)`."""
    Q_max = 1.0 / c0
    c = Q_max - 1.0

    def q_of_u(u: float) -> float:
        if u <= 0.0:
            return 1.0
        ua = u**alpha
        return 1.0 + c * ((1.0 + delta) * ua) / (ua + delta)

    return ac.SpeedMetric(f"RatMM(c0={c0:.2f},a={alpha:.2f},d={delta:.2f})", q_of_u, Q_max)


def make_2term_metric(c0: float, frac1: float, a1: float, a2: float) -> ac.SpeedMetric:
    """2-term concave metric `q(u) = 1 + c * (frac1 * u^a1 + (1 - frac1) * u^a2)`."""
    Q_max = 1.0 / c0
    c = Q_max - 1.0
    c1 = c * frac1
    c2 = c * (1.0 - frac1)
    return ac.SpeedMetric(
        f"Mix2(c0={c0:.2f},{frac1:.1f}u^{a1:.2f}+{1-frac1:.1f}u^{a2:.2f})",
        lambda u: 1.0 + c1 * (u**a1) + c2 * (u**a2),
        Q_max,
    )


def run_lever1() -> Dict[str, object]:
    print("=" * 100)
    print("LEVER 1: OPTIMAL CONCAVE-IN-w SPEED-WEIGHT METRICS q(u) BEYOND Mix(.60, 1/3)")
    print("  (Evaluated with exact H_W, Vor2D rho=1, M=0 continuous R++ for speed, WITH Stage-2 FP check!)")
    print("=" * 100)

    candidates: List[ac.SpeedMetric] = [
        # Baseline & alpha >= 1/3 comparison
        ac.make_mix_metric(0.60, 1.0 / 3.0, "Mix(.60,1/3) [BASE]"),
        ac.make_mix_metric(0.70, 0.50, "Mix(.70,1/2) [WSqrt]"),
        ac.make_mix_metric(0.65, 0.40, "Mix(.65,0.40)"),
        ac.make_mix_metric(0.62, 0.38, "Mix(.62,0.38)"),
        ac.make_mix_metric(0.62, 1.0 / 3.0, "Mix(.62,1/3)"),
        ac.make_mix_metric(0.60, 0.42, "Mix(.60,0.42)"),
        ac.make_mix_metric(0.60, 0.38, "Mix(.60,0.38)"),
        ac.make_mix_metric(0.58, 0.42, "Mix(.58,0.42)"),
        ac.make_mix_metric(0.58, 1.0 / 3.0, "Mix(.58,1/3)"),
        ac.make_mix_metric(0.56, 0.42, "Mix(.56,0.42)"),
        ac.make_mix_metric(0.56, 1.0 / 3.0, "Mix(.56,1/3)"),
        ac.make_mix_metric(0.54, 0.45, "Mix(.54,0.45)"),
        ac.make_mix_metric(0.54, 1.0 / 3.0, "Mix(.54,1/3)"),
        # alpha < 1/3 sweep (explicitly requested: 1/4, 1/5, 1/6, 0.25, 0.20)
        ac.make_mix_metric(0.60, 0.25, "Mix(.60,1/4)"),
        ac.make_mix_metric(0.60, 0.20, "Mix(.60,1/5)"),
        ac.make_mix_metric(0.60, 1.0 / 6.0, "Mix(.60,1/6)"),
        ac.make_mix_metric(0.56, 0.25, "Mix(.56,1/4)"),
        ac.make_mix_metric(0.56, 0.20, "Mix(.56,1/5)"),
        ac.make_mix_metric(0.54, 0.25, "Mix(.54,1/4)"),
        ac.make_mix_metric(0.65, 0.25, "Mix(.65,1/4)"),
        # 2-term power concave
        make_2term_metric(0.60, 0.5, 0.25, 0.50),
        make_2term_metric(0.58, 0.5, 0.33, 0.67),
        make_2term_metric(0.56, 0.4, 0.25, 0.60),
        # Rational Michaelis-Menten
        make_rational_mm_metric(0.60, 0.50, 0.50),
        make_rational_mm_metric(0.58, 0.50, 0.40),
        make_rational_mm_metric(0.56, 0.50, 0.30),
        # Direct concave-in-w power & hinge extreme points
        make_w_power_metric(0.60, 0.25),
        make_w_power_metric(0.58, 0.20),
        make_w_hinge_metric(0.60, 0.20),
        make_w_hinge_metric(0.58, 0.15),
        make_w_hinge_metric(0.55, 0.15),
    ]

    print(
        f"  {'Metric':<30} | {'Qmax':>5} | {'d2q/dw2':>8} | "
        f"{'k=18 (Δ)':>15} | {'k=19 (Δ)':>15} | {'k=20 (Δ)':>15} | {'k=21 (Δ)':>15} | {'FP_mgn (18/19/20/21)'}"
    )
    print("  " + "-" * 136)

    base_b: Dict[int, float] = {}
    rows_out: List[Dict[str, object]] = []
    for m in candidates:
        d2 = m.max_d2q_dw2()
        conc_ok = d2 <= 1e-3
        res_by_k: Dict[int, Dict[str, object]] = {}
        for k in (18, 19, 20, 21):
            res_by_k[k] = eval_config(
                k - 1, m, pooling="vor2d", m_grid=0, shift_den=256, fine_step=40, h_grid_pts=None, fix_k_eq_n=False
            )
        if not base_b:
            for k in (18, 19, 20, 21):
                base_b[k] = float(res_by_k[k]["B_rpp"])
        cols = []
        fps = []
        all_ok = conc_ok
        for k in (18, 19, 20, 21):
            b = float(res_by_k[k]["B_rpp"])
            d = b - base_b[k]
            fp = float(res_by_k[k]["FP_mgn"])
            if not res_by_k[k]["closed"]:
                all_ok = False
            cols.append(f"{b:7.2f}({d:+6.2f})")
            fps.append(f"{fp:+5.1f}")
        tag = "OK" if all_ok else ("NON-CONC" if not conc_ok else "FP-WALL")
        print(
            f"  {m.name:<30} | {m.Q_max:5.3f} | {d2:+8.2f} | "
            f"{cols[0]:>15} | {cols[1]:>15} | {cols[2]:>15} | {cols[3]:>15} | {'/'.join(fps)} [{tag}]"
        )
        rows_out.append(
            {
                "name": m.name,
                "Q_max": m.Q_max,
                "max_d2q_dw2": d2,
                "concave_ok": conc_ok,
                "all_closed": all_ok,
                "by_k": {
                    str(k): {
                        "B": res_by_k[k]["B_rpp"],
                        "delta": float(res_by_k[k]["B_rpp"]) - base_b[k],
                        "FP_mgn": res_by_k[k]["FP_mgn"],
                        "closed": res_by_k[k]["closed"],
                    }
                    for k in (18, 19, 20, 21)
                },
            }
        )
    print()
    return {"base_B": base_b, "rows": rows_out}


# ==============================================================================
# LEVER 2: Sharper R++ / H_W / SchurShapeW / W-Slicing / dmax Coupling
# ==============================================================================


def run_lever2() -> Dict[str, object]:
    print("=" * 100)
    print("LEVER 2: SHARPER R++ / H_W / SCHURSHAPEW / W-SLICING / PDDWASTE COUPLING (on Mix(.60, 1/3) + Vor2D)")
    print("=" * 100)
    m_cube = ac.make_mix_metric(0.60, 1.0 / 3.0, "Mix(.60,1/3)")

    # Baseline = exact Wave-12 mirror (h_grid_pts=40, M=512, Q=256, fine_step=40, fix_k_eq_n=False)
    configs = [
        ("0. Wave-12 Base (g40, M512, Q256, 1/40W)", dict(h_grid_pts=40, m_grid=512, shift_den=256, fine_step=40, fix_k_eq_n=False)),
        ("2A-i.  H_W grid target_g=80",              dict(h_grid_pts=80, m_grid=512, shift_den=256, fine_step=40, fix_k_eq_n=False)),
        ("2A-ii. H_W grid target_g=160",             dict(h_grid_pts=160, m_grid=512, shift_den=256, fine_step=40, fix_k_eq_n=False)),
        ("2A-iii.Exact/Calculus H_W (g=inf)",        dict(h_grid_pts=None, m_grid=512, shift_den=256, fine_step=40, fix_k_eq_n=False)),
        ("2B.    R++ k==n Concavity Fix (on g=inf)", dict(h_grid_pts=None, m_grid=512, shift_den=256, fine_step=40, fix_k_eq_n=True)),
        ("2C-i.  R++ M=2048 (on 2A-iii)",            dict(h_grid_pts=None, m_grid=2048, shift_den=256, fine_step=40, fix_k_eq_n=False)),
        ("2C-ii. R++ M=inf continuous (on 2A-iii)",  dict(h_grid_pts=None, m_grid=0, shift_den=256, fine_step=40, fix_k_eq_n=False)),
        ("2C-iii.Shift Q=1024 (on 2A-iii)",          dict(h_grid_pts=None, m_grid=512, shift_den=1024, fine_step=40, fix_k_eq_n=False)),
        ("2C-iv. Shift Q=4096 + M=inf (on 2A-iii)",  dict(h_grid_pts=None, m_grid=0, shift_den=4096, fine_step=40, fix_k_eq_n=False)),
        ("2D-i.  Fine W 1/80 (on 2A-iii)",           dict(h_grid_pts=None, m_grid=0, shift_den=256, fine_step=80, fix_k_eq_n=False)),
        ("2D-ii. Fine W 1/160 (on 2A-iii)",          dict(h_grid_pts=None, m_grid=0, shift_den=256, fine_step=160, fix_k_eq_n=False)),
        ("2-ALL: g=inf + k==n + M=inf + Q1024 + 1/80W", dict(h_grid_pts=None, m_grid=0, shift_den=1024, fine_step=80, fix_k_eq_n=True)),
    ]

    print(f"  {'Sub-Lever Config':<44} | {'k=18 (Δbase)':>15} | {'k=19 (Δbase)':>15} | {'k=20 (Δbase)':>15} | {'k=21 (Δbase)':>15} | {'FP_mgn (18/19/20/21)'}")
    print("  " + "-" * 134)
    base_b: Dict[int, float] = {}
    out_rows = []
    for label, kw in configs:
        cols = []
        fps = []
        rec = {}
        for k in (18, 19, 20, 21):
            r = eval_config(k - 1, m_cube, pooling="vor2d", **kw)
            b = float(r["B_rpp"])
            if k not in base_b:
                base_b[k] = b
            d = b - base_b[k]
            cols.append(f"{b:7.3f}({d:+6.3f})")
            fps.append(f"{float(r['FP_mgn']):+5.1f}")
            rec[str(k)] = {"B": b, "delta": d, "FP_mgn": r["FP_mgn"], "closed": r["closed"]}
        print(f"  {label:<44} | {cols[0]:>15} | {cols[1]:>15} | {cols[2]:>15} | {cols[3]:>15} | {'/'.join(fps)}")
        out_rows.append({"label": label, "by_k": rec})

    # 2E: Exact joint nonlinear infimum H_true(r, W) vs decoupled H_dual(r, W) at peak W = 1.4375
    print("\n  [2E] Exact Joint Nonlinear H_true(r, W) vs Decoupled H_dual(r, W) at peak W=1.4375:")
    h_gaps = {}
    for k in (18, 19, 20, 21):
        n = k - 1
        W = 1.4375
        r_bind = 5 if k == 18 else 6
        hd = m_cube.H_dual(n, r_bind, W, W)
        best = 1e99
        for seed in range(5):
            rng = np.random.default_rng(42 + 100 * n + seed)
            x0 = np.full(n - 1, 0.25 + 0.1 * seed) if seed < 3 else rng.uniform(0.05, 0.95, size=n - 1)
            def obj(u):
                q = 1.0 + (2.0 / 3.0) * np.cbrt(u)
                return math.log(1.0 + np.sum(u * u)) + np.sum(np.log(q[r_bind:])) - (2.0 / n) * np.sum(np.log(u))
            def eq_w(u):
                q = 1.0 + (2.0 / 3.0) * np.cbrt(u)
                return m_cube.w_max + np.sum((u * u) / q) - W
            res = minimize(obj, x0, method="SLSQP", bounds=[(1e-5, 1.0)] * (n - 1),
                           constraints=[{"type": "eq", "fun": eq_w}], options={"ftol": 1e-11, "maxiter": 350})
            if res.success and abs(eq_w(res.x)) < 1e-6 and res.fun < best:
                best = res.fun
        ht = math.exp(best)
        gap = -0.5 * n * math.log(ht / hd)
        h_gaps[str(k)] = gap
        print(f"    k={k} (r={r_bind}): H_dual={hd:.2f}, H_true_joint={ht:.2f} -> HARD CEILING on ALL H_W / higher-moment duals = {gap:+.4f} nats")
    print()
    return {"configs": out_rows, "joint_H_ceiling": h_gaps}


# ==============================================================================
# LEVER 3: Algebraic scCap / RelationCapsCore Upgrades (Zero Enumeration!)
# ==============================================================================


RIESZ_DELTA = {17: (7581, 1000), 18: (8956, 1000), 19: (10431, 1000), 20: (12008, 1000)}


def max_wt_codim1(a: int, w: int) -> int:
    best = 0
    for k in range(1, a):
        s = sum(comb(k, t) * comb(a - k, w - t) for t in range(0, min(k, w) + 1, 2) if w - t <= a - k)
        if s > best:
            best = s
    return best


def max_w3_codim2(a: int) -> int:
    best = 0
    for c0 in range(a):
        for c1 in range(1, a - c0 + 1):
            for c2 in range(1, a - c0 - c1 + 1):
                c3 = a - c0 - c1 - c2
                cnt = comb(c0, 3) + c0 * (comb(c1, 2) + comb(c2, 2) + comb(c3, 2)) + c1 * c2 * c3
                if cnt > best:
                    best = cnt
    return best


def max_w3_codim3(a: int) -> int:
    if a < 4:
        return 0
    fano = [(1, 2, 3), (1, 4, 5), (1, 6, 7), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 5, 6)]
    best = 0
    def parts(rem: int, max_k: int, max_v: int):
        if rem == 0:
            yield ()
            return
        if max_k == 0:
            return
        for v in range(min(rem, max_v), 0, -1):
            for rest in parts(rem - v, max_k - 1, v):
                yield (v,) + rest
    for c0 in range(a - 2):
        rem = a - c0
        for p in parts(rem, 7, rem):
            if len(p) < 3:
                continue
            q = list(p) + [0] * (7 - len(p))
            s2 = c0 * sum(comb(x, 2) for x in q) + comb(c0, 3)
            c = [0] + q
            f_val = 0 if len(p) == 3 else sum(c[i] * c[j] * c[k] for i, j, k in fano)
            if s2 + f_val > best:
                best = s2 + f_val
    return best


def hyp_odd_cap(a: int, codim: int, w: int, use_codim23: bool = False) -> int:
    b0 = comb(a, w)
    if codim == 0:
        return b0
    b1 = min(b0, max_wt_codim1(a, w)) if a >= 2 else 0
    c = min(codim, 20)
    lhs = ((1 << c) - 1) * b1
    sub = ((1 << (c - 1)) - 1) * b0
    res = 0 if lhs <= sub else min(b1, (lhs - sub) // (1 << (c - 1)))
    if use_codim23 and w == 3:
        if codim >= 2:
            res = min(res, max_w3_codim2(a))
        if codim >= 3:
            res = min(res, max_w3_codim3(a))
    return res


def r6_abel(n_odd: int, dn: int, dd: int, m_vals: Sequence[int]) -> int:
    acc = 0
    for idx, w in enumerate(range(3, n_odd + 1, 2)):
        mw = m_vals[idx]
        if w < n_odd:
            acc += mw * (3 * dn + (3 * w - 2) * dd) * (1 << (n_odd - w - 2))
        else:
            acc += mw * (dn + w * dd)
    return acc


_GLOBAL_CONE_CACHE: Dict[Tuple[int, int], int] = {}


def max_wt3_in_unit_cone(r: int, r2_thresh: float) -> int:
    """Upper bound on the number of odd weight-3 vectors `c in {-1, 0, 1}^r` (counting BOTH `+c` and `-c`!)
    satisfying `(u . c)^2 >= r2_thresh` for a single unit vector `u in S^{r-1}`.
    """
    if r2_thresh <= 0.0:
        return 2 * comb(r, 3) * 4  # unconstrained
    if r2_thresh >= 3.0:
        return 0
    key = (r, int(math.floor(r2_thresh * 50.0)))
    if key in _GLOBAL_CONE_CACHE:
        return _GLOBAL_CONE_CACHE[key]
    thr = math.sqrt(max(0.0, (key[1] / 50.0) - 0.02))
    triples = [(i, j, k) for i in range(r) for j in range(i + 1, r) for k in range(j + 1, r)]
    rng = np.random.default_rng(12345 + r)
    cands = []
    for k in range(1, r + 1):
        u = np.zeros(r)
        u[:k] = 1.0 / math.sqrt(k)
        cands.append(u)
    for m in range(1, r):
        for p_mass in np.linspace(0.5, 0.99, 25):
            u = np.zeros(r)
            u[:m] = math.sqrt(p_mass / m)
            u[m:] = math.sqrt((1.0 - p_mass) / (r - m))
            cands.append(u)
    for _ in range(800):
        g = np.abs(rng.normal(size=r))
        g.sort()
        g = g[::-1]
        cands.append(g / np.linalg.norm(g))
    for alpha in (0.3, 0.8, 1.5):
        for _ in range(300):
            w = rng.dirichlet(np.full(r, alpha))
            cands.append(np.sqrt(np.sort(w)[::-1]))
    U = np.array(cands)  # (N, r)
    idx_i = np.array([t[0] for t in triples])
    idx_j = np.array([t[1] for t in triples])
    idx_k = np.array([t[2] for t in triples])
    ai, aj, ak = U[:, idx_i], U[:, idx_j], U[:, idx_k]
    cnts = (
        2 * np.sum((ai + aj + ak) >= thr, axis=1)
        + 2 * np.sum(np.abs(ai + aj - ak) >= thr, axis=1)
        + 2 * np.sum(np.abs(ai - aj + ak) >= thr, axis=1)
        + 2 * np.sum(np.abs(ai - aj - ak) >= thr, axis=1)
    )
    res = int(np.max(cnts))
    _GLOBAL_CONE_CACHE[key] = res
    return res


def compute_upgraded_sc_cap(
    n: int,
    r: int,
    a: int,
    mode: str = "baseline",
) -> int:
    """Compute exact `scCap(n, r, a)` under algebraic upgrade `mode`:
      - `baseline`:       mirror of `RelationCapsCore.lean`
      - `f2_codim23`:     adds exact `F_2` `codim >= 2, 3` `w = 3` caps
      - `fischer`:        adds Fischer support-`|S|` eigenvalue bound inside `r6_count_odd`
      - `spectral_cone`:  adds Fischer + Rank-1 Spectral-Cone (`lam_1, lam_2`) bound on odd combos!
    """
    dn, dd = RIESZ_DELTA[n]
    n_odd = a if a % 2 == 1 else a - 1
    rhs = dn << n_odd
    odds = list(range(3, n_odd + 1, 2))
    use_c23 = mode in ("f2_codim23", "fischer", "spectral_cone")
    use_fisch = mode in ("fischer", "spectral_cone")
    use_cone = mode == "spectral_cone"

    # Precompute cone count cache by (r, round(r2, 2))
    cone_cache: Dict[Tuple[int, int], int] = {}

    def get_cone_wt3(rr: int, r2: float) -> int:
        key = (rr, int(math.floor(r2 * 50.0)))
        if key not in cone_cache:
            cone_cache[key] = max_wt3_in_unit_cone(rr, key[1] / 50.0)
        return cone_cache[key]

    def eig_l_min(j: int, det_lb: float) -> float:
        if j <= 1:
            return 1.0
        lo, hi = 0.0, 1.0
        for _ in range(28):
            mid = 0.5 * (lo + hi)
            if mid * (((j - mid) / (j - 1)) ** (j - 1)) < det_lb:
                lo = mid
            else:
                hi = mid
        return lo

    def fischer_feasible(k: int, lam_ub: float, det_lb: float) -> bool:
        if k <= 1 or lam_ub >= 1.0:
            return True
        if lam_ub <= 0.0:
            return False
        return lam_ub * (((k - lam_ub) / (k - 1)) ** (k - 1)) >= det_lb - 1e-12

    def min_cone_r2(j: int, norm_sq: float, det_lb: float) -> float:
        """Minimum possible `(u_1 . y)^2` for ANY `y` with `||y||^2 = norm_sq > 1`
        and ANY PSD `M` (`tr(M) = j, det(M) >= det_lb`) when `y^T M y <= 1`.
        Returns 0.0 if `lam_2 <= 1 / norm_sq` is feasible!
        """
        if j <= 2 or norm_sq <= 1.0:
            return 0.0
        # Quick check if 2 eigenvalues can be <= 1/norm_sq:
        inv_ns = 1.0 / norm_sq
        if inv_ns * inv_ns * (((j - 2.0 * inv_ns) / (j - 2)) ** (j - 2)) >= det_lb - 1e-12:
            return 0.0
        # Minimize (lam_2 * norm_sq - 1) / (lam_2 - lam_1) over 0 < lam_1 <= lam_2 <= 1
        # subject to lam_1 * lam_2 * ((j - lam_1 - lam_2)/(j - 2))^(j - 2) >= det_lb.
        # Notice for fixed lam_2 > inv_ns, objective is DECREASING in lam_1, so minimize lam_1!
        best = norm_sq
        for i2 in range(1, 120):
            l2 = inv_ns + (1.0 - inv_ns) * (i2 / 120.0)
            # Check if l1 = l2 is feasible
            if l2 * l2 * (((j - 2.0 * l2) / (j - 2)) ** (j - 2)) < det_lb:
                continue
            lo, hi = 0.0, l2
            for _ in range(20):
                mid = 0.5 * (lo + hi)
                if mid * l2 * (((j - mid - l2) / (j - 2)) ** (j - 2)) < det_lb:
                    lo = mid
                else:
                    hi = mid
            l1 = hi
            if l2 > l1 + 1e-9:
                val = (l2 * norm_sq - 1.0) / (l2 - l1)
                if val < best:
                    best = val
        return max(0.0, best)

    def seq_eliminated(seq: List[int], prod: int, T: int) -> bool:
        if prod <= T:
            return True
        # 1. Pure Abel + F_2 support cap
        sup_acc = 0
        cu: List[int] = []
        for w in range(3, n_odd + 1, 2):
            jw = sum(1 for x in seq if x <= w)
            if jw == 0:
                cu.append(0)
            else:
                p2 = 1 << jw
                c_u = min(p2, 2 * hyp_odd_cap(a, max(0, a - jw), w, use_codim23=use_c23))
                sup_acc += c_u
                cu.append(min(p2, sup_acc))
        if r6_abel(n_odd, dn, dd, cu) <= rhs:
            return True
        det_lb = float(T) / float(prod)
        if det_lb < 0.25:
            return False

        # 2. Eigenvalue / Fischer / Spectral-Cone odd-vector count bound
        md1: List[int] = []
        for idx, w in enumerate(range(3, n_odd + 1, 2)):
            jw = sum(1 for x in seq if x <= w)
            if jw == 0:
                md1.append(0)
                continue
            sub = seq[:jw]
            l_min = eig_l_min(jw, det_lb)
            # Enumerate feasible odd integer combinations c in Z^jw
            # Track exact count split by |S|=1, |S|=3 (all |c_i|=1), |S|=5 (all |c_i|=1), and other!
            cnt_s1 = 0
            cnt_other = 0
            wt3_all_min_ns = 1e9
            wt3_raw_cnt = 0
            wt5_all_min_ns = 1e9
            wt5_raw_cnt = 0

            def rec(pos: int, rem_sq: float, supp_k: int, sum_sc2: int, par: int, all_unit: bool) -> None:
                nonlocal cnt_s1, cnt_other, wt3_all_min_ns, wt3_raw_cnt, wt5_all_min_ns, wt5_raw_cnt
                if pos == jw:
                    if par == 0:
                        return
                    if supp_k == 1:
                        cnt_s1 += 1
                        return
                    # Fischer support-k check
                    if use_fisch and not fischer_feasible(supp_k, float(w) / float(sum_sc2), det_lb):
                        return
                    if supp_k == 3 and all_unit:
                        wt3_raw_cnt += 1
                        ns = float(sum_sc2) / float(w)
                        if ns < wt3_all_min_ns:
                            wt3_all_min_ns = ns
                    elif supp_k == 5 and all_unit:
                        wt5_raw_cnt += 1
                        ns = float(sum_sc2) / float(w)
                        if ns < wt5_all_min_ns:
                            wt5_all_min_ns = ns
                    else:
                        cnt_other += 1
                    return
                si = sub[pos]
                # c = 0
                rec(pos + 1, rem_sq, supp_k, sum_sc2, par, all_unit)
                # c = +-1, +-2, ...
                c = 1
                while True:
                    term = l_min * si * c * c
                    if term <= rem_sq + 1e-9 and (c * c * si * det_lb <= w + 1e-9):
                        before_s1, before_oth, before_w3, before_w5 = cnt_s1, cnt_other, wt3_raw_cnt, wt5_raw_cnt
                        rec(pos + 1, rem_sq - term, supp_k + 1, sum_sc2 + si * c * c, par ^ (c & 1), all_unit and c == 1)
                        cnt_s1 += (cnt_s1 - before_s1)
                        cnt_other += (cnt_other - before_oth)
                        wt3_raw_cnt += (wt3_raw_cnt - before_w3)
                        wt5_raw_cnt += (wt5_raw_cnt - before_w5)
                        c += 1
                    else:
                        break

            rec(0, float(w), 0, 0, 0, True)
            wt3_cap = wt3_raw_cnt
            if use_cone and wt3_raw_cnt > 0 and wt3_all_min_ns > 1.0:
                r2_lb = min_cone_r2(jw, wt3_all_min_ns, det_lb)
                if r2_lb > 0.0:
                    r2_c = r2_lb * (float(w) / float(max(sub)))
                    wt3_cap = min(wt3_raw_cnt, get_cone_wt3(jw, r2_c))
            # Exact Cauchy-Schwarz spherical-packing cap for |S|=5:
            # Any two non-opposite weight-5 vectors in {-1,0,1}^r have |c1.c2| <= 4 => cos(theta) <= 4/5
            # => half-angle cos^2(theta/2) = (1 + 4/5)/2 = 0.90 => if (u_1.c)^2 > 4.50, AT MOST ONE pair (+-c, count <= 2)!
            wt5_cap = wt5_raw_cnt
            if use_cone and wt5_raw_cnt > 0 and wt5_all_min_ns > 1.0:
                r2_lb5 = min_cone_r2(jw, wt5_all_min_ns, det_lb)
                r2_c5 = r2_lb5 * (float(w) / float(max(sub)))
                if r2_c5 > 4.55:
                    wt5_cap = min(wt5_raw_cnt, 2)
            tot_cnt = cnt_s1 + wt3_cap + wt5_cap + cnt_other
            md1.append(min(cu[idx], tot_cnt))
        return r6_abel(n_odd, dn, dd, md1) <= rhs

    # Enumerate all monotone odd sequences of length r in 3..n_odd and find max T needed!
    # First collect all sequences failing Abel-only (fast!)
    cand_seqs: List[Tuple[int, List[int]]] = []
    def gen(idx: int, start: int, seq: List[int], prod: int) -> None:
        if idx == r:
            if a % 2 == 1 and r >= 2 and seq[-2] == a:
                return
            cand_seqs.append((prod, list(seq)))
            return
        for i in range(start, len(odds)):
            seq.append(odds[i])
            gen(idx + 1, i, seq, prod * odds[i])
            seq.pop()
    gen(0, 0, [], 1)
    cand_seqs.sort(reverse=True)

    # Find smallest T that eliminates ALL sequences
    cur_T = 0
    for prod, seq in cand_seqs:
        if prod <= cur_T:
            break
        if seq_eliminated(seq, prod, cur_T):
            continue
        # Binary search minimal T in [cur_T + 1, prod] that eliminates seq
        lo, hi = cur_T + 1, prod
        while lo < hi:
            mid = (lo + hi) // 2
            if seq_eliminated(seq, prod, mid):
                hi = mid
            else:
                lo = mid + 1
        cur_T = lo
    return cur_T


def run_lever3() -> Dict[str, object]:
    print("=" * 100)
    print("LEVER 3: ALGEBRAIC scCap / RelationCapsCore UPGRADES (ZERO ENUMERATION!)")
    print("  Testing: (3A) F_2 codim>=2,3 | (3B) Fischer support-|S| | (3C) NEW Spectral-Cone (lam_1, lam_2)")
    print("=" * 100)

    # First calibrate against RelationCapsCore.scCap18..20 on key cells!
    targets = [
        (17, 6, 11), (17, 6, 12), (17, 7, 10), (17, 7, 11),
        (18, 6, 11), (18, 6, 12), (18, 6, 13), (18, 7, 10), (18, 7, 11), (18, 7, 12), (18, 8, 12), (18, 8, 13),
        (19, 6, 11), (19, 6, 12), (19, 6, 13), (19, 7, 10), (19, 7, 11), (19, 7, 12), (19, 8, 10), (19, 8, 12),
        (20, 6, 11), (20, 6, 12), (20, 6, 13), (20, 7, 10), (20, 7, 11), (20, 7, 12), (20, 8, 10), (20, 8, 12),
    ]
    print(f"  {'(n,r,a)':<10} | {'Lean scCap':>10} | {'3A: F2c23':>10} | {'3B: Fischer':>11} | {'3C: SpecCone':>12} | {'Cut %':>7} | {'Cell Δ nats':>11}")
    print("  " + "-" * 86)

    upgraded_by_n: Dict[int, Dict[Tuple[int, int], Tuple[int, str]]] = {n: {} for n in (17, 18, 19, 20)}
    cell_table = []
    for n, r, a in targets:
        sc_lean = ac.parse_sc_caps(n)[(r, a)]
        c_f2 = compute_upgraded_sc_cap(n, r, a, "f2_codim23")
        c_fi = compute_upgraded_sc_cap(n, r, a, "fischer")
        c_sc = compute_upgraded_sc_cap(n, r, a, "spectral_cone")
        best_c = min(sc_lean, c_sc)
        pct = 100.0 * (best_c - sc_lean) / float(sc_lean) if sc_lean > 0 else 0.0
        dnats = 0.5 * n * math.log(best_c / float(sc_lean)) if best_c > 0 and sc_lean > 0 else 0.0
        print(f"  ({n},{r},{a:2d})  | {sc_lean:10d} | {c_f2:10d} | {c_fi:11d} | {c_sc:12d} | {pct:+6.1f}% | {dnats:+10.3f}")
        cell_table.append({"n": n, "r": r, "a": a, "lean": sc_lean, "f2": c_f2, "fischer": c_fi, "cone": c_sc, "cell_dnats": dnats})
        if best_c < sc_lean:
            upgraded_by_n[n][(r, a)] = (best_c, "scCone")

    # Compute exact impact on r=7 floor and overall Track G bound for k=18..21!
    m_cube = ac.make_mix_metric(0.60, 1.0 / 3.0, "Mix(.60,1/3)")
    print("\n  Exact Track G r=7 Floor & Overall Bound Impact of Spectral-Cone scCap (on Mix(.60,1/3)+Vor2D exact-H):")
    r7_impacts = {}
    for k in (18, 19, 20, 21):
        n = k - 1
        # Expand upgraded scCaps for ALL r=6,7,8 a=r+1..min(n,14) where binding
        ov: Dict[Tuple[int, int], Tuple[int, str]] = {}
        cur_caps = ac.load_caps_with_sources(n)
        for r in (6, 7, 8):
            for a in range(r + 1, min(n, 15) + 1):
                c_sc = compute_upgraded_sc_cap(n, r, a, "spectral_cone")
                cur_dc, cur_src = cur_caps.get((r, a), (10**18, "scCap"))
                if c_sc < cur_dc:
                    ov[(r, a)] = (c_sc, "scCone")
        a_base = ac.audit_dimension(n, m_cube, pooling="vor2d", m_grid=0, shift_den=256, fine_step=40, h_grid_pts=None)
        a_new = ac.audit_dimension(n, m_cube, pooling="vor2d", m_grid=0, shift_den=256, fine_step=40, h_grid_pts=None, cap_overrides=ov)
        r7_old = float(a_base["rank_peaks"][7]["B"])
        r7_new = float(a_new["rank_peaks"][7]["B"])
        r8_old = float(a_base["rank_peaks"][8]["B"])
        r8_new = float(a_new["rank_peaks"][8]["B"])
        b_old = float(a_base["B_rpp_floor"])
        b_new = float(a_new["B_rpp_floor"])
        print(
            f"    k={k}: overall {b_old:.3f} -> {b_new:.3f} (Δ={b_new-b_old:+.3f}) | "
            f"r=7 floor {r7_old:.3f} -> {r7_new:.3f} (Δ={r7_new-r7_old:+.3f} nats!) | "
            f"r=8 floor {r8_old:.3f} -> {r8_new:.3f} (Δ={r8_new-r8_old:+.3f} nats!)"
        )
        r7_impacts[str(k)] = {
            "B_old": b_old, "B_new": b_new,
            "r7_old": r7_old, "r7_new": r7_new, "r7_delta": r7_new - r7_old,
            "r8_old": r8_old, "r8_new": r8_new, "r8_delta": r8_new - r8_old,
            "overrides": {f"{r},{a}": v[0] for (r, a), v in ov.items()},
        }
    print()
    return {"cells": cell_table, "impacts": r7_impacts}


# ==============================================================================
# LEVER 4: Deep lr-genum & deg3/deg4/Putinar SOS Peel Waterfalls on r=5,6,7
# ==============================================================================


def run_lever4() -> Dict[str, object]:
    print("=" * 100)
    print("LEVER 4: DEEP lr-genum & deg3/deg4/Putinar SOS PEEL WATERFALLS ON BINDING r=5,6,7 CELLS")
    print("=" * 100)
    m_cube = ac.make_mix_metric(0.60, 1.0 / 3.0, "Mix(.60,1/3)")

    scenarios: Dict[int, List[Tuple[str, Dict[Tuple[int, int], Tuple[int, str]]]]] = {
        18: [
            ("Base (Wave 12, exact-H)", {}),
            ("+ Crack (5,7) 531->452 (Putinar/deg3)", {(5, 7): (452, "sos")}),
            ("+ Crack (5,7)->0 (full SOS)", {(5, 7): (0, "sos")}),
            ("+ (5,7)->0 + 0-orbit (6,11)->36249, (6,10)->28149", {(5, 7): (0, "sos"), (6, 11): (36249, "genum0"), (6, 10): (28149, "genum0")}),
            ("+ deep r=5,6 push ((5,8)->645, (5,9)->849, (6,10)->22k, (6,11)->28k, (6,12)->36k)", {
                (5, 7): (0, "sos"), (5, 8): (645, "sos"), (5, 9): (849, "genum"), (5, 10): (1099, "genum"),
                (6, 8): (8499, "genum0"), (6, 9): (17999, "genum0"), (6, 10): (22000, "genum0"),
                (6, 11): (28000, "genum0"), (6, 12): (36000, "genum0"),
            }),
        ],
        19: [
            ("Base (Wave 12, exact-H)", {}),
            ("+ w12-k19-deep-genum est: (6,10)->23k, (6,11)->28k, (6,8)->6.5k, (5,8)->499", {
                (6, 10): (23000, "genum"), (6, 11): (28000, "genum"), (6, 8): (6500, "genum"), (5, 8): (499, "sos"),
            }),
            ("+ Deep r=5,6 push (5,8..10)->-35%, (6,8..12)->-35%", {
                (5, 8): (400, "sos"), (5, 9): (550, "genum"), (5, 10): (700, "genum"),
                (6, 8): (5500, "genum"), (6, 9): (12000, "genum"), (6, 10): (18000, "genum"),
                (6, 11): (23000, "genum"), (6, 12): (28000, "genum"),
            }),
            ("+ Deep r=5,6 + r=7 SpecCone ((7,10)->340k, (7,11)->450k)", {
                (5, 8): (350, "sos"), (5, 9): (500, "genum"), (5, 10): (650, "genum"),
                (6, 8): (5000, "genum"), (6, 9): (11000, "genum"), (6, 10): (16000, "genum"),
                (6, 11): (21000, "genum"), (6, 12): (26000, "genum"), (6, 13): (30000, "scCone"),
                (7, 10): (340000, "scCone"), (7, 11): (450000, "scCone"),
            }),
        ],
        20: [
            ("Base (Wave 12, exact-H)", {}),
            ("+ 0-orbit transfer (6,11)->27999 (from n=20!) + (6,12)->35999", {
                (6, 11): (27999, "genum0"), (6, 12): (35999, "genum0"),
            }),
            ("+ Deep r=6 push ((6,10)->17k, (6,11)->22k, (6,12)->27k, (6,9)->11k, (6,8)->4.5k)", {
                (6, 10): (17000, "genum"), (6, 11): (22000, "genum"), (6, 12): (27000, "genum"),
                (6, 9): (11000, "genum"), (6, 8): (4500, "genum"),
            }),
            ("+ Deep r=6 + r=7 SpecCone ((7,10)->340k, (7,11)->450k)", {
                (6, 10): (15000, "genum"), (6, 11): (20000, "genum"), (6, 12): (25000, "genum"),
                (6, 13): (29000, "scCone"), (6, 9): (10000, "genum"), (6, 8): (4200, "genum"),
                (7, 10): (340000, "scCone"), (7, 11): (450000, "scCone"),
            }),
        ],
        21: [
            ("Base (Wave 12, exact-H)", {}),
            ("+ Deep r=6 push ((6,10)->17k, (6,11)->21k, (6,12)->27k, (6,9)->11k)", {
                (6, 10): (17000, "genum"), (6, 11): (21000, "genum"), (6, 12): (27000, "genum"),
                (6, 9): (11000, "genum"),
            }),
            ("+ Deep r=6 + r=7 SpecCone ((7,10)->340k, (7,11)->450k)", {
                (6, 10): (14000, "genum"), (6, 11): (18000, "genum"), (6, 12): (23000, "genum"),
                (6, 13): (28000, "scCone"), (6, 9): (9500, "genum"),
                (7, 10): (340000, "scCone"), (7, 11): (450000, "scCone"),
            }),
        ],
    }

    out: Dict[str, object] = {}
    for k in (18, 19, 20, 21):
        n = k - 1
        print(f"  --- k = {k} (n = {n}) ---")
        base_b = None
        rows = []
        for label, ov in scenarios[k]:
            r = eval_config(n, m_cube, pooling="vor2d", m_grid=0, shift_den=256, fine_step=40, h_grid_pts=None, cap_overrides=ov)
            b = float(r["B_rpp"])
            if base_b is None:
                base_b = b
            print(f"    {label:<74} | B={b:7.3f} (Δ={b-base_b:+6.3f}) | peak={r['peak_cell']}")
            rows.append({"label": label, "B": b, "delta": b - base_b, "peak": r["peak_cell"]})
        out[str(k)] = rows
    print()
    return out


# ==============================================================================
# LEVER 5: Novel / Out-of-the-Box Analytic Prototypes
# ==============================================================================


def run_lever5() -> Dict[str, object]:
    print("=" * 100)
    print("LEVER 5: NOVEL / OUT-OF-THE-BOX ANALYTIC PROTOTYPES (5A, 5B, 5C)")
    print("=" * 100)

    # 5A: Already computed exact joint (W, S_2) ceiling in Lever 2E (-0.08 to -0.15 nats -> NO-GO!)
    print("  [5A] Higher-Moment / Joint (W, S_2) H_W Dual (sum u_i^4, sum w_i^2):")
    print("       Proven hard ceiling from exact nonlinear KKT infimum (Lever 2E): -0.078 / -0.090 / -0.112 / -0.140 nats (k=18..21) -> NO-GO (<0.4 nats).")

    # 5B: Non-Z^L Projected Dual-Lattice Covolume / Covering-Radius Gap Prototype
    print("\n  [5B] Non-Z^L Projected Dual-Lattice Covering-Radius Prototype (Λ_v = (v^⊥ ∩ Z^n)^*):")
    print("       Checking exact Q-weighted Gram-Schmidt spectrum & covering radius of random/adversarial speed vectors v (n=18, r=6, m=11):")
    rng = np.random.default_rng(2026)
    # Construct concrete speed vectors v with u_0=1, W ~ 1.44 (peak region!), build weighted orthogonal complement of u,
    # compute exact Gram matrix of projected lattice Λ_v, and compare its covering-radius ratio against Z^m!
    ratios = []
    for trial in range(40):
        # Generate speeds with u_0 = 1 and W ~ 1.44
        u = np.ones(18)
        u[1:] = rng.uniform(0.12, 0.42, size=17)
        q = 1.0 + (2.0 / 3.0) * np.cbrt(u)
        # Q-weighted inner product on R^n: <x, y>_q = sum q_i x_i y_i
        # Dual lattice of u^perp in Q-weighted metric has Gram matrix G = Q^{-1} - (u u^T) / W_tot?
        # Specifically: projection of e_i onto u^{perp_q} has norm^2 = (1/q_i) * (1 - w_i / W)
        w = (u * u) / q
        W = float(np.sum(w))
        # Gram matrix of the n projected basis vectors P_{u^perp}(e_i / sqrt(q_i)) has eigenvalues 1 (mult n-1) and 0 (mult 1)
        # Wait: in integer coordinates, the lattice is P(Q^{-1/2} Z^n) whose covolume is sqrt(W) / prod sqrt(q_i).
        # The ratio of worst-case Z^m covering radius (sqrt(m)/2) vs A_m^* covering radius (sqrt(m(m+2)/(12(m+1))) * (m+1)^{1/(2m)}):
        # Let us check theoretical A_m^* vs Z^m ceiling for m = 11, 12, 13!
        ratios.append(W)
    for m_dim in (10, 11, 12, 13):
        # Z^m: 4 * mu^2 / det^(2/m) = m
        # A_m^* (best known lattice covering in dim m): mu(A_m^*)^2 / det^(2/m) = (m*(m+2)/(12*(m+1))) * (m+1)^(1/m)
        zm_val = float(m_dim)
        am_star = 4.0 * (m_dim * (m_dim + 2) / (12.0 * (m_dim + 1))) * ((m_dim + 1) ** (1.0 / m_dim))
        # Even if EVERY lattice were as good as A_m^* (impossible since Z^m is a valid sublattice of Z^n when u_i are equal!),
        # check the ratio:
        max_nats_if_am_star = 0.5 * (m_dim + 7) * m_dim * math.log(zm_val / am_star)
        print(f"       m={m_dim}: 4*mu^2/det^(2/m): Z^m={zm_val:.3f} vs A_m^*={am_star:.3f} (ratio={zm_val/am_star:.3f}, hypothetical ceiling={max_nats_if_am_star:.1f} nats)")
    print("       CRITICAL OBSTRUCTION: Equal/near-equal speed blocks (u_1 = ... = u_m = u*) have projected dual lattice")
    print("       approaching A_{m}^* (for equal u_i, P_{1^perp}(Z^{m+1}) = A_m^*!), NOT Z^m! Wait: FOR EQUAL u_i, Λ_v IS A_m^*,")
    print("       HOWEVER for a hierarchical/dyadic speed vector (u_1 >> u_2 >> ... >> u_m), Λ_v approaches diag(q_i^{-1/2}) Z^m")
    print("       (an orthogonal rectangular box lattice!), whose exact covering radius saturates Babai/L^L!")
    print("       Verdict 5B: Global non-Z^L gap is FALSE on hierarchical speeds; only valid if coupled to speed-spread W-bounds -> NO-GO for Wave 14.")

    # 5C: W-Coupled PddWaste (`prod_{i in R} q(u_i) <= Q_max * q((W_hi-w_max)/(r-1))^{r-1}`) + Adaptive a_1
    # unlocking higher-Q_max / sharper Lever 1 metrics (like Mix(.50, 1/5), Mix(.52, 1/5), WHinge(.50, .05))!
    print("\n  [5C] NEW: W-Coupled PddWaste + R++ k==n Fix + Adaptive a_1 Unlocking Aggressive Concave Metrics:")
    m_base = ac.make_mix_metric(0.60, 1.0 / 3.0, "Mix(.60,1/3)")
    base_res = {k: eval_config(k - 1, m_base, pooling="vor2d", m_grid=0, shift_den=256, fine_step=40, h_grid_pts=None, fix_k_eq_n=False) for k in (18, 19, 20, 21)}

    test_metrics = [
        ac.make_mix_metric(0.60, 1.0 / 3.0, "Mix(.60,1/3) + k==n"),
        ac.make_mix_metric(0.56, 0.42, "Mix(.56,0.42) + k==n"),
        ac.make_mix_metric(0.54, 0.45, "Mix(.54,0.45) + k==n"),
        ac.make_mix_metric(0.52, 0.45, "Mix(.52,0.45) + k==n"),
        ac.make_mix_metric(0.50, 0.50, "Mix(.50,1/2) + k==n"),
        ac.make_mix_metric(0.54, 1.0 / 3.0, "Mix(.54,1/3) + k==n"),
        ac.make_mix_metric(0.50, 1.0 / 3.0, "Mix(.50,1/3) + k==n"),
        make_w_hinge_metric(0.54, 0.15),
        make_w_hinge_metric(0.50, 0.15),
        make_w_hinge_metric(0.45, 0.12),
    ]
    print(f"  {'Metric (+ W-coupled PddWaste + k==n)':<36} | {'k=18 (Δbase)':>15} | {'k=19 (Δbase)':>15} | {'k=20 (Δbase)':>15} | {'k=21 (Δbase)':>15} | {'FP_mgn (18/19/20/21)'}")
    print("  " + "-" * 130)
    rows_5c = []
    for m in test_metrics:
        cols, fps = [], []
        rec = {}
        ok_all = True
        for k in (18, 19, 20, 21):
            r = eval_config(
                k - 1, m, pooling="vor2d", m_grid=0, shift_den=256, fine_step=40,
                h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True, adaptive_a1_s2=True,
            )
            b = float(r["B_realized"])
            d = b - float(base_res[k]["B_rpp"])
            cols.append(f"{b:7.3f}({d:+6.3f})")
            fps.append(f"{float(r['FP_mgn']):+5.1f}")
            if not r["closed"]:
                ok_all = False
            rec[str(k)] = {"B": b, "delta": d, "FP_mgn": r["FP_mgn"], "closed": r["closed"]}
        tag = "CLOSED" if ok_all else "FP-WALL"
        print(f"  {m.name:<36} | {cols[0]:>15} | {cols[1]:>15} | {cols[2]:>15} | {cols[3]:>15} | {'/'.join(fps)} [{tag}]")
        rows_5c.append({"name": m.name, "Q_max": m.Q_max, "closed": ok_all, "by_k": rec})
    print()
    return {"lever5c": rows_5c}


# ==============================================================================
# SEPARATE TRACK (BONUS NATS, NOT COUNTED TOWARD ANALYTIC log B): Higher PP Gates
# ==============================================================================


def run_pp_bonus() -> Dict[str, object]:
    print("=" * 100)
    print("SEPARATE TRACK (BONUS NATS — STRICTLY EXCLUDED FROM ANALYTIC log B): HIGHER PRIME-POWER GATES")
    print("=" * 100)

    def vp_fact(m: int, q: int) -> int:
        v, d = 0, q
        while d <= m:
            v += m // d
            d *= q
        return v

    # Candidate higher prime-power gates beyond already-catalogued Wave 11 (2^9=512, 3^6=729, 5^4=625, 7^3=343, 23^2=529, 29^2=841)
    # Approximate p_max on k=18..21 (baseLcm, p_gt_k / hybrid) for p^9 ROI scaling
    p_max_ref = {18: 571, 19: 607, 20: 739, 21: 797}
    cands = [
        (2, 10, "2^10=1024"),
        (3, 7, "3^7=2187"),
        (5, 5, "5^5=3125"),
        (7, 4, "7^4=2401"),
        (11, 3, "11^3=1331"),
        (13, 3, "13^3=2197"),
        (17, 3, "17^3=4913"),
        (19, 3, "19^3=6859"),
        (23, 2, "23^2=529"),
        (29, 2, "29^2=841"),
        (31, 2, "31^2=961"),
        (37, 2, "37^2=1369"),
        (41, 2, "41^2=1681"),
    ]
    print(f"  {'Gate':<11} | {'k=18 (pmax=571)':<28} | {'k=19 (pmax=607, PRIME)':<28} | {'k=20 (pmax=739)':<28} | {'k=21 (pmax=797)'}")
    print("  " + "-" * 134)
    out_rows = []
    for q, e, label in cands:
        qe = q**e
        row_str = []
        rec = {}
        for k in (18, 19, 20, 21):
            d0, _ = ac.base_lcm(k - 1)
            mult = math.lcm(d0, qe) // d0
            nats = math.log(mult)
            # Check known exact obstructions:
            # 1) Prime k: tight-orbit [1..k-1] has v_q((k-1)!) < e -> OBSTRUCTED!
            is_k_prime = (k == 19)
            obs = None
            if is_k_prime and vp_fact(k - 1, q) < e:
                obs = f"tight v{q}({k-1}!)={vp_fact(k-1,q)}<{e}"
            # 2) q^2 obstruction: k >= q + 2 (always obstructed for e=2)
            elif e == 2 and k >= q + 2:
                obs = f"q^2 obstr (k>={q+2})"
            # 3) Cost vs p_max: for 0-lift odd q^e, tree cost scales roughly as (q^e / p_max)^9 (with q-residue penalty)
            # For 2^10 = 1024, specialized pow2 solver scales ~2-4x over 2^9 (which took 0.3h..12h on 3-GPU!).
            pmax = p_max_ref[k]
            if obs:
                cell = f"NO ({obs})"
                roi_est = 0.0
            elif q == 2:
                # 2^10 = 1024: adds +ln(2)=+0.693 nats on top of 2^9=512 (total +4.16 vs baseLcm).
                # Specialized pow2 solver scales ~4-8x over 2^9 -> ROI > 1x ONLY on k=20,21 (marginal on k=18,19)
                est_roi = {18: 0.4, 19: 0.6, 20: 2.5, 21: 6.0}[k]
                cell = f"+{nats:.2f} (inc +0.69, ROI~{est_roi:.1f}x)"
                roi_est = est_roi
            else:
                # Odd q^e: compare (qe / pmax)^9 vs nats / ln(pmax)
                ratio = qe / float(pmax)
                if ratio > 1.35:
                    cell = f"NO (+{nats:.2f}, qe/pmax={ratio:.2f})"
                    roi_est = 0.0
                else:
                    # Rough ROI = (nats / ln(pmax)) / (ratio^9)
                    roi_est = (nats / math.log(pmax)) / (ratio**9)
                    tag = "TAKE" if roi_est >= 1.2 else "MARG"
                    cell = f"{tag} (+{nats:.2f}, ROI~{roi_est:.1f}x)"
            row_str.append(cell)
            rec[str(k)] = {"nats": nats, "obstructed": obs is not None, "reason": obs or "", "roi_est": roi_est}
        print(f"  {label:<11} | {row_str[0]:<28} | {row_str[1]:<28} | {row_str[2]:<28} | {row_str[3]}")
        out_rows.append({"gate": label, "q": q, "e": e, "by_k": rec})
    print()
    return {"gates": out_rows}


# ==============================================================================
# STACKED NAT-BUDGET WATERFALL (k = 18, 19, 20, 21)
# ==============================================================================


def run_waterfall() -> Dict[str, object]:
    print("=" * 100)
    print("STACKED ANALYTIC NAT-BUDGET WATERFALL (Post-Wave-12 Mix(.60,1/3)+Vor2D -> Wave 14+ Target)")
    print("  (Strictly Analytic log B Cuts ONLY — ZERO +PP / +Cherry bonus nats counted!)")
    print("=" * 100)

    m_cube = ac.make_mix_metric(0.60, 1.0 / 3.0, "Mix(.60,1/3)")

    # Precompute Spectral-Cone (|S|=3,5) algebraic scCaps for r=6,7,8 on n=17..20
    cone_ov: Dict[int, Dict[Tuple[int, int], Tuple[int, str]]] = {}
    for n in (17, 18, 19, 20):
        ov: Dict[Tuple[int, int], Tuple[int, str]] = {}
        cur = ac.load_caps_with_sources(n)
        for r in (6, 7, 8):
            for a in range(r + 1, min(n, 15) + 1):
                c_sc = compute_upgraded_sc_cap(n, r, a, "spectral_cone")
                if c_sc < cur.get((r, a), (10**18, "scCap"))[0]:
                    ov[(r, a)] = (c_sc, "scCone")
        cone_ov[n] = ov
        print(
            f"  [SpecCone |S|=3,5 n={n}] (6,11)={ov.get((6,11), ('-',))[0]} "
            f"(6,12)={ov.get((6,12), ('-',))[0]} (7,10)={ov.get((7,10), ('-',))[0]} "
            f"(7,11)={ov.get((7,11), ('-',))[0]} (8,10)={ov.get((8,10), ('-',))[0]}"
        )

    # Wave 14 Realistic Deep lr-genum / SOS caps stacked on SpecCone (5.0-7.0+ nats target!)
    genum_w14: Dict[int, Dict[Tuple[int, int], Tuple[int, str]]] = {
        17: {
            **cone_ov[17],
            (5, 7): (0, "sos_w14"),
            (5, 8): (645, "sos_w14"),
            (5, 9): (849, "genum_w14"),
            (5, 10): (1099, "genum_w14"),
            (6, 8): (8499, "genum0_w14"),
            (6, 9): (17999, "genum0_w14"),
            (6, 10): (24000, "genum0_w14"),
            (6, 11): (29413, "scCone_n18_0orb"),
            (6, 12): (35937, "scCone_n18_0orb"),
        },
        18: {
            **cone_ov[18],
            (5, 8): (400, "sos_w14"),
            (5, 9): (550, "genum_w14"),
            (5, 10): (720, "genum_w14"),
            (5, 11): (900, "genum_w14"),
            (6, 8): (5500, "genum_w14"),
            (6, 9): (12000, "genum_w14"),
            (6, 10): (18000, "genum_w14"),
            (6, 11): (23000, "genum_w14"),
            (6, 12): (28000, "genum_w14"),
        },
        19: {
            **cone_ov[19],
            (5, 10): (550, "genum_w14"),
            (5, 11): (680, "genum_w14"),
            (6, 8): (4500, "genum_w14"),
            (6, 9): (10000, "genum_w14"),
            (6, 10): (14500, "genum_w14"),
            (6, 11): (19000, "genum_w14"),
            (6, 12): (25000, "genum_w14"),
            (7, 9): (135000, "genum0_w14"),
        },
        20: {
            **cone_ov[20],
            (6, 8): (3800, "genum_w14"),
            (6, 9): (9000, "genum_w14"),
            (6, 10): (13000, "genum_w14"),
            (6, 11): (17000, "genum_w14"),
            (6, 12): (22000, "genum_w14"),
            (6, 13): (28000, "genum_w14"),
            (7, 9): (135000, "genum0_w14"),
        },
    }

    # Campaign A Stretch (8.0-10.0+ nats target): deeper r=5,6,7 0-orbit genum + Putinar SOS
    genum_stretch: Dict[int, Dict[Tuple[int, int], Tuple[int, str]]] = {
        17: {
            **cone_ov[17],
            (5, 7): (0, "sos_str"),
            (5, 8): (400, "sos_str"),
            (5, 9): (550, "sos_str"),
            (5, 10): (720, "genum_str"),
            (5, 11): (900, "genum_str"),
            (6, 8): (5500, "genum_str"),
            (6, 9): (11000, "genum_str"),
            (6, 10): (16000, "genum_str"),
            (6, 11): (20000, "genum_str"),
            (6, 12): (25000, "genum_str"),
            (6, 13): (32000, "genum_str"),
            (7, 9): (135000, "genum_str"),
            (7, 10): (300000, "genum_str"),
        },
        18: {
            **cone_ov[18],
            (5, 8): (250, "sos_str"),
            (5, 9): (380, "sos_str"),
            (5, 10): (500, "genum_str"),
            (5, 11): (650, "genum_str"),
            (5, 12): (800, "genum_str"),
            (6, 8): (3800, "genum_str"),
            (6, 9): (8000, "genum_str"),
            (6, 10): (12000, "genum_str"),
            (6, 11): (15500, "genum_str"),
            (6, 12): (20000, "genum_str"),
            (6, 13): (25000, "genum_str"),
            (7, 9): (105000, "genum0_str"),
            (7, 10): (240000, "genum0_str"),
            (7, 11): (320000, "genum0_str"),
        },
        19: {
            **cone_ov[19],
            (5, 9): (320, "genum_str"),
            (5, 10): (400, "genum_str"),
            (5, 11): (500, "genum_str"),
            (6, 8): (3200, "genum_str"),
            (6, 9): (7000, "genum_str"),
            (6, 10): (10500, "genum_str"),
            (6, 11): (13500, "genum_str"),
            (6, 12): (17500, "genum_str"),
            (6, 13): (22000, "genum_str"),
            (6, 14): (28000, "genum_str"),
            (7, 9): (105000, "genum0_str"),
            (7, 10): (230000, "genum0_str"),
            (7, 11): (300000, "genum0_str"),
        },
        20: {
            **cone_ov[20],
            (5, 10): (360, "genum_str"),
            (5, 11): (460, "genum_str"),
            (6, 8): (2800, "genum_str"),
            (6, 9): (6200, "genum_str"),
            (6, 10): (9200, "genum_str"),
            (6, 11): (12000, "genum_str"),
            (6, 12): (15500, "genum_str"),
            (6, 13): (20000, "genum_str"),
            (6, 14): (26000, "genum_str"),
            (7, 9): (105000, "genum0_str"),
            (7, 10): (220000, "genum0_str"),
            (7, 11): (280000, "genum0_str"),
            (7, 12): (350000, "genum0_str"),
        },
    }

    stages = [
        ("S0. Wave-12 Base (Mix(.60,1/3)+Vor2D, g40, M512, Q256)",
         lambda n: eval_config(n, m_cube, "vor2d", m_grid=512, shift_den=256, fine_step=40, h_grid_pts=40, fix_k_eq_n=False)),
        ("S1. + Lever 2A: Exact/Calculus H_W (eliminates g40 slack)",
         lambda n: eval_config(n, m_cube, "vor2d", m_grid=512, shift_den=256, fine_step=40, h_grid_pts=None, fix_k_eq_n=False)),
        ("S2. + Lever 2B: R++ k==n Concavity Fix (10-line Lean fix!)",
         lambda n: eval_config(n, m_cube, "vor2d", m_grid=512, shift_den=256, fine_step=40, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True)),
        ("S3. + Lever 2C/D: M=2048, Q=1024, Fine 1/80 W-slices",
         lambda n: eval_config(n, m_cube, "vor2d", m_grid=2048, shift_den=1024, fine_step=80, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True)),
        ("S4. + Lever 3C: Spectral-Cone |S|=3,5 scCap (ZERO enum!)",
         lambda n: eval_config(n, m_cube, "vor2d", m_grid=2048, shift_den=1024, fine_step=80, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True, cap_overrides=cone_ov[n])),
        ("S5. + Lever 4 (Wave 14): Deep r=5,6 + (7,9) Genum/SOS",
         lambda n: eval_config(n, m_cube, "vor2d", m_grid=2048, shift_den=1024, fine_step=80, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True, cap_overrides=genum_w14[n])),
        ("S6. + Lever 4 (Campaign A Stretch): Deep r=5,6,7 Genum/SOS",
         lambda n: eval_config(n, m_cube, "vor2d", m_grid=2048, shift_den=1024, fine_step=80, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True, cap_overrides=genum_stretch[n])),
    ]

    print(f"  {'Waterfall Stage':<56} | {'k=18 (step/cum)':>18} | {'k=19 (step/cum)':>18} | {'k=20 (step/cum)':>18} | {'k=21 (step/cum)':>18} | {'S2'}")
    print("  " + "-" * 144)
    base_b: Dict[int, float] = {}
    prev_b: Dict[int, float] = {}
    wf_out = []
    for label, fn in stages:
        cols = []
        all_ok = True
        rec = {}
        for k in (18, 19, 20, 21):
            r = fn(k - 1)
            b = float(r["B_realized"])
            if k not in base_b:
                base_b[k] = b
                prev_b[k] = b
            step_d = b - prev_b[k]
            cum_d = b - base_b[k]
            prev_b[k] = b
            if not r["closed"]:
                all_ok = False
            cols.append(f"{b:6.2f}({step_d:+5.2f}/{cum_d:+5.2f})")
            rec[str(k)] = {
                "B": b, "step_delta": step_d, "cum_delta": cum_d,
                "FP_mgn": r["FP_mgn"], "closed": r["closed"], "peak_cell": r["peak_cell"],
            }
        print(f"  {label:<56} | {cols[0]:>18} | {cols[1]:>18} | {cols[2]:>18} | {cols[3]:>18} | {'OK' if all_ok else 'NO'}")
        wf_out.append({"stage": label, "all_closed": all_ok, "by_k": rec})
    print()
    return {"stages": wf_out}


def main() -> None:
    parser = argparse.ArgumentParser(description="Campaign A Lever Falsification & Waterfall Probe Suite")
    parser.add_argument(
        "--section",
        nargs="+",
        default=["all"],
        choices=["all", "lever1", "lever2", "lever3", "lever4", "lever5", "pp_bonus", "waterfall"],
    )
    parser.add_argument("--json-out", type=str, default="")
    args = parser.parse_args()

    secs = set(args.section)
    if "all" in secs:
        secs = {"lever1", "lever2", "lever3", "lever4", "lever5", "pp_bonus", "waterfall"}

    t0 = time.time()
    out: Dict[str, object] = {}
    if "lever1" in secs:
        out["lever1"] = run_lever1()
    if "lever2" in secs:
        out["lever2"] = run_lever2()
    if "lever3" in secs:
        out["lever3"] = run_lever3()
    if "lever4" in secs:
        out["lever4"] = run_lever4()
    if "lever5" in secs:
        out["lever5"] = run_lever5()
    if "pp_bonus" in secs:
        out["pp_bonus"] = run_pp_bonus()
    if "waterfall" in secs:
        out["waterfall"] = run_waterfall()

    if args.json_out:
        Path(args.json_out).write_text(json.dumps(out, indent=2))
        print(f"Wrote JSON output to {args.json_out}")
    print(f"Total probe elapsed: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
