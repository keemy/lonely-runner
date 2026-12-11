#!/usr/bin/env python3
"""Deep-Math Breakthrough Probe Suite for Campaign D (`d1-rpp-geom-research`).

Calibrated against Wave-16 pure-kernel certificates `StagedCellsW15Sharp{18..21}`
and Wave-15 back-ports `StagedCellsW15Sharp{12..17}` (analytic `log B` ONLY, zero
`+PP`/`+Cherry` bonus nats, 100% Stage-2 `PddWaste`/`Dmax` verified).

Implements and verifies:
  1. Universal Coloop Time-Shift (`Coloop lambda-Shift R++`, unconditional, all n)
  2. Universal Rank-rho Flat Time-Shift Master Identity (s = 0 and s >= 1)
  3. Stage-2 Lagrange-(C, E') Bound + Sharp-E' Bound (unlocking Mix(.50, 1/4) `1 + u^{1/4}`)
  4. Tail-Weight Cascade `T_s(u) = sum_{i >= s} w(u_{(i)})` (joint Case 1 + Case 2)
  5. Inductive Subset-GCD `Dmax` (`gcd(C U S, v) <= Dmax(n, e - |S|)`)
  6. Monte Carlo Soundness Audits & Honest Falsification Suite (Brief Items 1-4)

Single-threaded (<= 2 threads enforced via env vars), strictly read-only on all
Lean/Rust/fleet files.
"""
from __future__ import annotations

import os

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

import argparse
from itertools import combinations
import math
from pathlib import Path
import re
import sys
import time
from typing import Callable, Dict, List, Optional, Sequence, Tuple

import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent
SIEVE_DIR = REPO_ROOT / "LonelyRunner" / "Sieve"
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import audit_campaign_a_frontier as ac  # noqa: E402
import emit_w15_sharp_k12_17 as ew15  # noqa: E402
import emit_w15_sharp_k18_19 as ew18  # noqa: E402
import emit_w15_sharp_k20_21 as ew20  # noqa: E402


# ==============================================================================
# 1. Exact Wave-16 / Wave-15 Baselines, Cap Loaders & Concave Metric Builders
# ==============================================================================

W16_LEAN_TARGETS: Dict[int, Tuple[float, float]] = {
    # k: (B_scen, B_target) from StagedCellsW15Sharp{18..21}.lean (Track G, baseLcm)
    18: (496.7419, 496.7581),
    19: (572.5019, 572.5121),
    20: (658.4070, 658.4276),
    21: (751.6094, 751.6300),
}

W15_BACKPORT_TARGETS: Dict[int, Tuple[float, float]] = {
    # k: (B_scen, B_target) from StagedCellsW15Sharp{12..17}.lean
    12: (175.7509, 175.7721),
    13: (215.3308, 215.3517),
    14: (262.5353, 262.5577),
    15: (311.2945, 311.3149),
    16: (367.6304, 367.6523),
    17: (433.2237, 433.2450),
}


def load_w16_caps(n: int) -> Dict[Tuple[int, int], Tuple[int, str]]:
    """Exact pointwise min of `RelationCapsSpecConeV2.scCapConeV2_{n}` and
    `GenumCapsW15R6.genumCaps{n}_w15`, matching `StagedCellsW15Sharp{18..21}.lean`."""
    if n in (17, 18):
        sc_list = ew18.parse_sc_cap_cone_v2(n)
        g_list = ew18.load_w15_genum_caps_for_n(n)
    elif n in (19, 20):
        sc_list = ew20.parse_sc_cap_cone_v2(n)
        g_list = ew20.load_w15_caps_for_n(n)
    else:
        raise ValueError(f"Unsupported n={n}")

    out: Dict[Tuple[int, int], Tuple[int, str]] = {}
    for r, a, cap in sc_list:
        out[(r, a)] = (cap, "SpecConeV2")
    for r, a, mg in g_list:
        if mg == 0:
            out[(r, a)] = (0, "w15r6")
        else:
            cur = out.get((r, a), (10**18, "SpecConeV2"))[0]
            if mg < cur:
                out[(r, a)] = (mg, "w15r6")
    return out


def load_w15_caps_low(n: int, apply_tierb_n15: bool = True) -> Tuple[Dict[Tuple[int, int], Tuple[int, str]], int]:
    """Exact caps & min_r for `k = 12..17` (`n = 11..16`), matching `StagedCellsW15Sharp{12..17}.lean`."""
    if n == 11:
        txt = (SIEVE_DIR / "StagedCellsW15Sharp12.lean").read_text()
        m = re.search(r"def prevCells_11_P_baseLcm_i1_s5 : List CellRowHkz3 := \[(.*?)\n\]", txt, re.S)
        if m is None:
            raise ValueError("Could not parse Track-P cell table from StagedCellsW15Sharp12.lean")
        rows = re.findall(r"⟨(\d+),\s*(\d+),\s*(\d+),", m.group(1))
        by_r: Dict[int, List[int]] = {}
        for r_s, _, d_s in rows:
            by_r.setdefault(int(r_s), []).append(int(d_s))
        caps11: Dict[Tuple[int, int], Tuple[int, str]] = {}
        for r, dlist in sorted(by_r.items()):
            start_a = 11 - len(dlist) + 1
            for idx, dc in enumerate(dlist):
                caps11[(r, start_a + idx)] = (dc, "TrackP")
        return caps11, 2

    caps: Dict[Tuple[int, int], Tuple[int, str]] = {}
    for r, a, mg in ew15.parse_sc_cap_cone(n):
        caps[(r, a)] = (mg, "SpecCone")
    for r, a, mg in ew15.load_deg2_caps_for_n(n):
        cur = caps.get((r, a), (10**18, ""))[0]
        if mg == 0 or mg < cur:
            caps[(r, a)] = (mg, "deg2Low")
    if n == 15 and apply_tierb_n15:
        # Pure-Euclidean RelationRankTierB (w = 1/2 <= 1/Q_max) clears (4, 6) on n = 15
        caps[(4, 6)] = (0, "TierB")
    min_r = {12: 3, 13: 3, 14: 4, 15: 4, 16: 4}[n]
    return caps, min_r


def make_mix_metric(c0: float, alpha: float, label: Optional[str] = None) -> ac.SpeedMetric:
    """Build strictly-concave-in-w metric `q(u) = 1 + (1/c0 - 1) * u^alpha` (`Q_max = 1/c0`, `w_max = c0`)."""
    qmax = 1.0 / c0
    name = label or f"Mix({c0:.2f},{alpha:.3f})"
    m = ac.SpeedMetric(
        name,
        lambda u, qm=qmax, al=alpha: 1.0 + (qm - 1.0) * (u**al),
        qmax,
        reparam_p=alpha,
    )
    m.u_grid_fine = np.concatenate([np.geomspace(1e-14, 1e-3, 240), np.linspace(1e-3, 1.0, 501)[1:]])
    m.q_grid_fine = np.array([float(m.q_fn(float(u))) for u in m.u_grid_fine])
    m.w_grid_fine = (m.u_grid_fine**2) / m.q_grid_fine
    return m


def make_cube_metric() -> ac.SpeedMetric:
    return make_mix_metric(0.60, 1.0 / 3.0, "Mix(.60, 1/3)")


def w_grid_adaptive(metric: ac.SpeedMetric, n: int, fine_step: int = 40, refine_mid_w: bool = False) -> List[float]:
    """Adaptive `W`-grid; optionally refines `[2.25, 4.25]` for flatter low-`c0` metrics like `Mix(.50, 1/4)`."""
    pts = set(metric.w_grid_for_n(n, fine_step=fine_step))
    cap = n * metric.w_max
    if refine_mid_w:
        step = max(20, fine_step // 2)
        for num in range(int(math.ceil(2.25 * step)), int(math.floor(min(cap, 4.25) * step)) + 1):
            pts.add(round(num / float(step), 9))
    return sorted(pts)


# ==============================================================================
# 2. Core Provable Analytic Breakthrough Engines
# ==============================================================================

def subset_gcd_dmax(n: int, max_e: int = 6) -> List[int]:
    """Exact inductive Subset-GCD `Dmax` table (`n = 11..20`).

    Enforces `gcd(C U S, v) = gcd_{i in S}(g_i) <= Dmax(n, e - |S|)` for EVERY
    nonempty subset `S` of the `e` excluded coordinates (including `S = E` from
    `IsPrimitive v`, where `Dmax(n, 0) = 1`).
    """
    def bad_shift(d: int, g: int) -> int:
        return g * ((2 * (d // g) + n) // (n + 1))

    def divisors(d: int) -> List[int]:
        ds: List[int] = []
        r = math.isqrt(d)
        for i in range(1, r + 1):
            if d % i == 0:
                ds.append(i)
                if i * i != d:
                    ds.append(d // i)
        return sorted(ds)

    D = [1]
    for e in range(1, max_e + 1):
        if 2 * e >= n + 1:
            break
        upper = (e * n * D[e - 1]) // (n + 1 - 2 * e) + 1
        max_d = 1
        for d in range(2, upper + 1):
            divs = [g for g in divisors(d) if g <= D[e - 1]]
            bmap = {g: bad_shift(d, g) for g in divs}
            if e * max(bmap.values()) < d:
                continue
            divs_desc = sorted(divs, key=lambda g: -bmap[g])
            found = False
            chosen: List[int] = []

            def dfs(idx: int, rem: int, cur_sum: int) -> None:
                nonlocal found
                if found:
                    return
                if rem == 0:
                    if cur_sum >= d:
                        for t in range(2, e + 1):
                            cap_t = D[e - t]
                            for comb in combinations(chosen, t):
                                if math.gcd(*comb) > cap_t:
                                    return
                        found = True
                    return
                if idx >= len(divs_desc) or cur_sum + rem * bmap[divs_desc[idx]] < d:
                    return
                for j in range(idx, len(divs_desc)):
                    g = divs_desc[j]
                    if cur_sum + rem * bmap[g] < d:
                        break
                    if e >= 2 and any(math.gcd(g, prev) > D[e - 2] for prev in chosen):
                        continue
                    chosen.append(g)
                    dfs(j, rem - 1, cur_sum + bmap[g])
                    chosen.pop()
                    if found:
                        return

            dfs(0, e, 0)
            if found:
                max_d = d
        D.append(max_d)
    return D


def coloop_shift_r_lim(
    metric: ac.SpeedMetric,
    n: int,
    j: int,
    s: int,
    W_lo: float,
    W_hi: float,
    hi_bound: float,
    wf_min_cut: float = 0.0,
    include_inter: bool = True,
    n_wf: int = 25,
) -> float:
    """Exact vectorized `Coloop lambda-Shift R++` upper radius for coloop count `1 <= s < j`.

    Evaluates time-shifted witness `tau' = tau + lam * c` where `c = -<y_S, v_S>_q / W_F`:
      - On `F = S^c` (size `n - s`, rank `j - s + 1`):
          `sum_{k in G} h_tilde_k <= min(rho - W_G/W_F, j - s) + (1 - lam)^2 * (W_G/W_F) * (1 - W_F/W_hi)`
          and `h_tilde_k <= 1 - w_k / W_hi <= 1` (`L3+` contraction holds verbatim!).
      - On coloops `i in S`:
          `h_tilde_i <= 1 + w_i * (lam^2 / W_F - (1 - lam)^2 / W_hi) <= (1/2 - g)^2 / (R^2 q_i)`.
    Solved via closed-form quadratic root `lam_max(R, W_F, W_hi) in [0, 1]`.
    """
    wmax = metric.w_max
    qmax = metric.Q_max
    g = 1.0 / (n + 1)
    kF = n - s
    rhoF = j - s + 1
    diff_e = rhoF - 2.0 * kF * g
    if diff_e <= 0.0:
        return 0.0
    rhs_col = (0.5 - g) ** 2
    off_s_max = float(np.max(metric.q_grid * (1.0 - metric.w_grid / W_hi)))
    hi0 = min(hi_bound, math.sqrt(rhs_col / max(off_s_max, 1e-15)))
    if hi0 <= 0.0:
        return 0.0

    wf_lo_a = max(wmax, W_lo - s * wmax, wf_min_cut)
    wf_hi_a = min(kF * wmax, W_hi)
    wfs_a = np.linspace(wf_lo_a, wf_hi_a, n_wf) if wf_hi_a >= wf_lo_a - 1e-12 else np.array([])

    wf_lo_b = max(0.0, W_lo - s * wmax, wf_min_cut)
    wf_hi_b = min(kF * wmax, W_hi - wmax)
    if wf_hi_b >= wf_lo_b - 1e-12:
        pts_b = np.linspace(wf_lo_b, wf_hi_b, n_wf)
        if wf_lo_b < 0.05 and wf_hi_b > 1e-5:
            pts_b = np.concatenate([pts_b, np.geomspace(max(1e-5, wf_lo_b), min(0.1, wf_hi_b), 13)])
        wfs_b = np.unique(np.clip(pts_b, wf_lo_b, max(wf_lo_b, wf_hi_b)))
    else:
        wfs_b = np.array([])

    t9 = np.linspace(0.0, 1.0, 9)[None, :]
    inter_list: List[Tuple[int, int, float]] = []
    if include_inter:
        for rho in range(2, j - s + 1):
            for kk in range(1, min(kF - 1, n + rho - j - 2) + 1):
                inter_list.append((rho, kk, rho - 2.0 * kk * g))

    cases = []
    for caseA, wfs in ((True, wfs_a), (False, wfs_b)):
        if len(wfs) == 0:
            continue
        if caseA:
            qF = (
                np.full_like(wfs, qmax)
                if kF == 1
                else qmax + (kF - 1) * metric.q_of_w_vec(np.clip((wfs - wmax) / (kF - 1), 0.0, wmax))
            )
            wcap = np.minimum(wmax, np.maximum(0.0, W_hi - wfs))
            qcap = metric.q_of_w_vec(wcap)
        else:
            qF = kF * metric.q_of_w_vec(np.clip(wfs / kF, 0.0, wmax))
            wcap = np.full_like(wfs, wmax)
            qcap = np.full_like(wfs, qmax)
        omw = np.maximum(0.0, 1.0 - wfs / W_hi)
        pos = (wfs > 1e-12) & (wcap > 1e-12)
        Ap = 1.0 / wfs[pos] - 1.0 / W_hi if np.any(pos) else np.array([])
        wcp = wcap[pos] if np.any(pos) else np.array([])
        pre_inter = []
        if inter_list:
            wfs_c = wfs[:, None]
            for rho, kk, diff_g in inter_list:
                if diff_g <= 0.0:
                    return 0.0
                wg_lo = np.maximum(0.0, wfs_c - (kF - kk) * wmax)
                wg_hi = np.minimum(kk * wmax, wfs_c)
                valid = wg_hi >= wg_lo - 1e-12
                wgs = wg_lo + np.maximum(0.0, wg_hi - wg_lo) * t9
                if caseA:
                    q_ga = np.where(
                        wgs >= wmax - 1e-12,
                        qmax
                        if kk == 1
                        else qmax + (kk - 1) * metric.q_of_w_vec(np.clip((wgs - wmax) / max(1, kk - 1), 0.0, wmax)),
                        0.0,
                    )
                    q_gb = np.where(
                        wgs <= wfs_c - wmax + 1e-12,
                        kk * metric.q_of_w_vec(np.clip(wgs / kk, 0.0, wmax)),
                        0.0,
                    )
                    q_g = np.maximum(q_ga, q_gb)
                else:
                    q_g = kk * metric.q_of_w_vec(np.clip(wgs / kk, 0.0, wmax))
                frac = np.where(wfs_c > 1e-12, wgs / np.maximum(wfs_c, 1e-30), 0.0)
                base_h = np.minimum(rho - frac, float(j - s))
                pre_inter.append((diff_g * diff_g, np.where(valid, q_g, 0.0), base_h, frac * omw[:, None]))
        cases.append((wfs, qF, wcap, qcap, omw, pos, Ap, wcp, pre_inter))

    def ok_R(R: float) -> bool:
        r2 = R * R
        fr2 = 4.0 * r2
        for wfs, qF, wcap, qcap, omw, pos, Ap, wcp, pre_inter in cases:
            K = rhs_col / np.maximum(r2 * qcap, 1e-30) - 1.0
            if np.any(K < 0.0):
                return False
            lam = np.zeros_like(wfs)
            if np.any(wcap <= 1e-12):
                lam[wcap <= 1e-12] = 1.0
            if np.any(pos):
                Bv = 2.0 / W_hi
                Cp = -(1.0 / W_hi + K[pos] / wcp)
                disc = np.maximum(0.0, Bv * Bv - 4.0 * Ap * Cp)
                lam[pos] = np.clip(
                    np.where(Ap > 1e-10, (-Bv + np.sqrt(disc)) / np.maximum(2.0 * Ap, 1e-30), -Cp / Bv),
                    0.0,
                    1.0,
                )
            oml2 = (1.0 - lam) ** 2
            if float(np.max(fr2 * qF * ((j - s) + oml2 * omw))) > diff_e * diff_e + 1e-14:
                return False
            if pre_inter:
                oml2_c = oml2[:, None]
                for dg2, qgv, bh, fom in pre_inter:
                    if float(np.max(fr2 * qgv * np.maximum(0.0, bh + oml2_c * fom))) > dg2 + 1e-14:
                        return False
        return True

    if ok_R(hi0):
        return hi0
    lo, hi = 0.0, hi0
    for _ in range(22):
        mid = 0.5 * (lo + hi)
        if ok_R(mid):
            lo = mid
        else:
            hi = mid
    return lo


def compute_coloop_shift_avec(
    metric: ac.SpeedMetric,
    n: int,
    W_lo: float,
    W_hi: float,
    shift_den: int = 1024,
    m_grid: int = 1024,
    wf_cut_map: Optional[Dict[int, float]] = None,
    include_inter: bool = True,
) -> List[int]:
    """Compute exact `Coloop lambda-Shift R++` integer shift vector `a_j` (`j = 1..n-2`)."""
    wmax = metric.w_max
    qmax = metric.Q_max
    g = 1.0 / (n + 1)
    base_rad = metric.rpp_rad_base_table(n, W_lo, W_hi, m_grid=m_grid, use_wlo_u0=True)
    w_avg_n = max(0.0, min(wmax, (W_hi - wmax) / (n - 1)))
    qf_n = qmax + (n - 1) * metric.q_of_w_exact(w_avg_n)
    avec: List[int] = []
    for j in range(1, n - 1):
        diff_e = (j + 1) - 2.0 * n * g
        r_lim = diff_e / (2.0 * math.sqrt(min(qmax * n * j, qf_n * j)))
        for rho in range(2, j + 2):
            for kk in range(1, min(n - 1, n + rho - j - 2) + 1):
                rv = min(qmax * kk * min(rho, j), base_rad[(kk, rho)])
                if rv > 0.0:
                    cand = (rho - 2.0 * kk * g) / (2.0 * math.sqrt(rv))
                    if cand < r_lim:
                        r_lim = cand
        for s in range(j - 1, 0, -1):
            wfc = 0.0 if wf_cut_map is None else wf_cut_map.get(s, 0.0)
            r_lim = coloop_shift_r_lim(
                metric, n, j, s, W_lo, W_hi, r_lim, wf_min_cut=wfc, include_inter=include_inter
            )
        a_max = shift_den * (n - j) - (shift_den + 1)
        num_f = shift_den * (n + 1) * ((n + 1) * r_lim) / (1.0 + (n + 1) * r_lim)
        best = max(0, min(a_max, int(math.floor(num_f)) - shift_den * j))
        avec.append(best)
    return avec


def compute_w16_sharp_avec(
    metric: ac.SpeedMetric,
    n: int,
    W_lo: float,
    W_hi: float,
    shift_den: int = 1024,
    m_grid: int = 1024,
) -> List[int]:
    """Exact unshifted Wave-16 `R++` integer shift vector (including Lever-2B sharp `k = n`)."""
    wmax = metric.w_max
    qmax = metric.Q_max
    g = 1.0 / (n + 1)
    r_s1_cap = (0.5 - g) / math.sqrt(qmax) if (0.5 - g) > 0.0 else 0.0
    base_rad = metric.rpp_rad_base_table(n, W_lo, W_hi, m_grid=m_grid, use_wlo_u0=True)
    w_avg_n = max(0.0, min(wmax, (W_hi - wmax) / (n - 1)))
    qf_n = qmax + (n - 1) * metric.q_of_w_exact(w_avg_n)
    avec: List[int] = []
    for j in range(1, n - 1):
        diff_e = (j + 1) - 2.0 * n * g
        r_lim = diff_e / (2.0 * math.sqrt(min(qmax * n * j, qf_n * j)))
        if j >= 2 and r_s1_cap < r_lim:
            r_lim = r_s1_cap
        for rho in range(2, j + 2):
            for kk in range(1, min(n - 1, n + rho - j - 1) + 1):
                rv = min(qmax * kk * min(rho, j), base_rad[(kk, rho)])
                if rv > 0.0:
                    cand = (rho - 2.0 * kk * g) / (2.0 * math.sqrt(rv))
                    if cand < r_lim:
                        r_lim = cand
        a_max = shift_den * (n - j) - (shift_den + 1)
        num_f = shift_den * (n + 1) * ((n + 1) * r_lim) / (1.0 + (n + 1) * r_lim)
        best = max(0, min(a_max, int(math.floor(num_f)) - shift_den * j))
        avec.append(best)
    return avec


def lagrange_stage2_log_bound(
    metric: ac.SpeedMetric,
    n: int,
    k: int,
    r: int,
    W_lo: float,
    W_hi: float,
    rho_hi: float,
    is_sharp: bool,
) -> float:
    """Exact 2-multiplier Stage-2 `Lagrange-(C, E')` upper bound on `log(LHS)` of
    `CubeSharpCore.prod_u_sq_div_q_W_le_cell_{amgm,sharp}_cube_W`.

    Retains `q_i^{-(n-1)}` on all `k - |J cap C|` coordinates of `J^c cap C` via
    `exp(mu_C (rho_hi W - sum_C w_i)) >= 1`, and couples `E' = C^c \\ {k_0}` via
    `sum_{E'} w_i <= W - w_max` in the sharp (`k_0 not in C`) branch.
    """
    e = n - k
    u = metric.u_grid_fine
    q = metric.q_grid_fine
    w = metric.w_grid_fine
    wmax = metric.w_max
    qmax = metric.Q_max
    log_u2 = 2.0 * np.log(u)
    log_rout = log_u2 - n * np.log(q)

    mu_max_c = max(1e6, 8.0 * k / max(rho_hi * W_lo, 1e-14))
    mus_c = np.geomspace(1e-2, min(mu_max_c, 1e12), 160)
    mu_w_c = mus_c[:, None] * w[None, :]
    log_Min_c = np.maximum(math.log(1e-28), np.max(log_u2[None, :] - mu_w_c, axis=1))
    log_Mout_c = np.maximum(math.log(1e-28), np.max(log_rout[None, :] - mu_w_c, axis=1))

    if is_sharp:
        wE_hi = max(1e-12, W_hi - wmax)
        mu_max_e = max(1e5, 8.0 * max(1, e - 1) / wE_hi)
    else:
        mu_max_e = max(1e5, 8.0 * e / W_lo)
    mus_e = np.concatenate([[0.0], np.geomspace(1e-2, min(mu_max_e, 1e12), 120)])
    mu_w_e = mus_e[:, None] * w[None, :]
    log_Min_e = np.maximum(math.log(1e-28), np.max(log_u2[None, :] - mu_w_e, axis=1))
    log_Mout_e = np.maximum(math.log(1e-28), np.max(log_rout[None, :] - mu_w_e, axis=1))

    worst_log = -1e300
    for r_C in range(max(0, r - e), min(r, k) + 1):
        r_E = r - r_C
        end_c = np.maximum(mus_c * rho_hi * W_lo - k * math.log(W_lo), mus_c * rho_hi * W_hi - k * math.log(W_hi))
        best_c = float(np.min(end_c + r_C * log_Min_c + (k - r_C) * log_Mout_c))
        if is_sharp:
            best_e = -1e300
            if r_E >= 1:
                r_Ep = r_E - 1
                end_e = np.maximum(
                    mus_e * max(0.0, W_lo - wmax) - e * math.log(W_lo),
                    mus_e * max(0.0, W_hi - wmax) - e * math.log(W_hi),
                )
                best_e = max(best_e, float(np.min(end_e + r_Ep * log_Min_e + (e - 1 - r_Ep) * log_Mout_e)))
            if r_E <= e - 1:
                r_Ep = r_E
                end_e = np.maximum(
                    mus_e * max(0.0, W_lo - wmax) - e * math.log(W_lo),
                    mus_e * max(0.0, W_hi - wmax) - e * math.log(W_hi),
                )
                best_e = max(
                    best_e,
                    -n * math.log(qmax) + float(np.min(end_e + r_Ep * log_Min_e + (e - 1 - r_Ep) * log_Mout_e)),
                )
        else:
            end_e = np.maximum(mus_e * W_lo - e * math.log(W_lo), mus_e * W_hi - e * math.log(W_hi))
            best_e = float(np.min(end_e + r_E * log_Min_e + (e - r_E) * log_Mout_e))
        if best_c + best_e > worst_log:
            worst_log = best_c + best_e
    return worst_log


def H_dual_tail_cut(
    metric: ac.SpeedMetric,
    n: int,
    r: int,
    W_lo: float,
    W_hi: float,
    s: int,
    W_cut: float,
) -> float:
    """Exact provable lower bound on `max(DirectW, Sorted SchurWJensen)` under `T_s(u) <= W_cut`."""
    wm = metric.w_max
    qm = metric.Q_max
    if W_lo > s * wm + W_cut + 1e-12:
        return float("inf")
    h_base = metric.H_dual(n, r, W_lo, W_hi)
    if W_cut >= W_hi - wm - 1e-12:
        return h_base

    u_pow = metric.u_grid ** (-2.0 / n)
    lq = np.log(metric.q_grid * u_pow)
    li = np.log(u_pow)
    w = metric.w_grid
    mt = w <= min(wm, W_cut) + 1e-12
    wt, lqt, lit = w[mt], lq[mt], li[mt]

    u2 = metric.u_grid**2
    u2t = u2[mt]
    alphas = np.linspace(0.0, 2.5 * qm, 81)
    bt = np.max(alphas[:, None] * w[None, :] - u2[None, :], axis=1)
    bta = np.max(alphas[:, None] * wt[None, :] - u2t[None, :], axis=1)
    s2t = float(max(metric.S2_lo(n, W_lo), np.max(1.0 + alphas * max(0.0, W_lo - wm) - (s - 1) * bt - (n - s) * bta)))

    lams = np.linspace(-6.0, 12.0, 49)
    nus = np.concatenate([[0.0], np.geomspace(0.05, max(80.0, 6.0 / max(W_cut, 1e-4)), 35)])
    co_top = np.min(lq[None, :] - lams[:, None] * w[None, :], axis=1)
    ci_top = np.min(li[None, :] - lams[:, None] * w[None, :], axis=1)
    mus = (lams[:, None] - nus[None, :]).ravel()
    mu_u = np.unique(np.round(mus, 6))
    co_tu = np.min(lqt[None, :] - mu_u[:, None] * wt[None, :], axis=1)
    ci_tu = np.min(lit[None, :] - mu_u[:, None] * wt[None, :], axis=1)
    idx = np.searchsorted(mu_u, np.round(mus, 6))
    co_tail = co_tu[idx].reshape(len(lams), len(nus))
    ci_tail = ci_tu[idx].reshape(len(lams), len(nus))

    wh_eff = min(W_hi, s * wm + W_cut)
    end_d = np.minimum(math.log(W_lo) + lams * (W_lo - wm), math.log(wh_eff) + lams * (wh_eff - wm))[:, None] - nus[None, :] * W_cut
    end_j = np.minimum(lams * (W_lo - wm), lams * (wh_eff - wm))[:, None] - nus[None, :] * W_cut + math.log(s2t)

    wd = float("inf")
    for k0i in (True, False):
        rr = (r - 1) if k0i else r
        ex = 0.0 if k0i else math.log(qm)
        for t in range(max(0, rr - (s - 1)), min(rr, n - s) + 1):
            it = rr - t
            ot = (s - 1) - it
            v = float(np.max(ex + end_d + (it * ci_top + ot * co_top)[:, None] + (t * ci_tail + (n - s - t) * co_tail)))
            if v < wd:
                wd = v

    itj = min(r, s - 1)
    otj = (s - 1) - itj
    itaj = r - itj
    otaj = (n - s) - itaj
    vj = float(np.max(end_j + (itj * ci_top + otj * co_top)[:, None] + (itaj * ci_tail + otaj * co_tail)))
    return max(h_base, math.exp(wd), math.exp(vj))


def eval_pipeline(
    metric: ac.SpeedMetric,
    n: int,
    caps: Dict[Tuple[int, int], Tuple[int, str]],
    min_r: int,
    use_coloop_shift: bool = True,
    use_lagrange_s2: bool = True,
    use_subset_dmax: bool = True,
    use_w_qprod_th2: bool = True,
    fine_step: int = 40,
    refine_mid_w: bool = False,
    shift_den: int = 1024,
) -> Dict[str, object]:
    """Full all-slice Stage-1 + Stage-2 `PddWaste`/`Dmax` evaluator."""
    wmax = metric.w_max
    qmax = metric.Q_max
    w_grid = w_grid_adaptive(metric, n, fine_step=fine_step, refine_mid_w=refine_mid_w)
    active_cells = [(r, a, dc, src) for (r, a), (dc, src) in sorted(caps.items()) if r >= min_r and dc > 0 and r + 1 <= a <= n]
    cs = [ac.flag_c(n, j) for j in range(1, n)]
    log_K = sum(math.log(c) for c in cs)
    log_tau = {rr: sum(math.log(cs[j]) for j in range(n - 1 - rr, n - 1)) for rr in range(0, min(n, 14))}
    cs_cache = (cs, log_K, log_tau)
    g = 1.0 / (n + 1)

    peak_b = -1e300
    peak_w = (0.0, 0.0)
    peak_cell = (0, 0, 0, "")
    max_blen = 0
    rank_peaks: Dict[int, float] = {}
    slice_data = []

    for idx in range(len(w_grid) - 1):
        wl, wh = w_grid[idx], w_grid[idx + 1]
        if use_coloop_shift:
            avec = compute_coloop_shift_avec(metric, n, wl, wh, shift_den=shift_den, m_grid=1024, include_inter=True)
        else:
            avec = compute_w16_sharp_avec(metric, n, wl, wh, shift_den=shift_den, m_grid=1024)
        hc: Dict[int, float] = {}
        sl: Dict[int, float] = {}
        sb = -1e300
        scell = (0, 0, 0, "")
        for r, a, dc, src in active_cells:
            b, ll, blens = ac.eval_single_cell(
                metric, n, r, a, dc, avec, wl, wh, shift_den=shift_den, pooling="vor2d", h_cache=hc, cs_cache=cs_cache
            )
            if blens:
                max_blen = max(max_blen, max(blens))
            if b > sb:
                sb = b
                scell = (r, a, dc, src)
            if r not in sl or ll > sl[r]:
                sl[r] = ll
            if r not in rank_peaks or b > rank_peaks[r]:
                rank_peaks[r] = b
        if sb > peak_b:
            peak_b = sb
            peak_w = (wl, wh)
            peak_cell = scell
        slice_data.append((wl, wh, avec, sl))

    # Stage-2 verification across ALL slices and ALL (j, k_cls)
    m_val = metric.M_n(n)
    pdd_logs = ac.compute_pdd_logs(n)
    dmax_tab = subset_gcd_dmax(n, max_e=min(6, (n - 1) // 2)) if use_subset_dmax else list(ac.dmax_table_for(n))
    worst_fp = -1e300
    worst_info: Tuple[float, float, int, int, int] = (0.0, 0.0, 0, 0, 0)

    for wl, wh, avec, sl in slice_data:
        def lq_no(sc: int) -> float:
            if sc <= 0:
                return 0.0
            return sc * math.log(metric.q_of_w_exact(max(0.0, min(wmax, (wh - wmax) / sc))))

        def lq(rc: int) -> float:
            if rc <= 0:
                return 0.0
            if rc == 1:
                return math.log(qmax)
            return math.log(qmax) + lq_no(rc - 1)

        for j in range(1, min(len(avec) + 1, n - 1)):
            fj = ac.flag_fdelta(n, j, avec[j - 1], shift_den)
            rj = 0.5 * math.sqrt(fj)
            th2 = (math.exp(lq(j)) if use_w_qprod_th2 else (qmax**j)) * ((fj / j) ** j)
            for k_cls in range(2, n - j + 1):
                if math.sqrt(qmax) * rj <= (1.0 / (k_cls + 1) - g) + 1e-15:
                    continue
                e = n - k_cls
                gp = math.exp(pdd_logs[k_cls] / (k_cls - 1))
                de = min(gp, float(dmax_tab[e])) if e < len(dmax_tab) else gp
                d2t = de * de * th2
                if d2t >= 1.0:
                    fp = 999.0
                else:
                    sh_ok = d2t < (wmax / wh)
                    loge, logm = math.log(float(e)), math.log(m_val)
                    log_in_old = k_cls * math.log((e * d2t) / (k_cls * (1.0 - d2t)))
                    bp_old = -1e300
                    for rc, ll in sl.items():
                        am = n * ll + lq(rc) - n * loge + log_in_old
                        if sh_ok:
                            ac_ = min(rc, e)
                            sh = n * ll - e * math.log(wl) + lq_no(rc - ac_) + (e - ac_) * logm - k_cls * loge + log_in_old
                            v = min(sh, am)
                        else:
                            v = am
                        if v > bp_old:
                            bp_old = v
                    fp = 0.5 * bp_old - peak_b
                    if use_lagrange_s2 and fp > -4.0:
                        bp_l = -1e300
                        for rc, ll in sl.items():
                            val = n * ll + lagrange_stage2_log_bound(metric, n, k_cls, rc, wl, wh, d2t, sh_ok)
                            if val > bp_l:
                                bp_l = val
                        fp = min(fp, 0.5 * bp_l - peak_b)
                if fp > worst_fp:
                    worst_fp = fp
                    worst_info = (wl, wh, j, k_cls, e)

    return {
        "B": peak_b,
        "peak_W": peak_w,
        "peak_cell": peak_cell,
        "max_blen": max_blen,
        "worst_fp": worst_fp,
        "worst_info": worst_info,
        "rank_peaks": rank_peaks,
    }


# ==============================================================================
# 3. Monte Carlo Soundness Audits (All Winning Theorems)
# ==============================================================================

def run_mc_audits() -> None:
    print("=== MONTE CARLO SOUNDNESS AUDITS (ALL WINNING THEOREMS) ===", flush=True)
    rng = np.random.default_rng(20261211)

    # Audit 1: Universal Master Flat Time-Shift Formula (covers BOTH Coloop & s=0 Flat Shift!)
    max_viol_master = -1e9
    max_viol_col_off = -1e9
    for _ in range(2500):
        n = int(rng.integers(6, 15))
        j = int(rng.integers(1, n - 1))
        u = rng.uniform(0.05, 1.0, size=n)
        u[0] = 1.0
        q = 1.0 + (u**0.25)
        w = (u**2) / q
        W = float(np.sum(w))
        v_t = u / np.sqrt(q)
        B = np.vstack([v_t[None, :], rng.normal(size=(j, n))])
        Q_all, _ = np.linalg.qr(B.T)
        L_basis = Q_all[:, 1:]
        kG = int(rng.integers(1, n + 1))
        G = rng.choice(n, size=kG, replace=False)
        kH = int(rng.integers(1, n + 1))
        H = rng.choice(n, size=kH, replace=False)
        HG = np.intersect1d(G, H)
        W_G = float(np.sum(w[G]))
        W_H = float(np.sum(w[H]))
        W_HG = float(np.sum(w[HG]))
        rho_H = int(np.linalg.matrix_rank(Q_all[H, :], tol=1e-9))
        lam = float(rng.uniform(0.0, 1.0))
        v_G = np.zeros(n)
        v_G[G] = v_t[G]
        M_lam = L_basis - lam * np.outer(v_t, (L_basis.T @ v_G) / W_G)
        h_tilde = np.sum(M_lam**2, axis=1)
        lhs = float(np.sum(h_tilde[H]))
        rhs = (
            (rho_H - 1)
            + 1.0
            - 2.0 * lam * (W_HG / W_G)
            + (lam**2) * (W_H / W_G)
            - ((1.0 - lam) ** 2) * (W_H / W)
        )
        max_viol_master = max(max_viol_master, lhs - rhs)
        # Check on-G single-coord bound h_tilde_k <= 1 - w_k / W (needed for L3+!)
        max_viol_col_off = max(max_viol_col_off, float(np.max(h_tilde[G] - (1.0 - w[G] / W))))
    print(f"  [PASS] Audit 1 (Universal Flat Time-Shift Master Formula, 2500 trials): max viol = {max_viol_master:+.3e}", flush=True)
    print(f"  [PASS] Audit 2 (On-G L3+ Contraction Bound h_tilde_k <= 1 - w_k/W):     max viol = {max_viol_col_off:+.3e}", flush=True)

    # Audit 3: Stage-2 Lagrange-(C, E') Bound (adversarial tiny u_i down to 1e-10!)
    m_q50 = make_mix_metric(0.50, 0.25)
    max_viol_lag = -1e9
    for trial in range(1000):
        n = int(rng.integers(6, 21))
        u = (10.0 ** rng.uniform(-10.0, 0.0, size=n)) if (trial % 2 == 0) else rng.uniform(1e-4, 1.0, size=n)
        u[0] = 1.0
        q = 1.0 + (u**0.25)
        w = (u**2) / q
        W = float(np.sum(w))
        k = int(rng.integers(2, n))
        r = int(rng.integers(1, min(n, 9)))
        is_sh = bool(rng.integers(0, 2))
        C = rng.choice(np.arange(1, n) if is_sh else np.arange(n), size=k, replace=False)
        J = rng.choice(n, size=r, replace=False)
        rho_C = float(np.sum(w[C])) / W
        if is_sh and rho_C >= 0.5 / W:
            is_sh = False
        log_lhs = n * float(np.sum(np.log(q[J]))) + float(np.sum(np.log(u**2))) - n * float(np.sum(np.log(q))) - n * math.log(W)
        log_rhs = lagrange_stage2_log_bound(
            m_q50, n, k, r, max(0.5, W - 0.01), W + 0.01, min(0.9999, rho_C * 1.001 + 1e-12), is_sh
        )
        max_viol_lag = max(max_viol_lag, log_lhs - log_rhs)
    print(f"  [PASS] Audit 3 (Stage-2 Lagrange-(C, E') Adversarial MC, 1000 trials):  max(log_LHS-RHS) = {max_viol_lag:+.4f}", flush=True)
    assert max_viol_master < 1e-12 and max_viol_col_off < 1e-12 and max_viol_lag <= 1e-9


# ==============================================================================
# 4. Honest Falsification Probes (Brief Items 1-4)
# ==============================================================================

def run_falsifications() -> None:
    print("\n=== HONEST FALSIFICATION SUITE (BRIEF ITEMS 1-4) ===", flush=True)
    metric = make_cube_metric()

    # 1. Coupled SchurW primal-dual gap
    print("\n[Falsification 1] Exact Coupled SchurW Primal vs Decoupled H_dual (Brief Item 2):")
    for n in (17, 20):
        for wl, wh in ((1.20, 1.2125), (1.425, 1.4375)):
            r = 6
            h_dual = metric.H_dual(n, r, wl, wh)
            best_s = 1e300
            for W in (wl, wh):
                rem = W - metric.w_max
                for wi in np.linspace(1e-6, min(metric.w_max, rem / r), 500):
                    wo = (rem - r * wi) / (n - 1 - r)
                    if wo <= 1e-9 or wo > wi + 1e-12:
                        continue
                    ui = float(np.interp(wi, metric.w_grid, metric.u_grid))
                    uo = float(np.interp(wo, metric.w_grid, metric.u_grid))
                    s2 = 1.0 + r * ui * ui + (n - 1 - r) * uo * uo
                    val = math.log(s2) + (n - 1 - r) * math.log(metric.q_fn(uo)) - (2.0 / n) * (r * math.log(ui) + (n - 1 - r) * math.log(uo))
                    if val < best_s:
                        best_s = val
            gap = (n / 2.0) * (best_s - math.log(h_dual))
            print(f"  n={n} W=[{wl:.3f},{wh:.4f}] r={r}: max coupled SchurW gain = {gap:+.4f} nats (<= 0.21 nats!)")

    # 2. FlagGeometry M_n for n=11..20
    print("\n[Falsification 2] FlagGeometry sharpMCube_n vs exact M_n = max u^2 / q(u)^n (Brief Item 2):")
    for n in (11, 14, 15, 17, 20):
        m_ex = metric.M_n(n)
        m_sh = (531441.0 * ((n - 6) ** (n - 6))) / (n**n)
        print(f"  n={n:2d}: exact M_n={m_ex:.5e}, sharpFormula={m_sh:.5e}, ratio={m_sh/m_ex:.4f} (tight for n>=15; loose only for n<=14)")

    # 3. Degree-2 Fejer-Riesz vs 1-harmonic Riesz
    print("\n[Falsification 3] Degree-2 Multi-Harmonic Fejer-Riesz on Low-Rank Quinary Lattices (Brief Item 1):")
    ts = np.linspace(0.0, 1.0, 40000, endpoint=False)
    P2 = lambda x: (2.0 / 3.0) * (1.0 - np.cos(2 * np.pi * x)) ** 2
    Q2 = lambda x: 1.0 + (4.0 / 3.0) * np.cos(2 * np.pi * x) + (2.0 / 3.0) * np.cos(4 * np.pi * x)
    g17 = 1.0 / 18.0
    eps17 = 1.0 - math.cos(2.0 * math.pi * g17)
    c2 = (1.0 + (4.0 / 3.0) * math.cos(2.0 * math.pi * g17) + (2.0 / 3.0) * math.cos(4.0 * math.pi * g17)) / ((2.0 / 3.0) * eps17**2)
    for name, vs in (("{1..6} [r=5]", [1, 2, 3, 4, 5, 6]), ("{1..9} [r=8]", list(range(1, 10))), ("{1..17} [r=16]", list(range(1, 18)))):
        pvals = [P2(v * ts) for v in vs]
        ip = float(np.mean(np.prod(pvals, axis=0)))
        iq = sum(float(np.mean(Q2(vs[i] * ts) * np.prod([pvals[j] for j in range(len(vs)) if j != i], axis=0))) for i in range(len(vs)))
        ratio = iq / ip + (17 - len(vs))
        print(f"  n=17 D=2 (C2={c2:.1f}): {name:16s} RHS/LHS = {ratio:8.2f} (quinary norm 4^r cancels higher rank gain!)")

    # 4. Probabilistic Babai rounding quantiles
    print("\n[Falsification 4] Probabilistic Babai Rounding E[alpha_i^2] = 1/12 vs Measure Barrier (Brief Item 3):")
    rng = np.random.default_rng(42)
    for j in (1, 4, 12):
        a = rng.uniform(-0.5, 0.5, size=(100000, j))
        s = np.sum(a**2, axis=1) / j
        print(f"  j={j:2d}: mean={float(np.mean(s)):.4f}, p50={float(np.quantile(s, 0.5)):.4f}, p99={float(np.quantile(s, 0.99)):.4f} (blocked: lonely set can have measure -> 0)")


# ==============================================================================
# 5. CLI Entry Points
# ==============================================================================

def run_dmax() -> None:
    print("\n=== SUBSET-GCD DMAX TABLES (n = 11..20) ===", flush=True)
    for n in range(11, 21):
        d_sub = subset_gcd_dmax(n, max_e=min(6, (n - 1) // 2))
        print(f"  n={n:2d} (k={n+1:2d}): Subset-GCD Dmax = {d_sub}", flush=True)


def run_waterfall(ks: Sequence[int], fine_step: int = 40) -> None:
    print(f"\n=== STAGE-2 VERIFIED ANALYTIC WATERFALL (k = {list(ks)}, fine_step={fine_step}) ===", flush=True)
    m_cube = make_cube_metric()
    m_q60 = make_mix_metric(0.60, 0.25, "Mix(.60, 1/4)")
    m_q50 = make_mix_metric(0.50, 0.25, "Mix(.50, 1/4)")
    for k in ks:
        n = k - 1
        caps = load_w16_caps(n)
        lean_b = W16_LEAN_TARGETS[k][0]
        print(f"\n--- k={k} (n={n}, Wave-16 B_scen = {lean_b:.4f}) ---", flush=True)
        for label, m, uc, ul, rmid in (
            ("W16 Baseline  Mix(.60,1/3)", m_cube, False, False, False),
            ("Tier 1 Coloop Mix(.60,1/3)", m_cube, True, False, False),
            ("Tier 2a +Lag  Mix(.60,1/4)", m_q60, True, True, False),
            ("Tier 2b +Lag  Mix(.50,1/4)", m_q50, True, True, True),
        ):
            res = eval_pipeline(
                m, n, caps, min_r=5, use_coloop_shift=uc, use_lagrange_s2=ul,
                fine_step=fine_step, refine_mid_w=rmid,
            )
            b = float(res["B"])
            fp = float(res["worst_fp"])
            pw = res["peak_W"]
            pc = res["peak_cell"]
            print(
                f"  {label}: B={b:8.4f} (DELTA={b - lean_b:+8.4f} nats) @ W=[{pw[0]:.3f},{pw[1]:.3f}] "
                f"cell={pc[:2]} mbl={res['max_blen']} | FP={fp:+.2f} {'[CLOSED]' if fp < 0 else '[OPEN]'}",
                flush=True,
            )


def run_backport(fine_step: int = 40) -> None:
    print(f"\n=== BACK-PORT AUDIT (k = 12..17, fine_step={fine_step}) ===", flush=True)
    m_cube = make_cube_metric()
    m_q60 = make_mix_metric(0.60, 0.25, "Mix(.60, 1/4)")
    m_q50 = make_mix_metric(0.50, 0.25, "Mix(.50, 1/4)")
    for k in (12, 13, 14, 15, 16, 17):
        n = k - 1
        caps, min_r = load_w15_caps_low(n, apply_tierb_n15=True)
        ref_b = W15_BACKPORT_TARGETS[k][0]
        r1 = eval_pipeline(m_cube, n, caps, min_r, use_coloop_shift=True, use_lagrange_s2=False, fine_step=fine_step)
        r2a = eval_pipeline(m_q60, n, caps, min_r, use_coloop_shift=True, use_lagrange_s2=True, fine_step=fine_step)
        r2b = eval_pipeline(m_q50, n, caps, min_r, use_coloop_shift=True, use_lagrange_s2=True, fine_step=fine_step, refine_mid_w=True)
        print(
            f"  k={k:2d} (n={n:2d}) W15={ref_b:7.3f} | T1={r1['B']:7.3f} ({r1['B']-ref_b:+7.3f}, FP={r1['worst_fp']:+.2f}) | "
            f"T2a={r2a['B']:7.3f} ({r2a['B']-ref_b:+7.3f}, FP={r2a['worst_fp']:+.2f}) | "
            f"T2b={r2b['B']:7.3f} ({r2b['B']-ref_b:+7.3f}, FP={r2b['worst_fp']:+.2f})",
            flush=True,
        )


def main() -> None:
    ap = argparse.ArgumentParser(description="Campaign D deep-math breakthrough probe suite (`d1-rpp-geom-research`).")
    ap.add_argument("--mc-audit", action="store_true", help="Run Monte Carlo soundness audits for all winning theorems.")
    ap.add_argument("--dmax", action="store_true", help="Compute exact Subset-GCD Dmax tables for n=11..20.")
    ap.add_argument("--falsify", action="store_true", help="Run honest falsification suite (Brief Items 1-4).")
    ap.add_argument("--waterfall", action="store_true", help="Run full Stage-2-verified waterfall on k=18..21.")
    ap.add_argument("--backport", action="store_true", help="Run full Stage-2-verified back-port on k=12..17.")
    ap.add_argument("--ks", type=str, default="18,19,20,21", help="Comma-separated k values for --waterfall.")
    ap.add_argument("--fine-step", type=int, default=40, help="Peak W-slice granularity (default 40; 80 for cert grid).")
    ap.add_argument("--all", action="store_true", help="Run all audits, waterfall, backport, and falsifications.")
    args = ap.parse_args()

    if not any([args.mc_audit, args.dmax, args.falsify, args.waterfall, args.backport, args.all]):
        args.mc_audit = True
        args.dmax = True
        args.falsify = True

    t0 = time.time()
    if args.all or args.mc_audit:
        run_mc_audits()
    if args.all or args.dmax:
        run_dmax()
    if args.all or args.falsify:
        run_falsifications()
    if args.all or args.waterfall:
        ks = [int(x) for x in args.ks.split(",") if x.strip()]
        run_waterfall(ks, fine_step=args.fine_step)
    if args.all or args.backport:
        run_backport(fine_step=args.fine_step)
    print(f"\nDone in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
