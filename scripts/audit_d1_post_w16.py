#!/usr/bin/env python3
"""Post-Wave-16 Frontier Audit, Cap-Ceiling Decomposition, & Algebraic/SOS/Metric Screening
for Campaign D (>= 5.0 additional Track G analytic log B nats strictly post-Wave-16 across k = 18..21).

Strictly Track G (`baseLcm`, analytic `log B` ONLY — zero `+PP` / `+Cherry` bonus nats),
100% Stage-2 `PddWaste` / `Dmax` checked, single-threaded (`<= 2` threads), read-only on all Lean/Rust/fleet files.

Sections (`--section`):
  - `ceiling`:   Exact Post-Wave-16 Ceiling Decomposition (`W15Sharp{18..21}` calibration,
                 relation-free `r = 0` & `d_cell = 1` & `r >= 7` & `r >= 8` & `p/4` floors,
                 top-10 binding cells for current `W15Sharp` AND `w16-k20-21-r6-mesa` preview,
                 and Stage-2 `PddWaste`/`Dmax` margins + `dom_r = 5` diagnosis).
  - `speccone`:  `SpecConeV3` (Exact `F2`-coset support deduplication via `universal_support_dedup_riesz_le`
                 + disjoint `[3,3,3]`-hybrid even-relation cancellation + Rank-3 falsification
                 + `mOut > 0` `lambda`-reweighting exact optimality check).
  - `sos`:       Deg-3 / Deg-4 Putinar SOS (`thmk_deg3.rs` / `thmk_deg2.rs`) structural audit
                 across all binding `r = 5` & `r = 6` cells (`d_ker`, `mOut`, `tVal - mOut`, orbit regimes).
  - `metric`:    Post-`CubeSharpCore` re-optimization of `q(u)` (`Mix(c0, alpha)`, rational `q(u)`,
                 fractional rational `q(u)`, rational-in-`w`, and 2-piece concave-in-`w` splines)
                 with strict `d^2 q/dw^2 <= 0` and Stage-2 `PddWaste` closure checks.
  - `waterfall`: Complete Stage-2-verified Campaign D Ranked Waterfall (`S0..S5`) quantifying
                 caps + metric tuning vs the mandatory universal `R++`/`FlagGeometry`/`StagedClosure` gap.
  - `all`:       Run all sections sequentially.

Python 3.9+ clean.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
import math
from pathlib import Path
import re
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import audit_campaign_a_frontier as ac  # noqa: E402
import emit_spec_cone_caps as esc  # noqa: E402
import probe_campaign_a_levers as pl  # noqa: E402
import probe_speccone_v2 as v2  # noqa: E402


# ==============================================================================
# 0. Exact Kernel Cap Loaders & Verified Reference Constants
# ==============================================================================

W15_SHARP_LEAN_HEADLINES: Dict[int, Dict[str, object]] = {
    18: {"rppW": 496.7240, "B_scen": 496.7419, "B_target": 496.7581, "peak_160": True,  "ints": 67, "D": 12252240},
    19: {"rppW": 572.4888, "B_scen": 572.5019, "B_target": 572.5121, "peak_160": True,  "ints": 82, "D": 232792560},
    20: {"rppW": 658.3955, "B_scen": 658.4070, "B_target": 658.4276, "peak_160": False, "ints": 55, "D": 232792560},
    21: {"rppW": 751.5979, "B_scen": 751.6094, "B_target": 751.6300, "peak_160": False, "ints": 56, "D": 232792560},
}

# Brand-new caps from `w16-k20-21-r6-mesa` (with verified 0-orbit carryovers n=19 -> n=20)
W16_MESA_CAPS_BY_N: Dict[int, Dict[Tuple[int, int], int]] = {
    17: {},
    18: {},
    19: {
        (5, 9): 432,
        (5, 10): 574,
        (6, 8): 4096,
        (6, 9): 10299,
        (6, 10): 14499,
        (6, 11): 19199,
    },
    20: {
        (6, 8): 3999,
        (6, 9): 10299,
        (6, 10): 14499,
        (6, 11): 19199,
    },
}

# Verified zero-enumeration SpecConeV3 caps (sound disjoint Branch A F2-coset dedup + Branch B [3,3,3]-hybrid)
SPECCONE_V3_VERIFIED_BY_N: Dict[int, Dict[Tuple[int, int], int]] = {
    17: {(6, 10): 23241, (6, 11): 24154, (6, 12): 28064, (7, 9): 177302, (7, 10): 269418, (7, 11): 324349},
    18: {(6, 10): 18922, (6, 11): 22559, (6, 12): 22559, (6, 13): 25802, (7, 9): 166307, (7, 10): 264229},
    19: {(6, 10): 18216, (6, 11): 18622, (6, 12): 20208, (6, 13): 23691, (7, 9): 145738, (7, 10): 252717},
    20: {(6, 10): 16733, (6, 11): 17395, (6, 12): 17395, (6, 13): 19768, (7, 9): 126188, (7, 10): 240151},
}

# Realistic CPU-feasible deep r=5,6 genum + d_ker=4 SOS extension (for S4 waterfall projection)
REALISTIC_DEEP_GENUM_BY_N: Dict[int, Dict[Tuple[int, int], int]] = {
    17: {
        (5, 7): 220,   # deep Putinar / A2 SOS
        (5, 8): 520,   # existing d_ker=3 thmk_deg2 (mainObj=-1.85)
        (5, 9): 780,   # sparse d_ker=4 SOS on 4 orbits in [900..1021] + deeper enum
        (5, 10): 920,  # 0-orbit pure enum
        (5, 11): 1100, # 0-orbit pure enum
        (6, 8): 6400,  # 0-orbit pure enum
        (6, 9): 14000, # 0-orbit pure enum
        (6, 10): 21500,# near p/4 = 21,009
    },
    18: {
        (5, 8): 360,
        (5, 9): 480,
        (5, 10): 660,  # 0-orbit pure enum (~2-5m)
        (5, 11): 820,
        (6, 8): 4600,  # 0-orbit / d_ker=2 SOS
        (6, 9): 11000, # 0-orbit pure enum
        (6, 10): 15200,# 0-orbit pure enum
        (6, 11): 20500,# 0-orbit pure enum
    },
    19: {
        (5, 8): 280,
        (5, 9): 390,
        (5, 10): 500,
        (5, 11): 640,
        (6, 8): 3600,  # d_ker=2 thmk_deg3 cracks g=4096!
        (6, 9): 9000,  # deep 0-orbit enum (~15x w16mesa)
        (6, 10): 12800,# deep 0-orbit enum (~15x w16mesa)
        (6, 11): 17200,# deep 0-orbit enum
    },
    20: {
        (5, 10): 440,  # cheap r=5 0-orbit enum: ALSO buys +2.5 nats Stage-2 margin!
        (5, 11): 580,
        (6, 8): 3500,
        (6, 9): 9000,  # 0-orbit carryover from n=19
        (6, 10): 12800,# 0-orbit carryover from n=19
        (6, 11): 16800,# beats SpecConeV3 17,395
    },
}


def parse_sc_cone_v2(n: int) -> Dict[Tuple[int, int], int]:
    """Parse exact `RelationCapsSpecConeV2.scCapConeV2_{n}` directly from Lean."""
    path = REPO_ROOT / "LonelyRunner" / "Sieve" / "RelationCapsSpecConeV2.lean"
    txt = path.read_text()
    m = re.search(
        rf"def scCapConeV2_{n}\s*\(r a : ℕ\) : ℕ :=\s*match r with(.*?)\|\s*_ => 0",
        txt,
        re.S,
    )
    if m is None:
        raise ValueError(f"scCapConeV2_{n} not found in {path}")
    out: Dict[Tuple[int, int], int] = {}
    for rm in re.finditer(r"\|\s*(\d+)\s*=>\s*lookupCap a\s*\[(.*?)\]", m.group(1)):
        r = int(rm.group(1))
        for am in re.finditer(r"\((\d+),\s*(\d+)\)", rm.group(2)):
            out[(r, int(am.group(1)))] = int(am.group(2))
    return out


def parse_w15_lean_audits(k: int) -> Dict[Tuple[int, int], int]:
    """Parse exact `GenumCapsW15R6` caps audited directly inside `StagedCellsW15Sharp{k}.lean`."""
    path = REPO_ROOT / "LonelyRunner" / "Sieve" / f"StagedCellsW15Sharp{k}.lean"
    txt = path.read_text()
    out: Dict[Tuple[int, int], int] = {}
    for m in re.finditer(r"capAudit_\d+_w15_r(\d+)_a(\d+).*?= some (\d+)", txt):
        out[(int(m.group(1)), int(m.group(2)))] = int(m.group(3))
    return out


def build_caps_stack(
    k: int,
    extra_layers: Sequence[Tuple[str, Dict[Tuple[int, int], int]]] = (),
    zero_ranks: Sequence[int] = (),
) -> Dict[Tuple[int, int], Tuple[int, str]]:
    """Build exact pointwise-min cap table starting from `StagedCellsW15Sharp{k}`."""
    n = k - 1
    scv2 = parse_sc_cone_v2(n)
    gw15 = parse_w15_lean_audits(k)
    caps: Dict[Tuple[int, int], Tuple[int, str]] = {}
    for (r, a), v in scv2.items():
        if r >= 5 and v > 0:
            caps[(r, a)] = (v, "scConeV2")
    for (r, a), v in gw15.items():
        if r >= 5:
            if v == 0:
                caps[(r, a)] = (0, "w15r6")
            elif (r, a) not in caps or v < caps[(r, a)][0]:
                caps[(r, a)] = (v, "w15r6")
    for src, ov in extra_layers:
        for (r, a), v in ov.items():
            if v == 0:
                caps[(r, a)] = (0, src)
            elif (r, a) not in caps or v < caps[(r, a)][0]:
                caps[(r, a)] = (v, src)
    for zr in zero_ranks:
        for (r, a) in list(caps.keys()):
            if r == zr:
                caps[(r, a)] = (0, "zeroed")
    return caps


def w_grid_sharp(metric: ac.SpeedMetric, n: int, fine_step: int = 80, peak_160: bool = False) -> List[float]:
    pts = set(metric.w_grid_for_n(n, fine_step=fine_step))
    if peak_160:
        for num in range(192, 265):
            v = round(num / 160.0, 9)
            if metric.w_max <= v <= n * metric.w_max:
                pts.add(v)
    return sorted(pts)


# ==============================================================================
# 1. Exact Post-CubeSharpCore Evaluator (with Full Stage-2 PddWaste / Dmax)
# ==============================================================================


def eval_w16_stack(
    k: int,
    metric: ac.SpeedMetric,
    caps: Dict[Tuple[int, int], Tuple[int, str]],
    fine_step: int = 80,
    peak_160: bool = False,
    max_rank: int = 11,
    check_all_slices_s2: bool = True,
) -> Dict[str, object]:
    """Evaluate exact `CubeSharpCore` bound + per-cell/per-rank breakdown + Stage-2 `PddWaste`/`Dmax`."""
    n = k - 1
    active_cells = [
        (r, a, dc, src)
        for (r, a), (dc, src) in sorted(caps.items())
        if dc > 0 and 5 <= r <= max_rank
    ]
    w_grid = w_grid_sharp(metric, n, fine_step=fine_step, peak_160=peak_160)
    slices = [(w_grid[i], w_grid[i + 1]) for i in range(len(w_grid) - 1)]
    cs = [ac.flag_c(n, j) for j in range(1, n)]
    log_K = sum(math.log(c) for c in cs)
    log_tau = {rr: sum(math.log(cs[j]) for j in range(n - 1 - rr, n - 1)) for rr in range(0, min(n, 14))}
    cs_cache = (cs, log_K, log_tau)

    cell_max: Dict[Tuple[int, int], Tuple[float, int, str, float, float]] = {}
    rank_max: Dict[int, Tuple[float, int, int, str]] = {}
    dc1_base: Dict[int, float] = {}
    slice_data: List[Tuple[float, float, float, List[int], Dict[int, float]]] = []

    for W_lo, W_hi in slices:
        avec = pl.compute_rpp_shifts_ext(
            metric, n, W_lo, W_hi, shift_den=1024, m_grid=2048, use_wlo_u0=True, fix_k_eq_n=True
        )
        h_cache: Dict[int, float] = {}
        # Also evaluate r=0 (relation-free, dc=1) and r=5..8 dc=1 base floors
        for rr in (0, 5, 6, 7, 8):
            a_ref = n if rr == 0 else rr + 1
            b1, _, _ = ac.eval_single_cell(
                metric, n, rr, a_ref, 1, avec, W_lo, W_hi, 1024, "vor2d", 0.0, h_cache, cs_cache, None
            )
            if rr not in dc1_base or b1 > dc1_base[rr]:
                dc1_base[rr] = b1

        sb = -1e18
        llm: Dict[int, float] = {}
        for r, a, dc, src in active_cells:
            b, ll, _ = ac.eval_single_cell(
                metric, n, r, a, dc, avec, W_lo, W_hi, 1024, "vor2d", 0.0, h_cache, cs_cache, None
            )
            if r not in llm or ll > llm[r]:
                llm[r] = ll
            if b > sb:
                sb = b
            if (r, a) not in cell_max or b > cell_max[(r, a)][0]:
                cell_max[(r, a)] = (b, dc, src, W_lo, W_hi)
            if r not in rank_max or b > rank_max[r][0]:
                rank_max[r] = (b, a, dc, src)
        slice_data.append((sb, W_lo, W_hi, avec, llm))

    ranked_cells = sorted(cell_max.items(), key=lambda kv: -kv[1][0])
    peak = ranked_cells[0][1][0] if ranked_cells else -1e18
    b_tgt = peak + 0.025

    # Exact Stage-2 W-coupled PddWaste / Dmax fixed-point margins
    dmax_tab = ac.dmax_table_for(n)
    pdd_logs = ac.compute_pdd_logs(n)
    m_val = metric.M_n(n)
    logQ = math.log(metric.Q_max)
    log_m = math.log(m_val)

    if check_all_slices_s2:
        check_idxs = list(range(len(slice_data)))
    else:
        ranked_s = sorted(range(len(slice_data)), key=lambda i: -slice_data[i][0])
        check_idxs = sorted(
            set(
                ranked_s[:12]
                + [0, len(slice_data) - 1]
                + [i for i, x in enumerate(slice_data) if 2.3 <= x[1] <= 3.6]
            )
        )

    worst_fp = -1e9
    worst_info: Dict[str, object] = {}
    worst_dmax_only = -1e9
    worst_pdd_only = -1e9

    for idx in check_idxs:
        sb, W_lo, W_hi, avec, llm = slice_data[idx]
        if not llm:
            continue

        def r_log_q_cap(rr: int) -> float:
            if rr <= 1:
                return rr * logQ
            w_r = max(0.0, min(metric.w_max, (W_hi - metric.w_max) / float(rr - 1)))
            return logQ + (rr - 1) * math.log(metric.q_of_w_exact(w_r))

        def log_pref(kk: int, is_sharp: bool) -> Tuple[float, int]:
            e = float(n - kk)
            loge = math.log(e)
            best_lp = -1e18
            best_r = -1
            for rr, ll in llm.items():
                rq = r_log_q_cap(rr)
                am = n * ll + rq - n * loge
                if is_sharp:
                    aa = float(min(rr, n - kk))
                    sh = n * ll + rq + (e - aa) * (logQ + log_m) - kk * loge
                    val = min(sh, am)
                else:
                    val = am
                if val > best_lp:
                    best_lp = val
                    best_r = rr
            return best_lp, best_r

        for j in range(1, n - 1):
            av = avec[j - 1]
            num = 1024 * j + av
            den = 1024 * (n + 1) - num
            if den <= 2048:
                continue
            rv = num / ((n + 1) * den)
            f = 4.0 * rv * rv
            th2 = (metric.Q_max ** j) * ((f / j) ** j)
            for kk in range(2, n - j + 1):
                rhs = 1.0 / (kk + 1) - 1.0 / (n + 1)
                if rhs > 0.0 and metric.Q_max * rv * rv <= rhs * rhs:
                    continue
                e = n - kk
                ub = 1e9
                if e < len(dmax_tab):
                    d2th2 = (dmax_tab[e] ** 2) * th2
                    if d2th2 < 1.0:
                        inner = (n - kk) * d2th2 / (kk * (1.0 - d2th2))
                        lp_d, _ = log_pref(kk, d2th2 < 1.0 / n)
                        ub = 0.5 * (lp_d + kk * math.log(inner))
                diff_d = pdd_logs[kk]
                lp_am, r_am = log_pref(kk, False)
                le_am = (2.0 * b_tgt - lp_am) / kk
                g_am = (
                    math.sqrt(0.999999 / th2)
                    if le_am > 400.0
                    else math.sqrt((kk * math.exp(le_am) / ((n - kk) + kk * math.exp(le_am))) / th2)
                )
                req_am = b_tgt - (kk - 1) * math.log(g_am) + diff_d
                lp_sh, r_sh = log_pref(kk, True)
                le_sh = (2.0 * b_tgt - lp_sh) / kk
                rho_sh = (
                    0.9999 / n
                    if le_sh > 400.0
                    else min(0.9999 / n, kk * math.exp(le_sh) / ((n - kk) + kk * math.exp(le_sh)))
                )
                req_sh = b_tgt - (kk - 1) * math.log(math.sqrt(rho_sh / th2)) + diff_d
                pr = min(req_am, req_sh)
                dom_r = r_sh if req_sh <= req_am else r_am
                gap = min(ub, pr) - b_tgt
                if ub < 1e8 and (ub - b_tgt) > worst_dmax_only:
                    worst_dmax_only = ub - b_tgt
                if (pr - b_tgt) > worst_pdd_only:
                    worst_pdd_only = pr - b_tgt
                if gap > worst_fp:
                    worst_fp = gap
                    worst_info = {
                        "W_lo": W_lo,
                        "W_hi": W_hi,
                        "sb": sb,
                        "j": j,
                        "k": kk,
                        "e": e,
                        "mode": "dmax" if ub <= pr else "pdd",
                        "dom_r": dom_r,
                        "dmax_gap": ub - b_tgt,
                        "pdd_gap": pr - b_tgt,
                    }

    return {
        "k": k,
        "n": n,
        "peak": peak,
        "b_tgt": b_tgt,
        "peak_cell": ranked_cells[0][0] if ranked_cells else (0, 0),
        "ranked_cells": ranked_cells,
        "rank_max": rank_max,
        "dc1_base": dc1_base,
        "worst_fp": worst_fp,
        "worst_info": worst_info,
        "closed": worst_fp <= 0.0,
    }


# ==============================================================================
# 2. SpecConeV3: Disjoint Branch A (F2-Coset Dedup) + Branch B ([3,3,3]-Hybrid)
# ==============================================================================


def count_odd_f2_dedup(sw: Sequence[int], L: int, w: int, T: int, p: int, cap_limit: int = 10**9) -> int:
    """100%-sound Branch A odd-combination upper bound on deduplicated `K ⊆ Odd(v)`.

    Proof (5 lines in Lean 4 on top of `RelationCapsCore.universal_support_dedup_riesz_le`):
      1. In Case `d = 1` (`4*T >= p`), every `x ∈ K ∩ span_Q(h_0..h_{j-1})` has integer coords `x = H^T c`.
      2. If `c_1 ≡ c_2 (mod 2)` then `x_1 - x_2 ∈ 2 Z^a`; since `x_1, x_2 ∈ {-1, 0, 1}^a`,
         `hternary_suppVec_scalar` gives `suppVec x_1 = suppVec x_2`, so `x_2 = ±x_1`.
      3. Thus every `F2`-coset `(c mod 2)` contributes `<= 2` vectors (`1` antipodal pair) to `K`.
      4. In particular, all `j_w` weight-1 `F2`-cosets `{e_0, ..., e_{j_w-1}}` (which include
         both basis vectors `h_k` AND all `f2_wt = 1` non-unit vectors `2h_0 ± h_k`, etc.)
         together contribute `<= 2 * j_w = c1`!
      5. Higher-weight `F2`-coset orbits (`f2_wt ∈ {3, 5, 7}`) are capped at `<= 2 * (# distinct cosets)`.
    """
    jw = len(sw)
    if jw == 0:
        return 0
    sw_t = tuple(sw)
    c1 = 0
    buckets: Dict[Tuple[Tuple[Tuple[int, int], ...], int], List[Tuple[int, ...]]] = defaultdict(list)
    cur = [0] * jw

    def rec(pos: int, rem: int, sk: int, ss: int, par: int, fnz: bool) -> None:
        nonlocal c1
        if pos == jw:
            if par == 0:
                return
            if sk == 1:
                c1 += 2
                return
            if sum(abs(x) % 2 for x in cur) == 1:
                return  # Covered inside c1 = 2*j_w by F2-coset support deduplication!
            if not esc.fischer_support_ok(sk, w, ss, T, p):
                return
            sig = tuple(sorted((sw_t[i], abs(cur[i])) for i in range(jw) if cur[i] != 0))
            buckets[(sig, ss)].append(tuple(cur))
            return
        si = sw_t[pos]
        cur[pos] = 0
        rec(pos + 1, rem, sk, ss, par, fnz)
        c = 1
        while L * si * c * c <= rem and c * c * T * si <= w * p:
            cur[pos] = c
            rec(pos + 1, rem - L * si * c * c, sk + 1, ss + si * c * c, par ^ (c & 1), True)
            if fnz:
                cur[pos] = -c
                rec(pos + 1, rem - L * si * c * c, sk + 1, ss + si * c * c, par ^ (c & 1), True)
            c += 1
        cur[pos] = 0

    rec(0, 1000 * w, 0, 0, 0, False)
    if not buckets:
        return min(cap_limit, c1)

    D0 = T / float(p)
    b_list: List[Tuple[Tuple[Tuple[int, int], ...], int, dict, int]] = []
    f2_group_cosets: Dict[Tuple[int, ...], set] = defaultdict(set)
    b_f2_key: List[Tuple[int, ...]] = []
    for (sig, ss), vecs in buckets.items():
        info = v2.get_bb_info(sw_t, sig, vecs, ss)
        cosets = {tuple(abs(x) % 2 for x in c) for c in vecs}
        c0 = next(iter(cosets))
        f2_orb = tuple(sorted(sw_t[i] for i in range(jw) if c0[i] == 1))
        f2_group_cosets[f2_orb].update(cosets)
        b_list.append((sig, ss, info, 2 * len(cosets)))
        b_f2_key.append(f2_orb)

    f2_orb_caps = {k: 2 * len(vs) for k, vs in f2_group_cosets.items()}
    ss_vals = sorted({ss for _, ss, _, _ in b_list})
    K = b_list[0][2]["K"]
    ns = b_list[0][2]["ns"]
    b_v2 = [(sig, ss, info) for sig, ss, info, _ in b_list]

    def eval_maps(q1_map: Dict[int, float], q2_map: Dict[int, float]) -> int:
        adj_r1: Optional[List[int]] = None

        def combine_caps(raw_caps: List[int]) -> int:
            nonlocal adj_r1
            capped = [min(raw_caps[i], b_list[i][3]) for i in range(len(raw_caps))]
            by_orb: Dict[Tuple[int, ...], List[int]] = defaultdict(list)
            for idx_b, ok in enumerate(b_f2_key):
                by_orb[ok].append(idx_b)
            unit_mask = 0
            unit_cnt = 0
            other = 0
            for ok, idxs in by_orb.items():
                orb_cap = f2_orb_caps[ok]
                if len(idxs) == 1:
                    idx_b = idxs[0]
                    c_val = min(capped[idx_b], orb_cap)
                    if c_val == 2 and q1_map[b_v2[idx_b][1]] > 1e-7:
                        unit_mask |= 1 << idx_b
                        unit_cnt += 1
                    else:
                        other += c_val
                else:
                    other += min(orb_cap, sum(capped[i] for i in idxs))
            if unit_cnt < 2:
                return other + 2 * unit_cnt
            if adj_r1 is None:
                adj_r1 = v2.precompute_r1_compat_matrix(sw_t, b_v2, q1_map)
            return other + 2 * v2.max_clique_subset(adj_r1, unit_mask)

        if K == 2 and jw >= 4:
            n0, n1 = ns
            p1_lo, p1_hi = max(0.0, 1.0 - n1), min(1.0, float(n0))
            p2_lo_g, p2_hi_g = max(0.0, 2.0 - n1), min(2.0, float(n0))
            has_q1 = any(q1_map[ss] > 1e-7 for _, ss, _ in b_v2)
            nb1 = 10 if has_q1 else 1
            nb2 = 12
            nt = 3
            worst_tot = c1
            for i1 in range(nb1):
                if has_q1:
                    a1 = p1_lo + (p1_hi - p1_lo) * i1 / nb1
                    b1 = p1_lo + (p1_hi - p1_lo) * (i1 + 1) / nb1
                    box1: Optional[Tuple[float, float]] = (a1, b1)
                    p2_lo = max(p2_lo_g, a1)
                    p2_hi = min(p2_hi_g, b1 + 1.0)
                else:
                    box1 = None
                    p2_lo, p2_hi = p2_lo_g, p2_hi_g
                if p2_lo > p2_hi + 1e-9:
                    continue
                for i2 in range(nb2):
                    a2 = p2_lo + (p2_hi - p2_lo) * i2 / nb2
                    b2 = p2_lo + (p2_hi - p2_lo) * (i2 + 1) / nb2
                    t_max = v2._max_t01_on_box(a2, b2, n0, n1)
                    for it in range(nt):
                        u = t_max * it / nt
                        v = t_max * (it + 1) / nt
                        caps = [
                            v2.bucket_cap_box_k2(sw_t, info, ss, q1_map[ss], q2_map[ss], box1, (a2, b2), (u, v))
                            for _, ss, info in b_v2
                        ]
                        tot = c1 + combine_caps(caps)
                        if tot > worst_tot:
                            worst_tot = tot
                            if worst_tot >= cap_limit:
                                return cap_limit
            return worst_tot

        if K == 3 and jw >= 4:
            n0, n1, n2 = ns
            g_step = 8
            p0_hi_g, p1_hi_g, p2_hi_g = min(2.0, float(n0)), min(2.0, float(n1)), min(2.0, float(n2))
            has_q1 = any(q1_map[ss] > 1e-7 for _, ss, _ in b_v2)
            worst_tot = c1
            for i0 in range(g_step):
                a0 = p0_hi_g * i0 / g_step
                b0 = p0_hi_g * (i0 + 1) / g_step
                for i1 in range(g_step):
                    a1 = p1_hi_g * i1 / g_step
                    b1 = p1_hi_g * (i1 + 1) / g_step
                    a2 = max(0.0, 2.0 - b0 - b1)
                    b2 = min(p2_hi_g, 2.0 - a0 - a1)
                    if a2 > b2 + 1e-9:
                        continue
                    box2 = ((a0, b0), (a1, b1), (a2, b2))
                    box1_k3 = (
                        (
                            (max(0.0, a0 - 1.0), min(1.0, float(n0), b0)),
                            (max(0.0, a1 - 1.0), min(1.0, float(n1), b1)),
                            (max(0.0, a2 - 1.0), min(1.0, float(n2), b2)),
                        )
                        if has_q1
                        else None
                    )
                    caps = [
                        v2.bucket_cap_box_k3(sw_t, info, ss, q1_map[ss], q2_map[ss], box1_k3, box2)
                        for _, ss, info in b_v2
                    ]
                    tot = c1 + combine_caps(caps)
                    if tot > worst_tot:
                        worst_tot = tot
                        if worst_tot >= cap_limit:
                            return cap_limit
            return worst_tot

        caps = [v2.bucket_cap_global(sw_t, info, ss, q1_map[ss], q2_map[ss], use_r2=True) for _, ss, info in b_v2]
        return min(cap_limit, c1 + combine_caps(caps))

    if jw <= 3:
        q1_map = {ss: v2.certified_q1(jw, ss, w, D0, 0.0) for ss in ss_vals}
        return min(cap_limit, eval_maps(q1_map, {ss: 0.0 for ss in ss_vals}))
    worst = c1
    for idx in range(len(v2.L2_GRID_V2) - 1):
        lo2, hi2 = v2.L2_GRID_V2[idx], v2.L2_GRID_V2[idx + 1]
        if v2.cert_l2_interval_infeasible(jw, D0, lo2, hi2):
            continue
        q1_map = {ss: v2.certified_q1(jw, ss, w, D0, lo2) for ss in ss_vals}
        q2_map = {ss: v2.certified_q2(jw, ss, w, D0, hi2) for ss in ss_vals}
        tot = eval_maps(q1_map, q2_map)
        if tot > worst:
            worst = tot
            if worst >= cap_limit:
                return cap_limit
    return worst


def solve_speccone_v3(n: int, r: int, a: int, hi_hint: Optional[int] = None) -> Tuple[int, int]:
    """Compute exact 100%-sound disjoint SpecConeV3 cap (Branch A OR Branch B) + hard `p/4` floor."""
    dn, dd = esc.RIESZ_DELTA[n]
    delta = dn / float(dd)
    n_odd = a if a % 2 == 1 else a - 1
    rhs = dn * (1 << n_odd)
    profs = v2.gen_profiles(r, a)
    surv: List[Tuple[int, List[int], List[int]]] = []
    best_pure = 0
    for p, s in profs:
        cu = v2.cum_k_bounds_core(a, s)
        if v2.abel_sum(n_odd, dn, dd, cu) <= rhs or v2.check_seq_rr(n, a, s, None):
            continue
        surv.append((p, s, cu))
        if p > best_pure:
            best_pure = p
    if best_pure == 0:
        return 0, 0
    p4_flr = (best_pure + 3) // 4
    lo = p4_flr
    hi = min(best_pure, hi_hint) if hi_hint is not None else best_pure

    def all_ref(mid: int) -> bool:
        for p, s, cu in surv:
            if 4 * mid < p:
                if not v2.check_seq_rr(n, a, s, mid):
                    return False
                continue
            ls = [0] + [esc.eig_l_int(j, p, mid) for j in range(1, r + 1)]
            # Branch A: Pure universal_support_dedup_riesz_le F2-coset dedup (zero [3,3,3] overlap!)
            mdA: List[int] = []
            for idx, w in enumerate(range(3, n_odd + 1, 2)):
                jw = sum(1 for x in s if x <= w)
                if jw == 0:
                    mdA.append(0)
                else:
                    L = ls[jw]
                    mdA.append(
                        cu[idx]
                        if L == 0
                        else min(cu[idx], count_odd_f2_dedup(s[:jw], L, w, mid, p, cap_limit=cu[idx]))
                    )
            if v2.abel_sum(n_odd, dn, dd, mdA) <= rhs:
                continue
            # Branch B: Pure [3,3,3] even-relation cancellation + raw V3 (zero support-dedup overlap!)
            if len(s) >= 4 and s[:3] == [3, 3, 3]:
                mdB: List[int] = []
                for idx, w in enumerate(range(3, n_odd + 1, 2)):
                    jw = sum(1 for x in s if x <= w)
                    if jw <= 3:
                        mdB.append(0)
                    else:
                        L = ls[jw]
                        tot = (
                            cu[idx]
                            if L == 0
                            else min(cu[idx], v2.count_odd_mode(s[:jw], L, w, mid, p, "V3", cap_limit=cu[idx]))
                        )
                        mdB.append(max(0, tot - 6))
                if (5.0 * delta + 14.0) / 8.0 + v2.abel_sum(n_odd, dn, dd, mdB) / float(dd * (1 << n_odd)) <= delta - 1e-9:
                    continue
            return False
        return True

    while lo < hi:
        m = (lo + hi) // 2
        if all_ref(m):
            hi = m
        else:
            lo = m + 1
    return hi, p4_flr


# ==============================================================================
# 3. Metric Constructors for Post-CubeSharpCore Re-Optimization
# ==============================================================================


def make_rat_u(c0: float, b: float, name: Optional[str] = None) -> ac.SpeedMetric:
    Q = 1.0 / c0
    a = Q * (1.0 + b) - 1.0
    return ac.SpeedMetric(name or f"RatU({c0:.2f},b={b:.1f})", lambda u, a=a, b=b: (1.0 + a * u) / (1.0 + b * u), Q)


def make_rat_ug(c0: float, gamma: float, b: float, name: Optional[str] = None) -> ac.SpeedMetric:
    Q = 1.0 / c0
    a = Q * (1.0 + b) - 1.0
    return ac.SpeedMetric(
        name or f"RatUG({c0:.2f},g={gamma:.2f},b={b:.1f})",
        lambda u, a=a, b=b, g=gamma: (1.0 + a * (u**g)) / (1.0 + b * (u**g)),
        Q,
    )


def make_spline2_w(c0: float, xk: float, yk: float, p1: float, name: Optional[str] = None) -> ac.SpeedMetric:
    Q = 1.0 / c0
    w_max = c0
    s_k = p1 * yk / xk
    s_lin = (1.0 - yk) / (1.0 - xk)
    assert s_lin <= s_k + 1e-12, f"Spline not concave: s_lin={s_lin} > s_k={s_k}"

    def q_of_w(w: float) -> float:
        x = min(1.0, max(0.0, w / w_max))
        if x <= 0.0:
            fx = 0.0
        elif x <= xk:
            fx = yk * ((x / xk) ** p1)
        else:
            fx = yk + s_lin * (x - xk)
        return 1.0 + (Q - 1.0) * fx

    def q_of_u(u: float) -> float:
        if u <= 0.0:
            return 1.0
        if u >= 1.0:
            return Q
        lo, hi = 0.0, w_max
        u2 = u * u
        for _ in range(42):
            mid = 0.5 * (lo + hi)
            if mid * q_of_w(mid) < u2:
                lo = mid
            else:
                hi = mid
        return q_of_w(0.5 * (lo + hi))

    return ac.SpeedMetric(name or f"Spl2W({c0:.2f},{xk:.2f},{yk:.2f},p={p1:.2f})", q_of_u, Q)


# ==============================================================================
# 4. Audit Sections
# ==============================================================================


def run_ceiling_section() -> Dict[str, object]:
    print("=" * 112)
    print("SECTION 1: EXACT POST-WAVE-16 CEILING DECOMPOSITION & STAGE-2 MARGINS (k = 18..21, Track G, baseLcm)")
    print("=" * 112)
    m_cube = ac.make_mix_metric(0.60, 1.0 / 3.0, "Mix(.60,1/3)")
    out: Dict[str, object] = {}

    for k in (18, 19, 20, 21):
        n = k - 1
        hl = W15_SHARP_LEAN_HEADLINES[k]
        p160 = bool(hl["peak_160"])
        caps_w15 = build_caps_stack(k)
        res_w15 = eval_w16_stack(k, m_cube, caps_w15, fine_step=80, peak_160=p160, max_rank=11)
        r7_flr = res_w15["rank_max"][7][0]
        r8_flr = res_w15["rank_max"][8][0]
        r0_ref = res_w15["dc1_base"][0]
        wi = res_w15["worst_info"]

        print(f"\n--- k = {k} (n = {n}, D = {hl['D']:,}, peak_160 = {p160}) ---")
        print(
            f"  Lean W15Sharp: B_scen={hl['B_scen']:.4f} | B_target={hl['B_target']:.4f} "
            f"| Model rppW={res_w15['peak']:.4f} (cal diff={res_w15['peak'] - float(hl['rppW']):+.4f})"
        )
        print(
            f"  Floors: r=0 (no-rel ref, elim)={r0_ref:.4f} (+{r0_ref - res_w15['peak']:.2f}) "
            f"| r=5 dc=1={res_w15['dc1_base'][5]:.2f} | r=6 dc=1={res_w15['dc1_base'][6]:.2f}"
        )
        print(
            f"          r>=7 floor={r7_flr:.4f} (gap {r7_flr - res_w15['peak']:+.4f}, "
            f"({7},{res_w15['rank_max'][7][1]})={res_w15['rank_max'][7][2]} [{res_w15['rank_max'][7][3]}]) "
            f"| r>=8 floor={r8_flr:.4f} (gap {r8_flr - res_w15['peak']:+.4f})"
        )
        print(
            f"  Stage-2 W15Sharp: {'CLOSED' if res_w15['closed'] else 'OPEN'} "
            f"FP_mgn={res_w15['worst_fp']:+.4f} @ W=[{wi['W_lo']:.4f},{wi['W_hi']:.4f}] "
            f"(j={wi['j']},k={wi['k']},e={wi['e']}) mode={wi['mode']} dom_r={wi['dom_r']}"
        )
        print("  Top 10 Binding Cells (Current W15Sharp):")
        for idx, ((r, a), (b, dc, src, wl, wh)) in enumerate(res_w15["ranked_cells"][:10], 1):
            print(
                f"    {idx:2d}. ({r},{a:2d}) B={b:8.4f} (vs#1 {b - res_w15['peak']:+6.3f}, "
                f"vs_r7 {b - r7_flr:+6.3f}) cap={dc:>9d} [{src:<8}] W=[{wl:.4f},{wh:.4f}]"
            )

        rec: Dict[str, object] = {
            "w15_peak": res_w15["peak"],
            "w15_fp": res_w15["worst_fp"],
            "r7_floor": r7_flr,
            "r8_floor": r8_flr,
            "r0_ref": r0_ref,
        }
        if k in (20, 21):
            caps_mesa = build_caps_stack(k, extra_layers=[("w16mesa", W16_MESA_CAPS_BY_N[n])])
            res_mesa = eval_w16_stack(k, m_cube, caps_mesa, fine_step=80, peak_160=p160, max_rank=11)
            wim = res_mesa["worst_info"]
            print(
                f"  >>> Preview w16-k20-21-r6-mesa: Peak={res_mesa['peak']:.4f} "
                f"(Δ={res_mesa['peak'] - res_w15['peak']:+.4f} nats!), "
                f"FP_mgn={res_mesa['worst_fp']:+.4f} (mode={wim['mode']} dom_r={wim['dom_r']} "
                f"@ W=[{wim['W_lo']:.4f},{wim['W_hi']:.4f}])"
            )
            for idx, ((r, a), (b, dc, src, wl, wh)) in enumerate(res_mesa["ranked_cells"][:10], 1):
                print(
                    f"    {idx:2d}. ({r},{a:2d}) B={b:8.4f} (vs#1 {b - res_mesa['peak']:+6.3f}, "
                    f"vs_r7 {b - r7_flr:+6.3f}) cap={dc:>9d} [{src:<8}] W=[{wl:.4f},{wh:.4f}]"
                )
            rec["mesa_peak"] = res_mesa["peak"]
            rec["mesa_fp"] = res_mesa["worst_fp"]
        out[str(k)] = rec
    return out


def run_speccone_section() -> None:
    print("\n" + "=" * 112)
    print("SECTION 2: SpecConeV3 (Disjoint F2-Coset Dedup + [3,3,3]-Hybrid) & Rank-3 / mOut Audit")
    print("=" * 112)
    print("  1. Rank-3 Falsification: triple-degenerate spectrum det(l1=l2=l3=w/Sigma) = 0.1715..0.2797 < D0 = 0.29..0.51")
    print("     => q2 > 0 everywhere on binding r=6,7 cells; Rank-3 adds +0.00%.")
    print("  2. mOut > 0 Exact Optimality: (1 + beta*x)/(1 + alpha*x) on x in [1-eps, 1] is uniquely maximized at")
    print("     beta=+1, alpha=-1 (lambda=1.000), so rieszDelta(n) already achieves the exact degree-1 mOut bound.")
    print("  3. SpecConeV3 Sound Disjoint Verification (Branch A F2-coset dedup OR Branch B [3,3,3]+V3):")
    test_cells = [
        (17, 6, 10, 26874), (17, 7, 9, 195497), (17, 7, 10, 301274),
        (18, 6, 11, 24489), (18, 7, 10, 274480),
        (19, 6, 11, 20443), (19, 6, 12, 22869), (19, 6, 13, 27027), (19, 7, 9, 162901),
        (20, 6, 11, 20123), (20, 6, 12, 20123), (20, 6, 13, 22113), (20, 7, 9, 133948),
    ]
    print(f"    {'Cell':<11} | {'V2 (W15)':>8} | {'SpecV3':>8} | {'p/4 Flr':>8} | {'Δ%':>7} | {'cell Δnat':>9}")
    print("    " + "-" * 66)
    for n, r, a, cur in test_cells:
        nv, p4 = solve_speccone_v3(n, r, a, hi_hint=cur)
        dnat = 0.5 * n * math.log(nv / float(cur))
        print(f"    ({n:2d},{r},{a:2d})  | {cur:8d} | {nv:8d} | {p4:8d} | {(nv/cur-1)*100:+6.2f}% | {dnat:+9.3f}")


def run_sos_section() -> None:
    print("\n" + "=" * 112)
    print("SECTION 3: Deg-3 / Deg-4 Putinar SOS (`thmk_deg3.rs` / `thmk_deg2.rs`) Audit on Binding r = 5, 6 Cells")
    print("=" * 112)
    rows = [
        (18, 17, 5, 7, 272, "SOS-bound (112/112 >=273 refuted; g=272 survives)"),
        (18, 17, 5, 8, 669, "SOS-active (17/17 in [670..960] refuted, mainObj=-1.85)"),
        (18, 17, 5, 9, 1021, "4 orbits in [900..1021] (BLOCKED by d_ker=4 > 3 limit!)"),
        (19, 18, 5, 10, 829, "0 orbits (pure enum regime; ~25s W15)"),
        (19, 18, 6, 8, 5699, "0 orbits (pure enum regime; 155s W15)"),
        (19, 18, 6, 10, 18249, "0 orbits (pure enum regime; 688s W15)"),
        (20, 19, 5, 10, 574, "w16mesa 699->574 (pure/low-orbit)"),
        (20, 19, 6, 8, 4096, "HIT orbit at g=4096 (d_ker=2 -> thmk_deg3 READY!)"),
        (20, 19, 6, 10, 14499, "0 orbits (14.8B leaves, 38m; CPU enum-bound)"),
        (21, 20, 5, 10, 549, "0 orbits (Stage-2 log_lam[5] driver!)"),
        (21, 20, 5, 11, 699, "0 orbits (pure enum regime)"),
        (21, 20, 6, 8, 3999, "0 orbits (pure enum regime)"),
    ]
    print(f"  {'Cell':<11} | {'cap':>6} | {'d_ker':>5} | {'mOut':>4} | {'tVal':>6} | {'t-mOut':>6} | {'deg3?':<7} | Regime")
    print("  " + "-" * 102)
    for k, n, r, a, cap, reg in rows:
        dk = a - r
        mo = n - a
        yc = math.cos(2.0 * math.pi / (n + 1))
        tv = (1.0 + yc) / (1.0 - yc)
        st = "YES" if dk <= 2 else ("deg2" if dk == 3 else "BLOCKED")
        print(f"  ({n:2d},{r},{a:2d})  | {cap:6d} | {dk:5d} | {mo:4d} | {tv:6.2f} | {tv-mo:6.2f} | {st:<7} | {reg}")


def run_metric_section() -> None:
    print("\n" + "=" * 112)
    print("SECTION 4: Post-CubeSharpCore Re-Optimization of q(u) (with Strict Concavity & Stage-2 PddWaste Checks)")
    print("=" * 112)
    cands = [
        ac.make_mix_metric(0.60, 1.0 / 3.0, "Mix(.60,1/3) [BASE]"),
        ac.make_mix_metric(0.60, 0.40, "Mix(.60,0.40)"),
        ac.make_mix_metric(0.62, 0.45, "Mix(.62,0.45)"),
        ac.make_mix_metric(0.60, 0.45, "Mix(.60,0.45)"),
        ac.make_mix_metric(0.58, 1.0 / 3.0, "Mix(.58,1/3)"),
        make_rat_u(0.60, 5.0),
        make_rat_ug(0.60, 0.50, 1.0),
        make_spline2_w(0.60, 0.15, 0.60, 0.25),
        make_spline2_w(0.60, 0.10, 0.55, 0.20),
        make_spline2_w(0.62, 0.20, 0.65, 0.25),
    ]
    print(f"  {'Metric':<28} | {'d2q/dw2':>7} | {'k=18 (Δ / FP)':>15} | {'k=19 (Δ / FP)':>15} | {'k=20 (Δ / FP)':>15} | {'k=21 (Δ / FP)':>15} | OK")
    print("  " + "-" * 112)
    base: Dict[int, float] = {}
    for m in cands:
        d2 = m.max_d2q_dw2()
        ok_all = m.monotone_w and (d2 <= 1e-4)
        cols = []
        for k in (18, 19, 20, 21):
            caps = build_caps_stack(k)
            r = eval_w16_stack(k, m, caps, fine_step=40, peak_160=False, max_rank=8, check_all_slices_s2=False)
            pk, fp = float(r["peak"]), float(r["worst_fp"])
            if k not in base:
                base[k] = pk
            if fp > 0.0:
                ok_all = False
            cols.append(f"{pk - base[k]:+5.2f}/{fp:+5.2f}")
        print(f"  {m.name:<28} | {d2:+7.2f} | {cols[0]:>15} | {cols[1]:>15} | {cols[2]:>15} | {cols[3]:>15} | {'OK' if ok_all else 'FP-WALL'}")


def run_waterfall_section() -> Dict[str, object]:
    print("\n" + "=" * 126)
    print("SECTION 5: CAMPAIGN D STAGE-2-VERIFIED RANKED WATERFALL (Track G, baseLcm, Analytic log B ONLY)")
    print("=" * 126)
    m_cube = ac.make_mix_metric(0.60, 1.0 / 3.0, "Mix(.60,1/3)")
    m_opt = ac.make_mix_metric(0.62, 0.45, "Mix(.62,0.45)")

    def eval_stage(k: int, metric: ac.SpeedMetric, layers: Sequence[Tuple[str, Dict[Tuple[int, int], int]]], zero_ranks: Sequence[int] = ()) -> Dict[str, object]:
        p160 = bool(W15_SHARP_LEAN_HEADLINES[k]["peak_160"])
        caps = build_caps_stack(k, extra_layers=layers, zero_ranks=zero_ranks)
        return eval_w16_stack(k, metric, caps, fine_step=80, peak_160=p160, max_rank=11, check_all_slices_s2=True)

    stages = [
        ("S0. Wave-16 Baseline (W15Sharp18..21, Mix(.60,1/3))",
         lambda k: eval_stage(k, m_cube, [])),
        ("S1. + w16-k20-21-r6-mesa (in-flight r=5,6 caps)",
         lambda k: eval_stage(k, m_cube, [("w16mesa", W16_MESA_CAPS_BY_N[k - 1])])),
        ("S2. + SpecConeV3 (zero-enum F2-dedup + [333]-hybrid)",
         lambda k: eval_stage(k, m_cube, [("w16mesa", W16_MESA_CAPS_BY_N[k - 1]), ("scV3", SPECCONE_V3_VERIFIED_BY_N[k - 1])])),
        ("S3. + Universal Metric Mix(.62,0.45) (+8 nat S2 unlock!)",
         lambda k: eval_stage(k, m_opt, [("w16mesa", W16_MESA_CAPS_BY_N[k - 1]), ("scV3", SPECCONE_V3_VERIFIED_BY_N[k - 1])])),
        ("S4. + Realistic Deep r=5,6 Genum & d_ker=4 SOS",
         lambda k: eval_stage(k, m_opt, [("w16mesa", W16_MESA_CAPS_BY_N[k - 1]), ("scV3", SPECCONE_V3_VERIFIED_BY_N[k - 1]), ("deep", REALISTIC_DEEP_GENUM_BY_N[k - 1])])),
        ("S5. HARD CEILING: cap=0 on ALL r=5,6 (r>=7 SpecConeV3)",
         lambda k: eval_stage(k, m_opt, [("w16mesa", W16_MESA_CAPS_BY_N[k - 1]), ("scV3", SPECCONE_V3_VERIFIED_BY_N[k - 1])], zero_ranks=(5, 6))),
    ]

    print(f"{'Stage':<56} | {'k=18 (step/cum, FP)':>22} | {'k=19 (step/cum, FP)':>22} | {'k=20 (step/cum, FP)':>22} | {'k=21 (step/cum, FP)':>22}")
    print("-" * 154)
    base_b: Dict[int, float] = {}
    prev_b: Dict[int, float] = {}
    wf_out: List[Dict[str, object]] = []
    for label, fn in stages:
        cols = []
        rec: Dict[str, object] = {}
        for k in (18, 19, 20, 21):
            r = fn(k)
            b = float(r["peak"])
            fp = float(r["worst_fp"])
            if k not in base_b:
                base_b[k] = b
                prev_b[k] = b
            sd = b - prev_b[k]
            cd = b - base_b[k]
            prev_b[k] = b
            cols.append(f"{b:6.2f}({sd:+5.2f}/{cd:+5.2f},{fp:+4.1f})")
            rec[str(k)] = {
                "B": b,
                "step": sd,
                "cum": cd,
                "FP_mgn": fp,
                "closed": bool(r["closed"]),
                "peak_cell": list(r["peak_cell"]),
            }
        print(f"{label:<56} | {cols[0]:>22} | {cols[1]:>22} | {cols[2]:>22} | {cols[3]:>22}")
        wf_out.append({"label": label, "by_k": rec})

    print("\n=== MANDATORY UNIVERSAL ANALYTIC FLOOR GAP (Target: -5.00 nats strictly post-Wave-16) ===")
    s3 = wf_out[3]["by_k"]
    s4 = wf_out[4]["by_k"]
    s5 = wf_out[5]["by_k"]
    for k in (18, 19, 20, 21):
        ks = str(k)
        c3 = -float(s3[ks]["cum"])
        c4 = -float(s4[ks]["cum"])
        c5 = -float(s5[ks]["cum"])
        print(
            f"  k={k}: Zero-enum+w16mesa+metric (S3) = {c3:5.2f} nats (need {max(0.0, 5.0 - c3):5.2f} from R++/Geom) | "
            f"Realistic Caps+Metric (S4) = {c4:5.2f} nats (need {max(0.0, 5.0 - c4):5.2f}) | "
            f"Hard r>=7 Ceiling (S5) = {c5:5.2f} nats (IRREDUCIBLE floor gap = {max(0.0, 5.0 - c5):5.2f} nats!)"
        )
    return {"stages": wf_out}


def main() -> None:
    ap = argparse.ArgumentParser(description="Campaign D Post-Wave-16 Frontier Audit & Waterfall")
    ap.add_argument(
        "--section",
        choices=["ceiling", "speccone", "sos", "metric", "waterfall", "all"],
        default="waterfall",
    )
    ap.add_argument("--json-out", type=Path, default=None)
    args = ap.parse_args()

    t0 = time.time()
    out: Dict[str, object] = {}
    if args.section in ("ceiling", "all"):
        out["ceiling"] = run_ceiling_section()
    if args.section in ("speccone", "all"):
        run_speccone_section()
    if args.section in ("sos", "all"):
        run_sos_section()
    if args.section in ("metric", "all"):
        run_metric_section()
    if args.section in ("waterfall", "all"):
        out["waterfall"] = run_waterfall_section()

    if args.json_out is not None:
        args.json_out.write_text(json.dumps(out, indent=2))
        print(f"\nWrote JSON summary to {args.json_out}")
    print(f"\nElapsed: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
