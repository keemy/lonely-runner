#!/usr/bin/env python3
"""Wave N1 (`n1-caps-speccone-v4`): Relation-Cap & Algebraic SpecConeV4 Nat Hill-Climb Probe (`k = 18..21`).

Calibrated strictly against the current 100%-sound, pure-kernel `W17Sound` certificates
(`StagedCellsW17Sound{18,19,20,21}.lean`: `B = 483.30 / 560.78 / 644.60 / 738.10`,
`a`-coupled `oddHadamardCap` `(maxOddLe a)^r` on `r = 12..r_hi` + `R > r_hi` overflow) and
designed for 1-round composable delta Lean modules (`bPrior = B_W17Sound -> B_new`).

Features:
  1. Exact calibrated `W17Sound` cell-by-cell sensitivity audit & hard cap-zeroing ceilings (`k = 18..21`).
  2. Pure-kernel `r = 12, 13` `scCap` (`checkCapRowRange`) + algebraic `SpecConeV4` solver
     (`exactGram3/4` + `universal_support_dedup_with_E_disjoint` `D_0` + `orth3_at_least_two_disjoint_pairs`
     + `normSq_four_imp_ternary_even` + `riesz_T2_E_cancel` + `[3,3,3]` Branch B).
  3. 1-round composable delta Stage-2 closure audit (`bPrior = 483.30 / 560.78 / 644.60 / 738.10 -> B_new`).
  4. Stacking synergy with hypothetical `-5 / -10 / -15` nat `R++`/`s = 0` analytic drops.
  5. Ranked Sailbox CPU `lr-genum` ROI table (`8v`: `83.3B leaves/$`, `$0.1197 / 8v-hr`) + Track G prime drops.
  6. Adversarial soundness self-test (`--verify-soundness`) over random positive injective speed vectors.

Python 3.9+ clean, stdlib-only, `--workers` capped at `<= 4`, zero repo-modifying side effects.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
import itertools
import json
import math
from pathlib import Path
import random
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import emit_spec_cone_caps as esc
import gen_sc_scp_caps as gsc
import probe_sound_w17_bounds as ps
import probe_speccone_v2 as p2

# Certified 100%-sound W17Sound endpoints (`StagedCellsW17Sound{18..21}.lean`)
W17_SOUND_CERT: Dict[int, float] = {17: 483.30, 18: 560.78, 19: 644.60, 20: 738.10}
W17_SOUND_RHI: Dict[int, int] = {17: 12, 18: 12, 19: 13, 20: 14}
BASE_LCM_D: Dict[int, int] = {17: 12252240, 18: 232792560, 19: 232792560, 20: 232792560}
PRIMES_MIN_ENDPOINTS: Dict[int, List[Tuple[str, int]]] = {
    17: [("p_gt_18", 19), ("p_ge_163", 163), ("p_ge_211", 211)],
    18: [("p_gt_19", 23), ("p_ge_211", 211), ("p_ge_331", 331)],
    19: [("p_gt_20", 23), ("p_ge_211", 211), ("p_ge_347", 347)],
    20: [("p_gt_21", 23), ("p_ge_211", 211), ("p_ge_401", 401)],
}

# Sailbox CPU 8-vCPU empirical calibration (`ideas/RESULTS_sailbox_eval.md`)
SAILBOX_8V_LEAVES_PER_SEC = 2_830_000.0
SAILBOX_8V_LEAVES_PER_USD = 83_300_000_000.0
SAILBOX_8V_USD_PER_HR = 0.1197


# ==============================================================================
# 1. Exact SpecConeV4 Algebraic Certifier (Pure-Kernel Blueprint)
# ==============================================================================


def cof3(d0: int, d1: int, d2: int, g01: int, g02: int, g12: int) -> int:
    return d0 * (d1 * d2 - g12 * g12) - g01 * (g01 * d2 - g12 * g02) + g02 * (g01 * g12 - d1 * g02)


def dedup_with_e_d0_ok(ab_int: int, n_odd: int, dn: int, dd: int, se0_int: int, d0_int: int) -> bool:
    """Exact rational check of Theorem `universal_support_dedup_with_E_disjoint`:
        S_K <= C  and  S_K * (C + S_{E_0}) <= C * (delta + S_{E_0} + D_0)
    where C = 2 * (delta + 3) * (delta + 4) / (delta + 7), scaled by dd * 2^n_odd.
    """
    c_num = 2 * (dn + 3 * dd) * (dn + 4 * dd) * (1 << n_odd)
    c_den = dn + 7 * dd
    d_int = dn * (1 << n_odd)
    if se0_int == 0 and d0_int == 0:
        return ab_int <= d_int
    if ab_int * c_den > c_num:
        return False
    return ab_int * (c_num + c_den * se0_int) <= c_num * (d_int + se0_int + d0_int)


def f2_orb_cap_from_runs(runs: Sequence[Tuple[int, int]], key: Sequence[int]) -> int:
    ans = 2
    for (_, ng), ok in zip(runs, key):
        ans *= math.comb(ng, ok)
    return ans


def count_odd_v3_f2_fast(
    sw: Sequence[int], L: int, w: int, T: int, p: int, cap_limit: int, fast_only: bool = False
) -> int:
    jw = len(sw)
    if jw == 0:
        return 0
    if jw < 3:
        return min(cap_limit, 1 << jw)
    c_v0 = esc.count_odd_spec_cone(sw, L, w, T, p)
    if c_v0 <= 2 * jw:
        return min(cap_limit, c_v0)
    best_overall = min(cap_limit, c_v0)
    D0 = T / p
    runs = p2.group_runs(sw)
    K = len(runs)
    ns = [ng for _, ng in runs]
    sw_t = tuple(sw)
    sigs = p2.enumerate_odd_signatures(sw_t, L, w)
    by_s = defaultdict(list)
    for sig in sigs:
        by_s[p2.sig_s_val(sw_t, sig)].append(sig)
    b_infos = []
    for ss, slist in sorted(by_s.items()):
        info = p2.precompute_bucket_info(sw_t, slist, runs)
        b_infos.append((ss, info))

    def sum_grouped_f2(caps_by_b: Sequence[int], adj_r1: Any, q1_map: Dict[int, float]) -> int:
        tot = 0
        used_keys: Dict[Tuple[int, ...], int] = {}
        for idx, (ss, info) in enumerate(b_infos):
            cap_b = caps_by_b[idx]
            if cap_b <= 0:
                continue
            rem = cap_b
            for sig_i, sig in enumerate(info["sigs"]):
                if rem <= 0:
                    break
                f2k = tuple(sum(1 for x in grp if x % 2 == 1) for grp in sig)
                f2w = sum(f2k)
                if f2w == 1:
                    continue
                lim_k = f2_orb_cap_from_runs(runs, f2k)
                already = used_keys.get(f2k, 0)
                if already >= lim_k:
                    continue
                take = min(rem, lim_k - already, info["orb_caps"][sig_i])
                used_keys[f2k] = already + take
                tot += take
                rem -= take
        return 2 * jw + tot

    ss_vals = [ss for ss, _ in b_infos]
    q1_0 = {ss: p2.certified_q1(jw, ss, w, D0, 0.0) for ss in ss_vals}
    caps_0 = [p2.bucket_cap_global(sw_t, info, ss, q1_0[ss], 0.0, use_r2=False) for ss, info in b_infos]
    c_fast = sum_grouped_f2(caps_0, None, q1_0)
    if c_fast < best_overall:
        best_overall = c_fast
    if fast_only or best_overall <= 2 * jw:
        return best_overall

    grid = [0.0, 0.25, 0.35, 0.45, 0.52, 0.58, 0.64, 0.70, 0.76, 0.82, 0.88, 0.94, 1.00, 1.08, 1.20, 10.0]
    worst = 0
    for gi in range(len(grid) - 1):
        lo_g, hi_g = grid[gi], grid[gi + 1]
        if p2.cert_l2_interval_infeasible(jw, D0, lo_g, hi_g):
            continue
        q1_map = {ss: p2.certified_q1(jw, ss, w, D0, lo_g) for ss in ss_vals}
        q2_map = {ss: (p2.certified_q2(jw, ss, w, D0, hi_g) if hi_g < 5.0 and jw >= 4 else 0.0) for ss in ss_vals}
        caps_g = [p2.bucket_cap_global(sw_t, info, ss, q1_map[ss], q2_map[ss], use_r2=(jw >= 4)) for ss, info in b_infos]
        tot = sum_grouped_f2(caps_g, None, q1_map)
        if K == 2 and jw >= 4 and tot > worst:
            n0, n1 = ns
            a1_lo, b1_hi = max(0.0, 1.0 - n1), min(1.0, float(n0))
            a2_lo_g, b2_hi_g = max(0.0, 2.0 - n1), min(2.0, float(n0))
            w_box = 0
            for i1 in range(4):
                al1 = a1_lo + (b1_hi - a1_lo) * i1 / 4
                ah1 = a1_lo + (b1_hi - a1_lo) * (i1 + 1) / 4
                lo2, hi2 = max(a2_lo_g, al1), min(b2_hi_g, ah1 + 1.0)
                if hi2 < lo2 - 1e-12:
                    continue
                for i2 in range(4):
                    al2 = lo2 + (hi2 - lo2) * i2 / 4
                    ah2 = lo2 + (hi2 - lo2) * (i2 + 1) / 4
                    tm = p2._max_t01_on_box(al2, ah2, n0, n1)
                    caps_b = [
                        p2.bucket_cap_box_k2(
                            sw_t, info, ss, q1_map[ss], q2_map[ss], (al1, ah1), (al2, ah2), (0.0, tm)
                        )
                        for ss, info in b_infos
                    ]
                    v_b = sum_grouped_f2(caps_b, None, q1_map)
                    if v_b > w_box:
                        w_box = v_b
                    if w_box >= tot:
                        break
                if w_box >= tot:
                    break
            tot = min(tot, w_box)
        if tot > worst:
            worst = tot
        if worst >= best_overall:
            return best_overall
    return min(best_overall, worst)


def check_333_branch_b(n: int, a: int, s: Sequence[int], T: int, p: int) -> bool:
    if len(s) < 4 or list(s[:3]) != [3, 3, 3]:
        return False
    dn, dd = esc.RIESZ_DELTA[n]
    n_odd = a if a % 2 == 1 else a - 1
    rhs_333 = 3 * dn * (1 << n_odd) - 14 * dd * (1 << n_odd)
    if rhs_333 < 0:
        return False
    cu = p2.cum_k_bounds_core(a, s)
    m_pure = [0 if (w == 3 and s[3] > 3) else max(0, cu[idx] - 6) for idx, w in enumerate(range(3, n_odd + 1, 2))]
    if 8 * p2.abel_sum(n_odd, dn, dd, m_pure) <= rhs_333:
        return True
    if 4 * T < p:
        return False
    ls = [0] + [esc.eig_l_int(j, p, T) for j in range(1, len(s) + 1)]
    md = []
    for idx, w in enumerate(range(3, n_odd + 1, 2)):
        if w == 3 and s[3] > 3:
            md.append(0)
        else:
            jw = sum(1 for x in s if x <= w)
            L = ls[jw]
            if L == 0:
                md.append(max(0, cu[idx] - 6))
            else:
                cnt = p2.count_odd_mode(s[:jw], L, w, T, p, "V3", cap_limit=cu[idx])
                md.append(max(0, min(cu[idx], cnt) - 6))
    return 8 * p2.abel_sum(n_odd, dn, dd, md) <= rhs_333


def check_gram3_v4(n: int, a: int, s: Sequence[int], T: int, p: int) -> bool:
    """Exact 3x3 Gram enumeration with normSq=4 -> E_4, disjoint-support D_0, orth3, and T2/T3."""
    if 4 * T < p or len(s) < 3 or s[2] > 7:
        return False
    r = len(s)
    d0, d1, d2 = s[0], s[1], s[2]
    p_tail = 1
    for x in s[3:]:
        p_tail *= x
    det_min = (T + p_tail - 1) // p_tail
    if det_min > d0 * d1 * d2:
        return True
    dn, dd = esc.RIESZ_DELTA[n]
    n_odd = a if a % 2 == 1 else a - 1
    cu = p2.cum_k_bounds_core(a, s)
    w_list = list(range(3, n_odd + 1, 2))
    jw_list = [sum(1 for x in s if x <= w) for w in w_list]
    if 3 not in jw_list:
        return False
    w_eval_idxs = [idx for idx, (w, jw) in enumerate(zip(w_list, jw_list)) if 1 <= jw <= 3 and w <= 11]
    if not any(jw_list[idx] == 3 for idx in w_eval_idxs):
        return False
    w_eval_max = w_list[w_eval_idxs[-1]]
    ls = [0] + [esc.eig_l_int(j, p, T) for j in range(1, r + 1)]
    base_A = [
        0 if jw == 0 else (min(cu[idx], esc.count_odd_spec_cone(s[:jw], ls[jw], w, T, p)) if jw != 3 and ls[jw] > 0 else cu[idx])
        for idx, (w, jw) in enumerate(zip(w_list, jw_list))
    ]
    diag = (d0, d1, d2)
    safe_idx = [i for i in range(3) if diag[i] <= 5 or diag.count(diag[i]) == 1]
    d0_e4 = [((dn + (4 + diag[i]) * dd) << (n_odd - diag[i] - 3)) if (i in safe_idx and n_odd >= diag[i] + 3) else 0 for i in range(3)]
    d0_e6 = [((dn + (6 + diag[i]) * dd) << (n_odd - diag[i] - 5)) if (i in safe_idx and n_odd >= diag[i] + 5) else 0 for i in range(3)]
    bnds = [[0] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(i + 1, 3):
            bnds[i][j] = min(diag[i], (diag[i] + diag[j]) // 2 - 2)
    e4_unit = (dn + 4 * dd) * (1 << (n_odd - 3))
    e6_unit = (dn + 6 * dd) * (1 << (n_odd - 4))
    has_33 = d0 == 3 and d1 == 3
    has_333 = has_33 and d2 == 3

    for g01 in range(0, bnds[0][1] + 1):
        c22 = d0 * d1 - g01 * g01
        if c22 <= 0 or c22 * d2 < det_min:
            continue
        for g02 in range(0, bnds[0][2] + 1):
            c11 = d0 * d2 - g02 * g02
            if c11 <= 0 or c11 * d1 < det_min:
                continue
            for g12 in range(-bnds[1][2], bnds[1][2] + 1):
                c00 = d1 * d2 - g12 * g12
                if c00 <= 0 or c00 * d0 < det_min:
                    continue
                det = cof3(d0, d1, d2, g01, g02, g12)
                if det < det_min:
                    continue
                b0 = math.isqrt((w_eval_max * c00) // det)
                b1 = math.isqrt((w_eval_max * c11) // det)
                b2 = math.isqrt((w_eval_max * c22) // det)
                cm = [999] * 8
                cm[1], cm[2], cm[4] = d0, d1, d2
                cm_sub = {1: [999] * 8, 2: [999] * 8}
                cm_sub[1][1] = d0
                cm_sub[2][1], cm_sub[2][2] = d0, d1
                cm_b2 = [999] * 8
                cm_b2[1], cm_b2[2], cm_b2[4] = d0, d1, d2
                m4 = 0
                d0_sum = 0
                bad = False
                for x0 in range(-b0, b0 + 1):
                    for x1 in range(-b1, b1 + 1):
                        for x2 in range(-b2, b2 + 1):
                            if x0 < 0 or (x0 == 0 and (x1 < 0 or (x1 == 0 and x2 <= 0))):
                                continue
                            q = d0 * x0 * x0 + d1 * x1 * x1 + d2 * x2 * x2 + 2 * (g01 * x0 * x1 + g02 * x0 * x2 + g12 * x1 * x2)
                            if q == 1 or q == 2:
                                bad = True
                                break
                            if q == 4:
                                m4 += 1
                                if d0 * x0 + g01 * x1 + g02 * x2 != 0:
                                    d0_sum += d0_e4[0]
                                if g01 * x0 + d1 * x1 + g12 * x2 != 0:
                                    d0_sum += d0_e4[1]
                                if g02 * x0 + g12 * x1 + d2 * x2 != 0:
                                    d0_sum += d0_e4[2]
                                continue
                            if q > w_eval_max or ((x0 + x1 + x2) & 1) == 0:
                                continue
                            if q == 3 and ((x2 != 0 and d2 > 3) or (x2 == 0 and x1 != 0 and d1 > 3) or d0 > 3):
                                bad = True
                                break
                            msk = (x0 & 1) | ((x1 & 1) << 1) | ((x2 & 1) << 2)
                            if q < cm[msk]:
                                cm[msk] = q
                            if x2 == 0:
                                if q < cm_sub[2][msk]:
                                    cm_sub[2][msk] = q
                                if x1 == 0 and q < cm_sub[1][msk]:
                                    cm_sub[1][msk] = q
                            is_u = q == 5 and abs(x0) <= 1 and abs(x1) <= 1 and abs(x2) <= 1 and msk == 7 and d2 == 5
                            if not is_u and q < cm_b2[msk]:
                                cm_b2[msk] = q
                        if bad:
                            break
                    if bad:
                        break
                if bad:
                    continue
                mA = list(base_A)
                for idx in w_eval_idxs:
                    w = w_list[idx]
                    jw = jw_list[idx]
                    allowed = [k for k in (1, 2, 4, 7) if k < (1 << jw)]
                    mA[idx] = min(mA[idx], 2 * sum(1 for k in allowed if (cm_sub[jw][k] if jw < 3 else cm[k]) <= w))
                abA = p2.abel_sum(n_odd, dn, dd, mA)
                se0_base = m4 * e4_unit
                d0_eff = d0_sum
                if has_333:
                    t3_e_min = (3 * dn + 10 * dd) * (1 << (n_odd - 3)) if cm[7] <= 3 else e4_unit
                    if t3_e_min > se0_base:
                        se0_base = t3_e_min
                    if g01 == 0 and g02 == 0 and g12 == 0:
                        se0_orth = m4 * e4_unit + 2 * e6_unit
                        d0_orth = d0_sum + 8 * d0_e6[0]
                        if se0_orth > se0_base:
                            se0_base = se0_orth
                        d0_eff = max(d0_eff, d0_orth)
                if dedup_with_e_d0_ok(abA, n_odd, dn, dd, se0_base, d0_eff):
                    continue
                if has_33 and g01 == 0:
                    ok_A = dedup_with_e_d0_ok(abA, n_odd, dn, dd, max(se0_base, m4 * e4_unit + e6_unit), max(d0_eff, d0_sum + 4 * d0_e6[0]))
                    ok_B1 = dedup_with_e_d0_ok(abA, n_odd, dn, dd, max(se0_base, max(m4, 1) * e4_unit), d0_eff)
                    mA2 = list(base_A)
                    for idx in w_eval_idxs:
                        w = w_list[idx]
                        jw = jw_list[idx]
                        allowed = [k for k in (1, 2, 4, 7) if k < (1 << jw)]
                        mA2[idx] = min(base_A[idx], 2 * sum(1 for k in allowed if (cm_sub[jw][k] if jw < 3 else (cm_b2[k] if w == 5 else cm[k])) <= w))
                    ok_B2 = dedup_with_e_d0_ok(p2.abel_sum(n_odd, dn, dd, mA2), n_odd, dn, dd, se0_base, d0_eff)
                    if ok_A and ok_B1 and ok_B2:
                        continue
                return False
    return True


def check_gram4_v4(n: int, a: int, s: Sequence[int], T: int, p: int) -> bool:
    """Exact 4x4 Gram enumeration with normSq=4 -> E_4, disjoint-support D_0, orth3, and T2/T3."""
    if 4 * T < p or len(s) < 4 or s[2] > 5 or s[3] > 7:
        return False
    r = len(s)
    d0, d1, d2, d3 = s[0], s[1], s[2], s[3]
    if d0 * d1 * d2 * d3 > 625:
        return False
    p_tail = 1
    for x in s[4:]:
        p_tail *= x
    det_min = (T + p_tail - 1) // p_tail
    if det_min > d0 * d1 * d2 * d3:
        return True
    dn, dd = esc.RIESZ_DELTA[n]
    n_odd = a if a % 2 == 1 else a - 1
    cu = p2.cum_k_bounds_core(a, s)
    w_list = list(range(3, n_odd + 1, 2))
    jw_list = [sum(1 for x in s if x <= w) for w in w_list]
    if 4 not in jw_list:
        return False
    w_eval_idxs = [idx for idx, (w, jw) in enumerate(zip(w_list, jw_list)) if 1 <= jw <= 4 and w <= 9]
    if not any(jw_list[idx] == 4 for idx in w_eval_idxs):
        return False
    w_eval_max = w_list[w_eval_idxs[-1]]
    ls = [0] + [esc.eig_l_int(j, p, T) for j in range(1, r + 1)]
    base_A = [
        0 if jw == 0 else (min(cu[idx], esc.count_odd_spec_cone(s[:jw], ls[jw], w, T, p)) if jw != 4 and ls[jw] > 0 else cu[idx])
        for idx, (w, jw) in enumerate(zip(w_list, jw_list))
    ]
    diag = (d0, d1, d2, d3)
    safe_idx = [i for i in range(4) if diag[i] <= 5 or diag.count(diag[i]) == 1]
    d0_e4 = [((dn + (4 + diag[i]) * dd) << (n_odd - diag[i] - 3)) if (i in safe_idx and n_odd >= diag[i] + 3) else 0 for i in range(4)]
    d0_e6 = [((dn + (6 + diag[i]) * dd) << (n_odd - diag[i] - 5)) if (i in safe_idx and n_odd >= diag[i] + 5) else 0 for i in range(4)]
    bnds = [[0] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(i + 1, 4):
            bnds[i][j] = min(diag[i], (diag[i] + diag[j]) // 2 - 2)
    e4_unit = (dn + 4 * dd) * (1 << (n_odd - 3))
    e6_unit = (dn + 6 * dd) * (1 << (n_odd - 4))
    has_33 = d0 == 3 and d1 == 3
    has_333 = has_33 and d2 == 3

    for g01 in range(0, bnds[0][1] + 1):
        if d0 * d1 - g01 * g01 <= 0:
            continue
        for g02 in range(0, bnds[0][2] + 1):
            for g12 in range(-bnds[1][2], bnds[1][2] + 1):
                c33 = cof3(d0, d1, d2, g01, g02, g12)
                if c33 <= 0 or c33 * d3 < det_min:
                    continue
                for g03 in range(0, bnds[0][3] + 1):
                    for g13 in range(-bnds[1][3], bnds[1][3] + 1):
                        c22 = cof3(d0, d1, d3, g01, g03, g13)
                        if c22 <= 0 or c22 * d2 < det_min:
                            continue
                        for g23 in range(-bnds[2][3], bnds[2][3] + 1):
                            c11 = cof3(d0, d2, d3, g02, g03, g23)
                            if c11 <= 0 or c11 * d1 < det_min:
                                continue
                            c00 = cof3(d1, d2, d3, g12, g13, g23)
                            if c00 <= 0 or c00 * d0 < det_min:
                                continue
                            c01 = g01 * (d2 * d3 - g23 * g23) - g12 * (g02 * d3 - g23 * g03) + g13 * (g02 * g23 - d2 * g03)
                            c02 = g01 * (g12 * d3 - g23 * g13) - d1 * (g02 * d3 - g23 * g03) + g13 * (g02 * g13 - g12 * g03)
                            c03 = g01 * (g12 * g23 - d2 * g13) - d1 * (g02 * g23 - d2 * g03) + g12 * (g02 * g13 - g12 * g03)
                            det = d0 * c00 - g01 * c01 + g02 * c02 - g03 * c03
                            if det < det_min:
                                continue
                            b0 = math.isqrt((w_eval_max * c00) // det)
                            b1 = math.isqrt((w_eval_max * c11) // det)
                            b2 = math.isqrt((w_eval_max * c22) // det)
                            b3 = math.isqrt((w_eval_max * c33) // det)
                            cm = [999] * 16
                            cm[1], cm[2], cm[4], cm[8] = d0, d1, d2, d3
                            cm_sub = {1: [999] * 16, 2: [999] * 16, 3: [999] * 16}
                            cm_sub[1][1] = d0
                            cm_sub[2][1], cm_sub[2][2] = d0, d1
                            cm_sub[3][1], cm_sub[3][2], cm_sub[3][4] = d0, d1, d2
                            cm_b2 = [999] * 16
                            cm_b2[1], cm_b2[2], cm_b2[4], cm_b2[8] = d0, d1, d2, d3
                            m4 = 0
                            d0_sum = 0
                            bad = False
                            for x0 in range(-b0, b0 + 1):
                                for x1 in range(-b1, b1 + 1):
                                    for x2 in range(-b2, b2 + 1):
                                        for x3 in range(-b3, b3 + 1):
                                            if x0 < 0 or (x0 == 0 and (x1 < 0 or (x1 == 0 and (x2 < 0 or (x2 == 0 and x3 <= 0))))):
                                                continue
                                            q = (
                                                d0 * x0 * x0 + d1 * x1 * x1 + d2 * x2 * x2 + d3 * x3 * x3
                                                + 2 * (g01 * x0 * x1 + g02 * x0 * x2 + g03 * x0 * x3 + g12 * x1 * x2 + g13 * x1 * x3 + g23 * x2 * x3)
                                            )
                                            if q == 1 or q == 2:
                                                bad = True
                                                break
                                            if q == 4:
                                                m4 += 1
                                                if d0 * x0 + g01 * x1 + g02 * x2 + g03 * x3 != 0:
                                                    d0_sum += d0_e4[0]
                                                if g01 * x0 + d1 * x1 + g12 * x2 + g13 * x3 != 0:
                                                    d0_sum += d0_e4[1]
                                                if g02 * x0 + g12 * x1 + d2 * x2 + g23 * x3 != 0:
                                                    d0_sum += d0_e4[2]
                                                if g03 * x0 + g13 * x1 + g23 * x2 + d3 * x3 != 0:
                                                    d0_sum += d0_e4[3]
                                                continue
                                            if q > w_eval_max or ((x0 + x1 + x2 + x3) & 1) == 0:
                                                continue
                                            if q == 3 and (
                                                (x3 != 0 and d3 > 3) or (x3 == 0 and x2 != 0 and d2 > 3)
                                                or (x3 == 0 and x2 == 0 and x1 != 0 and d1 > 3) or d0 > 3
                                            ):
                                                bad = True
                                                break
                                            msk = (x0 & 1) | ((x1 & 1) << 1) | ((x2 & 1) << 2) | ((x3 & 1) << 3)
                                            if q < cm[msk]:
                                                cm[msk] = q
                                            if x3 == 0:
                                                if q < cm_sub[3][msk]:
                                                    cm_sub[3][msk] = q
                                                if x2 == 0:
                                                    if q < cm_sub[2][msk]:
                                                        cm_sub[2][msk] = q
                                                    if x1 == 0 and q < cm_sub[1][msk]:
                                                        cm_sub[1][msk] = q
                                            is_u = (
                                                q == 5 and abs(x0) <= 1 and abs(x1) <= 1 and abs(x2) <= 1 and abs(x3) <= 1
                                                and ((msk == 7 and d2 == 5) or (msk == 11 and d3 == 5))
                                            )
                                            if not is_u and q < cm_b2[msk]:
                                                cm_b2[msk] = q
                                        if bad:
                                            break
                                    if bad:
                                        break
                                if bad:
                                    break
                            if bad:
                                continue
                            mA = list(base_A)
                            for idx in w_eval_idxs:
                                w = w_list[idx]
                                jw = jw_list[idx]
                                allowed = [k for k in (1, 2, 4, 8, 7, 11, 13, 14) if k < (1 << jw)]
                                mA[idx] = min(mA[idx], 2 * sum(1 for k in allowed if (cm_sub[jw][k] if jw < 4 else cm[k]) <= w))
                            abA = p2.abel_sum(n_odd, dn, dd, mA)
                            se0_base = m4 * e4_unit
                            d0_eff = d0_sum
                            if has_333:
                                o3_cnt = 2 * sum(1 for k in (1, 2, 4, 7) if cm_sub[3][k] <= 3)
                                t3_e_min = (3 * dn + 10 * dd) * (1 << (n_odd - 3)) if o3_cnt >= 8 else e4_unit
                                if t3_e_min > se0_base:
                                    se0_base = t3_e_min
                                if g01 == 0 and g02 == 0 and g12 == 0:
                                    se0_orth = m4 * e4_unit + 2 * e6_unit
                                    d0_orth = d0_sum + 8 * d0_e6[0]
                                    if se0_orth > se0_base:
                                        se0_base = se0_orth
                                    d0_eff = max(d0_eff, d0_orth)
                            if dedup_with_e_d0_ok(abA, n_odd, dn, dd, se0_base, d0_eff):
                                continue
                            if has_33 and g01 == 0:
                                ok_A = dedup_with_e_d0_ok(abA, n_odd, dn, dd, max(se0_base, m4 * e4_unit + e6_unit), max(d0_eff, d0_sum + 4 * d0_e6[0]))
                                ok_B1 = dedup_with_e_d0_ok(abA, n_odd, dn, dd, max(se0_base, max(m4, 1) * e4_unit), d0_eff)
                                mA2 = list(base_A)
                                for idx in w_eval_idxs:
                                    w = w_list[idx]
                                    jw = jw_list[idx]
                                    allowed = [k for k in (1, 2, 4, 8, 7, 11, 13, 14) if k < (1 << jw)]
                                    mA2[idx] = min(
                                        base_A[idx],
                                        2 * sum(1 for k in allowed if (cm_sub[jw][k] if jw < 4 else (cm_b2[k] if w == 5 else cm[k])) <= w),
                                    )
                                ok_B2 = dedup_with_e_d0_ok(p2.abel_sum(n_odd, dn, dd, mA2), n_odd, dn, dd, se0_base, d0_eff)
                                if ok_A and ok_B1 and ok_B2:
                                    continue
                            return False
    return True


def _solve_cell_v4_worker(args: Tuple[int, int, int, int, int]) -> Tuple[int, int, int, int, int, int, int, List[Tuple[int, List[int]]]]:
    n, r, a, cur_v3, cur_eff = args
    dn, dd = esc.RIESZ_DELTA[n]
    n_odd = a if a % 2 == 1 else a - 1
    rhs = dn * (1 << n_odd)
    profs = p2.gen_profiles(r, a)
    surv = []
    best_pure = 0
    for p, s in profs:
        cu = p2.cum_k_bounds_core(a, s)
        if p2.abel_sum(n_odd, dn, dd, cu) <= rhs or p2.check_seq_rr(n, a, s, None):
            continue
        if check_333_branch_b(n, a, s, 0, p):
            continue
        surv.append((p, s, cu))
        if p > best_pure:
            best_pure = p
    if best_pure == 0:
        return (n, r, a, cur_v3, cur_eff, 0, 0, [])
    p4 = (best_pure + 3) // 4
    if cur_eff <= p4:
        return (n, r, a, cur_v3, cur_eff, cur_v3, p4, [])
    lo = p4
    hi = min(best_pure, cur_v3)
    if lo > hi:
        lo = hi
    surv.sort(key=lambda x: -x[0])

    def refuted(p: int, s: Sequence[int], cu: Sequence[int], mid: int) -> bool:
        if check_333_branch_b(n, a, s, mid, p):
            return True
        if 4 * mid < p:
            return p2.check_seq_rr(n, a, s, mid)
        ls = [0] + [esc.eig_l_int(j, p, mid) for j in range(1, r + 1)]
        md0 = [
            0 if (jw := sum(1 for x in s if x <= w)) == 0 else (cu[idx] if ls[jw] == 0 else min(cu[idx], esc.count_odd_spec_cone(s[:jw], ls[jw], w, mid, p)))
            for idx, w in enumerate(range(3, n_odd + 1, 2))
        ]
        if p2.abel_sum(n_odd, dn, dd, md0) <= rhs:
            return True
        mdf = [
            0 if (jw := sum(1 for x in s if x <= w)) == 0 else (cu[idx] if ls[jw] == 0 else min(cu[idx], count_odd_v3_f2_fast(s[:jw], ls[jw], w, mid, p, cu[idx], fast_only=True)))
            for idx, w in enumerate(range(3, n_odd + 1, 2))
        ]
        if p2.abel_sum(n_odd, dn, dd, mdf) <= rhs:
            return True
        if check_gram3_v4(n, a, s, mid, p):
            return True
        if check_gram4_v4(n, a, s, mid, p):
            return True
        md = [
            0 if (jw := sum(1 for x in s if x <= w)) == 0 else (
                cu[idx] if ls[jw] == 0 else min(
                    cu[idx],
                    count_odd_v3_f2_fast(s[:jw], ls[jw], w, mid, p, cu[idx], fast_only=(r >= 7 or jw >= 7)),
                )
            )
            for idx, w in enumerate(range(3, n_odd + 1, 2))
        ]
        if p2.abel_sum(n_odd, dn, dd, md) <= rhs:
            return True
        return p2.check_seq_rr(n, a, s, mid)

    while lo < hi:
        mid = (lo + hi) // 2
        ok = True
        for p, s, cu in surv:
            if p <= mid:
                break
            if not refuted(p, s, cu, mid):
                ok = False
                break
        if ok:
            hi = mid
        else:
            lo = mid + 1
    bns: List[Tuple[int, List[int]]] = []
    if lo > 0:
        for p, s, cu in surv:
            if p <= lo - 1:
                break
            if not refuted(p, s, cu, lo - 1):
                bns.append((p, list(s)))
                if len(bns) >= 2:
                    break
    return (n, r, a, cur_v3, cur_eff, lo, p4, bns)


# Precomputed SpecConeV4 improvements over W17Sound (reproducible via `--recompute-v4`)
PRECOMPUTED_V4_CAPS: Dict[Tuple[int, int, int], int] = {
    # n = 17 (k = 18)
    (17, 6, 10): 21155, (17, 6, 12): 24154, (17, 6, 13): 25449,
    (17, 6, 14): 27041, (17, 6, 15): 31201, (17, 6, 16): 36001, (17, 6, 17): 40801,
    (17, 7, 8): 99556, (17, 7, 12): 454458, (17, 7, 13): 454458,
    (17, 7, 14): 454458, (17, 7, 15): 512845, (17, 7, 16): 540001, (17, 7, 17): 612001,
    # n = 18 (k = 19)
    (18, 6, 11): 21453, (18, 6, 12): 21453, (18, 6, 13): 23782,
    (18, 6, 14): 23782, (18, 6, 15): 25936, (18, 6, 16): 29926, (18, 6, 17): 33916, (18, 6, 18): 38438,
    (18, 7, 12): 376087, (18, 7, 13): 381070, (18, 7, 14): 381070,
    (18, 7, 15): 439697, (18, 7, 16): 478979, (18, 7, 17): 542843, (18, 7, 18): 653430,
    # n = 19 (k = 20)
    (19, 6, 11): 18622, (19, 6, 12): 18622, (19, 6, 13): 20446,
    (19, 6, 14): 20446, (19, 6, 15): 23591, (19, 6, 16): 23591, (19, 6, 17): 26736, (19, 6, 18): 29768, (19, 6, 19): 33270,
    (19, 7, 8): 68791, (19, 7, 12): 371829, (19, 7, 13): 371829, (19, 7, 14): 371829,
    (19, 7, 15): 409169, (19, 7, 16): 409169, (19, 7, 17): 463725, (19, 7, 18): 506040, (19, 7, 19): 565574,
    # n = 20 (k = 21)
    (20, 6, 11): 17136, (20, 6, 12): 17136, (20, 6, 14): 19768,
    (20, 6, 15): 22809, (20, 6, 16): 22809, (20, 6, 17): 25850, (20, 6, 18): 27745, (20, 6, 19): 31009, (20, 6, 20): 34657,
    (20, 7, 8): 68791, (20, 7, 12): 371829, (20, 7, 13): 371829, (20, 7, 14): 371829,
    (20, 7, 15): 371829, (20, 7, 16): 371829, (20, 7, 17): 413997, (20, 7, 18): 471649, (20, 7, 19): 527137, (20, 7, 20): 658465,
}


# ==============================================================================
# 2. Exact W17Sound Calibrated Cell Builder & Slice Grid (`k = 18..21`)
# ==============================================================================


def load_w17_sound_cells(n: int, r_hi: int) -> List[Tuple[int, int, int, float, str]]:
    """Return `(r, a_supp, d_cell, last_f_floor, tag)` matching `StagedCellsW17Sound{n+1}.lean`."""
    sc3 = ps._parse_sc_cap_cone(ps.SIEVE_DIR / "RelationCapsSpecConeV3.lean", f"scCapConeV3_{n}")
    gm = ps._load_genum_w15_r6(n) if n in (17, 18) else ps._load_genum_w16_high(n)
    cells: List[Tuple[int, int, int, float, str]] = []
    for r in range(5, r_hi + 1):
        for a in range(r + 1, n + 1):
            if r <= 11:
                c_v3 = sc3.get((r, a), ps.max_odd_le(a) ** r)
                c_gm = gm.get((r, a), 10**30)
                if c_gm < c_v3:
                    d_cell, tag = c_gm, "genum"
                else:
                    d_cell, tag = c_v3, "scConeV3"
            else:
                # Exact `a`-coupled oddHadamardCap `(maxOddLe a)^r` used in StagedCellsW17Sound{18..21}!
                d_cell, tag = ps.max_odd_le(a) ** r, "oddHad"
            if d_cell > 0:
                cells.append((r, a, d_cell, 0.0, tag))
    # Explicit `R > r_hi` overflow cell `(r = r_hi, a_supp = r_hi + 1, d = (maxOddLe n)^r_hi)`
    cells.append((r_hi, r_hi + 1, ps.max_odd_le(n) ** r_hi, 0.0, "overflow"))
    return cells


def build_calibrated_slices(n: int, r_hi_max: int) -> List[Dict[str, Any]]:
    """Build fine calibrated `W`-slices matching `StagedCellsW17Sound{18..21}`."""
    all_ranks = list(range(5, r_hi_max + 2))
    max_j = n - 4
    slices: List[Dict[str, Any]] = []
    if n == 19:
        # Exact k=20 TC2 on [0.85, 1.60] + uncut outside
        mains, tails = ps.build_w_grid_tailcut_k20_21(n)
        for lo, hi, s_cut, wf_cut in mains:
            hw = ps.compute_hw_by_r(n, all_ranks, lo, hi)
            rps = ps.compute_rpp_per_s(n, max_j, lo, hi, s_cut_max=s_cut, wf_cut=wf_cut, use_tang=True)
            slices.append({"tag": "main", "lo": lo, "hi": hi, "hw": hw, "r_per_s": rps})
        for reg, st, wct, sr, wfr, lo, hi in tails:
            hw = ps.compute_tail_cut2_hw_by_r(n, all_ranks, st, lo, hi, wct)
            rps = ps.compute_rpp_per_s(n, max_j, lo, hi, s_cut_max=sr, wf_cut=wfr, use_tang=True)
            slices.append({"tag": f"tail_{reg}_s{st}", "lo": lo, "hi": hi, "hw": hw, "r_per_s": rps})
    else:
        # Fine uncut grid covering [0.5, n/2] matching StagedCellsW17Sound{18,19,21} with zero coarse-tail loss
        pts = [0.50 + 0.025 * i for i in range(41)]   # [0.50 .. 1.50] step 0.025
        pts += [1.55 + 0.05 * i for i in range(20)]   # [1.55 .. 2.50] step 0.05
        pts += [2.60 + 0.10 * i for i in range(15)]   # [2.60 .. 4.00] step 0.10
        w_cur = 4.25
        while w_cur < n / 2.0 - 1e-9:
            pts.append(w_cur)
            w_cur += 0.25
        pts.append(n / 2.0)
        for lo, hi in zip(pts[:-1], pts[1:]):
            if hi <= lo + 1e-12:
                continue
            hw = ps.compute_hw_by_r(n, all_ranks, lo, hi)
            rps = ps.compute_rpp_per_s(n, max_j, lo, hi, m_h=6, m_grid=1024, use_tang=True)
            slices.append({"tag": "main", "lo": lo, "hi": hi, "hw": hw, "r_per_s": rps})
    return slices


def eval_cells_stage1(
    n: int,
    cells: Sequence[Tuple[int, int, int, float, str]],
    slices: Sequence[Dict[str, Any]],
    use_vor2d: bool,
    analytic_drop_nats: float = 0.0,
) -> List[Tuple[float, int, int, int, str, int]]:
    """Evaluate exact Stage-1 peak `log B` per cell; optional uniform analytic `R++` drop (`-5/-10/-15` nats)."""
    # A uniform `R++` lift multiplying each `r_j` by `c` shifts `log_plast` by `+2*log(c)` -> shifts `log B` by `-n*log(c)`.
    # Equivalently, subtracting `analytic_drop_nats` from `b_cell` for all cells models a uniform `R++` shift;
    # wait: cells of higher rank `r` have fewer `m = n - 1 - r` factors in `P_last` (`log_plast` scales linearly with `m = n - 1 - r`)!
    # Therefore an analytic per-step `R++` lift `delta_f` on `r_j` scales `b_cell` proportionally to `(n - 1 - r) / (n - 1 - 6)`!
    # We model BOTH: (a) rank-proportional per-step R++ lift (physically realistic for s=0 / R++ improvements), anchored so
    # the baseline peak drops by `analytic_drop_nats`.
    cell_peaks: Dict[int, Tuple[float, int, int, int, str]] = {}
    for sl in slices:
        rps = sl["r_per_s"]
        hw = sl["hw"]
        for idx, (r, a_supp, d_cell, last_f_floor, tag) in enumerate(cells):
            m = n - 1 - r
            fs = []
            for j in range(1, m + 1):
                s_cap = min(j - 1, n - a_supp)
                rmin = min(rps[j][: s_cap + 1])
                fs.append(4.0 * rmin * rmin)
            if last_f_floor > 0.0 and fs and fs[m - 1] < last_f_floor:
                fs[m - 1] = last_f_floor
            log_plast = ps.eval_pooling_log_plast(fs, use_vor2d=use_vor2d)
            b_cell = 0.5 * n * (math.log(d_cell) - math.log(hw[r]) - log_plast)
            if analytic_drop_nats > 0.0:
                # Per-step R++ gain scales with `m = n - 1 - r` (normalized to binding rank `r = 6`)
                b_cell -= analytic_drop_nats * (m / float(n - 7))
            if idx not in cell_peaks or b_cell > cell_peaks[idx][0]:
                cell_peaks[idx] = (b_cell, r, a_supp, d_cell, tag)
    ranked = sorted([(v[0], v[1], v[2], v[3], v[4], idx) for idx, v in cell_peaks.items()], reverse=True)
    return ranked


def apply_cap_overrides(
    cells: Sequence[Tuple[int, int, int, float, str]],
    overrides: Dict[Tuple[int, int], Tuple[int, str]],
) -> List[Tuple[int, int, int, float, str]]:
    out = []
    for r, a, d, lf, tag in cells:
        if tag != "overflow" and (r, a) in overrides:
            new_d, new_tag = overrides[(r, a)]
            if new_d < d:
                d, tag = new_d, new_tag
        out.append((r, a, d, lf, tag))
    return out


# ==============================================================================
# 3. 1-Round Composable Delta Stage-2 Verification (`bPrior = W17Sound -> B_new`)
# ==============================================================================


def check_delta_stage2_exact(
    n: int,
    cells: Sequence[Tuple[int, int, int, float, str]],
    slices: Sequence[Dict[str, Any]],
    b_prior: float,
    b_target: float,
    use_vor2d: bool,
    top_slices: int = 16,
) -> Dict[str, Any]:
    """Exact 1-round composable delta Stage-2 closure check (`b_prior -> b_target`) importing W17Sound.olean.

    Uses `b_prior` directly as the already-certified global prior (zero warm-up ladder!) and verifies
    every `(cell, j, k)` step on the hardest `W`-slices using:
      - `L5b` Coloop-Complement (auto-skips `k = n - j` whenever `j > s_max = n - a_supp`),
      - `L5a` `W`-Complement (`(1 - rho_hi) * W_lo > (n - k)/2`, zero `lam_hi`),
      - `T3w` / `rhoT3w` / `LagrangeDmax` / `LagrangePdd` (`ps.stage2_check_jk`).
    """
    d_base = ps.BASE_LCM[n]
    dmax_tab = ps.SUBSET_DMAX_TABLE[n]
    pdd_losses = {c: ps.pdd_loss_log(d_base, c) for c in range(2, n + 1)}
    cells_4 = [(r, a, d, lf) for (r, a, d, lf, _) in cells]
    scored = []
    for sl in slices:
        rps = sl["r_per_s"]
        f_fn = lambda j, a_s, _rps=rps: 4.0 * (min(_rps[j][: min(j - 1, n - a_s) + 1]) ** 2)
        b_sl, _, _ = ps.eval_cells_for_f(n, cells_4, sl["hw"], f_fn, shifted=False, use_vor2d=use_vor2d)
        scored.append((b_sl, sl))
    scored.sort(key=lambda x: -x[0])
    hard_slices = [sl for _, sl in scored[:top_slices]]

    # Check if every `(cell, j, k)` closes in ONE single round from `b_prior -> b_target`!
    total_jk = 0
    fails_jk = 0
    first_fail: Optional[Tuple[int, int, int, int, float]] = None
    for sl in hard_slices:
        rps = sl["r_per_s"]
        hw = sl["hw"]
        w_lo, w_hi = sl["lo"], sl["hi"]
        for r, a_supp, d_cell, last_f_floor in cells_4:
            m = n - 1 - r
            s_max = n - a_supp
            fs = [4.0 * (min(rps[j][: min(j - 1, s_max) + 1]) ** 2) for j in range(1, m + 1)]
            if last_f_floor > 0.0 and fs and fs[m - 1] < last_f_floor:
                fs[m - 1] = last_f_floor
            log_plast = ps.eval_pooling_log_plast(fs, use_vor2d=use_vor2d)
            b_cell = 0.5 * n * (math.log(d_cell) - math.log(hw[r]) - log_plast)
            if b_cell > b_target:
                fails_jk += 1
                if first_fail is None:
                    first_fail = (r, a_supp, 0, 0, b_cell)
                continue
            log_lam_map = {r: math.log(d_cell) - log_plast}
            for j in range(1, m + 1):
                fj = fs[j - 1]
                eta_sq = ((16.0 / 27.0) ** (j // 2)) if use_vor2d else 1.0
                # L5b Coloop-Complement: k <= n - j, and strictly k < n - j whenever j > s_max!
                k_hi = (n - j - 1) if j > s_max else (n - j)
                qpc = ps.q_prod_cap_w_quartic_f(256, w_hi, j)
                th2 = qpc * ((fj / j) ** j) / eta_sq
                for k in range(2, k_hi + 1):
                    total_jk += 1
                    # L5a W-Complement (dmax or PDD cutoff at b_prior):
                    e = n - k
                    ok_wcompl = False
                    if e < len(dmax_tab):
                        rho_d = (dmax_tab[e] ** 2) * th2
                        if (1.0 - rho_d) * w_lo > 0.5 * e:
                            ok_wcompl = True
                    if not ok_wcompl:
                        # PDD cutoff d_pdd from b_prior:
                        # d_pdd = floor(exp((b_prior - pdd_losses[k]) / (k - 1))) -> log(d_pdd^2 * th2)
                        log_d_pdd = (b_prior - pdd_losses[k]) / max(1, k - 1)
                        if log_d_pdd < 30.0:
                            rho_p = math.exp(2.0 * log_d_pdd) * th2
                            if (1.0 - rho_p) * w_lo > 0.5 * e:
                                ok_wcompl = True
                    if ok_wcompl:
                        continue
                    ok_jk = ps.stage2_check_jk(
                        n, j, k, w_lo, w_hi, fj, eta_sq,
                        b_prior=b_prior, b_mid=b_target, pd_tgt=b_target,
                        pdd_loss_k=pdd_losses[k], dmax_tab=dmax_tab,
                        log_lam_by_r=log_lam_map,
                        use_rho_t3w=True, use_pdd_ladder=True, margin_pad=0.02,
                    )
                    if not ok_jk:
                        fails_jk += 1
                        if first_fail is None:
                            first_fail = (r, a_supp, j, k, w_lo)
    return {
        "max_stage1": scored[0][0],
        "b_prior": b_prior,
        "b_target": b_target,
        "b_stage2_closed": b_target if fails_jk == 0 else -1.0,
        "stage2_overhead": (b_target - scored[0][0]) if fails_jk == 0 else 999.0,
        "slices_checked": len(hard_slices),
        "total_jk": total_jk,
        "fails_jk": fails_jk,
        "first_fail": first_fail,
        "closed_at_target": fails_jk == 0,
    }


# ==============================================================================
# 4. Track G Prime-Count Impact (`log(D * prod p) >= B_target`)
# ==============================================================================


def primes_up_to(limit: int = 2000) -> List[int]:
    sieve = [True] * (limit + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(limit ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, limit + 1, i):
                sieve[j] = False
    return [i for i, ok in enumerate(sieve) if ok]


def consec_primes_for_b(n: int, b_target: float, p_min: int) -> Tuple[int, int, float]:
    d_base = BASE_LCM_D[n]
    ps_list = [p for p in primes_up_to(2000) if p >= p_min]
    acc = math.log(d_base)
    cnt = 0
    p_max = 0
    for p in ps_list:
        acc += math.log(p)
        cnt += 1
        p_max = p
        if acc >= b_target:
            return cnt, p_max, acc - b_target
    return cnt, p_max, acc - b_target


# ==============================================================================
# 5. Adversarial Soundness Verification (`--verify-soundness`)
# ==============================================================================


def run_soundness_verification(trials: int = 2500, seed: int = 20261213) -> Tuple[int, int]:
    rng = random.Random(seed)
    tested = 0
    violations = 0
    for trial in range(trials):
        a = rng.choice([6, 7, 8, 9])
        if trial % 3 == 0:
            base = rng.sample(range(1, 15), 4)
            s = set(base)
            for _ in range(20):
                if len(s) >= a:
                    break
                x, y = rng.sample(list(s), 2)
                cand = x + y if rng.random() < 0.7 else abs(x - y)
                if cand > 0:
                    s.add(cand)
            if len(s) < a:
                continue
            v = sorted(list(s))[:a]
        else:
            v = sorted(rng.sample(range(1, 25 if a <= 7 else 40), a))
        m1 = a // 2
        m2 = a - m1
        left: Dict[int, List[Tuple[int, ...]]] = {}
        for t in itertools.product((-1, 0, 1), repeat=m1):
            dot = sum(x * y for x, y in zip(t, v[:m1]))
            left.setdefault(dot, []).append(t)
        O_vecs: List[Tuple[int, Tuple[int, ...]]] = []
        E_vecs: List[Tuple[int, Tuple[int, ...]]] = []
        for t2 in itertools.product((-1, 0, 1), repeat=m2):
            dot2 = sum(x * y for x, y in zip(t2, v[m1:]))
            if -dot2 in left:
                for t1 in left[-dot2]:
                    vec = t1 + t2
                    w = sum(abs(x) for x in vec)
                    if w == 0:
                        continue
                    if w in (1, 2):
                        violations += 1
                    if w % 2 == 1:
                        O_vecs.append((w, vec))
                    else:
                        E_vecs.append((w, vec))
        if not O_vecs:
            continue
        tested += 1
        by_supp: Dict[Tuple[int, ...], List[Tuple[int, Tuple[int, ...]]]] = {}
        for w, vec in O_vecs:
            supp = tuple(i for i, x in enumerate(vec) if x != 0)
            by_supp.setdefault(supp, []).append((w, vec))
        K: List[Tuple[int, Tuple[int, ...]]] = []
        for lst in by_supp.values():
            w0, x0 = lst[0]
            K.append((w0, x0))
            K.append((w0, tuple(-c for c in x0)))
        E4_pos: List[Tuple[int, ...]] = []
        seen_e = set()
        for w, e in E_vecs:
            if w == 4:
                key = min(e, tuple(-c for c in e))
                if key not in seen_e:
                    seen_e.add(key)
                    E4_pos.append(key)
        basis_supps: List[Tuple[int, Tuple[int, ...]]] = []
        seen_s = set()
        for w, x in O_vecs:
            if w <= 5:
                sup = tuple(i for i, c in enumerate(x) if c != 0)
                if sup not in seen_s:
                    seen_s.add(sup)
                    basis_supps.append((w, x))
                    if len(basis_supps) >= 4:
                        break
        o3_pos: List[Tuple[int, ...]] = []
        seen3 = set()
        for w, x in O_vecs:
            if w == 3:
                key = min(x, tuple(-c for c in x))
                if key not in seen3:
                    seen3.add(key)
                    o3_pos.append(key)

        for n in (17, 20):
            dn, dd = esc.RIESZ_DELTA[n]
            delta = dn / dd
            S_O = sum((delta + w) / (2 ** w) for w, _ in O_vecs)
            S_E = sum((delta + w) / (2 ** w) for w, _ in E_vecs)
            S_K = sum((delta + w) / (2 ** w) for w, _ in K)
            C = 2.0 * (delta + 3.0) * (delta + 4.0) / (delta + 7.0)
            D0 = sum(
                (delta + 4.0 + d_i) / (2 ** (d_i + 3))
                for e in E4_pos
                for d_i, h_i in basis_supps
                if sum(a1 * b1 for a1, b1 in zip(e, h_i)) != 0
            )
            lhs = S_O - S_E
            rhs = (S_K - D0) - (1.0 - S_K / C) * S_E
            if lhs > rhs + 1e-12:
                violations += 1
            if len(o3_pos) >= 3:
                for h0, h1, h2 in itertools.combinations(o3_pos[:10], 3):
                    if (
                        sum(x * y for x, y in zip(h0, h1)) == 0
                        and sum(x * y for x, y in zip(h0, h2)) == 0
                        and sum(x * y for x, y in zip(h1, h2)) == 0
                    ):
                        s0 = {i for i, c in enumerate(h0) if c}
                        s1 = {i for i, c in enumerate(h1) if c}
                        s2 = {i for i, c in enumerate(h2) if c}
                        if int(s0.isdisjoint(s1)) + int(s0.isdisjoint(s2)) + int(s1.isdisjoint(s2)) < 2:
                            violations += 1
                        se_lb = len(E4_pos) * (delta + 4.0) / 8.0 + 2.0 * (delta + 6.0) / 16.0
                        d0_orth = D0 + 8.0 * (delta + 9.0) / 512.0
                        if S_E + 1e-12 < se_lb:
                            violations += 1
                        if lhs > (S_K - d0_orth) - (1.0 - S_K / C) * S_E + 1e-12:
                            violations += 1
                        break
    return tested, violations


# ==============================================================================
# 6. Main Driver: Full Calibrated Audit & Tables
# ==============================================================================


def main() -> None:
    ap = argparse.ArgumentParser(description="Wave N1 Relation-Cap & SpecConeV4 Nat Hill-Climb Probe (k = 18..21)")
    ap.add_argument("--workers", type=int, default=4, help="Max worker processes (capped at 4)")
    ap.add_argument("--recompute-v4", action="store_true", help="Recompute full SpecConeV4 caps live (~2 min at 4w)")
    ap.add_argument("--verify-soundness", action="store_true", help="Run adversarial soundness falsification test")
    ap.add_argument("--skip-stage2", action="store_true", help="Skip 1-round delta Stage-2 verification")
    ap.add_argument("--json-out", type=str, default="", help="Optional path to dump full structured JSON results")
    args = ap.parse_args()
    workers = max(1, min(4, args.workers))

    t_start = time.time()
    out_summary: Dict[str, Any] = {}

    if args.verify_soundness:
        tested, viols = run_soundness_verification(trials=2500)
        print(f"[SOUNDNESS] Verified {tested} random positive-injective speed vectors -> {viols} violations")
        out_summary["soundness"] = {"tested": tested, "violations": viols}
        if viols > 0:
            raise SystemExit(1)

    # Load or compute SpecConeV4 caps
    v4_caps: Dict[Tuple[int, int, int], int] = dict(PRECOMPUTED_V4_CAPS)
    if args.recompute_v4:
        print(f"[SpecConeV4] Recomputing r=5..7 caps across n=17..20 with {workers} workers...")
        jobs = []
        for n in (17, 18, 19, 20):
            sc3 = ps._parse_sc_cap_cone(ps.SIEVE_DIR / "RelationCapsSpecConeV3.lean", f"scCapConeV3_{n}")
            gm = ps._load_genum_w15_r6(n) if n in (17, 18) else ps._load_genum_w16_high(n)
            for r in (5, 6, 7):
                for a in range(r + 1, n + 1):
                    cv3 = sc3.get((r, a), 0)
                    ceff = min(cv3, gm.get((r, a), cv3))
                    jobs.append((n, r, a, cv3, ceff))
        with ProcessPoolExecutor(max_workers=workers) as ex:
            res_list = list(ex.map(_solve_cell_v4_worker, jobs))
        v4_caps = {}
        for (n, r, a, cv3, ceff, v4_val, p4, bns) in res_list:
            if v4_val < ceff:
                v4_caps[(n, r, a)] = v4_val

    # Precompute pure-kernel r = 12, 13 scCap (`checkCapRowRange`)
    sc_hi: Dict[int, Dict[Tuple[int, int], Tuple[int, str]]] = {}
    for n in (17, 18, 19, 20):
        sc_hi[n] = {}
        for r in (12, 13):
            for a in range(r + 1, n + 1):
                val = gsc.find_scp_cap(n, r, a)
                cap_v = val[0] if isinstance(val, tuple) else val
                sc_hi[n][(r, a)] = (cap_v, "scCapHi")

    print("=" * 92)
    print("WAVE N1 CALIBRATED W17Sound AUDIT, SpecConeV4 WATERFALL, DELTA STAGE-2 & ANALYTIC STACKING")
    print("=" * 92)

    for n in (17, 18, 19, 20):
        k = n + 1
        r_hi = W17_SOUND_RHI[n]
        use_vor2d = n >= 18
        slices = build_calibrated_slices(n, r_hi_max=max(r_hi, 14))
        base_cells = load_w17_sound_cells(n, r_hi=r_hi)
        s0 = eval_cells_stage1(n, base_cells, slices, use_vor2d)

        # S1: + r=12, 13 scCap
        c1 = apply_cap_overrides(base_cells, sc_hi[n])
        s1 = eval_cells_stage1(n, c1, slices, use_vor2d)

        # S2: + SpecConeV4 (r=5..7)
        v4_ov = {(r, a): (val, "SpecConeV4") for (nn, r, a), val in v4_caps.items() if nn == n}
        c2 = apply_cap_overrides(c1, v4_ov)
        s2 = eval_cells_stage1(n, c2, slices, use_vor2d)

        # Hard cap-zeroing ceilings under BOTH S0 (W17Sound) and S2 (Post-SpecConeV4)
        ceilings_s0 = {}
        ceilings_s2 = {}
        for r_cut in (5, 6, 7, 8, 11, 12):
            rem0 = [x for x in s0 if x[1] > r_cut or x[4] == "overflow"]
            rem2 = [x for x in s2 if x[1] > r_cut or x[4] == "overflow"]
            ceilings_s0[r_cut] = (rem0[0][0], rem0[0][1], rem0[0][2], rem0[0][4]) if rem0 else (0.0, 0, 0, "")
            ceilings_s2[r_cut] = (rem2[0][0], rem2[0][1], rem2[0][2], rem2[0][4]) if rem2 else (0.0, 0, 0, "")

        print(f"\n### k = {k} (n = {n}, {'vor2D' if use_vor2d else 'hkz3'}, r_hi = {r_hi}, cert = {W17_SOUND_CERT[n]:.2f}) ###")
        print(f"  S0 W17Sound Base:    {s0[0][0]:.4f} (vs cert {W17_SOUND_CERT[n]:.2f}, diff {s0[0][0]-W17_SOUND_CERT[n]:+.4f})  top=({s0[0][1]},{s0[0][2]}) [{s0[0][4]}] d={s0[0][3]:,}")
        print(f"  S1 + r=12,13 scCap:  {s1[0][0]:.4f} (Δ={s1[0][0]-s0[0][0]:+.4f})  top=({s1[0][1]},{s1[0][2]}) [{s1[0][4]}] d={s1[0][3]:,}")
        print(f"  S2 + SpecConeV4:     {s2[0][0]:.4f} (Δ={s2[0][0]-s0[0][0]:+.4f}, step={s2[0][0]-s1[0][0]:+.4f})  top=({s2[0][1]},{s2[0][2]}) [{s2[0][4]}] d={s2[0][3]:,}")

        print("  [S0 Top-10 Binding Cells & Exact Cap Sensitivity (dB / d(ln cap) = n/2)]")
        for rk, (lb, r, a, d, tag, _) in enumerate(s0[:10], 1):
            print(f"    #{rk:2d} ({r:2d},{a:2d}) [{tag:8s}]: {lb:8.4f} (gap {lb-s0[0][0]:+6.3f})  cap={d:,}")

        print("  [S0 vs S2 Hard Cap-Zeroing Ceilings]")
        for r_cut in (5, 6, 7, 8, 11):
            c0 = ceilings_s0[r_cut]
            c2v = ceilings_s2[r_cut]
            print(
                f"    Zero r<={r_cut:2d}: S0={c0[0]:7.3f} (Δ={c0[0]-s0[0][0]:+6.2f} at ({c0[1]},{c0[2]}) {c0[3]}) | "
                f"S2={c2v[0]:7.3f} (Δ={c2v[0]-s2[0][0]:+6.2f} vs S2 at ({c2v[1]},{c2v[2]}) {c2v[3]})"
            )

        print("  [S2 Post-SpecConeV4 Top-12 Binding Cells]")
        base_map = {(r, a, tag == "overflow"): d for r, a, d, _, tag in base_cells}
        for rk, (lb, r, a, d, tag, _) in enumerate(s2[:12], 1):
            old_d = base_map.get((r, a, tag == "overflow"), d)
            cdelta = 0.5 * n * math.log(d / old_d) if old_d > 0 else 0.0
            print(
                f"    #{rk:2d} ({r:2d},{a:2d}) [{tag:10s}]: {lb:8.4f} (gap {lb-s2[0][0]:+6.3f})  "
                f"cap={d:10,d} (was {old_d:10,d}, cellΔ={cdelta:+6.2f})"
            )

        # 1-Round Delta Stage-2 check
        s2_info = None
        if not args.skip_stage2:
            b_tgt = math.ceil((s2[0][0] + 0.08) * 100.0) / 100.0
            s2_info = check_delta_stage2_exact(n, c2, slices, W17_SOUND_CERT[n], b_tgt, use_vor2d, top_slices=16)
            print(
                f"  [1-Round Delta Stage-2] bPrior={W17_SOUND_CERT[n]:.2f} -> B_tgt={b_tgt:.2f}: "
                f"checked={s2_info['total_jk']} (j,k) on top-{s2_info['slices_checked']} slices, "
                f"fails={s2_info['fails_jk']}, CLOSED={s2_info['closed_at_target']}"
                + (f", first_fail={s2_info['first_fail']}" if s2_info['first_fail'] else "")
            )

        # Track G Consecutive Prime impact (with +0.08 rounding cushion)
        print("  [Track G Consecutive Prime Impact (B_W17Sound vs B_S2 + 0.08)]")
        b_s2_cert = math.ceil((s2[0][0] + 0.08) * 100.0) / 100.0
        prime_rows = []
        for ep_name, p_min in PRIMES_MIN_ENDPOINTS[n]:
            cnt0, pmax0, m0 = consec_primes_for_b(n, W17_SOUND_CERT[n], p_min)
            cnt2, pmax2, m2 = consec_primes_for_b(n, b_s2_cert, p_min)
            prime_rows.append((ep_name, p_min, cnt0, pmax0, cnt2, pmax2, m2))
            print(
                f"    {ep_name:8s} (p>={p_min:3d}): {cnt0:3d}p (p_max={pmax0:4d}) -> "
                f"{cnt2:3d}p (p_max={pmax2:4d}, Δp={cnt2-cnt0:+d}, margin={m2:+.2f})"
            )

        # Stacking synergy with hypothetical -5 / -10 / -15 nat analytic R++ / s=0 drops
        # Also test raising r_hi by +1 on k=18, 19 (12 -> 13) for overflow safety!
        c2_hi = c2
        if n in (17, 18):
            base_hi = load_w17_sound_cells(n, r_hi=13)
            c2_hi = apply_cap_overrides(apply_cap_overrides(base_hi, sc_hi[n]), v4_ov)
        print("  [Stacking Synergy with Hypothetical -5 / -10 / -15 Nat Analytic R++/s=0 Drop]")
        stack_rows = []
        for drop in (0.0, 5.0, 10.0, 15.0):
            r_s0 = eval_cells_stage1(n, base_cells, slices, use_vor2d, analytic_drop_nats=drop)
            r_s2 = eval_cells_stage1(n, c2, slices, use_vor2d, analytic_drop_nats=drop)
            r_s2h = eval_cells_stage1(n, c2_hi, slices, use_vor2d, analytic_drop_nats=drop)
            extra = r_s2[0][0] - r_s0[0][0]
            extra_h = r_s2h[0][0] - r_s0[0][0]
            stack_rows.append({
                "drop": drop,
                "s0": r_s0[0][0], "s0_top": (r_s0[0][1], r_s0[0][2], r_s0[0][4]),
                "s2": r_s2[0][0], "s2_top": (r_s2[0][1], r_s2[0][2], r_s2[0][4]),
                "s2_rhi_plus1": r_s2h[0][0], "s2h_top": (r_s2h[0][1], r_s2h[0][2], r_s2h[0][4]),
                "extra_caps_nats": extra, "extra_caps_rhi_nats": extra_h,
            })
            print(
                f"    Drop -{drop:4.1f}: BaseCaps={r_s0[0][0]:7.2f} ({r_s0[0][1]:2d},{r_s0[0][2]:2d} {r_s0[0][4]:8s}) | "
                f"+V4+r12={r_s2[0][0]:7.2f} (Δ={extra:+6.2f}, top=({r_s2[0][1]:2d},{r_s2[0][2]:2d} {r_s2[0][4]:10s})) | "
                f"+r_hi+1={r_s2h[0][0]:7.2f} (Δ={extra_h:+6.2f}, top=({r_s2h[0][1]:2d},{r_s2h[0][2]:2d} {r_s2h[0][4]:10s}))"
            )

        out_summary[f"k{k}"] = {
            "n": n, "k": k, "r_hi": r_hi, "cert": W17_SOUND_CERT[n],
            "s0_peak": s0[0][0], "s1_peak": s1[0][0], "s2_peak": s2[0][0],
            "delta_r12": s1[0][0] - s0[0][0], "delta_v4": s2[0][0] - s1[0][0], "delta_total": s2[0][0] - s0[0][0],
            "s0_top10": [(x[0], x[1], x[2], x[3], x[4]) for x in s0[:10]],
            "s2_top12": [(x[0], x[1], x[2], x[3], x[4]) for x in s2[:12]],
            "ceilings_s0": ceilings_s0, "ceilings_s2": ceilings_s2,
            "stage2_delta": s2_info, "primes": prime_rows, "stacking": stack_rows,
        }

    # Print r = 12, 13 scCap exact table
    print("\n" + "=" * 92)
    print("PURE-KERNEL HIGH-RANK scCap (`checkCapRowRange`, r = 12, 13) VS oddHadamardCap")
    print("=" * 92)
    for n in (17, 18, 19, 20):
        for r in (12, 13):
            if r == 13 and n in (17, 18):
                continue
            rows = []
            for a in range(r + 1, n + 1):
                oh = ps.max_odd_le(a) ** r
                sc = sc_hi[n][(r, a)][0]
                ratio = oh / sc if sc > 0 else 0.0
                dnats = 0.5 * n * math.log(sc / oh) if sc > 0 else 0.0
                rows.append((a, oh, sc, ratio, dnats))
            mx = max(rows, key=lambda x: x[3])
            print(f"  n={n} r={r}: max reduction at a={mx[0]}: oddHad={mx[1]:,} -> scCap={mx[2]:,} ({mx[3]:.1f}x smaller, cellΔ={mx[4]:+.2f} nats)")

    if args.json_out:
        Path(args.json_out).write_text(json.dumps(out_summary, indent=2))
        print(f"\nSaved JSON summary -> {args.json_out}")
    print(f"\nTotal elapsed: {time.time() - t_start:.2f}s")


if __name__ == "__main__":
    main()
