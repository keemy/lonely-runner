#!/usr/bin/env python3
"""Deterministic pure-kernel emitter for 100%-sound, zero-`hcell`, zero-`hcone`
W17Quartic certificates on `k = 20, 21` (`n = 19, 20`, Track `G`):
  - `LonelyRunner/Sieve/StagedCellsW17Sound20.lean` (`B_target <= 644.60`)
  - `LonelyRunner/Sieve/StagedCellsW17Sound21.lean` (`B_target <= 738.10`)

Targets `LonelyRunner.QuarticIgnitionBridge` (`8ae0182`) and
`SpecConeSound.scCapConeV3_{19,20}_sound_upTo` (`7830429`) +
`GenumCapsW16HighR6.genumCaps{19,20}_w16`, stacking:
  - `L5b` Coloop-Complement (`k < n - j` whenever `sMax < j`),
  - `L5a` `W`-Complement (`(n - k)/2 < (1 - rho_hi) * W_lo`, zero `lamHi`),
  - `a`-coupled `oddHadamardCap` (`r_hi = 13` for `k = 20`, `r_hi = 14` for `k = 21`),
  - Optional `LagrangeTailCut2` (`k = 20` on `W in [17/20, 8/5]` only; `k = 21` 0-TC uncut!),
  - Adaptive per-cell descending-`B` ladders inside a single `GlobalIgnitionRound`,
  - `N_Q`-monotonicity lifting so `GlobalIgnitionLadderValid` is kernel-checked ONCE and
    instantiates BOTH generic `of_primeCert` AND all 3 concrete `baseLcm` endpoints per `k`!

Python 3.9+ clean; `--workers` strictly capped at `<= 4`.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import pickle
import re
import subprocess
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import emit_w17_quartic_k20_21 as e0  # noqa: E402
import probe_sound_w17_bounds as ps  # noqa: E402

REPO_ROOT = SCRIPT_DIR.parent
SIEVE_DIR = REPO_ROOT / "LonelyRunner" / "Sieve"

BASE_LCM_D = 232_792_560
BASE_LCM_FACS: List[Tuple[int, int]] = [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
HKZ3_SCALE = 100_000_000

HKZ3_CERT_NUM16: List[int] = [
    1,
    49,
    35_823,
    738_717,
    1_028_879,
    749_338_867,
    1_737_500,
    50_767_708,
    1_852_559_191,
    84_149_659_974,
    4_746_203_859_144,
    332_274_225_323_762,
    28_875_843_235_296_767,
    3_117_595_285_750_683_081,
    418_587_598_521_110_169_008,
    69_978_243_607_628_398_543_942,
]
HKZ3_CERT_DEN16: List[int] = [1, 12, 1250, 2500, 250, 10000] + [1] * 10


# ==============================================================================
# 1. Exact Rational Helpers Matching `QuarticIgnitionBridge.lean` Bit-for-Bit
# ==============================================================================


def max_odd_le(a: int) -> int:
    return a if (a % 2 == 1) else (a - 1)


def odd_hadamard_cap(n: int, r: int, a: int) -> int:
    if r + 1 <= a <= n:
        return max_odd_le(a) ** r
    return 0


def eta_vor2d(j: int) -> Fraction:
    return Fraction(16, 27) ** (j // 2)


def eta_for_mode(mode: str, j: int) -> Fraction:
    return eta_vor2d(j) if mode == "vor2D" else Fraction(1, 1)


def flag_fdelta_zero_q(n: int, j: int) -> Fraction:
    # Exact match to `Staged.flagFdelta n j 0 = flagB n j`
    g = Fraction(1, n + 1)
    d = Fraction(1, n + 1 - j)
    return 4 * (d - g) * (d - g)


def stage0_fj_q(n: int, j: int) -> Fraction:
    return Fraction(20, 27) * flag_fdelta_zero_q(n, j)


def check_t3w_fj_closed_q(n: int, k: int, fj: Fraction) -> bool:
    if fj < 0 or k > n:
        return False
    gap = Fraction(1, k + 1) - Fraction(1, n + 1)
    return fj <= 2 * gap * gap


def check_pdd_log_cert_q(
    k: int, n_q: int, facs: Sequence[Tuple[int, int]], g_val: int, b_thresh: Fraction,
    m_c: int, k_c: int, c_c: int, d_c: int,
) -> bool:
    pdd_n = (g_val ** (k - 1)) * n_q * e0.pdd_bonus_list(facs, k)
    if not (2 <= k and 1 <= g_val and d_c > 0 and pdd_n > 0):
        return False
    if not (b_thresh + Fraction(k_c * c_c, d_c) <= m_c):
        return False
    return (13591409143 ** m_c) * (d_c ** k_c) < pdd_n * (5000000000 ** m_c) * ((c_c + d_c) ** k_c)


def check_stage2_wcompl_eta_q(
    n: int, k: int, j: int, m_grid: int, d_cap: int,
    w_lo: Fraction, w_hi: Fraction, fj: Fraction, eta_sq: Fraction,
) -> bool:
    th2 = e0.th2_quartic_w(m_grid, j, w_hi, fj, eta_sq)
    rho_hi = Fraction(d_cap * d_cap, 1) * th2
    return (
        1 <= j and 2 <= k <= n and 1 <= d_cap and m_grid > 0 and w_lo > 0 and th2 >= 0
        and Fraction(n - k, 2) < (1 - rho_hi) * w_lo
    )


def check_stage2_rho_t3w_eta_q(
    n: int, k: int, j: int, m_grid: int, d_cap: int,
    w_hi: Fraction, fj: Fraction, eta_sq: Fraction,
) -> bool:
    th2 = e0.th2_quartic_w(m_grid, j, w_hi, fj, eta_sq)
    w_cap = min(Fraction(1, 2), Fraction(d_cap * d_cap, 1) * th2 * w_hi)
    q_c = e0.q_quartic_of_w_up_q(m_grid, w_cap)
    gap = Fraction(1, k + 1) - Fraction(1, n + 1)
    return (
        1 <= j and 2 <= k < n and 1 <= d_cap and m_grid > 0 and fj >= 0 and th2 >= 0 and w_hi > 0
        and q_c * fj <= 4 * gap * gap
    )


def check_stage2_lagrange_split_cert_q(
    n: int, k: int, r_c: int, r_e: int, is_sharp: bool,
    w_lo: Fraction, w_hi: Fraction, rho_hi: Fraction, bound: Fraction, cert: Dict[str, Any],
) -> bool:
    e = n - k
    min_c, mout_c, end_c = cert["minC"], cert["moutC"], cert["endC"]
    min_e, mout_e, end_e = cert["minE"], cert["moutE"], cert["endE"]
    c_part = end_c["bound"] * (min_c["bound"] ** r_c) * (mout_c["bound"] ** (k - r_c))
    if is_sharp:
        b_in = (end_e["bound"] * (min_e["bound"] ** (r_e - 1)) * (mout_e["bound"] ** (e - r_e))) if r_e >= 1 else Fraction(0, 1)
        b_out = ((Fraction(1, 2) ** n) * end_e["bound"] * (min_e["bound"] ** r_e) * (mout_e["bound"] ** (e - 1 - r_e))) if r_e <= e - 1 else Fraction(0, 1)
        e_part = max(b_in, b_out)
    else:
        e_part = end_e["bound"] * (min_e["bound"] ** r_e) * (mout_e["bound"] ** (e - r_e))
    if not (
        k <= n and w_lo > 0 and w_lo <= w_hi
        and min_c["mu"] == mout_c["mu"] and min_e["mu"] == mout_e["mu"]
        and ((not is_sharp) or rho_hi < Fraction(1, 1) / (2 * w_hi))
        and c_part * e_part <= bound
    ):
        return False
    return (
        e0.check_lagrange_min_cert(min_c)
        and e0.check_lagrange_mout_cert(n, mout_c)
        and e0.check_exp_endpoint_cert(k, min_c["mu"], rho_hi, Fraction(0, 1), w_lo, w_hi, end_c)
        and e0.check_lagrange_min_cert(min_e)
        and e0.check_lagrange_mout_cert(n, mout_e)
        and e0.check_exp_endpoint_cert(e, min_e["mu"], Fraction(1, 1), Fraction(1, 2) if is_sharp else Fraction(0, 1), w_lo, w_hi, end_e)
    )


def check_stage2_lagrange_splits_q(
    n: int, k: int, r: int, w_lo: Fraction, w_hi: Fraction, rho_hi: Fraction,
    is_sharp: bool, bound: Fraction, split_certs: Sequence[Dict[str, Any]],
) -> bool:
    rc_min = max(0, r - (n - k))
    rc_max = min(r, k)
    count = rc_max + 1 - rc_min
    if not (k <= n and r <= n and rc_min <= rc_max and count <= len(split_certs)):
        return False
    for idx in range(count):
        r_c = rc_min + idx
        r_e = r - r_c
        if not check_stage2_lagrange_split_cert_q(n, k, r_c, r_e, is_sharp, w_lo, w_hi, rho_hi, bound, split_certs[idx]):
            return False
    return True


def check_rpp_coloop_tang_level_bounded_q(
    n: int, j: int, s_max: int, s_cut_max: int, r_rad: Fraction,
    w_lo: Fraction, w_hi: Fraction, wf_cut: Fraction,
    coloop_rows: Sequence[Tuple[List[Tuple[Fraction, Fraction, Fraction]], List[Tuple[Fraction, Fraction, Fraction]]]],
) -> bool:
    g = Fraction(1, n + 1)
    s_cap = min(j - 1, s_max)
    if not (r_rad >= 0 and 2 * r_rad * r_rad <= (Fraction(1, 2) - g) ** 2 and s_cap <= len(coloop_rows)):
        return False
    if not e0.check_rpp_s0_tang_q(n, j, g, r_rad, w_lo, w_hi):
        return False
    for idx in range(s_cap):
        s = idx + 1
        ca, cb = coloop_rows[idx]
        wf_floor = wf_cut if s <= s_cut_max else Fraction(0, 1)
        if not e0.check_coloop_lambda_tang_row_q(n, j, s, g, r_rad, w_lo, w_hi, wf_floor, ca, cb):
            return False
    return True


def compute_hkz3_ps_nat(fs_nat: Sequence[int]) -> Optional[List[int]]:
    m = len(fs_nat)
    for j in range(m):
        prev_f = fs_nat[j - 1] if j > 0 else 0
        if not (prev_f < fs_nat[j]):
            return None
    ps_list: List[int] = []
    for b in range(m):
        best_p: Optional[int] = None
        for a in range(b + 1):
            prev_f = fs_nat[a - 1] if a > 0 else 0
            prev_p = ps_list[a - 1] if a > 0 else 1
            length = b - a + 1
            num = HKZ3_CERT_NUM16[length - 1]
            den = HKZ3_CERT_DEN16[length - 1]
            val = (prev_p * ((fs_nat[b] - prev_f) ** length) * den) // num
            if best_p is None or val < best_p:
                best_p = val
        assert best_p is not None
        if best_p <= 0:
            return None
        ps_list.append(best_p)
    return ps_list


def check_cell_row_mode(mode: str, n: int, b_stage: Fraction, row: Dict[str, Any]) -> bool:
    if mode == "vor2D":
        return e0.check_cell_row_vor2d(n, b_stage, row)
    m = row["m"]
    if not (0 < m <= 16):
        return False
    fs, fs_nat, ps_nat = row["Fs"], row["FsNat"], row["PsNat"]
    if not (len(fs) == m and len(fs_nat) == m and len(ps_nat) == m and row["B'"] <= b_stage):
        return False
    for j in range(m):
        if Fraction(fs_nat[j], HKZ3_SCALE) > fs[j]:
            return False
        prev_f = fs_nat[j - 1] if j > 0 else 0
        if not (prev_f < fs_nat[j]) or ps_nat[j] <= 0:
            return False
    for a in range(m):
        prev_f = fs_nat[a - 1] if a > 0 else 0
        prev_p = ps_nat[a - 1] if a > 0 else 1
        for b in range(a, m):
            length = b - a + 1
            if ps_nat[b] * HKZ3_CERT_NUM16[length - 1] > prev_p * ((fs_nat[b] - prev_f) ** length) * HKZ3_CERT_DEN16[length - 1]:
                return False
    p_last = Fraction(ps_nat[m - 1], HKZ3_SCALE ** m)
    ratio = row["X"] / (4 * (n ** 2) * p_last)
    cm, ct, cr = row["cert"]
    return e0.check_rat_log_cert(n, ratio, row["B'"], cm, ct, cr)


# ==============================================================================
# 2. Combined Caps (`SpecConeV3` + `GenumCapsW16HighR6` + `oddHadamardCap`)
# ==============================================================================


def build_sound_caps(n: int, r_hi: int) -> Tuple[Dict[Tuple[int, int], int], List[Tuple[int, int, int]]]:
    """Return `(cap_map, active_cells)` matching `w17SoundCap_{19,20}` bit-for-bit."""
    w16 = e0.load_w16_caps_for_n(n)
    sc = e0.parse_sc_cap_cone_v3(n)
    w16_map = {(r, a): d for r, a, d in w16}
    sc_map = {(r, a): d for r, a, d in sc}
    cap_map: Dict[Tuple[int, int], int] = {}
    active: List[Tuple[int, int, int]] = []
    for r in range(1, r_hi + 1):
        for a in range(r + 1, n + 1):
            base = sc_map.get((r, a), 0) if r <= 11 else odd_hadamard_cap(n, r, a)
            d = min(base, w16_map[(r, a)]) if (r, a) in w16_map else base
            cap_map[(r, a)] = d
            if d > 0:
                active.append((r, a, d))
    return cap_map, active


def pareto_dedup_cells(n: int, active_cells: Sequence[Tuple[int, int, int]]) -> List[Tuple[int, int, int]]:
    """Return minimal Pareto frontier `(r, sMax, dCell)` covering every `(r, a, d)` in `active_cells`."""
    by_rs: Dict[Tuple[int, int], int] = {}
    for r, a, d in active_cells:
        s_max = n - a
        if (r, s_max) not in by_rs or d > by_rs[(r, s_max)]:
            by_rs[(r, s_max)] = d
    raw = [(r, s, d) for (r, s), d in by_rs.items()]
    out: List[Tuple[int, int, int]] = []
    for c2 in raw:
        r2, s2, d2 = c2
        if not any(
            c1 is not c2 and c1[0] == r2 and c1[1] >= s2 and c1[2] >= d2 and (c1[1], c1[2]) > (s2, d2)
            for c1 in raw
        ):
            out.append(c2)
    out.sort()
    return out


# ==============================================================================
# 3. Exact Rational `H_W` (All Ranks `5..r_hi`), Bounded `R++`, & Pooling
# ==============================================================================


def compute_best_hw_all_ranks(
    n: int, ranks: Sequence[int], w_lo: Fraction, w_hi: Fraction,
    calc_table: List[Dict[str, Any]], tail_le: Optional[Tuple[int, Fraction]] = None,
) -> Dict[int, Dict[str, Any]]:
    """Choose best certified `H_val` for every `r in ranks` (std DirectW/SchurW + optional TailCutDirectW2)."""
    d_lo = w_lo - Fraction(1, 2)
    d_hi = w_hi - Fraction(1, 2)
    d_lo_f, d_hi_f = float(d_lo), float(d_hi)
    w_lo_f, w_hi_f = float(w_lo), float(w_hi)

    best_t0 = Fraction(1, 2)
    best_s2 = Fraction(-1, 1)
    for num in range(1, 201):
        t0 = Fraction(num, 200)
        s2 = Fraction(1, 1) + e0.jensen_alpha_quartic_q(t0) * d_lo - (n - 1) * e0.jensen_beta_quartic_q(t0)
        if s2 > best_s2:
            best_s2 = s2
            best_t0 = t0
    s2_lo = e0.rat_floor(float(best_s2), 20000) if best_s2 > 0 else Fraction(0, 1)
    while s2_lo > best_s2:
        s2_lo -= Fraction(1, 20000)

    out: Dict[int, Dict[str, Any]] = {}
    tc_by_r: Dict[int, Dict[str, Any]] = {}
    if tail_le is not None:
        s_le, w_le = tail_le
        tc_by_r = e0.synthesize_tail_cut2_for_interval(n, s_le, w_lo, w_hi, w_le)
    for r in ranks:
        best: Optional[Dict[str, Any]] = None
        for row in calc_table:
            b_num, b_den = row["b_num"], row["b_den"]
            cb_n, cb_d = row["cb_num"], row["cb_den"]
            ci_n, ci_d = row["ci_num"], row["ci_den"]
            cb_q, ci_q = Fraction(cb_n, cb_d), Fraction(ci_n, ci_d)
            base_f = b_num / b_den
            if row["is_pos"]:
                r_lo_f = base_f ** d_lo_f
                r_lo_q = e0.rat_floor(r_lo_f, 20000)
                while r_lo_q > 0 and not e0.check_rat_le_pow_nat(r_lo_q.numerator, r_lo_q.denominator, b_num, b_den, d_lo):
                    r_lo_q -= Fraction(1, 20000)
                if r_lo_q > 0:
                    rhs = w_lo * r_lo_q * (cb_q ** (n - r)) * (ci_q ** (r - 1))
                    h_q = e0.rat_floor(float(rhs), 20)
                    while h_q > rhs:
                        h_q -= Fraction(1, 20)
                    if h_q > 0 and (best is None or h_q > best["H_val"]):
                        best = {
                            "mode": "direct_pos", "tag": row["tag"], "H_val": h_q,
                            "aux_num": r_lo_q.numerator, "aux_den": r_lo_q.denominator, "calc": row,
                        }
                if s2_lo > 0 and r_lo_q > 0:
                    rhs = s2_lo * r_lo_q * (cb_q ** (n - 1 - r)) * (ci_q ** r)
                    h_q = e0.rat_floor(float(rhs), 20)
                    while h_q > rhs:
                        h_q -= Fraction(1, 20)
                    if h_q > 0 and (best is None or h_q > best["H_val"]):
                        best = {
                            "mode": "schur_pos", "tag": row["tag"], "H_val": h_q,
                            "t0": best_t0, "s2_lo": s2_lo,
                            "aux_num": r_lo_q.numerator, "aux_den": r_lo_q.denominator, "calc": row,
                        }
            else:
                e_lo_f = w_lo_f * (base_f ** (-d_lo_f))
                e_hi_f = w_hi_f * (base_f ** (-d_hi_f))
                e_min_q = e0.rat_floor(min(e_lo_f, e_hi_f), 20000)
                while e_min_q > 0 and not (
                    e0.check_rat_le_w_div_pow_nat(e_min_q.numerator, e_min_q.denominator, b_num, b_den, w_lo, d_lo)
                    and e0.check_rat_le_w_div_pow_nat(e_min_q.numerator, e_min_q.denominator, b_num, b_den, w_hi, d_hi)
                ):
                    e_min_q -= Fraction(1, 20000)
                if e_min_q > 0:
                    rhs = e_min_q * (cb_q ** (n - r)) * (ci_q ** (r - 1))
                    h_q = e0.rat_floor(float(rhs), 20)
                    while h_q > rhs:
                        h_q -= Fraction(1, 20)
                    if h_q > 0 and (best is None or h_q > best["H_val"]):
                        best = {
                            "mode": "direct_neg", "tag": row["tag"], "H_val": h_q,
                            "aux_num": e_min_q.numerator, "aux_den": e_min_q.denominator, "calc": row,
                        }
                if s2_lo > 0:
                    r_hi_f = base_f ** (-d_hi_f)
                    r_hi_q = e0.rat_floor(r_hi_f, 20000)
                    while r_hi_q > 0 and not e0.check_rat_le_w_div_pow_nat(
                        r_hi_q.numerator, r_hi_q.denominator, b_num, b_den, Fraction(1, 1), d_hi
                    ):
                        r_hi_q -= Fraction(1, 20000)
                    if r_hi_q > 0:
                        rhs = s2_lo * r_hi_q * (cb_q ** (n - 1 - r)) * (ci_q ** r)
                        h_q = e0.rat_floor(float(rhs), 20)
                        while h_q > rhs:
                            h_q -= Fraction(1, 20)
                        if h_q > 0 and (best is None or h_q > best["H_val"]):
                            best = {
                                "mode": "schur_neg", "tag": row["tag"], "H_val": h_q,
                                "t0": best_t0, "s2_lo": s2_lo,
                                "aux_num": r_hi_q.numerator, "aux_den": r_hi_q.denominator, "calc": row,
                            }
        assert best is not None, f"No std H_W cert for n={n}, r={r}, [{w_lo}, {w_hi}]"
        if r in tc_by_r:
            tc = dict(tc_by_r[r])
            tc["mode"] = "tail_cut2"
            if tc["H_val"] > best["H_val"]:
                best = tc
        out[r] = best
    return out


def synthesize_rpp_level_tang_bounded(
    n: int, j: int, s_max: int, s_cut_max: int,
    w_lo: Fraction, w_hi: Fraction, wf_cut: Fraction, r_den: int = 10000,
) -> Tuple[Fraction, List[Tuple[List[Tuple[Fraction, Fraction, Fraction]], List[Tuple[Fraction, Fraction, Fraction]]]]]:
    """Synthesize maximal rational `r_rad` and `ColoopQuarticLevelCert` for `s in 0..min(j-1, s_max)`."""
    g = Fraction(1, n + 1)
    s_cap = min(j - 1, s_max)
    r_max_col = float(Fraction(1, 2) - g) / math.sqrt(2.0)

    # 1. Binary search max r passing s = 0
    lo_n, hi_n = 1, int(math.floor(r_max_col * r_den))
    while lo_n < hi_n:
        mid_n = (lo_n + hi_n + 1) // 2
        r_try = Fraction(mid_n, r_den)
        if 2 * r_try * r_try <= (Fraction(1, 2) - g) ** 2 and e0.check_rpp_s0_tang_q(n, j, g, r_try, w_lo, w_hi):
            lo_n = mid_n
        else:
            hi_n = mid_n - 1
    r_s0_n = lo_n
    if s_cap == 0:
        r_q = Fraction(r_s0_n, r_den)
        assert check_rpp_coloop_tang_level_bounded_q(n, j, s_max, s_cut_max, r_q, w_lo, w_hi, wf_cut, [])
        return r_q, []

    def try_r(r_num: int, max_cells: int = 24) -> Optional[List[Tuple[Any, Any]]]:
        r_q = Fraction(r_num, r_den)
        if not (2 * r_q * r_q <= (Fraction(1, 2) - g) ** 2 and e0.check_rpp_s0_tang_q(n, j, g, r_q, w_lo, w_hi)):
            return None
        rows: List[Tuple[Any, Any]] = []
        half = Fraction(1, 2)
        for s in range(1, s_cap + 1):
            wf_floor = wf_cut if s <= s_cut_max else Fraction(0, 1)
            k_f = n - s
            wf_min_a = max(max(half, wf_floor), w_lo - Fraction(s, 2))
            wf_max_a = min(Fraction(k_f, 2), w_hi)
            wf_min_b = max(wf_floor, w_lo - Fraction(s, 2))
            wf_max_b = min(Fraction(k_f, 2), w_hi - half)
            ca = e0._synthesize_wf_partition(n, j, s, g, r_q, w_hi, True, wf_min_a, wf_max_a, max_cells=max_cells)
            if ca is None:
                return None
            cb = e0._synthesize_wf_partition(n, j, s, g, r_q, w_hi, False, wf_min_b, wf_max_b, max_cells=max_cells)
            if cb is None:
                return None
            rows.append((ca, cb))
        return rows

    for back in (0, 1):
        cand = max(1, r_s0_n - back)
        rows = try_r(cand, max_cells=10 if back == 0 else 18)
        if rows is not None:
            r_q = Fraction(cand, r_den)
            assert check_rpp_coloop_tang_level_bounded_q(n, j, s_max, s_cut_max, r_q, w_lo, w_hi, wf_cut, rows)
            return r_q, rows

    lo_n, hi_n = 1, r_s0_n - 1
    best_rows: Optional[List[Tuple[Any, Any]]] = None
    best_n = 1
    while lo_n <= hi_n:
        mid_n = (lo_n + hi_n) // 2
        rows = try_r(mid_n, max_cells=28)
        if rows is not None:
            best_n = mid_n
            best_rows = rows
            lo_n = mid_n + 1
        else:
            hi_n = mid_n - 1
    assert best_rows is not None, f"Bounded R++ failed for n={n}, j={j}, sMax={s_max}, [{w_lo}, {w_hi}]"
    r_q = Fraction(best_n, r_den)
    assert check_rpp_coloop_tang_level_bounded_q(n, j, s_max, s_cut_max, r_q, w_lo, w_hi, wf_cut, best_rows)
    return r_q, best_rows


def build_stage_row(
    mode: str, n: int, r: int, d_cell: int, x_q: Fraction, fs: List[Fraction],
    b_cap: Optional[Fraction] = None,
) -> Dict[str, Any]:
    """Build exact `QuarticStageRow` (`{B_stage, row}`) passing `mode.checkCellRow`."""
    m = n - 1 - r
    fs_f = [float(v) for v in fs]
    raw = [int(math.floor(v * HKZ3_SCALE)) for v in fs_f]
    for j in range(m):
        while Fraction(raw[j], HKZ3_SCALE) > fs[j]:
            raw[j] -= 1
    cands: List[List[int]] = [raw]
    for rho in (1.0, 0.98, 0.95, 0.90, 0.85, 0.793):
        g = e0.pav_geom_rho_f64(fs_f, rho)
        gn = [min(raw[j], int(math.floor(g[j] * HKZ3_SCALE))) for j in range(m)]
        for j in range(m - 2, -1, -1):
            if gn[j] >= gn[j + 1]:
                gn[j] = max(1, gn[j + 1] - 1)
        cands.append(gn)

    best_fs_nat: Optional[List[int]] = None
    best_ps_nat: Optional[List[int]] = None
    for cand in cands:
        ps_list = e0.compute_vor2d_ps_nat(cand) if mode == "vor2D" else compute_hkz3_ps_nat(cand)
        if ps_list is not None:
            if best_ps_nat is None or ps_list[-1] > best_ps_nat[-1]:
                best_fs_nat = cand
                best_ps_nat = ps_list
    assert best_fs_nat is not None and best_ps_nat is not None, f"Pooling failed mode={mode} r={r} m={m}"
    p_last = Fraction(best_ps_nat[m - 1], HKZ3_SCALE ** m)
    ratio = x_q / (4 * (n ** 2) * p_last)
    b_prime, cert = e0.build_rat_log_cert_for_ratio(n, ratio)
    # If b_cap is given and b_prime slightly exceeds b_cap due to rounding eps, try tighter b_prime <= b_cap
    if b_cap is not None and b_prime > b_cap:
        exact_b = 0.5 * n * e0.frac_log(ratio)
        if exact_b < float(b_cap) - 1e-6:
            two_b = 2 * b_cap
            m_int = int(math.floor(two_b))
            r_rem = two_b - m_int
            for t_terms in (18, 22, 26):
                if e0.check_rat_log_cert(n, ratio, b_cap, m_int, t_terms, r_rem):
                    b_prime = b_cap
                    cert = (m_int, t_terms, r_rem)
                    break
    row = {
        "r": r, "m": m, "dCell": d_cell, "X": x_q,
        "Fs": list(fs), "FsNat": best_fs_nat, "PsNat": best_ps_nat,
        "B'": b_prime, "cert": cert,
    }
    assert check_cell_row_mode(mode, n, b_prime, row)
    return {"B_stage": b_prime, "row": row}


# ==============================================================================
# 4. Exact Rational Stage-2 Witness Synthesizer (All 8 Ignition Mechanisms)
# ==============================================================================


_PDD_LOG_CERT_CACHE: Dict[
    Tuple[int, int, Tuple[Tuple[int, int], ...], int, Fraction],
    Optional[Tuple[int, int, int, int]],
] = {}
_RAT_LOG_RHS_CACHE: Dict[Tuple[int, int, Fraction], Fraction] = {}
_POW_EHI_CACHE: Dict[int, int] = {}
_POW_ELO_CACHE: Dict[int, int] = {}


def _pow_ehi_elo(m_c: int) -> Tuple[int, int]:
    ehi = _POW_EHI_CACHE.get(m_c)
    if ehi is None:
        ehi = 13591409143 ** m_c
        elo = 5000000000 ** m_c
        _POW_EHI_CACHE[m_c] = ehi
        _POW_ELO_CACHE[m_c] = elo
        return ehi, elo
    return ehi, _POW_ELO_CACHE[m_c]


def _fast_check_pdd_log_cert_q(
    k: int, n_q: int, facs: Sequence[Tuple[int, int]],
    g_val: int, b_thresh: Fraction, m_c: int, k_c: int, c_c: int, d_c: int,
) -> bool:
    """Exact cached mirror of `checkPddLogCertQ` (100x faster via cached `13591409143^m_c`)."""
    pdd_n = (g_val ** (k - 1)) * n_q * e0.pdd_bonus_list(facs, k)
    if not (k >= 2 and g_val >= 1 and d_c >= 1 and pdd_n >= 1):
        return False
    if b_thresh + Fraction(k_c * c_c, d_c) > m_c:
        return False
    ehi, elo = _pow_ehi_elo(m_c)
    return ehi * (d_c ** k_c) < pdd_n * elo * ((c_c + d_c) ** k_c)


def _fast_synthesize_log_gt_cert(b_thresh: Fraction, n_val: int) -> Optional[Tuple[int, int, int, int]]:
    """Fast exact synthesizer for `(m_c, k_c, c_c, d_c)` using cached `(13591409143^m, 5000000000^m)`."""
    log_n = math.log(n_val)
    b_f = float(b_thresh)
    if log_n <= b_f + 1e-7:
        return None
    m_ceil = int(math.ceil(b_thresh))
    if m_ceil < log_n - 1e-5:
        ehi, elo = _pow_ehi_elo(m_ceil)
        if ehi < n_val * elo:
            return (m_ceil, 0, 0, 1)
    # Fractional cushion: B + k_c * c_c / d_c <= m_c with small k_c <= 8
    m_c = int(math.floor(b_thresh)) + 1
    rem = Fraction(m_c, 1) - b_thresh
    if rem <= 0:
        m_c += 1
        rem = Fraction(m_c, 1) - b_thresh
    ehi, elo = _pow_ehi_elo(m_c)
    gap = max(log_n - b_f, 1e-6)
    rem_f = float(rem)
    k_need = max(1, int(math.ceil((rem_f * rem_f) / gap)))
    k_cands: List[int] = []
    for kc in (1, 2, 4, 8, 16, k_need, 2 * k_need, 4 * k_need):
        if kc not in k_cands and kc <= 4096:
            k_cands.append(kc)
    for k_c in k_cands:
        target = rem / k_c
        for d_c in (10, 50, 200, 1000, 10000):
            c_c = int(math.floor(target * d_c))
            if c_c <= 0:
                continue
            if b_thresh + Fraction(k_c * c_c, d_c) <= m_c:
                if ehi * (d_c ** k_c) < n_val * elo * ((c_c + d_c) ** k_c):
                    return (m_c, k_c, c_c, d_c)
    return None


def _fast_check_rat_log_cert_1(x_u: Fraction, b_q: Fraction, m_int: int, t_terms: int, r_rem: Fraction) -> bool:
    """Exact cached equivalent of `e0.check_rat_log_cert(1, x_u, b_q, m_int, t_terms, r_rem)`."""
    if x_u <= 0 or m_int < 0 or t_terms < 1 or r_rem < 0 or r_rem > 1:
        return False
    if Fraction(m_int, 1) + r_rem > 2 * b_q:
        return False
    key = (m_int, t_terms, r_rem)
    rhs = _RAT_LOG_RHS_CACHE.get(key)
    if rhs is None:
        e_lo = Fraction(2718281828, 1000000000)
        s_val = Fraction(1, 1)
        term = Fraction(1, 1)
        for k_i in range(1, t_terms):
            term = term * r_rem / k_i
            s_val += term
        rhs = (e_lo ** m_int) * s_val
        _RAT_LOG_RHS_CACHE[key] = rhs
    return x_u < rhs


def synthesize_fast_pdd_log_cert(
    k: int, n_q: int, facs: Sequence[Tuple[int, int]], g_val: int, b0: Fraction,
) -> Optional[Tuple[int, int, int, int]]:
    """Synthesize `(m_c, k_c, c_c, d_c)` passing `checkPddLogCertQ`; prefers `k_c = 0` when feasible."""
    ckey = (k, n_q, tuple(facs), g_val, b0)
    if ckey in _PDD_LOG_CERT_CACHE:
        return _PDD_LOG_CERT_CACHE[ckey]
    pdd_n = (g_val ** (k - 1)) * n_q * e0.pdd_bonus_list(facs, k)
    res = _fast_synthesize_log_gt_cert(b0, pdd_n)
    if res is not None and _fast_check_pdd_log_cert_q(k, n_q, facs, g_val, b0, *res):
        _PDD_LOG_CERT_CACHE[ckey] = res
        return res
    _PDD_LOG_CERT_CACHE[ckey] = None
    return None


def _smallest_valid_gp(k: int, n_q: int, facs: Sequence[Tuple[int, int]], b0: Fraction) -> int:
    bonus = e0.pdd_bonus_list(facs, k)
    log_base = math.log(n_q) + math.log(bonus)
    b0_f = float(b0)
    if b0_f + 0.01 <= log_base:
        return 2
    ea = (b0_f + 0.02 - log_base) / (k - 1)
    if ea > 68.0:
        return 10 ** 30
    gp = max(2, int(math.ceil(math.exp(ea))))
    while (k - 1) * math.log(gp) + log_base <= b0_f + 0.005:
        gp += 1
    return gp


_ORIG_MIN_CERT = e0.synthesize_lagrange_min_cert
_ORIG_MOUT_CERT = e0.synthesize_lagrange_mout_cert
_MIN_CERT_CACHE: Dict[Tuple[Fraction, int], Dict[str, Any]] = {}
_MOUT_CERT_CACHE: Dict[Tuple[int, Fraction, int], Dict[str, Any]] = {}


def _cached_min_cert(mu: Fraction, t_den: int = 256) -> Dict[str, Any]:
    mu_f = float(mu)
    if mu_f <= 1e5:
        eff_den = 128
    elif mu_f <= 1e8:
        eff_den = 256
    else:
        eff_den = 10 ** max(3, int(math.ceil(math.log10(max(1.0, mu_f)) / 8.0)) + 2)
    key = (mu, eff_den)
    res = _MIN_CERT_CACHE.get(key)
    if res is None:
        if mu == 0 or mu_f * float(e0.hi_quartic_q(Fraction(1, 1))) <= 8.0:
            t_l, t_r = Fraction(1, 1), Fraction(1, 1)
        else:
            lo, hi = 1e-12, 1.0
            for _ in range(55):
                mid = 0.5 * (lo + hi)
                if mu_f * (mid ** 8) * (8.0 + 7.0 * mid) / ((1.0 + mid) ** 2) <= 8.0:
                    lo = mid
                else:
                    hi = mid
            t_l = max(Fraction(1, eff_den), e0.rat_floor(lo, eff_den))
            while mu * e0.hi_quartic_q(t_l) > 8:
                t_l = max(Fraction(1, eff_den), t_l - Fraction(1, eff_den))
            t_r = min(Fraction(1, 1), e0.rat_ceil(hi, eff_den))
            while t_r < 1 and mu * e0.hi_quartic_q(t_r) < 8:
                t_r = min(Fraction(1, 1), t_r + Fraction(1, eff_den))
        arg = mu * e0.rpp_w_quartic_tq(t_l)
        k_exp = 1 if arg == 0 else (2 if float(arg) <= 0.6 else (4 if float(arg) <= 1.5 else (8 if float(arg) <= 3.5 else 12)))
        exact_b = (t_r ** 8) / e0.taylor_exp_lo_q(k_exp, arg)
        bound = Fraction(1, 1) if exact_b == 1 else e0.simplest_rat_in(exact_b, exact_b * Fraction(1005, 1000))
        res = {"mu": mu, "tL": t_l, "tR": t_r, "kExp": k_exp, "bound": bound}
        assert e0.check_lagrange_min_cert(res)
        _MIN_CERT_CACHE[key] = res
    return res


def _cached_mout_cert(n: int, mu: Fraction, t_den: int = 256) -> Dict[str, Any]:
    mu_f = float(mu)
    if mu_f <= 1e5:
        eff_den = 128
    elif mu_f <= 1e8:
        eff_den = 256
    else:
        eff_den = 10 ** max(3, int(math.ceil(math.log10(max(1.0, mu_f)) / 8.0)) + 2)
    key = (n, mu, eff_den)
    res = _MOUT_CERT_CACHE.get(key)
    if res is None:
        if (n - 8) + mu_f * 7.5 <= 8.0:
            t_l, t_r = Fraction(1, 1), Fraction(1, 1)
        else:
            lo, hi = 1e-12, 1.0
            for _ in range(55):
                mid = 0.5 * (lo + hi)
                if (n - 8) * mid + mu_f * (mid ** 8) * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0:
                    lo = mid
                else:
                    hi = mid
            t_l = max(Fraction(1, eff_den), e0.rat_floor(lo, eff_den))
            while (n - 8) * t_l + mu * e0.h_out_quartic_q(t_l) > 8:
                t_l = max(Fraction(1, eff_den), t_l - Fraction(1, eff_den))
            t_r = min(Fraction(1, 1), e0.rat_ceil(hi, eff_den))
            while t_r < 1 and (n - 8) * t_r + mu * e0.h_out_quartic_q(t_r) < 8:
                t_r = min(Fraction(1, 1), t_r + Fraction(1, eff_den))
        arg = mu * e0.rpp_w_quartic_tq(t_l)
        k_exp = 1 if arg == 0 else (2 if float(arg) <= 0.6 else (4 if float(arg) <= 1.5 else (8 if float(arg) <= 3.5 else 12)))
        exact_b = (t_r ** 8) / (((1 + t_l) ** n) * e0.taylor_exp_lo_q(k_exp, arg))
        bound = exact_b if arg == 0 else e0.simplest_rat_in(exact_b, exact_b * Fraction(1005, 1000))
        res = {"mu": mu, "tL": t_l, "tR": t_r, "kExp": k_exp, "bound": bound}
        assert e0.check_lagrange_mout_cert(n, res)
        _MOUT_CERT_CACHE[key] = res
    return res


e0.synthesize_lagrange_min_cert = _cached_min_cert  # type: ignore[assignment]
e0.synthesize_lagrange_mout_cert = _cached_mout_cert  # type: ignore[assignment]


def _fast_synthesize_exp_div_pow(m: int, x: Fraction, w: Fraction) -> Tuple[int, Fraction]:
    """Compact `checkExpDivPowQ` witness with minimal `kExp` for fast Lean `decide +kernel`."""
    x_f = float(x)
    if x == 0:
        k_exp = 1
        exact = Fraction(1, 1) / (w ** m)
        cap = exact if exact.denominator <= 10 ** 8 else e0.simplest_rat_in(exact, exact * Fraction(1005, 1000))
        assert e0.check_exp_div_pow_q(k_exp, m, x, w, cap)
        return k_exp, cap
    if x < 0:
        k_exp = 2 if abs(x_f) <= 0.6 else (4 if abs(x_f) <= 1.5 else (8 if abs(x_f) <= 3.5 else 14))
        exact = Fraction(1, 1) / ((w ** m) * e0.taylor_exp_lo_q(k_exp, -x))
    else:
        k_exp = max(1, int(math.ceil(x_f * 1.25)))
        step = e0.taylor_exp_neg_lo_step_q(x / k_exp)
        while step <= 0:
            k_exp *= 2
            step = e0.taylor_exp_neg_lo_step_q(x / k_exp)
        exact = Fraction(1, 1) / ((w ** m) * (step ** k_exp))
    cap = e0.simplest_rat_in(exact, exact * Fraction(1005, 1000))
    assert e0.check_exp_div_pow_q(k_exp, m, x, w, cap)
    return k_exp, cap


def _snap_clean_mu(mu_f: float) -> Fraction:
    """Round `mu_f >= 0` to a compact 2-sig-digit rational for maximal cache reuse and tiny Lean terms."""
    if mu_f < 0.05:
        return Fraction(0, 1)
    if mu_f < 20.0:
        return Fraction(int(round(mu_f * 4.0)), 4)
    if mu_f < 200.0:
        return Fraction(int(round(mu_f)), 1)
    exp = int(math.floor(math.log10(mu_f))) - 1
    mant = max(1, int(round(mu_f / (10.0 ** exp))))
    return Fraction(mant * (10 ** exp), 1)


def synthesize_stage2_split_cert_fast(
    n: int, k: int, r_c: int, r_e: int, is_sharp: bool, w_lo: Fraction, w_hi: Fraction, rho_hi: Fraction,
    budget_log: Optional[float] = None,
) -> Tuple[Fraction, Dict[str, Any]]:
    """Fast exact `Stage2LagrangeSplitCert` synthesizer supporting arbitrary small `rho_hi` (`mu_C` up to `10^36`)!
    When `budget_log` is given, picks the SMALLEST `(mu_c, mu_e)` (preferring `0`!) that still clears `budget_log`,
    massively shrinking `kExp` and rational denominators in Lean `decide +kernel`!"""
    e = n - k
    rho_f = float(rho_hi)
    w_lo_f, w_hi_f = float(w_lo), float(w_hi)
    lw_lo, lw_hi = math.log(w_lo_f), math.log(w_hi_f)

    def eval_m_in_out(mu_f: float) -> Tuple[float, float]:
        if mu_f <= 0.0:
            return 0.0, -n * math.log(2.0)
        # Fast Newton/bisection around analytic t_star = (1 / mu_f)^(1/8)
        t_est = min(1.0, max(1e-12, (1.0 / mu_f) ** 0.125))
        lo_i, hi_i = max(1e-12, t_est * 0.5), min(1.0, t_est * 2.0)
        if mu_f * (1.0 ** 8) * 15.0 / 4.0 <= 8.0:
            t_in = 1.0
        else:
            for _ in range(18):
                mid = 0.5 * (lo_i + hi_i)
                if mu_f * (mid ** 8) * (8.0 + 7.0 * mid) / ((1.0 + mid) ** 2) <= 8.0:
                    lo_i = mid
                else:
                    hi_i = mid
            t_in = 0.5 * (lo_i + hi_i)
        lm_in = 8.0 * math.log(t_in) - mu_f * (t_in ** 8) / (1.0 + t_in)

        if (n - 8) + mu_f * 7.5 <= 8.0:
            t_out = 1.0
        else:
            lo_o, hi_o = 1e-12, min(1.0, t_in)
            for _ in range(22):
                mid = 0.5 * (lo_o + hi_o)
                if (n - 8) * mid + mu_f * (mid ** 8) * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0:
                    lo_o = mid
                else:
                    hi_o = mid
            t_out = 0.5 * (lo_o + hi_o)
        lm_out = 8.0 * math.log(t_out) - n * math.log(1.0 + t_out) - mu_f * (t_out ** 8) / (1.0 + t_out)
        return lm_in, lm_out

    def eval_c(mu_f: float) -> float:
        lmi, lmo = eval_m_in_out(mu_f)
        end_c = max(mu_f * rho_f * w_lo_f - k * lw_lo, mu_f * rho_f * w_hi_f - k * lw_hi)
        return end_c + r_c * lmi + (k - r_c) * lmo

    beta = Fraction(1, 2) if is_sharp else Fraction(0, 1)
    beta_f = float(beta)
    n_log2 = n * math.log(2.0)

    def eval_e(mu_f: float) -> float:
        lmi, lmo = eval_m_in_out(mu_f)
        end_e = max(mu_f * (w_lo_f - beta_f) - e * lw_lo, mu_f * (w_hi_f - beta_f) - e * lw_hi)
        if is_sharp:
            vals = []
            if r_e >= 1:
                vals.append(end_e + (r_e - 1) * lmi + (e - r_e) * lmo)
            if r_e <= e - 1:
                vals.append(-n_log2 + end_e + r_e * lmi + (e - 1 - r_e) * lmo)
            return max(vals)
        return end_e + r_e * lmi + (e - r_e) * lmo

    # Analytic optimum: mu_C * rho * W_mid ~ k! Scan tight neighborhood around analytic optimum!
    mu_opt_c = k / max(rho_f * 0.5 * (w_lo_f + w_hi_f), 1e-36)
    c_cands = [0.0] + [mu_opt_c * m_fac for m_fac in (0.04, 0.10, 0.22, 0.45, 0.70, 0.90, 1.0, 1.25, 1.6, 2.2, 3.2)]
    c_cands = [c for c in c_cands if c <= 1e36]
    e_cands = [0.0, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0, 128.0, 256.0]

    chosen_mc: Optional[float] = None
    chosen_me: Optional[float] = None
    if budget_log is not None:
        # Fast path 1: both mu_c = 0 and mu_e = 0! (Zero Taylor, ~100x faster in Lean kernel!)
        vc0 = eval_c(0.0)
        ve0 = eval_e(0.0)
        if vc0 + ve0 <= budget_log:
            chosen_mc, chosen_me = 0.0, 0.0
        else:
            # Fast path 2: mu_e = 0 and smallest mu_c that clears budget_log!
            for mc in c_cands:
                if eval_c(mc) + ve0 <= budget_log:
                    chosen_mc, chosen_me = mc, 0.0
                    break
            if chosen_mc is None:
                # Fast path 3: smallest mu_e (with best_mu_c), then shrink mu_c!
                best_mc_tmp = min(c_cands, key=eval_c)
                vc_best = eval_c(best_mc_tmp)
                for me in e_cands:
                    ve = eval_e(me)
                    if vc_best + ve <= budget_log:
                        chosen_me = me
                        for mc in c_cands:
                            if eval_c(mc) + ve <= budget_log:
                                chosen_mc = mc
                                break
                        if chosen_mc is None:
                            chosen_mc = best_mc_tmp
                        break

    if chosen_mc is None or chosen_me is None:
        best_mu_c = min(c_cands, key=eval_c)
        best_mu_e = min(e_cands, key=eval_e)
        if best_mu_e > 0.0:
            best_mu_e = min([best_mu_e * fac for fac in (0.65, 0.8, 1.0, 1.25, 1.55)], key=eval_e)
        chosen_mc, chosen_me = best_mu_c, best_mu_e

    mu_c = _snap_clean_mu(chosen_mc)
    mu_e = _snap_clean_mu(chosen_me)

    min_c = _cached_min_cert(mu_c)
    mout_c = _cached_mout_cert(n, mu_c)
    k_lo_c, cap_lo_c = _fast_synthesize_exp_div_pow(k, mu_c * rho_hi * w_lo, w_lo)
    k_hi_c, cap_hi_c = _fast_synthesize_exp_div_pow(k, mu_c * rho_hi * w_hi, w_hi)
    end_c = {"kLo": k_lo_c, "kHi": k_hi_c, "bound": max(cap_lo_c, cap_hi_c)}

    min_e = _cached_min_cert(mu_e)
    mout_e = _cached_mout_cert(n, mu_e)
    k_lo_e, cap_lo_e = _fast_synthesize_exp_div_pow(e, mu_e * (w_lo - beta), w_lo)
    k_hi_e, cap_hi_e = _fast_synthesize_exp_div_pow(e, mu_e * (w_hi - beta), w_hi)
    end_e = {"kLo": k_lo_e, "kHi": k_hi_e, "bound": max(cap_lo_e, cap_hi_e)}

    c_val = end_c["bound"] * (min_c["bound"] ** r_c) * (mout_c["bound"] ** (k - r_c))
    if is_sharp:
        e_val = Fraction(0, 1)
        if r_e >= 1:
            v1 = end_e["bound"] * (min_e["bound"] ** (r_e - 1)) * (mout_e["bound"] ** (e - r_e))
            if v1 > e_val:
                e_val = v1
        if r_e <= e - 1:
            v2 = Fraction(1, 2 ** n) * end_e["bound"] * (min_e["bound"] ** r_e) * (mout_e["bound"] ** (e - 1 - r_e))
            if v2 > e_val:
                e_val = v2
    else:
        e_val = end_e["bound"] * (min_e["bound"] ** r_e) * (mout_e["bound"] ** (e - r_e))

    scert = {
        "rC": r_c, "rE": r_e,
        "muC": mu_c, "minC": min_c, "moutC": mout_c, "endC": end_c,
        "muE": mu_e, "minE": min_e, "moutE": mout_e, "endE": end_e,
    }
    return c_val * e_val, scert


def synthesize_stage2_dmax_eta_row(
    n: int, k: int, r: int, j: int, d_max: int,
    w_lo: Fraction, w_hi: Fraction, fj: Fraction, eta_sq: Fraction,
    lam_hi: Fraction, b_lower: Fraction, m_grid: int,
) -> Optional[Dict[str, Any]]:
    th2 = e0.th2_quartic_w(m_grid, j, w_hi, fj, eta_sq)
    rho_hi = Fraction(d_max * d_max, 1) * th2
    if rho_hi >= 1:
        return None
    # Fast float pre-filter before expensive rational split synthesis
    lg_f = ps.stage2_lagrange_log_f(n, k, r, float(w_lo), float(w_hi), float(rho_hi))
    if 0.5 * (lg_f + n * e0.frac_log(lam_hi)) >= float(b_lower) - 0.005:
        return None
    is_sharp = rho_hi < Fraction(1, 1) / (2 * w_hi)
    rc_min = max(0, r - (n - k))
    rc_max = min(r, k)
    budget_log = 2.0 * float(b_lower) - n * e0.frac_log(lam_hi) - 0.65
    split_certs: List[Dict[str, Any]] = []
    max_lag = Fraction(0, 1)
    for r_c in range(rc_min, rc_max + 1):
        r_e = r - r_c
        bound_s, scert = synthesize_stage2_split_cert_fast(
            n, k, r_c, r_e, is_sharp, w_lo, w_hi, rho_hi, budget_log=budget_log
        )
        # If relaxed budget overshot due to Taylor/snap cushion, re-synthesize at exact optimum!
        if 0.5 * (e0.frac_log(bound_s) + n * e0.frac_log(lam_hi)) >= float(b_lower) - 0.004:
            bound_s, scert = synthesize_stage2_split_cert_fast(
                n, k, r_c, r_e, is_sharp, w_lo, w_hi, rho_hi, budget_log=None
            )
            if 0.5 * (e0.frac_log(bound_s) + n * e0.frac_log(lam_hi)) >= float(b_lower) - 1e-4:
                return None
        split_certs.append(scert)
        if bound_s > max_lag:
            max_lag = bound_s
    lag_bound = e0.simplest_rat_in(max_lag, max_lag * Fraction(1005, 1000))
    lam_q = e0.simplest_rat_in(lam_hi, lam_hi * Fraction(1001, 1000))
    x_u = lag_bound * (lam_q ** n)
    b_log = 0.5 * e0.frac_log(x_u)
    if b_log >= float(b_lower) - 1e-4:
        return None
    two_b = 2 * b_lower
    m_int = int(math.floor(two_b))
    r_rem = two_b - m_int
    u_cert: Optional[Tuple[int, int, Fraction]] = None
    # Prefer zero-Taylor `(m_int, 1, 0)` first for ultra-fast Lean kernel reduction!
    if _fast_check_rat_log_cert_1(x_u, b_lower, m_int, 1, Fraction(0, 1)):
        u_cert = (m_int, 1, Fraction(0, 1))
    else:
        for t_terms in (4, 10, 18, 24):
            if _fast_check_rat_log_cert_1(x_u, b_lower, m_int, t_terms, r_rem):
                u_cert = (m_int, t_terms, r_rem)
                break
    if u_cert is None:
        return None
    if not check_stage2_lagrange_splits_q(n, k, r, w_lo, w_hi, rho_hi, is_sharp, lag_bound, split_certs):
        return None
    return {
        "lagBound": lag_bound, "isSharp": is_sharp, "splitCerts": split_certs,
        "lamHi": lam_q, "uCert": u_cert,
    }


EXT_DMAX_20: List[int] = [1, 1, 2, 4, 8, 24, 72, 1440, 46080]


def synthesize_stage2_witness(
    mode: str, n: int, k: int, r: int, m: int, j: int, d_cell: int, p_prev_nat: int,
    w_lo: Fraction, w_hi: Fraction, fj: Fraction, b0: Fraction, b_lower: Fraction,
    n_q: int, facs: Sequence[Tuple[int, int]], allow_pdd_ladder: bool = False,
    dmax_override: Optional[Sequence[int]] = None,
) -> Optional[Dict[str, Any]]:
    """Synthesize the lightest valid `QuarticStage2WitnessIgnition` for `(j, k)`."""
    if check_t3w_fj_closed_q(n, k, fj):
        return None  # Automatic T3w closure; no witness needed!
    eta_sq = eta_for_mode(mode, j)
    dmax_tab = dmax_override if dmax_override is not None else e0.SUBSET_DMAX_TABLE[n]
    e = n - k
    has_dmax = e < len(dmax_tab)
    d_max = dmax_tab[e] if has_dmax else 0

    # 1. wComplDmax (cheapest possible witness!)
    if has_dmax:
        for m_th2 in (16, 64, 256):
            if check_stage2_wcompl_eta_q(n, k, j, m_th2, d_max, w_lo, w_hi, fj, eta_sq):
                return {"kind": "wComplDmax", "M": m_th2}

    # 2. rhoT3wDmax
    if has_dmax:
        for m_th2 in (16, 64, 256):
            if check_stage2_rho_t3w_eta_q(n, k, j, m_th2, d_max, w_hi, fj, eta_sq):
                return {"kind": "rhoT3wDmax", "M": m_th2}

    # Compute PDD cutoff Gp
    gp = _smallest_valid_gp(k, n_q, facs, b0)
    # Fast float log(rho_p) check before expensive exact rational arithmetic
    th2_approx = ps.q_prod_cap_w_quartic_f(256, float(w_hi), j) * ((float(fj) / j) ** j) / float(eta_sq)
    gp_feasible = gp < 10 ** 29 and th2_approx > 0.0 and (2.0 * math.log(max(1, gp - 1)) + math.log(th2_approx) < 0.05)

    # 3. wComplPdd
    if gp_feasible:
        for m_th2 in (16, 64, 256):
            if check_stage2_wcompl_eta_q(n, k, j, m_th2, gp - 1, w_lo, w_hi, fj, eta_sq):
                pdd_c = synthesize_fast_pdd_log_cert(k, n_q, facs, gp, b0)
                if pdd_c is not None:
                    return {"kind": "wComplPdd", "M": m_th2, "Gp": gp, "pdd": pdd_c}

    # 4. rhoT3wPdd
    if gp_feasible:
        for m_th2 in (16, 64, 256):
            if check_stage2_rho_t3w_eta_q(n, k, j, m_th2, gp - 1, w_hi, fj, eta_sq):
                pdd_c = synthesize_fast_pdd_log_cert(k, n_q, facs, gp, b0)
                if pdd_c is not None:
                    return {"kind": "rhoT3wPdd", "M": m_th2, "Gp": gp, "pdd": pdd_c}

    # Compute exact denominator-free lamHi lower bound: d_cell * (HKZ3_SCALE^m) / p_prev_nat
    lam_exact = Fraction(d_cell * (HKZ3_SCALE ** m), p_prev_nat)
    lam_log_f = e0.frac_log(lam_exact)
    w_lo_f, w_hi_f = float(w_lo), float(w_hi)
    fj_div_j_pow = (float(fj) / j) ** j
    eta_sq_f = float(eta_sq)
    b_lo_f = float(b_lower)

    # 5. Lagrange Dmax (fast float pick of smallest M_grid that clears margin before exact synthesis!)
    if has_dmax:
        for m_th2 in (8, 16, 64, 256):
            th2_f = ps.q_prod_cap_w_quartic_f(m_th2, w_hi_f, j) * fj_div_j_pow / eta_sq_f
            rho_f = (d_max * d_max) * th2_f
            if rho_f >= 0.999:
                continue
            lg_f = ps.stage2_lagrange_log_f(n, k, r, w_lo_f, w_hi_f, rho_f)
            need_m = 0.06 if m_th2 < 256 else 0.005
            if 0.5 * (lg_f + n * lam_log_f) >= b_lo_f - need_m:
                continue
            row = synthesize_stage2_dmax_eta_row(
                n, k, r, j, d_max, w_lo, w_hi, fj, eta_sq, lam_exact, b_lower, m_th2
            )
            if row is not None:
                return {"kind": "dmax", "M": m_th2, "row": row}

    # 6. Lagrange Pdd (fast float pick of smallest M_grid that clears margin before exact synthesis!)
    if gp_feasible:
        gm1_sq = (gp - 1) * (gp - 1)
        for m_th2 in (8, 16, 64, 256):
            th2_f = ps.q_prod_cap_w_quartic_f(m_th2, w_hi_f, j) * fj_div_j_pow / eta_sq_f
            rho_f = gm1_sq * th2_f
            if rho_f >= 0.999:
                continue
            lg_f = ps.stage2_lagrange_log_f(n, k, r, w_lo_f, w_hi_f, rho_f)
            need_m = 0.06 if m_th2 < 256 else 0.005
            if 0.5 * (lg_f + n * lam_log_f) >= b_lo_f - need_m:
                continue
            row = synthesize_stage2_dmax_eta_row(
                n, k, r, j, gp - 1, w_lo, w_hi, fj, eta_sq, lam_exact, b_lower, m_th2
            )
            if row is not None:
                pdd_c = synthesize_fast_pdd_log_cert(k, n_q, facs, gp, b0)
                if pdd_c is not None:
                    return {"kind": "pdd", "M": m_th2, "Gp": gp, "pdd": pdd_c, "row": row}

    # 7. PddLadder fallback (only when explicitly enabled; log-space float binary-search accelerated!)
    g_top = min(gp, d_max + 1) if has_dmax else gp
    if allow_pdd_ladder and 3 <= g_top <= 10 ** 28:
        use_dmax_top = has_dmax and g_top == d_max + 1
        top_pdd = None if use_dmax_top else synthesize_fast_pdd_log_cert(k, n_q, facs, g_top, b0)
        if use_dmax_top or top_pdd is not None:
            bonus = e0.pdd_bonus_list(facs, k)
            log_base_pdd = math.log(n_q) + math.log(bonus)
            for m_th2 in (64, 256):
                th2_f = ps.q_prod_cap_w_quartic_f(m_th2, w_hi_f, j) * fj_div_j_pow / eta_sq_f
                if th2_f <= 0.0 or 2.0 * math.log(g_top - 1) + math.log(th2_f) >= -0.001:
                    continue
                th2 = e0.th2_quartic_w(m_th2, j, w_hi, fj, eta_sq)
                if Fraction((g_top - 1) ** 2, 1) * th2 >= 1:
                    continue
                log_th2_f = math.log(th2_f)
                rho_top_f = math.exp(2.0 * math.log(g_top - 1) + log_th2_f)
                buckets: List[Dict[str, Any]] = []
                cur = 1
                ok_lad = True
                while cur < g_top and len(buckets) < 12:
                    if cur == 1:
                        b_lo_q = b_lower
                        pdd_b = (0, 0, 0, 1)
                    else:
                        log_cur = (k - 1) * math.log(cur) + log_base_pdd
                        b_lo_q = e0.rat_floor(log_cur - 0.05, 100)
                        pdd_c = synthesize_fast_pdd_log_cert(k, n_q, facs, cur, b_lo_q)
                        if pdd_c is None:
                            ok_lad = False
                            break
                        pdd_b = pdd_c
                    b_lo_cur_f = float(b_lo_q)
                    # Fast log-space float binary search for largest d_hi in [cur, g_top - 1]!
                    lg_top = ps.stage2_lagrange_log_f(n, k, r, w_lo_f, w_hi_f, rho_top_f)
                    if 0.5 * (lg_top + n * lam_log_f) < b_lo_cur_f - 0.03:
                        d_est = g_top - 1
                    else:
                        lo_l, hi_l = math.log(cur), math.log(g_top - 1)
                        d_est = 0
                        rho_cur = math.exp(2.0 * lo_l + log_th2_f)
                        if rho_cur < 0.999 and 0.5 * (ps.stage2_lagrange_log_f(n, k, r, w_lo_f, w_hi_f, rho_cur) + n * lam_log_f) < b_lo_cur_f - 0.04:
                            d_est = cur
                            for _ in range(18):
                                mid_l = 0.5 * (lo_l + hi_l)
                                mid_d = max(cur, min(g_top - 1, int(math.exp(mid_l))))
                                rho_m = math.exp(2.0 * math.log(mid_d) + log_th2_f)
                                if rho_m < 0.999 and 0.5 * (ps.stage2_lagrange_log_f(n, k, r, w_lo_f, w_hi_f, rho_m) + n * lam_log_f) < b_lo_cur_f - 0.04:
                                    d_est = mid_d
                                    lo_l = mid_l
                                else:
                                    hi_l = mid_l
                    if d_est < cur:
                        ok_lad = False
                        break
                    # Exact rational verification at d_est (with small backoff if rational cushion tightened)
                    best_d: Optional[Tuple[int, Dict[str, Any]]] = None
                    for mult in (1.0, 0.96, 0.90, 0.80):
                        d_try = max(cur, int(d_est * mult)) if d_est > cur else cur
                        row_t = synthesize_stage2_dmax_eta_row(
                            n, k, r, j, d_try, w_lo, w_hi, fj, eta_sq, lam_exact, b_lo_q, m_th2
                        )
                        if row_t is not None:
                            best_d = (d_try, row_t)
                            break
                        if d_try == cur:
                            break
                    if best_d is None:
                        ok_lad = False
                        break
                    d_hi_val, d_row = best_d
                    buckets.append({
                        "dLo": cur, "dHi": d_hi_val, "bLower": b_lo_q,
                        "pdd": pdd_b, "row": d_row,
                    })
                    cur = d_hi_val + 1
                if ok_lad and buckets and cur >= g_top:
                    return {"kind": "pddLadder", "M": m_th2, "gTop": g_top, "topPdd": top_pdd, "buckets": buckets}
    return None


# ==============================================================================
# 5. Cell-Chain Rational Synthesizer & Full Exact Mirror Verifier
# ==============================================================================


def _fast_s2_check_jk_float(
    n: int, j: int, kk: int, w_lo_f: float, w_hi_f: float,
    fv: float, eta_sq_f: float, b_pdd_f: float, b_lower_f: float,
    log_nq_f: float, pdd_losses: Dict[int, float], dmax_tab: Sequence[int],
    r: int, ll_cur_f: float, margin_pad: float = 0.08,
    allow_pdd_ladder: bool = False,
) -> bool:
    gap_k = 1.0 / (kk + 1) - 1.0 / (n + 1)
    gap_k_sq = gap_k * gap_k
    if 0.5 * fv <= gap_k_sq + 1e-15:
        return True
    qpc = ps.q_prod_cap_w_quartic_f(256, w_hi_f, j)
    th2 = qpc * ((fv / j) ** j) / eta_sq_f
    e = n - kk
    has_dmax = e < len(dmax_tab)
    d_max = dmax_tab[e] if has_dmax else 0
    if has_dmax:
        if (1.0 - (d_max * d_max) * th2) * w_lo_f > 0.5 * e + 1e-9:
            return True
        w_c = min(0.5, (d_max * d_max) * th2 * w_hi_f)
        if ps.q_quartic_of_w_up_f64(256, w_c) * (0.25 * fv) <= gap_k_sq - 1e-12:
            return True
        rho = (d_max * d_max) * th2
        if rho < 0.999:
            lg = ps.stage2_lagrange_log_f(n, kk, r, w_lo_f, w_hi_f, rho)
            if 0.5 * (lg + n * ll_cur_f) < b_lower_f - margin_pad:
                return True
    log_neff = log_nq_f + math.log(BASE_LCM_D) - pdd_losses[kk]
    if b_pdd_f <= log_neff:
        g_p = 2
    else:
        ea = (b_pdd_f + 0.03 - log_neff) / (kk - 1)
        if ea > 68.0:
            g_p = 10 ** 30
        else:
            g_p = max(2, int(math.floor(math.exp(ea))) + 1)
    if g_p < 10 ** 29 and th2 > 0.0:
        log_rho_p = 2.0 * math.log(max(1, g_p - 1)) + math.log(th2)
        if log_rho_p < 0.0:
            rho_p = math.exp(log_rho_p)
            if (1.0 - rho_p) * w_lo_f > 0.5 * e + 1e-9:
                return True
            w_c = min(0.5, rho_p * w_hi_f)
            if ps.q_quartic_of_w_up_f64(256, w_c) * (0.25 * fv) <= gap_k_sq - 1e-12:
                return True
            if rho_p < 0.999:
                lg_p = ps.stage2_lagrange_log_f(n, kk, r, w_lo_f, w_hi_f, rho_p)
                if 0.5 * (lg_p + n * ll_cur_f) < b_lower_f - margin_pad:
                    return True
    if allow_pdd_ladder and th2 > 0.0:
        g_top = min(g_p, d_max + 1) if has_dmax else g_p
        if 3 <= g_top <= 10 ** 28:
            log_th2 = math.log(th2)
            log_rho_top = 2.0 * math.log(g_top - 1) + log_th2
            if log_rho_top < -0.001:
                rho_top = math.exp(log_rho_top)
                cur = 1
                for _ in range(12):
                    b_lo_c = b_lower_f if cur == 1 else ((kk - 1) * math.log(cur) + log_neff - 0.05)
                    if 0.5 * (ps.stage2_lagrange_log_f(n, kk, r, w_lo_f, w_hi_f, rho_top) + n * ll_cur_f) < b_lo_c - margin_pad:
                        return True
                    lo_l, hi_l = math.log(cur), math.log(g_top - 1)
                    best_d = 0
                    rho_cur = math.exp(2.0 * lo_l + log_th2)
                    if rho_cur < 0.999 and 0.5 * (ps.stage2_lagrange_log_f(n, kk, r, w_lo_f, w_hi_f, rho_cur) + n * ll_cur_f) < b_lo_c - margin_pad:
                        best_d = cur
                        for _ in range(12):
                            mid_l = 0.5 * (lo_l + hi_l)
                            mid_d = max(cur, min(g_top - 1, int(math.exp(mid_l))))
                            rho_m = math.exp(2.0 * math.log(mid_d) + log_th2)
                            if rho_m < 0.999 and 0.5 * (ps.stage2_lagrange_log_f(n, kk, r, w_lo_f, w_hi_f, rho_m) + n * ll_cur_f) < b_lo_c - margin_pad:
                                best_d = mid_d
                                lo_l = mid_l
                            else:
                                hi_l = mid_l
                    if best_d < cur:
                        return False
                    cur = best_d + 1
                    if cur >= g_top:
                        return True
    return False


def _fast_s2_check_jk_nolag_float(
    n: int, j: int, kk: int, w_lo_f: float, w_hi_f: float,
    fv: float, eta_sq_f: float, b_pdd_f: float,
    log_nq_f: float, pdd_losses: Dict[int, float], dmax_tab: Sequence[int],
) -> bool:
    """Fast check for zero-Lagrange witnesses (`T3w`, `wCompl`, `rhoT3w`) only."""
    gap_k = 1.0 / (kk + 1) - 1.0 / (n + 1)
    gap_k_sq = gap_k * gap_k
    if 0.5 * fv <= gap_k_sq + 1e-15:
        return True
    qpc = ps.q_prod_cap_w_quartic_f(256, w_hi_f, j)
    th2 = qpc * ((fv / j) ** j) / eta_sq_f
    e = n - kk
    if e < len(dmax_tab):
        d_max = dmax_tab[e]
        if (1.0 - (d_max * d_max) * th2) * w_lo_f > 0.5 * e + 1e-9:
            return True
        w_c = min(0.5, (d_max * d_max) * th2 * w_hi_f)
        if ps.q_quartic_of_w_up_f64(256, w_c) * (0.25 * fv) <= gap_k_sq - 1e-12:
            return True
    log_neff = log_nq_f + math.log(BASE_LCM_D) - pdd_losses[kk]
    if b_pdd_f <= log_neff:
        g_p = 2
    else:
        ea = (b_pdd_f + 0.03 - log_neff) / (kk - 1)
        if ea > 68.0:
            return False
        g_p = max(2, int(math.floor(math.exp(ea))) + 1)
    if th2 > 0.0:
        log_rho_p = 2.0 * math.log(max(1, g_p - 1)) + math.log(th2)
        if log_rho_p < 0.0:
            rho_p = math.exp(log_rho_p)
            if (1.0 - rho_p) * w_lo_f > 0.5 * e + 1e-9:
                return True
            w_c = min(0.5, rho_p * w_hi_f)
            if ps.q_quartic_of_w_up_f64(256, w_c) * (0.25 * fv) <= gap_k_sq - 1e-12:
                return True
    return False


def synthesize_round_steps_rational(
    mode: str, n: int, r: int, d_cell: int, s_max: int, x_q: Fraction,
    w_lo: Fraction, w_hi: Fraction,
    init_stage: Dict[str, Any], fcap_q: List[Fraction],
    rpp_idx_by_j: Dict[int, int],
    b_prior_q: Fraction, b_end_q: Fraction, b_lower_q: Fraction,
    n_q: int, facs: Sequence[Tuple[int, int]],
    pdd_losses: Dict[int, float],
    allow_pdd_ladder: bool = False,
    dmax_override: Optional[Sequence[int]] = None,
) -> Optional[List[Dict[str, Any]]]:
    """Synthesize a minimal-Lagrange verified `List QuarticStageStepIgnition` reaching `B_stage <= b_end_q`."""
    if init_stage["B_stage"] <= b_end_q:
        return []
    m = n - 1 - r
    w_lo_f, w_hi_f = float(w_lo), float(w_hi)
    log_nq_f = math.log(n_q)
    dmax_tab = dmax_override if dmax_override is not None else e0.SUBSET_DMAX_TABLE[n]
    log_d_div_h = math.log(4 * n * n) - e0.frac_log(x_q)  # = log(H_val / d_cell) -> B = 0.5*n*(-log_d_div_h - lp)
    use_vor = (mode == "vor2D")

    def est_b_from_fs(fs_list: Sequence[Fraction]) -> float:
        lp = ps.eval_pooling_log_plast([float(v) for v in fs_list], use_vor)
        return 0.5 * n * (-log_d_div_h - lp)

    def snap_clean_fj(cand_f: float, f_prev_q: Fraction, f_cap_q: Fraction) -> Fraction:
        den_f = 10 ** max(4, int(math.ceil(-math.log10(max(cand_f, 1e-12)))) + 2)
        lo_c = e0.rat_floor(cand_f * 0.992, den_f)
        hi_c = min(f_cap_q, e0.rat_floor(cand_f, den_f))
        if hi_c > max(f_prev_q, lo_c):
            return e0.simplest_rat_in(max(f_prev_q, lo_c), hi_c)
        return hi_c

    curr_stage = init_stage
    steps: List[Dict[str, Any]] = []
    for _iter in range(18):
        p_prev_nat = curr_stage["row"]["PsNat"][m - 1]
        b0_q = min(b_prior_q, curr_stage["B_stage"])
        b0_f = float(b0_q)
        b_lo_f = float(b_lower_q)
        ll_cur_f = math.log(d_cell) + m * math.log(HKZ3_SCALE) - math.log(p_prev_nat)
        f_curr = list(curr_stage["row"]["Fs"])
        prev_b_f = float(curr_stage["B_stage"])

        # PASS A: Advance all j that can move via ZERO-Lagrange witnesses (`T3w`, `wCompl`, `rhoT3w`)!
        f_a = list(f_curr)
        adv_a: List[Dict[str, Any]] = []
        moved_a = False
        for j_idx in range(m):
            j = j_idx + 1
            f_prev_q, f_cap_q = f_curr[j_idx], fcap_q[j_idx]
            if f_prev_q >= f_cap_q:
                continue
            k_max = (n - j - 1) if (s_max < j) else (n - j)
            eta_sq_f = float(eta_for_mode(mode, j))

            def float_nolag_ok(fv: float) -> bool:
                return all(
                    _fast_s2_check_jk_nolag_float(n, j, kk, w_lo_f, w_hi_f, fv, eta_sq_f, b0_f, log_nq_f, pdd_losses, dmax_tab)
                    for kk in range(2, k_max + 1)
                )

            def try_exact_nolag(fj_try: Fraction) -> Optional[List[Tuple[int, Dict[str, Any]]]]:
                s2_list: List[Tuple[int, Dict[str, Any]]] = []
                eta_sq = eta_for_mode(mode, j)
                for kk in range(2, k_max + 1):
                    if check_t3w_fj_closed_q(n, kk, fj_try):
                        continue
                    e = n - kk
                    has_d = e < len(dmax_tab)
                    dm = dmax_tab[e] if has_d else 0
                    w_found: Optional[Dict[str, Any]] = None
                    if has_d:
                        for m_th2 in (16, 64, 256):
                            if check_stage2_wcompl_eta_q(n, kk, j, m_th2, dm, w_lo, w_hi, fj_try, eta_sq):
                                w_found = {"kind": "wComplDmax", "M": m_th2}
                                break
                        if w_found is None:
                            for m_th2 in (16, 64, 256):
                                if check_stage2_rho_t3w_eta_q(n, kk, j, m_th2, dm, w_hi, fj_try, eta_sq):
                                    w_found = {"kind": "rhoT3wDmax", "M": m_th2}
                                    break
                    if w_found is None:
                        gp = _smallest_valid_gp(kk, n_q, facs, b0_q)
                        th2_a = ps.q_prod_cap_w_quartic_f(256, w_hi_f, j) * ((float(fj_try) / j) ** j) / eta_sq_f
                        if gp < 10 ** 29 and th2_a > 0.0 and (2.0 * math.log(max(1, gp - 1)) + math.log(th2_a) < 0.05):
                            for m_th2 in (16, 64, 256):
                                if check_stage2_wcompl_eta_q(n, kk, j, m_th2, gp - 1, w_lo, w_hi, fj_try, eta_sq):
                                    pdd_c = synthesize_fast_pdd_log_cert(kk, n_q, facs, gp, b0_q)
                                    if pdd_c is not None:
                                        w_found = {"kind": "wComplPdd", "M": m_th2, "Gp": gp, "pdd": pdd_c}
                                        break
                            if w_found is None:
                                for m_th2 in (16, 64, 256):
                                    if check_stage2_rho_t3w_eta_q(n, kk, j, m_th2, gp - 1, w_hi, fj_try, eta_sq):
                                        pdd_c = synthesize_fast_pdd_log_cert(kk, n_q, facs, gp, b0_q)
                                        if pdd_c is not None:
                                            w_found = {"kind": "rhoT3wPdd", "M": m_th2, "Gp": gp, "pdd": pdd_c}
                                            break
                    if w_found is None:
                        return None
                    s2_list.append((kk, w_found))
                return s2_list

            ch_fj: Optional[Fraction] = None
            ch_s2: Optional[List[Tuple[int, Dict[str, Any]]]] = None
            if float_nolag_ok(float(f_cap_q)):
                s2 = try_exact_nolag(f_cap_q)
                if s2 is not None:
                    ch_fj, ch_s2 = f_cap_q, s2
            if ch_fj is None:
                lo_f, hi_f = float(f_prev_q), float(f_cap_q)
                best_f = lo_f
                for _ in range(9):
                    mid_f = math.sqrt(lo_f * hi_f) if lo_f > 0.0 else 0.5 * (lo_f + hi_f)
                    if float_nolag_ok(mid_f):
                        best_f, lo_f = mid_f, mid_f
                    else:
                        hi_f = mid_f
                if best_f > float(f_prev_q) * 1.04:
                    for sc in (1.0, 0.98, 0.94):
                        cq = snap_clean_fj(best_f * sc, f_prev_q, f_cap_q)
                        if cq <= f_prev_q:
                            continue
                        s2 = try_exact_nolag(cq)
                        if s2 is not None:
                            ch_fj, ch_s2 = cq, s2
                            break
            if ch_fj is not None and ch_s2 is not None:
                f_a[j_idx] = ch_fj
                adv_a.append({"jIdx": j_idx, "rppIdx": rpp_idx_by_j[j], "s2Certs": ch_s2})
                moved_a = True
                if est_b_from_fs(f_a) <= float(b_end_q) - 0.03:
                    break

        if moved_a:
            b_est_a = est_b_from_fs(f_a)
            if b_est_a <= float(b_end_q) - 0.02 or (prev_b_f - b_est_a >= 0.25):
                next_stage = build_stage_row(mode, n, r, d_cell, x_q, f_a, b_cap=b_end_q)
                steps.append({"next": next_stage, "advances": adv_a})
                prev_b = curr_stage["B_stage"]
                curr_stage = next_stage
                if curr_stage["B_stage"] <= b_end_q:
                    return steps
                if float(prev_b - curr_stage["B_stage"]) >= 0.25:
                    continue

        # PASS B: Include Lagrange witnesses (cheapest j-levels first; early-stop once B_stage <= b_end_q!)
        f_next = list(f_a)
        adv_by_j: Dict[int, Dict[str, Any]] = {a["jIdx"]: a for a in adv_a}
        moved = moved_a

        # Pre-rank remaining j-levels by fewest needed Lagrange witnesses (in float) so we minimize splits!
        cand_js: List[Tuple[int, float, int, float]] = []
        for j_idx in range(m):
            j = j_idx + 1
            f_prev_q, f_cap_q = f_next[j_idx], fcap_q[j_idx]
            if f_prev_q >= f_cap_q:
                continue
            k_max = (n - j - 1) if (s_max < j) else (n - j)
            eta_sq_f = float(eta_for_mode(mode, j))

            def float_ok(fv: float) -> bool:
                for kk in range(2, k_max + 1):
                    if not _fast_s2_check_jk_float(
                        n, j, kk, w_lo_f, w_hi_f, fv, eta_sq_f, b0_f, b_lo_f,
                        log_nq_f, pdd_losses, dmax_tab, r, ll_cur_f,
                        margin_pad=0.04, allow_pdd_ladder=allow_pdd_ladder,
                    ):
                        return False
                return True

            if float_ok(float(f_cap_q)):
                target_f = float(f_cap_q)
            else:
                lo_f, hi_f = float(f_prev_q), float(f_cap_q)
                target_f = lo_f
                for _ in range(10):
                    mid_f = math.sqrt(lo_f * hi_f) if lo_f > 0.0 else 0.5 * (lo_f + hi_f)
                    if float_ok(mid_f):
                        target_f, lo_f = mid_f, mid_f
                    else:
                        hi_f = mid_f
            if target_f <= float(f_prev_q) * 1.003 and target_f < float(f_cap_q) * 0.999:
                continue
            n_lag_est = sum(
                1 for kk in range(2, k_max + 1)
                if not _fast_s2_check_jk_nolag_float(n, j, kk, w_lo_f, w_hi_f, target_f, eta_sq_f, b0_f, log_nq_f, pdd_losses, dmax_tab)
            )
            gain_est = math.log(max(target_f, 1e-18) / max(float(f_prev_q), 1e-18))
            cand_js.append((n_lag_est, -gain_est, j_idx, target_f))

        cand_js.sort()
        # Anti-thrashing: try big-progress j-levels first; if exact synthesis makes little progress,
        # continue through remaining cand_js so we never cause a false stall!
        big_js = [
            item for item in cand_js
            if item[0] == 0 or item[3] >= float(fcap_q[item[2]]) * 0.999 or item[3] >= float(f_next[item[2]]) * 1.35
        ]
        small_js = [item for item in cand_js if item not in big_js]
        ordered_js = big_js + small_js
        n_big = len(big_js)
        for idx_o, (nl, _ng, j_idx, target_f) in enumerate(ordered_js):
            if idx_o == n_big and n_big > 0 and small_js:
                b_after_big = est_b_from_fs(f_next)
                if b_after_big <= float(b_end_q) - 0.03 or (prev_b_f - b_after_big >= 10.0):
                    break
            if moved and nl >= 4 and b_prior_q > curr_stage["B_stage"]:
                drop_so_far = prev_b_f - est_b_from_fs(f_next)
                if drop_so_far >= 12.0:
                    break
            j = j_idx + 1
            f_prev_q, f_cap_q = f_curr[j_idx], fcap_q[j_idx]
            k_max = (n - j - 1) if (s_max < j) else (n - j)

            def try_exact_fj(fj_try: Fraction) -> Optional[List[Tuple[int, Dict[str, Any]]]]:
                s2_list: List[Tuple[int, Dict[str, Any]]] = []
                for kk in range(2, k_max + 1):
                    if check_t3w_fj_closed_q(n, kk, fj_try):
                        continue
                    w = synthesize_stage2_witness(
                        mode, n, kk, r, m, j, d_cell, p_prev_nat,
                        w_lo, w_hi, fj_try, b0_q, b_lower_q, n_q, facs,
                        allow_pdd_ladder=allow_pdd_ladder, dmax_override=dmax_override,
                    )
                    if w is None:
                        return None
                    s2_list.append((kk, w))
                return s2_list

            chosen_fj: Optional[Fraction] = None
            chosen_s2: Optional[List[Tuple[int, Dict[str, Any]]]] = None
            if target_f >= float(f_cap_q) * 0.999:
                s2 = try_exact_fj(f_cap_q)
                if s2 is not None:
                    chosen_fj, chosen_s2 = f_cap_q, s2
            if chosen_fj is None:
                for scale in (1.0, 0.985, 0.96, 0.92, 0.85):
                    cand_f = target_f * scale
                    if cand_f <= float(f_next[j_idx]) * 1.002:
                        break
                    cand_q = snap_clean_fj(cand_f, f_next[j_idx], f_cap_q)
                    if cand_q <= f_next[j_idx]:
                        continue
                    s2 = try_exact_fj(cand_q)
                    if s2 is not None:
                        chosen_fj, chosen_s2 = cand_q, s2
                        break
            if chosen_fj is not None and chosen_s2 is not None:
                f_next[j_idx] = chosen_fj
                adv_by_j[j_idx] = {"jIdx": j_idx, "rppIdx": rpp_idx_by_j[j], "s2Certs": chosen_s2}
                moved = True
                # Early-stop advancing further j-levels once we already cleared b_end_q!
                if est_b_from_fs(f_next) <= float(b_end_q) - 0.03:
                    break

        if not moved:
            return None
        advances = [adv_by_j[k_i] for k_i in sorted(adv_by_j.keys())]
        next_stage = build_stage_row(mode, n, r, d_cell, x_q, f_next, b_cap=b_end_q)
        steps.append({"next": next_stage, "advances": advances})
        prev_b = curr_stage["B_stage"]
        curr_stage = next_stage
        if curr_stage["B_stage"] <= b_end_q:
            return steps
        if float(prev_b - curr_stage["B_stage"]) < 0.01:
            return None
    return None


def synthesize_cell_chain(
    n: int, r: int, s_max: int, d_cell: int, hw_idx: int, h_val: Fraction,
    w_lo: Fraction, w_hi: Fraction,
    r_rad_by_j: Dict[int, Fraction], rpp_idx_by_j: Dict[int, int],
    b_scen: Fraction, b_target: Fraction,
    n_q: int, facs: Sequence[Tuple[int, int]], pdd_losses: Dict[int, float],
    max_rounds_allowed: int = 14,
    b_prior_opt: Optional[Fraction] = None,
    dmax_override: Optional[Sequence[int]] = None,
) -> Optional[Dict[str, Any]]:
    """Synthesize a complete `QuarticCellChainIgnitionCert` (`.vor2D` first, `.hkz3` fallback,
    with adaptive per-cell `rounds` if direct 1-pass doesn't ignite)."""
    m = n - 1 - r
    x_q = Fraction(4 * n * n * d_cell, 1) / h_val
    fcap_q = [4 * r_rad_by_j[j] * r_rad_by_j[j] for j in range(1, m + 1)]
    f0_q = [min(fcap_q[j - 1], stage0_fj_q(n, j)) for j in range(1, m + 1)]

    def simulate_mode_float(mode: str) -> Tuple[bool, int, Dict[str, Any]]:
        """Fast (~2ms) float feasibility & round-count check for `mode`."""
        top_stage = build_stage_row(mode, n, r, d_cell, x_q, fcap_q, b_cap=b_scen)
        if top_stage["B_stage"] > b_scen:
            return False, 999, {}
        init_stage = build_stage_row(mode, n, r, d_cell, x_q, f0_q, b_cap=b_scen)
        if init_stage["B_stage"] <= b_scen:
            return True, 0, {"init": init_stage, "trivial": True}
        w_lo_f, w_hi_f = float(w_lo), float(w_hi)
        fcap_f = [float(v) for v in fcap_q]
        f0_f = [float(v) for v in f0_q]
        log_d, log_h = math.log(d_cell), e0.frac_log(h_val)
        dmax_tab = dmax_override if dmax_override is not None else e0.SUBSET_DMAX_TABLE[n]
        log_nq_f = math.log(n_q)

        def float_round_closes(bp_f: float, b_mid_f: float, pad_m: float = 0.08, use_pl: bool = False) -> Tuple[bool, float]:
            f_cur = list(f0_f)
            lp = ps.eval_pooling_log_plast(f_cur, mode == "vor2D")
            b_cur = 0.5 * n * (log_d - log_h - lp)
            ll_cur = log_d - lp
            b_pdd = min(b_cur, bp_f)
            if b_cur <= b_mid_f:
                return True, b_cur
            for _ in range(16):
                f_nxt = list(f_cur)
                moved = False
                for j in range(1, m + 1):
                    if f_cur[j - 1] >= fcap_f[j - 1] - 1e-12:
                        continue
                    eta_sq_f = float(eta_for_mode(mode, j))
                    k_max = (n - j - 1) if (s_max < j) else (n - j)

                    def ok_f(fv: float) -> bool:
                        for kk in range(2, k_max + 1):
                            if not _fast_s2_check_jk_float(
                                n, j, kk, w_lo_f, w_hi_f, fv, eta_sq_f, b_pdd, b_mid_f,
                                log_nq_f, pdd_losses, dmax_tab, r, ll_cur, margin_pad=pad_m,
                                allow_pdd_ladder=use_pl,
                            ):
                                return False
                        return True

                    if ok_f(fcap_f[j - 1]):
                        f_nxt[j - 1] = fcap_f[j - 1]
                        moved = True
                    else:
                        lo_f, hi_f = f_cur[j - 1], fcap_f[j - 1]
                        best_f = lo_f
                        for _ in range(9):
                            mid_f = math.sqrt(lo_f * hi_f) if lo_f > 0 else 0.5 * (lo_f + hi_f)
                            if ok_f(mid_f):
                                best_f = mid_f
                                lo_f = mid_f
                            else:
                                hi_f = mid_f
                        if best_f > f_cur[j - 1] * 1.003:
                            f_nxt[j - 1] = best_f
                            moved = True
                if not moved:
                    break
                prev_b = b_cur
                f_cur = f_nxt
                lp = ps.eval_pooling_log_plast(f_cur, mode == "vor2D")
                b_cur = 0.5 * n * (log_d - log_h - lp)
                ll_cur = min(ll_cur, log_d - lp)
                b_pdd = min(b_pdd, b_cur)
                if b_cur <= b_mid_f:
                    return True, b_cur
                if prev_b - b_cur < 0.02:
                    break
            return b_cur <= b_mid_f, b_cur

        bp_start_q = min(init_stage["B_stage"], b_prior_opt) if b_prior_opt is not None else init_stage["B_stage"]
        bp_sim = float(bp_start_q)
        # First check 0-round without pddLadder, then 0-round with pddLadder!
        if float_round_closes(bp_sim, float(b_target), pad_m=0.04, use_pl=False)[0]:
            return True, 0, {"init": init_stage, "trivial": False, "fn": float_round_closes, "bp0": bp_start_q, "use_pl": False}
        if float_round_closes(bp_sim, float(b_target), pad_m=0.04, use_pl=True)[0]:
            return True, 0, {"init": init_stage, "trivial": False, "fn": float_round_closes, "bp0": bp_start_q, "use_pl": True}
        for n_rds in range(1, max_rounds_allowed + 1):
            lo_s, hi_s = float(b_target), bp_sim - 1.0
            if hi_s <= lo_s:
                break
            ok_hi_s, b_ach_s = float_round_closes(bp_sim, hi_s, pad_m=0.04, use_pl=False)
            use_pl_rd = False
            if not ok_hi_s:
                ok_hi_s, b_ach_s = float_round_closes(bp_sim, hi_s, pad_m=0.04, use_pl=True)
                use_pl_rd = True
            if not ok_hi_s:
                break
            best_s = min(hi_s, max(lo_s, b_ach_s + 0.5))
            hi_s = best_s
            for _ in range(5):
                mid_s = 0.5 * (lo_s + hi_s)
                ok_ms, _ = float_round_closes(bp_sim, mid_s, pad_m=0.04, use_pl=use_pl_rd)
                if ok_ms:
                    best_s = mid_s
                    hi_s = mid_s
                else:
                    lo_s = mid_s
            if bp_sim - best_s < 0.3:
                break
            bp_sim = best_s + 0.25
            if float_round_closes(bp_sim, float(b_target), pad_m=0.04, use_pl=False)[0]:
                return True, n_rds, {"init": init_stage, "trivial": False, "fn": float_round_closes, "bp0": bp_start_q, "use_pl": False}
            if float_round_closes(bp_sim, float(b_target), pad_m=0.04, use_pl=True)[0]:
                return True, n_rds, {"init": init_stage, "trivial": False, "fn": float_round_closes, "bp0": bp_start_q, "use_pl": True}
        return False, 999, {}

    # Always keep hkz3 as a fallback if vor2D fails exact rational synthesis!
    ok_v, rds_v, info_v = simulate_mode_float("vor2D")
    cand_modes: List[Tuple[int, int, str, Dict[str, Any]]] = []
    if ok_v:
        cand_modes.append((rds_v, 0, "vor2D", info_v))
    ok_h, rds_h, info_h = simulate_mode_float("hkz3")
    if ok_h:
        cand_modes.append((rds_h, 1, "hkz3", info_h))
    cand_modes.sort(key=lambda x: (x[0], x[1]))

    for _est_rds, _tie, mode, info in cand_modes:
        init_stage = info["init"]
        if info["trivial"]:
            return {
                "mode": mode, "r": r, "a": n - s_max, "dCell": d_cell, "sMax": s_max,
                "hwIdx": hw_idx, "initStage": init_stage, "rounds": [], "steps": [],
            }
        float_round_closes = info["fn"]
        bp_q = info["bp0"]
        rounds: List[Dict[str, Any]] = []

        # 1. Try direct 1-pass ONLY if float check says it can reach b_scen!
        if _est_rds == 0:
            pl_order = (True,) if info.get("use_pl", False) else (False, True)
            for pl_try in pl_order:
                steps = synthesize_round_steps_rational(
                    mode, n, r, d_cell, s_max, x_q, w_lo, w_hi, init_stage, fcap_q, rpp_idx_by_j,
                    bp_q, b_scen, b_target, n_q, facs, pdd_losses,
                    allow_pdd_ladder=pl_try, dmax_override=dmax_override,
                )
                if steps is not None:
                    return {
                        "mode": mode, "r": r, "a": n - s_max, "dCell": d_cell, "sMax": s_max,
                        "hwIdx": hw_idx, "initStage": init_stage, "rounds": [], "steps": steps,
                    }

        # 2. Synthesize exact rational adaptive descending B_mid ladder!
        for _rd in range(max_rounds_allowed):
            if rounds:
                for use_pl_try in (False, True):
                    if float_round_closes(float(bp_q), float(b_target), pad_m=0.04, use_pl=use_pl_try)[0]:
                        steps_fin = synthesize_round_steps_rational(
                            mode, n, r, d_cell, s_max, x_q, w_lo, w_hi, init_stage, fcap_q, rpp_idx_by_j,
                            bp_q, b_scen, b_target, n_q, facs, pdd_losses,
                            allow_pdd_ladder=use_pl_try, dmax_override=dmax_override,
                        )
                        if steps_fin is not None:
                            return {
                                "mode": mode, "r": r, "a": n - s_max, "dCell": d_cell, "sMax": s_max,
                                "hwIdx": hw_idx, "initStage": init_stage, "rounds": rounds, "steps": steps_fin,
                            }
            lo_b = float(b_target)
            hi_b = float(bp_q) - 1.0
            if hi_b <= lo_b:
                break
            ok_hi, b_ach_hi = float_round_closes(float(bp_q), hi_b, pad_m=0.05, use_pl=False)
            use_pl_cur = False
            if not ok_hi:
                ok_hi, b_ach_hi = float_round_closes(float(bp_q), hi_b, pad_m=0.05, use_pl=True)
                use_pl_cur = True
            if not ok_hi:
                break
            best_b = min(hi_b, max(lo_b, b_ach_hi + 0.5))
            hi_b = best_b
            for _ in range(6):
                mid_b = 0.5 * (lo_b + hi_b)
                ok_m, _ = float_round_closes(float(bp_q), mid_b, pad_m=0.05, use_pl=use_pl_cur)
                if ok_m:
                    best_b = mid_b
                    hi_b = mid_b
                else:
                    lo_b = mid_b
            rd_steps = None
            chosen_b_mid = None
            pl_try_list = (True,) if use_pl_cur else (False, True)
            for pl_try in pl_try_list:
                for pad in (1.0, 3.0, 8.0, 18.0):
                    b_mid_cand = Fraction(int(math.ceil(best_b + pad)), 1)
                    if b_mid_cand >= bp_q:
                        b_mid_cand = bp_q - Fraction(1, 2)
                    if b_mid_cand <= b_target:
                        continue
                    rd_steps = synthesize_round_steps_rational(
                        mode, n, r, d_cell, s_max, x_q, w_lo, w_hi, init_stage, fcap_q, rpp_idx_by_j,
                        bp_q, b_mid_cand, b_mid_cand, n_q, facs, pdd_losses,
                        allow_pdd_ladder=pl_try, dmax_override=dmax_override,
                    )
                    if rd_steps is not None:
                        chosen_b_mid = b_mid_cand
                        break
                if rd_steps is not None:
                    break
            if rd_steps is None or chosen_b_mid is None:
                break
            rounds.append({"B_mid": chosen_b_mid, "steps": rd_steps})
            bp_q = min(bp_q, chosen_b_mid)
    return None


def verify_w_interval_chain_mirror(
    n: int, r_hi: int, cap_map: Dict[Tuple[int, int], int],
    b_prior_opt: Optional[Fraction], b_scen: Fraction, b_target: Fraction,
    tail_le: Optional[Tuple[int, Fraction]], tail_ge: Optional[Tuple[int, Fraction]],
    n_q: int, facs: Sequence[Tuple[int, int]],
    iv: Dict[str, Any],
    dmax_override: Optional[Sequence[int]] = None,
) -> None:
    """100% exact Python mirror of `QuarticIgnitionBridge.checkWIntervalChainIgnition`."""
    w_lo, w_hi = iv["lo"], iv["hi"]
    hw_table = iv["hwTable"]
    rpp_table = iv["rppTable"]
    cells = iv["cells"]
    over = iv["overflowCell"]

    # 1. hwTable check
    for hw in hw_table:
        assert 1 <= hw["r"] <= n - 2 and hw["H_val"] > 0
        if hw["mode"] == "tail_cut2":
            assert tail_le is not None and tail_le[0] == hw["s"] and tail_le[1] <= hw["W_cut"]
            assert e0.check_tail_cut_direct_w2_q(
                n, hw["r"], hw["s"], hw["kExp1"], hw["kExp2"], w_lo, w_hi, hw["W_cut"],
                hw["H_val"], hw["mu1"], hw["mu2"], hw["eCap1"], hw["eCap2"],
                hw["certIn1"], hw["certOut1"], hw["certIn2"], hw["certOut2"],
            )

    # 2. rppTable check
    s_cut_max = tail_ge[0] if tail_ge is not None else 0
    wf_cut = tail_ge[1] if tail_ge is not None else Fraction(0, 1)
    for re_ent in rpp_table:
        assert 1 <= re_ent["j"] <= n - 2
        assert check_rpp_coloop_tang_level_bounded_q(
            n, re_ent["j"], re_ent["sMax"], s_cut_max, re_ent["r_rad"], w_lo, w_hi, wf_cut, re_ent["rows"]
        )

    # 3. capCover check
    for r in range(1, r_hi + 1):
        for a in range(r + 1, n + 1):
            d = cap_map[(r, a)]
            if d > 0:
                assert any(c["r"] == r and d <= c["dCell"] and n - a <= c["sMax"] for c in cells), (
                    f"capCover miss ({r}, {a}, {d}) on [{w_lo}, {w_hi}]"
                )
    assert over["r"] == r_hi and (max_odd_le(n) ** r_hi) <= over["dCell"] and (n - 1 - r_hi) <= over["sMax"]

    # 4. cell chains check
    def check_steps(mode: str, r: int, m: int, d_cell: int, s_max: int, x_q: Fraction,
                    b_prior: Fraction, b_end: Fraction, b_lower: Fraction,
                    curr: Dict[str, Any], steps: Sequence[Dict[str, Any]]) -> None:
        eta_fn = lambda jj: eta_for_mode(mode, jj)
        dmax_tab = dmax_override if dmax_override is not None else e0.SUBSET_DMAX_TABLE[n]
        for step in steps:
            p_prev = curr["row"]["PsNat"][m - 1]
            b0 = min(b_prior, curr["B_stage"])
            nxt = step["next"]
            assert nxt["row"]["r"] == r and nxt["row"]["m"] == m and nxt["row"]["X"] == x_q
            assert check_cell_row_mode(mode, n, nxt["B_stage"], nxt["row"])
            adv_by_j = {a["jIdx"]: a for a in step["advances"]}
            for j_idx in range(m):
                f_prev = curr["row"]["Fs"][j_idx]
                f_nxt = nxt["row"]["Fs"][j_idx]
                if f_nxt <= f_prev:
                    continue
                adv = adv_by_j[j_idx]
                j = j_idx + 1
                rpp = rpp_table[adv["rppIdx"]]
                assert rpp["j"] == j and s_max <= rpp["sMax"] and 0 <= f_nxt <= 4 * rpp["r_rad"] ** 2
                k_max = (n - j - 1) if (s_max < j) else (n - j)
                s2_map = {kk: w for kk, w in adv["s2Certs"]}
                for kk in range(2, k_max + 1):
                    if check_t3w_fj_closed_q(n, kk, f_nxt):
                        continue
                    w = s2_map[kk]
                    kind = w["kind"]
                    eta_sq = eta_fn(j)
                    if kind == "wComplDmax":
                        assert check_stage2_wcompl_eta_q(n, kk, j, w["M"], dmax_tab[n - kk], w_lo, w_hi, f_nxt, eta_sq)
                    elif kind == "rhoT3wDmax":
                        assert check_stage2_rho_t3w_eta_q(n, kk, j, w["M"], dmax_tab[n - kk], w_hi, f_nxt, eta_sq)
                    elif kind == "wComplPdd":
                        mc, kc, cc, dc = w["pdd"]
                        assert w["Gp"] >= 2 and check_pdd_log_cert_q(kk, n_q, facs, w["Gp"], b0, mc, kc, cc, dc)
                        assert check_stage2_wcompl_eta_q(n, kk, j, w["M"], w["Gp"] - 1, w_lo, w_hi, f_nxt, eta_sq)
                    elif kind == "rhoT3wPdd":
                        mc, kc, cc, dc = w["pdd"]
                        assert w["Gp"] >= 2 and check_pdd_log_cert_q(kk, n_q, facs, w["Gp"], b0, mc, kc, cc, dc)
                        assert check_stage2_rho_t3w_eta_q(n, kk, j, w["M"], w["Gp"] - 1, w_hi, f_nxt, eta_sq)
                    elif kind == "dmax":
                        row = w["row"]
                        assert d_cell * (HKZ3_SCALE ** m) <= row["lamHi"] * p_prev
                        th2 = e0.th2_quartic_w(w["M"], j, w_hi, f_nxt, eta_sq)
                        rho_hi = Fraction(dmax_tab[n - kk] ** 2, 1) * th2
                        assert check_stage2_lagrange_splits_q(n, kk, r, w_lo, w_hi, rho_hi, row["isSharp"], row["lagBound"], row["splitCerts"])
                        cm, ct, cr = row["uCert"]
                        assert e0.check_rat_log_cert(1, row["lagBound"] * (row["lamHi"] ** n), b_lower, cm, ct, cr)
                    elif kind == "pdd":
                        row = w["row"]
                        mc, kc, cc, dc = w["pdd"]
                        assert w["Gp"] >= 2 and check_pdd_log_cert_q(kk, n_q, facs, w["Gp"], b0, mc, kc, cc, dc)
                        assert d_cell * (HKZ3_SCALE ** m) <= row["lamHi"] * p_prev
                        th2 = e0.th2_quartic_w(w["M"], j, w_hi, f_nxt, eta_sq)
                        rho_hi = Fraction((w["Gp"] - 1) ** 2, 1) * th2
                        assert check_stage2_lagrange_splits_q(n, kk, r, w_lo, w_hi, rho_hi, row["isSharp"], row["lagBound"], row["splitCerts"])
                        cm, ct, cr = row["uCert"]
                        assert e0.check_rat_log_cert(1, row["lagBound"] * (row["lamHi"] ** n), b_lower, cm, ct, cr)
                    elif kind == "pddLadder":
                        if w["topPdd"] is None:
                            assert w["gTop"] == dmax_tab[n - kk] + 1
                        else:
                            mt, kt, ct_, dt = w["topPdd"]
                            assert check_pdd_log_cert_q(kk, n_q, facs, w["gTop"], b0, mt, kt, ct_, dt)
                        cur_d = 1
                        for bkt in w["buckets"]:
                            row = bkt["row"]
                            assert bkt["dLo"] <= cur_d <= bkt["dHi"]
                            assert d_cell * (HKZ3_SCALE ** m) <= row["lamHi"] * p_prev
                            if bkt["dLo"] <= 1:
                                assert bkt["bLower"] <= b_lower
                            else:
                                mc, kc, cc, dc = bkt["pdd"]
                                assert check_pdd_log_cert_q(kk, n_q, facs, bkt["dLo"], bkt["bLower"], mc, kc, cc, dc)
                            th2 = e0.th2_quartic_w(w["M"], j, w_hi, f_nxt, eta_sq)
                            rho_hi = Fraction(bkt["dHi"] ** 2, 1) * th2
                            assert check_stage2_lagrange_splits_q(n, kk, r, w_lo, w_hi, rho_hi, row["isSharp"], row["lagBound"], row["splitCerts"])
                            cm, ct, cr = row["uCert"]
                            assert e0.check_rat_log_cert(1, row["lagBound"] * (row["lamHi"] ** n), bkt["bLower"], cm, ct, cr)
                            cur_d = bkt["dHi"] + 1
                        assert cur_d >= w["gTop"]
                    else:
                        raise AssertionError(f"Unknown witness kind {kind}")
            curr = nxt
        assert curr["B_stage"] <= b_end

    for c in list(cells) + [over]:
        r = c["r"]
        m = n - 1 - r
        hw = hw_table[c["hwIdx"]]
        assert hw["r"] == r and c["initStage"]["row"]["r"] == r and c["initStage"]["row"]["m"] == m
        assert 4 * (n ** 2) * c["dCell"] <= c["initStage"]["row"]["X"] * hw["H_val"]
        assert check_cell_row_mode(c["mode"], n, c["initStage"]["B_stage"], c["initStage"]["row"])
        for j_idx in range(m):
            assert c["initStage"]["row"]["Fs"][j_idx] <= stage0_fj_q(n, j_idx + 1)
        bp = min(b_prior_opt, c["initStage"]["B_stage"]) if b_prior_opt is not None else c["initStage"]["B_stage"]
        for rd in c["rounds"]:
            check_steps(c["mode"], r, m, c["dCell"], c["sMax"], c["initStage"]["row"]["X"], bp, rd["B_mid"], rd["B_mid"], c["initStage"], rd["steps"])
            bp = min(bp, rd["B_mid"])
        check_steps(c["mode"], r, m, c["dCell"], c["sMax"], c["initStage"]["row"]["X"], bp, b_scen, b_target, c["initStage"], c["steps"])


# ==============================================================================
# 6. Parallel Interval Solver (Adaptive Cell Merging + Minimal `rppTable`)
# ==============================================================================


def _solve_interval_ignition_worker(args: Tuple[Any, ...]) -> Dict[str, Any]:
    (
        n, r_hi, w_lo, w_hi, tail_le, tail_ge,
        calc_table, pareto_cells, cap_map,
        b_prior_opt, b_scen, b_target, n_q, pdd_losses,
    ) = args[:14]
    cache_dir_s = args[14] if len(args) > 14 else ""
    use_ext_dmax = bool(args[15]) if len(args) > 15 else False
    dmax_override: Optional[List[int]] = EXT_DMAX_20 if (use_ext_dmax and n == 20) else None
    cache_path: Optional[Path] = None
    if cache_dir_s:
        ext_tag = "|ext20" if dmax_override is not None else ""
        key_str = f"v3|{n}|{r_hi}|{w_lo}|{w_hi}|{tail_le}|{tail_ge}|{b_prior_opt}|{b_scen}|{b_target}|{n_q}{ext_tag}"
        h = hashlib.sha256(key_str.encode()).hexdigest()[:16]
        cache_path = Path(cache_dir_s) / f"iv_n{n}_{h}.pkl"
        if cache_path.exists():
            iv_c = pickle.loads(cache_path.read_bytes())
            verify_w_interval_chain_mirror(
                n, r_hi, cap_map, b_prior_opt, b_scen, b_target, tail_le, tail_ge,
                n_q, BASE_LCM_FACS, iv_c, dmax_override=dmax_override,
            )
            print(
                f"    [cache n={n}] W=[{float(w_lo):.2f},{float(w_hi):.2f}] bp={float(b_prior_opt) if b_prior_opt else 0:.0f}->B={float(b_target):.2f} "
                f"cells={len(iv_c['cells'])}+1 rpp={len(iv_c['rppTable'])}",
                flush=True,
            )
            return iv_c
    t0 = time.time()
    ranks = list(range(5, r_hi + 1))
    hw_by_r = compute_best_hw_all_ranks(n, ranks, w_lo, w_hi, calc_table, tail_le=tail_le)
    hw_table: List[Dict[str, Any]] = []
    hw_idx_by_r: Dict[int, int] = {}
    for r in ranks:
        ent = dict(hw_by_r[r])
        ent["r"] = r
        hw_idx_by_r[r] = len(hw_table)
        hw_table.append(ent)

    s_cut_max = tail_ge[0] if tail_ge is not None else 0
    wf_cut = tail_ge[1] if tail_ge is not None else Fraction(0, 1)

    # Cache R++ synthesis by (j, s_cap) where s_cap = min(j - 1, s_max)
    rpp_cache: Dict[Tuple[int, int], Tuple[Fraction, List[Any]]] = {}

    def get_rpp(j: int, s_max: int) -> Tuple[Fraction, List[Any]]:
        s_cap = min(j - 1, s_max)
        key = (j, s_cap)
        if key not in rpp_cache:
            if w_lo >= Fraction(1, 2) and w_hi <= Fraction(5, 1):
                r_den = 100000 if j <= 3 else 10000
            else:
                r_den = 20000 if j <= 3 else 2000
            rpp_cache[key] = synthesize_rpp_level_tang_bounded(n, j, s_cap, s_cut_max, w_lo, w_hi, wf_cut, r_den=r_den)
        return rpp_cache[key]

    # Fast float Stage-1 evaluation for aggressive same-rank cell merging
    max_j = n - 1 - 5
    rps_f = ps.compute_rpp_per_s(n, max_j, float(w_lo), float(w_hi), s_cut_max=s_cut_max, wf_cut=float(wf_cut), use_tang=True)

    def est_b_s1(r: int, s_max: int, d_cell: int) -> float:
        m = n - 1 - r
        fcap_f = [4.0 * (min(rps_f[j][: min(j - 1, s_max) + 1]) ** 2) for j in range(1, m + 1)]
        lp = ps.eval_pooling_log_plast(fcap_f, True)
        return 0.5 * n * (math.log(d_cell) - e0.frac_log(hw_by_r[r]["H_val"]) - lp)

    # Greedily merge same-rank Pareto cells when merged cell stays comfortably below b_scen!
    by_r: Dict[int, List[Tuple[int, int]]] = {}
    for r, sm, dc in pareto_cells:
        by_r.setdefault(r, []).append((sm, dc))

    merged_cells: List[Tuple[int, int, int, List[Tuple[int, int]]]] = []
    for r in sorted(by_r.keys()):
        pts = sorted(by_r[r], key=lambda x: x[0])  # increasing sMax
        margin_need = 0.20 if r in (6, 12) else 0.45
        cur_sm, cur_dc = pts[0]
        cur_group = [(cur_sm, cur_dc)]
        for sm, dc in pts[1:]:
            m_sm = max(cur_sm, sm)
            m_dc = max(cur_dc, dc)
            if est_b_s1(r, m_sm, m_dc) <= float(b_scen) - margin_need:
                cur_sm, cur_dc = m_sm, m_dc
                cur_group.append((sm, dc))
            else:
                merged_cells.append((r, cur_sm, cur_dc, cur_group))
                cur_sm, cur_dc = sm, dc
                cur_group = [(sm, dc)]
        merged_cells.append((r, cur_sm, cur_dc, cur_group))

    # Build shared rppTable entries on demand, deduplicated by (j, s_cap, r_rad)
    rpp_table: List[Dict[str, Any]] = []
    rpp_idx_map: Dict[Tuple[int, int], int] = {}

    def ensure_rpp_for_smax(m: int, s_max: int) -> Tuple[Dict[int, Fraction], Dict[int, int]]:
        r_by_j: Dict[int, Fraction] = {}
        idx_by_j: Dict[int, int] = {}
        for j in range(1, m + 1):
            s_cap = min(j - 1, s_max)
            r_rad, rows = get_rpp(j, s_cap)
            # Reuse existing rppTable entry for this (j, s_cap) (or larger sMax with identical r_rad)
            key = (j, s_cap)
            if key not in rpp_idx_map:
                # Set entry.sMax = max(s_max, s_cap) so `c.sMax <= rpp.sMax` holds even when s_max > j - 1!
                # Actually setting sMax = n ensures ANY cell with s_max' whose min(j-1, s_max') == s_cap matches,
                # Wait: if s_cap == j - 1, then min(j-1, n) == j - 1 == s_cap, so sMax := n is 100% equivalent & universal!
                ent_smax = n if s_cap == j - 1 else s_cap
                rpp_idx_map[key] = len(rpp_table)
                rpp_table.append({"j": j, "sMax": ent_smax, "r_rad": r_rad, "rows": rows})
            r_by_j[j] = r_rad
            idx_by_j[j] = rpp_idx_map[key]
        return r_by_j, idx_by_j

    def solve_one_group(r: int, sm: int, dc: int, group: List[Tuple[int, int]]) -> List[Dict[str, Any]]:
        m = n - 1 - r
        r_by_j, idx_by_j = ensure_rpp_for_smax(m, sm)
        # Only accept a merged multi-cell group if it closes cleanly in 0 inner rounds!
        # Otherwise merging inflates sMax (disabling L5b Coloop-Complement) and creates bloated inner rounds!
        max_rds_grp = 0 if len(group) > 1 else 14
        cert = synthesize_cell_chain(
            n, r, sm, dc, hw_idx_by_r[r], hw_by_r[r]["H_val"], w_lo, w_hi,
            r_by_j, idx_by_j, b_scen, b_target, n_q, BASE_LCM_FACS, pdd_losses,
            max_rounds_allowed=max_rds_grp, b_prior_opt=b_prior_opt,
            dmax_override=dmax_override,
        )
        if cert is not None:
            return [cert]
        # If merged group failed (or needed inner rounds), recursively split (keeping small-sMax prefix merged!)
        if len(group) > 1:
            mid = len(group) - 1 if len(group) <= 4 else (len(group) * 3) // 4
            left, right = group[:mid], group[mid:]
            return (
                solve_one_group(r, max(x[0] for x in left), max(x[1] for x in left), left)
                + solve_one_group(r, max(x[0] for x in right), max(x[1] for x in right), right)
            )
        raise RuntimeError(f"Cell failed: n={n} [{w_lo},{w_hi}] r={r} sMax={sm} d={dc}")

    final_cells: List[Dict[str, Any]] = []
    for r, sm, dc, grp in merged_cells:
        final_cells.extend(solve_one_group(r, sm, dc, grp))

    # Overflow cell: r = r_hi, dCell = (maxOddLe n)^r_hi, sMax = n - 1 - r_hi
    ov_r = r_hi
    ov_m = n - 1 - ov_r
    ov_smax = n - 1 - ov_r
    ov_d = max_odd_le(n) ** ov_r
    ov_r_by_j, ov_idx_by_j = ensure_rpp_for_smax(ov_m, ov_smax)
    ov_cert = synthesize_cell_chain(
        n, ov_r, ov_smax, ov_d, hw_idx_by_r[ov_r], hw_by_r[ov_r]["H_val"], w_lo, w_hi,
        ov_r_by_j, ov_idx_by_j, b_scen, b_target, n_q, BASE_LCM_FACS, pdd_losses,
        b_prior_opt=b_prior_opt, dmax_override=dmax_override,
    )
    assert ov_cert is not None, f"Overflow cell failed: n={n} [{w_lo},{w_hi}] r={ov_r} d={ov_d}"

    # Prune unused rppTable entries & remap rppIdx cleanly so `decide +kernel` checks zero dead R++ rows!
    used_rpp_idxs = set()
    for c in final_cells + [ov_cert]:
        for rd in c["rounds"]:
            for st in rd["steps"]:
                for adv in st["advances"]:
                    used_rpp_idxs.add(adv["rppIdx"])
        for st in c["steps"]:
            for adv in st["advances"]:
                used_rpp_idxs.add(adv["rppIdx"])
    sorted_used = sorted(used_rpp_idxs)
    remap = {old_i: new_i for new_i, old_i in enumerate(sorted_used)}
    pruned_rpp = [rpp_table[i] for i in sorted_used]
    for c in final_cells + [ov_cert]:
        for rd in c["rounds"]:
            for st in rd["steps"]:
                for adv in st["advances"]:
                    adv["rppIdx"] = remap[adv["rppIdx"]]
        for st in c["steps"]:
            for adv in st["advances"]:
                adv["rppIdx"] = remap[adv["rppIdx"]]

    iv = {
        "lo": w_lo, "hi": w_hi,
        "tailLe": tail_le, "tailGe": tail_ge,
        "hwTable": hw_table,
        "rppTable": pruned_rpp,
        "cells": final_cells,
        "overflowCell": ov_cert,
        "sec": round(time.time() - t0, 2),
    }
    # Full exact rational mirror check BEFORE returning!
    verify_w_interval_chain_mirror(
        n, r_hi, cap_map, b_prior_opt, b_scen, b_target, tail_le, tail_ge,
        n_q, BASE_LCM_FACS, iv, dmax_override=dmax_override,
    )
    if cache_path is not None:
        cache_path.parent.mkdir(parents=True, exist_ok=True)
        cache_path.write_bytes(pickle.dumps(iv))
    max_r = max((len(c["rounds"]) for c in final_cells + [ov_cert]), default=0)
    tot_splits = sum(
        len(w["row"]["splitCerts"]) if w["kind"] in ("dmax", "pdd")
        else (sum(len(b["row"]["splitCerts"]) for b in w["buckets"]) if w["kind"] == "pddLadder" else 0)
        for c in final_cells + [ov_cert]
        for st in [s for rd in c["rounds"] for s in rd["steps"]] + c["steps"]
        for adv in st["advances"]
        for _, w in adv["s2Certs"]
    )
    print(
        f"    [ok n={n}] W=[{float(w_lo):.2f},{float(w_hi):.2f}] bp={float(b_prior_opt) if b_prior_opt else 0:.0f}->B={float(b_target):.2f} "
        f"tl={tail_le[0] if tail_le else 0} tg={tail_ge[0] if tail_ge else 0} "
        f"cells={len(final_cells)}+1 rpp={len(pruned_rpp)} splits={tot_splits} max_rds={max_r} ({iv['sec']}s)",
        flush=True,
    )
    return iv


def _solve_interval_with_bisect(args: Tuple[Any, ...], depth: int = 0) -> List[Dict[str, Any]]:
    """Solve `[w_lo, w_hi]`, automatically bisecting at midpoint (up to depth 3) if a wide interval fails."""
    try:
        return [_solve_interval_ignition_worker(args)]
    except (AssertionError, RuntimeError) as exc:
        w_lo, w_hi = args[2], args[3]
        if depth >= 3 or (w_hi - w_lo) <= Fraction(1, 40):
            raise
        w_mid = (w_lo + w_hi) / 2
        print(
            f"    [bisect n={args[0]} d={depth+1}] W=[{float(w_lo):.3f},{float(w_hi):.3f}] -> mid={float(w_mid):.3f} ({exc})",
            flush=True,
        )
        left_args = args[:2] + (w_lo, w_mid) + args[4:]
        right_args = args[:2] + (w_mid, w_hi) + args[4:]
        return _solve_interval_with_bisect(left_args, depth + 1) + _solve_interval_with_bisect(right_args, depth + 1)


def _solve_interval_with_bisect_top(args: Tuple[Any, ...]) -> List[Dict[str, Any]]:
    return _solve_interval_with_bisect(args, 0)


# ==============================================================================
# 7. Adaptive Region & Layer Grid Builder
# ==============================================================================


def build_adaptive_segments(
    n: int, r_hi: int, active_cells: Sequence[Tuple[int, int, int]],
    lo_reg: Fraction, hi_reg: Fraction,
    tail_le: Optional[Tuple[int, Fraction]], tail_ge: Optional[Tuple[int, Fraction]],
    b_scen_f: float, min_w: Fraction = Fraction(1, 20), max_ratio: float = 1.24,
) -> List[Tuple[Fraction, Fraction]]:
    """Build minimal adaptive covering of `[lo_reg, hi_reg]` with `hi/lo <= max_ratio` and `S1 <= b_scen - 0.04`."""
    ranks = list(range(5, r_hi + 1))
    max_j = n - 1 - 5
    cells4 = [(r, a, d, 0.0) for r, a, d in active_cells] + [(r_hi, r_hi + 1, max_odd_le(n) ** r_hi, 0.0)]
    s_cut = tail_ge[0] if tail_ge is not None else 0
    wf_cut = float(tail_ge[1]) if tail_ge is not None else 0.0

    def snap_mid(a: Fraction, b: Fraction) -> Fraction:
        mid_f = 0.5 * (float(a) + float(b))
        cand = Fraction(int(round(mid_f * 20)), 20)
        if a < cand < b:
            return cand
        return (a + b) / 2

    out: List[Tuple[Fraction, Fraction]] = []
    stack: List[Tuple[Fraction, Fraction]] = [(lo_reg, hi_reg)]
    while stack:
        a, b = stack.pop()
        eff_max_ratio = max_ratio if float(a) < 3.0 else max(max_ratio, 1.90)
        if float(b) / float(a) > eff_max_ratio and (b - a) > min_w:
            m = snap_mid(a, b)
            stack.append((m, b))
            stack.append((a, m))
            continue
        if tail_le is not None:
            hw_std = ps.compute_hw_by_r(n, ranks, float(a), float(b))
            hw_tc = ps.compute_tail_cut2_hw_by_r(n, ranks, tail_le[0], float(a), float(b), float(tail_le[1]))
            hw = {r: max(hw_std[r], hw_tc[r]) for r in ranks}
        else:
            hw = ps.compute_hw_by_r(n, ranks, float(a), float(b))
        rps = ps.compute_rpp_per_s(n, max_j, float(a), float(b), s_cut_max=s_cut, wf_cut=wf_cut, use_tang=True)
        b_sl, _, _ = ps.eval_cells_for_f(
            n, cells4, hw,
            lambda j, a_s, rps=rps: 4.0 * (min(rps[j][: min(j - 1, max(0, n - a_s)) + 1]) ** 2),
            shifted=False, use_vor2d=True,
        )
        if b_sl <= b_scen_f - 0.06 or (b - a) <= min_w:
            out.append((a, b))
        else:
            m = snap_mid(a, b)
            stack.append((m, b))
            stack.append((a, m))
    out.sort()
    return out


def build_regions_plan(k: int, n: int, r_hi: int, active_cells: Sequence[Tuple[int, int, int]], b_scen: Fraction) -> List[Dict[str, Any]]:
    """Build minimal `WRegionIgnition` specifications for `k = 20` (targeted TC2 on `[17/20, 8/5]`) and `k = 21` (0-TC uncut!)."""
    b_f = float(b_scen)
    if k == 20:
        # 3 regions: [1/2, 17/20] uncut, [17/20, 8/5] 3-layer TC2 (s_ge=4, 2, 0), [8/5, 19/2] uncut!
        low_segs = build_adaptive_segments(n, r_hi, active_cells, Fraction(1, 2), Fraction(17, 20), None, None, b_f, max_ratio=1.55)
        tc_spec: List[Tuple[int, Fraction]] = [(4, Fraction(1, 500)), (2, Fraction(1, 1000)), (0, Fraction(0, 1))]
        tc_layers: List[Dict[str, Any]] = []
        prev_tl: Optional[Tuple[int, Fraction]] = None
        for s_ge, w_ge in tc_spec:
            eff_hi = Fraction(8, 5) if prev_tl is None else min(Fraction(8, 5), Fraction(prev_tl[0], 2) + prev_tl[1])
            tg = (s_ge, w_ge) if s_ge > 0 else None
            segs = build_adaptive_segments(n, r_hi, active_cells, Fraction(17, 20), eff_hi, prev_tl, tg, b_f, max_ratio=1.55)
            tc_layers.append({"s_ge": s_ge, "w_ge": w_ge, "tailLe": prev_tl, "tailGe": tg, "segs": segs})
            prev_tl = tg
        hi_segs = build_adaptive_segments(n, r_hi, active_cells, Fraction(8, 5), Fraction(19, 2), None, None, b_f, max_ratio=1.55)
        return [
            {"name": "regLow", "lo": Fraction(1, 2), "hi": Fraction(17, 20), "uncut": True,
             "layers": [{"s_ge": 0, "w_ge": Fraction(0, 1), "tailLe": None, "tailGe": None, "segs": low_segs}]},
            {"name": "regTC2", "lo": Fraction(17, 20), "hi": Fraction(8, 5), "uncut": False,
             "layers": tc_layers},
            {"name": "regHigh", "lo": Fraction(8, 5), "hi": Fraction(19, 2), "uncut": True,
             "layers": [{"s_ge": 0, "w_ge": Fraction(0, 1), "tailLe": None, "tailGe": None, "segs": hi_segs}]},
        ]
    else:
        # k = 21 (n = 20, r_hi = 14): 100% 0-TC UNCUT across [1/2, 10]!
        segs = build_adaptive_segments(n, r_hi, active_cells, Fraction(1, 2), Fraction(10, 1), None, None, b_f, max_ratio=1.55)
        return [
            {"name": "regAll", "lo": Fraction(1, 2), "hi": Fraction(10, 1), "uncut": True,
             "layers": [{"s_ge": 0, "w_ge": Fraction(0, 1), "tailLe": None, "tailGe": None, "segs": segs}]},
        ]


# ==============================================================================
# 8. Lean 4 Formatting & Pure-Kernel Module Emitter
# ==============================================================================


def fmt_rat(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)" if q.numerator < 0 else str(q.numerator)
    return f"({q.numerator} / {q.denominator})"


def fmt_hw_cert(hw: Dict[str, Any], calc_def_by_tag: Dict[str, str]) -> str:
    mode = hw["mode"]
    if mode == "tail_cut2":
        return (
            f"QuarticHWCertIgnition.tailCutDirectW2 {hw['s']} {hw['kExp1']} {hw['kExp2']} "
            f"{fmt_rat(hw['W_cut'])} {fmt_rat(hw['mu1'])} {fmt_rat(hw['mu2'])} "
            f"{fmt_rat(hw['eCap1'])} {fmt_rat(hw['eCap2'])} "
            f"{e0._fmt_lagrange_min_lean(hw['certIn1'])} {e0._fmt_lagrange_min_lean(hw['certOut1'])} "
            f"{e0._fmt_lagrange_min_lean(hw['certIn2'])} {e0._fmt_lagrange_min_lean(hw['certOut2'])}"
        )
    c = hw["calc"]
    cdef = calc_def_by_tag[hw["tag"]]
    if mode == "direct_pos":
        inner = (
            f"QuarticHWCert.directPos {c['b_num']} {c['b_den']} {hw['aux_num']} {hw['aux_den']} "
            f"{c['cb_num']} {c['cb_den']} {c['ci_num']} {c['ci_den']} {cdef}"
        )
    elif mode == "direct_neg":
        inner = (
            f"QuarticHWCert.directNeg {c['b_num']} {c['b_den']} {hw['aux_num']} {hw['aux_den']} "
            f"{c['cb_num']} {c['cb_den']} {c['ci_num']} {c['ci_den']} {cdef}"
        )
    elif mode == "schur_pos":
        inner = (
            f"QuarticHWCert.schurPos {hw['t0'].numerator} {hw['t0'].denominator} "
            f"{hw['s2_lo'].numerator} {hw['s2_lo'].denominator} "
            f"{c['b_num']} {c['b_den']} {hw['aux_num']} {hw['aux_den']} "
            f"{c['cb_num']} {c['cb_den']} {c['ci_num']} {c['ci_den']} {cdef}"
        )
    elif mode == "schur_neg":
        inner = (
            f"QuarticHWCert.schurNeg {hw['t0'].numerator} {hw['t0'].denominator} "
            f"{hw['s2_lo'].numerator} {hw['s2_lo'].denominator} "
            f"{c['b_num']} {c['b_den']} {hw['aux_num']} {hw['aux_den']} "
            f"{c['cb_num']} {c['cb_den']} {c['ci_num']} {c['ci_den']} {cdef}"
        )
    else:
        raise ValueError(f"Unknown hw mode {mode}")
    return f"QuarticHWCertIgnition.std ({inner})"


def fmt_hw_entry(hw: Dict[str, Any], calc_def_by_tag: Dict[str, str]) -> str:
    return f"⟨{hw['r']}, {fmt_rat(hw['H_val'])}, {fmt_hw_cert(hw, calc_def_by_tag)}⟩"


def fmt_rpp_entry(re_ent: Dict[str, Any]) -> str:
    cert_s = e0._fmt_coloop_level_cert_lean(re_ent["rows"])
    return f"⟨.tang, {re_ent['j']}, {re_ent['sMax']}, {fmt_rat(re_ent['r_rad'])}, {cert_s}⟩"


def _lag_min_key(cert: Dict[str, Any]) -> Tuple[Fraction, Fraction, Fraction, int, Fraction]:
    return (cert["mu"], cert["tL"], cert["tR"], cert["kExp"], cert["bound"])


def fmt_split_cert_pooled(
    s: Dict[str, Any], lmin_name: Dict[Tuple[Any, ...], str], lmout_name: Dict[Tuple[Any, ...], str]
) -> str:
    min_c_s = lmin_name[_lag_min_key(s["minC"])]
    mout_c_s = lmout_name[_lag_min_key(s["moutC"])]
    end_c = s["endC"]
    end_c_s = f"⟨{end_c['kLo']}, {end_c['kHi']}, {fmt_rat(end_c['bound'])}⟩"
    min_e_s = lmin_name[_lag_min_key(s["minE"])]
    mout_e_s = lmout_name[_lag_min_key(s["moutE"])]
    end_e = s["endE"]
    end_e_s = f"⟨{end_e['kLo']}, {end_e['kHi']}, {fmt_rat(end_e['bound'])}⟩"
    return f"⟨{min_c_s}, {mout_c_s}, {end_c_s}, {min_e_s}, {mout_e_s}, {end_e_s}⟩"


def fmt_stage2_witness(
    w: Dict[str, Any], lmin_name: Dict[Tuple[Any, ...], str], lmout_name: Dict[Tuple[Any, ...], str]
) -> str:
    kind = w["kind"]
    if kind == "wComplDmax":
        return f".wComplDmax {w['M']}"
    if kind == "rhoT3wDmax":
        return f".rhoT3wDmax {w['M']}"
    if kind == "wComplPdd":
        mc, kc, cc, dc = w["pdd"]
        return f".wComplPdd {w['M']} ⟨{w['Gp']}, {mc}, {kc}, {cc}, {dc}⟩"
    if kind == "rhoT3wPdd":
        mc, kc, cc, dc = w["pdd"]
        return f".rhoT3wPdd {w['M']} ⟨{w['Gp']}, {mc}, {kc}, {cc}, {dc}⟩"
    if kind == "dmax":
        row = w["row"]
        sp = "[" + ", ".join(fmt_split_cert_pooled(s, lmin_name, lmout_name) for s in row["splitCerts"]) + "]"
        sh = "true" if row["isSharp"] else "false"
        cm, ct, cr = row["uCert"]
        return f".dmax {w['M']} ⟨{fmt_rat(row['lagBound'])}, {sh}, {sp}, {fmt_rat(row['lamHi'])}, ⟨{cm}, {ct}, {fmt_rat(cr)}⟩⟩"
    if kind == "pdd":
        row = w["row"]
        mc, kc, cc, dc = w["pdd"]
        sp = "[" + ", ".join(fmt_split_cert_pooled(s, lmin_name, lmout_name) for s in row["splitCerts"]) + "]"
        sh = "true" if row["isSharp"] else "false"
        cm, ct, cr = row["uCert"]
        return (
            f".pdd {w['M']} ⟨{w['Gp']}, {mc}, {kc}, {cc}, {dc}, "
            f"{fmt_rat(row['lagBound'])}, {sh}, {sp}, {fmt_rat(row['lamHi'])}, ⟨{cm}, {ct}, {fmt_rat(cr)}⟩⟩"
        )
    if kind == "pddLadder":
        tp = "none" if w["topPdd"] is None else f"some ({w['topPdd'][0]}, {w['topPdd'][1]}, {w['topPdd'][2]}, {w['topPdd'][3]})"
        bs = []
        for bkt in w["buckets"]:
            row = bkt["row"]
            mc, kc, cc, dc = bkt["pdd"]
            sp = "[" + ", ".join(fmt_split_cert_pooled(s, lmin_name, lmout_name) for s in row["splitCerts"]) + "]"
            sh = "true" if row["isSharp"] else "false"
            cm, ct, cr = row["uCert"]
            bs.append(
                f"⟨{bkt['dLo']}, {bkt['dHi']}, {fmt_rat(bkt['bLower'])}, {mc}, {kc}, {cc}, {dc}, "
                f"{fmt_rat(row['lagBound'])}, {sh}, {sp}, {fmt_rat(row['lamHi'])}, ⟨{cm}, {ct}, {fmt_rat(cr)}⟩⟩"
            )
        return f".pddLadder {w['M']} ⟨{w['gTop']}, {tp}, [{', '.join(bs)}]⟩"
    raise ValueError(f"Unknown witness kind {kind}")


def fmt_stage_row(st: Dict[str, Any]) -> str:
    return f"⟨{fmt_rat(st['B_stage'])}, {e0._fmt_cell_row_lean(st['row'])}⟩"


def fmt_stage_step(
    step: Dict[str, Any], lmin_name: Dict[Tuple[Any, ...], str], lmout_name: Dict[Tuple[Any, ...], str]
) -> str:
    advs = []
    for adv in step["advances"]:
        s2s = ", ".join(f"({kk}, {fmt_stage2_witness(w, lmin_name, lmout_name)})" for kk, w in adv["s2Certs"])
        advs.append(f"⟨{adv['jIdx']}, {adv['rppIdx']}, [{s2s}]⟩")
    return f"⟨{fmt_stage_row(step['next'])}, [{', '.join(advs)}]⟩"


def fmt_cell_chain(
    c: Dict[str, Any], lmin_name: Dict[Tuple[Any, ...], str], lmout_name: Dict[Tuple[Any, ...], str]
) -> str:
    mode_s = ".vor2D" if c["mode"] == "vor2D" else ".hkz3"
    rds_s = ", ".join(
        f"⟨{fmt_rat(rd['B_mid'])}, [{', '.join(fmt_stage_step(st, lmin_name, lmout_name) for st in rd['steps'])}]⟩"
        for rd in c["rounds"]
    )
    sts_s = ", ".join(fmt_stage_step(st, lmin_name, lmout_name) for st in c["steps"])
    return (
        f"⟨{mode_s}, {c['r']}, {c['a']}, {c['dCell']}, {c['sMax']}, {c['hwIdx']}, "
        f"{fmt_stage_row(c['initStage'])}, [{rds_s}], [{sts_s}]⟩"
    )


def _emit_binary_split_list_all(
    lines: List[str], thm_name: str, list_expr: str, pred_expr: str, length: int, leaf_max: int = 2,
    heartbeat_limit: int = 4000000,
) -> None:
    if length == 0:
        lines.append(f"theorem {thm_name} : ({list_expr}).all ({pred_expr}) = true := rfl")
        lines.append("")
        return
    if length <= leaf_max:
        lines.append(f"set_option maxHeartbeats {heartbeat_limit} in")
        lines.append(f"theorem {thm_name} : ({list_expr}).all ({pred_expr}) = true := by")
        lines.append("  decide +kernel")
        lines.append("")
        return
    half = length // 2
    _emit_binary_split_list_all(lines, f"{thm_name}_p1", f"({list_expr}).take {half}", pred_expr, half, leaf_max, heartbeat_limit)
    _emit_binary_split_list_all(lines, f"{thm_name}_p2", f"({list_expr}).drop {half}", pred_expr, length - half, leaf_max, heartbeat_limit)
    lines.append(f"theorem {thm_name} : ({list_expr}).all ({pred_expr}) = true :=")
    lines.append(f"  LinearMetricW.list_all_of_split {half} ({list_expr}) ({pred_expr}) {thm_name}_p1 {thm_name}_p2")
    lines.append("")


NQ_MONO_LEAN_BLOCK = """/-! ## §2  Pure-Kernel `N_Q` Monotonicity Lift (Verify Ladder Once for All Prime Certs) -/

section NQMonotonicity

private theorem checkPddLogCertQ_mono_NQ {k N1 N2 : ℕ} (hN : N1 ≤ N2)
    {facs : List (ℕ × ℕ)} {gVal : ℕ} {bThresh : ℚ} {m_c k_c c_c d_c : ℕ}
    (h : checkPddLogCertQ k N1 facs gVal bThresh m_c k_c c_c d_c = true) :
    checkPddLogCertQ k N2 facs gVal bThresh m_c k_c c_c d_c = true := by
  unfold checkPddLogCertQ at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨⟨hk2, hg1, hdc, hp1⟩, hB⟩, hlt⟩
  have hle : gVal ^ (k - 1) * N1 * pddBonusList facs k ≤ gVal ^ (k - 1) * N2 * pddBonusList facs k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN)
  refine ⟨⟨⟨hk2, hg1, hdc, Nat.lt_of_lt_of_le hp1 hle⟩, hB⟩, ?_⟩
  have hmul : gVal ^ (k - 1) * N1 * pddBonusList facs k * 5000000000 ^ m_c * (c_c + d_c) ^ k_c ≤
      gVal ^ (k - 1) * N2 * pddBonusList facs k * 5000000000 ^ m_c * (c_c + d_c) ^ k_c :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)
  exact Nat.lt_of_lt_of_le hlt hmul

private theorem checkStage2LagrangePddRowEtaQ_mono_NQ {n k r j M N1 N2 : ℕ} (hN : N1 ≤ N2)
    {facs : List (ℕ × ℕ)} {W_lo W_hi Fj etaSq B0 B_tgt : ℚ} {row : Stage2LagrangePddRow}
    (h : checkStage2LagrangePddRowEtaQ n k r j M N1 facs W_lo W_hi Fj etaSq B0 B_tgt row = true) :
    checkStage2LagrangePddRowEtaQ n k r j M N2 facs W_lo W_hi Fj etaSq B0 B_tgt row = true := by
  unfold checkStage2LagrangePddRowEtaQ at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨hk2, hGp, hdc, hp1, hth, hlag, hlam⟩, hB⟩, hlt⟩, hsp⟩, huc⟩
  have hle : row.Gp ^ (k - 1) * N1 * pddBonusList facs k ≤ row.Gp ^ (k - 1) * N2 * pddBonusList facs k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN)
  have hmul : row.Gp ^ (k - 1) * N1 * pddBonusList facs k * 5000000000 ^ row.m_c * (row.c_c + row.d_c) ^ row.k_c ≤
      row.Gp ^ (k - 1) * N2 * pddBonusList facs k * 5000000000 ^ row.m_c * (row.c_c + row.d_c) ^ row.k_c :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)
  exact ⟨⟨⟨⟨⟨hk2, hGp, hdc, Nat.lt_of_lt_of_le hp1 hle, hth, hlag, hlam⟩, hB⟩,
    Nat.lt_of_lt_of_le hlt hmul⟩, hsp⟩, huc⟩

private theorem checkPddLadderBucketsEtaQ_mono_NQ {n k r j M N1 N2 : ℕ} (hN : N1 ≤ N2)
    {facs : List (ℕ × ℕ)} {W_lo W_hi Fj etaSq B_lower : ℚ} :
    ∀ {curD gTop : ℕ} {buckets : List Stage2LagrangePddBucket},
      checkPddLadderBucketsEtaQ n k r j M N1 facs W_lo W_hi Fj etaSq B_lower curD gTop buckets = true →
      checkPddLadderBucketsEtaQ n k r j M N2 facs W_lo W_hi Fj etaSq B_lower curD gTop buckets = true
  | _, _, [], h => h
  | curD, gTop, b :: rest, h => by
    unfold checkPddLadderBucketsEtaQ at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    rcases h with ⟨⟨⟨⟨h1, hpdd⟩, hsp⟩, huc⟩, hrest⟩
    refine ⟨⟨⟨⟨h1, ?_⟩, hsp⟩, huc⟩, checkPddLadderBucketsEtaQ_mono_NQ hN hrest⟩
    by_cases h1d : b.dLo ≤ 1
    · simp only [h1d, ↓reduceIte] at hpdd ⊢; exact hpdd
    · simp only [h1d, ↓reduceIte] at hpdd ⊢; exact checkPddLogCertQ_mono_NQ hN hpdd

private theorem stage2Witness_mono_NQ {mode : QuarticPoolMode} {n k r m j dCell sMax pPrevNat N1 N2 : ℕ}
    (hN : N1 ≤ N2) {facs : List (ℕ × ℕ)} {W_lo W_hi Fj B0 B_lower : ℚ}
    {w : QuarticStage2WitnessIgnition}
    (h : w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower (some (N1, facs)) = true) :
    w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower (some (N2, facs)) = true := by
  cases w with
  | dmax _ _ => exact h
  | rhoT3wDmax _ => exact h
  | wComplDmax _ => exact h
  | coloopComplement => exact h
  | pdd M_th2 row =>
    simp only [QuarticStage2WitnessIgnition.check, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, checkStage2LagrangePddRowEtaQ_mono_NQ hN h.2⟩
  | rhoT3wPdd M_th2 row =>
    simp only [QuarticStage2WitnessIgnition.check, checkStage2RhoT3wPddRowEtaQ, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, checkPddLogCertQ_mono_NQ hN h.1.2⟩, h.2⟩
  | wComplPdd M_th2 row =>
    simp only [QuarticStage2WitnessIgnition.check, checkStage2WComplPddRowEtaQ, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, checkPddLogCertQ_mono_NQ hN h.1.2⟩, h.2⟩
  | pddLadder M_th2 row =>
    simp only [QuarticStage2WitnessIgnition.check, checkStage2LagrangePddLadderRowEtaQ, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ⟨⟨h.2.1.1, ?_⟩, checkPddLadderBucketsEtaQ_mono_NQ hN h.2.2⟩⟩
    cases htp : row.topPdd with
    | none => simpa [htp] using h.2.1.2
    | some tc =>
      rcases tc with ⟨mT, kT, cT, dT⟩
      simp only [htp] at h ⊢
      exact checkPddLogCertQ_mono_NQ hN h.2.1.2

private theorem levelAdvance_mono_NQ {mode : QuarticPoolMode} {n r m dCell sMax pPrevNat N1 N2 : ℕ}
    (hN : N1 ≤ N2) {facs : List (ℕ × ℕ)} {W_lo W_hi Fj B0 B_lower : ℚ}
    {rppTable : List QuarticRppEntryIgnition} {adv : QuarticLevelAdvanceIgnition}
    (h : checkQuarticLevelAdvanceIgnition mode n r m dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower
      (some (N1, facs)) rppTable adv = true) :
    checkQuarticLevelAdvanceIgnition mode n r m dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower
      (some (N2, facs)) rppTable adv = true := by
  unfold checkQuarticLevelAdvanceIgnition at h ⊢
  cases hrpp : rppTable[adv.rppIdx]? with
  | none => simp [hrpp] at h
  | some rpp =>
    simp only [hrpp, Bool.and_eq_true, List.all_eq_true] at h ⊢
    refine ⟨h.1, fun off hoff => ?_⟩
    have h1 := h.2 off hoff
    simp only [Bool.or_eq_true] at h1 ⊢
    rcases h1 with ht3 | hs2
    · exact Or.inl ht3
    · right
      cases hf : adv.s2Certs.find? (fun p => p.1 == off + 2) with
      | none => simp [hf] at hs2
      | some pw =>
        simp only [hf] at hs2 ⊢
        exact stage2Witness_mono_NQ hN hs2

private theorem stageSteps_mono_NQ {mode : QuarticPoolMode} {n r m dCell sMax N1 N2 : ℕ}
    (hN : N1 ≤ N2) {facs : List (ℕ × ℕ)} {X W_lo W_hi bPrior B_end B_lower : ℚ}
    {rppTable : List QuarticRppEntryIgnition} :
    ∀ {curr : QuarticStageRow} {steps : List QuarticStageStepIgnition},
      checkQuarticStageStepsIgnition mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower
        (some (N1, facs)) rppTable curr steps = true →
      checkQuarticStageStepsIgnition mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower
        (some (N2, facs)) rppTable curr steps = true
  | _, [], h => h
  | curr, step :: rest, h => by
    unfold checkQuarticStageStepsIgnition at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨?_, stageSteps_mono_NQ hN h.2⟩
    have hs := h.1
    unfold checkQuarticStageStepIgnition at hs ⊢
    simp only [Bool.and_eq_true, List.all_eq_true] at hs ⊢
    refine ⟨hs.1, fun jIdx hj => ?_⟩
    have h1 := hs.2 jIdx hj
    simp only [Bool.or_eq_true] at h1 ⊢
    rcases h1 with hle | hadv
    · exact Or.inl hle
    · right
      cases hf : step.advances.find? (fun a => a.jIdx == jIdx) with
      | none => simp [hf] at hadv
      | some adv =>
        simp only [hf, Bool.and_eq_true] at hadv ⊢
        exact ⟨hadv.1, levelAdvance_mono_NQ hN hadv.2⟩

private theorem ladderRounds_mono_NQ {mode : QuarticPoolMode} {n r m dCell sMax N1 N2 : ℕ}
    (hN : N1 ≤ N2) {facs : List (ℕ × ℕ)} {X W_lo W_hi B_scen B_lower : ℚ}
    {rppTable : List QuarticRppEntryIgnition} {initStage : QuarticStageRow}
    {finalSteps : List QuarticStageStepIgnition} :
    ∀ {bPrior : ℚ} {rounds : List QuarticLadderRoundIgnition},
      checkQuarticLadderRoundsIgnition mode n r m dCell sMax X W_lo W_hi B_scen B_lower
        (some (N1, facs)) rppTable initStage finalSteps bPrior rounds = true →
      checkQuarticLadderRoundsIgnition mode n r m dCell sMax X W_lo W_hi B_scen B_lower
        (some (N2, facs)) rppTable initStage finalSteps bPrior rounds = true
  | _, [], h => stageSteps_mono_NQ hN h
  | _, rd :: rest, h => by
    unfold checkQuarticLadderRoundsIgnition at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨stageSteps_mono_NQ hN h.1, ladderRounds_mono_NQ hN h.2⟩

private theorem cellChain_mono_NQ {n N1 N2 : ℕ} (hN : N1 ≤ N2)
    {W_lo W_hi : ℚ} {bPrior : Option ℚ} {B_scen B_lower : ℚ} {facs : List (ℕ × ℕ)}
    {hwTable : List QuarticHWEntryIgnition} {rppTable : List QuarticRppEntryIgnition}
    {c : QuarticCellChainIgnitionCert}
    (h : checkQuarticCellChainIgnition n W_lo W_hi bPrior B_scen B_lower (some (N1, facs)) hwTable rppTable c = true) :
    checkQuarticCellChainIgnition n W_lo W_hi bPrior B_scen B_lower (some (N2, facs)) hwTable rppTable c = true := by
  unfold checkQuarticCellChainIgnition at h ⊢
  cases hhw : hwTable[c.hwIdx]? with
  | none => simp [hhw] at h
  | some hw =>
    simp only [hhw, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ladderRounds_mono_NQ hN h.2⟩

private theorem intervalChain_mono_NQ {n r_hi N1 N2 : ℕ} (hN : N1 ≤ N2)
    {cap : ℕ → ℕ → ℕ} {bPrior : Option ℚ} {B_scen B_lower : ℚ}
    {tailLeCtx tailGeCtx : Option (ℕ × ℚ)} {facs : List (ℕ × ℕ)} {iv : WIntervalChainIgnition}
    (h : checkWIntervalChainIgnition n r_hi cap bPrior B_scen B_lower tailLeCtx tailGeCtx (some (N1, facs)) iv = true) :
    checkWIntervalChainIgnition n r_hi cap bPrior B_scen B_lower tailLeCtx tailGeCtx (some (N2, facs)) iv = true := by
  unfold checkWIntervalChainIgnition at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, fun c hc => cellChain_mono_NQ hN (h.1.2 c hc)⟩,
    cellChain_mono_NQ hN h.2⟩

private theorem tailLayers_mono_NQ {n r_hi N1 N2 : ℕ} (hN : N1 ≤ N2)
    {cap : ℕ → ℕ → ℕ} {bPrior : Option ℚ} {B_scen B_lower regLo regHi : ℚ} {facs : List (ℕ × ℕ)} :
    ∀ {tailLeCtx : Option (ℕ × ℚ)} {layers : List WTailLayerIgnition},
      checkWTailLayersIgnition n r_hi cap bPrior B_scen B_lower (some (N1, facs)) regLo regHi tailLeCtx layers = true →
      checkWTailLayersIgnition n r_hi cap bPrior B_scen B_lower (some (N2, facs)) regLo regHi tailLeCtx layers = true
  | _, [], h => h
  | tailLeCtx, layer :: rest, h => by
    unfold checkWTailLayersIgnition at h ⊢
    by_cases hs0 : layer.s_ge = 0
    · simp only [hs0, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h ⊢
      exact ⟨h.1, fun iv hiv => intervalChain_mono_NQ hN (h.2 iv hiv)⟩
    · simp only [hs0, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h ⊢
      exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, fun iv hiv => intervalChain_mono_NQ hN (h.1.2 iv hiv)⟩,
        tailLayers_mono_NQ hN h.2⟩

private theorem globalIgnitionLadderValid_mono_NQ {n N1 N2 : ℕ} (hN : N1 ≤ N2)
    {cap : ℕ → ℕ → ℕ} {facs : List (ℕ × ℕ)} {B_final : ℚ} :
    ∀ {bPrior : Option ℚ} {rounds : List GlobalIgnitionRound},
      GlobalIgnitionLadderValid n cap (some (N1, facs)) B_final bPrior rounds →
      GlobalIgnitionLadderValid n cap (some (N2, facs)) B_final bPrior rounds
  | _, [], h => h
  | bPrior, rd :: rest, h => by
    rcases h with ⟨h1, h2, h3, hcov, hregs, hrest⟩
    exact ⟨h1, h2, h3, hcov, fun reg hreg => tailLayers_mono_NQ hN (hregs reg hreg),
      globalIgnitionLadderValid_mono_NQ hN hrest⟩

private theorem nqMin_le_prod_of_primeCert {D N_min : ℕ} (hD : 0 < D) (hN : 0 < N_min)
    {B_target : ℚ} {cert : RatLogCert}
    (hcert : Staged.checkRatLogCert 2 ((D * N_min : ℕ) : ℚ) B_target cert = true)
    {pc : W17QuarticPrimeCert} (hpcD : pc.D = D) (hB : B_target ≤ pc.B_cert) (hchk : pc.check = true) :
    N_min ≤ pc.primes.prod := by
  have hlt1 : Real.log ((D * N_min : ℕ) : ℝ) < (B_target : ℝ) := by
    have h := Staged.half_mul_log_lt_of_checkRatLogCert hcert
    simpa using h
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hchk
  have hNQ : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by
    simpa using List.prod_toFinset id hpc.1
  have hlt2 : (B_target : ℝ) < Real.log ((D * pc.primes.prod : ℕ) : ℝ) := by
    have h := lt_of_le_of_lt (Rat.cast_le.mpr hB) hpc.2.2.2
    rw [hpcD, hNQ] at h
    exact h
  have hprod_pos : 0 < pc.primes.prod := by
    rw [← hNQ]
    exact Finset.prod_pos fun q hq => (hpc.2.1 q hq).1.pos
  have hDN1_pos : (0 : ℝ) < ((D * N_min : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hD hN
  have hDN2_pos : (0 : ℝ) < ((D * pc.primes.prod : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hD hprod_pos
  have hlt_log : Real.log ((D * N_min : ℕ) : ℝ) < Real.log ((D * pc.primes.prod : ℕ) : ℝ) := hlt1.trans hlt2
  have hlt_real : ((D * N_min : ℕ) : ℝ) < ((D * pc.primes.prod : ℕ) : ℝ) :=
    (Real.log_lt_log_iff hDN1_pos hDN2_pos).mp hlt_log
  have hlt_nat : D * N_min < D * pc.primes.prod := by exact_mod_cast hlt_real
  exact Nat.le_of_lt ((Nat.mul_lt_mul_left hD).mp hlt_nat)

end NQMonotonicity
"""

EXT_DMAX20_LEAN_BLOCK = r"""
section ExtDmax20PhaseA

/-- Extended zero-DFS Subset-GCD `Dmax` table for `n = 20` (`e = 0..8`):
`e = 7: d ≤ 1440 = (7 * 20 * 72) / (21 - 14)`,
`e = 8: d ≤ 46080 = (8 * 20 * 1440) / (21 - 16)`. -/
def subsetDmaxTable20Ext : List ℕ := [1, 1, 2, 4, 8, 24, 72, 1440, 46080]

theorem checkSubsetDmaxTable20Ext_ok :
    checkSubsetDmaxTable 20 subsetDmaxTable20Ext = true := by
  decide +kernel

private theorem gcd_le_subsetDmax20Ext
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 20 → ℕ} (hv : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ∀ e : ℕ, e < subsetDmaxTable20Ext.length →
      ∀ C : Finset (Fin 20), C.card = 20 - e →
      ∀ d : ℕ, (∀ i ∈ C, d ∣ v i) → d ≤ subsetDmaxTable20Ext.getD e 1 :=
  gcd_le_subsetDmax_of_table hprev hv hprim hce checkSubsetDmaxTable20Ext_ok

def checkStage2WitnessExt20 (mode : QuarticPoolMode) (k r m j dCell sMax pPrevNat : ℕ)
    (W_lo W_hi Fj B0 B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ))) :
    QuarticStage2WitnessIgnition → Bool
  | .dmax M_th2 row =>
    decide (0 < M_th2 ∧ 1 ≤ k ∧ k ≤ 20 ∧
      20 - k < subsetDmaxTable20Ext.length ∧ 0 < pPrevNat ∧
      (dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ row.lamHi * (pPrevNat : ℚ)) &&
    checkStage2LagrangeDmaxRowEtaQ 20 k r j M_th2 (subsetDmaxTable20Ext.getD (20 - k) 1)
      W_lo W_hi Fj (mode.etaSq j) B_lower row
  | .rhoT3wDmax M_th2 =>
    decide (20 - k < subsetDmaxTable20Ext.length) &&
    checkStage2RhoT3wEtaQ 20 k j M_th2 (subsetDmaxTable20Ext.getD (20 - k) 1)
      W_hi Fj (mode.etaSq j)
  | .wComplDmax M_th2 =>
    decide (20 - k < subsetDmaxTable20Ext.length) &&
    checkStage2WComplEtaQ 20 k j M_th2 (subsetDmaxTable20Ext.getD (20 - k) 1)
      W_lo W_hi Fj (mode.etaSq j)
  | .pddLadder M_th2 row =>
    match pddCtx with
    | none => false
    | some (N_Q, facs) =>
      let topOk : Bool := match row.topPdd with
        | none => decide (1 ≤ k ∧ k ≤ 20 ∧ 20 - k < subsetDmaxTable20Ext.length ∧
            row.gTop = subsetDmaxTable20Ext.getD (20 - k) 1 + 1)
        | some (mT, kT, cT, dT) => checkPddLogCertQ k N_Q facs row.gTop B0 mT kT cT dT
      decide (0 < M_th2 ∧ 0 < pPrevNat) &&
      row.buckets.all (fun b => decide ((dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ b.lamHi * (pPrevNat : ℚ))) &&
      decide (2 ≤ k ∧ 2 ≤ row.gTop) && topOk &&
      checkPddLadderBucketsEtaQ 20 k r j M_th2 N_Q facs W_lo W_hi Fj (mode.etaSq j) B_lower 1 row.gTop row.buckets
  | w => w.check mode 20 k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower pddCtx

def checkLevelAdvanceExt20 (mode : QuarticPoolMode) (r m dCell sMax pPrevNat : ℕ)
    (W_lo W_hi Fj B0 B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (rppTable : List QuarticRppEntryIgnition) (adv : QuarticLevelAdvanceIgnition) : Bool :=
  let j := adv.jIdx + 1
  let kMax := if sMax < j then 20 - j - 1 else 20 - j
  match rppTable[adv.rppIdx]? with
  | none => false
  | some rpp =>
    decide (rpp.j = j ∧ sMax ≤ rpp.sMax ∧ 0 ≤ Fj ∧ Fj ≤ 4 * rpp.r_rad ^ 2) &&
    (List.range (kMax - 1)).all fun off =>
      let k := off + 2
      checkT3wFjClosedQ 20 k Fj ||
      match adv.s2Certs.find? (fun p => p.1 == k) with
      | none => false
      | some (_, w) => checkStage2WitnessExt20 mode k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower pddCtx w

def checkStageStepExt20 (mode : QuarticPoolMode) (r m dCell sMax : ℕ)
    (X W_lo W_hi bPrior B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (rppTable : List QuarticRppEntryIgnition) (curr : QuarticStageRow) (step : QuarticStageStepIgnition) : Bool :=
  let pPrevNat := curr.row.PsNat.getD (m - 1) 0
  let B0 := min bPrior curr.B_stage
  decide (step.next.row.r = r ∧ step.next.row.m = m ∧ step.next.row.X = X) &&
  mode.checkCellRow 20 step.next.B_stage step.next.row &&
  (List.range m).all fun jIdx =>
    let fPrev := curr.row.Fs.getD jIdx 0
    let fNext := step.next.row.Fs.getD jIdx 0
    decide (fNext ≤ fPrev) ||
    match step.advances.find? (fun a => a.jIdx == jIdx) with
    | none => false
    | some adv =>
      decide (adv.jIdx = jIdx) &&
      checkLevelAdvanceExt20 mode r m dCell sMax pPrevNat W_lo W_hi fNext B0 B_lower pddCtx rppTable adv

def checkStageStepsExt20 (mode : QuarticPoolMode) (r m dCell sMax : ℕ)
    (X W_lo W_hi bPrior B_end B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (rppTable : List QuarticRppEntryIgnition) (curr : QuarticStageRow) : List QuarticStageStepIgnition → Bool
  | [] => decide (curr.B_stage ≤ B_end)
  | step :: rest =>
    checkStageStepExt20 mode r m dCell sMax X W_lo W_hi bPrior B_lower pddCtx rppTable curr step &&
    checkStageStepsExt20 mode r m dCell sMax X W_lo W_hi bPrior B_end B_lower pddCtx rppTable step.next rest

def checkLadderRoundsExt20 (mode : QuarticPoolMode) (r m dCell sMax : ℕ)
    (X W_lo W_hi B_scen B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (rppTable : List QuarticRppEntryIgnition) (initStage : QuarticStageRow)
    (finalSteps : List QuarticStageStepIgnition) (bPrior : ℚ) : List QuarticLadderRoundIgnition → Bool
  | [] =>
    checkStageStepsExt20 mode r m dCell sMax X W_lo W_hi bPrior B_scen B_lower pddCtx rppTable initStage finalSteps
  | rd :: rest =>
    checkStageStepsExt20 mode r m dCell sMax X W_lo W_hi bPrior rd.B_mid rd.B_mid pddCtx rppTable initStage rd.steps &&
    checkLadderRoundsExt20 mode r m dCell sMax X W_lo W_hi B_scen B_lower pddCtx rppTable initStage finalSteps
      (min bPrior rd.B_mid) rest

def checkCellChainExt20 (W_lo W_hi : ℚ) (bPrior : Option ℚ) (B_scen B_lower : ℚ)
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (hwTable : List QuarticHWEntryIgnition)
    (rppTable : List QuarticRppEntryIgnition) (c : QuarticCellChainIgnitionCert) : Bool :=
  let m := 19 - c.r
  let bPrior0 := effBPrior bPrior c.initStage.B_stage
  match hwTable[c.hwIdx]? with
  | none => false
  | some hw =>
    decide (1 ≤ c.r ∧ c.r ≤ 18 ∧ 0 < m ∧ m ≤ 16 ∧ m + c.r = 19 ∧
      hw.r = c.r ∧ c.initStage.row.r = c.r ∧ c.initStage.row.m = m ∧
      0 < c.initStage.row.X ∧
      4 * (20 : ℚ) ^ 2 * (c.dCell : ℚ) ≤ c.initStage.row.X * hw.H_val) &&
    c.mode.checkCellRow 20 c.initStage.B_stage c.initStage.row &&
    (List.range m).all (fun jIdx =>
      decide (c.initStage.row.Fs.getD jIdx 0 ≤ ((20 : ℚ) / 27) * Staged.flagFdelta 20 (jIdx + 1) 0)) &&
    checkLadderRoundsExt20 c.mode c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
      B_scen B_lower pddCtx rppTable c.initStage c.steps bPrior0 c.rounds

def checkWIntervalChainExt20 (r_hi : ℕ) (cap : ℕ → ℕ → ℕ) (bPrior : Option ℚ)
    (B_scen B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ))) (iv : WIntervalChainIgnition) : Bool :=
  iv.hwTable.all (QuarticHWEntryIgnition.check 20 iv.lo iv.hi none) &&
  iv.rppTable.all (QuarticRppEntryIgnition.check 20 iv.lo iv.hi none) &&
  checkCapCoverIgnition 20 r_hi cap iv &&
  iv.cells.all (checkCellChainExt20 iv.lo iv.hi bPrior B_scen B_lower pddCtx iv.hwTable iv.rppTable) &&
  checkCellChainExt20 iv.lo iv.hi bPrior B_scen B_lower pddCtx iv.hwTable iv.rppTable iv.overflowCell

theorem checkWIntervalChainExt20_of_parts {r_hi : ℕ} {cap : ℕ → ℕ → ℕ}
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} {pddCtx : Option (ℕ × List (ℕ × ℕ))}
    {iv : WIntervalChainIgnition}
    (hhw : iv.hwTable.all (QuarticHWEntryIgnition.check 20 iv.lo iv.hi none) = true)
    (hrpp : iv.rppTable.all (QuarticRppEntryIgnition.check 20 iv.lo iv.hi none) = true)
    (hcov : checkCapCoverIgnition 20 r_hi cap iv = true)
    (hcells : iv.cells.all (checkCellChainExt20 iv.lo iv.hi bPrior B_scen B_lower pddCtx iv.hwTable iv.rppTable) = true)
    (hover : checkCellChainExt20 iv.lo iv.hi bPrior B_scen B_lower pddCtx iv.hwTable iv.rppTable iv.overflowCell = true) :
    checkWIntervalChainExt20 r_hi cap bPrior B_scen B_lower pddCtx iv = true := by
  unfold checkWIntervalChainExt20
  simp [hhw, hrpp, hcov, hcells, hover]

private theorem lamHi_le_of_prod_lb_ext20 {m dCell pPrevNat : ℕ} {lamHi : ℚ}
    {D_cell prodT : ℝ} (hD_nn : 0 ≤ D_cell) (hD_le : D_cell ≤ (dCell : ℝ))
    (hp_pos : 0 < pPrevNat) (hprod_pos : 0 < prodT)
    (hprod_lb : (pPrevNat : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤ prodT)
    (hlamQ : (dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ lamHi * (pPrevNat : ℚ)) :
    D_cell / prodT ≤ (lamHi : ℝ) := by
  have hS_pos : (0 : ℝ) < (hkz3Scale : ℝ) ^ m := pow_pos (by norm_num [hkz3Scale]) m
  have hp_posR : (0 : ℝ) < (pPrevNat : ℝ) := Nat.cast_pos.mpr hp_pos
  have hlamR : (dCell : ℝ) * (hkz3Scale : ℝ) ^ m ≤ (lamHi : ℝ) * (pPrevNat : ℝ) := by
    have h' := Rat.cast_le (K := ℝ).mpr hlamQ; push_cast at h'; exact h'
  have hD_mul : D_cell * (hkz3Scale : ℝ) ^ m ≤ (lamHi : ℝ) * (pPrevNat : ℝ) :=
    (mul_le_mul_of_nonneg_right hD_le hS_pos.le).trans hlamR
  have hD_div : D_cell ≤ (lamHi : ℝ) * ((pPrevNat : ℝ) / (hkz3Scale : ℝ) ^ m) := by
    rw [← mul_div_assoc, le_div_iff₀ hS_pos]; exact hD_mul
  have hlamHi_nn : 0 ≤ (lamHi : ℝ) := by
    have h0 : 0 ≤ D_cell * (hkz3Scale : ℝ) ^ m := mul_nonneg hD_nn hS_pos.le
    nlinarith
  exact (div_le_iff₀ hprod_pos).mpr (hD_div.trans (mul_le_mul_of_nonneg_left hprod_lb hlamHi_nn))

private theorem prod_lb_of_checkCellRowVor2D_ext20 {r m : ℕ}
    {v : Fin 20 → ℕ} {k₀ : Fin 20} {bStar : Fin 19 → (Fin 20 → ℝ)} (hmr : m + r = 19)
    (hb_pos : ∀ i : Fin 19, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (ht_kz : ∀ (i : Fin m) (h : i.1 + 1 < m),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (ht_hkz3 : ∀ (i : Fin m) (h : i.1 + 2 < m),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, by omega⟩))
    {B_stage : ℚ} {row : CellRowHkz3} (hm_eq : row.m = m)
    (hrow_ok : checkCellRowVor2D 20 B_stage row = true)
    (hsat : ∀ i : Fin m, (row.Fs.getD i.1 0 : ℝ) ≤
      dpVorPrefix (fun l : Fin m =>
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨l.1, by omega⟩)) i) :
    ((row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤
      ∏ l : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (bStar ⟨l.1, by omega⟩) := by
  unfold checkCellRowVor2D at hrow_ok
  split_ifs at hrow_ok with hm_cond
  simp only [Bool.and_eq_true] at hrow_ok
  rcases hrow_ok with ⟨⟨⟨_, hfs_le⟩, hpool⟩, _⟩
  cases hm_eq
  have hpref : ∀ k : Fin row.m,
      (listToFinNat row.m row.FsNat k : ℝ) / (hkz3Scale : ℝ) ≤
        dpVorPrefix (fun l : Fin row.m =>
          wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨l.1, by omega⟩)) k := by
    intro k
    have hleQ : ((listToFinNat row.m row.FsNat k : ℕ) : ℚ) / (hkz3Scale : ℚ) ≤
        LinearMetricW.listToFin row.m row.Fs k := by
      unfold checkFsNatLe at hfs_le; exact decide_eq_true_eq.mp hfs_le k
    have hdiv : ((listToFinNat row.m row.FsNat k : ℕ) : ℝ) / (hkz3Scale : ℝ) ≤
        (LinearMetricW.listToFin row.m row.Fs k : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hleQ; push_cast at h; exact h
    exact hdiv.trans (hsat k)
  have hprod := (prod_ge_of_checkPoolVor2DNat (listToFinNat row.m row.FsNat)
    (listToFinNat row.m row.PsNat) hpool
    (fun l : Fin row.m => wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨l.1, by omega⟩))
    (fun l => hb_pos ⟨l.1, by omega⟩) ht_kz ht_hkz3 hpref).2.2
  simpa [listToFinNat] using hprod

private theorem cell_chain_contradiction_ext20 {r m : ℕ} (hr1 : 1 ≤ r) (hmr : m + r = 19)
    (hprev : ∀ m' < 20, LonelyRunnerPosInt m' ((1 : ℝ) / (m' + 1)))
    {v : Fin 20 → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin 20) (hmax : ∀ i, v i ≤ v k₀)
    (h : Fin r → Fin 20 → ℤ)
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin 20 => (h a i : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ i : Fin 20, h a i * (v i : ℤ) = 0)
    {D_cell : ℝ} (hD_nn : 0 ≤ D_cell)
    (hdetH_le : let A : Matrix (Fin r) (Fin 20) ℝ := Matrix.of fun a i => (h a i : ℝ); (A * Aᵀ).det ≤ D_cell)
    {W_lo W_hi B_scen B_lower : ℚ} {bPrior : Option ℚ}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hB_scen : B_scen ≤ B_lower)
    (hprior_glob : bPriorValid v bPrior)
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidIgnition v pddCtx)
    {hwTable : List QuarticHWEntryIgnition} {rppTable : List QuarticRppEntryIgnition}
    (hhw_all : hwTable.all (QuarticHWEntryIgnition.check 20 W_lo W_hi none) = true)
    (hrpp_all : rppTable.all (QuarticRppEntryIgnition.check 20 W_lo W_hi none) = true)
    {c : QuarticCellChainIgnitionCert} (hr_eq : c.r = r) (hD_le : D_cell ≤ (c.dCell : ℝ))
    (hcol_le : ∀ (z : Fin 19 → (Fin 20 → ℤ)),
      (∀ (a : Fin r) (l : Fin m), ∑ i : Fin 20, h a i * z ⟨l.1, by omega⟩ i = 0) →
      |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
      ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ m),
        let Vj : Submodule ℝ (Fin 20 → ℝ) := Submodule.span ℝ
          (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
        (coloopSet Vj).card ≤ c.sMax)
    (hc_ok : checkCellChainExt20 W_lo W_hi bPrior B_scen B_lower pddCtx hwTable rppTable c = true) :
    False := by
  let q : Fin 20 → ℝ := fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))
  have hq_pos : ∀ s, 0 < q s := fun s => speedWeightQuartic_pos _
  obtain ⟨z, bStar, hdet, hh_z, hb_pos, horth, hgs, hgauss, ht_kz, ht_hkz3⟩ :=
    exists_hkz3_gauss_flag_weighted_ortho_dual (by omega) hmr v hv.1 hprim q hq_pos h
  let tSeq : Fin m → ℝ := fun l => wNormSq q (bStar ⟨l.1, by omega⟩)
  let tBound : Fin m → ℝ := match c.mode with
    | .vor2D => fun i => dpVorPrefix tSeq i
    | .hkz3 => fun i => ∑ l ∈ Finset.Iic i, tSeq l
  unfold checkCellChainExt20 at hc_ok
  cases hhw_get : hwTable[c.hwIdx]? with
  | none => simp [hhw_get] at hc_ok
  | some hw =>
    simp only [hhw_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc_ok
    rcases hc_ok with ⟨⟨⟨⟨_, hr_le_n2, hm_pos, hm_le16, hmr_c, hhw_r, hinit_r, hinit_m,
      hX_posQ, hX_leQ⟩, hinit_ok⟩, hinit_fs⟩, hrounds_ok⟩
    have hm_eq_c : 19 - c.r = m := by omega
    rw [hm_eq_c] at hinit_m hinit_fs hrounds_ok
    have hhw_mem : hw ∈ hwTable := List.mem_of_getElem? hhw_get
    have hhw_ok : hw.check 20 W_lo W_hi none = true := (List.all_eq_true.mp hhw_all) hw hhw_mem
    have hH_pos : (0 : ℝ) < (hw.H_val : ℝ) := by
      unfold QuarticHWEntryIgnition.check at hhw_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhw_ok; exact_mod_cast hhw_ok.1.2.2
    have hX_pos : (0 : ℝ) < (c.initStage.row.X : ℝ) := by exact_mod_cast hX_posQ
    have hX_le : (4 * (20 : ℝ) ^ 2 / (hw.H_val : ℝ)) * D_cell ≤ (c.initStage.row.X : ℝ) := by
      have h1 : (4 * (20 : ℝ) ^ 2 * (c.dCell : ℝ)) ≤ (c.initStage.row.X : ℝ) * (hw.H_val : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr hX_leQ; push_cast at h'; exact h'
      have h2 : 4 * (20 : ℝ) ^ 2 * D_cell ≤ 4 * (20 : ℝ) ^ 2 * (c.dCell : ℝ) :=
        mul_le_mul_of_nonneg_left hD_le (by positivity)
      rw [div_mul_eq_mul_div, div_le_iff₀ hH_pos]; linarith
    have hrow_log_lt : ∀ (row : CellRowHkz3) (B_st : ℚ),
        row.r = r → row.m = m → row.X = c.initStage.row.X →
        c.mode.checkCellRow 20 B_st row = true →
        (∀ jIdx : Fin m, (row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        Real.log (speedProd v : ℝ) < (B_st : ℝ) := by
      intro row B_st hrr hrm hrX hrok hsat
      cases hmode : c.mode with
      | vor2D =>
        have hsec := hw.sectionBoundHoldsVor2D (by omega) hr1 hmr v hv.1 k₀ hmax z hdet bStar horth hgs
          ht_kz ht_hkz3 (fun i => dpVorPrefix tSeq i) (fun _ => le_rfl) h hh_li hh_v hh_z
          (hhw_r.trans hr_eq) hW_lo hW_hi (tailLeCtx := none) trivial hhw_ok hX_pos hD_nn hX_le hdetH_le
        have hsec_c : SectionBoundHoldsVor2D v row.r row.m row.X (fun i => dpVorPrefix tSeq ⟨i.1, by omega⟩) := by
          rw [hrr, hrX]; cases hrm; exact hsec
        have hsat_c : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤
            dpVorPrefix tSeq ⟨j.1, by omega⟩ := fun j => by
          simpa [LinearMetricW.listToFin, tBound, hmode] using hsat ⟨j.1, by omega⟩
        rw [hmode] at hrok; exact log_speedProd_lt_of_checkCellRowVor2D (by omega) v hsec_c hsat_c hrok
      | hkz3 =>
        have hsec := hw.sectionBoundHoldsHkz3 (by omega) hr1 hmr v hv.1 k₀ hmax z hdet bStar horth hgs
          ht_kz ht_hkz3 (fun i => ∑ l ∈ Finset.Iic i, tSeq l) (fun _ => le_rfl) h hh_li hh_v hh_z
          (hhw_r.trans hr_eq) hW_lo hW_hi (tailLeCtx := none) trivial hhw_ok hX_pos hD_nn hX_le hdetH_le
        have hsec_c : SectionBoundHoldsHkz3 v row.r row.m row.X
            (fun i => ∑ l ∈ Finset.Iic ⟨i.1, by omega⟩, tSeq l) := by
          rw [hrr, hrX]; cases hrm; exact hsec
        have hsat_c : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤
            ∑ l ∈ Finset.Iic ⟨j.1, by omega⟩, tSeq l := fun j => by
          simpa [LinearMetricW.listToFin, tBound, hmode] using hsat ⟨j.1, by omega⟩
        rw [hmode] at hrok; exact log_speedProd_lt_of_checkCellRowHkz3 (by omega) v hsec_c hsat_c hrok
    have hrow_prod_lb : ∀ (row : CellRowHkz3) (B_st : ℚ),
        row.m = m → c.mode.checkCellRow 20 B_st row = true →
        (∀ jIdx : Fin m, (row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        ((row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤ ∏ l : Fin m, tSeq l := by
      intro row B_st hrm hrok hsat
      cases hmode : c.mode with
      | vor2D =>
        rw [hmode] at hrok
        exact prod_lb_of_checkCellRowVor2D_ext20 hmr hb_pos ht_kz ht_hkz3 hrm hrok
          (fun i => by simpa [tBound, hmode] using hsat i)
      | hkz3 =>
        rw [hmode] at hrok
        exact prod_lb_of_checkCellRowHkz3 hmr hb_pos ht_kz ht_hkz3 hrm hrok
          (fun i => by simpa [tBound, hmode] using hsat i)
    have hinit_sat : ∀ jIdx : Fin m, (c.initStage.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx := by
      intro jIdx
      have hleQ := hinit_fs jIdx.1 jIdx.2
      have hleR : (c.initStage.row.Fs.getD jIdx.1 0 : ℝ) ≤
          (20 / 27 : ℝ) * ((Staged.flagFdelta 20 (jIdx.1 + 1) 0 : ℚ) : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr hleQ; push_cast at h'; exact h'
      cases hmode : c.mode with
      | vor2D =>
        have hlt := flagFdelta_zero_div_Cpw_lt_dpVor_quartic (n := 20) (j := jIdx.1 + 1) (by omega) (by omega)
          (by omega) hprev hv k₀ hmax z hdet bStar
          (fun i => hb_pos ⟨i.1, by omega⟩) (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
          (hgs_restrict (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
          (hgauss_restrict (by omega) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
        have hdp_eq : tBound jIdx = dpVor (fun i : Fin (jIdx.1 + 1) => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
          have h1 := dpVorPrefix_eq_dpVor_prefix (m := m) (j := jIdx.1 + 1) (by omega) (by omega) tSeq
          simpa [tBound, hmode, tSeq] using h1
        rw [hdp_eq]; exact hleR.trans hlt.le
      | hkz3 =>
        have hlt := flagFdelta_zero_div_Cpw_lt_sum_quartic (n := 20) (j := jIdx.1 + 1) (by omega) (by omega)
          (by omega) hprev hv k₀ hmax z hdet bStar
          (fun i => hb_pos ⟨i.1, by omega⟩) (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
          (hgs_restrict (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
          (hgauss_restrict (by omega) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
        have hsum_eq : tBound jIdx = ∑ i : Fin (jIdx.1 + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
          have h1 := sum_Iic_eq_sum_prefix tSeq jIdx
          simpa [tBound, hmode, tSeq] using h1
        rw [hsum_eq]; exact hleR.trans hlt.le
    have hwalk_round : ∀ (steps : List QuarticStageStepIgnition) (curr : QuarticStageRow)
        (bPriorCur B_end B_lb : ℚ), B_end ≤ B_lb →
        Real.log (speedProd v : ℝ) < (bPriorCur : ℝ) → (B_lb : ℝ) ≤ Real.log (speedProd v : ℝ) →
        curr.row.r = r → curr.row.m = m → curr.row.X = c.initStage.row.X →
        c.mode.checkCellRow 20 curr.B_stage curr.row = true →
        (∀ jIdx : Fin m, (curr.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        checkStageStepsExt20 c.mode c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
          bPriorCur B_end B_lb pddCtx rppTable curr steps = true → False := by
      intro steps
      induction steps with
      | nil =>
        intro curr bPriorCur B_end B_lb hBend _ hBlb hcr hcm hcX hcurr_ok hcurr_sat hlast
        unfold checkStageStepsExt20 at hlast
        have hBle : curr.B_stage ≤ B_end := decide_eq_true_eq.mp hlast
        have hlt_curr := hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcurr_ok hcurr_sat
        have hB_chain : (curr.B_stage : ℝ) ≤ (B_lb : ℝ) := Rat.cast_le.mpr (hBle.trans hBend)
        linarith
      | cons step rest ih =>
        intro curr bPriorCur B_end B_lb hBend hbPrior hBlb hcr hcm hcX hcurr_ok hcurr_sat hsteps
        unfold checkStageStepsExt20 at hsteps
        simp only [Bool.and_eq_true] at hsteps
        rcases hsteps with ⟨hstep_ok, hrest_ok⟩
        unfold checkStageStepExt20 at hstep_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hstep_ok
        rcases hstep_ok with ⟨⟨⟨hnext_r, hnext_m, hnext_X⟩, hnext_ok⟩, hadv_all⟩
        have hcurr_log : Real.log (speedProd v : ℝ) < (curr.B_stage : ℝ) :=
          hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcurr_ok hcurr_sat
        have hB0_log : Real.log (speedProd v : ℝ) < ((min bPriorCur curr.B_stage : ℚ) : ℝ) := by
          rw [Rat.cast_min]; exact lt_min hbPrior hcurr_log
        have hprod_lb := hrow_prod_lb curr.row curr.B_stage hcm hcurr_ok hcurr_sat
        have hnext_sat : ∀ jIdx : Fin m, (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx := by
          intro jIdx
          have hcoord := hadv_all jIdx.1 jIdx.2
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hcoord
          rcases hcoord with hmono | hadv_branch
          · exact (Rat.cast_le.mpr hmono).trans (hcurr_sat jIdx)
          · cases hfind : step.advances.find? (fun a => a.jIdx == jIdx.1) with
            | none => simp [hfind] at hadv_branch
            | some adv =>
              simp only [hfind, Bool.and_eq_true, decide_eq_true_eq] at hadv_branch
              rcases hadv_branch with ⟨hadv_j, hadv_ok⟩
              by_contra hlt_tb; push Not at hlt_tb
              unfold checkLevelAdvanceExt20 at hadv_ok
              cases hrpp_get : rppTable[adv.rppIdx]? with
              | none => simp [hrpp_get] at hadv_ok
              | some rpp =>
                simp only [hrpp_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hadv_ok
                rcases hadv_ok with ⟨⟨hrpp_j, hsMax_le, hFj_nn, hFj_le_4r2⟩, hs2_all⟩
                let j : ℕ := jIdx.1 + 1
                have hj1 : 1 ≤ j := by omega
                have hjm : j ≤ m := by omega
                have hjn2 : j ≤ 18 := by omega
                have hrpp_ok : rpp.check 20 W_lo W_hi none = true :=
                  (List.all_eq_true.mp hrpp_all) rpp (List.mem_of_getElem? hrpp_get)
                have hrpp_j_eq : rpp.j = j := by omega
                let B_int : Fin (j + 1) → Fin 20 → ℤ := fun l s =>
                  if hl : l.1 = 0 then (v s : ℤ) else z ⟨l.1 - 1, by omega⟩ s
                let Vj : Submodule ℝ (Fin 20 → ℝ) := Submodule.span ℝ
                  (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z ⟨i.1, by omega⟩ s : ℝ)))
                have hVj_props := flagSubspace_finrank_eq (by omega) (by omega : j ≤ 19) v z hdet
                have htb_nn : 0 ≤ tBound jIdx := by
                  cases hmode : c.mode with
                  | vor2D =>
                    have h1 := dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                    have h2 : tBound jIdx = dpVor (fun i : Fin j => tSeq ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode, tSeq, j] using h1
                    rw [h2]; exact dpVorAux_nonneg _ (fun i => hb_pos ⟨i.1, by omega⟩) j le_rfl
                  | hkz3 =>
                    simp only [tBound, hmode]; exact Finset.sum_nonneg fun l _ => (hb_pos ⟨l.1, by omega⟩).le
                let R : ℝ := Real.sqrt (tBound jIdx) / 2
                have hR0 : 0 ≤ R := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
                have hR_sq_tb : R ^ 2 = (1 / 4 : ℝ) * tBound jIdx := by
                  dsimp only [R]; rw [div_pow, Real.sq_sqrt htb_nn]; ring
                have hR_sq_Fj : R ^ 2 ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 := by
                  rw [hR_sq_tb]; linarith [hlt_tb.le]
                have hr_rad_nn : 0 ≤ (rpp.r_rad : ℝ) := by exact_mod_cast rpp.r_rad_nonneg hrpp_ok
                have hRR : R ≤ (rpp.r_rad : ℝ) := by
                  have h4r2 : tBound jIdx ≤ 4 * (rpp.r_rad : ℝ) ^ 2 := by
                    have h' := Rat.cast_le (K := ℝ).mpr hFj_le_4r2; push_cast at h'; exact hlt_tb.le.trans h'
                  have hsq_le : R ^ 2 ≤ (rpp.r_rad : ℝ) ^ 2 := by rw [hR_sq_tb]; linarith
                  nlinarith [sq_nonneg (R - (rpp.r_rad : ℝ))]
                have hround : ∀ θ ∈ Vj, ∃ z_sum : Fin 20 → ℤ,
                    (θ - fun s => (z_sum s : ℝ)) ∈ Vj ∧
                    wNormSq q (wProjOff q (fun s => (v s : ℝ)) (θ - fun s => (z_sum s : ℝ))) ≤ R ^ 2 := by
                  intro θ hθ
                  cases hmode : c.mode with
                  | vor2D =>
                    obtain ⟨z_sum, hmem, hnorm⟩ := nearest_plane_voronoi2d_weighted q hq_pos
                      (fun s => (v s : ℝ)) (fun i : Fin j => z ⟨i.1, by omega⟩) Vj
                      (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) le_rfl
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
                      (hgauss_restrict hjm q (fun s => (v s : ℝ)) z bStar (by omega) hgauss) hθ
                    have hdp_eq : tBound jIdx = dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
                      have h1 := dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                      simpa [tBound, hmode, tSeq, j] using h1
                    exact ⟨z_sum, hmem, by rw [hR_sq_tb, hdp_eq]; exact hnorm⟩
                  | hkz3 =>
                    obtain ⟨z_sum, hmem, hnorm⟩ := nearest_plane_weighted q hq_pos
                      (fun s => (v s : ℝ)) (fun i : Fin j => z ⟨i.1, by omega⟩) Vj
                      (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) le_rfl
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict (by omega) q (fun s => (v s : ℝ)) z bStar hgs) hθ
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      have h1 := sum_Iic_eq_sum_prefix tSeq jIdx; simpa [tBound, hmode, tSeq, j] using h1
                    exact ⟨z_sum, hmem, by rw [hR_sq_tb, hsum_eq]; exact hnorm⟩
                have hcol_Vj : (coloopSet Vj).card ≤ c.sMax := hcol_le z hh_z hdet j hj1 hjm
                have hS_le : (coloopSet Vj).card < j → (coloopSet Vj).card ≤ rpp.sMax :=
                  fun _ => hcol_Vj.trans hsMax_le
                obtain ⟨C, _, hC2, hC_le, hC_rk, hC_not_qC⟩ :=
                  rpp.rpp_closure_qC hj1 hjn2 hprev hv k₀ hmax B_int Vj hVj_props.1 hVj_props.2.1
                    hVj_props.2.2 hrpp_j_eq hS_le hR0 hRR hW_lo hW_hi (tailGeCtx := none) trivial hround hrpp_ok
                have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
                have hC_le_kMax : C.card ≤ (if c.sMax < j then 20 - j - 1 else 20 - j) := by
                  split_ifs with hsj
                  · exact card_lt_sub_of_rank_one_of_coloop_le (by omega) hsj Vj hVj_props.2.1 hcol_Vj C hC_le hC_rk
                  · exact hC_le
                have hshare_fn : ∀ (M_th2 : ℕ), 0 < M_th2 →
                    classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C ≤
                      ((C.gcd v : ℕ) : ℝ) ^ 2 *
                        (th2QuarticW M_th2 j W_hi (step.next.row.Fs.getD jIdx.1 0) (c.mode.etaSq j) : ℝ) := by
                  intro M_th2 hMth
                  cases hmode : c.mode with
                  | vor2D =>
                    have hdp_eq : tBound jIdx = dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
                      have h1 := dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                      simpa [tBound, hmode, tSeq, j] using h1
                    have hdp_le_Fj : dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) ≤
                        (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by rw [← hdp_eq]; exact hlt_tb.le
                    simpa [QuarticPoolMode.etaSq] using
                      classWeightShareQuartic_le_d_sq_th2_W_of_dpVor hMth (by omega) hj1 (by omega)
                        v hv.1 k₀ hmax z hdet bStar (fun l => hb_pos ⟨l.1, by omega⟩) horth hgs
                        C hC_ne hC_rk hW_hi hdp_le_Fj
                  | hkz3 =>
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      have h1 := sum_Iic_eq_sum_prefix tSeq jIdx; simpa [tBound, hmode, tSeq, j] using h1
                    have hsum_le_Fj : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) ≤
                        (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by rw [← hsum_eq]; exact hlt_tb.le
                    simpa [QuarticPoolMode.etaSq] using
                      classWeightShareQuartic_le_d_sq_th2_W hMth (by omega) hj1 (by omega)
                        v hv.1 k₀ hmax z hdet bStar horth hgs C hC_ne hC_rk hW_hi hsum_le_Fj
                have hj_eq_adv : adv.jIdx + 1 = j := by omega
                have hk_off : C.card - 2 < (if c.sMax < adv.jIdx + 1 then 20 - (adv.jIdx + 1) - 1 else 20 - (adv.jIdx + 1)) - 1 := by
                  rw [hj_eq_adv]; omega
                have hk_branch := hs2_all (C.card - 2) hk_off
                have hk_eq_add : C.card - 2 + 2 = C.card := by omega
                rw [hk_eq_add] at hk_branch
                simp only [Bool.or_eq_true] at hk_branch
                rcases hk_branch with ht3w_ok | hs2_branch
                · refine hC_not_qC 2 (fun i _ => ?_) (t3w_fj_closed_of_check hR0 hR_sq_Fj ht3w_ok)
                  exact speedWeightQuartic_le_qMax ((div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax i))
                · cases hw_find : adv.s2Certs.find? (fun p => p.1 == C.card) with
                  | none => simp [hw_find] at hs2_branch
                  | some pw =>
                    simp only [hw_find] at hs2_branch
                    have hprod_pos : 0 < ∏ l : Fin m, tSeq l := Finset.prod_pos fun l _ => hb_pos ⟨l.1, by omega⟩
                    cases hw_c : pw.2 with
                    | dmax M_th2 row =>
                      rw [hw_c] at hs2_branch
                      simp only [checkStage2WitnessExt20, Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                      rcases hs2_branch with ⟨⟨hMth_pos, hk1, hkn, he_lt, hp_pos, hlamQ⟩, hrow_dmax⟩
                      have hlam_le := lamHi_le_of_prod_lb_ext20 hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                      rw [hr_eq, hj_eq_adv] at hrow_dmax
                      have hd_le : C.gcd v ≤ subsetDmaxTable20Ext.getD (20 - C.card) 1 :=
                        gcd_le_subsetDmax20Ext hprev hv.1 hprim hv.2 (20 - C.card) he_lt C
                          (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                      exact stage2_lagrange_dmax_eta_closed (by omega) hmr v hv.1 k₀ hmax z hdet
                        bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi
                        hd_le (hshare_fn M_th2 hMth_pos) hlam_le hBlb hrow_dmax
                    | pdd M_th2 row =>
                      rw [hw_c] at hs2_branch
                      cases hpdd_eq : pddCtx with
                      | none => simp [checkStage2WitnessExt20, QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩
                        rw [hpdd_eq] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        simp only [checkStage2WitnessExt20, QuarticStage2WitnessIgnition.check, hpdd_eq,
                          Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                        rcases hs2_branch with ⟨⟨hMth_pos, hp_pos, hlamQ⟩, hrow_pdd⟩
                        have hlam_le := lamHi_le_of_prod_lb_ext20 hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                        rw [hr_eq, hj_eq_adv] at hrow_pdd
                        exact stage2_lagrange_pdd_eta_closed (by omega) hmr v hv.1 k₀ hmax
                          Q_pdd hQ_pdd hNQ_pdd facs hfacs_pdd hdvd_pdd z hdet bStar horth hgs
                          h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi
                          (hshare_fn M_th2 hMth_pos) hlam_le hB0_log hBlb hrow_pdd
                    | rhoT3wDmax M_th2 =>
                      rw [hw_c] at hs2_branch
                      simp only [checkStage2WitnessExt20, Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                      rcases hs2_branch with ⟨he_lt, hrho_ok⟩
                      rw [hj_eq_adv] at hrho_ok
                      have hMth_pos : 0 < M_th2 := by
                        unfold checkStage2RhoT3wEtaQ at hrho_ok; exact (decide_eq_true_eq.mp hrho_ok).2.2.2.2.1
                      have hd_le : C.gcd v ≤ subsetDmaxTable20Ext.getD (20 - C.card) 1 :=
                        gcd_le_subsetDmax20Ext hprev hv.1 hprim hv.2 (20 - C.card) he_lt C
                          (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                      exact stage2_rhoT3w_eta_closed hv.1 k₀ hmax C rfl hR0 hR_sq_Fj hW_hi hd_le
                        (hshare_fn M_th2 hMth_pos) hC_not_qC hrho_ok
                    | rhoT3wPdd M_th2 row =>
                      rw [hw_c] at hs2_branch
                      cases hpdd_eq : pddCtx with
                      | none => simp [checkStage2WitnessExt20, QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩; rw [hpdd_eq] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        simp only [checkStage2WitnessExt20, QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                        rw [hj_eq_adv] at hs2_branch
                        have hMth_pos : 0 < M_th2 := by
                          unfold checkStage2RhoT3wPddRowEtaQ checkStage2RhoT3wEtaQ at hs2_branch
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2_branch; exact hs2_branch.2.2.2.2.2.1
                        exact stage2_rhoT3w_pdd_eta_closed v hv.1 k₀ hmax Q_pdd hQ_pdd hNQ_pdd
                          facs hfacs_pdd hdvd_pdd C rfl hR0 hR_sq_Fj hW_hi
                          (hshare_fn M_th2 hMth_pos) hC_not_qC hB0_log hs2_branch
                    | pddLadder M_th2 row =>
                      rw [hw_c] at hs2_branch
                      cases hpdd_eq : pddCtx with
                      | none => simp [checkStage2WitnessExt20, hpdd_eq] at hs2_branch
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩; rw [hpdd_eq] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        simp only [checkStage2WitnessExt20, hpdd_eq,
                          Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs2_branch
                        rcases hs2_branch with ⟨⟨⟨⟨⟨hMth_pos, hp_pos⟩, hlam_allQ⟩, ⟨hk2, _⟩⟩, htop_ok⟩, hbuckets⟩
                        rw [hr_eq, hj_eq_adv] at hbuckets
                        have hlam_all : ∀ b ∈ row.buckets, D_cell / (∏ i : Fin m, tSeq i) ≤ (b.lamHi : ℝ) :=
                          fun b hb => lamHi_le_of_prod_lb_ext20 hD_nn hD_le hp_pos hprod_pos hprod_lb (hlam_allQ b hb)
                        by_cases hge_g : row.gTop ≤ C.gcd v
                        · cases htp : row.topPdd with
                          | none =>
                            rw [htp] at htop_ok
                            rcases decide_eq_true_eq.mp htop_ok with ⟨hk1, hkn, he_lt, hgTop_eq⟩
                            have hdle : C.gcd v ≤ subsetDmaxTable20Ext.getD (20 - C.card) 1 :=
                              gcd_le_subsetDmax20Ext hprev hv.1 hprim hv.2 (20 - C.card) he_lt C (by omega)
                                (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                            omega
                          | some tc =>
                            rcases tc with ⟨mT, kT, cT, dT⟩
                            rw [htp] at htop_ok
                            have hlt_p := pdd_log_gt_of_checkPddLogCertQ v hv.1 Q_pdd hQ_pdd hNQ_pdd
                              facs hfacs_pdd hdvd_pdd C rfl hge_g htop_ok
                            linarith
                        · have hd_pos : 1 ≤ C.gcd v := by
                            rcases hC_ne with ⟨i₀, hi₀⟩
                            exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hi₀) (hv.1 i₀)
                          rcases exists_bucket_of_checkPddLadderBucketsEtaQ hd_pos (by omega) hbuckets with
                            ⟨b, hb_mem, hdlo_le, hdhi_ge, hpdd_ok, hdrow_ok⟩
                          have hb_lb : (b.bLower : ℝ) ≤ Real.log (speedProd v : ℝ) := by
                            by_cases h1 : b.dLo ≤ 1
                            · simp only [h1, ↓reduceIte] at hpdd_ok
                              exact (Rat.cast_le (K := ℝ).mpr hpdd_ok).trans hBlb
                            · simp only [h1, ↓reduceIte] at hpdd_ok
                              exact (pdd_log_gt_of_checkPddLogCertQ v hv.1 Q_pdd hQ_pdd hNQ_pdd
                                facs hfacs_pdd hdvd_pdd C rfl hdlo_le hpdd_ok).le
                          let drow : Stage2LagrangeDmaxRow := ⟨b.lagBound, b.isSharp, b.splitCerts, b.lamHi, b.uCert⟩
                          exact stage2_lagrange_dmax_eta_closed (row := drow) (by omega) hmr v hv.1 k₀ hmax z hdet bStar horth hgs
                            h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi hdhi_ge (hshare_fn M_th2 hMth_pos)
                            (hlam_all b hb_mem) hb_lb hdrow_ok
                    | wComplDmax M_th2 =>
                      rw [hw_c] at hs2_branch
                      simp only [checkStage2WitnessExt20, Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                      rcases hs2_branch with ⟨he_lt, hwc_ok⟩
                      rw [hj_eq_adv] at hwc_ok
                      have hMth_pos : 0 < M_th2 := by
                        unfold checkStage2WComplEtaQ at hwc_ok; exact (decide_eq_true_eq.mp hwc_ok).2.2.2.2.1
                      have hd_le : C.gcd v ≤ subsetDmaxTable20Ext.getD (20 - C.card) 1 :=
                        gcd_le_subsetDmax20Ext hprev hv.1 hprim hv.2 (20 - C.card) he_lt C
                          (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                      exact stage2_wCompl_eta_closed hv.1 k₀ hmax C rfl hW_lo hd_le
                        (hshare_fn M_th2 hMth_pos) hwc_ok
                    | wComplPdd M_th2 row =>
                      rw [hw_c] at hs2_branch
                      cases hpdd_eq : pddCtx with
                      | none => simp [checkStage2WitnessExt20, QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩; rw [hpdd_eq] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        simp only [checkStage2WitnessExt20, QuarticStage2WitnessIgnition.check, hpdd_eq] at hs2_branch
                        rw [hj_eq_adv] at hs2_branch
                        have hMth_pos : 0 < M_th2 := by
                          unfold checkStage2WComplPddRowEtaQ checkStage2WComplEtaQ at hs2_branch
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2_branch; exact hs2_branch.2.2.2.2.2.1
                        exact stage2_wCompl_pdd_eta_closed v hv.1 k₀ hmax Q_pdd hQ_pdd hNQ_pdd
                          facs hfacs_pdd hdvd_pdd C rfl hW_lo
                          (hshare_fn M_th2 hMth_pos) hB0_log hs2_branch
                    | coloopComplement =>
                      rw [hw_c] at hs2_branch
                      simp only [checkStage2WitnessExt20, QuarticStage2WitnessIgnition.check, decide_eq_true_eq] at hs2_branch
                      rcases hs2_branch with ⟨hC_eq, hsj⟩
                      rw [hj_eq_adv] at hC_eq hsj
                      have hge := coloopSet_card_ge_of_rank_one_max_card (by omega) Vj hVj_props.2.1 C hC_eq hC_rk
                      omega
        exact ih step.next bPriorCur B_end B_lb hBend hbPrior hBlb
          (hnext_r.trans hr_eq) hnext_m hnext_X hnext_ok hnext_sat hrest_ok
    have hinit_log : Real.log (speedProd v : ℝ) < (c.initStage.B_stage : ℝ) :=
      hrow_log_lt c.initStage.row c.initStage.B_stage (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat
    have hbPrior0_log : Real.log (speedProd v : ℝ) < ((effBPrior bPrior c.initStage.B_stage : ℚ) : ℝ) := by
      cases bPrior with
      | none => exact hinit_log
      | some bp => simp only [effBPrior, Rat.cast_min]; exact lt_min hprior_glob hinit_log
    have hwalk_rounds : ∀ (rounds : List QuarticLadderRoundIgnition) (bPriorCur : ℚ),
        Real.log (speedProd v : ℝ) < (bPriorCur : ℝ) →
        checkLadderRoundsExt20 c.mode c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
          B_scen B_lower pddCtx rppTable c.initStage c.steps bPriorCur rounds = true → False := by
      intro rounds
      induction rounds with
      | nil =>
        intro bPriorCur hbPrior hfinal
        unfold checkLadderRoundsExt20 at hfinal
        exact hwalk_round c.steps c.initStage bPriorCur B_scen B_lower hB_scen hbPrior hlog_lb
          (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat hfinal
      | cons rd rest ih =>
        intro bPriorCur hbPrior hrd_rest
        unfold checkLadderRoundsExt20 at hrd_rest
        simp only [Bool.and_eq_true] at hrd_rest
        rcases hrd_rest with ⟨hrd_ok, hrest_ok⟩
        have hlt_mid : Real.log (speedProd v : ℝ) < (rd.B_mid : ℝ) := by
          by_contra hge; push Not at hge
          exact hwalk_round rd.steps c.initStage bPriorCur rd.B_mid rd.B_mid le_rfl hbPrior hge
            (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat hrd_ok
        have hlt_min : Real.log (speedProd v : ℝ) < ((min bPriorCur rd.B_mid : ℚ) : ℝ) := by
          rw [Rat.cast_min]; exact lt_min hbPrior hlt_mid
        exact ih (min bPriorCur rd.B_mid) hlt_min hrest_ok
    exact hwalk_rounds c.rounds (effBPrior bPrior c.initStage.B_stage) hbPrior0_log hrounds_ok

theorem log_speedProd_lt_of_round_ext20 {r_hi : ℕ} (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ 18)
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound 20 cap)
    (chains : List WIntervalChainIgnition) (bPrior : Option ℚ) (B_scen B_next : ℚ) (hB_scen : B_scen ≤ B_next)
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hcover : checkWCoverQuartic 20 (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains, checkWIntervalChainExt20 r_hi cap bPrior B_scen B_next pddCtx iv = true)
    {v : Fin 20 → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (hpdd : PddContextValidIgnition v pddCtx) (hprior : bPriorValid v bPrior) :
    Real.log (speedProd v : ℝ) < (B_next : ℝ) := by
  by_contra hge; push Not at hge
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmax : ∀ i : Fin 20, v i ≤ v k₀ := fun i => hk₀_max i (Finset.mem_univ i)
  let M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin 20 → ℝ := fun i => (v i : ℝ) / M
  have hu_bounds : ∀ i : Fin 20, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hM_pos, (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax i))⟩
  have hW_bounds := totalWQuartic_bounds hu_bounds k₀ (div_self hM_pos.ne')
  rcases exists_mem_of_checkWCoverQuartic hcover hW_bounds.1 (by linarith [hW_bounds.2]) with ⟨I, hI_map, hW_lo, hW_hi⟩
  rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
  have hiv_ok := hchains iv hiv_mem
  unfold checkWIntervalChainExt20 at hiv_ok
  simp only [Bool.and_eq_true] at hiv_ok
  rcases hiv_ok with ⟨⟨⟨⟨hhw_all, hrpp_all⟩, hcov_ok⟩, hcells_all⟩, hover_ok⟩
  unfold checkCapCoverIgnition at hcov_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcov_ok
  rcases hcov_ok with ⟨⟨⟨hcap0, _, _⟩, hcov_active⟩, hover_r, hover_d, hover_s⟩
  rcases exists_dual_basis_of_hasCapSound_or_overflow (by omega) hr_hi1 hr_hi_le cap hcap hcap0 hprev hv with
    ⟨r, a, b, h_raw, hr1, hr_le, hRa, ha_le, hcap_ne, hb_li, hb_v, hb_span, hsupp_a, hdet_le⟩ |
    ⟨h_over, hover_li, hover_v, hover_det⟩
  · have hcov_ra := hcov_active (r - 1) (by omega) (a - (r + 1)) (by omega)
    have hr_sub : r - 1 + 1 = r := by omega
    rw [hr_sub] at hcov_ra
    have ha_sub' : r + 1 + (a - (r + 1)) = a := by omega
    rw [ha_sub'] at hcov_ra
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hcov_ra
    rcases hcov_ra with h0 | ⟨c, hc_mem, hc_r, hc_d, hc_s⟩
    · exact (hcap_ne h0).elim
    · have hc_ok := (List.all_eq_true.mp hcells_all) c hc_mem
      have hmr : (19 - r) + r = 19 := by omega
      have hcol_le : ∀ (z : Fin 19 → (Fin 20 → ℤ)),
          (∀ (c₀ : Fin r) (l : Fin (19 - r)), ∑ i : Fin 20, b c₀ i * z ⟨l.1, by omega⟩ i = 0) →
          |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
          ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ 19 - r),
            let Vj : Submodule ℝ (Fin 20 → ℝ) := Submodule.span ℝ
              (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
            (coloopSet Vj).card ≤ c.sMax := by
        intro z hb_z _ j _hj1 hjm Vj
        have hb_orth_V : ∀ (c₀ : Fin r), ∀ w ∈ Vj, ∑ k : Fin 20, (b c₀ k : ℝ) * w k = 0 := by
          intro c₀ w hw
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · rintro _ (rfl | ⟨l, rfl⟩)
            · have hvZ : ∑ k : Fin 20, (b c₀ k : ℝ) * (v k : ℝ) = 0 := by exact_mod_cast hb_v c₀
              exact hvZ
            · have hzZ : ∑ k : Fin 20, (b c₀ k : ℝ) * (z ⟨l.1, by omega⟩ k : ℝ) = 0 := by
                exact_mod_cast hb_z c₀ ⟨l.1, by omega⟩
              exact hzZ
          · simp
          · intro x y _ _ hx hy; simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]; rw [hx, hy, add_zero]
          · intro s x _ hx; simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]; rw [hx, mul_zero]
        exact (coloopSet_card_le_of_dual_supp Vj b h_raw hb_orth_V hb_span hsupp_a).trans hc_s
      exact cell_chain_contradiction_ext20 hr1 hmr hprev hv hprim k₀ hmax b hb_li hb_v
        (Nat.cast_nonneg (cap r a)) hdet_le hW_lo hW_hi hB_scen hprior hge hpdd hhw_all hrpp_all
        hc_r (Nat.cast_le.mpr hc_d) hcol_le hc_ok
  · have hmr : (19 - r_hi) + r_hi = 19 := by omega
    have hcol_over : ∀ (z : Fin 19 → (Fin 20 → ℤ)),
        (∀ (c₀ : Fin r_hi) (l : Fin (19 - r_hi)), ∑ i : Fin 20, h_over c₀ i * z ⟨l.1, by omega⟩ i = 0) →
        |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
        ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ 19 - r_hi),
          let Vj : Submodule ℝ (Fin 20 → ℝ) := Submodule.span ℝ
            (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
          (coloopSet Vj).card ≤ iv.overflowCell.sMax := by
      intro z _ hdet j _hj1 hjm Vj
      have hVj_props := flagSubspace_finrank_eq (by omega) (by omega : j ≤ 19) v z hdet
      have hle_j := coloopSet_card_le_of_pos_mem (by omega) Vj hVj_props.2.1 hv.1 hVj_props.2.2
      omega
    exact cell_chain_contradiction_ext20 hr_hi1 hmr hprev hv hprim k₀ hmax h_over hover_li hover_v
      (Nat.cast_nonneg ((maxOddLe 20) ^ r_hi)) hover_det hW_lo hW_hi hB_scen hprior hge hpdd hhw_all hrpp_all
      hover_r (Nat.cast_le.mpr hover_d) hcol_over hover_ok

private theorem checkStage2WitnessExt20_mono_NQ {mode : QuarticPoolMode} {k r m j dCell sMax pPrevNat N1 N2 : ℕ}
    (hN : N1 ≤ N2) {facs : List (ℕ × ℕ)} {W_lo W_hi Fj B0 B_lower : ℚ}
    {w : QuarticStage2WitnessIgnition}
    (h : checkStage2WitnessExt20 mode k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower (some (N1, facs)) w = true)
    (hstd : ∀ w' : QuarticStage2WitnessIgnition,
      w'.check mode 20 k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower (some (N1, facs)) = true →
      w'.check mode 20 k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower (some (N2, facs)) = true) :
    checkStage2WitnessExt20 mode k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower (some (N2, facs)) w = true := by
  cases w with
  | dmax _ _ => exact h
  | rhoT3wDmax _ => exact h
  | wComplDmax _ => exact h
  | pdd _ _ => exact hstd (.pdd _ _) h
  | rhoT3wPdd _ _ => exact hstd (.rhoT3wPdd _ _) h
  | pddLadder M_th2 row =>
    simp only [checkStage2WitnessExt20, Bool.and_eq_true] at h ⊢
    refine ⟨⟨h.1.1, ?_⟩, checkPddLadderBucketsEtaQ_mono_NQ hN h.2⟩
    cases htp : row.topPdd with
    | none => simpa [htp] using h.1.2
    | some tc =>
      rcases tc with ⟨mT, kT, cT, dT⟩
      simp only [htp] at h ⊢
      exact checkPddLogCertQ_mono_NQ hN h.1.2
  | wComplPdd _ _ => exact hstd (.wComplPdd _ _) h
  | coloopComplement => exact h

private theorem levelAdvanceExt20_mono_NQ {mode : QuarticPoolMode} {r m dCell sMax pPrevNat N1 N2 : ℕ} (hN : N1 ≤ N2)
    {facs : List (ℕ × ℕ)} {W_lo W_hi Fj B0 B_lower : ℚ}
    {rppTable : List QuarticRppEntryIgnition} {adv : QuarticLevelAdvanceIgnition}
    (h : checkLevelAdvanceExt20 mode r m dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower (some (N1, facs)) rppTable adv = true)
    (hstd : ∀ (k j : ℕ) (w' : QuarticStage2WitnessIgnition),
      w'.check mode 20 k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower (some (N1, facs)) = true →
      w'.check mode 20 k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower (some (N2, facs)) = true) :
    checkLevelAdvanceExt20 mode r m dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower (some (N2, facs)) rppTable adv = true := by
  unfold checkLevelAdvanceExt20 at h ⊢
  cases hrpp : rppTable[adv.rppIdx]? with
  | none => simp [hrpp] at h
  | some rpp =>
    simp only [hrpp, Bool.and_eq_true, List.all_eq_true] at h ⊢
    refine ⟨h.1, fun off hoff => ?_⟩
    have h1 := h.2 off hoff
    simp only [Bool.or_eq_true] at h1 ⊢
    rcases h1 with ht3 | hs2
    · exact Or.inl ht3
    · right
      cases hf : adv.s2Certs.find? (fun p => p.1 == off + 2) with
      | none => simp [hf] at hs2
      | some pw =>
        simp only [hf] at hs2 ⊢
        exact checkStage2WitnessExt20_mono_NQ hN hs2 (hstd (off + 2) (adv.jIdx + 1))

private theorem stageStepsExt20_mono_NQ {mode : QuarticPoolMode} {r m dCell sMax N1 N2 : ℕ} (hN : N1 ≤ N2)
    {facs : List (ℕ × ℕ)} {X W_lo W_hi bPrior B_end B_lower : ℚ}
    {rppTable : List QuarticRppEntryIgnition}
    (hstd : ∀ (k j pPrev : ℕ) (Fj B0 : ℚ) (w' : QuarticStage2WitnessIgnition),
      w'.check mode 20 k r m j dCell sMax pPrev W_lo W_hi Fj B0 B_lower (some (N1, facs)) = true →
      w'.check mode 20 k r m j dCell sMax pPrev W_lo W_hi Fj B0 B_lower (some (N2, facs)) = true) :
    ∀ {curr : QuarticStageRow} {steps : List QuarticStageStepIgnition},
      checkStageStepsExt20 mode r m dCell sMax X W_lo W_hi bPrior B_end B_lower (some (N1, facs)) rppTable curr steps = true →
      checkStageStepsExt20 mode r m dCell sMax X W_lo W_hi bPrior B_end B_lower (some (N2, facs)) rppTable curr steps = true
  | _, [], h => h
  | curr, step :: rest, h => by
    unfold checkStageStepsExt20 at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨?_, stageStepsExt20_mono_NQ hN hstd h.2⟩
    have hs := h.1
    unfold checkStageStepExt20 at hs ⊢
    simp only [Bool.and_eq_true, List.all_eq_true] at hs ⊢
    refine ⟨hs.1, fun jIdx hj => ?_⟩
    have h1 := hs.2 jIdx hj
    simp only [Bool.or_eq_true] at h1 ⊢
    rcases h1 with hle | hadv
    · exact Or.inl hle
    · right
      cases hf : step.advances.find? (fun a => a.jIdx == jIdx) with
      | none => simp [hf] at hadv
      | some adv =>
        simp only [hf, Bool.and_eq_true] at hadv ⊢
        exact ⟨hadv.1, levelAdvanceExt20_mono_NQ hN hadv.2
          (fun k j w' hw => hstd k j (curr.row.PsNat.getD (m - 1) 0) (step.next.row.Fs.getD jIdx 0) (min bPrior curr.B_stage) w' hw)⟩

private theorem ladderRoundsExt20_mono_NQ {mode : QuarticPoolMode} {r m dCell sMax N1 N2 : ℕ} (hN : N1 ≤ N2)
    {facs : List (ℕ × ℕ)} {X W_lo W_hi B_scen B_lower : ℚ}
    {rppTable : List QuarticRppEntryIgnition} {initStage : QuarticStageRow}
    {finalSteps : List QuarticStageStepIgnition}
    (hstd : ∀ (k j pPrev : ℕ) (Fj B0 B_lb : ℚ) (w' : QuarticStage2WitnessIgnition),
      w'.check mode 20 k r m j dCell sMax pPrev W_lo W_hi Fj B0 B_lb (some (N1, facs)) = true →
      w'.check mode 20 k r m j dCell sMax pPrev W_lo W_hi Fj B0 B_lb (some (N2, facs)) = true) :
    ∀ {bPrior : ℚ} {rounds : List QuarticLadderRoundIgnition},
      checkLadderRoundsExt20 mode r m dCell sMax X W_lo W_hi B_scen B_lower (some (N1, facs)) rppTable initStage finalSteps bPrior rounds = true →
      checkLadderRoundsExt20 mode r m dCell sMax X W_lo W_hi B_scen B_lower (some (N2, facs)) rppTable initStage finalSteps bPrior rounds = true
  | _, [], h => stageStepsExt20_mono_NQ hN (fun k j pPrev Fj B0 => hstd k j pPrev Fj B0 B_lower) h
  | _, rd :: rest, h => by
    unfold checkLadderRoundsExt20 at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨stageStepsExt20_mono_NQ hN (fun k j pPrev Fj B0 => hstd k j pPrev Fj B0 rd.B_mid) h.1,
      ladderRoundsExt20_mono_NQ hN hstd h.2⟩

theorem intervalChainExt20_mono_NQ {r_hi N1 N2 : ℕ} (hN : N1 ≤ N2)
    {cap : ℕ → ℕ → ℕ} {bPrior : Option ℚ} {B_scen B_lower : ℚ} {facs : List (ℕ × ℕ)} {iv : WIntervalChainIgnition}
    (hstd : ∀ (mode : QuarticPoolMode) (k r m j dCell sMax pPrev : ℕ) (W_lo W_hi Fj B0 B_lb : ℚ)
      (w' : QuarticStage2WitnessIgnition),
      w'.check mode 20 k r m j dCell sMax pPrev W_lo W_hi Fj B0 B_lb (some (N1, facs)) = true →
      w'.check mode 20 k r m j dCell sMax pPrev W_lo W_hi Fj B0 B_lb (some (N2, facs)) = true)
    (h : checkWIntervalChainExt20 r_hi cap bPrior B_scen B_lower (some (N1, facs)) iv = true) :
    checkWIntervalChainExt20 r_hi cap bPrior B_scen B_lower (some (N2, facs)) iv = true := by
  have hcell : ∀ c : QuarticCellChainIgnitionCert,
      checkCellChainExt20 iv.lo iv.hi bPrior B_scen B_lower (some (N1, facs)) iv.hwTable iv.rppTable c = true →
      checkCellChainExt20 iv.lo iv.hi bPrior B_scen B_lower (some (N2, facs)) iv.hwTable iv.rppTable c = true := by
    intro c hc
    unfold checkCellChainExt20 at hc ⊢
    cases hhw : iv.hwTable[c.hwIdx]? with
    | none => simp [hhw] at hc
    | some hw =>
      simp only [hhw, Bool.and_eq_true] at hc ⊢
      exact ⟨hc.1, ladderRoundsExt20_mono_NQ hN (fun k j pPrev Fj B0 B_lb => hstd c.mode k c.r (19 - c.r) j c.dCell c.sMax pPrev iv.lo iv.hi Fj B0 B_lb) hc.2⟩
  unfold checkWIntervalChainExt20 at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, fun c hc => hcell c (h.1.2 c hc)⟩, hcell iv.overflowCell h.2⟩

end ExtDmax20PhaseA
"""


def emit_sound_lean_module(
    k: int, n: int, r_hi: int,
    b_scen: Fraction, b_target: Fraction,
    n_q_min: int, nq_cert: Tuple[int, int, Fraction],
    calc_table: List[Dict[str, Any]],
    rounds_solved: List[Dict[str, Any]],
    prime_certs: Dict[str, Dict[str, Any]],
    out_path: Path,
) -> Dict[str, Any]:
    """Emit complete pure-kernel `LonelyRunner/Sieve/StagedCellsW17Sound{20,21}.lean`."""
    mod_name = f"StagedCellsW17Sound{k}"
    genum_def = f"genumCaps{n}_w16"
    sc_def = f"scCapConeV3_{n}"
    sc_sound = f"SpecConeSound.scCapConeV3_{n}_sound_upTo"

    # Collect actually used calc_table tags, unique lmin/lmout certs, and global stats across all global rounds
    used_tags = set()
    lmin_name: Dict[Tuple[Any, ...], str] = {}
    lmin_defs: List[Tuple[str, Dict[str, Any]]] = []
    lmout_name: Dict[Tuple[Any, ...], str] = {}
    lmout_defs: List[Tuple[str, Dict[str, Any]]] = []

    def reg_lmin(cert: Dict[str, Any]) -> None:
        key = _lag_min_key(cert)
        if key not in lmin_name:
            nm = f"lmin_{n}_{len(lmin_defs)}"
            lmin_name[key] = nm
            lmin_defs.append((nm, cert))

    def reg_lmout(cert: Dict[str, Any]) -> None:
        key = _lag_min_key(cert)
        if key not in lmout_name:
            nm = f"lmout_{n}_{len(lmout_defs)}"
            lmout_name[key] = nm
            lmout_defs.append((nm, cert))

    total_regions = 0
    total_ivs = 0
    total_cells = 0
    total_rpp = 0
    total_cell_rounds = 0
    total_splits = 0
    hkz3_cells = 0
    w_counts: Dict[str, int] = {}
    for grd in rounds_solved:
        total_regions += len(grd["regions"])
        for reg in grd["regions"]:
            for lay in reg["layers"]:
                for iv in lay["ivs"]:
                    total_ivs += 1
                    total_rpp += len(iv["rppTable"])
                    for hw in iv["hwTable"]:
                        if hw["mode"] != "tail_cut2":
                            used_tags.add(hw["tag"])
                    for c in iv["cells"] + [iv["overflowCell"]]:
                        total_cells += 1
                        total_cell_rounds += len(c["rounds"])
                        if c["mode"] == "hkz3":
                            hkz3_cells += 1
                        for st in [s for rd in c["rounds"] for s in rd["steps"]] + c["steps"]:
                            for adv in st["advances"]:
                                for _, w in adv["s2Certs"]:
                                    knd = w["kind"]
                                    w_counts[knd] = w_counts.get(knd, 0) + 1
                                    if knd in ("dmax", "pdd"):
                                        total_splits += len(w["row"]["splitCerts"])
                                        for sc in w["row"]["splitCerts"]:
                                            reg_lmin(sc["minC"]); reg_lmout(sc["moutC"])
                                            reg_lmin(sc["minE"]); reg_lmout(sc["moutE"])
                                    elif knd == "pddLadder":
                                        for bkt in w["buckets"]:
                                            total_splits += len(bkt["row"]["splitCerts"])
                                            for sc in bkt["row"]["splitCerts"]:
                                                reg_lmin(sc["minC"]); reg_lmout(sc["moutC"])
                                                reg_lmin(sc["minE"]); reg_lmout(sc["moutE"])

    lines: List[str] = []
    lines.append("module")
    lines.append("")
    lines.append("public import LonelyRunner.Sieve.QuarticIgnitionBridge")
    lines.append("public import LonelyRunner.Sieve.SpecConeSound")
    lines.append("public import LonelyRunner.Sieve.GenumCapsW16HighR6")
    lines.append("")
    lines.append("@[expose] public section")
    lines.append("")
    lines.append("/-!")
    lines.append(f"# Pure-Kernel 100%-Sound `W17Quartic` Ignition Certificate (`k = {k}`, `n = {n}`, Track `G`, ZERO `hcell`, ZERO `hcone`)")
    lines.append("")
    lines.append(f"Generated deterministically by `scripts/emit_w17_sound_k20_21.py` (`k = {k}`, `n = {n}`).")
    lines.append(f"- `r_hi = {r_hi}` (`a`-coupled `oddHadamardCap` on `r = 12..{r_hi}` + explicit overflow `(r_hi, (maxOddLe {n})^{r_hi})`).")
    lines.append(f"- `B_scen = {float(b_scen):.4f}` (`{b_scen}`), `B_target = {float(b_target):.4f}` (`{b_target}`).")
    lines.append(f"- `{len(rounds_solved)}` global round(s), `{total_regions}` regions, `{total_ivs}` intervals, `{total_cells}` merged cell chains (`{total_rpp}` `rppTable` entries, `{hkz3_cells}` HKZ-3 cells, `{total_cell_rounds}` per-cell inner rounds, `{total_splits}` Lagrange splits).")
    lines.append(f"- Stage-2 witness distribution: `{w_counts}`.")
    lines.append("- Strictly standard axioms `[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `native_decide`, ZERO `hcell`, ZERO `hcone`.")
    lines.append("-/")
    lines.append("")
    lines.append(f"namespace LonelyRunner.{mod_name}")
    lines.append("")
    lines.append("open scoped BigOperators Matrix")
    lines.append("open LonelyRunner")
    lines.append("open LonelyRunner.WeightedRounding")
    lines.append("open LonelyRunner.Staged")
    lines.append("open LonelyRunner.FlagGeometry")
    lines.append("open LonelyRunner.LinearMetricW")
    lines.append("open LonelyRunner.Hkz3Pooling")
    lines.append("open LonelyRunner.GenumCaps")
    lines.append("open LonelyRunner.GenumCapsExtra")
    lines.append("open LonelyRunner.Voronoi2DPooling")
    lines.append("open LonelyRunner.TorusRpp")
    lines.append("open LonelyRunner.ColoopLambdaShift")
    lines.append("open LonelyRunner.QuarticSharpCore")
    lines.append("open LonelyRunner.PddWaste")
    lines.append("open LonelyRunner.FlagDispatch")
    lines.append("open LonelyRunner.LemmaWPlus")
    lines.append("open LonelyRunner.QuarticColoopBridge")
    lines.append("open LonelyRunner.QuarticFlagDispatch")
    lines.append("open LonelyRunner.QuarticFlagDispatchExt")
    lines.append("open LonelyRunner.QuarticIgnitionBridge")
    lines.append("open LonelyRunner.SpecConeSound")
    lines.append("open LonelyRunner.GenumCapsW16HighR6")
    lines.append("open LonelyRunner.RelationCapsSpecConeV3")
    lines.append("")
    lines.append("set_option exponentiation.threshold 8192")
    lines.append("set_option maxRecDepth 100000")
    lines.append("set_option Elab.async false")
    lines.append("")

    # §1 Caps (ZERO hcone!)
    lines.append("/-! ## §1  100%-Sound Relation-Cell Cap (`SpecConeV3` + `oddHadamardCap` + `GenumCapsW16HighR6`, ZERO `hcone`) -/")
    lines.append("")
    lines.append(f"def scOddCap_{n} : ℕ → ℕ → ℕ :=")
    lines.append(f"  capWithOddOverflowUpTo {n} 11 RelationCapsSpecConeV3.{sc_def}")
    lines.append("")
    lines.append(f"theorem scOddCap_{n}_sound : HasCapSound {n} scOddCap_{n} :=")
    lines.append(f"  hasCapSound_capWithOddOverflowUpTo_of_bounded {sc_sound}")
    lines.append("")
    lines.append(f"def w17SoundCap_{n} (r a : ℕ) : ℕ :=")
    lines.append(f"  min (scOddCap_{n} r a) (capFromList GenumCapsW16HighR6.{genum_def} scOddCap_{n} r a)")
    lines.append("")
    lines.append(f"theorem hasCapSound_w17SoundCap_{n}")
    lines.append(f"    (hgen : GenumCaps.HasRelationCellCaps {n} GenumCapsW16HighR6.{genum_def}) :")
    lines.append(f"    HasCapSound {n} w17SoundCap_{n} :=")
    lines.append(f"  hasCapSound_min scOddCap_{n}_sound (hasCapSound_of_hasRelationCellCaps hgen scOddCap_{n}_sound)")
    lines.append("")

    # §2 NQ Monotonicity block (+ optional ExtDmax20 Phase A block for k=21)
    has_ext20 = any(grd.get("ext_dmax") for grd in rounds_solved)
    lines.append(NQ_MONO_LEAN_BLOCK)
    lines.append("")
    if has_ext20:
        lines.append(EXT_DMAX20_LEAN_BLOCK)
        lines.append("")

    # §3 Constants & Shared Calculus Certificates
    lines.append("/-! ## §3  Global Constants, `N_Q_min` Lower Bound, & Shared `H_W` Calculus Certificates -/")
    lines.append("")
    lines.append(f"def B_scen_{n} : ℚ := {fmt_rat(b_scen)}")
    lines.append(f"def B_target_{n} : ℚ := {fmt_rat(b_target)}")
    lines.append(f"theorem B_scen_le_target_{n} : B_scen_{n} ≤ B_target_{n} := by decide +kernel")
    lines.append("")
    facs_s = "[" + ", ".join(f"({p}, {e})" for p, e in BASE_LCM_FACS) + "]"
    lines.append(f"def baseLcmFacs_{n} : List (ℕ × ℕ) := {facs_s}")
    lines.append(f"theorem baseLcmFacs_{n}_ok : checkDvdFacs {BASE_LCM_D} baseLcmFacs_{n} = true := by decide +kernel")
    lines.append("")
    lines.append(f"def NQ_min_{n} : ℕ := {n_q_min}")
    lines.append(f"def NQ_min_cert_{n} : RatLogCert := ⟨{nq_cert[0]}, {nq_cert[1]}, {fmt_rat(nq_cert[2])}⟩")
    lines.append("set_option maxHeartbeats 2000000 in")
    lines.append(f"theorem NQ_min_{n}_ok : Staged.checkRatLogCert 2 (({BASE_LCM_D} * NQ_min_{n} : ℕ) : ℚ) B_target_{n} NQ_min_cert_{n} = true := by")
    lines.append("  decide +kernel")
    lines.append("")
    lines.append(f"def pddCtxMin_{n} : Option (ℕ × List (ℕ × ℕ)) := some (NQ_min_{n}, baseLcmFacs_{n})")
    lines.append("")

    calc_def_by_tag: Dict[str, str] = {}
    for idx, row in enumerate(calc_table):
        if row["tag"] not in used_tags:
            continue
        cname = f"calcCert_{n}_{idx}"
        calc_def_by_tag[row["tag"]] = cname
        if row["is_pos"]:
            lines.append(f"noncomputable def {cname} : QuarticCalcPosCert := {e0._fmt_pos_cert_lean(row['cert'])}")
        else:
            lines.append(f"noncomputable def {cname} : QuarticCalcNegCert := {e0._fmt_neg_cert_lean(row['cert'])}")
    lines.append("")
    # Shared pooled LagrangeMinCert / LagrangeMoutCert defs (eliminates ~4x text duplication!)
    for nm, cert in lmin_defs:
        lines.append(f"noncomputable def {nm} : LagrangeMinCert := {e0._fmt_lagrange_min_lean(cert)}")
    for nm, cert in lmout_defs:
        lines.append(f"noncomputable def {nm} : LagrangeMoutCert := {e0._fmt_lagrange_min_lean(cert)}")
    lines.append("")

    # §4 Global Rounds, Regions, Layers, Intervals, & Modular `decide +kernel` Verifications
    lines.append("/-! ## §4  Modular `GlobalIgnitionRound` / `WRegionIgnition` / `WIntervalChainIgnition` Certificates -/")
    lines.append("")

    ext_round_defs: List[Tuple[int, str, str, str, str, int]] = []
    round_defs: List[Tuple[str, str, List[str], str, str]] = []
    iv_counter = 0

    for g_idx, grd in enumerate(rounds_solved):
        g_rhi = grd["r_hi"]
        g_bscen = grd["B_scen"]
        g_blow = grd["B_lower"]
        g_bprior = grd["bPrior"]
        g_ext = bool(grd.get("ext_dmax"))
        g_bscen_def = f"B_scen_{n}_g{g_idx}"
        g_blow_def = f"B_lower_{n}_g{g_idx}"
        g_bprior_s = "none" if g_bprior is None else f"(some B_lower_{n}_g{g_idx - 1})"
        lines.append(f"def {g_bscen_def} : ℚ := {fmt_rat(g_bscen)}")
        lines.append(f"def {g_blow_def} : ℚ := {fmt_rat(g_blow)}")
        lines.append("")

        reg_names: List[str] = []
        reg_ok_names: List[str] = []
        for reg in grd["regions"]:
            rname = f"g{g_idx}_{reg['name']}_{n}"
            reg_names.append(rname)
            layer_names: List[str] = []
            layer_info: List[Tuple[str, Dict[str, Any], List[str], List[str]]] = []

            for l_idx, lay in enumerate(reg["layers"]):
                lname = f"{rname}_L{l_idx}"
                iv_names: List[str] = []
                iv_ok_names: List[str] = []

                tl_s = "none" if lay["tailLe"] is None else f"(some ({lay['tailLe'][0]}, {fmt_rat(lay['tailLe'][1])}))"
                tg_s = "none" if lay["tailGe"] is None else f"(some ({lay['tailGe'][0]}, {fmt_rat(lay['tailGe'][1])}))"

                for iv in lay["ivs"]:
                    iname = f"iv_{n}_{iv_counter}"
                    iv_counter += 1
                    iv_names.append(iname)
                    iv_ok_names.append(f"{iname}_ok")

                    hw_items = ",\n  ".join(fmt_hw_entry(hw, calc_def_by_tag) for hw in iv["hwTable"])
                    lines.append(f"noncomputable def {iname}_hw : List QuarticHWEntryIgnition := [\n  {hw_items}\n]")
                    _emit_binary_split_list_all(
                        lines, f"{iname}_hw_ok", f"{iname}_hw",
                        f"QuarticHWEntryIgnition.check {n} {fmt_rat(iv['lo'])} {fmt_rat(iv['hi'])} {tl_s}",
                        len(iv["hwTable"]), leaf_max=4, heartbeat_limit=4000000,
                    )

                    rpp_items = ",\n  ".join(fmt_rpp_entry(re_ent) for re_ent in iv["rppTable"])
                    lines.append(f"noncomputable def {iname}_rpp : List QuarticRppEntryIgnition := [\n  {rpp_items}\n]")
                    _emit_binary_split_list_all(
                        lines, f"{iname}_rpp_ok", f"{iname}_rpp",
                        f"QuarticRppEntryIgnition.check {n} {fmt_rat(iv['lo'])} {fmt_rat(iv['hi'])} {tg_s}",
                        len(iv["rppTable"]), leaf_max=4, heartbeat_limit=6000000,
                    )

                    if g_ext:
                        cell_pred = (
                            f"checkCellChainExt20 {fmt_rat(iv['lo'])} {fmt_rat(iv['hi'])} "
                            f"{g_bprior_s} {g_bscen_def} {g_blow_def} pddCtxMin_{n} {iname}_hw {iname}_rpp"
                        )
                    else:
                        cell_pred = (
                            f"checkQuarticCellChainIgnition {n} {fmt_rat(iv['lo'])} {fmt_rat(iv['hi'])} "
                            f"{g_bprior_s} {g_bscen_def} {g_blow_def} pddCtxMin_{n} {iname}_hw {iname}_rpp"
                        )
                    c_names: List[str] = []
                    for c_i, c in enumerate(iv["cells"]):
                        cn = f"{iname}_c{c_i}"
                        c_names.append(cn)
                        lines.append(f"noncomputable def {cn} : QuarticCellChainIgnitionCert := {fmt_cell_chain(c, lmin_name, lmout_name)}")
                    lines.append(f"noncomputable def {iname}_cells : List QuarticCellChainIgnitionCert := [{', '.join(c_names)}]")
                    for cn in c_names:
                        lines.append("set_option maxHeartbeats 8000000 in")
                        lines.append(f"theorem {cn}_ok : {cell_pred} {cn} = true := by decide +kernel")
                    lines.append(f"theorem {iname}_cells_ok : ({iname}_cells).all ({cell_pred}) = true := by")
                    lines.append("  refine List.all_eq_true.mpr fun x hx => ?_")
                    lines.append(f"  simp only [{iname}_cells, List.mem_cons, List.not_mem_nil, or_false] at hx")
                    if len(c_names) == 1:
                        lines.append(f"  subst hx; exact {c_names[0]}_ok")
                    else:
                        lines.append("  rcases hx with " + " | ".join(["rfl"] * len(c_names)))
                        for cn in c_names:
                            lines.append(f"  · exact {cn}_ok")
                    lines.append("")

                    lines.append(f"noncomputable def {iname}_over : QuarticCellChainIgnitionCert :=")
                    lines.append(f"  {fmt_cell_chain(iv['overflowCell'], lmin_name, lmout_name)}")
                    lines.append("set_option maxHeartbeats 6000000 in")
                    lines.append(f"theorem {iname}_over_ok :")
                    lines.append(f"    {cell_pred} {iname}_over = true := by")
                    lines.append("  decide +kernel")
                    lines.append("")

                    lines.append(f"noncomputable def {iname} : WIntervalChainIgnition :=")
                    lines.append(f"  ⟨{fmt_rat(iv['lo'])}, {fmt_rat(iv['hi'])}, {iname}_hw, {iname}_rpp, {iname}_cells, {iname}_over⟩")
                    lines.append("set_option maxHeartbeats 2000000 in")
                    lines.append(f"theorem {iname}_cov_ok :")
                    lines.append(f"    checkCapCoverIgnition {n} {g_rhi} w17SoundCap_{n} {iname} = true := by")
                    lines.append("  decide +kernel")
                    lines.append("")
                    if g_ext:
                        lines.append(f"theorem {iname}_ok :")
                        lines.append(
                            f"    checkWIntervalChainExt20 {g_rhi} w17SoundCap_{n} {g_bprior_s} {g_bscen_def} {g_blow_def} "
                            f"pddCtxMin_{n} {iname} = true :="
                        )
                        lines.append(
                            f"  checkWIntervalChainExt20_of_parts {iname}_hw_ok {iname}_rpp_ok "
                            f"{iname}_cov_ok {iname}_cells_ok {iname}_over_ok"
                        )
                    else:
                        lines.append(f"theorem {iname}_ok :")
                        lines.append(
                            f"    checkWIntervalChainIgnition {n} {g_rhi} w17SoundCap_{n} {g_bprior_s} {g_bscen_def} {g_blow_def} "
                            f"{tl_s} {tg_s} pddCtxMin_{n} {iname} = true :="
                        )
                        lines.append(
                            f"  checkWIntervalChainIgnition_of_parts {iname}_hw_ok {iname}_rpp_ok "
                            f"{iname}_cov_ok {iname}_cells_ok {iname}_over_ok"
                        )
                    lines.append("")

                lines.append(f"noncomputable def {lname}_chains : List WIntervalChainIgnition := [{', '.join(iv_names)}]")
                if not g_ext:
                    lines.append(f"noncomputable def {lname} : WTailLayerIgnition := ⟨{lay['s_ge']}, {fmt_rat(lay['w_ge'])}, {lname}_chains⟩")
                lines.append("")
                layer_names.append(lname)
                layer_info.append((lname, lay, iv_names, iv_ok_names))

            if g_ext:
                lname, _lay, _iv_names, iv_ok_names = layer_info[0]
                ch_name = f"{lname}_chains"
                lines.append(f"theorem round{g_idx}_{n}_cover_ok :")
                lines.append(f"    checkWCoverQuartic {n} ({ch_name}.map fun iv => (iv.lo, iv.hi)) = true := by")
                lines.append("  decide +kernel")
                lines.append("")
                lines.append(f"theorem round{g_idx}_{n}_ivs_ok :")
                lines.append(f"    ∀ iv ∈ {ch_name}, checkWIntervalChainExt20 {g_rhi} w17SoundCap_{n} {g_bprior_s} {g_bscen_def} {g_blow_def} pddCtxMin_{n} iv = true := by")
                lines.append("  intro iv hiv")
                lines.append(f"  simp only [{ch_name}, List.mem_cons, List.not_mem_nil, or_false] at hiv")
                if len(iv_ok_names) == 1:
                    lines.append(f"  subst hiv; exact {iv_ok_names[0]}")
                else:
                    lines.append("  rcases hiv with " + " | ".join(["rfl"] * len(iv_ok_names)))
                    for ok_n in iv_ok_names:
                        lines.append(f"  · exact {ok_n}")
                lines.append("")
                ext_round_defs.append((g_idx, ch_name, g_bprior_s, g_bscen_def, g_blow_def, g_rhi))
                continue

            if reg["uncut"]:
                lname, lay, iv_names, iv_ok_names = layer_info[0]
                lines.append(f"noncomputable def {rname} : WRegionIgnition := WRegionIgnition.uncut {fmt_rat(reg['lo'])} {fmt_rat(reg['hi'])} {lname}_chains")
                lines.append(f"theorem {rname}_subcov_ok :")
                lines.append(f"    checkWSubCoverQ {fmt_rat(reg['lo'])} {fmt_rat(reg['hi'])} ({lname}_chains.map fun iv => (iv.lo, iv.hi)) = true := by")
                lines.append("  decide +kernel")
                lines.append("")
                lines.append(f"theorem {rname}_ok :")
                lines.append(f"    checkWRegionIgnition {n} {g_rhi} w17SoundCap_{n} {g_bprior_s} {g_bscen_def} {g_blow_def} pddCtxMin_{n} {rname} = true := by")
                lines.append(f"  refine checkWRegionIgnition_uncut {rname}_subcov_ok ?_")
                lines.append("  intro iv hiv")
                lines.append(f"  simp only [{lname}_chains, List.mem_cons, List.not_mem_nil, or_false] at hiv")
                if len(iv_ok_names) == 1:
                    lines.append(f"  subst hiv; exact {iv_ok_names[0]}")
                else:
                    lines.append("  rcases hiv with " + " | ".join(["rfl"] * len(iv_ok_names)))
                    for ok_n in iv_ok_names:
                        lines.append(f"  · exact {ok_n}")
                lines.append("")
            else:
                lines.append(f"noncomputable def {rname} : WRegionIgnition := ⟨{fmt_rat(reg['lo'])}, {fmt_rat(reg['hi'])}, [{', '.join(layer_names)}]⟩")
                for l_idx in range(len(layer_info) - 1, -1, -1):
                    lname, lay, iv_names, iv_ok_names = layer_info[l_idx]
                    tl_s = "none" if lay["tailLe"] is None else f"(some ({lay['tailLe'][0]}, {fmt_rat(lay['tailLe'][1])}))"
                    lines.append(f"theorem {lname}_subcov_ok :")
                    lines.append(
                        f"    checkWSubCoverQ {fmt_rat(reg['lo'])} (effRegHi {fmt_rat(reg['hi'])} {tl_s}) "
                        f"({lname}.chains.map fun iv => (iv.lo, iv.hi)) = true := by"
                    )
                    lines.append("  decide +kernel")
                    lines.append("")
                    tail_list_s = "[" + ", ".join(layer_names[l_idx:]) + "]"
                    lines.append(f"theorem {lname}_tail_ok :")
                    lines.append(
                        f"    checkWTailLayersIgnition {n} {g_rhi} w17SoundCap_{n} {g_bprior_s} {g_bscen_def} {g_blow_def} "
                        f"pddCtxMin_{n} {fmt_rat(reg['lo'])} {fmt_rat(reg['hi'])} {tl_s} {tail_list_s} = true := by"
                    )
                    if lay["s_ge"] == 0:
                        lines.append(f"  refine checkWTailLayersIgnition_last_of_parts rfl {lname}_subcov_ok ?_")
                    else:
                        next_lname = layer_info[l_idx + 1][0]
                        lines.append(
                            f"  refine checkWTailLayersIgnition_cons_of_parts (by decide +kernel) (by decide +kernel) "
                            f"(by decide +kernel) (by decide +kernel) {lname}_subcov_ok ?_ {next_lname}_tail_ok"
                        )
                    lines.append("  intro iv hiv")
                    lines.append(f"  simp only [{lname}, {lname}_chains, List.mem_cons, List.not_mem_nil, or_false] at hiv")
                    if len(iv_ok_names) == 1:
                        lines.append(f"  subst hiv; exact {iv_ok_names[0]}")
                    else:
                        lines.append("  rcases hiv with " + " | ".join(["rfl"] * len(iv_ok_names)))
                        for ok_n in iv_ok_names:
                            lines.append(f"  · exact {ok_n}")
                    lines.append("")
                lines.append(f"theorem {rname}_ok :")
                lines.append(f"    checkWRegionIgnition {n} {g_rhi} w17SoundCap_{n} {g_bprior_s} {g_bscen_def} {g_blow_def} pddCtxMin_{n} {rname} = true :=")
                lines.append(f"  {layer_info[0][0]}_tail_ok")
                lines.append("")
            reg_ok_names.append(f"{rname}_ok")

        if g_ext:
            continue
        rd_name = f"round{g_idx}_{n}"
        lines.append(f"noncomputable def {rd_name} : GlobalIgnitionRound :=")
        lines.append(f"  ⟨{g_rhi}, {g_bscen_def}, {g_blow_def}, [{', '.join(reg_names)}]⟩")
        lines.append("")
        lines.append(f"theorem {rd_name}_cover_ok :")
        lines.append(f"    checkWCoverQuartic {n} ({rd_name}.regions.map fun reg => (reg.lo, reg.hi)) = true := by")
        lines.append("  decide +kernel")
        lines.append("")
        lines.append(f"theorem {rd_name}_regs_ok :")
        lines.append(f"    ∀ reg ∈ {rd_name}.regions, checkWRegionIgnition {n} {g_rhi} w17SoundCap_{n} {g_bprior_s} {g_bscen_def} {g_blow_def} pddCtxMin_{n} reg = true := by")
        lines.append("  intro reg hreg")
        lines.append(f"  simp only [{rd_name}, List.mem_cons, List.not_mem_nil, or_false] at hreg")
        if len(reg_ok_names) == 1:
            lines.append(f"  subst hreg; exact {reg_ok_names[0]}")
        else:
            lines.append("  rcases hreg with " + " | ".join(["rfl"] * len(reg_ok_names)))
            for rok in reg_ok_names:
                lines.append(f"  · exact {rok}")
        lines.append("")
        round_defs.append((rd_name, g_bprior_s, reg_ok_names, g_bscen_def, g_blow_def))

    # §5 Global Ladder Assembly & Flagship Unconditional Endpoints
    lines.append("/-! ## §5  Global Ignition Ladder, `GlobalIgnitionLadderValid`, & Flagship Unconditional Endpoints -/")
    lines.append("")
    lines.append(f"noncomputable def ladder_{n} : List GlobalIgnitionRound := [{', '.join(x[0] for x in round_defs)}]")
    lines.append("")
    # Prove `GlobalIgnitionLadderValid` from the tail backwards!
    for idx in range(len(round_defs) - 1, -1, -1):
        rd_name, g_bprior_s, _, g_bscen_def, g_blow_def = round_defs[idx]
        tail_s = "[" + ", ".join(x[0] for x in round_defs[idx:]) + "]"
        thm_s = f"ladder_{n}_valid_min" if idx == 0 else f"ladder_{n}_tail{idx}_valid_min"
        next_s = f"show {rd_name}.B_round ≤ B_target_{n} by decide +kernel" if idx == len(round_defs) - 1 else f"ladder_{n}_tail{idx + 1}_valid_min"
        lines.append(f"theorem {thm_s} :")
        lines.append(f"    GlobalIgnitionLadderValid {n} w17SoundCap_{n} pddCtxMin_{n} B_target_{n} {g_bprior_s} {tail_s} :=")
        lines.append(f"  ⟨by decide +kernel, by decide +kernel, by decide +kernel, {rd_name}_cover_ok, {rd_name}_regs_ok, {next_s}⟩")
        lines.append("")

    # Generic `of_primeCert` & `of_primeCert_noImproper` (ZERO hcell, ZERO hcone!)
    lines.append(f"/-- **Generic 100%-Sound Track `G` Prime-Certificate Endpoint (`k = {k}`, `n = {n}`, ZERO `hcell`, ZERO `hcone`):**")
    lines.append(f"Works for ANY `pc : W17QuarticPrimeCert` with `pc.D = {BASE_LCM_D}` and `B_target_{n} ≤ pc.B_cert`! -/")
    lines.append(f"theorem lonelyRunnerPosInt_W17Sound_{n}_of_primeCert")
    lines.append(f"    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))")
    lines.append(f"    (hgen : GenumCaps.HasRelationCellCaps {n} GenumCapsW16HighR6.{genum_def})")
    lines.append("    (pc : W17QuarticPrimeCert)")
    lines.append(f"    (hpcD : pc.D = {BASE_LCM_D})")
    lines.append(f"    (hB_cert : B_target_{n} ≤ pc.B_cert)")
    lines.append("    (hprime : pc.check = true)")
    lines.append(f"    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)")
    lines.append(f"    (hq : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :")
    lines.append(f"    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) := by")
    if not ext_round_defs:
        lines.append(f"  have hNQ_le : NQ_min_{n} ≤ pc.primes.prod :=")
        lines.append(f"    nqMin_le_prod_of_primeCert (by decide) (by unfold NQ_min_{n}; positivity) NQ_min_{n}_ok hpcD hB_cert hprime")
        lines.append(f"  have hladder : GlobalIgnitionLadderValid {n} w17SoundCap_{n} (some (pc.primes.prod, baseLcmFacs_{n})) B_target_{n} none ladder_{n} :=")
        lines.append(f"    globalIgnitionLadderValid_mono_NQ hNQ_le ladder_{n}_valid_min")
        lines.append(f"  have hfacs : checkDvdFacs pc.D baseLcmFacs_{n} = true := hpcD ▸ baseLcmFacs_{n}_ok")
        lines.append(f"  exact lonelyRunnerPosInt_W17Ignition_ladder_primeCert_uncond (by omega) hprev w17SoundCap_{n}")
        lines.append(f"    (hasCapSound_w17SoundCap_{n} hgen) ladder_{n} B_target_{n} pc baseLcmFacs_{n}")
        lines.append(f"    hprime hfacs hB_cert hladder hD hq")
    else:
        std_bprior_s = round_defs[0][1]
        lines.append(f"  have hNQ_le : NQ_min_{n} ≤ pc.primes.prod :=")
        lines.append(f"    nqMin_le_prod_of_primeCert (by decide) (by unfold NQ_min_{n}; positivity) NQ_min_{n}_ok hpcD hB_cert hprime")
        lines.append(f"  have hladder : GlobalIgnitionLadderValid {n} w17SoundCap_{n} (some (pc.primes.prod, baseLcmFacs_{n})) B_target_{n} {std_bprior_s} ladder_{n} :=")
        lines.append(f"    globalIgnitionLadderValid_mono_NQ hNQ_le ladder_{n}_valid_min")
        lines.append(f"  have hfacs : checkDvdFacs pc.D baseLcmFacs_{n} = true := hpcD ▸ baseLcmFacs_{n}_ok")
        lines.append(f"  have hcap := hasCapSound_w17SoundCap_{n} hgen")
        lines.append(f"  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime")
        lines.append(f"  have hNQ : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by simpa using List.prod_toFinset id hpc.1")
        lines.append(f"  have hlog_gt : (B_target_{n} : ℝ) < Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) :=")
        lines.append(f"    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2")
        lines.append(f"  refine TorusRpp.lonelyRunnerPosInt_of_lrc (TorusRpp.lrc_of_no_primitive_counterexample {n} fun v hv hprim => ?_)")
        lines.append(f"  have hdiv : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ∣ speedProd v :=")
        lines.append(f"    TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (hD v hv hprim) (hq v hv hprim)")
        lines.append(f"  have hsp_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv.1 i")
        lines.append(f"  have hmod_le : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ≤ speedProd v := Nat.le_of_dvd hsp_pos hdiv")
        lines.append(f"  have hmod_pos : (0 : ℝ) < ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) := by")
        lines.append(f"    exact_mod_cast Nat.pos_of_dvd_of_pos hdiv hsp_pos")
        lines.append(f"  have hlog_le : Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) ≤ Real.log (speedProd v : ℝ) :=")
        lines.append(f"    Real.log_le_log hmod_pos (by exact_mod_cast hmod_le)")
        lines.append(f"  have hprim_gcd : speedGcd v = 1 := (WeightedRounding.isPrimitive_iff_speedGcd_eq_one v).mp hprim")
        lines.append(f"  have hpdd : PddContextValidIgnition v (some (pc.primes.prod, baseLcmFacs_{n})) :=")
        lines.append(f"    ⟨pc.D, pc.primes.toFinset, hpc.2.1, hNQ, hfacs, hdiv⟩")
        lines.append(f"  have hstd_mono : ∀ (mode : QuarticPoolMode) (k r m j dCell sMax pPrev : ℕ) (W_lo W_hi Fj B0 B_lb : ℚ)")
        lines.append(f"      (w' : QuarticStage2WitnessIgnition),")
        lines.append(f"      w'.check mode 20 k r m j dCell sMax pPrev W_lo W_hi Fj B0 B_lb (some (NQ_min_{n}, baseLcmFacs_{n})) = true →")
        lines.append(f"      w'.check mode 20 k r m j dCell sMax pPrev W_lo W_hi Fj B0 B_lb (some (pc.primes.prod, baseLcmFacs_{n})) = true :=")
        lines.append(f"    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw => stage2Witness_mono_NQ hNQ_le hw")
        prev_h = "trivial"
        for g_idx, ch_name, g_bprior_s, g_bscen_def, g_blow_def, g_rhi in ext_round_defs:
            cur_h = f"hprior_g{g_idx}"
            lines.append(f"  have {cur_h} : Real.log (speedProd v : ℝ) < ({g_blow_def} : ℝ) :=")
            lines.append(f"    log_speedProd_lt_of_round_ext20 (r_hi := {g_rhi}) (by omega) (by omega) hprev w17SoundCap_{n} hcap")
            lines.append(f"      {ch_name} {g_bprior_s} {g_bscen_def} {g_blow_def} (by decide +kernel) (some (pc.primes.prod, baseLcmFacs_{n}))")
            lines.append(f"      round{g_idx}_{n}_cover_ok (fun iv hiv => intervalChainExt20_mono_NQ hNQ_le hstd_mono (round{g_idx}_{n}_ivs_ok iv hiv))")
            lines.append(f"      hv hprim_gcd hpdd {prev_h}")
            prev_h = cur_h
        lines.append(f"  have hlt := log_speedProd_lt_of_globalLadder_W17Ignition (by omega) hprev w17SoundCap_{n} hcap")
        lines.append(f"    (some (pc.primes.prod, baseLcmFacs_{n})) B_target_{n} hv hprim_gcd hpdd ladder_{n} {std_bprior_s} {prev_h} hladder")
        lines.append(f"  linarith")
    lines.append("")

    lines.append(f"/-- **Generic 100%-Sound `PrimeGate` (`¬ isImproper`) Endpoint (`k = {k}`, `n = {n}`, ZERO `hcell`, ZERO `hcone`).** -/")
    lines.append(f"theorem lonelyRunnerPosInt_W17Sound_{n}_of_primeCert_noImproper")
    lines.append(f"    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))")
    lines.append(f"    (hgen : GenumCaps.HasRelationCellCaps {n} GenumCapsW16HighR6.{genum_def})")
    lines.append("    (pc : W17QuarticPrimeCert)")
    lines.append(f"    (hpcD : pc.D = {BASE_LCM_D})")
    lines.append(f"    (hB_cert : B_target_{n} ≤ pc.B_cert)")
    lines.append("    (hprime : pc.check = true)")
    lines.append(f"    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)")
    lines.append(f"    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin {n} → ℕ, ¬ isImproper ({n} + 1) q w) :")
    lines.append(f"    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) := by")
    if not ext_round_defs:
        lines.append(f"  have hNQ_le : NQ_min_{n} ≤ pc.primes.prod :=")
        lines.append(f"    nqMin_le_prod_of_primeCert (by decide) (by unfold NQ_min_{n}; positivity) NQ_min_{n}_ok hpcD hB_cert hprime")
        lines.append(f"  have hladder : GlobalIgnitionLadderValid {n} w17SoundCap_{n} (some (pc.primes.prod, baseLcmFacs_{n})) B_target_{n} none ladder_{n} :=")
        lines.append(f"    globalIgnitionLadderValid_mono_NQ hNQ_le ladder_{n}_valid_min")
        lines.append(f"  have hfacs : checkDvdFacs pc.D baseLcmFacs_{n} = true := hpcD ▸ baseLcmFacs_{n}_ok")
        lines.append(f"  exact lonelyRunnerPosInt_W17Ignition_ladder_primeCert_noImproper_uncond (by omega) hprev w17SoundCap_{n}")
        lines.append(f"    (hasCapSound_w17SoundCap_{n} hgen) ladder_{n} B_target_{n} pc baseLcmFacs_{n}")
        lines.append(f"    hprime hfacs hB_cert hladder hD hnoImp")
    else:
        lines.append(f"  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime")
        lines.append(f"  have hprev_nm1 : LonelyRunnerPosInt ({n} - 1) ((1 : ℝ) / {n}) := by")
        lines.append(f"    have h1 := hprev ({n} - 1) (by omega)")
        lines.append(f"    have hcast : (({n} - 1 : ℕ) : ℝ) + 1 = ({n} : ℝ) := by norm_num")
        lines.append(f"    rwa [hcast] at h1")
        lines.append(f"  refine lonelyRunnerPosInt_W17Sound_{n}_of_primeCert hprev hgen pc hpcD hB_cert hprime hD (fun v hv _ q hq_mem => ?_)")
        lines.append(f"  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv")
        lines.append(f"  have hq_pos : 0 < q := (hpc.2.1 q hq_mem).1.pos")
        lines.append(f"  exact dvd_speedProd_of_not_hasLR_of_no_improper_succ (by omega) hq_pos hprev_nm1 (hnoImp q hq_mem) hinj hv.1 hv.2")
    lines.append("")

    # Concrete primeCert endpoints!
    for label, pc_data in prime_certs.items():
        pc_def = f"primeCert_{n}_W17Sound_{label}"
        ps_list = pc_data["primes"]
        primes_s = "[" + ", ".join(str(p) for p in ps_list) + "]"
        lines.append(f"def {pc_def} : W17QuarticPrimeCert where")
        lines.append(f"  D := {BASE_LCM_D}")
        lines.append(f"  B_cert := B_target_{n}")
        lines.append(f"  primes := {primes_s}")
        lines.append(f"  m_c := {pc_data['m_c']}")
        lines.append(f"  k_c := {pc_data['k_c']}")
        lines.append(f"  c_c := {pc_data['c_c']}")
        lines.append(f"  d_c := {pc_data['d_c']}")
        lines.append(f"  modulus := {pc_data['modulus']}")
        lines.append("")
        lines.append("set_option maxHeartbeats 2000000 in")
        lines.append(f"theorem {pc_def}_ok : {pc_def}.check = true := by")
        lines.append("  decide +kernel")
        lines.append("")
        lines.append(f"/-- 100%-sound `LonelyRunnerPosInt {n}` Track `G` `baseLcm` endpoint `{label}` (`{len(ps_list)}` primes in `[{ps_list[0]}..{ps_list[-1]}]`, `B_target = {float(b_target):.2f}`, ZERO `hcell`, ZERO `hcone`). -/")
        lines.append(f"theorem lonelyRunnerPosInt_W17Sound_{n}_{label}")
        lines.append(f"    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))")
        lines.append(f"    (hgen : GenumCaps.HasRelationCellCaps {n} GenumCapsW16HighR6.{genum_def})")
        lines.append(f"    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → {BASE_LCM_D} ∣ speedProd v)")
        lines.append(f"    (hq : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ {pc_def}.primes.toFinset, q ∣ speedProd v) :")
        lines.append(f"    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=")
        lines.append(f"  lonelyRunnerPosInt_W17Sound_{n}_of_primeCert hprev hgen {pc_def} rfl le_rfl {pc_def}_ok hD hq")
        lines.append("")

    lines.append(f"end LonelyRunner.{mod_name}")
    lines.append("")

    out_path.write_text("\n".join(lines))
    return {
        "k": k, "n": n, "r_hi": r_hi,
        "B_scen": float(b_scen), "B_target": float(b_target),
        "n_global_rounds": len(rounds_solved),
        "n_regions": total_regions,
        "n_intervals": total_ivs,
        "n_cells": total_cells,
        "n_rpp": total_rpp,
        "n_cell_rounds": total_cell_rounds,
        "n_splits": total_splits,
        "hkz3_cells": hkz3_cells,
        "witness_counts": w_counts,
        "lean_lines": len(lines),
        "lean_bytes": out_path.stat().st_size,
        "primes": {lbl: {"count": len(d["primes"]), "p_min": d["primes"][0], "p_max": d["primes"][-1]} for lbl, d in prime_certs.items()},
    }


# ==============================================================================
# 9. Main Orchestrator
# ==============================================================================


def compute_nq_min_and_cert(b_target: Fraction) -> Tuple[int, Tuple[int, int, Fraction]]:
    """Compute largest clean `N_Q_min` certified by `checkRatLogCert 2 (D * N_Q_min) B_target cert`."""
    # exp(b_target - 0.004) / D computed safely via log10 / high-precision integer scaling
    log_nq = float(b_target) - 0.004 - math.log(BASE_LCM_D)
    exp10 = int(math.floor(log_nq / math.log(10.0))) - 12
    mant = int(math.floor(math.exp(log_nq - exp10 * math.log(10.0))))
    n_q_min = mant * (10 ** exp10)
    ratio = Fraction(BASE_LCM_D * n_q_min, 1)
    two_b = 2 * b_target
    m_int = int(math.floor(two_b))
    r_rem = two_b - m_int
    for t_terms in (18, 22, 26):
        if e0.check_rat_log_cert(2, ratio, b_target, m_int, t_terms, r_rem):
            return n_q_min, (m_int, t_terms, r_rem)
    raise RuntimeError(f"Failed to certify N_Q_min for B_target={b_target}")


def pick_primes_cert(k: int, b_target: Fraction, d_val: int, p_min: int) -> Dict[str, Any]:
    """Select optimal DP primes via `lr-wbounds pick-primes` (found via `ps.find_wbounds_bin()`),
    with deterministic consecutive-prime fallback, and synthesize exact `checkPrimeCert` witness."""
    binp = ps.find_wbounds_bin()
    primes: List[int] = []
    if binp is not None:
        cmd = [
            str(binp), "pick-primes",
            "--k", str(k),
            "--bound", f"{float(b_target):.6f}",
            "--d", str(d_val),
            "--p-min", str(p_min),
        ]
        res = subprocess.run(cmd, capture_output=True, text=True, check=True)
        m_dp = re.search(r"Primes:\s*\[([0-9, ]+)\]", res.stdout)
        assert m_dp is not None, f"Failed to parse lr-wbounds output:\n{res.stdout}"
        primes = [int(x.strip()) for x in m_dp.group(1).split(",") if x.strip()]
    else:
        acc = math.log(d_val)
        q = p_min
        while acc <= float(b_target) + 0.05:
            if e0.is_prime(q) and d_val % q != 0:
                primes.append(q)
                acc += math.log(q)
            q += 1
    assert all(e0.is_prime(q) and d_val % q != 0 for q in primes)
    assert primes == sorted(set(primes))
    modulus = d_val
    for q in primes:
        modulus *= q
    m_c, k_c, c_c, d_c = e0.synthesize_log_gt_cert(b_target, modulus)
    assert b_target + Fraction(k_c * c_c, d_c) <= m_c
    assert (13591409143 ** m_c) * (d_c ** k_c) < modulus * (5000000000 ** m_c) * ((c_c + d_c) ** k_c)
    return {
        "p_min": p_min,
        "primes": primes,
        "modulus": modulus,
        "m_c": m_c, "k_c": k_c, "c_c": c_c, "d_c": d_c,
    }


def run_for_k(k: int, b_scen: Fraction, b_target: Fraction, workers: int, dry_run: bool, cache_dir: str = "") -> Dict[str, Any]:
    t0 = time.time()
    n = k - 1
    r_hi = 13 if k == 20 else 14
    print(f"\n=== Emitting 100%-sound W17Ignition certificate for k={k} (n={n}, r_hi={r_hi}, B_scen={float(b_scen):.4f}, B_target={float(b_target):.4f}) ===", flush=True)

    cap_map, active_cells = build_sound_caps(n, r_hi)
    pareto_cells = pareto_dedup_cells(n, active_cells)
    n_q_min, nq_cert = compute_nq_min_and_cert(b_target)
    pdd_losses = {c: ps.pdd_loss_log(BASE_LCM_D, c) for c in range(2, n + 1)}
    print(f"  Active cells: {len(active_cells)}, Pareto cells: {len(pareto_cells)}, NQ_min digits: {len(str(n_q_min))}", flush=True)

    calc_table = e0.synthesize_calc_table_for_n(n)
    print(f"  Synthesized calc_table ({len(calc_table)} entries) in {time.time() - t0:.1f}s", flush=True)

    # Build multi-round GlobalIgnitionLadder plan!
    # Coarse 8-interval uncut warm-up rounds (hi/lo <= 1.33 on W < 1.33) descend B_prior cleanly with 0 inner rounds
    # so the final fine-grid round starts with tight bPrior and closes 100% of cells with 0 inner rounds!
    if k == 20:
        warmup_specs: List[Tuple[Fraction, bool]] = [
            (Fraction(802, 1), False), (Fraction(790, 1), False), (Fraction(780, 1), False),
            (Fraction(766, 1), False), (Fraction(735, 1), False), (Fraction(695, 1), False),
            (Fraction(656, 1), False),
        ]
        w_pts_warm = [
            Fraction(1, 2), Fraction(2, 3), Fraction(9, 10), Fraction(5, 4),
            Fraction(7, 4), Fraction(5, 2), Fraction(4, 1), Fraction(19, 2),
        ]
    else:
        # Phase A (`ext_dmax=True`, zero-DFS `subsetDmaxTable20Ext` e<=8): 7 coarse 6-interval warm-up rounds
        # Phase B (`ext_dmax=False`, standard `QuarticIgnitionBridge`): final flagship round 750 -> 738.10!
        warmup_specs = [
            (Fraction(900, 1), True), (Fraction(886, 1), True), (Fraction(868, 1), True),
            (Fraction(832, 1), True), (Fraction(795, 1), True), (Fraction(768, 1), True),
            (Fraction(750, 1), True),
        ]
        w_pts_warm = [
            Fraction(1, 2), Fraction(2, 3), Fraction(1, 1), Fraction(3, 2),
            Fraction(5, 2), Fraction(9, 2), Fraction(10, 1),
        ]
    w_segs_warm = list(zip(w_pts_warm[:-1], w_pts_warm[1:]))

    rounds_plan: List[Dict[str, Any]] = []
    prev_bp: Optional[Fraction] = None
    for wt, use_ext in warmup_specs:
        rounds_plan.append({
            "r_hi": r_hi,
            "bPrior": prev_bp,
            "B_scen": wt - Fraction(1, 10),
            "B_lower": wt,
            "ext_dmax": use_ext,
            "regions": [{
                "name": "regWarm", "lo": Fraction(1, 2), "hi": Fraction(n, 2), "uncut": True,
                "layers": [{"s_ge": 0, "w_ge": Fraction(0, 1), "tailLe": None, "tailGe": None, "segs": w_segs_warm}],
            }],
        })
        prev_bp = wt

    final_regions = build_regions_plan(k, n, r_hi, active_cells, b_scen)
    rounds_plan.append({
        "r_hi": r_hi,
        "bPrior": prev_bp,
        "B_scen": b_scen,
        "B_lower": b_target,
        "ext_dmax": False,
        "regions": final_regions,
    })

    # Flatten all interval jobs across all global rounds, regions & layers for parallel execution!
    flat_jobs: List[Tuple[int, int, int, int, Tuple[Any, ...]]] = []
    for g_i, grd in enumerate(rounds_plan):
        for r_i, reg in enumerate(grd["regions"]):
            for l_i, lay in enumerate(reg["layers"]):
                for s_i, (lo, hi) in enumerate(lay["segs"]):
                    flat_jobs.append((
                        g_i, r_i, l_i, s_i,
                        (
                            n, grd["r_hi"], lo, hi, lay["tailLe"], lay["tailGe"],
                            calc_table, pareto_cells, cap_map,
                            grd["bPrior"], grd["B_scen"], grd["B_lower"], n_q_min, pdd_losses,
                            cache_dir, grd["ext_dmax"],
                        ),
                    ))
    print(f"  Total interval jobs: {len(flat_jobs)} across {len(rounds_plan)} global round(s); running with workers={workers}...", flush=True)

    job_args = [j[4] for j in flat_jobs]
    if workers <= 1 or len(job_args) <= 1:
        solved_lists = [_solve_interval_with_bisect_top(a) for a in job_args]
    else:
        with ProcessPoolExecutor(max_workers=workers) as ex:
            solved_lists = list(ex.map(_solve_interval_with_bisect_top, job_args))

    # Reassemble into rounds_solved
    rounds_solved: List[Dict[str, Any]] = []
    for grd in rounds_plan:
        rounds_solved.append({
            "r_hi": grd["r_hi"], "bPrior": grd["bPrior"], "B_scen": grd["B_scen"], "B_lower": grd["B_lower"],
            "ext_dmax": grd["ext_dmax"],
            "regions": [
                {
                    "name": reg["name"], "lo": reg["lo"], "hi": reg["hi"], "uncut": reg["uncut"],
                    "layers": [
                        {"s_ge": lay["s_ge"], "w_ge": lay["w_ge"], "tailLe": lay["tailLe"], "tailGe": lay["tailGe"], "ivs": []}
                        for lay in reg["layers"]
                    ],
                }
                for reg in grd["regions"]
            ],
        })
    total_ivs_solved = 0
    for (g_i, r_i, l_i, _s_i, _), iv_list in zip(flat_jobs, solved_lists):
        rounds_solved[g_i]["regions"][r_i]["layers"][l_i]["ivs"].extend(iv_list)
        total_ivs_solved += len(iv_list)
    for grd in rounds_solved:
        for reg in grd["regions"]:
            for lay in reg["layers"]:
                lay["ivs"].sort(key=lambda x: x["lo"])

    print(f"  All {total_ivs_solved} intervals across {len(rounds_solved)} global rounds synthesized & exact-mirror verified in {time.time() - t0:.1f}s!", flush=True)

    # Pick prime certificates via lr-wbounds
    p_specs = [("p_gt_20", 23), ("p_ge_211", 211), ("p_ge_347", 347)] if k == 20 else [("p_gt_21", 23), ("p_ge_211", 211), ("p_ge_401", 401)]
    prime_certs: Dict[str, Dict[str, Any]] = {}
    for lbl, p_min in p_specs:
        pc = pick_primes_cert(k, b_target, BASE_LCM_D, p_min)
        prime_certs[lbl] = pc
        print(f"  PrimeCert {lbl}: {len(pc['primes'])}p [{pc['primes'][0]}..{pc['primes'][-1]}]", flush=True)

    out_path = SIEVE_DIR / f"StagedCellsW17Sound{k}.lean"
    if dry_run:
        print(f"  [dry-run] Skipping write of {out_path}", flush=True)
        return {"k": k, "n_intervals": total_ivs_solved, "elapsed_sec": round(time.time() - t0, 1)}

    stats = emit_sound_lean_module(
        k, n, r_hi, b_scen, b_target, n_q_min, nq_cert, calc_table, rounds_solved, prime_certs, out_path
    )
    stats["elapsed_sec"] = round(time.time() - t0, 1)
    print(f"  Wrote {out_path.name}: {stats['lean_lines']} lines ({stats['lean_bytes'] / 1024:.1f} KB) in {stats['elapsed_sec']}s", flush=True)
    return stats


def main() -> None:
    parser = argparse.ArgumentParser(description="Emit 100%-sound pure-kernel W17Ignition Lean modules for k=20,21.")
    parser.add_argument("--k", type=str, default="20,21", help="Comma-separated k values (subset of 20,21)")
    parser.add_argument("--workers", type=int, default=4, help="Parallel worker count (strictly capped at 4)")
    parser.add_argument("--k20-target", type=str, default="3223/5", help="Exact rational B_target for k=20 (default 644.60)")
    parser.add_argument("--k21-target", type=str, default="7381/10", help="Exact rational B_target for k=21 (default 738.10)")
    parser.add_argument("--dry-run", action="store_true", help="Synthesize & mirror-verify without writing Lean files")
    parser.add_argument("--stats-json", type=str, default="", help="Optional JSON path for build statistics")
    parser.add_argument("--cache-dir", type=str, default="", help="Optional directory to checkpoint solved intervals")
    args = parser.parse_args()

    ks = [int(x.strip()) for x in args.k.split(",") if x.strip()]
    workers = max(1, min(4, args.workers))
    b20_tgt = Fraction(args.k20_target)
    b21_tgt = Fraction(args.k21_target)

    all_stats: List[Dict[str, Any]] = []
    for k in ks:
        if k == 20:
            all_stats.append(run_for_k(20, b20_tgt - Fraction(1, 50), b20_tgt, workers, args.dry_run, args.cache_dir))
        elif k == 21:
            all_stats.append(run_for_k(21, b21_tgt - Fraction(1, 50), b21_tgt, workers, args.dry_run, args.cache_dir))
        else:
            raise ValueError(f"Unsupported k={k}; expected 20 or 21")

    if args.stats_json:
        Path(args.stats_json).write_text(json.dumps(all_stats, indent=2))
    print("\nSummary:", json.dumps(all_stats, indent=2), flush=True)


if __name__ == "__main__":
    main()
