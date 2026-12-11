#!/usr/bin/env python3
"""Deterministic pure-kernel emitter for Campaign D Wave D4 (`k = 20, 21`, `n = 19, 20`):
`LonelyRunner/Sieve/StagedCellsW17Quartic20.lean` and
`LonelyRunner/Sieve/StagedCellsW17Quartic21.lean`.

Stacks ALL Wave D1-D3 breakthroughs on top of:
  - `QuarticColoopBridge.lean` (`Mix(.50, 1/4)` quartic metric `q(u) = 1 + u^{1/4}`,
    `Q_max = 2`, `w_max = 1/2`, `Coloop λ-Shift` R++, exact 1-variable calculus `H_W`
    Direct-W & Schur-W Jensen, `Voronoi2DPooling` 7-candidate `ρ`-swept PAV,
    Stage-2 `Lagrange-(C, E')` + `Subset-GCD Dmax` + `W`-coupled `th2` + `PddWaste`),
  - `RelationCapsSpecConeV3.lean` (`scCapConeV3_19`, `scCapConeV3_20`),
  - `GenumCapsW16HighR6.lean` (`genumCaps19_w16`, `genumCaps20_w16`),
  - Self-contained `O(1)` tangent-quadratic `Coloop λ-Shift` R++ verifier (zero `M_H`
    subcells, zero `findTCeilWQuartic` calls) + `T_7` tail-cut `H_W` branch eliminating
    the Case-B `W_F -> 0` dip across the peak `[9/4, 18/5]`.

Track `G` `baseLcm = 232,792,560` analytic `log B` ONLY (zero `+PP`/`+Cherry`), 100%
Stage-2 CLOSED, certifying all 6 flagship endpoints via
`QuarticColoopBridge.lonelyRunnerPosInt_W17Quartic_of_primeCert`:
  - `k = 20` (`n = 19`): `p_gt_20`, `p_ge_211`, `p_ge_347`
  - `k = 21` (`n = 20`): `p_gt_21`, `p_ge_211`, `p_ge_401`

Python 3.9+ clean; parallel worker count strictly capped at `<= 4`.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import json
import math
from pathlib import Path
import re
import subprocess
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
SIEVE_DIR = REPO_ROOT / "LonelyRunner" / "Sieve"
GENUM_CAPS_LEAN = SIEVE_DIR / "GenumCaps.lean"
SPEC_CONE_V3_LEAN = SIEVE_DIR / "RelationCapsSpecConeV3.lean"
GENUM_W16_LEAN = SIEVE_DIR / "GenumCapsW16HighR6.lean"
SCRATCH_WBOUNDS_BIN = Path("/tmp/lr_wbounds_target/release/lr-wbounds")

BASE_LCM_D = 232_792_560
BASE_LCM_FACS: List[Tuple[int, int]] = [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
HKZ3_SCALE = 100_000_000
VOR2D_CERT16: List[int] = [
    0,
    1,
    4,
    27,
    256,
    3_125,
    46_656,
    823_543,
    16_777_216,
    1_852_559_191,
    84_149_659_974,
    4_746_203_859_144,
    332_274_225_323_762,
    28_875_843_235_296_767,
    3_117_595_285_750_683_081,
    418_587_598_521_110_169_008,
    69_978_243_607_628_398_543_942,
]
SUBSET_DMAX_TABLE: Dict[int, List[int]] = {
    19: [1, 1, 2, 4, 8, 24, 72],
    20: [1, 1, 2, 4, 8, 24, 72],
}
ACTIVE_RANKS = (5, 6, 7, 8)

# Precomputed pure-N quartic tangent specs `(p, q, aN, aD, bN, bD)` matching Lean §2 bit-for-bit.
# Peak-active tangents (`t0 in [0.58, 0.90]` dense @ 0.02) are placed first for instant `.any` short-circuiting.
def _build_quartic_tangent_specs() -> List[Tuple[int, int, int, int, int, int]]:
    t0_list = [
        Fraction(70, 100), Fraction(66, 100), Fraction(74, 100), Fraction(62, 100), Fraction(78, 100),
        Fraction(68, 100), Fraction(72, 100), Fraction(64, 100), Fraction(76, 100), Fraction(80, 100),
        Fraction(60, 100), Fraction(82, 100), Fraction(84, 100), Fraction(86, 100), Fraction(88, 100),
        Fraction(90, 100), Fraction(93, 100), Fraction(96, 100), Fraction(1, 1),
        Fraction(56, 100), Fraction(52, 100), Fraction(48, 100), Fraction(42, 100), Fraction(36, 100),
        Fraction(30, 100), Fraction(24, 100), Fraction(18, 100), Fraction(12, 100), Fraction(6, 100), Fraction(2, 100),
    ]
    specs: List[Tuple[int, int, int, int, int, int]] = []
    for t0 in t0_list:
        p, q = t0.numerator, t0.denominator
        a_num_ex, a_den_ex = 8 * q * q + 14 * p * q + 6 * p * p, q * (8 * q + 7 * p)
        b_num_ex, b_den_ex = ((q + p) ** 2) * (q ** 6), (p ** 7) * (8 * q + 7 * p)
        a_q = Fraction(int(math.ceil(a_num_ex / a_den_ex * 2000)), 2000)
        while a_num_ex * a_q.denominator > a_q.numerator * a_den_ex:
            a_q += Fraction(1, 2000)
        b_den_c = 2000 if b_num_ex / b_den_ex < 20 else (50 if b_num_ex / b_den_ex < 500 else 1)
        b_q = Fraction(int(math.ceil(b_num_ex / b_den_ex * b_den_c)), b_den_c)
        while b_num_ex * b_q.denominator > b_q.numerator * b_den_ex:
            b_q += Fraction(1, b_den_c)
        specs.append((p, q, a_q.numerator, a_q.denominator, b_q.numerator, b_q.denominator))
    return specs


QUARTIC_TANGENT_SPECS: List[Tuple[int, int, int, int, int, int]] = _build_quartic_tangent_specs()
QUARTIC_TANGENTS_Q: List[Tuple[Fraction, Fraction]] = [
    (Fraction(aN, aD), Fraction(bN, bD)) for (_, _, aN, aD, bN, bD) in QUARTIC_TANGENT_SPECS
]
QUARTIC_TANGENTS_F: List[Tuple[float, float]] = [
    (float(a), float(b)) for (a, b) in QUARTIC_TANGENTS_Q
]

# Exact `GenumCapsExtra` + `GenumCapsW16HighR6` overrides matching Lean bit-for-bit
EXTRA_CAPS_BY_N: Dict[int, List[Tuple[int, int, int]]] = {
    19: [],
    20: [(6, 12, 35999)],
}
W16_OVERRIDES_BY_N: Dict[int, Dict[Tuple[int, int], int]] = {
    19: {
        (5, 9): 432,
        (5, 10): 574,
        (5, 11): 739,
        (6, 8): 4096,
        (6, 9): 10299,
        (6, 10): 14499,
        (6, 11): 19199,
        (7, 9): 149999,
    },
    20: {
        (6, 8): 4096,
        (6, 9): 10299,
        (6, 10): 14499,
        (6, 11): 19199,
        (7, 9): 149999,
    },
}
EXPECTED_W16_COUNTS: Dict[int, int] = {19: 35, 20: 40}

# Calculus base points `(num, den)` for `Mix(.50, 1/4)` `H_W`
CALC_NEG_BASES: List[Tuple[int, int]] = [
    (21, 20), (11, 10), (23, 20), (6, 5), (5, 4), (13, 10), (27, 20), (7, 5),
    (3, 2), (8, 5), (7, 4), (19, 10), (21, 10), (23, 10), (5, 2), (11, 4),
    (3, 1), (7, 2), (4, 1), (5, 1), (6, 1), (8, 1), (11, 1),
]
CALC_POS_BASES: List[Tuple[int, int]] = [
    (1, 1), (21, 20), (11, 10), (6, 5), (7, 5), (8, 5), (2, 1), (3, 1), (5, 1), (10, 1), (25, 1),
]

ENDPOINTS_BY_N: Dict[int, List[Tuple[str, int]]] = {
    19: [("p_gt_20", 23), ("p_ge_211", 211), ("p_ge_347", 347)],
    20: [("p_gt_21", 23), ("p_ge_211", 211), ("p_ge_401", 401)],
}


# ==============================================================================
# 1. Lean Cap-Table Parsers & Formatting Helpers
# ==============================================================================


def parse_cell_cap_list(lean_path: Path, def_name: str) -> List[Tuple[int, int, int]]:
    txt = lean_path.read_text()
    pat = re.compile(
        rf"def {re.escape(def_name)}\s*:\s*List\s+(?:GenumCaps\.)?CellCapEntry\s*:=\s*\[(.*?)\]",
        re.S,
    )
    m = pat.search(txt)
    if m is None:
        raise ValueError(f"Could not find {def_name} in {lean_path}")
    entries: List[Tuple[int, int, int]] = []
    for em in re.finditer(
        r"\{\s*r\s*:=\s*(\d+)\s*,\s*a\s*:=\s*(\d+)\s*,\s*maxg\s*:=\s*(\d+)\s*\}",
        m.group(1),
    ):
        entries.append((int(em.group(1)), int(em.group(2)), int(em.group(3))))
    return entries


def load_w16_caps_for_n(n: int) -> List[Tuple[int, int, int]]:
    entries = parse_cell_cap_list(GENUM_CAPS_LEAN, f"genumCaps{n}")
    entries.extend(EXTRA_CAPS_BY_N[n])
    ovs = W16_OVERRIDES_BY_N[n]
    merged = [(r, a, ovs.get((r, a), mg)) for (r, a, mg) in entries]
    assert len(merged) == EXPECTED_W16_COUNTS[n], (
        f"Expected {EXPECTED_W16_COUNTS[n]} w16 caps for n={n}, got {len(merged)}"
    )
    return merged


def parse_sc_cap_cone_v3(n: int) -> List[Tuple[int, int, int]]:
    txt = SPEC_CONE_V3_LEAN.read_text()
    m = re.search(
        rf"def scCapConeV3_{n}\s*\(r a : ℕ\) : ℕ :=\s*match r with(.*?)\|\s*_ => 0",
        txt,
        re.S,
    )
    if m is None:
        raise ValueError(f"scCapConeV3_{n} not found in {SPEC_CONE_V3_LEAN}")
    out: List[Tuple[int, int, int]] = []
    for rm in re.finditer(r"\|\s*(\d+)\s*=>\s*lookupCap a\s*\[(.*?)\]", m.group(1)):
        r = int(rm.group(1))
        for am in re.finditer(r"\((\d+),\s*(\d+)\)", rm.group(2)):
            out.append((r, int(am.group(1)), int(am.group(2))))
    if not out:
        raise ValueError(f"Parsed 0 entries for scCapConeV3_{n}")
    return out


def build_combined_caps(n: int) -> Tuple[List[Tuple[int, int, int]], List[Tuple[int, int, int]], List[Tuple[int, int, int]]]:
    w16_list = load_w16_caps_for_n(n)
    sc_list = parse_sc_cap_cone_v3(n)
    w16_map = {(r, a): mg for (r, a, mg) in w16_list}
    sc_map = {(r, a): v for (r, a, v) in sc_list}
    active: List[Tuple[int, int, int]] = []
    for r in ACTIVE_RANKS:
        for a in range(r + 1, n + 1):
            sc_v = sc_map[(r, a)]
            g_v = w16_map.get((r, a), sc_v)
            comb = min(sc_v, g_v)
            if comb > 0:
                active.append((r, a, comb))
    return w16_list, sc_list, active


def fmt_rat_lean(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"({q.numerator} : ℚ) / {q.denominator}"


def rat_floor(x: float, den: int) -> Fraction:
    return Fraction(int(math.floor(x * den)), den)


def rat_ceil(x: float, den: int) -> Fraction:
    return Fraction(int(math.ceil(x * den)), den)


def simplest_rat_in(lo: Fraction, hi: Fraction) -> Fraction:
    """Return the simplest fraction in the closed interval `[lo, hi]` via Stern-Brocot / continued fractions."""
    assert lo <= hi
    if lo == hi:
        return lo
    # Check if an integer lies in [lo, hi]
    c_lo = math.ceil(lo)
    if c_lo <= hi:
        return Fraction(c_lo, 1)
    # Continued-fraction Stern-Brocot search
    a, b = lo.numerator, lo.denominator
    c, d = hi.numerator, hi.denominator
    # Shift to positive
    if a < 0:
        shift = (-a) // b + 1
        return simplest_rat_in(lo + shift, hi + shift) - shift
    p0, q0 = 0, 1
    p1, q1 = 1, 0
    while True:
        # Compare mediant or extract integer part
        k1 = a // b
        k2 = c // d
        if k1 != k2:
            # k1 + 1 lies strictly between a/b and c/d
            k = k1 + 1
            return Fraction(p0 + k * p1, q0 + k * q1)
        # Update matrix with integer part k1
        p0, p1 = p1, p0 + k1 * p1
        q0, q1 = q1, q0 + k1 * q1
        r1 = a - k1 * b
        r2 = c - k1 * d
        if r1 == 0:
            return Fraction(p1, q1)
        # Invert: d/r2 <= b/r1
        a, b, c, d = d, r2, b, r1


# ==============================================================================
# 2. Exact Pure-Python Mirrors of QuarticSharpCore / QuarticColoopBridge
# ==============================================================================


def speed_weight_quartic_tq(t: Fraction) -> Fraction:
    return Fraction(1, 1) + t


def rpp_w_quartic_tq(t: Fraction) -> Fraction:
    return (t ** 8) / (Fraction(1, 1) + t)


def hi_quartic_q(t: Fraction) -> Fraction:
    return (t ** 8) * (8 + 7 * t) / ((1 + t) ** 2)


def h_out_quartic_q(t: Fraction) -> Fraction:
    return (t ** 8) * (8 + 7 * t) / (1 + t)


def psi_quartic_q(t: Fraction) -> Fraction:
    return (t ** 7) * (64 + 111 * t + 49 * (t ** 2)) / (1 + t)


def jensen_alpha_quartic_q(t0: Fraction) -> Fraction:
    return 8 * ((1 + t0) ** 2) / (8 + 7 * t0)


def jensen_beta_quartic_q(t0: Fraction) -> Fraction:
    return (t0 ** 9) / (8 + 7 * t0)


def taylor_exp_lo_step_q(y: Fraction) -> Fraction:
    y2 = y * y
    y3 = y2 * y
    y4 = y2 * y2
    return Fraction(1, 1) + y + y2 / 2 + y3 / 6 + y4 / 24


def taylor_exp_lo_q(k_steps: int, x: Fraction) -> Fraction:
    return taylor_exp_lo_step_q(x / k_steps) ** k_steps


def taylor_exp_neg_lo_step_q(y: Fraction) -> Fraction:
    y2 = y * y
    y3 = y2 * y
    y4 = y2 * y2
    y5 = y4 * y
    return Fraction(1, 1) - y + y2 / 2 - y3 / 6 + y4 / 24 - y5 / 120


def find_t_ceil_w_quartic(m_grid: int, w_num: int, w_den: int) -> int:
    """Bit-for-bit mirror of `QuarticSharpCore.findTCeilWQuartic`."""
    if w_den <= 2 * w_num:
        return m_grid
    lo, hi = 0, m_grid
    m7 = m_grid ** 7
    for _ in range(15):
        if hi <= lo:
            return hi
        mid = (lo + hi) // 2
        mid8 = mid ** 8
        if w_num * m7 * (m_grid + mid) <= mid8 * w_den:
            hi = mid
        else:
            lo = mid + 1
    return hi


def q_quartic_of_w_up_q(m_grid: int, w_target: Fraction) -> Fraction:
    if m_grid == 0:
        return Fraction(2, 1)
    if w_target <= 0:
        return Fraction(1, 1)
    m = find_t_ceil_w_quartic(m_grid, w_target.numerator, w_target.denominator)
    return Fraction(m_grid + m, m_grid)


def q_prod_no_k0_cap_w_quartic(m_grid: int, w_hi: Fraction, s: int) -> Fraction:
    if s == 0:
        return Fraction(1, 1)
    w_avg = max(Fraction(0, 1), min(Fraction(1, 2), (w_hi - Fraction(1, 2)) / s))
    return q_quartic_of_w_up_q(m_grid, w_avg) ** s


def q_prod_cap_w_quartic(m_grid: int, w_hi: Fraction, r: int) -> Fraction:
    if r == 0:
        return Fraction(1, 1)
    if r == 1:
        return Fraction(2, 1)
    return Fraction(2, 1) * q_prod_no_k0_cap_w_quartic(m_grid, w_hi, r - 1)


def th2_quartic_w(m_grid: int, j: int, w_hi: Fraction, fj: Fraction, eta_sq: Fraction = Fraction(1, 1)) -> Fraction:
    return q_prod_cap_w_quartic(m_grid, w_hi, j) * ((fj / j) ** j) / eta_sq


def check_rat_le_pow_nat(r_num: int, r_den: int, b_num: int, b_den: int, exp_q: Fraction) -> bool:
    return (
        r_num > 0
        and r_den > 0
        and exp_q >= 0
        and (r_num ** exp_q.denominator) * (b_den ** exp_q.numerator)
        <= (b_num ** exp_q.numerator) * (r_den ** exp_q.denominator)
    )


def check_rat_le_w_div_pow_nat(
    e_num: int, e_den: int, d_num: int, d_den: int, w_end: Fraction, exp_q: Fraction
) -> bool:
    return (
        e_num > 0
        and e_den > 0
        and w_end > 0
        and exp_q >= 0
        and (e_num ** exp_q.denominator) * (d_num ** exp_q.numerator) * (w_end.denominator ** exp_q.denominator)
        <= (w_end.numerator ** exp_q.denominator) * (e_den ** exp_q.denominator) * (d_den ** exp_q.numerator)
    )


def check_quartic_bot_calculus_neg(
    n: int, d_num: int, d_den: int, cb_num: int, cb_den: int, ci_num: int, ci_den: int, cert: Dict[str, Any]
) -> bool:
    D = Fraction(d_num, d_den)
    cb = Fraction(cb_num, cb_den)
    ci = Fraction(ci_num, ci_den)
    mu_lo, mu_hi, k_mu = cert["muLo"], cert["muHi"], cert["kMu"]
    tb_l, tb_r, k_b = cert["tbL"], cert["tbR"], cert["kB"]
    ti_l, ti_r, k_i = cert["tiL"], cert["tiR"], cert["kI"]
    if not (n > 0 and d_den > 0 and d_den <= d_num and cb_num > 0 and cb_den > 0 and ci_num > 0 and ci_den > 0):
        return False
    if not (k_mu > 0 and k_b > 0 and k_i > 0 and 0 <= mu_lo <= mu_hi):
        return False
    step_mu = taylor_exp_neg_lo_step_q(mu_lo / k_mu)
    if not (step_mu > 0 and 1 <= D * (step_mu ** k_mu) and D <= taylor_exp_lo_q(k_mu, mu_hi)):
        return False
    hb_l = n * tb_l / (1 + tb_l) + n * mu_hi * hi_quartic_q(tb_l)
    hb_r = n * tb_r / (1 + tb_r) + n * mu_lo * hi_quartic_q(tb_r)
    hi_l = n * mu_hi * hi_quartic_q(ti_l)
    hi_r = n * mu_lo * hi_quartic_q(ti_r)
    exp_b = taylor_exp_lo_q(k_b, mu_lo * rpp_w_quartic_tq(tb_l))
    exp_i = taylor_exp_lo_q(k_i, mu_lo * rpp_w_quartic_tq(ti_l))
    if not (0 < tb_l <= tb_r <= 1 and hb_l <= 8 and (tb_r == 1 or 8 <= hb_r)):
        return False
    if not ((cb ** n) * (tb_r ** 8) <= (speed_weight_quartic_tq(tb_l) ** n) * (exp_b ** n)):
        return False
    if not (0 < ti_l <= ti_r <= 1 and hi_l <= 8 and (ti_r == 1 or 8 <= hi_r)):
        return False
    if not ((ci ** n) * (ti_r ** 8) <= (exp_i ** n)):
        return False
    return True


def check_quartic_bot_calculus_pos(
    n: int, c_num: int, c_den: int, cb_num: int, cb_den: int, ci_num: int, ci_den: int, cert: Dict[str, Any]
) -> bool:
    C = Fraction(c_num, c_den)
    cb = Fraction(cb_num, cb_den)
    lam_lo, lam_hi, k_lam = cert["lamLo"], cert["lamHi"], cert["kLam"]
    is_mono_dec = cert["isMonoDec"]
    t_l, t_r, k_b = cert["tL"], cert["tR"], cert["kB"]
    if not (n > 0 and c_den > 0 and c_den <= c_num and cb_num > 0 and cb_den > 0 and ci_num > 0 and ci_den > 0):
        return False
    if not (k_lam > 0 and k_b > 0 and 0 <= lam_lo <= lam_hi):
        return False
    step_lam = taylor_exp_neg_lo_step_q(lam_lo / k_lam)
    if not (step_lam > 0 and 1 <= C * (step_lam ** k_lam) and C <= taylor_exp_lo_q(k_lam, lam_hi)):
        return False
    if not ((ci_num ** 2) * c_num <= (ci_den ** 2) * c_den):
        return False
    if not ((cb_num ** 2) * c_num <= 4 * (cb_den ** 2) * c_den):
        return False
    if not (0 < t_l <= t_r <= 1):
        return False
    if is_mono_dec:
        return (
            lam_hi * psi_quartic_q(t_l) <= 1
            and (t_r == 1 or 1 <= lam_lo * psi_quartic_q(t_r))
            and n * t_r / (1 + t_r) - 8 - n * lam_lo * hi_quartic_q(t_l) <= 0
        )
    step_b = taylor_exp_neg_lo_step_q(lam_hi * rpp_w_quartic_tq(t_r) / k_b)
    return (
        lam_hi * psi_quartic_q(t_l) <= 1
        and n * t_l / (1 + t_l) - 8 - n * lam_lo * hi_quartic_q(t_l) <= 0
        and (t_r == 1 or 0 <= n * t_r / (1 + t_r) - 8 - n * lam_hi * hi_quartic_q(t_r))
        and step_b > 0
        and (cb ** n) * (t_r ** 8) <= (speed_weight_quartic_tq(t_l) ** n) * ((step_b ** k_b) ** n)
    )


def check_lagrange_min_cert(cert: Dict[str, Any]) -> bool:
    mu, t_l, t_r, k_exp, bound = cert["mu"], cert["tL"], cert["tR"], cert["kExp"], cert["bound"]
    return (
        mu >= 0
        and k_exp > 0
        and bound > 0
        and 0 < t_l <= t_r <= 1
        and mu * hi_quartic_q(t_l) <= 8
        and (t_r == 1 or 8 <= mu * hi_quartic_q(t_r))
        and (t_r ** 8) <= bound * taylor_exp_lo_q(k_exp, mu * rpp_w_quartic_tq(t_l))
    )


def check_lagrange_mout_cert(n: int, cert: Dict[str, Any]) -> bool:
    mu, t_l, t_r, k_exp, bound = cert["mu"], cert["tL"], cert["tR"], cert["kExp"], cert["bound"]
    return (
        n >= 8
        and mu >= 0
        and k_exp > 0
        and bound > 0
        and 0 < t_l <= t_r <= 1
        and (n - 8) * t_l + mu * h_out_quartic_q(t_l) <= 8
        and (t_r == 1 or 8 <= (n - 8) * t_r + mu * h_out_quartic_q(t_r))
        and (t_r ** 8) <= bound * ((1 + t_l) ** n) * taylor_exp_lo_q(k_exp, mu * rpp_w_quartic_tq(t_l))
    )


def check_exp_div_pow_q(k_exp: int, m: int, x: Fraction, w: Fraction, cap: Fraction) -> bool:
    if k_exp <= 0 or w <= 0 or cap <= 0:
        return False
    if x <= 0:
        return 1 <= cap * (w ** m) * taylor_exp_lo_q(k_exp, -x)
    step = taylor_exp_neg_lo_step_q(x / k_exp)
    return step > 0 and 1 <= cap * (w ** m) * (step ** k_exp)


def check_exp_endpoint_cert(
    m: int, mu: Fraction, alpha: Fraction, beta: Fraction, w_lo: Fraction, w_hi: Fraction, cert: Dict[str, Any]
) -> bool:
    return (
        check_exp_div_pow_q(cert["kLo"], m, mu * (alpha * w_lo - beta), w_lo, cert["bound"])
        and check_exp_div_pow_q(cert["kHi"], m, mu * (alpha * w_hi - beta), w_hi, cert["bound"])
    )


def check_tail_cut_direct_w2_q(
    n: int, r: int, s: int, k_exp1: int, k_exp2: int,
    w_lo: Fraction, w_hi: Fraction, w_cut: Fraction, h_val: Fraction,
    mu1: Fraction, mu2: Fraction, e_cap1: Fraction, e_cap2: Fraction,
    cert_in1: Dict[str, Any], cert_out1: Dict[str, Any],
    cert_in2: Dict[str, Any], cert_out2: Dict[str, Any],
) -> bool:
    if not (n > 0 and 1 <= r <= n and 1 <= s <= n and 0 < w_lo <= w_hi and 0 <= w_cut):
        return False
    if not (h_val > 0 and mu1 >= 0 and mu2 >= 0 and e_cap1 >= 0 and e_cap2 >= 0):
        return False
    if not (cert_in1["mu"] == mu1 and cert_out1["mu"] == mu1 and cert_in2["mu"] == mu2 and cert_out2["mu"] == mu2):
        return False
    if not (
        check_lagrange_min_cert(cert_in1) and check_lagrange_mout_cert(n, cert_out1)
        and check_lagrange_min_cert(cert_in2) and check_lagrange_mout_cert(n, cert_out2)
    ):
        return False
    if not (
        check_exp_div_pow_q(k_exp1, n, mu1 * (w_lo - Fraction(1, 2)), w_lo, e_cap1)
        and check_exp_div_pow_q(k_exp1, n, mu1 * (w_hi - Fraction(1, 2)), w_hi, e_cap1)
        and check_exp_div_pow_q(k_exp2, 1, mu2 * w_cut, Fraction(1, 1), e_cap2)
    ):
        return False
    h_pow = h_val ** n
    for k0_in in (True, False):
        rr = (r - 1) if k0_in else r
        qk0 = Fraction(1, 1) if k0_in else Fraction(1, 2 ** n)
        for t in range(rr + 1):
            if t <= n - s and rr - t <= s - 1:
                prod = (
                    e_cap1 * e_cap2 * qk0
                    * (cert_in1["bound"] ** (rr - t))
                    * (cert_out1["bound"] ** (s - 1 - (rr - t)))
                    * (cert_in2["bound"] ** t)
                    * (cert_out2["bound"] ** (n - s - t))
                )
                if h_pow * prod > 1:
                    return False
    return True


def check_rat_log_cert(n: int, ratio: Fraction, b_val: Fraction, m: int, t: int, r_rem: Fraction) -> bool:
    if not (ratio > 0 and r_rem >= 0 and m + r_rem <= 2 * b_val):
        return False
    e_lo = Fraction(2718281828, 1000000000)
    s_val = Fraction(0, 1)
    term = Fraction(1, 1)
    for i in range(t):
        if i > 0:
            term = term * r_rem / i
        s_val += term
    return (ratio ** n) < (e_lo ** m) * s_val


def check_cell_row_vor2d(n: int, b_scen: Fraction, row: Dict[str, Any]) -> bool:
    r, m = row["r"], row["m"]
    fs, fs_nat, ps_nat = row["Fs"], row["FsNat"], row["PsNat"]
    if not (0 < m <= 16 and len(fs) == m and len(fs_nat) == m and len(ps_nat) == m and row["B'"] <= b_scen):
        return False
    for j in range(m):
        if Fraction(fs_nat[j], HKZ3_SCALE) > fs[j]:
            return False
    for j in range(m):
        prev_f = fs_nat[j - 1] if j > 0 else 0
        if not (prev_f < fs_nat[j] and ps_nat[j] > 0):
            return False
    for a in range(m):
        prev_f = fs_nat[a - 1] if a > 0 else 0
        prev_p = ps_nat[a - 1] if a > 0 else 1
        for b in range(a, m):
            length = b - a + 1
            if ps_nat[b] * VOR2D_CERT16[length] > prev_p * ((fs_nat[b] - prev_f) ** length):
                return False
    p_last = Fraction(ps_nat[m - 1], HKZ3_SCALE ** m)
    ratio = row["X"] / (4 * (n ** 2) * p_last)
    cm, ct, cr = row["cert"]
    return check_rat_log_cert(n, ratio, row["B'"], cm, ct, cr)


# ==============================================================================
# 3. Exact Calculus & Tail-Cut `H_W` Synthesizers
# ==============================================================================


def _bracket_log_rat(num: int, den: int) -> Tuple[Fraction, Fraction, int]:
    if num == den:
        return Fraction(0, 1), Fraction(0, 1), 1
    val = math.log(num / den)
    k_steps = 8 if val <= 1.2 else (16 if val <= 2.5 else 32)
    B = Fraction(num, den)
    scale = 100000
    lo_n = max(0, int(math.floor(val * scale)) - 1)
    hi_n = int(math.ceil(val * scale)) + 1
    while lo_n > 0:
        lo = Fraction(lo_n, scale)
        step = taylor_exp_neg_lo_step_q(lo / k_steps)
        if step > 0 and 1 <= B * (step ** k_steps):
            break
        lo_n -= 1
    while True:
        hi = Fraction(hi_n, scale)
        if B <= taylor_exp_lo_q(k_steps, hi):
            break
        hi_n += 1
    return Fraction(lo_n, scale), Fraction(hi_n, scale), k_steps


def synthesize_quartic_calc_neg(n: int, d_num: int, d_den: int) -> Tuple[int, int, int, int, Dict[str, Any]]:
    mu_lo, mu_hi, k_mu = _bracket_log_rat(d_num, d_den)
    mu_lo_f, mu_hi_f = float(mu_lo), float(mu_hi)
    t_den, c_den = 50000, 100000

    def hb_f(t: float, mu: float) -> float:
        return n * t / (1.0 + t) + n * mu * (t ** 8) * (8.0 + 7.0 * t) / ((1.0 + t) ** 2)

    def hi_f(t: float, mu: float) -> float:
        return n * mu * (t ** 8) * (8.0 + 7.0 * t) / ((1.0 + t) ** 2)

    # Outer tb* where hb(tb*, mu) = 8
    if hb_f(1.0, mu_hi_f) <= 8.0:
        tb_l, tb_r = Fraction(1, 1), Fraction(1, 1)
    else:
        lo, hi = 1e-6, 1.0
        for _ in range(55):
            mid = 0.5 * (lo + hi)
            if hb_f(mid, mu_hi_f) <= 8.0:
                lo = mid
            else:
                hi = mid
        tb_l = max(Fraction(1, t_den), rat_floor(lo, t_den))
        while n * tb_l / (1 + tb_l) + n * mu_hi * hi_quartic_q(tb_l) > 8:
            tb_l = max(Fraction(1, t_den), tb_l - Fraction(1, t_den))
        if hb_f(1.0, mu_lo_f) < 8.0:
            tb_r = Fraction(1, 1)
        else:
            lo2, hi2 = float(tb_l), 1.0
            for _ in range(55):
                mid = 0.5 * (lo2 + hi2)
                if hb_f(mid, mu_lo_f) < 8.0:
                    lo2 = mid
                else:
                    hi2 = mid
            tb_r = min(Fraction(1, 1), rat_ceil(hi2, t_den))
            while tb_r < 1 and n * tb_r / (1 + tb_r) + n * mu_lo * hi_quartic_q(tb_r) < 8:
                tb_r = min(Fraction(1, 1), tb_r + Fraction(1, t_den))

    # Inner ti* where hi(ti*, mu) = 8
    if hi_f(1.0, mu_hi_f) <= 8.0:
        ti_l, ti_r = Fraction(1, 1), Fraction(1, 1)
    else:
        lo, hi = 1e-6, 1.0
        for _ in range(55):
            mid = 0.5 * (lo + hi)
            if hi_f(mid, mu_hi_f) <= 8.0:
                lo = mid
            else:
                hi = mid
        ti_l = max(Fraction(1, t_den), rat_floor(lo, t_den))
        while n * mu_hi * hi_quartic_q(ti_l) > 8:
            ti_l = max(Fraction(1, t_den), ti_l - Fraction(1, t_den))
        if hi_f(1.0, mu_lo_f) < 8.0:
            ti_r = Fraction(1, 1)
        else:
            lo2, hi2 = float(ti_l), 1.0
            for _ in range(55):
                mid = 0.5 * (lo2 + hi2)
                if hi_f(mid, mu_lo_f) < 8.0:
                    lo2 = mid
                else:
                    hi2 = mid
            ti_r = min(Fraction(1, 1), rat_ceil(hi2, t_den))
            while ti_r < 1 and n * mu_lo * hi_quartic_q(ti_r) < 8:
                ti_r = min(Fraction(1, 1), ti_r + Fraction(1, t_den))

    k_b = 4 if float(mu_lo * rpp_w_quartic_tq(tb_l)) <= 0.5 else 8
    k_i = 4 if float(mu_lo * rpp_w_quartic_tq(ti_l)) <= 0.5 else 8
    exp_b = taylor_exp_lo_q(k_b, mu_lo * rpp_w_quartic_tq(tb_l))
    exp_i = taylor_exp_lo_q(k_i, mu_lo * rpp_w_quartic_tq(ti_l))

    cb_exact = float(speed_weight_quartic_tq(tb_l)) * float(exp_b) / (float(tb_r) ** (8.0 / n))
    ci_exact = float(exp_i) / (float(ti_r) ** (8.0 / n))
    cb_q = rat_floor(cb_exact, c_den)
    while (cb_q ** n) * (tb_r ** 8) > (speed_weight_quartic_tq(tb_l) ** n) * (exp_b ** n):
        cb_q -= Fraction(1, c_den)
    ci_q = rat_floor(ci_exact, c_den)
    while (ci_q ** n) * (ti_r ** 8) > (exp_i ** n):
        ci_q -= Fraction(1, c_den)

    cert = {
        "muLo": mu_lo, "muHi": mu_hi, "kMu": k_mu,
        "tbL": tb_l, "tbR": tb_r, "kB": k_b,
        "tiL": ti_l, "tiR": ti_r, "kI": k_i,
    }
    assert check_quartic_bot_calculus_neg(n, d_num, d_den, cb_q.numerator, cb_q.denominator, ci_q.numerator, ci_q.denominator, cert)
    return cb_q.numerator, cb_q.denominator, ci_q.numerator, ci_q.denominator, cert


def synthesize_quartic_calc_pos(n: int, c_num: int, c_den: int) -> Tuple[int, int, int, int, Dict[str, Any]]:
    lam_lo, lam_hi, k_lam = _bracket_log_rat(c_num, c_den)
    lam_lo_f, lam_hi_f = float(lam_lo), float(lam_hi)
    t_den, val_den = 50000, 100000
    C_f = c_num / c_den

    # ci <= C^{-1/2}
    ci_q = rat_floor(C_f ** (-0.5), val_den)
    while (ci_q.numerator ** 2) * c_num > (ci_q.denominator ** 2) * c_den:
        ci_q -= Fraction(1, val_den)

    def psi_f(t: float) -> float:
        return (t ** 7) * (64.0 + 111.0 * t + 49.0 * t * t) / (1.0 + t)

    def phi_f(t: float, lam: float) -> float:
        return n * t / (1.0 + t) - 8.0 - n * lam * (t ** 8) * (8.0 + 7.0 * t) / ((1.0 + t) ** 2)

    # Peak of Phi(t) occurs where lam * psi(t) = 1
    if lam_hi_f * psi_f(1.0) <= 1.0:
        t_peak = 1.0
    else:
        lo, hi = 1e-6, 1.0
        for _ in range(55):
            mid = 0.5 * (lo + hi)
            if lam_hi_f * psi_f(mid) <= 1.0:
                lo = mid
            else:
                hi = mid
        t_peak = lo

    # Mode 1 (isMonoDec=True) if Phi(t_peak) <= 0
    if phi_f(t_peak, lam_lo_f) < -1e-4:
        t_l = max(Fraction(1, t_den), rat_floor(t_peak, t_den))
        while lam_hi * psi_quartic_q(t_l) > 1:
            t_l = max(Fraction(1, t_den), t_l - Fraction(1, t_den))
        if lam_lo_f * psi_f(1.0) < 1.0:
            t_r = Fraction(1, 1)
        else:
            lo2, hi2 = float(t_l), 1.0
            for _ in range(55):
                mid = 0.5 * (lo2 + hi2)
                if lam_lo_f * psi_f(mid) < 1.0:
                    lo2 = mid
                else:
                    hi2 = mid
            t_r = min(Fraction(1, 1), rat_ceil(hi2, t_den))
            while t_r < 1 and lam_lo * psi_quartic_q(t_r) < 1:
                t_r = min(Fraction(1, 1), t_r + Fraction(1, t_den))
        if n * t_r / (1 + t_r) - 8 - n * lam_lo * hi_quartic_q(t_l) <= 0:
            cb_q = rat_floor(2.0 * (C_f ** (-0.5)), val_den)
            while (cb_q.numerator ** 2) * c_num > 4 * (cb_q.denominator ** 2) * c_den:
                cb_q -= Fraction(1, val_den)
            cert = {
                "lamLo": lam_lo, "lamHi": lam_hi, "kLam": k_lam,
                "isMonoDec": True, "tL": t_l, "tR": t_r, "kB": 4,
            }
            assert check_quartic_bot_calculus_pos(n, c_num, c_den, cb_q.numerator, cb_q.denominator, ci_q.numerator, ci_q.denominator, cert)
            return cb_q.numerator, cb_q.denominator, ci_q.numerator, ci_q.denominator, cert

    # Mode 2 (isMonoDec=False): unique interior zero of Phi on (0, t_peak)
    lo, hi = 1e-6, t_peak
    for _ in range(55):
        mid = 0.5 * (lo + hi)
        if phi_f(mid, lam_lo_f) <= 0.0:
            lo = mid
        else:
            hi = mid
    t_l = max(Fraction(1, t_den), rat_floor(lo, t_den))
    while lam_hi * psi_quartic_q(t_l) > 1 or n * t_l / (1 + t_l) - 8 - n * lam_lo * hi_quartic_q(t_l) > 0:
        t_l = max(Fraction(1, t_den), t_l - Fraction(1, t_den))
    if phi_f(t_peak, lam_hi_f) <= 0.0:
        t_r = Fraction(1, 1)
    else:
        lo2, hi2 = float(t_l), t_peak
        for _ in range(55):
            mid = 0.5 * (lo2 + hi2)
            if phi_f(mid, lam_hi_f) < 0.0:
                lo2 = mid
            else:
                hi2 = mid
        t_r = min(Fraction(1, 1), rat_ceil(hi2, t_den))
        while t_r < 1 and n * t_r / (1 + t_r) - 8 - n * lam_hi * hi_quartic_q(t_r) < 0:
            t_r = min(Fraction(1, 1), t_r + Fraction(1, t_den))
    k_b = 4 if float(lam_hi * rpp_w_quartic_tq(t_r)) <= 0.5 else 16
    step_b = taylor_exp_neg_lo_step_q(lam_hi * rpp_w_quartic_tq(t_r) / k_b)
    while step_b <= 0:
        k_b *= 2
        step_b = taylor_exp_neg_lo_step_q(lam_hi * rpp_w_quartic_tq(t_r) / k_b)
    cb_box = float(speed_weight_quartic_tq(t_l)) * (float(step_b) ** k_b) / (float(t_r) ** (8.0 / n))
    cb_at1 = 2.0 * (C_f ** (-0.5))
    cb_q = rat_floor(min(cb_box, cb_at1), val_den)
    while (
        (cb_q.numerator ** 2) * c_num > 4 * (cb_q.denominator ** 2) * c_den
        or (cb_q ** n) * (t_r ** 8) > (speed_weight_quartic_tq(t_l) ** n) * ((step_b ** k_b) ** n)
    ):
        cb_q -= Fraction(1, val_den)
    cert = {
        "lamLo": lam_lo, "lamHi": lam_hi, "kLam": k_lam,
        "isMonoDec": False, "tL": t_l, "tR": t_r, "kB": k_b,
    }
    assert check_quartic_bot_calculus_pos(n, c_num, c_den, cb_q.numerator, cb_q.denominator, ci_q.numerator, ci_q.denominator, cert)
    return cb_q.numerator, cb_q.denominator, ci_q.numerator, ci_q.denominator, cert


def synthesize_calc_table_for_n(n: int) -> List[Dict[str, Any]]:
    rows: List[Dict[str, Any]] = []
    for d_num, d_den in CALC_NEG_BASES:
        cb_n, cb_d, ci_n, ci_d, cert = synthesize_quartic_calc_neg(n, d_num, d_den)
        tag = f"n{int(round(100.0 * d_num / d_den))}"
        rows.append({
            "tag": tag, "is_pos": False, "b_num": d_num, "b_den": d_den,
            "cb_num": cb_n, "cb_den": cb_d, "ci_num": ci_n, "ci_den": ci_d, "cert": cert,
        })
    for c_num, c_den in CALC_POS_BASES:
        cb_n, cb_d, ci_n, ci_d, cert = synthesize_quartic_calc_pos(n, c_num, c_den)
        tag = f"p{int(round(100.0 * c_num / c_den))}"
        rows.append({
            "tag": tag, "is_pos": True, "b_num": c_num, "b_den": c_den,
            "cb_num": cb_n, "cb_den": cb_d, "ci_num": ci_n, "ci_den": ci_d, "cert": cert,
        })
    return rows


def synthesize_lagrange_min_cert(mu: Fraction, t_den: int = 20000) -> Dict[str, Any]:
    mu_f = float(mu)
    if mu == 0 or mu_f * float(hi_quartic_q(Fraction(1, 1))) <= 8.0:
        t_l, t_r = Fraction(1, 1), Fraction(1, 1)
    else:
        lo, hi = 1e-6, 1.0
        for _ in range(55):
            mid = 0.5 * (lo + hi)
            val = mu_f * (mid ** 8) * (8.0 + 7.0 * mid) / ((1.0 + mid) ** 2)
            if val <= 8.0:
                lo = mid
            else:
                hi = mid
        t_l = max(Fraction(1, t_den), rat_floor(lo, t_den))
        while mu * hi_quartic_q(t_l) > 8:
            t_l = max(Fraction(1, t_den), t_l - Fraction(1, t_den))
        t_r = min(Fraction(1, 1), rat_ceil(hi, t_den))
        while t_r < 1 and mu * hi_quartic_q(t_r) < 8:
            t_r = min(Fraction(1, 1), t_r + Fraction(1, t_den))
    arg = mu * rpp_w_quartic_tq(t_l)
    k_exp = 4 if float(arg) <= 1.0 else (8 if float(arg) <= 3.0 else 16)
    denom = taylor_exp_lo_q(k_exp, arg)
    exact_b = (t_r ** 8) / denom
    # Compact rational upper bound within 0.05%
    bound = simplest_rat_in(exact_b, exact_b * Fraction(10005, 10000))
    cert = {"mu": mu, "tL": t_l, "tR": t_r, "kExp": k_exp, "bound": bound}
    assert check_lagrange_min_cert(cert)
    return cert


def synthesize_lagrange_mout_cert(n: int, mu: Fraction, t_den: int = 20000) -> Dict[str, Any]:
    mu_f = float(mu)

    def g_f(t: float) -> float:
        return (n - 8) * t + mu_f * (t ** 8) * (8.0 + 7.0 * t) / (1.0 + t)

    if g_f(1.0) <= 8.0:
        t_l, t_r = Fraction(1, 1), Fraction(1, 1)
    else:
        lo, hi = 1e-6, 1.0
        for _ in range(55):
            mid = 0.5 * (lo + hi)
            if g_f(mid) <= 8.0:
                lo = mid
            else:
                hi = mid
        t_l = max(Fraction(1, t_den), rat_floor(lo, t_den))
        while (n - 8) * t_l + mu * h_out_quartic_q(t_l) > 8:
            t_l = max(Fraction(1, t_den), t_l - Fraction(1, t_den))
        t_r = min(Fraction(1, 1), rat_ceil(hi, t_den))
        while t_r < 1 and (n - 8) * t_r + mu * h_out_quartic_q(t_r) < 8:
            t_r = min(Fraction(1, 1), t_r + Fraction(1, t_den))
    arg = mu * rpp_w_quartic_tq(t_l)
    k_exp = 4 if float(arg) <= 1.0 else (8 if float(arg) <= 3.0 else 16)
    denom = ((1 + t_l) ** n) * taylor_exp_lo_q(k_exp, arg)
    exact_b = (t_r ** 8) / denom
    bound = simplest_rat_in(exact_b, exact_b * Fraction(10005, 10000))
    cert = {"mu": mu, "tL": t_l, "tR": t_r, "kExp": k_exp, "bound": bound}
    assert check_lagrange_mout_cert(n, cert)
    return cert


def synthesize_exp_div_pow(m: int, x: Fraction, w: Fraction) -> Tuple[int, Fraction]:
    x_f = float(x)
    if x <= 0:
        k_exp = 4 if abs(x_f) <= 1.0 else (8 if abs(x_f) <= 3.0 else (16 if abs(x_f) <= 8.0 else 32))
        exact = Fraction(1, 1) / ((w ** m) * taylor_exp_lo_q(k_exp, -x))
    else:
        k_exp = max(4, int(math.ceil(x_f * 4.0)))
        step = taylor_exp_neg_lo_step_q(x / k_exp)
        while step <= 0:
            k_exp *= 2
            step = taylor_exp_neg_lo_step_q(x / k_exp)
        exact = Fraction(1, 1) / ((w ** m) * (step ** k_exp))
    cap = simplest_rat_in(exact, exact * Fraction(1001, 1000))
    assert check_exp_div_pow_q(k_exp, m, x, w, cap)
    return k_exp, cap


def synthesize_tail_cut2_for_interval(
    n: int, s: int, w_lo: Fraction, w_hi: Fraction, w_cut: Fraction
) -> Dict[int, Dict[str, Any]]:
    """Synthesize exact two-parameter unmixed `checkTailCutDirectW2Q` certs for `r in {5,6,7,8}`."""
    w_lo_f, w_hi_f, w_cut_f = float(w_lo), float(w_hi), float(w_cut)
    ts = [i / 1500.0 for i in range(1, 1501)]
    ws = [(t ** 8) / (1.0 + t) for t in ts]
    qs = [1.0 + t for t in ts]
    mu1_grid = [0, 1, 2, 3, 5, 7, 10, 14, 19, 25, 34, 46, 62]
    mu2_opt = (n - s) / max(w_cut_f, 1e-6)
    mu2_grid = sorted(set(
        max(1, int(round(mult * mu2_opt)))
        for mult in (0.15, 0.30, 0.55, 0.85, 1.15, 1.55, 2.10)
    ))
    m1_f = {
        mu: (
            max((t ** 8) * math.exp(-mu * w) for t, w in zip(ts, ws)),
            max(((t ** 8) / (q ** n)) * math.exp(-mu * w) for t, w, q in zip(ts, ws, qs)),
        )
        for mu in mu1_grid
    }
    m2_f = {
        mu: (
            max((t ** 8) * math.exp(-mu * w) for t, w in zip(ts, ws)),
            max(((t ** 8) / (q ** n)) * math.exp(-mu * w) for t, w, q in zip(ts, ws, qs)),
        )
        for mu in mu2_grid
    }

    # Cache exact Lagrange certs per mu
    in_cache: Dict[int, Dict[str, Any]] = {}
    out_cache: Dict[int, Dict[str, Any]] = {}

    def get_lag(mu_int: int) -> Tuple[Dict[str, Any], Dict[str, Any]]:
        if mu_int not in in_cache:
            mu_q = Fraction(mu_int, 1)
            in_cache[mu_int] = synthesize_lagrange_min_cert(mu_q, t_den=5000)
            out_cache[mu_int] = synthesize_lagrange_mout_cert(n, mu_q, t_den=5000)
        return in_cache[mu_int], out_cache[mu_int]

    out: Dict[int, Dict[str, Any]] = {}
    for r in ACTIVE_RANKS:
        # Rank (mu1, mu2) candidates by float H_tail
        cands: List[Tuple[float, int, int]] = []
        for mu1 in mu1_grid:
            mi1, mo1 = m1_f[mu1]
            ep1 = max(math.exp(mu1 * (w_lo_f - 0.5)) / (w_lo_f ** n), math.exp(mu1 * (w_hi_f - 0.5)) / (w_hi_f ** n))
            for mu2 in mu2_grid:
                mi2, mo2 = m2_f[mu2]
                pref = ep1 * math.exp(mu2 * w_cut_f)
                worst = 0.0
                for k0_in in (True, False):
                    rr = (r - 1) if k0_in else r
                    qk0 = 1.0 if k0_in else (2.0 ** (-n))
                    for t in range(max(0, rr - (s - 1)), min(rr, n - s) + 1):
                        rhs = pref * qk0 * (mi1 ** (rr - t)) * (mo1 ** (s - 1 - (rr - t))) * (mi2 ** t) * (mo2 ** (n - s - t))
                        if rhs > worst:
                            worst = rhs
                h_est = worst ** (-1.0 / n)
                cands.append((h_est, mu1, mu2))
        cands.sort(key=lambda z: -z[0])
        best: Optional[Dict[str, Any]] = None
        for _, mu1_int, mu2_int in cands[:3]:
            mu1_q, mu2_q = Fraction(mu1_int, 1), Fraction(mu2_int, 1)
            cert_in1, cert_out1 = get_lag(mu1_int)
            cert_in2, cert_out2 = get_lag(mu2_int)
            k1_lo, c1_lo = synthesize_exp_div_pow(n, mu1_q * (w_lo - Fraction(1, 2)), w_lo)
            k1_hi, c1_hi = synthesize_exp_div_pow(n, mu1_q * (w_hi - Fraction(1, 2)), w_hi)
            k_exp1 = max(k1_lo, k1_hi)
            e_cap1 = max(c1_lo, c1_hi)
            # Re-verify both endpoints with common k_exp1 and e_cap1
            while not (
                check_exp_div_pow_q(k_exp1, n, mu1_q * (w_lo - Fraction(1, 2)), w_lo, e_cap1)
                and check_exp_div_pow_q(k_exp1, n, mu1_q * (w_hi - Fraction(1, 2)), w_hi, e_cap1)
            ):
                k_exp1 *= 2
                e_cap1 = e_cap1 * Fraction(1002, 1000)
            k_exp2, e_cap2 = synthesize_exp_div_pow(1, mu2_q * w_cut, Fraction(1, 1))
            worst_q = Fraction(0, 1)
            for k0_in in (True, False):
                rr = (r - 1) if k0_in else r
                qk0 = Fraction(1, 1) if k0_in else Fraction(1, 2 ** n)
                for t in range(rr + 1):
                    if t <= n - s and rr - t <= s - 1:
                        prod = (
                            e_cap1 * e_cap2 * qk0
                            * (cert_in1["bound"] ** (rr - t))
                            * (cert_out1["bound"] ** (s - 1 - (rr - t)))
                            * (cert_in2["bound"] ** t)
                            * (cert_out2["bound"] ** (n - s - t))
                        )
                        if prod > worst_q:
                            worst_q = prod
            h_f = float(worst_q) ** (-1.0 / n)
            h_val = rat_floor(h_f * 0.9999, 10)
            while h_val > 0 and (h_val ** n) * worst_q > 1:
                h_val -= Fraction(1, 10)
            if h_val > 0 and check_tail_cut_direct_w2_q(
                n, r, s, k_exp1, k_exp2, w_lo, w_hi, w_cut, h_val,
                mu1_q, mu2_q, e_cap1, e_cap2, cert_in1, cert_out1, cert_in2, cert_out2,
            ):
                if best is None or h_val > best["H_val"]:
                    best = {
                        "r": r, "s": s, "kExp1": k_exp1, "kExp2": k_exp2,
                        "W_lo": w_lo, "W_hi": w_hi, "W_cut": w_cut, "H_val": h_val,
                        "mu1": mu1_q, "mu2": mu2_q, "eCap1": e_cap1, "eCap2": e_cap2,
                        "certIn1": cert_in1, "certOut1": cert_out1,
                        "certIn2": cert_in2, "certOut2": cert_out2,
                    }
        assert best is not None, f"TailCut2 synthesis failed for n={n}, r={r}, s={s}, [{w_lo},{w_hi}], wc={w_cut}"
        out[r] = best
    return out


def compute_best_hw_for_interval(
    n: int, w_lo: Fraction, w_hi: Fraction, calc_table: List[Dict[str, Any]]
) -> Dict[int, Dict[str, Any]]:
    """Choose best certified `H_val` among `DirectW` and `SchurWJensen` (`Pos` & `Neg`) for each `r in {5,6,7,8}`."""
    d_lo = w_lo - Fraction(1, 2)
    d_hi = w_hi - Fraction(1, 2)
    d_lo_f, d_hi_f = float(d_lo), float(d_hi)
    w_lo_f, w_hi_f = float(w_lo), float(w_hi)

    # Best Jensen tangent t0 maximizing s2_max = 1 + alpha(t0) * d_lo - (n - 1) * beta(t0)
    best_t0 = Fraction(1, 2)
    best_s2 = Fraction(-1, 1)
    for num in range(1, 201):
        t0 = Fraction(num, 200)
        s2 = Fraction(1, 1) + jensen_alpha_quartic_q(t0) * d_lo - (n - 1) * jensen_beta_quartic_q(t0)
        if s2 > best_s2:
            best_s2 = s2
            best_t0 = t0
    s2_lo = rat_floor(float(best_s2), 20000) if best_s2 > 0 else Fraction(0, 1)
    while s2_lo > best_s2:
        s2_lo -= Fraction(1, 20000)

    out: Dict[int, Dict[str, Any]] = {}
    for r in ACTIVE_RANKS:
        best: Optional[Dict[str, Any]] = None
        for row in calc_table:
            b_num, b_den = row["b_num"], row["b_den"]
            cb_n, cb_d = row["cb_num"], row["cb_den"]
            ci_n, ci_d = row["ci_num"], row["ci_den"]
            cb_q, ci_q = Fraction(cb_n, cb_d), Fraction(ci_n, ci_d)
            base_f = b_num / b_den

            if row["is_pos"]:
                # DirectW Pos
                r_lo_f = base_f ** d_lo_f
                r_lo_q = rat_floor(r_lo_f, 20000)
                while r_lo_q > 0 and not check_rat_le_pow_nat(r_lo_q.numerator, r_lo_q.denominator, b_num, b_den, d_lo):
                    r_lo_q -= Fraction(1, 20000)
                if r_lo_q > 0:
                    rhs = w_lo * r_lo_q * (cb_q ** (n - r)) * (ci_q ** (r - 1))
                    h_q = rat_floor(float(rhs), 20)
                    while h_q > rhs:
                        h_q -= Fraction(1, 20)
                    if h_q > 0 and (best is None or h_q > best["H_val"]):
                        best = {
                            "mode": "direct_pos", "tag": row["tag"], "H_val": h_q,
                            "aux_num": r_lo_q.numerator, "aux_den": r_lo_q.denominator,
                            "calc": row,
                        }
                # SchurWJensen Pos
                if s2_lo > 0 and r_lo_q > 0:
                    rhs = s2_lo * r_lo_q * (cb_q ** (n - 1 - r)) * (ci_q ** r)
                    h_q = rat_floor(float(rhs), 20)
                    while h_q > rhs:
                        h_q -= Fraction(1, 20)
                    if h_q > 0 and (best is None or h_q > best["H_val"]):
                        best = {
                            "mode": "schur_pos", "tag": row["tag"], "H_val": h_q,
                            "t0": best_t0, "s2_lo": s2_lo,
                            "aux_num": r_lo_q.numerator, "aux_den": r_lo_q.denominator,
                            "calc": row,
                        }
            else:
                # DirectW Neg
                e_lo_f = w_lo_f * (base_f ** (-d_lo_f))
                e_hi_f = w_hi_f * (base_f ** (-d_hi_f))
                e_min_q = rat_floor(min(e_lo_f, e_hi_f), 20000)
                while e_min_q > 0 and not (
                    check_rat_le_w_div_pow_nat(e_min_q.numerator, e_min_q.denominator, b_num, b_den, w_lo, d_lo)
                    and check_rat_le_w_div_pow_nat(e_min_q.numerator, e_min_q.denominator, b_num, b_den, w_hi, d_hi)
                ):
                    e_min_q -= Fraction(1, 20000)
                if e_min_q > 0:
                    rhs = e_min_q * (cb_q ** (n - r)) * (ci_q ** (r - 1))
                    h_q = rat_floor(float(rhs), 20)
                    while h_q > rhs:
                        h_q -= Fraction(1, 20)
                    if h_q > 0 and (best is None or h_q > best["H_val"]):
                        best = {
                            "mode": "direct_neg", "tag": row["tag"], "H_val": h_q,
                            "aux_num": e_min_q.numerator, "aux_den": e_min_q.denominator,
                            "calc": row,
                        }
                # SchurWJensen Neg
                if s2_lo > 0:
                    r_hi_f = base_f ** (-d_hi_f)
                    r_hi_q = rat_floor(r_hi_f, 20000)
                    while r_hi_q > 0 and not check_rat_le_w_div_pow_nat(
                        r_hi_q.numerator, r_hi_q.denominator, b_num, b_den, Fraction(1, 1), d_hi
                    ):
                        r_hi_q -= Fraction(1, 20000)
                    if r_hi_q > 0:
                        rhs = s2_lo * r_hi_q * (cb_q ** (n - 1 - r)) * (ci_q ** r)
                        h_q = rat_floor(float(rhs), 20)
                        while h_q > rhs:
                            h_q -= Fraction(1, 20)
                        if h_q > 0 and (best is None or h_q > best["H_val"]):
                            best = {
                                "mode": "schur_neg", "tag": row["tag"], "H_val": h_q,
                                "t0": best_t0, "s2_lo": s2_lo,
                                "aux_num": r_hi_q.numerator, "aux_den": r_hi_q.denominator,
                                "calc": row,
                            }
        assert best is not None, f"No H_W cert found for n={n}, r={r}, [{w_lo}, {w_hi}]"
        out[r] = best
    return out


# ==============================================================================
# 4. Exact `O(1)` Tangent-Quadratic `Coloop λ-Shift` R++ Synthesizer
# ==============================================================================


def quad_max_on_q(alpha: Fraction, b_slope: Fraction, rho: Fraction, c_slope: Fraction, lo: Fraction, hi: Fraction) -> Fraction:
    v_lo = (alpha + b_slope * lo) * (rho - c_slope * lo)
    v_hi = (alpha + b_slope * hi) * (rho - c_slope * hi)
    if c_slope <= 0:
        return v_lo if v_lo >= v_hi else v_hi
    x_star = (b_slope * rho - alpha * c_slope) / (2 * b_slope * c_slope)
    x_clamp = max(lo, min(hi, x_star))
    v_c = (alpha + b_slope * x_clamp) * (rho - c_slope * x_clamp)
    return max(v_lo, v_hi, v_c)


def quad_max_on_f(alpha: float, b_slope: float, rho: float, c_slope: float, lo: float, hi: float) -> float:
    v_lo = (alpha + b_slope * lo) * (rho - c_slope * lo)
    v_hi = (alpha + b_slope * hi) * (rho - c_slope * hi)
    if c_slope <= 0.0:
        return v_lo if v_lo >= v_hi else v_hi
    x_star = (b_slope * rho - alpha * c_slope) / (2.0 * b_slope * c_slope)
    x_clamp = lo if x_star < lo else (hi if x_star > hi else x_star)
    v_c = (alpha + b_slope * x_clamp) * (rho - c_slope * x_clamp)
    return max(v_lo, v_hi, v_c)


def check_tang_quad_pair_q(
    has_k0: bool, k: int, r: Fraction, rho: Fraction, c_slope: Fraction, lo: Fraction, hi: Fraction, rhs_sq: Fraction
) -> bool:
    if hi < lo:
        return True
    r2_4 = 4 * r * r
    h_max = max(Fraction(0, 1), rho - c_slope * lo)
    if r2_4 * (2 * k) * h_max <= rhs_sq:
        return True
    if has_k0 and k == 1:
        return r2_4 * (2 * h_max) <= rhs_sq
    # Fast float pre-filter before exact Fraction check
    r2_4_f, rho_f, c_f, lo_f, hi_f, rhs_f = float(r2_4), float(rho), float(c_slope), float(lo), float(hi), float(rhs_sq)
    for idx, (af, bf) in enumerate(QUARTIC_TANGENTS_F):
        alpha_f = (2.0 + (k - 1) * af - 0.5 * bf) if has_k0 else (k * af)
        if r2_4_f * quad_max_on_f(alpha_f, bf, rho_f, c_f, lo_f, hi_f) <= rhs_f * 1.000001:
            A, B = QUARTIC_TANGENTS_Q[idx]
            alpha = (2 + (k - 1) * A - B / 2) if has_k0 else (k * A)
            if r2_4 * quad_max_on_q(alpha, B, rho, c_slope, lo, hi) <= rhs_sq:
                return True
    return False


def check_tang_edge_q(
    has_k0: bool, k: int, r: Fraction, w_hi: Fraction, h_up: Fraction, rhs_sq: Fraction
) -> bool:
    if k == 0:
        return True
    r2_4 = 4 * r * r
    if r2_4 * (2 * k) * h_up <= rhs_sq:
        return True
    if has_k0 and k == 1:
        return r2_4 * 2 * h_up <= rhs_sq
    w_rem = max(Fraction(0, 1), w_hi - Fraction(1, 2))
    for A, B in QUARTIC_TANGENTS_Q:
        q_up = (2 + (k - 1) * A + B * w_rem) if has_k0 else (k * A + B * w_hi)
        if r2_4 * q_up * h_up <= rhs_sq:
            return True
    return False


def check_rpp_s0_tang_q(n: int, j: int, g: Fraction, r: Fraction, w_lo: Fraction, w_hi: Fraction) -> bool:
    if not (g >= 0 and r >= 0 and w_lo > 0 and w_lo <= w_hi):
        return False
    if 2 * n * g > j + 1:
        return False
    if not check_tang_edge_q(True, n, r, w_hi, Fraction(j, 1), (Fraction(j + 1, 1) - 2 * n * g) ** 2):
        return False
    c_slope = Fraction(1, 1) / w_hi
    half = Fraction(1, 2)
    for rho in range(2, j + 1):
        k_max = min(n - 1, n + rho - (j + 2))
        for k in range(1, k_max + 1):
            if k + j + 2 <= n + rho:
                wg_min = max(Fraction(0, 1), w_lo - Fraction(n - k, 2))
                wg_max = min(Fraction(k, 2), w_hi)
                if wg_max < wg_min:
                    continue
                if 2 * k * g > rho:
                    return False
                rhs_sq = (Fraction(rho, 1) - 2 * k * g) ** 2
                if not check_tang_quad_pair_q(False, k, r, Fraction(rho, 1), c_slope, wg_min, min(wg_max, w_hi - half), rhs_sq):
                    return False
                if not check_tang_quad_pair_q(True, k, r, Fraction(rho, 1), c_slope, max(wg_min, half), wg_max, rhs_sq):
                    return False
    return True


def coloop_alpha_q(lam: Fraction, wf_lo: Fraction, w_hi: Fraction) -> Fraction:
    if lam == 0:
        return -Fraction(1, 1) / w_hi
    return (lam * lam) / wf_lo - ((1 - lam) ** 2) / w_hi


def check_coloop_lambda_tang_cell_q(
    n: int, j: int, s: int, g: Fraction, r: Fraction, w_hi: Fraction, case_a: bool,
    wf_lo: Fraction, wf_hi: Fraction, lam: Fraction
) -> bool:
    if not (0 <= wf_lo <= wf_hi and wf_hi > 0 and 0 <= lam <= 1 and (lam == 0 or wf_lo > 0)):
        return False
    k_f = n - s
    half = Fraction(1, 2)
    w_cap = max(Fraction(0, 1), min(half, w_hi - wf_lo)) if case_a else half
    alpha = coloop_alpha_q(lam, wf_lo, w_hi)
    col_rhs = (half - g) ** 2
    r2 = r * r
    if not case_a:
        if not (r2 * 2 <= col_rhs and r2 * 2 * (1 + half * alpha) <= col_rhs):
            return False
    else:
        ok_col = False
        for A, B in QUARTIC_TANGENTS_Q:
            q_cap = min(Fraction(2, 1), A + B * w_cap)
            if r2 * q_cap <= col_rhs and r2 * q_cap * (1 + w_cap * alpha) <= col_rhs:
                ok_col = True
                break
        if not ok_col:
            return False
    h_f = Fraction(j - s, 1) + ((1 - lam) ** 2) * max(Fraction(0, 1), 1 - wf_lo / w_hi)
    if 2 * k_f * g > (j - s + 1):
        return False
    if not check_tang_edge_q(case_a, k_f, r, wf_hi, h_f, (Fraction(j - s + 1, 1) - 2 * k_f * g) ** 2):
        return False
    oml2 = (1 - lam) ** 2
    c_slope = (1 - oml2) / wf_hi + oml2 / w_hi
    for rho in range(2, j - s + 1):
        k_max = min(k_f - 1, n + rho - (j + 2))
        for k in range(1, k_max + 1):
            if k + j + 2 <= n + rho:
                wh_min = max(Fraction(0, 1), wf_lo - Fraction(k_f - k, 2))
                wh_max = min(Fraction(k, 2), wf_hi)
                if wh_max < wh_min:
                    continue
                if 2 * k * g > rho:
                    return False
                rhs_sq = (Fraction(rho, 1) - 2 * k * g) ** 2
                if not case_a:
                    if not check_tang_quad_pair_q(False, k, r, Fraction(rho, 1), c_slope, wh_min, wh_max, rhs_sq):
                        return False
                else:
                    if not check_tang_quad_pair_q(False, k, r, Fraction(rho, 1), c_slope, wh_min, min(wh_max, wf_hi - half), rhs_sq):
                        return False
                    if not check_tang_quad_pair_q(True, k, r, Fraction(rho, 1), c_slope, max(wh_min, half), wh_max, rhs_sq):
                        return False
    return True


def check_cells_cover_q(lo: Fraction, hi: Fraction, cells: List[Tuple[Fraction, Fraction, Fraction]]) -> bool:
    if hi < lo:
        return True
    cur = lo
    for wf_lo, wf_hi, _ in cells:
        if wf_lo > cur:
            return False
        if hi <= wf_hi:
            return True
        if wf_hi > cur:
            cur = wf_hi
    return False


def check_coloop_lambda_tang_row_q(
    n: int, j: int, s: int, g: Fraction, r: Fraction, w_lo: Fraction, w_hi: Fraction, wf_floor: Fraction,
    cells_a: List[Tuple[Fraction, Fraction, Fraction]], cells_b: List[Tuple[Fraction, Fraction, Fraction]]
) -> bool:
    if not (1 <= s < j <= n - 2 and 0 <= g and 2 * g <= 1 and 0 <= r and 0 < w_lo <= w_hi):
        return False
    k_f = n - s
    half = Fraction(1, 2)
    wf_min_a = max(max(half, wf_floor), w_lo - Fraction(s, 2))
    wf_max_a = min(Fraction(k_f, 2), w_hi)
    wf_min_b = max(wf_floor, w_lo - Fraction(s, 2))
    wf_max_b = min(Fraction(k_f, 2), w_hi - half)
    if not check_cells_cover_q(wf_min_a, wf_max_a, cells_a):
        return False
    if not all(check_coloop_lambda_tang_cell_q(n, j, s, g, r, w_hi, True, a, b, lm) for a, b, lm in cells_a):
        return False
    if not check_cells_cover_q(wf_min_b, wf_max_b, cells_b):
        return False
    if not all(check_coloop_lambda_tang_cell_q(n, j, s, g, r, w_hi, False, a, b, lm) for a, b, lm in cells_b):
        return False
    return True


def check_rpp_coloop_tang_level_q(
    n: int, j: int, s_cut_max: int, r: Fraction, w_lo: Fraction, w_hi: Fraction, wf_cut: Fraction,
    coloop_rows: List[Tuple[List[Tuple[Fraction, Fraction, Fraction]], List[Tuple[Fraction, Fraction, Fraction]]]]
) -> bool:
    g = Fraction(1, n + 1)
    if not (r >= 0 and 2 * r * r <= (Fraction(1, 2) - g) ** 2 and j - 1 <= len(coloop_rows)):
        return False
    if not check_rpp_s0_tang_q(n, j, g, r, w_lo, w_hi):
        return False
    for idx in range(j - 1):
        s = idx + 1
        ca, cb = coloop_rows[idx]
        wf_floor = wf_cut if s <= s_cut_max else Fraction(0, 1)
        if not check_coloop_lambda_tang_row_q(n, j, s, g, r, w_lo, w_hi, wf_floor, ca, cb):
            return False
    return True


def _max_coloop_lam_f(r_f: float, g_f: float, w_hi_f: float, case_a: bool, wf_lo_f: float) -> float:
    """Fast analytic upper bound on feasible `lam in [0, 1]` satisfying the coloop cap."""
    if wf_lo_f <= 0.0:
        return 0.0
    w_cap_f = max(0.0, min(0.5, w_hi_f - wf_lo_f)) if case_a else 0.5
    if case_a:
        q_cap_f = min(2.0, min(a + b * w_cap_f for a, b in QUARTIC_TANGENTS_F))
    else:
        q_cap_f = 2.0
    rhs = (0.5 - g_f) ** 2
    if r_f * r_f * q_cap_f > rhs:
        return -1.0
    if w_cap_f <= 0.0:
        return 1.0
    # Need 1 + w_cap * (lam^2 / wf_lo - (1 - lam)^2 / w_hi) <= rhs / (r^2 * q_cap)
    alpha_max = (rhs / (r_f * r_f * q_cap_f) - 1.0) / w_cap_f
    # f(lam) = lam^2 / wf_lo - (1 - lam)^2 / w_hi is strictly increasing on [0, 1]
    if 1.0 / wf_lo_f <= alpha_max:
        return 1.0
    if -1.0 / w_hi_f > alpha_max:
        return -1.0
    lo, hi = 0.0, 1.0
    for _ in range(30):
        mid = 0.5 * (lo + hi)
        val = (mid * mid) / wf_lo_f - ((1.0 - mid) ** 2) / w_hi_f
        if val <= alpha_max:
            lo = mid
        else:
            hi = mid
    return lo


def _find_lam_for_cell(
    n: int, j: int, s: int, g: Fraction, r: Fraction, w_hi: Fraction, case_a: bool,
    wf_lo: Fraction, wf_hi: Fraction
) -> Optional[Fraction]:
    # Try lam = 0 first (fastest & simplest)
    if check_coloop_lambda_tang_cell_q(n, j, s, g, r, w_hi, case_a, wf_lo, wf_hi, Fraction(0, 1)):
        return Fraction(0, 1)
    if wf_lo <= 0:
        return None
    lam_max_f = _max_coloop_lam_f(float(r), float(g), float(w_hi), case_a, float(wf_lo))
    if lam_max_f <= 0.0:
        return None
    # Larger lambda strictly helps edge & interior (reduces h_F and increases c_slope),
    # so the maximum coloop-feasible lambda is almost always optimal!
    # Try clean low-denominator rationals right below lam_max_f:
    cands: List[Fraction] = []
    for den in (20, 100, 500, 2000):
        num = int(math.floor(lam_max_f * den))
        for delta in (0, 1, 2):
            if 0 < num - delta <= den:
                c = Fraction(num - delta, den)
                if c not in cands:
                    cands.append(c)
    for lam in cands:
        if check_coloop_lambda_tang_cell_q(n, j, s, g, r, w_hi, case_a, wf_lo, wf_hi, lam):
            return lam
    # Fallback: try midpoints in [0, lam_max_f] in case of non-monotone interaction
    for frac in (0.95, 0.85, 0.70, 0.50, 0.30, 0.15):
        lam = rat_floor(lam_max_f * frac, 100)
        if lam > 0 and check_coloop_lambda_tang_cell_q(n, j, s, g, r, w_hi, case_a, wf_lo, wf_hi, lam):
            return lam
    return None


def _synthesize_wf_partition(
    n: int, j: int, s: int, g: Fraction, r: Fraction, w_hi: Fraction, case_a: bool,
    lo: Fraction, hi: Fraction, max_cells: int = 28
) -> Optional[List[Tuple[Fraction, Fraction, Fraction]]]:
    if hi < lo:
        return []
    cells: List[Tuple[Fraction, Fraction, Fraction]] = []
    # Stack-based greedy right-to-left or recursive adaptive bisection
    stack: List[Tuple[Fraction, Fraction, int]] = [(lo, hi, 0)]
    while stack:
        a, b, depth = stack.pop()
        lam = _find_lam_for_cell(n, j, s, g, r, w_hi, case_a, a, b)
        if lam is not None:
            cells.append((a, b, lam))
            if len(cells) > max_cells:
                return None
            continue
        if depth >= 12 or len(cells) + len(stack) + 2 > max_cells:
            return None
        # If a == 0 (only possible in uncut case_b), use geometric split near 0 to isolate tiny W_F
        if a == 0 and b > Fraction(1, 5000):
            mid = min(b / 2, max(Fraction(1, 20000), b / 4))
            # Keep clean denominator
            mid = Fraction(1, 1 << max(1, int(math.ceil(-math.log2(float(mid))))))
            if mid >= b:
                mid = (a + b) / 2
        else:
            mid = (a + b) / 2
        stack.append((mid, b, depth + 1))
        stack.append((a, mid, depth + 1))
    return cells


def synthesize_rpp_level_tang(
    n: int, j: int, s_cut_max: int, w_lo: Fraction, w_hi: Fraction, wf_cut: Fraction, r_den: int = 20000
) -> Tuple[Fraction, List[Tuple[List[Tuple[Fraction, Fraction, Fraction]], List[Tuple[Fraction, Fraction, Fraction]]]]]:
    """Synthesize maximal rational `r_j` (denominator `r_den`) and minimal `ColoopQuarticLevelCert`."""
    g = Fraction(1, n + 1)
    r_max_col = float(Fraction(1, 2) - g) / math.sqrt(2.0)
    # 1. Binary search max r_s0 passing s = 0
    lo_n, hi_n = 1, int(math.floor(r_max_col * r_den))
    while lo_n < hi_n:
        mid_n = (lo_n + hi_n + 1) // 2
        r_try = Fraction(mid_n, r_den)
        if 2 * r_try * r_try <= (Fraction(1, 2) - g) ** 2 and check_rpp_s0_tang_q(n, j, g, r_try, w_lo, w_hi):
            lo_n = mid_n
        else:
            hi_n = mid_n - 1
    r_s0_n = lo_n
    if j == 1:
        r_q = Fraction(r_s0_n, r_den)
        assert check_rpp_coloop_tang_level_q(n, j, s_cut_max, r_q, w_lo, w_hi, wf_cut, [])
        return r_q, []

    def try_r_all_s(r_num: int, max_cells: int = 28) -> Optional[List[Tuple[Any, Any]]]:
        r_q = Fraction(r_num, r_den)
        if not (2 * r_q * r_q <= (Fraction(1, 2) - g) ** 2 and check_rpp_s0_tang_q(n, j, g, r_q, w_lo, w_hi)):
            return None
        rows: List[Tuple[Any, Any]] = []
        half = Fraction(1, 2)
        for s in range(1, j):
            wf_floor = wf_cut if s <= s_cut_max else Fraction(0, 1)
            k_f = n - s
            wf_min_a = max(max(half, wf_floor), w_lo - Fraction(s, 2))
            wf_max_a = min(Fraction(k_f, 2), w_hi)
            wf_min_b = max(wf_floor, w_lo - Fraction(s, 2))
            wf_max_b = min(Fraction(k_f, 2), w_hi - half)
            ca = _synthesize_wf_partition(n, j, s, g, r_q, w_hi, True, wf_min_a, wf_max_a, max_cells=max_cells)
            if ca is None:
                return None
            cb = _synthesize_wf_partition(n, j, s, g, r_q, w_hi, False, wf_min_b, wf_max_b, max_cells=max_cells)
            if cb is None:
                return None
            rows.append((ca, cb))
        return rows

    # Fast path: try r_s0_n directly (and r_s0_n - 1 for ultra-clean cell count!)
    for back in (0, 1):
        cand = max(1, r_s0_n - back)
        rows = try_r_all_s(cand, max_cells=12 if back == 0 else 20)
        if rows is not None:
            r_q = Fraction(cand, r_den)
            assert check_rpp_coloop_tang_level_q(n, j, s_cut_max, r_q, w_lo, w_hi, wf_cut, rows)
            return r_q, rows

    # Binary search below r_s0_n (only triggered on uncut Case-B or high-s boundary)
    lo_n, hi_n = 1, r_s0_n - 1
    best_rows: Optional[List[Tuple[Any, Any]]] = None
    best_n = 1
    while lo_n <= hi_n:
        mid_n = (lo_n + hi_n) // 2
        rows = try_r_all_s(mid_n, max_cells=28)
        if rows is not None:
            best_n = mid_n
            best_rows = rows
            lo_n = mid_n + 1
        else:
            hi_n = mid_n - 1
    assert best_rows is not None, f"R++ synthesis failed for n={n}, j={j}, [{w_lo}, {w_hi}]"
    r_q = Fraction(best_n, r_den)
    assert check_rpp_coloop_tang_level_q(n, j, s_cut_max, r_q, w_lo, w_hi, wf_cut, best_rows)
    return r_q, best_rows


# ==============================================================================
# 5. `Voronoi2DPooling` 7-Candidate `ρ`-Swept PAV & `RatLogCert` Builder
# ==============================================================================


def effective_j_for_cell(n: int, r: int, a_supp: int, j: int) -> int:
    if r == 0:
        return j
    return j if (a_supp <= r + 2 or j < n + 2 - a_supp) else (j + 1)


def pav_geom_rho_f64(fs_in: Sequence[float], rho: float) -> List[float]:
    m = len(fs_in)
    f = list(fs_in)
    for j in range(m - 2, -1, -1):
        if f[j + 1] < f[j]:
            f[j] = f[j + 1]
    inv_rho = 1.0 / rho
    w = [inv_rho ** i for i in range(m)]
    blocks: List[List[Any]] = []
    for j in range(m):
        db = f[j] - f[j - 1] if j > 0 else f[j]
        blocks.append([db, w[j], j, j])
        while len(blocks) >= 2 and blocks[-2][0] / blocks[-2][1] > blocks[-1][0] / blocks[-1][1]:
            b2 = blocks.pop()
            b1 = blocks.pop()
            blocks.append([b1[0] + b2[0], b1[1] + b2[1], b1[2], b2[3]])
    g: List[float] = []
    acc = 0.0
    for db, sw, s, e in blocks:
        y = db / sw
        for i in range(s, e + 1):
            acc += y * w[i]
            g.append(acc)
    return g


def compute_vor2d_ps_nat(fs_nat: Sequence[int]) -> Optional[List[int]]:
    m = len(fs_nat)
    for j in range(m):
        prev_f = fs_nat[j - 1] if j > 0 else 0
        if not (prev_f < fs_nat[j]):
            return None
    ps: List[int] = []
    for b in range(m):
        best_p: Optional[int] = None
        for a in range(b + 1):
            prev_f = fs_nat[a - 1] if a > 0 else 0
            prev_p = ps[a - 1] if a > 0 else 1
            length = b - a + 1
            val = (prev_p * ((fs_nat[b] - prev_f) ** length)) // VOR2D_CERT16[length]
            if best_p is None or val < best_p:
                best_p = val
        assert best_p is not None
        if best_p <= 0:
            return None
        ps.append(best_p)
    return ps


def build_rat_log_cert_for_ratio(n: int, ratio: Fraction) -> Tuple[Fraction, Tuple[int, int, Fraction]]:
    """Build exact `(B', (m, t, r_rem))` passing `checkRatLogCert n ratio B' ⟨m, t, r_rem⟩`."""
    exact_b = 0.5 * n * math.log(float(ratio))
    # Compact rational B' slightly above exact_b
    for eps in (2e-4, 5e-4, 1e-3, 3e-3, 1e-2):
        lo_q = rat_ceil(exact_b + eps * 0.25, 100000)
        hi_q = rat_ceil(exact_b + eps, 100000)
        b_q = simplest_rat_in(lo_q, hi_q)
        two_b = 2 * b_q
        m_int = int(math.floor(two_b))
        r_rem = two_b - m_int
        t_terms = 18
        if check_rat_log_cert(n, ratio, b_q, m_int, t_terms, r_rem):
            return b_q, (m_int, t_terms, r_rem)
    # Guaranteed fallback
    b_q = rat_ceil(exact_b + 0.02, 1000)
    two_b = 2 * b_q
    m_int = int(math.floor(two_b))
    r_rem = two_b - m_int
    assert check_rat_log_cert(n, ratio, b_q, m_int, 22, r_rem)
    return b_q, (m_int, 22, r_rem)


def build_cell_row_vor2d(
    n: int, r: int, a_supp: int, d_cell: int, h_val: Fraction, f_by_j: Dict[int, Fraction]
) -> Dict[str, Any]:
    m = n - 1 - r
    x_q = Fraction(4 * n * n * d_cell, 1) / h_val
    fs: List[Fraction] = [f_by_j[effective_j_for_cell(n, r, a_supp, j)] for j in range(1, m + 1)]
    fs_f = [float(v) for v in fs]

    # 7-candidate rho-swept PAV lower envelope + raw floored
    cands: List[List[int]] = []
    # Raw floored
    raw = [int(math.floor(v * HKZ3_SCALE)) for v in fs_f]
    for j in range(m):
        while Fraction(raw[j], HKZ3_SCALE) > fs[j]:
            raw[j] -= 1
    cands.append(raw)
    for rho in (1.0, 0.98, 0.95, 0.90, 0.85, 0.793):
        g = pav_geom_rho_f64(fs_f, rho)
        gn = [min(raw[j], int(math.floor(g[j] * HKZ3_SCALE))) for j in range(m)]
        # Enforce strict monotonicity backwards if ties occur
        for j in range(m - 2, -1, -1):
            if gn[j] >= gn[j + 1]:
                gn[j] = max(1, gn[j + 1] - 1)
        cands.append(gn)

    best_fs_nat: Optional[List[int]] = None
    best_ps_nat: Optional[List[int]] = None
    for cand in cands:
        ps = compute_vor2d_ps_nat(cand)
        if ps is not None:
            if best_ps_nat is None or ps[-1] > best_ps_nat[-1]:
                best_fs_nat = cand
                best_ps_nat = ps
    assert best_fs_nat is not None and best_ps_nat is not None, f"Vor2D pooling failed for r={r}, a={a_supp}"
    p_last = Fraction(best_ps_nat[m - 1], HKZ3_SCALE ** m)
    ratio = x_q / (4 * (n ** 2) * p_last)
    b_prime, cert = build_rat_log_cert_for_ratio(n, ratio)
    row = {
        "r": r, "a_supp": a_supp, "m": m, "dCell": d_cell, "X": x_q,
        "Fs": fs, "FsNat": best_fs_nat, "PsNat": best_ps_nat,
        "B'": b_prime, "cert": cert, "lam": Fraction(d_cell, 1) / p_last,
    }
    assert check_cell_row_vor2d(n, b_prime, row)
    return row


# ==============================================================================
# 6. Parallel Per-Interval Worker & Adaptive `W`-Grid Builder
# ==============================================================================


def frac_log(q: Fraction) -> float:
    """Overflow-safe `math.log(q)` for arbitrarily large positive `Fraction`s."""
    return math.log(q.numerator) - math.log(q.denominator)


def r_den_for_j(j: int, is_peak: bool) -> int:
    """Adaptive rational denominator for `r_j`: fine on small `j` (0..3 coloop rows), compact on heavy `j`."""
    if j <= 2:
        return 50000
    if j <= 4:
        return 20000
    if j <= 8:
        return 10000
    return 10000 if is_peak else 4000


def _solve_interval_worker(
    args: Tuple[int, Fraction, Fraction, int, Fraction, bool, List[Dict[str, Any]], List[Tuple[int, int, int]]]
) -> Dict[str, Any]:
    n, w_lo, w_hi, s_cut_max, wf_cut, is_peak, calc_table, active_caps = args
    max_j = n - 5
    hw_by_r = compute_best_hw_for_interval(n, w_lo, w_hi, calc_table)
    rpp_by_j: Dict[int, Tuple[Fraction, List[Tuple[Any, Any]]]] = {}
    f_by_j: Dict[int, Fraction] = {}
    for j in range(1, max_j + 1):
        rj, rows_j = synthesize_rpp_level_tang(n, j, s_cut_max, w_lo, w_hi, wf_cut, r_den=r_den_for_j(j, is_peak))
        rpp_by_j[j] = (rj, rows_j)
        f_by_j[j] = 4 * rj * rj
    cell_rows = [
        build_cell_row_vor2d(n, r, a_supp, d_cell, hw_by_r[r]["H_val"], f_by_j)
        for (r, a_supp, d_cell) in active_caps
    ]
    b_max = max(row["B'"] for row in cell_rows)
    arg_row = max(cell_rows, key=lambda row: row["B'"])
    lam_by_r: Dict[int, Fraction] = {}
    for row in cell_rows:
        r = row["r"]
        if r not in lam_by_r or row["lam"] > lam_by_r[r]:
            lam_by_r[r] = row["lam"]
    return {
        "lo": w_lo, "hi": w_hi, "s_cut_max": s_cut_max, "wf_cut": wf_cut,
        "hw_by_r": hw_by_r, "rpp_by_j": rpp_by_j, "f_by_j": f_by_j,
        "rows": cell_rows, "B_max": b_max,
        "argmax": (arg_row["r"], arg_row["a_supp"]),
        "lam_by_r": lam_by_r,
    }


def _solve_tail_branch_worker(
    args: Tuple[int, str, int, Fraction, int, Fraction, Fraction, Fraction, List[Tuple[int, int, int]]]
) -> Dict[str, Any]:
    n, regime, s_tail, wc_tail, s_rpp, wf_rpp, w_lo, w_hi, active_caps = args
    max_j = n - 5
    hw_by_r = synthesize_tail_cut2_for_interval(n, s_tail, w_lo, w_hi, wc_tail)
    rpp_by_j: Dict[int, Tuple[Fraction, List[Tuple[Any, Any]]]] = {}
    f_by_j: Dict[int, Fraction] = {}
    for j in range(1, max_j + 1):
        rj, rows_j = synthesize_rpp_level_tang(n, j, s_rpp, w_lo, w_hi, wf_rpp, r_den=r_den_for_j(j, False))
        rpp_by_j[j] = (rj, rows_j)
        f_by_j[j] = 4 * rj * rj
    cell_rows = [
        build_cell_row_vor2d(n, r, a_supp, d_cell, hw_by_r[r]["H_val"], f_by_j)
        for (r, a_supp, d_cell) in active_caps
    ]
    b_max = max(row["B'"] for row in cell_rows)
    arg_row = max(cell_rows, key=lambda row: row["B'"])
    lam_by_r: Dict[int, Fraction] = {}
    for row in cell_rows:
        r = row["r"]
        if r not in lam_by_r or row["lam"] > lam_by_r[r]:
            lam_by_r[r] = row["lam"]
    return {
        "regime": regime,
        "s_tail": s_tail, "wc_tail": wc_tail,
        "s_rpp": s_rpp, "wf_rpp": wf_rpp,
        "lo": w_lo, "hi": w_hi,
        "hw_by_r": hw_by_r, "rpp_by_j": rpp_by_j, "f_by_j": f_by_j,
        "rows": cell_rows, "B_max": b_max,
        "argmax": (arg_row["r"], arg_row["a_supp"]),
        "lam_by_r": lam_by_r,
    }


def build_w_grid_for_n(n: int) -> List[Tuple[Fraction, Fraction, int, Fraction, bool]]:
    """Build `[1/2, n/2]` grid with `[0.90, 4.25]` `@ 1/20` (including mid-`W` `[2.25, 4.25]`), `[0.50, 0.90]` `@ 1/10`, and high-`W` uncut."""
    pts_set = set()
    # Low W: [0.50, 0.90] @ 1/10
    for num in range(5, 10):
        pts_set.add(Fraction(num, 10))
    # [0.90, 4.25] @ 1/20 (includes exact Wave D4 mid-W [2.25, 4.25] @ 1/20!)
    for num in range(18, 86):
        pts_set.add(Fraction(num, 20))
    # High W: [17/4, n/2] uncut coarse
    for q in [Fraction(17, 4), Fraction(9, 2), Fraction(19, 4), Fraction(11, 2), Fraction(27, 4), Fraction(8, 1), Fraction(n, 2)]:
        if q <= Fraction(n, 2):
            pts_set.add(q)
    pts = sorted(pts_set)
    intervals: List[Tuple[Fraction, Fraction, int, Fraction, bool]] = []
    for a, b in zip(pts[:-1], pts[1:]):
        if b <= Fraction(9, 4):
            is_peak = a >= Fraction(13, 10)
            if n == 19:
                intervals.append((a, b, 12, Fraction(1, 500), is_peak))
            else:
                intervals.append((a, b, 13, Fraction(1, 250), is_peak))
        elif a >= Fraction(9, 4) and b <= Fraction(17, 4):
            is_peak = a >= Fraction(9, 4) and b <= Fraction(15, 4)
            if n == 19:
                intervals.append((a, b, 12, Fraction(1, 500), is_peak))
            else:
                intervals.append((a, b, 13, Fraction(1, 300), is_peak))
        else:
            intervals.append((a, b, 0, Fraction(0, 1), False))
    return intervals


def tail_cascade_layers_for_n(n: int) -> List[Tuple[str, int, Fraction, int, Fraction, List[Tuple[Fraction, Fraction]]]]:
    """Telescoping tail-cut cascade layers covering `[1/2, 9/4]` (`low`) and `[9/4, 17/4]` (`peak`)."""
    low_segs_fine = [
        (Fraction(1, 2), Fraction(13, 20)),
        (Fraction(13, 20), Fraction(17, 20)),
        (Fraction(17, 20), Fraction(23, 20)),
        (Fraction(23, 20), Fraction(33, 20)),
        (Fraction(33, 20), Fraction(9, 4)),
    ]
    if n == 19:
        # Note: T_s <= W_cut implies W = w(k0) + sum_{Top} w + sum_{T_s} w <= s/2 + W_cut,
        # so segments with lo > s/2 + W_cut are mathematically vacuous (e.g. s=2 => W <= 1.0007).
        return [
            ("low", 12, Fraction(1, 500), 10, Fraction(1, 500), [(Fraction(1, 2), Fraction(1, 1)), (Fraction(1, 1), Fraction(13, 10)), (Fraction(13, 10), Fraction(8, 5)), (Fraction(8, 5), Fraction(9, 4))]),
            ("low", 10, Fraction(1, 500), 7, Fraction(1, 800), [(Fraction(1, 2), Fraction(17, 20)), (Fraction(17, 20), Fraction(8, 5)), (Fraction(8, 5), Fraction(9, 4))]),
            ("low", 7, Fraction(1, 800), 4, Fraction(1, 800), low_segs_fine),
            ("low", 4, Fraction(1, 800), 2, Fraction(1, 1500), [(Fraction(1, 2), Fraction(13, 20)), (Fraction(13, 20), Fraction(17, 20)), (Fraction(17, 20), Fraction(23, 20)), (Fraction(23, 20), Fraction(33, 20)), (Fraction(33, 20), Fraction(201, 100))]),
            ("low", 2, Fraction(1, 1500), 0, Fraction(0, 1), [(Fraction(1, 2), Fraction(13, 20)), (Fraction(13, 20), Fraction(17, 20)), (Fraction(17, 20), Fraction(101, 100))]),
            ("peak", 12, Fraction(1, 500), 10, Fraction(1, 500), [(Fraction(9, 4), Fraction(3, 1)), (Fraction(3, 1), Fraction(17, 4))]),
            ("peak", 10, Fraction(1, 500), 7, Fraction(1, 500), [(Fraction(9, 4), Fraction(3, 1)), (Fraction(3, 1), Fraction(17, 4))]),
            ("peak", 7, Fraction(1, 500), 0, Fraction(0, 1), [(Fraction(9, 4), Fraction(17, 4))]),
        ]
    else:
        return [
            ("low", 13, Fraction(1, 250), 11, Fraction(1, 400), low_segs_fine),
            ("low", 11, Fraction(1, 400), 8, Fraction(1, 500), low_segs_fine),
            ("low", 8, Fraction(1, 500), 5, Fraction(1, 800), low_segs_fine),
            ("low", 5, Fraction(1, 800), 3, Fraction(1, 1000), low_segs_fine),
            ("low", 3, Fraction(1, 1000), 0, Fraction(0, 1), [(Fraction(1, 2), Fraction(13, 20)), (Fraction(13, 20), Fraction(17, 20)), (Fraction(17, 20), Fraction(23, 20)), (Fraction(23, 20), Fraction(151, 100))]),
            ("peak", 13, Fraction(1, 300), 11, Fraction(1, 400), [
                (Fraction(9, 4), Fraction(5, 2)), (Fraction(5, 2), Fraction(11, 4)),
                (Fraction(11, 4), Fraction(25, 8)), (Fraction(25, 8), Fraction(7, 2)),
                (Fraction(7, 2), Fraction(17, 4)),
            ]),
            ("peak", 11, Fraction(1, 400), 8, Fraction(1, 600), [(Fraction(9, 4), Fraction(3, 1)), (Fraction(3, 1), Fraction(17, 4))]),
            ("peak", 8, Fraction(1, 600), 0, Fraction(0, 1), [(Fraction(9, 4), Fraction(17, 4))]),
        ]


def solve_tail_cascade_for_n(
    n: int, active_caps: List[Tuple[int, int, int]], b_cap: Fraction, workers: int
) -> List[Dict[str, Any]]:
    """Solve all tail-cut cascade branches, adaptively bisecting any branch with `B_max > b_cap`."""
    layers = tail_cascade_layers_for_n(n)
    pending: List[Tuple[str, int, Fraction, int, Fraction, Fraction, Fraction, int]] = []
    for regime, st, wct, sr, wfr, segs in layers:
        for lo, hi in segs:
            pending.append((regime, st, wct, sr, wfr, lo, hi, 0))

    accepted: List[Dict[str, Any]] = []
    while pending:
        work = [(n, reg, st, wct, sr, wfr, lo, hi, active_caps) for (reg, st, wct, sr, wfr, lo, hi, _) in pending]
        if workers <= 1:
            res_list = [_solve_tail_branch_worker(item) for item in work]
        else:
            with ProcessPoolExecutor(max_workers=workers) as ex:
                res_list = list(ex.map(_solve_tail_branch_worker, work))
        next_pending: List[Tuple[str, int, Fraction, int, Fraction, Fraction, Fraction, int]] = []
        for (reg, st, wct, sr, wfr, lo, hi, depth), res in zip(pending, res_list):
            if res["B_max"] <= b_cap or depth >= 3:
                accepted.append(res)
            else:
                mid = (lo + hi) / 2
                next_pending.append((reg, st, wct, sr, wfr, lo, mid, depth + 1))
                next_pending.append((reg, st, wct, sr, wfr, mid, hi, depth + 1))
        pending = next_pending
    accepted.sort(key=lambda d: (0 if d["regime"] == "low" else 1, -d["s_tail"], d["lo"]))
    return accepted


# ==============================================================================
# 7. Exact Stage-2 `Lagrange-(C, E')` + `Subset-GCD Dmax` + `PddWaste` Verifier
# ==============================================================================


def pdd_exp_nat(vp: int, k: int) -> int:
    return min(max(k * a, vp) - (k - 1) * a for a in range(vp + 1))


def pdd_bonus_list(facs: Sequence[Tuple[int, int]], k: int) -> int:
    acc = 1
    for p, vp in facs:
        acc *= p ** pdd_exp_nat(vp, k)
    return acc


def synthesize_stage2_split_cert(
    n: int, k: int, r_c: int, r_e: int, is_sharp: bool, w_lo: Fraction, w_hi: Fraction, rho_hi: Fraction
) -> Tuple[Fraction, Dict[str, Any]]:
    """Optimize `mu_C, mu_E >= 0` and synthesize exact `Stage2LagrangeSplitCert`."""
    e = n - k
    rho_f = float(rho_hi)
    w_mid = 0.5 * (float(w_lo) + float(w_hi))

    # Optimize mu_C >= 0 minimizing max_{W} (e^{mu_C rho W}/W^k) M_in(mu_C)^{r_C} M_out(mu_C)^{k - r_C}
    def eval_c_f(mu_f: float) -> float:
        # Exact 1D max for M_in and M_out
        if mu_f <= 0.0:
            t_in = 1.0
        else:
            lo, hi = 1e-6, 1.0
            for _ in range(35):
                m = 0.5 * (lo + hi)
                if mu_f * (m ** 8) * (8.0 + 7.0 * m) / ((1.0 + m) ** 2) <= 8.0:
                    lo = m
                else:
                    hi = m
            t_in = 0.5 * (lo + hi)
        m_in = (t_in ** 8) * math.exp(-mu_f * (t_in ** 8) / (1.0 + t_in))
        lo, hi = 1e-6, 1.0
        for _ in range(35):
            m = 0.5 * (lo + hi)
            if (n - 8) * m + mu_f * (m ** 8) * (8.0 + 7.0 * m) / (1.0 + m) <= 8.0:
                lo = m
            else:
                hi = m
        t_out = 0.5 * (lo + hi)
        m_out = ((t_out ** 8) / ((1.0 + t_out) ** n)) * math.exp(-mu_f * (t_out ** 8) / (1.0 + t_out))
        end_c = max(
            mu_f * rho_f * float(w_lo) - k * math.log(float(w_lo)),
            mu_f * rho_f * float(w_hi) - k * math.log(float(w_hi)),
        )
        return end_c + r_c * math.log(m_in) + (k - r_c) * math.log(m_out)

    # Golden-section / log-grid search for mu_C (up to 10^10 for small-rho PDD cases)
    mu_c_cands = [0.0] + [10.0 ** (p / 4.0) for p in range(-4, 41)]
    best_mu_c = min(mu_c_cands, key=eval_c_f)
    if best_mu_c > 0.0:
        lo_m, hi_m = best_mu_c / 3.0, best_mu_c * 3.0
        for _ in range(18):
            m1 = lo_m + (hi_m - lo_m) / 3.0
            m2 = hi_m - (hi_m - lo_m) / 3.0
            if eval_c_f(m1) < eval_c_f(m2):
                hi_m = m2
            else:
                lo_m = m1
        best_mu_c = 0.5 * (lo_m + hi_m)
    mu_c = Fraction(0, 1) if best_mu_c < 0.05 else (
        rat_floor(best_mu_c, 10) if best_mu_c < 50 else Fraction(int(round(best_mu_c)), 1)
    )

    # For E' (`C^c`): optimize mu_E across [0, 256] (critical on low-W [0.5, 0.9])
    beta = Fraction(1, 2) if is_sharp else Fraction(0, 1)

    def eval_e_f(mu_f: float) -> float:
        lo, hi = 1e-8, 1.0
        if mu_f <= 0.0:
            t_in = 1.0
        else:
            for _ in range(35):
                m = 0.5 * (lo + hi)
                if mu_f * (m ** 8) * (8.0 + 7.0 * m) / ((1.0 + m) ** 2) <= 8.0:
                    lo = m
                else:
                    hi = m
            t_in = 0.5 * (lo + hi)
        m_in = (t_in ** 8) * math.exp(-mu_f * (t_in ** 8) / (1.0 + t_in))
        lo, hi = 1e-8, 1.0
        for _ in range(35):
            m = 0.5 * (lo + hi)
            if (n - 8) * m + mu_f * (m ** 8) * (8.0 + 7.0 * m) / (1.0 + m) <= 8.0:
                lo = m
            else:
                hi = m
        t_out = 0.5 * (lo + hi)
        m_out = ((t_out ** 8) / ((1.0 + t_out) ** n)) * math.exp(-mu_f * (t_out ** 8) / (1.0 + t_out))
        beta_f = float(beta)
        end_e = max(
            mu_f * (float(w_lo) - beta_f) - e * math.log(float(w_lo)),
            mu_f * (float(w_hi) - beta_f) - e * math.log(float(w_hi)),
        )
        if is_sharp:
            vals = []
            if r_e >= 1:
                vals.append(end_e + (r_e - 1) * math.log(m_in) + (e - r_e) * math.log(m_out))
            if r_e <= e - 1:
                vals.append(-n * math.log(2.0) + end_e + r_e * math.log(m_in) + (e - 1 - r_e) * math.log(m_out))
            return max(vals)
        return end_e + r_e * math.log(m_in) + (e - r_e) * math.log(m_out)

    best_mu_e = min([0.0, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0, 128.0, 256.0], key=eval_e_f)
    if best_mu_e > 0.0:
        lo_e, hi_e = best_mu_e / 2.5, best_mu_e * 2.5
        for _ in range(14):
            m1 = lo_e + (hi_e - lo_e) / 3.0
            m2 = hi_e - (hi_e - lo_e) / 3.0
            if eval_e_f(m1) < eval_e_f(m2):
                hi_e = m2
            else:
                lo_e = m1
        best_mu_e = 0.5 * (lo_e + hi_e)
    mu_e = Fraction(0, 1) if best_mu_e < 0.05 else (
        rat_floor(best_mu_e, 10) if best_mu_e < 50 else Fraction(int(round(best_mu_e)), 1)
    )

    min_c = synthesize_lagrange_min_cert(mu_c, t_den=10000)
    mout_c = synthesize_lagrange_mout_cert(n, mu_c, t_den=10000)
    k_lo_c, cap_lo_c = synthesize_exp_div_pow(k, mu_c * rho_hi * w_lo, w_lo)
    k_hi_c, cap_hi_c = synthesize_exp_div_pow(k, mu_c * rho_hi * w_hi, w_hi)
    end_c = {"kLo": k_lo_c, "kHi": k_hi_c, "bound": max(cap_lo_c, cap_hi_c)}
    assert check_exp_endpoint_cert(k, mu_c, rho_hi, Fraction(0, 1), w_lo, w_hi, end_c)

    min_e = synthesize_lagrange_min_cert(mu_e, t_den=10000)
    mout_e = synthesize_lagrange_mout_cert(n, mu_e, t_den=10000)
    k_lo_e, cap_lo_e = synthesize_exp_div_pow(e, mu_e * (w_lo - beta), w_lo)
    k_hi_e, cap_hi_e = synthesize_exp_div_pow(e, mu_e * (w_hi - beta), w_hi)
    end_e = {"kLo": k_lo_e, "kHi": k_hi_e, "bound": max(cap_lo_e, cap_hi_e)}
    assert check_exp_endpoint_cert(e, mu_e, Fraction(1, 1), beta, w_lo, w_hi, end_e)

    c_part = end_c["bound"] * (min_c["bound"] ** r_c) * (mout_c["bound"] ** (k - r_c))
    if is_sharp:
        b_in = (end_e["bound"] * (min_e["bound"] ** (r_e - 1)) * (mout_e["bound"] ** (e - r_e))) if r_e >= 1 else Fraction(0, 1)
        b_out = ((Fraction(1, 2) ** n) * end_e["bound"] * (min_e["bound"] ** r_e) * (mout_e["bound"] ** (e - 1 - r_e))) if r_e <= e - 1 else Fraction(0, 1)
        e_part = max(b_in, b_out)
    else:
        e_part = end_e["bound"] * (min_e["bound"] ** r_e) * (mout_e["bound"] ** (e - r_e))
    prod_val = c_part * e_part
    cert = {
        "minC": min_c, "moutC": mout_c, "endC": end_c,
        "minE": min_e, "moutE": mout_e, "endE": end_e,
    }
    return prod_val, cert


def synthesize_stage2_dmax_row(
    n: int, k: int, r: int, j: int, d_max: int, w_lo: Fraction, w_hi: Fraction,
    fj: Fraction, lam_hi: Fraction, b_tgt: Fraction, m_grid: int = 256
) -> Optional[Dict[str, Any]]:
    th2 = th2_quartic_w(m_grid, j, w_hi, fj, Fraction(1, 1))
    rho_hi = Fraction(d_max * d_max, 1) * th2
    is_sharp = rho_hi < Fraction(1, 1) / (2 * w_hi)
    rc_min = max(0, r - (n - k))
    rc_max = min(r, k)
    split_certs: List[Dict[str, Any]] = []
    max_lag = Fraction(0, 1)
    for r_c in range(rc_min, rc_max + 1):
        r_e = r - r_c
        bound_s, scert = synthesize_stage2_split_cert(n, k, r_c, r_e, is_sharp, w_lo, w_hi, rho_hi)
        split_certs.append(scert)
        if bound_s > max_lag:
            max_lag = bound_s
    lag_bound = simplest_rat_in(max_lag, max_lag * Fraction(1002, 1000))
    lam_q = simplest_rat_in(lam_hi, lam_hi * Fraction(10005, 10000))
    x_u = lag_bound * (lam_q ** n)
    b_log = 0.5 * frac_log(x_u)
    if b_log >= float(b_tgt) - 1e-4:
        return None
    two_b = 2 * b_tgt
    m_int = int(math.floor(two_b))
    r_rem = two_b - m_int
    if not check_rat_log_cert(1, x_u, b_tgt, m_int, 20, r_rem):
        return None
    return {
        "n": n, "k": k, "r": r, "j": j, "M": m_grid, "dMax": d_max,
        "W_lo": w_lo, "W_hi": w_hi, "Fj": fj, "B_tgt": b_tgt,
        "lagBound": lag_bound, "isSharp": is_sharp, "splitCerts": split_certs,
        "lamHi": lam_q, "uCert": (m_int, 20, r_rem), "log_val": b_log,
        "margin": float(b_tgt) - b_log,
    }


def synthesize_stage2_pdd_row(
    n: int, k: int, r: int, j: int, n_q: int, facs: Sequence[Tuple[int, int]],
    w_lo: Fraction, w_hi: Fraction, fj: Fraction, lam_hi: Fraction,
    b0: Fraction, b_tgt: Fraction, m_grid: int = 256
) -> Optional[Dict[str, Any]]:
    bonus = pdd_bonus_list(facs, k)
    # Find smallest Gp >= 2 with log(Gp^(k-1) * N_Q * bonus) > B0 + 0.05
    log_base = math.log(n_q) + math.log(bonus)
    b0_f = float(b0)
    gp = max(2, int(math.ceil(math.exp((b0_f + 0.05 - log_base) / (k - 1)))))
    while (k - 1) * math.log(gp) + log_base <= b0_f + 0.01:
        gp += 1
    pdd_n = (gp ** (k - 1)) * n_q * bonus
    # Certify B0 < log(pdd_n) via log_rat_gt_of_cert_sub_lin
    m_c, k_c, c_c, d_c = synthesize_log_gt_cert(b0, pdd_n)
    # Close d <= gp - 1 via Lagrange-(C, E')
    dmax_part = synthesize_stage2_dmax_row(n, k, r, j, gp - 1, w_lo, w_hi, fj, lam_hi, b_tgt, m_grid=m_grid)
    if dmax_part is None:
        return None
    dmax_part["Gp"] = gp
    dmax_part["m_c"], dmax_part["k_c"], dmax_part["c_c"], dmax_part["d_c"] = m_c, k_c, c_c, d_c
    dmax_part["N_Q"] = n_q
    dmax_part["B0"] = b0
    return dmax_part


_STAGE2_MU_CACHE: Dict[int, Tuple[List[Tuple[float, float, float]], List[Tuple[float, float, float]]]] = {}


def _get_stage2_mu_tables(n: int) -> Tuple[List[Tuple[float, float, float]], List[Tuple[float, float, float]]]:
    if n in _STAGE2_MU_CACHE:
        return _STAGE2_MU_CACHE[n]

    def _log_min_mout(mu_f: float) -> Tuple[float, float]:
        if mu_f == 0.0:
            t_in = 1.0
        else:
            lo, hi = 1e-8, 1.0
            for _ in range(32):
                mid = 0.5 * (lo + hi)
                if mu_f * (mid ** 8) * (8.0 + 7.0 * mid) / ((1.0 + mid) ** 2) <= 8.0:
                    lo = mid
                else:
                    hi = mid
            t_in = 0.5 * (lo + hi)
        m_in = (t_in ** 8) * math.exp(-mu_f * (t_in ** 8) / (1.0 + t_in))
        lo, hi = 1e-8, 1.0
        for _ in range(32):
            mid = 0.5 * (lo + hi)
            if (n - 8) * mid + mu_f * (mid ** 8) * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0:
                lo = mid
            else:
                hi = mid
        t_out = 0.5 * (lo + hi)
        m_out = ((t_out ** 8) / ((1.0 + t_out) ** n)) * math.exp(-mu_f * (t_out ** 8) / (1.0 + t_out))
        return math.log(m_in), math.log(m_out)

    mu_c_grid = [0.0] + [10.0 ** (p / 2.0) for p in range(-2, 21)]
    mu_e_grid = [0.0, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0, 128.0, 256.0]
    c_tab = [(mu, *_log_min_mout(mu)) for mu in mu_c_grid]
    e_tab = [(mu, *_log_min_mout(mu)) for mu in mu_e_grid]
    _STAGE2_MU_CACHE[n] = (c_tab, e_tab)
    return c_tab, e_tab


def check_stage2_fast_float(
    n: int, k: int, r: int, j: int, d_max: int, w_lo_f: float, w_hi_f: float,
    fj_f: float, lam_f: float, b_tgt_f: float
) -> float:
    """Fast continuous Stage-2 `Lagrange-(C, E')` upper bound (returns `0.5 * log(xU)`)."""
    if j == 1:
        q_cap = 2.0
    else:
        w_avg = max(0.0, min(0.5, (w_hi_f - 0.5) / (j - 1)))
        lo, hi = 0.0, 1.0
        for _ in range(30):
            mid = 0.5 * (lo + hi)
            if (mid ** 8) / (1.0 + mid) < w_avg:
                lo = mid
            else:
                hi = mid
        q_cap = 2.0 * ((1.0 + hi) ** (j - 1))
    th2 = q_cap * ((fj_f / j) ** j)
    rho_f = (d_max * d_max) * th2
    is_sharp = rho_f < 1.0 / (2.0 * w_hi_f)
    e = n - k
    beta = 0.5 if is_sharp else 0.0
    rc_min = max(0, r - e)
    rc_max = min(r, k)
    c_tab, e_tab = _get_stage2_mu_tables(n)
    log_wlo = math.log(w_lo_f)
    log_whi = math.log(w_hi_f)
    n_log2 = n * math.log(2.0)
    n_log_lam = n * math.log(lam_f)
    worst_log = -1e9
    for r_c in range(rc_min, rc_max + 1):
        r_e = r - r_c
        best_c = min(
            max(mu * rho_f * w_lo_f - k * log_wlo, mu * rho_f * w_hi_f - k * log_whi)
            + r_c * lmi + (k - r_c) * lmo
            for (mu, lmi, lmo) in c_tab
        )
        best_e = 1e9
        for (mu, lmi, lmo) in e_tab:
            end_e = max(mu * (w_lo_f - beta) - e * log_wlo, mu * (w_hi_f - beta) - e * log_whi)
            if is_sharp:
                if r_e >= 1 and r_e <= e - 1:
                    ve = max(
                        end_e + (r_e - 1) * lmi + (e - r_e) * lmo,
                        -n_log2 + end_e + r_e * lmi + (e - 1 - r_e) * lmo,
                    )
                elif r_e >= 1:
                    ve = end_e + (r_e - 1) * lmi + (e - r_e) * lmo
                else:
                    ve = -n_log2 + end_e + r_e * lmi + (e - 1 - r_e) * lmo
            else:
                ve = end_e + r_e * lmi + (e - r_e) * lmo
            if ve < best_e:
                best_e = ve
        tot = 0.5 * (best_c + best_e + n_log_lam)
        if tot > worst_log:
            worst_log = tot
    return worst_log


# ==============================================================================
# 8. Prime-List Picker & `W17QuarticPrimeCert` Synthesizer
# ==============================================================================


def is_prime(q: int) -> bool:
    if q < 2:
        return False
    if q % 2 == 0:
        return q == 2
    d = 3
    while d * d <= q:
        if q % d == 0:
            return False
        d += 2
    return True


def synthesize_log_gt_cert(b_q: Fraction, n_val: int) -> Tuple[int, int, int, int]:
    """Find `(m_c, k_c, c_c, d_c)` passing `LinearMetricW.log_rat_gt_of_cert_sub_lin`:
    `B + (k*c)/d <= m` and `13591409143^m * d^k < N * 5000000000^m * (c + d)^k`."""
    # Note: e_hi = 13591409143 / 5000000000 = 2.7182818286 (overshoot ~1.5e-10 per unit m)
    # ln(1 + c/d) <= c/d; we want m - k * ln(1 + c/d) < ln(N) and B + k*c/d <= m
    m_c = int(math.ceil(b_q))
    slack = float(m_c) - float(b_q)
    # Try k_c = 0 first if m_c * ln(e_hi) < ln(N)
    if (13591409143 ** m_c) < n_val * (5000000000 ** m_c):
        return m_c, 0, 0, 1
    # Otherwise pick small (k_c, c_c, d_c) with k_c * c_c / d_c <= m_c - B
    for m_try in (m_c, m_c + 1):
        rem = Fraction(m_try, 1) - b_q
        for k_c in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096):
            for d_c in (100, 200, 500, 1000, 2000, 5000, 10000):
                c_c = int(math.floor(rem * d_c / k_c))
                if c_c <= 0:
                    continue
                if b_q + Fraction(k_c * c_c, d_c) <= m_try:
                    if (13591409143 ** m_try) * (d_c ** k_c) < n_val * (5000000000 ** m_try) * ((c_c + d_c) ** k_c):
                        return m_try, k_c, c_c, d_c
    raise ValueError(f"Could not synthesize log_gt cert for B={float(b_q):.6f}, log(N)={math.log(n_val):.6f}")


def pick_primes_via_wbounds(k: int, b_target: Fraction, d_val: int, p_min: int) -> Dict[str, Any]:
    """Run `/tmp/lr_wbounds_target/release/lr-wbounds pick-primes` and parse exact optimal DP & Consecutive prime lists."""
    assert SCRATCH_WBOUNDS_BIN.exists(), f"Missing scratch binary {SCRATCH_WBOUNDS_BIN}"
    cmd = [
        str(SCRATCH_WBOUNDS_BIN), "pick-primes",
        "--k", str(k),
        "--bound", f"{float(b_target):.6f}",
        "--d", str(d_val),
        "--p-min", str(p_min),
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, check=True)
    out = res.stdout
    m_dp = re.search(r"Primes:\s*\[([0-9, ]+)\]", out)
    m_dp_cost = re.search(
        r"Knapsack DP:\s*count=(\d+)\s+p_max=(\d+)\s+log_n=([0-9.]+)\s+margin=[+-]?[0-9.]+\s+cost=([0-9.]+)\s+model",
        out,
    )
    m_consec = re.search(
        r"Consecutive:\s*count=(\d+)\s+p_max=(\d+)\s+log_n=([0-9.]+)\s+margin=[+-]?[0-9.]+\s+cost=([0-9.]+)\s+model",
        out,
    )
    assert m_dp and m_dp_cost and m_consec, f"Failed to parse lr-wbounds output:\n{out}"
    primes = [int(x.strip()) for x in m_dp.group(1).split(",") if x.strip()]
    assert all(is_prime(q) and d_val % q != 0 for q in primes)
    assert primes == sorted(set(primes))
    modulus = d_val
    for q in primes:
        modulus *= q
    m_c, k_c, c_c, d_c = synthesize_log_gt_cert(b_target, modulus)
    # Self-verify exact checkPrimeCert
    assert b_target + Fraction(k_c * c_c, d_c) <= m_c
    assert (13591409143 ** m_c) * (d_c ** k_c) < modulus * (5000000000 ** m_c) * ((c_c + d_c) ** k_c)
    return {
        "p_min": p_min,
        "primes": primes,
        "modulus": modulus,
        "m_c": m_c, "k_c": k_c, "c_c": c_c, "d_c": d_c,
        "dp_count": int(m_dp_cost.group(1)),
        "dp_pmax": int(m_dp_cost.group(2)),
        "dp_log": float(m_dp_cost.group(3)),
        "dp_cost_m": float(m_dp_cost.group(4)) / 1e6,
        "consec_count": int(m_consec.group(1)),
        "consec_pmax": int(m_consec.group(2)),
        "consec_log": float(m_consec.group(3)),
        "consec_cost_m": float(m_consec.group(4)) / 1e6,
        "raw_output": out,
    }


# ==============================================================================
# 9. Lean 4 (`v4.37.0-rc1`) Emitter
# ==============================================================================


LEAN_SEC2_TEMPLATE = r"""/-! ## §2  Self-Contained `O(1)` Tangent-Quadratic `Coloop λ-Shift` R++ & `T_7` Tail-Cut `H_W` Helpers -/

section TangentRppAndTailCut

def checkQuarticTangentSpecN (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (p, q, aNum, aDen, bNum, bDen) := s
  decide (0 < p ∧ 0 < q ∧ 0 < aDen ∧ 0 < bNum ∧ 0 < bDen ∧
    (8 * q ^ 2 + 14 * p * q + 6 * p ^ 2) * aDen ≤ aNum * q * (8 * q + 7 * p) ∧
    (q + p) ^ 2 * q ^ 6 * bDen ≤ bNum * p ^ 7 * (8 * q + 7 * p))

def quarticTangentSpecs : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
__QUARTIC_TANGENT_SPECS__
]

def quarticTangents : List (ℚ × ℚ) :=
  quarticTangentSpecs.map fun (_, _, aN, aD, bN, bD) => ((aN : ℚ) / (aD : ℚ), (bN : ℚ) / (bD : ℚ))

theorem quarticTangentSpecs_ok :
    quarticTangentSpecs.all checkQuarticTangentSpecN = true := by
  decide +kernel

theorem speedWeightQuartic_le_tangent_ab {ab : ℚ × ℚ} (hab : ab ∈ quarticTangents)
    {x : ℝ} (hx0 : 0 ≤ x) :
    0 ≤ (ab.1 : ℝ) ∧ 0 < (ab.2 : ℝ) ∧
    speedWeightQuartic x ≤ (ab.1 : ℝ) + (ab.2 : ℝ) * rppWQuartic x := by
  rcases List.mem_map.mp hab with ⟨⟨p, q, aN, aD, bN, bD⟩, hs_mem, rfl⟩
  have hchk := (List.all_eq_true.mp quarticTangentSpecs_ok) (p, q, aN, aD, bN, bD) hs_mem
  unfold checkQuarticTangentSpecN at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨hp, hq, haD, hbN, hbD, ha_ineq, hb_ineq⟩
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have haDR : (0 : ℝ) < (aD : ℝ) := Nat.cast_pos.mpr haD
  have hbNR : (0 : ℝ) < (bN : ℝ) := Nat.cast_pos.mpr hbN
  have hbDR : (0 : ℝ) < (bD : ℝ) := Nat.cast_pos.mpr hbD
  refine ⟨by push_cast; positivity, by push_cast; positivity, ?_⟩
  set t0 : ℝ := (p : ℝ) / (q : ℝ)
  have ht0_pos : 0 < t0 := div_pos hpR hqR
  have htan := speedWeightQuarticT_le_tangent ht0_pos (qdrtPos_nonneg x)
  rw [← speedWeightQuartic_eq_T_qdrt x, ← rppWQuartic_eq_rppWQuarticT hx0] at htan
  have hrew : speedWeightQuarticT t0 + qOfWQuarticSlope t0 * (rppWQuartic x - rppWQuarticT t0) =
      (8 + 14 * t0 + 6 * t0 ^ 2) / (8 + 7 * t0) +
        ((1 + t0) ^ 2 / (t0 ^ 7 * (8 + 7 * t0))) * rppWQuartic x := by
    unfold qOfWQuarticSlope rppWQuarticTDeriv rppWQuarticT speedWeightQuarticT
    have h1t : 1 + t0 ≠ 0 := by linarith
    have h87 : 8 + 7 * t0 ≠ 0 := by linarith
    field_simp [ht0_pos.ne', h1t, h87]; ring
  rw [hrew] at htan
  have ha_leR : (8 + 14 * t0 + 6 * t0 ^ 2) / (8 + 7 * t0) ≤ (aN : ℝ) / (aD : ℝ) := by
    have hcast : ((8 * q ^ 2 + 14 * p * q + 6 * p ^ 2) * aD : ℝ) ≤
        ((aN * q * (8 * q + 7 * p) : ℕ) : ℝ) := by exact_mod_cast ha_ineq
    push_cast at hcast
    dsimp [t0]
    rw [div_le_div_iff₀ (by positivity) haDR]
    have hmul : (8 + 14 * ((p : ℝ) / (q : ℝ)) + 6 * ((p : ℝ) / (q : ℝ)) ^ 2) * (aD : ℝ) * (q : ℝ) ^ 2 =
        (8 * (q : ℝ) ^ 2 + 14 * (p : ℝ) * (q : ℝ) + 6 * (p : ℝ) ^ 2) * (aD : ℝ) := by
      field_simp [hqR.ne']
    have hmul2 : (aN : ℝ) * (8 + 7 * ((p : ℝ) / (q : ℝ))) * (q : ℝ) ^ 2 =
        (aN : ℝ) * (q : ℝ) * (8 * (q : ℝ) + 7 * (p : ℝ)) := by
      field_simp [hqR.ne']
    nlinarith [sq_pos_of_pos hqR]
  have hb_leR : (1 + t0) ^ 2 / (t0 ^ 7 * (8 + 7 * t0)) ≤ (bN : ℝ) / (bD : ℝ) := by
    have hcast : (((q + p) ^ 2 * q ^ 6 * bD : ℕ) : ℝ) ≤
        ((bN * p ^ 7 * (8 * q + 7 * p) : ℕ) : ℝ) := by exact_mod_cast hb_ineq
    push_cast at hcast
    dsimp [t0]
    rw [div_le_div_iff₀ (by positivity) hbDR]
    have hmul1 : (1 + (p : ℝ) / (q : ℝ)) ^ 2 * (bD : ℝ) * (q : ℝ) ^ 8 =
        ((q : ℝ) + (p : ℝ)) ^ 2 * (q : ℝ) ^ 6 * (bD : ℝ) := by
      field_simp [hqR.ne']
    have hmul2 : (bN : ℝ) * (((p : ℝ) / (q : ℝ)) ^ 7 * (8 + 7 * ((p : ℝ) / (q : ℝ)))) * (q : ℝ) ^ 8 =
        (bN : ℝ) * (p : ℝ) ^ 7 * (8 * (q : ℝ) + 7 * (p : ℝ)) := by
      field_simp [hqR.ne']
    nlinarith [pow_pos hqR 8]
  have hw_nn : 0 ≤ rppWQuartic x := rppWQuartic_nonneg x
  push_cast
  exact htan.trans (add_le_add ha_leR (mul_le_mul_of_nonneg_right hb_leR hw_nn))

def checkQuadLeQ (r2_4 α B ρ c lo hi rhsSq : ℚ) : Bool :=
  let vLo := (α + B * lo) * (ρ - c * lo)
  let vHi := (α + B * hi) * (ρ - c * hi)
  if !(decide (r2_4 * vLo ≤ rhsSq) && decide (r2_4 * vHi ≤ rhsSq)) then false
  else if decide (c ≤ 0) || decide (B ≤ 0) then true
  else
    let num := B * ρ - α * c
    let den := 2 * B * c
    if decide (lo * den < num) && decide (num < hi * den) then
      let s := α * c + B * ρ
      decide (r2_4 * s * s ≤ 4 * B * c * rhsSq)
    else true

theorem quad_le_of_checkQuadLeQ {r2_4 α B ρ c lo hi rhsSq : ℚ}
    (hchk : checkQuadLeQ r2_4 α B ρ c lo hi rhsSq = true)
    (hr2 : 0 ≤ (r2_4 : ℝ)) (hB : 0 < (B : ℝ)) (hc : 0 ≤ (c : ℝ))
    {w : ℝ} (hlo : (lo : ℝ) ≤ w) (hhi : w ≤ (hi : ℝ)) :
    (r2_4 : ℝ) * (((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w)) ≤ (rhsSq : ℝ) := by
  unfold checkQuadLeQ at hchk
  dsimp only at hchk
  have h1t : (decide (r2_4 * ((α + B * lo) * (ρ - c * lo)) ≤ rhsSq) &&
      decide (r2_4 * ((α + B * hi) * (ρ - c * hi)) ≤ rhsSq)) = true := by
    by_contra h1
    have h1f := Bool.eq_false_iff.mpr h1
    rw [h1f] at hchk; simp at hchk
  have hvLo_hi : (r2_4 : ℝ) * (((α : ℝ) + (B : ℝ) * (lo : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ))) ≤ (rhsSq : ℝ) ∧
      (r2_4 : ℝ) * (((α : ℝ) + (B : ℝ) * (hi : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (hi : ℝ))) ≤ (rhsSq : ℝ) := by
    have h1 := h1t
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  rw [h1t] at hchk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hc0 : (c : ℝ) = 0
  · have hlin : ((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w) ≤
        max (((α : ℝ) + (B : ℝ) * (lo : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ)))
            (((α : ℝ) + (B : ℝ) * (hi : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (hi : ℝ))) := by
      rw [hc0]; simp only [zero_mul, sub_zero]
      rcases le_total (ρ : ℝ) 0 with hρ | hρ
      · exact (mul_le_mul_of_nonpos_right (by nlinarith) hρ).trans (le_max_left _ _)
      · exact (mul_le_mul_of_nonneg_right (by nlinarith) hρ).trans (le_max_right _ _)
    rcases le_max_iff.mp hlin with h | h
    · exact (mul_le_mul_of_nonneg_left h hr2).trans hvLo_hi.1
    · exact (mul_le_mul_of_nonneg_left h hr2).trans hvLo_hi.2
  · have hc_pos : 0 < (c : ℝ) := lt_of_le_of_ne hc (Ne.symm hc0)
    have hBc_pos : 0 < (B : ℝ) * (c : ℝ) := mul_pos hB hc_pos
    have hcond : (decide (c ≤ 0) || decide (B ≤ 0)) = false := by
      have hc_not : ¬(c ≤ 0) := by
        intro h; have hR : (c : ℝ) ≤ 0 := by exact_mod_cast h
        exact not_lt_of_ge hR hc_pos
      have hB_not : ¬(B ≤ 0) := by
        intro h; have hR : (B : ℝ) ≤ 0 := by exact_mod_cast h
        exact not_lt_of_ge hR hB
      simp [hc_not, hB_not]
    rw [hcond] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    set xStar : ℝ := ((B : ℝ) * (ρ : ℝ) - (α : ℝ) * (c : ℝ)) / (2 * (B : ℝ) * (c : ℝ))
    have hquad_id : ∀ x : ℝ, ((α : ℝ) + (B : ℝ) * x) * ((ρ : ℝ) - (c : ℝ) * x) =
        ((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ)) ^ 2 / (4 * (B : ℝ) * (c : ℝ)) -
          (B : ℝ) * (c : ℝ) * (x - xStar) ^ 2 := by
      intro x; dsimp [xStar]; field_simp [hB.ne', hc_pos.ne']; ring
    by_cases hmid : (lo : ℝ) < xStar ∧ xStar < (hi : ℝ)
    · have hmidQ : (decide (lo * (2 * B * c) < B * ρ - α * c) &&
          decide (B * ρ - α * c < hi * (2 * B * c))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        have h2Bc : (0 : ℝ) < 2 * (B : ℝ) * (c : ℝ) := by positivity
        have h1 : (lo : ℝ) * (2 * (B : ℝ) * (c : ℝ)) < (B : ℝ) * (ρ : ℝ) - (α : ℝ) * (c : ℝ) :=
          (lt_div_iff₀ h2Bc).mp hmid.1
        have h2 : (B : ℝ) * (ρ : ℝ) - (α : ℝ) * (c : ℝ) < (hi : ℝ) * (2 * (B : ℝ) * (c : ℝ)) :=
          (div_lt_iff₀ h2Bc).mp hmid.2
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      rw [hmidQ] at hchk
      simp only [↓reduceIte, decide_eq_true_eq] at hchk
      have hpeak : (r2_4 : ℝ) * (((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ)) ^ 2 / (4 * (B : ℝ) * (c : ℝ))) ≤ (rhsSq : ℝ) := by
        have h1 : (r2_4 : ℝ) * ((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ)) * ((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ)) ≤
            4 * (B : ℝ) * (c : ℝ) * (rhsSq : ℝ) := by exact_mod_cast hchk
        have h4Bc : 0 < 4 * (B : ℝ) * (c : ℝ) := by positivity
        rw [← mul_div_assoc, div_le_iff₀ h4Bc]
        nlinarith [sq ((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ))]
      have hvw : ((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w) ≤
          ((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ)) ^ 2 / (4 * (B : ℝ) * (c : ℝ)) := by
        rw [hquad_id w]; nlinarith [sq_nonneg (w - xStar)]
      exact (mul_le_mul_of_nonneg_left hvw hr2).trans hpeak
    · push Not at hmid
      rcases le_or_gt xStar (lo : ℝ) with hxlo | hxlo
      · have hvw : ((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w) ≤
            ((α : ℝ) + (B : ℝ) * (lo : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ)) := by
          rw [hquad_id w, hquad_id (lo : ℝ)]
          have : ((lo : ℝ) - xStar) ^ 2 ≤ (w - xStar) ^ 2 := by nlinarith
          nlinarith
        exact (mul_le_mul_of_nonneg_left hvw hr2).trans hvLo_hi.1
      · have hxhi : (hi : ℝ) ≤ xStar := hmid hxlo
        have hvw : ((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w) ≤
            ((α : ℝ) + (B : ℝ) * (hi : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (hi : ℝ)) := by
          rw [hquad_id w, hquad_id (hi : ℝ)]
          have : ((hi : ℝ) - xStar) ^ 2 ≤ (w - xStar) ^ 2 := by nlinarith
          nlinarith
        exact (mul_le_mul_of_nonneg_left hvw hr2).trans hvLo_hi.2

def checkTangQuadPairQ (hasK0 : Bool) (k : ℕ) (r ρ c lo hi rhsSq : ℚ) : Bool :=
  if decide (hi < lo) then true
  else
    let r2_4 := 4 * r * r
    let hMax := if decide (ρ - c * lo ≤ 0) then 0 else ρ - c * lo
    if decide (r2_4 * ((2 * k : ℕ) : ℚ) * hMax ≤ rhsSq) then true
    else if hasK0 && decide (k = 1) then
      decide (r2_4 * (2 * hMax) ≤ rhsSq)
    else
      quarticTangents.any fun ab =>
        let α := if hasK0 then 2 + ((k - 1 : ℕ) : ℚ) * ab.1 - ab.2 / 2 else (k : ℚ) * ab.1
        checkQuadLeQ r2_4 α ab.2 ρ c lo hi rhsSq

theorem checkTangQuadPairQ_sound {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    {A : Finset (Fin n)} {hasK0 : Bool} (hK0 : hasK0 = true → k₀ ∈ A)
    {r ρ c lo hi rhsSq : ℚ} (hc : 0 ≤ c) (hrhs : 0 ≤ rhsSq)
    (hlo : (lo : ℝ) ≤ ∑ i ∈ A, rppWQuartic (u i))
    (hhi : ∑ i ∈ A, rppWQuartic (u i) ≤ (hi : ℝ))
    (hchk : checkTangQuadPairQ hasK0 A.card r ρ c lo hi rhsSq = true) :
    4 * (r : ℝ) ^ 2 * ((∑ i ∈ A, speedWeightQuartic (u i)) *
      ((ρ : ℝ) - (c : ℝ) * ∑ i ∈ A, rppWQuartic (u i))) ≤ (rhsSq : ℝ) := by
  have hc_nn : 0 ≤ (c : ℝ) := by exact_mod_cast hc
  have hrhs_nn : 0 ≤ (rhsSq : ℝ) := by exact_mod_cast hrhs
  have hlo_le_hi : lo ≤ hi := by exact_mod_cast hlo.trans hhi
  have hnot_lt : ¬(hi < lo) := not_lt.mpr hlo_le_hi
  unfold checkTangQuadPairQ at hchk
  simp only [hnot_lt, decide_false, Bool.false_eq_true, ↓reduceIte] at hchk
  set W_G : ℝ := ∑ i ∈ A, rppWQuartic (u i)
  set Q_G : ℝ := ∑ i ∈ A, speedWeightQuartic (u i)
  have hQ_le_2k : Q_G ≤ 2 * (A.card : ℝ) := by
    have h1 : Q_G ≤ ∑ _i ∈ A, (2 : ℝ) := Finset.sum_le_sum fun i _ => by
      have hqle : qdrtPos (u i) ≤ 1 := by
        have := qdrtPos_mono (hu i).2; rwa [qdrtPos_one] at this
      unfold speedWeightQuartic; linarith
    simpa [mul_comm] using h1
  by_cases hHneg : (ρ : ℝ) - (c : ℝ) * W_G ≤ 0
  · have hQ_nn : 0 ≤ Q_G := Finset.sum_nonneg fun i _ => by
      unfold speedWeightQuartic; have := qdrtPos_nonneg (u i); linarith
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hQ_nn hHneg)).trans hrhs_nn
  · push Not at hHneg
    have hH_le_lo : (ρ : ℝ) - (c : ℝ) * W_G ≤ (ρ : ℝ) - (c : ℝ) * (lo : ℝ) := by nlinarith
    have hHlo_pos : 0 < (ρ : ℝ) - (c : ℝ) * (lo : ℝ) := lt_of_lt_of_le hHneg hH_le_lo
    have hHlo_not_le : ¬(ρ - c * lo ≤ 0) := by
      intro h; have hR : (ρ : ℝ) - (c : ℝ) * (lo : ℝ) ≤ 0 := by exact_mod_cast h
      exact not_lt_of_ge hR hHlo_pos
    simp only [hHlo_not_le, decide_false, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases h2k : decide (4 * r * r * ((2 * A.card : ℕ) : ℚ) * (ρ - c * lo) ≤ rhsSq) = true
    · simp only [decide_eq_true_eq] at h2k
      have h2kR : 4 * (r : ℝ) ^ 2 * ((2 * (A.card : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ))) ≤ (rhsSq : ℝ) := by
        have h2k' : 4 * (r : ℝ) * (r : ℝ) * ((2 * A.card : ℕ) : ℝ) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ)) ≤ (rhsSq : ℝ) := by
          exact_mod_cast h2k
        push_cast at h2k'; linarith [sq (r : ℝ)]
      have h1 : Q_G * ((ρ : ℝ) - (c : ℝ) * W_G) ≤ (2 * (A.card : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ)) :=
        mul_le_mul hQ_le_2k hH_le_lo hHneg.le (by positivity)
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2kR
    · have h2kf := Bool.eq_false_iff.mpr h2k
      rw [h2kf] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hk1 : hasK0 = true ∧ A.card = 1
      · rcases hk1 with ⟨rfl, hcard1⟩
        simp only [hcard1, Bool.true_and, decide_true, ↓reduceIte, decide_eq_true_eq] at hchk
        have h1 : 4 * (r : ℝ) ^ 2 * (2 * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ))) ≤ (rhsSq : ℝ) := by
          have h1' : 4 * (r : ℝ) * (r : ℝ) * (2 * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ))) ≤ (rhsSq : ℝ) := by
            exact_mod_cast hchk
          linarith [sq (r : ℝ)]
        have hQ_eq : Q_G = 2 := by
          have hsub : {k₀} ⊆ A := Finset.singleton_subset_iff.mpr (hK0 rfl)
          have heq : {k₀} = A := Finset.eq_of_subset_of_card_le hsub (by simp [hcard1])
          dsimp [Q_G]; rw [← heq]; simp [hk₀, speedWeightQuartic, qdrtPos_one]; norm_num
        rw [hQ_eq]; nlinarith [sq_nonneg (r : ℝ)]
      · have hcond : (hasK0 && decide (A.card = 1)) = false := by cases hasK0 <;> simp_all
        rw [hcond] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        rcases List.any_eq_true.mp hchk with ⟨ab, hab_mem, hquad⟩
        have htan := fun i => speedWeightQuartic_le_tangent_ab hab_mem (hu i).1.le
        have hB_pos : 0 < (ab.2 : ℝ) := (speedWeightQuartic_le_tangent_ab hab_mem le_rfl).2.1
        set αQ : ℚ := if hasK0 then 2 + ((A.card - 1 : ℕ) : ℚ) * ab.1 - ab.2 / 2 else (A.card : ℚ) * ab.1
        have hQ_le : Q_G ≤ (αQ : ℝ) + (ab.2 : ℝ) * W_G := by
          cases hasK0 with
          | false =>
            have hsum : Q_G ≤ ∑ i ∈ A, ((ab.1 : ℝ) + (ab.2 : ℝ) * rppWQuartic (u i)) :=
              Finset.sum_le_sum fun i _ => (htan i).2.2
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
            simpa [αQ, W_G] using hsum
          | true =>
            have hk0G := hK0 rfl
            have hGe : (A.erase k₀).card = A.card - 1 := Finset.card_erase_of_mem hk0G
            have hq0 : speedWeightQuartic (u k₀) = 2 := by
              rw [hk₀]; unfold speedWeightQuartic; rw [qdrtPos_one]; norm_num
            have hw0 : rppWQuartic (u k₀) = 1 / 2 := by
              rw [hk₀]; unfold rppWQuartic speedWeightQuartic; rw [qdrtPos_one]; norm_num
            have hsumQ : Q_G = 2 + ∑ i ∈ A.erase k₀, speedWeightQuartic (u i) := by
              have := Finset.add_sum_erase A (fun i => speedWeightQuartic (u i)) hk0G; linarith
            have hsumW : W_G = 1 / 2 + ∑ i ∈ A.erase k₀, rppWQuartic (u i) := by
              have := Finset.add_sum_erase A (fun i => rppWQuartic (u i)) hk0G; linarith
            have hsum_er : ∑ i ∈ A.erase k₀, speedWeightQuartic (u i) ≤
                ((A.card - 1 : ℕ) : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * ∑ i ∈ A.erase k₀, rppWQuartic (u i) := by
              have h1 := Finset.sum_le_sum fun i (_ : i ∈ A.erase k₀) => (htan i).2.2
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hGe] at h1
              exact h1
            have hα : (αQ : ℝ) = 2 + ((A.card - 1 : ℕ) : ℝ) * (ab.1 : ℝ) - (ab.2 : ℝ) / 2 := by
              dsimp [αQ]; push_cast; ring
            rw [hα]; nlinarith
        have hr_eq : ((4 * r * r : ℚ) : ℝ) = 4 * (r : ℝ) ^ 2 := by push_cast; ring
        have hstep1 : 4 * (r : ℝ) ^ 2 * (Q_G * ((ρ : ℝ) - (c : ℝ) * W_G)) ≤
            ((4 * r * r : ℚ) : ℝ) * (((αQ : ℝ) + (ab.2 : ℝ) * W_G) * ((ρ : ℝ) - (c : ℝ) * W_G)) := by
          rw [hr_eq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ_le hHneg.le) (by positivity)
        have hr2_nn : 0 ≤ ((4 * r * r : ℚ) : ℝ) := by rw [hr_eq]; positivity
        have hstep2 := quad_le_of_checkQuadLeQ hquad hr2_nn hB_pos hc_nn hlo hhi
        exact hstep1.trans hstep2

def checkTangEdgeQ (hasK0 : Bool) (k : ℕ) (r wHi hUp rhsSq : ℚ) : Bool :=
  if decide (k = 0) then true
  else
    let r2_4 := 4 * r * r
    if decide (r2_4 * ((2 * k : ℕ) : ℚ) * hUp ≤ rhsSq) then true
    else if hasK0 && decide (k = 1) then
      decide (r2_4 * 2 * hUp ≤ rhsSq)
    else
      let wRem : ℚ := if decide (wHi ≤ 1 / 2) then 0 else wHi - 1 / 2
      quarticTangents.any fun ab =>
        let qUp := if hasK0 then 2 + ((k - 1 : ℕ) : ℚ) * ab.1 + ab.2 * wRem
                   else (k : ℚ) * ab.1 + ab.2 * wHi
        decide (r2_4 * qUp * hUp ≤ rhsSq)

theorem checkTangEdgeQ_sound {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    {A : Finset (Fin n)} (hA : A.Nonempty) {hasK0 : Bool} (hK0 : hasK0 = true → k₀ ∈ A)
    {r wHi hUp rhsSq : ℚ} (hhUp : 0 ≤ hUp)
    (hwHi : ∑ i ∈ A, rppWQuartic (u i) ≤ (wHi : ℝ))
    (hchk : checkTangEdgeQ hasK0 A.card r wHi hUp rhsSq = true) :
    4 * (r : ℝ) ^ 2 * (∑ i ∈ A, speedWeightQuartic (u i)) * (hUp : ℝ) ≤ (rhsSq : ℝ) := by
  have hh_nn : 0 ≤ (hUp : ℝ) := by exact_mod_cast hhUp
  have hk0c : A.card ≠ 0 := hA.card_pos.ne'
  unfold checkTangEdgeQ at hchk
  simp only [hk0c, decide_false, Bool.false_eq_true, ↓reduceIte] at hchk
  set Q_F : ℝ := ∑ i ∈ A, speedWeightQuartic (u i)
  have hQ_le_2k : Q_F ≤ 2 * (A.card : ℝ) := by
    have h1 : Q_F ≤ ∑ _i ∈ A, (2 : ℝ) := Finset.sum_le_sum fun i _ => by
      have hqle : qdrtPos (u i) ≤ 1 := by
        have := qdrtPos_mono (hu i).2; rwa [qdrtPos_one] at this
      unfold speedWeightQuartic; linarith
    simpa [mul_comm] using h1
  by_cases h2k : decide (4 * r * r * ((2 * A.card : ℕ) : ℚ) * hUp ≤ rhsSq) = true
  · simp only [decide_eq_true_eq] at h2k
    have h2kR : 4 * (r : ℝ) ^ 2 * (2 * (A.card : ℝ)) * (hUp : ℝ) ≤ (rhsSq : ℝ) := by
      have h1 : 4 * (r : ℝ) * (r : ℝ) * ((2 * A.card : ℕ) : ℝ) * (hUp : ℝ) ≤ (rhsSq : ℝ) := by exact_mod_cast h2k
      push_cast at h1; linarith [sq (r : ℝ)]
    have hstep : 4 * (r : ℝ) ^ 2 * Q_F * (hUp : ℝ) ≤ 4 * (r : ℝ) ^ 2 * (2 * (A.card : ℝ)) * (hUp : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_le_2k (by positivity)) hh_nn
    exact hstep.trans h2kR
  · have h2kf := Bool.eq_false_iff.mpr h2k
    rw [h2kf] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hk1 : hasK0 = true ∧ A.card = 1
    · rcases hk1 with ⟨rfl, hcard1⟩
      simp only [hcard1, Bool.true_and, decide_true, ↓reduceIte, decide_eq_true_eq] at hchk
      have h1 : 4 * (r : ℝ) ^ 2 * 2 * (hUp : ℝ) ≤ (rhsSq : ℝ) := by
        have h1' : 4 * (r : ℝ) * (r : ℝ) * 2 * (hUp : ℝ) ≤ (rhsSq : ℝ) := by exact_mod_cast hchk
        linarith [sq (r : ℝ)]
      have hQ_eq : Q_F = 2 := by
        have hsub : {k₀} ⊆ A := Finset.singleton_subset_iff.mpr (hK0 rfl)
        have heq : {k₀} = A := Finset.eq_of_subset_of_card_le hsub (by simp [hcard1])
        dsimp [Q_F]; rw [← heq]; simp [hk₀, speedWeightQuartic, qdrtPos_one]; norm_num
      rw [hQ_eq]; exact h1
    · have hcond : (hasK0 && decide (A.card = 1)) = false := by cases hasK0 <;> simp_all
      rw [hcond] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      rcases List.any_eq_true.mp hchk with ⟨ab, hab_mem, hle⟩
      simp only [decide_eq_true_eq] at hle
      have htan := fun i => speedWeightQuartic_le_tangent_ab hab_mem (hu i).1.le
      have hB_pos : 0 < (ab.2 : ℝ) := (speedWeightQuartic_le_tangent_ab hab_mem le_rfl).2.1
      set wRem : ℚ := if wHi ≤ 1 / 2 then 0 else wHi - 1 / 2
      set qUp : ℚ := if hasK0 then 2 + ((A.card - 1 : ℕ) : ℚ) * ab.1 + ab.2 * wRem
                     else (A.card : ℚ) * ab.1 + ab.2 * wHi
      have hleR : 4 * (r : ℝ) ^ 2 * (qUp : ℝ) * (hUp : ℝ) ≤ (rhsSq : ℝ) := by
        have hle' : 4 * r * r * qUp * hUp ≤ rhsSq := hle
        have h1 : 4 * (r : ℝ) * (r : ℝ) * (qUp : ℝ) * (hUp : ℝ) ≤ (rhsSq : ℝ) := by exact_mod_cast hle'
        linarith [sq (r : ℝ)]
      have hQ_le : Q_F ≤ (qUp : ℝ) := by
        cases hasK0 with
        | false =>
          have h1 : Q_F ≤ (A.card : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * ∑ i ∈ A, rppWQuartic (u i) := by
            have := Finset.sum_le_sum fun i (_ : i ∈ A) => (htan i).2.2
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at this
            exact this
          have hq_eq : (qUp : ℝ) = (A.card : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * (wHi : ℝ) := by dsimp [qUp]; push_cast; ring
          rw [hq_eq]; nlinarith
        | true =>
          have hk0F := hK0 rfl
          have hFe : (A.erase k₀).card = A.card - 1 := Finset.card_erase_of_mem hk0F
          have hq0 : speedWeightQuartic (u k₀) = 2 := by
            rw [hk₀]; unfold speedWeightQuartic; rw [qdrtPos_one]; norm_num
          have hw0 : rppWQuartic (u k₀) = 1 / 2 := by
            rw [hk₀]; unfold rppWQuartic speedWeightQuartic; rw [qdrtPos_one]; norm_num
          have hsumQ : Q_F = 2 + ∑ i ∈ A.erase k₀, speedWeightQuartic (u i) := by
            have := Finset.add_sum_erase A (fun i => speedWeightQuartic (u i)) hk0F; linarith
          have hsumW : ∑ i ∈ A, rppWQuartic (u i) = 1 / 2 + ∑ i ∈ A.erase k₀, rppWQuartic (u i) := by
            have := Finset.add_sum_erase A (fun i => rppWQuartic (u i)) hk0F; linarith
          have hWer_le : ∑ i ∈ A.erase k₀, rppWQuartic (u i) ≤ (wRem : ℝ) := by
            dsimp [wRem]; split_ifs with h
            · have hwHi_le : (wHi : ℝ) ≤ (1 : ℝ) / 2 := by simpa using (Rat.cast_le (K := ℝ)).mpr h
              push_cast; linarith
            · push_cast; linarith
          have h1 : ∑ i ∈ A.erase k₀, speedWeightQuartic (u i) ≤
              ((A.card - 1 : ℕ) : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * ∑ i ∈ A.erase k₀, rppWQuartic (u i) := by
            have := Finset.sum_le_sum fun i (_ : i ∈ A.erase k₀) => (htan i).2.2
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hFe] at this
            exact this
          have hq_eq : (qUp : ℝ) = 2 + ((A.card - 1 : ℕ) : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * (wRem : ℝ) := by
            dsimp [qUp]; push_cast; ring
          rw [hq_eq]; nlinarith
      have hstep : 4 * (r : ℝ) ^ 2 * Q_F * (hUp : ℝ) ≤ 4 * (r : ℝ) ^ 2 * (qUp : ℝ) * (hUp : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_le (by positivity)) hh_nn
      exact hstep.trans hleR

private theorem margin_sum_le_of_prod_sq {n : ℕ} {A : Finset (Fin n)}
    {q h : Fin n → ℝ} (hq : ∀ i ∈ A, 0 ≤ q i) (hh : ∀ i ∈ A, 0 ≤ h i)
    {g r ρ : ℝ} (hr : 0 ≤ r) (hdiff : 0 ≤ ρ - 2 * (A.card : ℝ) * g)
    (hsq : 4 * r ^ 2 * ((∑ i ∈ A, q i) * (∑ i ∈ A, h i)) ≤ (ρ - 2 * (A.card : ℝ) * g) ^ 2) :
    ∑ i ∈ A, (2 * g + 2 * r * Real.sqrt (q i * h i)) ≤ ρ := by
  have hCS : (∑ i ∈ A, Real.sqrt (q i * h i)) ^ 2 ≤ (∑ i ∈ A, q i) * (∑ i ∈ A, h i) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq A (fun i => Real.sqrt (q i)) (fun i => Real.sqrt (h i))
    have hL : ∑ i ∈ A, Real.sqrt (q i) * Real.sqrt (h i) = ∑ i ∈ A, Real.sqrt (q i * h i) :=
      Finset.sum_congr rfl fun i hi => (Real.sqrt_mul (hq i hi) (h i)).symm
    have hR1 : ∑ i ∈ A, Real.sqrt (q i) ^ 2 = ∑ i ∈ A, q i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hq i hi)
    have hR2 : ∑ i ∈ A, Real.sqrt (h i) ^ 2 = ∑ i ∈ A, h i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hh i hi)
    rw [hL, hR1, hR2] at h1; exact h1
  have h2r_sq : (2 * r * ∑ i ∈ A, Real.sqrt (q i * h i)) ^ 2 ≤ (ρ - 2 * (A.card : ℝ) * g) ^ 2 := by
    calc (2 * r * ∑ i ∈ A, Real.sqrt (q i * h i)) ^ 2
        = 4 * r ^ 2 * (∑ i ∈ A, Real.sqrt (q i * h i)) ^ 2 := by ring
      _ ≤ 4 * r ^ 2 * ((∑ i ∈ A, q i) * (∑ i ∈ A, h i)) := mul_le_mul_of_nonneg_left hCS (by positivity)
      _ ≤ (ρ - 2 * (A.card : ℝ) * g) ^ 2 := hsq
  have h2r_nn : 0 ≤ 2 * r * ∑ i ∈ A, Real.sqrt (q i * h i) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
  have h2r_le : 2 * r * ∑ i ∈ A, Real.sqrt (q i * h i) ≤ ρ - 2 * (A.card : ℝ) * g := by nlinarith
  have hsum_eq : ∑ i ∈ A, (2 * g + 2 * r * Real.sqrt (q i * h i)) =
      2 * (A.card : ℝ) * g + 2 * r * ∑ i ∈ A, Real.sqrt (q i * h i) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
  linarith

def checkRppS0TangQ (n j : ℕ) (g r W_lo W_hi : ℚ) : Bool :=
  let okBasic := decide (0 ≤ g ∧ 0 ≤ r ∧ 0 < W_lo ∧ W_lo ≤ W_hi)
  let okFull :=
    decide (2 * (n : ℚ) * g ≤ ((j + 1 : ℕ) : ℚ)) &&
    checkTangEdgeQ true n r W_hi (j : ℚ) ((((j + 1 : ℕ) : ℚ) - 2 * (n : ℚ) * g) ^ 2)
  let okInter :=
    (List.range (j + 1 - 2)).all fun dr =>
      let ρ := 2 + dr
      let kMax := min (n - 1) (n + ρ - (j + 2))
      (List.range kMax).all fun dk =>
        let k := dk + 1
        if k + j + 2 ≤ n + ρ then
          let wgMin := max 0 (W_lo - ((n - k : ℕ) : ℚ) / 2)
          let wgMax := min ((k : ℚ) / 2) W_hi
          if wgMax < wgMin then true
          else
            let rhsSq := ((ρ : ℚ) - 2 * (k : ℚ) * g) ^ 2
            let c := 1 / W_hi
            decide (2 * (k : ℚ) * g ≤ (ρ : ℚ)) &&
            checkTangQuadPairQ false k r (ρ : ℚ) c wgMin (min wgMax (W_hi - 1 / 2)) rhsSq &&
            checkTangQuadPairQ true k r (ρ : ℚ) c (max wgMin (1 / 2)) wgMax rhsSq
        else true
  okBasic && okFull && okInter

theorem checkRppS0TangQ_sound {n j : ℕ} {g r W_lo W_hi : ℚ}
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hS_emp : coloopSet V = ∅)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hchk : checkRppS0TangQ n j g r W_lo W_hi = true) :
    ∀ G : Finset (Fin n), 2 ≤ matroidRank V G →
      ∑ k ∈ G, (2 * (g : ℝ) +
        2 * (r : ℝ) * Real.sqrt (speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) *
          leverageScore (fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)))
            (fun _ => speedWeightQuartic_pos _)
            (V ⊓ wOrthogonal (fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)))
              (fun i => (v i : ℝ))) k)) ≤ (matroidRank V G : ℝ) := by
  unfold checkRppS0TangQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨hg0, hr0, hWlo_pos, hWlo_hi⟩, ⟨hfull_g, hfull_edge⟩⟩, hinter⟩
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq_pos : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  let L := V ⊓ wOrthogonal q (fun i => (v i : ℝ))
  have hv_ne0 : (fun i : Fin n => (v i : ℝ)) ≠ 0 := fun h =>
    (Nat.cast_pos.mpr (hv k₀)).ne' (congrFun h k₀)
  have hW_pos : 0 < totalWQuartic u := lt_of_lt_of_le (by exact_mod_cast hWlo_pos) hW_lo
  have hWhi_pos : (0 : ℚ) < W_hi := lt_of_lt_of_le hWlo_pos hWlo_hi
  have hWhi_posR : (0 : ℝ) < (W_hi : ℝ) := by exact_mod_cast hWhi_pos
  have hsum_all_lev : ∑ k : Fin n, leverageScore q hq_pos L k = (j : ℝ) := by
    have h := sum_leverageScore_projOff_eq q hq_pos V hvV hv_ne0
    rw [hV_dim] at h; push_cast at h; linarith
  intro G hG2
  have hG_rk_le : matroidRank V G ≤ j + 1 := by
    rw [← hV_dim]; exact Submodule.finrank_map_le (restrictToF G) V
  by_cases hfull : matroidRank V G = j + 1
  · have hq_le_all : ∑ k ∈ G, q k ≤ ∑ k : Fin n, q k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) fun k _ _ => (hq_pos k).le
    have hh_le_j : ∑ k ∈ G, leverageScore q hq_pos L k ≤ (j : ℝ) := by
      rw [← hsum_all_lev]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
        fun k _ _ => leverageScore_nonneg q hq_pos L k
    have hcard_le : (G.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ G).trans_eq (Fintype.card_fin n)
    have hg0R : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg0
    have hfull_gR : 2 * (n : ℝ) * (g : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hfull_g
    have hG_eq : (matroidRank V G : ℝ) = ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hfull
    have h2g : 2 * (G.card : ℝ) * (g : ℝ) ≤ 2 * (n : ℝ) * (g : ℝ) := by nlinarith
    have hdiff : 0 ≤ (matroidRank V G : ℝ) - 2 * (G.card : ℝ) * (g : ℝ) := by linarith
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
    have hedge := checkTangEdgeQ_sound hu hk₀ huniv_ne (fun _ => Finset.mem_univ k₀)
      (Nat.cast_nonneg j) (by simpa [totalWQuartic] using hW_hi)
      (by simpa [Finset.card_univ, Fintype.card_fin] using hfull_edge)
    have hsq_mono : (((j + 1 : ℕ) : ℝ) - 2 * (n : ℝ) * (g : ℝ)) ^ 2 ≤
        ((matroidRank V G : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by nlinarith
    have hprod_le : 4 * (r : ℝ) ^ 2 * ((∑ k ∈ G, q k) * (∑ k ∈ G, leverageScore q hq_pos L k)) ≤
        ((matroidRank V G : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by
      have h1 : (∑ k ∈ G, q k) * (∑ k ∈ G, leverageScore q hq_pos L k) ≤
          (∑ k : Fin n, q k) * (j : ℝ) :=
        mul_le_mul hq_le_all hh_le_j (Finset.sum_nonneg fun k _ => leverageScore_nonneg q hq_pos L k)
          (Finset.sum_nonneg fun k _ => (hq_pos k).le)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * (r : ℝ) ^ 2 by positivity)
      have h3 : 4 * (r : ℝ) ^ 2 * ((∑ k : Fin n, q k) * (j : ℝ)) ≤
          (((j + 1 : ℕ) : ℝ) - 2 * (n : ℝ) * (g : ℝ)) ^ 2 := by
        push_cast at hedge ⊢; linarith
      exact h2.trans (h3.trans hsq_mono)
    exact margin_sum_le_of_prod_sq (fun k _ => (hq_pos k).le)
      (fun k _ => leverageScore_nonneg q hq_pos L k) (by exact_mod_cast hr0) hdiff hprod_le
  · set ρ : ℕ := matroidRank V G
    have hρ_lt : ρ < j + 1 := lt_of_le_of_ne hG_rk_le hfull
    have hG_ne : G.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : matroidRank V G = 0 := by
        rw [hempty]; unfold matroidRank
        have : V.map (restrictToF (∅ : Finset (Fin n))) = ⊥ :=
          eq_bot_iff.mpr fun x _ => funext fun i => (Finset.notMem_empty i.1 i.2).elim
        rw [this, finrank_bot]
      omega
    have hS_card0 : (coloopSet V).card = 0 := by rw [hS_emp]; rfl
    have hG_sub_compl : G ⊆ (coloopSet V)ᶜ := by rw [hS_emp, Finset.compl_empty]; exact Finset.subset_univ G
    have ht7 := subspace_proper_flat_card_le V hV_dim hS_card0.symm (Nat.zero_le j) hG_sub_compl rfl (by omega)
    have hdr_lt : ρ - 2 < j + 1 - 2 := by omega
    have hdk_lt : G.card - 1 < min (n - 1) (n + (2 + (ρ - 2)) - (j + 2)) := by
      have hpos := hG_ne.card_pos; omega
    have hpair := hinter (ρ - 2) hdr_lt (G.card - 1) hdk_lt
    have hρ_eq : 2 + (ρ - 2) = ρ := by omega
    have hk_eq : G.card - 1 + 1 = G.card := Nat.sub_add_cancel hG_ne.card_pos
    have hcond : G.card + j + 2 ≤ n + ρ := by omega
    rw [hρ_eq, hk_eq] at hpair
    simp only [hcond, ↓reduceIte] at hpair
    set WG : ℝ := ∑ i ∈ G, rppWQuartic (u i)
    set wgMin : ℚ := max 0 (W_lo - ((n - G.card : ℕ) : ℚ) / 2)
    set wgMax : ℚ := min ((G.card : ℚ) / 2) W_hi
    have hWG_nn : 0 ≤ WG := Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
    have hWG_ge_min : (wgMin : ℝ) ≤ WG := by
      dsimp [wgMin]; rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast]
      refine max_le hWG_nn ?_
      have hcompl_card : Gᶜ.card = n - G.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hcompl_le : ∑ i ∈ Gᶜ, rppWQuartic (u i) ≤ ((n - G.card : ℕ) : ℝ) / 2 := by
        calc ∑ i ∈ Gᶜ, rppWQuartic (u i)
            ≤ ∑ _i ∈ Gᶜ, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = ((n - G.card : ℕ) : ℝ) / 2 := by simp [hcompl_card, div_eq_mul_inv]
      have hsplit : WG + ∑ i ∈ Gᶜ, rppWQuartic (u i) = totalWQuartic u :=
        Finset.sum_add_sum_compl G (fun i => rppWQuartic (u i))
      push_cast; linarith
    have hWG_le_max : WG ≤ (wgMax : ℝ) := by
      dsimp [wgMax]; rw [Rat.cast_min, Rat.cast_div, Rat.cast_natCast]
      refine le_min ?_ ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
        fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
      calc WG ≤ ∑ _i ∈ G, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = (G.card : ℝ) / 2 := by simp [div_eq_mul_inv]
        _ = (G.card : ℝ) / ((2 : ℚ) : ℝ) := by norm_num
    have hmin_le_max : wgMin ≤ wgMax := by exact_mod_cast (hWG_ge_min.trans hWG_le_max)
    have hnot_lt : ¬ wgMax < wgMin := not_lt.mpr hmin_le_max
    change (if wgMax < wgMin then true else _) = true at hpair
    simp only [hnot_lt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpair
    rcases hpair with ⟨⟨hg_q, hchk_noK0⟩, hchk_hasK0⟩
    have hh_sub : ∑ k ∈ G, leverageScore q hq_pos L k ≤ (ρ : ℝ) - ((1 / W_hi : ℚ) : ℝ) * WG := by
      have h1 := sum_leverageScore_projOff_subset_le q hq_pos V hvV hv_ne0 G
      have hscale : (∑ k ∈ G, (v k : ℝ) ^ 2 / q k) / (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) =
          WG / totalWQuartic u := by
        have hv_eq : (fun k => (v k : ℝ)) = M_v • u := by
          ext k; simp [u, mul_div_cancel₀ _ hMv_pos.ne']
        have hws := weightShare_smul q hMv_pos.ne' u G
        rw [← hv_eq] at hws
        simpa [WG, totalWQuartic, rppWQuartic] using hws
      rw [hscale] at h1
      have hdiv_le : ((1 / W_hi : ℚ) : ℝ) * WG ≤ WG / totalWQuartic u := by
        push_cast; rw [one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left hWG_nn hW_pos hW_hi
      exact h1.trans (by dsimp only [ρ, matroidRank]; linarith)
    have hdiff : 0 ≤ (ρ : ℝ) - 2 * (G.card : ℝ) * (g : ℝ) := by
      have h : 2 * (G.card : ℝ) * (g : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hg_q
      linarith
    have hc_nn : (0 : ℚ) ≤ 1 / W_hi := div_nonneg zero_le_one hWhi_pos.le
    have hrhs_nn : (0 : ℚ) ≤ ((ρ : ℚ) - 2 * (G.card : ℚ) * g) ^ 2 := sq_nonneg _
    have hquad_ok : 4 * (r : ℝ) ^ 2 * ((∑ i ∈ G, q i) * ((ρ : ℝ) - ((1 / W_hi : ℚ) : ℝ) * WG)) ≤
        ((ρ : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by
      have hcast_rhs : ((((ρ : ℚ) - 2 * (G.card : ℚ) * g) ^ 2 : ℚ) : ℝ) =
          ((ρ : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by push_cast; rfl
      rw [← hcast_rhs]
      by_cases hk0G : k₀ ∈ G
      · have hWG_ge_half : ((max wgMin (1 / 2) : ℚ) : ℝ) ≤ WG := by
          rw [Rat.cast_max]; refine max_le hWG_ge_min ?_
          have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0G
          rw [hk₀, rppWQuartic_one] at h1; push_cast; exact h1
        simpa [q, WG] using checkTangQuadPairQ_sound hu hk₀ (fun _ => hk0G) hc_nn hrhs_nn
          hWG_ge_half hWG_le_max hchk_hasK0
      · have hWG_le_sub : WG ≤ ((min wgMax (W_hi - 1 / 2) : ℚ) : ℝ) := by
          rw [Rat.cast_min]; refine le_min hWG_le_max ?_
          have hsub : insert k₀ G ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
          rw [Finset.sum_insert hk0G, hk₀, rppWQuartic_one] at hle
          have hW_hi' : ∑ i : Fin n, rppWQuartic (u i) ≤ (W_hi : ℝ) := hW_hi
          push_cast; linarith
        simpa [q, WG] using checkTangQuadPairQ_sound hu hk₀ (fun h => by cases h) hc_nn hrhs_nn
          hWG_ge_min hWG_le_sub hchk_noK0
    have hprod_le : 4 * (r : ℝ) ^ 2 * ((∑ k ∈ G, q k) * (∑ k ∈ G, leverageScore q hq_pos L k)) ≤
        ((ρ : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by
      have h1 : (∑ k ∈ G, q k) * (∑ k ∈ G, leverageScore q hq_pos L k) ≤
          (∑ k ∈ G, q k) * ((ρ : ℝ) - ((1 / W_hi : ℚ) : ℝ) * WG) :=
        mul_le_mul_of_nonneg_left hh_sub (Finset.sum_nonneg fun k _ => (hq_pos k).le)
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hquad_ok
    exact margin_sum_le_of_prod_sq (fun k _ => (hq_pos k).le)
      (fun k _ => leverageScore_nonneg q hq_pos L k) (by exact_mod_cast hr0) hdiff hprod_le

def checkColoopLambdaTangCellQ (n j s : ℕ) (g r W_hi : ℚ) (caseA : Bool) (cell : ColoopWfCell) : Bool :=
  let kF := n - s
  let wCap : ℚ := if caseA then max 0 (min (1 / 2) (W_hi - cell.wfLo)) else 1 / 2
  let alpha : ℚ := coloopAlphaQ cell.lam cell.wfLo W_hi
  let okColoop : Bool :=
    if !caseA then
      decide (r ^ 2 * 2 ≤ (1 / 2 - g) ^ 2 ∧ r ^ 2 * 2 * (1 + (1 / 2) * alpha) ≤ (1 / 2 - g) ^ 2)
    else
      quarticTangents.any fun (A, B) =>
        let qCap := min 2 (A + B * wCap)
        decide (r ^ 2 * qCap ≤ (1 / 2 - g) ^ 2 ∧ r ^ 2 * qCap * (1 + wCap * alpha) ≤ (1 / 2 - g) ^ 2)
  let hF : ℚ := ((j - s : ℕ) : ℚ) + (1 - cell.lam) ^ 2 * max 0 (1 - cell.wfLo / W_hi)
  let okEdge : Bool :=
    decide (2 * (kF : ℚ) * g ≤ ((j - s + 1 : ℕ) : ℚ)) &&
    checkTangEdgeQ caseA kF r cell.wfHi hF ((((j - s + 1 : ℕ) : ℚ) - 2 * (kF : ℚ) * g) ^ 2)
  let cSlope : ℚ := (1 - (1 - cell.lam) ^ 2) / cell.wfHi + (1 - cell.lam) ^ 2 / W_hi
  let okInter : Bool :=
    (List.range (j - s + 1 - 2)).all fun dr =>
      let ρ := 2 + dr
      let kMax := min (kF - 1) (n + ρ - (j + 2))
      (List.range kMax).all fun dk =>
        let k := dk + 1
        if k + j + 2 ≤ n + ρ then
          let whMin := max 0 (cell.wfLo - ((kF - k : ℕ) : ℚ) / 2)
          let whMax := min ((k : ℚ) / 2) cell.wfHi
          if whMax < whMin then true
          else
            let rhsSq := ((ρ : ℚ) - 2 * (k : ℚ) * g) ^ 2
            decide (2 * (k : ℚ) * g ≤ (ρ : ℚ)) &&
            if !caseA then
              checkTangQuadPairQ false k r (ρ : ℚ) cSlope whMin whMax rhsSq
            else
              checkTangQuadPairQ false k r (ρ : ℚ) cSlope whMin (min whMax (cell.wfHi - 1 / 2)) rhsSq &&
              checkTangQuadPairQ true k r (ρ : ℚ) cSlope (max whMin (1 / 2)) whMax rhsSq
        else true
  decide (0 ≤ cell.wfLo ∧ cell.wfLo ≤ cell.wfHi ∧ 0 < cell.wfHi ∧
    0 ≤ cell.lam ∧ cell.lam ≤ 1 ∧ (cell.lam = 0 ∨ 0 < cell.wfLo)) &&
  okColoop && okEdge && okInter

def checkColoopLambdaTangRowQ (n j s : ℕ) (g r W_lo W_hi wfFloor : ℚ)
    (cellsA cellsB : List ColoopWfCell) : Bool :=
  let kF := n - s
  let wfMinA := max (max (1 / 2) wfFloor) (W_lo - (s : ℚ) / 2)
  let wfMaxA := min ((kF : ℚ) / 2) W_hi
  let wfMinB := max wfFloor (W_lo - (s : ℚ) / 2)
  let wfMaxB := min ((kF : ℚ) / 2) (W_hi - 1 / 2)
  decide (1 ≤ s ∧ s < j ∧ j ≤ n - 2 ∧ 0 ≤ g ∧ 2 * g ≤ 1 ∧ 0 ≤ r ∧ 0 < W_lo ∧ W_lo ≤ W_hi) &&
  checkCellsCoverQ wfMinA wfMaxA cellsA &&
  cellsA.all (checkColoopLambdaTangCellQ n j s g r W_hi true) &&
  checkCellsCoverQ wfMinB wfMaxB cellsB &&
  cellsB.all (checkColoopLambdaTangCellQ n j s g r W_hi false)

theorem checkColoopLambdaTangCellQ_sound {n j : ℕ}
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    (V : Submodule ℝ (Fin n → ℝ)) (huV : u ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hS1 : 1 ≤ (coloopSet V).card) (hSj : (coloopSet V).card < j) (hjn : j ≤ n - 2)
    {caseA : Bool} (hcaseA : (k₀ ∈ (coloopSet V)ᶜ) ↔ caseA = true)
    {g r W_hi : ℚ} (hg0 : 0 ≤ g) (hg2 : 2 * g ≤ 1) (hr0 : 0 ≤ r) (hWhi_pos : 0 < W_hi)
    {cell : ColoopWfCell}
    (hWF_lo : (cell.wfLo : ℝ) ≤ subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V)ᶜ)
    (hWF_hi : subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V)ᶜ ≤ (cell.wfHi : ℝ))
    (hW_hi : wNormSq (fun i => speedWeightQuartic (u i)) u ≤ (W_hi : ℝ))
    (hchk : checkColoopLambdaTangCellQ n j (coloopSet V).card g r W_hi caseA cell = true) :
    let S := coloopSet V
    let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeightQuartic_pos (u i)
    ((0 : ℝ) ≤ (cell.lam : ℝ) ∧ (cell.lam : ℝ) ≤ 1) ∧
    (∀ i ∈ S,
      (r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) i) ≤ 1 / 2 - (g : ℝ)) ∧
    (∀ H : Finset (Fin n), H ⊆ Sᶜ → 2 ≤ matroidRank V H →
      ∑ k ∈ H, (2 * (g : ℝ) +
        2 * (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k)) ≤
          (matroidRank V H : ℝ)) := by
  intro S q hq
  change 1 ≤ S.card at hS1
  change S.card < j at hSj
  have hS_col : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V := fun i hi => mem_coloopSet.mp hi
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hF_ne : Sᶜ.Nonempty := by rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega
  have hu_pos : ∀ i, 0 < u i := fun i => (hu i).1
  have hWF_pos : 0 < subsetWeight q u Sᶜ := subsetWeight_pos hq hu_pos hF_ne
  have hWS_pos : 0 < subsetWeight q u S := subsetWeight_pos hq hu_pos hS_ne
  have hW_eq : wNormSq q u = subsetWeight q u Sᶜ + subsetWeight q u S := by
    have h := wNormSq_eq_subsetWeight_add_compl q u S; linarith
  have hW_pos : 0 < wNormSq q u := by linarith
  have hcoord_eq : ∀ i, coordWeight q u i = rppWQuartic (u i) := fun i => by
    unfold coordWeight rppWQuartic; ring
  have hsubW_eq : ∀ A : Finset (Fin n), subsetWeight q u A = ∑ i ∈ A, rppWQuartic (u i) := fun A => by
    unfold subsetWeight; exact Finset.sum_congr rfl fun i _ => hcoord_eq i
  unfold checkColoopLambdaTangCellQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨hwfLo0, hwf_le, hwfHi_pos, hlam0, hlam1, hlam_wf⟩, hcol_ok⟩, ⟨hedge_g, hedge_ok⟩⟩, hinter⟩
  have hlam0R : (0 : ℝ) ≤ (cell.lam : ℝ) := by exact_mod_cast hlam0
  have hlam1R : (cell.lam : ℝ) ≤ 1 := by exact_mod_cast hlam1
  have hcoloop : ∀ i ∈ S,
      (r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) i) ≤ 1 / 2 - (g : ℝ) := by
    intro i hi
    have hlev_i := shiftedLeverage_mem_coloop q hq V huV S hS_col hWF_pos hWS_pos (cell.lam : ℝ) hi
    set wCap : ℚ := if caseA then max 0 (min (1 / 2) (W_hi - cell.wfLo)) else 1 / 2
    have hwi_le_wCap : coordWeight q u i ≤ (wCap : ℝ) := by
      have hwi_max : coordWeight q u i ≤ (1 / 2 : ℝ) := by
        rw [hcoord_eq i]; exact (rppWQuartic_bounds (hu i).1.le (hu i).2).2
      cases caseA with
      | false => simpa [wCap] using hwi_max
      | true =>
        simp only [wCap, ↓reduceIte, Rat.cast_max, Rat.cast_zero, Rat.cast_min, Rat.cast_sub]
        refine le_max_of_le_right (le_min (by simpa using hwi_max) ?_)
        have hwi_le_WS : coordWeight q u i ≤ subsetWeight q u S :=
          Finset.single_le_sum (fun j _ => coordWeight_nonneg hq u j) hi
        linarith
    have hlam_wfR : (cell.lam : ℝ) = 0 ∨ 0 < (cell.wfLo : ℝ) := by
      rcases hlam_wf with h0 | hpos
      · left; exact_mod_cast h0
      · right; exact_mod_cast hpos
    have halpha_cast :
        ((coloopAlphaQ cell.lam cell.wfLo W_hi : ℚ) : ℝ) =
          if (cell.lam : ℝ) = 0 then -(1 / (W_hi : ℝ))
          else (cell.lam : ℝ) ^ 2 / (cell.wfLo : ℝ) - (1 - (cell.lam : ℝ)) ^ 2 / (W_hi : ℝ) := by
      unfold coloopAlphaQ
      by_cases h0 : cell.lam = 0
      · simp [h0]
      · have h0R : (cell.lam : ℝ) ≠ 0 := by exact_mod_cast h0
        simp [h0, h0R]
    have hex_qCap : ∃ qCap : ℚ, q i ≤ (qCap : ℝ) ∧
        (r : ℝ) ^ 2 * (qCap : ℝ) ≤ (1 / 2 - (g : ℝ)) ^ 2 ∧
        (r : ℝ) ^ 2 * (qCap : ℝ) * (1 + (wCap : ℝ) * ((coloopAlphaQ cell.lam cell.wfLo W_hi : ℚ) : ℝ)) ≤
          (1 / 2 - (g : ℝ)) ^ 2 := by
      cases caseA with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hcol_ok
        refine ⟨2, by simpa [q] using speedWeightQuartic_le_qMax (hu i).2, ?_, ?_⟩
        · have h := Rat.cast_le (K := ℝ).mpr hcol_ok.1; push_cast at h; exact h
        · have h := Rat.cast_le (K := ℝ).mpr hcol_ok.2; push_cast at h; simpa [wCap] using h
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, decide_eq_true_eq] at hcol_ok
        rcases hcol_ok with ⟨⟨A0, B0⟩, hab_mem, hbase, hcap⟩
        have htan := speedWeightQuartic_le_tangent_ab hab_mem (hu i).1.le
        set qC : ℚ := min 2 (A0 + B0 * wCap)
        refine ⟨qC, ?_, ?_, ?_⟩
        · dsimp [qC]; rw [Rat.cast_min]; refine le_min (by simpa [q] using speedWeightQuartic_le_qMax (hu i).2) ?_
          push_cast
          have h1 : rppWQuartic (u i) ≤ (wCap : ℝ) := hcoord_eq i ▸ hwi_le_wCap
          have h2 : (B0 : ℝ) * rppWQuartic (u i) ≤ (B0 : ℝ) * (wCap : ℝ) :=
            mul_le_mul_of_nonneg_left h1 htan.2.1.le
          linarith [htan.2.2]
        · have h : ((r ^ 2 * qC : ℚ) : ℝ) ≤ (((1 / 2 - g) ^ 2 : ℚ) : ℝ) := Rat.cast_le (K := ℝ).mpr hbase
          simpa [Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
        · have h : ((r ^ 2 * qC * (1 + wCap * coloopAlphaQ cell.lam cell.wfLo W_hi) : ℚ) : ℝ) ≤
              (((1 / 2 - g) ^ 2 : ℚ) : ℝ) := Rat.cast_le (K := ℝ).mpr hcap
          simpa [Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
    rcases hex_qCap with ⟨qCap, hqi_le, hbaseR, hcapR⟩
    rw [halpha_cast] at hcapR
    have hmono := coloop_leverage_mono_bound (hq i) hqi_le (coordWeight_nonneg hq u i)
      hwi_le_wCap hW_pos hW_hi hWF_pos hWF_lo hlam_wfR hbaseR hcapR
    rw [← hlev_i] at hmono
    have hsq_le : ((r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) i)) ^ 2 ≤
        (1 / 2 - (g : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq i).le (shiftedLeverage_nonneg q hq V u Sᶜ _ i))]; linarith
    have hrhs_nn : 0 ≤ 1 / 2 - (g : ℝ) := by
      have hg2R : 2 * (g : ℝ) ≤ 1 := by exact_mod_cast hg2
      linarith
    have hlhs_nn : 0 ≤ (r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) i) :=
      mul_nonneg (by exact_mod_cast hr0) (Real.sqrt_nonneg _)
    nlinarith
  have hedge : ∑ k ∈ Sᶜ, (2 * (g : ℝ) +
      2 * (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k)) ≤
        ((j - S.card + 1 : ℕ) : ℝ) := by
    have hF_card : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hhF_eq := sum_shiftedLeverage_compl_eq q hq V huV S hS_col hWF_pos hWS_pos hV_dim hSj.le (cell.lam : ℝ)
    set hFQ : ℚ := ((j - S.card : ℕ) : ℚ) + (1 - cell.lam) ^ 2 * max 0 (1 - cell.wfLo / W_hi)
    have hhFQ_nn : (0 : ℚ) ≤ hFQ := by dsimp [hFQ]; positivity
    have hhF_le : ∑ k ∈ Sᶜ, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k ≤ (hFQ : ℝ) := by
      rw [hhF_eq]; dsimp [hFQ]; push_cast
      have hwfLoR : (0 : ℝ) ≤ (cell.wfLo : ℝ) := by exact_mod_cast hwfLo0
      have hWhiR : (0 : ℝ) < (W_hi : ℝ) := by exact_mod_cast hWhi_pos
      have homw_le : 1 - subsetWeight q u Sᶜ / wNormSq q u ≤ ((max 0 (1 - cell.wfLo / W_hi) : ℚ) : ℝ) := by
        rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_one, Rat.cast_div]
        refine le_max_of_le_right ?_
        have hdiv : (cell.wfLo : ℝ) / (W_hi : ℝ) ≤ subsetWeight q u Sᶜ / wNormSq q u :=
          (div_le_div_of_nonneg_left hwfLoR hW_pos hW_hi).trans (div_le_div_of_nonneg_right hWF_lo hW_pos.le)
        linarith
      have hmul := mul_le_mul_of_nonneg_left homw_le (sq_nonneg (1 - (cell.lam : ℝ)))
      push_cast at hmul; linarith
    have hedge_sq := checkTangEdgeQ_sound hu hk₀ hF_ne (fun h => hcaseA.mpr h) hhFQ_nn
      (hsubW_eq Sᶜ ▸ hWF_hi) (by simpa [hF_card] using hedge_ok)
    have hdiff : 0 ≤ ((j - S.card + 1 : ℕ) : ℝ) - 2 * (Sᶜ.card : ℝ) * (g : ℝ) := by
      rw [hF_card]
      have h : 2 * ((n - S.card : ℕ) : ℝ) * (g : ℝ) ≤ ((j - S.card + 1 : ℕ) : ℝ) := by exact_mod_cast hedge_g
      linarith
    have hprod_le : 4 * (r : ℝ) ^ 2 * ((∑ k ∈ Sᶜ, q k) * (∑ k ∈ Sᶜ, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k)) ≤
        (((j - S.card + 1 : ℕ) : ℝ) - 2 * (Sᶜ.card : ℝ) * (g : ℝ)) ^ 2 := by
      have h1 : (∑ k ∈ Sᶜ, q k) * (∑ k ∈ Sᶜ, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k) ≤
          (∑ k ∈ Sᶜ, q k) * (hFQ : ℝ) :=
        mul_le_mul_of_nonneg_left hhF_le (Finset.sum_nonneg fun k _ => (hq k).le)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * (r : ℝ) ^ 2 by positivity)
      rw [hF_card]
      have h3 : 4 * (r : ℝ) ^ 2 * ((∑ k ∈ Sᶜ, q k) * (hFQ : ℝ)) ≤
          (((j - S.card + 1 : ℕ) : ℝ) - 2 * ((n - S.card : ℕ) : ℝ) * (g : ℝ)) ^ 2 := by
        push_cast at hedge_sq ⊢; linarith
      exact h2.trans h3
    exact margin_sum_le_of_prod_sq (fun k _ => (hq k).le)
      (fun k _ => shiftedLeverage_nonneg q hq V u Sᶜ (cell.lam : ℝ) k) (by exact_mod_cast hr0) hdiff hprod_le
  refine ⟨⟨hlam0R, hlam1R⟩, hcoloop, ?_⟩
  intro H hHF hH_rk_ge
  have hcr := matroidRank_compl_coloops V
  have hcompl_rk : matroidRank V Sᶜ = j - S.card + 1 := by dsimp only [S] at *; rw [hV_dim] at hcr; omega
  have hH_rk_le : matroidRank V H ≤ j - S.card + 1 := hcompl_rk ▸ matroidRank_mono V hHF
  rcases eq_or_lt_of_le hH_rk_le with hH_eq | hH_lt
  · rw [hH_eq]
    have hterm_nn : ∀ k ∈ Sᶜ, 0 ≤ 2 * (g : ℝ) +
        2 * (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k) := by
      intro k _
      have hgR : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg0
      have hrR : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
      positivity
    exact (Finset.sum_le_sum_of_subset_of_nonneg hHF fun k hk _ => hterm_nn k hk).trans hedge
  · by_cases hH_emp : H = ∅
    · simp [hH_emp]
    · have hH_ne : H.Nonempty := Finset.ne_empty_iff_nonempty.mp hH_emp
      have ht7 := subspace_proper_flat_card_le V hV_dim rfl hSj.le hHF rfl hH_lt
      have hF_card : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
      set ρ := matroidRank V H
      have hdr_lt : ρ - 2 < j - S.card + 1 - 2 := by omega
      have hdk_lt : H.card - 1 < min (n - S.card - 1) (n + (2 + (ρ - 2)) - (j + 2)) := by
        have := hH_ne.card_pos; omega
      have hpair := hinter (ρ - 2) hdr_lt (H.card - 1) hdk_lt
      have hρ_eq : 2 + (ρ - 2) = ρ := by omega
      have hk_eq : H.card - 1 + 1 = H.card := Nat.sub_add_cancel hH_ne.card_pos
      have hcond : H.card + j + 2 ≤ n + ρ := by omega
      rw [hρ_eq, hk_eq] at hpair
      simp only [hcond, ↓reduceIte] at hpair
      set WH : ℝ := ∑ i ∈ H, rppWQuartic (u i)
      set whMin : ℚ := max 0 (cell.wfLo - ((n - S.card - H.card : ℕ) : ℚ) / 2)
      set whMax : ℚ := min ((H.card : ℚ) / 2) cell.wfHi
      have hWH_eq : subsetWeight q u H = WH := hsubW_eq H
      have hWH_nn : 0 ≤ WH := Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
      have hWH_ge_min : (whMin : ℝ) ≤ WH := by
        dsimp [whMin]; rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast]
        refine max_le hWH_nn ?_
        have hcompl_card : (Sᶜ \ H).card = n - S.card - H.card := by rw [Finset.card_sdiff_of_subset hHF, hF_card]
        have hdiff_le : subsetWeight q u (Sᶜ \ H) ≤ ((n - S.card - H.card : ℕ) : ℝ) / 2 := by
          rw [hsubW_eq]
          calc ∑ i ∈ Sᶜ \ H, rppWQuartic (u i)
              ≤ ∑ _i ∈ Sᶜ \ H, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
            _ = ((n - S.card - H.card : ℕ) : ℝ) / 2 := by simp [hcompl_card, div_eq_mul_inv]
        have hsplit : subsetWeight q u H + subsetWeight q u (Sᶜ \ H) = subsetWeight q u Sᶜ := by
          unfold subsetWeight; rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hHF]
        push_cast; linarith [hWF_lo, hWH_eq]
      have hWH_le_max : WH ≤ (whMax : ℝ) := by
        dsimp [whMax]; rw [Rat.cast_min, Rat.cast_div, Rat.cast_natCast]
        refine le_min ?_ (hWH_eq ▸ (subsetWeight_mono hq u hHF).trans hWF_hi)
        calc WH ≤ ∑ _i ∈ H, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = (H.card : ℝ) / 2 := by simp [div_eq_mul_inv]
          _ = (H.card : ℝ) / ((2 : ℚ) : ℝ) := by norm_num
      have hmin_le_max : whMin ≤ whMax := by exact_mod_cast (hWH_ge_min.trans hWH_le_max)
      have hnot_lt : ¬ whMax < whMin := not_lt.mpr hmin_le_max
      change (if whMax < whMin then true else _) = true at hpair
      simp only [hnot_lt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpair
      rcases hpair with ⟨hg_q, hquad_pair⟩
      set cSlope : ℚ := (1 - (1 - cell.lam) ^ 2) / cell.wfHi + (1 - cell.lam) ^ 2 / W_hi
      have h1ml2_le1 : (1 - cell.lam) ^ 2 ≤ 1 := by nlinarith
      have hcSlope_nn : (0 : ℚ) ≤ cSlope :=
        add_nonneg (div_nonneg (sub_nonneg.mpr h1ml2_le1) hwfHi_pos.le) (div_nonneg (sq_nonneg _) hWhi_pos.le)
      have hh_sub : ∑ k ∈ H, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k ≤ (ρ : ℝ) - (cSlope : ℝ) * WH := by
        have h32 := (sum_shiftedLeverage_subset_le q hq V huV S hS_col hWF_pos hWS_pos hV_dim hSj.le (cell.lam : ℝ) hHF).2
        have hmin_le : min ((ρ : ℝ) - subsetWeight q u H / subsetWeight q u Sᶜ) ((j - S.card : ℕ) : ℝ) ≤
            (ρ : ℝ) - subsetWeight q u H / subsetWeight q u Sᶜ := min_le_left _ _
        have hrew : ((ρ : ℝ) - WH / subsetWeight q u Sᶜ) +
            (1 - (cell.lam : ℝ)) ^ 2 * (WH / subsetWeight q u Sᶜ) * (1 - subsetWeight q u Sᶜ / wNormSq q u) =
            (ρ : ℝ) - ((1 - (1 - (cell.lam : ℝ)) ^ 2) / subsetWeight q u Sᶜ +
              (1 - (cell.lam : ℝ)) ^ 2 / wNormSq q u) * WH := by
          field_simp [hWF_pos.ne', hW_pos.ne']; ring
        have hc_le : (cSlope : ℝ) ≤ (1 - (1 - (cell.lam : ℝ)) ^ 2) / subsetWeight q u Sᶜ +
            (1 - (cell.lam : ℝ)) ^ 2 / wNormSq q u := by
          dsimp [cSlope]; push_cast
          have h1 : (1 - (1 - (cell.lam : ℝ)) ^ 2) / (cell.wfHi : ℝ) ≤
              (1 - (1 - (cell.lam : ℝ)) ^ 2) / subsetWeight q u Sᶜ :=
            div_le_div_of_nonneg_left (by nlinarith) hWF_pos hWF_hi
          have h2 : (1 - (cell.lam : ℝ)) ^ 2 / (W_hi : ℝ) ≤ (1 - (cell.lam : ℝ)) ^ 2 / wNormSq q u :=
            div_le_div_of_nonneg_left (sq_nonneg _) hW_pos hW_hi
          linarith
        have hmul := mul_le_mul_of_nonneg_right hc_le hWH_nn
        rw [hWH_eq] at hmin_le h32
        linarith
      have hdiff : 0 ≤ (ρ : ℝ) - 2 * (H.card : ℝ) * (g : ℝ) := by
        have h : 2 * (H.card : ℝ) * (g : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hg_q
        linarith
      have hrhs_nn : (0 : ℚ) ≤ ((ρ : ℚ) - 2 * (H.card : ℚ) * g) ^ 2 := sq_nonneg _
      have hquad_ok : 4 * (r : ℝ) ^ 2 * ((∑ i ∈ H, q i) * ((ρ : ℝ) - (cSlope : ℝ) * WH)) ≤
          ((ρ : ℝ) - 2 * (H.card : ℝ) * (g : ℝ)) ^ 2 := by
        have hcast_rhs : ((((ρ : ℚ) - 2 * (H.card : ℚ) * g) ^ 2 : ℚ) : ℝ) =
            ((ρ : ℝ) - 2 * (H.card : ℝ) * (g : ℝ)) ^ 2 := by push_cast; rfl
        rw [← hcast_rhs]
        cases caseA with
        | false =>
          simp only [Bool.not_false, ↓reduceIte] at hquad_pair
          simpa [q, WH] using checkTangQuadPairQ_sound hu hk₀ (fun h => by cases h) hcSlope_nn hrhs_nn
            hWH_ge_min hWH_le_max hquad_pair
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hquad_pair
          by_cases hk0H : k₀ ∈ H
          · have hWH_ge_half : ((max whMin (1 / 2) : ℚ) : ℝ) ≤ WH := by
              rw [Rat.cast_max]; refine max_le hWH_ge_min ?_
              have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0H
              rw [hk₀, rppWQuartic_one] at h1; push_cast; exact h1
            simpa [q, WH] using checkTangQuadPairQ_sound hu hk₀ (fun _ => hk0H) hcSlope_nn hrhs_nn
              hWH_ge_half hWH_le_max hquad_pair.2
          · have hWH_le_sub : WH ≤ ((min whMax (cell.wfHi - 1 / 2) : ℚ) : ℝ) := by
              rw [Rat.cast_min]; refine le_min hWH_le_max ?_
              have hk0F : k₀ ∈ Sᶜ := hcaseA.mpr rfl
              have hsub : insert k₀ H ⊆ Sᶜ := Finset.insert_subset_iff.mpr ⟨hk0F, hHF⟩
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
              rw [Finset.sum_insert hk0H, hk₀, rppWQuartic_one, ← hsubW_eq Sᶜ] at hle
              push_cast; linarith [hWF_hi]
            simpa [q, WH] using checkTangQuadPairQ_sound hu hk₀ (fun h => by cases h) hcSlope_nn hrhs_nn
              hWH_ge_min hWH_le_sub hquad_pair.1
      have hprod_le : 4 * (r : ℝ) ^ 2 * ((∑ k ∈ H, q k) * (∑ k ∈ H, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k)) ≤
          ((ρ : ℝ) - 2 * (H.card : ℝ) * (g : ℝ)) ^ 2 := by
        have h1 : (∑ k ∈ H, q k) * (∑ k ∈ H, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k) ≤
            (∑ k ∈ H, q k) * ((ρ : ℝ) - (cSlope : ℝ) * WH) :=
          mul_le_mul_of_nonneg_left hh_sub (Finset.sum_nonneg fun k _ => (hq k).le)
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hquad_ok
      exact margin_sum_le_of_prod_sq (fun k _ => (hq k).le)
        (fun k _ => shiftedLeverage_nonneg q hq V u Sᶜ (cell.lam : ℝ) k) (by exact_mod_cast hr0) hdiff hprod_le

def checkRppColoopTangLevelQ (n j sCutMax : ℕ) (r W_lo W_hi wfCut : ℚ)
    (cert : ColoopQuarticLevelCert) : Bool :=
  let g : ℚ := 1 / ((n : ℚ) + 1)
  decide (0 ≤ r ∧ 2 * r ^ 2 ≤ (1 / 2 - g) ^ 2 ∧ j - 1 ≤ cert.coloopRows.length) &&
  checkRppS0TangQ n j g r W_lo W_hi &&
  (List.range (j - 1)).all fun idx =>
    let s := idx + 1
    let row := cert.coloopRows.getD idx ([], [])
    let wfFloor := if s ≤ sCutMax then wfCut else 0
    checkColoopLambdaTangRowQ n j s g r W_lo W_hi wfFloor row.1 row.2

theorem rpp_closure_of_checkRppColoopTangLevelQ {n j sCutMax : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ
      (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    {r W_lo W_hi wfCut : ℚ} {R : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ (r : ℝ))
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hTail_lb : ∀ F : Finset (Fin n), n - sCutMax ≤ F.card →
      (wfCut : ℝ) ≤ ∑ i ∈ F, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq (fun k => speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)))
        (wProjOff (fun k => speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)))
          (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2)
    {cert : ColoopQuarticLevelCert}
    (hchk : checkRppColoopTangLevelQ n j sCutMax r W_lo W_hi wfCut cert = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧
      2 ≤ C.card ∧ C.card ≤ n - j ∧
      matroidRank V C = 1 ∧
      ¬ (Real.sqrt 2 * (r : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  unfold checkRppColoopTangLevelQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨hr0, hQ2, _⟩, hs0_chk⟩, hrows_chk⟩
  have hn1 : 1 ≤ n := by omega
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  have huV : u ∈ V := by
    have h : u = M_v⁻¹ • (fun k => (v k : ℝ)) := by ext k; simp [u, div_eq_inv_mul]
    rw [h]; exact V.smul_mem _ hvV
  have hQ_col : Real.sqrt 2 * (r : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
    have hsq : (Real.sqrt 2 * (r : ℝ)) ^ 2 ≤ (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have h := Rat.cast_le (K := ℝ).mpr hQ2; push_cast at h; exact h
    have hlhs_nn : 0 ≤ Real.sqrt 2 * (r : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hr0)
    have hrhs_nn : 0 ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
      have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    nlinarith [sq_nonneg (Real.sqrt 2 * (r : ℝ) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  have hq_max : ∀ k : Fin n, speedWeightQuartic (u k) ≤ 2 := fun k => speedWeightQuartic_le_qMax (hu k).2
  refine rpp_closure_of_coloopLambda hj1 hjn hprev hv (fun k => speedWeightQuartic (u k))
    (fun _ => speedWeightQuartic_pos _) (Q_max := 2) hq_max
    B_int V hV_intSpan hV_dim hvV hR0 hRR hQ_col hround ?_
  intro hS_lt_j
  have hshift_smul : ∀ (lam : ℝ) (k : Fin n),
      shiftedLeverage (fun i => speedWeightQuartic (u i)) (fun _ => speedWeightQuartic_pos _)
        V (fun i => (v i : ℝ)) (coloopSet V)ᶜ lam k =
      shiftedLeverage (fun i => speedWeightQuartic (u i)) (fun _ => speedWeightQuartic_pos _)
        V u (coloopSet V)ᶜ lam k := fun lam k => by
    have hv_eq : (fun i => (v i : ℝ)) = M_v • u := by ext i; simp [u, mul_div_cancel₀ _ hMv_pos.ne']
    rw [hv_eq]
    exact shiftedLeverage_smul _ _ V u (coloopSet V)ᶜ lam hMv_pos.ne' k
  by_cases hS0 : (coloopSet V).card = 0
  · have hS_emp : coloopSet V = ∅ := Finset.card_eq_zero.mp hS0
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ => rfl, fun i hi => (hS_emp ▸ hi |> Finset.notMem_empty i).elim, ?_⟩
    intro G _ hG2
    have hs0 := checkRppS0TangQ_sound hv.1 k₀ hmax V hvV hV_dim hS_emp hW_lo hW_hi hs0_chk G hG2
    have hlev0 : ∀ k : Fin n,
        shiftedLeverage (fun i => speedWeightQuartic (u i)) (fun _ => speedWeightQuartic_pos _)
          V (fun i => (v i : ℝ)) (coloopSet V)ᶜ 0 k =
        leverageScore (fun i => speedWeightQuartic (u i)) (fun _ => speedWeightQuartic_pos _)
          (V ⊓ wOrthogonal (fun i => speedWeightQuartic (u i)) (fun i => (v i : ℝ))) k := fun k => by
      rw [shiftedLeverage_zero]
    simp_rw [hlev0]
    have hg_cast : ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; rfl
    simpa [u, M_v, hg_cast] using hs0
  · have hS1 : 1 ≤ (coloopSet V).card := Nat.pos_of_ne_zero hS0
    set s := (coloopSet V).card
    have hrow := hrows_chk (s - 1) (by omega)
    have hs_eq : s - 1 + 1 = s := Nat.sub_add_cancel hS1
    rw [hs_eq] at hrow
    set row := cert.coloopRows.getD (s - 1) ([], [])
    set wfFloor : ℚ := if s ≤ sCutMax then wfCut else 0
    unfold checkColoopLambdaTangRowQ at hrow
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrow
    rcases hrow with ⟨⟨⟨⟨⟨_, _, _, hg0, hg2, _, hWlo_pos, hWlo_hi⟩, hcovA⟩, hallA⟩, hcovB⟩, hallB⟩
    have hWhi_pos : (0 : ℚ) < W_hi := lt_of_lt_of_le hWlo_pos hWlo_hi
    have hWF_eq : subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V)ᶜ =
        ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
      unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
    have hW_eq_tot : wNormSq (fun i => speedWeightQuartic (u i)) u = totalWQuartic u := by
      unfold wNormSq wInner totalWQuartic rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
    have hF_card : (coloopSet V)ᶜ.card = n - s := by rw [Finset.card_compl, Fintype.card_fin]
    have hWF_ge_floor : (wfFloor : ℝ) ≤ subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V)ᶜ := by
      rw [hWF_eq]; dsimp [wfFloor]
      split_ifs with hs_cut
      · exact hTail_lb (coloopSet V)ᶜ (by rw [hF_card]; omega)
      · push_cast; exact Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
    have hWS_le : subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V) ≤ (s : ℝ) / 2 := by
      unfold subsetWeight coordWeight
      calc ∑ i ∈ coloopSet V, (u i) ^ 2 / speedWeightQuartic (u i)
          ≤ ∑ _i ∈ coloopSet V, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => by
            simpa [rppWQuartic] using (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = (s : ℝ) / 2 := by simp [s, div_eq_mul_inv]
    have hWF_ge_W : (W_lo : ℝ) - (s : ℝ) / 2 ≤ subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V)ᶜ := by
      have hsp := wNormSq_eq_subsetWeight_add_compl (fun i => speedWeightQuartic (u i)) u (coloopSet V)
      rw [hW_eq_tot] at hsp; linarith [hW_lo]
    have hWF_le_kF : subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V)ᶜ ≤ ((n - s : ℕ) : ℝ) / 2 := by
      rw [hWF_eq]
      calc ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i)
          ≤ ∑ _i ∈ (coloopSet V)ᶜ, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = ((n - s : ℕ) : ℝ) / 2 := by simp [hF_card, div_eq_mul_inv]
    have hWF_le_W : subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V)ᶜ ≤ (W_hi : ℝ) := by
      rw [hWF_eq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi
    have hg_cast : ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; rfl
    have hS_ne_emp : coloopSet V ≠ ∅ := fun hemp => by
      have : (coloopSet V).card = 0 := by rw [hemp]; rfl
      exact hS0 this
    by_cases hk0F : k₀ ∈ (coloopSet V)ᶜ
    · have hWF_ge_half : (1 / 2 : ℝ) ≤ subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V)ᶜ := by
        rw [hWF_eq]
        have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
        rw [hk₀, rppWQuartic_one] at h1; exact h1
      have hloA : ((max (max (1 / 2) wfFloor) (W_lo - (s : ℚ) / 2) : ℚ) : ℝ) ≤
          subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V)ᶜ := by
        rw [Rat.cast_max, Rat.cast_max]
        refine max_le (max_le (by push_cast; exact hWF_ge_half) hWF_ge_floor) ?_
        push_cast; exact hWF_ge_W
      have hhiA : subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V)ᶜ ≤
          ((min (((n - s : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
        rw [Rat.cast_min]; refine le_min (by push_cast; exact hWF_le_kF) hWF_le_W
      rcases exists_cell_of_checkCellsCoverQ hcovA hloA hhiA with ⟨cell, hcell_mem, hc_lo, hc_hi⟩
      have hres := checkColoopLambdaTangCellQ_sound hu hk₀ V huV hV_dim hS1 hS_lt_j hjn
        (caseA := true) (by simp [hk0F]) hg0 hg2 hr0 hWhi_pos hc_lo hc_hi (hW_eq_tot.symm ▸ hW_hi)
        (hallA cell hcell_mem)
      refine ⟨(cell.lam : ℝ), hres.1, fun hemp => (hS_ne_emp hemp).elim, ?_, ?_⟩
      · intro i hi; rw [hshift_smul]; simpa [hg_cast] using hres.2.1 i hi
      · intro G hGF hG2; simp_rw [hshift_smul]; simpa [hg_cast] using hres.2.2 G hGF hG2
    · have hk0S : k₀ ∈ coloopSet V := by simpa using hk0F
      have hWS_ge_half : (1 / 2 : ℝ) ≤ subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V) := by
        unfold subsetWeight coordWeight
        have h1 := Finset.single_le_sum (fun i _ => div_nonneg (sq_nonneg (u i)) (speedWeightQuartic_pos (u i)).le) hk0S
        simpa [hk₀, speedWeightQuartic_one] using h1
      have hWF_le_WhiSub : subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V)ᶜ ≤ (W_hi : ℝ) - 1 / 2 := by
        have hsp := wNormSq_eq_subsetWeight_add_compl (fun i => speedWeightQuartic (u i)) u (coloopSet V)
        rw [hW_eq_tot] at hsp; linarith [hW_hi]
      have hloB : ((max wfFloor (W_lo - (s : ℚ) / 2) : ℚ) : ℝ) ≤
          subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V)ᶜ := by
        rw [Rat.cast_max]; refine max_le hWF_ge_floor (by push_cast; exact hWF_ge_W)
      have hhiB : subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V)ᶜ ≤
          ((min (((n - s : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
        rw [Rat.cast_min]; refine le_min (by push_cast; exact hWF_le_kF) (by push_cast; exact hWF_le_WhiSub)
      rcases exists_cell_of_checkCellsCoverQ hcovB hloB hhiB with ⟨cell, hcell_mem, hc_lo, hc_hi⟩
      have hres := checkColoopLambdaTangCellQ_sound hu hk₀ V huV hV_dim hS1 hS_lt_j hjn
        (caseA := false) (by simp [hk0F]) hg0 hg2 hr0 hWhi_pos hc_lo hc_hi (hW_eq_tot.symm ▸ hW_hi)
        (hallB cell hcell_mem)
      refine ⟨(cell.lam : ℝ), hres.1, fun hemp => (hS_ne_emp hemp).elim, ?_, ?_⟩
      · intro i hi; rw [hshift_smul]; simpa [hg_cast] using hres.2.1 i hi
      · intro G hGF hG2; simp_rw [hshift_smul]; simpa [hg_cast] using hres.2.2 G hGF hG2

theorem exp_div_pow_le_max_endpoints {m : ℕ} {μ W_lo W_hi W : ℝ}
    (hlo_pos : 0 < W_lo) (hlo : W_lo ≤ W) (hhi : W ≤ W_hi) :
    Real.exp (μ * (W - 1 / 2)) / W ^ m ≤
      max (Real.exp (μ * (W_lo - 1 / 2)) / W_lo ^ m)
          (Real.exp (μ * (W_hi - 1 / 2)) / W_hi ^ m) := by
  have hW_pos : 0 < W := lt_of_lt_of_le hlo_pos hlo
  have hhi_pos : 0 < W_hi := lt_of_lt_of_le hW_pos hhi
  by_cases heq : W_lo = W_hi
  · have hW : W = W_lo := le_antisymm (hhi.trans heq.symm.le) hlo
    rw [hW]; exact le_max_left _ _
  · have hdiff : 0 < W_hi - W_lo := sub_pos.mpr (lt_of_le_of_ne (hlo.trans hhi) heq)
    set t : ℝ := (W - W_lo) / (W_hi - W_lo)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hdiff.le
    have ht1 : t ≤ 1 := (div_le_one hdiff).mpr (sub_le_sub_right hhi W_lo)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hcomb : (1 - t) * W_lo + t * W_hi = W := by
      dsimp [t]; field_simp [hdiff.ne']; ring
    have hlog1 : Real.log W_lo - Real.log W ≤ W_lo / W - 1 := by
      rw [← Real.log_div hlo_pos.ne' hW_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hlo_pos hW_pos)
    have hlog2 : Real.log W_hi - Real.log W ≤ W_hi / W - 1 := by
      rw [← Real.log_div hhi_pos.ne' hW_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hhi_pos hW_pos)
    have hlog : (1 - t) * Real.log W_lo + t * Real.log W_hi ≤ Real.log W := by
      have ha := mul_le_mul_of_nonneg_left hlog1 h1t
      have hb := mul_le_mul_of_nonneg_left hlog2 ht0
      have hsum : (1 - t) * (W_lo / W - 1) + t * (W_hi / W - 1) = 0 := by
        have h1 : (1 - t) * (W_lo / W - 1) + t * (W_hi / W - 1) =
            ((1 - t) * W_lo + t * W_hi) / W - 1 := by ring
        rw [h1, hcomb, div_self hW_pos.ne', sub_self]
      linarith
    set f : ℝ → ℝ := fun x => μ * (x - 1 / 2) - (m : ℝ) * Real.log x
    have hf_le : f W ≤ (1 - t) * f W_lo + t * f W_hi := by
      dsimp [f]
      have hlin : μ * (W - 1 / 2) = (1 - t) * (μ * (W_lo - 1 / 2)) + t * (μ * (W_hi - 1 / 2)) := by
        rw [← hcomb]; ring
      have hmlog : (m : ℝ) * ((1 - t) * Real.log W_lo + t * Real.log W_hi) ≤ (m : ℝ) * Real.log W :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)
      linarith
    have hmax : (1 - t) * f W_lo + t * f W_hi ≤ max (f W_lo) (f W_hi) := by
      calc (1 - t) * f W_lo + t * f W_hi
          ≤ (1 - t) * max (f W_lo) (f W_hi) + t * max (f W_lo) (f W_hi) := by
            gcongr; exact le_max_left _ _; exact le_max_right _ _
        _ = max (f W_lo) (f W_hi) := by ring
    have hexp_eq : ∀ x : ℝ, 0 < x → Real.exp (f x) = Real.exp (μ * (x - 1 / 2)) / x ^ m := by
      intro x hx
      dsimp [f]
      rw [Real.exp_sub, Real.exp_natCast_mul, Real.exp_log hx]
    rw [← hexp_eq W hW_pos, ← hexp_eq W_lo hlo_pos, ← hexp_eq W_hi hhi_pos]
    rcases le_total (f W_lo) (f W_hi) with h | h
    · rw [max_eq_right h] at hmax
      exact (Real.exp_le_exp.mpr (hf_le.trans hmax)).trans (le_max_right _ _)
    · rw [max_eq_left h] at hmax
      exact (Real.exp_le_exp.mpr (hf_le.trans hmax)).trans (le_max_left _ _)

def checkTailCutDirectW2Q (n r s kExp1 kExp2 : ℕ)
    (W_lo W_hi W_cut H_val μ1 μ2 eCap1 eCap2 : ℚ)
    (certIn1 : LagrangeMinCert) (certOut1 : LagrangeMoutCert)
    (certIn2 : LagrangeMinCert) (certOut2 : LagrangeMoutCert) : Bool :=
  decide (0 < n) && decide (1 ≤ r) && decide (r ≤ n) &&
  decide (1 ≤ s) && decide (s ≤ n) &&
  decide (0 < W_lo) && decide (W_lo ≤ W_hi) && decide (0 ≤ W_cut) &&
  decide (0 < H_val) && decide (0 ≤ μ1) && decide (0 ≤ μ2) &&
  decide (0 ≤ eCap1) && decide (0 ≤ eCap2) &&
  decide (certIn1.mu = μ1) && decide (certOut1.mu = μ1) &&
  decide (certIn2.mu = μ2) && decide (certOut2.mu = μ2) &&
  checkLagrangeMinCert certIn1 && checkLagrangeMoutCert n certOut1 &&
  checkLagrangeMinCert certIn2 && checkLagrangeMoutCert n certOut2 &&
  checkExpDivPowQ kExp1 n (μ1 * (W_lo - 1 / 2)) W_lo eCap1 &&
  checkExpDivPowQ kExp1 n (μ1 * (W_hi - 1 / 2)) W_hi eCap1 &&
  checkExpDivPowQ kExp2 1 (μ2 * W_cut) 1 eCap2 &&
  ([true, false]).all fun k0In =>
    let rr := if k0In then r - 1 else r
    let qk0 : ℚ := if k0In then 1 else (1 : ℚ) / (2 : ℚ) ^ n
    (List.range (rr + 1)).all fun t =>
      if t ≤ n - s ∧ rr - t ≤ s - 1 then
        decide (H_val ^ n * (eCap1 * eCap2 * qk0 *
          certIn1.bound ^ (rr - t) * certOut1.bound ^ (s - 1 - (rr - t)) *
          certIn2.bound ^ t * certOut2.bound ^ (n - s - t)) ≤ 1)
      else true

theorem direct_W_quartic_tailCut2_of_check {n r s kExp1 kExp2 : ℕ}
    {W_lo W_hi W_cut H_val μ1 μ2 eCap1 eCap2 : ℚ}
    {certIn1 : LagrangeMinCert} {certOut1 : LagrangeMoutCert}
    {certIn2 : LagrangeMinCert} {certOut2 : LagrangeMoutCert}
    (hchk : checkTailCutDirectW2Q n r s kExp1 kExp2 W_lo W_hi W_cut H_val μ1 μ2 eCap1 eCap2
      certIn1 certOut1 certIn2 certOut2 = true)
    (u : Fin n → ℝ) (k0 : Fin n)
    (hu : ∀ k, 0 < u k ∧ u k ≤ 1) (hk0 : u k0 = 1)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic u)
    (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    (hTail : ∃ T : Finset (Fin n), T.card = n - s ∧ k0 ∉ T ∧
      ∑ i ∈ T, rppWQuartic (u i) ≤ (W_cut : ℝ))
    (B : Finset (Fin n)) (hB : B.card = r) :
    (H_val : ℝ) ^ n * (∏ k : Fin n, (u k) ^ 2) ≤
      (totalWQuartic u) ^ n * (∏ k ∈ Finset.univ \ B, (speedWeightQuartic (u k)) ^ n) := by
  unfold checkTailCutDirectW2Q at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hr1⟩, _⟩, hs1⟩, hsn⟩, hWlo_pos⟩, _⟩, _⟩,
    hH_pos⟩, hμ1_nn⟩, hμ2_nn⟩, he1_nn⟩, he2_nn⟩, hci1_mu⟩, hco1_mu⟩, hci2_mu⟩, hco2_mu⟩,
    hci1⟩, hco1⟩, hci2⟩, hco2⟩, hexp1_lo⟩, hexp1_hi⟩, hexp2⟩, hcases⟩
  rcases hTail with ⟨T, hTcard, hk0T, hTsum⟩
  set W : ℝ := totalWQuartic u
  have hWloR : (0 : ℝ) < (W_lo : ℝ) := by exact_mod_cast hWlo_pos
  have hW_pos : 0 < W := lt_of_lt_of_le hWloR hW_lo
  have hq_pos : ∀ k, 0 < speedWeightQuartic (u k) := fun k => by
    have h2 : 0 ≤ qdrtPos (u k) := qdrtPos_nonneg (u k)
    unfold speedWeightQuartic; linarith
  have hq1_eq : speedWeightQuartic 1 = 2 := by
    unfold speedWeightQuartic; rw [qdrtPos_one]; norm_num
  have hQ_pos : 0 < ∏ k ∈ Finset.univ \ B, (speedWeightQuartic (u k)) ^ n :=
    Finset.prod_pos fun k _ => pow_pos (hq_pos k) n
  have hTsum_nn : 0 ≤ ∑ i ∈ T, rppWQuartic (u i) :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hq_pos i).le
  set Top : Finset (Fin n) := (Finset.univ \ T).erase k0
  have hk0_in_sdiff : k0 ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k0, hk0T⟩
  have hTop_card : Top.card = s - 1 := by
    have h1 : (Finset.univ \ T).card = s := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hTcard]
      omega
    rw [Finset.card_erase_of_mem hk0_in_sdiff, h1]
  have hdisj_Top_T : Disjoint Top T := by
    rw [Finset.disjoint_left]
    intro x hxTop hxT
    exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hxTop)).2 hxT
  have hk0_not_Top : k0 ∉ Top := Finset.notMem_erase k0 _
  have hunion_all : insert k0 (Top ∪ T) = Finset.univ := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Top, Finset.mem_erase, Finset.mem_sdiff,
      Finset.mem_univ, true_and, iff_true]
    by_cases h1 : x = k0
    · left; exact h1
    · right; by_cases h2 : x ∈ T
      · right; exact h2
      · left; exact ⟨h1, h2⟩
  have hw_k0 : rppWQuartic (u k0) = 1 / 2 := by
    rw [hk0]; unfold rppWQuartic; rw [hq1_eq]; norm_num
  have hTop_sum : ∑ i ∈ Top, rppWQuartic (u i) ≤ W - 1 / 2 := by
    have hW_eq : W = rppWQuartic (u k0) + (∑ i ∈ Top, rppWQuartic (u i)) + (∑ i ∈ T, rppWQuartic (u i)) := by
      change ∑ i : Fin n, rppWQuartic (u i) = _
      rw [← hunion_all, Finset.sum_insert (by simp [hk0_not_Top, hk0T]),
          Finset.sum_union hdisj_Top_T]; ring
    linarith
  have hMin1 : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 * Real.exp (-(μ1 : ℝ) * rppWQuartic x) ≤ (certIn1.bound : ℝ) :=
    fun x hx1 hx2 => by rw [← hci1_mu]; exact lagrangeMin_le_of_cert hci1 hx1 hx2
  have hMout1 : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (x ^ 2 / (speedWeightQuartic x) ^ n) * Real.exp (-(μ1 : ℝ) * rppWQuartic x) ≤ (certOut1.bound : ℝ) :=
    fun x hx1 hx2 => by rw [← hco1_mu]; exact lagrangeMout_le_of_cert hco1 hx1 hx2
  have hMin2 : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 * Real.exp (-(μ2 : ℝ) * rppWQuartic x) ≤ (certIn2.bound : ℝ) :=
    fun x hx1 hx2 => by rw [← hci2_mu]; exact lagrangeMin_le_of_cert hci2 hx1 hx2
  have hMout2 : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (x ^ 2 / (speedWeightQuartic x) ^ n) * Real.exp (-(μ2 : ℝ) * rppWQuartic x) ≤ (certOut2.bound : ℝ) :=
    fun x hx1 hx2 => by rw [← hco2_mu]; exact lagrangeMout_le_of_cert hco2 hx1 hx2
  have hMin1_nn : 0 ≤ (certIn1.bound : ℝ) := by
    have h1 := hMin1 1 zero_lt_one le_rfl; have : 0 ≤ (1 : ℝ) ^ 2 * Real.exp (-(μ1 : ℝ) * rppWQuartic 1) := by positivity
    exact this.trans h1
  have hMout1_nn : 0 ≤ (certOut1.bound : ℝ) := by
    have h1 := hMout1 1 zero_lt_one le_rfl
    have : 0 ≤ ((1 : ℝ) ^ 2 / (speedWeightQuartic 1) ^ n) * Real.exp (-(μ1 : ℝ) * rppWQuartic 1) := by
      rw [hq1_eq]; positivity
    exact this.trans h1
  have hMin2_nn : 0 ≤ (certIn2.bound : ℝ) := by
    have h1 := hMin2 1 zero_lt_one le_rfl; have : 0 ≤ (1 : ℝ) ^ 2 * Real.exp (-(μ2 : ℝ) * rppWQuartic 1) := by positivity
    exact this.trans h1
  have hMout2_nn : 0 ≤ (certOut2.bound : ℝ) := by
    have h1 := hMout2 1 zero_lt_one le_rfl
    have : 0 ≤ ((1 : ℝ) ^ 2 / (speedWeightQuartic 1) ^ n) * Real.exp (-(μ2 : ℝ) * rppWQuartic 1) := by
      rw [hq1_eq]; positivity
    exact this.trans h1
  have hTop_lag := prod_stage2_subset_le_lagrange hu Top B
    (by exact_mod_cast hμ1_nn) hTop_sum hMin1_nn hMout1_nn hMin1 hMout1
  have hT_lag := prod_stage2_subset_le_lagrange hu T B
    (by exact_mod_cast hμ2_nn) hTsum hMin2_nn hMout2_nn hMin2 hMout2
  have hexp1 : Real.exp ((μ1 : ℝ) * (W - 1 / 2)) / W ^ n ≤ (eCap1 : ℝ) := by
    have h1 := exp_div_pow_le_max_endpoints (m := n) (μ := (μ1 : ℝ)) hWloR hW_lo hW_hi
    have hlo_e := exp_div_pow_le_of_checkExpDivPowQ hexp1_lo
    have hhi_e := exp_div_pow_le_of_checkExpDivPowQ hexp1_hi
    push_cast at hlo_e hhi_e
    exact h1.trans (max_le hlo_e hhi_e)
  have hexp2_e : Real.exp ((μ2 : ℝ) * (W_cut : ℝ)) ≤ (eCap2 : ℝ) := by
    have h2 := exp_div_pow_le_of_checkExpDivPowQ hexp2
    push_cast at h2; simpa using h2
  set f : Fin n → ℝ := fun k => if k ∈ B then (u k) ^ 2 else (u k) ^ 2 / (speedWeightQuartic (u k)) ^ n
  have hprod_eq : (∏ k : Fin n, (u k) ^ 2) / (∏ k ∈ Finset.univ \ B, (speedWeightQuartic (u k)) ^ n) =
      ∏ k : Fin n, f k := by
    have hsplit : (Finset.univ : Finset (Fin n)) = B ∪ (Finset.univ \ B) := by ext x; simp
    have hdisjB : Disjoint B (Finset.univ \ B) := Finset.disjoint_sdiff
    have hnum : ∏ k : Fin n, (u k) ^ 2 = (∏ k ∈ B, (u k) ^ 2) * (∏ k ∈ Finset.univ \ B, (u k) ^ 2) := by
      conv_lhs => rw [hsplit]
      exact Finset.prod_union hdisjB
    have hrhs : ∏ k : Fin n, f k = (∏ k ∈ B, f k) * (∏ k ∈ Finset.univ \ B, f k) := by
      conv_lhs => rw [hsplit]
      exact Finset.prod_union hdisjB
    rw [hnum, hrhs, mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun k hk => ?_; simp [f, hk]
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hkB : k ∉ B := (Finset.mem_sdiff.mp hk).2
      simp [f, hkB]
  have hprod_split_S : ∀ S : Finset (Fin n),
      ∏ k ∈ S, f k = (∏ i ∈ B ∩ S, (u i) ^ 2) * (∏ i ∈ S \ B, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n) := by
    intro S
    have h1 : S = (B ∩ S) ∪ (S \ B) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hx : x ∈ B <;> tauto
    have h2 : Disjoint (B ∩ S) (S \ B) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
    conv_lhs => rw [h1]
    rw [Finset.prod_union h2]
    congr 1
    · refine Finset.prod_congr rfl fun k hk => ?_; simp [f, (Finset.mem_inter.mp hk).1]
    · refine Finset.prod_congr rfl fun k hk => ?_; simp [f, (Finset.mem_sdiff.mp hk).2]
  have hprod_3 : ∏ k : Fin n, f k = f k0 * (∏ k ∈ Top, f k) * (∏ k ∈ T, f k) := by
    rw [← hunion_all, Finset.prod_insert (by simp [hk0_not_Top, hk0T]),
        Finset.prod_union hdisj_Top_T, mul_assoc]
  have hf_nn : ∀ k, 0 ≤ f k := fun k => by
    dsimp [f]; split_ifs
    · exact sq_nonneg _
    · exact div_nonneg (sq_nonneg _) (pow_nonneg (hq_pos k).le n)
  have hfk0_eq : f k0 = if k0 ∈ B then (1 : ℝ) else 1 / (2 : ℝ) ^ n := by
    dsimp [f]; rw [hk0]; split_ifs
    · norm_num
    · rw [hq1_eq]; norm_num
  have hcard_BT : (B ∩ T).card + (B ∩ Top).card + (if k0 ∈ B then 1 else 0) = r := by
    have hB_eq : B = (B ∩ T) ∪ (B ∩ Top) ∪ (if k0 ∈ B then {k0} else ∅) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Top, Finset.mem_erase, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      by_cases hxk : x = k0
      · subst hxk; split_ifs with hkB <;> simp [hkB, hk0T]
      · split_ifs with hkB
        · simp only [Finset.mem_singleton, hxk, or_false]; by_cases hxT : x ∈ T <;> tauto
        · simp only [Finset.notMem_empty, or_false]; by_cases hxT : x ∈ T <;> tauto
    have hd1 : Disjoint (B ∩ T) (B ∩ Top) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        Finset.disjoint_left.mp hdisj_Top_T (Finset.mem_inter.mp hx2).2 (Finset.mem_inter.mp hx1).2
    have hd2 : Disjoint ((B ∩ T) ∪ (B ∩ Top)) (if k0 ∈ B then {k0} else ∅) := by
      split_ifs
      · simp [hk0T, hk0_not_Top]
      · simp
    have hc := congrArg Finset.card hB_eq
    rw [hB, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hc
    split_ifs at hc ⊢ <;> simpa using hc.symm
  have hcard_T_sdiff : (T \ B).card = n - s - (B ∩ T).card := by
    have h1 : (B ∩ T).card + (T \ B).card = T.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hx : x ∈ B <;> tauto
    omega
  have hcard_Top_sdiff : (Top \ B).card = s - 1 - (B ∩ Top).card := by
    have h1 : (B ∩ Top).card + (Top \ B).card = Top.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hx : x ∈ B <;> tauto
    omega
  set k0B : Bool := decide (k0 ∈ B)
  have hk0B_mem : k0B ∈ ([true, false] : List Bool) := by cases k0B <;> simp
  have hcase_k0 := List.all_eq_true.mp hcases k0B hk0B_mem
  set rr : ℕ := if k0B then r - 1 else r
  set t : ℕ := (B ∩ T).card
  have ht_le_rr : t ≤ rr := by
    dsimp [t, rr, k0B]; by_cases h : k0 ∈ B <;> simp [h] at hcard_BT ⊢ <;> omega
  have ht_le_ns : t ≤ n - s := by
    dsimp [t]; exact (Finset.card_le_card Finset.inter_subset_right).trans hTcard.le
  have hTop_B_eq : (B ∩ Top).card = rr - t := by
    dsimp [t, rr, k0B]; by_cases h : k0 ∈ B <;> simp [h] at hcard_BT ⊢ <;> omega
  have hrr_t_le : rr - t ≤ s - 1 := by
    rw [← hTop_B_eq]
    exact (Finset.card_le_card Finset.inter_subset_right).trans hTop_card.le
  have hcase_t := List.all_eq_true.mp hcase_k0 t (List.mem_range.mpr (Nat.lt_succ_of_le ht_le_rr))
  simp only [ht_le_ns, hrr_t_le, and_self, ↓reduceIte, decide_eq_true_eq] at hcase_t
  set qk0Q : ℚ := if k0B then 1 else (1 : ℚ) / (2 : ℚ) ^ n
  have hfk0_cast : f k0 = (qk0Q : ℝ) := by
    rw [hfk0_eq]; dsimp [qk0Q, k0B]; by_cases h : k0 ∈ B <;> simp [h]
  have hboundR : (H_val : ℝ) ^ n * ((eCap1 : ℝ) * (eCap2 : ℝ) * (qk0Q : ℝ) *
      (certIn1.bound : ℝ) ^ (rr - t) * (certOut1.bound : ℝ) ^ (s - 1 - (rr - t)) *
      (certIn2.bound : ℝ) ^ t * (certOut2.bound : ℝ) ^ (n - s - t)) ≤ 1 := by
    exact_mod_cast hcase_t
  have hratio_le : (∏ k : Fin n, (u k) ^ 2) / (W ^ n * ∏ k ∈ Finset.univ \ B, (speedWeightQuartic (u k)) ^ n) ≤
      (eCap1 : ℝ) * (eCap2 : ℝ) * (qk0Q : ℝ) *
      (certIn1.bound : ℝ) ^ (rr - t) * (certOut1.bound : ℝ) ^ (s - 1 - (rr - t)) *
      (certIn2.bound : ℝ) ^ t * (certOut2.bound : ℝ) ^ (n - s - t) := by
    rw [div_mul_eq_div_div, div_right_comm, hprod_eq, hprod_3, hfk0_cast,
        hprod_split_S Top, hprod_split_S T]
    have hTop_nn : 0 ≤ (∏ i ∈ B ∩ Top, (u i) ^ 2) * (∏ i ∈ Top \ B, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n) := by
      rw [← hprod_split_S Top]; exact Finset.prod_nonneg fun k _ => hf_nn k
    have hT_nn : 0 ≤ (∏ i ∈ B ∩ T, (u i) ^ 2) * (∏ i ∈ T \ B, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n) := by
      rw [← hprod_split_S T]; exact Finset.prod_nonneg fun k _ => hf_nn k
    have hqk0_nn : 0 ≤ (qk0Q : ℝ) := by rw [← hfk0_cast]; exact hf_nn k0
    have hstep1 : (qk0Q : ℝ) * ((∏ i ∈ B ∩ Top, (u i) ^ 2) * (∏ i ∈ Top \ B, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n)) *
        ((∏ i ∈ B ∩ T, (u i) ^ 2) * (∏ i ∈ T \ B, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n)) ≤
        (qk0Q : ℝ) * (Real.exp ((μ1 : ℝ) * (W - 1 / 2)) * (certIn1.bound : ℝ) ^ (B ∩ Top).card * (certOut1.bound : ℝ) ^ (Top \ B).card) *
        (Real.exp ((μ2 : ℝ) * (W_cut : ℝ)) * (certIn2.bound : ℝ) ^ (B ∩ T).card * (certOut2.bound : ℝ) ^ (T \ B).card) := by
      have hm1 := mul_le_mul_of_nonneg_left hTop_lag hqk0_nn
      exact mul_le_mul hm1 hT_lag hT_nn (by positivity)
    have hstep2 := div_le_div_of_nonneg_right hstep1 (pow_pos hW_pos n).le
    calc _ ≤ (Real.exp ((μ1 : ℝ) * (W - 1 / 2)) / W ^ n) * Real.exp ((μ2 : ℝ) * (W_cut : ℝ)) *
          (qk0Q : ℝ) * (certIn1.bound : ℝ) ^ (rr - t) * (certOut1.bound : ℝ) ^ (s - 1 - (rr - t)) *
          (certIn2.bound : ℝ) ^ t * (certOut2.bound : ℝ) ^ (n - s - t) := by
            refine hstep2.trans_eq ?_
            rw [hTop_B_eq, hcard_Top_sdiff, hTop_B_eq, hcard_T_sdiff]; ring
      _ ≤ (eCap1 : ℝ) * (eCap2 : ℝ) * (qk0Q : ℝ) *
          (certIn1.bound : ℝ) ^ (rr - t) * (certOut1.bound : ℝ) ^ (s - 1 - (rr - t)) *
          (certIn2.bound : ℝ) ^ t * (certOut2.bound : ℝ) ^ (n - s - t) := by
            have h12 : (Real.exp ((μ1 : ℝ) * (W - 1 / 2)) / W ^ n) * Real.exp ((μ2 : ℝ) * (W_cut : ℝ)) ≤
                (eCap1 : ℝ) * (eCap2 : ℝ) :=
              mul_le_mul hexp1 hexp2_e (Real.exp_pos _).le (by exact_mod_cast he1_nn)
            have hrest_nn : 0 ≤ (qk0Q : ℝ) * (certIn1.bound : ℝ) ^ (rr - t) *
                (certOut1.bound : ℝ) ^ (s - 1 - (rr - t)) *
                (certIn2.bound : ℝ) ^ t * (certOut2.bound : ℝ) ^ (n - s - t) := by positivity
            have hmul := mul_le_mul_of_nonneg_right h12 hrest_nn
            linarith [show (Real.exp ((μ1 : ℝ) * (W - 1 / 2)) / W ^ n) * Real.exp ((μ2 : ℝ) * (W_cut : ℝ)) *
                ((qk0Q : ℝ) * (certIn1.bound : ℝ) ^ (rr - t) * (certOut1.bound : ℝ) ^ (s - 1 - (rr - t)) *
                 (certIn2.bound : ℝ) ^ t * (certOut2.bound : ℝ) ^ (n - s - t)) =
                (Real.exp ((μ1 : ℝ) * (W - 1 / 2)) / W ^ n) * Real.exp ((μ2 : ℝ) * (W_cut : ℝ)) *
                (qk0Q : ℝ) * (certIn1.bound : ℝ) ^ (rr - t) * (certOut1.bound : ℝ) ^ (s - 1 - (rr - t)) *
                (certIn2.bound : ℝ) ^ t * (certOut2.bound : ℝ) ^ (n - s - t) by ring,
              show (eCap1 : ℝ) * (eCap2 : ℝ) *
                ((qk0Q : ℝ) * (certIn1.bound : ℝ) ^ (rr - t) * (certOut1.bound : ℝ) ^ (s - 1 - (rr - t)) *
                 (certIn2.bound : ℝ) ^ t * (certOut2.bound : ℝ) ^ (n - s - t)) =
                (eCap1 : ℝ) * (eCap2 : ℝ) * (qk0Q : ℝ) * (certIn1.bound : ℝ) ^ (rr - t) *
                (certOut1.bound : ℝ) ^ (s - 1 - (rr - t)) * (certIn2.bound : ℝ) ^ t *
                (certOut2.bound : ℝ) ^ (n - s - t) by ring]
  have hden_pos : 0 < W ^ n * ∏ k ∈ Finset.univ \ B, (speedWeightQuartic (u k)) ^ n :=
    mul_pos (pow_pos hW_pos n) hQ_pos
  have hH_nn : 0 ≤ (H_val : ℝ) ^ n := pow_nonneg (by exact_mod_cast hH_pos.le) n
  have hfin := (mul_le_mul_of_nonneg_left hratio_le hH_nn).trans hboundR
  rw [← mul_div_assoc, div_le_one hden_pos] at hfin
  exact hfin

def tailGe (n s : ℕ) (u : Fin n → ℝ) (k0 : Fin n) (W_cut : ℝ) : Prop :=
  ∀ T : Finset (Fin n), T.card = n - s → k0 ∉ T → W_cut ≤ ∑ i ∈ T, rppWQuartic (u i)

theorem tail_ge_of_tailGe {n s : ℕ} {u : Fin n → ℝ} {k0 : Fin n} {W_cut : ℝ}
    (hk0 : u k0 = 1) (hW_half : W_cut ≤ 1 / 2)
    (hT : tailGe n s u k0 W_cut)
    {F : Finset (Fin n)} (hFcard : n - s ≤ F.card) :
    W_cut ≤ ∑ i ∈ F, rppWQuartic (u i) := by
  by_cases hk0F : k0 ∈ F
  · have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
    rw [hk0, rppWQuartic_one] at h1
    exact hW_half.trans h1
  · rcases Finset.exists_subset_card_eq hFcard with ⟨T, hTF, hTcard⟩
    have hk0T : k0 ∉ T := fun h => hk0F (hTF h)
    have h1 := hT T hTcard hk0T
    have h2 : ∑ i ∈ T, rppWQuartic (u i) ≤ ∑ i ∈ F, rppWQuartic (u i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hTF fun i _ _ => rppWQuartic_nonneg (u i)
    exact h1.trans h2

end TangentRppAndTailCut
"""


def _fmt_neg_cert_lean(c: Dict[str, Any]) -> str:
    return (
        f"⟨{fmt_rat_lean(c['muLo'])}, {fmt_rat_lean(c['muHi'])}, {c['kMu']}, "
        f"{fmt_rat_lean(c['tbL'])}, {fmt_rat_lean(c['tbR'])}, {c['kB']}, "
        f"{fmt_rat_lean(c['tiL'])}, {fmt_rat_lean(c['tiR'])}, {c['kI']}⟩"
    )


def _fmt_pos_cert_lean(c: Dict[str, Any]) -> str:
    mode = "true" if c["isMonoDec"] else "false"
    return (
        f"⟨{fmt_rat_lean(c['lamLo'])}, {fmt_rat_lean(c['lamHi'])}, {c['kLam']}, "
        f"{mode}, {fmt_rat_lean(c['tL'])}, {fmt_rat_lean(c['tR'])}, {c['kB']}⟩"
    )


def _fmt_lagrange_min_lean(c: Dict[str, Any]) -> str:
    return (
        f"⟨{fmt_rat_lean(c['mu'])}, {fmt_rat_lean(c['tL'])}, {fmt_rat_lean(c['tR'])}, "
        f"{c['kExp']}, {fmt_rat_lean(c['bound'])}⟩"
    )


def _fmt_exp_end_lean(c: Dict[str, Any]) -> str:
    return f"⟨{c['kLo']}, {c['kHi']}, {fmt_rat_lean(c['bound'])}⟩"


def _fmt_split_cert_lean(c: Dict[str, Any]) -> str:
    return (
        f"⟨{_fmt_lagrange_min_lean(c['minC'])}, {_fmt_lagrange_min_lean(c['moutC'])}, "
        f"{_fmt_exp_end_lean(c['endC'])}, {_fmt_lagrange_min_lean(c['minE'])}, "
        f"{_fmt_lagrange_min_lean(c['moutE'])}, {_fmt_exp_end_lean(c['endE'])}⟩"
    )


def _fmt_coloop_cell_lean(cell: Tuple[Fraction, Fraction, Fraction]) -> str:
    return f"⟨{fmt_rat_lean(cell[0])}, {fmt_rat_lean(cell[1])}, {fmt_rat_lean(cell[2])}⟩"


def _fmt_coloop_level_cert_lean(rows: List[Tuple[List[Any], List[Any]]]) -> str:
    items = []
    for ca, cb in rows:
        sa = "[" + ", ".join(_fmt_coloop_cell_lean(c) for c in ca) + "]"
        sb = "[" + ", ".join(_fmt_coloop_cell_lean(c) for c in cb) + "]"
        items.append(f"({sa}, {sb})")
    return "⟨[" + ", ".join(items) + "]⟩"


def _fmt_cell_row_lean(row: Dict[str, Any]) -> str:
    fs_s = "[" + ", ".join(fmt_rat_lean(x) for x in row["Fs"]) + "]"
    fsn_s = "[" + ", ".join(str(x) for x in row["FsNat"]) + "]"
    psn_s = "[" + ", ".join(str(x) for x in row["PsNat"]) + "]"
    cm, ct, cr = row["cert"]
    b_prime = row["B'"]
    return (
        f"⟨{row['r']}, {row['m']}, {row['dCell']}, {fmt_rat_lean(row['X'])}, "
        f"{fs_s}, {fsn_s}, {psn_s}, {fmt_rat_lean(b_prime)}, "
        f"⟨{cm}, {ct}, {fmt_rat_lean(cr)}⟩⟩"
    )


def _emit_binary_split_cell_ok(
    lines: List[str], def_name: str, thm_name: str, expr: str, length: int, n: int, b_scen_name: str, leaf_max: int = 8
) -> None:
    if length <= leaf_max:
        lines.append(f"theorem {thm_name} :")
        lines.append(f"    ({expr}).all (checkCellRowVor2D {n} {b_scen_name}) = true := by")
        lines.append("  decide +kernel")
        lines.append("")
        return
    half = length // 2
    _emit_binary_split_cell_ok(lines, def_name, f"{thm_name}_p1", f"({expr}).take {half}", half, n, b_scen_name, leaf_max)
    _emit_binary_split_cell_ok(lines, def_name, f"{thm_name}_p2", f"({expr}).drop {half}", length - half, n, b_scen_name, leaf_max)
    lines.append(f"theorem {thm_name} :")
    lines.append(f"    ({expr}).all (checkCellRowVor2D {n} {b_scen_name}) = true :=")
    lines.append(
        f"  LinearMetricW.list_all_of_split {half} ({expr}) (checkCellRowVor2D {n} {b_scen_name}) "
        f"{thm_name}_p1 {thm_name}_p2"
    )
    lines.append("")


def _emit_concat_list_ok(
    lines: List[str], def_name: str, ok_name: str, part_defs: List[str], part_oks: List[str], n: int, b_scen_name: str
) -> None:
    if not part_defs:
        lines.append(f"def {def_name} : List CellRowHkz3 := []")
        lines.append(f"theorem {ok_name} : {def_name}.all (checkCellRowVor2D {n} {b_scen_name}) = true := rfl")
        lines.append("")
        return
    if len(part_defs) == 1:
        lines.append(f"def {def_name} : List CellRowHkz3 := {part_defs[0]}")
        lines.append(f"theorem {ok_name} : {def_name}.all (checkCellRowVor2D {n} {b_scen_name}) = true := {part_oks[0]}")
        lines.append("")
        return
    expr = " ++ ".join(part_defs)
    lines.append(f"def {def_name} : List CellRowHkz3 := {expr}")
    lines.append(f"theorem {ok_name} : {def_name}.all (checkCellRowVor2D {n} {b_scen_name}) = true := by")
    lines.append(f"  unfold {def_name}")
    oks_s = ", ".join(part_oks)
    lines.append(f"  simp only [List.all_append, {oks_s}, Bool.and_self]")
    lines.append("")


def emit_lean_module(
    k: int,
    n: int,
    w16_list: List[Tuple[int, int, int]],
    sc_list: List[Tuple[int, int, int]],
    calc_table: List[Dict[str, Any]],
    tail_branches: List[Dict[str, Any]],
    intervals_data: List[Dict[str, Any]],
    stage2_witnesses: List[Dict[str, Any]],
    stage2_pdd_witnesses: List[Dict[str, Any]],
    b_scen: Fraction,
    b_target: Fraction,
    endpoints: Dict[str, Dict[str, Any]],
) -> str:
    mod_name = f"StagedCellsW17Quartic{k}"
    lines: List[str] = []
    lines.append("module")
    lines.append("")
    lines.append("public import Mathlib")
    lines.append("public import LonelyRunner.Sieve.QuarticColoopBridge")
    lines.append("public import LonelyRunner.Sieve.GenumCapsW16HighR6")
    lines.append("public import LonelyRunner.Sieve.RelationCapsSpecConeV3")
    lines.append("")
    lines.append("@[expose] public section")
    lines.append("")
    lines.append("/-!")
    lines.append(
        f"# Pure-Kernel Campaign D Wave D4 `Mix(.50, 1/4)` + `Coloop λ-Shift` + `Vor2D` + "
        f"`SpecConeV3` + `GenumCapsW16HighR6` Certificates (`k = {k}`, `n = {n}`, Track `G`)"
    )
    lines.append("")
    lines.append(f"Generated deterministically by `scripts/emit_w17_quartic_k20_21.py` (`k = {k}`, `n = {n}`).")
    lines.append(
        f"Track `G` (`baseLcm`, `D = {BASE_LCM_D}`): `B_scen = {float(b_scen):.4f}`, "
        f"`B_target = {float(b_target):.4f}` (`{len(intervals_data)}` `W`-intervals + "
        f"`{len(tail_branches)}` telescoping `LagrangeTailCut2` branches, 100% Stage-2 CLOSED)."
    )
    lines.append(
        "All proofs are purely kernel-checked (`decide +kernel`), zero `sorry`, zero `native_decide`, "
        "and strictly standard axioms `[propext, Classical.choice, Quot.sound]`."
    )
    lines.append("-/")
    lines.append("")
    lines.append(f"namespace LonelyRunner.{mod_name}")
    lines.append("")
    lines.append("open scoped BigOperators Matrix")
    lines.append("open LonelyRunner")
    lines.append("open LonelyRunner.WeightedRounding")
    lines.append("open LonelyRunner.Staged")
    lines.append("open LonelyRunner.LinearMetricW")
    lines.append("open LonelyRunner.Hkz3Pooling")
    lines.append("open LonelyRunner.GenumCaps")
    lines.append("open LonelyRunner.GenumCapsExtra")
    lines.append("open LonelyRunner.Voronoi2DPooling")
    lines.append("open LonelyRunner.TorusRpp")
    lines.append("open LonelyRunner.ColoopLambdaShift")
    lines.append("open LonelyRunner.QuarticSharpCore")
    lines.append("open LonelyRunner.QuarticColoopBridge")
    lines.append("open LonelyRunner.GenumCapsW16HighR6")
    lines.append("open LonelyRunner.RelationCapsSpecConeV3")
    lines.append("")
    lines.append("set_option exponentiation.threshold 8192")
    lines.append("")

    # §1 Cap Audits & Combined Cap Soundness
    lines.append(f"/-! ## §1  Combined Relation-Cell Cap (`w17Cap_{n}`) & Exact Cap Audits -/")
    lines.append("")
    lines.append("section CapAudits")
    lines.append("")
    lines.append(f"def w17Cap_{n} (r a : ℕ) : ℕ :=")
    lines.append(
        f"  min (RelationCapsSpecConeV3.scCapConeV3_{n} r a) "
        f"(capFromList GenumCapsW16HighR6.genumCaps{n}_w16 RelationCapsSpecConeV3.scCapConeV3_{n} r a)"
    )
    lines.append("")
    lines.append(f"theorem hasCapSound_w17Cap_{n}")
    lines.append(f"    (hgen : GenumCaps.HasRelationCellCaps {n} GenumCapsW16HighR6.genumCaps{n}_w16)")
    lines.append(f"    (hsc : HasCapSound {n} RelationCapsSpecConeV3.scCapConeV3_{n}) :")
    lines.append(f"    HasCapSound {n} w17Cap_{n} :=")
    lines.append(f"  hasCapSound_min hsc (hasCapSound_of_hasRelationCellCaps hgen hsc)")
    lines.append("")
    for r, a, mg in w16_list:
        lines.append(
            f"theorem capAudit_{n}_w16_r{r}_a{a} : "
            f"GenumCaps.cellMaxg? GenumCapsW16HighR6.genumCaps{n}_w16 {r} {a} = some {mg} := rfl"
        )
    lines.append("")
    sc_checks = ", ".join(f"(RelationCapsSpecConeV3.scCapConeV3_{n} {r} {a} == {v})" for (r, a, v) in sc_list)
    lines.append(f"theorem scCapConeV3_{n}_audit :")
    lines.append(f"    [{sc_checks}].all id = true := by")
    lines.append("  decide +kernel")
    lines.append("")
    lines.append("end CapAudits")
    lines.append("")

    # §2 Self-contained Tangent-Quadratic R++ & Unmixed LagrangeTailCut2 helpers
    tang_lines = ",\n".join(
        f"  ({p}, {q}, {a_n}, {a_d}, {b_n}, {b_d})"
        for (p, q, a_n, a_d, b_n, b_d) in QUARTIC_TANGENT_SPECS
    )
    lines.append(LEAN_SEC2_TEMPLATE.replace("__QUARTIC_TANGENT_SPECS__", tang_lines))
    lines.append("")

    # §3 Exact 1-Variable Calculus H_W Base Certs & Telescoping LagrangeTailCut2 H_W Certs
    lines.append("/-! ## §3  Exact 1-Variable Calculus `H_W` Certificates & Telescoping `LagrangeTailCut2` `H_W` Certificates -/")
    lines.append("")
    lines.append("section CalcCerts")
    lines.append("")
    for row in calc_table:
        tag = row["tag"]
        if row["is_pos"]:
            lines.append(
                f"theorem quarticCalcOk_{n}_{tag} : checkQuarticBotCalculusPos {n} "
                f"{row['b_num']} {row['b_den']} {row['cb_num']} {row['cb_den']} "
                f"{row['ci_num']} {row['ci_den']} {_fmt_pos_cert_lean(row['cert'])} = true := by"
            )
        else:
            lines.append(
                f"theorem quarticCalcOk_{n}_{tag} : checkQuarticBotCalculusNeg {n} "
                f"{row['b_num']} {row['b_den']} {row['cb_num']} {row['cb_den']} "
                f"{row['ci_num']} {row['ci_den']} {_fmt_neg_cert_lean(row['cert'])} = true := by"
            )
        lines.append("  decide +kernel")
        lines.append("")

    for tidx, tb in enumerate(tail_branches):
        for r in ACTIVE_RANKS:
            tc = tb["hw_by_r"][r]
            lines.append("set_option maxHeartbeats 2000000 in")
            lines.append(
                f"theorem tailCutHWOk_{n}_tb{tidx}_r{r} : checkTailCutDirectW2Q {n} {r} {tc['s']} "
                f"{tc['kExp1']} {tc['kExp2']} "
                f"({fmt_rat_lean(tc['W_lo'])}) ({fmt_rat_lean(tc['W_hi'])}) ({fmt_rat_lean(tc['W_cut'])}) "
                f"({fmt_rat_lean(tc['H_val'])}) ({fmt_rat_lean(tc['mu1'])}) ({fmt_rat_lean(tc['mu2'])}) "
                f"({fmt_rat_lean(tc['eCap1'])}) ({fmt_rat_lean(tc['eCap2'])}) "
                f"{_fmt_lagrange_min_lean(tc['certIn1'])} {_fmt_lagrange_min_lean(tc['certOut1'])} "
                f"{_fmt_lagrange_min_lean(tc['certIn2'])} {_fmt_lagrange_min_lean(tc['certOut2'])} = true := by"
            )
            lines.append("  decide +kernel")
            lines.append("")
            lines.append(f"theorem hwTailCut_{n}_tb{tidx}_r{r} :")
            lines.append(f"    ∀ (u : Fin {n} → ℝ) (k0 : Fin {n}), (∀ k, 0 < u k ∧ u k ≤ 1) → u k0 = 1 →")
            lines.append(
                f"      (({fmt_rat_lean(tc['W_lo'])} : ℚ) : ℝ) ≤ totalWQuartic u → "
                f"totalWQuartic u ≤ (({fmt_rat_lean(tc['W_hi'])} : ℚ) : ℝ) →"
            )
            lines.append(
                f"      (∃ T : Finset (Fin {n}), T.card = {n} - {tc['s']} ∧ k0 ∉ T ∧ "
                f"∑ i ∈ T, rppWQuartic (u i) ≤ (({fmt_rat_lean(tc['W_cut'])} : ℚ) : ℝ)) →"
            )
            lines.append(f"      ∀ B : Finset (Fin {n}), B.card = {r} →")
            lines.append(
                f"        (({fmt_rat_lean(tc['H_val'])} : ℚ) : ℝ) ^ {n} * (∏ k : Fin {n}, (u k) ^ 2) ≤"
            )
            lines.append(
                f"          (totalWQuartic u) ^ {n} * (∏ k ∈ Finset.univ \\ B, (speedWeightQuartic (u k)) ^ {n}) :="
            )
            lines.append(f"  direct_W_quartic_tailCut2_of_check tailCutHWOk_{n}_tb{tidx}_r{r}")
            lines.append("")
    lines.append("end CalcCerts")
    lines.append("")

    # §4 Pure-Kernel Coloop λ-Shift Tangent-Quadratic R++ Certificates
    lines.append("/-! ## §4  Pure-Kernel `Coloop λ-Shift` Tangent-Quadratic R++ Certificates -/")
    lines.append("")
    lines.append("section RppColoopCerts")
    lines.append("")
    max_j = n - 5
    # Telescoping tail-cut cascade R++ certificates
    for tidx, tb in enumerate(tail_branches):
        w_lo, w_hi = tb["lo"], tb["hi"]
        s_rpp, wf_rpp = tb["s_rpp"], tb["wf_rpp"]
        for j in range(1, max_j + 1):
            rj, rows_j = tb["rpp_by_j"][j]
            lines.append(f"def rppCert_{n}_tb{tidx}_j{j} : ColoopQuarticLevelCert := {_fmt_coloop_level_cert_lean(rows_j)}")
            lines.append("set_option maxRecDepth 400000 in")
            lines.append("set_option maxHeartbeats 4000000 in")
            lines.append(
                f"theorem rppOk_{n}_tb{tidx}_j{j} : checkRppColoopTangLevelQ {n} {j} {s_rpp} "
                f"({fmt_rat_lean(rj)}) ({fmt_rat_lean(w_lo)}) ({fmt_rat_lean(w_hi)}) "
                f"({fmt_rat_lean(wf_rpp)}) rppCert_{n}_tb{tidx}_j{j} = true := by"
            )
            lines.append("  decide +kernel")
            lines.append("")

    # Main W-interval R++ certificates
    for idx, idata in enumerate(intervals_data):
        w_lo, w_hi = idata["lo"], idata["hi"]
        s_cut, wf_cut = idata["s_cut_max"], idata["wf_cut"]
        for j in range(1, max_j + 1):
            rj, rows_j = idata["rpp_by_j"][j]
            lines.append(f"def rppCert_{n}_i{idx}_j{j} : ColoopQuarticLevelCert := {_fmt_coloop_level_cert_lean(rows_j)}")
            lines.append("set_option maxRecDepth 400000 in")
            lines.append("set_option maxHeartbeats 4000000 in")
            lines.append(
                f"theorem rppOk_{n}_i{idx}_j{j} : checkRppColoopTangLevelQ {n} {j} {s_cut} "
                f"({fmt_rat_lean(rj)}) ({fmt_rat_lean(w_lo)}) ({fmt_rat_lean(w_hi)}) "
                f"({fmt_rat_lean(wf_cut)}) rppCert_{n}_i{idx}_j{j} = true := by"
            )
            lines.append("  decide +kernel")
            lines.append("")
    lines.append("end RppColoopCerts")
    lines.append("")

    # §5 Pure-Kernel Stage-2 Lagrange-(C, E') + Subset-GCD Dmax + PDD Witnesses
    lines.append("/-! ## §5  Pure-Kernel Stage-2 `Lagrange-(C, E')` + `Subset-GCD Dmax` + `PddWaste` Witnesses -/")
    lines.append("")
    lines.append("section Stage2LagrangeWitnesses")
    lines.append("")
    for widx, sw in enumerate(stage2_witnesses):
        scerts_s = "[" + ", ".join(_fmt_split_cert_lean(c) for c in sw["splitCerts"]) + "]"
        cm, ct, cr = sw["uCert"]
        sh_s = "true" if sw["isSharp"] else "false"
        lines.append(f"def stage2DmaxRow_{n}_w{widx} : Stage2LagrangeDmaxRow where")
        lines.append(f"  lagBound := {fmt_rat_lean(sw['lagBound'])}")
        lines.append(f"  isSharp := {sh_s}")
        lines.append(f"  splitCerts := {scerts_s}")
        lines.append(f"  lamHi := {fmt_rat_lean(sw['lamHi'])}")
        lines.append(f"  uCert := ⟨{cm}, {ct}, {fmt_rat_lean(cr)}⟩")
        lines.append("")
        lines.append("set_option maxHeartbeats 2000000 in")
        lines.append(
            f"theorem stage2DmaxOk_{n}_w{widx} : checkStage2LagrangeDmaxRowQ {n} {sw['k']} {sw['r']} "
            f"{sw['j']} {sw['M']} ((subsetDmaxTable {n}).getD ({n} - {sw['k']}) 1) "
            f"({fmt_rat_lean(sw['W_lo'])}) ({fmt_rat_lean(sw['W_hi'])}) ({fmt_rat_lean(sw['Fj'])}) "
            f"({fmt_rat_lean(sw['B_tgt'])}) stage2DmaxRow_{n}_w{widx} = true := by"
        )
        lines.append("  decide +kernel")
        lines.append("")

    if stage2_pdd_witnesses:
        facs_s = "[" + ", ".join(f"({p}, {e})" for p, e in BASE_LCM_FACS) + "]"
        lines.append(f"def baseLcmFacs_{n} : List (ℕ × ℕ) := {facs_s}")
        lines.append(f"theorem baseLcmFacs_{n}_dvd : PddWaste.checkDvdFacs {BASE_LCM_D} baseLcmFacs_{n} = true := by decide +kernel")
        lines.append("")
        for pidx, pw in enumerate(stage2_pdd_witnesses):
            scerts_s = "[" + ", ".join(_fmt_split_cert_lean(c) for c in pw["splitCerts"]) + "]"
            cm, ct, cr = pw["uCert"]
            sh_s = "true" if pw["isSharp"] else "false"
            lines.append(f"def stage2PddRow_{n}_w{pidx} : Stage2LagrangePddRow where")
            lines.append(f"  Gp := {pw['Gp']}")
            lines.append(f"  m_c := {pw['m_c']}")
            lines.append(f"  k_c := {pw['k_c']}")
            lines.append(f"  c_c := {pw['c_c']}")
            lines.append(f"  d_c := {pw['d_c']}")
            lines.append(f"  lagBound := {fmt_rat_lean(pw['lagBound'])}")
            lines.append(f"  isSharp := {sh_s}")
            lines.append(f"  splitCerts := {scerts_s}")
            lines.append(f"  lamHi := {fmt_rat_lean(pw['lamHi'])}")
            lines.append(f"  uCert := ⟨{cm}, {ct}, {fmt_rat_lean(cr)}⟩")
            lines.append("")
            lines.append("set_option maxHeartbeats 2000000 in")
            lines.append(
                f"theorem stage2PddOk_{n}_w{pidx} : checkStage2LagrangePddRowQ {n} {pw['k']} {pw['r']} "
                f"{pw['j']} {pw['M']} {pw['N_Q']} baseLcmFacs_{n} "
                f"({fmt_rat_lean(pw['W_lo'])}) ({fmt_rat_lean(pw['W_hi'])}) ({fmt_rat_lean(pw['Fj'])}) "
                f"({fmt_rat_lean(pw['B0'])}) ({fmt_rat_lean(pw['B_tgt'])}) stage2PddRow_{n}_w{pidx} = true := by"
            )
            lines.append("  decide +kernel")
            lines.append("")
    lines.append("end Stage2LagrangeWitnesses")
    lines.append("")

    # §6 Track G Cell Tables, Per-Interval H_W Theorems & Flagship Endpoints
    lines.append(f"/-! ## §6  Track `G` (`baseLcm`, `D = {BASE_LCM_D}`) Cell Tables & Flagship Endpoints (`k = {k}`, `n = {n}`) -/")
    lines.append("")
    lines.append(f"section Track_{n}_G_W17Quartic_baseLcm")
    lines.append("")
    lines.append(f"def B_scen_{n}_W17 : ℚ := {fmt_rat_lean(b_scen)}")
    lines.append(f"def B_target_{n}_W17 : ℚ := {fmt_rat_lean(b_target)}")
    lines.append(f"theorem B_scen_le_target_{n}_W17 : B_scen_{n}_W17 ≤ B_target_{n}_W17 := by decide +kernel")
    lines.append("")

    # Telescoping tail-cut cell tables (each checked ONCE via binary split, grouped by low/peak via List.all_append!)
    low_defs: List[str] = []
    low_oks: List[str] = []
    peak_defs: List[str] = []
    peak_oks: List[str] = []
    for tidx, tb in enumerate(tail_branches):
        tb_rows = tb["rows"]
        dname = f"tailCells_{n}_W17_tb{tidx}"
        oname = f"tailCells_{n}_W17_tb{tidx}_ok"
        lines.append(f"def {dname} : List CellRowHkz3 := [")
        for ridx, row in enumerate(tb_rows):
            comma = "," if ridx + 1 < len(tb_rows) else ""
            lines.append(f"  {_fmt_cell_row_lean(row)}{comma}")
        lines.append("]")
        lines.append("")
        _emit_binary_split_cell_ok(lines, dname, oname, dname, len(tb_rows), n, f"B_scen_{n}_W17")
        if tb["regime"] == "low":
            low_defs.append(dname)
            low_oks.append(oname)
        else:
            peak_defs.append(dname)
            peak_oks.append(oname)

    _emit_concat_list_ok(
        lines, f"tailCells_{n}_W17_low", f"tailCells_{n}_W17_low_ok", low_defs, low_oks, n, f"B_scen_{n}_W17"
    )
    _emit_concat_list_ok(
        lines, f"tailCells_{n}_W17_peak", f"tailCells_{n}_W17_peak_ok", peak_defs, peak_oks, n, f"B_scen_{n}_W17"
    )

    # Per-interval H_W theorems + cell tables
    interval_tail_group: List[Optional[str]] = []
    for idx, idata in enumerate(intervals_data):
        w_lo, w_hi = idata["lo"], idata["hi"]
        for r in ACTIVE_RANKS:
            hw = idata["hw_by_r"][r]
            h_q = hw["H_val"]
            mode = hw["mode"]
            tag = hw["tag"]
            if mode == "direct_pos":
                lines.append(f"theorem hw_{n}_W17_i{idx}_r{r} :")
                lines.append(f"    ∀ (u : Fin {n} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →")
                lines.append(f"      (({fmt_rat_lean(w_lo)} : ℚ) : ℝ) ≤ totalWQuartic u → totalWQuartic u ≤ (({fmt_rat_lean(w_hi)} : ℚ) : ℝ) →")
                lines.append(f"      (({fmt_rat_lean(h_q)} : ℚ) : ℝ) * (∏ i : Fin {n}, u i) ^ ((2 : ℝ) / (({n} : ℕ) : ℝ)) ≤")
                lines.append(f"        totalWQuartic u * ∏ j : Fin {n - r}, speedWeightQuartic (u ⟨{r} + j.1, by omega⟩) := by")
                lines.append("  intro u hu0 hu hWlo _hWhi")
                lines.append(
                    f"  exact direct_W_quartic_pos_of_calc (n := {n}) (r := {r}) (by omega) (by omega) (by omega) "
                    f"(W_lo := {fmt_rat_lean(w_lo)}) (H_val := {fmt_rat_lean(h_q)}) "
                    f"(R_lo_num := {hw['aux_num']}) (R_lo_den := {hw['aux_den']}) "
                    f"quarticCalcOk_{n}_{tag} (by decide +kernel) u hu0 hu hWlo"
                )
            elif mode == "direct_neg":
                lines.append(f"theorem hw_{n}_W17_i{idx}_r{r} :")
                lines.append(f"    ∀ (u : Fin {n} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →")
                lines.append(f"      (({fmt_rat_lean(w_lo)} : ℚ) : ℝ) ≤ totalWQuartic u → totalWQuartic u ≤ (({fmt_rat_lean(w_hi)} : ℚ) : ℝ) →")
                lines.append(f"      (({fmt_rat_lean(h_q)} : ℚ) : ℝ) * (∏ i : Fin {n}, u i) ^ ((2 : ℝ) / (({n} : ℕ) : ℝ)) ≤")
                lines.append(f"        totalWQuartic u * ∏ j : Fin {n - r}, speedWeightQuartic (u ⟨{r} + j.1, by omega⟩) := by")
                lines.append("  intro u hu0 hu hWlo hWhi")
                lines.append(
                    f"  exact direct_W_quartic_neg_of_calc (n := {n}) (r := {r}) (by omega) (by omega) (by omega) "
                    f"(W_lo := {fmt_rat_lean(w_lo)}) (W_hi := {fmt_rat_lean(w_hi)}) (H_val := {fmt_rat_lean(h_q)}) "
                    f"(e_min_num := {hw['aux_num']}) (e_min_den := {hw['aux_den']}) "
                    f"quarticCalcOk_{n}_{tag} (by decide +kernel) u hu0 hu hWlo hWhi"
                )
            elif mode == "schur_pos":
                t0, s2_lo = hw["t0"], hw["s2_lo"]
                lines.append(f"theorem hw_{n}_W17_i{idx}_r{r} :")
                lines.append(f"    ∀ (u : Fin {n} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →")
                lines.append(f"      (({fmt_rat_lean(w_lo)} : ℚ) : ℝ) ≤ totalWQuartic u → totalWQuartic u ≤ (({fmt_rat_lean(w_hi)} : ℚ) : ℝ) →")
                lines.append(f"      (({fmt_rat_lean(h_q)} : ℚ) : ℝ) * (∏ i : Fin {n}, u i) ^ ((2 : ℝ) / (({n} : ℕ) : ℝ)) ≤")
                lines.append(
                    f"        (∑ i : Fin {n}, (u i) ^ 2) * ∏ j : Fin {n - 1 - r}, speedWeightQuartic (u ⟨{r + 1} + j.1, by omega⟩) := by"
                )
                lines.append("  intro u hu0 hu hWlo _hWhi")
                lines.append(
                    f"  exact schur_W_jensen_quartic_pos_of_calc (n := {n}) (r := {r}) (by omega) (by omega) (by omega) "
                    f"(W_lo := {fmt_rat_lean(w_lo)}) (H_val := {fmt_rat_lean(h_q)}) "
                    f"(t0Num := {t0.numerator}) (t0Den := {t0.denominator}) "
                    f"(s2_lo_num := {s2_lo.numerator}) (s2_lo_den := {s2_lo.denominator}) "
                    f"(R_lo_num := {hw['aux_num']}) (R_lo_den := {hw['aux_den']}) "
                    f"quarticCalcOk_{n}_{tag} (by decide +kernel) u hu0 hu hWlo"
                )
            else:  # schur_neg
                t0, s2_lo = hw["t0"], hw["s2_lo"]
                lines.append(f"theorem hw_{n}_W17_i{idx}_r{r} :")
                lines.append(f"    ∀ (u : Fin {n} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →")
                lines.append(f"      (({fmt_rat_lean(w_lo)} : ℚ) : ℝ) ≤ totalWQuartic u → totalWQuartic u ≤ (({fmt_rat_lean(w_hi)} : ℚ) : ℝ) →")
                lines.append(f"      (({fmt_rat_lean(h_q)} : ℚ) : ℝ) * (∏ i : Fin {n}, u i) ^ ((2 : ℝ) / (({n} : ℕ) : ℝ)) ≤")
                lines.append(
                    f"        (∑ i : Fin {n}, (u i) ^ 2) * ∏ j : Fin {n - 1 - r}, speedWeightQuartic (u ⟨{r + 1} + j.1, by omega⟩) := by"
                )
                lines.append("  intro u hu0 hu hWlo hWhi")
                lines.append(
                    f"  exact schur_W_jensen_quartic_neg_of_calc (n := {n}) (r := {r}) (by omega) (by omega) (by omega) "
                    f"(W_lo := {fmt_rat_lean(w_lo)}) (W_hi := {fmt_rat_lean(w_hi)}) (H_val := {fmt_rat_lean(h_q)}) "
                    f"(t0Num := {t0.numerator}) (t0Den := {t0.denominator}) "
                    f"(s2_lo_num := {s2_lo.numerator}) (s2_lo_den := {s2_lo.denominator}) "
                    f"(R_hi_num := {hw['aux_num']}) (R_hi_den := {hw['aux_den']}) "
                    f"quarticCalcOk_{n}_{tag} (by decide +kernel) u hu0 hu hWlo hWhi"
                )
            lines.append("")

        rows = idata["rows"]
        lines.append(f"def cells_{n}_W17_i{idx} : List CellRowHkz3 := [")
        for ridx, row in enumerate(rows):
            comma = "," if ridx + 1 < len(rows) else ""
            lines.append(f"  {_fmt_cell_row_lean(row)}{comma}")
        lines.append("]")
        lines.append("")
        _emit_binary_split_cell_ok(
            lines, f"cells_{n}_W17_i{idx}", f"cells_{n}_W17_i{idx}_ok",
            f"cells_{n}_W17_i{idx}", len(rows), n, f"B_scen_{n}_W17",
        )
        if idata["s_cut_max"] > 0:
            grp = "low" if w_hi <= Fraction(9, 4) else "peak"
            interval_tail_group.append(grp)
            lines.append(f"theorem cells_{n}_W17_i{idx}_withTail_ok :")
            lines.append(
                f"    (cells_{n}_W17_i{idx} ++ tailCells_{n}_W17_{grp}).all "
                f"(checkCellRowVor2D {n} B_scen_{n}_W17) = true := by"
            )
            lines.append(f"  rw [List.all_append, cells_{n}_W17_i{idx}_ok, tailCells_{n}_W17_{grp}_ok]; rfl")
            lines.append("")
        else:
            interval_tail_group.append(None)

    # Interval table
    lines.append(f"def tables_{n}_W17 : List WIntervalCellsLinHkz3 := [")
    for idx, idata in enumerate(intervals_data):
        comma = "," if idx + 1 < len(intervals_data) else ""
        grp = interval_tail_group[idx]
        rows_expr = f"cells_{n}_W17_i{idx} ++ tailCells_{n}_W17_{grp}" if grp is not None else f"cells_{n}_W17_i{idx}"
        lines.append(f"  ⟨{fmt_rat_lean(idata['lo'])}, {fmt_rat_lean(idata['hi'])}, {rows_expr}⟩{comma}")
    lines.append("]")
    lines.append("")
    lines.append(f"theorem tables_{n}_W17_cover :")
    lines.append(f"    checkWCoverQuartic {n} (tables_{n}_W17.map fun t => (t.lo, t.hi)) = true := by")
    lines.append("  decide +kernel")
    lines.append("")
    lines.append(f"theorem tables_{n}_W17_all_ok :")
    lines.append(f"    ∀ t ∈ tables_{n}_W17, t.rows.all (checkCellRowVor2D {n} B_scen_{n}_W17) = true := by")
    lines.append("  intro t ht")
    lines.append(f"  simp only [tables_{n}_W17, List.mem_cons, List.not_mem_nil, or_false] at ht")
    rfl_chain = " | ".join("rfl" for _ in intervals_data)
    lines.append(f"  rcases ht with {rfl_chain}")
    for idx, grp in enumerate(interval_tail_group):
        ok_name = f"cells_{n}_W17_i{idx}_withTail_ok" if grp is not None else f"cells_{n}_W17_i{idx}_ok"
        lines.append(f"  · exact {ok_name}")
    lines.append("")

    # Prime certificates & Flagship endpoints
    for ep_name, _ in ENDPOINTS_BY_N[n]:
        ep = endpoints[ep_name]
        plist_s = "[" + ", ".join(str(q) for q in ep["primes"]) + "]"
        lines.append(f"def primeCert_{n}_W17_baseLcm_{ep_name} : W17QuarticPrimeCert where")
        lines.append(f"  D := {BASE_LCM_D}")
        lines.append(f"  B_cert := B_target_{n}_W17")
        lines.append(f"  primes := {plist_s}")
        lines.append(f"  m_c := {ep['m_c']}")
        lines.append(f"  k_c := {ep['k_c']}")
        lines.append(f"  c_c := {ep['c_c']}")
        lines.append(f"  d_c := {ep['d_c']}")
        lines.append(f"  modulus := {ep['modulus']}")
        lines.append("")
        lines.append("set_option maxHeartbeats 2000000 in")
        lines.append(f"theorem primeCert_{n}_W17_baseLcm_{ep_name}_ok :")
        lines.append(f"    primeCert_{n}_W17_baseLcm_{ep_name}.check = true := by")
        lines.append("  decide +kernel")
        lines.append("")
        lines.append(
            f"/-- End-to-end `LonelyRunnerPosInt {n}` Wave D4 `Mix(.50, 1/4)` + `Coloop λ-Shift` + `Vor2D` + "
            f"`SpecConeV3` + `GenumCapsW16HighR6` Track `G` `baseLcm` endpoint `{ep_name}` "
            f"(`D = {BASE_LCM_D}`, `B_scen = {float(b_scen):.4f}`, `B_target = {float(b_target):.4f}`, "
            f"`{ep['dp_count']}` DP primes in `[{ep['primes'][0]}..{ep['primes'][-1]}]`). -/"
        )
        lines.append(f"theorem lonelyRunnerPosInt_W17Quartic_{n}_baseLcm_{ep_name}")
        lines.append(f"    (hgen : GenumCaps.HasRelationCellCaps {n} GenumCapsW16HighR6.genumCaps{n}_w16)")
        lines.append(f"    (hsc : HasCapSound {n} RelationCapsSpecConeV3.scCapConeV3_{n})")
        lines.append(
            f"    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → {BASE_LCM_D} ∣ speedProd v)"
        )
        lines.append(
            f"    (hq : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → "
            f"∀ q ∈ primeCert_{n}_W17_baseLcm_{ep_name}.primes.toFinset, q ∣ speedProd v)"
        )
        lines.append("    (S_stages : WIntervalCellsLinHkz3 → ℕ)")
        lines.append("    (F_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : { c : CellRowHkz3 // c ∈ t.rows }, Fin c.1.m → ℚ)")
        lines.append("    (hF_end : ∀ t c, F_stage t (S_stages t) c = LinearMetricW.listToFin c.1.m c.1.Fs)")
        lines.append(
            f"    (hcell : HasCapSound {n} w17Cap_{n} → ∀ t ∈ tables_{n}_W17, ∀ v : Fin {n} → ℕ, ∀ k₀ : Fin {n}, (∀ i, v i ≤ v k₀) →"
        )
        lines.append("      IsCounterexample v → IsPrimitive v →")
        lines.append("      (t.lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) →")
        lines.append("      totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →")
        lines.append(
            f"      (primeCert_{n}_W17_baseLcm_{ep_name}.D * ∏ q ∈ primeCert_{n}_W17_baseLcm_{ep_name}.primes.toFinset, q) ∣ speedProd v →"
        )
        lines.append(f"      (B_target_{n}_W17 : ℝ) ≤ Real.log (speedProd v : ℝ) →")
        lines.append("      ∃ (c : { c : CellRowHkz3 // c ∈ t.rows }) (tVor : Fin c.1.m → ℝ),")
        lines.append("        SectionBoundHoldsVor2D v c.1.r c.1.m c.1.X tVor ∧")
        lines.append("        (∀ j : Fin c.1.m, (F_stage t 0 c j : ℝ) ≤ tVor j) ∧")
        lines.append(f"        (∀ s < S_stages t, (B_target_{n}_W17 : ℝ) ≤ Real.log (speedProd v : ℝ) →")
        lines.append("          (∀ j : Fin c.1.m, (F_stage t s c j : ℝ) ≤ tVor j) →")
        lines.append("          (∀ j : Fin c.1.m, (F_stage t (s + 1) c j : ℝ) ≤ tVor j))) :")
        lines.append(f"    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=")
        lines.append(
            f"  lonelyRunnerPosInt_W17Quartic_of_primeCert (by omega) w17Cap_{n} (hasCapSound_w17Cap_{n} hgen hsc) "
            f"tables_{n}_W17 B_target_{n}_W17 B_scen_{n}_W17 primeCert_{n}_W17_baseLcm_{ep_name} "
            f"primeCert_{n}_W17_baseLcm_{ep_name}_ok le_rfl B_scen_le_target_{n}_W17 "
            f"tables_{n}_W17_cover tables_{n}_W17_all_ok hD hq S_stages F_stage hF_end hcell"
        )
        lines.append("")

    lines.append(f"end Track_{n}_G_W17Quartic_baseLcm")
    lines.append("")
    lines.append(f"end LonelyRunner.{mod_name}")
    lines.append("")
    return "\n".join(lines)


# ==============================================================================
# 10. Top-Level Driver for `k = 20, 21`
# ==============================================================================


def run_for_k(k: int, workers: int, dry_run: bool = False) -> Dict[str, Any]:
    t0 = time.time()
    n = k - 1
    max_j = n - 5
    print(f"\n=== Wave D4 Quartic+Coloop Emitter: k = {k} (n = {n}), workers = {workers} ===", flush=True)

    w16_list, sc_list, active_caps = build_combined_caps(n)
    print(f"  Loaded {len(w16_list)} GenumCapsW16HighR6 entries, {len(sc_list)} SpecConeV3 entries -> {len(active_caps)} active cells", flush=True)

    calc_table = synthesize_calc_table_for_n(n)
    print(f"  Synthesized {len(calc_table)} exact calculus H_W base certs ({time.time() - t0:.1f}s)", flush=True)

    grid = build_w_grid_for_n(n)
    print(f"  Solving {len(grid)} Main W-intervals across [1/2, {n}/2] with {workers} workers...", flush=True)
    work_items = [(n, lo, hi, sc, wfc, r_den, calc_table, active_caps) for (lo, hi, sc, wfc, r_den) in grid]
    if workers <= 1:
        intervals_data = [_solve_interval_worker(item) for item in work_items]
    else:
        with ProcessPoolExecutor(max_workers=workers) as ex:
            intervals_data = list(ex.map(_solve_interval_worker, work_items))

    b_main_max = max(idata["B_max"] for idata in intervals_data)
    b_cap = rat_ceil(float(b_main_max) + 1e-6, 10000)
    peak_idx = max(range(len(intervals_data)), key=lambda i: intervals_data[i]["B_max"])
    peak = intervals_data[peak_idx]
    print(
        f"  Main W-grid solved: B_main_max={float(b_main_max):.4f} "
        f"(peak=i{peak_idx} [{float(peak['lo']):.3f},{float(peak['hi']):.3f}] argmax={peak['argmax']}) "
        f"({time.time() - t0:.1f}s)",
        flush=True,
    )

    tail_branches = solve_tail_cascade_for_n(n, active_caps, b_cap, workers)
    b_tail_max = max(tb["B_max"] for tb in tail_branches)
    print(
        f"  Solved {len(tail_branches)} telescoping LagrangeTailCut2 branches: "
        f"B_tail_max={float(b_tail_max):.4f} ({time.time() - t0:.1f}s)",
        flush=True,
    )

    b_scen_raw = max(b_main_max, b_tail_max)
    # Round B_scen up cleanly to 4 decimal places (1/10000), and B_target = B_scen + 0.0100
    b_scen = rat_ceil(float(b_scen_raw) + 1e-6, 10000)
    while any(row["B'"] > b_scen for idata in intervals_data for row in idata["rows"]) or any(
        row["B'"] > b_scen for tb in tail_branches for row in tb["rows"]
    ):
        b_scen += Fraction(1, 10000)
    b_target = b_scen + Fraction(1, 100)  # +0.0100 margin

    tot_rpp_cells = sum(
        len(ca) + len(cb)
        for src in (intervals_data + tail_branches)
        for (_, rows_j) in src["rpp_by_j"].values()
        for (ca, cb) in rows_j
    )
    print(
        f"  SOLVED k={k}: B_scen={float(b_scen):.4f} ({b_scen}), B_target={float(b_target):.4f} ({b_target}), "
        f"peak=i{peak_idx} [{float(peak['lo']):.3f},{float(peak['hi']):.3f}] argmax={peak['argmax']}, "
        f"total R++ cells={tot_rpp_cells} ({time.time() - t0:.1f}s)",
        flush=True,
    )

    # Pick primes for all Track G baseLcm endpoints
    endpoints: Dict[str, Dict[str, Any]] = {}
    for ep_name, p_min in ENDPOINTS_BY_N[n]:
        ep = pick_primes_via_wbounds(k, b_target, BASE_LCM_D, p_min)
        endpoints[ep_name] = ep
        print(
            f"  Endpoint {ep_name} (p>={p_min}): DP={ep['dp_count']} primes (p_max={ep['dp_pmax']}, "
            f"log={ep['dp_log']:.4f}, cost={ep['dp_cost_m']:.2f}M) | "
            f"Consec={ep['consec_count']} (p_max={ep['consec_pmax']}, cost={ep['consec_cost_m']:.2f}M)",
            flush=True,
        )

    # Audit 100% Stage-2 closure across ALL Main intervals AND ALL tail branches via multi-step PDD+Dmax bootstrap:
    # n=19: 660 -> 633 -> B_target; n=20: 755 -> 725 -> 718 -> B_target
    dmax_tab = SUBSET_DMAX_TABLE[n]
    all_sources: List[Dict[str, Any]] = intervals_data + tail_branches
    min_nq = min(ep["modulus"] // BASE_LCM_D for ep in endpoints.values())
    bootstrap_chain: List[Fraction] = (
        [Fraction(660, 1), Fraction(633, 1), b_target]
        if n == 19
        else [Fraction(755, 1), Fraction(725, 1), Fraction(718, 1), b_target]
    )
    log_nq = math.log(min_nq)

    def _compute_gp_map(b_prior: Fraction) -> Dict[int, int]:
        out: Dict[int, int] = {}
        for k_cls in range(2, n):
            bonus_k = pdd_bonus_list(BASE_LCM_FACS, k_cls)
            log_base = log_nq + math.log(bonus_k)
            gp = max(2, int(math.ceil(math.exp((float(b_prior) + 0.05 - log_base) / (k_cls - 1)))))
            while (k_cls - 1) * math.log(gp) + log_base <= float(b_prior) + 0.01:
                gp += 1
            out[k_cls] = gp
        return out

    def _audit_stage2_step(b_prior: Fraction, b_step_tgt: Fraction, gp_map: Dict[int, int]) -> Tuple[int, int, int, int, float, float, Dict[Tuple[int, int], Tuple[float, int, int]], Dict[Tuple[int, int], Tuple[float, int, int]]]:
        tot = dmax_ok = pdd_ok = failed = 0
        min_dm = min_pm = 1e9
        w_dm: Dict[Tuple[int, int], Tuple[float, int, int]] = {}
        w_pm: Dict[Tuple[int, int], Tuple[float, int, int]] = {}
        g_f = 1.0 / (n + 1)
        bt_f = float(b_step_tgt)
        for sidx, src in enumerate(all_sources):
            w_lo_f, w_hi_f = float(src["lo"]), float(src["hi"])
            for j in range(1, max_j + 1):
                rj_f = float(src["rpp_by_j"][j][0])
                fj_f = float(src["f_by_j"][j])
                for k_cls in range(2, n - j + 1):
                    if math.sqrt(2.0) * rj_f <= 1.0 / (k_cls + 1) - g_f:
                        continue
                    e_rem = n - k_cls
                    for r in ACTIVE_RANKS:
                        tot += 1
                        lam_f = float(src["lam_by_r"][r])
                        closed_dmax = False
                        if e_rem < len(dmax_tab):
                            d_max = dmax_tab[e_rem]
                            log_val = check_stage2_fast_float(n, k_cls, r, j, d_max, w_lo_f, w_hi_f, fj_f, lam_f, bt_f)
                            margin = bt_f - log_val
                            if margin > 0.5:
                                closed_dmax = True
                                dmax_ok += 1
                                if margin < min_dm:
                                    min_dm = margin
                                key = (k_cls, r)
                                if key not in w_dm or log_val > w_dm[key][0]:
                                    w_dm[key] = (log_val, sidx, j)
                        if not closed_dmax:
                            gp = gp_map[k_cls]
                            log_val = check_stage2_fast_float(n, k_cls, r, j, gp - 1, w_lo_f, w_hi_f, fj_f, lam_f, bt_f)
                            margin = bt_f - log_val
                            if margin > 0.5:
                                pdd_ok += 1
                                if margin < min_pm:
                                    min_pm = margin
                                key = (k_cls, r)
                                if key not in w_pm or log_val > w_pm[key][0]:
                                    w_pm[key] = (log_val, sidx, j)
                            else:
                                failed += 1
        return tot, dmax_ok, pdd_ok, failed, min_dm, min_pm, w_dm, w_pm

    s2_total = s2_dmax_ok = s2_pdd_ok = s2_failed = 0
    min_dmax_margin = min_pdd_margin = 1e9
    worst_dmax_by_kr: Dict[Tuple[int, int], Tuple[float, int, int]] = {}
    worst_pdd_by_kr: Dict[Tuple[int, int], Tuple[float, int, int]] = {}
    for step_i, (b_pr, b_tg) in enumerate(zip(bootstrap_chain[:-1], bootstrap_chain[1:]), start=1):
        gp_step = _compute_gp_map(b_pr)
        st_tot, st_dm, st_pm, st_fail, st_mdm, st_mpm, w_dm, w_pm = _audit_stage2_step(b_pr, b_tg, gp_step)
        print(
            f"  Stage-2 Step {step_i} (B={float(b_pr):.1f} -> {float(b_tg):.4f}): total={st_tot}, "
            f"Dmax={st_dm} (min=+{st_mdm:.2f}), PDD={st_pm} (min=+{st_mpm:.2f}), FAILED={st_fail}",
            flush=True,
        )
        assert st_fail == 0, f"Stage-2 Step {step_i} had {st_fail} unclosed cases!"
        s2_total, s2_dmax_ok, s2_pdd_ok, s2_failed = st_tot, st_dm, st_pm, st_fail
        min_dmax_margin, min_pdd_margin = st_mdm, st_mpm
        worst_dmax_by_kr, worst_pdd_by_kr = w_dm, w_pm
    b0_prior = bootstrap_chain[-2]

    # Synthesize exact pure-kernel Stage2LagrangeDmaxRow witnesses for the tightest (k, r) pairs
    stage2_witnesses: List[Dict[str, Any]] = []
    sorted_kr = sorted(worst_dmax_by_kr.items(), key=lambda kv: -kv[1][0])
    selected_keys: List[Tuple[int, int]] = []
    seen_k = set()
    for (k_cls, r), _ in sorted_kr:
        if k_cls not in seen_k:
            selected_keys.append((k_cls, r))
            seen_k.add(k_cls)
    for (k_cls, r), _ in sorted_kr:
        if len(selected_keys) >= 16:
            break
        if (k_cls, r) not in selected_keys:
            selected_keys.append((k_cls, r))
    for k_cls, r in selected_keys:
        _, sidx, j = worst_dmax_by_kr[(k_cls, r)]
        src = all_sources[sidx]
        d_max = dmax_tab[n - k_cls]
        sw = synthesize_stage2_dmax_row(
            n, k_cls, r, j, d_max, src["lo"], src["hi"],
            src["f_by_j"][j], src["lam_by_r"][r], b_target, m_grid=256,
        )
        assert sw is not None, f"Exact Stage2 Dmax witness failed for n={n}, k={k_cls}, r={r}, src={sidx}, j={j}"
        stage2_witnesses.append(sw)

    # Synthesize exact Stage2LagrangePddRow witnesses covering EVERY PDD-failing k class + tightest overall
    stage2_pdd_witnesses: List[Dict[str, Any]] = []
    sorted_pdd_kr = sorted(worst_pdd_by_kr.items(), key=lambda kv: -kv[1][0])
    sel_pdd: List[Tuple[int, int]] = []
    seen_pk = set()
    for (k_cls, r), _ in sorted_pdd_kr:
        if k_cls not in seen_pk:
            sel_pdd.append((k_cls, r))
            seen_pk.add(k_cls)
    for (k_cls, r), _ in sorted_pdd_kr:
        if len(sel_pdd) >= 16:
            break
        if (k_cls, r) not in sel_pdd:
            sel_pdd.append((k_cls, r))
    for k_cls, r in sel_pdd:
        _, sidx, j = worst_pdd_by_kr[(k_cls, r)]
        src = all_sources[sidx]
        pw = synthesize_stage2_pdd_row(
            n, k_cls, r, j, min_nq, BASE_LCM_FACS,
            src["lo"], src["hi"], src["f_by_j"][j], src["lam_by_r"][r],
            b0_prior, b_target, m_grid=256,
        )
        assert pw is not None, f"Stage2 PDD failed for n={n}, k={k_cls}, r={r}, src={sidx}, j={j}"
        stage2_pdd_witnesses.append(pw)

    pdd_min_ex = min(w["margin"] for w in stage2_pdd_witnesses) if stage2_pdd_witnesses else 0.0
    print(
        f"  Synthesized {len(stage2_witnesses)} exact Dmax witnesses "
        f"(min exact margin=+{min(w['margin'] for w in stage2_witnesses):.2f} nats) "
        f"and {len(stage2_pdd_witnesses)} exact PDD witnesses "
        f"(min exact margin=+{pdd_min_ex:.2f} nats) ({time.time() - t0:.1f}s)",
        flush=True,
    )

    if not dry_run:
        lean_src = emit_lean_module(
            k, n, w16_list, sc_list, calc_table, tail_branches,
            intervals_data, stage2_witnesses, stage2_pdd_witnesses,
            b_scen, b_target, endpoints,
        )
        out_path = SIEVE_DIR / f"StagedCellsW17Quartic{k}.lean"
        out_path.write_text(lean_src)
        print(f"  Wrote {out_path} ({len(lean_src.splitlines())} lines, {len(lean_src) / 1024:.1f} KiB)", flush=True)

    return {
        "k": k, "n": n,
        "B_scen": float(b_scen), "B_scen_q": str(b_scen),
        "B_target": float(b_target), "B_target_q": str(b_target),
        "B_main_max": float(b_main_max),
        "B_tailcut_max": float(b_tail_max),
        "n_intervals": len(intervals_data),
        "n_tail_branches": len(tail_branches),
        "n_active_cells": len(active_caps),
        "tot_rpp_cells": tot_rpp_cells,
        "peak_interval": [float(peak["lo"]), float(peak["hi"])],
        "peak_argmax": list(peak["argmax"]),
        "stage2_total": s2_total,
        "stage2_dmax_ok": s2_dmax_ok,
        "stage2_pdd_ok": s2_pdd_ok,
        "stage2_failed": s2_failed,
        "stage2_exact_dmax_witnesses": len(stage2_witnesses),
        "stage2_exact_pdd_witnesses": len(stage2_pdd_witnesses),
        "stage2_min_exact_margin": min(w["margin"] for w in stage2_witnesses) if stage2_witnesses else None,
        "stage2_pdd_min_exact_margin": pdd_min_ex if stage2_pdd_witnesses else None,
        "endpoints": {
            ep_name: {
                "p_min": ep["p_min"],
                "dp_count": ep["dp_count"], "dp_pmax": ep["dp_pmax"],
                "dp_log": ep["dp_log"], "dp_cost_m": ep["dp_cost_m"],
                "consec_count": ep["consec_count"], "consec_pmax": ep["consec_pmax"],
                "consec_log": ep["consec_log"], "consec_cost_m": ep["consec_cost_m"],
                "m_c": ep["m_c"], "k_c": ep["k_c"], "c_c": ep["c_c"], "d_c": ep["d_c"],
            }
            for ep_name, ep in endpoints.items()
        },
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Emit StagedCellsW17Quartic20.lean and StagedCellsW17Quartic21.lean")
    ap.add_argument("--k", type=int, nargs="+", default=[20, 21], choices=[20, 21], help="k values to emit")
    ap.add_argument("--workers", type=int, default=4, help="Parallel worker count (capped at <= 4)")
    ap.add_argument("--dry-run", action="store_true", help="Compute and verify without writing Lean files")
    ap.add_argument("--summary-json", type=str, default="", help="Optional path to dump JSON summary")
    args = ap.parse_args()
    workers = max(1, min(args.workers, 4))
    summary = {}
    for k in args.k:
        summary[str(k)] = run_for_k(k, workers=workers, dry_run=args.dry_run)
    if args.summary_json:
        Path(args.summary_json).write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    main()
