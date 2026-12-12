#!/usr/bin/env python3
"""Deterministic 100%-sound, zero-hcell, zero-hcone pure-kernel emitter for k = 18 (n = 17, Track G):
`LonelyRunner/Sieve/StagedCellsW17Sound18.lean`.

Targets `LonelyRunner.QuarticIgnitionBridge` (`8ae0182`) + `SpecConeSound.scCapConeV3_17Full_sound`
(`7830429`) + `GenumCapsW15R6.genumCaps17_w15`, achieving `B_target <= 483.30` with:
  1. Un-pooled `HKZ-3` track (`mode := .hkz3`, `etaSq = 1`, `checkCellRowHkz3`),
  2. Fast 30-tangent sound coloop-bounded `R++` (`QuarticRppKindIgnition.tang`,
     `s <= min(j - 1, n - a_supp)`, NEVER dropping `s = 0`),
  3. Lever `L5b` Coloop-Complement (auto-skipping diagonal `k = n - j` whenever `sMax < j`),
  4. Lever `L5a` `W`-Complement (`wComplDmax`, `wComplPdd`),
  5. Global 2-round descending-`B` ladder (`GlobalIgnitionLadderValid`: Round 0 coarse 4-interval
     pre-bound + Round 1 fine `W`-grid reaching `B_target <= 483.30`),
  6. Raised odd-Hadamard `r_hi = 12` with explicit `overflowCell` `(r = 12, dCell = 17^12, sMax = 4)`,
  7. Modular `checkWIntervalChainIgnition_of_parts` + pure-kernel `GlobalIgnitionLadderValid_mono_pdd`
     transfer from `NQ_floor_17` discharging `of_primeCert_general`, `of_primeCert`, and all 4
     concrete endpoints (`p_gt_18`, `p_ge_163`, `p_ge_211`, `p_ge_257`) via
     `QuarticIgnitionBridge.lonelyRunnerPosInt_W17Ignition_ladder_primeCert_uncond`
     (ZERO `hcell`, ZERO `hcone`!).

Python 3.9+ clean, zero external dependencies, <= 4 workers.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import lru_cache
import json
import math
import os
from pathlib import Path
import re
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
SIEVE_DIR = REPO_ROOT / "LonelyRunner" / "Sieve"
GENUM_CAPS_LEAN = SIEVE_DIR / "GenumCaps.lean"
SPEC_CONE_V3_LEAN = SIEVE_DIR / "RelationCapsSpecConeV3.lean"
OUT_LEAN_DEFAULT = SIEVE_DIR / "StagedCellsW17Sound18.lean"

N_DIM = 17
K_RUNNERS = 18
R_HI = 12
D_BASE = 12252240  # lcm(1..17)
FACS_BASE: List[Tuple[int, int]] = [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)]
SUBSET_DMAX_17: List[int] = [1, 1, 2, 4, 8, 24, 80]
HKZ3_SCALE = 100000000

HKZ3_CERT_NUM16: List[int] = [
    1, 49, 35823, 738717, 1028879, 749338867,
    1737500, 50767708, 1852559191, 84149659974,
    4746203859144, 332274225323762, 28875843235296767,
    3117595285750683081, 418587598521110169008, 69978243607628398543942,
]
HKZ3_CERT_DEN16: List[int] = [
    1, 12, 1250, 2500, 250, 10000,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
]
LOG_HKZ3: List[float] = [0.0] + [
    math.log(HKZ3_CERT_NUM16[L - 1] / HKZ3_CERT_DEN16[L - 1]) for L in range(1, 17)
]

W15_OVERRIDES_17: Dict[Tuple[int, int], int] = {
    (5, 7): 272,
    (5, 8): 669,
    (5, 9): 1021,
    (5, 10): 1149,
    (5, 11): 1349,
    (5, 12): 1406,
    (6, 8): 8199,
    (6, 9): 17499,
    (6, 10): 27999,
}


# ==============================================================================
# 1. Exact Cap Table Loader (`scCapConeV3_17Full` /\ `genumCaps17_w15`)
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
    out: List[Tuple[int, int, int]] = []
    for rm in re.finditer(r"\{\s*r\s*:=\s*(\d+)\s*,\s*a\s*:=\s*(\d+)\s*,\s*maxg\s*:=\s*(\d+)\s*\}", m.group(1)):
        out.append((int(rm.group(1)), int(rm.group(2)), int(rm.group(3))))
    return out


def load_w15_genum_caps_17() -> Dict[Tuple[int, int], int]:
    base = parse_cell_cap_list(GENUM_CAPS_LEAN, "genumCaps17_clean")
    mp: Dict[Tuple[int, int], int] = {}
    for r, a, mg in base:
        mp[(r, a)] = W15_OVERRIDES_17.get((r, a), mg)
    if len(mp) != 30:
        raise ValueError(f"Expected 30 genumCaps17_w15 entries, got {len(mp)}")
    return mp


def parse_sc_cap_cone_v3_17() -> Dict[Tuple[int, int], int]:
    txt = SPEC_CONE_V3_LEAN.read_text()
    m = re.search(
        r"def scCapConeV3_17\s*\(r a : ℕ\) : ℕ :=\s*match r with(.*?)\|\s*_ => 0",
        txt,
        re.S,
    )
    if m is None:
        raise ValueError("Could not find scCapConeV3_17")
    mp: Dict[Tuple[int, int], int] = {}
    for line in m.group(1).splitlines():
        rm = re.search(r"\|\s*(\d+)\s*=>\s*lookupCap\s+a\s*\[(.*?)\]", line)
        if rm:
            r_val = int(rm.group(1))
            for am in re.finditer(r"\(\s*(\d+)\s*,\s*(\d+)\s*\)", rm.group(2)):
                mp[(r_val, int(am.group(1)))] = int(am.group(2))
    assert len(mp) == 76, f"Expected 76 scCapConeV3_17 entries, got {len(mp)}"
    return mp


def load_cap_sound_17() -> Dict[Tuple[int, int], int]:
    """Exact mirror of `capSound17 r a = min (scCapConeV3_17Full r a) (capFromList genumCaps17_w15 scCapConeV3_17Full r a)`."""
    sc = parse_sc_cap_cone_v3_17()
    gm = load_w15_genum_caps_17()
    caps: Dict[Tuple[int, int], int] = {}
    for r in range(1, R_HI + 1):
        for a in range(r + 1, N_DIM + 1):
            base = sc.get((r, a), 0) if r <= 11 else (a ** r)
            gval = gm.get((r, a), base)
            d = min(base, gval)
            if d > 0:
                caps[(r, a)] = d
    return caps


# ==============================================================================
# 2. Exact Rational Primitives Mirroring Lean 100% Bit-for-Bit
# ==============================================================================


def fmt_rat_lean(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    den = q.denominator
    k10 = 0
    while den % 10 == 0:
        den //= 10
        k10 += 1
    if k10 >= 6:
        den_s = f"(10 ^ {k10})" if den == 1 else f"({den} * 10 ^ {k10})"
        return f"(({q.numerator} : ℚ) / {den_s})"
    return f"(({q.numerator} : ℚ) / {q.denominator})"


def rat_floor(x: float, den: int) -> Fraction:
    return Fraction(int(math.floor(x * den)), den)


def rat_ceil(x: float, den: int) -> Fraction:
    return Fraction(int(math.ceil(x * den)), den)


def log_frac(q: Fraction) -> float:
    return math.log(q.numerator) - math.log(q.denominator)


def rat_ceil_sig(q: Fraction, sig: int = 7) -> Fraction:
    """Round a positive Fraction upward to a compact rational with ~sig significant digits (overflow-safe)."""
    if q <= 0:
        return Fraction(1, 10 ** sig)
    exp10 = int(math.floor(log_frac(q) / math.log(10.0)))
    shift = sig - 1 - exp10
    if shift >= 0:
        den = 10 ** shift
        num = (q.numerator * den + q.denominator - 1) // q.denominator
        res = Fraction(num, den)
    else:
        step = 10 ** (-shift)
        q_int = (q.numerator + q.denominator * step - 1) // (q.denominator * step)
        res = Fraction(q_int * step, 1)
    assert res >= q
    return res


def speed_weight_quartic_tq(t: Fraction) -> Fraction:
    return 1 + t


def rpp_w_quartic_tq(t: Fraction) -> Fraction:
    return (t ** 8) / (1 + t)


def hi_quartic_q(t: Fraction) -> Fraction:
    return (t ** 8) * (8 + 7 * t) / ((1 + t) ** 2)


def h_out_quartic_q(t: Fraction) -> Fraction:
    return (t ** 8) * (8 + 7 * t) / (1 + t)


def psi_quartic_q(t: Fraction) -> Fraction:
    return (t ** 7) * (64 + 111 * t + 49 * t * t) / (1 + t)


def jensen_alpha_quartic_q(t0: Fraction) -> Fraction:
    return 8 * ((1 + t0) ** 2) / (8 + 7 * t0)


def jensen_beta_quartic_q(t0: Fraction) -> Fraction:
    return (t0 ** 9) / (8 + 7 * t0)


def taylor_exp_lo_step_q(y: Fraction) -> Fraction:
    return 1 + y + (y * y) / 2 + (y ** 3) / 6 + (y ** 4) / 24


def taylor_exp_lo_q(k_steps: int, x: Fraction) -> Fraction:
    return taylor_exp_lo_step_q(x / k_steps) ** k_steps


def taylor_exp_neg_lo_step_q(y: Fraction) -> Fraction:
    return 1 - y + (y * y) / 2 - (y ** 3) / 6 + (y ** 4) / 24 - (y ** 5) / 120


def find_t_ceil_w_quartic(m_grid: int, w_num: int, w_den: int) -> int:
    """Exact mirror of `QuarticSharpCore.findTCeilWQuartic`."""
    if w_den <= 2 * w_num:
        return m_grid
    lo, hi = 0, m_grid
    m7 = (m_grid ** 7)
    for _ in range(15):
        if hi <= lo:
            return hi
        mid = (lo + hi) // 2
        if w_num * m7 * (m_grid + mid) <= (mid ** 8) * w_den:
            hi = mid
        else:
            lo = mid + 1
    return hi


@lru_cache(maxsize=65536)
def q_quartic_of_w_up_q(m_grid: int, w_target: Fraction) -> Fraction:
    """Exact mirror of `QuarticSharpCore.qQuarticOfWUpQ`."""
    if m_grid == 0:
        return Fraction(2, 1)
    if w_target <= 0:
        return Fraction(1, 1)
    m = find_t_ceil_w_quartic(m_grid, w_target.numerator, w_target.denominator)
    return Fraction(m_grid + m, m_grid)


def q_prod_cap_w_quartic(m_grid: int, w_hi: Fraction, r: int) -> Fraction:
    """Exact mirror of `QuarticSharpCore.qProdCapWQuartic`."""
    if r == 0:
        return Fraction(1, 1)
    if r == 1:
        return Fraction(2, 1)
    s = r - 1
    w_avg = max(Fraction(0, 1), min(Fraction(1, 2), (w_hi - Fraction(1, 2)) / s))
    return Fraction(2, 1) * (q_quartic_of_w_up_q(m_grid, w_avg) ** s)


def th2_quartic_w_q(m_grid: int, j: int, w_hi: Fraction, fj: Fraction, eta_sq: Fraction) -> Fraction:
    """Exact mirror of `QuarticSharpCore.th2QuarticW`."""
    return q_prod_cap_w_quartic(m_grid, w_hi, j) * ((fj / j) ** j) / eta_sq


def flag_fdelta_zero_q(n: int, j: int) -> Fraction:
    """Exact mirror of `Staged.flagFdelta n j 0`."""
    r = Fraction(1, n + 1 - j) - Fraction(1, n + 1)
    return 4 * r * r


def flag_c_q(n: int, j: int) -> Fraction:
    if j == 0:
        return Fraction(0, 1)
    return flag_fdelta_zero_q(n, j) - (flag_fdelta_zero_q(n, j - 1) if j > 1 else Fraction(0, 1))


def flag_k_q(n: int) -> Fraction:
    p = Fraction(1, 1)
    for j in range(1, n):
        p *= flag_c_q(n, j)
    return p


def flag_tau_q(n: int, r: int) -> Fraction:
    p = Fraction(1, 1)
    for j in range(n - r, n):
        p *= flag_c_q(n, j)
    return p


def cell_ratio_hkz3_q(n: int, r: int, m: int, x_q: Fraction, p_last_q: Fraction) -> Fraction:
    """Exact mirror of `GenumCapsExtra.cellRatioHkz3`."""
    # Exact algebraic identity: flagTau(n,r) * prod_{j=1..m} flagC(n,j) / flagK(n) == 1 when m + r == n - 1
    assert m + r == n - 1
    return x_q / (4 * n * n * p_last_q)


def pdd_exp_nat(vp: int, k: int) -> int:
    """Exact mirror of `PddWaste.pddExpNat`."""
    acc = vp
    for a in range(vp + 1):
        val = max(k * a, vp) - (k - 1) * a
        if val < acc:
            acc = val
    return acc


def pdd_bonus_list(facs: Sequence[Tuple[int, int]], k: int) -> int:
    acc = 1
    for p, vp in facs:
        acc *= p ** pdd_exp_nat(vp, k)
    return acc


@lru_cache(maxsize=2048)
def _e_lo_pow_pair(m: int) -> Tuple[int, int]:
    """Exact reduced numerator/denominator of `(2718281828 / 1000000000) ^ m` with ZERO repeated pow/gcd."""
    return 679570457 ** m, 250000000 ** m


@lru_cache(maxsize=2048)
def _e_hi_pow_pair(m: int) -> Tuple[int, int]:
    """Exact `(13591409143 ^ m, 5000000000 ^ m)` cached by `m`."""
    return 13591409143 ** m, 5000000000 ** m


def check_rat_log_cert_q(n_exp: int, ratio_q: Fraction, b_q: Fraction, m: int, t: int, r_q: Fraction) -> bool:
    """Exact mirror of `StagedClosure.checkRatLogCert` (pure-int cross-multiply, zero big-gcd)."""
    if not (ratio_q > 0 and r_q >= 0 and Fraction(m) + r_q <= 2 * b_q):
        return False
    tail = Fraction(0, 1)
    fact = 1
    r_pow = Fraction(1, 1)
    for i in range(t):
        if i > 0:
            fact *= i
            r_pow *= r_q
        tail += r_pow / fact
    e_num, e_den = _e_lo_pow_pair(m)
    l_num = ratio_q.numerator ** n_exp
    l_den = ratio_q.denominator ** n_exp
    return l_num * e_den * tail.denominator < e_num * tail.numerator * l_den


def synth_rat_log_cert(n_exp: int, ratio_q: Fraction, b_q: Fraction) -> Tuple[int, int, Fraction]:
    """Synthesize a compact `(m, t, r)` passing `checkRatLogCert n_exp ratio_q b_q`."""
    assert ratio_q > 0
    two_b = 2 * b_q
    m = int(math.floor(float(two_b)))
    rem = two_b - m
    # Try compact denominators for r first so Lean decide +kernel stays blazing fast
    for den in (100, 1000, 10000, 0):
        if den == 0:
            r_q = rem
        else:
            r_q = Fraction(int(math.floor(float(rem) * den)), den)
        if r_q < 0:
            r_q = Fraction(0, 1)
        if r_q > rem:
            continue
        for t in (8, 12, 16, 20):
            if check_rat_log_cert_q(n_exp, ratio_q, b_q, m, t, r_q):
                return m, t, r_q
    # Fallback: try m - 1 with r ~ 1 + rem
    m2 = m - 1
    rem2 = two_b - m2
    for den in (100, 1000, 0):
        r_q = rem2 if den == 0 else Fraction(int(math.floor(float(rem2) * den)), den)
        for t in (12, 16, 22):
            if check_rat_log_cert_q(n_exp, ratio_q, b_q, m2, t, r_q):
                return m2, t, r_q
    raise RuntimeError(
        f"Failed synth_rat_log_cert: n_exp={n_exp}, log(ratio)*n/2={0.5*n_exp*log_frac(ratio_q):.6f}, B={float(b_q):.6f}"
    )


def check_pdd_log_cert_q(
    k: int, n_q: int, facs: Sequence[Tuple[int, int]], g_val: int, b_thresh: Fraction,
    m_c: int, k_c: int, c_c: int, d_c: int,
) -> bool:
    """Exact mirror of `QuarticFlagDispatchExt.checkPddLogCertQ`."""
    pdd_n = (g_val ** (k - 1)) * n_q * pdd_bonus_list(facs, k)
    if not (2 <= k and 1 <= g_val and 0 < d_c and 0 < pdd_n):
        return False
    if b_thresh + Fraction(k_c * c_c, d_c) > Fraction(m_c):
        return False
    eh_n, eh_d = _e_hi_pow_pair(m_c)
    return eh_n * (d_c ** k_c) < pdd_n * eh_d * ((c_c + d_c) ** k_c)


def synth_log_gt_cert(n_int: int, b_thresh: Fraction) -> Tuple[int, int, int, int]:
    """Synthesize compact `(m_c, k_c, c_c, d_c)` with `b_thresh + (k_c*c_c)/d_c <= m_c` and
    `13591409143^m_c * d_c^k_c < n_int * 5000000000^m_c * (c_c + d_c)^k_c`."""
    m_c = int(math.ceil(float(b_thresh)))
    gap = Fraction(m_c) - b_thresh
    if gap < 0:
        m_c += 1
        gap = Fraction(m_c) - b_thresh
    eh_n, eh_d = _e_hi_pow_pair(m_c)
    rhs_base = n_int * eh_d
    if eh_n < rhs_base:
        return m_c, 0, 0, 1
    for d_c in (100, 1000, 10000):
        for k_c in (1, 2, 4, 8, 16, 32, 64, 128, 256):
            c_c = int(math.floor(float(gap * d_c) / k_c))
            if c_c <= 0:
                continue
            if b_thresh + Fraction(k_c * c_c, d_c) > Fraction(m_c):
                c_c -= 1
            if c_c <= 0:
                continue
            if eh_n * (d_c ** k_c) < rhs_base * ((c_c + d_c) ** k_c):
                return m_c, k_c, c_c, d_c
    m_c2 = m_c + 1
    gap2 = Fraction(m_c2) - b_thresh
    eh_n2, eh_d2 = _e_hi_pow_pair(m_c2)
    rhs_base2 = n_int * eh_d2
    for d_c in (100, 1000, 10000):
        for k_c in (2, 4, 8, 16, 32, 64):
            c_c = int(math.floor(float(gap2 * d_c) / k_c))
            if c_c <= 0:
                continue
            if b_thresh + Fraction(k_c * c_c, d_c) > Fraction(m_c2):
                c_c -= 1
            if c_c <= 0:
                continue
            if eh_n2 * (d_c ** k_c) < rhs_base2 * ((c_c + d_c) ** k_c):
                return m_c2, k_c, c_c, d_c
    raise RuntimeError(
        f"Failed synth_log_gt_cert: log(n_int)={math.log(n_int):.6f}, b_thresh={float(b_thresh):.6f}"
    )


# ==============================================================================
# 3. Exact 1-Variable Calculus `QuarticHWEntry` Synthesizer (`hwTable`)
# ==============================================================================


def check_quartic_bot_calculus_neg(
    n: int, d_num: int, d_den: int,
    cb_num: int, cb_den: int, ci_num: int, ci_den: int,
    cert: Dict[str, Any],
) -> bool:
    if not (8 <= n and 0 < d_den and d_den <= d_num):
        return False
    if not (0 < cb_num and 0 < cb_den and 0 < ci_num and 0 < ci_den):
        return False
    mu_lo, mu_hi, k_mu = cert["muLo"], cert["muHi"], cert["kMu"]
    tb_l, tb_r, k_b = cert["tbL"], cert["tbR"], cert["kB"]
    ti_l, ti_r, k_i = cert["tiL"], cert["tiR"], cert["kI"]
    if not (0 <= mu_lo <= mu_hi and 0 < k_mu and 0 < k_b and 0 < k_i):
        return False
    if not (0 < tb_l <= tb_r <= 1 and 0 < ti_l <= ti_r <= 1):
        return False
    d_q = Fraction(d_num, d_den)
    step_mu = taylor_exp_neg_lo_step_q(mu_lo / k_mu)
    if not (step_mu > 0 and 1 <= d_q * (step_mu ** k_mu) and d_q <= taylor_exp_lo_q(k_mu, mu_hi)):
        return False
    if n * tb_l / (1 + tb_l) + n * mu_hi * hi_quartic_q(tb_l) > 8:
        return False
    if not (tb_r == 1 or n * tb_r / (1 + tb_r) + n * mu_lo * hi_quartic_q(tb_r) >= 8):
        return False
    if n * mu_hi * hi_quartic_q(ti_l) > 8:
        return False
    if not (ti_r == 1 or n * mu_lo * hi_quartic_q(ti_r) >= 8):
        return False
    cb_q = Fraction(cb_num, cb_den)
    ci_q = Fraction(ci_num, ci_den)
    if (cb_q ** n) * (tb_r ** 8) > (speed_weight_quartic_tq(tb_l) ** n) * (
        taylor_exp_lo_q(k_b, mu_lo * rpp_w_quartic_tq(tb_l)) ** n
    ):
        return False
    if (ci_q ** n) * (ti_r ** 8) > (taylor_exp_lo_q(k_i, mu_lo * rpp_w_quartic_tq(ti_l)) ** n):
        return False
    return True


def check_quartic_bot_calculus_pos(
    n: int, c_num: int, c_den: int,
    cb_num: int, cb_den: int, ci_num: int, ci_den: int,
    cert: Dict[str, Any],
) -> bool:
    if not (8 <= n and 0 < c_den and c_den <= c_num):
        return False
    if not (0 < cb_num and 0 < cb_den and 0 < ci_num and 0 < ci_den):
        return False
    lam_lo, lam_hi, k_lam = cert["lamLo"], cert["lamHi"], cert["kLam"]
    is_mono = cert["isMonoDec"]
    t_l, t_r, k_b = cert["tL"], cert["tR"], cert["kB"]
    if not (0 <= lam_lo <= lam_hi and 0 < k_lam and 0 < t_l <= t_r <= 1):
        return False
    c_q = Fraction(c_num, c_den)
    step_lam = taylor_exp_neg_lo_step_q(lam_lo / k_lam)
    if not (step_lam > 0 and 1 <= c_q * (step_lam ** k_lam) and c_q <= taylor_exp_lo_q(k_lam, lam_hi)):
        return False
    if (ci_num ** 2) * c_num > (ci_den ** 2) * c_den:
        return False
    if (cb_num ** 2) * c_num > 4 * (cb_den ** 2) * c_den:
        return False
    if is_mono:
        if lam_hi * psi_quartic_q(t_l) > 1:
            return False
        if not (t_r == 1 or lam_lo * psi_quartic_q(t_r) >= 1):
            return False
        if n * t_r / (1 + t_r) - 8 - n * lam_lo * hi_quartic_q(t_l) > 0:
            return False
        return True
    if not (0 < k_b and lam_hi * psi_quartic_q(t_l) <= 1):
        return False
    if n * t_l / (1 + t_l) - 8 - n * lam_lo * hi_quartic_q(t_l) > 0:
        return False
    if not (t_r == 1 or n * t_r / (1 + t_r) - 8 - n * lam_hi * hi_quartic_q(t_r) >= 0):
        return False
    step_b = taylor_exp_neg_lo_step_q(lam_hi * rpp_w_quartic_tq(t_r) / k_b)
    if step_b <= 0:
        return False
    cb_q = Fraction(cb_num, cb_den)
    if (cb_q ** n) * (t_r ** 8) > (speed_weight_quartic_tq(t_l) ** n) * ((step_b ** k_b) ** n):
        return False
    return True


def _bracket_log_rat(num: int, den: int) -> Tuple[Fraction, Fraction, int]:
    val = math.log(num / den)
    if val == 0.0:
        return Fraction(0, 1), Fraction(0, 1), 1
    k_steps = max(4, int(math.ceil(val * 6.0)))
    scale = 100000
    lo_n = max(0, int(math.floor(val * scale)) - 1)
    hi_n = int(math.ceil(val * scale)) + 1
    rat = Fraction(num, den)
    while True:
        step = taylor_exp_neg_lo_step_q(Fraction(lo_n, scale) / k_steps)
        if step > 0 and 1 <= rat * (step ** k_steps):
            break
        if step <= 0:
            k_steps *= 2
            continue
        if lo_n > 0:
            lo_n -= 1
        else:
            k_steps *= 2
    while rat > taylor_exp_lo_q(k_steps, Fraction(hi_n, scale)):
        if taylor_exp_lo_q(k_steps, Fraction(hi_n, scale)) < rat * Fraction(9999, 10000):
            k_steps += 2
        else:
            hi_n += 1
    return Fraction(lo_n, scale), Fraction(hi_n, scale), k_steps


def synth_quartic_calc_neg(n: int, d_num: int, d_den: int) -> Tuple[int, int, int, int, Dict[str, Any]]:
    t_den, c_den = 50000, 100000
    mu_lo, mu_hi, k_mu = _bracket_log_rat(d_num, d_den)
    mu_lo_f, mu_hi_f = float(mu_lo), float(mu_hi)

    def hb_f(t: float, mu: float) -> float:
        return n * t / (1.0 + t) + n * mu * (t ** 8) * (8.0 + 7.0 * t) / ((1.0 + t) ** 2)

    def hi_f(t: float, mu: float) -> float:
        return n * mu * (t ** 8) * (8.0 + 7.0 * t) / ((1.0 + t) ** 2)

    if hb_f(1.0, mu_hi_f) <= 8.0:
        tb_l = tb_r = Fraction(1, 1)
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
            tb_r = min(Fraction(1, 1), max(tb_l, rat_ceil(hi2, t_den)))
            while tb_r < 1 and n * tb_r / (1 + tb_r) + n * mu_lo * hi_quartic_q(tb_r) < 8:
                tb_r = min(Fraction(1, 1), tb_r + Fraction(1, t_den))

    if hi_f(1.0, mu_hi_f) <= 8.0:
        ti_l = ti_r = Fraction(1, 1)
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
            ti_r = min(Fraction(1, 1), max(ti_l, rat_ceil(hi2, t_den)))
            while ti_r < 1 and n * mu_lo * hi_quartic_q(ti_r) < 8:
                ti_r = min(Fraction(1, 1), ti_r + Fraction(1, t_den))

    k_b = max(4, int(math.ceil(float(mu_lo * rpp_w_quartic_tq(tb_l)) * 4.0)))
    k_i = max(4, int(math.ceil(float(mu_lo * rpp_w_quartic_tq(ti_l)) * 4.0)))
    exp_b = taylor_exp_lo_q(k_b, mu_lo * rpp_w_quartic_tq(tb_l))
    exp_i = taylor_exp_lo_q(k_i, mu_lo * rpp_w_quartic_tq(ti_l))

    cb_q = max(Fraction(1, c_den), rat_floor((float(speed_weight_quartic_tq(tb_l)) * float(exp_b)) / (float(tb_r) ** (8.0 / n)), c_den))
    while (cb_q ** n) * (tb_r ** 8) > (speed_weight_quartic_tq(tb_l) ** n) * (exp_b ** n):
        cb_q -= Fraction(1, c_den)
    ci_q = max(Fraction(1, c_den), rat_floor(float(exp_i) / (float(ti_r) ** (8.0 / n)), c_den))
    while (ci_q ** n) * (ti_r ** 8) > (exp_i ** n):
        ci_q -= Fraction(1, c_den)

    cert: Dict[str, Any] = {
        "muLo": mu_lo, "muHi": mu_hi, "kMu": k_mu,
        "tbL": tb_l, "tbR": tb_r, "kB": k_b,
        "tiL": ti_l, "tiR": ti_r, "kI": k_i,
    }
    assert check_quartic_bot_calculus_neg(n, d_num, d_den, cb_q.numerator, cb_q.denominator, ci_q.numerator, ci_q.denominator, cert)
    return cb_q.numerator, cb_q.denominator, ci_q.numerator, ci_q.denominator, cert


def synth_quartic_calc_pos(n: int, c_num: int, c_den: int) -> Tuple[int, int, int, int, Dict[str, Any]]:
    t_den, c_scale = 50000, 100000
    lam_lo, lam_hi, k_lam = _bracket_log_rat(c_num, c_den)
    lam_lo_f, lam_hi_f = float(lam_lo), float(lam_hi)
    c_f = c_num / c_den

    ci_q = max(Fraction(1, c_scale), rat_floor(c_f ** (-0.5), c_scale))
    while (ci_q.numerator ** 2) * c_num > (ci_q.denominator ** 2) * c_den:
        ci_q -= Fraction(1, c_scale)
    cb_end = max(Fraction(1, c_scale), rat_floor(2.0 * (c_f ** (-0.5)), c_scale))
    while (cb_end.numerator ** 2) * c_num > 4 * (cb_end.denominator ** 2) * c_den:
        cb_end -= Fraction(1, c_scale)

    def psi_f(t: float) -> float:
        return (t ** 7) * (64.0 + 111.0 * t + 49.0 * t * t) / (1.0 + t)

    def phi_f(t: float, lam: float) -> float:
        return n * t / (1.0 + t) - 8.0 - n * lam * (t ** 8) * (8.0 + 7.0 * t) / ((1.0 + t) ** 2)

    if lam_hi_f * psi_f(1.0) <= 1.0:
        t_peak_hi = 1.0
    else:
        lo, hi = 1e-6, 1.0
        for _ in range(55):
            mid = 0.5 * (lo + hi)
            if lam_hi_f * psi_f(mid) <= 1.0:
                lo = mid
            else:
                hi = mid
        t_peak_hi = lo

    if phi_f(t_peak_hi, lam_lo_f) <= -1e-4:
        t_l = max(Fraction(1, t_den), rat_floor(t_peak_hi, t_den))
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
            t_r = min(Fraction(1, 1), max(t_l, rat_ceil(hi2, t_den)))
            while t_r < 1 and lam_lo * psi_quartic_q(t_r) < 1:
                t_r = min(Fraction(1, 1), t_r + Fraction(1, t_den))
        if n * t_r / (1 + t_r) - 8 - n * lam_lo * hi_quartic_q(t_l) <= 0:
            cert_m: Dict[str, Any] = {
                "lamLo": lam_lo, "lamHi": lam_hi, "kLam": k_lam,
                "isMonoDec": True, "tL": t_l, "tR": t_r, "kB": 4,
            }
            assert check_quartic_bot_calculus_pos(n, c_num, c_den, cb_end.numerator, cb_end.denominator, ci_q.numerator, ci_q.denominator, cert_m)
            return cb_end.numerator, cb_end.denominator, ci_q.numerator, ci_q.denominator, cert_m

    lo, hi = 1e-6, t_peak_hi
    for _ in range(55):
        mid = 0.5 * (lo + hi)
        if phi_f(mid, lam_lo_f) <= 0.0:
            lo = mid
        else:
            hi = mid
    t_l = max(Fraction(1, t_den), rat_floor(lo, t_den))
    while (lam_hi * psi_quartic_q(t_l) > 1) or (n * t_l / (1 + t_l) - 8 - n * lam_lo * hi_quartic_q(t_l) > 0):
        t_l = max(Fraction(1, t_den), t_l - Fraction(1, t_den))
    if phi_f(1.0, lam_hi_f) < 0.0 and phi_f(t_peak_hi, lam_hi_f) < 0.0:
        t_r = Fraction(1, 1)
    else:
        lo2, hi2 = float(t_l), t_peak_hi
        for _ in range(55):
            mid = 0.5 * (lo2 + hi2)
            if phi_f(mid, lam_hi_f) < 0.0:
                lo2 = mid
            else:
                hi2 = mid
        t_r = min(Fraction(1, 1), max(t_l, rat_ceil(hi2, t_den)))
        while t_r < 1 and n * t_r / (1 + t_r) - 8 - n * lam_hi * hi_quartic_q(t_r) < 0:
            t_r = min(Fraction(1, 1), t_r + Fraction(1, t_den))

    k_b = max(4, int(math.ceil(float(lam_hi * rpp_w_quartic_tq(t_r)) * 6.0)))
    step_b = taylor_exp_neg_lo_step_q(lam_hi * rpp_w_quartic_tq(t_r) / k_b)
    while step_b <= 0:
        k_b *= 2
        step_b = taylor_exp_neg_lo_step_q(lam_hi * rpp_w_quartic_tq(t_r) / k_b)
    cb_int = (float(speed_weight_quartic_tq(t_l)) * (float(step_b) ** k_b)) / (float(t_r) ** (8.0 / n))
    cb_q = min(cb_end, max(Fraction(1, c_scale), rat_floor(cb_int, c_scale)))
    while (cb_q ** n) * (t_r ** 8) > (speed_weight_quartic_tq(t_l) ** n) * ((step_b ** k_b) ** n):
        cb_q -= Fraction(1, c_scale)
    while (cb_q.numerator ** 2) * c_num > 4 * (cb_q.denominator ** 2) * c_den:
        cb_q -= Fraction(1, c_scale)

    cert_nm: Dict[str, Any] = {
        "lamLo": lam_lo, "lamHi": lam_hi, "kLam": k_lam,
        "isMonoDec": False, "tL": t_l, "tR": t_r, "kB": k_b,
    }
    assert check_quartic_bot_calculus_pos(n, c_num, c_den, cb_q.numerator, cb_q.denominator, ci_q.numerator, ci_q.denominator, cert_nm)
    return cb_q.numerator, cb_q.denominator, ci_q.numerator, ci_q.denominator, cert_nm


QUARTIC_CALC_NEG_BASES: List[Tuple[int, int]] = [
    (41, 40), (21, 20), (43, 40), (11, 10), (9, 8), (23, 20), (47, 40), (6, 5),
    (49, 40), (5, 4), (51, 40), (13, 10), (53, 40), (27, 20), (11, 8), (7, 5),
    (57, 40), (29, 20), (59, 40), (3, 2), (61, 40), (31, 20), (63, 40), (8, 5),
    (13, 8), (33, 20), (67, 40), (17, 10), (69, 40), (7, 4), (71, 40), (9, 5),
    (73, 40), (37, 20), (15, 8), (19, 10), (77, 40), (39, 20), (2, 1),
    (21, 10), (9, 4), (5, 2), (11, 4), (3, 1), (7, 2), (4, 1), (5, 1),
    (6, 1), (8, 1), (10, 1), (12, 1), (16, 1), (24, 1), (32, 1), (48, 1), (64, 1),
    (100, 1), (160, 1), (260, 1), (450, 1), (800, 1), (1500, 1), (3000, 1),
    (7000, 1), (16000, 1), (40000, 1),
]
QUARTIC_CALC_POS_BASES: List[Tuple[int, int]] = [
    (1, 1), (21, 20), (11, 10), (6, 5), (13, 10), (3, 2), (7, 4), (2, 1),
    (5, 2), (3, 1), (4, 1), (6, 1), (8, 1), (12, 1), (16, 1),
]


def build_calc_table_17() -> List[Dict[str, Any]]:
    rows: List[Dict[str, Any]] = []
    seen = set()
    for d_num, d_den in sorted(QUARTIC_CALC_NEG_BASES, key=lambda x: Fraction(x[0], x[1])):
        fr = Fraction(d_num, d_den)
        if ("neg", fr) in seen:
            continue
        seen.add(("neg", fr))
        cb_n, cb_d, ci_n, ci_d, cert = synth_quartic_calc_neg(N_DIM, fr.numerator, fr.denominator)
        rows.append({
            "tag": f"qcalc17_n{fr.numerator}_{fr.denominator}",
            "is_pos": False,
            "b_num": fr.numerator, "b_den": fr.denominator,
            "cb_n": cb_n, "cb_d": cb_d, "ci_n": ci_n, "ci_d": ci_d,
            "cert": cert,
        })
    for c_num, c_den in sorted(QUARTIC_CALC_POS_BASES, key=lambda x: Fraction(x[0], x[1])):
        fr = Fraction(c_num, c_den)
        if ("pos", fr) in seen:
            continue
        seen.add(("pos", fr))
        cb_n, cb_d, ci_n, ci_d, cert = synth_quartic_calc_pos(N_DIM, fr.numerator, fr.denominator)
        rows.append({
            "tag": f"qcalc17_p{fr.numerator}_{fr.denominator}",
            "is_pos": True,
            "b_num": fr.numerator, "b_den": fr.denominator,
            "cb_n": cb_n, "cb_d": cb_d, "ci_n": ci_n, "ci_d": ci_d,
            "cert": cert,
        })
    return rows


def check_rat_le_pow_nat(r_num: int, r_den: int, b_num: int, b_den: int, exp: Fraction) -> bool:
    return (
        0 < r_num and 0 < r_den and exp >= 0
        and (r_num ** exp.denominator) * (b_den ** exp.numerator)
        <= (b_num ** exp.numerator) * (r_den ** exp.denominator)
    )


def check_rat_le_w_div_pow_nat(e_num: int, e_den: int, d_num: int, d_den: int, w_end: Fraction, exp: Fraction) -> bool:
    return (
        0 < e_num and 0 < e_den and w_end > 0 and exp >= 0
        and (e_num ** exp.denominator) * (d_num ** exp.numerator) * (w_end.denominator ** exp.denominator)
        <= (w_end.numerator ** exp.denominator) * (e_den ** exp.denominator) * (d_den ** exp.numerator)
    )


def floor_rat_le_pow_nat(b_num: int, b_den: int, exp: Fraction, den: int = 100000) -> Tuple[int, int]:
    val = (b_num / b_den) ** float(exp)
    q = max(Fraction(1, den), rat_floor(val, den))
    while not check_rat_le_pow_nat(q.numerator, q.denominator, b_num, b_den, exp):
        q -= Fraction(1, den)
    return q.numerator, q.denominator


def floor_rat_le_w_div_pow_nat(
    d_num: int, d_den: int, w_ends: Sequence[Tuple[Fraction, Fraction]], den: int = 100000
) -> Tuple[int, int]:
    val = min(float(w) * ((d_num / d_den) ** (-float(exp))) for w, exp in w_ends)
    if val < 1e-4:
        den = max(den, int(10 ** (math.ceil(-math.log10(val)) + 5)))
    q = max(Fraction(1, den), rat_floor(val, den))
    while any(not check_rat_le_w_div_pow_nat(q.numerator, q.denominator, d_num, d_den, w, exp) for w, exp in w_ends):
        q -= Fraction(1, den)
        if q <= 0:
            den *= 10
            q = Fraction(1, den)
    return q.numerator, q.denominator


def best_t0_s2_lo(n: int, d_lo: Fraction) -> Tuple[int, int, int, int]:
    best_t0 = Fraction(0, 1)
    best_s2 = Fraction(1, 1)
    for k in range(0, 201):
        t0 = Fraction(k, 200)
        s2 = 1 + jensen_alpha_quartic_q(t0) * d_lo - (n - 1) * jensen_beta_quartic_q(t0)
        if s2 > best_s2:
            best_s2 = s2
            best_t0 = t0
    s2_q = rat_floor(float(best_s2), 100000)
    while s2_q > best_s2:
        s2_q -= Fraction(1, 100000)
    return best_t0.numerator, best_t0.denominator, s2_q.numerator, s2_q.denominator


def synth_hw_table_for_interval(
    n: int, ranks: Sequence[int], w_lo: Fraction, w_hi: Fraction, calc_table: Sequence[Dict[str, Any]]
) -> List[Dict[str, Any]]:
    """Synthesize and exact-verify `QuarticHWEntry` for every rank `r in ranks` on `[w_lo, w_hi]`."""
    d_lo = w_lo - Fraction(1, 2)
    d_hi = w_hi - Fraction(1, 2)
    t0_n, t0_d, s2_n, s2_d = best_t0_s2_lo(n, d_lo)
    s2_q = Fraction(s2_n, s2_d)

    # Precompute float power factors per calc row
    row_evals = []
    for row in calc_table:
        cb_f = row["cb_n"] / row["cb_d"]
        ci_f = row["ci_n"] / row["ci_d"]
        b_f = row["b_num"] / row["b_den"]
        if row["is_pos"]:
            r_lo_f = b_f ** float(d_lo)
            row_evals.append((row, True, cb_f, ci_f, r_lo_f, r_lo_f))
        else:
            e_min_f = min(float(w_lo) * (b_f ** (-float(d_lo))), float(w_hi) * (b_f ** (-float(d_hi))))
            r_hi_f = b_f ** (-float(d_hi))
            row_evals.append((row, False, cb_f, ci_f, e_min_f, r_hi_f))

    hw_entries: List[Dict[str, Any]] = []
    for r in ranks:
        best_val = -1.0
        best_choice: Optional[Tuple[str, Dict[str, Any]]] = None
        for row, is_pos, cb_f, ci_f, f_dir, f_sch in row_evals:
            if is_pos:
                val_dir = float(w_lo) * f_dir * (cb_f ** (n - r)) * (ci_f ** (r - 1))
                val_sch = float(s2_q) * f_sch * (cb_f ** (n - 1 - r)) * (ci_f ** r)
                if val_dir > best_val:
                    best_val = val_dir
                    best_choice = ("directPos", row)
                if val_sch > best_val:
                    best_val = val_sch
                    best_choice = ("schurPos", row)
            else:
                val_dir = f_dir * (cb_f ** (n - r)) * (ci_f ** (r - 1))
                val_sch = float(s2_q) * f_sch * (cb_f ** (n - 1 - r)) * (ci_f ** r)
                if val_dir > best_val:
                    best_val = val_dir
                    best_choice = ("directNeg", row)
                if val_sch > best_val:
                    best_val = val_sch
                    best_choice = ("schurNeg", row)
        assert best_choice is not None
        kind, row = best_choice
        cb_q = Fraction(row["cb_n"], row["cb_d"])
        ci_q = Fraction(row["ci_n"], row["ci_d"])
        if kind == "directPos":
            rn, rd = floor_rat_le_pow_nat(row["b_num"], row["b_den"], d_lo)
            rhs = w_lo * Fraction(rn, rd) * (cb_q ** (n - r)) * (ci_q ** (r - 1))
            assert check_rat_le_pow_nat(rn, rd, row["b_num"], row["b_den"], d_lo)
            params = (row["b_num"], row["b_den"], rn, rd, row["cb_n"], row["cb_d"], row["ci_n"], row["ci_d"])
        elif kind == "directNeg":
            en, ed = floor_rat_le_w_div_pow_nat(row["b_num"], row["b_den"], [(w_lo, d_lo), (w_hi, d_hi)])
            rhs = Fraction(en, ed) * (cb_q ** (n - r)) * (ci_q ** (r - 1))
            assert check_rat_le_w_div_pow_nat(en, ed, row["b_num"], row["b_den"], w_lo, d_lo)
            assert check_rat_le_w_div_pow_nat(en, ed, row["b_num"], row["b_den"], w_hi, d_hi)
            params = (row["b_num"], row["b_den"], en, ed, row["cb_n"], row["cb_d"], row["ci_n"], row["ci_d"])
        elif kind == "schurPos":
            rn, rd = floor_rat_le_pow_nat(row["b_num"], row["b_den"], d_lo)
            rhs = s2_q * Fraction(rn, rd) * (cb_q ** (n - 1 - r)) * (ci_q ** r)
            assert check_rat_le_pow_nat(rn, rd, row["b_num"], row["b_den"], d_lo)
            params = (t0_n, t0_d, s2_n, s2_d, row["b_num"], row["b_den"], rn, rd, row["cb_n"], row["cb_d"], row["ci_n"], row["ci_d"])
        else:
            rn, rd = floor_rat_le_w_div_pow_nat(row["b_num"], row["b_den"], [(Fraction(1, 1), d_hi)])
            rhs = s2_q * Fraction(rn, rd) * (cb_q ** (n - 1 - r)) * (ci_q ** r)
            assert check_rat_le_w_div_pow_nat(rn, rd, row["b_num"], row["b_den"], Fraction(1, 1), d_hi)
            params = (t0_n, t0_d, s2_n, s2_d, row["b_num"], row["b_den"], rn, rd, row["cb_n"], row["cb_d"], row["ci_n"], row["ci_d"])

        # Round H_val down to a clean rational (6-7 sig figs)
        h_f = float(rhs)
        exp10 = int(math.floor(math.log10(h_f)))
        shift = 6 - exp10
        if shift >= 0:
            den = 10 ** shift
            h_val = Fraction((rhs.numerator * den) // rhs.denominator, den)
        else:
            step = 10 ** (-shift)
            h_val = Fraction((rhs.numerator // (rhs.denominator * step)) * step, 1)
        assert 0 < h_val <= rhs
        hw_entries.append({
            "r": r,
            "H_val": h_val,
            "kind": kind,
            "params": params,
            "calc_tag": row["tag"],
        })
    return hw_entries


# ==============================================================================
# 4. Exact 30-Tangent `QuarticRppEntryIgnition` (`kind := .tang`) Synthesizer
# ==============================================================================

# Exact 30 rational tangent lines from `QuarticIgnitionBridge.quarticTangentSpecs`
QUARTIC_TANGENT_SPECS: List[Tuple[int, int, int, int, int, int]] = [
    (7, 10, 201, 125, 5441, 2000),
    (33, 50, 3147, 2000, 4003, 1000),
    (37, 50, 657, 400, 3781, 2000),
    (31, 50, 1539, 1000, 12079, 2000),
    (39, 50, 1677, 1000, 2681, 2000),
    (17, 25, 3181, 2000, 6581, 2000),
    (18, 25, 3251, 2000, 1131, 500),
    (16, 25, 389, 250, 9801, 2000),
    (19, 25, 83, 50, 397, 250),
    (4, 5, 3389, 2000, 142, 125),
    (3, 5, 3043, 2000, 937, 125),
    (41, 50, 3423, 2000, 387, 400),
    (21, 25, 1729, 1000, 827, 1000),
    (43, 50, 873, 500, 1419, 2000),
    (22, 25, 3527, 2000, 611, 1000),
    (9, 10, 3561, 2000, 66, 125),
    (93, 100, 3613, 2000, 427, 1000),
    (24, 25, 733, 400, 139, 400),
    (1, 1, 1867, 1000, 267, 1000),
    (14, 25, 1487, 1000, 23643, 2000),
    (13, 25, 581, 400, 19307, 1000),
    (12, 25, 567, 400, 1643, 50),
    (21, 50, 2731, 2000, 1999, 25),
    (9, 25, 2627, 2000, 5609, 25),
    (3, 10, 2523, 2000, 766, 1),
    (6, 25, 2419, 2000, 3464, 1),
    (9, 50, 463, 400, 24561, 1),
    (3, 25, 221, 200, 396019, 1),
    (3, 50, 421, 400, 47669532, 1),
    (1, 50, 407, 400, 99854115480, 1),
]
QUARTIC_TANGENTS_Q: List[Tuple[Fraction, Fraction]] = [
    (Fraction(a_n, a_d), Fraction(b_n, b_d)) for (_, _, a_n, a_d, b_n, b_d) in QUARTIC_TANGENT_SPECS
]
QUARTIC_TANGENTS_F: List[Tuple[float, float]] = [
    (a_n / a_d, b_n / b_d) for (_, _, a_n, a_d, b_n, b_d) in QUARTIC_TANGENT_SPECS
]


def check_quad_le_q(
    r2_4: Fraction, alpha: Fraction, b_slope: Fraction,
    rho: Fraction, c_slope: Fraction, lo: Fraction, hi: Fraction, rhs_sq: Fraction,
) -> bool:
    """Exact mirror of `QuarticIgnitionBridge.checkQuadLeQ`."""
    v_lo = (alpha + b_slope * lo) * (rho - c_slope * lo)
    v_hi = (alpha + b_slope * hi) * (rho - c_slope * hi)
    if r2_4 * v_lo > rhs_sq or r2_4 * v_hi > rhs_sq:
        return False
    if c_slope <= 0 or b_slope <= 0:
        return True
    num = b_slope * rho - alpha * c_slope
    den = 2 * b_slope * c_slope
    if lo * den < num < hi * den:
        s_val = alpha * c_slope + b_slope * rho
        return r2_4 * s_val * s_val <= 4 * b_slope * c_slope * rhs_sq
    return True


def check_tang_quad_pair_q(
    has_k0: bool, k: int, r_q: Fraction, rho: Fraction, c_slope: Fraction,
    lo: Fraction, hi: Fraction, rhs_sq: Fraction,
) -> bool:
    """Exact mirror of `QuarticIgnitionBridge.checkTangQuadPairQ`."""
    if hi < lo:
        return True
    r2_4 = 4 * r_q * r_q
    h_max = Fraction(0, 1) if rho - c_slope * lo <= 0 else (rho - c_slope * lo)
    if r2_4 * (2 * k) * h_max <= rhs_sq:
        return True
    if has_k0 and k == 1:
        return r2_4 * (2 * h_max) <= rhs_sq
    for a_q, b_q in QUARTIC_TANGENTS_Q:
        alpha = (2 + (k - 1) * a_q - b_q / 2) if has_k0 else (k * a_q)
        if check_quad_le_q(r2_4, alpha, b_q, rho, c_slope, lo, hi, rhs_sq):
            return True
    return False


def check_tang_edge_q(
    has_k0: bool, k: int, r_q: Fraction, w_hi: Fraction, h_up: Fraction, rhs_sq: Fraction,
) -> bool:
    """Exact mirror of `QuarticIgnitionBridge.checkTangEdgeQ`."""
    if k == 0:
        return True
    r2_4 = 4 * r_q * r_q
    if r2_4 * (2 * k) * h_up <= rhs_sq:
        return True
    if has_k0 and k == 1:
        return r2_4 * 2 * h_up <= rhs_sq
    w_rem = Fraction(0, 1) if w_hi <= Fraction(1, 2) else (w_hi - Fraction(1, 2))
    for a_q, b_q in QUARTIC_TANGENTS_Q:
        q_up = (2 + (k - 1) * a_q + b_q * w_rem) if has_k0 else (k * a_q + b_q * w_hi)
        if r2_4 * q_up * h_up <= rhs_sq:
            return True
    return False


def check_rpp_s0_tang_exact_q(
    n: int, j: int, r_q: Fraction, w_lo: Fraction, w_hi: Fraction,
) -> bool:
    """Exact mirror of `QuarticIgnitionBridge.checkRppS0TangQ`."""
    g = Fraction(1, n + 1)
    if not (r_q >= 0 and w_lo > 0 and w_lo <= w_hi):
        return False
    if 2 * n * g > j + 1:
        return False
    if not check_tang_edge_q(True, n, r_q, w_hi, Fraction(j, 1), (Fraction(j + 1, 1) - 2 * n * g) ** 2):
        return False
    c_slope = Fraction(1, 1) / w_hi
    for rho in range(2, j + 1):
        k_max = min(n - 1, n + rho - (j + 2))
        for k in range(1, k_max + 1):
            if k + j + 2 > n + rho:
                continue
            wg_min = max(Fraction(0, 1), w_lo - Fraction(n - k, 2))
            wg_max = min(Fraction(k, 2), w_hi)
            if wg_max < wg_min:
                continue
            if 2 * k * g > rho:
                return False
            rhs_sq = (Fraction(rho, 1) - 2 * k * g) ** 2
            if not check_tang_quad_pair_q(False, k, r_q, Fraction(rho, 1), c_slope, wg_min, min(wg_max, w_hi - Fraction(1, 2)), rhs_sq):
                return False
            if not check_tang_quad_pair_q(True, k, r_q, Fraction(rho, 1), c_slope, max(wg_min, Fraction(1, 2)), wg_max, rhs_sq):
                return False
    return True


def check_coloop_tang_cell_exact_q(
    n: int, j: int, s: int, r_q: Fraction, w_hi: Fraction,
    case_a: bool, wf_lo: Fraction, wf_hi: Fraction, lam: Fraction,
) -> bool:
    """Exact mirror of `QuarticIgnitionBridge.checkColoopLambdaTangCellQ`."""
    g = Fraction(1, n + 1)
    k_f = n - s
    if not (0 <= wf_lo <= wf_hi and wf_hi > 0 and 0 <= lam <= 1 and (lam == 0 or wf_lo > 0)):
        return False
    w_cap = max(Fraction(0, 1), min(Fraction(1, 2), w_hi - wf_lo)) if case_a else Fraction(1, 2)
    alpha = -(Fraction(1, 1) / w_hi) if lam == 0 else (lam * lam / wf_lo - ((1 - lam) ** 2) / w_hi)
    rhs_col = (Fraction(1, 2) - g) ** 2
    r2 = r_q * r_q
    if not case_a:
        if r2 * 2 > rhs_col or r2 * 2 * (1 + Fraction(1, 2) * alpha) > rhs_col:
            return False
    else:
        ok_col = False
        for a_q, b_q in QUARTIC_TANGENTS_Q:
            q_cap = min(Fraction(2, 1), a_q + b_q * w_cap)
            if r2 * q_cap <= rhs_col and r2 * q_cap * (1 + w_cap * alpha) <= rhs_col:
                ok_col = True
                break
        if not ok_col:
            return False
    oml2 = (1 - lam) ** 2
    h_f = Fraction(j - s, 1) + oml2 * max(Fraction(0, 1), 1 - wf_lo / w_hi)
    if 2 * k_f * g > j - s + 1:
        return False
    if not check_tang_edge_q(case_a, k_f, r_q, wf_hi, h_f, (Fraction(j - s + 1, 1) - 2 * k_f * g) ** 2):
        return False
    c_slope = (1 - oml2) / wf_hi + oml2 / w_hi
    for rho in range(2, j - s + 1):
        k_max = min(k_f - 1, n + rho - (j + 2))
        for k in range(1, k_max + 1):
            if k + j + 2 > n + rho:
                continue
            wh_min = max(Fraction(0, 1), wf_lo - Fraction(k_f - k, 2))
            wh_max = min(Fraction(k, 2), wf_hi)
            if wh_max < wh_min:
                continue
            if 2 * k * g > rho:
                return False
            rhs_sq = (Fraction(rho, 1) - 2 * k * g) ** 2
            if not case_a:
                if not check_tang_quad_pair_q(False, k, r_q, Fraction(rho, 1), c_slope, wh_min, wh_max, rhs_sq):
                    return False
            else:
                if not check_tang_quad_pair_q(False, k, r_q, Fraction(rho, 1), c_slope, wh_min, min(wh_max, wf_hi - Fraction(1, 2)), rhs_sq):
                    return False
                if not check_tang_quad_pair_q(True, k, r_q, Fraction(rho, 1), c_slope, max(wh_min, Fraction(1, 2)), wh_max, rhs_sq):
                    return False
    return True


def _check_quad_le_f(
    r2_4: float, alpha: float, b_slope: float, rho: float, c_slope: float,
    lo: float, hi: float, rhs_sq: float,
) -> bool:
    if r2_4 * (alpha + b_slope * lo) * (rho - c_slope * lo) > rhs_sq:
        return False
    if r2_4 * (alpha + b_slope * hi) * (rho - c_slope * hi) > rhs_sq:
        return False
    if c_slope <= 0.0 or b_slope <= 0.0:
        return True
    num = b_slope * rho - alpha * c_slope
    den = 2.0 * b_slope * c_slope
    if lo * den < num < hi * den:
        s_val = alpha * c_slope + b_slope * rho
        return r2_4 * s_val * s_val <= 4.0 * b_slope * c_slope * rhs_sq
    return True


def _check_tang_quad_f(
    has_k0: bool, k: int, r_f: float, rho: float, c_slope: float,
    lo: float, hi: float, rhs_sq: float,
) -> bool:
    if hi < lo:
        return True
    r2_4 = 4.0 * r_f * r_f
    h_max = 0.0 if rho - c_slope * lo <= 0.0 else (rho - c_slope * lo)
    if r2_4 * (2.0 * k) * h_max <= rhs_sq:
        return True
    if has_k0 and k == 1:
        return r2_4 * 2.0 * h_max <= rhs_sq
    for a_f, b_f in QUARTIC_TANGENTS_F:
        alpha = (2.0 + (k - 1) * a_f - 0.5 * b_f) if has_k0 else (k * a_f)
        if _check_quad_le_f(r2_4, alpha, b_f, rho, c_slope, lo, hi, rhs_sq):
            return True
    return False


def _check_tang_edge_f(
    has_k0: bool, k: int, r_f: float, w_hi: float, h_up: float, rhs_sq: float,
) -> bool:
    if k == 0:
        return True
    r2_4 = 4.0 * r_f * r_f
    if r2_4 * (2.0 * k) * h_up <= rhs_sq:
        return True
    if has_k0 and k == 1:
        return r2_4 * 2.0 * h_up <= rhs_sq
    w_rem = 0.0 if w_hi <= 0.5 else (w_hi - 0.5)
    for a_f, b_f in QUARTIC_TANGENTS_F:
        q_up = (2.0 + (k - 1) * a_f + b_f * w_rem) if has_k0 else (k * a_f + b_f * w_hi)
        if r2_4 * q_up * h_up <= rhs_sq:
            return True
    return False


def _check_rpp_s0_tang_f(n: int, j: int, r_f: float, w_lo: float, w_hi: float) -> bool:
    g = 1.0 / (n + 1)
    if 2.0 * n * g > j + 1:
        return False
    if not _check_tang_edge_f(True, n, r_f, w_hi, float(j), ((j + 1) - 2.0 * n * g) ** 2):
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
            rhs_sq = (rho - 2.0 * k * g) ** 2
            if not _check_tang_quad_f(False, k, r_f, float(rho), c_slope, wg_min, min(wg_max, w_hi - 0.5), rhs_sq):
                return False
            if not _check_tang_quad_f(True, k, r_f, float(rho), c_slope, max(wg_min, 0.5), wg_max, rhs_sq):
                return False
    return True


def _check_coloop_tang_cell_f(
    n: int, j: int, s: int, r_f: float, w_hi: float,
    case_a: bool, wf_lo: float, wf_hi: float, lam: float,
) -> bool:
    g = 1.0 / (n + 1)
    k_f = n - s
    w_cap = max(0.0, min(0.5, w_hi - wf_lo)) if case_a else 0.5
    alpha = (-1.0 / w_hi) if lam == 0.0 else ((lam * lam) / wf_lo - ((1.0 - lam) ** 2) / w_hi)
    col_rhs = (0.5 - g) ** 2
    r2 = r_f * r_f
    if not case_a:
        if r2 * 2.0 > col_rhs or r2 * 2.0 * (1.0 + 0.5 * alpha) > col_rhs:
            return False
    else:
        ok_col = False
        for a_f, b_f in QUARTIC_TANGENTS_F:
            q_cap = min(2.0, a_f + b_f * w_cap)
            if r2 * q_cap <= col_rhs and r2 * q_cap * (1.0 + w_cap * alpha) <= col_rhs:
                ok_col = True
                break
        if not ok_col:
            return False
    oml2 = (1.0 - lam) ** 2
    h_f = float(j - s) + oml2 * max(0.0, 1.0 - wf_lo / w_hi)
    if 2.0 * k_f * g > j - s + 1:
        return False
    if not _check_tang_edge_f(case_a, k_f, r_f, wf_hi, h_f, ((j - s + 1) - 2.0 * k_f * g) ** 2):
        return False
    c_slope = (1.0 - oml2) / wf_hi + oml2 / w_hi
    for rho in range(2, j - s + 1):
        k_max = min(k_f - 1, n + rho - (j + 2))
        for k in range(1, k_max + 1):
            if k + j + 2 > n + rho:
                continue
            wh_min = max(0.0, wf_lo - 0.5 * (k_f - k))
            wh_max = min(0.5 * k, wf_hi)
            if wh_max < wh_min:
                continue
            if 2.0 * k * g > rho:
                return False
            rhs_sq = (rho - 2.0 * k * g) ** 2
            if not case_a:
                if not _check_tang_quad_f(False, k, r_f, float(rho), c_slope, wh_min, wh_max, rhs_sq):
                    return False
            else:
                if not _check_tang_quad_f(False, k, r_f, float(rho), c_slope, wh_min, min(wh_max, wf_hi - 0.5), rhs_sq):
                    return False
                if not _check_tang_quad_f(True, k, r_f, float(rho), c_slope, max(wh_min, 0.5), wh_max, rhs_sq):
                    return False
    return True


def _max_coloop_lam_tang_float(r_f: float, g_f: float, w_hi_f: float, case_a: bool, wf_lo_f: float) -> float:
    if wf_lo_f <= 0.0:
        return 0.0
    w_cap = max(0.0, min(0.5, w_hi_f - wf_lo_f)) if case_a else 0.5
    q_cap = min(min(2.0, a_f + b_f * w_cap) for a_f, b_f in QUARTIC_TANGENTS_F) if case_a else 2.0
    rhs_col = (0.5 - g_f) ** 2
    if r_f * r_f * q_cap > rhs_col:
        return -1.0
    if w_cap <= 0.0:
        return 1.0
    a_max = (rhs_col / (r_f * r_f * q_cap) - 1.0) / w_cap
    a_q = 1.0 / wf_lo_f - 1.0 / w_hi_f
    b_q = 2.0 / w_hi_f
    c_q = -1.0 / w_hi_f - a_max
    if abs(a_q) < 1e-14:
        return 1.0 if b_q <= 0.0 else min(1.0, max(0.0, -c_q / b_q))
    disc = b_q * b_q - 4.0 * a_q * c_q
    if disc < 0.0:
        return -1.0
    lam = (-b_q + math.sqrt(disc)) / (2.0 * a_q)
    return min(1.0, max(0.0, lam))


def _fast_rpp_tang_hints_for_interval(n: int, max_j: int, w_lo: float, w_hi: float) -> Dict[int, List[float]]:
    """Fast float 30-tangent R++ radius hints `hints[j][s]` (cumulative min over `0..s`)."""
    g = 1.0 / (n + 1)
    r_col_max = (0.5 - g) / math.sqrt(2.0)
    out: Dict[int, List[float]] = {}
    for j in range(1, max_j + 1):
        lo, hi = 0.0, r_col_max
        for _ in range(24):
            mid = 0.5 * (lo + hi)
            if _check_rpp_s0_tang_f(n, j, mid, w_lo, w_hi):
                lo = mid
            else:
                hi = mid
        r_cur = lo
        row_r = [r_cur]
        for s in range(1, j):
            k_f = n - s

            def row_ok_f(rv: float) -> bool:
                for case_a in (True, False):
                    wf_min = max(0.5 if case_a else 0.0, w_lo - 0.5 * s)
                    wf_max = min(0.5 * k_f, w_hi if case_a else (w_hi - 0.5))
                    if wf_max < wf_min or wf_max == 0.0:
                        continue
                    knots = [wf_min]
                    if wf_min == 0.0:
                        for pt in (1e-12, 1e-9, 1e-7, 1e-5, 1e-4, 1e-3, 1e-2, 5e-2):
                            if pt < wf_max:
                                knots.append(pt)
                    knots.append(wf_max)

                    def cover(a: float, b: float, depth: int = 0) -> bool:
                        lh = _max_coloop_lam_tang_float(rv, g, w_hi, case_a, a)
                        if lh < 0.0:
                            return False
                        for frac in (1.0, 0.85, 0.5, 0.0):
                            lt = lh * frac
                            if lt > 0.0 and a <= 0.0:
                                continue
                            if _check_coloop_tang_cell_f(n, j, s, rv, w_hi, case_a, a, b, lt):
                                return True
                        if depth >= 8:
                            return False
                        mid_ab = math.sqrt(a * b) if (a > 0.0 and b / a > 4.0) else 0.5 * (a + b)
                        return cover(a, mid_ab, depth + 1) and cover(mid_ab, b, depth + 1)

                    for ki in range(len(knots) - 1):
                        if not cover(knots[ki], knots[ki + 1]):
                            return False
                return True

            if not row_ok_f(r_cur):
                lo2, hi2 = 0.0, r_cur
                for _ in range(18):
                    mid = 0.5 * (lo2 + hi2)
                    if row_ok_f(mid):
                        lo2 = mid
                    else:
                        hi2 = mid
                r_cur = lo2
            row_r.append(r_cur)
        out[j] = row_r
    return out


def _pick_lam_for_tang_cell_q(
    n: int, j: int, s: int, r_q: Fraction, w_hi: Fraction,
    case_a: bool, wf_lo: Fraction, wf_hi: Fraction,
) -> Optional[Fraction]:
    """Find a compact rational `lam` making `check_coloop_tang_cell_exact_q` pass (float pre-check first!)."""
    r_f, w_hi_f, lo_f, hi_f = float(r_q), float(w_hi), float(wf_lo), float(wf_hi)
    if _check_coloop_tang_cell_f(n, j, s, r_f, w_hi_f, case_a, lo_f, hi_f, 0.0):
        if check_coloop_tang_cell_exact_q(n, j, s, r_q, w_hi, case_a, wf_lo, wf_hi, Fraction(0, 1)):
            return Fraction(0, 1)
    if wf_lo <= 0:
        return None
    lam_max_f = _max_coloop_lam_tang_float(r_f, 1.0 / (n + 1), w_hi_f, case_a, lo_f)
    if lam_max_f < 0.0:
        return None
    # Fast float rejection before exact rational arithmetic!
    if not _check_coloop_tang_cell_f(n, j, s, r_f * 0.99999, w_hi_f, case_a, lo_f, hi_f, lam_max_f):
        return None
    for den in (64, 512, 4096, 32768):
        lam_num = min(den, max(0, int(math.floor(lam_max_f * den))))
        lam_top = Fraction(lam_num, den)
        if lam_top > 0 and _check_coloop_tang_cell_f(n, j, s, r_f, w_hi_f, case_a, lo_f, hi_f, float(lam_top)):
            if check_coloop_tang_cell_exact_q(n, j, s, r_q, w_hi, case_a, wf_lo, wf_hi, lam_top):
                return lam_top
        if lam_num > 1:
            lam_m1 = Fraction(lam_num - 1, den)
            if _check_coloop_tang_cell_f(n, j, s, r_f, w_hi_f, case_a, lo_f, hi_f, float(lam_m1)):
                if check_coloop_tang_cell_exact_q(n, j, s, r_q, w_hi, case_a, wf_lo, wf_hi, lam_m1):
                    return lam_m1
    return None


def synth_coloop_tang_case_cells(
    n: int, j: int, s: int, r_q: Fraction,
    w_lo: Fraction, w_hi: Fraction, case_a: bool, max_cells: int = 36,
) -> Optional[List[Tuple[Fraction, Fraction, Fraction]]]:
    """Greedily cover `[wf_min, wf_max]` with minimal verified 30-tangent `ColoopWfCell`s."""
    k_f = n - s
    wf_min = max(Fraction(1, 2), w_lo - Fraction(s, 2)) if case_a else max(Fraction(0, 1), w_lo - Fraction(s, 2))
    wf_max = min(Fraction(k_f, 2), w_hi) if case_a else min(Fraction(k_f, 2), w_hi - Fraction(1, 2))
    if wf_max < wf_min or wf_max == 0:
        return []
    cells: List[Tuple[Fraction, Fraction, Fraction]] = []
    cur = wf_min
    if cur == 0:
        lam0 = _pick_lam_for_tang_cell_q(n, j, s, r_q, w_hi, case_a, cur, wf_max)
        if lam0 is not None:
            return [(cur, wf_max, lam0)]
        # Try clean powers of 10 down to 10^-13 so tangent t0 = 1/50 kicks in!
        eps_cands = [Fraction(1, 10 ** k) for k in range(1, 14)]
        best_eps: Optional[Fraction] = None
        for ec in eps_cands:
            e_cl = min(wf_max, ec)
            if check_coloop_tang_cell_exact_q(n, j, s, r_q, w_hi, case_a, Fraction(0, 1), e_cl, Fraction(0, 1)):
                best_eps = e_cl
                break
        if best_eps is None:
            return None
        cells.append((Fraction(0, 1), best_eps, Fraction(0, 1)))
        cur = best_eps

    while cur < wf_max:
        if len(cells) >= max_cells:
            return None
        lam = _pick_lam_for_tang_cell_q(n, j, s, r_q, w_hi, case_a, cur, wf_max)
        if lam is not None:
            cells.append((cur, wf_max, lam))
            break
        # Geometric step expansion when cur is tiny, linear when cur >= 1/8
        best_hi: Optional[Fraction] = None
        best_lam: Optional[Fraction] = None
        if cur < Fraction(1, 16):
            mult = 10
            while cur * mult < wf_max:
                cand = cur * mult
                lc = _pick_lam_for_tang_cell_q(n, j, s, r_q, w_hi, case_a, cur, cand)
                if lc is not None:
                    best_hi, best_lam = cand, lc
                    mult *= 10
                else:
                    break
            lo_q = best_hi if best_hi is not None else cur
            hi_q = min(wf_max, cur * mult)
        else:
            step = Fraction(1, 16)
            while cur + step < wf_max:
                cand = cur + step
                lc = _pick_lam_for_tang_cell_q(n, j, s, r_q, w_hi, case_a, cur, cand)
                if lc is not None:
                    best_hi, best_lam = cand, lc
                    step *= 2
                else:
                    break
            lo_q = best_hi if best_hi is not None else cur
            hi_q = min(wf_max, cur + step)
        for _ in range(7):
            mid_q = (lo_q + hi_q) / 2
            lc = _pick_lam_for_tang_cell_q(n, j, s, r_q, w_hi, case_a, cur, mid_q)
            if lc is not None:
                best_hi, best_lam = mid_q, lc
                lo_q = mid_q
            else:
                hi_q = mid_q
        if best_hi is None or best_lam is None or best_hi <= cur:
            return None
        # Round best_hi slightly down to a clean compact fraction if possible
        if best_hi > cur * 2 and best_hi < wf_max:
            clean_hi = rat_ceil_sig(best_hi * Fraction(99, 100), sig=3)
            if cur < clean_hi < best_hi:
                lc_c = _pick_lam_for_tang_cell_q(n, j, s, r_q, w_hi, case_a, cur, clean_hi)
                if lc_c is not None:
                    best_hi, best_lam = clean_hi, lc_c
        cells.append((cur, best_hi, best_lam))
        cur = best_hi
    return cells


def synth_rpp_entry_tang_exact(
    n: int, j: int, s_max: int, w_lo: Fraction, w_hi: Fraction, r_hint: float,
) -> Dict[str, Any]:
    """Synthesize and 100%-verify a 30-tangent `QuarticRppEntryIgnition` (`kind := .tang`)."""
    g = Fraction(1, n + 1)
    r_col_max = float(Fraction(1, 2) - g) / math.sqrt(2.0)
    s_cap = min(j - 1, s_max)
    r_den = 200000 if j <= 3 else 50000

    def try_r(r_q: Fraction) -> Optional[List[Tuple[List[Tuple[Fraction, Fraction, Fraction]], List[Tuple[Fraction, Fraction, Fraction]]]]]:
        if r_q <= 0 or 2 * r_q * r_q > (Fraction(1, 2) - g) ** 2:
            return None
        if not check_rpp_s0_tang_exact_q(n, j, r_q, w_lo, w_hi):
            return None
        rows = []
        for s in range(1, s_cap + 1):
            ca = synth_coloop_tang_case_cells(n, j, s, r_q, w_lo, w_hi, True)
            if ca is None:
                return None
            cb = synth_coloop_tang_case_cells(n, j, s, r_q, w_lo, w_hi, False)
            if cb is None:
                return None
            rows.append((ca, cb))
        return rows

    s_out = n if s_cap >= j - 1 else s_max
    r_start = min(r_col_max - 1e-6, r_hint)
    r_num0 = int(math.floor(r_start * r_den))
    r_q = Fraction(r_num0, r_den)
    for step_down in (0, 1, 2, 4, 8, 12, 18, 25):
        cand = r_q - Fraction(step_down, r_den)
        rows = try_r(cand)
        if rows is not None:
            return {
                "kind": "tang", "j": j, "sMax": s_out,
                "r_rad": cand, "coloopRows": rows,
            }
    lo_n, hi_n = 1, max(2, r_num0)
    best_q: Optional[Fraction] = None
    best_rows = None
    while lo_n <= hi_n:
        mid_n = (lo_n + hi_n) // 2
        cand = Fraction(mid_n, r_den)
        rows = try_r(cand)
        if rows is not None:
            best_q = cand
            best_rows = rows
            lo_n = mid_n + 1
        else:
            hi_n = mid_n - 1
    assert best_q is not None and best_rows is not None, f"Failed synth_rpp_entry_tang j={j} sMax={s_max} [{w_lo},{w_hi}]"
    return {
        "kind": "tang", "j": j, "sMax": s_out,
        "r_rad": best_q, "coloopRows": best_rows,
    }


# ==============================================================================
# 5. Exact `HKZ-3` `CellRowHkz3` Synthesizer (`checkCellRowHkz3`)
# ==============================================================================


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


def synth_hkz3_row(
    n: int, r: int, d_cell: int, x_q: Fraction, fs_q: Sequence[Fraction],
    b_cap: Optional[Fraction] = None,
) -> Dict[str, Any]:
    """Synthesize and 100%-verify a `QuarticStageRow` (`B_stage`, `CellRowHkz3`) for `mode := .hkz3`."""
    m = n - 1 - r
    assert len(fs_q) == m
    fs_f = [float(f) for f in fs_q]
    cands: List[List[float]] = [list(fs_f)]
    for rho in (1.0, 0.98, 0.95, 0.90, 0.85, 0.793):
        g = pav_geom_rho_f64(fs_f, rho)
        cands.append([min(fs_f[j], g[j]) for j in range(m)])

    best_plast = -1
    best_fs_nat: Optional[List[int]] = None
    best_ps_nat: Optional[List[int]] = None
    for cand in cands:
        fs_nat: List[int] = []
        ok = True
        for j in range(m):
            # Exact floor <= fs_q[j] * HKZ3_SCALE
            max_nat = (fs_q[j].numerator * HKZ3_SCALE) // fs_q[j].denominator
            val_nat = min(max_nat, int(math.floor(cand[j] * HKZ3_SCALE)))
            prev_nat = fs_nat[j - 1] if j > 0 else 0
            if val_nat <= prev_nat:
                ok = False
                break
            fs_nat.append(val_nat)
        if not ok:
            continue
        ps_nat: List[int] = []
        for b in range(m):
            best_pb: Optional[int] = None
            for a in range(b + 1):
                prev_f = fs_nat[a - 1] if a > 0 else 0
                prev_p = ps_nat[a - 1] if a > 0 else 1
                idx = b - a
                df = fs_nat[b] - prev_f
                cand_p = (prev_p * (df ** (idx + 1)) * HKZ3_CERT_DEN16[idx]) // HKZ3_CERT_NUM16[idx]
                if best_pb is None or cand_p < best_pb:
                    best_pb = cand_p
            if best_pb is None or best_pb <= 0:
                ok = False
                break
            ps_nat.append(best_pb)
        if ok and ps_nat[-1] > best_plast:
            best_plast = ps_nat[-1]
            best_fs_nat = fs_nat
            best_ps_nat = ps_nat

    assert best_fs_nat is not None and best_ps_nat is not None and best_plast > 0
    # Self-verify checkFsNatLe & checkPoolHKZ3Nat
    for j in range(m):
        assert Fraction(best_fs_nat[j], HKZ3_SCALE) <= fs_q[j]
        assert (best_fs_nat[j - 1] if j > 0 else 0) < best_fs_nat[j]
        assert best_ps_nat[j] > 0
    for a in range(m):
        for b in range(a, m):
            pf = best_fs_nat[a - 1] if a > 0 else 0
            pp = best_ps_nat[a - 1] if a > 0 else 1
            idx = b - a
            assert best_ps_nat[b] * HKZ3_CERT_NUM16[idx] <= pp * ((best_fs_nat[b] - pf) ** (idx + 1)) * HKZ3_CERT_DEN16[idx]

    p_last_q = Fraction(best_ps_nat[-1], HKZ3_SCALE ** m)
    ratio_q = cell_ratio_hkz3_q(n, r, m, x_q, p_last_q)
    b_exact = 0.5 * n * log_frac(ratio_q)
    # Pick a clean B_stage slightly above b_exact (or b_cap if it fits!)
    if b_cap is not None and b_exact + 1e-5 < float(b_cap):
        b_stage = b_cap
    else:
        b_stage = rat_ceil(b_exact + 0.002, 200)
    cert_m, cert_t, cert_r = synth_rat_log_cert(n, ratio_q, b_stage)
    assert check_rat_log_cert_q(n, ratio_q, b_stage, cert_m, cert_t, cert_r)
    return {
        "B_stage": b_stage,
        "r": r,
        "m": m,
        "dCell": d_cell,
        "X": x_q,
        "Fs": list(fs_q),
        "FsNat": best_fs_nat,
        "PsNat": best_ps_nat,
        "B_prime": b_stage,
        "cert": (cert_m, cert_t, cert_r),
        "b_exact": b_exact,
    }


# ==============================================================================
# 6. Exact Stage-2 Witness Synthesizer (`QuarticStage2WitnessExt`, `etaSq = 1`)
# ==============================================================================

_LAG_MIN_CACHE: Dict[Fraction, Dict[str, Any]] = {}
_LAG_MOUT_CACHE: Dict[Tuple[int, Fraction], Dict[str, Any]] = {}


def synth_lagrange_min_cert(mu: Fraction) -> Dict[str, Any]:
    if mu in _LAG_MIN_CACHE:
        return _LAG_MIN_CACHE[mu]
    mu_f = float(mu)
    if mu_f * 15.0 / 4.0 <= 8.0:
        t_l = t_r = Fraction(1, 1)
    else:
        # Stationary point t* ~ mu^(-1/8); adaptive bracket handles mu up to 10^40!
        lo, hi = 1e-15, 1.0
        t_est = mu_f ** (-0.125)
        lo = min(1e-15, t_est * 0.1)
        for _ in range(64):
            mid = 0.5 * (lo + hi)
            if mu_f * (mid ** 8) * (8.0 + 7.0 * mid) / ((1.0 + mid) ** 2) <= 8.0:
                lo = mid
            else:
                hi = mid
        t_den = max(500, int(10 ** max(2, math.ceil(-math.log10(max(lo, 1e-18))) + 2)))
        t_l = max(Fraction(1, t_den), rat_floor(lo, t_den))
        while mu * hi_quartic_q(t_l) > 8:
            t_l = max(Fraction(1, t_den * 10), t_l - Fraction(1, t_den))
            if t_l == Fraction(1, t_den * 10):
                t_den *= 10
        t_r = min(Fraction(1, 1), max(t_l, rat_ceil(hi, t_den)))
        while t_r < 1 and mu * hi_quartic_q(t_r) < 8:
            t_r = min(Fraction(1, 1), t_r + Fraction(1, t_den))
    arg = mu * rpp_w_quartic_tq(t_l)
    k_exp = max(1, int(math.ceil(float(arg) * 0.85)))
    denom = taylor_exp_lo_q(k_exp, arg)
    raw_b = (t_r ** 8) / denom
    bound = rat_ceil_sig(raw_b, sig=4)
    assert mu >= 0 and k_exp > 0 and bound > 0 and 0 < t_l <= t_r <= 1
    assert mu * hi_quartic_q(t_l) <= 8 and (t_r == 1 or mu * hi_quartic_q(t_r) >= 8)
    assert t_r ** 8 <= bound * denom
    res = {"mu": mu, "tL": t_l, "tR": t_r, "kExp": k_exp, "bound": bound}
    _LAG_MIN_CACHE[mu] = res
    return res


def synth_lagrange_mout_cert(n: int, mu: Fraction) -> Dict[str, Any]:
    key = (n, mu)
    if key in _LAG_MOUT_CACHE:
        return _LAG_MOUT_CACHE[key]
    mu_f = float(mu)
    if (n - 8) + mu_f * 7.5 <= 8.0:
        t_l = t_r = Fraction(1, 1)
    else:
        t_est = mu_f ** (-0.125) if mu_f > 1.0 else 0.5
        lo, hi = min(1e-15, t_est * 0.1), 1.0
        for _ in range(64):
            mid = 0.5 * (lo + hi)
            if (n - 8) * mid + mu_f * (mid ** 8) * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0:
                lo = mid
            else:
                hi = mid
        t_den = max(500, int(10 ** max(2, math.ceil(-math.log10(max(lo, 1e-18))) + 2)))
        t_l = max(Fraction(1, t_den), rat_floor(lo, t_den))
        while (n - 8) * t_l + mu * h_out_quartic_q(t_l) > 8:
            t_l = max(Fraction(1, t_den * 10), t_l - Fraction(1, t_den))
            if t_l == Fraction(1, t_den * 10):
                t_den *= 10
        t_r = min(Fraction(1, 1), max(t_l, rat_ceil(hi, t_den)))
        while t_r < 1 and (n - 8) * t_r + mu * h_out_quartic_q(t_r) < 8:
            t_r = min(Fraction(1, 1), t_r + Fraction(1, t_den))
    arg = mu * rpp_w_quartic_tq(t_l)
    k_exp = max(1, int(math.ceil(float(arg) * 0.85)))
    denom = ((1 + t_l) ** n) * taylor_exp_lo_q(k_exp, arg)
    raw_b = (t_r ** 8) / denom
    bound = rat_ceil_sig(raw_b, sig=4)
    assert n >= 8 and mu >= 0 and k_exp > 0 and bound > 0 and 0 < t_l <= t_r <= 1
    assert (n - 8) * t_l + mu * h_out_quartic_q(t_l) <= 8
    assert t_r == 1 or (n - 8) * t_r + mu * h_out_quartic_q(t_r) >= 8
    assert t_r ** 8 <= bound * denom
    res = {"mu": mu, "tL": t_l, "tR": t_r, "kExp": k_exp, "bound": bound}
    _LAG_MOUT_CACHE[key] = res
    return res


def _taylor_neg_step_nd(xn: int, xd: int) -> Tuple[int, int]:
    """Pure-int unreduced `(num, den)` for `1 - y + y^2/2 - y^3/6 + y^4/24 - y^5/120` with `y = xn / xd` (zero gcd!)."""
    x2 = xn * xn
    x3 = x2 * xn
    x4 = x2 * x2
    x5 = x4 * xn
    d2 = xd * xd
    d3 = d2 * xd
    d4 = d2 * d2
    d5 = d4 * xd
    num = 120 * d5 - 120 * xn * d4 + 60 * x2 * d3 - 20 * x3 * d2 + 5 * x4 * xd - x5
    den = 120 * d5
    return num, den


def _taylor_pos_step_nd(xn: int, xd: int) -> Tuple[int, int]:
    """Pure-int unreduced `(num, den)` for `1 + y + y^2/2 + y^3/6 + y^4/24` with `y = xn / xd` (zero gcd!)."""
    x2 = xn * xn
    x3 = x2 * xn
    x4 = x2 * x2
    d2 = xd * xd
    d3 = d2 * xd
    d4 = d2 * d2
    num = 24 * d4 + 24 * xn * d3 + 12 * x2 * d2 + 4 * x3 * xd + x4
    den = 24 * d4
    return num, den


def _rat_ceil_sig_nd(num: int, den: int, sig: int = 5) -> Fraction:
    """Round positive `num / den` upward to ~sig significant digits with ZERO big-gcd!"""
    exp10 = int(math.floor((math.log(num) - math.log(den)) / math.log(10.0)))
    shift = sig - 1 - exp10
    if shift >= 0:
        d10 = 10 ** shift
        n_up = (num * d10 + den - 1) // den
        return Fraction(n_up, d10)
    step = 10 ** (-shift)
    q_int = (num + den * step - 1) // (den * step)
    return Fraction(q_int * step, 1)


def _check_exp_div_pow_q(k_exp: int, m: int, x: Fraction, w: Fraction, cap: Fraction) -> bool:
    if not (0 < k_exp and w > 0 and cap > 0):
        return False
    wn_m = w.numerator ** m
    wd_m = w.denominator ** m
    if x <= 0:
        sn, sd = _taylor_pos_step_nd(-x.numerator, x.denominator * k_exp)
        return wd_m * cap.denominator * (sd ** k_exp) <= cap.numerator * wn_m * (sn ** k_exp)
    sn, sd = _taylor_neg_step_nd(x.numerator, x.denominator * k_exp)
    return sn > 0 and wd_m * cap.denominator * (sd ** k_exp) <= cap.numerator * wn_m * (sn ** k_exp)


def synth_exp_endpoint_cert(
    m: int, mu: Fraction, alpha: Fraction, beta: Fraction, w_lo: Fraction, w_hi: Fraction
) -> Dict[str, Any]:
    x_lo = mu * (alpha * w_lo - beta)
    x_hi = mu * (alpha * w_hi - beta)

    def req_cap_and_k(x: Fraction, w: Fraction) -> Tuple[int, Fraction]:
        wn_m = w.numerator ** m
        wd_m = w.denominator ** m
        if x <= 0:
            k_e = max(1, int(math.ceil(float(-x) * 0.70)))
            sn, sd = _taylor_pos_step_nd(-x.numerator, x.denominator * k_e)
            return k_e, _rat_ceil_sig_nd(wd_m * (sd ** k_e), wn_m * (sn ** k_e), sig=4)
        k_e = max(1, int(math.ceil(float(x) / 1.60)))
        sn, sd = _taylor_neg_step_nd(x.numerator, x.denominator * k_e)
        while sn <= 0:
            k_e = max(k_e + 1, int(k_e * 1.3))
            sn, sd = _taylor_neg_step_nd(x.numerator, x.denominator * k_e)
        return k_e, _rat_ceil_sig_nd(wd_m * (sd ** k_e), wn_m * (sn ** k_e), sig=4)

    k_lo, cap_lo = req_cap_and_k(x_lo, w_lo)
    k_hi, cap_hi = req_cap_and_k(x_hi, w_hi)
    bound = max(cap_lo, cap_hi)
    assert _check_exp_div_pow_q(k_lo, m, x_lo, w_lo, bound)
    assert _check_exp_div_pow_q(k_hi, m, x_hi, w_hi, bound)
    return {"kLo": k_lo, "kHi": k_hi, "bound": bound}


def _log_min_mout_f(n: int, mu_f: float) -> Tuple[float, float]:
    # M_in(mu)
    if mu_f * 15.0 / 4.0 <= 8.0:
        t_in = 1.0
    else:
        t_est = mu_f ** (-0.125)
        lo, hi = min(1e-18, t_est * 0.1), 1.0
        for _ in range(44):
            mid = 0.5 * (lo + hi)
            if mu_f * (mid ** 8) * (8.0 + 7.0 * mid) / ((1.0 + mid) ** 2) <= 8.0:
                lo = mid
            else:
                hi = mid
        t_in = 0.5 * (lo + hi)
    log_min = 8.0 * math.log(t_in) - mu_f * (t_in ** 8) / (1.0 + t_in)
    # M_out(mu)
    if (n - 8) + mu_f * 7.5 <= 8.0:
        t_out = 1.0
    else:
        t_est = mu_f ** (-0.125) if mu_f > 1.0 else 0.5
        lo, hi = min(1e-18, t_est * 0.1), 1.0
        for _ in range(44):
            mid = 0.5 * (lo + hi)
            if (n - 8) * mid + mu_f * (mid ** 8) * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0:
                lo = mid
            else:
                hi = mid
        t_out = 0.5 * (lo + hi)
    log_mout = 8.0 * math.log(t_out) - n * math.log(1.0 + t_out) - mu_f * (t_out ** 8) / (1.0 + t_out)
    return log_min, log_mout


_STAGE2_MU_TABLES: Dict[int, Tuple[List[Tuple[float, float, float]], List[Tuple[float, float, float]]]] = {}
_BEST_C_TAB_CACHE: Dict[Tuple[int, int, int, float, float, int], Tuple[float, float]] = {}
_BEST_E_TAB_CACHE: Dict[Tuple[int, int, int, float, float, bool], Tuple[float, float]] = {}


def _get_stage2_mu_tables(n: int) -> Tuple[List[Tuple[float, float, float]], List[Tuple[float, float, float]]]:
    """Precompute dense log-spaced `(mu, log_min(mu), log_mout(mu))` tables ONCE per `n`."""
    if n in _STAGE2_MU_TABLES:
        return _STAGE2_MU_TABLES[n]
    c_mus = [0.0] + [10.0 ** (k / 16.0) for k in range(-32, 417)]  # 0 and 0.01 .. 10^26
    e_mus = [0.0] + [k * 0.05 for k in range(1, 200)] + [10.0 ** (1.0 + k / 32.0) for k in range(1, 96)]
    c_tab = [(mu, *_log_min_mout_f(n, mu)) for mu in c_mus]
    e_tab = [(mu, *_log_min_mout_f(n, mu)) for mu in e_mus]
    _STAGE2_MU_TABLES[n] = (c_tab, e_tab)
    return c_tab, e_tab


def _best_c_mu_val(n: int, k: int, r_c: int, w_lo_f: float, w_hi_f: float, rho_bkt: int) -> Tuple[float, float]:
    key = (n, k, r_c, w_lo_f, w_hi_f, rho_bkt)
    res = _BEST_C_TAB_CACHE.get(key)
    if res is not None:
        return res
    c_tab, _ = _get_stage2_mu_tables(n)
    rho_up = math.exp(rho_bkt / 150.0)
    rw_lo = rho_up * w_lo_f
    rw_hi = rho_up * w_hi_f
    k_lwlo = k * math.log(w_lo_f)
    k_lwhi = k * math.log(w_hi_f)
    kr = k - r_c

    def eval_idx(idx: int) -> float:
        mu, lmi, lmo = c_tab[idx]
        a1 = mu * rw_lo - k_lwlo
        a2 = mu * rw_hi - k_lwhi
        return (a1 if a1 >= a2 else a2) + r_c * lmi + kr * lmo

    best_v = eval_idx(0)
    best_mu = 0.0
    lo, hi = 1, len(c_tab) - 1
    while hi - lo > 3:
        m1 = lo + (hi - lo) // 3
        m2 = hi - (hi - lo) // 3
        if eval_idx(m1) < eval_idx(m2):
            hi = m2
        else:
            lo = m1
    for idx in range(lo, hi + 1):
        v = eval_idx(idx)
        if v < best_v:
            best_v = v
            best_mu = c_tab[idx][0]
    out = (best_v, best_mu)
    _BEST_C_TAB_CACHE[key] = out
    return out


def _best_e_mu_val(n: int, k: int, r_e: int, w_lo_f: float, w_hi_f: float, is_sharp: bool) -> Tuple[float, float]:
    key = (n, k, r_e, w_lo_f, w_hi_f, is_sharp)
    res = _BEST_E_TAB_CACHE.get(key)
    if res is not None:
        return res
    _, e_tab = _get_stage2_mu_tables(n)
    e = n - k
    beta = 0.5 if is_sharp else 0.0
    e_lwlo = e * math.log(w_lo_f)
    e_lwhi = e * math.log(w_hi_f)
    n_log2 = n * math.log(2.0)

    def eval_idx(idx: int) -> float:
        mu, lmi, lmo = e_tab[idx]
        a1 = mu * (w_lo_f - beta) - e_lwlo
        a2 = mu * (w_hi_f - beta) - e_lwhi
        end_e = a1 if a1 >= a2 else a2
        if is_sharp:
            v_best = -1e18
            if r_e >= 1:
                v1 = end_e + (r_e - 1) * lmi + (e - r_e) * lmo
                if v1 > v_best:
                    v_best = v1
            if r_e <= e - 1:
                v2 = -n_log2 + end_e + r_e * lmi + (e - 1 - r_e) * lmo
                if v2 > v_best:
                    v_best = v2
            return v_best
        return end_e + r_e * lmi + (e - r_e) * lmo

    best_v = eval_idx(0)
    best_mu = 0.0
    lo, hi = 1, len(e_tab) - 1
    while hi - lo > 3:
        m1 = lo + (hi - lo) // 3
        m2 = hi - (hi - lo) // 3
        if eval_idx(m1) < eval_idx(m2):
            hi = m2
        else:
            lo = m1
    for idx in range(lo, hi + 1):
        v = eval_idx(idx)
        if v < best_v:
            best_v = v
            best_mu = e_tab[idx][0]
    out = (best_v, best_mu)
    _BEST_E_TAB_CACHE[key] = out
    return out


def _round_mu_clean(mu_f: float) -> Fraction:
    if mu_f <= 0.0:
        return Fraction(0, 1)
    if mu_f < 100.0:
        return Fraction(int(round(mu_f * 20.0)), 20)
    exp10 = int(math.floor(math.log10(mu_f)))
    step = 10 ** max(0, exp10 - 2)
    return Fraction(int(round(mu_f / step)) * step, 1)


_SPLITS_CACHE: Dict[Tuple[int, int, int, Fraction, Fraction, Fraction], Tuple[bool, Fraction, List[Dict[str, Any]]]] = {}


def synth_stage2_lagrange_splits(
    n: int, k: int, r: int, w_lo: Fraction, w_hi: Fraction, rho_hi: Fraction
) -> Tuple[bool, Fraction, List[Dict[str, Any]]]:
    """Synthesize exact `isSharp`, `lagBound`, and `splitCerts` for all feasible `(r_C, r_E)` splits."""
    cache_key = (n, k, r, w_lo, w_hi, rho_hi)
    cached = _SPLITS_CACHE.get(cache_key)
    if cached is not None:
        return cached
    is_sharp = bool(rho_hi < Fraction(1, 2) / w_hi)
    e = n - k
    r_c_min = max(0, r - e)
    r_c_max = min(r, k)
    w_lo_f, w_hi_f, rho_f = float(w_lo), float(w_hi), float(rho_hi)
    beta_e_f = 0.5 if is_sharp else 0.0
    beta_e_q = Fraction(1, 2) if is_sharp else Fraction(0, 1)

    split_certs: List[Dict[str, Any]] = []
    worst_prod = Fraction(0, 1)

    rho_bkt = min(-1, int(math.ceil(math.log(max(1e-26, rho_f)) * 150.0)))
    for r_c in range(r_c_min, r_c_max + 1):
        r_e = r - r_c
        _, mu_c_f = _best_c_mu_val(n, k, r_c, w_lo_f, w_hi_f, rho_bkt)
        _, mu_e_f = _best_e_mu_val(n, k, r_e, w_lo_f, w_hi_f, is_sharp)
        mu_c = _round_mu_clean(mu_c_f)
        mu_e = _round_mu_clean(mu_e_f)

        min_c = synth_lagrange_min_cert(mu_c)
        mout_c = synth_lagrange_mout_cert(n, mu_c)
        end_c = synth_exp_endpoint_cert(k, mu_c, rho_hi, Fraction(0, 1), w_lo, w_hi)

        min_e = synth_lagrange_min_cert(mu_e)
        mout_e = synth_lagrange_mout_cert(n, mu_e)
        end_e = synth_exp_endpoint_cert(e, mu_e, Fraction(1, 1), beta_e_q, w_lo, w_hi)

        c_part = end_c["bound"] * (min_c["bound"] ** r_c) * (mout_c["bound"] ** (k - r_c))
        if is_sharp:
            b_in = (
                end_e["bound"] * (min_e["bound"] ** (r_e - 1)) * (mout_e["bound"] ** (e - r_e))
                if r_e >= 1 else Fraction(0, 1)
            )
            b_out = (
                (Fraction(1, 2) ** n) * end_e["bound"] * (min_e["bound"] ** r_e) * (mout_e["bound"] ** (e - 1 - r_e))
                if r_e <= e - 1 else Fraction(0, 1)
            )
            e_part = max(b_in, b_out)
        else:
            e_part = end_e["bound"] * (min_e["bound"] ** r_e) * (mout_e["bound"] ** (e - r_e))

        prod_ce = c_part * e_part
        if prod_ce > worst_prod:
            worst_prod = prod_ce
        split_certs.append({
            "minC": min_c, "moutC": mout_c, "endC": end_c,
            "minE": min_e, "moutE": mout_e, "endE": end_e,
        })

    lag_bound = rat_ceil_sig(worst_prod, sig=4)
    assert lag_bound >= worst_prod and lag_bound > 0
    res_sp = (is_sharp, lag_bound, split_certs)
    _SPLITS_CACHE[cache_key] = res_sp
    return res_sp


def check_t3w_fj_closed_q(n: int, k: int, fj: Fraction) -> bool:
    return fj >= 0 and k <= n and fj <= 2 * ((Fraction(1, k + 1) - Fraction(1, n + 1)) ** 2)


def check_rho_t3w_eta1_q(n: int, k: int, j: int, m_th2: int, d_cap: int, w_hi: Fraction, fj: Fraction) -> bool:
    th2 = th2_quartic_w_q(m_th2, j, w_hi, fj, Fraction(1, 1))
    w_cap = min(Fraction(1, 2), (d_cap * d_cap) * th2 * w_hi)
    q_c = q_quartic_of_w_up_q(m_th2, w_cap)
    return q_c * fj <= 4 * ((Fraction(1, k + 1) - Fraction(1, n + 1)) ** 2)


def check_wcompl_eta1_q(n: int, k: int, j: int, m_th2: int, d_cap: int, w_lo: Fraction, w_hi: Fraction, fj: Fraction) -> bool:
    """Exact mirror of `QuarticIgnitionBridge.checkStage2WComplEtaQ` at `etaSq = 1`."""
    if not (1 <= j and 2 <= k <= n and 1 <= d_cap and m_th2 > 0 and w_lo > 0):
        return False
    th2 = th2_quartic_w_q(m_th2, j, w_hi, fj, Fraction(1, 1))
    rho_hi = (d_cap * d_cap) * th2
    return Fraction(n - k, 2) < (1 - rho_hi) * w_lo


def _fast_lagrange_log_f(n: int, k: int, r: int, w_lo_f: float, w_hi_f: float, rho_log_bkt: int) -> float:
    """Sub-microsecond cached float upper bound on `log(lagBound)` via precomputed `mu` tables."""
    rho_f = math.exp(rho_log_bkt / 150.0)
    if rho_f >= 1.0:
        return 1e9
    is_sharp = rho_f < 0.5 / w_hi_f
    e = n - k
    r_c_min = max(0, r - e)
    r_c_max = min(r, k)
    worst = -1e18
    for r_c in range(r_c_min, r_c_max + 1):
        vc, _ = _best_c_mu_val(n, k, r_c, w_lo_f, w_hi_f, rho_log_bkt)
        ve, _ = _best_e_mu_val(n, k, r - r_c, w_lo_f, w_hi_f, is_sharp)
        tot = vc + ve
        if tot > worst:
            worst = tot
    return worst


def _fast_lag_ok(n: int, k: int, r: int, w_lo_f: float, w_hi_f: float, rho_f: float, log_lam_f: float, b_lo_f: float) -> bool:
    if rho_f >= 0.99999:
        return False
    bkt = int(math.ceil(math.log(max(1e-26, rho_f)) * 150.0))
    if bkt >= 0:
        bkt = -1
    lg = _fast_lagrange_log_f(n, k, r, w_lo_f, w_hi_f, bkt)
    return 0.5 * (lg + n * log_lam_f) < b_lo_f + 0.02


def synth_stage2_witness_hkz3(
    n: int, k: int, r: int, m: int, j: int, d_cell: int, p_prev_nat: int,
    w_lo: Fraction, w_hi: Fraction, fj: Fraction, b0: Fraction, b_lower: Fraction,
    n_q_floor: int, facs: Sequence[Tuple[int, int]], enable_ladder: bool = True,
) -> Optional[Tuple[str, Any]]:
    """Synthesize and 100%-verify a `QuarticStage2WitnessExt` for `mode := .hkz3` (`etaSq = 1`).
    Returns `("T3w", None)` if `checkT3wFjClosedQ` passes (no entry needed in `s2Certs`),
    or `(tag, payload)` for one of the 5 witness constructors, or `None` if unclosed.
    """
    if check_t3w_fj_closed_q(n, k, fj):
        return ("T3w", None)

    m_th2 = 256
    e = n - k
    has_dmax = e < len(SUBSET_DMAX_17)
    d_max = SUBSET_DMAX_17[e] if has_dmax else 0
    w_lo_f, w_hi_f = float(w_lo), float(w_hi)

    # 1. Zero-Lagrange Dmax witnesses (fastest & smallest; keep sharp M_th2 = 256!)
    if has_dmax and check_wcompl_eta1_q(n, k, j, 256, d_max, w_lo, w_hi, fj):
        return ("wComplDmax", {"M_th2": 256})
    if has_dmax and check_rho_t3w_eta1_q(n, k, j, 256, d_max, w_hi, fj):
        return ("rhoT3wDmax", {"M_th2": 256})

    # Compute PDD cutoff g_p >= 2 BEFORE Lagrange so zero-Lagrange PDD witnesses win first!
    bonus_k = pdd_bonus_list(facs, k)
    log_nb = math.log(n_q_floor * bonus_k)
    if float(b0) <= log_nb - 1e-3:
        g_p = 2
    else:
        exp_arg = (float(b0) - log_nb + 0.02) / (k - 1)
        if exp_arg > 55.0:
            g_p = 10 ** 24
        else:
            g_p = max(2, int(math.ceil(math.exp(exp_arg))) + 1)
    g_top = min(g_p, d_max + 1) if has_dmax else g_p
    use_dmax_top = has_dmax and (d_max + 1 <= g_p)

    # 2. Zero-Lagrange PDD witnesses (`wComplPdd`, `rhoT3wPdd` at M_th2 = 256; 0 splits!)
    if g_p <= 10 ** 12 and check_wcompl_eta1_q(n, k, j, 256, g_p - 1, w_lo, w_hi, fj):
        pdd_n = (g_p ** (k - 1)) * n_q_floor * bonus_k
        m_c, k_c, c_c, d_c = synth_log_gt_cert(pdd_n, b0)
        assert check_pdd_log_cert_q(k, n_q_floor, facs, g_p, b0, m_c, k_c, c_c, d_c)
        return ("wComplPdd", {
            "M_th2": 256, "Gp": g_p, "m_c": m_c, "k_c": k_c, "c_c": c_c, "d_c": d_c,
        })
    if g_p <= 10 ** 12 and check_rho_t3w_eta1_q(n, k, j, 256, g_p - 1, w_hi, fj):
        pdd_n = (g_p ** (k - 1)) * n_q_floor * bonus_k
        m_c, k_c, c_c, d_c = synth_log_gt_cert(pdd_n, b0)
        assert check_pdd_log_cert_q(k, n_q_floor, facs, g_p, b0, m_c, k_c, c_c, d_c)
        return ("rhoT3wPdd", {
            "M_th2": 256, "Gp": g_p, "m_c": m_c, "k_c": k_c, "c_c": c_c, "d_c": d_c,
        })

    # Compact M_th2 = 64 for Lagrange witnesses (sharp like 256 while keeping denominators compact!)
    m_th2 = 64
    th2 = th2_quartic_w_q(m_th2, j, w_hi, fj, Fraction(1, 1))
    th2_f = float(th2)
    lam_raw = Fraction(d_cell * (HKZ3_SCALE ** m), p_prev_nat)
    lam_hi = rat_ceil_sig(lam_raw, sig=4)
    log_lam_f = log_frac(lam_hi)
    assert Fraction(d_cell) * (Fraction(HKZ3_SCALE) ** m) <= lam_hi * Fraction(p_prev_nat)

    # 3. Lagrange Dmax (float pre-check before exact rational synthesis!)
    if has_dmax:
        rho_dmax = (d_max * d_max) * th2
        if _fast_lag_ok(n, k, r, w_lo_f, w_hi_f, float(rho_dmax), log_lam_f, float(b_lower)):
            is_sharp, lag_b, splits = synth_stage2_lagrange_splits(n, k, r, w_lo, w_hi, rho_dmax)
            x_u = lag_b * (lam_hi ** n)
            if 0.5 * log_frac(x_u) < float(b_lower) - 1e-4:
                uc = synth_rat_log_cert(1, x_u, b_lower)
                return ("dmax", {
                    "M_th2": m_th2, "lagBound": lag_b, "isSharp": is_sharp,
                    "splitCerts": splits, "lamHi": lam_hi, "uCert": uc,
                })

    if g_top > 10 ** 12:
        return None
    rho_top = ((g_top - 1) ** 2) * th2
    if float(rho_top) >= 0.999999:
        return None

    # 4. Direct Lagrange PDD (float pre-check!)
    if not use_dmax_top and _fast_lag_ok(n, k, r, w_lo_f, w_hi_f, float(rho_top), log_lam_f, float(b_lower)):
        is_sharp, lag_b, splits = synth_stage2_lagrange_splits(n, k, r, w_lo, w_hi, rho_top)
        x_u = lag_b * (lam_hi ** n)
        if 0.5 * log_frac(x_u) < float(b_lower) - 1e-4:
            pdd_n = (g_p ** (k - 1)) * n_q_floor * bonus_k
            m_c, k_c, c_c, d_c = synth_log_gt_cert(pdd_n, b0)
            assert check_pdd_log_cert_q(k, n_q_floor, facs, g_p, b0, m_c, k_c, c_c, d_c)
            uc = synth_rat_log_cert(1, x_u, b_lower)
            return ("pdd", {
                "M_th2": m_th2, "Gp": g_p, "m_c": m_c, "k_c": k_c, "c_c": c_c, "d_c": d_c,
                "lagBound": lag_b, "isSharp": is_sharp, "splitCerts": splits,
                "lamHi": lam_hi, "uCert": uc,
            })

    # 5. Multi-bucket dyadic PddLadder covering [1, g_top - 1] (plan in floats FIRST, then synthesize!)
    if not enable_ladder or g_top < 3:
        return None
    b_top_last = max(float(b_lower), log_nb + (k - 1) * math.log(g_top - 1) - 0.015)
    if not _fast_lag_ok(n, k, r, w_lo_f, w_hi_f, float(rho_top), log_lam_f, b_top_last - 0.01):
        return None

    # Fast float planning of bucket intervals [dLo, dHi]
    def _plan_dhi_float(d_lo_f: int, b_cur_f: float, margin_f: float = 0.08) -> int:
        if _fast_lag_ok(n, k, r, w_lo_f, w_hi_f, float(rho_top), log_lam_f, b_cur_f - margin_f):
            return g_top - 1
        best_h = d_lo_f
        step = 1
        while d_lo_f + step < g_top:
            c_h = min(g_top - 1, d_lo_f + step)
            if _fast_lag_ok(n, k, r, w_lo_f, w_hi_f, (c_h * c_h) * th2_f, log_lam_f, b_cur_f - margin_f):
                best_h = c_h
                if c_h == g_top - 1:
                    break
                step = max(step * 2, int(c_h * 0.5))
            else:
                lo_b, hi_b = best_h + 1, c_h - 1
                for _ in range(10):
                    if lo_b > hi_b:
                        break
                    mid_b = (lo_b + hi_b) // 2
                    if _fast_lag_ok(n, k, r, w_lo_f, w_hi_f, (mid_b * mid_b) * th2_f, log_lam_f, b_cur_f - margin_f):
                        best_h = mid_b
                        lo_b = mid_b + 1
                    else:
                        hi_b = mid_b - 1
                break
        return best_h

    planned: List[Tuple[int, int]] = []
    cur_f = 1
    while cur_f < g_top:
        if len(planned) >= 20:
            return None
        b_cur_f = float(b_lower) if cur_f == 1 else (log_nb + (k - 1) * math.log(cur_f) - 0.025)
        if not _fast_lag_ok(n, k, r, w_lo_f, w_hi_f, (cur_f * cur_f) * th2_f, log_lam_f, b_cur_f - 0.05):
            return None
        best_h = _plan_dhi_float(cur_f, b_cur_f, 0.08)
        planned.append((cur_f, best_h))
        cur_f = best_h + 1

    # Now synthesize exact rational certs for the planned buckets (adjusting dHi down if rational rounding tightens)
    top_pdd: Optional[Tuple[int, int, int, int]] = None
    if not use_dmax_top:
        pdd_n = (g_top ** (k - 1)) * n_q_floor * bonus_k
        top_pdd = synth_log_gt_cert(pdd_n, b0)
        assert check_pdd_log_cert_q(k, n_q_floor, facs, g_top, b0, *top_pdd)

    buckets: List[Dict[str, Any]] = []
    cur_d = 1
    p_idx = 0
    while cur_d < g_top:
        if len(buckets) >= 24:
            return None
        if cur_d == 1:
            b_lo_q = b_lower
            mc, kc, cc, dc = 0, 0, 0, 1
        else:
            b_avail = log_nb + (k - 1) * math.log(cur_d) - 0.015
            b_lo_q = rat_floor(b_avail, 100)
            pdd_n_d = (cur_d ** (k - 1)) * n_q_floor * bonus_k
            while b_lo_q > 0 and float(b_lo_q) >= math.log(pdd_n_d) - 0.015:
                b_lo_q -= Fraction(1, 100)
            mc, kc, cc, dc = synth_log_gt_cert(pdd_n_d, b_lo_q)
            assert check_pdd_log_cert_q(k, n_q_floor, facs, cur_d, b_lo_q, mc, kc, cc, dc)

        def test_dhi(d_hi: int) -> Optional[Tuple[bool, Fraction, List[Dict[str, Any]], Tuple[int, int, Fraction]]]:
            rho_d = (d_hi * d_hi) * th2
            if float(rho_d) >= 0.999999:
                return None
            ish, lb, sp = synth_stage2_lagrange_splits(n, k, r, w_lo, w_hi, rho_d)
            xu = lb * (lam_hi ** n)
            if 0.5 * log_frac(xu) < float(b_lo_q) - 1e-4:
                uc = synth_rat_log_cert(1, xu, b_lo_q)
                return ish, lb, sp, uc
            return None

        # Use planned dHi hint first (or compute fresh float hint if shifted!)
        if p_idx < len(planned) and planned[p_idx][0] == cur_d:
            hint_hi = planned[p_idx][1]
            p_idx += 1
        else:
            hint_hi = _plan_dhi_float(cur_d, float(b_lo_q), 0.08)
        hint_hi = max(cur_d, min(g_top - 1, hint_hi))
        res_h = test_dhi(hint_hi)
        if res_h is not None:
            best_hi, best_res = hint_hi, res_h
        else:
            # Fast multiplicative backoff + at most 3 exact bisection steps
            best_hi, best_res = -1, None
            for frac in (0.90, 0.75, 0.50):
                cand_h = max(cur_d, cur_d + int(frac * (hint_hi - cur_d)))
                r_c = test_dhi(cand_h)
                if r_c is not None:
                    best_hi, best_res = cand_h, r_c
                    break
            if best_res is None:
                res_cur = test_dhi(cur_d)
                if res_cur is None:
                    return None
                best_hi, best_res = cur_d, res_cur
                lo_b, hi_b = cur_d + 1, min(hint_hi - 1, cur_d + int(0.50 * (hint_hi - cur_d)))
                for _ in range(4):
                    if lo_b > hi_b:
                        break
                    mid_b = (lo_b + hi_b) // 2
                    r_m = test_dhi(mid_b)
                    if r_m is not None:
                        best_hi, best_res = mid_b, r_m
                        lo_b = mid_b + 1
                    else:
                        hi_b = mid_b - 1
        ish, lb, sp, uc = best_res
        buckets.append({
            "dLo": cur_d, "dHi": best_hi, "bLower": b_lo_q,
            "m_c": mc, "k_c": kc, "c_c": cc, "d_c": dc,
            "lagBound": lb, "isSharp": ish, "splitCerts": sp,
            "lamHi": lam_hi, "uCert": uc,
        })
        cur_d = best_hi + 1

    return ("pddLadder", {"M_th2": m_th2, "gTop": g_top, "topPdd": top_pdd, "buckets": buckets})


# ==============================================================================
# 7. Exact Per-Cell Multi-Stage & Multi-Round Chain Synthesizer
# ==============================================================================


@lru_cache(maxsize=4096)
def _q_prod_cap_f(w_hi_q: Fraction, j: int, m_th2: int = 256) -> float:
    return float(q_prod_cap_w_quartic(m_th2, w_hi_q, j))


def _q_quartic_up_f(m_grid: int, w: float) -> float:
    """Exact float mirror of `q_quartic_of_w_up_q(m_grid, w)` (zero clamping of small `w`)."""
    if w <= 0.0:
        return 1.0
    if w >= 0.5:
        return 2.0
    # Lower bound m from (m/M)^8 >= w * (1 + m/M)
    lo, hi = 0, m_grid
    while lo < hi:
        mid = (lo + hi) // 2
        t = mid / m_grid
        t2 = t * t
        t4 = t2 * t2
        if (t4 * t4) / (1.0 + t) >= w:
            hi = mid
        else:
            lo = mid + 1
    return (m_grid + lo) / m_grid


def _fast_stage2_jk_ok_f(
    n: int, k: int, r: int, j: int, w_lo_f: float, w_hi_f: float, w_hi_q: Fraction,
    fj_f: float, b0_f: float, b_lo_f: float, log_lam_f: float,
    log_nq_f: float, pdd_bonus_log_k: float, enable_ladder: bool = True,
) -> bool:
    """Sub-millisecond float check mirroring `synth_stage2_witness_hkz3` for fast planning."""
    gap_k = 1.0 / (k + 1) - 1.0 / (n + 1)
    gap_k_sq = gap_k * gap_k
    if 0.5 * fj_f <= gap_k_sq + 1e-12:
        return True
    th2_rho_f = _q_prod_cap_f(w_hi_q, j, 256) * ((fj_f / j) ** j)
    th2_f = _q_prod_cap_f(w_hi_q, j, 64) * ((fj_f / j) ** j)
    e = n - k
    has_dmax = e < len(SUBSET_DMAX_17)
    d_max = SUBSET_DMAX_17[e] if has_dmax else 0
    if has_dmax:
        if 0.5 * e < (1.0 - (d_max * d_max) * th2_rho_f) * w_lo_f - 1e-9:
            return True
        w_c = min(0.5, (d_max * d_max) * th2_rho_f * w_hi_f)
        q_c = _q_quartic_up_f(256, w_c)
        if q_c * 0.25 * fj_f <= gap_k_sq:
            return True
        if _fast_lag_ok(n, k, r, w_lo_f, w_hi_f, (d_max * d_max) * th2_f, log_lam_f, b_lo_f - 0.02):
            return True
    log_nb = log_nq_f + pdd_bonus_log_k
    if b0_f <= log_nb - 1e-3:
        g_p = 2
    else:
        ea = (b0_f - log_nb + 0.02) / (k - 1)
        g_p = 10 ** 24 if ea > 55.0 else max(2, int(math.floor(math.exp(ea))) + 1)
    g_top = min(g_p, d_max + 1) if has_dmax else g_p
    if g_p <= 10 ** 12:
        if 0.5 * e < (1.0 - ((g_p - 1) ** 2) * th2_rho_f) * w_lo_f - 1e-9:
            return True
        w_c = min(0.5, ((g_p - 1) ** 2) * th2_rho_f * w_hi_f)
        q_c = _q_quartic_up_f(256, w_c)
        if q_c * 0.25 * fj_f <= gap_k_sq:
            return True
    if g_top > 10 ** 12:
        return False
    rho_top = ((g_top - 1) ** 2) * th2_f
    if rho_top >= 0.9999:
        return False
    if _fast_lag_ok(n, k, r, w_lo_f, w_hi_f, rho_top, log_lam_f, b_lo_f - 0.02):
        return True
    if not enable_ladder or g_top < 3:
        return False
    b_top_last = max(b_lo_f, log_nb + (k - 1) * math.log(g_top - 1) - 0.02)
    if not _fast_lag_ok(n, k, r, w_lo_f, w_hi_f, rho_top, log_lam_f, b_top_last - 0.02):
        return False
    cur_f = 1
    steps = 0
    while cur_f < g_top:
        steps += 1
        if steps > 20:
            return False
        b_cf = b_lo_f if cur_f == 1 else (log_nb + (k - 1) * math.log(cur_f) - 0.025)
        if not _fast_lag_ok(n, k, r, w_lo_f, w_hi_f, (cur_f * cur_f) * th2_f, log_lam_f, b_cf - 0.03):
            return False
        if _fast_lag_ok(n, k, r, w_lo_f, w_hi_f, rho_top, log_lam_f, b_cf - 0.03):
            return True
        best_h = cur_f
        step = 1
        while cur_f + step < g_top:
            c_h = min(g_top - 1, cur_f + step)
            if _fast_lag_ok(n, k, r, w_lo_f, w_hi_f, (c_h * c_h) * th2_f, log_lam_f, b_cf - 0.03):
                best_h = c_h
                if c_h == g_top - 1:
                    break
                step = max(step * 2, int(c_h * 0.5))
            else:
                break
        cur_f = best_h + 1
    return True


def _eval_hkz3_f64(fs_raw: Sequence[float]) -> float:
    m = len(fs_raw)
    cands: List[List[float]] = [list(fs_raw)]
    for rho in (1.0, 0.98, 0.95, 0.90, 0.85, 0.793):
        g = pav_geom_rho_f64(fs_raw, rho)
        cands.append([min(fs_raw[j], g[j]) for j in range(m)])
    best_lp = -1e18
    for cand in cands:
        ok = True
        for j in range(m):
            prev = cand[j - 1] if j > 0 else 0.0
            if cand[j] <= prev + 1e-15:
                ok = False
                break
        if not ok:
            continue
        lps = [0.0] * m
        for b in range(m):
            best_b = 1e18
            for a in range(b + 1):
                pf = cand[a - 1] if a > 0 else 0.0
                pl = lps[a - 1] if a > 0 else 0.0
                L = b - a + 1
                v = pl + L * math.log(cand[b] - pf) - LOG_HKZ3[L]
                if v < best_b:
                    best_b = v
            lps[b] = best_b
        if lps[m - 1] > best_lp:
            best_lp = lps[m - 1]
    return best_lp


def _plan_rounds_float(
    n: int, r: int, d_cell: int, s_max: int, h_val_f: float,
    w_lo_f: float, w_hi_f: float, w_hi_q: Fraction, f0_f: Sequence[float], f_top_f: Sequence[float],
    b_prior_global_f: Optional[float], b_scen_f: float, b_tgt_f: float,
    log_nq_f: float, pdd_bonus_logs: Dict[int, float],
) -> Optional[List[float]]:
    """Fast float planner returning a list of intermediate `B_mid` values (empty if 1 round suffices),
    or `None` if the cell cannot close. Applies `L5b` (`kMax = n - j - 1` when `s_max < j`) and
    optional `b_prior_global_f`."""
    m = n - 1 - r
    log_d = math.log(d_cell)
    log_h = math.log(h_val_f)

    def eval_cur(fv: Sequence[float]) -> Tuple[float, float]:
        lp = _eval_hkz3_f64(fv)
        return 0.5 * n * (log_d - log_h - lp), log_d - lp

    b0_f, ll0_f = eval_cur(f0_f)
    if b0_f <= b_scen_f - 0.005:
        return []
    b_top_f, _ = eval_cur(f_top_f)
    if b_top_f > b_scen_f - 0.003:
        return None

    def run_plan(enable_ladder: bool) -> Optional[List[float]]:
        def push_f(b_prior_f: float, b_end_f: float, b_lo_f: float) -> float:
            f_cur = list(f0_f)
            b_cur, ll_cur = b0_f, ll0_f
            for _ in range(16):
                b0_step = min(b_prior_f, b_cur)
                f_nxt = list(f_cur)
                moved = False
                for j in range(1, m + 1):
                    fh = f_top_f[j - 1]
                    if f_cur[j - 1] >= fh - 1e-11:
                        continue
                    k_max = (n - j - 1) if s_max < j else (n - j)

                    def ok_at(fv: float) -> bool:
                        for k in range(2, k_max + 1):
                            if not _fast_stage2_jk_ok_f(
                                n, k, r, j, w_lo_f, w_hi_f, w_hi_q, fv, b0_step, b_lo_f, ll_cur,
                                log_nq_f, pdd_bonus_logs[k], enable_ladder=enable_ladder,
                            ):
                                return False
                        return True

                    if ok_at(fh):
                        f_nxt[j - 1] = fh
                        moved = True
                    else:
                        lo, hi = f_cur[j - 1], fh
                        best = lo
                        for _ in range(8):
                            mid = math.sqrt(lo * hi) if lo > 0.0 else 0.5 * (lo + hi)
                            if ok_at(mid):
                                best = mid
                                lo = mid
                            else:
                                hi = mid
                        if best > f_cur[j - 1] * 1.005:
                            f_nxt[j - 1] = best
                            moved = True
                if not moved:
                    break
                f_cur = f_nxt
                b_cur, ll_cur = eval_cur(f_cur)
                if b_cur <= b_end_f - 0.003:
                    return b_cur
            return b_cur

        b_prior = min(b_prior_global_f, b0_f + 0.02) if b_prior_global_f is not None else (b0_f + 0.02)
        planned_mids: List[float] = []
        for _ in range(14):
            bf = push_f(b_prior, b_scen_f, b_tgt_f)
            if bf <= b_scen_f - 0.003:
                return planned_mids
            hi_try = b_prior - 0.25
            if hi_try <= b_tgt_f:
                return None
            hi = min(hi_try, bf + 0.08) if bf < hi_try - 0.15 else hi_try
            if push_f(b_prior, hi, hi) > hi - 0.003:
                if hi < hi_try and push_f(b_prior, hi_try, hi_try) <= hi_try - 0.003:
                    hi = hi_try
                else:
                    return None
            lo = b_tgt_f
            best_m = hi
            for _ in range(6):
                mid = 0.5 * (lo + hi)
                if push_f(b_prior, mid, mid) <= mid - 0.003:
                    best_m = mid
                    hi = mid
                else:
                    lo = mid
            b_mid = min(hi_try, best_m + 0.60)
            planned_mids.append(b_mid)
            b_prior = b_mid
        return None

    res_fast = run_plan(False)
    if res_fast is not None and len(res_fast) <= 3:
        return res_fast
    res_lad = run_plan(True)
    if res_lad is not None and (res_fast is None or len(res_lad) < len(res_fast)):
        return res_lad
    return res_fast


def synth_cell_chain_ign(
    n: int, r: int, a_rep: int, d_cell: int, s_max: int, hw_idx: int, h_val: Fraction,
    w_lo: Fraction, w_hi: Fraction, b_prior_global: Optional[Fraction],
    b_scen: Fraction, b_tgt: Fraction,
    rpp_by_j: Dict[int, Tuple[int, Fraction]],  # j -> (rppIdx, r_rad)
    n_q_floor: int, facs: Sequence[Tuple[int, int]],
) -> Optional[Dict[str, Any]]:
    """Synthesize and 100%-verify a `QuarticCellChainIgnitionCert` (`mode := .hkz3`, `L5b` + `L5a`)."""
    m = n - 1 - r
    x_raw = Fraction(4 * n * n * d_cell, 1) / h_val
    x_q = rat_ceil_sig(x_raw, sig=8)
    assert 4 * n * n * d_cell <= x_q * h_val

    f_top_raw = [4 * (rpp_by_j[j][1] ** 2) for j in range(1, m + 1)]
    f_top: List[Fraction] = []
    for j in range(1, m + 1):
        den_f = 10000000 if j == 1 else (1000000 if j <= 6 else 100000)
        fr = f_top_raw[j - 1]
        fq = Fraction((fr.numerator * den_f) // fr.denominator, den_f)
        if fq <= 0:
            fq = Fraction((fr.numerator * 10000000) // fr.denominator, 10000000)
        assert 0 < fq <= fr
        f_top.append(fq)
    f0_clean: List[Fraction] = []
    for j in range(1, m + 1):
        cap_j = min(f_top[j - 1], Fraction(20, 27) * flag_fdelta_zero_q(n, j))
        c = Fraction((cap_j.numerator * 1000000) // cap_j.denominator, 1000000)
        assert c > 0 and c <= cap_j
        f0_clean.append(c)

    w_lo_f, w_hi_f = float(w_lo), float(w_hi)
    log_nq_f = math.log(n_q_floor)
    pdd_bonus_logs = {k: math.log(pdd_bonus_list(facs, k)) for k in range(2, n)}
    b_pg_f = float(b_prior_global) if b_prior_global is not None else None
    planned_mids = _plan_rounds_float(
        n, r, d_cell, s_max, float(h_val), w_lo_f, w_hi_f, w_hi,
        [float(x) for x in f0_clean], [float(x) for x in f_top],
        b_pg_f, float(b_scen), float(b_tgt), log_nq_f, pdd_bonus_logs,
    )
    if planned_mids is None:
        return None

    init_stage = synth_hkz3_row(n, r, d_cell, x_q, f0_clean)
    if init_stage["B_stage"] <= b_scen:
        return {
            "mode": "hkz3", "r": r, "a": a_rep, "dCell": d_cell, "sMax": s_max,
            "hwIdx": hw_idx, "initStage": init_stage, "rounds": [], "steps": [],
        }

    top_stage = synth_hkz3_row(n, r, d_cell, x_q, f_top, b_cap=b_scen)
    if top_stage["B_stage"] > b_scen:
        return None

    log_d_f = math.log(d_cell)
    log_h_f = math.log(float(h_val))

    def push_steps(b_prior: Fraction, b_end: Fraction, b_lower: Fraction) -> Tuple[bool, Fraction, List[Dict[str, Any]]]:
        curr = init_stage
        steps: List[Dict[str, Any]] = []
        b_lo_f = float(b_lower)
        b_end_f = float(b_end)

        # Step 0 (FREE): zero-Lagrange warmup (`T3w` + `L5b` + `wCompl` + `rhoT3w`; 0 splits!)
        b0_init = min(b_prior, curr["B_stage"])
        b0_init_f = float(b0_init)
        p_init_nat = curr["PsNat"][m - 1]
        f_free = list(curr["Fs"])
        adv_free: List[Dict[str, Any]] = []
        moved_free = False
        for j_idx in range(m - 1, -1, -1):
            j = j_idx + 1
            f_prev = curr["Fs"][j_idx]
            f_hi = f_top[j_idx]
            if f_prev >= f_hi:
                continue
            rpp_idx, _ = rpp_by_j[j]
            k_max = (n - j - 1) if s_max < j else (n - j)

            def ok_zero_f(fv: float) -> bool:
                th2_f = _q_prod_cap_f(w_hi, j) * ((fv / j) ** j)
                for k in range(2, k_max + 1):
                    gap = 1.0 / (k + 1) - 1.0 / (n + 1)
                    if 0.5 * fv <= gap * gap + 1e-12:
                        continue
                    e = n - k
                    ok_k = False
                    if e < len(SUBSET_DMAX_17):
                        dm = SUBSET_DMAX_17[e]
                        if 0.5 * e < (1.0 - (dm * dm) * th2_f) * w_lo_f - 1e-9:
                            ok_k = True
                        else:
                            qc = _q_quartic_up_f(256, min(0.5, (dm * dm) * th2_f * w_hi_f))
                            if qc * 0.25 * fv <= gap * gap:
                                ok_k = True
                    if not ok_k:
                        ea = (b0_init_f - (log_nq_f + pdd_bonus_logs[k]) + 0.02) / (k - 1)
                        gp = 10 ** 24 if ea > 55.0 else max(2, int(math.floor(math.exp(ea))) + 1)
                        if gp <= 10 ** 12:
                            if 0.5 * e < (1.0 - ((gp - 1) ** 2) * th2_f) * w_lo_f - 1e-9:
                                ok_k = True
                            else:
                                qc = _q_quartic_up_f(256, min(0.5, ((gp - 1) ** 2) * th2_f * w_hi_f))
                                if qc * 0.25 * fv <= gap * gap:
                                    ok_k = True
                    if not ok_k:
                        return False
                return True

            lo_f, hi_f = float(f_prev), float(f_hi)
            best_f = lo_f
            if ok_zero_f(hi_f):
                best_f = hi_f
            else:
                for _ in range(10):
                    mf = 0.5 * (lo_f + hi_f)
                    if ok_zero_f(mf):
                        best_f = mf
                        lo_f = mf
                    else:
                        hi_f = mf
            if best_f > float(f_prev) * 1.03:
                den_mid = 100000 if j <= 3 else 10000
                cand_q = f_hi if best_f >= hi_f - 1e-12 else Fraction(int(math.floor(best_f * den_mid)), den_mid)
                if cand_q > f_prev and cand_q <= f_hi:
                    certs_r: List[Tuple[int, Tuple[str, Any]]] = []
                    ok_r = True
                    for k in range(2, k_max + 1):
                        if check_t3w_fj_closed_q(n, k, cand_q):
                            continue
                        e = n - k
                        if e < len(SUBSET_DMAX_17) and check_wcompl_eta1_q(n, k, j, 256, SUBSET_DMAX_17[e], w_lo, w_hi, cand_q):
                            certs_r.append((k, ("wComplDmax", {"M_th2": 256})))
                            continue
                        if e < len(SUBSET_DMAX_17) and check_rho_t3w_eta1_q(n, k, j, 256, SUBSET_DMAX_17[e], w_hi, cand_q):
                            certs_r.append((k, ("rhoT3wDmax", {"M_th2": 256})))
                            continue
                        w_k = synth_stage2_witness_hkz3(
                            n, k, r, m, j, d_cell, p_init_nat,
                            w_lo, w_hi, cand_q, b0_init, b_lower, n_q_floor, facs, enable_ladder=False,
                        )
                        if w_k is None or w_k[0] not in ("T3w", "wComplDmax", "rhoT3wDmax", "wComplPdd", "rhoT3wPdd"):
                            ok_r = False
                            break
                        if w_k[0] != "T3w":
                            certs_r.append((k, w_k))
                    if ok_r:
                        f_free[j_idx] = cand_q
                        adv_free.append({"jIdx": j_idx, "rppIdx": rpp_idx, "s2Certs": certs_r})
                        moved_free = True
        if moved_free:
            adv_free.sort(key=lambda a: a["jIdx"])
            nxt_free = synth_hkz3_row(n, r, d_cell, x_q, f_free, b_cap=b_end)
            if nxt_free["B_stage"] <= curr["B_stage"] - Fraction(2, 1) or nxt_free["B_stage"] <= b_end:
                steps.append({"next": nxt_free, "advances": adv_free})
                curr = nxt_free
                if curr["B_stage"] <= b_end:
                    return True, curr["B_stage"], steps

        # Main Lagrange steps: try enable_ladder=False FIRST (avoids pddLadder bloat!),
        # iterate high-j first & STOP EARLY as soon as B_stage <= b_end!
        for _ in range(15):
            p_prev_nat = curr["PsNat"][m - 1]
            b0 = min(b_prior, curr["B_stage"])
            b0_f = float(b0)
            log_lam_f = log_frac(Fraction(d_cell * (HKZ3_SCALE ** m), p_prev_nat))
            f_next = list(curr["Fs"])
            advances: List[Dict[str, Any]] = []
            moved = False

            for use_ladder in (False, True):
                if moved:
                    break
                for j_idx in range(m - 1, -1, -1):
                    j = j_idx + 1
                    f_prev = curr["Fs"][j_idx]
                    f_hi = f_top[j_idx]
                    if f_prev >= f_hi:
                        continue
                    rpp_idx, _ = rpp_by_j[j]
                    k_max = (n - j - 1) if s_max < j else (n - j)

                    def ok_f(fv: float) -> bool:
                        for k in range(2, k_max + 1):
                            if not _fast_stage2_jk_ok_f(
                                n, k, r, j, w_lo_f, w_hi_f, w_hi, fv, b0_f, b_lo_f, log_lam_f, log_nq_f,
                                pdd_bonus_logs[k], enable_ladder=use_ladder,
                            ):
                                return False
                        return True

                    def try_fj(fj_q: Fraction) -> Optional[List[Tuple[int, Tuple[str, Any]]]]:
                        certs: List[Tuple[int, Tuple[str, Any]]] = []
                        for k in range(2, k_max + 1):
                            w = synth_stage2_witness_hkz3(
                                n, k, r, m, j, d_cell, p_prev_nat,
                                w_lo, w_hi, fj_q, b0, b_lower, n_q_floor, facs, enable_ladder=use_ladder,
                            )
                            if w is None:
                                return None
                            if w[0] != "T3w":
                                certs.append((k, w))
                        return certs

                    advanced_j = False
                    if ok_f(float(f_hi)):
                        certs_hi = try_fj(f_hi)
                        if certs_hi is not None:
                            f_next[j_idx] = f_hi
                            advances.append({"jIdx": j_idx, "rppIdx": rpp_idx, "s2Certs": certs_hi})
                            moved = True
                            advanced_j = True
                    if not advanced_j:
                        lo_f, hi_f = float(f_prev), float(f_hi)
                        best_f = lo_f
                        for _ in range(8):
                            mid_f = math.sqrt(lo_f * hi_f) if lo_f > 0.0 else 0.5 * (lo_f + hi_f)
                            if ok_f(mid_f):
                                best_f = mid_f
                                lo_f = mid_f
                            else:
                                hi_f = mid_f
                        min_ratio = 1.40 if len(advances) > 0 else 1.015
                        if best_f > float(f_prev) * min_ratio:
                            den_mid = 100000 if j <= 3 else (10000 if j <= 7 else 2000)
                            for scale_back in (1.0, 0.94, 0.85, 0.72):
                                val_f = float(f_prev) + scale_back * (best_f - float(f_prev))
                                cand_q = Fraction(int(math.floor(val_f * den_mid)), den_mid)
                                if cand_q <= f_prev or cand_q > f_hi:
                                    continue
                                cm = try_fj(cand_q)
                                if cm is not None:
                                    f_next[j_idx] = cand_q
                                    advances.append({"jIdx": j_idx, "rppIdx": rpp_idx, "s2Certs": cm})
                                    moved = True
                                    advanced_j = True
                                    break
                    # Early stop once f_next ALREADY achieves B_stage <= b_end!
                    if advanced_j:
                        lp_est = _eval_hkz3_f64([float(x) for x in f_next])
                        if 0.5 * n * (log_d_f - log_h_f - lp_est) <= b_end_f - 0.015:
                            nxt_chk = synth_hkz3_row(n, r, d_cell, x_q, f_next, b_cap=b_end)
                            if nxt_chk["B_stage"] <= b_end:
                                advances.sort(key=lambda a: a["jIdx"])
                                steps.append({"next": nxt_chk, "advances": advances})
                                return True, nxt_chk["B_stage"], steps

            if not moved:
                return False, curr["B_stage"], steps
            advances.sort(key=lambda a: a["jIdx"])
            nxt = synth_hkz3_row(n, r, d_cell, x_q, f_next, b_cap=b_end)
            steps.append({"next": nxt, "advances": advances})
            curr = nxt
            if curr["B_stage"] <= b_end:
                return True, curr["B_stage"], steps
        return (curr["B_stage"] <= b_end), curr["B_stage"], steps

    # Execute planned rounds first, with adaptive binary-search fallback if exact rational rounding needs an extra round
    b_prior = min(b_prior_global, init_stage["B_stage"]) if b_prior_global is not None else init_stage["B_stage"]
    rounds: List[Dict[str, Any]] = []
    for mid_f in planned_mids:
        for delta in (0.0, 1.00, 3.00):
            b_mid_q = rat_ceil(mid_f + delta, 50)
            if b_mid_q >= b_prior or b_mid_q <= b_tgt:
                continue
            ok_m, _, m_steps = push_steps(b_prior, b_mid_q, b_mid_q)
            if ok_m:
                rounds.append({"B_mid": b_mid_q, "steps": m_steps})
                b_prior = min(b_prior, b_mid_q)
                break

    for _ in range(10):
        ok_fin, b_fin, final_steps = push_steps(b_prior, b_scen, b_tgt)
        if ok_fin:
            return {
                "mode": "hkz3", "r": r, "a": a_rep, "dCell": d_cell, "sMax": s_max,
                "hwIdx": hw_idx, "initStage": init_stage, "rounds": rounds, "steps": final_steps,
            }
        hi_try = b_prior - Fraction(1, 5)
        if hi_try <= b_tgt:
            return None
        ok_hi, _, hi_steps = push_steps(b_prior, hi_try, hi_try)
        if not ok_hi:
            return None
        lo_m, hi_m = float(b_tgt), float(hi_try)
        best_mid, best_steps = hi_try, hi_steps
        for _ in range(5):
            mid_q = rat_ceil(0.5 * (lo_m + hi_m), 50)
            if mid_q >= best_mid or mid_q <= b_tgt:
                break
            ok_m, _, m_steps = push_steps(b_prior, mid_q, mid_q)
            if ok_m:
                best_mid, best_steps = mid_q, m_steps
                hi_m = float(mid_q)
            else:
                lo_m = float(mid_q)
        rounds.append({"B_mid": best_mid, "steps": best_steps})
        b_prior = min(b_prior, best_mid)
    return None


# ==============================================================================
# 8. Interval Worker: Synthesize Complete `WIntervalChainIgnition`
# ==============================================================================


def solve_interval_worker(
    args: Tuple[int, int, Fraction, Fraction, Optional[Fraction], Fraction, Fraction, int, Dict[Tuple[int, int], int], List[Dict[str, Any]]]
) -> Dict[str, Any]:
    rd_idx, idx, w_lo, w_hi, b_prior_global, b_scen, b_tgt, n_q_floor, caps, calc_table = args
    t0 = time.time()
    ranks = list(range(5, R_HI + 1))
    hw_table = synth_hw_table_for_interval(N_DIM, ranks, w_lo, w_hi, calc_table)
    hw_by_r = {e["r"]: (i, e["H_val"]) for i, e in enumerate(hw_table)}

    # Fast float 30-tangent R++ hints
    rpp_hints = _fast_rpp_tang_hints_for_interval(N_DIM, 11, float(w_lo), float(w_hi))

    def get_r_hint(j: int, s_eff: int) -> float:
        return rpp_hints[j][min(j - 1, s_eff)]

    # Build deduplicated 30-tangent rppTable keyed by (j, sMax_eff)
    rpp_table: List[Dict[str, Any]] = []
    rpp_lookup: Dict[Tuple[int, int], Tuple[int, Fraction]] = {}

    def get_rpp(j: int, s_max: int) -> Tuple[int, Fraction]:
        s_eff = min(j - 1, s_max)
        key = (j, s_eff)
        if key in rpp_lookup:
            return rpp_lookup[key]
        r_target = get_r_hint(j, s_eff)
        s_share = s_eff
        for s_try in range(s_eff + 1, j):
            if get_r_hint(j, s_try) >= r_target - 1.5e-5:
                s_share = s_try
            else:
                break
        if (j, s_share) in rpp_lookup:
            rpp_lookup[key] = rpp_lookup[(j, s_share)]
            return rpp_lookup[key]
        entry = synth_rpp_entry_tang_exact(N_DIM, j, s_share, w_lo, w_hi, get_r_hint(j, s_share))
        rpp_idx = len(rpp_table)
        rpp_table.append(entry)
        val = (rpp_idx, entry["r_rad"])
        for s_fill in range(s_eff, s_share + 1):
            rpp_lookup[(j, s_fill)] = val
        return val

    # Group active cells by rank
    by_r: Dict[int, List[Tuple[int, int]]] = {}
    for (r, a), d in sorted(caps.items()):
        by_r.setdefault(r, []).append((a, d))

    w_lo_f, w_hi_f = float(w_lo), float(w_hi)
    log_nq_f = math.log(n_q_floor)
    b_pg_f = float(b_prior_global) if b_prior_global is not None else None
    pdd_bonus_logs = {k: math.log(pdd_bonus_list(FACS_BASE, k)) for k in range(2, N_DIM)}
    cells_out: List[Dict[str, Any]] = []
    for r in ranks:
        m = N_DIM - 1 - r
        hw_idx, h_val = hw_by_r[r]
        h_val_f = float(h_val)
        ra_list = sorted(by_r[r])  # ascending a (descending sMax, ascending d)

        def float_group_ok(sub: Sequence[Tuple[int, int]]) -> bool:
            d_sub = max(d for _, d in sub)
            s_sub = max(N_DIM - a for a, _ in sub)
            f_top_f = [4.0 * ((get_r_hint(j, min(j - 1, s_sub)) - 0.00004) ** 2) for j in range(1, m + 1)]
            f0_f = [min(f_top_f[j - 1], (20.0 / 27.0) * float(flag_fdelta_zero_q(N_DIM, j))) for j in range(1, m + 1)]
            return _plan_rounds_float(
                N_DIM, r, d_sub, s_sub, h_val_f, w_lo_f, w_hi_f, w_hi,
                f0_f, f_top_f, b_pg_f, float(b_scen), float(b_tgt), log_nq_f, pdd_bonus_logs,
            ) is not None

        def build_group(sub: Sequence[Tuple[int, int]]) -> Optional[Dict[str, Any]]:
            d_sub = max(d for _, d in sub)
            s_sub = max(N_DIM - a for a, _ in sub)
            a_rep = min(a for a, _ in sub)
            rpp_by_j = {j: get_rpp(j, s_sub) for j in range(1, m + 1)}
            return synth_cell_chain_ign(
                N_DIM, r, a_rep, d_sub, s_sub, hw_idx, h_val,
                w_lo, w_hi, b_prior_global, b_scen, b_tgt, rpp_by_j, n_q_floor, FACS_BASE,
            )

        if float_group_ok(ra_list):
            c_all = build_group(ra_list)
            if c_all is not None:
                cells_out.append(c_all)
                continue

        pos = 0
        while pos < len(ra_list):
            best_c = None
            best_end = -1
            for end in range(len(ra_list) - 1, pos - 1, -1):
                sub = ra_list[pos : end + 1]
                if end > pos and not float_group_ok(sub):
                    continue
                c_try = build_group(sub)
                if c_try is not None:
                    best_c = c_try
                    best_end = end
                    break
            if best_c is None:
                raise RuntimeError(
                    f"Round {rd_idx} interval [{float(w_lo):.3f},{float(w_hi):.3f}] FAILED at r={r} a={ra_list[pos][0]} d={ra_list[pos][1]}!"
                )
            cells_out.append(best_c)
            pos = best_end + 1

    # Overflow cell: r = 12, a = 13, dCell = 17^12, sMax = 4
    hw_ov_idx, h_ov_val = hw_by_r[R_HI]
    m_ov = N_DIM - 1 - R_HI
    rpp_ov = {j: get_rpp(j, N_DIM - 1 - R_HI) for j in range(1, m_ov + 1)}
    ov_cell = synth_cell_chain_ign(
        N_DIM, R_HI, R_HI + 1, 17 ** R_HI, N_DIM - 1 - R_HI, hw_ov_idx, h_ov_val,
        w_lo, w_hi, b_prior_global, b_scen, b_tgt, rpp_ov, n_q_floor, FACS_BASE,
    )
    if ov_cell is None:
        raise RuntimeError(f"Round {rd_idx} overflow cell failed on [{w_lo}, {w_hi}]!")

    # Verify checkCapCoverIgnition bit-for-bit
    for (r, a), d in caps.items():
        assert any(c["r"] == r and d <= c["dCell"] and (N_DIM - a) <= c["sMax"] for c in cells_out), (
            f"Cap cover missing ({r},{a})={d}"
        )
    assert ov_cell["r"] == R_HI and (17 ** R_HI) <= ov_cell["dCell"] and (N_DIM - 1 - R_HI) <= ov_cell["sMax"]

    elapsed = time.time() - t0
    return {
        "rd_idx": rd_idx,
        "idx": idx,
        "lo": w_lo,
        "hi": w_hi,
        "hwTable": hw_table,
        "rppTable": rpp_table,
        "cells": cells_out,
        "overflowCell": ov_cell,
        "elapsed": elapsed,
    }


# ==============================================================================
# 9. Prime Selection (Knapsack DP) & Exact `W17QuarticPrimeCert` Synthesizer
# ==============================================================================


def is_prime(x: int) -> bool:
    if x < 2:
        return False
    if x % 2 == 0:
        return x == 2
    d = 3
    while d * d <= x:
        if x % d == 0:
            return False
        d += 2
    return True


def pick_primes_dp(d_base: int, b_target: float, p_min: int, k_runners: int = 18) -> List[int]:
    """Exact Knapsack DP minimizing total solver cost `sum p^(k/3)` (or `p^4.5`) subject to
    `ln(d_base * prod(Q)) > b_target + 0.005`, matching `lr-wbounds pick-primes`."""
    need = b_target + 0.005 - math.log(d_base)
    cands: List[int] = []
    p = max(2, p_min)
    # Collect enough primes so greedy + 12 extra gives DP plenty of room
    acc = 0.0
    extra = 0
    while True:
        if is_prime(p) and d_base % p != 0:
            cands.append(p)
            acc += math.log(p)
            if acc >= need:
                extra += 1
                if extra >= 14:
                    break
        p += 1

    # Discretize log(p) in units of 1/200 nat (conservative floor so DP sum >= need is guaranteed!)
    scale = 200
    target_w = int(math.ceil(need * scale)) + 2
    # Cost model matching lr-wbounds: higher primes cost ~ p^5
    # Using cost(p) = (p / 100)^5 keeps floats well-scaled
    inf = 1e300
    dp = [inf] * (target_w + 1)
    dp[0] = 0.0
    choice: List[List[bool]] = [[False] * (target_w + 1) for _ in range(len(cands))]
    for idx, pr in enumerate(cands):
        w = int(math.floor(math.log(pr) * scale))
        cost = (pr / 100.0) ** 5.0
        for s in range(target_w, -1, -1):
            ns = min(target_w, s + w)
            cand_c = dp[s] + cost
            if cand_c < dp[ns]:
                dp[ns] = cand_c
                choice[idx][ns] = True
    # Reconstruct (Wait: standard backward reconstruction requires exact predecessor when clamped!)
    # Instead, keep exact predecessor pointer!
    dp2 = [inf] * (target_w + 1)
    dp2[0] = 0.0
    prev_state: List[Dict[int, Tuple[int, int]]] = [{} for _ in range(len(cands) + 1)]
    for idx, pr in enumerate(cands):
        w = int(math.floor(math.log(pr) * scale))
        cost = (pr / 100.0) ** 5.0
        new_dp = list(dp2)
        for s in range(target_w + 1):
            if dp2[s] >= inf:
                continue
            ns = min(target_w, s + w)
            cand_c = dp2[s] + cost
            if cand_c < new_dp[ns]:
                new_dp[ns] = cand_c
                prev_state[idx + 1][ns] = (s, pr)
        dp2 = new_dp
    cur = target_w
    picked: List[int] = []
    for idx in range(len(cands), 0, -1):
        if cur in prev_state[idx]:
            old_s, pr = prev_state[idx][cur]
            picked.append(pr)
            cur = old_s
    picked.sort()
    # Verify exact sum of logs
    tot_log = math.log(d_base) + sum(math.log(q) for q in picked)
    assert tot_log > b_target + 0.002, f"DP log {tot_log} <= {b_target}"
    return picked


def synth_prime_cert(d_base: int, b_target: Fraction, primes: Sequence[int]) -> Dict[str, Any]:
    prod_q = 1
    for q in primes:
        prod_q *= q
    modulus = d_base * prod_q
    m_c, k_c, c_c, d_c = synth_log_gt_cert(modulus, b_target)
    # Self-verify exact checkPrimeCert
    assert all(primes[i] < primes[i + 1] for i in range(len(primes) - 1))
    assert all(is_prime(q) and d_base % q != 0 for q in primes)
    assert d_base * prod_q == modulus
    assert b_target + Fraction(k_c * c_c, d_c) <= Fraction(m_c)
    assert (13591409143 ** m_c) * (d_c ** k_c) < modulus * (5000000000 ** m_c) * ((c_c + d_c) ** k_c)
    return {
        "D": d_base, "B_cert": b_target, "primes": list(primes),
        "m_c": m_c, "k_c": k_c, "c_c": c_c, "d_c": d_c,
        "modulus": modulus, "prod_q": prod_q,
        "log_mod": math.log(modulus),
    }


def synth_nq_floor(d_base: int, b_target: Fraction) -> Tuple[int, Tuple[int, int, Fraction]]:
    """Compute `NQ_floor_17` and `RatLogCert` proving `log(d_base * NQ_floor_17) < b_target`
    via `checkRatLogCert 2 (d_base * NQ_floor_17) b_target cert = true`!"""
    # log(d_base * NQ) = b_target - 0.002 => NQ = floor(exp(b_target - 0.002) / d_base)
    log_nq = float(b_target) - 0.002 - math.log(d_base)
    # Use high-precision integer exp via Taylor or decimal!
    from decimal import Decimal, getcontext
    getcontext().prec = 260
    e_val = (Decimal(str(float(b_target))) - Decimal("0.002")).exp()
    nq_floor = int(e_val // Decimal(d_base))
    mod_q = Fraction(d_base * nq_floor, 1)
    m, t, r_q = synth_rat_log_cert(2, mod_q, b_target)
    assert check_rat_log_cert_q(2, mod_q, b_target, m, t, r_q)
    return nq_floor, (m, t, r_q)


# ==============================================================================
# 10. Lean 4 Emitter (`LonelyRunner/Sieve/StagedCellsW17Sound18.lean`)
# ==============================================================================


def fmt_neg_cert(c: Dict[str, Any]) -> str:
    return (
        f"⟨{fmt_rat_lean(c['muLo'])}, {fmt_rat_lean(c['muHi'])}, {c['kMu']}, "
        f"{fmt_rat_lean(c['tbL'])}, {fmt_rat_lean(c['tbR'])}, {c['kB']}, "
        f"{fmt_rat_lean(c['tiL'])}, {fmt_rat_lean(c['tiR'])}, {c['kI']}⟩"
    )


def fmt_pos_cert(c: Dict[str, Any]) -> str:
    mode = "true" if c["isMonoDec"] else "false"
    return (
        f"⟨{fmt_rat_lean(c['lamLo'])}, {fmt_rat_lean(c['lamHi'])}, {c['kLam']}, "
        f"{mode}, {fmt_rat_lean(c['tL'])}, {fmt_rat_lean(c['tR'])}, {c['kB']}⟩"
    )


def fmt_hw_entry(e: Dict[str, Any]) -> str:
    p_str = " ".join(str(x) for x in e["params"])
    return f"QuarticHWEntryIgnition.ofStd ⟨{e['r']}, {fmt_rat_lean(e['H_val'])}, .{e['kind']} {p_str} {e['calc_tag']}⟩"


def fmt_rpp_entry(e: Dict[str, Any]) -> str:
    rows_s: List[str] = []
    for ca, cb in e["coloopRows"]:
        sa = "[" + ", ".join(f"⟨{fmt_rat_lean(a)}, {fmt_rat_lean(b)}, {fmt_rat_lean(l)}⟩" for a, b, l in ca) + "]"
        sb = "[" + ", ".join(f"⟨{fmt_rat_lean(a)}, {fmt_rat_lean(b)}, {fmt_rat_lean(l)}⟩" for a, b, l in cb) + "]"
        rows_s.append(f"({sa}, {sb})")
    return (
        f"⟨.tang, {e['j']}, {e['sMax']}, {fmt_rat_lean(e['r_rad'])}, "
        f"⟨[{', '.join(rows_s)}]⟩⟩"
    )


def fmt_rat_log_cert(c: Tuple[int, int, Fraction]) -> str:
    return f"⟨{c[0]}, {c[1]}, {fmt_rat_lean(c[2])}⟩"


def fmt_stage_row(st: Dict[str, Any]) -> str:
    fs_s = "[" + ", ".join(fmt_rat_lean(x) for x in st["Fs"]) + "]"
    fn_s = "[" + ", ".join(str(x) for x in st["FsNat"]) + "]"
    pn_s = "[" + ", ".join(str(x) for x in st["PsNat"]) + "]"
    row_s = (
        f"⟨{st['r']}, {st['m']}, {st['dCell']}, {fmt_rat_lean(st['X'])}, "
        f"{fs_s}, {fn_s}, {pn_s}, {fmt_rat_lean(st['B_prime'])}, {fmt_rat_log_cert(st['cert'])}⟩"
    )
    return f"⟨{fmt_rat_lean(st['B_stage'])}, {row_s}⟩"


def fmt_lag_min(c: Dict[str, Any]) -> str:
    return f"⟨{fmt_rat_lean(c['mu'])}, {fmt_rat_lean(c['tL'])}, {fmt_rat_lean(c['tR'])}, {c['kExp']}, {fmt_rat_lean(c['bound'])}⟩"


def fmt_exp_end(c: Dict[str, Any]) -> str:
    return f"⟨{c['kLo']}, {c['kHi']}, {fmt_rat_lean(c['bound'])}⟩"


def fmt_split_cert(
    sc: Dict[str, Any],
    lmin_pool: Optional[Dict[str, str]] = None,
    lmout_pool: Optional[Dict[str, str]] = None,
    lsp_pool: Optional[Dict[str, str]] = None,
) -> str:
    s_min_c = fmt_lag_min(sc["minC"])
    s_mout_c = fmt_lag_min(sc["moutC"])
    s_min_e = fmt_lag_min(sc["minE"])
    s_mout_e = fmt_lag_min(sc["moutE"])
    if lmin_pool is not None:
        s_min_c = lmin_pool.setdefault(s_min_c, f"lmin_{len(lmin_pool)}")
        s_min_e = lmin_pool.setdefault(s_min_e, f"lmin_{len(lmin_pool)}")
    if lmout_pool is not None:
        s_mout_c = lmout_pool.setdefault(s_mout_c, f"lmout_{len(lmout_pool)}")
        s_mout_e = lmout_pool.setdefault(s_mout_e, f"lmout_{len(lmout_pool)}")
    body = f"⟨{s_min_c}, {s_mout_c}, {fmt_exp_end(sc['endC'])}, {s_min_e}, {s_mout_e}, {fmt_exp_end(sc['endE'])}⟩"
    if lsp_pool is not None:
        return lsp_pool.setdefault(body, f"lsp_{len(lsp_pool)}")
    return body


def fmt_s2_witness(
    tag: str,
    p: Dict[str, Any],
    lmin_pool: Optional[Dict[str, str]] = None,
    lmout_pool: Optional[Dict[str, str]] = None,
    lsp_pool: Optional[Dict[str, str]] = None,
) -> str:
    if tag == "wComplDmax":
        return f".wComplDmax {p['M_th2']}"
    if tag == "wComplPdd":
        return f".wComplPdd {p['M_th2']} ⟨{p['Gp']}, {p['m_c']}, {p['k_c']}, {p['c_c']}, {p['d_c']}⟩"
    if tag == "rhoT3wDmax":
        return f".rhoT3wDmax {p['M_th2']}"
    if tag == "rhoT3wPdd":
        return f".rhoT3wPdd {p['M_th2']} ⟨{p['Gp']}, {p['m_c']}, {p['k_c']}, {p['c_c']}, {p['d_c']}⟩"
    if tag == "dmax":
        ish = "true" if p["isSharp"] else "false"
        sps = "[" + ", ".join(fmt_split_cert(s, lmin_pool, lmout_pool, lsp_pool) for s in p["splitCerts"]) + "]"
        return f".dmax {p['M_th2']} ⟨{fmt_rat_lean(p['lagBound'])}, {ish}, {sps}, {fmt_rat_lean(p['lamHi'])}, {fmt_rat_log_cert(p['uCert'])}⟩"
    if tag == "pdd":
        ish = "true" if p["isSharp"] else "false"
        sps = "[" + ", ".join(fmt_split_cert(s, lmin_pool, lmout_pool, lsp_pool) for s in p["splitCerts"]) + "]"
        return (
            f".pdd {p['M_th2']} ⟨{p['Gp']}, {p['m_c']}, {p['k_c']}, {p['c_c']}, {p['d_c']}, "
            f"{fmt_rat_lean(p['lagBound'])}, {ish}, {sps}, {fmt_rat_lean(p['lamHi'])}, {fmt_rat_log_cert(p['uCert'])}⟩"
        )
    if tag == "pddLadder":
        tp = "none" if p["topPdd"] is None else f"some ({p['topPdd'][0]}, {p['topPdd'][1]}, {p['topPdd'][2]}, {p['topPdd'][3]})"
        bkts = []
        for b in p["buckets"]:
            ish = "true" if b["isSharp"] else "false"
            sps = "[" + ", ".join(fmt_split_cert(s, lmin_pool, lmout_pool, lsp_pool) for s in b["splitCerts"]) + "]"
            bkts.append(
                f"⟨{b['dLo']}, {b['dHi']}, {fmt_rat_lean(b['bLower'])}, "
                f"{b['m_c']}, {b['k_c']}, {b['c_c']}, {b['d_c']}, "
                f"{fmt_rat_lean(b['lagBound'])}, {ish}, {sps}, {fmt_rat_lean(b['lamHi'])}, {fmt_rat_log_cert(b['uCert'])}⟩"
            )
        return f".pddLadder {p['M_th2']} ⟨{p['gTop']}, {tp}, [{', '.join(bkts)}]⟩"
    raise ValueError(f"Unknown witness tag {tag}")


def fmt_stage_step(
    st: Dict[str, Any],
    lmin_pool: Optional[Dict[str, str]] = None,
    lmout_pool: Optional[Dict[str, str]] = None,
    lsp_pool: Optional[Dict[str, str]] = None,
) -> str:
    advs = []
    for a in st["advances"]:
        sc = "[" + ", ".join(f"({k}, {fmt_s2_witness(w[0], w[1], lmin_pool, lmout_pool, lsp_pool)})" for k, w in a["s2Certs"]) + "]"
        advs.append(f"⟨{a['jIdx']}, {a['rppIdx']}, {sc}⟩")
    return f"⟨{fmt_stage_row(st['next'])}, [{', '.join(advs)}]⟩"


def fmt_cell_chain(
    c: Dict[str, Any],
    lmin_pool: Optional[Dict[str, str]] = None,
    lmout_pool: Optional[Dict[str, str]] = None,
    lsp_pool: Optional[Dict[str, str]] = None,
) -> str:
    rds = []
    for rd in c["rounds"]:
        sts = "[" + ", ".join(fmt_stage_step(s, lmin_pool, lmout_pool, lsp_pool) for s in rd["steps"]) + "]"
        rds.append(f"⟨{fmt_rat_lean(rd['B_mid'])}, {sts}⟩")
    fsteps = "[" + ", ".join(fmt_stage_step(s, lmin_pool, lmout_pool, lsp_pool) for s in c["steps"]) + "]"
    return (
        f"⟨.{c['mode']}, {c['r']}, {c['a']}, {c['dCell']}, {c['sMax']}, {c['hwIdx']}, "
        f"{fmt_stage_row(c['initStage'])}, [{', '.join(rds)}], {fsteps}⟩"
    )


def emit_lean_file(
    out_path: Path,
    b_scen: Fraction,
    b_tgt: Fraction,
    nq_floor: int,
    nq_cert: Tuple[int, int, Fraction],
    prime_certs: Dict[str, Dict[str, Any]],
    calc_table: Sequence[Dict[str, Any]],
    rounds_data: Sequence[Dict[str, Any]],  # [{"rd_idx": k, "b_scen": ..., "b_round": ..., "intervals": [...]}]
) -> None:
    lines: List[str] = []
    w = lines.append

    used_tags = set()
    for rd in rounds_data:
        for iv in rd["intervals"]:
            for hw in iv["hwTable"]:
                used_tags.add(hw["calc_tag"])

    n_rds = len(rounds_data)
    rd_desc = " → ".join(
        f"R{rd['rd_idx']} ({len(rd['intervals'])} ivs, B={float(rd['b_round']):.2f})"
        for rd in rounds_data
    )
    iv_counts_s = " + ".join(str(len(rd["intervals"])) for rd in rounds_data)

    w("module")
    w("")
    w("public import LonelyRunner.Sieve.QuarticIgnitionBridge")
    w("public import LonelyRunner.Sieve.SpecConeSound")
    w("public import LonelyRunner.Sieve.GenumCapsW15R6")
    w("")
    w("@[expose] public section")
    w("")
    w("/-!")
    w(f"# 100%-Sound, Zero-`hcell`, Zero-`hcone` `W17Quartic` Certificate (`k = 18`, `n = 17`, Track `G`)")
    w("")
    w("Generated deterministically by `scripts/emit_w17_sound_k18.py`.")
    w("Targets `LonelyRunner.QuarticIgnitionBridge` (`8ae0182`), `SpecConeSound.scCapConeV3_17Full_sound`")
    w("(`7830429`), and `GenumCapsW15R6.genumCaps17_w15`:")
    w("- Un-pooled `HKZ-3` track (`mode := .hkz3`, `etaSq = 1`),")
    w("- Fast 30-tangent sound coloop-bounded `R++` (`QuarticRppKindIgnition.tang`, `s ≤ min (j - 1) (17 - a)`, NEVER dropping `s = 0`),")
    w("- Lever `L5b` Coloop-Complement (auto-skipping diagonal `k = n - j` whenever `sMax < j`),")
    w("- Lever `L5a` `W`-Complement (`wComplDmax`, `wComplPdd`),")
    w("- Raised odd-Hadamard `r_hi = 12` with explicit `overflowCell` (`r = 12`, `dCell = 17^12`, `sMax = 4`),")
    w(f"- Global {n_rds}-round descending-`B` ladder: {rd_desc},")
    w(f"- Track `G` `baseLcm` (`D = 12,252,240`): `B_scen = {float(b_scen):.4f}`, `B_target = {float(b_tgt):.4f}` (Hybrid `p ≥ 131` `< 1d`).")
    w("")
    w("All proofs are purely kernel-checked (`decide +kernel`), ZERO `hcell`, ZERO `hcone`,")
    w("zero `sorry`, zero `native_decide`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.")
    w("-/")
    w("")
    w("namespace LonelyRunner.StagedCellsW17Sound18")
    w("")
    w("open LonelyRunner")
    w("open LonelyRunner.WeightedRounding")
    w("open LonelyRunner.Staged")
    w("open LonelyRunner.PddWaste")
    w("open LonelyRunner.LinearMetricW")
    w("open LonelyRunner.Hkz3Pooling")
    w("open LonelyRunner.GenumCaps")
    w("open LonelyRunner.GenumCapsExtra")
    w("open LonelyRunner.ColoopLambdaShift")
    w("open LonelyRunner.QuarticSharpCore")
    w("open LonelyRunner.QuarticColoopBridge")
    w("open LonelyRunner.QuarticFlagDispatch")
    w("open LonelyRunner.QuarticFlagDispatchExt")
    w("open LonelyRunner.QuarticIgnitionBridge")
    w("open LonelyRunner.SpecConeSound")
    w("open LonelyRunner.GenumCapsW15R6")
    w("")
    w("set_option exponentiation.threshold 8192")
    w("set_option maxRecDepth 200000")
    w("set_option Elab.async false")
    w("")
    w("/-! ## §1  100%-Sound Pointwise-Min Caps (Zero `hcone`) & PDD Monotonicity Transfer -/")
    w("")
    w("section CapAndMonotonicity")
    w("")
    w("/-- Pointwise `min` of `SpecConeSound.scCapConeV3_17Full` (overflow-completed) and `GenumCapsW15R6.genumCaps17_w15`. -/")
    w("def capSound17 (r a : ℕ) : ℕ :=")
    w("  min (SpecConeSound.scCapConeV3_17Full r a)")
    w("    (capFromList GenumCapsW15R6.genumCaps17_w15 SpecConeSound.scCapConeV3_17Full r a)")
    w("")
    w("/-- Zero-`hcone` soundness proof for `capSound17` (takes ONLY `hgen`). -/")
    w("theorem hasCapSound_capSound17")
    w("    (hgen : GenumCaps.HasRelationCellCaps 17 GenumCapsW15R6.genumCaps17_w15) :")
    w("    HasCapSound 17 capSound17 :=")
    w("  hasCapSound_min SpecConeSound.scCapConeV3_17Full_sound")
    w("    (hasCapSound_of_hasRelationCellCaps hgen SpecConeSound.scCapConeV3_17Full_sound)")
    w("")
    w("private theorem checkPddLogCertQ_mono {k N1 N2 gVal m_c k_c c_c d_c : ℕ}")
    w("    {facs1 facs2 : List (ℕ × ℕ)} {bThresh : ℚ}")
    w("    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)")
    w("    (h : checkPddLogCertQ k N1 facs1 gVal bThresh m_c k_c c_c d_c = true) :")
    w("    checkPddLogCertQ k N2 facs2 gVal bThresh m_c k_c c_c d_c = true := by")
    w("  unfold checkPddLogCertQ at h ⊢")
    w("  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢")
    w("  rcases h with ⟨⟨⟨hk, hg, hd, hpos⟩, hB⟩, hlt⟩")
    w("  have hpdd_le : gVal ^ (k - 1) * N1 * pddBonusList facs1 k ≤")
    w("      gVal ^ (k - 1) * N2 * pddBonusList facs2 k := by")
    w("    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (gVal ^ (k - 1)) hle")
    w("  refine ⟨⟨⟨hk, hg, hd, lt_of_lt_of_le hpos hpdd_le⟩, hB⟩, ?_⟩")
    w("  exact lt_of_lt_of_le hlt (by")
    w("    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (5000000000 ^ m_c * (c_c + d_c) ^ k_c) hpdd_le)")
    w("")
    w("private theorem checkStage2LagrangePddRowEtaQ_mono {n k r j M N1 N2 : ℕ}")
    w("    {facs1 facs2 : List (ℕ × ℕ)} {W_lo W_hi Fj etaSq B0 B_tgt : ℚ} {row : Stage2LagrangePddRow}")
    w("    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)")
    w("    (h : checkStage2LagrangePddRowEtaQ n k r j M N1 facs1 W_lo W_hi Fj etaSq B0 B_tgt row = true) :")
    w("    checkStage2LagrangePddRowEtaQ n k r j M N2 facs2 W_lo W_hi Fj etaSq B0 B_tgt row = true := by")
    w("  unfold checkStage2LagrangePddRowEtaQ at h ⊢")
    w("  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢")
    w("  rcases h with ⟨⟨⟨⟨⟨hk, hGp, hdc, hpos, hth, hlag, hlam⟩, hB0⟩, hlt⟩, hsp⟩, huc⟩")
    w("  have hpdd_le : row.Gp ^ (k - 1) * N1 * pddBonusList facs1 k ≤")
    w("      row.Gp ^ (k - 1) * N2 * pddBonusList facs2 k := by")
    w("    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (row.Gp ^ (k - 1)) hle")
    w("  refine ⟨⟨⟨⟨⟨hk, hGp, hdc, lt_of_lt_of_le hpos hpdd_le, hth, hlag, hlam⟩, hB0⟩, ?_⟩, hsp⟩, huc⟩")
    w("  exact lt_of_lt_of_le hlt (by")
    w("    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (5000000000 ^ row.m_c * (row.c_c + row.d_c) ^ row.k_c) hpdd_le)")
    w("")
    w("private theorem checkPddLadderBucketsEtaQ_mono {n k r j M N1 N2 : ℕ}")
    w("    {facs1 facs2 : List (ℕ × ℕ)} {W_lo W_hi Fj etaSq B_lower : ℚ}")
    w("    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :")
    w("    ∀ {curD gTop : ℕ} {bs : List Stage2LagrangePddBucket},")
    w("      checkPddLadderBucketsEtaQ n k r j M N1 facs1 W_lo W_hi Fj etaSq B_lower curD gTop bs = true →")
    w("      checkPddLadderBucketsEtaQ n k r j M N2 facs2 W_lo W_hi Fj etaSq B_lower curD gTop bs = true")
    w("  | _, _, [], h => h")
    w("  | curD, gTop, b :: rest, h => by")
    w("    unfold checkPddLadderBucketsEtaQ at h ⊢")
    w("    simp only [Bool.and_eq_true] at h ⊢")
    w("    rcases h with ⟨⟨⟨⟨h1, hpdd⟩, hsp⟩, huc⟩, hrest⟩")
    w("    refine ⟨⟨⟨⟨h1, ?_⟩, hsp⟩, huc⟩, checkPddLadderBucketsEtaQ_mono hle hrest⟩")
    w("    split_ifs at hpdd ⊢ with hd1")
    w("    · exact hpdd")
    w("    · exact checkPddLogCertQ_mono hle hpdd")
    w("")
    w("private theorem witness_ign_check_mono {mode : QuarticPoolMode} {n k r m j dCell sMax pPrevNat N1 N2 : ℕ}")
    w("    {facs1 facs2 : List (ℕ × ℕ)} {W_lo W_hi Fj B0 B_lower : ℚ} {w : QuarticStage2WitnessIgnition}")
    w("    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)")
    w("    (h : w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower (some (N1, facs1)) = true) :")
    w("    w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower (some (N2, facs2)) = true := by")
    w("  cases w with")
    w("  | dmax M_th2 row => exact h")
    w("  | rhoT3wDmax M_th2 => exact h")
    w("  | wComplDmax M_th2 => exact h")
    w("  | coloopComplement => exact h")
    w("  | pdd M_th2 row =>")
    w("    simp only [QuarticStage2WitnessIgnition.check, Bool.and_eq_true] at h ⊢")
    w("    exact ⟨h.1, checkStage2LagrangePddRowEtaQ_mono hle h.2⟩")
    w("  | rhoT3wPdd M_th2 row =>")
    w("    simp only [QuarticStage2WitnessIgnition.check, checkStage2RhoT3wPddRowEtaQ, Bool.and_eq_true] at h ⊢")
    w("    exact ⟨⟨h.1.1, checkPddLogCertQ_mono hle h.1.2⟩, h.2⟩")
    w("  | wComplPdd M_th2 row =>")
    w("    simp only [QuarticStage2WitnessIgnition.check, checkStage2WComplPddRowEtaQ, Bool.and_eq_true] at h ⊢")
    w("    exact ⟨⟨h.1.1, checkPddLogCertQ_mono hle h.1.2⟩, h.2⟩")
    w("  | pddLadder M_th2 row =>")
    w("    simp only [QuarticStage2WitnessIgnition.check, checkStage2LagrangePddLadderRowEtaQ, Bool.and_eq_true] at h ⊢")
    w("    refine ⟨h.1, ⟨h.2.1.1, ?_⟩, checkPddLadderBucketsEtaQ_mono hle h.2.2⟩")
    w("    cases htp : row.topPdd with")
    w("    | none => simpa [htp] using h.2.1.2")
    w("    | some tup =>")
    w("      rcases tup with ⟨mT, kT, cT, dT⟩")
    w("      simpa [htp] using checkPddLogCertQ_mono hle (by simpa [htp] using h.2.1.2)")
    w("")
    w("private theorem checkQuarticStageStepsIgnition_mono {mode : QuarticPoolMode} {n r m dCell sMax N1 N2 : ℕ}")
    w("    {facs1 facs2 : List (ℕ × ℕ)} {X W_lo W_hi bPrior B_end B_lower : ℚ}")
    w("    {rppTable : List QuarticRppEntryIgnition}")
    w("    (hle : ∀ k, 2 ≤ k → k ≤ n - 1 → N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :")
    w("    ∀ {curr : QuarticStageRow} {steps : List QuarticStageStepIgnition},")
    w("      checkQuarticStageStepsIgnition mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower (some (N1, facs1)) rppTable curr steps = true →")
    w("      checkQuarticStageStepsIgnition mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower (some (N2, facs2)) rppTable curr steps = true")
    w("  | _, [], h => h")
    w("  | curr, step :: rest, h => by")
    w("    unfold checkQuarticStageStepsIgnition at h ⊢")
    w("    simp only [Bool.and_eq_true] at h ⊢")
    w("    refine ⟨?_, checkQuarticStageStepsIgnition_mono hle h.2⟩")
    w("    have hs := h.1")
    w("    unfold checkQuarticStageStepIgnition at hs ⊢")
    w("    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hs ⊢")
    w("    refine ⟨hs.1, fun jIdx hjIdx => ?_⟩")
    w("    have hstep := hs.2 jIdx hjIdx")
    w("    simp only [Bool.or_eq_true] at hstep ⊢")
    w("    rcases hstep with hle_f | hadv")
    w("    · exact Or.inl hle_f")
    w("    · right")
    w("      cases hf : step.advances.find? (fun a => a.jIdx == jIdx) with")
    w("      | none => simp [hf] at hadv")
    w("      | some adv =>")
    w("        simp only [hf, Bool.and_eq_true] at hadv ⊢")
    w("        refine ⟨hadv.1, ?_⟩")
    w("        have ha := hadv.2")
    w("        unfold checkQuarticLevelAdvanceIgnition at ha ⊢")
    w("        cases hrpp : rppTable[adv.rppIdx]? with")
    w("        | none => simp [hrpp] at ha")
    w("        | some rpp =>")
    w("          simp only [hrpp, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ha ⊢")
    w("          refine ⟨ha.1, fun off hoff => ?_⟩")
    w("          have hk_ok := ha.2 off hoff")
    w("          simp only [Bool.or_eq_true] at hk_ok ⊢")
    w("          rcases hk_ok with ht3 | hw_ok")
    w("          · exact Or.inl ht3")
    w("          · right")
    w("            cases hfw : adv.s2Certs.find? (fun p => p.1 == off + 2) with")
    w("            | none => simp [hfw] at hw_ok")
    w("            | some kw =>")
    w("              rcases kw with ⟨k0, w0⟩")
    w("              simp only [hfw] at hw_ok ⊢")
    w("              have hk_le : off + 2 ≤ n - 1 := by")
    w("                split_ifs at hoff <;> omega")
    w("              exact witness_ign_check_mono (hle (off + 2) (by omega) hk_le) hw_ok")
    w("")
    w("private theorem checkQuarticLadderRoundsIgnition_mono {mode : QuarticPoolMode} {n r m dCell sMax N1 N2 : ℕ}")
    w("    {facs1 facs2 : List (ℕ × ℕ)} {X W_lo W_hi B_scen B_lower : ℚ}")
    w("    {rppTable : List QuarticRppEntryIgnition} {initStage : QuarticStageRow} {finalSteps : List QuarticStageStepIgnition}")
    w("    (hle : ∀ k, 2 ≤ k → k ≤ n - 1 → N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :")
    w("    ∀ {bPrior : ℚ} {rds : List QuarticLadderRoundIgnition},")
    w("      checkQuarticLadderRoundsIgnition mode n r m dCell sMax X W_lo W_hi B_scen B_lower (some (N1, facs1)) rppTable initStage finalSteps bPrior rds = true →")
    w("      checkQuarticLadderRoundsIgnition mode n r m dCell sMax X W_lo W_hi B_scen B_lower (some (N2, facs2)) rppTable initStage finalSteps bPrior rds = true")
    w("  | _, [], h => checkQuarticStageStepsIgnition_mono hle h")
    w("  | bPrior, rd :: rest, h => by")
    w("    unfold checkQuarticLadderRoundsIgnition at h ⊢")
    w("    simp only [Bool.and_eq_true] at h ⊢")
    w("    exact ⟨checkQuarticStageStepsIgnition_mono hle h.1, checkQuarticLadderRoundsIgnition_mono hle h.2⟩")
    w("")
    w("private theorem checkQuarticCellChainIgnition_mono {n N1 N2 : ℕ} {facs1 facs2 : List (ℕ × ℕ)}")
    w("    {W_lo W_hi : ℚ} {bPrior : Option ℚ} {B_scen B_lower : ℚ}")
    w("    {hwTable : List QuarticHWEntryIgnition} {rppTable : List QuarticRppEntryIgnition}")
    w("    {c : QuarticCellChainIgnitionCert}")
    w("    (hle : ∀ k, 2 ≤ k → k ≤ n - 1 → N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)")
    w("    (h : checkQuarticCellChainIgnition n W_lo W_hi bPrior B_scen B_lower (some (N1, facs1)) hwTable rppTable c = true) :")
    w("    checkQuarticCellChainIgnition n W_lo W_hi bPrior B_scen B_lower (some (N2, facs2)) hwTable rppTable c = true := by")
    w("  unfold checkQuarticCellChainIgnition at h ⊢")
    w("  cases hhw : hwTable[c.hwIdx]? with")
    w("  | none => simp [hhw] at h")
    w("  | some hw =>")
    w("    simp only [hhw, Bool.and_eq_true] at h ⊢")
    w("    exact ⟨h.1, checkQuarticLadderRoundsIgnition_mono hle h.2⟩")
    w("")
    w("theorem checkWIntervalChainIgnition_mono_pdd {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}")
    w("    {facs1 facs2 : List (ℕ × ℕ)} {bPrior : Option ℚ} {B_scen B_lower : ℚ}")
    w("    {tailLeCtx tailGeCtx : Option (ℕ × ℚ)} {iv : WIntervalChainIgnition}")
    w("    (hle : ∀ k, 2 ≤ k → k ≤ n - 1 → N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)")
    w("    (h : checkWIntervalChainIgnition n r_hi cap bPrior B_scen B_lower tailLeCtx tailGeCtx (some (N1, facs1)) iv = true) :")
    w("    checkWIntervalChainIgnition n r_hi cap bPrior B_scen B_lower tailLeCtx tailGeCtx (some (N2, facs2)) iv = true := by")
    w("  unfold checkWIntervalChainIgnition at h ⊢")
    w("  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢")
    w("  exact ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, fun c hc => checkQuarticCellChainIgnition_mono hle (h.1.2 c hc)⟩,")
    w("    checkQuarticCellChainIgnition_mono hle h.2⟩")
    w("")
    w("private theorem checkWTailLayersIgnition_mono {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}")
    w("    {facs1 facs2 : List (ℕ × ℕ)} {bPrior : Option ℚ} {B_scen B_lower regLo regHi : ℚ}")
    w("    (hle : ∀ k, 2 ≤ k → k ≤ n - 1 → N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :")
    w("    ∀ {tailLeCtx : Option (ℕ × ℚ)} {layers : List WTailLayerIgnition},")
    w("      checkWTailLayersIgnition n r_hi cap bPrior B_scen B_lower (some (N1, facs1)) regLo regHi tailLeCtx layers = true →")
    w("      checkWTailLayersIgnition n r_hi cap bPrior B_scen B_lower (some (N2, facs2)) regLo regHi tailLeCtx layers = true")
    w("  | _, [], h => h")
    w("  | tailLeCtx, layer :: rest, h => by")
    w("    unfold checkWTailLayersIgnition at h ⊢")
    w("    split_ifs at h ⊢ with hs0")
    w("    · simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢")
    w("      exact ⟨h.1, fun iv hiv => checkWIntervalChainIgnition_mono_pdd hle (h.2 iv hiv)⟩")
    w("    · simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢")
    w("      exact ⟨⟨h.1.1, fun iv hiv => checkWIntervalChainIgnition_mono_pdd hle (h.1.2 iv hiv)⟩,")
    w("        checkWTailLayersIgnition_mono hle h.2⟩")
    w("")
    w("/-- Pure-kernel monotonicity of `GlobalIgnitionLadderValid` with respect to PDD effective")
    w("products `N_Q * pddBonusList facs k`: verifies the global ladder ONCE at `(NQ_floor_17, facs_17)`")
    w("and transfers automatically to every prime certificate with `≥` PDD power. -/")
    w("theorem globalIgnitionLadderValid_mono_pdd {n N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}")
    w("    {facs1 facs2 : List (ℕ × ℕ)} {B_final : ℚ}")
    w("    (hle : ∀ k, 2 ≤ k → k ≤ n - 1 → N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :")
    w("    ∀ {bPrior : Option ℚ} {rounds : List GlobalIgnitionRound},")
    w("      GlobalIgnitionLadderValid n cap (some (N1, facs1)) B_final bPrior rounds →")
    w("      GlobalIgnitionLadderValid n cap (some (N2, facs2)) B_final bPrior rounds")
    w("  | _, [], h => h")
    w("  | bPrior, rd :: rest, h => by")
    w("    rcases h with ⟨hr1, hrn, hB, hcov, hregs, hrest⟩")
    w("    refine ⟨hr1, hrn, hB, hcov, fun reg hreg => ?_, globalIgnitionLadderValid_mono_pdd hle hrest⟩")
    w("    exact checkWTailLayersIgnition_mono hle (hregs reg hreg)")
    w("")
    w("end CapAndMonotonicity")
    w("")
    w("/-! ## §2  Bound Constants, `NQ_floor_17`, & Prime-List Certificates (`D = 12,252,240`) -/")
    w("")
    w("section BoundsAndPrimes")
    w("")
    for rd in rounds_data[:-1]:
        k_rd = rd["rd_idx"]
        w(f"def B{k_rd}_scen_17_W17Sound : ℚ := {fmt_rat_lean(rd['b_scen'])}")
        w(f"def B{k_rd}_round_17_W17Sound : ℚ := {fmt_rat_lean(rd['b_round'])}")
        w(f"theorem B{k_rd}_scen_le_round_17_W17Sound : B{k_rd}_scen_17_W17Sound ≤ B{k_rd}_round_17_W17Sound := by decide +kernel")
    w(f"def B_scen_17_W17Sound : ℚ := {fmt_rat_lean(b_scen)}")
    w(f"def B_target_17_W17Sound : ℚ := {fmt_rat_lean(b_tgt)}")
    w("theorem B_scen_le_target_17_W17Sound : B_scen_17_W17Sound ≤ B_target_17_W17Sound := by decide +kernel")
    w("")
    facs_s = ", ".join(f"({p}, {vp})" for p, vp in FACS_BASE)
    w(f"def facs_17_W17Sound : List (ℕ × ℕ) := [{facs_s}]")
    w("theorem facs_17_W17Sound_ok : checkDvdFacs 12252240 facs_17_W17Sound = true := by decide +kernel")
    w("")
    w(f"def NQ_floor_17_W17Sound : ℕ := {nq_floor}")
    w(f"def nqFloorCert_17_W17Sound : RatLogCert := {fmt_rat_log_cert(nq_cert)}")
    w("theorem nqFloorCert_17_W17Sound_ok :")
    w("    checkRatLogCert 2 ((12252240 * NQ_floor_17_W17Sound : ℕ) : ℚ) B_target_17_W17Sound nqFloorCert_17_W17Sound = true := by")
    w("  decide +kernel")
    w("")
    w("/-- Any valid `W17QuarticPrimeCert` with `pc.D = 12252240` and `B_target_17_W17Sound ≤ pc.B_cert`")
    w("automatically satisfies `NQ_floor_17_W17Sound ≤ pc.primes.prod`. -/")
    w("theorem nqFloor_le_primes_prod_of_primeCert (pc : W17QuarticPrimeCert)")
    w("    (hD_eq : pc.D = 12252240) (hprime : pc.check = true)")
    w("    (hB_cert : B_target_17_W17Sound ≤ pc.B_cert) :")
    w("    NQ_floor_17_W17Sound ≤ pc.primes.prod := by")
    w("  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime")
    w("  have hprod : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by")
    w("    simpa using List.prod_toFinset id hpc.1")
    w("  have hgt : (B_target_17_W17Sound : ℝ) < Real.log ((12252240 * pc.primes.prod : ℕ) : ℝ) := by")
    w("    have h1 := lt_of_le_of_lt (Rat.cast_le (K := ℝ).mpr hB_cert) hpc.2.2.2")
    w("    rwa [hD_eq, hprod] at h1")
    w("  have hlt : Real.log ((12252240 * NQ_floor_17_W17Sound : ℕ) : ℝ) < (B_target_17_W17Sound : ℝ) := by")
    w("    have h1 := half_mul_log_lt_of_checkRatLogCert nqFloorCert_17_W17Sound_ok")
    w("    simpa using h1")
    w("  have hlog_lt : Real.log ((12252240 * NQ_floor_17_W17Sound : ℕ) : ℝ) <")
    w("      Real.log ((12252240 * pc.primes.prod : ℕ) : ℝ) := lt_trans hlt hgt")
    w("  have hN1_pos : (0 : ℝ) < ((12252240 * NQ_floor_17_W17Sound : ℕ) : ℝ) := by")
    w("    unfold NQ_floor_17_W17Sound; positivity")
    w("  have hN2_pos : (0 : ℝ) < ((12252240 * pc.primes.prod : ℕ) : ℝ) := by")
    w("    by_contra hle")
    w("    push Not at hle")
    w("    have h0 : 12252240 * pc.primes.prod = 0 := by")
    w("      have : ((12252240 * pc.primes.prod : ℕ) : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)")
    w("      exact_mod_cast this")
    w("    rw [h0, Nat.cast_zero, Real.log_zero] at hgt")
    w("    have hBp : (0 : ℝ) < (B_target_17_W17Sound : ℝ) := by")
    w("      unfold B_target_17_W17Sound; norm_num")
    w("    linarith")
    w("  have hnat_lt : 12252240 * NQ_floor_17_W17Sound < 12252240 * pc.primes.prod := by")
    w("    have hR : ((12252240 * NQ_floor_17_W17Sound : ℕ) : ℝ) < ((12252240 * pc.primes.prod : ℕ) : ℝ) :=")
    w("      (Real.log_lt_log_iff hN1_pos hN2_pos).mp hlog_lt")
    w("    exact_mod_cast hR")
    w("  omega")
    w("")
    for reg_name in ("p_gt_18", "p_ge_163", "p_ge_211", "p_ge_257"):
        pc = prime_certs[reg_name]
        p_s = ", ".join(str(q) for q in pc["primes"])
        w(f"def primes_17_W17Sound_{reg_name} : List ℕ := [{p_s}]")
        w(f"def modulus_17_W17Sound_{reg_name} : ℕ := {pc['modulus']}")
        w(f"def primeCert_17_W17Sound_{reg_name} : W17QuarticPrimeCert :=")
        w(f"  ⟨{pc['D']}, B_target_17_W17Sound, primes_17_W17Sound_{reg_name}, {pc['m_c']}, {pc['k_c']}, {pc['c_c']}, {pc['d_c']}, modulus_17_W17Sound_{reg_name}⟩")
        w(f"theorem primeCert_17_W17Sound_{reg_name}_ok : primeCert_17_W17Sound_{reg_name}.check = true := by")
        w("  decide +kernel")
        w("")
    w("end BoundsAndPrimes")
    w("")
    w("/-! ## §3  Shared 1-Variable Quartic Calculus Certificates (`QuarticCalcNegCert` / `QuarticCalcPosCert`) -/")
    w("")
    w("section SharedCalcCerts")
    w("")
    for row in calc_table:
        if row["tag"] not in used_tags:
            continue
        if row["is_pos"]:
            w(f"private def {row['tag']} : QuarticCalcPosCert := {fmt_pos_cert(row['cert'])}")
        else:
            w(f"private def {row['tag']} : QuarticCalcNegCert := {fmt_neg_cert(row['cert'])}")
    w("")
    w("end SharedCalcCerts")
    w("")
    w("/-! ## §3b  Shared Lagrange Pools (`LagrangeMinCert` / `LagrangeMoutCert`) -/")
    w("")
    w("section SharedLagrangePools")
    w("")

    lmin_pool: Dict[str, str] = {}
    lmout_pool: Dict[str, str] = {}
    lsp_pool = None
    iv_lines: List[str] = []
    wi = iv_lines.append

    def emit_cell_body(
        prefix: str, tag_iv: str, lo_s: str, hi_s: str,
        b_prior_opt: str, b_scen_expr: str, b_lower_expr: str, cell: Dict[str, Any],
    ) -> None:
        wi(f"private def {prefix} : QuarticCellChainIgnitionCert := {fmt_cell_chain(cell, lmin_pool, lmout_pool, lsp_pool)}")
        wi(f"private theorem {prefix}_ok :")
        wi(f"    checkQuarticCellChainIgnition 17 {lo_s} {hi_s} ({b_prior_opt}) {b_scen_expr} {b_lower_expr} (some (NQ_floor_17_W17Sound, facs_17_W17Sound)) hw_{tag_iv} rpp_{tag_iv} {prefix} = true := by")
        wi("  decide +kernel")

    def round_exprs(rd_idx: int) -> Tuple[str, str, str, str]:
        is_last = (rd_idx == len(rounds_data) - 1)
        b_prior_opt = "none" if rd_idx == 0 else f"some B{rd_idx - 1}_round_17_W17Sound"
        b_scen_expr = "B_scen_17_W17Sound" if is_last else f"B{rd_idx}_scen_17_W17Sound"
        b_lower_expr = "B_target_17_W17Sound" if is_last else f"B{rd_idx}_round_17_W17Sound"
        b_le_thm = "B_scen_le_target_17_W17Sound" if is_last else f"B{rd_idx}_scen_le_round_17_W17Sound"
        return b_prior_opt, b_scen_expr, b_lower_expr, b_le_thm

    for rd in rounds_data:
        rd_idx = rd["rd_idx"]
        b_prior_opt, b_scen_expr, b_lower_expr, _ = round_exprs(rd_idx)
        wi(f"/-! ### Global Round `{rd_idx}` (`{len(rd['intervals'])}` intervals, `bPrior = {b_prior_opt}`, `B_round = {b_lower_expr}`) -/")
        wi("")
        for iv in rd["intervals"]:
            i = iv["idx"]
            tag_iv = f"r{rd_idx}_i{i}"
            lo_s = fmt_rat_lean(iv["lo"])
            hi_s = fmt_rat_lean(iv["hi"])
            wi(f"/-! #### `{tag_iv}`: `W ∈ [{float(iv['lo']):.4f}, {float(iv['hi']):.4f}]` (`{len(iv['hwTable'])}` HW, `{len(iv['rppTable'])}` R++ tang, `{len(iv['cells'])}` cells + ov) -/")
            wi("")
            wi(f"private def hw_{tag_iv} : List QuarticHWEntryIgnition := [")
            for j_hw, hw in enumerate(iv["hwTable"]):
                comma = "," if j_hw + 1 < len(iv["hwTable"]) else ""
                wi(f"  {fmt_hw_entry(hw)}{comma}")
            wi("]")
            wi(f"private theorem hw_{tag_iv}_ok : hw_{tag_iv}.all (QuarticHWEntryIgnition.check 17 {lo_s} {hi_s} none) = true := by")
            wi("  decide +kernel")
            wi("")
            rpp_names: List[str] = []
            for j_rpp, rpp in enumerate(iv["rppTable"]):
                rname = f"rpp_{tag_iv}_e{j_rpp}"
                rpp_names.append(rname)
                wi(f"private def {rname} : QuarticRppEntryIgnition := {fmt_rpp_entry(rpp)}")
                wi(f"private theorem {rname}_ok : QuarticRppEntryIgnition.check 17 {lo_s} {hi_s} none {rname} = true := by")
                wi("  decide +kernel")
            wi(f"private def rpp_{tag_iv} : List QuarticRppEntryIgnition := [{', '.join(rpp_names)}]")
            wi(f"private theorem rpp_{tag_iv}_ok : rpp_{tag_iv}.all (QuarticRppEntryIgnition.check 17 {lo_s} {hi_s} none) = true := by")
            wi(f"  simp only [rpp_{tag_iv}, List.all_cons, List.all_nil, Bool.and_true, {', '.join(rn + '_ok' for rn in rpp_names)}]")
            wi("")
            c_names: List[str] = []
            for j_c, cell in enumerate(iv["cells"]):
                cname = f"cell_{tag_iv}_c{j_c}"
                c_names.append(cname)
                emit_cell_body(cname, tag_iv, lo_s, hi_s, b_prior_opt, b_scen_expr, b_lower_expr, cell)
            wi(f"private def cells_{tag_iv} : List QuarticCellChainIgnitionCert := [{', '.join(c_names)}]")
            wi(f"private theorem cells_{tag_iv}_ok :")
            wi(f"    cells_{tag_iv}.all (checkQuarticCellChainIgnition 17 {lo_s} {hi_s} ({b_prior_opt}) {b_scen_expr} {b_lower_expr} (some (NQ_floor_17_W17Sound, facs_17_W17Sound)) hw_{tag_iv} rpp_{tag_iv}) = true := by")
            wi(f"  simp only [cells_{tag_iv}, List.all_cons, List.all_nil, Bool.and_true, {', '.join(cn + '_ok' for cn in c_names)}]")
            wi("")
            emit_cell_body(f"ov_{tag_iv}", tag_iv, lo_s, hi_s, b_prior_opt, b_scen_expr, b_lower_expr, iv["overflowCell"])
            wi("")
            wi(f"private def chain_{tag_iv} : WIntervalChainIgnition :=")
            wi(f"  ⟨{lo_s}, {hi_s}, hw_{tag_iv}, rpp_{tag_iv}, cells_{tag_iv}, ov_{tag_iv}⟩")
            wi(f"private theorem cov_{tag_iv}_ok : checkCapCoverIgnition 17 12 capSound17 chain_{tag_iv} = true := by")
            wi("  decide +kernel")
            wi(f"private theorem chain_{tag_iv}_ok :")
            wi(f"    checkWIntervalChainIgnition 17 12 capSound17 ({b_prior_opt}) {b_scen_expr} {b_lower_expr} none none (some (NQ_floor_17_W17Sound, facs_17_W17Sound)) chain_{tag_iv} = true :=")
            wi(f"  checkWIntervalChainIgnition_of_parts hw_{tag_iv}_ok rpp_{tag_iv}_ok cov_{tag_iv}_ok cells_{tag_iv}_ok ov_{tag_iv}_ok")
            wi("")

    # Emit shared LagrangeMinCert and LagrangeMoutCert pools BEFORE intervals!
    for body, name in lmin_pool.items():
        w(f"private def {name} : LagrangeMinCert := {body}")
    for body, name in lmout_pool.items():
        w(f"private def {name} : LagrangeMoutCert := {body}")
    w("")
    w("end SharedLagrangePools")
    w("")
    w(f"/-! ## §4  Verified Global {n_rds}-Round Descending-`B` Ladder (`{iv_counts_s}` Intervals) -/")
    w("")
    w("set_option maxHeartbeats 16000000")
    w("section GlobalIgnitionLadder")
    w("")
    lines.extend(iv_lines)

    rd_var_names_top: List[str] = []
    for rd in rounds_data:
        rd_idx = rd["rd_idx"]
        b_prior_opt, b_scen_expr, b_lower_expr, _ = round_exprs(rd_idx)
        cnames = [f"chain_r{rd_idx}_i{iv['idx']}" for iv in rd["intervals"]]
        w(f"private def chains_r{rd_idx}_W17Sound : List WIntervalChainIgnition := [{', '.join(cnames)}]")
        w(f"private theorem chains_r{rd_idx}_W17Sound_subcover :")
        w(f"    checkWSubCoverQ (1 / 2) ((17 : ℚ) / 2) (chains_r{rd_idx}_W17Sound.map fun iv => (iv.lo, iv.hi)) = true := by")
        w("  decide +kernel")
        w(f"private theorem chains_r{rd_idx}_W17Sound_all_ok :")
        w(f"    ∀ iv ∈ chains_r{rd_idx}_W17Sound,")
        w(f"      checkWIntervalChainIgnition 17 12 capSound17 ({b_prior_opt}) {b_scen_expr} {b_lower_expr} none none")
        w("        (some (NQ_floor_17_W17Sound, facs_17_W17Sound)) iv = true := by")
        w("  intro iv hiv")
        w(f"  simp only [chains_r{rd_idx}_W17Sound, List.mem_cons, List.not_mem_nil, or_false] at hiv")
        rcases_pat = " | ".join(["rfl"] * len(rd["intervals"]))
        w(f"  rcases hiv with {rcases_pat}")
        for iv in rd["intervals"]:
            w(f"  · exact chain_r{rd_idx}_i{iv['idx']}_ok")
        rname_top = f"round{rd_idx}_W17Sound"
        rd_var_names_top.append(rname_top)
        w(f"private def {rname_top} : GlobalIgnitionRound :=")
        w(f"  GlobalIgnitionRound.ofChains 17 12 {b_scen_expr} {b_lower_expr} chains_r{rd_idx}_W17Sound")
        w("")

    w(f"private def rounds_17_W17Sound : List GlobalIgnitionRound := [{', '.join(rd_var_names_top)}]")
    w("")
    w("private theorem fullWCover_17_ok :")
    w("    checkWCoverQuartic 17 [(1 / 2, (17 : ℚ) / 2)] = true := by")
    w("  decide +kernel")
    w("")
    w("private theorem rounds_17_W17Sound_valid :")
    w("    GlobalIgnitionLadderValid 17 capSound17 (some (NQ_floor_17_W17Sound, facs_17_W17Sound))")
    w("      B_target_17_W17Sound none rounds_17_W17Sound := by")
    refine_parts = []
    for rd in rounds_data:
        _, _, _, b_le_thm = round_exprs(rd["rd_idx"])
        refine_parts.append(f"by decide, by decide, {b_le_thm}, fullWCover_17_ok, ?_")
    w(f"  refine ⟨{', '.join(refine_parts)}, le_rfl⟩")
    for rd in rounds_data:
        rd_idx = rd["rd_idx"]
        w("  · intro reg hreg")
        w(f"    simp only [round{rd_idx}_W17Sound, GlobalIgnitionRound.ofChains, List.mem_singleton] at hreg")
        w("    subst hreg")
        w(f"    exact checkWRegionIgnition_uncut chains_r{rd_idx}_W17Sound_subcover chains_r{rd_idx}_W17Sound_all_ok")
    w("")
    w("end GlobalIgnitionLadder")
    w("")
    w("/-! ## §5  Flagship Pure-Kernel Zero-`hcell`, Zero-`hcone` Endpoints (`k = 18`, `n = 17`) -/")
    w("")
    w("section Endpoints")
    w("")
    w("/-- Generic 100%-sound `k = 18` (`n = 17`) endpoint for ANY `(pc, facs)` with `≥` PDD power")
    w("(covers both `baseLcm` and arbitrary `+PP` / `+Cherry` bundles; ZERO `hcell`, ZERO `hcone`!). -/")
    w("theorem lonelyRunnerPosInt_W17Sound_17_of_primeCert_general")
    w("    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))")
    w("    (hgen : GenumCaps.HasRelationCellCaps 17 GenumCapsW15R6.genumCaps17_w15)")
    w("    (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))")
    w("    (hprime : pc.check = true)")
    w("    (hfacs : checkDvdFacs pc.D facs = true)")
    w("    (hB_cert : B_target_17_W17Sound ≤ pc.B_cert)")
    w("    (hPdd : ∀ k, 2 ≤ k → k ≤ 16 → NQ_floor_17_W17Sound * pddBonusList facs_17_W17Sound k ≤ pc.primes.prod * pddBonusList facs k)")
    w("    (hD : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)")
    w("    (hq : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :")
    w("    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) :=")
    w("  lonelyRunnerPosInt_W17Ignition_ladder_primeCert_uncond (by omega)")
    w("    hprev capSound17 (hasCapSound_capSound17 hgen) rounds_17_W17Sound")
    w("    B_target_17_W17Sound pc facs hprime hfacs hB_cert")
    w("    (globalIgnitionLadderValid_mono_pdd hPdd rounds_17_W17Sound_valid)")
    w("    hD hq")
    w("")
    w("/-- Generic 100%-sound `k = 18` (`n = 17`) endpoint for ANY `W17QuarticPrimeCert` over `baseLcm`")
    w("(`pc.D = 12,252,240`, `B_target_17_W17Sound ≤ pc.B_cert`; ZERO `hcell`, ZERO `hcone`, ZERO `hPdd`!). -/")
    w("theorem lonelyRunnerPosInt_W17Sound_17_of_primeCert")
    w("    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))")
    w("    (hgen : GenumCaps.HasRelationCellCaps 17 GenumCapsW15R6.genumCaps17_w15)")
    w("    (pc : W17QuarticPrimeCert)")
    w("    (hD_eq : pc.D = 12252240)")
    w("    (hprime : pc.check = true)")
    w("    (hB_cert : B_target_17_W17Sound ≤ pc.B_cert)")
    w("    (hD : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)")
    w("    (hq : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :")
    w("    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) := by")
    w("  have hnq := nqFloor_le_primes_prod_of_primeCert pc hD_eq hprime hB_cert")
    w("  exact lonelyRunnerPosInt_W17Sound_17_of_primeCert_general hprev hgen pc facs_17_W17Sound hprime")
    w("    (hD_eq ▸ facs_17_W17Sound_ok) hB_cert")
    w("    (fun k _ _ => Nat.mul_le_mul_right _ hnq) hD hq")
    w("")
    for reg_name in ("p_gt_18", "p_ge_163", "p_ge_211", "p_ge_257"):
        pc = prime_certs[reg_name]
        w(f"/-- 100%-sound, zero-`hcell`, zero-`hcone` `LonelyRunnerPosInt 17` endpoint for `{reg_name}`")
        w(f"(`D = 12,252,240`, `B_scen = {float(b_scen):.4f}`, `B_target = {float(b_tgt):.4f}`, `{len(pc['primes'])}` primes in `[{pc['primes'][0]}..{pc['primes'][-1]}]`). -/")
        w(f"theorem lonelyRunnerPosInt_W17Sound_17_{reg_name}")
        w("    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))")
        w("    (hgen : GenumCaps.HasRelationCellCaps 17 GenumCapsW15R6.genumCaps17_w15)")
        w("    (hD : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → 12252240 ∣ speedProd v)")
        w(f"    (hq : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ primes_17_W17Sound_{reg_name}.toFinset, q ∣ speedProd v) :")
        w("    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) :=")
        w(f"  lonelyRunnerPosInt_W17Sound_17_of_primeCert hprev hgen primeCert_17_W17Sound_{reg_name}")
        w(f"    rfl primeCert_17_W17Sound_{reg_name}_ok le_rfl hD hq")
        w("")
    w("end Endpoints")
    w("")
    w("end LonelyRunner.StagedCellsW17Sound18")
    w("")

    out_path.write_text("\n".join(lines))


# ==============================================================================
# 11. Main Entrypoint
# ==============================================================================

# Pre-rounds (Rounds 0 & 1): 4 wide intervals covering [1/2, 17/2] proving B <= 540 -> B <= 492
DEFAULT_COARSE_KNOTS: List[Fraction] = [
    Fraction(1, 2), Fraction(1, 1), Fraction(2, 1), Fraction(4, 1), Fraction(17, 2),
]

# Final Round (Round 2): 22 intervals covering [1/2, 17/2] proving B_scen = 483.29 <= B_target = 483.30
DEFAULT_FINAL_KNOTS: List[Fraction] = [
    Fraction(1, 2), Fraction(68, 100), Fraction(78, 100), Fraction(86, 100),
    Fraction(90, 100), Fraction(93, 100), Fraction(96, 100), Fraction(99, 100),
    Fraction(203, 200), Fraction(112, 100), Fraction(124, 100), Fraction(135, 100),
    Fraction(141, 100), Fraction(148, 100), Fraction(155, 100), Fraction(185, 100),
    Fraction(228, 100), Fraction(272, 100), Fraction(322, 100), Fraction(385, 100),
    Fraction(475, 100), Fraction(600, 100), Fraction(17, 2),
]


def main() -> None:
    ap = argparse.ArgumentParser(description="Emit 100%-sound zero-hcell zero-hcone StagedCellsW17Sound18.lean")
    ap.add_argument("--b0-scen", type=str, default="538/1", help="Round-0 B_scen (default 538)")
    ap.add_argument("--b0-round", type=str, default="540/1", help="Round-0 B_round (default 540)")
    ap.add_argument("--b1-scen", type=str, default="491/1", help="Round-1 B_scen (default 491)")
    ap.add_argument("--b1-round", type=str, default="492/1", help="Round-1 B_round (default 492)")
    ap.add_argument("--b-scen", type=str, default="48329/100", help="Exact rational B_scen (default 483.29)")
    ap.add_argument("--b-target", type=str, default="48330/100", help="Exact rational B_target (default 483.30)")
    ap.add_argument("--workers", type=int, default=4, help="Parallel worker processes (<= 4)")
    ap.add_argument("--out", type=Path, default=OUT_LEAN_DEFAULT, help="Output Lean file path")
    ap.add_argument("--summary-json", type=Path, default=None, help="Optional JSON summary output path")
    args = ap.parse_args()

    t0 = time.time()
    workers = max(1, min(4, args.workers))
    b0_scen = Fraction(args.b0_scen)
    b0_round = Fraction(args.b0_round)
    b1_scen = Fraction(args.b1_scen)
    b1_round = Fraction(args.b1_round)
    b_scen = Fraction(args.b_scen)
    b_tgt = Fraction(args.b_target)
    assert b0_scen <= b0_round and b1_scen <= b1_round and b_scen <= b_tgt <= Fraction(48330, 100), (
        f"Invalid bounds: B0=({b0_scen},{b0_round}), B1=({b1_scen},{b1_round}), B=({b_scen},{b_tgt})"
    )

    print(
        f"[emit_w17_sound_k18] 3-Round Ladder: R0=({float(b0_scen):.1f},{float(b0_round):.1f}) -> "
        f"R1=({float(b1_scen):.1f},{float(b1_round):.1f}) -> R2=({float(b_scen):.4f},{float(b_tgt):.4f}), workers={workers}"
    )
    caps = load_cap_sound_17()
    print(f"  Loaded {len(caps)} active (r, a) cells (r = 5..{R_HI}, r_hi = {R_HI})")

    t_calc = time.time()
    calc_table = build_calc_table_17()
    print(f"  Synthesized {len(calc_table)} exact QuarticCalc certs in {time.time() - t_calc:.2f}s")

    nq_floor, nq_cert = synth_nq_floor(D_BASE, b_tgt)
    print(f"  Synthesized NQ_floor_17 (digits={len(str(nq_floor))}, log(D*NQ)={math.log(D_BASE * nq_floor):.4f} < {float(b_tgt):.4f})")

    prime_certs: Dict[str, Dict[str, Any]] = {}
    for reg_name, p_min in (("p_gt_18", 19), ("p_ge_163", 163), ("p_ge_211", 211), ("p_ge_257", 257)):
        primes = pick_primes_dp(D_BASE, float(b_tgt), p_min)
        pc = synth_prime_cert(D_BASE, b_tgt, primes)
        assert pc["prod_q"] >= nq_floor, f"{reg_name} prod_q < nq_floor!"
        prime_certs[reg_name] = pc
        print(f"  PrimeCert {reg_name:8s}: {len(primes):2d}p [{primes[0]}..{primes[-1]}] ln(D*prod)={pc['log_mod']:.4f}")

    c_ivs = [(DEFAULT_COARSE_KNOTS[i], DEFAULT_COARSE_KNOTS[i + 1]) for i in range(len(DEFAULT_COARSE_KNOTS) - 1)]
    f_ivs = [(DEFAULT_FINAL_KNOTS[i], DEFAULT_FINAL_KNOTS[i + 1]) for i in range(len(DEFAULT_FINAL_KNOTS) - 1)]
    round_specs = [
        (0, None, b0_scen, b0_round, c_ivs),
        (1, b0_round, b1_scen, b1_round, c_ivs),
        (2, b1_round, b_scen, b_tgt, f_ivs),
    ]
    work_items = [
        (rd_i, i, lo, hi, bp, bs, br, nq_floor, caps, calc_table)
        for (rd_i, bp, bs, br, ivs) in round_specs
        for i, (lo, hi) in enumerate(ivs)
    ]
    print(f"  Synthesizing {len(c_ivs)} + {len(c_ivs)} + {len(f_ivs)} = {len(work_items)} W-interval chains...")
    with ProcessPoolExecutor(max_workers=workers) as ex:
        all_results = list(ex.map(solve_interval_worker, work_items))

    rounds_data = [
        {
            "rd_idx": rd_i,
            "b_scen": bs,
            "b_round": br,
            "intervals": [r for r in all_results if r["rd_idx"] == rd_i],
        }
        for (rd_i, _, bs, br, _) in round_specs
    ]

    all_ivs = all_results
    tot_hw = sum(len(iv["hwTable"]) for iv in all_ivs)
    tot_rpp = sum(len(iv["rppTable"]) for iv in all_ivs)
    tot_cells = sum(len(iv["cells"]) for iv in all_ivs)
    tot_rounds = sum(len(c["rounds"]) for iv in all_ivs for c in iv["cells"] + [iv["overflowCell"]])
    tot_steps = sum(
        len(c["steps"]) + sum(len(rd["steps"]) for rd in c["rounds"])
        for iv in all_ivs
        for c in iv["cells"] + [iv["overflowCell"]]
    )
    witness_counts: Dict[str, int] = {}
    tot_splits = 0
    for iv in all_ivs:
        for c in iv["cells"] + [iv["overflowCell"]]:
            all_st = list(c["steps"]) + [s for rd in c["rounds"] for s in rd["steps"]]
            for st in all_st:
                for adv in st["advances"]:
                    for _, (wtag, wp) in adv["s2Certs"]:
                        witness_counts[wtag] = witness_counts.get(wtag, 0) + 1
                        if wtag in ("dmax", "pdd"):
                            tot_splits += len(wp["splitCerts"])
                        elif wtag == "pddLadder":
                            tot_splits += sum(len(b["splitCerts"]) for b in wp["buckets"])

    for iv in all_ivs:
        iv_sp = 0
        for c in iv["cells"] + [iv["overflowCell"]]:
            for st in list(c["steps"]) + [s for rd in c["rounds"] for s in rd["steps"]]:
                for adv in st["advances"]:
                    for _, (wtag, wp) in adv["s2Certs"]:
                        if wtag in ("dmax", "pdd"):
                            iv_sp += len(wp["splitCerts"])
                        elif wtag == "pddLadder":
                            iv_sp += sum(len(b["splitCerts"]) for b in wp["buckets"])
        print(
            f"    r{iv['rd_idx']}_i{iv['idx']:02d} [{float(iv['lo']):5.3f},{float(iv['hi']):5.3f}]: "
            f"hw={len(iv['hwTable'])} rpp={len(iv['rppTable']):2d} cells={len(iv['cells']):2d}+1 "
            f"splits={iv_sp:5d} ({iv['elapsed']:.2f}s)"
        )

    rd_iv_str = "+".join(str(len(rd["intervals"])) for rd in rounds_data)
    print(
        f"  Totals: {rd_iv_str} intervals, {tot_hw} HW, {tot_rpp} R++, {tot_cells} cells (+{len(all_ivs)} ov), "
        f"{tot_rounds} inner-rounds, {tot_steps} steps, {tot_splits} Lagrange splits, witnesses={witness_counts}"
    )

    emit_lean_file(args.out, b_scen, b_tgt, nq_floor, nq_cert, prime_certs, calc_table, rounds_data)
    size_kb = args.out.stat().st_size / 1024.0
    print(f"[emit_w17_sound_k18] Wrote {args.out} ({size_kb:.1f} KB) in {time.time() - t0:.2f}s")

    if args.summary_json is not None:
        summary = {
            "rounds": [
                {
                    "rd_idx": rd["rd_idx"],
                    "B_scen": str(rd["b_scen"]),
                    "B_round": str(rd["b_round"]),
                    "num_intervals": len(rd["intervals"]),
                }
                for rd in rounds_data
            ],
            "B_scen": str(b_scen),
            "B_scen_float": float(b_scen),
            "B_target": str(b_tgt),
            "B_target_float": float(b_tgt),
            "r_hi": R_HI,
            "tot_hw": tot_hw,
            "tot_rpp": tot_rpp,
            "tot_cells": tot_cells,
            "tot_inner_rounds": tot_rounds,
            "tot_steps": tot_steps,
            "tot_lagrange_splits": tot_splits,
            "witness_counts": witness_counts,
            "lean_bytes": args.out.stat().st_size,
            "primes": {
                k: {
                    "count": len(v["primes"]),
                    "p_min": v["primes"][0],
                    "p_max": v["primes"][-1],
                    "log_mod": v["log_mod"],
                    "primes": v["primes"],
                }
                for k, v in prime_certs.items()
            },
        }
        args.summary_json.write_text(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
