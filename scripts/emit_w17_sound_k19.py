#!/usr/bin/env python3
"""Deterministic 100%-sound, zero-hcell, zero-hcone emitter for k = 19 (n = 18, Track G):
`LonelyRunner/Sieve/StagedCellsW17Sound19.lean`.

Targets `LonelyRunner.Sieve.QuarticIgnitionBridge` (`8ae0182`),
`LonelyRunner.Sieve.SpecConeSound` (`scCapConeV3_18Full_sound`, `7830429`), and
`LonelyRunner.Sieve.GenumCapsW15R6` (`genumCaps18_w15`):
  - `Mix(.50, 1/4)` quartic metric (`q(u) = 1 + u^(1/4)`, `Q_max = 2`, `w_max = 1/2`),
  - `L5b` Coloop-Complement (`k < n - j` whenever `j > sMax`),
  - `L5a` `W`-Complement (`(1 - rho_hi) * W_lo > (n - k) / 2`, zero `lamHi`),
  - `a`-coupled `oddHadamardCap` (`(maxOddLe a)^r`) at `r_hi = 12` + explicit `R > 12` overflow,
  - `0`-TC uncut covering `[1/2, 9]` (zero `LagrangeTailCut2` branches),
  - Fast 30-tangent `.tang` `Coloop lambda-Shift R++` (`checkRppColoopTangLevelBoundedQ`,
    always retaining `s = 0` and bounding `1 <= s <= min(j - 1, sMax)`),
  - 13-round zero-`pddLadder` zero-`per_cell_mid` global descending `B`-ladder
    (`none -> 692 -> 668 -> 652 -> 638 -> 626 -> 614 -> 604 -> 595 -> 587 -> 579 -> 572 -> 564 -> 560.78 <= 560.80`),
    with 32 adaptive `0`-TC final intervals, `noncomputable def` per cell, and `0` `LagrangeTailCut2`,
  - Pure-kernel `N_Q` / PDD monotonicity (`globalIgnitionLadderValid_mono_pdd`) so ONE
    verified `rounds` certificate discharges `of_primeCert`, `p_gt_19`, `p_ge_211`, and `p_ge_331`.

Every single rational certificate is bit-for-bit self-verified in Python against exact mirrors
of the Lean `decide +kernel` checkers before writing the `.lean` file.
Python 3.9+ clean; `--workers` capped at 4; zero edits to existing/frozen files.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
import math
from pathlib import Path
import re
import sys
import time
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
SIEVE_DIR = REPO_ROOT / "LonelyRunner" / "Sieve"
GENUM_CAPS_LEAN = SIEVE_DIR / "GenumCaps.lean"
SPEC_CONE_V3_LEAN = SIEVE_DIR / "RelationCapsSpecConeV3.lean"
OUT_LEAN_DEFAULT = SIEVE_DIR / "StagedCellsW17Sound19.lean"

N_DIM = 18
K_RUNNERS = 19
R_HI = 12
D_BASE_LCM = 232792560  # lcm(1..19)
FACS_18_BASE: List[Tuple[int, int]] = [
    (2, 4),
    (3, 2),
    (5, 1),
    (7, 1),
    (11, 1),
    (13, 1),
    (17, 1),
    (19, 1),
]
SUBSET_DMAX_18: List[int] = [1, 1, 2, 4, 8, 24, 80]
HKZ3_SCALE = 100000000

HKZ3_CERT_NUM16: List[int] = [
    1,
    49,
    35823,
    738717,
    1028879,
    749338867,
    1737500,
    50767708,
    1852559191,
    84149659974,
    4746203859144,
    332274225323762,
    28875843235296767,
    3117595285750683081,
    418587598521110169008,
    69978243607628398543942,
]
HKZ3_CERT_DEN16: List[int] = [1, 12, 1250, 2500, 250, 10000] + [1] * 10


def vor2d_cert16(L: int) -> int:
    if L <= 8:
        return L ** L
    return HKZ3_CERT_NUM16[L - 1]


# Exact 30 rational tangents from `QuarticIgnitionBridge.quarticTangentSpecs`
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
    (Fraction(aN, aD), Fraction(bN, bD)) for (_, _, aN, aD, bN, bD) in QUARTIC_TANGENT_SPECS
]
QUARTIC_TANGENTS_F: List[Tuple[float, float]] = [(float(a), float(b)) for (a, b) in QUARTIC_TANGENTS_Q]


# ==============================================================================
# 1. Exact Cap Table Loader (`scCapConeV3_18` & `genumCaps18_w15` & `oddHadamardCap`)
# ==============================================================================


def max_odd_le(a: int) -> int:
    return a if (a % 2 == 1) else max(0, a - 1)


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


def load_w15_genum_caps_18() -> Dict[Tuple[int, int], int]:
    entries = parse_cell_cap_list(GENUM_CAPS_LEAN, "genumCaps18_SetII")
    entries.extend([(6, 11, 36249), (6, 12, 36249), (6, 13, 38999)])
    ovs: Dict[Tuple[int, int], int] = {
        (5, 8): 418,
        (5, 9): 559,
        (5, 10): 829,
        (5, 11): 999,
        (5, 12): 999,
        (6, 8): 5699,
        (6, 9): 13399,
        (6, 10): 18249,
        (6, 11): 24149,
        (7, 9): 149999,
    }
    assert len(entries) == 35, f"Expected 35 genumCaps18_w15 entries, got {len(entries)}"
    return {(r, a): ovs.get((r, a), mg) for (r, a, mg) in entries}


def load_sc_cap_cone_v3_18() -> Dict[Tuple[int, int], int]:
    txt = SPEC_CONE_V3_LEAN.read_text()
    m = re.search(
        r"def scCapConeV3_18\s*\(r a : ℕ\) : ℕ :=\s*match r with(.*?)\|\s*_ => 0",
        txt,
        re.S,
    )
    if m is None:
        raise ValueError(f"scCapConeV3_18 not found in {SPEC_CONE_V3_LEAN}")
    out: Dict[Tuple[int, int], int] = {}
    for rm in re.finditer(r"\|\s*(\d+)\s*=>\s*lookupCap a\s*\[(.*?)\]", m.group(1)):
        r = int(rm.group(1))
        for am in re.finditer(r"\((\d+),\s*(\d+)\)", rm.group(2)):
            out[(r, int(am.group(1)))] = int(am.group(2))
    if not out:
        raise ValueError("Parsed 0 entries for scCapConeV3_18")
    return out


def build_cap18_table() -> Dict[Tuple[int, int], int]:
    """Exact mirror of `cap18_W17Sound r a` for `1 <= r <= 12, r + 1 <= a <= 18`."""
    sc = load_sc_cap_cone_v3_18()
    gen = load_w15_genum_caps_18()
    cap: Dict[Tuple[int, int], int] = {}
    for r in range(1, R_HI + 1):
        for a in range(r + 1, N_DIM + 1):
            if r <= 11:
                c_sc = sc.get((r, a), 0)
                c_gen = gen.get((r, a), c_sc)
                cap[(r, a)] = min(c_sc, c_gen)
            else:
                cap[(r, a)] = max_odd_le(a) ** r
    return cap


def pareto_dedup_cells(cap: Dict[Tuple[int, int], int]) -> List[Tuple[int, int, int]]:
    """Return Pareto-minimal list of `(r, sMax, dCell)` covering every nonzero `cap[(r, a)]`."""
    by_rs: Dict[Tuple[int, int], int] = {}
    for (r, a), d in cap.items():
        if d <= 0:
            continue
        s = N_DIM - a
        if (r, s) not in by_rs or d > by_rs[(r, s)]:
            by_rs[(r, s)] = d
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
# 2. Exact Rational Primitives & Mirrors of Lean Checkers
# ==============================================================================


def fmt_rat_lean(q: Fraction) -> str:
    q = Fraction(q)
    if q.denominator == 1:
        if q.numerator < 0:
            return f"(-({-q.numerator} : ℚ))"
        return f"({q.numerator} : ℚ)"
    if q.numerator < 0:
        return f"(-({-q.numerator} : ℚ) / {q.denominator})"
    return f"({q.numerator} : ℚ) / {q.denominator}"


def round_up_clean(val: float, sig_digits: int = 5) -> Fraction:
    """Clean rational upper bound `>= val` with small numerator/denominator."""
    if val <= 0.0:
        return Fraction(1, 10 ** 12)
    exp10 = int(math.floor(math.log10(val)))
    shift = sig_digits - 1 - exp10
    if shift >= 0:
        scale = 10 ** shift
        num = int(math.ceil(val * scale * (1.0 + 1e-12)))
        return Fraction(num, scale)
    scale = 10 ** (-shift)
    num = int(math.ceil((val / scale) * (1.0 + 1e-12)))
    return Fraction(num * scale, 1)


def round_down_clean(val: float, den: int) -> Fraction:
    return Fraction(int(math.floor(val * den)), den)


def round_down_dyadic(val: float, sig_bits: int = 12) -> Fraction:
    """Clean dyadic rational `a / 2^k <= val` with `a < 2^sig_bits` (eliminates denominator blowup!)."""
    if val <= 0.0:
        return Fraction(0, 1)
    _, e = math.frexp(val)
    shift = sig_bits - e
    if shift >= 0:
        num = int(math.floor(val * (1 << shift)))
        return Fraction(num, 1 << shift)
    num = int(math.floor(val / (1 << (-shift))))
    return Fraction(num << (-shift), 1)


def round_up_dyadic_q(q: Fraction, sig_bits: int = 12) -> Fraction:
    """Exact overflow/underflow-proof dyadic rational `a / 2^k >= q` (`O(1)` bit-shifts, no float!)."""
    if q <= 0:
        return Fraction(0, 1)
    num, den = q.numerator, q.denominator
    e = num.bit_length() - den.bit_length()
    shift = sig_bits - e
    if shift >= 0:
        a = ((num << shift) + den - 1) // den
        return Fraction(a, 1 << shift)
    k = -shift
    d2 = den << k
    a = (num + d2 - 1) // d2
    return Fraction(a << k, 1)


def round_up_dyadic(val: float, sig_bits: int = 12) -> Fraction:
    """Clean dyadic rational `a / 2^k >= val` with `a <= 2^sig_bits` (eliminates denominator blowup!)."""
    if val <= 0.0:
        return Fraction(0, 1)
    _, e = math.frexp(val)
    shift = sig_bits - e
    if shift >= 0:
        num = int(math.ceil(val * (1 << shift) * (1.0 + 1e-12)))
        return Fraction(num, 1 << shift)
    step = 1 << (-shift)
    num = int(math.ceil((val / step) * (1.0 + 1e-12)))
    return Fraction(num * step, 1)


def speed_weight_quartic_tq(t: Fraction) -> Fraction:
    return Fraction(1, 1) + t


def rpp_w_quartic_tq(t: Fraction) -> Fraction:
    return (t ** 8) / (Fraction(1, 1) + t)


def hi_quartic_q(t: Fraction) -> Fraction:
    return (t ** 8) * (8 + 7 * t) / ((Fraction(1, 1) + t) ** 2)


def h_out_quartic_q(t: Fraction) -> Fraction:
    return (t ** 8) * (8 + 7 * t) / (Fraction(1, 1) + t)


def psi_quartic_q(t: Fraction) -> Fraction:
    return (t ** 7) * (64 + 111 * t + 49 * (t ** 2)) / (Fraction(1, 1) + t)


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


def flag_fdelta_zero_q(n: int, j: int) -> Fraction:
    r = Fraction(1, n + 1 - j) - Fraction(1, n + 1)
    return 4 * r * r


def eta_vor2d_q(j: int) -> Fraction:
    return Fraction(16, 27) ** (j // 2)


def find_t_ceil_w_quartic(M: int, w_num: int, w_den: int) -> int:
    if w_den <= 2 * w_num:
        return M
    lo, hi = 0, M
    m7 = M ** 7
    for _ in range(15):
        if hi <= lo:
            return hi
        mid = (lo + hi) // 2
        if w_num * m7 * (M + mid) <= (mid ** 8) * w_den:
            hi = mid
        else:
            lo = mid + 1
    return hi


def q_quartic_of_w_up_q(M: int, w_target: Fraction) -> Fraction:
    if M == 0:
        return Fraction(2, 1)
    if w_target <= 0:
        return Fraction(1, 1)
    m = find_t_ceil_w_quartic(M, w_target.numerator, w_target.denominator)
    return Fraction(1, 1) + Fraction(m, M)


def q_prod_cap_w_quartic_q(M: int, W_hi: Fraction, r: int) -> Fraction:
    if r == 0:
        return Fraction(1, 1)
    if r == 1:
        return Fraction(2, 1)
    s = r - 1
    w_avg = max(Fraction(0, 1), min(Fraction(1, 2), (W_hi - Fraction(1, 2)) / s))
    return Fraction(2, 1) * (q_quartic_of_w_up_q(M, w_avg) ** s)


def th2_quartic_w_q(M: int, j: int, W_hi: Fraction, Fj: Fraction, eta_sq: Fraction) -> Fraction:
    return q_prod_cap_w_quartic_q(M, W_hi, j) * ((Fj / j) ** j) / eta_sq


def pdd_exp_nat(vp: int, k: int) -> int:
    best = vp
    for a in range(vp + 1):
        v = max(k * a, vp) - (k - 1) * a
        if v < best:
            best = v
    return best


def pdd_bonus_list(facs: Sequence[Tuple[int, int]], k: int) -> int:
    acc = 1
    for p, vp in facs:
        acc *= p ** pdd_exp_nat(vp, k)
    return acc


def check_rat_log_cert_q(n: int, ratio: Fraction, B: Fraction, cert: Tuple[int, int, Fraction]) -> bool:
    m, t, r = cert
    if not (ratio > 0 and r >= 0 and Fraction(m, 1) + r <= 2 * B):
        return False
    lhs = ratio ** n
    tsum = Fraction(0, 1)
    fact = 1
    rpow = Fraction(1, 1)
    for i in range(t):
        if i > 0:
            fact *= i
            rpow *= r
        tsum += rpow / fact
    rhs = (Fraction(2718281828, 1000000000) ** m) * tsum
    return lhs < rhs


def synthesize_rat_log_cert(n: int, ratio: Fraction, B: Fraction) -> Tuple[int, int, Fraction]:
    """Exact synthesizer for `Staged.checkRatLogCert n ratio B cert`."""
    # Exact log estimate
    log_r = math.log(ratio.numerator) - math.log(ratio.denominator)
    lhs_log = n * log_r
    rhs_lim = float(2 * B)
    assert lhs_log < rhs_lim - 1e-9, f"No RatLogCert slack: {lhs_log:.6f} vs {rhs_lim:.6f}"
    m = int(math.floor(rhs_lim))
    # Try r = 0, t = 1 first when lhs_log < m - 1e-5
    if lhs_log < m - 1e-4:
        cand = (m, 1, Fraction(0, 1))
        if check_rat_log_cert_q(n, ratio, B, cand):
            return cand
    r_max = 2 * B - Fraction(m, 1)
    # Keep r clean with small denominator if possible
    for den in (10, 100, 1000, r_max.denominator):
        r_q = Fraction(int(math.floor(r_max * den)), den)
        if r_q < 0 or r_q > r_max:
            continue
        for t in (4, 6, 8, 12):
            cand = (m, t, r_q)
            if check_rat_log_cert_q(n, ratio, B, cand):
                return cand
    raise RuntimeError(f"Failed to synthesize RatLogCert for n={n}, lhs_log={lhs_log}, 2B={rhs_lim}")


_POW_E_NUM: Dict[int, int] = {}
_POW_E_DEN: Dict[int, int] = {}
_LOG_SUB_LIN_CACHE: Dict[Tuple[int, Fraction], Tuple[int, int, int, int]] = {}


def _pow_e_num(m: int) -> int:
    v = _POW_E_NUM.get(m)
    if v is None:
        v = 13591409143 ** m
        _POW_E_NUM[m] = v
    return v


def _pow_e_den(m: int) -> int:
    v = _POW_E_DEN.get(m)
    if v is None:
        v = 5000000000 ** m
        _POW_E_DEN[m] = v
    return v


def check_pdd_log_cert_q(
    k: int, N_Q: int, facs: Sequence[Tuple[int, int]], g_val: int, b_thresh: Fraction,
    m_c: int, k_c: int, c_c: int, d_c: int
) -> bool:
    pddN = (g_val ** (k - 1)) * N_Q * pdd_bonus_list(facs, k)
    if not (k >= 2 and g_val >= 1 and d_c > 0 and pddN > 0):
        return False
    if not (b_thresh + Fraction(k_c * c_c, d_c) <= Fraction(m_c, 1)):
        return False
    return _pow_e_num(m_c) * (d_c ** k_c) < pddN * _pow_e_den(m_c) * ((c_c + d_c) ** k_c)


def synthesize_log_sub_lin_cert(N_val: int, b_thresh: Fraction) -> Tuple[int, int, int, int]:
    """Synthesize `(m_c, k_c, c_c, d_c)` certifying `b_thresh < log(N_val)` with minimal `k_c`."""
    ck = (N_val, b_thresh)
    cached = _LOG_SUB_LIN_CACHE.get(ck)
    if cached is not None:
        return cached
    log_n = math.log(N_val)
    bf = float(b_thresh)
    assert bf < log_n - 1e-8, f"No log_sub_lin slack: {bf:.6f} vs {log_n:.6f}"
    m_c = int(math.ceil(bf))
    if m_c < b_thresh:
        m_c += 1
    # Fast path: k_c = 0 when log_n > m_c
    if log_n > m_c + 1e-6:
        if _pow_e_num(m_c) < N_val * _pow_e_den(m_c):
            res = (m_c, 0, 0, 1)
            _LOG_SUB_LIN_CACHE[ck] = res
            return res
    # Otherwise ensure gap = m_c - b_thresh > 0
    if Fraction(m_c, 1) == b_thresh:
        m_c += 1
    gap = Fraction(m_c, 1) - b_thresh
    pe_n = _pow_e_num(m_c)
    pe_d = _pow_e_den(m_c)
    for d_c in (100, 1000, 10000, 100000):
        for k_c in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096):
            c_c = int((gap * d_c) // k_c)
            if c_c <= 0:
                continue
            if b_thresh + Fraction(k_c * c_c, d_c) > Fraction(m_c, 1):
                continue
            # Quick float screen before big-int check
            est_rhs = log_n + k_c * math.log1p(c_c / d_c)
            if est_rhs <= m_c * math.log(13591409143 / 5000000000) + 1e-9:
                continue
            if pe_n * (d_c ** k_c) < N_val * pe_d * ((c_c + d_c) ** k_c):
                res = (m_c, k_c, c_c, d_c)
                _LOG_SUB_LIN_CACHE[ck] = res
                return res
    raise RuntimeError(f"Failed to synthesize log_sub_lin cert: log_N={log_n:.6f}, b_thresh={bf:.6f}")


# ==============================================================================
# 3. Exact `QuarticHWEntryIgnition` Synthesizer (`DirectW`/`SchurW` × `Pos`/`Neg`)
# ==============================================================================


def check_quartic_bot_calculus_neg(
    n: int, d_num: int, d_den: int, cb_num: int, cb_den: int, ci_num: int, ci_den: int,
    cert: Dict[str, Any],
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
    n: int, c_num: int, c_den: int, cb_num: int, cb_den: int, ci_num: int, ci_den: int,
    cert: Dict[str, Any],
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


def _bracket_log_rat(num: int, den: int) -> Tuple[Fraction, Fraction, int]:
    if num == den:
        return Fraction(0, 1), Fraction(0, 1), 1
    val = math.log(num / den)
    k_steps = 8 if val <= 1.2 else (16 if val <= 2.5 else (32 if val <= 5.0 else (64 if val <= 9.0 else 128)))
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


def synthesize_quartic_calc_neg_cert(n: int, d_num: int, d_den: int) -> Dict[str, Any]:
    t_den, c_den = 20000, 100000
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
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if hb_f(mid, mu_hi_f) <= 8.0:
                lo = mid
            else:
                hi = mid
        tb_l = max(Fraction(1, t_den), round_down_clean(lo, t_den))
        while n * tb_l / (1 + tb_l) + n * mu_hi * hi_quartic_q(tb_l) > 8:
            tb_l = max(Fraction(1, t_den), tb_l - Fraction(1, t_den))
        if hb_f(1.0, mu_lo_f) < 8.0:
            tb_r = Fraction(1, 1)
        else:
            lo, hi = float(tb_l), 1.0
            for _ in range(50):
                mid = 0.5 * (lo + hi)
                if hb_f(mid, mu_lo_f) <= 8.0:
                    lo = mid
                else:
                    hi = mid
            tb_r = min(Fraction(1, 1), Fraction(int(math.ceil(hi * t_den)), t_den))
            while tb_r < 1 and n * tb_r / (1 + tb_r) + n * mu_lo * hi_quartic_q(tb_r) < 8:
                tb_r = min(Fraction(1, 1), tb_r + Fraction(1, t_den))

    if hi_f(1.0, mu_hi_f) <= 8.0:
        ti_l = ti_r = Fraction(1, 1)
    else:
        lo, hi = 1e-6, 1.0
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if hi_f(mid, mu_hi_f) <= 8.0:
                lo = mid
            else:
                hi = mid
        ti_l = max(Fraction(1, t_den), round_down_clean(lo, t_den))
        while n * mu_hi * hi_quartic_q(ti_l) > 8:
            ti_l = max(Fraction(1, t_den), ti_l - Fraction(1, t_den))
        if hi_f(1.0, mu_lo_f) < 8.0:
            ti_r = Fraction(1, 1)
        else:
            lo, hi = float(ti_l), 1.0
            for _ in range(50):
                mid = 0.5 * (lo + hi)
                if hi_f(mid, mu_lo_f) <= 8.0:
                    lo = mid
                else:
                    hi = mid
            ti_r = min(Fraction(1, 1), Fraction(int(math.ceil(hi * t_den)), t_den))
            while ti_r < 1 and n * mu_lo * hi_quartic_q(ti_r) < 8:
                ti_r = min(Fraction(1, 1), ti_r + Fraction(1, t_den))

    k_b = max(4, min(64, int(math.ceil(float(mu_lo * rpp_w_quartic_tq(tb_l)) * 4)) + 4))
    k_i = max(4, min(64, int(math.ceil(float(mu_lo * rpp_w_quartic_tq(ti_l)) * 4)) + 4))
    exp_b = taylor_exp_lo_q(k_b, mu_lo * rpp_w_quartic_tq(tb_l))
    exp_i = taylor_exp_lo_q(k_i, mu_lo * rpp_w_quartic_tq(ti_l))
    cb_f = float(speed_weight_quartic_tq(tb_l) * exp_b) / (float(tb_r) ** (8.0 / n))
    ci_f = float(exp_i) / (float(ti_r) ** (8.0 / n))
    cb_num = max(1, int(math.floor(cb_f * c_den)))
    while (Fraction(cb_num, c_den) ** n) * (tb_r ** 8) > (speed_weight_quartic_tq(tb_l) ** n) * (exp_b ** n):
        cb_num -= 1
    ci_num = max(1, int(math.floor(ci_f * c_den)))
    while (Fraction(ci_num, c_den) ** n) * (ti_r ** 8) > (exp_i ** n):
        ci_num -= 1
    cert = {
        "muLo": mu_lo, "muHi": mu_hi, "kMu": k_mu,
        "tbL": tb_l, "tbR": tb_r, "kB": k_b,
        "tiL": ti_l, "tiR": ti_r, "kI": k_i,
    }
    assert check_quartic_bot_calculus_neg(n, d_num, d_den, cb_num, c_den, ci_num, c_den, cert)
    return {
        "kind": "neg", "dNum": d_num, "dDen": d_den,
        "cbNum": cb_num, "cbDen": c_den, "ciNum": ci_num, "ciDen": c_den,
        "cb": cb_num / c_den, "ci": ci_num / c_den, "D": d_num / d_den,
        "cert": cert,
    }


def synthesize_quartic_calc_pos_cert(n: int, c_num: int, c_den: int) -> Dict[str, Any]:
    t_den, cb_den = 20000, 100000
    lam_lo, lam_hi, k_lam = _bracket_log_rat(c_num, c_den)
    lam_lo_f, lam_hi_f = float(lam_lo), float(lam_hi)

    def psi_f(t: float) -> float:
        return (t ** 7) * (64.0 + 111.0 * t + 49.0 * t * t) / (1.0 + t)

    def fb_f(t: float, lam: float) -> float:
        return n * t / (1.0 + t) - 8.0 - n * lam * (t ** 8) * (8.0 + 7.0 * t) / ((1.0 + t) ** 2)

    ci_num = max(1, int(math.floor(math.sqrt(c_den / c_num) * cb_den)))
    while (ci_num ** 2) * c_num > (cb_den ** 2) * c_den:
        ci_num -= 1
    cb_end_num = max(1, int(math.floor(2.0 * math.sqrt(c_den / c_num) * cb_den)))
    while (cb_end_num ** 2) * c_num > 4 * (cb_den ** 2) * c_den:
        cb_end_num -= 1

    # Find inflection point t_inf where lam * psi(t_inf) = 1
    if lam_hi_f * psi_f(1.0) <= 1.0:
        t_inf_l = Fraction(1, 1)
    else:
        lo, hi = 1e-6, 1.0
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if lam_hi_f * psi_f(mid) <= 1.0:
                lo = mid
            else:
                hi = mid
        t_inf_l = max(Fraction(1, t_den), round_down_clean(lo, t_den))
        while lam_hi * psi_quartic_q(t_inf_l) > 1:
            t_inf_l = max(Fraction(1, t_den), t_inf_l - Fraction(1, t_den))

    if lam_lo_f * psi_f(1.0) < 1.0:
        t_inf_r = Fraction(1, 1)
    else:
        lo, hi = float(t_inf_l), 1.0
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if lam_lo_f * psi_f(mid) <= 1.0:
                lo = mid
            else:
                hi = mid
        t_inf_r = min(Fraction(1, 1), Fraction(int(math.ceil(hi * t_den)), t_den))
        while t_inf_r < 1 and lam_lo * psi_quartic_q(t_inf_r) < 1:
            t_inf_r = min(Fraction(1, 1), t_inf_r + Fraction(1, t_den))

    # Case 1: monotonically decreasing (`fb(t_inf_r, lam_lo) <= 0`)
    if n * t_inf_r / (1 + t_inf_r) - 8 - n * lam_lo * hi_quartic_q(t_inf_l) <= 0:
        cert = {
            "lamLo": lam_lo, "lamHi": lam_hi, "kLam": k_lam,
            "isMonoDec": True, "tL": t_inf_l, "tR": t_inf_r, "kB": 1,
        }
        assert check_quartic_bot_calculus_pos(n, c_num, c_den, cb_end_num, cb_den, ci_num, cb_den, cert)
        return {
            "kind": "pos", "cNum": c_num, "cDen": c_den,
            "cbNum": cb_end_num, "cbDen": cb_den, "ciNum": ci_num, "ciDen": cb_den,
            "cb": cb_end_num / cb_den, "ci": ci_num / cb_den, "C": c_num / c_den,
            "cert": cert,
        }

    # Case 2: interior stationary point t* <= t_inf_l where fb(t*, lam) = 0
    lo, hi = 1e-6, float(t_inf_l)
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        if fb_f(mid, lam_lo_f) <= 0.0:
            lo = mid
        else:
            hi = mid
    t_l = max(Fraction(1, t_den), min(t_inf_l, round_down_clean(lo, t_den)))
    while n * t_l / (1 + t_l) - 8 - n * lam_lo * hi_quartic_q(t_l) > 0:
        t_l = max(Fraction(1, t_den), t_l - Fraction(1, t_den))

    if fb_f(1.0, lam_hi_f) < 0.0:
        t_r = Fraction(1, 1)
    else:
        lo, hi = float(t_l), 1.0
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if fb_f(mid, lam_hi_f) <= 0.0:
                lo = mid
            else:
                hi = mid
        t_r = min(Fraction(1, 1), Fraction(int(math.ceil(hi * t_den)), t_den))
        while t_r < 1 and n * t_r / (1 + t_r) - 8 - n * lam_hi * hi_quartic_q(t_r) < 0:
            t_r = min(Fraction(1, 1), t_r + Fraction(1, t_den))

    k_b = max(4, min(64, int(math.ceil(float(lam_hi * rpp_w_quartic_tq(t_r)) * 4)) + 4))
    step_b = taylor_exp_neg_lo_step_q(lam_hi * rpp_w_quartic_tq(t_r) / k_b)
    while step_b <= 0:
        k_b *= 2
        step_b = taylor_exp_neg_lo_step_q(lam_hi * rpp_w_quartic_tq(t_r) / k_b)
    cb_int_f = float(speed_weight_quartic_tq(t_l) * (step_b ** k_b)) / (float(t_r) ** (8.0 / n))
    cb_num = min(cb_end_num, max(1, int(math.floor(cb_int_f * cb_den))))
    while (Fraction(cb_num, cb_den) ** n) * (t_r ** 8) > (speed_weight_quartic_tq(t_l) ** n) * ((step_b ** k_b) ** n):
        cb_num -= 1
    cert = {
        "lamLo": lam_lo, "lamHi": lam_hi, "kLam": k_lam,
        "isMonoDec": False, "tL": t_l, "tR": t_r, "kB": k_b,
    }
    assert check_quartic_bot_calculus_pos(n, c_num, c_den, cb_num, cb_den, ci_num, cb_den, cert)
    return {
        "kind": "pos", "cNum": c_num, "cDen": c_den,
        "cbNum": cb_num, "cbDen": cb_den, "ciNum": ci_num, "ciDen": cb_den,
        "cb": cb_num / cb_den, "ci": ci_num / cb_den, "C": c_num / c_den,
        "cert": cert,
    }


def build_calc_table_18() -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    """Synthesize fine cached Pos (`C >= 1`) and Neg (`D >= 1`) calculus tables for `n = 18`."""
    # Fine ~1.15x geometric grids so discretization loss in H_W is < 0.005 nats!
    def make_grid(hi_val: float) -> List[Tuple[int, int]]:
        vals: List[Tuple[int, int]] = [
            (1, 1), (105, 100), (11, 10), (118, 100), (5, 4), (135, 100),
            (3, 2), (17, 10), (2, 1), (23, 10), (27, 10), (32, 10), (38, 10), (45, 10),
        ]
        x = 5.2
        while x <= hi_val:
            if x < 50:
                v = int(round(x * 10))
                g = math.gcd(v, 10)
                vals.append((v // g, 10 // g))
            else:
                vals.append((int(round(x)), 1))
            x *= 1.14
        seen = set()
        out: List[Tuple[int, int]] = []
        for p in vals:
            if p not in seen:
                seen.add(p)
                out.append(p)
        return out

    pos_tab = [synthesize_quartic_calc_pos_cert(N_DIM, cn, cd) for cn, cd in make_grid(500000.0)]
    neg_tab = [synthesize_quartic_calc_neg_cert(N_DIM, dn, dd) for dn, dd in make_grid(400000.0)]
    return pos_tab, neg_tab


def check_rat_le_pow_nat(r_num: int, r_den: int, b_num: int, b_den: int, exp: Fraction) -> bool:
    return (
        r_num > 0 and r_den > 0 and exp >= 0
        and (r_num ** exp.denominator) * (b_den ** exp.numerator)
            <= (b_num ** exp.numerator) * (r_den ** exp.denominator)
    )


def check_rat_le_w_div_pow_nat(e_num: int, e_den: int, d_num: int, d_den: int, w_end: Fraction, exp: Fraction) -> bool:
    return (
        e_num > 0 and e_den > 0 and w_end > 0 and exp >= 0
        and (e_num ** exp.denominator) * (d_num ** exp.numerator) * (w_end.denominator ** exp.denominator)
            <= (w_end.numerator ** exp.denominator) * (e_den ** exp.denominator) * (d_den ** exp.numerator)
    )


def synth_rat_le_pow_nat(b_num: int, b_den: int, exp: Fraction, den: int = 2000) -> Tuple[int, int]:
    val = (b_num / b_den) ** float(exp)
    # Use small-denominator clean rational
    if val >= 100.0:
        r_num = max(1, int(math.floor(val * 10)))
        r_den = 10
    elif val >= 1.0:
        r_num = max(1, int(math.floor(val * den)))
        r_den = den
    else:
        r_num = max(1, int(math.floor(val * den)))
        r_den = den
    while not check_rat_le_pow_nat(r_num, r_den, b_num, b_den, exp):
        r_num -= 1
        assert r_num > 0
    g = math.gcd(r_num, r_den)
    return r_num // g, r_den // g


def synth_rat_le_w_div_pow_nat(
    d_num: int, d_den: int, pairs: Sequence[Tuple[Fraction, Fraction]]
) -> Tuple[int, int]:
    vals = [float(w_end) * ((d_num / d_den) ** (-float(exp))) for (w_end, exp) in pairs]
    v_min = min(vals)
    # Choose clean denominator yielding ~4-5 sig digits
    if v_min <= 0:
        raise RuntimeError("Non-positive w/D^exp")
    exp10 = int(math.floor(math.log10(v_min)))
    shift = max(0, 4 - exp10)
    e_den = 10 ** shift
    e_num = max(1, int(math.floor(v_min * e_den)))
    while any(not check_rat_le_w_div_pow_nat(e_num, e_den, d_num, d_den, w_e, ex) for (w_e, ex) in pairs):
        e_num -= 1
        assert e_num > 0
    g = math.gcd(e_num, e_den)
    return e_num // g, e_den // g


def check_hw_entry_ignition(n: int, W_lo: Fraction, W_hi: Fraction, entry: Dict[str, Any]) -> bool:
    r = entry["r"]
    H_val: Fraction = entry["H_val"]
    if not (1 <= r <= n - 2 and H_val > 0):
        return False
    kind = entry["kind"]
    dLo = W_lo - Fraction(1, 2)
    dHi = W_hi - Fraction(1, 2)
    if kind == "directPos":
        if not check_quartic_bot_calculus_pos(n, entry["cNum"], entry["cDen"], entry["cbNum"], entry["cbDen"], entry["ciNum"], entry["ciDen"], entry["cert"]):
            return False
        rhs = W_lo * Fraction(entry["R_lo_num"], entry["R_lo_den"]) * (Fraction(entry["cbNum"], entry["cbDen"]) ** (n - r)) * (Fraction(entry["ciNum"], entry["ciDen"]) ** (r - 1))
        return Fraction(1, 2) <= W_lo and H_val <= rhs and check_rat_le_pow_nat(entry["R_lo_num"], entry["R_lo_den"], entry["cNum"], entry["cDen"], dLo)
    if kind == "directNeg":
        if not check_quartic_bot_calculus_neg(n, entry["dNum"], entry["dDen"], entry["cbNum"], entry["cbDen"], entry["ciNum"], entry["ciDen"], entry["cert"]):
            return False
        rhs = Fraction(entry["e_min_num"], entry["e_min_den"]) * (Fraction(entry["cbNum"], entry["cbDen"]) ** (n - r)) * (Fraction(entry["ciNum"], entry["ciDen"]) ** (r - 1))
        return (
            Fraction(1, 2) <= W_lo <= W_hi and H_val <= rhs
            and check_rat_le_w_div_pow_nat(entry["e_min_num"], entry["e_min_den"], entry["dNum"], entry["dDen"], W_lo, dLo)
            and check_rat_le_w_div_pow_nat(entry["e_min_num"], entry["e_min_den"], entry["dNum"], entry["dDen"], W_hi, dHi)
        )
    if kind == "schurPos":
        if not check_quartic_bot_calculus_pos(n, entry["cNum"], entry["cDen"], entry["cbNum"], entry["cbDen"], entry["ciNum"], entry["ciDen"], entry["cert"]):
            return False
        t0 = Fraction(entry["t0Num"], entry["t0Den"])
        s2_lo = Fraction(entry["s2_lo_num"], entry["s2_lo_den"])
        s2_max = 1 + jensen_alpha_quartic_q(t0) * dLo - (n - 1) * jensen_beta_quartic_q(t0)
        rhs = s2_lo * Fraction(entry["R_lo_num"], entry["R_lo_den"]) * (Fraction(entry["cbNum"], entry["cbDen"]) ** (n - 1 - r)) * (Fraction(entry["ciNum"], entry["ciDen"]) ** r)
        return (
            Fraction(1, 2) <= W_lo and 0 < entry["t0Den"] and entry["t0Num"] <= entry["t0Den"]
            and 0 < entry["s2_lo_num"] and 0 < entry["s2_lo_den"] and s2_lo <= s2_max and H_val <= rhs
            and check_rat_le_pow_nat(entry["R_lo_num"], entry["R_lo_den"], entry["cNum"], entry["cDen"], dLo)
        )
    if kind == "schurNeg":
        if not check_quartic_bot_calculus_neg(n, entry["dNum"], entry["dDen"], entry["cbNum"], entry["cbDen"], entry["ciNum"], entry["ciDen"], entry["cert"]):
            return False
        t0 = Fraction(entry["t0Num"], entry["t0Den"])
        s2_lo = Fraction(entry["s2_lo_num"], entry["s2_lo_den"])
        s2_max = 1 + jensen_alpha_quartic_q(t0) * dLo - (n - 1) * jensen_beta_quartic_q(t0)
        rhs = s2_lo * Fraction(entry["R_hi_num"], entry["R_hi_den"]) * (Fraction(entry["cbNum"], entry["cbDen"]) ** (n - 1 - r)) * (Fraction(entry["ciNum"], entry["ciDen"]) ** r)
        return (
            Fraction(1, 2) <= W_lo <= W_hi and 0 < entry["t0Den"] and entry["t0Num"] <= entry["t0Den"]
            and 0 < entry["s2_lo_num"] and 0 < entry["s2_lo_den"] and s2_lo <= s2_max and H_val <= rhs
            and check_rat_le_w_div_pow_nat(entry["R_hi_num"], entry["R_hi_den"], entry["dNum"], entry["dDen"], Fraction(1, 1), dHi)
        )
    return False


def synthesize_best_hw_entry(
    n: int, r: int, W_lo: Fraction, W_hi: Fraction,
    pos_tab: Sequence[Dict[str, Any]], neg_tab: Sequence[Dict[str, Any]],
) -> Dict[str, Any]:
    """Synthesize the tightest verified `QuarticHWEntryIgnition` for `(r, W_lo, W_hi)`."""
    dLo_q = W_lo - Fraction(1, 2)
    dHi_q = W_hi - Fraction(1, 2)
    wlo_f, whi_f = float(W_lo), float(W_hi)
    dlo_f, dhi_f = float(dLo_q), float(dHi_q)

    # Best Jensen s2_lo for SchurW
    best_t0_q = Fraction(0, 1)
    best_s2_q = Fraction(1, 1)
    for t0_n in range(0, 41):
        t0_q = Fraction(t0_n, 40)
        s2_q = 1 + jensen_alpha_quartic_q(t0_q) * dLo_q - (n - 1) * jensen_beta_quartic_q(t0_q)
        if s2_q > best_s2_q:
            best_s2_q = s2_q
            best_t0_q = t0_q
    s2_den = 10000
    s2_num = max(1, int(math.floor(best_s2_q * s2_den)))
    while Fraction(s2_num, s2_den) > best_s2_q:
        s2_num -= 1
    g_s2 = math.gcd(s2_num, s2_den)
    s2_lo_num, s2_lo_den = s2_num // g_s2, s2_den // g_s2
    s2_lo_f = s2_lo_num / s2_lo_den

    # Rank all float candidates first, then certify top-3 to pick exact best
    cands: List[Tuple[float, str, Dict[str, Any]]] = []
    for row in pos_tab:
        c_pow = row["C"] ** dlo_f
        v_dir = wlo_f * c_pow * (row["cb"] ** (n - r)) * (row["ci"] ** (r - 1))
        v_sch = s2_lo_f * c_pow * (row["cb"] ** (n - 1 - r)) * (row["ci"] ** r)
        cands.append((v_dir, "directPos", row))
        cands.append((v_sch, "schurPos", row))
    for row in neg_tab:
        e_min = min(wlo_f * (row["D"] ** (-dlo_f)), whi_f * (row["D"] ** (-dhi_f)))
        v_dir = e_min * (row["cb"] ** (n - r)) * (row["ci"] ** (r - 1))
        r_hi = row["D"] ** (-dhi_f)
        v_sch = s2_lo_f * r_hi * (row["cb"] ** (n - 1 - r)) * (row["ci"] ** r)
        cands.append((v_dir, "directNeg", row))
        cands.append((v_sch, "schurNeg", row))

    cands.sort(key=lambda x: -x[0])
    best_entry: Optional[Dict[str, Any]] = None
    best_h = Fraction(0, 1)

    for _, kind, row in cands[:6]:
        if kind == "directPos":
            rn, rd = synth_rat_le_pow_nat(row["cNum"], row["cDen"], dLo_q)
            rhs = W_lo * Fraction(rn, rd) * (Fraction(row["cbNum"], row["cbDen"]) ** (n - r)) * (Fraction(row["ciNum"], row["ciDen"]) ** (r - 1))
            entry = {
                "r": r, "kind": "directPos",
                "cNum": row["cNum"], "cDen": row["cDen"], "R_lo_num": rn, "R_lo_den": rd,
                "cbNum": row["cbNum"], "cbDen": row["cbDen"], "ciNum": row["ciNum"], "ciDen": row["ciDen"],
                "cert": row["cert"],
            }
        elif kind == "directNeg":
            en, ed = synth_rat_le_w_div_pow_nat(row["dNum"], row["dDen"], [(W_lo, dLo_q), (W_hi, dHi_q)])
            rhs = Fraction(en, ed) * (Fraction(row["cbNum"], row["cbDen"]) ** (n - r)) * (Fraction(row["ciNum"], row["ciDen"]) ** (r - 1))
            entry = {
                "r": r, "kind": "directNeg",
                "dNum": row["dNum"], "dDen": row["dDen"], "e_min_num": en, "e_min_den": ed,
                "cbNum": row["cbNum"], "cbDen": row["cbDen"], "ciNum": row["ciNum"], "ciDen": row["ciDen"],
                "cert": row["cert"],
            }
        elif kind == "schurPos":
            rn, rd = synth_rat_le_pow_nat(row["cNum"], row["cDen"], dLo_q)
            rhs = Fraction(s2_lo_num, s2_lo_den) * Fraction(rn, rd) * (Fraction(row["cbNum"], row["cbDen"]) ** (n - 1 - r)) * (Fraction(row["ciNum"], row["ciDen"]) ** r)
            entry = {
                "r": r, "kind": "schurPos",
                "t0Num": best_t0_q.numerator, "t0Den": best_t0_q.denominator,
                "s2_lo_num": s2_lo_num, "s2_lo_den": s2_lo_den,
                "cNum": row["cNum"], "cDen": row["cDen"], "R_lo_num": rn, "R_lo_den": rd,
                "cbNum": row["cbNum"], "cbDen": row["cbDen"], "ciNum": row["ciNum"], "ciDen": row["ciDen"],
                "cert": row["cert"],
            }
        else:
            rn, rd = synth_rat_le_w_div_pow_nat(row["dNum"], row["dDen"], [(Fraction(1, 1), dHi_q)])
            rhs = Fraction(s2_lo_num, s2_lo_den) * Fraction(rn, rd) * (Fraction(row["cbNum"], row["cbDen"]) ** (n - 1 - r)) * (Fraction(row["ciNum"], row["ciDen"]) ** r)
            entry = {
                "r": r, "kind": "schurNeg",
                "t0Num": best_t0_q.numerator, "t0Den": best_t0_q.denominator,
                "s2_lo_num": s2_lo_num, "s2_lo_den": s2_lo_den,
                "dNum": row["dNum"], "dDen": row["dDen"], "R_hi_num": rn, "R_hi_den": rd,
                "cbNum": row["cbNum"], "cbDen": row["cbDen"], "ciNum": row["ciNum"], "ciDen": row["ciDen"],
                "cert": row["cert"],
            }
        # Clean H_val <= rhs with ~5 significant digits
        rhs_f = float(rhs)
        exp10 = int(math.floor(math.log10(rhs_f)))
        shift = max(0, 5 - exp10)
        h_den = 10 ** shift
        h_num = int(math.floor(rhs * h_den))
        if h_num <= 0:
            continue
        H_q = Fraction(h_num, h_den)
        while H_q > rhs:
            H_q -= Fraction(1, h_den)
        entry["H_val"] = H_q
        if check_hw_entry_ignition(n, W_lo, W_hi, entry) and H_q > best_h:
            best_h = H_q
            best_entry = entry
    assert best_entry is not None, f"Failed to synthesize HW entry for r={r}, W=[{W_lo}, {W_hi}]"
    return best_entry


# ==============================================================================
# 4. Exact Fast 30-Tangent `QuarticRppEntryIgnition` (`.tang`) Synthesizer
# ==============================================================================


def check_quad_le_q(
    r2_4: Fraction, alpha: Fraction, B: Fraction, rho: Fraction, c: Fraction,
    lo: Fraction, hi: Fraction, rhs_sq: Fraction,
) -> bool:
    v_lo = (alpha + B * lo) * (rho - c * lo)
    v_hi = (alpha + B * hi) * (rho - c * hi)
    if not (r2_4 * v_lo <= rhs_sq and r2_4 * v_hi <= rhs_sq):
        return False
    if c <= 0 or B <= 0:
        return True
    num = B * rho - alpha * c
    den = 2 * B * c
    if lo * den < num < hi * den:
        s = alpha * c + B * rho
        return r2_4 * s * s <= 4 * B * c * rhs_sq
    return True


def check_tang_quad_pair_q(
    has_k0: bool, k: int, r: Fraction, rho: Fraction, c: Fraction,
    lo: Fraction, hi: Fraction, rhs_sq: Fraction,
) -> bool:
    if hi < lo:
        return True
    r2_4 = 4 * r * r
    h_max = Fraction(0, 1) if (rho - c * lo <= 0) else (rho - c * lo)
    if r2_4 * (2 * k) * h_max <= rhs_sq:
        return True
    if has_k0 and k == 1:
        return r2_4 * (2 * h_max) <= rhs_sq
    for A, B in QUARTIC_TANGENTS_Q:
        alpha = (2 + (k - 1) * A - B / 2) if has_k0 else (k * A)
        if check_quad_le_q(r2_4, alpha, B, rho, c, lo, hi, rhs_sq):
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
    w_rem = Fraction(0, 1) if w_hi <= Fraction(1, 2) else (w_hi - Fraction(1, 2))
    for A, B in QUARTIC_TANGENTS_Q:
        q_up = (2 + (k - 1) * A + B * w_rem) if has_k0 else (k * A + B * w_hi)
        if r2_4 * q_up * h_up <= rhs_sq:
            return True
    return False


def check_rpp_s0_tang_q(n: int, j: int, g: Fraction, r: Fraction, W_lo: Fraction, W_hi: Fraction) -> bool:
    if not (g >= 0 and r >= 0 and W_lo > 0 and W_lo <= W_hi):
        return False
    if not (2 * n * g <= j + 1 and check_tang_edge_q(True, n, r, W_hi, Fraction(j, 1), (Fraction(j + 1, 1) - 2 * n * g) ** 2)):
        return False
    c = Fraction(1, 1) / W_hi
    for dr in range(max(0, j + 1 - 2)):
        rho = 2 + dr
        k_max = min(n - 1, n + rho - (j + 2))
        for dk in range(max(0, k_max)):
            k = dk + 1
            if k + j + 2 <= n + rho:
                wg_min = max(Fraction(0, 1), W_lo - Fraction(n - k, 2))
                wg_max = min(Fraction(k, 2), W_hi)
                if wg_max < wg_min:
                    continue
                rhs_sq = (Fraction(rho, 1) - 2 * k * g) ** 2
                if not (2 * k * g <= rho):
                    return False
                if not check_tang_quad_pair_q(False, k, r, Fraction(rho, 1), c, wg_min, min(wg_max, W_hi - Fraction(1, 2)), rhs_sq):
                    return False
                if not check_tang_quad_pair_q(True, k, r, Fraction(rho, 1), c, max(wg_min, Fraction(1, 2)), wg_max, rhs_sq):
                    return False
    return True


def check_coloop_lambda_tang_cell_q(
    n: int, j: int, s: int, g: Fraction, r: Fraction, W_hi: Fraction,
    caseA: bool, wf_lo: Fraction, wf_hi: Fraction, lam: Fraction,
) -> bool:
    if not (0 <= wf_lo <= wf_hi and wf_hi > 0 and 0 <= lam <= 1 and (lam == 0 or wf_lo > 0)):
        return False
    kF = n - s
    w_cap = max(Fraction(0, 1), min(Fraction(1, 2), W_hi - wf_lo)) if caseA else Fraction(1, 2)
    alpha = (-Fraction(1, 1) / W_hi) if lam == 0 else ((lam * lam) / wf_lo - ((1 - lam) ** 2) / W_hi)
    margin_sq = (Fraction(1, 2) - g) ** 2
    if not caseA:
        if not (r * r * 2 <= margin_sq and r * r * 2 * (1 + Fraction(1, 2) * alpha) <= margin_sq):
            return False
    else:
        ok_col = False
        for A, B in QUARTIC_TANGENTS_Q:
            q_cap = min(Fraction(2, 1), A + B * w_cap)
            if r * r * q_cap <= margin_sq and r * r * q_cap * (1 + w_cap * alpha) <= margin_sq:
                ok_col = True
                break
        if not ok_col:
            return False
    hF = Fraction(j - s, 1) + ((1 - lam) ** 2) * max(Fraction(0, 1), 1 - wf_lo / W_hi)
    if not (2 * kF * g <= j - s + 1 and check_tang_edge_q(caseA, kF, r, wf_hi, hF, (Fraction(j - s + 1, 1) - 2 * kF * g) ** 2)):
        return False
    c_slope = (1 - (1 - lam) ** 2) / wf_hi + ((1 - lam) ** 2) / W_hi
    for dr in range(max(0, j - s + 1 - 2)):
        rho = 2 + dr
        k_max = min(kF - 1, n + rho - (j + 2))
        for dk in range(max(0, k_max)):
            k = dk + 1
            if k + j + 2 <= n + rho:
                wh_min = max(Fraction(0, 1), wf_lo - Fraction(kF - k, 2))
                wh_max = min(Fraction(k, 2), wf_hi)
                if wh_max < wh_min:
                    continue
                rhs_sq = (Fraction(rho, 1) - 2 * k * g) ** 2
                if not (2 * k * g <= rho):
                    return False
                if not caseA:
                    if not check_tang_quad_pair_q(False, k, r, Fraction(rho, 1), c_slope, wh_min, wh_max, rhs_sq):
                        return False
                else:
                    if not check_tang_quad_pair_q(False, k, r, Fraction(rho, 1), c_slope, wh_min, min(wh_max, wf_hi - Fraction(1, 2)), rhs_sq):
                        return False
                    if not check_tang_quad_pair_q(True, k, r, Fraction(rho, 1), c_slope, max(wh_min, Fraction(1, 2)), wh_max, rhs_sq):
                        return False
    return True


def _check_cells_cover_q(lo: Fraction, hi: Fraction, cells: Sequence[Tuple[Fraction, Fraction, Fraction]]) -> bool:
    if hi < lo:
        return True
    if not cells:
        return False
    cur = lo
    for wf_lo, wf_hi, _ in cells:
        if wf_lo > cur:
            return False
        if hi <= wf_hi:
            return True
        if wf_hi > cur:
            cur = wf_hi
    return False


def check_rpp_tang_entry(n: int, W_lo: Fraction, W_hi: Fraction, entry: Dict[str, Any]) -> bool:
    j, sMax = entry["j"], entry["sMax"]
    r_rad: Fraction = entry["r_rad"]
    rows: List[Tuple[List[Tuple[Fraction, Fraction, Fraction]], List[Tuple[Fraction, Fraction, Fraction]]]] = entry["coloopRows"]
    g = Fraction(1, n + 1)
    s_cap = min(j - 1, sMax)
    if not (1 <= j <= n - 2 and r_rad >= 0 and 2 * r_rad * r_rad <= (Fraction(1, 2) - g) ** 2 and s_cap <= len(rows)):
        return False
    if not check_rpp_s0_tang_q(n, j, g, r_rad, W_lo, W_hi):
        return False
    for idx in range(s_cap):
        s = idx + 1
        kF = n - s
        cellsA, cellsB = rows[idx]
        wfMinA = max(Fraction(1, 2), W_lo - Fraction(s, 2))
        wfMaxA = min(Fraction(kF, 2), W_hi)
        wfMinB = max(Fraction(0, 1), W_lo - Fraction(s, 2))
        wfMaxB = min(Fraction(kF, 2), W_hi - Fraction(1, 2))
        if not (_check_cells_cover_q(wfMinA, wfMaxA, cellsA) and _check_cells_cover_q(wfMinB, wfMaxB, cellsB)):
            return False
        for c in cellsA:
            if not check_coloop_lambda_tang_cell_q(n, j, s, g, r_rad, W_hi, True, c[0], c[1], c[2]):
                return False
        for c in cellsB:
            if not check_coloop_lambda_tang_cell_q(n, j, s, g, r_rad, W_hi, False, c[0], c[1], c[2]):
                return False
    return True


def _fast_cell_ok_f(
    n: int, j: int, s: int, g_f: float, r_f: float, W_hi_f: float,
    caseA: bool, wf_lo: float, wf_hi: float, lam: float,
) -> bool:
    """Fast float pre-check mirroring `checkColoopLambdaTangCellQ` for lambda search."""
    if wf_hi <= 0 or (lam > 0 and wf_lo <= 0):
        return False
    kF = n - s
    r2_4 = 4.0 * r_f * r_f
    r2 = r_f * r_f
    margin_sq = (0.5 - g_f) ** 2
    alpha = (-1.0 / W_hi_f) if lam == 0.0 else ((lam * lam) / wf_lo - ((1.0 - lam) ** 2) / W_hi_f)
    if not caseA:
        if r2 * 2.0 > margin_sq or r2 * 2.0 * (1.0 + 0.5 * alpha) > margin_sq:
            return False
    else:
        w_cap = max(0.0, min(0.5, W_hi_f - wf_lo))
        ok_col = False
        for A, B in QUARTIC_TANGENTS_F:
            q_cap = min(2.0, A + B * w_cap)
            if r2 * q_cap <= margin_sq and r2 * q_cap * (1.0 + w_cap * alpha) <= margin_sq:
                ok_col = True
                break
        if not ok_col:
            return False
    hF = (j - s) + ((1.0 - lam) ** 2) * max(0.0, 1.0 - wf_lo / W_hi_f)
    rhs_edge = ((j - s + 1) - 2.0 * kF * g_f) ** 2
    if r2_4 * (2 * kF) * hF > rhs_edge:
        w_rem = 0.0 if wf_hi <= 0.5 else (wf_hi - 0.5)
        ok_e = False
        for A, B in QUARTIC_TANGENTS_F:
            q_up = (2.0 + (kF - 1) * A + B * w_rem) if caseA else (kF * A + B * wf_hi)
            if r2_4 * q_up * hF <= rhs_edge:
                ok_e = True
                break
        if not ok_e:
            return False
    c_slope = (1.0 - (1.0 - lam) ** 2) / wf_hi + ((1.0 - lam) ** 2) / W_hi_f

    def quad_pair_f(has_k0: bool, k: int, rho: float, lo: float, hi: float, rhs_sq: float) -> bool:
        if hi < lo:
            return True
        h_max = max(0.0, rho - c_slope * lo)
        if r2_4 * (2 * k) * h_max <= rhs_sq:
            return True
        if has_k0 and k == 1:
            return r2_4 * 2.0 * h_max <= rhs_sq
        for A, B in QUARTIC_TANGENTS_F:
            al = (2.0 + (k - 1) * A - 0.5 * B) if has_k0 else (k * A)
            if r2_4 * (al + B * lo) * (rho - c_slope * lo) > rhs_sq:
                continue
            if r2_4 * (al + B * hi) * (rho - c_slope * hi) > rhs_sq:
                continue
            if c_slope > 0.0 and B > 0.0:
                x_star = (B * rho - al * c_slope) / (2.0 * B * c_slope)
                if lo < x_star < hi:
                    s_v = al * c_slope + B * rho
                    if r2_4 * s_v * s_v > 4.0 * B * c_slope * rhs_sq:
                        continue
            return True
        return False

    for dr in range(max(0, j - s + 1 - 2)):
        rho = float(2 + dr)
        k_max = min(kF - 1, n + (2 + dr) - (j + 2))
        for dk in range(max(0, k_max)):
            k = dk + 1
            if k + j + 2 <= n + (2 + dr):
                wh_min = max(0.0, wf_lo - 0.5 * (kF - k))
                wh_max = min(0.5 * k, wf_hi)
                if wh_max < wh_min:
                    continue
                rhs_sq = (rho - 2.0 * k * g_f) ** 2
                if not caseA:
                    if not quad_pair_f(False, k, rho, wh_min, wh_max, rhs_sq):
                        return False
                else:
                    if not quad_pair_f(False, k, rho, wh_min, min(wh_max, wf_hi - 0.5), rhs_sq):
                        return False
                    if not quad_pair_f(True, k, rho, max(wh_min, 0.5), wh_max, rhs_sq):
                        return False
    return True


def _max_coloop_lam_f(r_f: float, g_f: float, w_hi_f: float, caseA: bool, wf_lo_f: float) -> float:
    """Exact closed-form largest `lam in [0, 1]` satisfying the coloop quadratic under 30 tangents."""
    if wf_lo_f <= 0.0:
        return 0.0
    col_rhs = (0.5 - g_f) ** 2
    r2 = r_f * r_f
    if not caseA:
        q_cap = 2.0
        w_cap_eff = 0.5
    else:
        w_cap_eff = max(0.0, min(0.5, w_hi_f - wf_lo_f))
        q_cap = 2.0
        for A, B in QUARTIC_TANGENTS_F:
            qc = A + B * w_cap_eff
            if qc < q_cap:
                q_cap = qc
    if r2 * q_cap > col_rhs:
        return -1.0
    if w_cap_eff <= 0.0 or r2 <= 0.0:
        return 1.0
    alpha_max = (col_rhs / (r2 * q_cap) - 1.0) / w_cap_eff
    a_q = 1.0 / wf_lo_f - 1.0 / w_hi_f
    b_q = 2.0 / w_hi_f
    c_q = -1.0 / w_hi_f - alpha_max
    if a_q <= 1e-15:
        return 1.0 if c_q <= 0.0 else -1.0
    disc = b_q * b_q - 4.0 * a_q * c_q
    if disc < 0.0:
        return -1.0
    lam = (-b_q + math.sqrt(disc)) / (2.0 * a_q)
    return max(0.0, min(1.0, lam))


def _pick_lam_for_cell(
    n: int, j: int, s: int, g: Fraction, r: Fraction, W_hi: Fraction,
    caseA: bool, wf_lo: Fraction, wf_hi: Fraction,
) -> Optional[Fraction]:
    g_f, r_f, whi_f, lo_f, hi_f = float(g), float(r), float(W_hi), float(wf_lo), float(wf_hi)
    # Try lam = 0 first (cleanest!), then exact closed-form optimal lam_max (largest valid lam <= 1)!
    if _fast_cell_ok_f(n, j, s, g_f, r_f, whi_f, caseA, lo_f, hi_f, 0.0):
        if check_coloop_lambda_tang_cell_q(n, j, s, g, r, W_hi, caseA, wf_lo, wf_hi, Fraction(0, 1)):
            return Fraction(0, 1)
    if wf_lo <= 0:
        return None
    lam_max = _max_coloop_lam_f(r_f, g_f, whi_f, caseA, lo_f)
    if lam_max <= 0.0:
        return None
    # Try clean rationals right below lam_max (exact optimal lam always minimizes hF & maximizes c_slope!)
    cands: List[Fraction] = []
    if lam_max >= 1.0 - 1e-12:
        cands.append(Fraction(1, 1))
    for scale_f in (0.9999, 0.999, 0.995):
        lq = min(Fraction(1, 1), round_down_dyadic(lam_max * scale_f, sig_bits=10))
        if lq > 0 and lq not in cands:
            cands.append(lq)
    for lam in cands:
        if _fast_cell_ok_f(n, j, s, g_f, r_f, whi_f, caseA, lo_f, hi_f, float(lam)):
            if check_coloop_lambda_tang_cell_q(n, j, s, g, r, W_hi, caseA, wf_lo, wf_hi, lam):
                return lam
    return None


def _cover_wf_interval(
    n: int, j: int, s: int, g: Fraction, r: Fraction, W_hi: Fraction,
    caseA: bool, lo: Fraction, hi: Fraction, depth: int = 0, max_depth: int = 6,
) -> Optional[List[Tuple[Fraction, Fraction, Fraction]]]:
    if hi < lo:
        return []
    lam = _pick_lam_for_cell(n, j, s, g, r, W_hi, caseA, lo, hi)
    if lam is not None:
        return [(lo, hi, lam)]
    if depth >= max_depth or hi <= lo:
        return None
    # When lo == 0, peel off geometric pieces down to 2^-40 to unlock the 30th tangent (t0=1/50, B~1e11)!
    if lo == 0:
        peel_cuts = [
            Fraction(1, 1 << 6), Fraction(1, 1 << 12), Fraction(1, 1 << 20),
            Fraction(1, 1 << 28), Fraction(1, 1 << 36), Fraction(1, 1 << 44),
        ]
        mid = hi / 4
        for cut in peel_cuts:
            if cut < hi:
                mid = cut
                break
    else:
        mid = (lo + hi) / 2
    left = _cover_wf_interval(n, j, s, g, r, W_hi, caseA, lo, mid, depth + 1, max_depth)
    if left is None:
        return None
    right = _cover_wf_interval(n, j, s, g, r, W_hi, caseA, mid, hi, depth + 1, max_depth)
    if right is None:
        return None
    return left + right


def compute_rpp_max_r_for_js(n: int, j: int, s: int, W_lo: Fraction, W_hi: Fraction) -> float:
    """Exact adaptive binary search for max feasible `r_rad` for a single `(j, s)` under `.tang`."""
    g = Fraction(1, n + 1)
    g_f = float(g)
    r_max_f = (0.5 - g_f) / math.sqrt(2.0)
    if s == 0:
        lo_r, hi_r = 0.0, r_max_f
        for _ in range(22):
            mid = 0.5 * (lo_r + hi_r)
            rm = round_down_dyadic(mid, sig_bits=13)
            if rm > 0 and check_rpp_s0_tang_q(n, j, g, rm, W_lo, W_hi):
                lo_r = mid
            else:
                hi_r = mid
        return lo_r
    kF = n - s
    wlo_f, whi_f = float(W_lo), float(W_hi)
    wfMinA, wfMaxA = max(0.5, wlo_f - 0.5 * s), min(0.5 * kF, whi_f)
    wfMinB, wfMaxB = max(0.0, wlo_f - 0.5 * s), min(0.5 * kF, whi_f - 0.5)

    def ok_case(r_f: float, caseA: bool, lo_dom: float, hi_dom: float) -> bool:
        if hi_dom < lo_dom or hi_dom <= 0.0:
            return True
        if lo_dom == 0.0 and not _fast_cell_ok_f(n, j, s, g_f, r_f, whi_f, caseA, 0.0, min(hi_dom, 1e-11), 0.0):
            return False
        stack: List[Tuple[float, float, int]] = [(lo_dom, hi_dom, 0)]
        cells = 0
        while stack:
            a, b, depth = stack.pop()
            if b <= a:
                continue
            lam = _max_coloop_lam_f(r_f, g_f, whi_f, caseA, a)
            if lam >= 0.0 and _fast_cell_ok_f(n, j, s, g_f, r_f, whi_f, caseA, a, b, lam * 0.9999):
                cells += 1
                continue
            if depth >= 12 or cells > 48:
                return False
            if a == 0.0 and b > 1e-10:
                mid = b * 0.0625
            else:
                mid = 0.5 * (a + b)
            stack.append((mid, b, depth + 1))
            stack.append((a, mid, depth + 1))
        return True

    def ok_s(r_f: float) -> bool:
        if 2.0 * r_f * r_f > (0.5 - g_f) ** 2:
            return False
        return ok_case(r_f, True, wfMinA, wfMaxA) and ok_case(r_f, False, wfMinB, wfMaxB)

    lo_r, hi_r = 0.0, r_max_f
    for _ in range(20):
        mid = 0.5 * (lo_r + hi_r)
        if ok_s(mid):
            lo_r = mid
        else:
            hi_r = mid
    return lo_r


def synthesize_rpp_tang_entry(
    n: int, j: int, sMax: int, W_lo: Fraction, W_hi: Fraction, r_target_f: float
) -> Dict[str, Any]:
    """Synthesize a verified `QuarticRppEntryIgnition` (`kind := .tang`) for `(j, sMax)`."""
    g = Fraction(1, n + 1)
    s_cap = min(j - 1, sMax)
    kF_list = [n - s for s in range(1, s_cap + 1)]
    # Clean dyadic r_rad (13-bit mantissa => power-of-2 denominator, fast in both Python & Lean kernel!)
    r_q = round_down_dyadic(r_target_f * 0.9998, sig_bits=13)
    if r_q <= 0:
        r_q = Fraction(1, 1 << 16)
    for attempt in range(40):
        if not (2 * r_q * r_q <= (Fraction(1, 2) - g) ** 2 and check_rpp_s0_tang_q(n, j, g, r_q, W_lo, W_hi)):
            r_q = round_down_dyadic(float(r_q) * 0.999, sig_bits=13)
            continue
        rows: List[Tuple[List[Tuple[Fraction, Fraction, Fraction]], List[Tuple[Fraction, Fraction, Fraction]]]] = []
        ok_all = True
        for idx in range(s_cap):
            s = idx + 1
            kF = kF_list[idx]
            wfMinA = max(Fraction(1, 2), W_lo - Fraction(s, 2))
            wfMaxA = min(Fraction(kF, 2), W_hi)
            wfMinB = max(Fraction(0, 1), W_lo - Fraction(s, 2))
            wfMaxB = min(Fraction(kF, 2), W_hi - Fraction(1, 2))
            cA = _cover_wf_interval(n, j, s, g, r_q, W_hi, True, wfMinA, wfMaxA, max_depth=11)
            if cA is None:
                ok_all = False
                break
            cB = _cover_wf_interval(n, j, s, g, r_q, W_hi, False, wfMinB, wfMaxB, max_depth=11)
            if cB is None:
                ok_all = False
                break
            rows.append((cA, cB))
        if ok_all:
            entry = {"j": j, "sMax": sMax, "r_rad": r_q, "coloopRows": rows}
            assert check_rpp_tang_entry(n, W_lo, W_hi, entry)
            return entry
        r_q = round_down_dyadic(float(r_q) * 0.9985, sig_bits=13)
    raise RuntimeError(f"Failed to synthesize .tang R++ entry for j={j}, sMax={sMax}, W=[{W_lo}, {W_hi}]")


# ==============================================================================
# 5. Exact Stage-2 `Lagrange-(C, E')` & `QuarticStage2WitnessIgnition` Synthesizer
# ==============================================================================


class LagrangeMuCache:
    """Precomputed exact `LagrangeMinCert` and `LagrangeMoutCert` table for `n = 18` (up to `10^26`)."""

    def __init__(self, n: int) -> None:
        self.n = n
        self.mu_list: List[Fraction] = [
            Fraction(0, 1), Fraction(1, 1024), Fraction(1, 128), Fraction(1, 16),
            Fraction(1, 4), Fraction(1, 2), Fraction(1, 1), Fraction(3, 2),
        ]
        for p in range(1, 22):
            self.mu_list.append(Fraction(1 << p, 1))
            self.mu_list.append(Fraction(3 << (p - 1), 1))
        for p in range(22, 88, 2):
            self.mu_list.append(Fraction(1 << p, 1))
            self.mu_list.append(Fraction(3 << (p - 1), 1))
        self.mu_list = sorted(set(self.mu_list))
        self.certs: List[Dict[str, Any]] = []
        for mu in self.mu_list:
            c_in = self._synth_min(mu)
            c_out = self._synth_mout(mu)
            self.certs.append({
                "mu": mu,
                "mu_f": float(mu),
                "min": c_in,
                "mout": c_out,
                "log_min": math.log(float(c_in["bound"])),
                "log_mout": math.log(float(c_out["bound"])),
            })
        self.certs_e: List[Dict[str, Any]] = [c for c in self.certs if c["mu_f"] <= 2048.0]
        self.certs_flat: List[Tuple[float, float, float]] = [
            (c["mu_f"], c["log_min"], c["log_mout"]) for c in self.certs
        ]
        self._best_e_cache: Dict[Tuple[float, float, int, int, bool], Tuple[float, Dict[str, Any]]] = {}

    def best_e(self, W_lo_f: float, W_hi_f: float, e: int, r_E: int, is_sharp: bool) -> Tuple[float, Dict[str, Any]]:
        key = (W_lo_f, W_hi_f, e, r_E, is_sharp)
        res = self._best_e_cache.get(key)
        if res is not None:
            return res
        lwlo, lwhi = math.log(W_lo_f), math.log(W_hi_f)
        n_log2 = self.n * math.log(2.0)
        beta_f = 0.5 if is_sharp else 0.0
        best_val = 1e18
        best_row = self.certs_e[0]
        for row in self.certs_e:
            mu_f = row["mu_f"]
            end_e = max(mu_f * (W_lo_f - beta_f) - e * lwlo, mu_f * (W_hi_f - beta_f) - e * lwhi)
            if is_sharp:
                b_in = (end_e + (r_E - 1) * row["log_min"] + (e - r_E) * row["log_mout"]) if r_E >= 1 else -1e18
                b_out = (-n_log2 + end_e + r_E * row["log_min"] + (e - 1 - r_E) * row["log_mout"]) if r_E <= e - 1 else -1e18
                v = b_in if b_in >= b_out else b_out
            else:
                v = end_e + r_E * row["log_min"] + (e - r_E) * row["log_mout"]
            if v < best_val:
                best_val = v
                best_row = row
        res = (best_val, best_row)
        self._best_e_cache[key] = res
        return res

    def _synth_min(self, mu: Fraction) -> Dict[str, Any]:
        mu_f = float(mu)
        if mu * hi_quartic_q(Fraction(1, 1)) <= 8:
            tL = tR = Fraction(1, 1)
        else:
            lo, hi = 1e-10, 1.0
            for _ in range(55):
                mid = 0.5 * (lo + hi)
                if mu_f * (mid ** 8) * (8.0 + 7.0 * mid) / ((1.0 + mid) ** 2) <= 8.0:
                    lo = mid
                else:
                    hi = mid
            # Compact 8-bit dyadic tL, tR (tiny numerators + pure power-of-2 denominators for fast Lean kernel!)
            tL = round_down_dyadic(lo, sig_bits=8)
            while tL > 0 and mu * hi_quartic_q(tL) > 8:
                tL = round_down_dyadic(float(tL) * 0.99, sig_bits=8)
            if tL <= 0:
                tL = Fraction(1, 1 << 36)
            tR = min(Fraction(1, 1), round_up_dyadic(hi, sig_bits=8))
            while tR < 1 and mu * hi_quartic_q(tR) < 8:
                tR = min(Fraction(1, 1), round_up_dyadic(float(tR) * 1.01, sig_bits=8))
        arg = mu * rpp_w_quartic_tq(tL)
        kExp = max(1, min(6, int(math.ceil(float(arg) * 2.5)) + 1))
        tay = taylor_exp_lo_q(kExp, arg)
        raw_b = (tR ** 8) / tay
        bound = round_up_dyadic_q(raw_b, sig_bits=12)
        cert = {"mu": mu, "tL": tL, "tR": tR, "kExp": kExp, "bound": bound}
        assert self.check_min(cert)
        return cert

    def _synth_mout(self, mu: Fraction) -> Dict[str, Any]:
        n = self.n
        mu_f = float(mu)
        if (n - 8) + mu * h_out_quartic_q(Fraction(1, 1)) <= 8:
            tL = tR = Fraction(1, 1)
        else:
            lo, hi = 1e-10, 1.0
            for _ in range(55):
                mid = 0.5 * (lo + hi)
                if (n - 8) * mid + mu_f * (mid ** 8) * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0:
                    lo = mid
                else:
                    hi = mid
            tL = round_down_dyadic(lo, sig_bits=8)
            while tL > 0 and (n - 8) * tL + mu * h_out_quartic_q(tL) > 8:
                tL = round_down_dyadic(float(tL) * 0.99, sig_bits=8)
            if tL <= 0:
                tL = Fraction(1, 1 << 36)
            tR = min(Fraction(1, 1), round_up_dyadic(hi, sig_bits=8))
            while tR < 1 and (n - 8) * tR + mu * h_out_quartic_q(tR) < 8:
                tR = min(Fraction(1, 1), round_up_dyadic(float(tR) * 1.01, sig_bits=8))
        arg = mu * rpp_w_quartic_tq(tL)
        kExp = max(1, min(6, int(math.ceil(float(arg) * 2.5)) + 1))
        tay = taylor_exp_lo_q(kExp, arg)
        denom = ((1 + tL) ** n) * tay
        raw_b = (tR ** 8) / denom
        bound = round_up_dyadic_q(raw_b, sig_bits=12)
        cert = {"mu": mu, "tL": tL, "tR": tR, "kExp": kExp, "bound": bound}
        assert self.check_mout(cert)
        return cert

    def check_min(self, cert: Dict[str, Any]) -> bool:
        mu, tL, tR, kExp, bound = cert["mu"], cert["tL"], cert["tR"], cert["kExp"], cert["bound"]
        return (
            mu >= 0 and kExp > 0 and bound > 0 and 0 < tL <= tR <= 1
            and mu * hi_quartic_q(tL) <= 8
            and (tR == 1 or 8 <= mu * hi_quartic_q(tR))
            and (tR ** 8) <= bound * taylor_exp_lo_q(kExp, mu * rpp_w_quartic_tq(tL))
        )

    def check_mout(self, cert: Dict[str, Any]) -> bool:
        n = self.n
        mu, tL, tR, kExp, bound = cert["mu"], cert["tL"], cert["tR"], cert["kExp"], cert["bound"]
        return (
            n >= 8 and mu >= 0 and kExp > 0 and bound > 0 and 0 < tL <= tR <= 1
            and (n - 8) * tL + mu * h_out_quartic_q(tL) <= 8
            and (tR == 1 or 8 <= (n - 8) * tR + mu * h_out_quartic_q(tR))
            and (tR ** 8) <= bound * ((1 + tL) ** n) * taylor_exp_lo_q(kExp, mu * rpp_w_quartic_tq(tL))
        )


def check_exp_div_pow_q(kExp: int, m: int, x: Fraction, W: Fraction, cap: Fraction) -> bool:
    if not (kExp > 0 and W > 0 and cap > 0):
        return False
    if x <= 0:
        return 1 <= cap * (W ** m) * taylor_exp_lo_q(kExp, -x)
    step = taylor_exp_neg_lo_step_q(x / kExp)
    return step > 0 and 1 <= cap * (W ** m) * (step ** kExp)


def check_exp_endpoint_cert_q(
    m: int, mu: Fraction, alpha: Fraction, beta: Fraction, W_lo: Fraction, W_hi: Fraction,
    cert: Dict[str, Any],
) -> bool:
    return (
        check_exp_div_pow_q(cert["kLo"], m, mu * (alpha * W_lo - beta), W_lo, cert["bound"])
        and check_exp_div_pow_q(cert["kHi"], m, mu * (alpha * W_hi - beta), W_hi, cert["bound"])
    )


_END_E_CACHE: Dict[Tuple[int, Fraction, Fraction, Fraction, Fraction], Dict[str, Any]] = {}


def synth_exp_endpoint_cert(
    m: int, mu: Fraction, alpha: Fraction, beta: Fraction, W_lo: Fraction, W_hi: Fraction
) -> Dict[str, Any]:
    if alpha == 1:
        ck = (m, mu, beta, W_lo, W_hi)
        if ck in _END_E_CACHE:
            return _END_E_CACHE[ck]
    x_lo = mu * (alpha * W_lo - beta)
    x_hi = mu * (alpha * W_hi - beta)
    k_lo = max(1, min(64, int(math.ceil(abs(float(x_lo)) / 1.35))))
    k_hi = max(1, min(64, int(math.ceil(abs(float(x_hi)) / 1.35))))
    while x_lo > 0 and taylor_exp_neg_lo_step_q(x_lo / k_lo) <= 0:
        k_lo = max(k_lo + 1, int(k_lo * 1.5))
    while x_hi > 0 and taylor_exp_neg_lo_step_q(x_hi / k_hi) <= 0:
        k_hi = max(k_hi + 1, int(k_hi * 1.5))

    def req_cap(kE: int, x: Fraction, W: Fraction) -> Fraction:
        if x <= 0:
            return Fraction(1, 1) / ((W ** m) * taylor_exp_lo_q(kE, -x))
        step = taylor_exp_neg_lo_step_q(x / kE)
        return Fraction(1, 1) / ((W ** m) * (step ** kE))

    c_lo = req_cap(k_lo, x_lo, W_lo)
    c_hi = req_cap(k_hi, x_hi, W_hi)
    raw = max(c_lo, c_hi)
    bound = round_up_dyadic_q(raw, sig_bits=12)
    cert = {"kLo": k_lo, "kHi": k_hi, "bound": bound}
    if alpha == 1:
        _END_E_CACHE[(m, mu, beta, W_lo, W_hi)] = cert
    return cert


def check_stage2_lagrange_split_cert(
    mu_cache: LagrangeMuCache, n: int, k: int, r_C: int, r_E: int, is_sharp: bool,
    W_lo: Fraction, W_hi: Fraction, rho_hi: Fraction, bound: Fraction, cert: Dict[str, Any],
) -> bool:
    e = n - k
    c_part = cert["endC"]["bound"] * (cert["minC"]["bound"] ** r_C) * (cert["moutC"]["bound"] ** (k - r_C))
    if is_sharp:
        b_in = (
            cert["endE"]["bound"] * (cert["minE"]["bound"] ** (r_E - 1)) * (cert["moutE"]["bound"] ** (e - r_E))
            if r_E >= 1 else Fraction(0, 1)
        )
        b_out = (
            (Fraction(1, 2) ** n) * cert["endE"]["bound"] * (cert["minE"]["bound"] ** r_E) * (cert["moutE"]["bound"] ** (e - 1 - r_E))
            if r_E <= e - 1 else Fraction(0, 1)
        )
        e_part = max(b_in, b_out)
    else:
        e_part = cert["endE"]["bound"] * (cert["minE"]["bound"] ** r_E) * (cert["moutE"]["bound"] ** (e - r_E))
    if not (
        k <= n and 0 < W_lo <= W_hi
        and cert["minC"]["mu"] == cert["moutC"]["mu"]
        and cert["minE"]["mu"] == cert["moutE"]["mu"]
        and ((not is_sharp) or rho_hi < Fraction(1, 1) / (2 * W_hi))
        and c_part * e_part <= bound
    ):
        return False
    return (
        mu_cache.check_min(cert["minC"])
        and mu_cache.check_mout(cert["moutC"])
        and check_exp_endpoint_cert_q(k, cert["minC"]["mu"], rho_hi, Fraction(0, 1), W_lo, W_hi, cert["endC"])
        and mu_cache.check_min(cert["minE"])
        and mu_cache.check_mout(cert["moutE"])
        and check_exp_endpoint_cert_q(e, cert["minE"]["mu"], Fraction(1, 1), Fraction(1, 2) if is_sharp else Fraction(0, 1), W_lo, W_hi, cert["endE"])
    )


def synthesize_stage2_lagrange_splits(
    mu_cache: LagrangeMuCache, n: int, k: int, r: int, W_lo: Fraction, W_hi: Fraction,
    rho_hi: Fraction, lam_hi: Fraction, b_lower: Fraction,
) -> Optional[Tuple[bool, Fraction, List[Dict[str, Any]], Tuple[int, int, Fraction]]]:
    """Synthesize `(isSharp, lagBound, splitCerts, uCert)` certifying `(1/2)*log(lagBound * lamHi^n) < b_lower`."""
    is_sharp = bool(rho_hi < Fraction(1, 1) / (2 * W_hi))
    e = n - k
    rC_min = max(0, r - e)
    rC_max = min(r, k)
    wlo_f, whi_f, rho_f = float(W_lo), float(W_hi), float(rho_hi)
    lwlo, lwhi = math.log(wlo_f), math.log(whi_f)
    n_log2 = n * math.log(2.0)
    beta_f = 0.5 if is_sharp else 0.0
    log_lam = math.log(lam_hi.numerator) - math.log(lam_hi.denominator)
    b_low_f = float(b_lower)

    # Quick float screen across all splits
    chosen_mus: List[Tuple[int, int, Dict[str, Any], Dict[str, Any]]] = []
    worst_log = -1e18
    for r_C in range(rC_min, rC_max + 1):
        r_E = r - r_C
        best_c_val, best_c_row = 1e18, mu_cache.certs[0]
        for row in mu_cache.certs:
            mu_f = row["mu_f"]
            vc = max(mu_f * rho_f * wlo_f - k * lwlo, mu_f * rho_f * whi_f - k * lwhi) + r_C * row["log_min"] + (k - r_C) * row["log_mout"]
            if vc < best_c_val:
                best_c_val, best_c_row = vc, row
        best_e_val, best_e_row = 1e18, mu_cache.certs_e[0]
        for row in mu_cache.certs_e:
            mu_f = row["mu_f"]
            end_e = max(mu_f * (wlo_f - beta_f) - e * lwlo, mu_f * (whi_f - beta_f) - e * lwhi)
            if is_sharp:
                b_in = (end_e + (r_E - 1) * row["log_min"] + (e - r_E) * row["log_mout"]) if r_E >= 1 else -1e18
                b_out = (-n_log2 + end_e + r_E * row["log_min"] + (e - 1 - r_E) * row["log_mout"]) if r_E <= e - 1 else -1e18
                ve = max(b_in, b_out)
            else:
                ve = end_e + r_E * row["log_min"] + (e - r_E) * row["log_mout"]
            if ve < best_e_val:
                best_e_val, best_e_row = ve, row
        tot_log = best_c_val + best_e_val
        if 0.5 * (tot_log + n * log_lam) >= b_low_f - 1e-4:
            return None
        if tot_log > worst_log:
            worst_log = tot_log
        chosen_mus.append((r_C, r_E, best_c_row, best_e_row))

    # Build exact splitCerts and compute exact lagBound
    split_certs: List[Dict[str, Any]] = []
    max_prod = Fraction(0, 1)
    beta_q = Fraction(1, 2) if is_sharp else Fraction(0, 1)
    for r_C, r_E, c_row, e_row in chosen_mus:
        endC = synth_exp_endpoint_cert(k, c_row["mu"], rho_hi, Fraction(0, 1), W_lo, W_hi)
        endE = synth_exp_endpoint_cert(e, e_row["mu"], Fraction(1, 1), beta_q, W_lo, W_hi)
        c_part = endC["bound"] * (c_row["min"]["bound"] ** r_C) * (c_row["mout"]["bound"] ** (k - r_C))
        if is_sharp:
            b_in = endE["bound"] * (e_row["min"]["bound"] ** (r_E - 1)) * (e_row["mout"]["bound"] ** (e - r_E)) if r_E >= 1 else Fraction(0, 1)
            b_out = (Fraction(1, 2) ** n) * endE["bound"] * (e_row["min"]["bound"] ** r_E) * (e_row["mout"]["bound"] ** (e - 1 - r_E)) if r_E <= e - 1 else Fraction(0, 1)
            e_part = max(b_in, b_out)
        else:
            e_part = endE["bound"] * (e_row["min"]["bound"] ** r_E) * (e_row["mout"]["bound"] ** (e - r_E))
        prod_q = c_part * e_part
        if prod_q > max_prod:
            max_prod = prod_q
        split_certs.append({
            "minC": c_row["min"], "moutC": c_row["mout"], "endC": endC,
            "minE": e_row["min"], "moutE": e_row["mout"], "endE": endE,
        })

    lag_bound = round_up_dyadic_q(max_prod, sig_bits=12)
    xU = lag_bound * (lam_hi ** n)
    log_xU = math.log(xU.numerator) - math.log(xU.denominator)
    if 0.5 * log_xU >= b_low_f - 1e-6:
        return None
    u_cert = synthesize_rat_log_cert(1, xU, b_lower)
    return (is_sharp, lag_bound, split_certs, u_cert)


def check_t3w_fj_closed_q(n: int, k: int, Fj: Fraction) -> bool:
    return Fj >= 0 and k <= n and Fj <= 2 * ((Fraction(1, k + 1) - Fraction(1, n + 1)) ** 2)


def check_stage2_wcompl_eta_q(
    n: int, k: int, j: int, M: int, d_cap: int, W_lo: Fraction, W_hi: Fraction, Fj: Fraction, eta_sq: Fraction
) -> bool:
    th2 = th2_quartic_w_q(M, j, W_hi, Fj, eta_sq)
    rho_hi = (d_cap * d_cap) * th2
    return (
        j >= 1 and 2 <= k <= n and d_cap >= 1 and M > 0 and W_lo > 0 and th2 >= 0
        and Fraction(n - k, 2) < (1 - rho_hi) * W_lo
    )


def check_stage2_rho_t3w_eta_q(
    n: int, k: int, j: int, M: int, d_cap: int, W_hi: Fraction, Fj: Fraction, eta_sq: Fraction
) -> bool:
    th2 = th2_quartic_w_q(M, j, W_hi, Fj, eta_sq)
    w_cap = min(Fraction(1, 2), (d_cap * d_cap) * th2 * W_hi)
    qC = q_quartic_of_w_up_q(M, w_cap)
    return (
        j >= 1 and 2 <= k < n and d_cap >= 1 and M > 0 and Fj >= 0 and th2 >= 0 and W_hi > 0
        and qC * Fj <= 4 * ((Fraction(1, k + 1) - Fraction(1, n + 1)) ** 2)
    )


def check_stage2_witness_ignition(
    mu_cache: LagrangeMuCache, mode: str, n: int, k: int, r: int, m: int, j: int,
    d_cell: int, sMax: int, p_prev_nat: int, W_lo: Fraction, W_hi: Fraction,
    Fj: Fraction, B0: Fraction, B_lower: Fraction,
    N_Q: int, facs: Sequence[Tuple[int, int]], w: Dict[str, Any],
) -> bool:
    eta_sq = eta_vor2d_q(j) if mode == "vor2D" else Fraction(1, 1)
    kind = w["kind"]
    e = n - k
    if kind == "coloopComplement":
        return k == n - j and sMax < j
    if kind == "wComplDmax":
        return 11 <= n <= 20 and e < len(SUBSET_DMAX_18) and check_stage2_wcompl_eta_q(n, k, j, w["M"], SUBSET_DMAX_18[e], W_lo, W_hi, Fj, eta_sq)
    if kind == "rhoT3wDmax":
        return 11 <= n <= 20 and e < len(SUBSET_DMAX_18) and check_stage2_rho_t3w_eta_q(n, k, j, w["M"], SUBSET_DMAX_18[e], W_hi, Fj, eta_sq)
    if kind == "wComplPdd":
        row = w["row"]
        return (
            row["Gp"] >= 2
            and check_pdd_log_cert_q(k, N_Q, facs, row["Gp"], B0, row["m_c"], row["k_c"], row["c_c"], row["d_c"])
            and check_stage2_wcompl_eta_q(n, k, j, w["M"], row["Gp"] - 1, W_lo, W_hi, Fj, eta_sq)
        )
    if kind == "rhoT3wPdd":
        row = w["row"]
        return (
            row["Gp"] >= 2
            and check_pdd_log_cert_q(k, N_Q, facs, row["Gp"], B0, row["m_c"], row["k_c"], row["c_c"], row["d_c"])
            and check_stage2_rho_t3w_eta_q(n, k, j, w["M"], row["Gp"] - 1, W_hi, Fj, eta_sq)
        )
    if kind == "dmax":
        row = w["row"]
        M = w["M"]
        if not (M > 0 and 11 <= n <= 20 and 1 <= k <= n and e < len(SUBSET_DMAX_18) and p_prev_nat > 0):
            return False
        if not (Fraction(d_cell, 1) * (Fraction(HKZ3_SCALE, 1) ** m) <= row["lamHi"] * p_prev_nat):
            return False
        th2 = th2_quartic_w_q(M, j, W_hi, Fj, eta_sq)
        rho_hi = (SUBSET_DMAX_18[e] ** 2) * th2
        xU = row["lagBound"] * (row["lamHi"] ** n)
        rC_min = max(0, r - e)
        rC_max = min(r, k)
        if not (th2 >= 0 and row["lagBound"] > 0 and row["lamHi"] > 0 and len(row["splitCerts"]) >= rC_max + 1 - rC_min):
            return False
        for idx in range(rC_max + 1 - rC_min):
            r_C = rC_min + idx
            if not check_stage2_lagrange_split_cert(mu_cache, n, k, r_C, r - r_C, row["isSharp"], W_lo, W_hi, rho_hi, row["lagBound"], row["splitCerts"][idx]):
                return False
        return check_rat_log_cert_q(1, xU, B_lower, row["uCert"])
    if kind == "pdd":
        row = w["row"]
        M = w["M"]
        if not (M > 0 and p_prev_nat > 0 and Fraction(d_cell, 1) * (Fraction(HKZ3_SCALE, 1) ** m) <= row["lamHi"] * p_prev_nat):
            return False
        if not (row["Gp"] >= 2 and check_pdd_log_cert_q(k, N_Q, facs, row["Gp"], B0, row["m_c"], row["k_c"], row["c_c"], row["d_c"])):
            return False
        th2 = th2_quartic_w_q(M, j, W_hi, Fj, eta_sq)
        rho_hi = ((row["Gp"] - 1) ** 2) * th2
        xU = row["lagBound"] * (row["lamHi"] ** n)
        rC_min = max(0, r - e)
        rC_max = min(r, k)
        if not (th2 >= 0 and row["lagBound"] > 0 and row["lamHi"] > 0 and len(row["splitCerts"]) >= rC_max + 1 - rC_min):
            return False
        for idx in range(rC_max + 1 - rC_min):
            r_C = rC_min + idx
            if not check_stage2_lagrange_split_cert(mu_cache, n, k, r_C, r - r_C, row["isSharp"], W_lo, W_hi, rho_hi, row["lagBound"], row["splitCerts"][idx]):
                return False
        return check_rat_log_cert_q(1, xU, B_lower, row["uCert"])
    if kind == "pddLadder":
        row = w["row"]
        M = w["M"]
        if not (M > 0 and p_prev_nat > 0 and k >= 2 and row["gTop"] >= 2):
            return False
        top_pdd = row["topPdd"]
        if top_pdd is None:
            if not (11 <= n <= 20 and 1 <= k <= n and e < len(SUBSET_DMAX_18) and row["gTop"] == SUBSET_DMAX_18[e] + 1):
                return False
        else:
            mT, kT, cT, dT = top_pdd
            if not check_pdd_log_cert_q(k, N_Q, facs, row["gTop"], B0, mT, kT, cT, dT):
                return False
        th2 = th2_quartic_w_q(M, j, W_hi, Fj, eta_sq)
        if th2 < 0:
            return False
        curD = 1
        rC_min = max(0, r - e)
        rC_max = min(r, k)
        for b in row["buckets"]:
            if not (Fraction(d_cell, 1) * (Fraction(HKZ3_SCALE, 1) ** m) <= b["lamHi"] * p_prev_nat):
                return False
            if not (b["dLo"] <= curD <= b["dHi"] and b["lagBound"] > 0 and b["lamHi"] > 0):
                return False
            if b["dLo"] <= 1:
                if not (b["bLower"] <= B_lower):
                    return False
            else:
                if not check_pdd_log_cert_q(k, N_Q, facs, b["dLo"], b["bLower"], b["m_c"], b["k_c"], b["c_c"], b["d_c"]):
                    return False
            rho_hi = (b["dHi"] ** 2) * th2
            if len(b["splitCerts"]) < rC_max + 1 - rC_min:
                return False
            for idx in range(rC_max + 1 - rC_min):
                r_C = rC_min + idx
                if not check_stage2_lagrange_split_cert(mu_cache, n, k, r_C, r - r_C, b["isSharp"], W_lo, W_hi, rho_hi, b["lagBound"], b["splitCerts"][idx]):
                    return False
            xU = b["lagBound"] * (b["lamHi"] ** n)
            if not check_rat_log_cert_q(1, xU, b["bLower"], b["uCert"]):
                return False
            curD = b["dHi"] + 1
        return row["gTop"] <= curD
    return False


def synthesize_stage2_witness_exact(
    mu_cache: LagrangeMuCache, mode: str, n: int, k: int, r: int, m: int, j: int,
    d_cell: int, sMax: int, p_prev_nat: int, W_lo: Fraction, W_hi: Fraction,
    Fj: Fraction, B0: Fraction, B_lower: Fraction,
    N_Q: int, facs: Sequence[Tuple[int, int]], pdd_bonuses: Dict[int, int],
    allow_ladder: bool = True,
) -> Optional[Dict[str, Any]]:
    """Synthesize the smallest/fastest verified `QuarticStage2WitnessIgnition` for `(j, k)`."""
    if check_t3w_fj_closed_q(n, k, Fj):
        return None  # Automatic via checkT3wFjClosedQ, no witness needed!
    eta_sq = eta_vor2d_q(j) if mode == "vor2D" else Fraction(1, 1)
    e = n - k
    has_dmax = e < len(SUBSET_DMAX_18)
    d_max = SUBSET_DMAX_18[e] if has_dmax else 0

    # 1. wComplDmax (tiny, zero lamHi!)
    if has_dmax:
        for M in (16, 64, 256):
            if check_stage2_wcompl_eta_q(n, k, j, M, d_max, W_lo, W_hi, Fj, eta_sq):
                return {"kind": "wComplDmax", "M": M}

    # 2. rhoT3wDmax (tiny, zero lamHi!)
    if has_dmax:
        for M in (16, 64, 256):
            if check_stage2_rho_t3w_eta_q(n, k, j, M, d_max, W_hi, Fj, eta_sq):
                return {"kind": "rhoT3wDmax", "M": M}

    # Compute PDD cutoff Gp such that log(Gp^(k-1) * N_Q * pddBonus) > B0 + 0.005 (keeps k_c tiny!)
    nb = N_Q * pdd_bonuses[k]
    log_nb = math.log(nb)
    b0_f = float(B0)
    if b0_f + 0.005 < log_nb:
        g_p = 2
    else:
        ea = (b0_f + 0.005 - log_nb) / (k - 1)
        g_p = (10 ** 26) if ea > 58.0 else max(2, int(math.floor(math.exp(ea))) + 1)
        while g_p < 10 ** 26 and (k - 1) * math.log(g_p) + log_nb <= b0_f + 0.005:
            g_p = max(g_p + 1, int(g_p * 1.0002))

    use_dmax_top = has_dmax and (d_max + 1 <= g_p)
    g_top = (d_max + 1) if use_dmax_top else g_p

    # 3. wComplPdd (tiny, zero lamHi!)
    if not use_dmax_top and g_p < 10 ** 20:
        for M in (16, 64, 256):
            if check_stage2_wcompl_eta_q(n, k, j, M, g_p - 1, W_lo, W_hi, Fj, eta_sq):
                pddN = (g_p ** (k - 1)) * nb
                mc, kc, cc, dc = synthesize_log_sub_lin_cert(pddN, B0)
                w = {"kind": "wComplPdd", "M": M, "row": {"Gp": g_p, "m_c": mc, "k_c": kc, "c_c": cc, "d_c": dc}}
                if check_stage2_witness_ignition(mu_cache, mode, n, k, r, m, j, d_cell, sMax, p_prev_nat, W_lo, W_hi, Fj, B0, B_lower, N_Q, facs, w):
                    return w

    # 4. rhoT3wPdd (tiny, zero lamHi!)
    if not use_dmax_top and g_p < 10 ** 20:
        for M in (16, 64, 256):
            if check_stage2_rho_t3w_eta_q(n, k, j, M, g_p - 1, W_hi, Fj, eta_sq):
                pddN = (g_p ** (k - 1)) * nb
                mc, kc, cc, dc = synthesize_log_sub_lin_cert(pddN, B0)
                w = {"kind": "rhoT3wPdd", "M": M, "row": {"Gp": g_p, "m_c": mc, "k_c": kc, "c_c": cc, "d_c": dc}}
                if check_stage2_witness_ignition(mu_cache, mode, n, k, r, m, j, d_cell, sMax, p_prev_nat, W_lo, W_hi, Fj, B0, B_lower, N_Q, facs, w):
                    return w

    # Clean rational upper bound lamHi >= d_cell * hkz3Scale^m / p_prev_nat
    raw_lam = Fraction(d_cell * (HKZ3_SCALE ** m), p_prev_nat)
    lam_hi = round_up_dyadic_q(raw_lam, sig_bits=12)

    # 5. Lagrange Dmax
    if has_dmax:
        for M in (16, 64, 256):
            th2 = th2_quartic_w_q(M, j, W_hi, Fj, eta_sq)
            rho_hi = (d_max * d_max) * th2
            if rho_hi >= 1:
                continue
            res = synthesize_stage2_lagrange_splits(mu_cache, n, k, r, W_lo, W_hi, rho_hi, lam_hi, B_lower)
            if res is not None:
                is_sharp, lag_bound, split_certs, u_cert = res
                w = {
                    "kind": "dmax", "M": M,
                    "row": {"lagBound": lag_bound, "isSharp": is_sharp, "splitCerts": split_certs, "lamHi": lam_hi, "uCert": u_cert},
                }
                return w

    # 6. Direct Lagrange PDD
    if not use_dmax_top and g_p < 10 ** 20:
        for M in (16, 64, 256):
            th2 = th2_quartic_w_q(M, j, W_hi, Fj, eta_sq)
            rho_hi = ((g_p - 1) ** 2) * th2
            if rho_hi >= 1:
                continue
            res = synthesize_stage2_lagrange_splits(mu_cache, n, k, r, W_lo, W_hi, rho_hi, lam_hi, B_lower)
            if res is not None:
                is_sharp, lag_bound, split_certs, u_cert = res
                pddN = (g_p ** (k - 1)) * nb
                mc, kc, cc, dc = synthesize_log_sub_lin_cert(pddN, B0)
                w = {
                    "kind": "pdd", "M": M,
                    "row": {
                        "Gp": g_p, "m_c": mc, "k_c": kc, "c_c": cc, "d_c": dc,
                        "lagBound": lag_bound, "isSharp": is_sharp, "splitCerts": split_certs, "lamHi": lam_hi, "uCert": u_cert,
                    },
                }
                return w

    # 7. Multi-bucket dyadic PddLadder (only when allow_ladder=True!)
    if allow_ladder and g_top >= 3 and g_top < 10 ** 20:
        M = 16
        th2 = th2_quartic_w_q(M, j, W_hi, Fj, eta_sq)
        if ((g_top - 1) ** 2) * th2 >= 1:
            M = 256
            th2 = th2_quartic_w_q(M, j, W_hi, Fj, eta_sq)
        th2_f = float(th2)
        rho_top = ((g_top - 1) ** 2) * th2
        if rho_top < 1:
            W_lo_f, W_hi_f = float(W_lo), float(W_hi)
            lwlo, lwhi = math.log(W_lo_f), math.log(W_hi_f)
            n_log2 = n * math.log(2.0)
            log_lam_f = math.log(lam_hi.numerator) - math.log(lam_hi.denominator)

            def lag_ok_f(rho_f: float, bl_f: float) -> bool:
                if rho_f >= 1.0:
                    return False
                is_sh = rho_f < 0.5 / W_hi_f
                bf = 0.5 if is_sh else 0.0
                for r_C in range(max(0, r - e), min(r, k) + 1):
                    r_E = r - r_C
                    bc = min(
                        max(row["mu_f"] * rho_f * W_lo_f - k * lwlo, row["mu_f"] * rho_f * W_hi_f - k * lwhi)
                        + r_C * row["log_min"] + (k - r_C) * row["log_mout"]
                        for row in mu_cache.certs
                    )
                    if is_sh:
                        be = min(
                            max(
                                (max(row["mu_f"] * (W_lo_f - bf) - e * lwlo, row["mu_f"] * (W_hi_f - bf) - e * lwhi)
                                 + (r_E - 1) * row["log_min"] + (e - r_E) * row["log_mout"]) if r_E >= 1 else -1e18,
                                (-n_log2 + max(row["mu_f"] * (W_lo_f - bf) - e * lwlo, row["mu_f"] * (W_hi_f - bf) - e * lwhi)
                                 + r_E * row["log_min"] + (e - 1 - r_E) * row["log_mout"]) if r_E <= e - 1 else -1e18,
                            )
                            for row in mu_cache.certs_e
                        )
                    else:
                        be = min(
                            max(row["mu_f"] * W_lo_f - e * lwlo, row["mu_f"] * W_hi_f - e * lwhi)
                            + r_E * row["log_min"] + (e - r_E) * row["log_mout"]
                            for row in mu_cache.certs_e
                        )
                    if 0.5 * (bc + be + n * log_lam_f) >= bl_f - 0.04:
                        return False
                return True

            buckets: List[Dict[str, Any]] = []
            g_lo = 1
            ok_lad = True
            steps = 0
            while g_lo < g_top and steps < 28:
                steps += 1
                if g_lo == 1:
                    b_lo = B_lower
                    mc, kc, cc, dc = 0, 0, 0, 1
                else:
                    log_gl = log_nb + (k - 1) * math.log(g_lo)
                    b_lo_f = max(float(B_lower), log_gl - 0.02)
                    b_lo = round_down_clean(b_lo_f, 100)
                    if b_lo <= B_lower:
                        b_lo = B_lower
                    while float(b_lo) >= log_gl - 0.005:
                        b_lo -= Fraction(1, 100)
                    pddN_lo = (g_lo ** (k - 1)) * nb
                    mc, kc, cc, dc = synthesize_log_sub_lin_cert(pddN_lo, b_lo)

                bl_f = float(b_lo)
                # Size bucket [g_lo, best_dhi] in float first!
                if lag_ok_f(((g_top - 1) ** 2) * th2_f, bl_f):
                    best_dhi = g_top - 1
                elif not lag_ok_f((g_lo * g_lo) * th2_f, bl_f):
                    ok_lad = False
                    break
                else:
                    best_dhi = g_lo
                    step = 1
                    while g_lo + step < g_top:
                        cand_dhi = min(g_top - 1, g_lo + step)
                        if lag_ok_f((cand_dhi * cand_dhi) * th2_f, bl_f):
                            best_dhi = cand_dhi
                            if cand_dhi == g_top - 1:
                                break
                            step = max(step * 2, int(cand_dhi * 0.5))
                        else:
                            break
                # Exact synthesis with slight backoff if float was tight
                res_b = synthesize_stage2_lagrange_splits(mu_cache, n, k, r, W_lo, W_hi, (best_dhi * best_dhi) * th2, lam_hi, b_lo)
                while res_b is None and best_dhi > g_lo:
                    best_dhi = max(g_lo, (g_lo + best_dhi) // 2)
                    res_b = synthesize_stage2_lagrange_splits(mu_cache, n, k, r, W_lo, W_hi, (best_dhi * best_dhi) * th2, lam_hi, b_lo)
                if res_b is None:
                    ok_lad = False
                    break
                is_sharp, lag_bound, split_certs, u_cert = res_b
                buckets.append({
                    "dLo": g_lo, "dHi": best_dhi, "bLower": b_lo,
                    "m_c": mc, "k_c": kc, "c_c": cc, "d_c": dc,
                    "lagBound": lag_bound, "isSharp": is_sharp, "splitCerts": split_certs,
                    "lamHi": lam_hi, "uCert": u_cert,
                })
                g_lo = best_dhi + 1
            if ok_lad and g_lo >= g_top:
                if use_dmax_top:
                    top_pdd = None
                else:
                    pddN_top = (g_top ** (k - 1)) * nb
                    top_pdd = synthesize_log_sub_lin_cert(pddN_top, B0)
                w = {
                    "kind": "pddLadder", "M": M,
                    "row": {"gTop": g_top, "topPdd": top_pdd, "buckets": buckets},
                }
                return w
    return None


# ==============================================================================
# 6. Exact `CellRowHkz3` / `QuarticStageRow` & Multi-Stage Cell Chain Solver
# ==============================================================================


def _pav_geom_rho_f64(fs_in: Sequence[float], rho: float) -> List[float]:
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


def build_stage_row(
    n: int, r: int, d_cell: int, X: Fraction, Fs: Sequence[Fraction], mode: str,
    B_cap_override: Optional[Fraction] = None,
) -> Dict[str, Any]:
    """Synthesize a verified `QuarticStageRow` (`CellRowHkz3` + `B_stage`) using 7-candidate rho-swept PAV."""
    m = n - 1 - r
    assert len(Fs) == m
    fs_f = [float(x) for x in Fs]
    fs_cap_nat = [int(math.floor(x * HKZ3_SCALE)) for x in Fs]

    cands_f: List[List[float]] = [list(fs_f)]
    for rho in (1.0, 0.98, 0.95, 0.90, 0.85, 0.793, 0.72):
        g = _pav_geom_rho_f64(fs_f, rho)
        cands_f.append([min(fs_f[j], g[j]) for j in range(m)])

    best_FsNat: Optional[List[int]] = None
    best_PsNat: Optional[List[int]] = None
    best_plast = -1

    for cand in cands_f:
        fn_list = [min(fs_cap_nat[j], int(math.floor(cand[j] * HKZ3_SCALE))) for j in range(m)]
        # Ensure strict monotonicity by pulling down from right if any collision
        for j in range(m - 2, -1, -1):
            if fn_list[j] >= fn_list[j + 1]:
                fn_list[j] = fn_list[j + 1] - 1
        if fn_list[0] <= 0 or any(fn_list[j] <= fn_list[j - 1] for j in range(1, m)):
            continue
        if any(Fraction(fn_list[j], HKZ3_SCALE) > Fs[j] for j in range(m)):
            continue
        ps_list: List[int] = []
        ok_p = True
        for b in range(m):
            best_p: Optional[int] = None
            for a in range(b + 1):
                L = b - a + 1
                prev_p = 1 if a == 0 else ps_list[a - 1]
                prev_f = 0 if a == 0 else fn_list[a - 1]
                diff = fn_list[b] - prev_f
                if mode == "vor2D":
                    cand_p = (prev_p * (diff ** L)) // vor2d_cert16(L)
                else:
                    cand_p = (prev_p * (diff ** L) * HKZ3_CERT_DEN16[L - 1]) // HKZ3_CERT_NUM16[L - 1]
                if best_p is None or cand_p < best_p:
                    best_p = cand_p
            if best_p is None or best_p <= 0:
                ok_p = False
                break
            ps_list.append(best_p)
        if ok_p and ps_list[m - 1] > best_plast:
            best_plast = ps_list[m - 1]
            best_FsNat = fn_list
            best_PsNat = ps_list

    assert best_FsNat is not None and best_PsNat is not None and best_plast > 0
    FsNat, PsNat = best_FsNat, best_PsNat

    # Exact ratio = X / (4 * n^2 * P_last), matching `cellRatioHkz3` algebraically
    P_last = Fraction(PsNat[m - 1], HKZ3_SCALE ** m)
    ratio = X / (4 * n * n * P_last)
    log_ratio = math.log(ratio.numerator) - math.log(ratio.denominator)
    b_exact = 0.5 * n * log_ratio

    if B_cap_override is not None and b_exact < float(B_cap_override) - 1e-5:
        B_q = B_cap_override
    else:
        # Round up cleanly to 1/100 (or 1/1000 if tight)
        B_q = Fraction(int(math.ceil((b_exact + 0.002) * 100)), 100)
        if B_cap_override is not None and B_q > B_cap_override and b_exact < float(B_cap_override) - 1e-6:
            B_q = B_cap_override
    cert = synthesize_rat_log_cert(n, ratio, B_q)
    assert check_rat_log_cert_q(n, ratio, B_q, cert)
    return {
        "B_stage": B_q,
        "row": {
            "r": r, "m": m, "dCell": d_cell, "X": X,
            "Fs": list(Fs), "FsNat": FsNat, "PsNat": PsNat,
            "B'": B_q, "cert": cert,
        },
        "b_exact": b_exact,
        "p_last_nat": PsNat[m - 1],
    }


def fast_stage2_ok_float(
    mu_cache: LagrangeMuCache, n: int, k: int, r: int, j: int,
    W_lo_f: float, W_hi_f: float, fv: float, eta_sq_f: float,
    b0_f: float, b_lower_f: float, log_nb_k: float, log_lam: float,
    allow_ladder: bool = True, allow_lagrange: bool = True,
) -> bool:
    """Fast float mirror of `synthesize_stage2_witness_exact` for geometric `F_j` search."""
    gap = 1.0 / (k + 1) - 1.0 / (n + 1)
    gap2 = gap * gap
    if 0.5 * fv <= gap2 - 1e-12:
        return True
    # Exact qProdCapW at M=256 in float
    w_avg = max(0.0, min(0.5, (W_hi_f - 0.5) / max(1, j - 1))) if j >= 2 else 0.5
    if j == 1:
        qpc = 2.0
    else:
        t0 = w_avg ** 0.125
        t0 = (w_avg * (1.0 + t0)) ** 0.125
        mi = max(0, min(256, int(math.ceil(t0 * 256)) + 1))
        qpc = 2.0 * ((1.0 + mi / 256.0) ** (j - 1))
    th2 = qpc * ((fv / j) ** j) / eta_sq_f
    e = n - k
    has_dmax = e < len(SUBSET_DMAX_18)
    d_max = SUBSET_DMAX_18[e] if has_dmax else 0

    def q_of_w(w: float) -> float:
        if w <= 0.0:
            return 1.0
        if w >= 0.5:
            return 2.0
        t = (w * (1.0 + (w ** 0.125))) ** 0.125
        mi = max(0, min(256, int(math.ceil(t * 256)) + 1))
        return 1.0 + mi / 256.0

    def lag_ok(rho: float, bl: float) -> bool:
        if (not allow_lagrange) or rho >= 1.0:
            return False
        is_sharp = rho < 0.5 / W_hi_f
        lwlo, lwhi = math.log(W_lo_f), math.log(W_hi_f)
        rho_wlo = rho * W_lo_f
        rho_whi = rho * W_hi_f
        k_lwlo = k * lwlo
        k_lwhi = k * lwhi
        thresh = 2.0 * (bl - 0.012) - n * log_lam
        cflat = mu_cache.certs_flat
        for r_C in range(max(0, r - e), min(r, k) + 1):
            r_E = r - r_C
            be, _ = mu_cache.best_e(W_lo_f, W_hi_f, e, r_E, is_sharp)
            need_bc = thresh - be
            k_m_rC = k - r_C
            ok_c = False
            for mu_f, lmin, lmout in cflat:
                t1 = mu_f * rho_wlo - k_lwlo
                t2 = mu_f * rho_whi - k_lwhi
                vc = (t1 if t1 >= t2 else t2) + r_C * lmin + k_m_rC * lmout
                if vc < need_bc:
                    ok_c = True
                    break
            if not ok_c:
                return False
        return True

    if has_dmax:
        rho_d = (d_max * d_max) * th2
        if (1.0 - rho_d) * W_lo_f > 0.5 * e + 1e-6:
            return True
        if q_of_w(min(0.5, rho_d * W_hi_f)) * (0.25 * fv) <= gap2 - 1e-12:
            return True
        if lag_ok(rho_d, b_lower_f):
            return True

    if b0_f + 0.005 < log_nb_k:
        g_p = 2
    else:
        ea = (b0_f + 0.005 - log_nb_k) / (k - 1)
        if ea > 58.0:
            return False
        g_p = max(2, int(math.floor(math.exp(ea))) + 1)
    g_top = min(g_p, d_max + 1) if has_dmax else g_p
    rho_p = ((g_top - 1) ** 2) * th2
    if (1.0 - rho_p) * W_lo_f > 0.5 * e + 1e-6:
        return True
    if q_of_w(min(0.5, rho_p * W_hi_f)) * (0.25 * fv) <= gap2 - 1e-12:
        return True
    if lag_ok(rho_p, b_lower_f):
        return True
    if allow_lagrange and allow_ladder and 3 <= g_top <= 10 ** 6 and rho_p < 1.0:
        b_top_last = max(b_lower_f, log_nb_k + (k - 1) * math.log(g_top - 1) - 0.03)
        if not lag_ok(rho_p, b_top_last):
            return False
        g_lo = 1
        steps = 0
        while g_lo < g_top and steps < 28:
            steps += 1
            b_lo = b_lower_f if g_lo == 1 else max(b_lower_f, log_nb_k + (k - 1) * math.log(g_lo) - 0.03)
            if not lag_ok((g_lo * g_lo) * th2, b_lo):
                return False
            if lag_ok(rho_p, b_lo):
                return True
            step = 1
            best_g = g_lo + 1
            while g_lo + step < g_top:
                cand = min(g_top, g_lo + step)
                if lag_ok(((cand - 1) ** 2) * th2, b_lo):
                    best_g = cand
                    step = max(step * 2, int(cand * 0.5))
                else:
                    break
            g_lo = best_g
        return g_lo >= g_top
    return False


def solve_single_round_steps(
    mu_cache: LagrangeMuCache, mode: str, n: int, r: int, d_cell: int, sMax: int,
    X: Fraction, W_lo: Fraction, W_hi: Fraction,
    rpp_map: Dict[int, Tuple[int, Fraction]],  # j -> (rppIdx, 4*r_rad^2)
    init_stage: Dict[str, Any], b_prior_cur: Fraction, B_end: Fraction, B_lower: Fraction,
    N_Q: int, facs: Sequence[Tuple[int, int]], pdd_bonuses: Dict[int, int],
    allow_ladder: bool = True,
) -> Tuple[bool, List[Dict[str, Any]], float]:
    """Synthesize a minimal-split verified `List QuarticStageStepIgnition` from `init_stage` to `B_end`."""
    m = n - 1 - r
    if init_stage["B_stage"] <= B_end:
        return True, [], float(init_stage["B_stage"])

    W_lo_f, W_hi_f = float(W_lo), float(W_hi)
    b_end_f = float(B_end)
    log_x_div_4n2 = math.log(float(X) / (4.0 * n * n))
    log_nb = {k: math.log(N_Q * pdd_bonuses[k]) for k in range(2, n + 1)}
    fcap_q = [rpp_map[j][1] for j in range(1, m + 1)]
    for jIdx in range(m - 2, -1, -1):
        if fcap_q[jIdx] >= fcap_q[jIdx + 1]:
            fcap_q[jIdx] = max(Fraction(1, 1000000), fcap_q[jIdx + 1] - Fraction(1, 1000000))
    top_stage = build_stage_row(n, r, d_cell, X, fcap_q, mode, B_cap_override=B_end)
    if top_stage["B_stage"] > B_end:
        return False, [], top_stage["b_exact"]

    curr = init_stage
    steps: List[Dict[str, Any]] = []
    for _ in range(20):
        B0 = min(b_prior_cur, curr["B_stage"])
        b0_f = float(B0)
        b_lower_f = float(B_lower)
        p_prev_nat = curr["p_last_nat"]
        raw_lam = Fraction(d_cell * (HKZ3_SCALE ** m), p_prev_nat)
        log_lam = math.log(raw_lam.numerator) - math.log(raw_lam.denominator)

        f_prev_q = curr["row"]["Fs"]
        f_prev_f = [float(x) for x in f_prev_q]

        def ok_float_j(j: int, fv: float, allow_lag: bool) -> bool:
            eta_sq_f = float(eta_vor2d_q(j)) if mode == "vor2D" else 1.0
            k_max = (n - j - 1) if (sMax < j) else (n - j)
            for kk in range(2, k_max + 1):
                if not fast_stage2_ok_float(
                    mu_cache, n, kk, r, j, W_lo_f, W_hi_f, fv, eta_sq_f,
                    b0_f, b_lower_f, log_nb[kk], log_lam,
                    allow_ladder=allow_ladder, allow_lagrange=allow_lag,
                ):
                    return False
            return True

        def est_splits_j(j: int, fv: float) -> int:
            eta_sq_f = float(eta_vor2d_q(j)) if mode == "vor2D" else 1.0
            k_max = (n - j - 1) if (sMax < j) else (n - j)
            tot = 0
            for kk in range(2, k_max + 1):
                if not fast_stage2_ok_float(
                    mu_cache, n, kk, r, j, W_lo_f, W_hi_f, fv, eta_sq_f,
                    b0_f, b_lower_f, log_nb[kk], log_lam,
                    allow_ladder=False, allow_lagrange=False,
                ):
                    e_k = n - kk
                    tot += min(r, kk) + 1 - max(0, r - e_k)
            return tot

        def synth_j_up_to(j: int, target_f: float, allow_lag: bool) -> Tuple[Optional[Fraction], Optional[List[Tuple[int, Dict[str, Any]]]]]:
            jIdx = j - 1
            _, f_hi_q = rpp_map[j]
            k_max = (n - j - 1) if (sMax < j) else (n - j)

            def try_exact_at(fj_q: Fraction) -> Optional[List[Tuple[int, Dict[str, Any]]]]:
                s2_list: List[Tuple[int, Dict[str, Any]]] = []
                for kk in range(2, k_max + 1):
                    if check_t3w_fj_closed_q(n, kk, fj_q):
                        continue
                    w = synthesize_stage2_witness_exact(
                        mu_cache, mode, n, kk, r, m, j, d_cell, sMax, p_prev_nat,
                        W_lo, W_hi, fj_q, B0, B_lower, N_Q, facs, pdd_bonuses,
                        allow_ladder=allow_ladder,
                    )
                    if w is None:
                        return None
                    if (not allow_lag) and w["kind"] in ("dmax", "pdd", "pddLadder"):
                        return None
                    s2_list.append((kk, w))
                return s2_list

            f_hi_f = float(f_hi_q)
            if target_f >= f_hi_f * 0.9995:
                f_hi_clean = min(f_hi_q, Fraction(j, 1) * round_down_dyadic(f_hi_f / j, sig_bits=11))
                if f_hi_clean <= f_prev_q[jIdx]:
                    f_hi_clean = f_hi_q
                if f_hi_clean > f_prev_q[jIdx]:
                    s2 = try_exact_at(f_hi_clean)
                    if s2 is not None:
                        return f_hi_clean, s2
                if f_hi_clean < f_hi_q and f_hi_q > f_prev_q[jIdx]:
                    s2 = try_exact_at(f_hi_q)
                    if s2 is not None:
                        return f_hi_q, s2
            for shrink in (1.0, 0.995, 0.985, 0.97, 0.94, 0.90):
                cand_f = target_f * shrink
                if cand_f <= f_prev_f[jIdx] * 1.0005:
                    break
                cand_q = min(f_hi_q, Fraction(j, 1) * round_down_dyadic(cand_f / j, sig_bits=10))
                if cand_q <= f_prev_q[jIdx]:
                    continue
                s2 = try_exact_at(cand_q)
                if s2 is not None:
                    return cand_q, s2
            return None, None

        # Phase A: compute float max zero-Lagrange `f_nl_f` and max full `f_all_f` for every j = 1..m
        f_nl_f = list(f_prev_f)
        f_all_f = list(f_prev_f)
        for j in range(1, m + 1):
            jIdx = j - 1
            f_hi_f = float(rpp_map[j][1])
            if f_prev_f[jIdx] >= f_hi_f - 1e-12:
                continue
            # Zero-Lagrange ceiling
            if ok_float_j(j, f_hi_f, False):
                f_nl_f[jIdx] = f_hi_f
                f_all_f[jIdx] = f_hi_f
                continue
            lf, hf = f_prev_f[jIdx], f_hi_f
            for _ in range(14):
                mid = math.sqrt(lf * hf) if lf > 0.0 else 0.5 * (lf + hf)
                if ok_float_j(j, mid, False):
                    lf = mid
                else:
                    hf = mid
            if lf > f_prev_f[jIdx] * 1.001:
                f_nl_f[jIdx] = lf
            # Full Lagrange ceiling
            if ok_float_j(j, f_hi_f, True):
                f_all_f[jIdx] = f_hi_f
            else:
                lf2, hf2 = f_nl_f[jIdx], f_hi_f
                for _ in range(14):
                    mid = math.sqrt(lf2 * hf2) if lf2 > 0.0 else 0.5 * (lf2 + hf2)
                    if ok_float_j(j, mid, True):
                        lf2 = mid
                    else:
                        hf2 = mid
                if lf2 > f_prev_f[jIdx] * 1.001:
                    f_all_f[jIdx] = lf2

        b_nl = 0.5 * n * (log_x_div_4n2 - _eval_log_plast_float(f_nl_f, mode))
        b_all = 0.5 * n * (log_x_div_4n2 - _eval_log_plast_float(f_all_f, mode))
        b_cur_f = float(curr["B_stage"])

        # Phase B: pick minimal-split advance targets for this step!
        # Mode 1: pure zero-Lagrange step if it closes B_end OR drops B hugely (>= 35 nats or within 10 nats of full)
        use_nolag_only = (
            b_nl <= b_end_f - 0.015
            or (b_all > b_end_f - 0.015 and b_cur_f - b_nl >= 35.0 and b_nl <= b_all + 25.0)
            or (b_all > b_end_f - 0.015 and b_cur_f - b_nl >= 15.0 and b_nl <= b_all + 6.0)
        )
        selected_targets: Dict[int, Tuple[float, bool]] = {}  # j -> (target_f, allow_lag)

        if use_nolag_only:
            for j in range(1, m + 1):
                jIdx = j - 1
                if f_nl_f[jIdx] > f_prev_f[jIdx] * 1.001:
                    selected_targets[j] = (f_nl_f[jIdx], False)
        elif b_all <= b_end_f + 0.08:
            # Closing step! Start from zero-Lagrange advances, then greedily add minimum-split j's until B <= B_end - 0.015!
            f_pick = list(f_prev_f)
            for j in range(1, m + 1):
                jIdx = j - 1
                if f_nl_f[jIdx] > f_prev_f[jIdx] * 1.001:
                    f_pick[jIdx] = f_nl_f[jIdx]
                    selected_targets[j] = (f_nl_f[jIdx], False)
            cur_lp = _eval_log_plast_float(f_pick, mode)
            cur_b = 0.5 * n * (log_x_div_4n2 - cur_lp)
            rem_js = [j for j in range(1, m + 1) if f_all_f[j - 1] > f_pick[j - 1] * 1.001]
            sp_est = {j: max(1, est_splits_j(j, f_all_f[j - 1])) for j in rem_js}
            while cur_b > b_end_f - 0.015 and rem_js:
                # First check if any single j closes immediately (pick cheapest!)
                closers: List[Tuple[int, int]] = []
                best_j = rem_js[0]
                best_score = -1.0
                for j in rem_js:
                    trial = list(f_pick)
                    trial[j - 1] = f_all_f[j - 1]
                    tlp = _eval_log_plast_float(trial, mode)
                    tb = 0.5 * n * (log_x_div_4n2 - tlp)
                    if tb <= b_end_f - 0.015:
                        closers.append((sp_est[j], j))
                    gain = max(0.0, tlp - cur_lp)
                    score = gain / sp_est[j]
                    if score > best_score:
                        best_score = score
                        best_j = j
                pick_j = min(closers)[1] if closers else best_j
                f_pick[pick_j - 1] = f_all_f[pick_j - 1]
                selected_targets[pick_j] = (f_all_f[pick_j - 1], True)
                rem_js.remove(pick_j)
                cur_lp = _eval_log_plast_float(f_pick, mode)
                cur_b = 0.5 * n * (log_x_div_4n2 - cur_lp)
        else:
            # Intermediate Lagrange bootstrap step: take all zero-Lagrange moves + meaningful (>4%) Lagrange moves
            for j in range(1, m + 1):
                jIdx = j - 1
                if f_all_f[jIdx] <= f_prev_f[jIdx] * 1.001:
                    continue
                if f_nl_f[jIdx] >= f_all_f[jIdx] * 0.999:
                    selected_targets[j] = (f_nl_f[jIdx], False)
                elif f_all_f[jIdx] > max(f_prev_f[jIdx], f_nl_f[jIdx]) * 1.04:
                    selected_targets[j] = (f_all_f[jIdx], True)
                elif f_nl_f[jIdx] > f_prev_f[jIdx] * 1.001:
                    selected_targets[j] = (f_nl_f[jIdx], False)
            if not selected_targets:
                for j in range(1, m + 1):
                    if f_all_f[j - 1] > f_prev_f[j - 1] * 1.001:
                        selected_targets[j] = (f_all_f[j - 1], True)

        # Phase C: synthesize exact verified witnesses for selected j's
        f_next_q = list(f_prev_q)
        advances_by_j: Dict[int, Dict[str, Any]] = {}
        for j in sorted(selected_targets):
            targ_f, allow_lag = selected_targets[j]
            cq, cs2 = synth_j_up_to(j, targ_f, allow_lag)
            if cq is not None and cs2 is not None:
                f_next_q[j - 1] = cq
                advances_by_j[j] = {"jIdx": j - 1, "rppIdx": rpp_map[j][0], "s2Certs": cs2}

        # If closing step fell just shy of B_end due to rational rounding, top up remaining j's greedily!
        if b_all <= b_end_f + 0.08 and advances_by_j:
            tmp_stage = build_stage_row(n, r, d_cell, X, f_next_q, mode, B_cap_override=B_end)
            if tmp_stage["B_stage"] > B_end:
                extra_js = [
                    j for j in range(1, m + 1)
                    if f_all_f[j - 1] > float(f_next_q[j - 1]) * 1.0005
                ]
                extra_js.sort(key=lambda j: est_splits_j(j, f_all_f[j - 1]))
                for j in extra_js:
                    cq, cs2 = synth_j_up_to(j, f_all_f[j - 1], True)
                    if cq is not None and cs2 is not None:
                        f_next_q[j - 1] = cq
                        advances_by_j[j] = {"jIdx": j - 1, "rppIdx": rpp_map[j][0], "s2Certs": cs2}
                        tmp_stage = build_stage_row(n, r, d_cell, X, f_next_q, mode, B_cap_override=B_end)
                        if tmp_stage["B_stage"] <= B_end:
                            break

        if not advances_by_j:
            return False, steps, curr["b_exact"]

        advances = [advances_by_j[j] for j in sorted(advances_by_j)]
        next_stage = build_stage_row(n, r, d_cell, X, f_next_q, mode, B_cap_override=B_end)
        steps.append({"next": next_stage, "advances": advances})
        curr = next_stage
        if curr["B_stage"] <= B_end:
            return True, steps, float(curr["B_stage"])
    return False, steps, curr["b_exact"]


def _eval_log_plast_float(fs_f: Sequence[float], mode: str) -> float:
    m = len(fs_f)
    cands: List[List[float]] = [list(fs_f)]
    for rho in (1.0, 0.98, 0.95, 0.90, 0.85, 0.793, 0.72):
        g = _pav_geom_rho_f64(fs_f, rho)
        cands.append([min(fs_f[j], g[j]) for j in range(m)])
    best_lp = -1e18
    for cand in cands:
        if cand[0] <= 1e-15 or any(cand[j] <= cand[j - 1] + 1e-15 for j in range(1, m)):
            continue
        lp = [0.0] * m
        for b in range(m):
            best_b = 1e18
            for a in range(b + 1):
                L = b - a + 1
                prev_lp = 0.0 if a == 0 else lp[a - 1]
                prev_f = 0.0 if a == 0 else cand[a - 1]
                c_val = float(vor2d_cert16(L)) if mode == "vor2D" else (HKZ3_CERT_NUM16[L - 1] / HKZ3_CERT_DEN16[L - 1])
                v = prev_lp + L * math.log(cand[b] - prev_f) - math.log(c_val)
                if v < best_b:
                    best_b = v
            lp[b] = best_b
        if lp[m - 1] > best_lp:
            best_lp = lp[m - 1]
    return best_lp


def _probe_round_float(
    mu_cache: LagrangeMuCache, mode: str, n: int, r: int, d_cell: int, sMax: int,
    log_x_div_4n2: float, W_lo_f: float, W_hi_f: float,
    f0_f: Sequence[float], fcap_f: Sequence[float],
    b_prior_f: float, b_end_f: float, b_lower_f: float,
    log_nb: Dict[int, float], allow_ladder: bool = True,
) -> Tuple[bool, float]:
    m = n - 1 - r
    f_cur = list(f0_f)
    lp = _eval_log_plast_float(f_cur, mode)
    b_cur = 0.5 * n * (log_x_div_4n2 - lp)
    if b_cur <= b_end_f:
        return True, b_cur
    log_d = math.log(d_cell)
    for _ in range(18):
        b0_f = min(b_prior_f, b_cur)
        log_lam = log_d - lp
        f_nxt = list(f_cur)
        moved = False
        for j in range(1, m + 1):
            jIdx = j - 1
            if f_cur[jIdx] >= fcap_f[jIdx] - 1e-12:
                continue
            eta_sq_f = float(eta_vor2d_q(j)) if mode == "vor2D" else 1.0
            k_max = (n - j - 1) if (sMax < j) else (n - j)

            def ok_at(fv: float) -> bool:
                for kk in range(2, k_max + 1):
                    if not fast_stage2_ok_float(mu_cache, n, kk, r, j, W_lo_f, W_hi_f, fv, eta_sq_f, b0_f, b_lower_f, log_nb[kk], log_lam, allow_ladder=allow_ladder):
                        return False
                return True

            if ok_at(fcap_f[jIdx]):
                f_nxt[jIdx] = fcap_f[jIdx]
                moved = True
            else:
                lf, hf = f_cur[jIdx], fcap_f[jIdx]
                best = lf
                for _ in range(10):
                    mid = math.sqrt(lf * hf) if lf > 0.0 else 0.5 * (lf + hf)
                    if ok_at(mid):
                        best = mid
                        lf = mid
                    else:
                        hf = mid
                if best > f_cur[jIdx] * 1.002:
                    f_nxt[jIdx] = best
                    moved = True
        if not moved:
            break
        f_cur = f_nxt
        lp = _eval_log_plast_float(f_cur, mode)
        b_cur = 0.5 * n * (log_x_div_4n2 - lp)
        if b_cur <= b_end_f:
            return True, b_cur
    return (b_cur <= b_end_f), b_cur


def solve_cell_chain_ignition(
    mu_cache: LagrangeMuCache, n: int, r: int, sMax: int, d_cell: int,
    hw_idx: int, H_val: Fraction, W_lo: Fraction, W_hi: Fraction,
    rpp_map: Dict[int, Tuple[int, Fraction]],
    b_prior_glob: Optional[Fraction], B_scen: Fraction, B_lower: Fraction,
    N_Q: int, facs: Sequence[Tuple[int, int]], pdd_bonuses: Dict[int, int],
) -> Dict[str, Any]:
    """Synthesize a 100%-verified `QuarticCellChainIgnitionCert` for `(r, sMax, d_cell)`."""
    m = n - 1 - r
    req_X = Fraction(4 * n * n * d_cell, 1) / H_val
    if req_X >= 10000:
        X = Fraction(int(math.ceil(req_X)), 1)
    else:
        X = Fraction(int(math.ceil(req_X * 100)), 100)
    assert 4 * n * n * d_cell <= X * H_val

    f0_q: List[Fraction] = []
    for j in range(1, m + 1):
        f_lim = Fraction(20, 27) * flag_fdelta_zero_q(n, j)
        f_cap = rpp_map[j][1]
        fq = min(f_cap, f_lim)
        fq_clean = min(fq, round_down_dyadic(float(fq), sig_bits=12))
        f0_q.append(fq_clean if fq_clean > 0 else fq)
    for jIdx in range(m - 2, -1, -1):
        if f0_q[jIdx] >= f0_q[jIdx + 1]:
            f0_q[jIdx] = max(Fraction(1, 10000000), f0_q[jIdx + 1] - Fraction(1, 1000000))

    f0_f = [float(x) for x in f0_q]
    fcap_f = [float(rpp_map[j][1]) for j in range(1, m + 1)]
    W_lo_f, W_hi_f = float(W_lo), float(W_hi)
    log_x_div_4n2 = math.log(float(X) / (4.0 * n * n))
    log_nb = {k: math.log(N_Q * pdd_bonuses[k]) for k in range(2, n + 1)}

    fcap_q = [rpp_map[j][1] for j in range(1, m + 1)]
    for jIdx in range(m - 2, -1, -1):
        if fcap_q[jIdx] >= fcap_q[jIdx + 1]:
            fcap_q[jIdx] = max(Fraction(1, 1000000), fcap_q[jIdx + 1] - Fraction(1, 1000000))

    for mode in ("vor2D", "hkz3"):
        top_check = build_stage_row(n, r, d_cell, X, fcap_q, mode, B_cap_override=B_scen)
        if top_check["B_stage"] > B_scen:
            continue
        init_stage = build_stage_row(n, r, d_cell, X, f0_q, mode, B_cap_override=B_scen)
        b_prior_cur = init_stage["B_stage"] if b_prior_glob is None else min(b_prior_glob, init_stage["B_stage"])

        # Strictly zero-pddLadder (fast + compact + small cells for Lean decide +kernel!).
        # Per-cell B_mid ladder only if a coarse warmup cell needs 1-2 gentle steps.
        for try_lad in (False,):
            ok_direct_f, _ = _probe_round_float(
                mu_cache, mode, n, r, d_cell, sMax, log_x_div_4n2, W_lo_f, W_hi_f,
                f0_f, fcap_f, float(b_prior_cur), float(B_scen), float(B_lower), log_nb,
                allow_ladder=try_lad,
            )
            if ok_direct_f:
                ok, final_steps, _ = solve_single_round_steps(
                    mu_cache, mode, n, r, d_cell, sMax, X, W_lo, W_hi, rpp_map,
                    init_stage, b_prior_cur, B_scen, B_lower, N_Q, facs, pdd_bonuses,
                    allow_ladder=try_lad,
                )
                if ok:
                    return {
                        "mode": mode, "r": r, "a": n - sMax, "dCell": d_cell, "sMax": sMax,
                        "hwIdx": hw_idx, "initStage": init_stage, "rounds": [], "steps": final_steps,
                    }

            per_rounds: List[Dict[str, Any]] = []
            bp = b_prior_cur
            closed = False
            for _ in range(12):
                ok_ff, _ = _probe_round_float(
                    mu_cache, mode, n, r, d_cell, sMax, log_x_div_4n2, W_lo_f, W_hi_f,
                    f0_f, fcap_f, float(bp), float(B_scen), float(B_lower), log_nb,
                    allow_ladder=try_lad,
                )
                if ok_ff:
                    ok_f, st_f, _ = solve_single_round_steps(
                        mu_cache, mode, n, r, d_cell, sMax, X, W_lo, W_hi, rpp_map,
                        init_stage, bp, B_scen, B_lower, N_Q, facs, pdd_bonuses,
                        allow_ladder=try_lad,
                    )
                    if ok_f:
                        final_steps = st_f
                        closed = True
                        break
                hi_try_f = math.floor(float(bp) - 1.0)
                if hi_try_f <= float(B_scen):
                    break
                ok_hi_f, b_hi_ach = _probe_round_float(
                    mu_cache, mode, n, r, d_cell, sMax, log_x_div_4n2, W_lo_f, W_hi_f,
                    f0_f, fcap_f, float(bp), hi_try_f, hi_try_f, log_nb,
                    allow_ladder=try_lad,
                )
                if not ok_hi_f:
                    break
                lo_i = int(math.ceil(float(B_scen)))
                hi_i = min(int(hi_try_f), max(lo_i, int(math.ceil(b_hi_ach + 1.0))))
                best_i = int(hi_try_f)
                for _ in range(7):
                    if hi_i <= lo_i:
                        break
                    mid_i = (lo_i + hi_i) // 2
                    ok_mf, _ = _probe_round_float(
                        mu_cache, mode, n, r, d_cell, sMax, log_x_div_4n2, W_lo_f, W_hi_f,
                        f0_f, fcap_f, float(bp), float(mid_i), float(mid_i), log_nb,
                        allow_ladder=try_lad,
                    )
                    if ok_mf:
                        best_i = mid_i
                        hi_i = mid_i
                    else:
                        lo_i = mid_i + 1
                synthed = False
                for pad in (0, 2, 5, 10):
                    cand_i = min(int(hi_try_f), best_i + pad)
                    if cand_i >= float(bp) - 0.5:
                        continue
                    cand_q = Fraction(cand_i, 1)
                    ok_e, st_e, _ = solve_single_round_steps(
                        mu_cache, mode, n, r, d_cell, sMax, X, W_lo, W_hi, rpp_map,
                        init_stage, bp, cand_q, cand_q, N_Q, facs, pdd_bonuses,
                        allow_ladder=try_lad,
                    )
                    if ok_e:
                        per_rounds.append({"B_mid": cand_q, "steps": st_e})
                        bp = min(bp, cand_q)
                        synthed = True
                        break
                if not synthed:
                    break
            if closed:
                return {
                    "mode": mode, "r": r, "a": n - sMax, "dCell": d_cell, "sMax": sMax,
                    "hwIdx": hw_idx, "initStage": init_stage, "rounds": per_rounds, "steps": final_steps,
                }
    raise RuntimeError(f"Failed to close cell r={r} sMax={sMax} d={d_cell} on W=[{W_lo},{W_hi}] B_scen={B_scen}")


def check_cell_chain_ignition_exact(
    mu_cache: LagrangeMuCache, n: int, W_lo: Fraction, W_hi: Fraction,
    b_prior_glob: Optional[Fraction], B_scen: Fraction, B_lower: Fraction,
    N_Q: int, facs: Sequence[Tuple[int, int]],
    hw_table: Sequence[Dict[str, Any]], rpp_table: Sequence[Dict[str, Any]],
    c: Dict[str, Any],
) -> bool:
    """100% exact mirror of `QuarticIgnitionBridge.checkQuarticCellChainIgnition`."""
    r = c["r"]
    m = n - 1 - r
    if c["hwIdx"] >= len(hw_table):
        return False
    hw = hw_table[c["hwIdx"]]
    init_row = c["initStage"]["row"]
    if not (
        1 <= r <= n - 2 and 0 < m <= 16 and m + r == n - 1
        and hw["r"] == r and init_row["r"] == r and init_row["m"] == m
        and init_row["X"] > 0
        and 4 * n * n * c["dCell"] <= init_row["X"] * hw["H_val"]
    ):
        return False
    # Check Stage-0 Fs <= (20/27) * flagFdelta(n, j, 0)
    for jIdx in range(m):
        if init_row["Fs"][jIdx] > Fraction(20, 27) * flag_fdelta_zero_q(n, jIdx + 1):
            return False

    def check_steps(b_p: Fraction, b_end: Fraction, b_low: Fraction, curr: Dict[str, Any], st_list: Sequence[Dict[str, Any]]) -> bool:
        for st in st_list:
            nxt = st["next"]
            if not (nxt["row"]["r"] == r and nxt["row"]["m"] == m and nxt["row"]["X"] == init_row["X"]):
                return False
            B0 = min(b_p, curr["B_stage"])
            p_prev = curr["row"]["PsNat"][m - 1]
            adv_map = {a["jIdx"]: a for a in st["advances"]}
            for jIdx in range(m):
                f_prev = curr["row"]["Fs"][jIdx]
                f_next = nxt["row"]["Fs"][jIdx]
                if f_next <= f_prev:
                    continue
                if jIdx not in adv_map:
                    return False
                adv = adv_map[jIdx]
                j = jIdx + 1
                if adv["rppIdx"] >= len(rpp_table):
                    return False
                rpp = rpp_table[adv["rppIdx"]]
                if not (rpp["j"] == j and c["sMax"] <= rpp["sMax"] and 0 <= f_next <= 4 * (rpp["r_rad"] ** 2)):
                    return False
                k_max = (n - j - 1) if c["sMax"] < j else (n - j)
                s2_map = {k: w for k, w in adv["s2Certs"]}
                for kk in range(2, k_max + 1):
                    if check_t3w_fj_closed_q(n, kk, f_next):
                        continue
                    if kk not in s2_map:
                        return False
                    if not check_stage2_witness_ignition(
                        mu_cache, c["mode"], n, kk, r, m, j, c["dCell"], c["sMax"], p_prev,
                        W_lo, W_hi, f_next, B0, b_low, N_Q, facs, s2_map[kk],
                    ):
                        return False
            curr = nxt
        return curr["B_stage"] <= b_end

    bp = c["initStage"]["B_stage"] if b_prior_glob is None else min(b_prior_glob, c["initStage"]["B_stage"])
    for rd in c["rounds"]:
        if not check_steps(bp, rd["B_mid"], rd["B_mid"], c["initStage"], rd["steps"]):
            return False
        bp = min(bp, rd["B_mid"])
    return check_steps(bp, B_scen, B_lower, c["initStage"], c["steps"])


# ==============================================================================
# 7. Per-Interval Synthesizer (Greedy Same-Rank Cell Merging + Parallel Worker)
# ==============================================================================


def greedy_merge_cells_for_interval(
    n: int, base_dcells: Sequence[Tuple[int, int, int]],
    hw_by_r: Dict[int, Fraction], rpp_f_by_js: Dict[Tuple[int, int], float],
    B_target_f: float,
) -> List[Tuple[int, int, int]]:
    """Merge same-rank cells `(s1, d1), (s2, d2) -> (max(s1,s2), max(d1,d2))` when Stage-1 slack is >= 0.25."""
    by_r: Dict[int, List[Tuple[int, int]]] = {}
    for r, s, d in base_dcells:
        by_r.setdefault(r, []).append((s, d))

    def eval_s1_box(r: int, s_max: int, d_max: int) -> float:
        m = n - 1 - r
        Fs = [rpp_f_by_js[(j, min(j - 1, s_max))] for j in range(1, m + 1)]
        lp = _eval_log_plast_float(Fs, "vor2D")
        if lp <= -1e17:
            return 9999.0
        return 0.5 * n * (math.log(d_max) - math.log(float(hw_by_r[r])) - lp)

    out: List[Tuple[int, int, int]] = []
    slack = 0.14
    for r in sorted(by_r):
        items = sorted(by_r[r])  # sorted by sMax ascending
        # Check full-rank collapse first
        s_all = max(x[0] for x in items)
        d_all = max(x[1] for x in items)
        if eval_s1_box(r, s_all, d_all) <= B_target_f - slack:
            out.append((r, s_all, d_all))
            continue
        # Otherwise greedily merge adjacent groups
        cur_s, cur_d = items[0]
        for s_nxt, d_nxt in items[1:]:
            ms, md = max(cur_s, s_nxt), max(cur_d, d_nxt)
            if eval_s1_box(r, ms, md) <= B_target_f - slack:
                cur_s, cur_d = ms, md
            else:
                out.append((r, cur_s, cur_d))
                cur_s, cur_d = s_nxt, d_nxt
        out.append((r, cur_s, cur_d))
    return out


# Global worker state initialized lazily inside subprocesses
_WORKER_STATE: Dict[str, Any] = {}


def _get_worker_state() -> Dict[str, Any]:
    if not _WORKER_STATE:
        pos_tab, neg_tab = build_calc_table_18()
        mu_cache = LagrangeMuCache(N_DIM)
        cap = build_cap18_table()
        dcells = pareto_dedup_cells(cap)
        pdd_bonuses = {k: pdd_bonus_list(FACS_18_BASE, k) for k in range(2, N_DIM + 1)}
        _WORKER_STATE.update({
            "pos_tab": pos_tab,
            "neg_tab": neg_tab,
            "mu_cache": mu_cache,
            "cap": cap,
            "dcells": dcells,
            "pdd_bonuses": pdd_bonuses,
        })
    return _WORKER_STATE


def synthesize_interval_worker(args: Tuple[int, Fraction, Fraction, Optional[Fraction], Fraction, Fraction, int]) -> Dict[str, Any]:
    idx, W_lo, W_hi, b_prior_glob, B_scen, B_lower, N_Q = args
    t0 = time.time()
    st = _get_worker_state()
    pos_tab, neg_tab = st["pos_tab"], st["neg_tab"]
    mu_cache: LagrangeMuCache = st["mu_cache"]
    cap: Dict[Tuple[int, int], int] = st["cap"]
    dcells: List[Tuple[int, int, int]] = st["dcells"]
    pdd_bonuses: Dict[int, int] = st["pdd_bonuses"]

    ranks = list(range(5, R_HI + 1))
    hw_table: List[Dict[str, Any]] = []
    hw_idx_by_r: Dict[int, int] = {}
    hw_by_r: Dict[int, Fraction] = {}
    for r in ranks:
        ent = synthesize_best_hw_entry(N_DIM, r, W_lo, W_hi, pos_tab, neg_tab)
        hw_idx_by_r[r] = len(hw_table)
        hw_by_r[r] = ent["H_val"]
        hw_table.append(ent)

    # Compute raw .tang r_max for all (j, s)
    max_j = N_DIM - 1 - 5  # 12
    r_raw_js: Dict[Tuple[int, int], float] = {}
    for j in range(1, max_j + 1):
        r0 = compute_rpp_max_r_for_js(N_DIM, j, 0, W_lo, W_hi)
        r_raw_js[(j, 0)] = r0
        cur_min = r0
        for s in range(1, j):
            rs = compute_rpp_max_r_for_js(N_DIM, j, s, W_lo, W_hi)
            cur_min = min(cur_min, rs)
            r_raw_js[(j, s)] = cur_min

    # Decide merged cells for this interval
    rpp_f_by_js = {(j, s): 4.0 * (r_raw_js[(j, s)] ** 2) for (j, s) in r_raw_js}
    merged_cells = greedy_merge_cells_for_interval(N_DIM, dcells, hw_by_r, rpp_f_by_js, float(B_scen))
    # Ensure overflow cell (12, 5, 17^12) is covered
    over_spec = (R_HI, N_DIM - 1 - R_HI, max_odd_le(N_DIM) ** R_HI)

    # Collect required (j, sCap) pairs across merged_cells + over_spec
    need_s_by_j: Dict[int, set] = {j: set() for j in range(1, max_j + 1)}
    for r, sMax, _ in list(merged_cells) + [over_spec]:
        m = N_DIM - 1 - r
        for j in range(1, m + 1):
            need_s_by_j[j].add(min(j - 1, sMax))

    # Synthesize deduplicated rppTable: if adjacent sCaps have identical r_rad (within 1e-4), merge to larger sMax!
    rpp_table: List[Dict[str, Any]] = []
    rpp_lookup: Dict[Tuple[int, int], Tuple[int, Fraction]] = {}  # (j, sCap) -> (rppIdx, 4*r_rad^2)
    for j in range(1, max_j + 1):
        s_sorted = sorted(need_s_by_j[j], reverse=True)
        # Group sCaps with nearly identical r_raw_js
        groups: List[Tuple[int, List[int], float]] = []
        for sc in s_sorted:
            rv = r_raw_js[(j, sc)]
            if groups and abs(rv - groups[-1][2]) <= 1e-4 * max(rv, 1e-6):
                groups[-1][1].append(sc)
            else:
                groups.append((sc, [sc], rv))
        for s_rep, sc_list, rv in groups:
            # Use sMax = N_DIM when s_rep == j - 1 so any larger sMax satisfies `sMax <= rpp.sMax`
            sMax_store = N_DIM if s_rep == j - 1 else s_rep
            ent = synthesize_rpp_tang_entry(N_DIM, j, sMax_store, W_lo, W_hi, rv)
            rpp_idx = len(rpp_table)
            rpp_table.append(ent)
            f_cap_q = 4 * (ent["r_rad"] ** 2)
            for sc in sc_list:
                rpp_lookup[(j, sc)] = (rpp_idx, f_cap_q)

    # Solve every merged cell (if a merged cell fails Stage-2, fall back to unmerged cells for that rank!)
    cell_certs: List[Dict[str, Any]] = []
    by_r_orig: Dict[int, List[Tuple[int, int, int]]] = {}
    for c in dcells:
        by_r_orig.setdefault(c[0], []).append(c)

    def make_rpp_map(r: int, sMax: int) -> Dict[int, Tuple[int, Fraction]]:
        m = N_DIM - 1 - r
        mp: Dict[int, Tuple[int, Fraction]] = {}
        for j in range(1, m + 1):
            sc = min(j - 1, sMax)
            if (j, sc) not in rpp_lookup:
                # Lazily add missing rpp entry if unmerged fallback needed a new sCap
                sMax_store = N_DIM if sc == j - 1 else sc
                ent = synthesize_rpp_tang_entry(N_DIM, j, sMax_store, W_lo, W_hi, r_raw_js[(j, sc)])
                rpp_idx = len(rpp_table)
                rpp_table.append(ent)
                rpp_lookup[(j, sc)] = (rpp_idx, 4 * (ent["r_rad"] ** 2))
            mp[j] = rpp_lookup[(j, sc)]
        return mp

    # Group merged_cells by rank so fallback can replace just one rank cleanly
    merged_by_r: Dict[int, List[Tuple[int, int, int]]] = {}
    for c in merged_cells:
        merged_by_r.setdefault(c[0], []).append(c)

    for r in sorted(merged_by_r):
        rank_certs: List[Dict[str, Any]] = []
        ok_rank = True
        for _, sMax, d_cell in merged_by_r[r]:
            try:
                cc = solve_cell_chain_ignition(
                    mu_cache, N_DIM, r, sMax, d_cell, hw_idx_by_r[r], hw_by_r[r],
                    W_lo, W_hi, make_rpp_map(r, sMax), b_prior_glob, B_scen, B_lower,
                    N_Q, FACS_18_BASE, pdd_bonuses,
                )
                rank_certs.append(cc)
            except RuntimeError:
                ok_rank = False
                break
        if not ok_rank:
            rank_certs = []
            for _, sMax, d_cell in by_r_orig[r]:
                cc = solve_cell_chain_ignition(
                    mu_cache, N_DIM, r, sMax, d_cell, hw_idx_by_r[r], hw_by_r[r],
                    W_lo, W_hi, make_rpp_map(r, sMax), b_prior_glob, B_scen, B_lower,
                    N_Q, FACS_18_BASE, pdd_bonuses,
                )
                rank_certs.append(cc)
        cell_certs.extend(rank_certs)

    # Overflow cell (reuse matching r=12 cert if identical, else solve fresh)
    over_cert = None
    for cc in cell_certs:
        if cc["r"] == over_spec[0] and cc["sMax"] >= over_spec[1] and cc["dCell"] >= over_spec[2]:
            over_cert = cc
            break
    if over_cert is None:
        over_cert = solve_cell_chain_ignition(
            mu_cache, N_DIM, over_spec[0], over_spec[1], over_spec[2],
            hw_idx_by_r[over_spec[0]], hw_by_r[over_spec[0]],
            W_lo, W_hi, make_rpp_map(over_spec[0], over_spec[1]),
            b_prior_glob, B_scen, B_lower, N_Q, FACS_18_BASE, pdd_bonuses,
        )

    # Full exact self-verification of the entire WIntervalChainIgnition!
    for hw in hw_table:
        assert check_hw_entry_ignition(N_DIM, W_lo, W_hi, hw)
    for rpp in rpp_table:
        assert check_rpp_tang_entry(N_DIM, W_lo, W_hi, rpp)
    # CapCover exact mirror
    for (r, a), d in cap.items():
        if d == 0:
            continue
        assert any(cc["r"] == r and d <= cc["dCell"] and (N_DIM - a) <= cc["sMax"] for cc in cell_certs), (
            f"CapCover miss at ({r},{a},d={d})"
        )
    assert over_cert["r"] == R_HI and (max_odd_le(N_DIM) ** R_HI) <= over_cert["dCell"] and (N_DIM - 1 - R_HI) <= over_cert["sMax"]
    for cc in cell_certs:
        assert check_cell_chain_ignition_exact(mu_cache, N_DIM, W_lo, W_hi, b_prior_glob, B_scen, B_lower, N_Q, FACS_18_BASE, hw_table, rpp_table, cc)
    assert check_cell_chain_ignition_exact(mu_cache, N_DIM, W_lo, W_hi, b_prior_glob, B_scen, B_lower, N_Q, FACS_18_BASE, hw_table, rpp_table, over_cert)

    n_hkz = sum(1 for cc in cell_certs if cc["mode"] == "hkz3")
    n_mids = sum(len(cc["rounds"]) for cc in cell_certs)
    n_steps = sum(len(cc["steps"]) + sum(len(rd["steps"]) for rd in cc["rounds"]) for cc in cell_certs)
    return {
        "idx": idx,
        "lo": W_lo,
        "hi": W_hi,
        "hwTable": hw_table,
        "rppTable": rpp_table,
        "cells": cell_certs,
        "overflowCell": over_cert,
        "stats": {
            "n_cells": len(cell_certs),
            "n_rpp": len(rpp_table),
            "n_hkz3": n_hkz,
            "n_mids": n_mids,
            "n_steps": n_steps,
            "sec": round(time.time() - t0, 2),
        },
    }


# ==============================================================================
# 8. Prime Selection & `W17QuarticPrimeCert` Synthesizer (`p_gt_19`, `p_ge_211`, `p_ge_331`)
# ==============================================================================


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def select_primes_for_bound(D: int, B_target: Fraction, p_min: int) -> List[int]:
    """Select smallest strictly-sorted list of primes `q >= p_min`, `q ∤ D`, with `log(D * prod q) > B_target`."""
    # Exact DP minimization of sum(q^3) (standard cost proxy) or contiguous prefix?
    # For baseLcm reference certificates (`p_gt_19`, `p_ge_211`, `p_ge_331`), contiguous primes
    # (or trimming largest redundant small prime) matches standard `StagedCellsW17Quartic19.lean`!
    log_D = math.log(D)
    target = float(B_target) + 1e-4
    primes: List[int] = []
    acc = log_D
    p = max(2, p_min)
    while acc <= target:
        if is_prime(p) and (D % p != 0):
            primes.append(p)
            acc += math.log(p)
        p += 1
    # Check if dropping one redundant prime keeps sum > target (prefer fewest primes, smallest p_max)
    for i in range(len(primes) - 1, -1, -1):
        if acc - math.log(primes[i]) > target:
            acc -= math.log(primes[i])
            primes.pop(i)
    return primes


def build_prime_cert(D: int, B_target: Fraction, p_min: int) -> Dict[str, Any]:
    primes = select_primes_for_bound(D, B_target, p_min)
    prod_q = 1
    for q in primes:
        prod_q *= q
    N_mod = D * prod_q
    m_c, k_c, c_c, d_c = synthesize_log_sub_lin_cert(N_mod, B_target)
    # Exact mirror of LinearMetricW.checkPrimeCert
    assert D > 0 and d_c > 0 and N_mod > 0
    assert all(primes[i] < primes[i + 1] for i in range(len(primes) - 1))
    assert all(is_prime(q) and (D % q != 0) for q in primes)
    assert D * prod_q == N_mod
    assert B_target + Fraction(k_c * c_c, d_c) <= Fraction(m_c, 1)
    assert (13591409143 ** m_c) * (d_c ** k_c) < N_mod * (5000000000 ** m_c) * ((c_c + d_c) ** k_c)
    return {
        "D": D, "B_cert": B_target, "primes": primes, "primes_prod": prod_q,
        "m_c": m_c, "k_c": k_c, "c_c": c_c, "d_c": d_c, "modulus": N_mod,
        "log_N": math.log(N_mod),
    }


# ==============================================================================
# 9. Lean 4 Emitter (`LonelyRunner/Sieve/StagedCellsW17Sound19.lean`)
# ==============================================================================


def _fmt_calc_neg_lean(c: Dict[str, Any]) -> str:
    return (
        f"⟨{fmt_rat_lean(c['muLo'])}, {fmt_rat_lean(c['muHi'])}, {c['kMu']}, "
        f"{fmt_rat_lean(c['tbL'])}, {fmt_rat_lean(c['tbR'])}, {c['kB']}, "
        f"{fmt_rat_lean(c['tiL'])}, {fmt_rat_lean(c['tiR'])}, {c['kI']}⟩"
    )


def _fmt_calc_pos_lean(c: Dict[str, Any]) -> str:
    md = "true" if c["isMonoDec"] else "false"
    return (
        f"⟨{fmt_rat_lean(c['lamLo'])}, {fmt_rat_lean(c['lamHi'])}, {c['kLam']}, "
        f"{md}, {fmt_rat_lean(c['tL'])}, {fmt_rat_lean(c['tR'])}, {c['kB']}⟩"
    )


def fmt_hw_entry_lean(e: Dict[str, Any]) -> str:
    k = e["kind"]
    if k == "directPos":
        inner = (
            f".directPos {e['cNum']} {e['cDen']} {e['R_lo_num']} {e['R_lo_den']} "
            f"{e['cbNum']} {e['cbDen']} {e['ciNum']} {e['ciDen']} {_fmt_calc_pos_lean(e['cert'])}"
        )
    elif k == "directNeg":
        inner = (
            f".directNeg {e['dNum']} {e['dDen']} {e['e_min_num']} {e['e_min_den']} "
            f"{e['cbNum']} {e['cbDen']} {e['ciNum']} {e['ciDen']} {_fmt_calc_neg_lean(e['cert'])}"
        )
    elif k == "schurPos":
        inner = (
            f".schurPos {e['t0Num']} {e['t0Den']} {e['s2_lo_num']} {e['s2_lo_den']} "
            f"{e['cNum']} {e['cDen']} {e['R_lo_num']} {e['R_lo_den']} "
            f"{e['cbNum']} {e['cbDen']} {e['ciNum']} {e['ciDen']} {_fmt_calc_pos_lean(e['cert'])}"
        )
    else:
        inner = (
            f".schurNeg {e['t0Num']} {e['t0Den']} {e['s2_lo_num']} {e['s2_lo_den']} "
            f"{e['dNum']} {e['dDen']} {e['R_hi_num']} {e['R_hi_den']} "
            f"{e['cbNum']} {e['cbDen']} {e['ciNum']} {e['ciDen']} {_fmt_calc_neg_lean(e['cert'])}"
        )
    return f"⟨{e['r']}, {fmt_rat_lean(e['H_val'])}, .std ({inner})⟩"


def fmt_rpp_entry_lean(e: Dict[str, Any]) -> str:
    def fmt_cell(c: Tuple[Fraction, Fraction, Fraction]) -> str:
        return f"⟨{fmt_rat_lean(c[0])}, {fmt_rat_lean(c[1])}, {fmt_rat_lean(c[2])}⟩"

    def fmt_row(row: Tuple[List[Tuple[Fraction, Fraction, Fraction]], List[Tuple[Fraction, Fraction, Fraction]]]) -> str:
        a_s = "[" + ", ".join(fmt_cell(c) for c in row[0]) + "]"
        b_s = "[" + ", ".join(fmt_cell(c) for c in row[1]) + "]"
        return f"({a_s}, {b_s})"

    rows_s = "[" + ", ".join(fmt_row(row) for row in e["coloopRows"]) + "]"
    return f"⟨.tang, {e['j']}, {e['sMax']}, {fmt_rat_lean(e['r_rad'])}, ⟨{rows_s}⟩⟩"


def fmt_rat_log_cert_lean(cert: Tuple[int, int, Fraction]) -> str:
    return f"⟨{cert[0]}, {cert[1]}, {fmt_rat_lean(cert[2])}⟩"


def _min_cert_key(c: Dict[str, Any]) -> Tuple[Fraction, Fraction, Fraction, int, Fraction]:
    return (c["mu"], c["tL"], c["tR"], c["kExp"], c["bound"])


def fmt_lagrange_split_lean(
    sc: Dict[str, Any],
    lmin_pool: Optional[Dict[Tuple[Fraction, Fraction, Fraction, int, Fraction], str]] = None,
    lmout_pool: Optional[Dict[Tuple[Fraction, Fraction, Fraction, int, Fraction], str]] = None,
) -> str:
    def fmin(c: Dict[str, Any], pool: Optional[Dict[Tuple[Fraction, Fraction, Fraction, int, Fraction], str]]) -> str:
        if pool is not None:
            k = _min_cert_key(c)
            if k in pool:
                return pool[k]
        return f"⟨{fmt_rat_lean(c['mu'])}, {fmt_rat_lean(c['tL'])}, {fmt_rat_lean(c['tR'])}, {c['kExp']}, {fmt_rat_lean(c['bound'])}⟩"

    def fend(c: Dict[str, Any]) -> str:
        return f"⟨{c['kLo']}, {c['kHi']}, {fmt_rat_lean(c['bound'])}⟩"

    return (
        f"⟨{fmin(sc['minC'], lmin_pool)}, {fmin(sc['moutC'], lmout_pool)}, {fend(sc['endC'])}, "
        f"{fmin(sc['minE'], lmin_pool)}, {fmin(sc['moutE'], lmout_pool)}, {fend(sc['endE'])}⟩"
    )


def fmt_s2_witness_lean(
    w: Dict[str, Any],
    lmin_pool: Optional[Dict[Tuple[Fraction, Fraction, Fraction, int, Fraction], str]] = None,
    lmout_pool: Optional[Dict[Tuple[Fraction, Fraction, Fraction, int, Fraction], str]] = None,
) -> str:
    k = w["kind"]
    if k == "coloopComplement":
        return ".coloopComplement"
    if k == "wComplDmax":
        return f".wComplDmax {w['M']}"
    if k == "rhoT3wDmax":
        return f".rhoT3wDmax {w['M']}"
    if k == "wComplPdd":
        r = w["row"]
        return f".wComplPdd {w['M']} ⟨{r['Gp']}, {r['m_c']}, {r['k_c']}, {r['c_c']}, {r['d_c']}⟩"
    if k == "rhoT3wPdd":
        r = w["row"]
        return f".rhoT3wPdd {w['M']} ⟨{r['Gp']}, {r['m_c']}, {r['k_c']}, {r['c_c']}, {r['d_c']}⟩"
    if k == "dmax":
        r = w["row"]
        sh = "true" if r["isSharp"] else "false"
        scs = "[" + ", ".join(fmt_lagrange_split_lean(s, lmin_pool, lmout_pool) for s in r["splitCerts"]) + "]"
        return f".dmax {w['M']} ⟨{fmt_rat_lean(r['lagBound'])}, {sh}, {scs}, {fmt_rat_lean(r['lamHi'])}, {fmt_rat_log_cert_lean(r['uCert'])}⟩"
    if k == "pdd":
        r = w["row"]
        sh = "true" if r["isSharp"] else "false"
        scs = "[" + ", ".join(fmt_lagrange_split_lean(s, lmin_pool, lmout_pool) for s in r["splitCerts"]) + "]"
        return (
            f".pdd {w['M']} ⟨{r['Gp']}, {r['m_c']}, {r['k_c']}, {r['c_c']}, {r['d_c']}, "
            f"{fmt_rat_lean(r['lagBound'])}, {sh}, {scs}, {fmt_rat_lean(r['lamHi'])}, {fmt_rat_log_cert_lean(r['uCert'])}⟩"
        )
    if k == "pddLadder":
        r = w["row"]
        tp = "none" if r["topPdd"] is None else f"(some ({r['topPdd'][0]}, {r['topPdd'][1]}, {r['topPdd'][2]}, {r['topPdd'][3]}))"

        def fb(b: Dict[str, Any]) -> str:
            sh = "true" if b["isSharp"] else "false"
            scs = "[" + ", ".join(fmt_lagrange_split_lean(s, lmin_pool, lmout_pool) for s in b["splitCerts"]) + "]"
            return (
                f"⟨{b['dLo']}, {b['dHi']}, {fmt_rat_lean(b['bLower'])}, "
                f"{b['m_c']}, {b['k_c']}, {b['c_c']}, {b['d_c']}, "
                f"{fmt_rat_lean(b['lagBound'])}, {sh}, {scs}, {fmt_rat_lean(b['lamHi'])}, {fmt_rat_log_cert_lean(b['uCert'])}⟩"
            )

        bks = "[" + ", ".join(fb(b) for b in r["buckets"]) + "]"
        return f".pddLadder {w['M']} ⟨{r['gTop']}, {tp}, {bks}⟩"
    raise ValueError(f"Unknown witness kind {k}")


def fmt_stage_row_lean(sr: Dict[str, Any]) -> str:
    row = sr["row"]
    fs_s = "[" + ", ".join(fmt_rat_lean(x) for x in row["Fs"]) + "]"
    fsn_s = "[" + ", ".join(str(x) for x in row["FsNat"]) + "]"
    psn_s = "[" + ", ".join(str(x) for x in row["PsNat"]) + "]"
    b_prime = row["B'"]
    cell_s = (
        f"⟨{row['r']}, {row['m']}, {row['dCell']}, {fmt_rat_lean(row['X'])}, "
        f"{fs_s}, {fsn_s}, {psn_s}, {fmt_rat_lean(b_prime)}, {fmt_rat_log_cert_lean(row['cert'])}⟩"
    )
    return f"⟨{fmt_rat_lean(sr['B_stage'])}, {cell_s}⟩"


def fmt_stage_step_lean(
    st: Dict[str, Any],
    lmin_pool: Optional[Dict[Tuple[Fraction, Fraction, Fraction, int, Fraction], str]] = None,
    lmout_pool: Optional[Dict[Tuple[Fraction, Fraction, Fraction, int, Fraction], str]] = None,
) -> str:
    def fadv(a: Dict[str, Any]) -> str:
        s2_s = "[" + ", ".join(f"({kk}, {fmt_s2_witness_lean(w, lmin_pool, lmout_pool)})" for kk, w in a["s2Certs"]) + "]"
        return f"⟨{a['jIdx']}, {a['rppIdx']}, {s2_s}⟩"

    advs = "[" + ", ".join(fadv(a) for a in st["advances"]) + "]"
    return f"⟨{fmt_stage_row_lean(st['next'])}, {advs}⟩"


def fmt_cell_chain_lean(
    c: Dict[str, Any],
    lmin_pool: Optional[Dict[Tuple[Fraction, Fraction, Fraction, int, Fraction], str]] = None,
    lmout_pool: Optional[Dict[Tuple[Fraction, Fraction, Fraction, int, Fraction], str]] = None,
) -> str:
    rds = "[" + ", ".join(
        f"⟨{fmt_rat_lean(rd['B_mid'])}, [" + ", ".join(fmt_stage_step_lean(s, lmin_pool, lmout_pool) for s in rd["steps"]) + "]⟩"
        for rd in c["rounds"]
    ) + "]"
    sts = "[" + ", ".join(fmt_stage_step_lean(s, lmin_pool, lmout_pool) for s in c["steps"]) + "]"
    return (
        f"⟨.{c['mode']}, {c['r']}, {c['a']}, {c['dCell']}, {c['sMax']}, {c['hwIdx']}, "
        f"{fmt_stage_row_lean(c['initStage'])}, {rds}, {sts}⟩"
    )


def emit_list_all_split_lemmas(
    lines: List[str], base_name: str, list_expr: str, pred_expr: str, n_items: int, chunk: int = 3
) -> None:
    """Emit binary-split `decide +kernel` lemmas proving `list_expr.all pred_expr = true`."""
    if n_items <= chunk:
        lines.append(f"private theorem {base_name} :")
        lines.append(f"    ({list_expr}).all ({pred_expr}) = true := by")
        lines.append("  decide +kernel")
        lines.append("")
        return
    mid = n_items // 2
    left_name = f"{base_name}_L"
    right_name = f"{base_name}_R"
    emit_list_all_split_lemmas(lines, left_name, f"({list_expr}).take {mid}", pred_expr, mid, chunk)
    emit_list_all_split_lemmas(lines, right_name, f"({list_expr}).drop {mid}", pred_expr, n_items - mid, chunk)
    lines.append(f"private theorem {base_name} :")
    lines.append(f"    ({list_expr}).all ({pred_expr}) = true :=")
    lines.append(f"  LinearMetricW.list_all_of_split {mid} ({list_expr}) ({pred_expr}) {left_name} {right_name}")
    lines.append("")


def emit_lean_file(
    out_path: Path,
    B_target: Fraction,
    NQ_floor: int,
    nq_log_cert: Tuple[int, int, Fraction],
    rounds_data: Sequence[Dict[str, Any]],
    pcerts: Dict[str, Dict[str, Any]],
) -> None:
    lines: List[str] = []
    n_rounds = len(rounds_data)
    ladder_doc = []
    for rd in rounds_data:
        bp_s = "none" if rd["b_prior"] is None else f"some {float(rd['b_prior']):.2f}"
        ladder_doc.append(
            f"  - {rd['tag']} (`{len(rd['intervals'])}` intervals): "
            f"`bPrior = {bp_s} -> B_round = {float(rd['B_round']):.2f}`."
        )
    lines.extend([
        "module",
        "",
        "public import LonelyRunner.Sieve.QuarticIgnitionBridge",
        "public import LonelyRunner.Sieve.SpecConeSound",
        "public import LonelyRunner.Sieve.GenumCapsW15R6",
        "",
        "@[expose] public section",
        "",
        "/-!",
        f"# Pure-Kernel 100%-Sound `W17Quartic` Ignition Certificate (`k = 19`, `n = 18`, Track `G`, `B_target = {float(B_target):.2f}`)",
        "",
        "Generated deterministically by `scripts/emit_w17_sound_k19.py`.",
        "Zero `hcell`, zero `hcone`, zero `LagrangeTailCut2`, zero `sorry`, zero `native_decide`;",
        "strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.",
        "",
        "## Sound Architecture (`QuarticIgnitionBridge`)",
        f"- **Caps (`cap18_W17Sound`):** `capWithOddOverflowUpTo 18 11 (min scCapConeV3_18Full genumCaps18_w15)`",
        "  discharged unconditionally from `SpecConeSound.scCapConeV3_18Full_sound` + `GenumCapsW15R6.genumCaps18_w15`",
        f"  with `a`-coupled `oddHadamardCap` at `r_hi = {R_HI}` and explicit `R > {R_HI}` overflow cell `(12, 17^12, sMax = 5)`.",
        "- **Ignition Levers:** `L5b` Coloop-Complement + `L5a` `W`-Complement + fast 30-tangent `.tang`",
        "  support-capped `Coloop λ-Shift R++` (always retaining `s = 0`) + `Vor2D` / `HKZ-3` per-cell pooling.",
        f"- **{n_rounds}-Round Global Descending `B`-Ladder (`0`-TC uncut covering `[1/2, 9]`):**",
        *ladder_doc,
        "- **Pure-Kernel `N_Q` / PDD Monotonicity (`globalIgnitionLadderValid_mono_pdd`):** ONE verified",
        "  `rounds_18_W17Sound` certificate discharges `of_primeCert` (any `baseLcm` cert with `B_target ≤ pc.B_cert`),",
        f"  `p_gt_19` (`{len(pcerts['p_gt_19']['primes'])}p`, `p_max = {pcerts['p_gt_19']['primes'][-1]}`),",
        f"  `p_ge_211` (`{len(pcerts['p_ge_211']['primes'])}p`, `p_max = {pcerts['p_ge_211']['primes'][-1]}`), and",
        f"  `p_ge_331` (`{len(pcerts['p_ge_331']['primes'])}p`, `p_max = {pcerts['p_ge_331']['primes'][-1]}`).",
        "-/",
        "",
        "namespace LonelyRunner.StagedCellsW17Sound19",
        "",
        "open scoped BigOperators Matrix",
        "open LonelyRunner",
        "open LonelyRunner.WeightedRounding",
        "open LonelyRunner.Staged",
        "open LonelyRunner.PddWaste",
        "open LonelyRunner.LinearMetricW",
        "open LonelyRunner.Hkz3Pooling",
        "open LonelyRunner.GenumCapsExtra",
        "open LonelyRunner.Voronoi2DPooling",
        "open LonelyRunner.ColoopLambdaShift",
        "open LonelyRunner.QuarticSharpCore",
        "open LonelyRunner.QuarticColoopBridge",
        "open LonelyRunner.QuarticFlagDispatch",
        "open LonelyRunner.QuarticFlagDispatchExt",
        "open LonelyRunner.QuarticIgnitionBridge",
        "open LonelyRunner.SpecConeSound",
        "open LonelyRunner.GenumCapsW15R6",
        "",
        "set_option exponentiation.threshold 8192",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 800000",
        "set_option Elab.async false",
        "",
        "/-! ## §1  Zero-`hcone` Pointwise-Min + `a`-Coupled Odd-Hadamard Caps (`n = 18`, `r_hi = 12`) -/",
        "",
        "def cap18_W17Sound_base (r a : ℕ) : ℕ :=",
        "  min (SpecConeSound.scCapConeV3_18Full r a)",
        "    (capFromList GenumCapsW15R6.genumCaps18_w15 SpecConeSound.scCapConeV3_18Full r a)",
        "",
        "def cap18_W17Sound (r a : ℕ) : ℕ :=",
        "  capWithOddOverflowUpTo 18 11 cap18_W17Sound_base r a",
        "",
        "theorem hasCapSound_cap18_W17Sound",
        "    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsW15R6.genumCaps18_w15) :",
        "    HasCapSound 18 cap18_W17Sound :=",
        "  hasCapSound_capWithOddOverflowUpTo",
        "    (hasCapSound_min SpecConeSound.scCapConeV3_18Full_sound",
        "      (hasCapSound_of_hasRelationCellCaps hgen SpecConeSound.scCapConeV3_18Full_sound))",
        "",
        *[f"def B_{rd['tag']}_18_W17Sound : ℚ := {fmt_rat_lean(rd['B_round'])}" for rd in rounds_data[:-1]],
        f"def B_target_18_W17Sound : ℚ := {fmt_rat_lean(B_target)}",
        f"def facs_18_baseLcm : List (ℕ × ℕ) := {FACS_18_BASE}",
        f"def NQ_floor_18_W17Sound : ℕ := {NQ_floor}",
        "",
        "theorem facs_18_baseLcm_ok : checkDvdFacs 232792560 facs_18_baseLcm = true := by",
        "  decide +kernel",
        "",
        f"private theorem log_NQ_floor_18_lt_B_target :",
        f"    Real.log ((232792560 * NQ_floor_18_W17Sound : ℕ) : ℝ) < (B_target_18_W17Sound : ℝ) := by",
        f"  have hchk : Staged.checkRatLogCert 2 ((232792560 * NQ_floor_18_W17Sound : ℕ) : ℚ)",
        f"      B_target_18_W17Sound {fmt_rat_log_cert_lean(nq_log_cert)} = true := by",
        "    decide +kernel",
        "  have h := Staged.half_mul_log_lt_of_checkRatLogCert hchk",
        "  norm_num at h",
        "  simpa using h",
        "",
        "/-! ## §2  Pure-Kernel PDD / `N_Q` Monotonicity for `GlobalIgnitionLadderValid` -/",
        "",
        "section PddMonotonicity",
        "",
        "private theorem checkPddLogCertQ_mono_pdd {k N1 N2 : ℕ} {facs1 facs2 : List (ℕ × ℕ)}",
        "    {gVal : ℕ} {bThresh : ℚ} {m_c k_c c_c d_c : ℕ}",
        "    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)",
        "    (h : checkPddLogCertQ k N1 facs1 gVal bThresh m_c k_c c_c d_c = true) :",
        "    checkPddLogCertQ k N2 facs2 gVal bThresh m_c k_c c_c d_c = true := by",
        "  unfold checkPddLogCertQ at h ⊢",
        "  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢",
        "  rcases h with ⟨⟨⟨hk2, hg1, hdc, hpdd1⟩, hB⟩, hlt⟩",
        "  have hmul : gVal ^ (k - 1) * N1 * pddBonusList facs1 k ≤",
        "      gVal ^ (k - 1) * N2 * pddBonusList facs2 k := by",
        "    calc gVal ^ (k - 1) * N1 * pddBonusList facs1 k",
        "        = gVal ^ (k - 1) * (N1 * pddBonusList facs1 k) := by ring",
        "      _ ≤ gVal ^ (k - 1) * (N2 * pddBonusList facs2 k) := Nat.mul_le_mul_left _ hle",
        "      _ = gVal ^ (k - 1) * N2 * pddBonusList facs2 k := by ring",
        "  refine ⟨⟨⟨hk2, hg1, hdc, lt_of_lt_of_le hpdd1 hmul⟩, hB⟩, lt_of_lt_of_le hlt ?_⟩",
        "  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmul)",
        "",
        "private theorem checkStage2LagrangePddRowEtaQ_mono_pdd {n k r j M N1 N2 : ℕ}",
        "    {facs1 facs2 : List (ℕ × ℕ)} {W_lo W_hi Fj etaSq B0 B_tgt : ℚ} {row : Stage2LagrangePddRow}",
        "    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)",
        "    (h : checkStage2LagrangePddRowEtaQ n k r j M N1 facs1 W_lo W_hi Fj etaSq B0 B_tgt row = true) :",
        "    checkStage2LagrangePddRowEtaQ n k r j M N2 facs2 W_lo W_hi Fj etaSq B0 B_tgt row = true := by",
        "  unfold checkStage2LagrangePddRowEtaQ at h ⊢",
        "  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢",
        "  rcases h with ⟨⟨⟨⟨⟨hk2, hGp2, hdc, hpdd1, hth, hlag, hlam⟩, hB⟩, hlt⟩, hsp⟩, huc⟩",
        "  have hmul : row.Gp ^ (k - 1) * N1 * pddBonusList facs1 k ≤",
        "      row.Gp ^ (k - 1) * N2 * pddBonusList facs2 k := by",
        "    calc row.Gp ^ (k - 1) * N1 * pddBonusList facs1 k",
        "        = row.Gp ^ (k - 1) * (N1 * pddBonusList facs1 k) := by ring",
        "      _ ≤ row.Gp ^ (k - 1) * (N2 * pddBonusList facs2 k) := Nat.mul_le_mul_left _ hle",
        "      _ = row.Gp ^ (k - 1) * N2 * pddBonusList facs2 k := by ring",
        "  refine ⟨⟨⟨⟨⟨hk2, hGp2, hdc, lt_of_lt_of_le hpdd1 hmul, hth, hlag, hlam⟩, hB⟩,",
        "    lt_of_lt_of_le hlt ?_⟩, hsp⟩, huc⟩",
        "  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmul)",
        "",
        "private theorem checkPddLadderBucketsEtaQ_mono_pdd {n k r j M N1 N2 : ℕ}",
        "    {facs1 facs2 : List (ℕ × ℕ)} {W_lo W_hi Fj etaSq B_lower : ℚ}",
        "    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :",
        "    ∀ (buckets : List Stage2LagrangePddBucket) (curD gTop : ℕ),",
        "      checkPddLadderBucketsEtaQ n k r j M N1 facs1 W_lo W_hi Fj etaSq B_lower curD gTop buckets = true →",
        "      checkPddLadderBucketsEtaQ n k r j M N2 facs2 W_lo W_hi Fj etaSq B_lower curD gTop buckets = true",
        "  | [], _, _, h => h",
        "  | b :: rest, curD, gTop, h => by",
        "    unfold checkPddLadderBucketsEtaQ at h ⊢",
        "    simp only [Bool.and_eq_true] at h ⊢",
        "    rcases h with ⟨⟨⟨⟨h1, hpdd⟩, hsp⟩, huc⟩, hrest⟩",
        "    refine ⟨⟨⟨⟨h1, ?_⟩, hsp⟩, huc⟩, checkPddLadderBucketsEtaQ_mono_pdd hle rest (b.dHi + 1) gTop hrest⟩",
        "    split_ifs at hpdd ⊢ with hb",
        "    · exact hpdd",
        "    · exact checkPddLogCertQ_mono_pdd hle hpdd",
        "",
        "private theorem witness_check_mono_pdd {mode : QuarticPoolMode} {n k r m j dCell sMax pPrevNat N1 N2 : ℕ}",
        "    {facs1 facs2 : List (ℕ × ℕ)} {W_lo W_hi Fj B0 B_lower : ℚ} {w : QuarticStage2WitnessIgnition}",
        "    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)",
        "    (h : w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower (some (N1, facs1)) = true) :",
        "    w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower (some (N2, facs2)) = true := by",
        "  cases w with",
        "  | dmax M row => exact h",
        "  | pdd M row =>",
        "    unfold QuarticStage2WitnessIgnition.check at h ⊢",
        "    simp only [Bool.and_eq_true] at h ⊢",
        "    exact ⟨h.1, checkStage2LagrangePddRowEtaQ_mono_pdd hle h.2⟩",
        "  | rhoT3wDmax M => exact h",
        "  | rhoT3wPdd M row =>",
        "    unfold QuarticStage2WitnessIgnition.check checkStage2RhoT3wPddRowEtaQ at h ⊢",
        "    simp only [Bool.and_eq_true] at h ⊢",
        "    exact ⟨⟨h.1.1, checkPddLogCertQ_mono_pdd hle h.1.2⟩, h.2⟩",
        "  | pddLadder M row =>",
        "    unfold QuarticStage2WitnessIgnition.check checkStage2LagrangePddLadderRowEtaQ at h ⊢",
        "    simp only [Bool.and_eq_true] at h ⊢",
        "    rcases h with ⟨⟨h1, h2⟩, ⟨⟨h3, htop⟩, hbk⟩⟩",
        "    refine ⟨⟨h1, h2⟩, ⟨⟨h3, ?_⟩, checkPddLadderBucketsEtaQ_mono_pdd hle row.buckets 1 row.gTop hbk⟩⟩",
        "    cases htp : row.topPdd with",
        "    | none => simpa [htp] using htop",
        "    | some t =>",
        "      rcases t with ⟨mT, kT, cT, dT⟩",
        "      simp only [htp] at htop ⊢",
        "      exact checkPddLogCertQ_mono_pdd hle htop",
        "  | wComplDmax M => exact h",
        "  | wComplPdd M row =>",
        "    unfold QuarticStage2WitnessIgnition.check checkStage2WComplPddRowEtaQ at h ⊢",
        "    simp only [Bool.and_eq_true] at h ⊢",
        "    exact ⟨⟨h.1.1, checkPddLogCertQ_mono_pdd hle h.1.2⟩, h.2⟩",
        "  | coloopComplement => exact h",
        "",
        "private theorem checkQuarticLevelAdvanceIgnition_mono_pdd {mode : QuarticPoolMode}",
        "    {n r m dCell sMax pPrevNat N1 N2 : ℕ} {facs1 facs2 : List (ℕ × ℕ)}",
        "    {W_lo W_hi Fj B0 B_lower : ℚ} {rppTable : List QuarticRppEntryIgnition}",
        "    {adv : QuarticLevelAdvanceIgnition}",
        "    (hle : ∀ k, 2 ≤ k → k ≤ n → N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)",
        "    (h : checkQuarticLevelAdvanceIgnition mode n r m dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower",
        "      (some (N1, facs1)) rppTable adv = true) :",
        "    checkQuarticLevelAdvanceIgnition mode n r m dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower",
        "      (some (N2, facs2)) rppTable adv = true := by",
        "  unfold checkQuarticLevelAdvanceIgnition at h ⊢",
        "  cases hrpp : rppTable[adv.rppIdx]? with",
        "  | none => simp [hrpp] at h",
        "  | some rpp =>",
        "    simp only [hrpp, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h ⊢",
        "    refine ⟨h.1, fun off hoff => ?_⟩",
        "    have hk_le : off + 2 ≤ n := by split_ifs at hoff <;> omega",
        "    have hitem := h.2 off hoff",
        "    simp only [Bool.or_eq_true] at hitem ⊢",
        "    rcases hitem with ht3w | hs2",
        "    · exact Or.inl ht3w",
        "    · right",
        "      cases hf : adv.s2Certs.find? (fun p => p.1 == off + 2) with",
        "      | none => simp [hf] at hs2",
        "      | some pw =>",
        "        simp only [hf] at hs2 ⊢",
        "        exact witness_check_mono_pdd (hle (off + 2) (by omega) hk_le) hs2",
        "",
        "private theorem checkQuarticStageStepIgnition_mono_pdd {mode : QuarticPoolMode}",
        "    {n r m dCell sMax N1 N2 : ℕ} {facs1 facs2 : List (ℕ × ℕ)}",
        "    {X W_lo W_hi bPrior B_lower : ℚ} {rppTable : List QuarticRppEntryIgnition}",
        "    {curr : QuarticStageRow} {step : QuarticStageStepIgnition}",
        "    (hle : ∀ k, 2 ≤ k → k ≤ n → N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)",
        "    (h : checkQuarticStageStepIgnition mode n r m dCell sMax X W_lo W_hi bPrior B_lower",
        "      (some (N1, facs1)) rppTable curr step = true) :",
        "    checkQuarticStageStepIgnition mode n r m dCell sMax X W_lo W_hi bPrior B_lower",
        "      (some (N2, facs2)) rppTable curr step = true := by",
        "  unfold checkQuarticStageStepIgnition at h ⊢",
        "  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h ⊢",
        "  refine ⟨h.1, fun jIdx hj => ?_⟩",
        "  have hitem := h.2 jIdx hj",
        "  simp only [Bool.or_eq_true] at hitem ⊢",
        "  rcases hitem with hleF | hadv",
        "  · exact Or.inl hleF",
        "  · right",
        "    cases hf : step.advances.find? (fun a => a.jIdx == jIdx) with",
        "    | none => simp [hf] at hadv",
        "    | some adv =>",
        "      simp only [hf, Bool.and_eq_true] at hadv ⊢",
        "      exact ⟨hadv.1, checkQuarticLevelAdvanceIgnition_mono_pdd hle hadv.2⟩",
        "",
        "private theorem checkQuarticStageStepsIgnition_mono_pdd {mode : QuarticPoolMode}",
        "    {n r m dCell sMax N1 N2 : ℕ} {facs1 facs2 : List (ℕ × ℕ)}",
        "    {X W_lo W_hi bPrior B_end B_lower : ℚ} {rppTable : List QuarticRppEntryIgnition}",
        "    (hle : ∀ k, 2 ≤ k → k ≤ n → N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :",
        "    ∀ (steps : List QuarticStageStepIgnition) (curr : QuarticStageRow),",
        "      checkQuarticStageStepsIgnition mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower",
        "        (some (N1, facs1)) rppTable curr steps = true →",
        "      checkQuarticStageStepsIgnition mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower",
        "        (some (N2, facs2)) rppTable curr steps = true",
        "  | [], _, h => h",
        "  | st :: rest, curr, h => by",
        "    unfold checkQuarticStageStepsIgnition at h ⊢",
        "    simp only [Bool.and_eq_true] at h ⊢",
        "    exact ⟨checkQuarticStageStepIgnition_mono_pdd hle h.1,",
        "      checkQuarticStageStepsIgnition_mono_pdd hle rest st.next h.2⟩",
        "",
        "private theorem checkQuarticLadderRoundsIgnition_mono_pdd {mode : QuarticPoolMode}",
        "    {n r m dCell sMax N1 N2 : ℕ} {facs1 facs2 : List (ℕ × ℕ)}",
        "    {X W_lo W_hi B_scen B_lower : ℚ} {rppTable : List QuarticRppEntryIgnition}",
        "    {initStage : QuarticStageRow} {finalSteps : List QuarticStageStepIgnition}",
        "    (hle : ∀ k, 2 ≤ k → k ≤ n → N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :",
        "    ∀ (rounds : List QuarticLadderRoundIgnition) (bPrior : ℚ),",
        "      checkQuarticLadderRoundsIgnition mode n r m dCell sMax X W_lo W_hi B_scen B_lower",
        "        (some (N1, facs1)) rppTable initStage finalSteps bPrior rounds = true →",
        "      checkQuarticLadderRoundsIgnition mode n r m dCell sMax X W_lo W_hi B_scen B_lower",
        "        (some (N2, facs2)) rppTable initStage finalSteps bPrior rounds = true",
        "  | [], bPrior, h => checkQuarticStageStepsIgnition_mono_pdd hle finalSteps initStage h",
        "  | rd :: rest, bPrior, h => by",
        "    unfold checkQuarticLadderRoundsIgnition at h ⊢",
        "    simp only [Bool.and_eq_true] at h ⊢",
        "    exact ⟨checkQuarticStageStepsIgnition_mono_pdd hle rd.steps initStage h.1,",
        "      checkQuarticLadderRoundsIgnition_mono_pdd hle rest (min bPrior rd.B_mid) h.2⟩",
        "",
        "private theorem checkQuarticCellChainIgnition_mono_pdd {n N1 N2 : ℕ} {facs1 facs2 : List (ℕ × ℕ)}",
        "    {W_lo W_hi : ℚ} {bPrior : Option ℚ} {B_scen B_lower : ℚ}",
        "    {hwTable : List QuarticHWEntryIgnition} {rppTable : List QuarticRppEntryIgnition}",
        "    {c : QuarticCellChainIgnitionCert}",
        "    (hle : ∀ k, 2 ≤ k → k ≤ n → N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)",
        "    (h : checkQuarticCellChainIgnition n W_lo W_hi bPrior B_scen B_lower (some (N1, facs1)) hwTable rppTable c = true) :",
        "    checkQuarticCellChainIgnition n W_lo W_hi bPrior B_scen B_lower (some (N2, facs2)) hwTable rppTable c = true := by",
        "  unfold checkQuarticCellChainIgnition at h ⊢",
        "  cases hhw : hwTable[c.hwIdx]? with",
        "  | none => simp [hhw] at h",
        "  | some hw =>",
        "    simp only [hhw, Bool.and_eq_true] at h ⊢",
        "    exact ⟨h.1, checkQuarticLadderRoundsIgnition_mono_pdd hle c.rounds _ h.2⟩",
        "",
        "private theorem checkWIntervalChainIgnition_mono_pdd {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}",
        "    {facs1 facs2 : List (ℕ × ℕ)} {bPrior : Option ℚ} {B_scen B_lower : ℚ}",
        "    {tailLeCtx tailGeCtx : Option (ℕ × ℚ)} {iv : WIntervalChainIgnition}",
        "    (hle : ∀ k, 2 ≤ k → k ≤ n → N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)",
        "    (h : checkWIntervalChainIgnition n r_hi cap bPrior B_scen B_lower tailLeCtx tailGeCtx (some (N1, facs1)) iv = true) :",
        "    checkWIntervalChainIgnition n r_hi cap bPrior B_scen B_lower tailLeCtx tailGeCtx (some (N2, facs2)) iv = true := by",
        "  unfold checkWIntervalChainIgnition at h ⊢",
        "  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢",
        "  exact ⟨⟨h.1.1, fun c hc => checkQuarticCellChainIgnition_mono_pdd hle (h.1.2 c hc)⟩,",
        "    checkQuarticCellChainIgnition_mono_pdd hle h.2⟩",
        "",
        "private theorem checkWTailLayersIgnition_mono_pdd {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}",
        "    {facs1 facs2 : List (ℕ × ℕ)} {bPrior : Option ℚ} {B_scen B_lower regLo regHi : ℚ}",
        "    (hle : ∀ k, 2 ≤ k → k ≤ n → N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :",
        "    ∀ (layers : List WTailLayerIgnition) (tailLeCtx : Option (ℕ × ℚ)),",
        "      checkWTailLayersIgnition n r_hi cap bPrior B_scen B_lower (some (N1, facs1)) regLo regHi tailLeCtx layers = true →",
        "      checkWTailLayersIgnition n r_hi cap bPrior B_scen B_lower (some (N2, facs2)) regLo regHi tailLeCtx layers = true",
        "  | [], _, h => h",
        "  | layer :: rest, tailLeCtx, h => by",
        "    unfold checkWTailLayersIgnition at h ⊢",
        "    split_ifs at h ⊢ with hs0",
        "    · simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢",
        "      exact ⟨h.1, fun iv hiv => checkWIntervalChainIgnition_mono_pdd hle (h.2 iv hiv)⟩",
        "    · simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢",
        "      exact ⟨⟨h.1.1, fun iv hiv => checkWIntervalChainIgnition_mono_pdd hle (h.1.2 iv hiv)⟩,",
        "        checkWTailLayersIgnition_mono_pdd hle rest (some (layer.s_ge, layer.w_ge)) h.2⟩",
        "",
        "theorem globalIgnitionLadderValid_mono_pdd {n N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}",
        "    {facs1 facs2 : List (ℕ × ℕ)} {B_final : ℚ}",
        "    (hle : ∀ k, 2 ≤ k → k ≤ n → N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :",
        "    ∀ (rounds : List GlobalIgnitionRound) (bPrior : Option ℚ),",
        "      GlobalIgnitionLadderValid n cap (some (N1, facs1)) B_final bPrior rounds →",
        "      GlobalIgnitionLadderValid n cap (some (N2, facs2)) B_final bPrior rounds",
        "  | [], _, h => h",
        "  | rd :: rest, bPrior, h => by",
        "    rcases h with ⟨hr1, hrle, hBs, hcov, hregs, hrest⟩",
        "    refine ⟨hr1, hrle, hBs, hcov, fun reg hreg => ?_,",
        "      globalIgnitionLadderValid_mono_pdd hle rest (some rd.B_round) hrest⟩",
        "    exact checkWTailLayersIgnition_mono_pdd hle reg.layers none (hregs reg hreg)",
        "",
        "end PddMonotonicity",
        "",
    ])

    # Pool shared LagrangeMinCert & LagrangeMoutCert definitions to slash .lean file size (~65% smaller!)
    lmin_pool: Dict[Tuple[Fraction, Fraction, Fraction, int, Fraction], str] = {}
    lmout_pool: Dict[Tuple[Fraction, Fraction, Fraction, int, Fraction], str] = {}
    lmin_defs: List[Tuple[str, Dict[str, Any]]] = []
    lmout_defs: List[Tuple[str, Dict[str, Any]]] = []

    def _collect_splits_from_cell(c: Dict[str, Any]) -> None:
        all_steps = list(c["steps"])
        for rd in c["rounds"]:
            all_steps.extend(rd["steps"])
        for st in all_steps:
            for adv in st["advances"]:
                for _, w in adv["s2Certs"]:
                    splits: List[Dict[str, Any]] = []
                    if w["kind"] in ("dmax", "pdd"):
                        splits = w["row"]["splitCerts"]
                    elif w["kind"] == "pddLadder":
                        for bk in w["row"]["buckets"]:
                            splits.extend(bk["splitCerts"])
                    for sc in splits:
                        for key_name in ("minC", "minE"):
                            mc = sc[key_name]
                            mk = _min_cert_key(mc)
                            if mk not in lmin_pool:
                                nm = f"lmin_{len(lmin_defs)}"
                                lmin_pool[mk] = nm
                                lmin_defs.append((nm, mc))
                        for key_name in ("moutC", "moutE"):
                            mc = sc[key_name]
                            mk = _min_cert_key(mc)
                            if mk not in lmout_pool:
                                nm = f"lmout_{len(lmout_defs)}"
                                lmout_pool[mk] = nm
                                lmout_defs.append((nm, mc))

    for rd in rounds_data:
        for iv in rd["intervals"]:
            for c in iv["cells"]:
                _collect_splits_from_cell(c)
            _collect_splits_from_cell(iv["overflowCell"])

    if lmin_defs or lmout_defs:
        lines.append("/-! ## Shared `LagrangeMinCert` / `LagrangeMoutCert` Pool -/")
        lines.append("")
        lines.append("section LagrangePool")
        lines.append("")
        for nm, c in lmin_defs:
            lines.append(
                f"noncomputable def {nm} : LagrangeMinCert := "
                f"⟨{fmt_rat_lean(c['mu'])}, {fmt_rat_lean(c['tL'])}, {fmt_rat_lean(c['tR'])}, {c['kExp']}, {fmt_rat_lean(c['bound'])}⟩"
            )
        for nm, c in lmout_defs:
            lines.append(
                f"noncomputable def {nm} : LagrangeMoutCert := "
                f"⟨{fmt_rat_lean(c['mu'])}, {fmt_rat_lean(c['tL'])}, {fmt_rat_lean(c['tR'])}, {c['kExp']}, {fmt_rat_lean(c['bound'])}⟩"
            )
        lines.append("")
        lines.append("end LagrangePool")
        lines.append("")

    def emit_round_section(
        round_tag: str, title: str, b_prior_lean: str, B_scen_lean: str, B_lower_lean: str,
        intervals: Sequence[Dict[str, Any]],
    ) -> None:
        lines.append(f"/-! ## {title} -/")
        lines.append("")
        lines.append(f"section {round_tag}")
        lines.append("")
        iv_names: List[str] = []
        ok_names: List[str] = []
        for iv in intervals:
            i = iv["idx"]
            pfx = f"{round_tag}_i{i}"
            iv_names.append(pfx)
            ok_names.append(f"{pfx}_ok")
            lines.append(f"noncomputable def {pfx}_hw : List QuarticHWEntryIgnition := [")
            for idx_e, e in enumerate(iv["hwTable"]):
                comma = "," if idx_e + 1 < len(iv["hwTable"]) else ""
                lines.append(f"  {fmt_hw_entry_lean(e)}{comma}")
            lines.append("]")
            lines.append("")
            lines.append(f"noncomputable def {pfx}_rpp : List QuarticRppEntryIgnition := [")
            for idx_e, e in enumerate(iv["rppTable"]):
                comma = "," if idx_e + 1 < len(iv["rppTable"]) else ""
                lines.append(f"  {fmt_rpp_entry_lean(e)}{comma}")
            lines.append("]")
            lines.append("")
            c_names: List[str] = []
            for idx_c, c in enumerate(iv["cells"]):
                cn = f"{pfx}_c{idx_c}"
                c_names.append(cn)
                lines.append(f"noncomputable def {cn} : QuarticCellChainIgnitionCert :=")
                lines.append(f"  {fmt_cell_chain_lean(c, lmin_pool, lmout_pool)}")
            lines.append(f"noncomputable def {pfx}_cells : List QuarticCellChainIgnitionCert := [{', '.join(c_names)}]")
            lines.append("")
            lines.append(f"noncomputable def {pfx}_over : QuarticCellChainIgnitionCert :=")
            lines.append(f"  {fmt_cell_chain_lean(iv['overflowCell'], lmin_pool, lmout_pool)}")
            lines.append("")
            lines.append(f"noncomputable def {pfx} : WIntervalChainIgnition :=")
            lines.append(f"  ⟨{fmt_rat_lean(iv['lo'])}, {fmt_rat_lean(iv['hi'])}, {pfx}_hw, {pfx}_rpp, {pfx}_cells, {pfx}_over⟩")
            lines.append("")

            pdd_ctx_lean = "(some (NQ_floor_18_W17Sound, facs_18_baseLcm))"
            # Split into 5 fast modular lemmas via checkWIntervalChainIgnition_of_parts!
            emit_list_all_split_lemmas(
                lines, f"{pfx}_hw_ok", f"{pfx}.hwTable",
                f"QuarticHWEntryIgnition.check 18 {pfx}.lo {pfx}.hi none",
                len(iv["hwTable"]), chunk=4,
            )
            emit_list_all_split_lemmas(
                lines, f"{pfx}_rpp_ok", f"{pfx}.rppTable",
                f"QuarticRppEntryIgnition.check 18 {pfx}.lo {pfx}.hi none",
                len(iv["rppTable"]), chunk=6,
            )
            lines.append(f"private theorem {pfx}_cov_ok :")
            lines.append(f"    checkCapCoverIgnition 18 {R_HI} cap18_W17Sound {pfx} = true := by")
            lines.append("  decide +kernel")
            lines.append("")
            cell_pred = (
                f"checkQuarticCellChainIgnition 18 {pfx}.lo {pfx}.hi {b_prior_lean} "
                f"{B_scen_lean} {B_lower_lean} {pdd_ctx_lean} {pfx}.hwTable {pfx}.rppTable"
            )
            emit_list_all_split_lemmas(
                lines, f"{pfx}_cells_ok", f"{pfx}.cells", cell_pred,
                len(iv["cells"]), chunk=1,
            )
            lines.append(f"private theorem {pfx}_over_ok :")
            lines.append(f"    {cell_pred} {pfx}.overflowCell = true := by")
            lines.append("  decide +kernel")
            lines.append("")
            lines.append(f"theorem {pfx}_ok :")
            lines.append(
                f"    checkWIntervalChainIgnition 18 {R_HI} cap18_W17Sound {b_prior_lean} "
                f"{B_scen_lean} {B_lower_lean} none none {pdd_ctx_lean} {pfx} = true :="
            )
            lines.append(f"  checkWIntervalChainIgnition_of_parts {pfx}_hw_ok {pfx}_rpp_ok {pfx}_cov_ok {pfx}_cells_ok {pfx}_over_ok")
            lines.append("")

        lines.append(f"noncomputable def {round_tag}_chains : List WIntervalChainIgnition := [")
        lines.append("  " + ", ".join(iv_names))
        lines.append("]")
        lines.append("")
        lines.append(f"private theorem {round_tag}_subcover :")
        lines.append(f"    checkWSubCoverQ (1 / 2) ((18 : ℚ) / 2) ({round_tag}_chains.map fun iv => (iv.lo, iv.hi)) = true := by")
        lines.append("  decide +kernel")
        lines.append("")
        lines.append(f"noncomputable def {round_tag}_round : GlobalIgnitionRound :=")
        lines.append(f"  GlobalIgnitionRound.ofChains 18 {R_HI} {B_scen_lean} {B_lower_lean} {round_tag}_chains")
        lines.append("")
        lines.append(f"private theorem {round_tag}_cover :")
        lines.append(f"    checkWCoverQuartic 18 ({round_tag}_round.regions.map fun reg => (reg.lo, reg.hi)) = true := by")
        lines.append("  decide +kernel")
        lines.append("")
        lines.append(f"private theorem {round_tag}_all_ok :")
        lines.append(
            f"    ∀ iv ∈ {round_tag}_chains, checkWIntervalChainIgnition 18 {R_HI} cap18_W17Sound "
            f"{b_prior_lean} {B_scen_lean} {B_lower_lean} none none (some (NQ_floor_18_W17Sound, facs_18_baseLcm)) iv = true := by"
        )
        lines.append("  intro iv hiv")
        lines.append(f"  simp only [{round_tag}_chains, List.mem_cons, List.not_mem_nil, or_false] at hiv")
        rfl_chain = " | ".join(["rfl"] * len(iv_names))
        lines.append(f"  rcases hiv with {rfl_chain}")
        for okn in ok_names:
            lines.append(f"  · exact {okn}")
        lines.append("")
        lines.append(f"theorem {round_tag}_regions_ok :")
        lines.append(
            f"    ∀ reg ∈ {round_tag}_round.regions, checkWRegionIgnition 18 {R_HI} cap18_W17Sound "
            f"{b_prior_lean} {B_scen_lean} {B_lower_lean} (some (NQ_floor_18_W17Sound, facs_18_baseLcm)) reg = true := by"
        )
        lines.append("  intro reg hreg")
        lines.append(f"  simp only [{round_tag}_round, GlobalIgnitionRound.ofChains, List.mem_singleton] at hreg")
        lines.append("  subst hreg")
        lines.append(f"  exact checkWRegionIgnition_uncut {round_tag}_subcover {round_tag}_all_ok")
        lines.append("")
        lines.append(f"end {round_tag}")
        lines.append("")

    for r_idx, rd in enumerate(rounds_data):
        tag = rd["tag"]
        is_last = (r_idx == len(rounds_data) - 1)
        b_name = "B_target_18_W17Sound" if is_last else f"B_{tag}_18_W17Sound"
        bp_lean = "none" if r_idx == 0 else f"(some B_{rounds_data[r_idx - 1]['tag']}_18_W17Sound)"
        bp_desc = "none" if rd["b_prior"] is None else f"some {float(rd['b_prior']):.2f}"
        emit_round_section(
            tag,
            f"§{3 + r_idx}  Global {tag} (`{len(rd['intervals'])}` Intervals, `bPrior = {bp_desc} -> B_round = {float(rd['B_round']):.2f}`)",
            bp_lean,
            b_name,
            b_name,
            rd["intervals"],
        )

    round_names = [f"{rd['tag']}_round" for rd in rounds_data]
    proof_term = "le_rfl"
    for rd in reversed(rounds_data):
        tag = rd["tag"]
        proof_term = f"⟨by decide, by decide, le_rfl, {tag}_cover, {tag}_regions_ok, {proof_term}⟩"

    lines.extend([
        f"/-! ## §{3 + len(rounds_data)}  {len(rounds_data)}-Round Global Descending `B`-Ladder Assembly -/",
        "",
        f"noncomputable def rounds_18_W17Sound : List GlobalIgnitionRound := [{', '.join(round_names)}]",
        "",
        "theorem rounds_18_W17Sound_valid :",
        "    GlobalIgnitionLadderValid 18 cap18_W17Sound",
        "      (some (NQ_floor_18_W17Sound, facs_18_baseLcm)) B_target_18_W17Sound none rounds_18_W17Sound :=",
        f"  {proof_term}",
        "",
        f"/-! ## §{4 + len(rounds_data)}  Prime Certificates (`p_gt_19`, `p_ge_211`, `p_ge_331`) & Flagship Unconditional Endpoints -/",
        "",
        "section Endpoints",
        "",
    ])

    for tag in ("p_gt_19", "p_ge_211", "p_ge_331"):
        pc = pcerts[tag]
        ps_str = ", ".join(str(q) for q in pc["primes"])
        lines.append(f"def primes_18_W17Sound_{tag} : List ℕ := [{ps_str}]")
        lines.append("")
        lines.append(f"def primeCert_18_W17Sound_{tag} : W17QuarticPrimeCert :=")
        lines.append(
            f"  ⟨{pc['D']}, {fmt_rat_lean(pc['B_cert'])}, primes_18_W17Sound_{tag}, "
            f"{pc['m_c']}, {pc['k_c']}, {pc['c_c']}, {pc['d_c']}, {pc['modulus']}⟩"
        )
        lines.append("")
        lines.append(f"theorem primeCert_18_W17Sound_{tag}_ok : primeCert_18_W17Sound_{tag}.check = true := by")
        lines.append("  decide +kernel")
        lines.append("")

    lines.extend([
        "/-- **General Prime-Certificate Endpoint (`lonelyRunnerPosInt_W17Sound_18_of_primeCert_gen`):**",
        "Zero `hcell`, zero `hcone`; accepts any `W17QuarticPrimeCert` and factorization `facs` whose",
        "PDD bonus products dominate `(NQ_floor_18_W17Sound, facs_18_baseLcm)`. -/",
        "theorem lonelyRunnerPosInt_W17Sound_18_of_primeCert_gen",
        "    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))",
        "    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsW15R6.genumCaps18_w15)",
        "    (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))",
        "    (hprime : pc.check = true)",
        "    (hfacs : checkDvdFacs pc.D facs = true)",
        "    (hB_cert : B_target_18_W17Sound ≤ pc.B_cert)",
        "    (hprod_ge : ∀ k, 2 ≤ k → k ≤ 18 →",
        "      NQ_floor_18_W17Sound * pddBonusList facs_18_baseLcm k ≤ pc.primes.prod * pddBonusList facs k)",
        "    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)",
        "    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →",
        "      ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :",
        "    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=",
        "  lonelyRunnerPosInt_W17Ignition_ladder_primeCert_uncond (by omega) hprev",
        "    cap18_W17Sound (hasCapSound_cap18_W17Sound hgen) rounds_18_W17Sound B_target_18_W17Sound",
        "    pc facs hprime hfacs hB_cert",
        "    (globalIgnitionLadderValid_mono_pdd hprod_ge rounds_18_W17Sound none rounds_18_W17Sound_valid)",
        "    hD hq",
        "",
        "/-- **Generic `baseLcm` Prime-Certificate Endpoint (`lonelyRunnerPosInt_W17Sound_18_of_primeCert`):**",
        "Zero `hcell`, zero `hcone`! Automatically proves `NQ_floor_18_W17Sound ≤ pc.primes.prod` for ANY",
        "`pc : W17QuarticPrimeCert` with `pc.D = 232792560`, `pc.check = true`, and `B_target ≤ pc.B_cert`. -/",
        "theorem lonelyRunnerPosInt_W17Sound_18_of_primeCert",
        "    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))",
        "    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsW15R6.genumCaps18_w15)",
        "    (pc : W17QuarticPrimeCert)",
        "    (hD_eq : pc.D = 232792560)",
        "    (hprime : pc.check = true)",
        "    (hB_cert : B_target_18_W17Sound ≤ pc.B_cert)",
        "    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)",
        "    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →",
        "      ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :",
        "    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) := by",
        "  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime",
        "  have hNQ_eq : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by",
        "    simpa using List.prod_toFinset id hpc.1",
        "  have hlog_pc : (B_target_18_W17Sound : ℝ) < Real.log ((232792560 * pc.primes.prod : ℕ) : ℝ) := by",
        "    have h1 := lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2",
        "    rwa [hD_eq, hNQ_eq] at h1",
        "  have hlog_lt : Real.log ((232792560 * NQ_floor_18_W17Sound : ℕ) : ℝ) <",
        "      Real.log ((232792560 * pc.primes.prod : ℕ) : ℝ) :=",
        "    lt_trans log_NQ_floor_18_lt_B_target hlog_pc",
        "  have hmul_le : 232792560 * NQ_floor_18_W17Sound ≤ 232792560 * pc.primes.prod := by",
        "    by_contra hnot",
        "    push Not at hnot",
        "    have hpc_pos : 0 < 232792560 * pc.primes.prod := by",
        "      have hN_pos : 0 < pc.modulus := by",
        "        unfold W17QuarticPrimeCert.check checkPrimeCert at hprime",
        "        simp only [Bool.and_eq_true, decide_eq_true_eq] at hprime",
        "        exact hprime.1.1.1.1.1.2.2",
        "      have hEq : 232792560 * pc.primes.prod = pc.modulus := by",
        "        have := hpc.2.2.1; rwa [hD_eq, hNQ_eq] at this",
        "      omega",
        "    have hge := Real.log_le_log (Nat.cast_pos.mpr hpc_pos) (Nat.cast_le.mpr hnot.le)",
        "    linarith",
        "  have hNQ_le : NQ_floor_18_W17Sound ≤ pc.primes.prod :=",
        "    Nat.le_of_mul_le_mul_left hmul_le (by omega)",
        "  exact lonelyRunnerPosInt_W17Sound_18_of_primeCert_gen hprev hgen pc facs_18_baseLcm hprime",
        "    (by rw [hD_eq]; exact facs_18_baseLcm_ok) hB_cert",
        "    (fun k _ _ => Nat.mul_le_mul_right _ hNQ_le)",
        "    (by rw [hD_eq]; exact hD) hq",
        "",
        "/-- **Generic `baseLcm` `PrimeGate` Endpoint (`lonelyRunnerPosInt_W17Sound_18_of_primeCert_noImproper`):**",
        "Automatically discharges `hq` via `PrimeGate.dvd_speedProd_of_not_hasLR_of_no_improper_succ`. -/",
        "theorem lonelyRunnerPosInt_W17Sound_18_of_primeCert_noImproper",
        "    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))",
        "    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsW15R6.genumCaps18_w15)",
        "    (pc : W17QuarticPrimeCert)",
        "    (hD_eq : pc.D = 232792560)",
        "    (hprime : pc.check = true)",
        "    (hB_cert : B_target_18_W17Sound ≤ pc.B_cert)",
        "    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)",
        "    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin 18 → ℕ, ¬ isImproper 19 q w) :",
        "    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) := by",
        "  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime",
        "  have hNQ_eq : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by",
        "    simpa using List.prod_toFinset id hpc.1",
        "  have hlog_pc : (B_target_18_W17Sound : ℝ) < Real.log ((232792560 * pc.primes.prod : ℕ) : ℝ) := by",
        "    have h1 := lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2",
        "    rwa [hD_eq, hNQ_eq] at h1",
        "  have hlog_lt : Real.log ((232792560 * NQ_floor_18_W17Sound : ℕ) : ℝ) <",
        "      Real.log ((232792560 * pc.primes.prod : ℕ) : ℝ) :=",
        "    lt_trans log_NQ_floor_18_lt_B_target hlog_pc",
        "  have hmul_le : 232792560 * NQ_floor_18_W17Sound ≤ 232792560 * pc.primes.prod := by",
        "    by_contra hnot",
        "    push Not at hnot",
        "    have hpc_pos : 0 < 232792560 * pc.primes.prod := by",
        "      have hN_pos : 0 < pc.modulus := by",
        "        unfold W17QuarticPrimeCert.check checkPrimeCert at hprime",
        "        simp only [Bool.and_eq_true, decide_eq_true_eq] at hprime",
        "        exact hprime.1.1.1.1.1.2.2",
        "      have hEq : 232792560 * pc.primes.prod = pc.modulus := by",
        "        have := hpc.2.2.1; rwa [hD_eq, hNQ_eq] at this",
        "      omega",
        "    have hge := Real.log_le_log (Nat.cast_pos.mpr hpc_pos) (Nat.cast_le.mpr hnot.le)",
        "    linarith",
        "  have hNQ_le : NQ_floor_18_W17Sound ≤ pc.primes.prod :=",
        "    Nat.le_of_mul_le_mul_left hmul_le (by omega)",
        "  exact lonelyRunnerPosInt_W17Ignition_ladder_primeCert_noImproper_uncond (by omega) hprev",
        "    cap18_W17Sound (hasCapSound_cap18_W17Sound hgen) rounds_18_W17Sound B_target_18_W17Sound",
        "    pc facs_18_baseLcm hprime (by rw [hD_eq]; exact facs_18_baseLcm_ok) hB_cert",
        "    (globalIgnitionLadderValid_mono_pdd (fun k _ _ => Nat.mul_le_mul_right _ hNQ_le)",
        "      rounds_18_W17Sound none rounds_18_W17Sound_valid)",
        "    (by rw [hD_eq]; exact hD) hnoImp",
        "",
    ])

    for tag in ("p_gt_19", "p_ge_211", "p_ge_331"):
        pc = pcerts[tag]
        lines.extend([
            f"/-- **100%-Sound Zero-`hcell` Zero-`hcone` Endpoint (`lonelyRunnerPosInt_W17Sound_18_{tag}`):**",
            f"Track `G` `baseLcm` (`D = 232792560`, `B_target = {float(B_target):.2f}`, `{len(pc['primes'])}` primes in `[{pc['primes'][0]}..{pc['primes'][-1]}]`). -/",
            f"theorem lonelyRunnerPosInt_W17Sound_18_{tag}",
            "    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))",
            "    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsW15R6.genumCaps18_w15)",
            "    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → 232792560 ∣ speedProd v)",
            f"    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →",
            f"      ∀ q ∈ primes_18_W17Sound_{tag}.toFinset, q ∣ speedProd v) :",
            "    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=",
            f"  lonelyRunnerPosInt_W17Sound_18_of_primeCert hprev hgen primeCert_18_W17Sound_{tag}",
            f"    rfl primeCert_18_W17Sound_{tag}_ok le_rfl hD hq",
            "",
        ])

    lines.extend([
        "end Endpoints",
        "",
        "end LonelyRunner.StagedCellsW17Sound19",
        "",
    ])

    out_path.write_text("\n".join(lines))


# ==============================================================================
# 10. Adaptive `0`-TC `W`-Grid Builder & Main CLI
# ==============================================================================


def build_final_grid_q() -> List[Tuple[Fraction, Fraction]]:
    """Minimal clean small-denominator rational `0`-TC `W`-grid covering `[1/2, 9]` (32 ivs, exact `.tang` `B_s1 <= 560.757`)."""
    pts: List[Fraction] = [
        Fraction(1, 2), Fraction(5, 8), Fraction(3, 4), Fraction(33, 40), Fraction(9, 10),
        Fraction(19, 20), Fraction(1, 1), Fraction(41, 40), Fraction(49, 40), Fraction(11, 8),
        Fraction(29, 20), Fraction(61, 40), Fraction(67, 40), Fraction(73, 40), Fraction(77, 40),
        Fraction(81, 40), Fraction(17, 8), Fraction(89, 40), Fraction(93, 40),
        Fraction(19, 8), Fraction(97, 40), Fraction(99, 40), Fraction(101, 40),
        Fraction(21, 8), Fraction(111, 40), Fraction(117, 40), Fraction(123, 40),
        Fraction(133, 40), Fraction(29, 8), Fraction(33, 8), Fraction(41, 8),
        Fraction(57, 8), Fraction(9, 1),
    ]
    assert pts[0] == Fraction(1, 2) and pts[-1] == Fraction(9, 1)
    assert all(pts[i] < pts[i + 1] for i in range(len(pts) - 1))
    return list(zip(pts[:-1], pts[1:]))


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Emit 100%-sound zero-hcell zero-hcone W17Quartic k=19 certificate to Lean 4."
    )
    parser.add_argument("--out", type=str, default=str(OUT_LEAN_DEFAULT), help="Output Lean file path")
    parser.add_argument("--workers", type=int, default=4, help="Parallel worker processes (hard-capped at 4)")
    parser.add_argument("--b-target", type=str, default="56078/100", help="Target rational B_target (<= 560.80)")
    args = parser.parse_args()

    workers = max(1, min(4, args.workers))
    B_target = Fraction(args.b_target)
    assert B_target <= Fraction(56080, 100), f"B_target {float(B_target)} exceeds 560.80!"

    # Clean compact NQ_floor = coeff * 10^233 strictly below exp(B_target) / D_BASE_LCM
    exp_sub = math.exp(float(B_target) - math.log(D_BASE_LCM) - 233.0 * math.log(10.0))
    coeff = int(math.floor(exp_sub))
    while math.log(D_BASE_LCM * coeff * (10 ** 233)) >= float(B_target) - 0.002:
        coeff -= 1
    NQ_floor = coeff * (10 ** 233)
    nq_log_cert = synthesize_rat_log_cert(2, Fraction(D_BASE_LCM * NQ_floor, 1), B_target)
    assert check_rat_log_cert_q(2, Fraction(D_BASE_LCM * NQ_floor, 1), B_target, nq_log_cert)

    t0 = time.time()
    print(
        f"=== Emitting 100%-Sound k=19 (n=18) W17Quartic Ignition Certificate ===\n"
        f"  13-Round Zero-pddLadder Global B-Ladder: none -> 692 -> 668 -> 652 -> 638 -> 626 -> 614 -> 604 -> 595 -> 587 -> 579 -> 572 -> 564 -> {float(B_target):.4f} ({B_target})\n"
        f"  NQ_floor = {coeff} * 10^233 (log(D*NQ_floor) = {math.log(D_BASE_LCM * NQ_floor):.5f})\n"
        f"  workers  = {workers} (capped <= 4)",
        flush=True,
    )

    coarse5: List[Tuple[Fraction, Fraction]] = [
        (Fraction(1, 2), Fraction(3, 4)),
        (Fraction(3, 4), Fraction(5, 4)),
        (Fraction(5, 4), Fraction(2, 1)),
        (Fraction(2, 1), Fraction(4, 1)),
        (Fraction(4, 1), Fraction(9, 1)),
    ]
    coarse6: List[Tuple[Fraction, Fraction]] = [
        (Fraction(1, 2), Fraction(3, 4)),
        (Fraction(3, 4), Fraction(1, 1)),
        (Fraction(1, 1), Fraction(3, 2)),
        (Fraction(3, 2), Fraction(5, 2)),
        (Fraction(5, 2), Fraction(4, 1)),
        (Fraction(4, 1), Fraction(6, 1)),
        (Fraction(6, 1), Fraction(9, 1)),
    ]
    round_specs: List[Tuple[str, Optional[Fraction], Fraction, List[Tuple[Fraction, Fraction]]]] = [
        ("Round0", None, Fraction(692, 1), coarse5),
        ("Round1", Fraction(692, 1), Fraction(668, 1), coarse5),
        ("Round2", Fraction(668, 1), Fraction(652, 1), coarse5),
        ("Round3", Fraction(652, 1), Fraction(638, 1), coarse5),
        ("Round4", Fraction(638, 1), Fraction(626, 1), coarse5),
        ("Round5", Fraction(626, 1), Fraction(614, 1), coarse5),
        ("Round6", Fraction(614, 1), Fraction(604, 1), coarse5),
        ("Round7", Fraction(604, 1), Fraction(595, 1), coarse5),
        ("Round8", Fraction(595, 1), Fraction(587, 1), coarse5),
        ("Round9", Fraction(587, 1), Fraction(579, 1), coarse5),
        ("Round10", Fraction(579, 1), Fraction(572, 1), coarse6),
        ("Round11", Fraction(572, 1), Fraction(564, 1), coarse6),
        ("Round12", Fraction(564, 1), B_target, build_final_grid_q()),
    ]

    def run_pool(label: str, tasks: List[Any]) -> List[Dict[str, Any]]:
        results: List[Dict[str, Any]] = []
        if workers > 1:
            with ProcessPoolExecutor(max_workers=workers) as ex:
                futs = {ex.submit(synthesize_interval_worker, t): t for t in tasks}
                for fut in as_completed(futs):
                    iv = fut.result()
                    results.append(iv)
                    s = iv["stats"]
                    print(
                        f"  [{label} i{iv['idx']:02d}/{len(tasks)}] W=[{float(iv['lo']):.3f},{float(iv['hi']):.3f}] "
                        f"cells={s['n_cells']:2d} rpp={s['n_rpp']:2d} mids={s['n_mids']:2d} hkz3={s['n_hkz3']} ({s['sec']}s)",
                        flush=True,
                    )
        else:
            for t in tasks:
                iv = synthesize_interval_worker(t)
                results.append(iv)
                s = iv["stats"]
                print(
                    f"  [{label} i{iv['idx']:02d}/{len(tasks)}] W=[{float(iv['lo']):.3f},{float(iv['hi']):.3f}] "
                    f"cells={s['n_cells']:2d} rpp={s['n_rpp']:2d} mids={s['n_mids']:2d} hkz3={s['n_hkz3']} ({s['sec']}s)",
                    flush=True,
                )
        results.sort(key=lambda iv: iv["idx"])
        return results

    rounds_data: List[Dict[str, Any]] = []
    for tag, bp, b_rd, grid in round_specs:
        t_rd = time.time()
        tasks = [(i, lo, hi, bp, b_rd, b_rd, NQ_floor) for i, (lo, hi) in enumerate(grid)]
        ivs = run_pool(tag, tasks)
        n_c = sum(iv["stats"]["n_cells"] for iv in ivs)
        n_m = sum(iv["stats"]["n_mids"] for iv in ivs)
        n_h = sum(iv["stats"]["n_hkz3"] for iv in ivs)
        n_sp = sum(
            len(w["row"]["splitCerts"])
            for iv in ivs
            for c in list(iv["cells"]) + [iv["overflowCell"]]
            for st in (list(c["steps"]) + [s for rd in c["rounds"] for s in rd["steps"]])
            for a in st["advances"]
            for _, w in a["s2Certs"]
            if w["kind"] in ("dmax", "pdd")
        )
        print(
            f"[{tag}] {len(ivs)} intervals verified in {time.time() - t_rd:.1f}s "
            f"(cells={n_c}, per_cell_mids={n_m}, hkz3={n_h}, splits={n_sp})",
            flush=True,
        )
        rounds_data.append({"tag": tag, "b_prior": bp, "B_round": b_rd, "intervals": ivs})

    # Build Prime Certificates (p_gt_19, p_ge_211, p_ge_331)
    pcerts = {
        "p_gt_19": build_prime_cert(D_BASE_LCM, B_target, 23),
        "p_ge_211": build_prime_cert(D_BASE_LCM, B_target, 211),
        "p_ge_331": build_prime_cert(D_BASE_LCM, B_target, 331),
    }
    for tag, pc in pcerts.items():
        assert NQ_floor <= pc["primes_prod"], f"NQ_floor > primes_prod for {tag}"
        print(
            f"[PrimeCert {tag:8s}] {len(pc['primes']):3d} primes in [{pc['primes'][0]}..{pc['primes'][-1]}], "
            f"log(N)={pc['log_N']:.4f} > {float(B_target):.4f} (k_c={pc['k_c']})",
            flush=True,
        )

    out_path = Path(args.out)
    emit_lean_file(out_path, B_target, NQ_floor, nq_log_cert, rounds_data, pcerts)
    # Count exact total steps, splits, and witness kinds across all rounds
    tot_steps = 0
    tot_splits = 0
    wk_counts: Dict[str, int] = {}
    for rd in rounds_data:
        for iv in rd["intervals"]:
            for c in list(iv["cells"]) + [iv["overflowCell"]]:
                all_st = list(c["steps"])
                for crd in c["rounds"]:
                    all_st.extend(crd["steps"])
                tot_steps += len(all_st)
                for st in all_st:
                    for a in st["advances"]:
                        for _, w in a["s2Certs"]:
                            k = w["kind"]
                            wk_counts[k] = wk_counts.get(k, 0) + 1
                            if k in ("dmax", "pdd"):
                                tot_splits += len(w["row"]["splitCerts"])
                            elif k == "pddLadder":
                                tot_splits += sum(len(b["splitCerts"]) for b in w["row"]["buckets"])
    size_kb = out_path.stat().st_size / 1024.0
    n_lines = out_path.read_text().count("\n")
    print(
        f"\n[Summary] total_steps={tot_steps}, total_lagrange_splits={tot_splits}, witnesses={wk_counts}\n"
        f"Wrote {out_path} ({n_lines} lines, {size_kb:.1f} KiB) in {time.time() - t0:.1f}s.",
        flush=True,
    )


if __name__ == "__main__":
    main()
