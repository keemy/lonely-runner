#!/usr/bin/env python3
"""100%-Sound, Zero-hcell, Zero-hcone W17Quartic Certificate Emitter for k = 12, 13, 14, 15.

Emits pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`)
`QuarticIgnitionBridge` certificates (30-tangent `R++` + `L5b` coloop-complement + `L5a` `W`-complement):
  - LonelyRunner/Sieve/StagedCellsW17Sound12.lean (n = 11, Track P, pure-kernel SpecCone+Hadamard, r_hi = 8)
  - LonelyRunner/Sieve/StagedCellsW17Sound13.lean (n = 12, Track G, SpecConeSound + genumCaps12_deg2, r_hi = 9)
  - LonelyRunner/Sieve/StagedCellsW17Sound14.lean (n = 13, Track G, SpecConeSound + genumCaps13_deg2, r_hi = 9)
  - LonelyRunner/Sieve/StagedCellsW17Sound15.lean (n = 14, Track G, SpecConeSound + genumCaps14_deg2, r_hi = 9)

Every emitted certificate is self-verified bit-for-bit against exact Python `Fraction` mirrors
of all Lean `Bool` checkers before writing Lean source.

Python 3.9+ standard library only.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import math
from pathlib import Path
import re
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple


REPO_ROOT = Path(__file__).resolve().parent.parent
SIEVE_DIR = REPO_ROOT / "LonelyRunner" / "Sieve"

# Exact Lean constants
HKZ3_SCALE = 100_000_000
HKZ3_CERT_NUM16 = [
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
HKZ3_CERT_DEN16 = [1, 12, 1250, 2500, 250, 10000] + [1] * 10

E_LO_NUM = 2718281828
E_LO_DEN = 1000000000
E_HI_NUM = 13591409143
E_HI_DEN = 5000000000

BASE_LCM: Dict[int, int] = {
    11: 263450880,   # lcm(27720, 256, 243, 121)
    12: 4047563520,  # lcm(360360, 256, 243, 169)
    13: 11531520,    # lcm(360360, 256)
    14: 565044480,   # lcm(360360, 256, 343)
}

BASE_FACS: Dict[int, List[Tuple[int, int]]] = {
    11: [(2, 8), (3, 5), (5, 1), (7, 1), (11, 2)],
    12: [(2, 8), (3, 5), (5, 1), (7, 1), (11, 1), (13, 2)],
    13: [(2, 8), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)],
    14: [(2, 8), (3, 2), (5, 1), (7, 3), (11, 1), (13, 1)],
}

R_HI_MAP: Dict[int, int] = {
    11: 8,
    12: 9,
    13: 9,
    14: 9,
}

TARGET_B_MAP: Dict[int, Fraction] = {
    11: Fraction(16960, 100),  # D_eff = lcm(27720, 256, 243, 121)
    12: Fraction(20770, 100),  # D_eff = lcm(360360, 256, 243, 169)
    13: Fraction(25162, 100),  # D_eff = lcm(360360, 256)
    14: Fraction(30168, 100),  # D_eff = lcm(360360, 256, 343)
}

# PDD lower threshold B_pdd == B_target (strictly below RustTrustV2.bundleCert_W17_k{12..15}.B_cert)
PDD_B_MAP: Dict[int, Fraction] = dict(TARGET_B_MAP)

SUBSET_DMAX_TABLE: Dict[int, List[int]] = {
    11: [1, 1, 2, 4, 14, 104],
    12: [1, 1, 2, 4, 14, 63],
    13: [1, 1, 2, 4, 9, 36, 288],
    14: [1, 1, 2, 4, 9, 36, 288],
}

# Exact pure-kernel SpecCone caps for n = 11 (k = 12, r = 2..8), verified by checkCapRowRangeConeUltra 11 r 1464 1000
K12_SCCONE11_CAPS: List[Tuple[int, int, int]] = [
    (2, 4, 9), (2, 5, 15), (2, 6, 15), (2, 7, 15), (2, 8, 15), (2, 9, 15), (2, 10, 15), (2, 11, 15),
    (3, 4, 27), (3, 5, 45), (3, 6, 125), (3, 7, 125), (3, 8, 147), (3, 9, 147), (3, 10, 147), (3, 11, 165),
    (4, 5, 135), (4, 6, 625), (4, 7, 875), (4, 8, 1225), (4, 9, 1323), (4, 10, 1701), (4, 11, 1701),
    (5, 6, 3125), (5, 7, 4375), (5, 8, 8575), (5, 9, 16807), (5, 10, 19683), (5, 11, 19683),
    (6, 7, 21875), (6, 8, 60025), (6, 9, 151263), (6, 10, 177147), (6, 11, 321489),
    (7, 8, 420175), (7, 9, 1058841), (7, 10, 1594323), (7, 11, 4782969),
    (8, 9, 9 * (7 ** 7)), (8, 10, 9 ** 8), (8, 11, 11 * (9 ** 7)),
]


def max_odd_le(n: int) -> int:
    return n if (n % 2 == 1) else (n - 1)


def fmt_rat_lean(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"({q.numerator} : ℚ) / {q.denominator}"


def compact_rat_upper(q: Fraction, max_den: int = 100000) -> Fraction:
    """Return a compact rational >= q with small numerator/denominator."""
    if q <= 0:
        return Fraction(0)
    if q.denominator <= max_den and q.numerator.bit_length() <= 48:
        return q
    # Binary / decimal power scaling to preserve ~5-6 significant digits cleanly
    qf = float(q)
    if qf <= 0.0:
        return q
    exp2 = int(math.floor(math.log2(qf)))
    shift = 20 - exp2
    if shift >= 0:
        den = 1 << shift
        num = (q.numerator * den + q.denominator - 1) // q.denominator
        cand = Fraction(num, den)
    else:
        scale = 1 << (-shift)
        num = (q.numerator + q.denominator * scale - 1) // (q.denominator * scale)
        cand = Fraction(num * scale, 1)
    assert cand >= q
    return cand


def compact_rat_lower(q: Fraction, bits: int = 20) -> Fraction:
    """Return a compact positive rational <= q."""
    if q <= 0:
        return Fraction(0)
    qf = float(q)
    exp2 = int(math.floor(math.log2(qf)))
    shift = bits - exp2
    if shift >= 0:
        den = 1 << shift
        num = (q.numerator * den) // q.denominator
        if num <= 0:
            return q
        cand = Fraction(num, den)
    else:
        scale = 1 << (-shift)
        num = q.numerator // (q.denominator * scale)
        if num <= 0:
            return q
        cand = Fraction(num * scale, 1)
    assert cand <= q
    return cand


# ==============================================================================
# 1. Exact Cap Table Parsers (matching Lean `SpecConeSound` + `GenumCapsDeg2Low`)
# ==============================================================================


def parse_cell_cap_list(lean_path: Path, def_name: str) -> Dict[Tuple[int, int], int]:
    txt = lean_path.read_text(encoding="utf-8")
    m = re.search(rf"def\s+{re.escape(def_name)}\b.*?\[\s*(.*?)\s*\]", txt, re.S)
    if not m:
        raise ValueError(f"Could not find {def_name} in {lean_path}")
    out: Dict[Tuple[int, int], int] = {}
    for rm in re.finditer(r"\{\s*r\s*:=\s*(\d+)\s*,\s*a\s*:=\s*(\d+)\s*,\s*maxg\s*:=\s*(\d+)\s*\}", m.group(1)):
        out[(int(rm.group(1)), int(rm.group(2)))] = int(rm.group(3))
    return out


def parse_sc_cap_cone(n: int) -> Dict[Tuple[int, int], int]:
    txt = (SIEVE_DIR / "RelationCapsSpecCone.lean").read_text(encoding="utf-8")
    m = re.search(rf"def\s+scCapCone{n}\s*\(r a : ℕ\)\s*:\s*ℕ\s*:=(.*?)(?:\n\n|\n(?:def|theorem|private|end)\s)", txt, re.S)
    if not m:
        raise ValueError(f"Could not find scCapCone{n}")
    out: Dict[Tuple[int, int], int] = {}
    for row_m in re.finditer(r"\|\s*(\d+)\s*=>\s*lookupCap\s+a\s*\[([^\]]*)\]", m.group(1)):
        r = int(row_m.group(1))
        for pair_m in re.finditer(r"\(\s*(\d+)\s*,\s*(\d+)\s*\)", row_m.group(2)):
            out[(r, int(pair_m.group(1)))] = int(pair_m.group(2))
    if not out:
        raise ValueError(f"Parsed 0 entries from scCapCone{n}")
    return out


def load_deg2_caps_for_n(n: int) -> Dict[Tuple[int, int], int]:
    """Exact bit-for-bit mirror of `GenumCapsDeg2Low.genumCaps{n}_deg2`."""
    caps = parse_cell_cap_list(SIEVE_DIR / "GenumCapsLow.lean", f"genumCaps{n}_clean")
    updates: Dict[int, Dict[Tuple[int, int], int]] = {
        11: {(3, 6): 49, (4, 6): 349},
        12: {(3, 6): 45, (4, 6): 225},
        13: {(3, 5): 24, (4, 5): 0, (4, 6): 225},
        14: {(3, 6): 0, (4, 6): 133, (4, 7): 179},
    }
    for key, val in updates.get(n, {}).items():
        if key in caps:
            caps[key] = val
    extra = parse_cell_cap_list(SIEVE_DIR / "GenumCapsDeg2Low.lean", f"genumCapsExtra{n}")
    for key, val in extra.items():
        if key not in caps:
            caps[key] = val
    return caps


def get_sound_cap_dict(n: int) -> Dict[Tuple[int, int], int]:
    """Exact bit-for-bit mirror of `cap{n}Sound r a` for 1 <= r <= r_hi, r+1 <= a <= n."""
    r_hi = R_HI_MAP[n]
    caps: Dict[Tuple[int, int], int] = {}
    if n == 11:
        sc11 = {(r, a): d for (r, a, d) in K12_SCCONE11_CAPS}
        for r in range(1, r_hi + 1):
            for a in range(r + 1, n + 1):
                had = a ** r
                sc = sc11.get((r, a), 0)
                caps[(r, a)] = min(had, sc)
        return caps

    sc_cone = parse_sc_cap_cone(n)
    deg2 = load_deg2_caps_for_n(n)
    for r in range(1, r_hi + 1):
        for a in range(r + 1, n + 1):
            if (r, a) in deg2:
                caps[(r, a)] = deg2[(r, a)]
            elif n == 12:
                # cap12LowElim zeroes r=1 and (2, 3); scCapCone12 covers 3<=r<=9
                if r == 1 or (r == 2 and a == 3):
                    caps[(r, a)] = 0
                elif 3 <= r <= 9:
                    caps[(r, a)] = sc_cone.get((r, a), 0)
                else:
                    caps[(r, a)] = a ** r
            else:
                # n = 13, 14: scCapCone{n}Full zeroes r <= 2 and uses scCapCone{n} on 3<=r<=9
                if r <= 2:
                    caps[(r, a)] = 0
                else:
                    caps[(r, a)] = sc_cone.get((r, a), 0)
    return caps


# ==============================================================================
# 2. Exact Quartic Metric & Flag Arithmetic (matching Lean `QuarticSharpCore` + `Staged`)
# ==============================================================================


def flag_B(n: int, j: int) -> Fraction:
    return Fraction(2 * j, (n + 1) * (n + 1 - j)) ** 2


def flag_C(n: int, j: int) -> Fraction:
    return flag_B(n, j) - flag_B(n, j - 1)


def flag_K(n: int) -> Fraction:
    p = Fraction(1)
    for j in range(1, n):
        p *= flag_C(n, j)
    return p


def flag_tau(n: int, r: int) -> Fraction:
    p = Fraction(1)
    for j in range(n - r, n):
        p *= flag_C(n, j)
    return p


def flag_F0(n: int, j: int) -> Fraction:
    return flag_B(n, j)


def speed_weight_quartic_tq(t: Fraction) -> Fraction:
    return Fraction(1) + t


def rpp_w_quartic_tq(t: Fraction) -> Fraction:
    return (t ** 8) / (Fraction(1) + t)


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
    if w_den <= 2 * w_num:
        return m_grid
    m7 = m_grid ** 7
    wn_m7 = w_num * m7
    lo, hi = 0, m_grid
    for _ in range(15):
        if hi <= lo:
            return hi
        mid = (lo + hi) // 2
        if wn_m7 * (m_grid + mid) <= (mid ** 8) * w_den:
            hi = mid
        else:
            lo = mid + 1
    return hi


def q_quartic_of_w_up_q(m_grid: int, w_target: Fraction) -> Fraction:
    if m_grid == 0:
        return Fraction(2)
    if w_target <= 0:
        return Fraction(1)
    m = find_t_ceil_w_quartic(m_grid, w_target.numerator, w_target.denominator)
    return Fraction(m_grid + m, m_grid)


def q_prod_cap_w_quartic(m_grid: int, w_hi: Fraction, j: int) -> Fraction:
    if j == 0:
        return Fraction(1)
    if j == 1:
        return Fraction(2)
    w_avg = (w_hi - Fraction(1, 2)) / Fraction(j - 1)
    w_cap = max(Fraction(0), min(Fraction(1, 2), w_avg))
    return Fraction(2) * (q_quartic_of_w_up_q(m_grid, w_cap) ** (j - 1))


def th2_quartic_w(m_grid: int, j: int, w_hi: Fraction, fj: Fraction, eta_sq: Fraction = Fraction(1)) -> Fraction:
    return q_prod_cap_w_quartic(m_grid, w_hi, j) * ((fj / Fraction(j)) ** j) / eta_sq


def pdd_exp_nat(vp: int, k: int) -> int:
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


# ==============================================================================
# 3. Exact `QuarticHWEntry` Synthesizer (`DirectW`/`SchurW` x `Pos`/`Neg`)
# ==============================================================================


def _rat_floor(x: float, den: int) -> Fraction:
    return Fraction(math.floor(x * den), den)


def _rat_ceil(x: float, den: int) -> Fraction:
    return Fraction(math.ceil(x * den), den)


def _bracket_log_rat(num: int, den: int) -> Tuple[Fraction, Fraction, int]:
    """Compact rational bracket `(lo, hi, K)` certified by `taylorExpNegLoStepQ` and `taylorExpLoQ`."""
    if num == den:
        return Fraction(0, 1), Fraction(0, 1), 1
    val = math.log(num / den)
    k_steps = max(4, int(math.ceil(val / 0.25)))
    B = Fraction(num, den)
    scale = 2000 if val >= 3.0 else 10000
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


def check_quartic_bot_calculus_neg(
    n: int, d_num: int, d_den: int, cb_num: int, cb_den: int, ci_num: int, ci_den: int, c: Dict[str, Any]
) -> bool:
    """Bit-for-bit exact mirror of `QuarticSharpCore.checkQuarticBotCalculusNeg`."""
    D = Fraction(d_num, d_den)
    cb = Fraction(cb_num, cb_den)
    ci = Fraction(ci_num, ci_den)
    mu_lo, mu_hi, k_mu = c["muLo"], c["muHi"], c["kMu"]
    tb_l, tb_r, k_b = c["tbL"], c["tbR"], c["kB"]
    ti_l, ti_r, k_i = c["tiL"], c["tiR"], c["kI"]
    if not (n > 0 and 0 < d_den <= d_num and cb_num > 0 and cb_den > 0 and ci_num > 0 and ci_den > 0):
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
    return (
        0 < tb_l <= tb_r <= 1 and hb_l <= 8 and (tb_r == 1 or 8 <= hb_r)
        and (cb ** n) * (tb_r ** 8) <= (speed_weight_quartic_tq(tb_l) ** n) * (exp_b ** n)
        and 0 < ti_l <= ti_r <= 1 and hi_l <= 8 and (ti_r == 1 or 8 <= hi_r)
        and (ci ** n) * (ti_r ** 8) <= (exp_i ** n)
    )


def check_quartic_bot_calculus_pos(
    n: int, c_num: int, c_den: int, cb_num: int, cb_den: int, ci_num: int, ci_den: int, c: Dict[str, Any]
) -> bool:
    """Bit-for-bit exact mirror of `QuarticSharpCore.checkQuarticBotCalculusPos`."""
    C = Fraction(c_num, c_den)
    cb = Fraction(cb_num, cb_den)
    lam_lo, lam_hi, k_lam = c["lamLo"], c["lamHi"], c["kLam"]
    is_mono_dec = c["isMonoDec"]
    t_l, t_r, k_b = c["tL"], c["tR"], c["kB"]
    if not (n > 0 and 0 < c_den <= c_num and cb_num > 0 and cb_den > 0 and ci_num > 0 and ci_den > 0):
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


def check_rat_le_pow_nat(r_num: int, r_den: int, b_num: int, b_den: int, exp: Fraction) -> bool:
    if not (r_num > 0 and r_den > 0 and exp >= 0):
        return False
    p, q = exp.numerator, exp.denominator
    return (r_num ** q) * (b_den ** p) <= (b_num ** p) * (r_den ** q)


def check_rat_le_w_div_pow_nat(e_num: int, e_den: int, d_num: int, d_den: int, w_end: Fraction, exp: Fraction) -> bool:
    if not (e_num > 0 and e_den > 0 and w_end > 0 and exp >= 0):
        return False
    p, q = exp.numerator, exp.denominator
    return (e_num ** q) * (d_num ** p) * (w_end.denominator ** q) <= (
        (w_end.numerator ** q) * (e_den ** q) * (d_den ** p)
    )


def synth_calc_neg_cert(
    n: int, d_num: int, d_den: int, t_den: int = 10000, c_den: int = 50000
) -> Tuple[int, int, int, int, Dict[str, Any]]:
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
        tb_l = max(Fraction(1, t_den), _rat_floor(lo, t_den))
        while n * tb_l / (1 + tb_l) + n * mu_hi * hi_quartic_q(tb_l) > 8:
            tb_l = max(Fraction(1, t_den), tb_l - Fraction(1, t_den))
        if hb_f(1.0, mu_lo_f) < 8.0:
            tb_r = Fraction(1, 1)
        else:
            lo2, hi2 = float(tb_l), 1.0
            for _ in range(50):
                mid = 0.5 * (lo2 + hi2)
                if hb_f(mid, mu_lo_f) < 8.0:
                    lo2 = mid
                else:
                    hi2 = mid
            tb_r = min(Fraction(1, 1), max(tb_l, _rat_ceil(hi2, t_den)))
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
        ti_l = max(Fraction(1, t_den), _rat_floor(lo, t_den))
        while n * mu_hi * hi_quartic_q(ti_l) > 8:
            ti_l = max(Fraction(1, t_den), ti_l - Fraction(1, t_den))
        if hi_f(1.0, mu_lo_f) < 8.0:
            ti_r = Fraction(1, 1)
        else:
            lo2, hi2 = float(ti_l), 1.0
            for _ in range(50):
                mid = 0.5 * (lo2 + hi2)
                if hi_f(mid, mu_lo_f) < 8.0:
                    lo2 = mid
                else:
                    hi2 = mid
            ti_r = min(Fraction(1, 1), max(ti_l, _rat_ceil(hi2, t_den)))
            while ti_r < 1 and n * mu_lo * hi_quartic_q(ti_r) < 8:
                ti_r = min(Fraction(1, 1), ti_r + Fraction(1, t_den))

    k_b = max(2, int(math.ceil(float(mu_lo * rpp_w_quartic_tq(tb_l)) / 0.25)))
    k_i = max(2, int(math.ceil(float(mu_lo * rpp_w_quartic_tq(ti_l)) / 0.25)))
    exp_b = taylor_exp_lo_q(k_b, mu_lo * rpp_w_quartic_tq(tb_l))
    exp_i = taylor_exp_lo_q(k_i, mu_lo * rpp_w_quartic_tq(ti_l))

    cb_f = float(speed_weight_quartic_tq(tb_l)) * float(exp_b) * (float(tb_r) ** (-8.0 / n))
    ci_f = float(exp_i) * (float(ti_r) ** (-8.0 / n))
    cb_num = max(1, int(math.floor(cb_f * c_den)))
    while (Fraction(cb_num, c_den) ** n) * (tb_r ** 8) > (speed_weight_quartic_tq(tb_l) ** n) * (exp_b ** n):
        cb_num -= 1
    ci_num = max(1, int(math.floor(ci_f * c_den)))
    while (Fraction(ci_num, c_den) ** n) * (ti_r ** 8) > (exp_i ** n):
        ci_num -= 1

    cb_fr = Fraction(cb_num, c_den)
    ci_fr = Fraction(ci_num, c_den)
    cert: Dict[str, Any] = {
        "muLo": mu_lo, "muHi": mu_hi, "kMu": k_mu,
        "tbL": tb_l, "tbR": tb_r, "kB": k_b,
        "tiL": ti_l, "tiR": ti_r, "kI": k_i,
    }
    assert check_quartic_bot_calculus_neg(n, d_num, d_den, cb_fr.numerator, cb_fr.denominator, ci_fr.numerator, ci_fr.denominator, cert)
    return cb_fr.numerator, cb_fr.denominator, ci_fr.numerator, ci_fr.denominator, cert


def synth_calc_pos_cert(
    n: int, c_num: int, c_den: int, t_den: int = 10000, cb_scale: int = 50000
) -> Tuple[int, int, int, int, Dict[str, Any]]:
    lam_lo, lam_hi, k_lam = _bracket_log_rat(c_num, c_den)
    lam_lo_f, lam_hi_f = float(lam_lo), float(lam_hi)
    C_f = c_num / c_den

    ci_num = max(1, int(math.floor((C_f ** (-0.5)) * cb_scale)))
    while (ci_num ** 2) * c_num > (cb_scale ** 2) * c_den:
        ci_num -= 1
    ci_fr = Fraction(ci_num, cb_scale)

    cb1_num = max(1, int(math.floor((2.0 * (C_f ** (-0.5))) * cb_scale)))
    while (cb1_num ** 2) * c_num > 4 * (cb_scale ** 2) * c_den:
        cb1_num -= 1

    def psi_f(t: float) -> float:
        return (t ** 7) * (64.0 + 111.0 * t + 49.0 * t * t) / (1.0 + t)

    def phi_f(t: float, lam: float) -> float:
        return n * t / (1.0 + t) - 8.0 - n * lam * (t ** 8) * (8.0 + 7.0 * t) / ((1.0 + t) ** 2)

    if lam_hi_f * psi_f(1.0) <= 1.0:
        tp_l = tp_r = Fraction(1, 1)
    else:
        lo, hi = 1e-6, 1.0
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if lam_hi_f * psi_f(mid) <= 1.0:
                lo = mid
            else:
                hi = mid
        tp_l = max(Fraction(1, t_den), _rat_floor(lo, t_den))
        while lam_hi * psi_quartic_q(tp_l) > 1:
            tp_l = max(Fraction(1, t_den), tp_l - Fraction(1, t_den))
        if lam_lo_f * psi_f(1.0) < 1.0:
            tp_r = Fraction(1, 1)
        else:
            lo2, hi2 = float(tp_l), 1.0
            for _ in range(50):
                mid = 0.5 * (lo2 + hi2)
                if lam_lo_f * psi_f(mid) < 1.0:
                    lo2 = mid
                else:
                    hi2 = mid
            tp_r = min(Fraction(1, 1), max(tp_l, _rat_ceil(hi2, t_den)))
            while tp_r < 1 and lam_lo * psi_quartic_q(tp_r) < 1:
                tp_r = min(Fraction(1, 1), tp_r + Fraction(1, t_den))

    if n * tp_r / (1 + tp_r) - 8 - n * lam_lo * hi_quartic_q(tp_l) <= 0:
        cb_fr = Fraction(cb1_num, cb_scale)
        cert: Dict[str, Any] = {
            "lamLo": lam_lo, "lamHi": lam_hi, "kLam": k_lam,
            "isMonoDec": True, "tL": tp_l, "tR": tp_r, "kB": 1,
        }
        assert check_quartic_bot_calculus_pos(n, c_num, c_den, cb_fr.numerator, cb_fr.denominator, ci_fr.numerator, ci_fr.denominator, cert)
        return cb_fr.numerator, cb_fr.denominator, ci_fr.numerator, ci_fr.denominator, cert

    lo, hi = 1e-6, float(tp_l)
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        if phi_f(mid, lam_lo_f) <= 0.0:
            lo = mid
        else:
            hi = mid
    t_l = min(tp_l, max(Fraction(1, t_den), _rat_floor(lo, t_den)))
    while n * t_l / (1 + t_l) - 8 - n * lam_lo * hi_quartic_q(t_l) > 0:
        t_l = max(Fraction(1, t_den), t_l - Fraction(1, t_den))

    if phi_f(float(tp_l), lam_hi_f) < 0.0:
        t_r = Fraction(1, 1)
    else:
        lo2, hi2 = float(t_l), float(tp_l)
        for _ in range(50):
            mid = 0.5 * (lo2 + hi2)
            if phi_f(mid, lam_hi_f) < 0.0:
                lo2 = mid
            else:
                hi2 = mid
        t_r = min(Fraction(1, 1), max(t_l, _rat_ceil(hi2, t_den)))
        while t_r < 1 and n * t_r / (1 + t_r) - 8 - n * lam_hi * hi_quartic_q(t_r) < 0:
            t_r = min(Fraction(1, 1), t_r + Fraction(1, t_den))

    arg_b = lam_hi * rpp_w_quartic_tq(t_r)
    k_b = max(2, int(math.ceil(float(arg_b) / 0.25)))
    step_b = taylor_exp_neg_lo_step_q(arg_b / k_b)
    while step_b <= 0:
        k_b *= 2
        step_b = taylor_exp_neg_lo_step_q(arg_b / k_b)

    cb_box_f = float(speed_weight_quartic_tq(t_l)) * (float(step_b) ** k_b) * (float(t_r) ** (-8.0 / n))
    cb_num = min(cb1_num, max(1, int(math.floor(cb_box_f * cb_scale))))
    while (Fraction(cb_num, cb_scale) ** n) * (t_r ** 8) > (speed_weight_quartic_tq(t_l) ** n) * ((step_b ** k_b) ** n):
        cb_num -= 1
    cb_fr = Fraction(cb_num, cb_scale)
    cert = {
        "lamLo": lam_lo, "lamHi": lam_hi, "kLam": k_lam,
        "isMonoDec": False, "tL": t_l, "tR": t_r, "kB": k_b,
    }
    assert check_quartic_bot_calculus_pos(n, c_num, c_den, cb_fr.numerator, cb_fr.denominator, ci_fr.numerator, ci_fr.denominator, cert)
    return cb_fr.numerator, cb_fr.denominator, ci_fr.numerator, ci_fr.denominator, cert


def _approx_rat_lower_pow(base: Fraction, exp: Fraction, bits: int = 18) -> Fraction:
    val = float(base) ** float(exp)
    q = compact_rat_lower(Fraction(val).limit_denominator(1 << bits), bits=bits)
    while not check_rat_le_pow_nat(q.numerator, q.denominator, base.numerator, base.denominator, exp):
        q = compact_rat_lower(q * Fraction(9999, 10000), bits=bits)
    return q


def _approx_rat_lower_w_div_pow(d_q: Fraction, w_ends: Sequence[Tuple[Fraction, Fraction]], bits: int = 18) -> Fraction:
    val = min(float(w) * (float(d_q) ** (-float(e))) for (w, e) in w_ends)
    q = compact_rat_lower(Fraction(val).limit_denominator(1 << bits), bits=bits)
    while not all(check_rat_le_w_div_pow_nat(q.numerator, q.denominator, d_q.numerator, d_q.denominator, w, e) for (w, e) in w_ends):
        q = compact_rat_lower(q * Fraction(9999, 10000), bits=bits)
    return q


# Precompute a cache of calculus certs per (n, mode, num, den)
_CALC_CACHE: Dict[Tuple[int, str, int, int], Tuple[int, int, int, int, Dict[str, Any]]] = {}


def get_calc_cert(n: int, mode: str, num: int, den: int) -> Tuple[int, int, int, int, Dict[str, Any]]:
    key = (n, mode, num, den)
    if key not in _CALC_CACHE:
        if mode == "neg":
            _CALC_CACHE[key] = synth_calc_neg_cert(n, num, den)
        else:
            _CALC_CACHE[key] = synth_calc_pos_cert(n, num, den)
    return _CALC_CACHE[key]


def build_best_hw_entry(n: int, r: int, w_lo: Fraction, w_hi: Fraction) -> Dict[str, Any]:
    """Synthesize the tightest verified `QuarticHWEntry` (trying DirectW & SchurW x Pos & Neg)."""
    d_lo = w_lo - Fraction(1, 2)
    d_hi = w_hi - Fraction(1, 2)
    w_lo_f = float(w_lo)
    d_lo_f = float(d_lo)
    d_hi_f = float(d_hi)

    # Candidate lam grid in [-25, 4] via rational base D=e^{-lam} or C=e^{lam}
    neg_bases: List[Tuple[int, int]] = [
        (21, 20), (11, 10), (6, 5), (13, 10), (7, 5), (3, 2), (8, 5), (9, 5),
        (2, 1), (11, 5), (5, 2), (3, 1), (7, 2), (4, 1), (5, 1), (6, 1),
        (8, 1), (10, 1), (14, 1), (20, 1), (30, 1), (50, 1), (80, 1),
        (140, 1), (250, 1), (500, 1), (1000, 1), (2500, 1), (6000, 1),
        (15000, 1), (40000, 1), (100000, 1),
    ]
    pos_bases: List[Tuple[int, int]] = [
        (1, 1), (21, 20), (11, 10), (6, 5), (13, 10), (3, 2), (9, 5),
        (2, 1), (5, 2), (3, 1), (4, 1), (6, 1), (10, 1), (20, 1),
    ]

    # Best Schur t0 for d_lo
    best_s2 = Fraction(0)
    best_t0 = Fraction(1, 2)
    for num in range(1, 100):
        t0 = Fraction(num, 100)
        s2 = 1 + jensen_alpha_quartic_q(t0) * d_lo - (n - 1) * jensen_beta_quartic_q(t0)
        if s2 > best_s2:
            best_s2 = s2
            best_t0 = t0
    s2_lo = compact_rat_lower(best_s2, bits=16) if best_s2 > 0 else Fraction(0)

    # Fast float screen across candidates, then exact verify top ones
    cands: List[Tuple[float, str, int, int]] = []
    for d_num, d_den in neg_bases:
        cb_n, cb_d, ci_n, ci_d, _ = get_calc_cert(n, "neg", d_num, d_den)
        cb_f, ci_f = cb_n / cb_d, ci_n / ci_d
        df = d_num / d_den
        e_dir = min(w_lo_f * (df ** (-d_lo_f)), float(w_hi) * (df ** (-d_hi_f)))
        h_dir = e_dir * (cb_f ** (n - r)) * (ci_f ** (r - 1))
        cands.append((h_dir, "directNeg", d_num, d_den))
        if s2_lo > 0:
            r_hi_f = df ** (-d_hi_f)
            h_sch = float(s2_lo) * r_hi_f * (cb_f ** (n - 1 - r)) * (ci_f ** r)
            cands.append((h_sch, "schurNeg", d_num, d_den))

    for c_num, c_den in pos_bases:
        cb_n, cb_d, ci_n, ci_d, _ = get_calc_cert(n, "pos", c_num, c_den)
        cb_f, ci_f = cb_n / cb_d, ci_n / ci_d
        cf = c_num / c_den
        r_lo_f = cf ** d_lo_f
        h_dir = w_lo_f * r_lo_f * (cb_f ** (n - r)) * (ci_f ** (r - 1))
        cands.append((h_dir, "directPos", c_num, c_den))
        if s2_lo > 0:
            h_sch = float(s2_lo) * r_lo_f * (cb_f ** (n - 1 - r)) * (ci_f ** r)
            cands.append((h_sch, "schurPos", c_num, c_den))

    cands.sort(key=lambda x: x[0], reverse=True)
    best_entry: Optional[Dict[str, Any]] = None
    best_H = Fraction(0)

    for _, kind, b_num, b_den in cands[:6]:
        if kind == "directNeg":
            cb_n, cb_d, ci_n, ci_d, cert = get_calc_cert(n, "neg", b_num, b_den)
            e_min = _approx_rat_lower_w_div_pow(Fraction(b_num, b_den), [(w_lo, d_lo), (w_hi, d_hi)])
            rhs = e_min * (Fraction(cb_n, cb_d) ** (n - r)) * (Fraction(ci_n, ci_d) ** (r - 1))
            H_val = compact_rat_lower(rhs, bits=18)
            if H_val > best_H:
                assert H_val <= rhs
                best_H = H_val
                best_entry = {
                    "r": r, "H_val": H_val, "kind": "directNeg",
                    "args": (b_num, b_den, e_min.numerator, e_min.denominator, cb_n, cb_d, ci_n, ci_d),
                    "cert": cert,
                }
        elif kind == "schurNeg":
            cb_n, cb_d, ci_n, ci_d, cert = get_calc_cert(n, "neg", b_num, b_den)
            r_hi_q = _approx_rat_lower_w_div_pow(Fraction(b_num, b_den), [(Fraction(1), d_hi)])
            rhs = s2_lo * r_hi_q * (Fraction(cb_n, cb_d) ** (n - 1 - r)) * (Fraction(ci_n, ci_d) ** r)
            H_val = compact_rat_lower(rhs, bits=18)
            if H_val > best_H:
                assert H_val <= rhs
                best_H = H_val
                best_entry = {
                    "r": r, "H_val": H_val, "kind": "schurNeg",
                    "args": (best_t0.numerator, best_t0.denominator, s2_lo.numerator, s2_lo.denominator,
                             b_num, b_den, r_hi_q.numerator, r_hi_q.denominator, cb_n, cb_d, ci_n, ci_d),
                    "cert": cert,
                }
        elif kind == "directPos":
            cb_n, cb_d, ci_n, ci_d, cert = get_calc_cert(n, "pos", b_num, b_den)
            r_lo_q = _approx_rat_lower_pow(Fraction(b_num, b_den), d_lo)
            rhs = w_lo * r_lo_q * (Fraction(cb_n, cb_d) ** (n - r)) * (Fraction(ci_n, ci_d) ** (r - 1))
            H_val = compact_rat_lower(rhs, bits=18)
            if H_val > best_H:
                assert H_val <= rhs
                best_H = H_val
                best_entry = {
                    "r": r, "H_val": H_val, "kind": "directPos",
                    "args": (b_num, b_den, r_lo_q.numerator, r_lo_q.denominator, cb_n, cb_d, ci_n, ci_d),
                    "cert": cert,
                }
        elif kind == "schurPos":
            cb_n, cb_d, ci_n, ci_d, cert = get_calc_cert(n, "pos", b_num, b_den)
            r_lo_q = _approx_rat_lower_pow(Fraction(b_num, b_den), d_lo)
            rhs = s2_lo * r_lo_q * (Fraction(cb_n, cb_d) ** (n - 1 - r)) * (Fraction(ci_n, ci_d) ** r)
            H_val = compact_rat_lower(rhs, bits=18)
            if H_val > best_H:
                assert H_val <= rhs
                best_H = H_val
                best_entry = {
                    "r": r, "H_val": H_val, "kind": "schurPos",
                    "args": (best_t0.numerator, best_t0.denominator, s2_lo.numerator, s2_lo.denominator,
                             b_num, b_den, r_lo_q.numerator, r_lo_q.denominator, cb_n, cb_d, ci_n, ci_d),
                    "cert": cert,
                }

    assert best_entry is not None and best_H > 0
    return best_entry


# ==============================================================================
# 4. Exact Sound Coloop-Bounded `R++` Synthesizer (`checkRppColoopQuarticLevelBoundedQ`)
# ==============================================================================


def q_sum_upper_q(m_grid: int, has_k0: bool, k: int, w_hi: Fraction) -> Fraction:
    if k == 0:
        return Fraction(0)
    half = Fraction(1, 2)
    if has_k0:
        if k <= 1:
            return Fraction(2)
        capped = max(Fraction(0), min(half, (w_hi - half) / Fraction(k - 1)))
        return Fraction(2) + Fraction(k - 1) * q_quartic_of_w_up_q(m_grid, capped)
    capped = min(half, w_hi / Fraction(k))
    return Fraction(k) * q_quartic_of_w_up_q(m_grid, capped)


def q_h_subcell_upper_q(
    m_grid: int, case_a: bool, k: int, wf_hi: Fraction, wh_lo: Fraction, wh_hi: Fraction
) -> Fraction:
    half = Fraction(1, 2)
    if (not case_a) or wh_hi < half:
        return q_sum_upper_q(m_grid, False, k, wh_hi)
    if wf_hi - half < wh_lo:
        return q_sum_upper_q(m_grid, True, k, wh_hi)
    return max(q_sum_upper_q(m_grid, True, k, wh_hi), q_sum_upper_q(m_grid, False, k, wh_hi))


def coloop_alpha_q(lam: Fraction, wf_lo: Fraction, w_hi: Fraction) -> Fraction:
    if lam == 0:
        return -Fraction(1) / w_hi
    oml = Fraction(1) - lam
    return (lam * lam) / wf_lo - (oml * oml) / w_hi


def inter_lev_upper_q(
    j: int, s: int, rho: int, lam: Fraction, wf_lo: Fraction, wf_hi: Fraction, w_hi: Fraction, wh_lo: Fraction, wh_hi: Fraction
) -> Fraction:
    oml = Fraction(1) - lam
    oml2 = oml * oml
    one_m = Fraction(1) - oml2
    omw = max(Fraction(0), Fraction(1) - wf_lo / w_hi)
    frac_hi = min(Fraction(1), wh_hi / wf_lo) if wf_lo > 0 else Fraction(1)
    b1 = Fraction(rho) - one_m * (wh_lo / wf_hi) - oml2 * (wh_lo / w_hi)
    b2 = Fraction(j - s) + oml2 * frac_hi * omw
    return max(Fraction(0), min(b1, b2))


def check_rpp_s0_quartic_q(
    n: int, j: int, m_h: int, m_grid: int, g: Fraction, r: Fraction, w_lo: Fraction, w_hi: Fraction
) -> bool:
    if g < 0 or r < 0 or w_lo <= 0 or w_lo > w_hi:
        return False
    half = Fraction(1, 2)
    four_r2 = 4 * r * r
    q_all = q_sum_upper_q(m_grid, True, n, w_hi)
    diff_full = Fraction(j + 1) - 2 * n * g
    if diff_full < 0 or four_r2 * q_all * j > diff_full * diff_full:
        return False
    if j < 2:
        return True
    if m_h == 0:
        return False
    for rho in range(2, j + 1):
        k_max = min(n - 1, n + rho - (j + 2))
        for k in range(1, k_max + 1):
            if k + j + 2 > n + rho:
                continue
            wg_min = max(Fraction(0), w_lo - Fraction(n - k, 2))
            wg_max = min(Fraction(k, 2), w_hi)
            if wg_max < wg_min:
                continue
            diff = Fraction(rho) - 2 * k * g
            if diff < 0:
                return False
            diff2 = diff * diff
            step = (wg_max - wg_min) / m_h
            for p in range(m_h):
                wg_lo = wg_min + p * step
                wg_hi = wg_max if (p + 1 == m_h) else (wg_min + (p + 1) * step)
                q_g = q_h_subcell_upper_q(m_grid, True, k, w_hi, wg_lo, wg_hi)
                h_g = max(Fraction(0), min(Fraction(rho) - wg_lo / w_hi, Fraction(j)))
                if four_r2 * q_g * h_g > diff2:
                    return False
    return True


def check_coloop_lambda_cell_q(
    m_grid: int, n: int, j: int, s: int, m_h: int, g: Fraction, r: Fraction, w_hi: Fraction, case_a: bool,
    cell: Tuple[Fraction, Fraction, Fraction]
) -> bool:
    wf_lo, wf_hi, lam = cell
    half = Fraction(1, 2)
    k_f = n - s
    rho_f = j - s + 1
    if wf_lo < 0 or wf_lo > wf_hi or wf_hi <= 0 or lam < 0 or lam > 1:
        return False
    if lam != 0 and wf_lo <= 0:
        return False
    w_cap = max(Fraction(0), min(half, w_hi - wf_lo)) if case_a else half
    q_cap = q_quartic_of_w_up_q(m_grid, w_cap) if case_a else Fraction(2)
    rhs_col = half - g
    rhs_col2 = rhs_col * rhs_col
    r2 = r * r
    r2_qcap = r2 * q_cap
    if r2_qcap > rhs_col2:
        return False
    alpha_hi = coloop_alpha_q(lam, wf_lo, w_hi)
    if r2_qcap * (1 + w_cap * alpha_hi) > rhs_col2:
        return False
    four_r2 = 4 * r2
    q_f = q_sum_upper_q(m_grid, case_a, k_f, wf_hi)
    oml = 1 - lam
    h_f = Fraction(j - s) + oml * oml * max(Fraction(0), 1 - wf_lo / w_hi)
    diff_f = Fraction(rho_f) - 2 * k_f * g
    if diff_f < 0 or four_r2 * q_f * h_f > diff_f * diff_f:
        return False
    if j - s >= 2:
        if m_h == 0:
            return False
        for rho in range(2, j - s + 1):
            k_max = min(k_f - 1, n + rho - (j + 2))
            for k in range(1, k_max + 1):
                if k + j + 2 > n + rho:
                    continue
                wh_min = max(Fraction(0), wf_lo - Fraction(k_f - k, 2))
                wh_max = min(Fraction(k, 2), wf_hi)
                if wh_max < wh_min:
                    continue
                diff = Fraction(rho) - 2 * k * g
                if diff < 0:
                    return False
                diff2 = diff * diff
                step = (wh_max - wh_min) / m_h
                for p in range(m_h):
                    wh_lo = wh_min + p * step
                    wh_hi = wh_max if (p + 1 == m_h) else (wh_min + (p + 1) * step)
                    q_h = q_h_subcell_upper_q(m_grid, case_a, k, wf_hi, wh_lo, wh_hi)
                    h_h = inter_lev_upper_q(j, s, rho, lam, wf_lo, wf_hi, w_hi, wh_lo, wh_hi)
                    if four_r2 * q_h * h_h > diff2:
                        return False
    return True


def check_cells_cover_q(lo: Fraction, hi: Fraction, cells: Sequence[Tuple[Fraction, Fraction, Fraction]]) -> bool:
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


def check_coloop_lambda_case_q(
    m_grid: int, n: int, j: int, s: int, m_h: int, g: Fraction, r: Fraction,
    w_lo: Fraction, w_hi: Fraction, case_a: bool, cells: Sequence[Tuple[Fraction, Fraction, Fraction]]
) -> bool:
    half = Fraction(1, 2)
    k_f = n - s
    s_half = Fraction(s, 2)
    wf_min = max(half, w_lo - s_half) if case_a else max(Fraction(0), w_lo - s_half)
    wf_max = min(Fraction(k_f, 2), w_hi) if case_a else min(Fraction(k_f, 2), w_hi - half)
    return check_cells_cover_q(wf_min, wf_max, cells) and all(
        check_coloop_lambda_cell_q(m_grid, n, j, s, m_h, g, r, w_hi, case_a, c) for c in cells
    )


def check_rpp_coloop_quartic_level_bounded_q(
    n: int, j: int, s_max: int, m_h: int, m_grid: int, r: Fraction, w_lo: Fraction, w_hi: Fraction,
    coloop_rows: Sequence[Tuple[List[Tuple[Fraction, Fraction, Fraction]], List[Tuple[Fraction, Fraction, Fraction]]]]
) -> bool:
    g = Fraction(1, n + 1)
    s_cap = min(j - 1, s_max)
    rhs_col = Fraction(1, 2) - g
    if r < 0 or 2 * r * r > rhs_col * rhs_col or len(coloop_rows) < s_cap:
        return False
    if not check_rpp_s0_quartic_q(n, j, m_h, m_grid, g, r, w_lo, w_hi):
        return False
    for idx in range(s_cap):
        s = idx + 1
        ca, cb = coloop_rows[idx]
        if not (
            check_coloop_lambda_case_q(m_grid, n, j, s, m_h, g, r, w_lo, w_hi, True, ca)
            and check_coloop_lambda_case_q(m_grid, n, j, s, m_h, g, r, w_lo, w_hi, False, cb)
        ):
            return False
    return True


def _opt_lam_q(m_grid: int, g: Fraction, r: Fraction, w_hi: Fraction, case_a: bool, wf_lo: Fraction) -> Fraction:
    if wf_lo <= 0:
        return Fraction(0)
    half = Fraction(1, 2)
    w_cap = max(Fraction(0), min(half, w_hi - wf_lo)) if case_a else half
    if w_cap <= 0:
        return Fraction(1)
    q_cap = q_quartic_of_w_up_q(m_grid, w_cap) if case_a else Fraction(2)
    rhs_col2 = (half - g) ** 2
    r2_qcap = r * r * q_cap
    if r2_qcap > rhs_col2:
        return Fraction(0)
    kf = float(rhs_col2) / float(r2_qcap) - 1.0
    if kf < 0.0:
        return Fraction(0)
    wfl, whi, wc = float(wf_lo), float(w_hi), float(w_cap)
    a_c = 1.0 / wfl - 1.0 / whi
    b_c = 2.0 / whi
    c_c = -(1.0 / whi + kf / wc)
    if a_c > 1e-12:
        disc = max(0.0, b_c * b_c - 4.0 * a_c * c_c)
        lam_f = max(0.0, min(1.0, (-b_c + math.sqrt(disc)) / (2.0 * a_c)))
    else:
        lam_f = max(0.0, min(1.0, -c_c / b_c))
    for den in (32, 128, 512, 2048, 8192, 32768):
        if lam_f > 0.0 and (math.floor(lam_f * den) / den) < 0.997 * lam_f and den < 32768:
            continue
        num = math.floor(lam_f * den)
        while num >= 0:
            lq = Fraction(num, den)
            alpha = coloop_alpha_q(lq, wf_lo, w_hi)
            if r2_qcap * (1 + w_cap * alpha) <= rhs_col2:
                return lq
            num -= 1
    return Fraction(0)


def _clean_rat_in(lo_f: float, hi_f: float, wf_min: Fraction, hi: Fraction) -> Optional[Fraction]:
    if hi_f <= lo_f:
        return None
    for den in (16, 32, 64, 128, 256, 512, 1024, 4096, 16384, 65536, 262144, 1048576, 1 << 24, 1 << 30):
        n_lo = math.ceil(lo_f * den)
        n_hi = math.floor(hi_f * den)
        if n_lo <= n_hi:
            cand = Fraction(n_lo, den)
            if wf_min <= cand < hi:
                return cand
    return None


def _check_coloop_cell_fast_f64(
    m_grid: int, n: int, j: int, s: int, m_h: int, g: float, r: float, w_hi: float, case_a: bool,
    wfl: float, wfh: float, lam: float
) -> bool:
    k_f = n - s
    rho_f = j - s + 1
    w_cap = max(0.0, min(0.5, w_hi - wfl)) if case_a else 0.5
    q_cap = _q_up_f64(m_grid, w_cap) if case_a else 2.0
    rhs_col2 = (0.5 - g) ** 2
    r2 = r * r
    r2_qcap = r2 * q_cap
    if r2_qcap > rhs_col2:
        return False
    oml = 1.0 - lam
    alpha_hi = (-1.0 / w_hi) if lam == 0.0 else ((lam * lam) / wfl - (oml * oml) / w_hi)
    if r2_qcap * (1.0 + w_cap * alpha_hi) > rhs_col2:
        return False
    four_r2 = 4.0 * r2
    q_f = _q_sum_f64(m_grid, case_a, k_f, wfh)
    h_f = (j - s) + oml * oml * max(0.0, 1.0 - wfl / w_hi)
    diff_f = rho_f - 2.0 * k_f * g
    if diff_f < 0.0 or four_r2 * q_f * h_f > diff_f * diff_f:
        return False
    if j - s >= 2:
        oml2 = oml * oml
        one_m = 1.0 - oml2
        omw = max(0.0, 1.0 - wfl / w_hi)
        for rho in range(2, j - s + 1):
            k_max = min(k_f - 1, n + rho - (j + 2))
            for k in range(1, k_max + 1):
                wh_min = max(0.0, wfl - 0.5 * (k_f - k))
                wh_max = min(0.5 * k, wfh)
                if wh_max < wh_min:
                    continue
                diff = rho - 2.0 * k * g
                if diff < 0.0:
                    return False
                diff2 = diff * diff
                step = (wh_max - wh_min) / m_h
                for p in range(m_h):
                    wh_lo = wh_min + p * step
                    wh_hi = wh_max if (p + 1 == m_h) else (wh_min + (p + 1) * step)
                    q_h = _q_h_f64(m_grid, case_a, k, wfh, wh_lo, wh_hi)
                    frac_hi = min(1.0, wh_hi / wfl) if wfl > 0.0 else 1.0
                    b1 = rho - one_m * (wh_lo / wfh) - oml2 * (wh_lo / w_hi)
                    b2 = (j - s) + oml2 * frac_hi * omw
                    h_h = max(0.0, min(b1, b2))
                    if four_r2 * q_h * h_h > diff2:
                        return False
    return True


def _opt_lam_f64(m_grid: int, g: float, r: float, w_hi: float, case_a: bool, wfl: float) -> float:
    if wfl <= 0.0:
        return 0.0
    w_cap = max(0.0, min(0.5, w_hi - wfl)) if case_a else 0.5
    if w_cap <= 0.0:
        return 1.0
    q_cap = _q_up_f64(m_grid, w_cap) if case_a else 2.0
    rhs_col2 = (0.5 - g) ** 2
    r2_qcap = r * r * q_cap
    if r2_qcap > rhs_col2:
        return 0.0
    kf_v = rhs_col2 / r2_qcap - 1.0
    a_c = 1.0 / wfl - 1.0 / w_hi
    b_c = 2.0 / w_hi
    c_c = -(1.0 / w_hi + kf_v / w_cap)
    if a_c > 1e-12:
        lam = max(0.0, min(1.0, (-b_c + math.sqrt(max(0.0, b_c * b_c - 4.0 * a_c * c_c))) / (2.0 * a_c)))
    else:
        lam = max(0.0, min(1.0, -c_c / b_c))
    return lam if lam >= 1.0 else max(0.0, lam * (1.0 - 1e-11))


def build_coloop_case_greedy_q(
    m_grid: int, n: int, j: int, s: int, m_h: int, g: Fraction, r: Fraction,
    w_lo: Fraction, w_hi: Fraction, case_a: bool, max_cells: int = 14
) -> Optional[List[Tuple[Fraction, Fraction, Fraction]]]:
    half = Fraction(1, 2)
    k_f = n - s
    s_half = Fraction(s, 2)
    wf_min = max(half, w_lo - s_half) if case_a else max(Fraction(0), w_lo - s_half)
    wf_max = min(Fraction(k_f, 2), w_hi) if case_a else min(Fraction(k_f, 2), w_hi - half)
    if wf_max < wf_min:
        return []
    if wf_max == 0:
        return None
    g_f, r_f, whi_f = float(g), float(r), float(w_hi)
    rev_cells: List[Tuple[Fraction, Fraction, Fraction]] = []
    hi = wf_max
    while len(rev_cells) < max_cells:
        lam_min = _opt_lam_q(m_grid, g, r, w_hi, case_a, wf_min)
        full_c = (wf_min, hi, lam_min)
        if _check_coloop_cell_fast_f64(m_grid, n, j, s, m_h, g_f, r_f, whi_f, case_a, float(wf_min), float(hi), float(lam_min)):
            if check_coloop_lambda_cell_q(m_grid, n, j, s, m_h, g, r, w_hi, case_a, full_c):
                rev_cells.append(full_c)
                rev_cells.reverse()
                return rev_cells
        if len(rev_cells) + 1 >= max_cells:
            return None
        hi_f = float(hi)
        lo_f = float(wf_min)
        # Fast f64 binary search for leftmost feasible split point!
        if lo_f == 0.0:
            l_lo = math.log(min(1e-10, hi_f * 1e-6))
            l_hi = math.log(hi_f)
            best_f = None
            for _ in range(22):
                mid_f = math.exp(0.5 * (l_lo + l_hi))
                lm = _opt_lam_f64(m_grid, g_f, r_f, whi_f, case_a, mid_f)
                if _check_coloop_cell_fast_f64(m_grid, n, j, s, m_h, g_f, r_f, whi_f, case_a, mid_f, hi_f, lm):
                    l_hi = math.log(mid_f)
                    best_f = mid_f
                else:
                    l_lo = math.log(mid_f)
        else:
            a_lo, a_hi = lo_f, hi_f
            best_f = None
            for _ in range(18):
                mid_f = 0.5 * (a_lo + a_hi)
                lm = _opt_lam_f64(m_grid, g_f, r_f, whi_f, case_a, mid_f)
                if _check_coloop_cell_fast_f64(m_grid, n, j, s, m_h, g_f, r_f, whi_f, case_a, mid_f, hi_f, lm):
                    a_hi = mid_f
                    best_f = mid_f
                else:
                    a_lo = mid_f
        if best_f is None:
            return None
        # Pick clean rational slightly to the right of best_f and exact-verify ONCE!
        chosen: Optional[Tuple[Fraction, Fraction]] = None
        for frac in (0.04, 0.12, 0.25, 0.45, 0.70):
            cand_lo = best_f + frac * (hi_f - best_f)
            cand = _clean_rat_in(best_f, cand_lo, wf_min, hi)
            if cand is None or cand <= wf_min or cand >= hi:
                continue
            lam = _opt_lam_q(m_grid, g, r, w_hi, case_a, cand)
            if check_coloop_lambda_cell_q(m_grid, n, j, s, m_h, g, r, w_hi, case_a, (cand, hi, lam)):
                chosen = (cand, lam)
                break
        if chosen is None:
            # Exact fallback near midpoint
            cand = _clean_rat_in(best_f, 0.5 * (best_f + hi_f), wf_min, hi)
            if cand is not None and wf_min < cand < hi:
                lam = _opt_lam_q(m_grid, g, r, w_hi, case_a, cand)
                if check_coloop_lambda_cell_q(m_grid, n, j, s, m_h, g, r, w_hi, case_a, (cand, hi, lam)):
                    chosen = (cand, lam)
        if chosen is None:
            return None
        b_lo, b_lam = chosen
        rev_cells.append((b_lo, hi, b_lam))
        hi = b_lo
    return None


def try_build_rpp_entry(
    n: int, j: int, s_max: int, r: Fraction, w_lo: Fraction, w_hi: Fraction,
    m_grid: int, m_h: int, max_cells: int = 12
) -> Optional[Dict[str, Any]]:
    g = Fraction(1, n + 1)
    rhs_col = Fraction(1, 2) - g
    if r < 0 or 2 * r * r > rhs_col * rhs_col:
        return None
    if not check_rpp_s0_quartic_q(n, j, m_h, m_grid, g, r, w_lo, w_hi):
        return None
    s_cap = min(j - 1, s_max)
    rows: List[Tuple[List[Tuple[Fraction, Fraction, Fraction]], List[Tuple[Fraction, Fraction, Fraction]]]] = []
    for s in range(1, s_cap + 1):
        ca = build_coloop_case_greedy_q(m_grid, n, j, s, m_h, g, r, w_lo, w_hi, True, max_cells)
        if ca is None:
            return None
        mc_b = max(max_cells, 56) if (j - s == 1) else max(max_cells, 24)
        cb = build_coloop_case_greedy_q(m_grid, n, j, s, m_h, g, r, w_lo, w_hi, False, mc_b)
        if cb is None:
            return None
        rows.append((ca, cb))
    assert check_rpp_coloop_quartic_level_bounded_q(n, j, s_max, m_h, m_grid, r, w_lo, w_hi, rows)
    return {"kind": "grid", "j": j, "sMax": s_max, "M_H": m_h, "M_q": m_grid, "r_rad": r, "coloopRows": rows}


# Exact 30 tangent lines matching `QuarticIgnitionBridge.quarticTangentSpecs`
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
QUARTIC_TANGENTS: List[Tuple[Fraction, Fraction]] = [
    (Fraction(a_n, a_d), Fraction(b_n, b_d)) for (_, _, a_n, a_d, b_n, b_d) in QUARTIC_TANGENT_SPECS
]
QUARTIC_TANGENTS_F64: List[Tuple[float, float]] = [
    (a_n / a_d, b_n / b_d) for (_, _, a_n, a_d, b_n, b_d) in QUARTIC_TANGENT_SPECS
]


def check_quad_le_q(
    r2_4: Fraction, alpha: Fraction, b_val: Fraction, rho: Fraction, c: Fraction,
    lo: Fraction, hi: Fraction, rhs_sq: Fraction
) -> bool:
    v_lo = (alpha + b_val * lo) * (rho - c * lo)
    v_hi = (alpha + b_val * hi) * (rho - c * hi)
    if not (r2_4 * v_lo <= rhs_sq and r2_4 * v_hi <= rhs_sq):
        return False
    if c <= 0 or b_val <= 0:
        return True
    num = b_val * rho - alpha * c
    den = 2 * b_val * c
    if lo * den < num < hi * den:
        s = alpha * c + b_val * rho
        return r2_4 * s * s <= 4 * b_val * c * rhs_sq
    return True


def check_tang_quad_pair_q(
    has_k0: bool, k: int, r: Fraction, rho: Fraction, c: Fraction,
    lo: Fraction, hi: Fraction, rhs_sq: Fraction
) -> bool:
    if hi < lo:
        return True
    r2_4 = 4 * r * r
    h_max = Fraction(0) if (rho - c * lo <= 0) else (rho - c * lo)
    if r2_4 * (2 * k) * h_max <= rhs_sq:
        return True
    if has_k0 and k == 1:
        return r2_4 * (2 * h_max) <= rhs_sq
    half = Fraction(1, 2)
    for a_v, b_v in QUARTIC_TANGENTS:
        alpha = (2 + (k - 1) * a_v - b_v * half) if has_k0 else (k * a_v)
        if check_quad_le_q(r2_4, alpha, b_v, rho, c, lo, hi, rhs_sq):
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
    half = Fraction(1, 2)
    w_rem = Fraction(0) if (w_hi <= half) else (w_hi - half)
    for a_v, b_v in QUARTIC_TANGENTS:
        q_up = (2 + (k - 1) * a_v + b_v * w_rem) if has_k0 else (k * a_v + b_v * w_hi)
        if r2_4 * q_up * h_up <= rhs_sq:
            return True
    return False


def check_rpp_s0_tang_q(n: int, j: int, g: Fraction, r: Fraction, w_lo: Fraction, w_hi: Fraction) -> bool:
    if g < 0 or r < 0 or w_lo <= 0 or w_lo > w_hi:
        return False
    if 2 * n * g > j + 1:
        return False
    if not check_tang_edge_q(True, n, r, w_hi, Fraction(j), (Fraction(j + 1) - 2 * n * g) ** 2):
        return False
    half = Fraction(1, 2)
    c = Fraction(1) / w_hi
    for rho in range(2, j + 1):
        k_max = min(n - 1, n + rho - (j + 2))
        for k in range(1, k_max + 1):
            if k + j + 2 > n + rho:
                continue
            wg_min = max(Fraction(0), w_lo - Fraction(n - k, 2))
            wg_max = min(Fraction(k, 2), w_hi)
            if wg_max < wg_min:
                continue
            if 2 * k * g > rho:
                return False
            rhs_sq = (Fraction(rho) - 2 * k * g) ** 2
            if not check_tang_quad_pair_q(False, k, r, Fraction(rho), c, wg_min, min(wg_max, w_hi - half), rhs_sq):
                return False
            if not check_tang_quad_pair_q(True, k, r, Fraction(rho), c, max(wg_min, half), wg_max, rhs_sq):
                return False
    return True


def _q_tang_cap_q(w_cap: Fraction) -> Fraction:
    best = Fraction(2)
    for a_v, b_v in QUARTIC_TANGENTS:
        cand = a_v + b_v * w_cap
        if cand < best:
            best = cand
    return best


def _q_tang_cap_f64(w_cap: float) -> float:
    best = 2.0
    for a_v, b_v in QUARTIC_TANGENTS_F64:
        cand = a_v + b_v * w_cap
        if cand < best:
            best = cand
    return best


def check_coloop_lambda_tang_cell_q(
    n: int, j: int, s: int, g: Fraction, r: Fraction, w_hi: Fraction, case_a: bool,
    cell: Tuple[Fraction, Fraction, Fraction]
) -> bool:
    wf_lo, wf_hi, lam = cell
    if wf_lo < 0 or wf_lo > wf_hi or wf_hi <= 0 or lam < 0 or lam > 1:
        return False
    if lam != 0 and wf_lo <= 0:
        return False
    half = Fraction(1, 2)
    k_f = n - s
    w_cap = max(Fraction(0), min(half, w_hi - wf_lo)) if case_a else half
    alpha = coloop_alpha_q(lam, wf_lo, w_hi)
    rhs_col2 = (half - g) ** 2
    r2 = r * r
    if not case_a:
        if not (r2 * 2 <= rhs_col2 and r2 * 2 * (1 + half * alpha) <= rhs_col2):
            return False
    else:
        ok_col = False
        for a_v, b_v in QUARTIC_TANGENTS:
            q_cap = min(Fraction(2), a_v + b_v * w_cap)
            if r2 * q_cap <= rhs_col2 and r2 * q_cap * (1 + w_cap * alpha) <= rhs_col2:
                ok_col = True
                break
        if not ok_col:
            return False
    oml = 1 - lam
    oml2 = oml * oml
    h_f = Fraction(j - s) + oml2 * max(Fraction(0), 1 - wf_lo / w_hi)
    if 2 * k_f * g > j - s + 1:
        return False
    if not check_tang_edge_q(case_a, k_f, r, wf_hi, h_f, (Fraction(j - s + 1) - 2 * k_f * g) ** 2):
        return False
    c_slope = (1 - oml2) / wf_hi + oml2 / w_hi
    for rho in range(2, j - s + 1):
        k_max = min(k_f - 1, n + rho - (j + 2))
        for k in range(1, k_max + 1):
            if k + j + 2 > n + rho:
                continue
            wh_min = max(Fraction(0), wf_lo - Fraction(k_f - k, 2))
            wh_max = min(Fraction(k, 2), wf_hi)
            if wh_max < wh_min:
                continue
            if 2 * k * g > rho:
                return False
            rhs_sq = (Fraction(rho) - 2 * k * g) ** 2
            if not case_a:
                if not check_tang_quad_pair_q(False, k, r, Fraction(rho), c_slope, wh_min, wh_max, rhs_sq):
                    return False
            else:
                if not check_tang_quad_pair_q(False, k, r, Fraction(rho), c_slope, wh_min, min(wh_max, wf_hi - half), rhs_sq):
                    return False
                if not check_tang_quad_pair_q(True, k, r, Fraction(rho), c_slope, max(wh_min, half), wh_max, rhs_sq):
                    return False
    return True


def check_rpp_coloop_tang_level_bounded_q(
    n: int, j: int, s_max: int, r: Fraction, w_lo: Fraction, w_hi: Fraction,
    coloop_rows: Sequence[Tuple[List[Tuple[Fraction, Fraction, Fraction]], List[Tuple[Fraction, Fraction, Fraction]]]]
) -> bool:
    g = Fraction(1, n + 1)
    s_cap = min(j - 1, s_max)
    rhs_col = Fraction(1, 2) - g
    if r < 0 or 2 * r * r > rhs_col * rhs_col or len(coloop_rows) < s_cap:
        return False
    if not check_rpp_s0_tang_q(n, j, g, r, w_lo, w_hi):
        return False
    half = Fraction(1, 2)
    for idx in range(s_cap):
        s = idx + 1
        ca, cb = coloop_rows[idx]
        k_f = n - s
        s_half = Fraction(s, 2)
        wf_min_a = max(half, w_lo - s_half)
        wf_max_a = min(Fraction(k_f, 2), w_hi)
        wf_min_b = max(Fraction(0), w_lo - s_half)
        wf_max_b = min(Fraction(k_f, 2), w_hi - half)
        if not (
            check_cells_cover_q(wf_min_a, wf_max_a, ca)
            and all(check_coloop_lambda_tang_cell_q(n, j, s, g, r, w_hi, True, c) for c in ca)
            and check_cells_cover_q(wf_min_b, wf_max_b, cb)
            and all(check_coloop_lambda_tang_cell_q(n, j, s, g, r, w_hi, False, c) for c in cb)
        ):
            return False
    return True


def _check_quad_le_f64(
    r2_4: float, alpha: float, b_val: float, rho: float, c: float, lo: float, hi: float, rhs_sq: float
) -> bool:
    v_lo = (alpha + b_val * lo) * (rho - c * lo)
    v_hi = (alpha + b_val * hi) * (rho - c * hi)
    if not (r2_4 * v_lo <= rhs_sq and r2_4 * v_hi <= rhs_sq):
        return False
    if c <= 0.0 or b_val <= 0.0:
        return True
    num = b_val * rho - alpha * c
    den = 2.0 * b_val * c
    if lo * den < num < hi * den:
        s = alpha * c + b_val * rho
        return r2_4 * s * s <= 4.0 * b_val * c * rhs_sq
    return True


def _check_tang_quad_pair_f64(
    has_k0: bool, k: int, r: float, rho: float, c: float, lo: float, hi: float, rhs_sq: float
) -> bool:
    if hi < lo:
        return True
    r2_4 = 4.0 * r * r
    h_max = 0.0 if (rho - c * lo <= 0.0) else (rho - c * lo)
    if r2_4 * (2.0 * k) * h_max <= rhs_sq:
        return True
    if has_k0 and k == 1:
        return r2_4 * (2.0 * h_max) <= rhs_sq
    for a_v, b_v in QUARTIC_TANGENTS_F64:
        alpha = (2.0 + (k - 1) * a_v - 0.5 * b_v) if has_k0 else (k * a_v)
        if _check_quad_le_f64(r2_4, alpha, b_v, rho, c, lo, hi, rhs_sq):
            return True
    return False


def _check_tang_edge_f64(has_k0: bool, k: int, r: float, w_hi: float, h_up: float, rhs_sq: float) -> bool:
    if k == 0:
        return True
    r2_4 = 4.0 * r * r
    if r2_4 * (2.0 * k) * h_up <= rhs_sq:
        return True
    if has_k0 and k == 1:
        return r2_4 * 2.0 * h_up <= rhs_sq
    w_rem = 0.0 if (w_hi <= 0.5) else (w_hi - 0.5)
    for a_v, b_v in QUARTIC_TANGENTS_F64:
        q_up = (2.0 + (k - 1) * a_v + b_v * w_rem) if has_k0 else (k * a_v + b_v * w_hi)
        if r2_4 * q_up * h_up <= rhs_sq:
            return True
    return False


def _check_s0_tang_f64(n: int, j: int, r: float, w_lo: float, w_hi: float) -> bool:
    g = 1.0 / (n + 1)
    if 2.0 * r * r > (0.5 - g) ** 2:
        return False
    diff_full = (j + 1) - 2.0 * n * g
    if diff_full < 0.0 or not _check_tang_edge_f64(True, n, r, w_hi, float(j), diff_full * diff_full):
        return False
    c = 1.0 / w_hi
    for rho in range(2, j + 1):
        k_max = min(n - 1, n + rho - (j + 2))
        for k in range(1, k_max + 1):
            wg_min = max(0.0, w_lo - 0.5 * (n - k))
            wg_max = min(0.5 * k, w_hi)
            if wg_max < wg_min:
                continue
            diff = rho - 2.0 * k * g
            if diff < 0.0:
                return False
            rhs_sq = diff * diff
            if not _check_tang_quad_pair_f64(False, k, r, float(rho), c, wg_min, min(wg_max, w_hi - 0.5), rhs_sq):
                return False
            if not _check_tang_quad_pair_f64(True, k, r, float(rho), c, max(wg_min, 0.5), wg_max, rhs_sq):
                return False
    return True


def _opt_lam_tang_q(g: Fraction, r: Fraction, w_hi: Fraction, case_a: bool, wf_lo: Fraction) -> Fraction:
    if wf_lo <= 0:
        return Fraction(0)
    half = Fraction(1, 2)
    w_cap = max(Fraction(0), min(half, w_hi - wf_lo)) if case_a else half
    if w_cap <= 0:
        return Fraction(1)
    q_cap = _q_tang_cap_q(w_cap) if case_a else Fraction(2)
    rhs_col2 = (half - g) ** 2
    r2_qcap = r * r * q_cap
    if r2_qcap > rhs_col2:
        return Fraction(0)
    kf = float(rhs_col2) / float(r2_qcap) - 1.0
    if kf < 0.0:
        return Fraction(0)
    wfl, whi, wc = float(wf_lo), float(w_hi), float(w_cap)
    a_c = 1.0 / wfl - 1.0 / whi
    b_c = 2.0 / whi
    c_c = -(1.0 / whi + kf / wc)
    if a_c > 1e-12:
        disc = max(0.0, b_c * b_c - 4.0 * a_c * c_c)
        lam_f = max(0.0, min(1.0, (-b_c + math.sqrt(disc)) / (2.0 * a_c)))
    else:
        lam_f = max(0.0, min(1.0, -c_c / b_c))
    for den in (32, 128, 512, 2048, 8192, 32768):
        if lam_f > 0.0 and (math.floor(lam_f * den) / den) < 0.997 * lam_f and den < 32768:
            continue
        num = math.floor(lam_f * den)
        while num >= 0:
            lq = Fraction(num, den)
            alpha = coloop_alpha_q(lq, wf_lo, w_hi)
            if r2_qcap * (1 + w_cap * alpha) <= rhs_col2:
                return lq
            num -= 1
    return Fraction(0)


def _opt_lam_tang_f64(g: float, r: float, w_hi: float, case_a: bool, wfl: float) -> float:
    if wfl <= 0.0:
        return 0.0
    w_cap = max(0.0, min(0.5, w_hi - wfl)) if case_a else 0.5
    if w_cap <= 0.0:
        return 1.0
    q_cap = _q_tang_cap_f64(w_cap) if case_a else 2.0
    rhs_col2 = (0.5 - g) ** 2
    r2_qcap = r * r * q_cap
    if r2_qcap > rhs_col2:
        return 0.0
    kf_v = rhs_col2 / r2_qcap - 1.0
    a_c = 1.0 / wfl - 1.0 / w_hi
    b_c = 2.0 / w_hi
    c_c = -(1.0 / w_hi + kf_v / w_cap)
    if a_c > 1e-12:
        lam = max(0.0, min(1.0, (-b_c + math.sqrt(max(0.0, b_c * b_c - 4.0 * a_c * c_c))) / (2.0 * a_c)))
    else:
        lam = max(0.0, min(1.0, -c_c / b_c))
    return lam if lam >= 1.0 else max(0.0, lam * (1.0 - 1e-11))


def _check_coloop_tang_cell_f64(
    n: int, j: int, s: int, g: float, r: float, w_hi: float, case_a: bool,
    wfl: float, wfh: float, lam: float
) -> bool:
    k_f = n - s
    w_cap = max(0.0, min(0.5, w_hi - wfl)) if case_a else 0.5
    q_cap = _q_tang_cap_f64(w_cap) if case_a else 2.0
    rhs_col2 = (0.5 - g) ** 2
    r2 = r * r
    r2_qcap = r2 * q_cap
    if r2_qcap > rhs_col2:
        return False
    oml = 1.0 - lam
    oml2 = oml * oml
    alpha_hi = (-1.0 / w_hi) if lam == 0.0 else ((lam * lam) / wfl - oml2 / w_hi)
    if r2_qcap * (1.0 + w_cap * alpha_hi) > rhs_col2:
        return False
    h_f = (j - s) + oml2 * max(0.0, 1.0 - wfl / w_hi)
    diff_f = (j - s + 1) - 2.0 * k_f * g
    if diff_f < 0.0 or not _check_tang_edge_f64(case_a, k_f, r, wfh, h_f, diff_f * diff_f):
        return False
    c_slope = (1.0 - oml2) / wfh + oml2 / w_hi
    for rho in range(2, j - s + 1):
        k_max = min(k_f - 1, n + rho - (j + 2))
        for k in range(1, k_max + 1):
            wh_min = max(0.0, wfl - 0.5 * (k_f - k))
            wh_max = min(0.5 * k, wfh)
            if wh_max < wh_min:
                continue
            diff = rho - 2.0 * k * g
            if diff < 0.0:
                return False
            rhs_sq = diff * diff
            if not case_a:
                if not _check_tang_quad_pair_f64(False, k, r, float(rho), c_slope, wh_min, wh_max, rhs_sq):
                    return False
            else:
                if not _check_tang_quad_pair_f64(False, k, r, float(rho), c_slope, wh_min, min(wh_max, wfh - 0.5), rhs_sq):
                    return False
                if not _check_tang_quad_pair_f64(True, k, r, float(rho), c_slope, max(wh_min, 0.5), wh_max, rhs_sq):
                    return False
    return True


def _check_coloop_tang_s_f64(
    n: int, j: int, s: int, r: float, w_lo: float, w_hi: float, case_a: bool
) -> bool:
    g = 1.0 / (n + 1)
    k_f = n - s
    wf_min = max(0.5, w_lo - 0.5 * s) if case_a else max(0.0, w_lo - 0.5 * s)
    wf_max = min(0.5 * k_f, w_hi) if case_a else min(0.5 * k_f, w_hi - 0.5)
    if wf_max < wf_min:
        return True
    if wf_max <= 0.0:
        return False
    hi = wf_max
    max_steps = 36 if wf_min == 0.0 else 16
    for step_idx in range(max_steps):
        lm = _opt_lam_tang_f64(g, r, w_hi, case_a, wf_min)
        if _check_coloop_tang_cell_f64(n, j, s, g, r, w_hi, case_a, wf_min, hi, lm):
            return True
        if step_idx + 1 >= max_steps:
            return False
        if wf_min == 0.0:
            l_lo, l_hi = math.log(min(1e-10, hi * 1e-6)), math.log(hi)
            best = None
            for _ in range(18):
                mid = math.exp(0.5 * (l_lo + l_hi))
                lm2 = _opt_lam_tang_f64(g, r, w_hi, case_a, mid)
                if _check_coloop_tang_cell_f64(n, j, s, g, r, w_hi, case_a, mid, hi, lm2):
                    l_hi = math.log(mid)
                    best = mid
                else:
                    l_lo = math.log(mid)
            if best is None:
                return False
            hi = best
        else:
            a_lo, a_hi = wf_min, hi
            best = None
            for _ in range(16):
                mid = 0.5 * (a_lo + a_hi)
                lm2 = _opt_lam_tang_f64(g, r, w_hi, case_a, mid)
                if _check_coloop_tang_cell_f64(n, j, s, g, r, w_hi, case_a, mid, hi, lm2):
                    a_hi = mid
                    best = mid
                else:
                    a_lo = mid
            if best is None:
                return False
            hi = best
    return False


def build_coloop_tang_case_greedy_q(
    n: int, j: int, s: int, g: Fraction, r: Fraction,
    w_lo: Fraction, w_hi: Fraction, case_a: bool, max_cells: int = 16
) -> Optional[List[Tuple[Fraction, Fraction, Fraction]]]:
    half = Fraction(1, 2)
    k_f = n - s
    s_half = Fraction(s, 2)
    wf_min = max(half, w_lo - s_half) if case_a else max(Fraction(0), w_lo - s_half)
    wf_max = min(Fraction(k_f, 2), w_hi) if case_a else min(Fraction(k_f, 2), w_hi - half)
    if wf_max < wf_min:
        return []
    if wf_max == 0:
        return None
    g_f, r_f, whi_f = float(g), float(r), float(w_hi)
    rev_cells: List[Tuple[Fraction, Fraction, Fraction]] = []
    hi = wf_max
    while len(rev_cells) < max_cells:
        lam_min = _opt_lam_tang_q(g, r, w_hi, case_a, wf_min)
        full_c = (wf_min, hi, lam_min)
        if _check_coloop_tang_cell_f64(n, j, s, g_f, r_f, whi_f, case_a, float(wf_min), float(hi), float(lam_min)):
            if check_coloop_lambda_tang_cell_q(n, j, s, g, r, w_hi, case_a, full_c):
                rev_cells.append(full_c)
                rev_cells.reverse()
                return rev_cells
        if len(rev_cells) + 1 >= max_cells:
            return None
        hi_f = float(hi)
        lo_f = float(wf_min)
        if lo_f == 0.0:
            l_lo = math.log(min(1e-10, hi_f * 1e-6))
            l_hi = math.log(hi_f)
            best_f = None
            for _ in range(22):
                mid_f = math.exp(0.5 * (l_lo + l_hi))
                lm = _opt_lam_tang_f64(g_f, r_f, whi_f, case_a, mid_f)
                if _check_coloop_tang_cell_f64(n, j, s, g_f, r_f, whi_f, case_a, mid_f, hi_f, lm):
                    l_hi = math.log(mid_f)
                    best_f = mid_f
                else:
                    l_lo = math.log(mid_f)
        else:
            a_lo, a_hi = lo_f, hi_f
            best_f = None
            for _ in range(18):
                mid_f = 0.5 * (a_lo + a_hi)
                lm = _opt_lam_tang_f64(g_f, r_f, whi_f, case_a, mid_f)
                if _check_coloop_tang_cell_f64(n, j, s, g_f, r_f, whi_f, case_a, mid_f, hi_f, lm):
                    a_hi = mid_f
                    best_f = mid_f
                else:
                    a_lo = mid_f
        if best_f is None:
            return None
        chosen: Optional[Tuple[Fraction, Fraction]] = None
        for frac in (0.04, 0.12, 0.25, 0.45, 0.70):
            cand_lo = best_f + frac * (hi_f - best_f)
            cand = _clean_rat_in(best_f, cand_lo, wf_min, hi)
            if cand is None or cand <= wf_min or cand >= hi:
                continue
            lam = _opt_lam_tang_q(g, r, w_hi, case_a, cand)
            if check_coloop_lambda_tang_cell_q(n, j, s, g, r, w_hi, case_a, (cand, hi, lam)):
                chosen = (cand, lam)
                break
        if chosen is None:
            cand = _clean_rat_in(best_f, 0.5 * (best_f + hi_f), wf_min, hi)
            if cand is not None and wf_min < cand < hi:
                lam = _opt_lam_tang_q(g, r, w_hi, case_a, cand)
                if check_coloop_lambda_tang_cell_q(n, j, s, g, r, w_hi, case_a, (cand, hi, lam)):
                    chosen = (cand, lam)
        if chosen is None:
            return None
        b_lo, b_lam = chosen
        rev_cells.append((b_lo, hi, b_lam))
        hi = b_lo
    return None


def try_build_rpp_tang_entry(
    n: int, j: int, s_max: int, r: Fraction, w_lo: Fraction, w_hi: Fraction, max_cells: int = 16
) -> Optional[Dict[str, Any]]:
    g = Fraction(1, n + 1)
    rhs_col = Fraction(1, 2) - g
    if r < 0 or 2 * r * r > rhs_col * rhs_col:
        return None
    if not check_rpp_s0_tang_q(n, j, g, r, w_lo, w_hi):
        return None
    s_cap = min(j - 1, s_max)
    rows: List[Tuple[List[Tuple[Fraction, Fraction, Fraction]], List[Tuple[Fraction, Fraction, Fraction]]]] = []
    for s in range(1, s_cap + 1):
        ca = build_coloop_tang_case_greedy_q(n, j, s, g, r, w_lo, w_hi, True, max_cells)
        if ca is None:
            return None
        mc_b = max(max_cells, 56) if (j - s == 1) else max(max_cells, 24)
        cb = build_coloop_tang_case_greedy_q(n, j, s, g, r, w_lo, w_hi, False, mc_b)
        if cb is None:
            return None
        rows.append((ca, cb))
    assert check_rpp_coloop_tang_level_bounded_q(n, j, s_max, r, w_lo, w_hi, rows)
    return {"kind": "tang", "j": j, "sMax": s_max, "r_rad": r, "coloopRows": rows}


def _q_up_f64(m_grid: int, w: float) -> float:
    if w <= 0.0:
        return 1.0
    if w >= 0.5:
        return 2.0
    # Fast O(1) Newton solve for t^8 / (1 + t) = w, then exact grid ceil
    t = (w * (1.0 + (2.0 * w) ** 0.125)) ** 0.125
    for _ in range(2):
        t7 = t ** 7
        t8 = t7 * t
        f = t8 - w * (1.0 + t)
        df = 8.0 * t7 - w
        if df > 0.0:
            t -= f / df
    if t <= 0.0:
        return 1.0
    if t >= 1.0:
        return 2.0
    idx = min(m_grid, max(0, int(math.ceil(t * m_grid))))
    mg = float(m_grid)
    while idx > 0:
        tm = (idx - 1) / mg
        if w * (1.0 + tm) <= (tm ** 8):
            idx -= 1
        else:
            break
    while idx < m_grid:
        tm = idx / mg
        if w * (1.0 + tm) <= (tm ** 8):
            break
        idx += 1
    return 1.0 + idx / mg


def _q_sum_f64(m_grid: int, has_k0: bool, k: int, w_hi: float) -> float:
    if k == 0:
        return 0.0
    if has_k0:
        if k <= 1:
            return 2.0
        avg = max(0.0, min(0.5, (w_hi - 0.5) / (k - 1)))
        return 2.0 + (k - 1) * _q_up_f64(m_grid, avg)
    return k * _q_up_f64(m_grid, max(0.0, min(0.5, w_hi / k)))


def _q_h_f64(m_grid: int, case_a: bool, k: int, wf_hi: float, wh_lo: float, wh_hi: float) -> float:
    if (not case_a) or wh_hi < 0.5:
        return _q_sum_f64(m_grid, False, k, wh_hi)
    if wf_hi - 0.5 < wh_lo:
        return _q_sum_f64(m_grid, True, k, wh_hi)
    return max(_q_sum_f64(m_grid, True, k, wh_hi), _q_sum_f64(m_grid, False, k, wh_hi))


def _check_s0_f64(n: int, j: int, m_h: int, m_grid: int, r: float, w_lo: float, w_hi: float) -> bool:
    g = 1.0 / (n + 1)
    if 2.0 * r * r > (0.5 - g) ** 2:
        return False
    four_r2 = 4.0 * r * r
    diff_full = (j + 1) - 2.0 * n * g
    if diff_full < 0.0 or four_r2 * _q_sum_f64(m_grid, True, n, w_hi) * j > diff_full * diff_full:
        return False
    for rho in range(2, j + 1):
        k_max = min(n - 1, n + rho - (j + 2))
        for k in range(1, k_max + 1):
            wg_min = max(0.0, w_lo - 0.5 * (n - k))
            wg_max = min(0.5 * k, w_hi)
            if wg_max < wg_min:
                continue
            diff = rho - 2.0 * k * g
            if diff < 0.0:
                return False
            diff2 = diff * diff
            step = (wg_max - wg_min) / m_h
            for p in range(m_h):
                wg_lo = wg_min + p * step
                wg_hi = wg_max if (p + 1 == m_h) else (wg_min + (p + 1) * step)
                q_g = _q_h_f64(m_grid, True, k, w_hi, wg_lo, wg_hi)
                h_g = max(0.0, min(rho - wg_lo / w_hi, float(j)))
                if four_r2 * q_g * h_g > diff2:
                    return False
    return True


def _check_coloop_s_f64(
    n: int, j: int, s: int, m_h: int, m_grid: int, r: float, w_lo: float, w_hi: float, case_a: bool
) -> bool:
    g = 1.0 / (n + 1)
    k_f = n - s
    rho_f = j - s + 1
    wf_min = max(0.5, w_lo - 0.5 * s) if case_a else max(0.0, w_lo - 0.5 * s)
    wf_max = min(0.5 * k_f, w_hi) if case_a else min(0.5 * k_f, w_hi - 0.5)
    if wf_max < wf_min:
        return True
    if wf_max <= 0.0:
        return False
    rhs_col2 = (0.5 - g) ** 2
    r2 = r * r
    four_r2 = 4.0 * r2

    def cell_ok(wfl: float, wfh: float) -> bool:
        w_cap = max(0.0, min(0.5, w_hi - wfl)) if case_a else 0.5
        q_cap = _q_up_f64(m_grid, w_cap) if case_a else 2.0
        r2_qcap = r2 * q_cap
        if r2_qcap > rhs_col2:
            return False
        if wfl <= 0.0:
            lam = 0.0
        elif w_cap <= 0.0:
            lam = 1.0
        else:
            kf_v = rhs_col2 / r2_qcap - 1.0
            a_c = 1.0 / wfl - 1.0 / w_hi
            b_c = 2.0 / w_hi
            c_c = -(1.0 / w_hi + kf_v / w_cap)
            if a_c > 1e-12:
                lam = max(0.0, min(1.0, (-b_c + math.sqrt(max(0.0, b_c * b_c - 4.0 * a_c * c_c))) / (2.0 * a_c)))
            else:
                lam = max(0.0, min(1.0, -c_c / b_c))
        oml = 1.0 - lam
        q_f = _q_sum_f64(m_grid, case_a, k_f, wfh)
        h_f = (j - s) + oml * oml * max(0.0, 1.0 - wfl / w_hi)
        diff_f = rho_f - 2.0 * k_f * g
        if diff_f < 0.0 or four_r2 * q_f * h_f > diff_f * diff_f:
            return False
        if j - s >= 2:
            oml2 = oml * oml
            one_m = 1.0 - oml2
            omw = max(0.0, 1.0 - wfl / w_hi)
            for rho in range(2, j - s + 1):
                k_max = min(k_f - 1, n + rho - (j + 2))
                for k in range(1, k_max + 1):
                    wh_min = max(0.0, wfl - 0.5 * (k_f - k))
                    wh_max = min(0.5 * k, wfh)
                    if wh_max < wh_min:
                        continue
                    diff = rho - 2.0 * k * g
                    if diff < 0.0:
                        return False
                    diff2 = diff * diff
                    step = (wh_max - wh_min) / m_h
                    for p in range(m_h):
                        wh_lo = wh_min + p * step
                        wh_hi = wh_max if (p + 1 == m_h) else (wh_min + (p + 1) * step)
                        q_h = _q_h_f64(m_grid, case_a, k, wfh, wh_lo, wh_hi)
                        frac_hi = min(1.0, wh_hi / wfl) if wfl > 0.0 else 1.0
                        b1 = rho - one_m * (wh_lo / wfh) - oml2 * (wh_lo / w_hi)
                        b2 = (j - s) + oml2 * frac_hi * omw
                        h_h = max(0.0, min(b1, b2))
                        if four_r2 * q_h * h_h > diff2:
                            return False
        return True

    hi = wf_max
    max_steps = 36 if wf_min == 0.0 else 16
    for step_idx in range(max_steps):
        if cell_ok(wf_min, hi):
            return True
        if step_idx + 1 >= max_steps:
            return False
        if wf_min == 0.0:
            l_lo, l_hi = math.log(min(1e-10, hi * 1e-6)), math.log(hi)
            best = None
            for _ in range(18):
                mid = math.exp(0.5 * (l_lo + l_hi))
                if cell_ok(mid, hi):
                    l_hi = math.log(mid)
                    best = mid
                else:
                    l_lo = math.log(mid)
            if best is None:
                return False
            hi = best
        else:
            a_lo, a_hi = wf_min, hi
            best = None
            for _ in range(16):
                mid = 0.5 * (a_lo + a_hi)
                if cell_ok(mid, hi):
                    a_hi = mid
                    best = mid
                else:
                    a_lo = mid
            if best is None:
                return False
            hi = best
    return False


def find_max_rpp_radius_single_s_f64(n: int, j: int, s: int, w_lo: float, w_hi: float, m_h: int = 16) -> float:
    g = 1.0 / (n + 1)
    hi = (0.5 - g) / math.sqrt(2.0)
    lo = 0.0
    for _ in range(24):
        mid = 0.5 * (lo + hi)
        if s == 0:
            ok = _check_s0_tang_f64(n, j, mid, w_lo, w_hi)
        else:
            ok = (
                _check_coloop_tang_s_f64(n, j, s, mid, w_lo, w_hi, True)
                and _check_coloop_tang_s_f64(n, j, s, mid, w_lo, w_hi, False)
            )
        if ok:
            lo = mid
        else:
            hi = mid
    return lo


def compute_rpp_per_s_table_f64(n: int, max_j: int, w_lo: float, w_hi: float, m_h: int = 16) -> Dict[int, List[float]]:
    """Compute r_per_s[j][s] for 1 <= j <= max_j and 0 <= s <= j - 1 once per W-interval."""
    out: Dict[int, List[float]] = {}
    for j in range(1, max_j + 1):
        out[j] = [find_max_rpp_radius_single_s_f64(n, j, s, w_lo, w_hi, m_h=m_h) for s in range(j)]
    return out


def build_optimal_rpp_entry(
    n: int, j: int, s_max: int, w_lo: Fraction, w_hi: Fraction,
    r_per_s: Optional[Dict[int, List[float]]] = None,
    fast_rpp: bool = False,
) -> Dict[str, Any]:
    """Find near-optimal rational r_rad for (n, j, s_max, [w_lo, w_hi]) and build fast 30-tangent Lean cert."""
    s_cap = min(j - 1, s_max)
    if r_per_s is not None and j in r_per_s:
        r_est = min(r_per_s[j][: s_cap + 1])
    else:
        r_est = min(find_max_rpp_radius_single_s_f64(n, j, s, float(w_lo), float(w_hi)) for s in range(s_cap + 1))
    wlo_f, whi_f = float(w_lo), float(w_hi)
    # 1. Fast 30-tangent R++ (`.tang`): zero M_H grid, zero M_q binary search, ~100x faster in Lean AND sharper!
    tang_backoffs = (0.9960, 0.9920, 0.9850, 0.9700) if fast_rpp else (0.9995, 0.9985, 0.9965, 0.9920, 0.9850, 0.9700)
    tang_den = 4096 if fast_rpp else 65536
    for backoff in tang_backoffs:
        r_q = Fraction(max(1, math.floor(r_est * backoff * tang_den)), tang_den)
        if not _check_s0_tang_f64(n, j, float(r_q), wlo_f, whi_f):
            continue
        ent = try_build_rpp_tang_entry(n, j, s_max, r_q, w_lo, w_hi, max_cells=16)
        if ent is not None:
            return ent
    # 2. Fallback to `.grid` if `.tang` ever failed
    tiers = [(256, 2, 8), (512, 4, 10), (512, 8, 12), (512, 16, 12), (1024, 16, 14)]
    for backoff in (0.9990, 0.9965, 0.9900, 0.9800, 0.9600):
        r_q = Fraction(max(1, math.floor(r_est * backoff * 65536)), 65536)
        r_f = float(r_q)
        for mg, mh, mc in tiers:
            if not _check_s0_f64(n, j, mh, mg, r_f, wlo_f, whi_f):
                continue
            ent = try_build_rpp_entry(n, j, s_max, r_q, w_lo, w_hi, mg, mh, mc)
            if ent is not None:
                return ent
    raise RuntimeError(f"Failed to build RppEntry for n={n} j={j} sMax={s_max} W=[{w_lo},{w_hi}]")


# ==============================================================================
# 5. Exact HKZ-3 Pooling (`checkCellRowHkz3`) + `RatLogCert` Builder
# ==============================================================================


def pav_geom_rho_f64(fs_in: Sequence[float], rho: float) -> List[float]:
    m = len(fs_in)
    f = list(fs_in)
    for j in range(m - 2, -1, -1):
        if f[j + 1] < f[j]:
            f[j] = f[j + 1]
    r = 1.0 / rho
    w = [r ** i for i in range(m)]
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


def hkz3_dp_nat_from_fs_nat(fs_nat: Sequence[int]) -> List[int]:
    m = len(fs_nat)
    ps_nat: List[int] = [0] * m
    for b in range(m):
        best = None
        for a in range(b + 1):
            prev_f = 0 if a == 0 else fs_nat[a - 1]
            prev_p = 1 if a == 0 else ps_nat[a - 1]
            L = b - a + 1
            diff = fs_nat[b] - prev_f
            assert diff > 0
            c_num = HKZ3_CERT_NUM16[L - 1]
            c_den = HKZ3_CERT_DEN16[L - 1]
            cand = (prev_p * (diff ** L) * c_den) // c_num
            if best is None or cand < best:
                best = cand
        assert best is not None and best > 0
        ps_nat[b] = best
    return ps_nat


def check_pool_hkz3_nat(fs_nat: Sequence[int], ps_nat: Sequence[int]) -> bool:
    m = len(fs_nat)
    if not (1 <= m <= 16 and len(ps_nat) == m):
        return False
    for j in range(m):
        prev_f = 0 if j == 0 else fs_nat[j - 1]
        if not (prev_f < fs_nat[j]) or ps_nat[j] <= 0:
            return False
    for a in range(m):
        prev_f = 0 if a == 0 else fs_nat[a - 1]
        prev_p = 1 if a == 0 else ps_nat[a - 1]
        for b in range(a, m):
            L = b - a + 1
            if not (ps_nat[b] * HKZ3_CERT_NUM16[L - 1] <= prev_p * ((fs_nat[b] - prev_f) ** L) * HKZ3_CERT_DEN16[L - 1]):
                return False
    return True


def hkz3_dp_nat(fs: Sequence[Fraction]) -> Tuple[List[int], List[int]]:
    m = len(fs)
    raw_cap = [(f.numerator * HKZ3_SCALE) // f.denominator for f in fs]
    fs_f = [float(f) for f in fs]
    cands: List[List[int]] = []
    for rho in (1.0, 0.98, 0.95, 0.90, 0.85, 0.793):
        g = pav_geom_rho_f64(fs_f, rho)
        cands.append([min(raw_cap[j], max(1, math.floor(g[j] * HKZ3_SCALE))) for j in range(m)])
    cands.append(list(raw_cap))

    best: Optional[Tuple[List[int], List[int]]] = None
    for fn in cands:
        ok = True
        for j in range(m - 2, -1, -1):
            if fn[j] >= fn[j + 1]:
                if fn[j + 1] <= 1:
                    ok = False
                    break
                fn[j] = fn[j + 1] - 1
        if not ok or fn[0] <= 0:
            continue
        if any(Fraction(fn[j], HKZ3_SCALE) > fs[j] for j in range(m)):
            continue
        ps = hkz3_dp_nat_from_fs_nat(fn)
        assert check_pool_hkz3_nat(fn, ps)
        if best is None or ps[-1] > best[1][-1]:
            best = (fn, ps)
    assert best is not None
    return best


def cell_ratio_hkz3(n: int, r: int, m: int, X: Fraction, p_last: Fraction) -> Fraction:
    c_prod = Fraction(1)
    for j in range(1, m + 1):
        c_prod *= flag_C(n, j)
    return ((X * flag_tau(n, r)) / (p_last / c_prod)) / (4 * (n ** 2) * flag_K(n))


def check_rat_log_cert(n: int, ratio: Fraction, B: Fraction, cert: Tuple[int, int, Fraction]) -> bool:
    m_c, t_c, r_c = cert
    if not (ratio > 0 and r_c >= 0 and m_c + r_c <= 2 * B):
        return False
    e_pow = Fraction(E_LO_NUM, E_LO_DEN) ** m_c
    tay = Fraction(0)
    fact = 1
    r_pow = Fraction(1)
    for i in range(t_c):
        if i > 0:
            fact *= i
            r_pow *= r_c
        tay += r_pow / fact
    return (ratio ** n) < e_pow * tay


def _log_frac(q: Fraction) -> float:
    return math.log(q.numerator) - math.log(q.denominator)


def build_rat_log_cert(n: int, ratio: Fraction, b_limit: Optional[Fraction] = None) -> Tuple[Fraction, Tuple[int, int, Fraction]]:
    """Build compact exact `RatLogCert` certifying `(n/2) * log(ratio) < B'` (with B' <= b_limit if achievable)."""
    val_2b = n * _log_frac(ratio)
    if b_limit is not None and 0.5 * val_2b >= float(b_limit):
        b_limit = None
    # Try fast small Taylor orders first
    configs = [(6, 64), (8, 256), (12, 1024), (18, 4096), (24, 16384)]
    for t_c, den in configs:
        m_c = max(0, int(math.floor(val_2b)))
        rem = val_2b - m_c
        r_num = math.ceil(rem * den) + 1
        while True:
            r_c = Fraction(r_num, den)
            b_prime = (Fraction(m_c) + r_c) / 2
            if b_limit is not None and b_prime > b_limit:
                break
            if check_rat_log_cert(n, ratio, b_prime, (m_c, t_c, r_c)):
                return b_prime, (m_c, t_c, r_c)
            r_num += 1
            if r_num > den + 20:
                break
    # Fallback: exact bump
    m_c = max(0, int(math.floor(val_2b)) + 1)
    r_c = Fraction(0)
    b_prime = Fraction(m_c, 2)
    while not check_rat_log_cert(n, ratio, b_prime, (m_c, 1, r_c)):
        m_c += 1
        b_prime = Fraction(m_c, 2)
    return b_prime, (m_c, 1, r_c)


def build_stage_row(
    n: int, r: int, m: int, d_cell: int, X: Fraction, fs: List[Fraction], b_limit: Optional[Fraction] = None
) -> Dict[str, Any]:
    fs_nat, ps_nat = hkz3_dp_nat(fs)
    p_last = Fraction(ps_nat[-1], HKZ3_SCALE ** m)
    ratio = cell_ratio_hkz3(n, r, m, X, p_last)
    b_prime, cert = build_rat_log_cert(n, ratio, b_limit=b_limit)
    # Verify exact checkCellRowHkz3
    assert len(fs) == m and len(fs_nat) == m and len(ps_nat) == m
    assert all(Fraction(fs_nat[j], HKZ3_SCALE) <= fs[j] for j in range(m))
    assert check_pool_hkz3_nat(fs_nat, ps_nat)
    assert check_rat_log_cert(n, ratio, b_prime, cert)
    return {
        "B_stage": b_prime,
        "row": {
            "r": r, "m": m, "dCell": d_cell, "X": X,
            "Fs": list(fs), "FsNat": fs_nat, "PsNat": ps_nat,
            "B'": b_prime, "cert": cert,
        },
    }


# ==============================================================================
# 6. Exact Stage-2 Checkers & Synthesizers (`T3w`, `rhoT3w`, `Lagrange`, `PDD`, `PddLadder`)
# ==============================================================================


def check_t3w_fj_closed_q(n: int, k: int, fj: Fraction) -> bool:
    return fj >= 0 and k <= n and fj <= 2 * ((Fraction(1, k + 1) - Fraction(1, n + 1)) ** 2)


def check_stage2_rho_t3w_eta_q(
    n: int, k: int, j: int, m_th2: int, d_cap: int, w_hi: Fraction, fj: Fraction, eta_sq: Fraction = Fraction(1)
) -> bool:
    th2 = th2_quartic_w(m_th2, j, w_hi, fj, eta_sq)
    w_cap = min(Fraction(1, 2), (Fraction(d_cap) ** 2) * th2 * w_hi)
    q_c = q_quartic_of_w_up_q(m_th2, w_cap)
    return (
        1 <= j and 2 <= k < n and 1 <= d_cap and m_th2 > 0 and fj >= 0 and th2 >= 0 and w_hi > 0
        and q_c * fj <= 4 * ((Fraction(1, k + 1) - Fraction(1, n + 1)) ** 2)
    )


def check_stage2_wcompl_eta_q(
    n: int, k: int, j: int, m_th2: int, d_cap: int, w_lo: Fraction, w_hi: Fraction, fj: Fraction,
    eta_sq: Fraction = Fraction(1)
) -> bool:
    """Bit-for-bit exact mirror of `QuarticIgnitionBridge.checkStage2WComplEtaQ` (Lever `L5a`)."""
    th2 = th2_quartic_w(m_th2, j, w_hi, fj, eta_sq)
    rho_hi = (Fraction(d_cap) ** 2) * th2
    return (
        1 <= j and 2 <= k <= n and 1 <= d_cap and m_th2 > 0 and w_lo > 0 and th2 >= 0
        and Fraction(n - k, 2) < (1 - rho_hi) * w_lo
    )


def check_pdd_log_cert_q(
    k: int, n_q: int, facs: Sequence[Tuple[int, int]], g_val: int, b_thresh: Fraction,
    m_c: int, k_c: int, c_c: int, d_c: int
) -> bool:
    pdd_n = (g_val ** (k - 1)) * n_q * pdd_bonus_list(facs, k)
    if not (k >= 2 and g_val >= 1 and d_c > 0 and pdd_n > 0):
        return False
    if not (b_thresh + Fraction(k_c * c_c, d_c) <= m_c):
        return False
    return (E_HI_NUM ** m_c) * (d_c ** k_c) < pdd_n * (E_HI_DEN ** m_c) * ((c_c + d_c) ** k_c)


def build_pdd_log_cert_nat(b0: Fraction, pdd_n: int) -> Optional[Tuple[int, int, int, int]]:
    m_pd = (b0.numerator + b0.denominator - 1) // b0.denominator
    if m_pd < 0:
        m_pd = 0
    eh_num_m = E_HI_NUM ** m_pd
    eh_den_m = E_HI_DEN ** m_pd
    rhs_base = pdd_n * eh_den_m
    if Fraction(m_pd) == b0:
        return (m_pd, 0, 0, 1) if eh_num_m < rhs_base else None
    m_minus_b0 = Fraction(m_pd) - b0
    for k_pd in (1, 4, 16, 64, 256, 1024):
        tgt = m_minus_b0 / k_pd
        dens = [100, 1000, 10000, 100000]
        if tgt.denominator not in dens and tgt.denominator <= 10_000_000:
            dens.append(tgt.denominator)
        for d_pd in dens:
            c_pd = (tgt.numerator * d_pd) // tgt.denominator
            if eh_num_m * (d_pd ** k_pd) < rhs_base * ((c_pd + d_pd) ** k_pd):
                return (m_pd, k_pd, c_pd, d_pd)
    return None


def check_lagrange_min_cert(c: Dict[str, Any]) -> bool:
    mu, t_l, t_r, k_exp, bound = c["mu"], c["tL"], c["tR"], c["kExp"], c["bound"]
    return (
        mu >= 0 and k_exp > 0 and bound > 0 and 0 < t_l <= t_r <= 1
        and mu * hi_quartic_q(t_l) <= 8
        and (t_r == 1 or 8 <= mu * hi_quartic_q(t_r))
        and (t_r ** 8) <= bound * taylor_exp_lo_q(k_exp, mu * rpp_w_quartic_tq(t_l))
    )


def check_lagrange_mout_cert(n: int, c: Dict[str, Any]) -> bool:
    mu, t_l, t_r, k_exp, bound = c["mu"], c["tL"], c["tR"], c["kExp"], c["bound"]
    return (
        n >= 8 and mu >= 0 and k_exp > 0 and bound > 0 and 0 < t_l <= t_r <= 1
        and (n - 8) * t_l + mu * h_out_quartic_q(t_l) <= 8
        and (t_r == 1 or 8 <= (n - 8) * t_r + mu * h_out_quartic_q(t_r))
        and (t_r ** 8) <= bound * ((1 + t_l) ** n) * taylor_exp_lo_q(k_exp, mu * rpp_w_quartic_tq(t_l))
    )


def check_exp_div_pow_q(k_exp: int, m: int, x: Fraction, w: Fraction, cap: Fraction) -> bool:
    if not (k_exp > 0 and w > 0 and cap > 0):
        return False
    if x <= 0:
        return 1 <= cap * (w ** m) * taylor_exp_lo_q(k_exp, -x)
    step = taylor_exp_neg_lo_step_q(x / k_exp)
    return step > 0 and 1 <= cap * (w ** m) * (step ** k_exp)


def check_exp_endpoint_cert(m: int, mu: Fraction, alpha: Fraction, beta: Fraction, w_lo: Fraction, w_hi: Fraction, c: Dict[str, Any]) -> bool:
    return (
        check_exp_div_pow_q(c["kLo"], m, mu * (alpha * w_lo - beta), w_lo, c["bound"])
        and check_exp_div_pow_q(c["kHi"], m, mu * (alpha * w_hi - beta), w_hi, c["bound"])
    )


def check_stage2_lagrange_split_cert(
    n: int, k: int, r_c: int, r_e: int, is_sharp: bool, w_lo: Fraction, w_hi: Fraction, rho_hi: Fraction, bound: Fraction,
    cert: Dict[str, Any]
) -> bool:
    e = n - k
    c_part = cert["endC"]["bound"] * (cert["minC"]["bound"] ** r_c) * (cert["moutC"]["bound"] ** (k - r_c))
    if is_sharp:
        b_in = (
            cert["endE"]["bound"] * (cert["minE"]["bound"] ** (r_e - 1)) * (cert["moutE"]["bound"] ** (e - r_e))
            if r_e >= 1 else Fraction(0)
        )
        b_out = (
            (Fraction(1, 2) ** n) * cert["endE"]["bound"] * (cert["minE"]["bound"] ** r_e) * (cert["moutE"]["bound"] ** (e - 1 - r_e))
            if r_e <= e - 1 else Fraction(0)
        )
        e_part = max(b_in, b_out)
    else:
        e_part = cert["endE"]["bound"] * (cert["minE"]["bound"] ** r_e) * (cert["moutE"]["bound"] ** (e - r_e))
    return (
        k <= n and 0 < w_lo <= w_hi
        and cert["minC"]["mu"] == cert["moutC"]["mu"]
        and cert["minE"]["mu"] == cert["moutE"]["mu"]
        and ((not is_sharp) or rho_hi < Fraction(1, 2) / w_hi)
        and c_part * e_part <= bound
        and check_lagrange_min_cert(cert["minC"])
        and check_lagrange_mout_cert(n, cert["moutC"])
        and check_exp_endpoint_cert(k, cert["minC"]["mu"], rho_hi, Fraction(0), w_lo, w_hi, cert["endC"])
        and check_lagrange_min_cert(cert["minE"])
        and check_lagrange_mout_cert(n, cert["moutE"])
        and check_exp_endpoint_cert(e, cert["minE"]["mu"], Fraction(1), Fraction(1, 2) if is_sharp else Fraction(0), w_lo, w_hi, cert["endE"])
    )


def check_stage2_lagrange_splits_q(
    n: int, k: int, r: int, w_lo: Fraction, w_hi: Fraction, rho_hi: Fraction, is_sharp: bool, bound: Fraction,
    split_certs: Sequence[Dict[str, Any]]
) -> bool:
    rc_min = max(0, r - (n - k))
    rc_max = min(r, k)
    if k > n or r > n or rc_min > rc_max:
        return False
    cnt = rc_max + 1 - rc_min
    if len(split_certs) < cnt:
        return False
    for idx in range(cnt):
        r_c = rc_min + idx
        r_e = r - r_c
        if not check_stage2_lagrange_split_cert(n, k, r_c, r_e, is_sharp, w_lo, w_hi, rho_hi, bound, split_certs[idx]):
            return False
    return True


def _clean_mu_rat(mu_f: float) -> Fraction:
    if mu_f <= 1e-4:
        return Fraction(0)
    if mu_f < 1.0:
        return Fraction(max(1, round(mu_f * 16.0)), 16)
    if mu_f < 64.0:
        return Fraction(round(mu_f * 4.0), 4)
    exp = int(math.floor(math.log10(mu_f)))
    step = 10.0 ** max(0, exp - 2)
    return Fraction(max(1, round(round(mu_f / step) * step)), 1)


def synth_lagrange_min_cert(mu: Fraction, tight: bool) -> Dict[str, Any]:
    mu_f = float(mu)
    if mu == 0 or mu_f * 3.75 <= 8.0:
        arg = mu * Fraction(1, 2)
        k_exp = 1 if arg == 0 else max(1, math.ceil(float(arg) / (0.25 if tight else 0.55)))
        raw = Fraction(1) / taylor_exp_lo_q(k_exp, arg)
        bound = Fraction(1) if mu == 0 else compact_rat_upper(raw)
        c = {"mu": mu, "tL": Fraction(1), "tR": Fraction(1), "kExp": k_exp, "bound": bound}
        assert check_lagrange_min_cert(c)
        return c
    lo, hi = 1e-7, 1.0
    for _ in range(56):
        mid = 0.5 * (lo + hi)
        if mu_f * (mid ** 8) * (8.0 + 7.0 * mid) / ((1.0 + mid) ** 2) <= 8.0:
            lo = mid
        else:
            hi = mid
    raw_d = max(512, min(2097152, math.ceil(1024.0 / lo))) if tight else max(128, min(524288, math.ceil(128.0 / lo)))
    t_den = 1 << (raw_d - 1).bit_length()
    t_l = Fraction(max(1, math.floor(lo * t_den)), t_den)
    while mu * hi_quartic_q(t_l) > 8 and t_l.numerator > 1:
        t_l = Fraction(t_l.numerator - 1, t_den)
    t_r = Fraction(min(t_den, math.ceil(hi * t_den)), t_den)
    if t_r < t_l:
        t_r = t_l
    while t_r < 1 and mu * hi_quartic_q(t_r) < 8:
        t_r = Fraction(min(t_den, t_r.numerator + 1), t_den)
    arg = mu * rpp_w_quartic_tq(t_l)
    k_exp = max(1, math.ceil(float(arg) / (0.25 if tight else 0.55)))
    raw = (t_r ** 8) / taylor_exp_lo_q(k_exp, arg)
    c = {"mu": mu, "tL": t_l, "tR": t_r, "kExp": k_exp, "bound": compact_rat_upper(raw)}
    assert check_lagrange_min_cert(c)
    return c


def synth_lagrange_mout_cert(n: int, mu: Fraction, tight: bool) -> Dict[str, Any]:
    mu_f = float(mu)
    nm8 = float(n - 8)
    if nm8 + mu_f * 7.5 <= 8.0:
        arg = mu * Fraction(1, 2)
        k_exp = 1 if arg == 0 else max(1, math.ceil(float(arg) / (0.25 if tight else 0.55)))
        raw = Fraction(1) / ((Fraction(2) ** n) * taylor_exp_lo_q(k_exp, arg))
        bound = raw if mu == 0 else compact_rat_upper(raw)
        c = {"mu": mu, "tL": Fraction(1), "tR": Fraction(1), "kExp": k_exp, "bound": bound}
        assert check_lagrange_mout_cert(n, c)
        return c
    lo, hi = 1e-7, 1.0
    for _ in range(56):
        mid = 0.5 * (lo + hi)
        if nm8 * mid + mu_f * (mid ** 8) * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0:
            lo = mid
        else:
            hi = mid
    raw_d = max(512, min(2097152, math.ceil(1024.0 / lo))) if tight else max(128, min(524288, math.ceil(128.0 / lo)))
    t_den = 1 << (raw_d - 1).bit_length()
    t_l = Fraction(max(1, math.floor(lo * t_den)), t_den)
    while (n - 8) * t_l + mu * h_out_quartic_q(t_l) > 8 and t_l.numerator > 1:
        t_l = Fraction(t_l.numerator - 1, t_den)
    t_r = Fraction(min(t_den, math.ceil(hi * t_den)), t_den)
    if t_r < t_l:
        t_r = t_l
    while t_r < 1 and (n - 8) * t_r + mu * h_out_quartic_q(t_r) < 8:
        t_r = Fraction(min(t_den, t_r.numerator + 1), t_den)
    arg = mu * rpp_w_quartic_tq(t_l)
    k_exp = 1 if arg == 0 else max(1, math.ceil(float(arg) / (0.25 if tight else 0.55)))
    raw = (t_r ** 8) / (((1 + t_l) ** n) * taylor_exp_lo_q(k_exp, arg))
    c = {"mu": mu, "tL": t_l, "tR": t_r, "kExp": k_exp, "bound": compact_rat_upper(raw)}
    assert check_lagrange_mout_cert(n, c)
    return c


def synth_exp_endpoint_cert(
    m: int, mu: Fraction, alpha: Fraction, beta: Fraction, w_lo: Fraction, w_hi: Fraction, tight: bool
) -> Dict[str, Any]:
    step_div = 0.45 if tight else 1.40

    def one_end(x: Fraction, w: Fraction) -> Tuple[int, Fraction]:
        xf = abs(float(x))
        k_exp = 1 if xf < 1e-12 else max(1, math.ceil(xf / step_div))
        if x <= 0:
            tay = taylor_exp_lo_q(k_exp, -x)
            raw = Fraction(1) / ((w ** m) * tay)
            return k_exp, compact_rat_upper(raw)
        k_use = k_exp
        while True:
            step = taylor_exp_neg_lo_step_q(x / k_use)
            if step > 0:
                raw = Fraction(1) / ((w ** m) * (step ** k_use))
                return k_use, compact_rat_upper(raw)
            k_use *= 2

    k_lo, v_lo = one_end(mu * (alpha * w_lo - beta), w_lo)
    k_hi, v_hi = one_end(mu * (alpha * w_hi - beta), w_hi)
    cert = {"kLo": k_lo, "kHi": k_hi, "bound": max(v_lo, v_hi)}
    assert check_exp_endpoint_cert(m, mu, alpha, beta, w_lo, w_hi, cert)
    return cert


class LagrangeMuTable:
    def __init__(self, n: int) -> None:
        self.n = n
        mus = [0.0]
        l0, l1 = math.log(0.05), math.log(1e24)
        for i in range(192):
            frac = i / 191.0
            mus.append(math.exp(l0 * (1.0 - frac) + l1 * frac))
        self.mus = mus
        self.mu_rats = [_clean_mu_rat(m) for m in mus]
        self.log_min: List[float] = []
        self.log_mout: List[float] = []
        nm8 = float(n - 8)
        nf = float(n)
        for mu in mus:
            if mu * 3.75 <= 8.0:
                self.log_min.append(-mu * 0.5)
            else:
                lo, hi = 1e-7, 1.0
                for _ in range(52):
                    mid = 0.5 * (lo + hi)
                    if mu * (mid ** 8) * (8.0 + 7.0 * mid) <= 8.0 * ((1.0 + mid) ** 2):
                        lo = mid
                    else:
                        hi = mid
                t = 0.5 * (lo + hi)
                self.log_min.append(8.0 * math.log(t) - mu * (t ** 8) / (1.0 + t))
            if nm8 + mu * 7.5 <= 8.0:
                self.log_mout.append(-nf * math.log(2.0) - mu * 0.5)
            else:
                lo, hi = 1e-7, 1.0
                for _ in range(52):
                    mid = 0.5 * (lo + hi)
                    if nm8 * mid * (1.0 + mid) + mu * (mid ** 8) * (8.0 + 7.0 * mid) <= 8.0 * (1.0 + mid):
                        lo = mid
                    else:
                        hi = mid
                t = 0.5 * (lo + hi)
                self.log_mout.append(8.0 * math.log(t) - nf * math.log(1.0 + t) - mu * (t ** 8) / (1.0 + t))
        self._cache: Dict[Tuple[int, bool], Tuple[Fraction, Dict[str, Any], Dict[str, Any]]] = {}
        self._eval_f64_cache: Dict[Tuple[int, int, float, float, int, bool], float] = {}

    def get_certs(self, idx: int, tight: bool) -> Tuple[Fraction, Dict[str, Any], Dict[str, Any]]:
        key = (idx, tight)
        if key not in self._cache:
            mu_q = self.mu_rats[idx]
            self._cache[key] = (mu_q, synth_lagrange_min_cert(mu_q, tight), synth_lagrange_mout_cert(self.n, mu_q, tight))
        return self._cache[key]

    def eval_log_f64(self, k: int, r: int, w_lo: float, w_hi: float, rho_hi: float, is_sharp: bool) -> float:
        # Quantize rho_hi slightly UP on log scale (1/32 nat resolution) for 50x speedup while staying conservative!
        if rho_hi <= 1e-30:
            q_key = -10000
            rho_q = 1e-30
        elif rho_hi >= 1e6:
            q_key = 10000
            rho_q = 1e12
        else:
            q_key = int(math.ceil(math.log(rho_hi) * 32.0))
            rho_q = math.exp(q_key / 32.0)
        ckey = (k, r, w_lo, w_hi, q_key, is_sharp)
        cached = self._eval_f64_cache.get(ckey)
        if cached is not None:
            return cached
        rho_hi = rho_q
        n = self.n
        e = n - k
        rc_min = max(0, r - e)
        rc_max = min(r, k)
        lw_lo, lw_hi, l2 = math.log(w_lo), math.log(w_hi), math.log(2.0)
        best_worst = -1e300
        mlen = len(self.mus)
        e_len = min(mlen, 96)
        for r_c in range(rc_min, rc_max + 1):
            r_e = r - r_c
            lo, hi = 0, mlen - 1
            while lo + 2 < hi:
                mid = (lo + hi) // 2
                m0 = self.mus[mid]
                v0 = max(m0 * rho_hi * w_lo - k * lw_lo, m0 * rho_hi * w_hi - k * lw_hi) + r_c * self.log_min[mid] + (k - r_c) * self.log_mout[mid]
                m1 = self.mus[mid + 1]
                v1 = max(m1 * rho_hi * w_lo - k * lw_lo, m1 * rho_hi * w_hi - k * lw_hi) + r_c * self.log_min[mid + 1] + (k - r_c) * self.log_mout[mid + 1]
                if v0 <= v1:
                    hi = mid + 1
                else:
                    lo = mid
            best_c = min(
                max(self.mus[i] * rho_hi * w_lo - k * lw_lo, self.mus[i] * rho_hi * w_hi - k * lw_hi)
                + r_c * self.log_min[i] + (k - r_c) * self.log_mout[i]
                for i in range(lo, hi + 1)
            )

            def eval_e(i: int) -> float:
                mu = self.mus[i]
                if is_sharp:
                    end_e = max(mu * (w_lo - 0.5) - e * lw_lo, mu * (w_hi - 0.5) - e * lw_hi)
                    v = -1e300
                    if r_e >= 1:
                        v = max(v, end_e + (r_e - 1) * self.log_min[i] + (e - r_e) * self.log_mout[i])
                    if r_e + 1 <= e:
                        v = max(v, -n * l2 + end_e + r_e * self.log_min[i] + (e - 1 - r_e) * self.log_mout[i])
                    return v
                end_e = max(mu * w_lo - e * lw_lo, mu * w_hi - e * lw_hi)
                return end_e + r_e * self.log_min[i] + (e - r_e) * self.log_mout[i]

            elo, ehi = 0, e_len - 1
            while elo + 2 < ehi:
                mid = (elo + ehi) // 2
                if eval_e(mid) <= eval_e(mid + 1):
                    ehi = mid + 1
                else:
                    elo = mid
            best_e = min(eval_e(i) for i in range(elo, ehi + 1))
            if best_c + best_e > best_worst:
                best_worst = best_c + best_e
        self._eval_f64_cache[ckey] = best_worst
        return best_worst

    def build_splits_exact(
        self, k: int, r: int, w_lo: Fraction, w_hi: Fraction, rho_hi: Fraction, is_sharp: bool, tight: bool
    ) -> Tuple[Fraction, List[Dict[str, Any]]]:
        n = self.n
        e = n - k
        rc_min = max(0, r - e)
        rc_max = min(r, k)
        wlo_f, whi_f, rho_f = float(w_lo), float(w_hi), float(rho_hi)
        lw_lo, lw_hi, l2 = math.log(wlo_f), math.log(whi_f), math.log(2.0)
        beta_e = Fraction(1, 2) if is_sharp else Fraction(0)
        split_certs: List[Dict[str, Any]] = []
        max_prod = Fraction(0)

        for r_c in range(rc_min, rc_max + 1):
            r_e = r - r_c
            best_c_val = 1e300
            best_c_idx = 0
            rho_f_cap = min(1e12, rho_f)
            for idx, mu in enumerate(self.mus):
                v = max(mu * rho_f_cap * wlo_f - k * lw_lo, mu * rho_f_cap * whi_f - k * lw_hi) + r_c * self.log_min[idx] + (k - r_c) * self.log_mout[idx]
                if v < best_c_val:
                    best_c_val, best_c_idx = v, idx
            if rho_f >= 1e6:
                best_c_idx = 0
            best_e_val = 1e300
            best_e_idx = 0
            e0_val = 1e300
            for idx, mu in enumerate(self.mus):
                if mu > 1e7:
                    break
                if is_sharp:
                    end_e = max(mu * (wlo_f - 0.5) - e * lw_lo, mu * (whi_f - 0.5) - e * lw_hi)
                    mv = -1e300
                    if r_e >= 1:
                        mv = max(mv, end_e + (r_e - 1) * self.log_min[idx] + (e - r_e) * self.log_mout[idx])
                    if r_e + 1 <= e:
                        mv = max(mv, -n * l2 + end_e + r_e * self.log_min[idx] + (e - 1 - r_e) * self.log_mout[idx])
                    v = mv
                else:
                    end_e = max(mu * wlo_f - e * lw_lo, mu * whi_f - e * lw_hi)
                    v = end_e + r_e * self.log_min[idx] + (e - r_e) * self.log_mout[idx]
                if idx == 0:
                    e0_val = v
                if v < best_e_val:
                    best_e_val, best_e_idx = v, idx
            if (not tight) and e0_val <= best_e_val + 0.08:
                best_e_idx = 0

            mu_c_q, min_c, mout_c = self.get_certs(best_c_idx, tight)
            end_c = synth_exp_endpoint_cert(k, mu_c_q, rho_hi, Fraction(0), w_lo, w_hi, tight)
            mu_e_q, min_e, mout_e = self.get_certs(best_e_idx, tight)
            end_e = synth_exp_endpoint_cert(e, mu_e_q, Fraction(1), beta_e, w_lo, w_hi, tight)

            c_part = end_c["bound"] * (min_c["bound"] ** r_c) * (mout_c["bound"] ** (k - r_c))
            if is_sharp:
                b_in = end_e["bound"] * (min_e["bound"] ** (r_e - 1)) * (mout_e["bound"] ** (e - r_e)) if r_e >= 1 else Fraction(0)
                b_out = (Fraction(1, 2) ** n) * end_e["bound"] * (min_e["bound"] ** r_e) * (mout_e["bound"] ** (e - 1 - r_e)) if r_e + 1 <= e else Fraction(0)
                e_part = max(b_in, b_out)
            else:
                e_part = end_e["bound"] * (min_e["bound"] ** r_e) * (mout_e["bound"] ** (e - r_e))
            prod = c_part * e_part
            if prod > max_prod:
                max_prod = prod
            split_certs.append({
                "minC": min_c, "moutC": mout_c, "endC": end_c,
                "minE": min_e, "moutE": mout_e, "endE": end_e,
            })

        lag_bound = compact_rat_upper(max_prod)
        assert check_stage2_lagrange_splits_q(n, k, r, w_lo, w_hi, rho_hi, is_sharp, lag_bound, split_certs)
        return lag_bound, split_certs


M_TH2_DEFAULT = 64


def compute_lam_hi(d_cell: int, m: int, p_prev_nat: int) -> Fraction:
    raw = Fraction(d_cell * (HKZ3_SCALE ** m), p_prev_nat)
    lam_hi = compact_rat_upper(raw)
    assert Fraction(d_cell) * (Fraction(HKZ3_SCALE) ** m) <= lam_hi * Fraction(p_prev_nat)
    return lam_hi


def synth_stage2_witness(
    mu_tab: LagrangeMuTable,
    n: int, k: int, r: int, m: int, j: int, d_cell: int, p_prev_nat: int,
    w_lo: Fraction, w_hi: Fraction, fj: Fraction, b0: Fraction, b_lower: Fraction,
    n_q_min: int, facs: Sequence[Tuple[int, int]], m_th2: int = M_TH2_DEFAULT,
    allow_ladder: bool = True,
) -> Optional[Dict[str, Any]]:
    """Try all 5 `QuarticStage2WitnessExt` mechanisms in order of Lean speed/compactness."""
    dmax_tab = SUBSET_DMAX_TABLE[n]
    e = n - k
    has_dmax = e < len(dmax_tab)
    d_max = dmax_tab[e] if has_dmax else None

    # 1. rhoT3wDmax (tiny! 1 number)
    if has_dmax and d_max is not None:
        if check_stage2_rho_t3w_eta_q(n, k, j, m_th2, d_max, w_hi, fj):
            return {"kind": "rhoT3wDmax", "M_th2": m_th2}
        # 1b. Lever L5a: wComplDmax (zero lamHi, 1 number!)
        if check_stage2_wcompl_eta_q(n, k, j, m_th2, d_max, w_lo, w_hi, fj):
            return {"kind": "wComplDmax", "M_th2": m_th2}

    # Compute PDD Gp threshold: smallest Gp >= 2 such that log(Gp^(k-1) * N_Q * bonus) > B0
    bonus = pdd_bonus_list(facs, k)
    base_log = math.log(n_q_min) + math.log(bonus)
    b0_f = float(b0)
    gp_est = 2
    if b0_f > base_log:
        gp_est = max(2, int(math.ceil(math.exp((b0_f - base_log) / (k - 1)))) )
    # Find smallest Gp >= gp_est that passes exact build_pdd_log_cert_nat
    gp_pdd = None
    pdd_cert_top = None
    for cand_gp in (gp_est, gp_est + 1, gp_est + 2, max(2, int(math.ceil(gp_est * 1.01)) + 1)):
        if cand_gp < 2:
            continue
        pdd_n = (cand_gp ** (k - 1)) * n_q_min * bonus
        pc = build_pdd_log_cert_nat(b0, pdd_n)
        if pc is not None:
            gp_pdd = cand_gp
            pdd_cert_top = pc
            break

    # 2. rhoT3wPdd & Lever L5a wComplPdd (tiny! 5 numbers, zero Lagrange splits)
    if gp_pdd is not None and pdd_cert_top is not None:
        if check_stage2_rho_t3w_eta_q(n, k, j, m_th2, gp_pdd - 1, w_hi, fj):
            mc, kc, cc, dc = pdd_cert_top
            assert check_pdd_log_cert_q(k, n_q_min, facs, gp_pdd, b0, mc, kc, cc, dc)
            return {
                "kind": "rhoT3wPdd", "M_th2": m_th2,
                "row": {"Gp": gp_pdd, "m_c": mc, "k_c": kc, "c_c": cc, "d_c": dc},
            }
        if check_stage2_wcompl_eta_q(n, k, j, m_th2, gp_pdd - 1, w_lo, w_hi, fj):
            mc, kc, cc, dc = pdd_cert_top
            assert check_pdd_log_cert_q(k, n_q_min, facs, gp_pdd, b0, mc, kc, cc, dc)
            return {
                "kind": "wComplPdd", "M_th2": m_th2,
                "row": {"Gp": gp_pdd, "m_c": mc, "k_c": kc, "c_c": cc, "d_c": dc},
            }

    # Prepare Lagrange helper
    th2 = th2_quartic_w(m_th2, j, w_hi, fj)
    lam_hi = compute_lam_hi(d_cell, m, p_prev_nat)
    log_lam_hi = _log_frac(lam_hi)
    wlo_f, whi_f = float(w_lo), float(w_hi)
    sharp_thresh = Fraction(1, 2) / w_hi

    def try_lagrange_for_dcap(d_cap: int, b_tgt: Fraction) -> Optional[Tuple[Fraction, bool, List[Dict[str, Any]], Tuple[int, int, Fraction]]]:
        rho_hi = (Fraction(d_cap) ** 2) * th2
        is_sharp = rho_hi < sharp_thresh
        # Cap rho_f for float mu_C search (for huge rho_hi, mu_C = 0 is optimal anyway!)
        rho_f = 1e12 if (rho_hi > 0 and _log_frac(rho_hi) > 27.6) else float(rho_hi)
        log_lag = mu_tab.eval_log_f64(k, r, wlo_f, whi_f, rho_f, is_sharp)
        if 0.5 * (log_lag + n * log_lam_hi) >= float(b_tgt) - 0.005:
            return None
        for tight in (False, True):
            lag_bound, split_certs = mu_tab.build_splits_exact(k, r, w_lo, w_hi, rho_hi, is_sharp, tight)
            x_u = lag_bound * (lam_hi ** n)
            if 0.5 * _log_frac(x_u) >= float(b_tgt):
                continue
            b_prime, u_cert = build_rat_log_cert(1, x_u, b_limit=b_tgt)
            if b_prime <= b_tgt and check_rat_log_cert(1, x_u, b_tgt, u_cert):
                return lag_bound, is_sharp, split_certs, u_cert
        return None

    # 3. dmax (Lagrange with subsetDmaxTable)
    if has_dmax and d_max is not None:
        res = try_lagrange_for_dcap(d_max, b_lower)
        if res is not None:
            lag_bound, is_sharp, split_certs, u_cert = res
            return {
                "kind": "dmax", "M_th2": m_th2,
                "row": {
                    "lagBound": lag_bound, "isSharp": is_sharp,
                    "splitCerts": split_certs, "lamHi": lam_hi, "uCert": u_cert,
                },
            }

    # 4. pdd (single cutoff Gp + Lagrange)
    if gp_pdd is not None and pdd_cert_top is not None:
        res = try_lagrange_for_dcap(gp_pdd - 1, b_lower)
        if res is not None:
            lag_bound, is_sharp, split_certs, u_cert = res
            mc, kc, cc, dc = pdd_cert_top
            return {
                "kind": "pdd", "M_th2": m_th2,
                "row": {
                    "Gp": gp_pdd, "m_c": mc, "k_c": kc, "c_c": cc, "d_c": dc,
                    "lagBound": lag_bound, "isSharp": is_sharp,
                    "splitCerts": split_certs, "lamHi": lam_hi, "uCert": u_cert,
                },
            }

    # 5. pddLadder (multi-bucket dyadic PDD ladder!)
    if not allow_ladder:
        return None
    # Determine gTop: min of (d_max + 1) and gp_pdd
    use_dmax_top = False
    if has_dmax and d_max is not None and (gp_pdd is None or d_max + 1 <= gp_pdd):
        g_top = d_max + 1
        top_pdd = None
        use_dmax_top = True
    elif gp_pdd is not None and pdd_cert_top is not None:
        g_top = gp_pdd
        top_pdd = pdd_cert_top
    else:
        return None

    if g_top < 2:
        return None

    # Greedy maximal-width bucket builder starting from cur_d = 1 up to g_top - 1 (capped at 10 for fast Lean kernel!)
    buckets: List[Dict[str, Any]] = []
    cur_d = 1
    while cur_d < g_top and len(buckets) < 10:
        if cur_d <= 1:
            b_buck = b_lower
            pdd_b = (0, 0, 0, 1)
        else:
            # Exact PDD lower bound for d >= cur_d
            pdd_n = (cur_d ** (k - 1)) * n_q_min * bonus
            val_log = math.log(pdd_n)
            # Pick clean b_buck slightly below val_log
            b_buck = Fraction(math.floor((val_log - 0.005) * 200), 200)
            pdd_b = build_pdd_log_cert_nat(b_buck, pdd_n)
            while pdd_b is None and b_buck > b_lower:
                b_buck -= Fraction(1, 20)
                pdd_b = build_pdd_log_cert_nat(b_buck, pdd_n)
            if pdd_b is None:
                return None
            if b_buck < b_lower:
                b_buck = b_lower
                pdd_b = build_pdd_log_cert_nat(b_buck, pdd_n)
                if pdd_b is None:
                    return None

        # First check if a SINGLE bucket `[cur_d, g_top - 1]` already closes (e.g. via mu_C = 0 when b_buck is high!)
        def lag_ok_f64(d_hi_cand: int) -> bool:
            if th2 == 0:
                rho_f = 0.0
            else:
                # Avoid float overflow for huge d_hi_cand
                log_rho = 2.0 * math.log(d_hi_cand) + _log_frac(th2)
                rho_f = 1e12 if log_rho > 27.6 else math.exp(log_rho)
            is_sh = rho_f < float(sharp_thresh)
            ll = mu_tab.eval_log_f64(k, r, wlo_f, whi_f, rho_f, is_sh)
            return 0.5 * (ll + n * log_lam_hi) < float(b_buck) - 0.015

        if lag_ok_f64(g_top - 1):
            res_top = try_lagrange_for_dcap(g_top - 1, b_buck)
            if res_top is not None:
                d_hi_best = g_top - 1
                res_best = res_top
            else:
                res_best = None
                d_hi_best = cur_d
        else:
            res_best = None
            d_hi_best = cur_d

        if res_best is None:
            # Cap binary search upper bound at d where rho = 100 (above that mu_C = 0 is already saturated!)
            d_cap_search = g_top - 1
            if th2 > 0:
                d_rho_sat = max(cur_d, int(math.ceil(10.0 / math.sqrt(float(th2)))))
                d_cap_search = min(d_cap_search, d_rho_sat)
            if not lag_ok_f64(cur_d):
                res_cur = try_lagrange_for_dcap(cur_d, b_buck)
                if res_cur is None:
                    return None
                d_hi_best = cur_d
                res_best = res_cur
            else:
                lo_d, hi_d = cur_d, d_cap_search
                best_d = cur_d
                while lo_d <= hi_d:
                    mid_d = (lo_d + hi_d) // 2
                    if lag_ok_f64(mid_d):
                        best_d = mid_d
                        lo_d = mid_d + 1
                    else:
                        hi_d = mid_d - 1
                d_hi_best = best_d
                res_best = try_lagrange_for_dcap(d_hi_best, b_buck)
                while res_best is None and d_hi_best > cur_d:
                    d_hi_best = max(cur_d, (cur_d + d_hi_best) // 2)
                    res_best = try_lagrange_for_dcap(d_hi_best, b_buck)
                if res_best is None:
                    return None

        lag_bound, is_sharp, split_certs, u_cert = res_best
        mc, kc, cc, dc = pdd_b
        buckets.append({
            "dLo": cur_d, "dHi": d_hi_best, "bLower": b_buck,
            "m_c": mc, "k_c": kc, "c_c": cc, "d_c": dc,
            "lagBound": lag_bound, "isSharp": is_sharp,
            "splitCerts": split_certs, "lamHi": lam_hi, "uCert": u_cert,
        })
        cur_d = d_hi_best + 1

    if cur_d < g_top:
        return None
    assert not use_dmax_top or (top_pdd is None and g_top == dmax_tab[e] + 1)
    return {
        "kind": "pddLadder", "M_th2": m_th2,
        "row": {"gTop": g_top, "topPdd": top_pdd, "buckets": buckets},
    }


def fast_stage2_can_close_f64(
    mu_tab: LagrangeMuTable,
    n: int, k: int, r: int, j: int,
    w_lo: float, w_hi: float, fj: float, b0_f: float, b_lower_f: float,
    log_lam_hi: float, log_nq: float, facs: Sequence[Tuple[int, int]],
    qpc_j: float, enable_ladder: bool = True
) -> bool:
    """Fast f64 oracle matching `synth_stage2_witness` to guide coordinate stepping."""
    if fj <= 2.0 * ((1.0 / (k + 1) - 1.0 / (n + 1)) ** 2):
        return True
    th2_f = qpc_j * ((fj / j) ** j)
    dmax_tab = SUBSET_DMAX_TABLE[n]
    e = n - k
    d_max = dmax_tab[e] if e < len(dmax_tab) else None
    bonus_log = math.log(pdd_bonus_list(facs, k))
    gp_pdd = max(2, int(math.ceil(math.exp(max(0.0, (b0_f - (log_nq + bonus_log)) / (k - 1))))) + 1)
    g_top = min(d_max + 1, gp_pdd) if d_max is not None else gp_pdd
    # Check rhoT3w & Lever L5a W-Complement at g_top - 1
    w_cap = min(0.5, ((g_top - 1) ** 2) * th2_f * w_hi)
    q_c = _q_up_f64(M_TH2_DEFAULT, w_cap)
    if q_c * fj <= 4.0 * ((1.0 / (k + 1) - 1.0 / (n + 1)) ** 2) * 0.999:
        return True
    if 0.5 * (n - k) < (1.0 - ((g_top - 1) ** 2) * th2_f) * w_lo * 0.999:
        return True
    # Check Lagrange at g_top - 1 (single cutoff)
    sharp_t = 0.5 / w_hi
    log_th2 = math.log(th2_f) if th2_f > 0.0 else -1e9
    def rho_of(d_val: int) -> float:
        lr = 2.0 * math.log(d_val) + log_th2
        return 1e12 if lr > 27.6 else math.exp(lr)

    rho_top = rho_of(g_top - 1)
    ll_top = mu_tab.eval_log_f64(k, r, w_lo, w_hi, rho_top, rho_top < sharp_t)
    if 0.5 * (ll_top + n * log_lam_hi) < b_lower_f - 0.015:
        return True
    if not enable_ladder:
        return False

    # Fast dyadic PddLadder check (O(log) exponential stepping, matching probe_sound_w17_bounds.py!)
    ll_mu0 = mu_tab.eval_log_f64(k, r, w_lo, w_hi, 1e12, False)
    b_mu0_need = 0.5 * (ll_mu0 + n * log_lam_hi) + 0.015
    cur_d = 1
    for _ in range(18):
        if cur_d >= g_top:
            return True
        b_buck = b_lower_f if cur_d <= 1 else max(b_lower_f, (k - 1) * math.log(cur_d) + log_nq + bonus_log - 0.01)
        if b_buck > b_mu0_need:
            return True
        rc = rho_of(cur_d)
        if 0.5 * (mu_tab.eval_log_f64(k, r, w_lo, w_hi, rc, rc < sharp_t) + n * log_lam_hi) >= b_buck - 0.015:
            return False
        # Exponential step forward (at most 6-8 evals!)
        step = max(1, cur_d // 2)
        best_d = cur_d
        while best_d < g_top - 1:
            cand = min(g_top - 1, best_d + step)
            rm = rho_of(cand)
            if 0.5 * (mu_tab.eval_log_f64(k, r, w_lo, w_hi, rm, rm < sharp_t) + n * log_lam_hi) < b_buck - 0.015:
                best_d = cand
                step = max(step * 2, best_d)
            else:
                break
        cur_d = best_d + 1
    return cur_d >= g_top


# ==============================================================================
# 7. Multi-Stage Cell Chain Builder (`QuarticCellChainExtCert`)
# ==============================================================================


def _eval_hkz3_b_ll_f64(n: int, r: int, d_cell: int, H_val_f: float, fs_f: Sequence[float]) -> Tuple[float, float]:
    """Fast f64 mirror of `build_stage_row` returning `(B_stage, log_lam_hi)`."""
    m = len(fs_f)
    raw_cap = [max(1, int(math.floor(f * HKZ3_SCALE))) for f in fs_f]
    cands = []
    for rho in (1.0, 0.98, 0.95, 0.90, 0.85, 0.793):
        g = pav_geom_rho_f64(fs_f, rho)
        cands.append([min(raw_cap[j], max(1, int(math.floor(g[j] * HKZ3_SCALE)))) for j in range(m)])
    cands.append(list(raw_cap))
    best_p = 0
    for fn in cands:
        ok = True
        for j in range(m - 2, -1, -1):
            if fn[j] >= fn[j + 1]:
                if fn[j + 1] <= 1:
                    ok = False
                    break
                fn[j] = fn[j + 1] - 1
        if not ok or fn[0] <= 0:
            continue
        ps = hkz3_dp_nat_from_fs_nat(fn)
        if ps[-1] > best_p:
            best_p = ps[-1]
    assert best_p > 0
    log_p_last = math.log(best_p) - m * math.log(HKZ3_SCALE)
    c_prod = 1.0
    for j in range(1, m + 1):
        c_prod *= float(flag_C(n, j))
    X_f = 4.0 * (n ** 2) * d_cell / H_val_f
    ratio_f = ((X_f * float(flag_tau(n, r))) / (math.exp(log_p_last) / c_prod)) / (4.0 * (n ** 2) * float(flag_K(n)))
    b_f = 0.5 * n * math.log(ratio_f)
    log_lam = math.log(d_cell) - log_p_last
    return b_f, log_lam


def plan_cell_ladder_f64(
    mu_tab: LagrangeMuTable,
    n: int, r: int, d_cell: int, s_max: int, H_val_f: float,
    wlo_f: float, whi_f: float,
    f0_f: Sequence[float], f_caps_f: Sequence[float],
    b_tgt_f: float, log_nq: float, facs: Sequence[Tuple[int, int]],
    qpc_arr: Sequence[float],
) -> Optional[List[float]]:
    """Fast f64 descending-B ladder planner returning list of intermediate `B_mid` values (empty if direct)."""
    m = len(f0_f)
    b0_f, ll0 = _eval_hkz3_b_ll_f64(n, r, d_cell, H_val_f, f0_f)
    if b0_f <= b_tgt_f - 0.01:
        return []
    b_top, _ = _eval_hkz3_b_ll_f64(n, r, d_cell, H_val_f, f_caps_f)
    if b_top > b_tgt_f - 0.005:
        return None

    def run_plan(enable_ladder: bool, max_st: int = 12, cushion_cap: float = 0.80) -> Optional[Tuple[int, List[float]]]:
        def push_round(b_prior_in: float, b_mid: float) -> Tuple[float, int]:
            f_cur = list(f0_f)
            b_cur, ll_cur = b0_f, ll0
            b_pdd = min(b_cur, b_prior_in)
            for st_i in range(max_st):
                f_nxt = list(f_cur)
                moved = False
                for j in range(1, m + 1):
                    f_hi = f_caps_f[j - 1]
                    if f_cur[j - 1] >= f_hi - 1e-10:
                        continue

                    def ok_at(fv: float) -> bool:
                        k_max = (n - j - 1) if s_max < j else (n - j)
                        for k in range(2, k_max + 1):
                            if not fast_stage2_can_close_f64(
                                mu_tab, n, k, r, j, wlo_f, whi_f, fv, b_pdd, b_mid,
                                ll_cur, log_nq, facs, qpc_arr[j], enable_ladder=enable_ladder
                            ):
                                return False
                        return True

                    if ok_at(f_hi):
                        f_nxt[j - 1] = f_hi
                        moved = True
                    else:
                        lo, hi = math.log(max(1e-12, f_cur[j - 1])), math.log(f_hi)
                        best = f_cur[j - 1]
                        if ok_at(f_cur[j - 1] * 1.005):
                            for _ in range(10):
                                mid = 0.5 * (lo + hi)
                                mv = math.exp(mid)
                                if ok_at(mv):
                                    best = mv
                                    lo = mid
                                else:
                                    hi = mid
                        if best > f_cur[j - 1] * 1.002:
                            f_nxt[j - 1] = best
                            moved = True
                if not moved:
                    break
                prev_b = b_cur
                f_cur = f_nxt
                b_cur, ll_cur = _eval_hkz3_b_ll_f64(n, r, d_cell, H_val_f, f_cur)
                if b_cur < b_pdd:
                    b_pdd = b_cur
                if b_cur <= b_mid - 0.01:
                    return b_cur, st_i + 1
                if prev_b - b_cur < 0.04:
                    break
            return b_cur, max_st

        b_prior = b0_f + 0.02
        b_mids: List[float] = []
        tot_st = 0
        for _ in range(12):
            b_fin, st_fin = push_round(b_prior, b_tgt_f)
            if b_fin <= b_tgt_f - 0.005:
                return tot_st + st_fin, b_mids
            hi_try = b_prior - 0.05
            if hi_try <= b_tgt_f:
                return None
            b_hi, _ = push_round(b_prior, hi_try)
            if b_hi > hi_try - 0.005:
                return None
            lo, hi = b_tgt_f, hi_try
            best_mid = hi_try
            for _ in range(8):
                mid = 0.5 * (lo + hi)
                if push_round(b_prior, mid)[0] <= mid - 0.005:
                    best_mid = mid
                    hi = mid
                else:
                    lo = mid
            drop = b_prior - best_mid
            if drop < 0.03:
                return None
            cushion = min(cushion_cap, 0.30 * drop)
            b_mid_use = min(hi_try, best_mid + cushion)
            _, st_use = push_round(b_prior, b_mid_use)
            b_mids.append(b_mid_use)
            tot_st += st_use
            b_prior = b_mid_use
        return None

    best_plan: Optional[Tuple[int, List[float]]] = None
    # 1. Try fast no-ladder plans first (preferring fewest total steps!)
    r_f8 = run_plan(False, max_st=8, cushion_cap=1.20)
    if r_f8 is not None:
        best_plan = r_f8
        if r_f8[0] <= 12:
            return r_f8[1]
    # 2. Try ladder plans with max_st=12 (fewest rounds!) and max_st=8 (fewest steps/round!)
    for ms, cc in ((12, 0.55), (8, 1.20)):
        cand = run_plan(True, max_st=ms, cushion_cap=cc)
        if cand is not None:
            # Slight preference for no-ladder (factor 1.25x) unless ladder saves substantial stages
            cost_cand = cand[0]
            if best_plan is None or cost_cand < best_plan[0]:
                best_plan = cand
    if best_plan is not None:
        return best_plan[1]
    r_f14 = run_plan(True, max_st=16, cushion_cap=0.45)
    return r_f14[1] if r_f14 is not None else None


def build_cell_chain_ext(
    mu_tab: LagrangeMuTable,
    n: int, r: int, a: int, d_cell: int, s_max: int,
    hw_idx: int, H_val: Fraction,
    w_lo: Fraction, w_hi: Fraction,
    b_scen: Fraction, b_tgt: Fraction,
    n_q_min: int, facs: Sequence[Tuple[int, int]],
    rpp_pool: Dict[Tuple[int, int], Tuple[int, Dict[str, Any]]],
    rpp_list: List[Dict[str, Any]],
    r_per_s: Optional[Dict[int, List[float]]] = None,
    fast_rpp: bool = False,
) -> Optional[Dict[str, Any]]:
    """Build and exact-verify a complete `.hkz3` `QuarticCellChainExtCert` for one cell."""
    m = n - 1 - r
    X = compact_rat_upper(Fraction(4 * (n ** 2) * d_cell) / H_val)
    assert 4 * (n ** 2) * d_cell <= X * H_val

    fs0 = [Fraction(20, 27) * flag_F0(n, j) for j in range(1, m + 1)]
    f0_f = [float(x) for x in fs0]
    wlo_f, whi_f = float(w_lo), float(w_hi)
    log_nq = math.log(n_q_min)
    qpc_arr = [0.0] + [float(q_prod_cap_w_quartic(M_TH2_DEFAULT, w_hi, j)) for j in range(1, m + 1)]

    # Fast f64 descending-B ladder plan BEFORE building any exact RPP or Lagrange certs!
    planned_b_mids: Optional[List[float]] = []
    if r_per_s is not None:
        f_caps_est = [4.0 * ((min(r_per_s[j][: min(j - 1, s_max) + 1]) * 0.999) ** 2) for j in range(1, m + 1)]
        planned_b_mids = plan_cell_ladder_f64(
            mu_tab, n, r, d_cell, s_max, float(H_val), wlo_f, whi_f,
            f0_f, f_caps_est, float(b_scen), log_nq, facs, qpc_arr
        )
        if planned_b_mids is None:
            return None

    init_stage = build_stage_row(n, r, m, d_cell, X, fs0, b_limit=b_scen)
    if init_stage["B_stage"] <= b_scen:
        return {
            "mode": "hkz3", "r": r, "a": a, "dCell": d_cell, "sMax": s_max,
            "hwIdx": hw_idx, "initStage": init_stage, "rounds": [], "steps": [],
        }

    # Fetch/build optimal RppEntry for each j = 1..m at sMax = min(j - 1, s_max)
    def get_rpp(j: int) -> Tuple[int, Dict[str, Any]]:
        eff_s = min(j - 1, s_max)
        key = (j, eff_s)
        if key not in rpp_pool:
            stored_smax = n if eff_s == j - 1 else eff_s
            ent = build_optimal_rpp_entry(n, j, stored_smax, w_lo, w_hi, r_per_s=r_per_s, fast_rpp=fast_rpp)
            idx = len(rpp_list)
            rpp_list.append(ent)
            rpp_pool[key] = (idx, ent)
        return rpp_pool[key]

    rpp_entries = [get_rpp(j) for j in range(1, m + 1)]
    f_max_list = [4 * (ent["r_rad"] ** 2) for (_, ent) in rpp_entries]

    # Re-plan with exact f_max_list in f64 (in case r_rad was backed off slightly)
    f_caps_exact_f = [float(x) for x in f_max_list]
    planned_b_mids = plan_cell_ladder_f64(
        mu_tab, n, r, d_cell, s_max, float(H_val), wlo_f, whi_f,
        f0_f, f_caps_exact_f, float(b_scen), log_nq, facs, qpc_arr
    )
    if planned_b_mids is None:
        return None

    def run_stage_sequence(
        b_prior: Fraction, b_end: Fraction, b_lower: Fraction, allow_ladder: bool = True
    ) -> Optional[List[Dict[str, Any]]]:
        curr = init_stage
        steps: List[Dict[str, Any]] = []
        max_steps = 12 if (not allow_ladder) else 18
        for _step_no in range(max_steps):
            if curr["B_stage"] <= b_end:
                return steps
            p_prev_nat = curr["row"]["PsNat"][-1]
            b0 = min(b_prior, curr["B_stage"])
            lam_hi = compute_lam_hi(d_cell, m, p_prev_nat)
            log_lam_hi = _log_frac(lam_hi)

            new_fs = list(curr["row"]["Fs"])
            advances: List[Dict[str, Any]] = []
            progressed = False

            for j_idx in range(m):
                j = j_idx + 1
                f_prev = curr["row"]["Fs"][j_idx]
                f_cap = f_max_list[j_idx]
                if f_prev >= f_cap:
                    continue

                k_max_j = (n - j - 1) if s_max < j else (n - j)

                def can_close_all_k_f64(fj_f: float, use_lad: bool) -> bool:
                    for k in range(2, k_max_j + 1):
                        if not fast_stage2_can_close_f64(
                            mu_tab, n, k, r, j, wlo_f, whi_f, fj_f, float(b0), float(b_lower),
                            log_lam_hi, log_nq, facs, qpc_arr[j], enable_ladder=use_lad
                        ):
                            return False
                    return True

                # Try fast non-ladder advance first; use pddLadder if allowed AND non-ladder can't make a big jump!
                use_lad_here = False
                if can_close_all_k_f64(float(f_cap), False):
                    fj_try = f_cap
                elif allow_ladder and can_close_all_k_f64(float(f_cap), True):
                    fj_try = f_cap
                    use_lad_here = True
                else:
                    lo_f, hi_f = float(f_prev), float(f_cap)
                    best_no_lad = lo_f
                    if can_close_all_k_f64(lo_f * 1.03, False):
                        l_lo, l_hi = math.log(max(1e-12, lo_f)), math.log(hi_f)
                        for _ in range(10):
                            l_mid = 0.5 * (l_lo + l_hi)
                            if can_close_all_k_f64(math.exp(l_mid), False):
                                l_lo = l_mid
                            else:
                                l_hi = l_mid
                        best_no_lad = math.exp(l_lo)
                    best_lad = best_no_lad
                    thresh_lad = (lo_f * 1.005) if best_no_lad <= lo_f * 1.01 else (best_no_lad * 1.15)
                    if allow_ladder and can_close_all_k_f64(thresh_lad, True):
                        l_lo, l_hi = math.log(max(1e-12, best_no_lad)), math.log(hi_f)
                        for _ in range(10):
                            l_mid = 0.5 * (l_lo + l_hi)
                            if can_close_all_k_f64(math.exp(l_mid), True):
                                l_lo = l_mid
                            else:
                                l_hi = l_mid
                        best_lad = math.exp(l_lo)
                    if allow_ladder and (best_lad > best_no_lad * 1.15 or (best_no_lad <= lo_f * 1.02 and best_lad > lo_f * 1.005)):
                        use_lad_here = True
                        fj_try = min(f_cap, Fraction(math.floor(best_lad * 65536), 65536))
                    elif best_no_lad > lo_f * 1.01:
                        fj_try = min(f_cap, Fraction(math.floor(best_no_lad * 65536), 65536))
                    else:
                        continue
                    if fj_try <= f_prev:
                        continue

                built_adv: Optional[Tuple[Fraction, Dict[str, Any]]] = None
                for _attempt in range(6):
                    if fj_try <= f_prev:
                        break
                    s2_certs: List[Tuple[int, Dict[str, Any]]] = []
                    ok_all = True
                    for k in range(2, k_max_j + 1):
                        if check_t3w_fj_closed_q(n, k, fj_try):
                            continue
                        w = synth_stage2_witness(
                            mu_tab, n, k, r, m, j, d_cell, p_prev_nat,
                            w_lo, w_hi, fj_try, b0, b_lower, n_q_min, facs,
                            allow_ladder=use_lad_here,
                        )
                        if w is None and allow_ladder and (not use_lad_here):
                            w = synth_stage2_witness(
                                mu_tab, n, k, r, m, j, d_cell, p_prev_nat,
                                w_lo, w_hi, fj_try, b0, b_lower, n_q_min, facs,
                                allow_ladder=True,
                            )
                        if w is None:
                            ok_all = False
                            break
                        s2_certs.append((k, w))
                    if ok_all:
                        rpp_idx, _ = rpp_entries[j_idx]
                        built_adv = (fj_try, {"jIdx": j_idx, "rppIdx": rpp_idx, "s2Certs": s2_certs})
                        break
                    fj_try = Fraction(math.floor((0.5 * (float(f_prev) + float(fj_try))) * 65536), 65536)

                if built_adv is not None:
                    fj_ok, adv_obj = built_adv
                    new_fs[j_idx] = fj_ok
                    advances.append(adv_obj)
                    progressed = True

            if not progressed:
                return None

            next_stage = build_stage_row(n, r, m, d_cell, X, new_fs, b_limit=b_end)
            steps.append({"next": next_stage, "advances": advances})
            curr = next_stage
            if curr["B_stage"] <= b_end:
                return steps
        return None

    def run_round_fast_first(b_prior: Fraction, b_end: Fraction, b_lower: Fraction) -> Optional[List[Dict[str, Any]]]:
        st = run_stage_sequence(b_prior, b_end, b_lower, allow_ladder=False)
        if st is not None and len(st) <= 5:
            return st
        st_lad = run_stage_sequence(b_prior, b_end, b_lower, allow_ladder=True)
        if st is None:
            return st_lad
        if st_lad is not None and len(st_lad) + 2 < len(st):
            return st_lad
        return st

    # Execute descending-B rounds dynamically (using planned_b_mids as guidance + adaptive fallback!)
    rounds: List[Dict[str, Any]] = []
    b_prior = init_stage["B_stage"]
    rem_plan = list(planned_b_mids)
    for _rnd_idx in range(16):
        # If no planned rounds left, try closing straight to (b_scen, b_tgt)!
        if not rem_plan:
            final_steps = run_round_fast_first(b_prior, b_scen, b_tgt)
            if final_steps is not None:
                return {
                    "mode": "hkz3", "r": r, "a": a, "dCell": d_cell, "sMax": s_max,
                    "hwIdx": hw_idx, "initStage": init_stage, "rounds": rounds, "steps": final_steps,
                }
            if b_prior - b_tgt <= Fraction(1, 5):
                return None
            bm_f = float(b_tgt + (b_prior - b_tgt) * Fraction(1, 2))
        else:
            bm_f = rem_plan.pop(0)
        b_mid = Fraction(math.ceil(bm_f * 100), 100)
        if b_mid <= b_tgt or b_mid >= b_prior:
            continue
        rd_steps = run_round_fast_first(b_prior, b_mid, b_mid)
        if rd_steps is None:
            for extra in (Fraction(1, 4), Fraction(3, 4), Fraction(3, 2), Fraction(3, 1)):
                b_mid2 = min(b_prior - Fraction(1, 10), b_mid + extra)
                if b_mid2 > b_mid:
                    rd_steps = run_round_fast_first(b_prior, b_mid2, b_mid2)
                    if rd_steps is not None:
                        b_mid = b_mid2
                        break
            if rd_steps is None:
                return None
            rem_plan = [x for x in rem_plan if x < float(b_mid) - 0.15]
        rounds.append({"B_mid": b_mid, "steps": rd_steps})
        b_prior = min(b_prior, b_mid)

    final_steps = run_round_fast_first(b_prior, b_scen, b_tgt)
    if final_steps is not None:
        return {
            "mode": "hkz3", "r": r, "a": a, "dCell": d_cell, "sMax": s_max,
            "hwIdx": hw_idx, "initStage": init_stage, "rounds": rounds, "steps": final_steps,
        }
    return None


# ==============================================================================
# 8. Interval Builder + Adaptive W-Interval & Cell Pareto Merging
# ==============================================================================


def build_w_interval_chain(
    n: int, w_lo: Fraction, w_hi: Fraction, b_scen: Fraction, b_tgt: Fraction,
    n_q_min: int, facs: Sequence[Tuple[int, int]], caps: Dict[Tuple[int, int], int]
) -> Optional[Dict[str, Any]]:
    """Try to build a compact, fully verified `WIntervalChainQuarticExt` on `[w_lo, w_hi]`."""
    r_hi = R_HI_MAP[n]
    mu_tab = LagrangeMuTable(n)

    # Group active (r, a) by rank r
    active_by_r: Dict[int, List[Tuple[int, int]]] = {}
    for (r, a), d in sorted(caps.items()):
        if 1 <= r <= r_hi and d > 0:
            active_by_r.setdefault(r, []).append((a, d))

    all_ranks = sorted(set(active_by_r.keys()) | {r_hi})
    max_j = max(n - 1 - r for r in all_ranks)
    r_per_s = compute_rpp_per_s_table_f64(n, max_j, float(w_lo), float(w_hi))

    hw_table: List[Dict[str, Any]] = []
    hw_idx_by_r: Dict[int, int] = {}
    for r in all_ranks:
        hw_idx_by_r[r] = len(hw_table)
        hw_table.append(build_best_hw_entry(n, r, w_lo, w_hi))

    # Fast Stage-1 feasibility check across ALL active (r, a) and overflow BEFORE building any exact certs!
    d_over = max_odd_le(n) ** r_hi
    s_over = n - 1 - r_hi
    max_b_est = 0.0
    for r_chk, d_chk, s_chk in ([(r_hi, d_over, s_over)] + [(r, d, n - a) for r, ps in active_by_r.items() for (a, d) in ps]):
        m_chk = n - 1 - r_chk
        H_chk = hw_table[hw_idx_by_r[r_chk]]["H_val"]
        X_chk = Fraction(4 * (n ** 2) * d_chk) / H_chk
        fs_est = [Fraction(max(1, math.floor(4.0 * (min(r_per_s[j][: min(j - 1, s_chk) + 1]) ** 2) * 65536)), 65536) for j in range(1, m_chk + 1)]
        _, ps_est = hkz3_dp_nat(fs_est)
        p_est = Fraction(ps_est[-1], HKZ3_SCALE ** m_chk)
        ratio_est = cell_ratio_hkz3(n, r_chk, m_chk, X_chk, p_est)
        b_est_i = 0.5 * n * _log_frac(ratio_est)
        if b_est_i > max_b_est:
            max_b_est = b_est_i
        if b_est_i > float(b_scen) - 0.002:
            return None
    fast_rpp = (max_b_est < float(b_scen) - 0.65)

    rpp_pool: Dict[Tuple[int, int], Tuple[int, Dict[str, Any]]] = {}
    rpp_list: List[Dict[str, Any]] = []

    over_cell = build_cell_chain_ext(
        mu_tab, n, r_hi, r_hi + 1, d_over, s_over,
        hw_idx_by_r[r_hi], hw_table[hw_idx_by_r[r_hi]]["H_val"],
        w_lo, w_hi, b_scen, b_tgt, n_q_min, facs, rpp_pool, rpp_list, r_per_s=r_per_s, fast_rpp=fast_rpp,
    )
    if over_cell is None:
        return None

    # Build cells per rank with Pareto merging!
    cells: List[Dict[str, Any]] = []
    for r in sorted(active_by_r.keys()):
        pairs = active_by_r[r]  # list of (a, d)
        hw_idx = hw_idx_by_r[r]
        H_val = hw_table[hw_idx]["H_val"]

        # Pareto frontier over (s_max = n - a, d): remove dominated (s1 <= s2 and d1 <= d2)
        items = sorted([(n - a, d, a) for (a, d) in pairs], key=lambda x: (x[0], x[1]))
        pareto: List[Tuple[int, int, int]] = []
        for s_i, d_i, a_i in items:
            dominated = any(s_j >= s_i and d_j >= d_i and (s_j > s_i or d_j > d_i) for (s_j, d_j, _) in items)
            if not dominated:
                pareto.append((s_i, d_i, a_i))

        # Try merging ALL active cells of rank r into ONE single cell!
        s_all = max(x[0] for x in pareto)
        d_all = max(x[1] for x in pareto)
        a_rep = min(x[2] for x in pareto)
        merged_one = build_cell_chain_ext(
            mu_tab, n, r, a_rep, d_all, s_all,
            hw_idx, H_val, w_lo, w_hi, b_scen, b_tgt, n_q_min, facs, rpp_pool, rpp_list, r_per_s=r_per_s, fast_rpp=fast_rpp,
        )
        if merged_one is not None:
            cells.append(merged_one)
            continue

        # Otherwise split Pareto items cleanly: try pairwise merging from largest d to smallest,
        # or emit individual Pareto cells!
        rem = list(pareto)
        while rem:
            built = None
            k_take = len(rem)
            while k_take >= 1:
                grp = rem[:k_take]
                s_g = max(x[0] for x in grp)
                d_g = max(x[1] for x in grp)
                a_g = min(x[2] for x in grp)
                cand = build_cell_chain_ext(
                    mu_tab, n, r, a_g, d_g, s_g,
                    hw_idx, H_val, w_lo, w_hi, b_scen, b_tgt, n_q_min, facs, rpp_pool, rpp_list, r_per_s=r_per_s, fast_rpp=fast_rpp,
                )
                if cand is not None:
                    built = cand
                    break
                if k_take == 1:
                    return None
                k_take = max(1, k_take // 2)
            assert built is not None
            cells.append(built)
            rem = rem[k_take:]

    # Exact verification of checkCapCoverQuarticExt
    for r in range(1, r_hi + 1):
        for a in range(r + 1, n + 1):
            d = caps.get((r, a), 0)
            if d > 0:
                assert any(c["r"] == r and d <= c["dCell"] and (n - a) <= c["sMax"] for c in cells), (
                    f"Uncovered cap ({r},{a})={d}!"
                )
    assert over_cell["r"] == r_hi and d_over <= over_cell["dCell"] and s_over <= over_cell["sMax"]

    return {
        "lo": w_lo, "hi": w_hi,
        "hwTable": hw_table,
        "rppTable": rpp_list,
        "cells": cells,
        "overflowCell": over_cell,
    }


def _default_seed_grid(n: int) -> List[Fraction]:
    pts: List[Fraction] = [
        Fraction(1, 2), Fraction(11, 20), Fraction(3, 5), Fraction(13, 20), Fraction(7, 10),
        Fraction(3, 4), Fraction(4, 5), Fraction(17, 20), Fraction(9, 10), Fraction(19, 20),
        Fraction(1, 1), Fraction(21, 20), Fraction(11, 10), Fraction(23, 20), Fraction(6, 5),
        Fraction(5, 4), Fraction(13, 10), Fraction(7, 5), Fraction(3, 2),
        Fraction(17, 10), Fraction(2, 1), Fraction(5, 2), Fraction(7, 2), Fraction(n, 2),
    ]
    pts = sorted(set(p for p in pts if Fraction(1, 2) <= p <= Fraction(n, 2)))
    return pts


def check_w_interval_feasible_f64(
    n: int, w_lo: Fraction, w_hi: Fraction, b_scen: Fraction, n_q_min: int,
    facs: Sequence[Tuple[int, int]], caps: Dict[Tuple[int, int], int]
) -> bool:
    """Fast f64 interval feasibility screen before synthesizing exact Fraction certificates."""
    # Keep interval ratios modest so Stage-2 Lagrange stays sharp and compact (few rounds/steps)!
    if w_lo < Fraction(2, 1) and (w_hi - w_lo) > Fraction(1, 2):
        return False
    r_hi = R_HI_MAP[n]
    active_by_r: Dict[int, List[Tuple[int, int]]] = {}
    for (r, a), d in sorted(caps.items()):
        if 1 <= r <= r_hi and d > 0:
            active_by_r.setdefault(r, []).append((a, d))
    all_ranks = sorted(set(active_by_r.keys()) | {r_hi})
    max_j = max(n - 1 - r for r in all_ranks)
    r_per_s = compute_rpp_per_s_table_f64(n, max_j, float(w_lo), float(w_hi))
    hw_by_r = {r: float(build_best_hw_entry(n, r, w_lo, w_hi)["H_val"]) for r in all_ranks}
    mu_tab = LagrangeMuTable(n)
    wlo_f, whi_f, b_f = float(w_lo), float(w_hi), float(b_scen)
    log_nq = math.log(n_q_min)
    qpc_arr = [0.0] + [float(q_prod_cap_w_quartic(M_TH2_DEFAULT, w_hi, j)) for j in range(1, max_j + 1)]

    # Check overflow + Pareto frontier cells in f64
    d_over = max_odd_le(n) ** r_hi
    s_over = n - 1 - r_hi
    check_list: List[Tuple[int, int, int]] = [(r_hi, d_over, s_over)]
    for r, pairs in active_by_r.items():
        items = [(n - a, d) for (a, d) in pairs]
        for s_i, d_i in items:
            if not any(s_j >= s_i and d_j >= d_i and (s_j > s_i or d_j > d_i) for (s_j, d_j) in items):
                check_list.append((r, d_i, s_i))

    # Stage-1 quick screen first
    for r, d_cell, s_max in check_list:
        m = n - 1 - r
        f_caps = [4.0 * ((min(r_per_s[j][: min(j - 1, s_max) + 1]) * 0.999) ** 2) for j in range(1, m + 1)]
        b_top, _ = _eval_hkz3_b_ll_f64(n, r, d_cell, hw_by_r[r], f_caps)
        if b_top > b_f - 0.008:
            return False

    # Stage-2 ladder screen
    for r, d_cell, s_max in check_list:
        m = n - 1 - r
        f0 = [float(Fraction(20, 27) * flag_F0(n, j)) for j in range(1, m + 1)]
        f_caps = [4.0 * ((min(r_per_s[j][: min(j - 1, s_max) + 1]) * 0.999) ** 2) for j in range(1, m + 1)]
        if plan_cell_ladder_f64(mu_tab, n, r, d_cell, s_max, hw_by_r[r], wlo_f, whi_f, f0, f_caps, b_f, log_nq, facs, qpc_arr) is None:
            return False
    return True


def solve_for_n(n: int) -> Dict[str, Any]:
    t0 = time.time()
    k = n + 1
    r_hi = R_HI_MAP[n]
    d_base = BASE_LCM[n]
    facs = BASE_FACS[n]
    b_tgt = TARGET_B_MAP[n]
    b_pdd = PDD_B_MAP[n]
    b_scen = b_tgt
    caps = get_sound_cap_dict(n)

    # Exact N_Q_min with log(D_base * N_Q_min) < B_pdd certified by checkRatLogCert 2 (D_base * N_Q_min) B_pdd!
    log_nq_target = float(b_pdd) - 0.002 - math.log(d_base)
    exp10 = int(math.floor(log_nq_target / math.log(10.0)))
    mant = math.exp(log_nq_target - exp10 * math.log(10.0))
    n_q_min = int(math.floor(mant * (10 ** 12))) * (10 ** (exp10 - 12))
    _, nq_cert = build_rat_log_cert(2, Fraction(d_base * n_q_min), b_limit=b_pdd)
    assert check_rat_log_cert(2, Fraction(d_base * n_q_min), b_pdd, nq_cert)

    # Phase 1: Fast f64 greedy right-expanding W-interval partition of [1/2, n/2]
    seed_pts = _default_seed_grid(n)
    w_intervals: List[Tuple[Fraction, Fraction]] = []
    cur = Fraction(1, 2)
    w_end = Fraction(n, 2)
    while cur < w_end:
        cands = [p for p in seed_pts if p > cur]
        lo_i, hi_i = 0, len(cands) - 1
        best_hi: Optional[Fraction] = None
        while lo_i <= hi_i:
            mid_i = (lo_i + hi_i) // 2
            if check_w_interval_feasible_f64(n, cur, cands[mid_i], b_scen, n_q_min, facs, caps):
                best_hi = cands[mid_i]
                lo_i = mid_i + 1
            else:
                hi_i = mid_i - 1
        if best_hi is None:
            hi_try = cands[0]
            for _ in range(5):
                hi_try = (cur + hi_try) / 2
                if check_w_interval_feasible_f64(n, cur, hi_try, b_scen, n_q_min, facs, caps):
                    best_hi = hi_try
                    break
        if best_hi is None:
            raise RuntimeError(f"k={k} (n={n}): f64 screen failed at cur={cur} under B={float(b_tgt):.4f}")
        w_intervals.append((cur, best_hi))
        print(f"[k={k}] Phase 1 iv#{len(w_intervals)-1}: [{float(cur):.4f},{float(best_hi):.4f}] ({time.time() - t0:.1f}s)", flush=True)
        cur = best_hi
    print(f"[k={k}] Phase 1 f64 partition: {len(w_intervals)} W-intervals in {time.time() - t0:.1f}s: "
          + ", ".join(f"[{float(a):.3f},{float(b):.3f}]" for a, b in w_intervals), flush=True)

    # Phase 2: Exact Fraction certificate synthesis on each interval (splitting in half if exact misses)
    chains: List[Dict[str, Any]] = []
    queue = list(w_intervals)
    while queue:
        w_lo, w_hi = queue.pop(0)
        iv = build_w_interval_chain(n, w_lo, w_hi, b_scen, b_tgt, n_q_min, facs, caps)
        if iv is not None:
            chains.append(iv)
            print(
                f"[k={k}] W=[{float(iv['lo']):.4f}, {float(iv['hi']):.4f}] EXACT OK: "
                f"{len(iv['hwTable'])} HW, {len(iv['rppTable'])} RPP, {len(iv['cells'])} cells "
                f"(elapsed {time.time() - t0:.1f}s)",
                flush=True,
            )
        else:
            if w_hi - w_lo <= Fraction(1, 320):
                raise RuntimeError(f"k={k} (n={n}): exact synthesis failed on [{w_lo}, {w_hi}]")
            mid = (w_lo + w_hi) / 2
            print(f"[k={k}] Splitting [{float(w_lo):.4f}, {float(w_hi):.4f}] at {float(mid):.4f}", flush=True)
            queue.insert(0, (mid, w_hi))
            queue.insert(0, (w_lo, mid))

    return {
        "n": n, "k": k, "r_hi": r_hi, "D_base": d_base, "facs": facs,
        "B_scen": b_scen, "B_target": b_tgt, "B_pdd": b_pdd,
        "N_Q_min": n_q_min, "nq_cert": nq_cert,
        "chains": chains,
    }


# ==============================================================================
# 9. Lean Source Emitter (`StagedCellsW17Sound{12..15}.lean`)
# ==============================================================================


def fmt_calc_neg_cert(c: Dict[str, Any]) -> str:
    return (
        f"⟨{fmt_rat_lean(c['muLo'])}, {fmt_rat_lean(c['muHi'])}, {c['kMu']}, "
        f"{fmt_rat_lean(c['tbL'])}, {fmt_rat_lean(c['tbR'])}, {c['kB']}, "
        f"{fmt_rat_lean(c['tiL'])}, {fmt_rat_lean(c['tiR'])}, {c['kI']}⟩"
    )


def fmt_calc_pos_cert(c: Dict[str, Any]) -> str:
    return (
        f"⟨{fmt_rat_lean(c['lamLo'])}, {fmt_rat_lean(c['lamHi'])}, {c['kLam']}, "
        f"{fmt_bool(c['isMonoDec'])}, "
        f"{fmt_rat_lean(c['tL'])}, {fmt_rat_lean(c['tR'])}, {c['kB']}⟩"
    )


def fmt_hw_entry(e: Dict[str, Any]) -> str:
    args = " ".join(str(x) for x in e["args"])
    kind = e["kind"]
    cert_str = fmt_calc_neg_cert(e["cert"]) if kind.endswith("Neg") else fmt_calc_pos_cert(e["cert"])
    return f"⟨{e['r']}, {fmt_rat_lean(e['H_val'])}, .std (.{kind} {args} {cert_str})⟩"


def fmt_wf_cell(c: Tuple[Fraction, Fraction, Fraction]) -> str:
    return f"⟨{fmt_rat_lean(c[0])}, {fmt_rat_lean(c[1])}, {fmt_rat_lean(c[2])}⟩"


def fmt_rpp_entry(e: Dict[str, Any]) -> str:
    rows_s = ", ".join(
        f"([{', '.join(fmt_wf_cell(c) for c in ca)}], [{', '.join(fmt_wf_cell(c) for c in cb)}])"
        for (ca, cb) in e["coloopRows"]
    )
    if e.get("kind") == "tang":
        return f"⟨.tang, {e['j']}, {e['sMax']}, {fmt_rat_lean(e['r_rad'])}, ⟨[{rows_s}]⟩⟩"
    return f"⟨.grid {e['M_H']} {e['M_q']}, {e['j']}, {e['sMax']}, {fmt_rat_lean(e['r_rad'])}, ⟨[{rows_s}]⟩⟩"


def fmt_rat_log_cert(c: Tuple[int, int, Fraction]) -> str:
    return f"⟨{c[0]}, {c[1]}, {fmt_rat_lean(c[2])}⟩"


def fmt_cell_row(r: Dict[str, Any]) -> str:
    fs_s = ", ".join(fmt_rat_lean(x) for x in r["Fs"])
    fn_s = ", ".join(str(x) for x in r["FsNat"])
    pn_s = ", ".join(str(x) for x in r["PsNat"])
    b_prime_val = r["B'"]
    return (
        f"⟨{r['r']}, {r['m']}, {r['dCell']}, {fmt_rat_lean(r['X'])}, "
        f"[{fs_s}], [{fn_s}], [{pn_s}], {fmt_rat_lean(b_prime_val)}, {fmt_rat_log_cert(r['cert'])}⟩"
    )


def fmt_stage_row(sr: Dict[str, Any]) -> str:
    return f"⟨{fmt_rat_lean(sr['B_stage'])}, {fmt_cell_row(sr['row'])}⟩"


_INTERN_MIN: Dict[str, str] = {}
_INTERN_MOUT: Dict[str, str] = {}
_INTERN_SC: Dict[str, str] = {}
_INTERN_MIN_DEFS: List[str] = []
_INTERN_MOUT_DEFS: List[str] = []
_INTERN_SC_DEFS: List[str] = []
_INTERN_ACTIVE: bool = False


def _reset_intern_pools() -> None:
    _INTERN_MIN.clear()
    _INTERN_MOUT.clear()
    _INTERN_SC.clear()
    _INTERN_MIN_DEFS.clear()
    _INTERN_MOUT_DEFS.clear()
    _INTERN_SC_DEFS.clear()


def fmt_lag_min(c: Dict[str, Any]) -> str:
    raw = f"⟨{fmt_rat_lean(c['mu'])}, {fmt_rat_lean(c['tL'])}, {fmt_rat_lean(c['tR'])}, {c['kExp']}, {fmt_rat_lean(c['bound'])}⟩"
    if not _INTERN_ACTIVE:
        return raw
    nm = _INTERN_MIN.get(raw)
    if nm is None:
        nm = f"lm_{len(_INTERN_MIN_DEFS)}"
        _INTERN_MIN[raw] = nm
        _INTERN_MIN_DEFS.append(f"def {nm} : LagrangeMinCert := {raw}")
    return nm


def fmt_lag_mout(c: Dict[str, Any]) -> str:
    raw = f"⟨{fmt_rat_lean(c['mu'])}, {fmt_rat_lean(c['tL'])}, {fmt_rat_lean(c['tR'])}, {c['kExp']}, {fmt_rat_lean(c['bound'])}⟩"
    if not _INTERN_ACTIVE:
        return raw
    nm = _INTERN_MOUT.get(raw)
    if nm is None:
        nm = f"lo_{len(_INTERN_MOUT_DEFS)}"
        _INTERN_MOUT[raw] = nm
        _INTERN_MOUT_DEFS.append(f"def {nm} : LagrangeMoutCert := {raw}")
    return nm


def fmt_exp_end(c: Dict[str, Any]) -> str:
    return f"⟨{c['kLo']}, {c['kHi']}, {fmt_rat_lean(c['bound'])}⟩"


def fmt_split_cert(sc: Dict[str, Any]) -> str:
    raw = (
        f"⟨{fmt_lag_min(sc['minC'])}, {fmt_lag_mout(sc['moutC'])}, {fmt_exp_end(sc['endC'])}, "
        f"{fmt_lag_min(sc['minE'])}, {fmt_lag_mout(sc['moutE'])}, {fmt_exp_end(sc['endE'])}⟩"
    )
    if not _INTERN_ACTIVE:
        return raw
    nm = _INTERN_SC.get(raw)
    if nm is None:
        nm = f"lsc_{len(_INTERN_SC_DEFS)}"
        _INTERN_SC[raw] = nm
        _INTERN_SC_DEFS.append(f"def {nm} : Stage2LagrangeSplitCert := {raw}")
    return nm


def fmt_bool(b: bool) -> str:
    return "true" if b else "false"


def fmt_s2_witness(w: Dict[str, Any]) -> str:
    kind = w["kind"]
    m_th2 = w["M_th2"]
    if kind == "rhoT3wDmax":
        return f".rhoT3wDmax {m_th2}"
    if kind == "rhoT3wPdd":
        r = w["row"]
        return f".rhoT3wPdd {m_th2} ⟨{r['Gp']}, {r['m_c']}, {r['k_c']}, {r['c_c']}, {r['d_c']}⟩"
    if kind == "wComplDmax":
        return f".wComplDmax {m_th2}"
    if kind == "wComplPdd":
        r = w["row"]
        return f".wComplPdd {m_th2} ⟨{r['Gp']}, {r['m_c']}, {r['k_c']}, {r['c_c']}, {r['d_c']}⟩"
    if kind == "dmax":
        r = w["row"]
        scs = ", ".join(fmt_split_cert(s) for s in r["splitCerts"])
        return (
            f".dmax {m_th2} ⟨{fmt_rat_lean(r['lagBound'])}, {fmt_bool(r['isSharp'])}, "
            f"[{scs}], {fmt_rat_lean(r['lamHi'])}, {fmt_rat_log_cert(r['uCert'])}⟩"
        )
    if kind == "pdd":
        r = w["row"]
        scs = ", ".join(fmt_split_cert(s) for s in r["splitCerts"])
        return (
            f".pdd {m_th2} ⟨{r['Gp']}, {r['m_c']}, {r['k_c']}, {r['c_c']}, {r['d_c']}, "
            f"{fmt_rat_lean(r['lagBound'])}, {fmt_bool(r['isSharp'])}, "
            f"[{scs}], {fmt_rat_lean(r['lamHi'])}, {fmt_rat_log_cert(r['uCert'])}⟩"
        )
    if kind == "pddLadder":
        r = w["row"]
        tp = "none" if r["topPdd"] is None else f"some ({r['topPdd'][0]}, {r['topPdd'][1]}, {r['topPdd'][2]}, {r['topPdd'][3]})"
        bks = []
        for b in r["buckets"]:
            scs = ", ".join(fmt_split_cert(s) for s in b["splitCerts"])
            bks.append(
                f"⟨{b['dLo']}, {b['dHi']}, {fmt_rat_lean(b['bLower'])}, "
                f"{b['m_c']}, {b['k_c']}, {b['c_c']}, {b['d_c']}, "
                f"{fmt_rat_lean(b['lagBound'])}, {fmt_bool(b['isSharp'])}, "
                f"[{scs}], {fmt_rat_lean(b['lamHi'])}, {fmt_rat_log_cert(b['uCert'])}⟩"
            )
        return f".pddLadder {m_th2} ⟨{r['gTop']}, {tp}, [{', '.join(bks)}]⟩"
    raise ValueError(f"Unknown witness kind {kind}")


def fmt_stage_step(st: Dict[str, Any]) -> str:
    advs = []
    for a in st["advances"]:
        s2s = ", ".join(f"({k}, {fmt_s2_witness(w)})" for (k, w) in a["s2Certs"])
        advs.append(f"⟨{a['jIdx']}, {a['rppIdx']}, [{s2s}]⟩")
    return f"⟨{fmt_stage_row(st['next'])}, [{', '.join(advs)}]⟩"


def emit_cell_chain_flat(name: str, c: Dict[str, Any]) -> List[str]:
    """Emit each stage step as a flat `def` to avoid deep AST nesting / maxRecDepth in Lean 4."""
    out: List[str] = []
    mode_s = ".hkz3" if c["mode"] == "hkz3" else ".vor2D"
    rd_strs: List[str] = []
    for r_i, rd in enumerate(c["rounds"]):
        s_names: List[str] = []
        for s_i, st in enumerate(rd["steps"]):
            sn = f"{name}_r{r_i}_s{s_i}"
            out.append(f"def {sn} : QuarticStageStepIgnition := {fmt_stage_step(st)}")
            s_names.append(sn)
        rd_strs.append(f"⟨{fmt_rat_lean(rd['B_mid'])}, [{', '.join(s_names)}]⟩")
    f_names: List[str] = []
    for s_i, st in enumerate(c["steps"]):
        sn = f"{name}_f{s_i}"
        out.append(f"def {sn} : QuarticStageStepIgnition := {fmt_stage_step(st)}")
        f_names.append(sn)
    out.append(
        f"def {name} : QuarticCellChainIgnitionCert := "
        f"⟨{mode_s}, {c['r']}, {c['a']}, {c['dCell']}, {c['sMax']}, {c['hwIdx']}, "
        f"{fmt_stage_row(c['initStage'])}, [{', '.join(rd_strs)}], [{', '.join(f_names)}]⟩"
    )
    return out


def fmt_cell_chain(c: Dict[str, Any]) -> str:
    rds = ", ".join(
        f"⟨{fmt_rat_lean(rd['B_mid'])}, [{', '.join(fmt_stage_step(s) for s in rd['steps'])}]⟩"
        for rd in c["rounds"]
    )
    sts = ", ".join(fmt_stage_step(s) for s in c["steps"])
    return (
        f"⟨.{c['mode']}, {c['r']}, {c['a']}, {c['dCell']}, {c['sMax']}, {c['hwIdx']}, "
        f"{fmt_stage_row(c['initStage'])}, [{rds}], [{sts}]⟩"
    )


def _emit_cap_section(n: int) -> str:
    if n == 11:
        cases = "\n".join(f"  | {r}, {a} => {d}" for (r, a, d) in K12_SCCONE11_CAPS)
        return f"""/-! ## §1  Pure-Kernel `HasCapSound 11` (`SpecCone + Hadamard`, Zero `GenumCaps`) -/

section CapSound11

/-- Pure-kernel spectral-cone relation-cell caps for `n = 11` (`k = 12`, `r = 2..8`, `r = 1` & `(2, 3)` eliminated). -/
def scCapCone11 (r a : ℕ) : ℕ :=
  match r, a with
{cases}
  | _, _ => 0

private theorem scCapCone11_row1_ok : RelationCapsSpecCone.checkCapRowRangeConeUltra 11 1 1464 1000 scCapCone11 = true := by decide +kernel
private theorem scCapCone11_row2_ok : RelationCapsSpecCone.checkCapRowRangeConeUltra 11 2 1464 1000 scCapCone11 = true := by decide +kernel
private theorem scCapCone11_row3_ok : RelationCapsSpecCone.checkCapRowRangeConeUltra 11 3 1464 1000 scCapCone11 = true := by decide +kernel
private theorem scCapCone11_row4_ok : RelationCapsSpecCone.checkCapRowRangeConeUltra 11 4 1464 1000 scCapCone11 = true := by decide +kernel
private theorem scCapCone11_row5_ok : RelationCapsSpecCone.checkCapRowRangeConeUltra 11 5 1464 1000 scCapCone11 = true := by decide +kernel
private theorem scCapCone11_row6_ok : RelationCapsSpecCone.checkCapRowRangeConeUltra 11 6 1464 1000 scCapCone11 = true := by decide +kernel
private theorem scCapCone11_row7_ok : RelationCapsSpecCone.checkCapRowRangeConeUltra 11 7 1464 1000 scCapCone11 = true := by decide +kernel
private theorem scCapCone11_row8_ok : RelationCapsSpecCone.checkCapRowRangeConeUltra 11 8 1464 1000 scCapCone11 = true := by decide +kernel

private theorem checkProfileSCCone_scCapCone11 {{r a : ℕ}} (hr1 : 1 ≤ r) (hr8 : r ≤ 8) (ha : r + 1 ≤ a) (han : a ≤ 11) :
    RelationCapsSpecCone.checkProfileSCCone r a (scCapCone11 r a) 1464 1000 = true := by
  have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact RelationCapsSpecCone.checkProfileSCCone_of_rowRangeUltra scCapCone11_row1_ok ha han
  · exact RelationCapsSpecCone.checkProfileSCCone_of_rowRangeUltra scCapCone11_row2_ok ha han
  · exact RelationCapsSpecCone.checkProfileSCCone_of_rowRangeUltra scCapCone11_row3_ok ha han
  · exact RelationCapsSpecCone.checkProfileSCCone_of_rowRangeUltra scCapCone11_row4_ok ha han
  · exact RelationCapsSpecCone.checkProfileSCCone_of_rowRangeUltra scCapCone11_row5_ok ha han
  · exact RelationCapsSpecCone.checkProfileSCCone_of_rowRangeUltra scCapCone11_row6_ok ha han
  · exact RelationCapsSpecCone.checkProfileSCCone_of_rowRangeUltra scCapCone11_row7_ok ha han
  · exact RelationCapsSpecCone.checkProfileSCCone_of_rowRangeUltra scCapCone11_row8_ok ha han

private theorem rankR_det_le_scCapCone11 {{a r : ℕ}} (hr1 : 1 ≤ r) (hr8 : r ≤ 8) (ha : r + 1 ≤ a) (han : a ≤ 11)
    {{v : Fin a → ℕ}} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 11 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 11 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 11 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {{h : Fin r → Fin a → ℤ}}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) = Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (scCapCone11 r a : ℝ) :=
  RelationCapsSpecCone.rankR_profile_det_le_of_checkCone hr1 ha (by omega) (by omega)
    (checkProfileSCCone_scCapCone11 hr1 hr8 ha han)
    (by have h := SpecConeSound.rieszDelta_eleven_ge; push_cast at h; exact h)
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

/-- Full `HasCapSound 11` cap function (`min hadamardCap scCapCone11`, `r_hi = 8`, zero `GenumCaps`). -/
def cap11Sound (r a : ℕ) : ℕ :=
  min (SpecConeSound.hadamardCap 11 r a) (SpecConeSound.capWithOverflow 11 1 8 scCapCone11 r a)

theorem cap11Sound_sound : HasCapSound 11 cap11Sound := by
  have hδ : (0 : ℝ) < rieszDelta 11 := by
    have h := SpecConeSound.rieszDelta_eleven_ge; push_cast at h; linarith
  have hrange : SpecConeSound.HasCapSoundRange 11 1 8 scCapCone11 :=
    SpecConeSound.hasCapSoundRange_of_rankR_det (by omega) (by omega) hδ.le scCapCone11 @rankR_det_le_scCapCone11
  exact hasCapSound_min SpecConeSound.hadamardCap11_sound
    (SpecConeSound.hasCapSound_of_range (by omega) hδ hrange)

end CapSound11"""

    if n == 12:
        return """/-! ## §1  Pure-Kernel `HasCapSound 12` (`SpecConeSound.scCapCone12Full` + `r=1,(2,3)` Elim + `genumCaps12_deg2`) -/

section CapSound12

/-- Pure-kernel spectral-cone elimination of `r = 1` and `(2, 3)` on `n = 12` (`k = 13`). -/
def cap12LowElim (r a : ℕ) : ℕ :=
  if r = 1 then 0
  else if r = 2 ∧ a = 3 then 0
  else SpecConeSound.hadamardCap 12 r a

private theorem cap12LowElim_row1_ok :
    RelationCapsSpecCone.checkCapRowRangeConeUltra 12 1 2230 1000 cap12LowElim = true := by
  decide +kernel

private theorem cap12LowElim_row2_ok :
    RelationCapsSpecCone.checkCapRowRangeConeUltra 12 2 2230 1000 cap12LowElim = true := by
  decide +kernel

private theorem rankR_det_le_cap12LowElim {a r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (ha : r + 1 ≤ a) (han : a ≤ 12)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 12 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 12 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 12 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) = Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (cap12LowElim r a : ℝ) := by
  have hδ_12 : (2230 : ℝ) / 1000 ≤ rieszDelta 12 := by
    have h := RelationCapsSpecCone.rieszDelta_twelve_ge; push_cast at h; exact h
  have hcases : r = 1 ∨ r = 2 := by omega
  rcases hcases with rfl | rfl
  · exact RelationCapsSpecCone.rankR_profile_det_le_of_checkCone (by omega) ha (by omega) (by omega)
      (RelationCapsSpecCone.checkProfileSCCone_of_rowRangeUltra cap12LowElim_row1_ok ha han)
      hδ_12 hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  · exact RelationCapsSpecCone.rankR_profile_det_le_of_checkCone (by omega) ha (by omega) (by omega)
      (RelationCapsSpecCone.checkProfileSCCone_of_rowRangeUltra cap12LowElim_row2_ok ha han)
      hδ_12 hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

/-- Combined `HasCapSound 12` cap function (`genumCaps12_deg2` + `scCapCone12Full` + pure-kernel `r=1,(2,3)` elim). -/
def cap12Sound : ℕ → ℕ → ℕ :=
  capFromList GenumCapsDeg2Low.genumCaps12_deg2
    (fun r' a' => min (SpecConeSound.scCapCone12Full r' a') (SpecConeSound.capWithOverflow 12 1 2 cap12LowElim r' a'))

theorem cap12Sound_sound
    (hgen : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2) :
    HasCapSound 12 cap12Sound := by
  have hδ : (0 : ℝ) < rieszDelta 12 := by
    have h := RelationCapsSpecCone.rieszDelta_twelve_ge; push_cast at h; linarith
  have hrange : SpecConeSound.HasCapSoundRange 12 1 2 cap12LowElim :=
    SpecConeSound.hasCapSoundRange_of_rankR_det (by omega) (by omega) hδ.le cap12LowElim @rankR_det_le_cap12LowElim
  exact hasCapSound_of_hasRelationCellCaps hgen
    (hasCapSound_min SpecConeSound.scCapCone12Full_sound
      (SpecConeSound.hasCapSound_of_range (by omega) hδ hrange))

end CapSound12"""

    return f"""/-! ## §1  Pure-Kernel `HasCapSound {n}` (`SpecConeSound.scCapCone{n}Full` + `genumCaps{n}_deg2`) -/

section CapSound{n}

/-- Combined `HasCapSound {n}` cap function (`genumCaps{n}_deg2` over `SpecConeSound.scCapCone{n}Full`). -/
def cap{n}Sound : ℕ → ℕ → ℕ :=
  capFromList GenumCapsDeg2Low.genumCaps{n}_deg2 SpecConeSound.scCapCone{n}Full

theorem cap{n}Sound_sound
    (hgen : GenumCaps.HasRelationCellCaps {n} GenumCapsDeg2Low.genumCaps{n}_deg2) :
    HasCapSound {n} cap{n}Sound :=
  hasCapSound_of_hasRelationCellCaps hgen SpecConeSound.scCapCone{n}Full_sound

end CapSound{n}"""


def _emit_mono_nq_section() -> str:
    return """/-! ## §2  Pure-Kernel `N_Q` Monotonicity for `checkWIntervalChainIgnition` -/

section MonoNQ

private theorem checkPddLogCertQ_mono_NQ {k N1 N2 : ℕ} {facs : List (ℕ × ℕ)} {gVal : ℕ}
    {bThresh : ℚ} {m_c k_c c_c d_c : ℕ} (hN : N1 ≤ N2)
    (h : checkPddLogCertQ k N1 facs gVal bThresh m_c k_c c_c d_c = true) :
    checkPddLogCertQ k N2 facs gVal bThresh m_c k_c c_c d_c = true := by
  unfold checkPddLogCertQ at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨⟨hk, hg, hd, hp1⟩, hB⟩, hpow⟩
  have hle : gVal ^ (k - 1) * N1 * pddBonusList facs k ≤ gVal ^ (k - 1) * N2 * pddBonusList facs k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN)
  refine ⟨⟨⟨hk, hg, hd, lt_of_lt_of_le hp1 hle⟩, hB⟩, lt_of_lt_of_le hpow ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)

private theorem checkStage2LagrangePddRowEtaQ_mono_NQ {n k r j M N1 N2 : ℕ} {facs : List (ℕ × ℕ)}
    {W_lo W_hi Fj etaSq B0 B_lower : ℚ} {row : Stage2LagrangePddRow} (hN : N1 ≤ N2)
    (h : checkStage2LagrangePddRowEtaQ n k r j M N1 facs W_lo W_hi Fj etaSq B0 B_lower row = true) :
    checkStage2LagrangePddRowEtaQ n k r j M N2 facs W_lo W_hi Fj etaSq B0 B_lower row = true := by
  unfold checkStage2LagrangePddRowEtaQ at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨hk, hgp, hd, hp1, hth, hlag, hlam⟩, hB⟩, hpow⟩, hspl⟩, hcert⟩
  have hle : row.Gp ^ (k - 1) * N1 * pddBonusList facs k ≤ row.Gp ^ (k - 1) * N2 * pddBonusList facs k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN)
  refine ⟨⟨⟨⟨⟨hk, hgp, hd, lt_of_lt_of_le hp1 hle, hth, hlag, hlam⟩, hB⟩, lt_of_lt_of_le hpow ?_⟩, hspl⟩, hcert⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)

private theorem checkPddLadderBucketsEtaQ_mono_NQ {n k r j M N1 N2 : ℕ} {facs : List (ℕ × ℕ)}
    {W_lo W_hi Fj etaSq B_lower : ℚ} (hN : N1 ≤ N2) :
    ∀ {buckets : List Stage2LagrangePddBucket} {curD gTop : ℕ},
      checkPddLadderBucketsEtaQ n k r j M N1 facs W_lo W_hi Fj etaSq B_lower curD gTop buckets = true →
      checkPddLadderBucketsEtaQ n k r j M N2 facs W_lo W_hi Fj etaSq B_lower curD gTop buckets = true
  | [], _, _, h => h
  | b :: rest, curD, gTop, h => by
    unfold checkPddLadderBucketsEtaQ at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    rcases h with ⟨⟨⟨⟨h1, hpdd⟩, hspl⟩, hcert⟩, hrest⟩
    refine ⟨⟨⟨⟨h1, ?_⟩, hspl⟩, hcert⟩, checkPddLadderBucketsEtaQ_mono_NQ hN hrest⟩
    split_ifs at hpdd ⊢
    · exact hpdd
    · exact checkPddLogCertQ_mono_NQ hN hpdd

private theorem checkStage2WitnessIgnition_mono_NQ {mode : QuarticPoolMode} {n k r m j dCell sMax pPrevNat N1 N2 : ℕ}
    {facs : List (ℕ × ℕ)} {W_lo W_hi Fj B0 B_lower : ℚ} {w : QuarticStage2WitnessIgnition} (hN : N1 ≤ N2)
    (h : w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower (some (N1, facs)) = true) :
    w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower (some (N2, facs)) = true := by
  cases w with
  | dmax M_th2 row => exact h
  | rhoT3wDmax M_th2 => exact h
  | wComplDmax M_th2 => exact h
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

private theorem checkQuarticStageStepsIgnition_mono_NQ {mode : QuarticPoolMode} {n r m dCell sMax N1 N2 : ℕ}
    {facs : List (ℕ × ℕ)} {X W_lo W_hi bPrior B_end B_lower : ℚ}
    {rppTable : List QuarticRppEntryIgnition} (hN : N1 ≤ N2) :
    ∀ {steps : List QuarticStageStepIgnition} {curr : QuarticStageRow},
      checkQuarticStageStepsIgnition mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower
        (some (N1, facs)) rppTable curr steps = true →
      checkQuarticStageStepsIgnition mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower
        (some (N2, facs)) rppTable curr steps = true
  | [], _, h => h
  | step :: rest, curr, h => by
    unfold checkQuarticStageStepsIgnition at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨?_, checkQuarticStageStepsIgnition_mono_NQ hN h.2⟩
    have hs := h.1
    unfold checkQuarticStageStepIgnition at hs ⊢
    simp only [Bool.and_eq_true, List.all_eq_true] at hs ⊢
    refine ⟨hs.1, fun jIdx hj => ?_⟩
    have hc := hs.2 jIdx hj
    simp only [Bool.or_eq_true] at hc ⊢
    rcases hc with hmono | hadv
    · exact Or.inl hmono
    · right
      cases hf : step.advances.find? (fun a => a.jIdx == jIdx) with
      | none => simp [hf] at hadv
      | some adv =>
        simp only [hf, Bool.and_eq_true] at hadv ⊢
        refine ⟨hadv.1, ?_⟩
        have ha := hadv.2
        unfold checkQuarticLevelAdvanceIgnition at ha ⊢
        cases hr : rppTable[adv.rppIdx]? with
        | none => simp [hr] at ha
        | some rpp =>
          simp only [hr, Bool.and_eq_true, List.all_eq_true] at ha ⊢
          refine ⟨ha.1, fun off hoff => ?_⟩
          have hk := ha.2 off hoff
          simp only [Bool.or_eq_true] at hk ⊢
          rcases hk with ht3w | hs2
          · exact Or.inl ht3w
          · right
            cases hw : adv.s2Certs.find? (fun p => p.1 == off + 2) with
            | none => simp [hw] at hs2
            | some pw =>
              simp only [hw] at hs2 ⊢
              exact checkStage2WitnessIgnition_mono_NQ hN hs2

private theorem checkQuarticLadderRoundsIgnition_mono_NQ {mode : QuarticPoolMode} {n r m dCell sMax N1 N2 : ℕ}
    {facs : List (ℕ × ℕ)} {X W_lo W_hi B_scen B_tgt : ℚ}
    {rppTable : List QuarticRppEntryIgnition} {initStage : QuarticStageRow} {finalSteps : List QuarticStageStepIgnition}
    (hN : N1 ≤ N2) :
    ∀ {rounds : List QuarticLadderRoundIgnition} {bPrior : ℚ},
      checkQuarticLadderRoundsIgnition mode n r m dCell sMax X W_lo W_hi B_scen B_tgt
        (some (N1, facs)) rppTable initStage finalSteps bPrior rounds = true →
      checkQuarticLadderRoundsIgnition mode n r m dCell sMax X W_lo W_hi B_scen B_tgt
        (some (N2, facs)) rppTable initStage finalSteps bPrior rounds = true
  | [], _, h => checkQuarticStageStepsIgnition_mono_NQ hN h
  | rd :: rest, bPrior, h => by
    unfold checkQuarticLadderRoundsIgnition at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨checkQuarticStageStepsIgnition_mono_NQ hN h.1, checkQuarticLadderRoundsIgnition_mono_NQ hN h.2⟩

private theorem checkWIntervalChainIgnition_mono_NQ {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {bPrior : Option ℚ} {B_scen B_tgt : ℚ} {tailLeCtx tailGeCtx : Option (ℕ × ℚ)}
    {facs : List (ℕ × ℕ)} {iv : WIntervalChainIgnition} (hN : N1 ≤ N2)
    (h : checkWIntervalChainIgnition n r_hi cap bPrior B_scen B_tgt tailLeCtx tailGeCtx (some (N1, facs)) iv = true) :
    checkWIntervalChainIgnition n r_hi cap bPrior B_scen B_tgt tailLeCtx tailGeCtx (some (N2, facs)) iv = true := by
  have hcell_mono : ∀ c : QuarticCellChainIgnitionCert,
      checkQuarticCellChainIgnition n iv.lo iv.hi bPrior B_scen B_tgt (some (N1, facs)) iv.hwTable iv.rppTable c = true →
      checkQuarticCellChainIgnition n iv.lo iv.hi bPrior B_scen B_tgt (some (N2, facs)) iv.hwTable iv.rppTable c = true := by
    intro c hc
    unfold checkQuarticCellChainIgnition at hc ⊢
    cases hhw : iv.hwTable[c.hwIdx]? with
    | none => simp [hhw] at hc
    | some hw =>
      simp only [hhw, Bool.and_eq_true] at hc ⊢
      exact ⟨hc.1, checkQuarticLadderRoundsIgnition_mono_NQ hN hc.2⟩
  unfold checkWIntervalChainIgnition at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, fun c hc => hcell_mono c (h.1.2 c hc)⟩, hcell_mono _ h.2⟩

private theorem nq_le_primes_prod_of_primeCert {D_base N_Q_min : ℕ} {B_tgt : ℚ} {nqCert : RatLogCert}
    (hD_pos : 0 < D_base)
    (hlog_lo : checkRatLogCert 2 ((D_base * N_Q_min : ℕ) : ℚ) B_tgt nqCert = true)
    (pc : W17QuarticPrimeCert) (hprime : pc.check = true) (hD_eq : pc.D = D_base)
    (hB_cert : B_tgt ≤ pc.B_cert) :
    N_Q_min ≤ pc.primes.prod := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hNQ : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by
    simpa using List.prod_toFinset id hpc.1
  have hlt_hi : (B_tgt : ℝ) < Real.log ((D_base * pc.primes.prod : ℕ) : ℝ) := by
    have h1 := lt_of_le_of_lt (Rat.cast_le (K := ℝ).mpr hB_cert) hpc.2.2.2
    rwa [hD_eq, hNQ] at h1
  have hlt_lo : Real.log ((D_base * N_Q_min : ℕ) : ℝ) < (B_tgt : ℝ) := by
    have h1 := half_mul_log_lt_of_checkRatLogCert hlog_lo
    norm_num at h1
    simpa using h1
  by_contra hgt
  push Not at hgt
  have hprod_pos : 0 < D_base * pc.primes.prod := by
    have hp : 0 < ∏ q ∈ pc.primes.toFinset, q := Finset.prod_pos fun q hq => (hpc.2.1 q hq).1.pos
    rw [hNQ] at hp
    exact Nat.mul_pos hD_pos hp
  have hle : (D_base * pc.primes.prod : ℕ) ≤ D_base * N_Q_min := Nat.mul_le_mul_left D_base hgt.le
  have hlog_le : Real.log ((D_base * pc.primes.prod : ℕ) : ℝ) ≤ Real.log ((D_base * N_Q_min : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hprod_pos) (by exact_mod_cast hle)
  linarith

end MonoNQ"""


def emit_lean_file(res: Dict[str, Any]) -> Path:
    n = res["n"]
    k = res["k"]
    r_hi = res["r_hi"]
    d_base = res["D_base"]
    facs = res["facs"]
    b_scen = res["B_scen"]
    b_tgt = res["B_target"]
    b_pdd = res["B_pdd"]
    n_q_min = res["N_Q_min"]
    nq_cert = res["nq_cert"]
    chains = res["chains"]

    out_path = SIEVE_DIR / f"StagedCellsW17Sound{k}.lean"
    extra_imports = ""
    if n == 11:
        extra_imports = "public import LonelyRunner.Sieve.RelationCapsSpecCone\n"
    else:
        extra_imports = (
            "public import LonelyRunner.Sieve.GenumCapsDeg2Low\n"
            + ("public import LonelyRunner.Sieve.RelationCapsSpecCone\n" if n == 12 else "")
        )

    facs_str = ", ".join(f"({p}, {vp})" for (p, vp) in facs)
    cap_name = f"cap{n}Sound"

    lines: List[str] = [
        "module",
        "",
        "public import Mathlib",
        "public import LonelyRunner.Sieve.QuarticIgnitionBridge",
        "public import LonelyRunner.Sieve.SpecConeSound",
        extra_imports.rstrip("\n"),
        "",
        "@[expose] public section",
        "",
        f"/-!",
        f"# 100%-Sound, Zero-`hcell`, Zero-`hcone` `W17Quartic` Certificates (`k = {k}`, `n = {n}`)",
        "",
        f"Generated deterministically by `scripts/emit_w17_sound_k12_15.py`.",
        f"- Un-pooled `HKZ-3` (`mode := .hkz3`, `etaSq = 1`), 30-tangent coloop-bounded `R++` (`s = 0` always checked),",
        f"  `L5b` coloop-complement, `L5a` `W`-complement, raised odd-Hadamard `r_hi = {r_hi}`, `{len(chains)}` `W`-intervals.",
        f"- `D_base = {d_base}`, `B_scen = {float(b_scen):.4f}`, `B_target = {float(b_tgt):.4f}`.",
        f"- Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.",
        f"-/",
        "",
        f"namespace LonelyRunner.StagedCellsW17Sound{k}",
        "",
        "open scoped BigOperators Matrix",
        "open LonelyRunner",
        "open LonelyRunner.Staged",
        "open LonelyRunner.PddWaste",
        "open LonelyRunner.LinearMetricW",
        "open LonelyRunner.Hkz3Pooling",
        "open LonelyRunner.GenumCaps",
        "open LonelyRunner.GenumCapsExtra",
        "open LonelyRunner.Voronoi2DPooling",
        "open LonelyRunner.ColoopLambdaShift",
        "open LonelyRunner.QuarticSharpCore",
        "open LonelyRunner.QuarticColoopBridge",
        "open LonelyRunner.QuarticFlagDispatch",
        "open LonelyRunner.QuarticFlagDispatchExt",
        "open LonelyRunner.QuarticIgnitionBridge",
        "open LonelyRunner.RelationCaps",
        "",
        "set_option exponentiation.threshold 8192",
        "set_option maxRecDepth 4096",
        "set_option Elab.async false",
        "",
        _emit_cap_section(n),
        "",
        _emit_mono_nq_section(),
        "",
        f"/-! ## §3  Parameters & `N_Q_min` Log Threshold (`k = {k}`, `n = {n}`) -/",
        "",
        f"def D_base_W17Sound_{n} : ℕ := {d_base}",
        f"def facs_W17Sound_{n} : List (ℕ × ℕ) := [{facs_str}]",
        f"def B_scen_W17Sound_{n} : ℚ := {fmt_rat_lean(b_scen)}",
        f"def B_target_W17Sound_{n} : ℚ := {fmt_rat_lean(b_tgt)}",
        f"def B_pdd_W17Sound_{n} : ℚ := {fmt_rat_lean(b_pdd)}",
        f"def N_Q_min_W17Sound_{n} : ℕ := {n_q_min}",
        f"def nqCert_W17Sound_{n} : RatLogCert := {fmt_rat_log_cert(nq_cert)}",
        "",
        f"theorem facs_W17Sound_{n}_ok : checkDvdFacs D_base_W17Sound_{n} facs_W17Sound_{n} = true := by decide +kernel",
        f"theorem B_scen_le_target_W17Sound_{n} : B_scen_W17Sound_{n} ≤ B_target_W17Sound_{n} := by decide +kernel",
        f"theorem B_target_le_pdd_W17Sound_{n} : B_target_W17Sound_{n} ≤ B_pdd_W17Sound_{n} := by decide +kernel",
        f"theorem nqCert_W17Sound_{n}_ok : checkRatLogCert 2 ((D_base_W17Sound_{n} * N_Q_min_W17Sound_{n} : ℕ) : ℚ) B_pdd_W17Sound_{n} nqCert_W17Sound_{n} = true := by decide +kernel",
        "",
        f"/-! ## §4  Modular Per-Interval `WIntervalChainIgnition` Certificates ({len(chains)} intervals) -/",
        "",
        "section WIntervalChains",
        "",
    ]

    global _INTERN_ACTIVE
    _reset_intern_pools()
    _INTERN_ACTIVE = True
    iv_blocks: List[str] = []
    for idx, iv in enumerate(chains):
        pfx = f"iv_{n}_{idx}"
        blk: List[str] = []
        hw_s = ",\n  ".join(fmt_hw_entry(e) for e in iv["hwTable"])
        blk.append(f"def {pfx}_hw : List QuarticHWEntryIgnition := [\n  {hw_s}\n]")
        for r_i, re_ent in enumerate(iv["rppTable"]):
            blk.append(f"def {pfx}_rpp{r_i} : QuarticRppEntryIgnition := {fmt_rpp_entry(re_ent)}")
        rpp_list_s = ", ".join(f"{pfx}_rpp{r_i}" for r_i in range(len(iv["rppTable"])))
        blk.append(f"def {pfx}_rpp : List QuarticRppEntryIgnition := [{rpp_list_s}]")
        # Emit each cell's steps as flat defs so Lean elaborates in O(1) depth with zero maxRecDepth issues!
        for c_i, cell in enumerate(iv["cells"]):
            blk.extend(emit_cell_chain_flat(f"{pfx}_c{c_i}", cell))
        blk.extend(emit_cell_chain_flat(f"{pfx}_over", iv["overflowCell"]))
        cells_list_s = ", ".join(f"{pfx}_c{c_i}" for c_i in range(len(iv["cells"])))
        blk.append(
            f"def {pfx} : WIntervalChainIgnition :=\n"
            f"  ⟨{fmt_rat_lean(iv['lo'])}, {fmt_rat_lean(iv['hi'])}, {pfx}_hw, {pfx}_rpp, [{cells_list_s}], {pfx}_over⟩"
        )
        blk.append("")
        blk.append(f"set_option maxHeartbeats 1600000 in")
        blk.append(f"private theorem {pfx}_hw_ok : {pfx}.hwTable.all (QuarticHWEntryIgnition.check {n} {pfx}.lo {pfx}.hi none) = true := by decide +kernel")
        if iv["rppTable"]:
            for r_i in range(len(iv["rppTable"])):
                blk.append(f"set_option maxHeartbeats 2400000 in")
                blk.append(f"private theorem {pfx}_rpp{r_i}_ok : QuarticRppEntryIgnition.check {n} {pfx}.lo {pfx}.hi none {pfx}_rpp{r_i} = true := by decide +kernel")
            r_rcases = " | ".join(["rfl"] * len(iv["rppTable"]))
            r_branches = "\n".join(f"  · exact {pfx}_rpp{r_i}_ok" for r_i in range(len(iv["rppTable"])))
            blk.append(
                f"private theorem {pfx}_rpp_ok : {pfx}.rppTable.all (QuarticRppEntryIgnition.check {n} {pfx}.lo {pfx}.hi none) = true := by\n"
                f"  rw [List.all_eq_true]\n"
                f"  intro e he\n"
                f"  simp only [{pfx}, {pfx}_rpp, List.mem_cons, List.not_mem_nil, or_false] at he\n"
                f"  rcases he with {r_rcases}\n"
                f"{r_branches}"
            )
        else:
            blk.append(f"private theorem {pfx}_rpp_ok : {pfx}.rppTable.all (QuarticRppEntryIgnition.check {n} {pfx}.lo {pfx}.hi none) = true := by decide +kernel")
        blk.append(f"private theorem {pfx}_cov_ok : checkCapCoverIgnition {n} {r_hi} {cap_name} {pfx} = true := by decide +kernel")
        blk.append(f"set_option maxHeartbeats 3200000 in")
        blk.append(
            f"private theorem {pfx}_over_ok : checkQuarticCellChainIgnition {n} {pfx}.lo {pfx}.hi none "
            f"B_scen_W17Sound_{n} B_target_W17Sound_{n} (some (N_Q_min_W17Sound_{n}, facs_W17Sound_{n})) "
            f"{pfx}.hwTable {pfx}.rppTable {pfx}.overflowCell = true := by decide +kernel"
        )
        if iv["cells"]:
            for c_i in range(len(iv["cells"])):
                blk.append(f"set_option maxHeartbeats 8000000 in")
                blk.append(
                    f"private theorem {pfx}_c{c_i}_ok : checkQuarticCellChainIgnition {n} {pfx}.lo {pfx}.hi none "
                    f"B_scen_W17Sound_{n} B_target_W17Sound_{n} (some (N_Q_min_W17Sound_{n}, facs_W17Sound_{n})) "
                    f"{pfx}.hwTable {pfx}.rppTable {pfx}_c{c_i} = true := by decide +kernel"
                )
            c_rcases = " | ".join(["rfl"] * len(iv["cells"]))
            c_branches = "\n".join(f"  · exact {pfx}_c{c_i}_ok" for c_i in range(len(iv["cells"])))
            blk.append(
                f"private theorem {pfx}_cells_ok : {pfx}.cells.all (checkQuarticCellChainIgnition {n} {pfx}.lo {pfx}.hi none "
                f"B_scen_W17Sound_{n} B_target_W17Sound_{n} (some (N_Q_min_W17Sound_{n}, facs_W17Sound_{n})) "
                f"{pfx}.hwTable {pfx}.rppTable) = true := by\n"
                f"  rw [List.all_eq_true]\n"
                f"  intro c hc\n"
                f"  simp only [{pfx}, List.mem_cons, List.not_mem_nil, or_false] at hc\n"
                f"  rcases hc with {c_rcases}\n"
                f"{c_branches}"
            )
        else:
            blk.append(
                f"private theorem {pfx}_cells_ok : {pfx}.cells.all (checkQuarticCellChainIgnition {n} {pfx}.lo {pfx}.hi none "
                f"B_scen_W17Sound_{n} B_target_W17Sound_{n} (some (N_Q_min_W17Sound_{n}, facs_W17Sound_{n})) "
                f"{pfx}.hwTable {pfx}.rppTable) = true := by decide +kernel"
            )
        blk.append(
            f"theorem {pfx}_ok : checkWIntervalChainIgnition {n} {r_hi} {cap_name} none "
            f"B_scen_W17Sound_{n} B_target_W17Sound_{n} none none (some (N_Q_min_W17Sound_{n}, facs_W17Sound_{n})) {pfx} = true :=\n"
            f"  checkWIntervalChainIgnition_of_parts {pfx}_hw_ok {pfx}_rpp_ok {pfx}_cov_ok {pfx}_cells_ok {pfx}_over_ok"
        )
        blk.append("")
        iv_blocks.append("\n".join(blk))
    _INTERN_ACTIVE = False

    lines.append("/-! ### Shared Deduplicated Lagrange Cert Pool -/")
    lines.extend(_INTERN_MIN_DEFS)
    lines.extend(_INTERN_MOUT_DEFS)
    lines.extend(_INTERN_SC_DEFS)
    lines.append("")
    lines.extend(iv_blocks)

    iv_names = ", ".join(f"iv_{n}_{i}" for i in range(len(chains)))
    lines.append(f"def chains_W17Sound_{n} : List WIntervalChainIgnition := [{iv_names}]")
    lines.append("")
    lines.append(
        f"theorem chains_W17Sound_{n}_cover : checkWCoverQuartic {n} (chains_W17Sound_{n}.map fun iv => (iv.lo, iv.hi)) = true := by decide +kernel"
    )
    lines.append("")
    rcases_pat = " | ".join(["rfl"] * len(chains))
    lines.append(
        f"theorem chains_W17Sound_{n}_all_ok : ∀ iv ∈ chains_W17Sound_{n}, "
        f"checkWIntervalChainIgnition {n} {r_hi} {cap_name} none "
        f"B_scen_W17Sound_{n} B_target_W17Sound_{n} none none (some (N_Q_min_W17Sound_{n}, facs_W17Sound_{n})) iv = true := by\n"
        f"  intro iv hiv\n"
        f"  simp only [chains_W17Sound_{n}, List.mem_cons, List.not_mem_nil, or_false] at hiv\n"
        f"  rcases hiv with {rcases_pat}"
    )
    for i in range(len(chains)):
        lines.append(f"  · exact iv_{n}_{i}_ok")
    lines.append("")
    lines.append("end WIntervalChains")
    lines.append("")
    lines.append(f"/-! ## §5  Flagship 100%-Sound, Zero-`hcell`, Zero-`hcone` Endpoint (`k = {k}`, `n = {n}`) -/")
    lines.append("")

    hgen_arg = (
        f"    (hgen : GenumCaps.HasRelationCellCaps {n} GenumCapsDeg2Low.genumCaps{n}_deg2)\n"
        if n >= 12 else ""
    )
    hcap_expr = f"{cap_name}_sound" if n == 11 else f"({cap_name}_sound hgen)"

    lines.append(
        f"/-- **100%-Sound, Zero-`hcell`, Zero-`hcone` `LonelyRunnerPosInt {n}` Endpoint (`k = {k}`):**\n"
        f"Parameterized solely on `hprev`{', `hgen`,' if n >= 12 else ''} and any verified `W17QuarticPrimeCert` `pc`\n"
        f"with `pc.D = {d_base}` and `B_pdd_W17Sound_{n} ≤ pc.B_cert` (`B_target = {float(b_tgt):.4f}`, `B_pdd = {float(b_pdd):.4f}`). -/\n"
        f"theorem lonelyRunnerPosInt_W17Sound_{n}\n"
        f"    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))\n"
        f"{hgen_arg}"
        f"    (pc : W17QuarticPrimeCert) (hprime : pc.check = true)\n"
        f"    (hD_eq : pc.D = D_base_W17Sound_{n})\n"
        f"    (hB_cert : B_pdd_W17Sound_{n} ≤ pc.B_cert)\n"
        f"    (hD : ∀ v : Fin {n} → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → pc.D ∣ speedProd v)\n"
        f"    (hq : ∀ v : Fin {n} → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →\n"
        f"      ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :\n"
        f"    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) := by\n"
        f"  have hNQ : N_Q_min_W17Sound_{n} ≤ pc.primes.prod :=\n"
        f"    nq_le_primes_prod_of_primeCert (by decide) nqCert_W17Sound_{n}_ok pc hprime hD_eq hB_cert\n"
        f"  have hB_tgt : B_target_W17Sound_{n} ≤ pc.B_cert := le_trans B_target_le_pdd_W17Sound_{n} hB_cert\n"
        f"  have hfacs : checkDvdFacs pc.D facs_W17Sound_{n} = true := hD_eq ▸ facs_W17Sound_{n}_ok\n"
        f"  exact lonelyRunnerPosInt_W17Ignition_primeCert_uncond (by omega) (by omega) (by omega)\n"
        f"    hprev {cap_name} {hcap_expr} chains_W17Sound_{n}\n"
        f"    B_target_W17Sound_{n} B_scen_W17Sound_{n} pc facs_W17Sound_{n}\n"
        f"    hprime hfacs hB_tgt B_scen_le_target_W17Sound_{n} chains_W17Sound_{n}_cover\n"
        f"    (fun iv hiv => checkWIntervalChainIgnition_mono_NQ hNQ (chains_W17Sound_{n}_all_ok iv hiv))\n"
        f"    hD hq\n"
        f"\n"
        f"end LonelyRunner.StagedCellsW17Sound{k}\n"
    )

    out_path.write_text("\n".join(lines), encoding="utf-8")
    return out_path


def _worker_k(k: int) -> Tuple[int, str, int, float, float]:
    t0 = time.time()
    n = k - 1
    res = solve_for_n(n)
    out_path = emit_lean_file(res)
    return k, str(out_path), len(res["chains"]), float(res["B_target"]), time.time() - t0


def main() -> None:
    ap = argparse.ArgumentParser(description="Emit 100%-sound W17Quartic Lean certificates for k = 12..15.")
    ap.add_argument("--k", type=int, nargs="+", default=[12, 13, 14, 15], help="Values of k in {12,13,14,15}")
    ap.add_argument("--jobs", type=int, default=1, help="Parallel worker processes across k")
    args = ap.parse_args()

    ks = sorted(set(args.k))
    for k in ks:
        if k not in (12, 13, 14, 15):
            raise SystemExit(f"Unsupported k={k}; expected subset of [12, 13, 14, 15]")

    if args.jobs > 1 and len(ks) > 1:
        with ProcessPoolExecutor(max_workers=min(args.jobs, len(ks))) as ex:
            for k, path, n_iv, bt, dt in ex.map(_worker_k, ks):
                print(f"DONE k={k}: {path} ({n_iv} W-intervals, B_target={bt:.4f}, {dt:.1f}s)", flush=True)
    else:
        for k in ks:
            _, path, n_iv, bt, dt = _worker_k(k)
            print(f"DONE k={k}: {path} ({n_iv} W-intervals, B_target={bt:.4f}, {dt:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
