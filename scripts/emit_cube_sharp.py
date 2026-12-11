#!/usr/bin/env python3
"""Deterministic Emitter, Exact Certificate Synthesizer & k=12..21 Audit for Campaign A Wave 14 (W14-A).

Targets `LonelyRunner/Sieve/CubeSharpCore.lean` (`Mix(.60, 1/3)` + `Voronoi2DPooling` `rho = 1`)
with all four zero-enumeration universal (`forall n`) upgrades:
  1. Lever 2B: `R++` `k = n` Concavity Fix (`phiUpNWCubeQ` / `rppPassTableFastWCubeSharpQ`),
  2. Lever 2A: Exact 1-Variable Calculus `H_W` (`CubeCalcPosCert` / `CubeCalcNegCert`,
               `checkCubeBotCalculusPos` / `checkCubeBotCalculusNeg`, eliminating `g = 40` box slack),
  3. Lever 5C: `W`-Coupled `PddWaste` (`rankPrefPowN_W` / `checkPddWitnessRowCubeSharpQ` /
               `checkDmaxWitnessCellRowCubeSharpQ`),
  4. Lever 2C/D: `M = 2048`, `Q = 1024`, adaptive `1/80` `W`-slices.

Python 3.9+ clean, single-threaded, never modifies `tools/wbounds/` or any frozen file.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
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


# ==============================================================================
# 1. Exact Pure-Integer / Exact-Fraction Mirrors of `CubeSharpCore.lean`
# ==============================================================================


def find_t_ceil_w_cube(m_grid: int, w_num: int, w_den: int) -> int:
    """Bit-for-bit exact mirror of `CubeSharpCore.findTCeilWCube` (`O(log M)` pure-Nat)."""
    if 3 * w_den <= 5 * w_num:
        return m_grid
    lo, hi = 0, m_grid
    m2 = m_grid * m_grid
    m5 = m2 * m2 * m_grid
    for _ in range(15):
        if hi <= lo:
            return hi
        mid = (lo + hi) // 2
        mid3 = mid * mid * mid
        if w_num * m5 * (3 * m_grid + 2 * mid) <= 3 * mid3 * mid3 * w_den:
            hi = mid
        else:
            lo = mid + 1
    return hi


def q_cube_of_w_up_q(m_grid: int, w_target: Fraction) -> Fraction:
    """Exact mirror of `CubeSharpCore.qCubeOfWUpQ`."""
    if m_grid == 0:
        return Fraction(5, 3)
    if w_target <= 0:
        return Fraction(1, 1)
    m = find_t_ceil_w_cube(m_grid, w_target.numerator, w_target.denominator)
    return Fraction(3 * m_grid + 2 * m, 3 * m_grid)


def speed_weight_cube_tq(t: Fraction) -> Fraction:
    return Fraction(1, 1) + Fraction(2, 3) * t


def rpp_w_cube_tq(t: Fraction) -> Fraction:
    return (t ** 6) / speed_weight_cube_tq(t)


def hi_cube_q(t: Fraction) -> Fraction:
    return (t ** 6) * (9 + 5 * t) / ((3 + 2 * t) ** 2)


def psi_cube_q(t: Fraction) -> Fraction:
    return (t ** 5) * (162 + 177 * t + 50 * (t ** 2)) / (3 + 2 * t)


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


def check_cube_bot_calculus_neg(
    n: int,
    d_num: int,
    d_den: int,
    cb_num: int,
    cb_den: int,
    ci_num: int,
    ci_den: int,
    cert: Dict[str, object],
) -> bool:
    """Bit-for-bit exact mirror of `CubeSharpCore.checkCubeBotCalculusNeg`."""
    D = Fraction(d_num, d_den)
    cb = Fraction(cb_num, cb_den)
    ci = Fraction(ci_num, ci_den)
    mu_lo: Fraction = cert["muLo"]  # type: ignore[assignment]
    mu_hi: Fraction = cert["muHi"]  # type: ignore[assignment]
    k_mu: int = cert["kMu"]  # type: ignore[assignment]
    tb_l: Fraction = cert["tbL"]  # type: ignore[assignment]
    tb_r: Fraction = cert["tbR"]  # type: ignore[assignment]
    k_b: int = cert["kB"]  # type: ignore[assignment]
    ti_l: Fraction = cert["tiL"]  # type: ignore[assignment]
    ti_r: Fraction = cert["tiR"]  # type: ignore[assignment]
    k_i: int = cert["kI"]  # type: ignore[assignment]

    if not (n > 0 and d_den > 0 and d_den <= d_num and cb_num > 0 and cb_den > 0 and ci_num > 0 and ci_den > 0):
        return False
    if not (k_mu > 0 and k_b > 0 and k_i > 0 and 0 <= mu_lo <= mu_hi):
        return False
    step_mu = taylor_exp_neg_lo_step_q(mu_lo / k_mu)
    if not (step_mu > 0 and 1 <= D * (step_mu ** k_mu) and D <= taylor_exp_lo_q(k_mu, mu_hi)):
        return False
    hb_l = n * tb_l / (3 + 2 * tb_l) + 3 * n * mu_hi * hi_cube_q(tb_l)
    hb_r = n * tb_r / (3 + 2 * tb_r) + 3 * n * mu_lo * hi_cube_q(tb_r)
    hi_l = n * mu_hi * hi_cube_q(ti_l)
    hi_r = n * mu_lo * hi_cube_q(ti_r)
    exp_b = taylor_exp_lo_q(k_b, mu_lo * rpp_w_cube_tq(tb_l))
    exp_i = taylor_exp_lo_q(k_i, mu_lo * rpp_w_cube_tq(ti_l))
    if not (0 < tb_l <= tb_r <= 1 and hb_l <= 3 and (tb_r == 1 or 3 <= hb_r)):
        return False
    if not ((cb ** n) * (tb_r ** 6) <= (speed_weight_cube_tq(tb_l) ** n) * (exp_b ** n)):
        return False
    if not (0 < ti_l <= ti_r <= 1 and hi_l <= 1 and (ti_r == 1 or 1 <= hi_r)):
        return False
    if not ((ci ** n) * (ti_r ** 6) <= (exp_i ** n)):
        return False
    return True


def check_cube_bot_calculus_pos(
    n: int,
    c_num: int,
    c_den: int,
    cb_num: int,
    cb_den: int,
    ci_num: int,
    ci_den: int,
    cert: Dict[str, object],
) -> bool:
    """Bit-for-bit exact mirror of `CubeSharpCore.checkCubeBotCalculusPos`."""
    C = Fraction(c_num, c_den)
    cb = Fraction(cb_num, cb_den)
    lam_lo: Fraction = cert["lamLo"]  # type: ignore[assignment]
    lam_hi: Fraction = cert["lamHi"]  # type: ignore[assignment]
    k_lam: int = cert["kLam"]  # type: ignore[assignment]
    is_mono_dec: bool = cert["isMonoDec"]  # type: ignore[assignment]
    t_l: Fraction = cert["tL"]  # type: ignore[assignment]
    t_r: Fraction = cert["tR"]  # type: ignore[assignment]
    k_b: int = cert["kB"]  # type: ignore[assignment]

    if not (n > 0 and c_den > 0 and c_den <= c_num and cb_num > 0 and cb_den > 0 and ci_num > 0 and ci_den > 0):
        return False
    if not (k_lam > 0 and k_b > 0 and 0 <= lam_lo <= lam_hi):
        return False
    step_lam = taylor_exp_neg_lo_step_q(lam_lo / k_lam)
    if not (step_lam > 0 and 1 <= C * (step_lam ** k_lam) and C <= taylor_exp_lo_q(k_lam, lam_hi)):
        return False
    if not ((ci_num ** 5) * (c_num ** 3) <= (ci_den ** 5) * (c_den ** 3)):
        return False
    if not (((3 * cb_num) ** 5) * (c_num ** 3) <= ((5 * cb_den) ** 5) * (c_den ** 3)):
        return False
    if not (0 < t_l <= t_r <= 1):
        return False
    if is_mono_dec:
        return (
            lam_hi * psi_cube_q(t_l) <= 1
            and (t_r == 1 or 1 <= lam_lo * psi_cube_q(t_r))
            and n * t_r / (3 + 2 * t_r) - 3 - 3 * n * lam_lo * hi_cube_q(t_l) <= 0
        )
    step_b = taylor_exp_neg_lo_step_q(lam_hi * rpp_w_cube_tq(t_r) / k_b)
    return (
        lam_hi * psi_cube_q(t_l) <= 1
        and n * t_l / (3 + 2 * t_l) - 3 - 3 * n * lam_lo * hi_cube_q(t_l) <= 0
        and (t_r == 1 or 0 <= n * t_r / (3 + 2 * t_r) - 3 - 3 * n * lam_hi * hi_cube_q(t_r))
        and step_b > 0
        and (cb ** n) * (t_r ** 6) <= (speed_weight_cube_tq(t_l) ** n) * ((step_b ** k_b) ** n)
    )


# ==============================================================================
# 2. Exact Calculus Certificate Synthesizer (Lever 2A)
# ==============================================================================


def _rat_floor(x: float, den: int) -> Fraction:
    return Fraction(int(math.floor(x * den)), den)


def _rat_ceil(x: float, den: int) -> Fraction:
    return Fraction(int(math.ceil(x * den)), den)


def _bracket_log_rat(num: int, den: int) -> Tuple[Fraction, Fraction, int]:
    """Return `(lo, hi, K)` certified by `taylorExpNegLoStepQ` and `taylorExpLoQ`."""
    if num == den:
        return Fraction(0, 1), Fraction(0, 1), 1
    val = math.log(num / den)
    k_steps = 8 if val <= 1.2 else (16 if val <= 2.5 else 32)
    B = Fraction(num, den)
    scale = 100000
    lo_n = max(0, int(math.floor(val * scale)) - 1)
    hi_n = int(math.ceil(val * scale)) + 1
    while True:
        lo = Fraction(lo_n, scale)
        step = taylor_exp_neg_lo_step_q(lo / k_steps)
        if step > 0 and 1 <= B * (step ** k_steps):
            break
        lo_n = max(0, lo_n - 1)
        if lo_n == 0:
            break
    while True:
        hi = Fraction(hi_n, scale)
        if B <= taylor_exp_lo_q(k_steps, hi):
            break
        hi_n += 1
    return Fraction(lo_n, scale), Fraction(hi_n, scale), k_steps


def synthesize_calc_neg_cert(
    n: int, d_num: int, d_den: int, t_den: int = 50000, c_den: int = 100000
) -> Tuple[int, int, int, int, Dict[str, object]]:
    """Synthesize and self-verify a `CubeCalcNegCert` for `D = d_num / d_den >= 1`.
    Returns `(cb_num, cb_den, ci_num, ci_den, cert)` guaranteed to pass `checkCubeBotCalculusNeg`!
    """
    mu_lo, mu_hi, k_mu = _bracket_log_rat(d_num, d_den)
    mu_lo_f = float(mu_lo)
    mu_hi_f = float(mu_hi)

    def hb_f(t: float, mu: float) -> float:
        return n * t / (3.0 + 2.0 * t) + 3.0 * n * mu * (t ** 6) * (9.0 + 5.0 * t) / ((3.0 + 2.0 * t) ** 2)

    def hi_f(t: float, mu: float) -> float:
        return n * mu * (t ** 6) * (9.0 + 5.0 * t) / ((3.0 + 2.0 * t) ** 2)

    # Outer stationary point tb* where hb(tb*, mu) = 3
    if hb_f(1.0, mu_hi_f) <= 3.0:
        tb_l = Fraction(1, 1)
        tb_r = Fraction(1, 1)
    else:
        lo, hi = 1e-6, 1.0
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if hb_f(mid, mu_hi_f) <= 3.0:
                lo = mid
            else:
                hi = mid
        tb_l = max(Fraction(1, t_den), _rat_floor(lo, t_den))
        while n * tb_l / (3 + 2 * tb_l) + 3 * n * mu_hi * hi_cube_q(tb_l) > 3:
            tb_l = max(Fraction(1, t_den), tb_l - Fraction(1, t_den))
        if hb_f(1.0, mu_lo_f) < 3.0:
            tb_r = Fraction(1, 1)
        else:
            lo2, hi2 = float(tb_l), 1.0
            for _ in range(50):
                mid = 0.5 * (lo2 + hi2)
                if hb_f(mid, mu_lo_f) < 3.0:
                    lo2 = mid
                else:
                    hi2 = mid
            tb_r = min(Fraction(1, 1), max(tb_l, _rat_ceil(hi2, t_den)))
            while tb_r < 1 and n * tb_r / (3 + 2 * tb_r) + 3 * n * mu_lo * hi_cube_q(tb_r) < 3:
                tb_r = min(Fraction(1, 1), tb_r + Fraction(1, t_den))

    # Inner stationary point ti* where hi(ti*, mu) = 1
    if hi_f(1.0, mu_hi_f) <= 1.0:
        ti_l = Fraction(1, 1)
        ti_r = Fraction(1, 1)
    else:
        lo, hi = 1e-6, 1.0
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if hi_f(mid, mu_hi_f) <= 1.0:
                lo = mid
            else:
                hi = mid
        ti_l = max(Fraction(1, t_den), _rat_floor(lo, t_den))
        while n * mu_hi * hi_cube_q(ti_l) > 1:
            ti_l = max(Fraction(1, t_den), ti_l - Fraction(1, t_den))
        if hi_f(1.0, mu_lo_f) < 1.0:
            ti_r = Fraction(1, 1)
        else:
            lo2, hi2 = float(ti_l), 1.0
            for _ in range(50):
                mid = 0.5 * (lo2 + hi2)
                if hi_f(mid, mu_lo_f) < 1.0:
                    lo2 = mid
                else:
                    hi2 = mid
            ti_r = min(Fraction(1, 1), max(ti_l, _rat_ceil(hi2, t_den)))
            while ti_r < 1 and n * mu_lo * hi_cube_q(ti_r) < 1:
                ti_r = min(Fraction(1, 1), ti_r + Fraction(1, t_den))

    k_b = 4 if float(mu_lo * rpp_w_cube_tq(tb_l)) <= 0.6 else 8
    k_i = 4 if float(mu_lo * rpp_w_cube_tq(ti_l)) <= 0.6 else 8

    exp_b = taylor_exp_lo_q(k_b, mu_lo * rpp_w_cube_tq(tb_l))
    exp_i = taylor_exp_lo_q(k_i, mu_lo * rpp_w_cube_tq(ti_l))

    cb_f = float(speed_weight_cube_tq(tb_l)) * float(exp_b) * (float(tb_r) ** (-6.0 / n))
    ci_f = float(exp_i) * (float(ti_r) ** (-6.0 / n))

    cb_num = max(1, int(math.floor(cb_f * c_den)))
    while (Fraction(cb_num, c_den) ** n) * (tb_r ** 6) > (speed_weight_cube_tq(tb_l) ** n) * (exp_b ** n):
        cb_num -= 1
    ci_num = max(1, int(math.floor(ci_f * c_den)))
    while (Fraction(ci_num, c_den) ** n) * (ti_r ** 6) > (exp_i ** n):
        ci_num -= 1

    cb_fr = Fraction(cb_num, c_den)
    ci_fr = Fraction(ci_num, c_den)
    cert: Dict[str, object] = {
        "muLo": mu_lo,
        "muHi": mu_hi,
        "kMu": k_mu,
        "tbL": tb_l,
        "tbR": tb_r,
        "kB": k_b,
        "tiL": ti_l,
        "tiR": ti_r,
        "kI": k_i,
    }
    assert check_cube_bot_calculus_neg(
        n, d_num, d_den, cb_fr.numerator, cb_fr.denominator, ci_fr.numerator, ci_fr.denominator, cert
    ), f"CalcNeg cert failed for n={n}, D={d_num}/{d_den}"
    return cb_fr.numerator, cb_fr.denominator, ci_fr.numerator, ci_fr.denominator, cert


def synthesize_calc_pos_cert(
    n: int, c_num: int, c_den: int, t_den: int = 50000, cb_scale: int = 100000
) -> Tuple[int, int, int, int, Dict[str, object]]:
    """Synthesize and self-verify a `CubeCalcPosCert` for `C = c_num / c_den >= 1`.
    Returns `(cb_num, cb_den, ci_num, ci_den, cert)` guaranteed to pass `checkCubeBotCalculusPos`!
    """
    lam_lo, lam_hi, k_lam = _bracket_log_rat(c_num, c_den)
    lam_lo_f = float(lam_lo)
    lam_hi_f = float(lam_hi)
    C_f = c_num / c_den

    # Exact `ci` at t = 1: ci <= C^{-3/5}
    ci_num = max(1, int(math.floor((C_f ** (-0.6)) * cb_scale)))
    while (ci_num ** 5) * (c_num ** 3) > (cb_scale ** 5) * (c_den ** 3):
        ci_num -= 1
    ci_fr = Fraction(ci_num, cb_scale)

    # Exact `cb` cap at t = 1: cb <= (5/3) * C^{-3/5}
    cb1_num = max(1, int(math.floor(((5.0 / 3.0) * (C_f ** (-0.6))) * cb_scale)))
    while ((3 * cb1_num) ** 5) * (c_num ** 3) > ((5 * cb_scale) ** 5) * (c_den ** 3):
        cb1_num -= 1

    def psi_f(t: float) -> float:
        return (t ** 5) * (162.0 + 177.0 * t + 50.0 * t * t) / (3.0 + 2.0 * t)

    def phi_f(t: float, lam: float) -> float:
        return n * t / (3.0 + 2.0 * t) - 3.0 - 3.0 * n * lam * (t ** 6) * (9.0 + 5.0 * t) / ((3.0 + 2.0 * t) ** 2)

    # Find peak t_peak of Phi where lam * psi(t_peak) = 1
    if lam_hi_f * psi_f(1.0) <= 1.0:
        tp_l = Fraction(1, 1)
        tp_r = Fraction(1, 1)
    else:
        lo, hi = 1e-6, 1.0
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if lam_hi_f * psi_f(mid) <= 1.0:
                lo = mid
            else:
                hi = mid
        tp_l = max(Fraction(1, t_den), _rat_floor(lo, t_den))
        while lam_hi * psi_cube_q(tp_l) > 1:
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
            while tp_r < 1 and lam_lo * psi_cube_q(tp_r) < 1:
                tp_r = min(Fraction(1, 1), tp_r + Fraction(1, t_den))

    # Try Mode 1 (`isMonoDec = true`): Phi <= 0 on all of (0, 1]
    if n * tp_r / (3 + 2 * tp_r) - 3 - 3 * n * lam_lo * hi_cube_q(tp_l) <= 0:
        cb_fr = Fraction(cb1_num, cb_scale)
        cert: Dict[str, object] = {
            "lamLo": lam_lo,
            "lamHi": lam_hi,
            "kLam": k_lam,
            "isMonoDec": True,
            "tL": tp_l,
            "tR": tp_r,
            "kB": 1,
        }
        assert check_cube_bot_calculus_pos(
            n, c_num, c_den, cb_fr.numerator, cb_fr.denominator, ci_fr.numerator, ci_fr.denominator, cert
        )
        return cb_fr.numerator, cb_fr.denominator, ci_fr.numerator, ci_fr.denominator, cert

    # Mode 2 (`isMonoDec = false`): interior local min t1* in (0, tp_l]
    lo, hi = 1e-6, float(tp_l)
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        if phi_f(mid, lam_lo_f) <= 0.0:
            lo = mid
        else:
            hi = mid
    t_l = min(tp_l, max(Fraction(1, t_den), _rat_floor(lo, t_den)))
    while n * t_l / (3 + 2 * t_l) - 3 - 3 * n * lam_lo * hi_cube_q(t_l) > 0:
        t_l = max(Fraction(1, t_den), t_l - Fraction(1, t_den))

    # Find t_r >= t_l with Phi_hi(t_r) >= 0 (or t_r = 1)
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
        while t_r < 1 and n * t_r / (3 + 2 * t_r) - 3 - 3 * n * lam_hi * hi_cube_q(t_r) < 0:
            t_r = min(Fraction(1, 1), t_r + Fraction(1, t_den))

    arg_b = lam_hi * rpp_w_cube_tq(t_r)
    k_b = 4 if float(arg_b) <= 0.6 else (8 if float(arg_b) <= 1.5 else 16)
    step_b = taylor_exp_neg_lo_step_q(arg_b / k_b)
    assert step_b > 0

    cb_box_f = float(speed_weight_cube_tq(t_l)) * (float(step_b) ** k_b) * (float(t_r) ** (-6.0 / n))
    cb_num = min(cb1_num, max(1, int(math.floor(cb_box_f * cb_scale))))
    while (Fraction(cb_num, cb_scale) ** n) * (t_r ** 6) > (speed_weight_cube_tq(t_l) ** n) * ((step_b ** k_b) ** n):
        cb_num -= 1
    cb_fr = Fraction(cb_num, cb_scale)
    cert = {
        "lamLo": lam_lo,
        "lamHi": lam_hi,
        "kLam": k_lam,
        "isMonoDec": False,
        "tL": t_l,
        "tR": t_r,
        "kB": k_b,
    }
    assert check_cube_bot_calculus_pos(
        n, c_num, c_den, cb_fr.numerator, cb_fr.denominator, ci_fr.numerator, ci_fr.denominator, cert
    ), f"CalcPos cert failed for n={n}, C={c_num}/{c_den}"
    return cb_fr.numerator, cb_fr.denominator, ci_fr.numerator, ci_fr.denominator, cert


# ==============================================================================
# 3. Full k = 12..21 (n = 11..20) Cap Loader (Read-Only from Repo Lean Files)
# ==============================================================================


def _parse_sc_caps_file(path: Path, n: int) -> Dict[Tuple[int, int], int]:
    txt = path.read_text()
    m = re.search(
        rf"def scCap{n}\s*\(r a : ℕ\) : ℕ :=\s*match r with(.*?)\|\s*_ => 0",
        txt,
        re.S,
    )
    if not m:
        raise ValueError(f"scCap{n} not found in {path}")
    caps: Dict[Tuple[int, int], int] = {}
    for rm in re.finditer(r"\|\s*(\d+)\s*=>\s*lookupCap a\s*\[(.*?)\]", m.group(1)):
        r = int(rm.group(1))
        for am in re.finditer(r"\((\d+),\s*(\d+)\)", rm.group(2)):
            caps[(r, int(am.group(1)))] = int(am.group(2))
    return caps


def load_caps_k12_21(n: int) -> Tuple[int, Dict[Tuple[int, int], Tuple[int, str]]]:
    """Return `(r_min, {(r, a): (d_cell, source)})` for any `n in 11..20` (`k = 12..21`)."""
    if n >= 17:
        return 4, ac.load_caps_with_sources(n)
    low_genum = REPO_ROOT / "LonelyRunner" / "Sieve" / "GenumCapsLow.lean"
    low_rel = REPO_ROOT / "LonelyRunner" / "Sieve" / "RelationCapsLow.lean"
    g_base = ac._parse_lean_cap_list(low_genum, f"genumCaps{n}_clean")
    out: Dict[Tuple[int, int], Tuple[int, str]] = {}
    if n >= 13:
        sc = _parse_sc_caps_file(low_rel, n)
        for k_ra, v in sc.items():
            out[k_ra] = (v, "scCap")
        r_min = 3 if n <= 14 else 4
    else:
        r_min = 2
        for r in range(r_min, min(9, n - 1) + 1):
            for a in range(r + 1, n + 1):
                out[(r, a)] = (ac.g_full(r, a), "g_full")
    for (r, a), mg in g_base.items():
        if mg == 0:
            out[(r, a)] = (0, "genum")
        else:
            cur = out.get((r, a), (10 ** 18, "scCap"))[0]
            if mg < cur:
                out[(r, a)] = (mg, "genum")
    return r_min, out


# ==============================================================================
# 4. Exact W14-A Evaluator (S0 -> S1 -> S2 -> S3 across k = 12..21)
# ==============================================================================


# Rational base grids (matching `emit_wcube19.py` + richer intermediate bases for exact calculus H_W)
CALC_NEG_BASES: List[Tuple[int, int]] = [
    (21, 20), (11, 10), (23, 20), (6, 5), (5, 4), (13, 10), (7, 5), (3, 2),
    (8, 5), (17, 10), (9, 5), (39, 20), (21, 10), (9, 4), (5, 2), (11, 4),
    (3, 1), (7, 2), (4, 1), (5, 1), (6, 1),
]
CALC_POS_BASES: List[Tuple[int, int]] = [
    (1, 1), (11, 10), (6, 5), (5, 4), (7, 5), (8, 5), (9, 5), (11, 5),
    (11, 4), (7, 2), (5, 1), (7, 1), (10, 1),
]


def build_calc_base_table(n: int) -> Tuple[List[Tuple[float, float, float]], List[Tuple[float, float, float]]]:
    """Synthesize and verify ALL exact `CubeCalcNegCert` & `CubeCalcPosCert` base rows for `n`.
    Returns `(neg_rows, pos_rows)` where each row is `(lam, log_cb, log_ci)`.
    """
    neg_rows: List[Tuple[float, float, float]] = []
    for d_num, d_den in CALC_NEG_BASES:
        cb_n, cb_d, ci_n, ci_d, _ = synthesize_calc_neg_cert(n, d_num, d_den)
        neg_rows.append((-math.log(d_num / d_den), math.log(cb_n / cb_d), math.log(ci_n / ci_d)))
    pos_rows: List[Tuple[float, float, float]] = []
    for c_num, c_den in CALC_POS_BASES:
        cb_n, cb_d, ci_n, ci_d, _ = synthesize_calc_pos_cert(n, c_num, c_den)
        pos_rows.append((math.log(c_num / c_den), math.log(cb_n / cb_d), math.log(ci_n / ci_d)))
    return neg_rows, pos_rows


def h_dual_from_calc_certs(
    metric: ac.SpeedMetric,
    n: int,
    r: int,
    W_lo: float,
    W_hi: float,
    calc_rows: List[Tuple[float, float, float]],
) -> float:
    """Exact certified `H_W(n, r, [W_lo, W_hi])` using verified `CubeCalcPos/NegCert` rows."""
    w0 = metric.w_max
    s2_min = metric.S2_lo(n, W_lo)
    best = -1e300
    for lam, c_out, c_in in calc_rows:
        if r == 0:
            vd = math.log(metric.Q_max) + (n - 1) * c_out + min(
                math.log(W_lo) + lam * (W_lo - w0), math.log(W_hi) + lam * (W_hi - w0)
            )
            vj = math.log(s2_min) + (n - 1) * c_out + min(lam * (W_lo - w0), lam * (W_hi - w0))
        else:
            vd = (n - r) * c_out + (r - 1) * c_in + min(
                math.log(W_lo) + lam * (W_lo - w0), math.log(W_hi) + lam * (W_hi - w0)
            )
            vj = math.log(s2_min) + (n - 1 - r) * c_out + r * c_in + min(
                lam * (W_lo - w0), lam * (W_hi - w0)
            )
        if vd > best:
            best = vd
        if vj > best:
            best = vj
    return math.exp(best)


def compute_rpp_shifts_sharp(
    metric: ac.SpeedMetric,
    n: int,
    W_lo: float,
    W_hi: float,
    shift_den: int = 1024,
    m_grid: int = 2048,
    fix_k_eq_n: bool = True,
) -> List[int]:
    """Exact `R++` shift vector matching `CubeSharpCore.rppPassTableFastWCubeSharpQ`."""
    if not fix_k_eq_n:
        return metric.compute_rpp_shifts(n, W_lo, W_hi, shift_den=shift_den, m_grid=m_grid, use_wlo_u0=True)
    base_rad = metric.rpp_rad_base_table(n, W_lo, W_hi, m_grid=m_grid, use_wlo_u0=True)
    w_hi_q = Fraction(W_hi).limit_denominator(10000)
    w_avg_q = max(Fraction(0, 1), min(Fraction(3, 5), (w_hi_q - Fraction(3, 5)) / (n - 1)))
    qf_n = float(Fraction(5, 3) + (n - 1) * q_cube_of_w_up_q(m_grid, w_avg_q))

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


def eval_sharp_stage(
    n: int,
    metric: ac.SpeedMetric,
    m_grid: int,
    shift_den: int,
    fine_step: int,
    use_calc_hw: bool,
    fix_k_eq_n: bool,
    w_coupled_pdd: bool,
    calc_rows: Optional[List[Tuple[float, float, float]]] = None,
) -> Dict[str, object]:
    """Evaluate exact Stage-1 (`log B`) + Stage-2 (`FP_mgn`) for dimension `n` (`k = n + 1`)."""
    r_min, caps_src = load_caps_k12_21(n)
    active_cells: List[Tuple[int, int, int, str]] = []
    for r in range(r_min, min(11, n - 1) + 1):
        for a in range(r + 1, n + 1):
            dc, src = caps_src.get((r, a), (0, "missing"))
            if dc > 0:
                active_cells.append((r, a, dc, src))

    w_grid = metric.w_grid_for_n(n, fine_step=fine_step)
    slices = [(w_grid[i], w_grid[i + 1]) for i in range(len(w_grid) - 1)]
    cs = [ac.flag_c(n, j) for j in range(1, n)]
    log_K = sum(math.log(c) for c in cs)
    log_tau = {rr: sum(math.log(cs[j]) for j in range(n - 1 - rr, n - 1)) for rr in range(0, min(n, 14))}

    dmax_tab = ac.dmax_table_for(n)
    pdd_logs = ac.compute_pdd_logs(n)
    m_val = metric.M_n(n)

    b_peak = -1e18
    peak_cell = (0, 0)
    peak_w = (0.0, 0.0)
    slice_data: List[Tuple[float, float, float, List[int], Dict[int, float]]] = []

    for W_lo, W_hi in slices:
        avec = compute_rpp_shifts_sharp(
            metric, n, W_lo, W_hi, shift_den=shift_den, m_grid=m_grid, fix_k_eq_n=fix_k_eq_n
        )
        h_cache: Dict[int, float] = {}
        sb = -1e18
        scell = (0, 0)
        llm: Dict[int, float] = {}
        for r, a, dc, _ in active_cells:
            if r not in h_cache:
                if use_calc_hw and calc_rows is not None:
                    h_cache[r] = h_dual_from_calc_certs(metric, n, r, W_lo, W_hi, calc_rows)
                else:
                    h_cache[r] = metric.H_dual(n, r, W_lo, W_hi, h_grid_pts=40)
            H_val = h_cache[r]
            m = n - 1 - r
            fs: List[float] = []
            for j in range(1, m + 1):
                je = ac.effective_j_for_cell(n, r, a, j)
                av = avec[je - 1] if je <= len(avec) else 0
                fs.append(ac.flag_fdelta(n, je, av, shift_den))
            log_p, _ = ac.eval_pool_log_prod(fs, pooling="vor2d")
            log_c_head = sum(math.log(cs[j]) for j in range(m))
            log_two_r_sq = math.log(4.0 * n * n) - math.log(H_val)
            log_x = log_two_r_sq + math.log(float(dc))
            log_ratio = (
                log_x + log_tau[r] - log_p + log_c_head - math.log(4.0 * n * n) - log_K
            )
            b = 0.5 * n * log_ratio
            ll = math.log(float(dc)) - log_p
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

    def check_s2_fp_one(
        W_lo: float, W_hi: float, avec: Sequence[int], llm: Dict[int, float], use_w_pdd: bool
    ) -> Tuple[float, Tuple[int, int, int]]:
        logQ = math.log(metric.Q_max)
        log_m = math.log(m_val)
        w_hi_q = Fraction(W_hi).limit_denominator(10000)

        def log_q_prod_cap(r_rank: int) -> float:
            if not use_w_pdd or r_rank <= 1:
                return r_rank * logQ
            w_r = max(Fraction(0, 1), min(Fraction(3, 5), (w_hi_q - Fraction(3, 5)) / (r_rank - 1)))
            return logQ + (r_rank - 1) * math.log(float(q_cube_of_w_up_q(m_grid, w_r)))

        def log_q_nok0_cap(s_cnt: int) -> float:
            if s_cnt <= 0:
                return 0.0
            if not use_w_pdd:
                return s_cnt * logQ
            w_s = max(Fraction(0, 1), min(Fraction(3, 5), (w_hi_q - Fraction(3, 5)) / s_cnt))
            return s_cnt * math.log(float(q_cube_of_w_up_q(m_grid, w_s)))

        def log_pref(k: int, is_sharp: bool) -> float:
            e = n - k
            loge = math.log(float(e))
            best_lp = -1e18
            for r_rank, ll in llm.items():
                am = n * ll + log_q_prod_cap(r_rank) - n * loge
                if is_sharp:
                    a = min(r_rank, e)
                    if use_w_pdd:
                        sh = (
                            n * ll
                            - e * math.log(W_lo)
                            + log_q_nok0_cap(r_rank - a)
                            + (e - a) * log_m
                            - k * loge
                        )
                    else:
                        sh = n * ll + (e + r_rank - a) * logQ + (e - a) * log_m - k * loge
                    val = min(sh, am)
                else:
                    val = am
                if val > best_lp:
                    best_lp = val
            return best_lp

        worst_fp = -1e9
        worst_binder = (0, 0, 0)
        sharp_thresh = (3.0 / (5.0 * W_hi)) if use_w_pdd else (1.0 / n)
        for j in range(1, n - 1):
            av = avec[j - 1]
            num = shift_den * j + av
            den = shift_den * (n + 1) - num
            if den <= 2 * shift_den:
                continue
            r_val = num / ((n + 1) * den)
            f = 4.0 * r_val * r_val
            th2 = (metric.Q_max ** j) * ((f / j) ** j)
            for k in range(2, n - j + 1):
                rhs = 1.0 / (k + 1) - 1.0 / (n + 1)
                if rhs > 0.0 and metric.Q_max * r_val * r_val <= rhs * rhs:
                    continue
                e = n - k
                ub = 1e9
                if e < len(dmax_tab):
                    d2th2 = (dmax_tab[e] ** 2) * th2
                    if d2th2 < 1.0:
                        inner = (n - k) * d2th2 / (k * (1.0 - d2th2))
                        ub = 0.5 * (log_pref(k, d2th2 < sharp_thresh) + k * math.log(inner))
                diff_d = pdd_logs[k]
                lp_am = log_pref(k, False)
                le_am = (2.0 * b_target - lp_am) / k
                g_am = (
                    math.sqrt(0.999999 / th2)
                    if le_am > 400.0
                    else math.sqrt((k * math.exp(le_am) / ((n - k) + k * math.exp(le_am))) / th2)
                )
                req_am = b_target - (k - 1) * math.log(g_am) + diff_d
                lp_sh = log_pref(k, True)
                le_sh = (2.0 * b_target - lp_sh) / k
                rho_cap = min(0.9999, 0.9999 * sharp_thresh)
                rho_sh = (
                    rho_cap
                    if le_sh > 400.0
                    else min(rho_cap, k * math.exp(le_sh) / ((n - k) + k * math.exp(le_sh)))
                )
                req_sh = b_target - (k - 1) * math.log(math.sqrt(rho_sh / th2)) + diff_d
                gap = min(ub, min(req_am, req_sh)) - b_target
                if gap > worst_fp:
                    worst_fp = gap
                    worst_binder = (j, k, e)
        return worst_fp, worst_binder

    def check_s2_fp(use_w_pdd: bool, adapt_a1: bool = True) -> Tuple[float, Tuple[int, int, int], float]:
        ranked = sorted(range(len(slice_data)), key=lambda i: -slice_data[i][0])
        peak_idx = ranked[0]
        check_idxs = sorted(set(ranked[:10] + [0, len(slice_data) - 1]))
        worst_fp = -1e9
        worst_binder = (0, 0, 0)
        peak_fp = -1e9
        for idx in check_idxs:
            sb, W_lo, W_hi, avec, llm = slice_data[idx]
            fp, binder = check_s2_fp_one(W_lo, W_hi, avec, llm, use_w_pdd)
            if adapt_a1 and fp >= 0.0 and binder[0] == 1:
                # Sound monotone `a_1` backoff on this slice (preserves `RppAllOKWCubeSharpQ`!)
                lo_a, hi_a, best_a = 0, avec[0], 0
                while lo_a <= hi_a:
                    mid_a = (lo_a + hi_a) // 2
                    av_try = [mid_a] + list(avec[1:])
                    fp_t, _ = check_s2_fp_one(W_lo, W_hi, av_try, llm, use_w_pdd)
                    if fp_t < 0.0:
                        best_a = mid_a
                        lo_a = mid_a + 1
                    else:
                        hi_a = mid_a - 1
                av_try = [best_a] + list(avec[1:])
                # Re-verify Stage-1 `sb` stays <= b_peak with backed-off `a_1`
                h_cache_t: Dict[int, float] = {}
                sb_t = -1e18
                llm_t: Dict[int, float] = {}
                for r, a, dc, _ in active_cells:
                    if r not in h_cache_t:
                        if use_calc_hw and calc_rows is not None:
                            h_cache_t[r] = h_dual_from_calc_certs(metric, n, r, W_lo, W_hi, calc_rows)
                        else:
                            h_cache_t[r] = metric.H_dual(n, r, W_lo, W_hi, h_grid_pts=40)
                    H_val = h_cache_t[r]
                    m = n - 1 - r
                    fs_t = [
                        ac.flag_fdelta(n, ac.effective_j_for_cell(n, r, a, j), av_try[ac.effective_j_for_cell(n, r, a, j) - 1] if ac.effective_j_for_cell(n, r, a, j) <= len(av_try) else 0, shift_den)
                        for j in range(1, m + 1)
                    ]
                    log_p_t, _ = ac.eval_pool_log_prod(fs_t, pooling="vor2d")
                    log_c_head = sum(math.log(cs[j]) for j in range(m))
                    log_x = math.log(4.0 * n * n) - math.log(H_val) + math.log(float(dc))
                    log_ratio = log_x + log_tau[r] - log_p_t + log_c_head - math.log(4.0 * n * n) - log_K
                    b_t = 0.5 * n * log_ratio
                    ll_t = math.log(float(dc)) - log_p_t
                    if r not in llm_t or ll_t > llm_t[r]:
                        llm_t[r] = ll_t
                    if b_t > sb_t:
                        sb_t = b_t
                if sb_t <= b_peak + 1e-6:
                    fp, binder = check_s2_fp_one(W_lo, W_hi, av_try, llm_t, use_w_pdd)
            if idx == peak_idx:
                peak_fp = fp
            if fp > worst_fp:
                worst_fp = fp
                worst_binder = binder
        return worst_fp, worst_binder, peak_fp

    fp_legacy, binder_legacy, peak_fp_legacy = check_s2_fp(use_w_pdd=False)
    fp_w, binder_w, peak_fp_w = check_s2_fp(use_w_pdd=True)
    fp_use, binder_use = (fp_w, binder_w) if w_coupled_pdd else (fp_legacy, binder_legacy)
    return {
        "k": n + 1,
        "n": n,
        "B": b_peak,
        "peak_cell": peak_cell,
        "peak_W": peak_w,
        "n_slices": len(slices),
        "FP_mgn": fp_use,
        "FP_binder": binder_use,
        "FP_legacy": fp_legacy,
        "FP_w_coupled": fp_w,
        "peak_FP_legacy": peak_fp_legacy,
        "peak_FP_w_coupled": peak_fp_w,
        "closed": fp_use < 0.0,
    }


# ==============================================================================
# 5. Lean 4 Certificate Snippet / Smoke-Test Emitter
# ==============================================================================


def _fmt_rat(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"({q.numerator} : ℚ) / {q.denominator}"


def emit_lean_smoke_file(out_path: Path, n: int = 18) -> None:
    """Emit a self-contained Lean 4 kernel smoke test verifying real `M=2048, Q=1024`,
    `k = n`, `CubeCalcNegCert`, `CubeCalcPosCert`, and `rankPrefPowN_W` certificates via `decide +kernel`."""
    metric = ac.SpeedMetric("Mix(.60,1/3)", lambda u: 1.0 + (2.0 / 3.0) * (u ** (1.0 / 3.0)), 5.0 / 3.0, reparam_p=1.0 / 3.0)
    wl_num, wl_den = 57, 40  # 1.425
    wh_num, wh_den = 29, 20  # 1.450
    avec = compute_rpp_shifts_sharp(metric, n, wl_num / wl_den, wh_num / wh_den, shift_den=1024, m_grid=2048, fix_k_eq_n=True)
    # Build exact `(n, j, s, a)` rows for j = 1..4 (including the #1 binding k=n row j=1, s=0!)
    rpp_rows: List[Tuple[int, int, int, int]] = []
    for j in range(1, 5):
        a_val = avec[j - 1]
        for s in range(0, j):
            rpp_rows.append((n, j, s, a_val))

    # Synthesize calculus certs: 2 neg bases (`13/10`, `3/2`), 2 pos bases (`1/1` Mode 2, `7/2` Mode 1)
    neg_130 = synthesize_calc_neg_cert(n, 13, 10)
    neg_150 = synthesize_calc_neg_cert(n, 3, 2)
    pos_100 = synthesize_calc_pos_cert(n, 1, 1)
    pos_350 = synthesize_calc_pos_cert(n, 7, 2)

    def fmt_neg_cert(c: Dict[str, object]) -> str:
        return (
            f"⟨{_fmt_rat(c['muLo'])}, {_fmt_rat(c['muHi'])}, {c['kMu']}, "
            f"{_fmt_rat(c['tbL'])}, {_fmt_rat(c['tbR'])}, {c['kB']}, "
            f"{_fmt_rat(c['tiL'])}, {_fmt_rat(c['tiR'])}, {c['kI']}⟩"
        )

    def fmt_pos_cert(c: Dict[str, object]) -> str:
        mode = "true" if c["isMonoDec"] else "false"
        return (
            f"⟨{_fmt_rat(c['lamLo'])}, {_fmt_rat(c['lamHi'])}, {c['kLam']}, "
            f"{mode}, {_fmt_rat(c['tL'])}, {_fmt_rat(c['tR'])}, {c['kB']}⟩"
        )

    rows_str = ", ".join(f"({rn}, {rj}, {rs}, {ra})" for (rn, rj, rs, ra) in rpp_rows)
    lines = [
        "import LonelyRunner.Sieve.CubeSharpCore",
        "",
        "open LonelyRunner.CubeSharpCore",
        "",
        f"-- 1. Lever 2B: R++ k = n concavity fix at M = 2048, Q = 1024, W = [{wl_num}/{wl_den}, {wh_num}/{wh_den}]",
        f"--    (j = 1 shift a_1 = {avec[0]} vs legacy k = n cap!)",
        f"theorem smoke_rpp_sharp_k{n+1} :",
        f"    rppPassTableFastWCubeSharpQ 1024 2 2048 {wl_num} {wl_den} {wh_num} {wh_den}",
        f"      [{rows_str}] = true := by",
        "  decide +kernel",
        "",
        "-- 2. Lever 2A: Exact 1-variable calculus H_W certificates (O(1) kernel checks!)",
        f"theorem smoke_calc_neg_130 :",
        f"    checkCubeBotCalculusNeg {n} 13 10 {neg_130[0]} {neg_130[1]} {neg_130[2]} {neg_130[3]}",
        f"      {fmt_neg_cert(neg_130[4])} = true := by",
        "  decide +kernel",
        "",
        f"theorem smoke_calc_neg_150 :",
        f"    checkCubeBotCalculusNeg {n} 3 2 {neg_150[0]} {neg_150[1]} {neg_150[2]} {neg_150[3]}",
        f"      {fmt_neg_cert(neg_150[4])} = true := by",
        "  decide +kernel",
        "",
        f"theorem smoke_calc_pos_100 :",
        f"    checkCubeBotCalculusPos {n} 1 1 {pos_100[0]} {pos_100[1]} {pos_100[2]} {pos_100[3]}",
        f"      {fmt_pos_cert(pos_100[4])} = true := by",
        "  decide +kernel",
        "",
        f"theorem smoke_calc_pos_350 :",
        f"    checkCubeBotCalculusPos {n} 7 2 {pos_350[0]} {pos_350[1]} {pos_350[2]} {pos_350[3]}",
        f"      {fmt_pos_cert(pos_350[4])} = true := by",
        "  decide +kernel",
        "",
        "-- 3. Lever 5C: W-coupled PddWaste prefactor strictly beats legacy Q_max^r",
        "theorem smoke_pdd_w_beats_legacy :",
        f"    rankPrefPowN_W {n} 15 2048 (({wl_num} : ℚ) / {wl_den}) (({wh_num} : ℚ) / {wh_den}) ((64 : ℚ) / 531441) true 6 10",
        f"      < LonelyRunner.CubeRootMetricW.rankPrefPowNCube {n} 15 ((64 : ℚ) / 531441) true 6 10 := by",
        "  decide +kernel",
        "",
        "-- 4. Axiom audits on all core W14-A theorems",
        "#print axioms rppPassTableFastWCubeSharpQ_sound",
        "#print axioms sum_sqrt_cost_sq_le_rppWCubeSharp",
        "#print axioms botCoordCubeCalcNeg_ge",
        "#print axioms botCoordCubeCalcPos_ge",
        "#print axioms direct_W_cube_pos_of_calc",
        "#print axioms direct_W_cube_neg_of_calc",
        "#print axioms schur_W_jensen_cube_pos_of_calc",
        "#print axioms schur_W_jensen_cube_neg_of_calc",
        "#print axioms prod_qCube_subset_le_of_totalW",
        "#print axioms prod_u_sq_div_q_W_le_cell_amgm_cube_W",
        "#print axioms prod_u_sq_div_q_W_le_cell_sharp_cube_W",
        "#print axioms sectionBoundHoldsVor2D_of_projected_covol_directWCube",
        "#print axioms lonelyRunnerPosInt_of_wcube_vor2d_sharp_tables",
        "",
    ]
    out_path.write_text("\n".join(lines))


# ==============================================================================
# 6. CLI Entrypoint
# ==============================================================================


def run_audit(ks: Sequence[int], json_out: Optional[Path] = None) -> List[Dict[str, object]]:
    metric = ac.SpeedMetric(
        "Mix(.60,1/3)",
        lambda u: 1.0 + (2.0 / 3.0) * (u ** (1.0 / 3.0)),
        5.0 / 3.0,
        reparam_p=1.0 / 3.0,
    )
    results: List[Dict[str, object]] = []
    header = (
        f"{'k (n)':>8} | {'S0 Base':>8} | {'S1 +2A':>8} {'(d2A)':>7} | "
        f"{'S2 +2B':>8} {'(d2B)':>7} | {'S3 +2CD':>8} {'(Tot)':>7} | "
        f"{'FP_leg':>7} -> {'FP_5C':>7} {'(d5C)':>7} | {'Status':>6}"
    )
    print(header)
    print("-" * len(header))
    for k in ks:
        n = k - 1
        t0 = time.time()
        neg_rows, pos_rows = build_calc_base_table(n)
        calc_rows = neg_rows + pos_rows
        s0 = eval_sharp_stage(n, metric, m_grid=512, shift_den=256, fine_step=40, use_calc_hw=False, fix_k_eq_n=False, w_coupled_pdd=False)
        s1 = eval_sharp_stage(n, metric, m_grid=512, shift_den=256, fine_step=40, use_calc_hw=True, fix_k_eq_n=False, w_coupled_pdd=False, calc_rows=calc_rows)
        s2 = eval_sharp_stage(n, metric, m_grid=512, shift_den=256, fine_step=40, use_calc_hw=True, fix_k_eq_n=True, w_coupled_pdd=True, calc_rows=calc_rows)
        s3 = eval_sharp_stage(n, metric, m_grid=2048, shift_den=1024, fine_step=80, use_calc_hw=True, fix_k_eq_n=True, w_coupled_pdd=True, calc_rows=calc_rows)
        dt = time.time() - t0
        b0 = float(s0["B"])
        b1 = float(s1["B"])
        b2 = float(s2["B"])
        b3 = float(s3["B"])
        fp_leg = float(s3["FP_legacy"])
        fp_5c = float(s3["FP_w_coupled"])
        status = "CLOSED" if bool(s3["closed"]) else "OPEN"
        print(
            f"{k:2d} ({n:2d}) | {b0:8.3f} | {b1:8.3f} {b1-b0:+7.3f} | "
            f"{b2:8.3f} {b2-b1:+7.3f} | {b3:8.3f} {b3-b0:+7.3f} | "
            f"{fp_leg:+7.2f} -> {fp_5c:+7.2f} {fp_5c-fp_leg:+7.2f} | {status:>6}  ({dt:.1f}s)"
        )
        results.append({
            "k": k,
            "n": n,
            "S0": s0,
            "S1": s1,
            "S2": s2,
            "S3": s3,
            "delta_2A": b1 - b0,
            "delta_2B": b2 - b1,
            "delta_2CD": b3 - b2,
            "delta_total": b3 - b0,
            "fp_gain_5C": fp_leg - fp_5c,
            "elapsed_s": dt,
        })
    if json_out is not None:
        json_out.write_text(json.dumps(results, indent=2, default=str))
    return results


def main() -> None:
    parser = argparse.ArgumentParser(description="Campaign A Wave 14 (W14-A) CubeSharpCore Emitter & Audit")
    parser.add_argument("--audit", action="store_true", help="Run full S0->S1->S2->S3 audit")
    parser.add_argument("--ks", type=str, default="12,13,14,15,16,17,18,19,20,21", help="Comma-separated k values")
    parser.add_argument("--json-out", type=Path, default=None, help="Optional JSON output path for audit results")
    parser.add_argument("--emit-lean-smoke", type=Path, default=None, help="Emit Lean 4 kernel smoke test file")
    parser.add_argument("--smoke-n", type=int, default=18, help="Dimension n for --emit-lean-smoke (default 18, k=19)")
    args = parser.parse_args()

    if args.emit_lean_smoke is not None:
        emit_lean_smoke_file(args.emit_lean_smoke, n=args.smoke_n)
        print(f"Emitted Lean 4 kernel smoke test to {args.emit_lean_smoke} (n={args.smoke_n}, k={args.smoke_n+1})")

    if args.audit:
        ks = [int(x.strip()) for x in args.ks.split(",") if x.strip()]
        run_audit(ks, json_out=args.json_out)


if __name__ == "__main__":
    main()
