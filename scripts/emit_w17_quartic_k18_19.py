#!/usr/bin/env python3
"""Deterministic pure-kernel emitter for Campaign D Wave D4 (`k = 18, 19`, `n = 17, 18`):
`LonelyRunner/Sieve/StagedCellsW17Quartic18.lean` and `LonelyRunner/Sieve/StagedCellsW17Quartic19.lean`.

Stacks ALL Campaign D breakthroughs onto `k = 18` (`n = 17`) and `k = 19` (`n = 18`) via
`QuarticColoopBridge.lean`, `QuarticSharpCore.lean`, `ColoopLambdaShift.lean`,
`RelationCapsSpecConeV3.lean`, and `GenumCapsW15R6.lean`:
  1. `Mix(.50, 1/4)` quartic speed-weight metric (`q(u) = 1 + u^(1/4)`, `Q_max = 2`, `w_max = 1/2`),
  2. Exact 1-variable calculus `H_W` (`QuarticCalcPosCert` / `QuarticCalcNegCert`,
     `direct_W_quartic_{pos,neg}_of_calc`, `schur_W_jensen_quartic_{pos,neg}_of_calc`),
  3. Breakthrough #1: `Coloop lambda-Shift R++` (`ColoopQuarticLevelCert`,
     `checkRppColoopQuarticLevelQ`, `rpp_closure_of_checkRppColoopQuarticLevelQ`),
  4. `Voronoi2DPooling` (`vor2dCert16` + 7-candidate `rho`-swept PAV lower envelope),
  5. Breakthrough #2: 100% Stage-2 CLOSED via `Lagrange-(C, E')` + `Subset-GCD Dmax`
     (`[1, 1, 2, 4, 8, 24, 80]`) + `W`-coupled `th2QuarticW` + Silver Lemma 3.1 `PddWaste`
     (`checkStage2LagrangeDmaxRowQ` / `checkStage2LagrangePddRowQ`),
  6. Adaptive mid-`W` `[2.25, 4.25]` `@ 1/20` + peak `[2.40, 3.40]` `@ 1/40` / `[2.70, 3.15]` `@ 1/80`
     refinement with greedy interval coarsening,
  7. Pointwise `min(RelationCapsSpecConeV3.scCapConeV3_{17,18}, GenumCapsW15R6.genumCaps{17,18}_w15)`.
  8. Track `G` `baseLcm` analytic `log B` ONLY (zero `+PP`/`+Cherry`), certifying:
     - `k = 18` (`n = 17`, `D = 12,252,240`): `p_gt_18`, `p_ge_163`, `p_ge_211`, `p_ge_257`
     - `k = 19` (`n = 18`, `D = 232,792,560`): `p_gt_19`, `p_ge_211`, `p_ge_331`

Never modifies `tools/wbounds/` or any existing Lean or frozen file: compiles a temporary scratch
copy of `tools/wbounds/` inside `tempfile.TemporaryDirectory`. Caps workers to `<= 4`.
Python 3.9+ clean.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time
from typing import Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
WBOUNDS_DIR = REPO_ROOT / "tools" / "wbounds"
SIEVE_DIR = REPO_ROOT / "LonelyRunner" / "Sieve"
GENUM_CAPS_LEAN = SIEVE_DIR / "GenumCaps.lean"
SPEC_CONE_V3_LEAN = SIEVE_DIR / "RelationCapsSpecConeV3.lean"


# ==============================================================================
# 1. Exact Cap Parsers (`GenumCapsW15R6` & `RelationCapsSpecConeV3`)
# ==============================================================================

EXTRA_CAPS_BY_N: Dict[int, List[Tuple[int, int, int]]] = {
    17: [],
    18: [(6, 11, 36249), (6, 12, 36249), (6, 13, 38999)],
}

W15_OVERRIDES_BY_N: Dict[int, Dict[Tuple[int, int], int]] = {
    17: {
        (5, 7): 272,
        (5, 8): 669,
        (5, 9): 1021,
        (5, 10): 1149,
        (5, 11): 1349,
        (5, 12): 1406,
        (6, 8): 8199,
        (6, 9): 17499,
        (6, 10): 27999,
    },
    18: {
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
    },
}

EXPECTED_W15_COUNTS: Dict[int, int] = {
    17: 30,
    18: 35,
}


def parse_cell_cap_list(lean_path: Path, def_name: str) -> List[Tuple[int, int, int]]:
    """Parse `def <def_name> : List CellCapEntry := [...]` from a Lean module."""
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


def load_w15_genum_caps_for_n(n: int) -> List[Tuple[int, int, int]]:
    """Load exact `GenumCapsW15R6.genumCaps{n}_w15` entries matching Lean bit-for-bit."""
    if n == 17:
        entries = parse_cell_cap_list(GENUM_CAPS_LEAN, "genumCaps17_clean")
    elif n == 18:
        entries = parse_cell_cap_list(GENUM_CAPS_LEAN, "genumCaps18_SetII")
    else:
        raise ValueError(f"Unsupported n={n}; expected 17 or 18")
    entries.extend(EXTRA_CAPS_BY_N[n])
    ovs = W15_OVERRIDES_BY_N[n]
    merged: List[Tuple[int, int, int]] = [(r, a, ovs.get((r, a), mg)) for (r, a, mg) in entries]
    assert len(merged) == EXPECTED_W15_COUNTS[n], (
        f"Expected {EXPECTED_W15_COUNTS[n]} w15 caps for n={n}, got {len(merged)}"
    )
    return merged


def parse_sc_cap_cone_v3(n: int) -> List[Tuple[int, int, int]]:
    """Parse exact `RelationCapsSpecConeV3.scCapConeV3_{n}` entries directly from Lean."""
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


# ==============================================================================
# 2. Exact `QuarticCalcNegCert` / `QuarticCalcPosCert` Synthesizer & Verifier
#    (Bit-for-bit mirrors of `QuarticSharpCore.checkQuarticBotCalculus{Neg,Pos}`)
# ==============================================================================


def speed_weight_quartic_tq(t: Fraction) -> Fraction:
    return Fraction(1, 1) + t


def rpp_w_quartic_tq(t: Fraction) -> Fraction:
    return (t ** 8) / (Fraction(1, 1) + t)


def hi_quartic_q(t: Fraction) -> Fraction:
    return (t ** 8) * (8 + 7 * t) / ((Fraction(1, 1) + t) ** 2)


def psi_quartic_q(t: Fraction) -> Fraction:
    return (t ** 7) * (64 + 111 * t + 49 * (t ** 2)) / (Fraction(1, 1) + t)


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


def check_quartic_bot_calculus_neg(
    n: int,
    d_num: int,
    d_den: int,
    cb_num: int,
    cb_den: int,
    ci_num: int,
    ci_den: int,
    cert: Dict[str, object],
) -> bool:
    """Bit-for-bit exact mirror of `QuarticSharpCore.checkQuarticBotCalculusNeg`."""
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
    n: int,
    c_num: int,
    c_den: int,
    cb_num: int,
    cb_den: int,
    ci_num: int,
    ci_den: int,
    cert: Dict[str, object],
) -> bool:
    """Bit-for-bit exact mirror of `QuarticSharpCore.checkQuarticBotCalculusPos`."""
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


def _rat_floor(x: float, den: int) -> Fraction:
    return Fraction(int(math.floor(x * den)), den)


def _rat_ceil(x: float, den: int) -> Fraction:
    return Fraction(int(math.ceil(x * den)), den)


def _bracket_log_rat(num: int, den: int) -> Tuple[Fraction, Fraction, int]:
    """Return `(lo, hi, K)` certified by `taylorExpNegLoStepQ` and `taylorExpLoQ`."""
    if num == den:
        return Fraction(0, 1), Fraction(0, 1), 1
    val = math.log(num / den)
    k_steps = 8 if val <= 1.2 else (16 if val <= 2.5 else (32 if val <= 5.0 else (64 if val <= 9.0 else 128)))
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


def synthesize_quartic_calc_neg_cert(
    n: int, d_num: int, d_den: int, t_den: int = 50000, c_den: int = 100000
) -> Tuple[int, int, int, int, Dict[str, object]]:
    """Synthesize and self-verify a `QuarticCalcNegCert` for `D = d_num / d_den >= 1`."""
    mu_lo, mu_hi, k_mu = _bracket_log_rat(d_num, d_den)
    mu_lo_f = float(mu_lo)
    mu_hi_f = float(mu_hi)

    def hb_f(t: float, mu: float) -> float:
        return n * t / (1.0 + t) + n * mu * (t ** 8) * (8.0 + 7.0 * t) / ((1.0 + t) ** 2)

    def hi_f(t: float, mu: float) -> float:
        return n * mu * (t ** 8) * (8.0 + 7.0 * t) / ((1.0 + t) ** 2)

    # Outer stationary point tb* where hb(tb*, mu) = 8
    if hb_f(1.0, mu_hi_f) <= 8.0:
        tb_l = Fraction(1, 1)
        tb_r = Fraction(1, 1)
    else:
        lo, hi = 1e-6, 1.0
        for _ in range(55):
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
            for _ in range(55):
                mid = 0.5 * (lo2 + hi2)
                if hb_f(mid, mu_lo_f) < 8.0:
                    lo2 = mid
                else:
                    hi2 = mid
            tb_r = min(Fraction(1, 1), max(tb_l, _rat_ceil(hi2, t_den)))
            while tb_r < 1 and n * tb_r / (1 + tb_r) + n * mu_lo * hi_quartic_q(tb_r) < 8:
                tb_r = min(Fraction(1, 1), tb_r + Fraction(1, t_den))

    # Inner stationary point ti* where hi(ti*, mu) = 8
    if hi_f(1.0, mu_hi_f) <= 8.0:
        ti_l = Fraction(1, 1)
        ti_r = Fraction(1, 1)
    else:
        lo, hi = 1e-6, 1.0
        for _ in range(55):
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
            for _ in range(55):
                mid = 0.5 * (lo2 + hi2)
                if hi_f(mid, mu_lo_f) < 8.0:
                    lo2 = mid
                else:
                    hi2 = mid
            ti_r = min(Fraction(1, 1), max(ti_l, _rat_ceil(hi2, t_den)))
            while ti_r < 1 and n * mu_lo * hi_quartic_q(ti_r) < 8:
                ti_r = min(Fraction(1, 1), ti_r + Fraction(1, t_den))

    wb_arg = float(mu_lo * rpp_w_quartic_tq(tb_l))
    wi_arg = float(mu_lo * rpp_w_quartic_tq(ti_l))
    k_b = max(4, int(math.ceil(wb_arg * 4.0)))
    k_i = max(4, int(math.ceil(wi_arg * 4.0)))
    exp_b = taylor_exp_lo_q(k_b, mu_lo * rpp_w_quartic_tq(tb_l))
    exp_i = taylor_exp_lo_q(k_i, mu_lo * rpp_w_quartic_tq(ti_l))

    cb_approx = (float(speed_weight_quartic_tq(tb_l)) * float(exp_b)) / (float(tb_r) ** (8.0 / n))
    ci_approx = float(exp_i) / (float(ti_r) ** (8.0 / n))

    cb_q = max(Fraction(1, c_den), _rat_floor(cb_approx, c_den))
    while (cb_q ** n) * (tb_r ** 8) > (speed_weight_quartic_tq(tb_l) ** n) * (exp_b ** n):
        cb_q -= Fraction(1, c_den)
    ci_q = max(Fraction(1, c_den), _rat_floor(ci_approx, c_den))
    while (ci_q ** n) * (ti_r ** 8) > (exp_i ** n):
        ci_q -= Fraction(1, c_den)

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
    assert check_quartic_bot_calculus_neg(
        n, d_num, d_den, cb_q.numerator, cb_q.denominator, ci_q.numerator, ci_q.denominator, cert
    ), f"QuarticCalcNegCert self-check failed for n={n}, D={d_num}/{d_den}"
    return cb_q.numerator, cb_q.denominator, ci_q.numerator, ci_q.denominator, cert


def synthesize_quartic_calc_pos_cert(
    n: int, c_num: int, c_den: int, t_den: int = 50000, c_scale: int = 100000
) -> Tuple[int, int, int, int, Dict[str, object]]:
    """Synthesize and self-verify a `QuarticCalcPosCert` for `C = c_num / c_den >= 1`."""
    lam_lo, lam_hi, k_lam = _bracket_log_rat(c_num, c_den)
    lam_lo_f = float(lam_lo)
    lam_hi_f = float(lam_hi)
    C_f = c_num / c_den

    # Inner bound: ci^2 * C <= 1 -> ci <= C^(-1/2)
    ci_q = max(Fraction(1, c_scale), _rat_floor(C_f ** (-0.5), c_scale))
    while (ci_q.numerator ** 2) * c_num > (ci_q.denominator ** 2) * c_den:
        ci_q -= Fraction(1, c_scale)

    # Endpoint bound at t = 1: cb <= 2 * C^(-1/2)
    cb_end = max(Fraction(1, c_scale), _rat_floor(2.0 * (C_f ** (-0.5)), c_scale))
    while (cb_end.numerator ** 2) * c_num > 4 * (cb_end.denominator ** 2) * c_den:
        cb_end -= Fraction(1, c_scale)

    def psi_f(t: float) -> float:
        return (t ** 7) * (64.0 + 111.0 * t + 49.0 * t * t) / (1.0 + t)

    def phi_f(t: float, lam: float) -> float:
        return n * t / (1.0 + t) - 8.0 - n * lam * (t ** 8) * (8.0 + 7.0 * t) / ((1.0 + t) ** 2)

    # Peak t_peak of phi where lam * psi(t) = 1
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

    # Check if monotone decreasing (phi <= 0 everywhere on (0, 1])
    if phi_f(t_peak_hi, lam_lo_f) <= -1e-4:
        t_l = max(Fraction(1, t_den), _rat_floor(t_peak_hi, t_den))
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
            t_r = min(Fraction(1, 1), max(t_l, _rat_ceil(hi2, t_den)))
            while t_r < 1 and lam_lo * psi_quartic_q(t_r) < 1:
                t_r = min(Fraction(1, 1), t_r + Fraction(1, t_den))
        if n * t_r / (1 + t_r) - 8 - n * lam_lo * hi_quartic_q(t_l) <= 0:
            cert_mono: Dict[str, object] = {
                "lamLo": lam_lo,
                "lamHi": lam_hi,
                "kLam": k_lam,
                "isMonoDec": True,
                "tL": t_l,
                "tR": t_r,
                "kB": 4,
            }
            assert check_quartic_bot_calculus_pos(
                n, c_num, c_den, cb_end.numerator, cb_end.denominator, ci_q.numerator, ci_q.denominator, cert_mono
            ), f"QuarticCalcPosCert (mono) self-check failed for n={n}, C={c_num}/{c_den}"
            return cb_end.numerator, cb_end.denominator, ci_q.numerator, ci_q.denominator, cert_mono

    # Non-monotone branch: unique interior minimizer t* in (0, t_peak] where phi(t*) = 0
    lo, hi = 1e-6, t_peak_hi
    for _ in range(55):
        mid = 0.5 * (lo + hi)
        if phi_f(mid, lam_lo_f) <= 0.0:
            lo = mid
        else:
            hi = mid
    t_l = max(Fraction(1, t_den), _rat_floor(lo, t_den))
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
        t_r = min(Fraction(1, 1), max(t_l, _rat_ceil(hi2, t_den)))
        while t_r < 1 and n * t_r / (1 + t_r) - 8 - n * lam_hi * hi_quartic_q(t_r) < 0:
            t_r = min(Fraction(1, 1), t_r + Fraction(1, t_den))

    w_arg = float(lam_hi * rpp_w_quartic_tq(t_r))
    k_b = max(4, int(math.ceil(w_arg * 6.0)))
    step_b = taylor_exp_neg_lo_step_q(lam_hi * rpp_w_quartic_tq(t_r) / k_b)
    while step_b <= 0:
        k_b *= 2
        step_b = taylor_exp_neg_lo_step_q(lam_hi * rpp_w_quartic_tq(t_r) / k_b)

    cb_int = (float(speed_weight_quartic_tq(t_l)) * (float(step_b) ** k_b)) / (float(t_r) ** (8.0 / n))
    cb_q = min(cb_end, max(Fraction(1, c_scale), _rat_floor(cb_int, c_scale)))
    while (cb_q ** n) * (t_r ** 8) > (speed_weight_quartic_tq(t_l) ** n) * ((step_b ** k_b) ** n):
        cb_q -= Fraction(1, c_scale)
    while (cb_q.numerator ** 2) * c_num > 4 * (cb_q.denominator ** 2) * c_den:
        cb_q -= Fraction(1, c_scale)

    cert_nm: Dict[str, object] = {
        "lamLo": lam_lo,
        "lamHi": lam_hi,
        "kLam": k_lam,
        "isMonoDec": False,
        "tL": t_l,
        "tR": t_r,
        "kB": k_b,
    }
    assert check_quartic_bot_calculus_pos(
        n, c_num, c_den, cb_q.numerator, cb_q.denominator, ci_q.numerator, ci_q.denominator, cert_nm
    ), f"QuarticCalcPosCert (non-mono) self-check failed for n={n}, C={c_num}/{c_den}"
    return cb_q.numerator, cb_q.denominator, ci_q.numerator, ci_q.denominator, cert_nm


def _fmt_rat_lean(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"({q.numerator} : ℚ) / {q.denominator}"


def _fmt_neg_cert_lean(c: Dict[str, object]) -> str:
    return (
        f"⟨{_fmt_rat_lean(c['muLo'])}, {_fmt_rat_lean(c['muHi'])}, {c['kMu']}, "
        f"{_fmt_rat_lean(c['tbL'])}, {_fmt_rat_lean(c['tbR'])}, {c['kB']}, "
        f"{_fmt_rat_lean(c['tiL'])}, {_fmt_rat_lean(c['tiR'])}, {c['kI']}⟩"
    )


def _fmt_pos_cert_lean(c: Dict[str, object]) -> str:
    mode = "true" if c["isMonoDec"] else "false"
    return (
        f"⟨{_fmt_rat_lean(c['lamLo'])}, {_fmt_rat_lean(c['lamHi'])}, {c['kLam']}, "
        f"{mode}, {_fmt_rat_lean(c['tL'])}, {_fmt_rat_lean(c['tR'])}, {c['kB']}⟩"
    )


# Dense negative & positive rational bases for Mix(.50, 1/4) at n = 17, 18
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


def synthesize_quartic_calc_table_for_n(
    n: int,
) -> List[Tuple[str, bool, int, int, int, int, int, int, str]]:
    """Synthesize and exact-verify all `QuarticCalcNegCert` & `QuarticCalcPosCert` rows for `n`."""
    rows: List[Tuple[str, bool, int, int, int, int, int, int, str]] = []
    seen_neg = set()
    for d_num, d_den in sorted(QUARTIC_CALC_NEG_BASES, key=lambda x: Fraction(x[0], x[1])):
        fr = Fraction(d_num, d_den)
        if fr in seen_neg:
            continue
        seen_neg.add(fr)
        cb_n, cb_d, ci_n, ci_d, cert = synthesize_quartic_calc_neg_cert(n, fr.numerator, fr.denominator)
        tag = f"n{fr.numerator}_{fr.denominator}"
        rows.append((tag, False, fr.numerator, fr.denominator, cb_n, cb_d, ci_n, ci_d, _fmt_neg_cert_lean(cert)))
    seen_pos = set()
    for c_num, c_den in sorted(QUARTIC_CALC_POS_BASES, key=lambda x: Fraction(x[0], x[1])):
        fr = Fraction(c_num, c_den)
        if fr in seen_pos:
            continue
        seen_pos.add(fr)
        cb_n, cb_d, ci_n, ci_d, cert = synthesize_quartic_calc_pos_cert(n, fr.numerator, fr.denominator)
        tag = f"p{fr.numerator}_{fr.denominator}"
        rows.append((tag, True, fr.numerator, fr.denominator, cb_n, cb_d, ci_n, ci_d, _fmt_pos_cert_lean(cert)))
    return rows


# ==============================================================================
# 3. Scratch `tools/wbounds` Rust Patches (Zero Edits to Repo `tools/wbounds/`)
# ==============================================================================


def patch_metric_rs(src: str, peak_step_80: bool = True) -> str:
    """Add `Metric::Mix50_25` (`q(u) = 1 + u^(1/4)`, `Q_max = 2`, `w_max = 1/2`)
    with mid-`W` `[2.25, 4.25]` `@ 1/20` + peak `[2.40, 3.40]` `@ 1/40` (+ optional `@ 1/80`)."""
    peak_80_block = (
        "                    // Fine 1/80 W-refinement around both low-W [0.85, 1.20] and mid-W [2.70, 3.15] peaks\n"
        "                    for num in 68..=96i128 {\n"
        "                        let q = Q128::new(num, 80);\n"
        "                        if q >= w_min && q <= cap {\n"
        "                            g.push(q);\n"
        "                        }\n"
        "                    }\n"
        "                    for num in 216..=252i128 {\n"
        "                        let q = Q128::new(num, 80);\n"
        "                        if q >= w_min && q <= cap {\n"
        "                            g.push(q);\n"
        "                        }\n"
        "                    }\n"
        if peak_step_80
        else ""
    )
    replacements = [
        (
            "    Mix70_50,\n}",
            "    Mix70_50,\n    Mix50_25,\n}",
        ),
        (
            '            "mix70_50" | "sqrt" => Metric::Mix70_50,',
            '            "mix70_50" | "sqrt" => Metric::Mix70_50,\n'
            '            "mix50_25" | "quartic" => Metric::Mix50_25,',
        ),
        (
            '            Metric::Mix70_50 => "mix70_50",',
            '            Metric::Mix70_50 => "mix70_50",\n'
            '            Metric::Mix50_25 => "mix50_25",',
        ),
        (
            "            Metric::Allikvere => Q128::new(2, 1),",
            "            Metric::Allikvere | Metric::Mix50_25 => Q128::new(2, 1),",
        ),
        (
            "            Metric::Allikvere => Q128::new(1, 2),",
            "            Metric::Allikvere | Metric::Mix50_25 => Q128::new(1, 2),",
        ),
        (
            "            Metric::Mix70_50 => 1.0 + (3.0 / 7.0) * u.sqrt(),",
            "            Metric::Mix70_50 => 1.0 + (3.0 / 7.0) * u.sqrt(),\n"
            "            Metric::Mix50_25 => 1.0 + u.powf(0.25),",
        ),
        (
            "                (q_lo, q_hi)\n            }\n        }\n    }",
            "                (q_lo, q_hi)\n            }\n"
            "            Metric::Mix50_25 => {\n"
            '                panic!("Mix50_25 uses exact calculus certs directly")\n'
            "            }\n"
            "        }\n    }",
        ),
        (
            "                assert!(exact <= cand);\n                cand\n            }\n        }\n    }",
            "                assert!(exact <= cand);\n                cand\n            }\n"
            "            Metric::Mix50_25 => {\n"
            "                let exact = if n >= 16 {\n"
            "                    let num = BigUint::from_u64(16_777_216)\n"
            "                        .mul(&BigUint::from_u64((n - 8) as u64).pow((n - 8) as u32));\n"
            "                    let den = BigUint::from_u64(n as u64).pow(n as u32);\n"
            "                    BigRat::from_big(false, num, den)\n"
            "                } else {\n"
            "                    BigRat::from_i128(1, 2).pow(n as u32)\n"
            "                };\n"
            "                let hi = exact.mul(&BigRat::from_i128(1_000_001, 1_000_000));\n"
            "                let cand = BigRat::simplest_in_interval(&exact, &hi);\n"
            "                assert!(exact <= cand);\n"
            "                cand\n"
            "            }\n"
            "        }\n    }",
        ),
        (
            "                Some((alpha, beta))\n            }\n        }\n    }",
            "                Some((alpha, beta))\n            }\n"
            "            Metric::Mix50_25 => {\n"
            "                // QuarticSharpCore: alpha(t0) = 8*(1+t0)^2/(8+7*t0), beta(t0) = t0^9/(8+7*t0)\n"
            "                let q0 = BigRat::one().add(p);\n"
            "                let den = BigRat::from_int(8).add(&BigRat::from_int(7).mul(p));\n"
            "                let alpha = BigRat::from_int(8).mul(&q0.mul(&q0)).div(&den);\n"
            "                let beta = p.pow(9).div(&den);\n"
            "                Some((alpha, beta))\n"
            "            }\n"
            "        }\n    }",
        ),
        (
            "                g.dedup();\n                g\n            }\n        }\n    }",
            "                g.dedup();\n                g\n            }\n"
            "            Metric::Mix50_25 => {\n"
            "                let w_min = Q128::new(1, 2);\n"
            "                let cap = Q128::new(n as i128, 2);\n"
            "                let mut g: Vec<Q128> = Vec::new();\n"
            "                g.push(w_min);\n"
            "                // 1/20 across [0.50, 4.25] (covers low-W peak & mandatory mid-W [2.25, 4.25] @ 1/20)\n"
            "                for num in 10..=85i128 {\n"
            "                    let q = Q128::new(num, 20);\n"
            "                    if q >= w_min && q <= cap {\n"
            "                        g.push(q);\n"
            "                    }\n"
            "                }\n"
            "                if fine_w {\n"
            "                    // Peak regions [0.70, 1.45] & [2.40, 3.40] @ 1/40\n"
            "                    for num in 28..=58i128 {\n"
            "                        let q = Q128::new(num, 40);\n"
            "                        if q >= w_min && q <= cap {\n"
            "                            g.push(q);\n"
            "                        }\n"
            "                    }\n"
            "                    for num in 96..=136i128 {\n"
            "                        let q = Q128::new(num, 40);\n"
            "                        if q >= w_min && q <= cap {\n"
            "                            g.push(q);\n"
            "                        }\n"
            "                    }\n"
            + peak_80_block
            + "                }\n"
            "                for &(a, b) in &[(9, 2), (5, 1), (11, 2), (6, 1), (7, 1), (8, 1)] {\n"
            "                    let q = Q128::new(a, b);\n"
            "                    if q >= w_min && q <= cap {\n"
            "                        g.push(q);\n"
            "                    }\n"
            "                }\n"
            "                g.push(cap);\n"
            "                g.sort();\n"
            "                g.dedup();\n"
            "                g\n"
            "            }\n"
            "        }\n    }",
        ),
    ]
    out = src
    for old, new in replacements:
        assert old in out, f"metric.rs patch anchor not found:\n{old}"
        out = out.replace(old, new, 1)
    return out


def patch_staged_lin_vor2d(src: str) -> str:
    """Upgrade scratch `staged_lin.rs` pooling from `HKZ-3` to `Voronoi2DPooling.vor2dCert16` +
    optimal 7-candidate `rho`-swept PAV lower envelope."""
    old_cert = """pub fn hkz3_cert_c16(l: usize) -> (u128, u64) {
    match l {
        1 => (1, 1),
        2 => (49, 12),
        3 => (35_823, 1_250),
        4 => (738_717, 2_500),
        5 => (1_028_879, 250),
        6 => (749_338_867, 10_000),
        7 => (1_737_500, 1),
        8 => (50_767_708, 1),
        9 => (1_852_559_191, 1),
        10 => (84_149_659_974, 1),
        11 => (4_746_203_859_144, 1),
        12 => (332_274_225_323_762, 1),
        13 => (28_875_843_235_296_767, 1),
        14 => (3_117_595_285_750_683_081, 1),
        15 => (418_587_598_521_110_169_008u128, 1),
        16 => (69_978_243_607_628_398_543_942u128, 1),
        _ => panic!("hkz3_cert_c16 out of range L={}", l),
    }
}"""
    new_cert = """/// Exact denominator-free `Voronoi2DPooling.vor2dCert16` table:
/// `L^L` for `1 <= L <= 8` and `hkz3CertNum16 (L - 1)` for `9 <= L <= 16` (denominator `1`).
pub fn hkz3_cert_c16(l: usize) -> (u128, u64) {
    match l {
        1 => (1, 1),
        2 => (4, 1),
        3 => (27, 1),
        4 => (256, 1),
        5 => (3_125, 1),
        6 => (46_656, 1),
        7 => (823_543, 1),
        8 => (16_777_216, 1),
        9 => (1_852_559_191, 1),
        10 => (84_149_659_974, 1),
        11 => (4_746_203_859_144, 1),
        12 => (332_274_225_323_762, 1),
        13 => (28_875_843_235_296_767, 1),
        14 => (3_117_595_285_750_683_081, 1),
        15 => (418_587_598_521_110_169_008u128, 1),
        16 => (69_978_243_607_628_398_543_942u128, 1),
        _ => panic!("vor2d_cert_c16 out of range L={}", l),
    }
}"""
    assert old_cert in src, "staged_lin.rs hkz3_cert_c16 anchor not found"
    out = src.replace(old_cert, new_cert, 1)

    old_pav = """fn pav_geom_793_f64(fs_in: &[f64]) -> Vec<f64> {
    let m = fs_in.len();
    let mut f = fs_in.to_vec();
    for j in (0..m.saturating_sub(1)).rev() {
        if f[j + 1] < f[j] {
            f[j] = f[j + 1];
        }
    }
    let r = 1000.0f64 / 793.0f64;
    let w: Vec<f64> = (0..m).map(|i| r.powi(i as i32)).collect();
    let mut blocks: Vec<(f64, f64, usize, usize)> = Vec::with_capacity(m);
    for j in 0..m {
        let db = if j > 0 { f[j] - f[j - 1] } else { f[j] };
        blocks.push((db, w[j], j, j));
        while blocks.len() >= 2 {
            let len = blocks.len();
            if blocks[len - 2].0 / blocks[len - 2].1 > blocks[len - 1].0 / blocks[len - 1].1 {
                let b2 = blocks.pop().unwrap();
                let b1 = blocks.pop().unwrap();
                blocks.push((b1.0 + b2.0, b1.1 + b2.1, b1.2, b2.3));
            } else {
                break;
            }
        }
    }
    let mut g = Vec::with_capacity(m);
    let mut acc = 0.0f64;
    for &(db, sw, s, e) in &blocks {
        let y = db / sw;
        for i in s..=e {
            acc += y * w[i];
            g.push(acc);
        }
    }
    g
}"""
    new_pav = """fn pav_geom_rho_f64(fs_in: &[f64], rho: f64) -> Vec<f64> {
    let m = fs_in.len();
    let mut f = fs_in.to_vec();
    for j in (0..m.saturating_sub(1)).rev() {
        if f[j + 1] < f[j] {
            f[j] = f[j + 1];
        }
    }
    let r = 1.0f64 / rho;
    let w: Vec<f64> = (0..m).map(|i| r.powi(i as i32)).collect();
    let mut blocks: Vec<(f64, f64, usize, usize)> = Vec::with_capacity(m);
    for j in 0..m {
        let db = if j > 0 { f[j] - f[j - 1] } else { f[j] };
        blocks.push((db, w[j], j, j));
        while blocks.len() >= 2 {
            let len = blocks.len();
            if blocks[len - 2].0 / blocks[len - 2].1 > blocks[len - 1].0 / blocks[len - 1].1 {
                let b2 = blocks.pop().unwrap();
                let b1 = blocks.pop().unwrap();
                blocks.push((b1.0 + b2.0, b1.1 + b2.1, b1.2, b2.3));
            } else {
                break;
            }
        }
    }
    let mut g = Vec::with_capacity(m);
    let mut acc = 0.0f64;
    for &(db, sw, s, e) in &blocks {
        let y = db / sw;
        for i in s..=e {
            acc += y * w[i];
            g.push(acc);
        }
    }
    g
}

fn pav_geom_793_f64(fs_in: &[f64]) -> Vec<f64> {
    pav_geom_rho_f64(fs_in, 1.0)
}"""
    assert old_pav in out, "staged_lin.rs pav_geom_793_f64 anchor not found"
    out = out.replace(old_pav, new_pav, 1)

    old_dp = """pub fn hkz3_dp_nat(fs: &[BigRat]) -> Hkz3PoolCert {
    let m = fs.len();
    assert!(m >= 1 && m <= 16, "hkz3_dp_nat requires 1 <= m <= 16, got {}", m);
    let scale_rat = BigRat::from_int(HKZ3_SCALE as i128);
    let fs_raw_cap: Vec<u64> = fs
        .iter()
        .map(|f| f.mul(&scale_rat).floor_nonneg().to_u64().expect("fs_nat fits in u64"))
        .collect();

    // Candidate 1: sound PAV(0.793) lower envelope clamped to `<= fs_raw_cap`
    let fs_f: Vec<f64> = fs.iter().map(|f| f.to_f64()).collect();
    let g_pav = pav_geom_793_f64(&fs_f);
    let mut fs_nat_pav: Vec<u64> = (0..m)
        .map(|j| {
            let v = (g_pav[j] * (HKZ3_SCALE as f64)).floor().max(1.0) as u64;
            v.min(fs_raw_cap[j])
        })
        .collect();
    for j in (0..m - 1).rev() {
        if fs_nat_pav[j] >= fs_nat_pav[j + 1] {
            assert!(fs_nat_pav[j + 1] > 0, "fs_nat_pav underflow at j={}", j);
            fs_nat_pav[j] = fs_nat_pav[j + 1] - 1;
        }
    }
    assert!(fs_nat_pav[0] > 0);
    for j in 0..m {
        assert!(BigRat::from_i128(fs_nat_pav[j] as i128, HKZ3_SCALE as i128) <= fs[j]);
    }
    let cert_pav = hkz3_dp_nat_from_fs_nat(fs_nat_pav);

    // Candidate 2: raw floored `fs_raw_cap` (if strictly increasing); keep whichever yields higher `ps_nat[m-1]`
    let mut fs_nat_raw = fs_raw_cap.clone();
    let mut raw_ok = true;
    for j in (0..m - 1).rev() {
        if fs_nat_raw[j] >= fs_nat_raw[j + 1] {
            if fs_nat_raw[j + 1] <= 1 {
                raw_ok = false;
                break;
            }
            fs_nat_raw[j] = fs_nat_raw[j + 1] - 1;
        }
    }
    if raw_ok && fs_nat_raw[0] > 0 {
        let cert_raw = hkz3_dp_nat_from_fs_nat(fs_nat_raw);
        if cert_raw.ps_nat[m - 1] > cert_pav.ps_nat[m - 1] {
            return cert_raw;
        }
    }
    cert_pav
}"""
    new_dp = """pub fn hkz3_dp_nat(fs: &[BigRat]) -> Hkz3PoolCert {
    let m = fs.len();
    assert!(m >= 1 && m <= 16, "vor2d_dp_nat requires 1 <= m <= 16, got {}", m);
    let scale_rat = BigRat::from_int(HKZ3_SCALE as i128);
    let fs_raw_cap: Vec<u64> = fs
        .iter()
        .map(|f| f.mul(&scale_rat).floor_nonneg().to_u64().expect("fs_nat fits in u64"))
        .collect();
    let fs_f: Vec<f64> = fs.iter().map(|f| f.to_f64()).collect();

    let mut cands: Vec<Vec<u64>> = Vec::with_capacity(7);
    for &rho in &[1.0f64, 0.98, 0.95, 0.90, 0.85, 0.793] {
        let g = pav_geom_rho_f64(&fs_f, rho);
        let fn_vec: Vec<u64> = (0..m)
            .map(|j| {
                let v = (g[j] * (HKZ3_SCALE as f64)).floor().max(1.0) as u64;
                v.min(fs_raw_cap[j])
            })
            .collect();
        cands.push(fn_vec);
    }
    cands.push(fs_raw_cap.clone());

    let mut best: Option<Hkz3PoolCert> = None;
    for mut fn_vec in cands {
        let mut ok = true;
        for j in (0..m - 1).rev() {
            if fn_vec[j] >= fn_vec[j + 1] {
                if fn_vec[j + 1] <= 1 {
                    ok = false;
                    break;
                }
                fn_vec[j] = fn_vec[j + 1] - 1;
            }
        }
        if !ok || fn_vec[0] == 0 {
            continue;
        }
        let mut le_ok = true;
        for j in 0..m {
            if BigRat::from_i128(fn_vec[j] as i128, HKZ3_SCALE as i128) > fs[j] {
                le_ok = false;
                break;
            }
        }
        if !le_ok {
            continue;
        }
        let cert = hkz3_dp_nat_from_fs_nat(fn_vec);
        let better = match &best {
            None => true,
            Some(cur) => cert.ps_nat[m - 1] > cur.ps_nat[m - 1],
        };
        if better {
            best = Some(cert);
        }
    }
    best.expect("vor2d_dp_nat failed to find valid candidate")
}"""
    assert old_dp in out, "staged_lin.rs hkz3_dp_nat anchor not found"
    out = out.replace(old_dp, new_dp, 1)
    return out


# ==============================================================================
# 4. Rust `Coloop lambda-Shift R++` Exact Certifier & Emitter (`rpp_w.rs` patch)
# ==============================================================================

RPP_COLOOP_QUARTIC_PATCH = r"""
// ==============================================================================
// Campaign D Wave D4: Exact `Mix(.50, 1/4)` + `Coloop lambda-Shift R++`
// Bit-for-bit mirrors of `QuarticSharpCore.qQuarticOfWUpQ`,
// `ColoopLambdaShift.checkColoopLambdaRowQ`, and
// `QuarticColoopBridge.checkRppColoopQuarticLevelQ`
// ==============================================================================

use crate::bigint::BigRat;

#[derive(Clone, Debug)]
pub struct ColoopWfCellRat {
    pub wf_lo: BigRat,
    pub wf_hi: BigRat,
    pub lam: BigRat,
}

#[derive(Clone, Debug)]
pub struct ColoopQuarticLevelCertRat {
    pub j: usize,
    pub a_shift: usize,
    pub r_rat: BigRat,
    pub coloop_rows: Vec<(Vec<ColoopWfCellRat>, Vec<ColoopWfCellRat>)>,
}

/// Bit-for-bit mirror of `QuarticSharpCore.findTCeilWQuartic` (15-step binary search),
/// accelerated via f64 initial guess + exact BigUint bracket check (100% identical output).
pub fn find_t_ceil_w_quartic_big(m_grid: usize, w_num: &BigUint, w_den: &BigUint) -> usize {
    if w_num.mul_u64(2) >= *w_den {
        return m_grid;
    }
    if w_num.is_zero() {
        return 0;
    }
    let m_u = m_grid as u64;
    let m7 = BigUint::from_u64(m_u).pow(7);
    let wm7 = w_num.mul(&m7);
    let ok_mid = |mid: usize| -> bool {
        let mid_u = mid as u64;
        let lhs = wm7.mul_u64(m_u + mid_u);
        let rhs = BigUint::from_u64(mid_u).pow(8).mul(w_den);
        lhs <= rhs
    };
    // Fast f64 guess + exact 2-point verification (saves 7x BigUint ops!)
    let wf = (w_num.log_f64() - w_den.log_f64()).exp();
    if wf.is_finite() && wf > 0.0 && wf < 0.5 {
        let mut lo_f = 0.0f64;
        let mut hi_f = 1.0f64;
        for _ in 0..24 {
            let mid = 0.5 * (lo_f + hi_f);
            if mid.powi(8) / (1.0 + mid) >= wf {
                hi_f = mid;
            } else {
                lo_f = mid;
            }
        }
        let m0 = ((hi_f * (m_grid as f64)).ceil() as usize).min(m_grid);
        if ok_mid(m0) && (m0 == 0 || !ok_mid(m0 - 1)) {
            return m0;
        }
        if m0 > 0 && ok_mid(m0 - 1) && (m0 == 1 || !ok_mid(m0 - 2)) {
            return m0 - 1;
        }
        if m0 < m_grid && !ok_mid(m0) && ok_mid(m0 + 1) {
            return m0 + 1;
        }
    }
    let mut lo = 0usize;
    let mut hi = m_grid;
    for _ in 0..15 {
        if hi <= lo {
            return hi;
        }
        let mid = (lo + hi) / 2;
        if ok_mid(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    hi
}

/// Fast f64-assisted `findTCeilWQuartic` for inner search (exact same monotonic table `m^8 / (M^7*(M+m))`).
#[inline]
pub fn q_quartic_of_w_up_f64(m_grid: usize, w_target: f64) -> f64 {
    if m_grid == 0 {
        return 2.0;
    }
    if w_target <= 0.0 {
        return 1.0;
    }
    if w_target >= 0.5 {
        return 2.0;
    }
    let mf = m_grid as f64;
    let mut lo = 0usize;
    let mut hi = m_grid;
    for _ in 0..15 {
        if hi <= lo {
            break;
        }
        let mid = (lo + hi) / 2;
        let t = (mid as f64) / mf;
        let wt = t.powi(8) / (1.0 + t);
        if w_target <= wt {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    1.0 + (hi as f64) / mf
}

/// Bit-for-bit mirror of `QuarticSharpCore.qQuarticOfWUpQ`.
pub fn q_quartic_of_w_up_rat(m_grid: usize, w_target: &BigRat) -> BigRat {
    if m_grid == 0 {
        return BigRat::from_int(2);
    }
    if !w_target.is_pos() {
        return BigRat::one();
    }
    let m = find_t_ceil_w_quartic_big(m_grid, &w_target.num, &w_target.den);
    BigRat::from_i128((m_grid + m) as i128, m_grid as i128)
}

#[inline]
fn rat_max(a: BigRat, b: BigRat) -> BigRat {
    if a >= b { a } else { b }
}

#[inline]
fn rat_min(a: BigRat, b: BigRat) -> BigRat {
    if a <= b { a } else { b }
}

/// Exact mirror of `ColoopLambdaShift.qSumUpperQ (quarticMetricUpperQ M)`.
fn q_sum_upper_quartic_rat(m_grid: usize, has_k0: bool, k: usize, w_hi: &BigRat) -> BigRat {
    if k == 0 {
        return BigRat::zero();
    }
    let q_max = BigRat::from_int(2);
    let w_max = BigRat::from_i128(1, 2);
    if has_k0 {
        if k <= 1 {
            q_max
        } else {
            let k1 = BigRat::from_int((k - 1) as i128);
            let avg = rat_max(BigRat::zero(), rat_min(w_max.clone(), w_hi.sub(&w_max).div(&k1)));
            q_max.add(&k1.mul(&q_quartic_of_w_up_rat(m_grid, &avg)))
        }
    } else {
        let kr = BigRat::from_int(k as i128);
        let avg = rat_min(w_max, w_hi.div(&kr));
        kr.mul(&q_quartic_of_w_up_rat(m_grid, &avg))
    }
}

/// Exact mirror of `ColoopLambdaShift.qHSubcellUpperQ (quarticMetricUpperQ M)`.
fn q_h_subcell_upper_quartic_rat(
    m_grid: usize,
    case_a: bool,
    k: usize,
    wf_hi: &BigRat,
    wh_lo: &BigRat,
    wh_hi: &BigRat,
) -> BigRat {
    let w_max = BigRat::from_i128(1, 2);
    if !case_a {
        q_sum_upper_quartic_rat(m_grid, false, k, wh_hi)
    } else if *wh_hi < w_max {
        q_sum_upper_quartic_rat(m_grid, false, k, wh_hi)
    } else if wf_hi.sub(&w_max) < *wh_lo {
        q_sum_upper_quartic_rat(m_grid, true, k, wh_hi)
    } else {
        rat_max(
            q_sum_upper_quartic_rat(m_grid, true, k, wh_hi),
            q_sum_upper_quartic_rat(m_grid, false, k, wh_hi),
        )
    }
}

/// Exact mirror of `QuarticColoopBridge.checkRppS0QuarticQ`.
pub fn check_rpp_s0_quartic_rat(
    n: usize,
    j: usize,
    m_h: usize,
    m_grid: usize,
    g: &BigRat,
    r: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
) -> bool {
    if g.neg || r.neg || !w_lo.is_pos() || *w_lo > *w_hi {
        return false;
    }
    let w_max = BigRat::from_i128(1, 2);
    let q_all = q_sum_upper_quartic_rat(m_grid, true, n, w_hi);
    let jp1 = BigRat::from_int((j + 1) as i128);
    let two_n_g = BigRat::from_int((2 * n) as i128).mul(g);
    if two_n_g > jp1 {
        return false;
    }
    let lhs_full = BigRat::from_int(4)
        .mul(&r.mul(r))
        .mul(&q_all)
        .mul(&BigRat::from_int(j as i128));
    let margin_full = jp1.sub(&two_n_g);
    if lhs_full > margin_full.mul(&margin_full) {
        return false;
    }
    let four_r2 = BigRat::from_int(4).mul(&r.mul(r));
    let j_rat = BigRat::from_int(j as i128);
    for dr in 0..(j + 1).saturating_sub(2) {
        let rho = 2 + dr;
        let rho_r = BigRat::from_int(rho as i128);
        let k_max = (n - 1).min((n + rho).saturating_sub(j + 2));
        for dk in 0..k_max {
            let k = dk + 1;
            if k + j + 2 <= n + rho {
                let wg_min = rat_max(
                    BigRat::zero(),
                    w_lo.sub(&BigRat::from_int((n - k) as i128).mul(&w_max)),
                );
                let wg_max = rat_min(BigRat::from_int(k as i128).mul(&w_max), w_hi.clone());
                if wg_max < wg_min {
                    continue;
                }
                if m_h == 0 {
                    return false;
                }
                let two_k_g = BigRat::from_int((2 * k) as i128).mul(g);
                if two_k_g > rho_r {
                    return false;
                }
                let rhs = rho_r.sub(&two_k_g);
                let rhs_sq = rhs.mul(&rhs);
                let step = wg_max.sub(&wg_min).div(&BigRat::from_int(m_h as i128));
                for p in 0..m_h {
                    let wg_lo = wg_min.add(&BigRat::from_int(p as i128).mul(&step));
                    let wg_hi = if p + 1 == m_h {
                        wg_max.clone()
                    } else {
                        wg_min.add(&BigRat::from_int((p + 1) as i128).mul(&step))
                    };
                    let q_g = q_h_subcell_upper_quartic_rat(m_grid, true, k, w_hi, &wg_lo, &wg_hi);
                    let h_g = rat_max(
                        BigRat::zero(),
                        rat_min(rho_r.sub(&wg_lo.div(w_hi)), j_rat.clone()),
                    );
                    if four_r2.mul(&q_g).mul(&h_g) > rhs_sq {
                        return false;
                    }
                }
            }
        }
    }
    true
}

/// Exact mirror of `ColoopLambdaShift.coloopAlphaQ`.
fn coloop_alpha_rat(lam: &BigRat, wf_lo: &BigRat, w_hi: &BigRat) -> BigRat {
    if lam.is_zero() {
        BigRat::zero().sub(&BigRat::one().div(w_hi))
    } else {
        let oml = BigRat::one().sub(lam);
        lam.mul(lam).div(wf_lo).sub(&oml.mul(&oml).div(w_hi))
    }
}

/// Exact mirror of `ColoopLambdaShift.interLevUpperQ`.
fn inter_lev_upper_rat(
    j: usize,
    s: usize,
    rho: usize,
    lam: &BigRat,
    wf_lo: &BigRat,
    wf_hi: &BigRat,
    w_hi: &BigRat,
    wh_lo: &BigRat,
    wh_hi: &BigRat,
) -> BigRat {
    let oml = BigRat::one().sub(lam);
    let oml2 = oml.mul(&oml);
    let omw = rat_max(BigRat::zero(), BigRat::one().sub(&wf_lo.div(w_hi)));
    let frac_hi = if wf_lo.is_pos() {
        rat_min(BigRat::one(), wh_hi.div(wf_lo))
    } else {
        BigRat::one()
    };
    let b1 = BigRat::from_int(rho as i128)
        .sub(&BigRat::one().sub(&oml2).mul(&wh_lo.div(wf_hi)))
        .sub(&oml2.mul(&wh_lo.div(w_hi)));
    let b2 = BigRat::from_int((j - s) as i128).add(&oml2.mul(&frac_hi).mul(&omw));
    rat_max(BigRat::zero(), rat_min(b1, b2))
}

/// Exact mirror of `ColoopLambdaShift.checkColoopLambdaCellQ (quarticMetricUpperQ M)`.
pub fn check_coloop_lambda_cell_quartic_rat(
    m_grid: usize,
    n: usize,
    j: usize,
    s: usize,
    rho_min: usize,
    m_h: usize,
    g: &BigRat,
    r: &BigRat,
    w_hi: &BigRat,
    case_a: bool,
    cell: &ColoopWfCellRat,
) -> bool {
    let q_max = BigRat::from_int(2);
    let w_max = BigRat::from_i128(1, 2);
    let k_f = n - s;
    let rho_f = j - s + 1;
    let wf_lo = &cell.wf_lo;
    let wf_hi = &cell.wf_hi;
    let lam = &cell.lam;
    if wf_lo.neg || *wf_lo > *wf_hi || !wf_hi.is_pos() || lam.neg || *lam > BigRat::one() {
        return false;
    }
    if !lam.is_zero() && !wf_lo.is_pos() {
        return false;
    }
    let w_cap = if case_a {
        rat_max(BigRat::zero(), rat_min(w_max.clone(), w_hi.sub(wf_lo)))
    } else {
        w_max.clone()
    };
    let q_cap = if case_a {
        q_quartic_of_w_up_rat(m_grid, &w_cap)
    } else {
        q_max
    };
    let half_minus_g = BigRat::from_i128(1, 2).sub(g);
    let rhs_col = half_minus_g.mul(&half_minus_g);
    let alpha_hi = coloop_alpha_rat(lam, wf_lo, w_hi);
    let r2 = r.mul(r);
    if r2.mul(&q_cap) > rhs_col {
        return false;
    }
    if r2.mul(&q_cap).mul(&BigRat::one().add(&w_cap.mul(&alpha_hi))) > rhs_col {
        return false;
    }
    // Binding edge check
    let q_f = q_sum_upper_quartic_rat(m_grid, case_a, k_f, wf_hi);
    let oml = BigRat::one().sub(lam);
    let h_f = BigRat::from_int((j - s) as i128)
        .add(&oml.mul(&oml).mul(&rat_max(BigRat::zero(), BigRat::one().sub(&wf_lo.div(w_hi)))));
    let rho_f_r = BigRat::from_int(rho_f as i128);
    let two_kf_g = BigRat::from_int((2 * k_f) as i128).mul(g);
    if two_kf_g > rho_f_r {
        return false;
    }
    let edge_rhs = rho_f_r.sub(&two_kf_g);
    if BigRat::from_int(4).mul(&r2).mul(&q_f).mul(&h_f) > edge_rhs.mul(&edge_rhs) {
        return false;
    }
    // Interior checks
    let four_r2 = BigRat::from_int(4).mul(&r2);
    for dr in 0..(j - s + 1).saturating_sub(rho_min) {
        let rho = rho_min + dr;
        let rho_r = BigRat::from_int(rho as i128);
        let k_max = (k_f - 1).min((n + rho).saturating_sub(j + 2));
        for dk in 0..k_max {
            let k = dk + 1;
            if k + j + 2 <= n + rho {
                let wh_min = rat_max(
                    BigRat::zero(),
                    wf_lo.sub(&BigRat::from_int((k_f - k) as i128).mul(&w_max)),
                );
                let wh_max = rat_min(BigRat::from_int(k as i128).mul(&w_max), wf_hi.clone());
                if wh_max < wh_min {
                    continue;
                }
                if m_h == 0 {
                    return false;
                }
                let two_k_g = BigRat::from_int((2 * k) as i128).mul(g);
                if two_k_g > rho_r {
                    return false;
                }
                let rhs = rho_r.sub(&two_k_g);
                let rhs_sq = rhs.mul(&rhs);
                let step = wh_max.sub(&wh_min).div(&BigRat::from_int(m_h as i128));
                for p in 0..m_h {
                    let wh_lo = wh_min.add(&BigRat::from_int(p as i128).mul(&step));
                    let wh_hi = if p + 1 == m_h {
                        wh_max.clone()
                    } else {
                        wh_min.add(&BigRat::from_int((p + 1) as i128).mul(&step))
                    };
                    let q_h = q_h_subcell_upper_quartic_rat(m_grid, case_a, k, wf_hi, &wh_lo, &wh_hi);
                    let h_h = inter_lev_upper_rat(j, s, rho, lam, wf_lo, wf_hi, w_hi, &wh_lo, &wh_hi);
                    if four_r2.mul(&q_h).mul(&h_h) > rhs_sq {
                        return false;
                    }
                }
            }
        }
    }
    true
}

fn check_cells_cover_rat(lo: &BigRat, hi: &BigRat, cells: &[ColoopWfCellRat]) -> bool {
    if *hi < *lo {
        return true;
    }
    let mut cur = lo.clone();
    for c in cells {
        if c.wf_lo > cur {
            return false;
        }
        if *hi <= c.wf_hi {
            return true;
        }
        if c.wf_hi > cur {
            cur = c.wf_hi.clone();
        }
    }
    false
}

/// Exact mirror of `ColoopLambdaShift.checkColoopLambdaCaseQ (quarticMetricUpperQ M)`.
pub fn check_coloop_lambda_case_quartic_rat(
    m_grid: usize,
    n: usize,
    j: usize,
    s: usize,
    rho_min: usize,
    m_h: usize,
    g: &BigRat,
    r: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    case_a: bool,
    cells: &[ColoopWfCellRat],
) -> bool {
    let w_max = BigRat::from_i128(1, 2);
    let k_f = n - s;
    let s_wmax = BigRat::from_int(s as i128).mul(&w_max);
    let wf_min = if case_a {
        rat_max(w_max.clone(), w_lo.sub(&s_wmax))
    } else {
        rat_max(BigRat::zero(), w_lo.sub(&s_wmax))
    };
    let wf_max = if case_a {
        rat_min(BigRat::from_int(k_f as i128).mul(&w_max), w_hi.clone())
    } else {
        rat_min(BigRat::from_int(k_f as i128).mul(&w_max), w_hi.sub(&w_max))
    };
    if !check_cells_cover_rat(&wf_min, &wf_max, cells) {
        return false;
    }
    cells.iter().all(|c| {
        check_coloop_lambda_cell_quartic_rat(m_grid, n, j, s, rho_min, m_h, g, r, w_hi, case_a, c)
    })
}

/// Exact mirror of `QuarticColoopBridge.checkRppColoopQuarticLevelQ`.
pub fn check_rpp_coloop_quartic_level_rat(
    n: usize,
    j: usize,
    m_h: usize,
    m_grid: usize,
    r: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    cert: &ColoopQuarticLevelCertRat,
) -> bool {
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let hmg = BigRat::from_i128(1, 2).sub(&g);
    if r.neg || BigRat::from_int(2).mul(&r.mul(r)) > hmg.mul(&hmg) {
        return false;
    }
    if cert.coloop_rows.len() < j.saturating_sub(1) {
        return false;
    }
    if !check_rpp_s0_quartic_rat(n, j, m_h, m_grid, &g, r, w_lo, w_hi) {
        return false;
    }
    for idx in 0..j.saturating_sub(1) {
        let s = idx + 1;
        if !(1 <= s && s < j && j <= n - 2) {
            return false;
        }
        let (ref ca, ref cb) = cert.coloop_rows[idx];
        if !check_coloop_lambda_case_quartic_rat(m_grid, n, j, s, 2, m_h, &g, r, w_lo, w_hi, true, ca) {
            return false;
        }
        if !check_coloop_lambda_case_quartic_rat(m_grid, n, j, s, 2, m_h, &g, r, w_lo, w_hi, false, cb) {
            return false;
        }
    }
    true
}

/// Fast f64 helper for computing the maximal rational `lam in [0, 1]` satisfying `okColoop` on `[wf_lo, wf_hi]`.
fn best_lam_for_cell_rat(
    m_grid: usize,
    g: &BigRat,
    r: &BigRat,
    w_hi: &BigRat,
    case_a: bool,
    wf_lo: &BigRat,
) -> Option<BigRat> {
    if wf_lo.is_zero() {
        // okBasic forces lam = 0 when wfLo = 0
        let w_max = BigRat::from_i128(1, 2);
        let q_max = BigRat::from_int(2);
        let w_cap = if case_a {
            rat_max(BigRat::zero(), rat_min(w_max, w_hi.sub(wf_lo)))
        } else {
            w_max
        };
        let q_cap = if case_a { q_quartic_of_w_up_rat(m_grid, &w_cap) } else { q_max };
        let hmg = BigRat::from_i128(1, 2).sub(g);
        let rhs_col = hmg.mul(&hmg);
        let r2 = r.mul(r);
        let alpha0 = coloop_alpha_rat(&BigRat::zero(), wf_lo, w_hi);
        if r2.mul(&q_cap) <= rhs_col && r2.mul(&q_cap).mul(&BigRat::one().add(&w_cap.mul(&alpha0))) <= rhs_col {
            return Some(BigRat::zero());
        } else {
            return None;
        }
    }
    let w_max = BigRat::from_i128(1, 2);
    let q_max = BigRat::from_int(2);
    let w_cap = if case_a {
        rat_max(BigRat::zero(), rat_min(w_max, w_hi.sub(wf_lo)))
    } else {
        w_max
    };
    let q_cap = if case_a { q_quartic_of_w_up_rat(m_grid, &w_cap) } else { q_max };
    let hmg = BigRat::from_i128(1, 2).sub(g);
    let rhs_col = hmg.mul(&hmg);
    let r2 = r.mul(r);
    if r2.mul(&q_cap) > rhs_col {
        return None;
    }
    if w_cap.is_zero() {
        return Some(BigRat::one());
    }
    let ok_lam = |lam: &BigRat| -> bool {
        let a = coloop_alpha_rat(lam, wf_lo, w_hi);
        r2.mul(&q_cap).mul(&BigRat::one().add(&w_cap.mul(&a))) <= rhs_col
    };
    if ok_lam(&BigRat::one()) {
        return Some(BigRat::one());
    }
    if !ok_lam(&BigRat::zero()) {
        return None;
    }
    // Bisect in f64 for optimal lam* in [0, 1]
    let wfl_f = wf_lo.to_f64();
    let whi_f = w_hi.to_f64();
    let rhs_alpha = ((rhs_col.to_f64() / (r2.to_f64() * q_cap.to_f64())) - 1.0) / w_cap.to_f64();
    let mut lo = 0.0f64;
    let mut hi = 1.0f64;
    for _ in 0..35 {
        let mid = 0.5 * (lo + hi);
        let val = (mid * mid) / wfl_f - ((1.0 - mid) * (1.0 - mid)) / whi_f;
        if val <= rhs_alpha {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    // Prefer compact rationals (small denominator) near lo
    for &den in &[16i128, 32, 64, 256, 1024] {
        let k = (lo * den as f64).floor() as i128;
        if k >= 0 {
            let cand = BigRat::from_i128(k.min(den), den);
            if ok_lam(&cand) {
                // Only accept coarse den if very close to lo
                if den == 1024 || lo - cand.to_f64() <= 0.008 {
                    return Some(cand);
                }
            }
        }
    }
    Some(BigRat::zero())
}

/// Fast f64 pre-check of `checkRppS0QuarticQ` + `checkColoopLambdaCaseQ` to accelerate binary search over `a`.
fn fast_coloop_s0_ok_f64(
    n: usize,
    j: usize,
    m_h: usize,
    m_grid: usize,
    r: f64,
    w_lo: f64,
    w_hi: f64,
) -> bool {
    let g = 1.0 / ((n + 1) as f64);
    let q_sum = |has_k0: bool, k: usize, wh: f64| -> f64 {
        if k == 0 {
            0.0
        } else if has_k0 {
            if k <= 1 {
                2.0
            } else {
                let k1 = (k - 1) as f64;
                2.0 + k1 * q_quartic_of_w_up_f64(m_grid, ((wh - 0.5) / k1).clamp(0.0, 0.5))
            }
        } else {
            let kf = k as f64;
            kf * q_quartic_of_w_up_f64(m_grid, (wh / kf).min(0.5))
        }
    };
    let q_all = q_sum(true, n, w_hi);
    let m_full = (j + 1) as f64 - 2.0 * (n as f64) * g;
    if m_full < 0.0 || 4.0 * r * r * q_all * (j as f64) > m_full * m_full * (1.0 + 1e-12) {
        return false;
    }
    for dr in 0..(j + 1).saturating_sub(2) {
        let rho = 2 + dr;
        let k_max = (n - 1).min((n + rho).saturating_sub(j + 2));
        for dk in 0..k_max {
            let k = dk + 1;
            if k + j + 2 <= n + rho {
                let wg_min = (w_lo - ((n - k) as f64) * 0.5).max(0.0);
                let wg_max = ((k as f64) * 0.5).min(w_hi);
                if wg_max < wg_min {
                    continue;
                }
                let rhs = (rho as f64) - 2.0 * (k as f64) * g;
                if rhs < 0.0 {
                    return false;
                }
                let step = (wg_max - wg_min) / (m_h as f64);
                for p in 0..m_h {
                    let wg_lo = wg_min + (p as f64) * step;
                    let wg_hi = if p + 1 == m_h { wg_max } else { wg_min + ((p + 1) as f64) * step };
                    let q_g = if wg_hi < 0.5 {
                        q_sum(false, k, wg_hi)
                    } else if w_hi - 0.5 < wg_lo {
                        q_sum(true, k, wg_hi)
                    } else {
                        q_sum(true, k, wg_hi).max(q_sum(false, k, wg_hi))
                    };
                    let h_g = ((rho as f64) - wg_lo / w_hi).min(j as f64).max(0.0);
                    if 4.0 * r * r * q_g * h_g > rhs * rhs * (1.0 + 1e-12) {
                        return false;
                    }
                }
            }
        }
    }
    true
}

/// Fast f64 check whether a single `(n, j, s, case_a)` is feasible at radius `r` (pointwise over fine grid).
fn fast_coloop_case_feasible_f64(
    n: usize,
    j: usize,
    s: usize,
    m_h: usize,
    m_grid: usize,
    r: f64,
    w_lo: f64,
    w_hi: f64,
    case_a: bool,
) -> bool {
    let g = 1.0 / ((n + 1) as f64);
    let k_f = n - s;
    let rho_f = j - s + 1;
    let wf_min = if case_a {
        0.5f64.max(w_lo - (s as f64) * 0.5)
    } else {
        0.0f64.max(w_lo - (s as f64) * 0.5)
    };
    let wf_max = if case_a {
        ((k_f as f64) * 0.5).min(w_hi)
    } else {
        ((k_f as f64) * 0.5).min(w_hi - 0.5)
    };
    if wf_max < wf_min {
        return true;
    }
    let rhs_col = (0.5 - g) * (0.5 - g);
    let edge_rhs = (rho_f as f64) - 2.0 * (k_f as f64) * g;
    if edge_rhs < 0.0 {
        return false;
    }
    let q_sum = |has_k0: bool, k: usize, wh: f64| -> f64 {
        if k == 0 {
            0.0
        } else if has_k0 {
            if k <= 1 {
                2.0
            } else {
                let k1 = (k - 1) as f64;
                2.0 + k1 * q_quartic_of_w_up_f64(m_grid, ((wh - 0.5) / k1).clamp(0.0, 0.5))
            }
        } else {
            let kf = k as f64;
            kf * q_quartic_of_w_up_f64(m_grid, (wh / kf).min(0.5))
        }
    };
    // Check 48 uniform + 32 log-spaced sample points near 0 in [wf_min, wf_max] for necessary feasibility
    let steps = 48usize;
    let mut sample_wfs: Vec<f64> = Vec::with_capacity(85);
    for i in 0..=steps {
        sample_wfs.push(wf_min + (wf_max - wf_min) * (i as f64) / (steps as f64));
    }
    if !case_a && wf_min < 0.05 && wf_max > 0.0 {
        let log_lo = wf_min.max(1e-14f64).ln();
        let log_hi = wf_max.min(0.05f64).ln();
        if log_hi > log_lo {
            for i in 0..=32usize {
                let w = (log_lo + (log_hi - log_lo) * (i as f64) / 32.0).exp();
                sample_wfs.push(w.clamp(wf_min, wf_max));
            }
        }
    }
    for wf in sample_wfs {
        let w_cap = if case_a { (w_hi - wf).clamp(0.0, 0.5) } else { 0.5 };
        let q_cap = if case_a { q_quartic_of_w_up_f64(m_grid, w_cap) } else { 2.0 };
        if r * r * q_cap > rhs_col * (1.0 + 1e-12) {
            return false;
        }
        let lam = if wf <= 1e-15 {
            0.0
        } else if w_cap <= 1e-15 {
            1.0
        } else {
            let rhs_a = ((rhs_col / (r * r * q_cap)) - 1.0) / w_cap;
            if 1.0 / wf <= rhs_a {
                1.0
            } else if -1.0 / w_hi > rhs_a {
                return false;
            } else {
                let mut lo = 0.0f64;
                let mut hi = 1.0f64;
                for _ in 0..30 {
                    let mid = 0.5 * (lo + hi);
                    if (mid * mid) / wf - ((1.0 - mid) * (1.0 - mid)) / w_hi <= rhs_a {
                        lo = mid;
                    } else {
                        hi = mid;
                    }
                }
                lo
            }
        };
        let q_f = q_sum(case_a, k_f, wf);
        let oml = 1.0 - lam;
        let h_f = ((j - s) as f64) + oml * oml * (1.0 - wf / w_hi).max(0.0);
        if 4.0 * r * r * q_f * h_f > edge_rhs * edge_rhs * (1.0 + 1e-12) {
            return false;
        }
        // Quick check interior pairs at this point
        for dr in 0..(j - s + 1).saturating_sub(2) {
            let rho = 2 + dr;
            let k_max = (k_f - 1).min((n + rho).saturating_sub(j + 2));
            for dk in 0..k_max {
                let k = dk + 1;
                if k + j + 2 <= n + rho {
                    let wh_min = (wf - ((k_f - k) as f64) * 0.5).max(0.0);
                    let wh_max = ((k as f64) * 0.5).min(wf);
                    if wh_max < wh_min {
                        continue;
                    }
                    let rhs = (rho as f64) - 2.0 * (k as f64) * g;
                    if rhs < 0.0 {
                        return false;
                    }
                    let step = (wh_max - wh_min) / (m_h as f64);
                    for p in 0..m_h {
                        let wh_lo = wh_min + (p as f64) * step;
                        let wh_hi = if p + 1 == m_h { wh_max } else { wh_min + ((p + 1) as f64) * step };
                        let q_h = if !case_a || wh_hi < 0.5 {
                            q_sum(false, k, wh_hi)
                        } else if wf - 0.5 < wh_lo {
                            q_sum(true, k, wh_hi)
                        } else {
                            q_sum(true, k, wh_hi).max(q_sum(false, k, wh_hi))
                        };
                        let oml2 = oml * oml;
                        let omw = (1.0 - wf / w_hi).max(0.0);
                        let frac_hi = if wf > 1e-15 { (wh_hi / wf).min(1.0) } else { 1.0 };
                        let b1 = if wf > 1e-15 {
                            (rho as f64) - (1.0 - oml2) * (wh_lo / wf) - oml2 * (wh_lo / w_hi)
                        } else {
                            rho as f64
                        };
                        let b2 = ((j - s) as f64) + oml2 * frac_hi * omw;
                        let h_h = b1.min(b2).max(0.0);
                        if 4.0 * r * r * q_h * h_h > rhs * rhs * (1.0 + 1e-12) {
                            return false;
                        }
                    }
                }
            }
        }
    }
    true
}

/// Greedy widest-cell exact `BigRat` partitioner for `checkColoopLambdaCaseQ`.
/// Produces minimal compact `ColoopWfCell`s (usually 1 cell for `s < j - 1`, 1..8 cells for `s = j - 1`).
fn build_coloop_case_cells_rat(
    m_grid: usize,
    n: usize,
    j: usize,
    s: usize,
    m_h: usize,
    g: &BigRat,
    r: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    case_a: bool,
    max_cells: usize,
) -> Option<Vec<ColoopWfCellRat>> {
    let w_max = BigRat::from_i128(1, 2);
    let k_f = n - s;
    let s_wmax = BigRat::from_int(s as i128).mul(&w_max);
    let wf_min = if case_a {
        rat_max(w_max.clone(), w_lo.sub(&s_wmax))
    } else {
        rat_max(BigRat::zero(), w_lo.sub(&s_wmax))
    };
    let wf_max = if case_a {
        rat_min(BigRat::from_int(k_f as i128).mul(&w_max), w_hi.clone())
    } else {
        rat_min(BigRat::from_int(k_f as i128).mul(&w_max), w_hi.sub(&w_max))
    };
    if wf_max < wf_min {
        return Some(Vec::new());
    }
    let mut cells: Vec<ColoopWfCellRat> = Vec::new();
    let mut cur = wf_min.clone();
    for _ in 0..max_cells {
        let lam = best_lam_for_cell_rat(m_grid, g, r, w_hi, case_a, &cur)?;
        // First try jumping all the way to wf_max in one cell!
        let full_cell = ColoopWfCellRat {
            wf_lo: cur.clone(),
            wf_hi: wf_max.clone(),
            lam: lam.clone(),
        };
        if check_coloop_lambda_cell_quartic_rat(m_grid, n, j, s, 2, m_h, g, r, w_hi, case_a, &full_cell) {
            cells.push(full_cell);
            return Some(cells);
        }
        // Otherwise binary search the widest passing wf_hi in (cur, wf_max]
        let cur_f = cur.to_f64();
        let max_f = wf_max.to_f64();
        let mut lo_f = cur_f;
        let mut hi_f = max_f;
        let mut best_cell: Option<ColoopWfCellRat> = None;
        // When cur == 0 (Case B, lam = 0 forced), check tiny geometric anchors first in case wf_hi must be < 1/2048
        if cur.is_zero() {
            for &den in &[10_000i128, 100_000, 1_000_000, 100_000_000, 10_000_000_000, 1_000_000_000_000] {
                let cand_hi = BigRat::from_i128(1, den);
                if cand_hi > wf_max {
                    continue;
                }
                let c = ColoopWfCellRat {
                    wf_lo: cur.clone(),
                    wf_hi: cand_hi,
                    lam: lam.clone(),
                };
                if check_coloop_lambda_cell_quartic_rat(m_grid, n, j, s, 2, m_h, g, r, w_hi, case_a, &c) {
                    lo_f = c.wf_hi.to_f64();
                    best_cell = Some(c);
                    break;
                }
            }
        }
        for _ in 0..18 {
            let mid_f = 0.5 * (lo_f + hi_f);
            if mid_f <= cur_f + 1e-12 {
                break;
            }
            // Pick a clean compact rational near mid_f adapted to the current scale
            let span = hi_f - lo_f;
            let scale: i128 = if span > 0.25 {
                16
            } else if span > 0.06 {
                64
            } else if span > 0.015 {
                256
            } else if span > 0.002 {
                2048
            } else if span > 1e-4 {
                100_000
            } else if span > 1e-6 {
                10_000_000
            } else {
                1_000_000_000
            };
            let cand_hi = BigRat::from_i128((mid_f * scale as f64).floor() as i128, scale);
            if cand_hi <= cur || cand_hi > wf_max {
                hi_f = mid_f;
                continue;
            }
            let c = ColoopWfCellRat {
                wf_lo: cur.clone(),
                wf_hi: cand_hi,
                lam: lam.clone(),
            };
            if check_coloop_lambda_cell_quartic_rat(m_grid, n, j, s, 2, m_h, g, r, w_hi, case_a, &c) {
                lo_f = c.wf_hi.to_f64();
                best_cell = Some(c);
            } else {
                hi_f = mid_f;
            }
        }
        let chosen = best_cell?;
        cur = chosen.wf_hi.clone();
        cells.push(chosen);
        if cur >= wf_max {
            return Some(cells);
        }
    }
    None
}

/// Build an exact, verified `ColoopQuarticLevelCertRat` for `(n, j, a)` on `[w_lo, w_hi]`.
pub fn build_coloop_quartic_level_cert(
    n: usize,
    j: usize,
    m_h: usize,
    m_grid: usize,
    a_shift: usize,
    shift_den: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
) -> Option<ColoopQuarticLevelCertRat> {
    let rq = rq_with(n, j, a_shift, shift_den);
    let r = BigRat::from_i128(rq.num, rq.den);
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let hmg = BigRat::from_i128(1, 2).sub(&g);
    if BigRat::from_int(2).mul(&r.mul(&r)) > hmg.mul(&hmg) {
        return None;
    }
    if !check_rpp_s0_quartic_rat(n, j, m_h, m_grid, &g, &r, w_lo, w_hi) {
        return None;
    }
    let mut rows: Vec<(Vec<ColoopWfCellRat>, Vec<ColoopWfCellRat>)> = Vec::with_capacity(j.saturating_sub(1));
    for s in 1..j {
        // Binding s = j - 1 has zero interior pairs so up to 32 cells is still super fast!
        let max_c = if s + 1 == j { 32 } else { 16 };
        let ca = build_coloop_case_cells_rat(m_grid, n, j, s, m_h, &g, &r, w_lo, w_hi, true, max_c)?;
        let cb = build_coloop_case_cells_rat(m_grid, n, j, s, m_h, &g, &r, w_lo, w_hi, false, max_c)?;
        rows.push((ca, cb));
    }
    let cert = ColoopQuarticLevelCertRat {
        j,
        a_shift,
        r_rat: r.clone(),
        coloop_rows: rows,
    };
    if check_rpp_coloop_quartic_level_rat(n, j, m_h, m_grid, &r, w_lo, w_hi, &cert) {
        Some(cert)
    } else {
        None
    }
}

/// Compute maximal certified `a_vec` and `ColoopQuarticLevelCertRat`s for all `j = 1..=max_j` on `[w_lo, w_hi]`.
pub fn compute_slice_coloop_quartic(
    n: usize,
    max_j: usize,
    m_h: usize,
    m_grid: usize,
    w_lo_q: Q128,
    w_hi_q: Q128,
    shift_den: usize,
) -> (Vec<usize>, Vec<ColoopQuarticLevelCertRat>) {
    let w_lo = BigRat::from_i128(w_lo_q.num, w_lo_q.den);
    let w_hi = BigRat::from_i128(w_hi_q.num, w_hi_q.den);
    let wl_f = w_lo.to_f64();
    let wh_f = w_hi.to_f64();
    let g_f = 1.0 / ((n + 1) as f64);
    let r_lim = (0.5 - g_f) / 2.0f64.sqrt();

    let mut avec = vec![0usize; max_j];
    let mut certs: Vec<ColoopQuarticLevelCertRat> = Vec::with_capacity(max_j);

    for j in 1..=max_j {
        // Upper bound on a from 2*r^2 <= (1/2 - g)^2
        let a_cap_r = {
            // r = (Q*j + a) / ((n+1)*(Q*(n+1) - Q*j - a)) <= r_lim
            let c = r_lim * ((n + 1) as f64);
            let u_max = (c / (1.0 + c)) * ((n + 1) as f64);
            let a_f = ((u_max - (j as f64)) * (shift_den as f64)).floor();
            if a_f < 0.0 { 0usize } else { (a_f as usize).min((n - j - 1) * shift_den) }
        };
        // Fast f64 binary search for tight upper bound on feasible a
        let mut lo = 0usize;
        let mut hi = a_cap_r;
        let mut best_f64 = 0usize;
        while lo <= hi {
            let mid = lo + (hi - lo) / 2;
            let rq = rq_with(n, j, mid, shift_den);
            let r_f = (rq.num as f64) / (rq.den as f64);
            let ok = r_f <= r_lim
                && fast_coloop_s0_ok_f64(n, j, m_h, m_grid, r_f, wl_f, wh_f)
                && (1..j).all(|s| {
                    fast_coloop_case_feasible_f64(n, j, s, m_h, m_grid, r_f, wl_f, wh_f, true)
                        && fast_coloop_case_feasible_f64(n, j, s, m_h, m_grid, r_f, wl_f, wh_f, false)
                });
            if ok {
                best_f64 = mid;
                lo = mid + 1;
            } else {
                if mid == 0 {
                    break;
                }
                hi = mid - 1;
            }
        }
        // Exact BigRat certification starting near best_f64 (stepping down if needed)
        let mut chosen_cert: Option<ColoopQuarticLevelCertRat> = None;
        let mut cur_a = best_f64;
        for _ in 0..64 {
            if let Some(c) = build_coloop_quartic_level_cert(n, j, m_h, m_grid, cur_a, shift_den, &w_lo, &w_hi) {
                chosen_cert = Some(c);
                break;
            }
            if cur_a == 0 {
                break;
            }
            cur_a -= 1;
        }
        if chosen_cert.is_none() {
            // Fallback exact binary search on [0, cur_a]
            let mut elo = 0usize;
            let mut ehi = cur_a;
            while elo <= ehi {
                let mid = elo + (ehi - elo) / 2;
                if let Some(c) = build_coloop_quartic_level_cert(n, j, m_h, m_grid, mid, shift_den, &w_lo, &w_hi) {
                    chosen_cert = Some(c);
                    elo = mid + 1;
                } else {
                    if mid == 0 {
                        break;
                    }
                    ehi = mid - 1;
                }
            }
        }
        let cert = chosen_cert.unwrap_or_else(|| {
            panic!(
                "Coloop quartic R++ failed even at a=0 for n={}, j={}, W=[{}/{}, {}/{}]",
                n, j, w_lo_q.num, w_lo_q.den, w_hi_q.num, w_hi_q.den
            )
        });
        avec[j - 1] = cert.a_shift;
        certs.push(cert);
    }
    (avec, certs)
}

fn fmt_bigrat_lean_rpp(q: &BigRat) -> String {
    let s = if q.neg { "-" } else { "" };
    if q.den == BigUint::one() {
        format!("({}{} : ℚ)", s, q.num)
    } else {
        format!("({}{} : ℚ) / {}", s, q.num, q.den)
    }
}

fn fmt_coloop_cells_lean(cells: &[ColoopWfCellRat]) -> String {
    let items: Vec<String> = cells
        .iter()
        .map(|c| {
            format!(
                "⟨{}, {}, {}⟩",
                fmt_bigrat_lean_rpp(&c.wf_lo),
                fmt_bigrat_lean_rpp(&c.wf_hi),
                fmt_bigrat_lean_rpp(&c.lam)
            )
        })
        .collect();
    format!("[{}]", items.join(", "))
}

/// Emit `section RppColoopQuarticSlices ... end RppColoopQuarticSlices` targeting
/// `QuarticColoopBridge.checkRppColoopQuarticLevelQ`.
pub fn emit_rpp_coloop_quartic_slices_section(
    n: usize,
    m_h: usize,
    m_grid: usize,
    slices: &[(Q128, Q128, Vec<ColoopQuarticLevelCertRat>)],
) -> String {
    let mut out = Vec::new();
    out.push(format!(
        "/-! ## §2b  Pure-Kernel `Coloop λ-Shift R++` Level Certificates (`checkRppColoopQuarticLevelQ`, `M_H = {}, M = {}`) -/",
        m_h, m_grid
    ));
    out.push(String::new());
    out.push("section RppColoopQuarticSlices".to_string());
    out.push(String::new());
    for (sidx, (w_lo, w_hi, certs)) in slices.iter().enumerate() {
        let wl_lit = rat_lit(*w_lo);
        let wh_lit = rat_lit(*w_hi);
        for cert in certs {
            let cname = format!("coloopCert_{}_s{}_j{}", n, sidx, cert.j);
            let tname = format!("rppColoopQuartic_{}_s{}_j{}_ok", n, sidx, cert.j);
            let r_lit = fmt_bigrat_lean_rpp(&cert.r_rat);
            let rows_s: Vec<String> = cert
                .coloop_rows
                .iter()
                .map(|(ca, cb)| format!("({}, {})", fmt_coloop_cells_lean(ca), fmt_coloop_cells_lean(cb)))
                .collect();
            out.push(format!("def {} : ColoopQuarticLevelCert :=", cname));
            out.push(format!("  ⟨[{}]⟩", rows_s.join(", ")));
            out.push("set_option maxRecDepth 400000 in".to_string());
            out.push("set_option maxHeartbeats 1600000 in".to_string());
            out.push(format!("theorem {} :", tname));
            out.push(format!(
                "    checkRppColoopQuarticLevelQ {} {} {} {} ({}) ({}) ({}) {} = true := by",
                n, cert.j, m_h, m_grid, r_lit, wl_lit, wh_lit, cname
            ));
            out.push("  decide +kernel".to_string());
            out.push(String::new());
        }
    }
    out.push("end RppColoopQuarticSlices".to_string());
    out.push(String::new());
    out.join("\n")
}
"""


# ==============================================================================
# 5. Rust Stage-2 `Lagrange-(C, E')` + W17 Quartic Solver & Lean Emitter
# ==============================================================================


def build_staged_w17_quartic_patch(
    genum_by_n: Dict[int, List[Tuple[int, int, int]]],
    cone_v3_by_n: Dict[int, List[Tuple[int, int, int]]],
    calc_by_n: Dict[int, List[Tuple[str, bool, int, int, int, int, int, int, str]]],
    cushion_by_n: Dict[int, float],
    m_h: int,
    m_grid: int,
    shift_den: int,
    max_rank: int,
) -> str:
    """Build Rust patch appended to `staged_lin.rs` for Wave D4 Pure-Kernel Certification (`k = 18, 19`)."""
    genum_arms = []
    for n, entries in sorted(genum_by_n.items()):
        ent_s = ", ".join(f"({r}, {a}, {mg})" for (r, a, mg) in entries)
        genum_arms.append(f"        {n} => vec![{ent_s}],")
    genum_match_rs = "\n".join(genum_arms)

    cone_arms = []
    for n, entries in sorted(cone_v3_by_n.items()):
        ent_s = ", ".join(f"({r}, {a}, {mg})" for (r, a, mg) in entries)
        cone_arms.append(f"        {n} => vec![{ent_s}],")
    cone_match_rs = "\n".join(cone_arms)

    calc_arms = []
    for n, rows in sorted(calc_by_n.items()):
        items = []
        for (tag, is_pos, bn, bd, cbn, cbd, cin, cid, lcert) in rows:
            ip = "true" if is_pos else "false"
            lcert_esc = lcert.replace("\\", "\\\\").replace('"', '\\"')
            items.append(
                f'            ("{tag}", {ip}, {bn}u64, {bd}u64, {cbn}u64, {cbd}u64, {cin}u64, {cid}u64, "{lcert_esc}"),'
            )
        calc_arms.append(f"        {n} => vec![\n" + "\n".join(items) + "\n        ],")
    calc_match_rs = "\n".join(calc_arms)

    cushion_arms = "\n".join(f"        {n} => {c}," for n, c in sorted(cushion_by_n.items()))
    ranks_vec = ", ".join(str(r) for r in range(5, max_rank + 1))

    return f"""
// ==============================================================================
// Campaign D Wave D4 Pure-Kernel Certification (`k = 18, 19`, `n = 17, 18`):
// `QuarticColoopBridge` + `QuarticSharpCore` + `ColoopLambdaShift` +
// `RelationCapsSpecConeV3` + `GenumCapsW15R6`
// ==============================================================================

fn w17_genum_caps_entries(n: usize) -> Vec<(usize, usize, usize)> {{
    match n {{
{genum_match_rs}
        _ => Vec::new(),
    }}
}}

fn w17_cone_v3_entries(n: usize) -> Vec<(usize, usize, usize)> {{
    match n {{
{cone_match_rs}
        _ => Vec::new(),
    }}
}}

fn w17_calc_table(n: usize) -> Vec<(&'static str, bool, u64, u64, u64, u64, u64, u64, &'static str)> {{
    match n {{
{calc_match_rs}
        _ => panic!("w17_calc_table: unsupported n={{}}", n),
    }}
}}

fn w17_cushion_for_n(n: usize) -> f64 {{
    match n {{
{cushion_arms}
        _ => 0.024,
    }}
}}

fn w17_subset_dmax_table(n: usize) -> Vec<u64> {{
    // Matches `QuarticSharpCore.subsetDmaxTable` bit-for-bit!
    match n {{
        17 | 18 => vec![1, 1, 2, 4, 8, 24, 80],
        _ => panic!("w17_subset_dmax_table: unsupported n={{}}", n),
    }}
}}

fn w17_pmin_lists_for_n(n: usize) -> Vec<(String, u64)> {{
    match n {{
        17 => vec![
            ("p_gt_18".into(), 19),
            ("p_ge_163".into(), 163),
            ("p_ge_211".into(), 211),
            ("p_ge_257".into(), 257),
        ],
        18 => vec![
            ("p_gt_19".into(), 23),
            ("p_ge_211".into(), 211),
            ("p_ge_331".into(), 331),
        ],
        _ => panic!("w17_pmin_lists_for_n: unsupported n={{}}", n),
    }}
}}

fn w17_ranks_for_n(_n: usize) -> Vec<usize> {{
    vec![{ranks_vec}]
}}

fn w17_max_j_for_n(n: usize) -> usize {{
    n - 4
}}

fn build_cell_specs_w17(
    ranks: &[usize],
    n: usize,
    h_map: &BTreeMap<usize, BigRat>,
    cone_v3_caps: &BTreeMap<(usize, usize), usize>,
    gmap: &BTreeMap<(usize, usize), usize>,
) -> Vec<CellSpec> {{
    let mut out = Vec::new();
    for &r in ranks {{
        let h_r = h_map[&r].clone();
        for a_supp in (r + 1)..=n {{
            let mut dc = *cone_v3_caps
                .get(&(r, a_supp))
                .unwrap_or_else(|| panic!("Missing scCapConeV3_{{}} entry for ({{}}, {{}})", n, r, a_supp));
            if let Some(&gcap) = gmap.get(&(r, a_supp)) {{
                if gcap == 0 {{
                    continue;
                }}
                dc = dc.min(gcap);
            }}
            if dc == 0 {{
                continue;
            }}
            out.push(CellSpec {{
                r,
                a_supp,
                d_cell: dc,
                h_r: h_r.clone(),
                last_f_floor: BigRat::zero(),
            }});
        }}
    }}
    out
}}

// --- Exact `BigRat` Mirrors of `QuarticSharpCore` Stage-2 `Lagrange-(C, E')` & `th2QuarticW` ---

fn q_prod_nok0_cap_w_quartic_rat(m_grid: usize, w_hi: &BigRat, s: usize) -> BigRat {{
    if s == 0 {{
        return BigRat::one();
    }}
    let w_max = BigRat::from_i128(1, 2);
    let diff = w_hi.sub(&w_max);
    let w_avg = if !diff.is_pos() {{
        BigRat::zero()
    }} else {{
        let raw = diff.div(&BigRat::from_int(s as i128));
        if raw > w_max {{ w_max }} else {{ raw }}
    }};
    crate::rpp_w::q_quartic_of_w_up_rat(m_grid, &w_avg).pow(s as u32)
}}

fn q_prod_cap_w_quartic_rat(m_grid: usize, w_hi: &BigRat, r: usize) -> BigRat {{
    if r == 0 {{
        BigRat::one()
    }} else if r == 1 {{
        BigRat::from_int(2)
    }} else {{
        BigRat::from_int(2).mul(&q_prod_nok0_cap_w_quartic_rat(m_grid, w_hi, r - 1))
    }}
}}

fn th2_quartic_w_rat(m_grid: usize, j: usize, w_hi: &BigRat, f_j: &BigRat) -> BigRat {{
    q_prod_cap_w_quartic_rat(m_grid, w_hi, j).mul(&f_j.div(&BigRat::from_int(j as i128)).pow(j as u32))
}}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
struct LagrangeMinCertRat {{
    mu: BigRat,
    t_l: BigRat,
    t_r: BigRat,
    k_exp: u32,
    bound: BigRat,
}}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
struct LagrangeMoutCertRat {{
    mu: BigRat,
    t_l: BigRat,
    t_r: BigRat,
    k_exp: u32,
    bound: BigRat,
}}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
struct ExpEndpointCertRat {{
    k_lo: u32,
    k_hi: u32,
    bound: BigRat,
}}

#[derive(Clone, Debug)]
struct Stage2LagrangeSplitCertRat {{
    min_c: LagrangeMinCertRat,
    mout_c: LagrangeMoutCertRat,
    end_c: ExpEndpointCertRat,
    min_e: LagrangeMinCertRat,
    mout_e: LagrangeMoutCertRat,
    end_e: ExpEndpointCertRat,
}}

#[derive(Clone, Debug)]
struct Stage2LagrangeDmaxRowRat {{
    j: usize,
    k: usize,
    r: usize,
    d_max: u64,
    f_j: BigRat,
    lag_bound: BigRat,
    is_sharp: bool,
    split_certs: Vec<Stage2LagrangeSplitCertRat>,
    lam_hi: BigRat,
    u_cert: (u32, u32, BigRat),
}}

#[derive(Clone, Debug)]
struct Stage2LagrangePddRowRat {{
    j: usize,
    k: usize,
    r: usize,
    f_j: BigRat,
    g_p: u64,
    m_c: u32,
    k_c: u32,
    c_c: u64,
    d_c: u64,
    lag_bound: BigRat,
    is_sharp: bool,
    split_certs: Vec<Stage2LagrangeSplitCertRat>,
    lam_hi: BigRat,
    u_cert: (u32, u32, BigRat),
}}

#[derive(Clone, Debug)]
struct Stage2RhoT3wDmaxRowRat {{
    j: usize,
    k: usize,
    a: usize,
    d_max: u64,
    f_j: BigRat,
}}

#[derive(Clone, Debug)]
struct Stage2RhoT3wPddRowRat {{
    j: usize,
    k: usize,
    a: usize,
    f_j: BigRat,
    g_p: u64,
    m_c: u32,
    k_c: u32,
    c_c: u64,
    d_c: u64,
}}

#[derive(Clone, Debug)]
struct Stage2PddBucketRat {{
    g_lo: u64,
    g_hi: u64,
    b_lo: BigRat,
    lo_pdd: Option<(u32, u32, u64, u64)>,
    row: Stage2LagrangeDmaxRowRat,
}}

#[derive(Clone, Debug)]
struct Stage2LagrangePddLadderRowRat {{
    j: usize,
    k: usize,
    r: usize,
    f_j: BigRat,
    g_top: u64,
    top_pdd: Option<(u32, u32, u64, u64)>,
    buckets: Vec<Stage2PddBucketRat>,
}}

#[inline]
fn taylor_exp_lo_step_rat(y: &BigRat) -> BigRat {{
    let y2 = y.mul(y);
    let y3 = y2.mul(y);
    let y4 = y2.mul(&y2);
    BigRat::one()
        .add(y)
        .add(&y2.div(&BigRat::from_int(2)))
        .add(&y3.div(&BigRat::from_int(6)))
        .add(&y4.div(&BigRat::from_int(24)))
}}

#[inline]
fn taylor_exp_lo_rat(k_steps: u32, x: &BigRat) -> BigRat {{
    let y = x.div(&BigRat::from_int(k_steps as i128));
    taylor_exp_lo_step_rat(&y).pow(k_steps)
}}

#[inline]
fn taylor_exp_neg_lo_step_rat(y: &BigRat) -> BigRat {{
    let y2 = y.mul(y);
    let y3 = y2.mul(y);
    let y4 = y2.mul(&y2);
    let y5 = y4.mul(y);
    BigRat::one()
        .sub(y)
        .add(&y2.div(&BigRat::from_int(2)))
        .sub(&y3.div(&BigRat::from_int(6)))
        .add(&y4.div(&BigRat::from_int(24)))
        .sub(&y5.div(&BigRat::from_int(120)))
}}

#[inline]
fn rpp_w_quartic_tq_rat(t: &BigRat) -> BigRat {{
    t.pow(8).div(&BigRat::one().add(t))
}}

#[inline]
fn hi_quartic_q_rat(t: &BigRat) -> BigRat {{
    let one_t = BigRat::one().add(t);
    t.pow(8)
        .mul(&BigRat::from_int(8).add(&BigRat::from_int(7).mul(t)))
        .div(&one_t.mul(&one_t))
}}

#[inline]
fn h_out_quartic_q_rat(t: &BigRat) -> BigRat {{
    t.pow(8)
        .mul(&BigRat::from_int(8).add(&BigRat::from_int(7).mul(t)))
        .div(&BigRat::one().add(t))
}}

/// Round a positive BigRat UP to a compact rational (~5 significant digits) so Lean `ℚ` stays tiny!
fn compact_rat_ceil(x: &BigRat) -> BigRat {{
    assert!(x.is_pos());
    let xf = x.to_f64();
    if xf.is_finite() && xf > 1e-250 && xf < 1e250 {{
        let exp10 = xf.log10().floor() as i32;
        let target_dec = 4 - exp10;
        let cand = if target_dec >= 0 {{
            let scale = BigUint::from_u64(10).pow(target_dec as u32);
            let num_s = x.num.mul(&scale);
            let (mut q, rem) = num_s.div_rem(&x.den);
            if !rem.is_zero() {{
                q.add_u64_assign(1);
            }}
            BigRat::from_big(false, q, scale)
        }} else {{
            let step = BigUint::from_u64(10).pow((-target_dec) as u32);
            let den_s = x.den.mul(&step);
            let (mut q, rem) = x.num.div_rem(&den_s);
            if !rem.is_zero() {{
                q.add_u64_assign(1);
            }}
            BigRat::from_big(false, q.mul(&step), BigUint::one())
        }};
        if cand >= *x && cand.is_pos() {{
            return cand;
        }}
    }}
    // Fallback using power-of-2 bit scaling (works even for tiny/huge values < 1e-250)
    let nb = x.num.bits() as i32;
    let db = x.den.bits() as i32;
    let shift = 20 - (nb - db);
    if shift >= 0 {{
        let scale = BigUint::one().shl(shift as usize);
        let (mut q, rem) = x.num.mul(&scale).div_rem(&x.den);
        if !rem.is_zero() {{
            q.add_u64_assign(1);
        }}
        BigRat::from_big(false, q, scale)
    }} else {{
        let step = BigUint::one().shl((-shift) as usize);
        let (mut q, rem) = x.num.div_rem(&x.den.mul(&step));
        if !rem.is_zero() {{
            q.add_u64_assign(1);
        }}
        BigRat::from_big(false, q.mul(&step), BigUint::one())
    }}
}}

fn check_lagrange_min_cert_rat(c: &LagrangeMinCertRat) -> bool {{
    if c.mu.neg || c.k_exp == 0 || !c.bound.is_pos() {{
        return false;
    }}
    if !c.t_l.is_pos() || c.t_l > c.t_r || c.t_r > BigRat::one() {{
        return false;
    }}
    let eight = BigRat::from_int(8);
    if c.mu.mul(&hi_quartic_q_rat(&c.t_l)) > eight {{
        return false;
    }}
    if c.t_r != BigRat::one() && c.mu.mul(&hi_quartic_q_rat(&c.t_r)) < eight {{
        return false;
    }}
    let tay = taylor_exp_lo_rat(c.k_exp, &c.mu.mul(&rpp_w_quartic_tq_rat(&c.t_l)));
    c.t_r.pow(8) <= c.bound.mul(&tay)
}}

fn check_lagrange_mout_cert_rat(n: usize, c: &LagrangeMoutCertRat) -> bool {{
    if n < 8 || c.mu.neg || c.k_exp == 0 || !c.bound.is_pos() {{
        return false;
    }}
    if !c.t_l.is_pos() || c.t_l > c.t_r || c.t_r > BigRat::one() {{
        return false;
    }}
    let eight = BigRat::from_int(8);
    let nm8 = BigRat::from_int((n - 8) as i128);
    if nm8.mul(&c.t_l).add(&c.mu.mul(&h_out_quartic_q_rat(&c.t_l))) > eight {{
        return false;
    }}
    if c.t_r != BigRat::one() && nm8.mul(&c.t_r).add(&c.mu.mul(&h_out_quartic_q_rat(&c.t_r))) < eight {{
        return false;
    }}
    let tay = taylor_exp_lo_rat(c.k_exp, &c.mu.mul(&rpp_w_quartic_tq_rat(&c.t_l)));
    c.t_r.pow(8) <= c.bound.mul(&BigRat::one().add(&c.t_l).pow(n as u32)).mul(&tay)
}}

fn check_exp_div_pow_rat(k_exp: u32, m: usize, x: &BigRat, w: &BigRat, cap: &BigRat) -> bool {{
    if k_exp == 0 || !w.is_pos() || !cap.is_pos() {{
        return false;
    }}
    let wm = w.pow(m as u32);
    if !x.is_pos() {{
        let neg_x = BigRat::zero().sub(x);
        BigRat::one() <= cap.mul(&wm).mul(&taylor_exp_lo_rat(k_exp, &neg_x))
    }} else {{
        let step = taylor_exp_neg_lo_step_rat(&x.div(&BigRat::from_int(k_exp as i128)));
        step.is_pos() && BigRat::one() <= cap.mul(&wm).mul(&step.pow(k_exp))
    }}
}}

fn check_exp_endpoint_cert_rat(
    m: usize,
    mu: &BigRat,
    alpha: &BigRat,
    beta: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    c: &ExpEndpointCertRat,
) -> bool {{
    let x_lo = mu.mul(&alpha.mul(w_lo).sub(beta));
    let x_hi = mu.mul(&alpha.mul(w_hi).sub(beta));
    check_exp_div_pow_rat(c.k_lo, m, &x_lo, w_lo, &c.bound)
        && check_exp_div_pow_rat(c.k_hi, m, &x_hi, w_hi, &c.bound)
}}

struct Stage2VerifyCache {{
    ok_min: std::collections::HashSet<LagrangeMinCertRat>,
    ok_mout: std::collections::HashSet<LagrangeMoutCertRat>,
    ok_end: std::collections::HashSet<(usize, BigRat, BigRat, BigRat, ExpEndpointCertRat)>,
}}

impl Stage2VerifyCache {{
    fn new() -> Self {{
        Stage2VerifyCache {{
            ok_min: std::collections::HashSet::new(),
            ok_mout: std::collections::HashSet::new(),
            ok_end: std::collections::HashSet::new(),
        }}
    }}

    fn check_min(&mut self, c: &LagrangeMinCertRat) -> bool {{
        if self.ok_min.contains(c) {{
            return true;
        }}
        if check_lagrange_min_cert_rat(c) {{
            self.ok_min.insert(c.clone());
            true
        }} else {{
            false
        }}
    }}

    fn check_mout(&mut self, n: usize, c: &LagrangeMoutCertRat) -> bool {{
        if self.ok_mout.contains(c) {{
            return true;
        }}
        if check_lagrange_mout_cert_rat(n, c) {{
            self.ok_mout.insert(c.clone());
            true
        }} else {{
            false
        }}
    }}

    fn check_end(
        &mut self,
        m: usize,
        mu: &BigRat,
        alpha: &BigRat,
        beta: &BigRat,
        w_lo: &BigRat,
        w_hi: &BigRat,
        c: &ExpEndpointCertRat,
    ) -> bool {{
        let key = (m, mu.clone(), alpha.clone(), beta.clone(), c.clone());
        if self.ok_end.contains(&key) {{
            return true;
        }}
        if check_exp_endpoint_cert_rat(m, mu, alpha, beta, w_lo, w_hi, c) {{
            self.ok_end.insert(key);
            true
        }} else {{
            false
        }}
    }}
}}

fn check_stage2_lagrange_split_cert_rat(
    vc: &mut Stage2VerifyCache,
    n: usize,
    k: usize,
    r_c: usize,
    r_e: usize,
    is_sharp: bool,
    w_lo: &BigRat,
    w_hi: &BigRat,
    rho_hi: &BigRat,
    bound: &BigRat,
    cert: &Stage2LagrangeSplitCertRat,
) -> bool {{
    if k > n || !w_lo.is_pos() || *w_lo > *w_hi {{
        return false;
    }}
    if cert.min_c.mu != cert.mout_c.mu || cert.min_e.mu != cert.mout_e.mu {{
        return false;
    }}
    if is_sharp && *rho_hi >= BigRat::one().div(&BigRat::from_int(2).mul(w_hi)) {{
        return false;
    }}
    let e = n - k;
    let c_part = cert
        .end_c
        .bound
        .mul(&cert.min_c.bound.pow(r_c as u32))
        .mul(&cert.mout_c.bound.pow((k - r_c) as u32));
    let e_part = if is_sharp {{
        let b_in = if r_e >= 1 {{
            cert.end_e
                .bound
                .mul(&cert.min_e.bound.pow((r_e - 1) as u32))
                .mul(&cert.mout_e.bound.pow((e - r_e) as u32))
        }} else {{
            BigRat::zero()
        }};
        let b_out = if r_e <= e - 1 {{
            BigRat::from_i128(1, 2)
                .pow(n as u32)
                .mul(&cert.end_e.bound)
                .mul(&cert.min_e.bound.pow(r_e as u32))
                .mul(&cert.mout_e.bound.pow((e - 1 - r_e) as u32))
        }} else {{
            BigRat::zero()
        }};
        if b_in >= b_out {{ b_in }} else {{ b_out }}
    }} else {{
        cert.end_e
            .bound
            .mul(&cert.min_e.bound.pow(r_e as u32))
            .mul(&cert.mout_e.bound.pow((e - r_e) as u32))
    }};
    if c_part.mul(&e_part) > *bound {{
        return false;
    }}
    let beta_e = if is_sharp {{ BigRat::from_i128(1, 2) }} else {{ BigRat::zero() }};
    vc.check_min(&cert.min_c)
        && vc.check_mout(n, &cert.mout_c)
        && vc.check_end(k, &cert.min_c.mu, rho_hi, &BigRat::zero(), w_lo, w_hi, &cert.end_c)
        && vc.check_min(&cert.min_e)
        && vc.check_mout(n, &cert.mout_e)
        && vc.check_end(e, &cert.min_e.mu, &BigRat::one(), &beta_e, w_lo, w_hi, &cert.end_e)
}}

fn check_stage2_lagrange_splits_rat(
    vc: &mut Stage2VerifyCache,
    n: usize,
    k: usize,
    r: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    rho_hi: &BigRat,
    is_sharp: bool,
    bound: &BigRat,
    split_certs: &[Stage2LagrangeSplitCertRat],
) -> bool {{
    let r_c_min = r.saturating_sub(n - k);
    let r_c_max = r.min(k);
    if !(k <= n && r <= n && r_c_min <= r_c_max) {{
        return false;
    }}
    let count = r_c_max + 1 - r_c_min;
    if split_certs.len() < count {{
        return false;
    }}
    for idx in 0..count {{
        let r_c = r_c_min + idx;
        let r_e = r - r_c;
        if !check_stage2_lagrange_split_cert_rat(
            vc, n, k, r_c, r_e, is_sharp, w_lo, w_hi, rho_hi, bound, &split_certs[idx],
        ) {{
            return false;
        }}
    }}
    true
}}

fn verify_stage2_lagrange_dmax_row_rat(
    vc: &mut Stage2VerifyCache,
    n: usize,
    m_grid: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    b_tgt: &BigRat,
    row: &Stage2LagrangeDmaxRowRat,
) -> bool {{
    let th2 = th2_quartic_w_rat(m_grid, row.j, w_hi, &row.f_j);
    let dm = BigRat::from_int(row.d_max as i128);
    let rho_hi = dm.mul(&dm).mul(&th2);
    let x_u = row.lag_bound.mul(&row.lam_hi.pow(n as u32));
    if th2.neg || !row.lag_bound.is_pos() || !row.lam_hi.is_pos() {{
        return false;
    }}
    check_stage2_lagrange_splits_rat(
        vc, n, row.k, row.r, w_lo, w_hi, &rho_hi, row.is_sharp, &row.lag_bound, &row.split_certs,
    ) && check_rat_log_cert(1, &x_u, b_tgt, &row.u_cert)
}}

fn verify_stage2_lagrange_pdd_row_rat(
    vc: &mut Stage2VerifyCache,
    n: usize,
    m_grid: usize,
    n_q: &BigUint,
    facs: &[(u64, u32)],
    w_lo: &BigRat,
    w_hi: &BigRat,
    b0: &BigRat,
    b_tgt: &BigRat,
    row: &Stage2LagrangePddRowRat,
) -> bool {{
    if !(row.k >= 2 && row.g_p >= 2 && row.d_c > 0) {{
        return false;
    }}
    let th2 = th2_quartic_w_rat(m_grid, row.j, w_hi, &row.f_j);
    let gm1 = BigRat::from_int((row.g_p - 1) as i128);
    let rho_hi = gm1.mul(&gm1).mul(&th2);
    let x_u = row.lag_bound.mul(&row.lam_hi.pow(n as u32));
    let pdd_n = BigUint::from_u64(row.g_p)
        .pow((row.k - 1) as u32)
        .mul(n_q)
        .mul(&pdd_bonus_list(facs, row.k as u32));
    if pdd_n.is_zero() || th2.neg || !row.lag_bound.is_pos() || !row.lam_hi.is_pos() {{
        return false;
    }}
    let lhs_b0 = b0.add(&BigRat::from_i128((row.k_c as i128) * (row.c_c as i128), row.d_c as i128));
    if lhs_b0 > BigRat::from_int(row.m_c as i128) {{
        return false;
    }}
    let lhs_pow = BigUint::from_u64(EH_NUM_RED)
        .pow(row.m_c)
        .mul(&BigUint::from_u64(row.d_c).pow(row.k_c));
    let rhs_pow = pdd_n
        .mul(&BigUint::from_u64(EH_DEN_RED).pow(row.m_c))
        .mul(&BigUint::from_u64(row.c_c + row.d_c).pow(row.k_c));
    if !(lhs_pow < rhs_pow) {{
        return false;
    }}
    check_stage2_lagrange_splits_rat(
        vc, n, row.k, row.r, w_lo, w_hi, &rho_hi, row.is_sharp, &row.lag_bound, &row.split_certs,
    ) && check_rat_log_cert(1, &x_u, b_tgt, &row.u_cert)
}}

// --- Float Evaluator & Exact Synthesizer for Stage-2 `Lagrange-(C, E')` ---

#[inline]
fn log_min_quartic_f64(mu: f64) -> f64 {{
    if mu <= 32.0 / 15.0 {{
        return -0.5 * mu;
    }}
    let mut lo = (0.5 / mu).powf(0.125).min(0.5) * 0.25;
    let mut hi = 1.0f64;
    for _ in 0..55 {{
        let mid = 0.5 * (lo + hi);
        let v = mu * mid.powi(8) * (8.0 + 7.0 * mid) / ((1.0 + mid) * (1.0 + mid));
        if v <= 8.0 {{
            lo = mid;
        }} else {{
            hi = mid;
        }}
    }}
    let t = 0.5 * (lo + hi);
    8.0 * t.ln() - mu * t.powi(8) / (1.0 + t)
}}

#[inline]
fn log_mout_quartic_f64(n: usize, mu: f64) -> f64 {{
    let nm8 = (n - 8) as f64;
    let mut lo = if mu > 1.0 {{ (0.5 / mu).powf(0.125).min(0.5) * 0.25 }} else {{ 1e-6f64 }};
    let mut hi = 1.0f64;
    for _ in 0..55 {{
        let mid = 0.5 * (lo + hi);
        let v = nm8 * mid + mu * mid.powi(8) * (8.0 + 7.0 * mid) / (1.0 + mid);
        if v <= 8.0 {{
            lo = mid;
        }} else {{
            hi = mid;
        }}
    }}
    let t = 0.5 * (lo + hi);
    8.0 * t.ln() - (n as f64) * (1.0 + t).ln() - mu * t.powi(8) / (1.0 + t)
}}

/// Precomputed log-spaced `mu` table `(mu, log M_in(mu), log M_out(n, mu))` for O(1) Stage-2 Lagrange evaluation.
struct Stage2MuGrid {{
    mus: Vec<f64>,
    lmi: Vec<f64>,
    lmo: Vec<f64>,
}}

impl Stage2MuGrid {{
    fn new(n: usize) -> Self {{
        let mut mus = Vec::with_capacity(360);
        mus.push(0.0);
        let mut m = 0.05f64;
        while m <= 1e45 {{
            mus.push(m);
            m *= 1.35;
        }}
        let lmi: Vec<f64> = mus.iter().map(|&mu| log_min_quartic_f64(mu)).collect();
        let lmo: Vec<f64> = mus.iter().map(|&mu| log_mout_quartic_f64(n, mu)).collect();
        Stage2MuGrid {{ mus, lmi, lmo }}
    }}

    #[inline]
    fn min_c(&self, k: usize, r_c: usize, w_lo: f64, w_hi: f64, log_wlo: f64, log_whi: f64, rho_hi: f64) -> (f64, f64) {{
        let kf = k as f64;
        let rcf = r_c as f64;
        let kmrf = (k - r_c) as f64;
        let c_lo = rho_hi * w_lo;
        let c_hi = rho_hi * w_hi;
        let b_lo = -kf * log_wlo;
        let b_hi = -kf * log_whi;
        // O(1) index jump: optimal mu is near k / (rho_hi * w_hi); check index 0 + window around mu_est!
        let n_m = self.mus.len();
        let mu_est = if c_hi > 1e-300 {{ (kf / c_hi).clamp(0.05, 1e45) }} else {{ 1e45 }};
        let idx_c = ((mu_est / 0.05).ln() / 1.35f64.ln()).round().max(1.0) as usize;
        let lo_i = idx_c.saturating_sub(14).max(1);
        let hi_i = (idx_c + 14).min(n_m - 1);
        let mut best_v = b_lo.max(b_hi) + rcf * self.lmi[0] + kmrf * self.lmo[0];
        let mut best_mu = 0.0f64;
        for i in lo_i..=hi_i {{
            let mu = self.mus[i];
            let end_c = (mu * c_lo + b_lo).max(mu * c_hi + b_hi);
            let v = end_c + rcf * self.lmi[i] + kmrf * self.lmo[i];
            if v < best_v {{
                best_v = v;
                best_mu = mu;
            }}
        }}
        (best_mu, best_v)
    }}

    #[inline]
    fn min_e(&self, n: usize, e: usize, r_e: usize, w_lo: f64, w_hi: f64, log_wlo: f64, log_whi: f64, is_sharp: bool) -> (f64, f64) {{
        let ef = e as f64;
        let beta = if is_sharp {{ 0.5 }} else {{ 0.0 }};
        let c_lo = w_lo - beta;
        let c_hi = w_hi - beta;
        let b_lo = -ef * log_wlo;
        let b_hi = -ef * log_whi;
        let n_ln2 = (n as f64) * 2.0f64.ln();
        // O(1) index jump: optimal mu_e is <= ~40 / max(c_hi, 1e-6)
        let n_m = self.mus.len();
        let mu_hi = (40.0 / c_hi.max(1e-6)).clamp(1.0, 1e12);
        let hi_i = (((mu_hi / 0.05).ln() / 1.35f64.ln()).ceil() as usize + 6).min(n_m - 1);
        let mut best_v = f64::INFINITY;
        let mut best_mu = 0.0f64;
        for i in 0..=hi_i {{
            let mu = self.mus[i];
            let end_e = (mu * c_lo + b_lo).max(mu * c_hi + b_hi);
            let lmi = self.lmi[i];
            let lmo = self.lmo[i];
            let v = if is_sharp {{
                let b_in = if r_e >= 1 {{
                    end_e + ((r_e - 1) as f64) * lmi + ((e - r_e) as f64) * lmo
                }} else {{
                    -1e18
                }};
                let b_out = if r_e <= e - 1 {{
                    -n_ln2 + end_e + (r_e as f64) * lmi + ((e - 1 - r_e) as f64) * lmo
                }} else {{
                    -1e18
                }};
                b_in.max(b_out)
            }} else {{
                end_e + (r_e as f64) * lmi + ((e - r_e) as f64) * lmo
            }};
            if v < best_v {{
                best_v = v;
                best_mu = mu;
            }}
        }}
        (best_mu, best_v)
    }}
}}

/// Fast float upper bound on `log(lagBound)` across all `(r_C, r_E)` splits using `Stage2MuGrid`.
fn stage2_lagrange_log_bound_grid(
    mu_grid: &Stage2MuGrid,
    n: usize,
    k: usize,
    r: usize,
    w_lo: f64,
    w_hi: f64,
    rho_hi: f64,
    is_sharp: bool,
) -> f64 {{
    let e = n - k;
    let r_c_min = r.saturating_sub(e);
    let r_c_max = r.min(k);
    let mut worst = -1e18f64;
    let log_wlo = w_lo.ln();
    let log_whi = w_hi.ln();
    for r_c in r_c_min..=r_c_max {{
        let r_e = r - r_c;
        let (_, vc) = mu_grid.min_c(k, r_c, w_lo, w_hi, log_wlo, log_whi, rho_hi);
        let (_, ve) = mu_grid.min_e(n, e, r_e, w_lo, w_hi, log_wlo, log_whi, is_sharp);
        if vc + ve > worst {{
            worst = vc + ve;
        }}
    }}
    worst
}}

fn round_mu_compact(mu_f: f64) -> BigRat {{
    if !mu_f.is_finite() || mu_f <= 1e-6 {{
        return BigRat::zero();
    }}
    if mu_f >= 1e6 {{
        let exp10 = mu_f.log10().floor() as i32;
        let shift = (exp10 - 3).max(0) as u32;
        let mant = (mu_f / 10.0f64.powi(shift as i32)).round().max(1.0) as u64;
        let num = BigUint::from_u64(mant).mul(&BigUint::from_u64(10).pow(shift));
        return BigRat::from_big(false, num, BigUint::one());
    }}
    let scale: i128 = if mu_f >= 100.0 {{
        1
    }} else if mu_f >= 10.0 {{
        10
    }} else if mu_f >= 1.0 {{
        100
    }} else {{
        1000
    }};
    let k = (mu_f * scale as f64).round() as i128;
    BigRat::from_i128(k.max(0), scale)
}}

fn build_lagrange_min_cert_rat(mu: &BigRat) -> LagrangeMinCertRat {{
    if mu.is_zero() {{
        let c = LagrangeMinCertRat {{
            mu: BigRat::zero(),
            t_l: BigRat::one(),
            t_r: BigRat::one(),
            k_exp: 1,
            bound: BigRat::one(),
        }};
        assert!(check_lagrange_min_cert_rat(&c));
        return c;
    }}
    let eight = BigRat::from_int(8);
    let (t_l, t_r) = if mu.mul(&hi_quartic_q_rat(&BigRat::one())) <= eight {{
        (BigRat::one(), BigRat::one())
    }} else {{
        let mu_f = mu.to_f64();
        let mut lo = (0.5 / mu_f).powf(0.125).min(0.5) * 0.25;
        let mut hi = 1.0f64;
        for _ in 0..55 {{
            let mid = 0.5 * (lo + hi);
            let v = mu_f * mid.powi(8) * (8.0 + 7.0 * mid) / ((1.0 + mid) * (1.0 + mid));
            if v <= 8.0 {{
                lo = mid;
            }} else {{
                hi = mid;
            }}
        }}
        let t_star = 0.5 * (lo + hi);
        let p10 = ((-t_star.log10()).ceil() as i32 + 3).max(3) as u32;
        let den_bu = BigUint::from_u64(10).pow(p10);
        let den_f = 10.0f64.powi(p10 as i32);
        let mut kl = ((lo * den_f).floor() as u64).max(1);
        let mut tl = BigRat::from_big(false, BigUint::from_u64(kl), den_bu.clone());
        while mu.mul(&hi_quartic_q_rat(&tl)) > eight {{
            if kl > 1 {{
                kl -= 1;
                tl = BigRat::from_big(false, BigUint::from_u64(kl), den_bu.clone());
            }} else {{
                tl = tl.div(&BigRat::from_int(2));
            }}
        }}
        let mut kr = ((hi * den_f).ceil() as u64).max(kl);
        let mut tr = BigRat::from_big(false, BigUint::from_u64(kr), den_bu.clone());
        if tr > BigRat::one() {{
            tr = BigRat::one();
        }}
        while tr < BigRat::one() && mu.mul(&hi_quartic_q_rat(&tr)) < eight {{
            kr += 1;
            tr = BigRat::from_big(false, BigUint::from_u64(kr), den_bu.clone());
            if tr > BigRat::one() {{
                tr = BigRat::one();
            }}
        }}
        (tl, tr)
    }};
    let arg = mu.mul(&rpp_w_quartic_tq_rat(&t_l));
    let k_exp = ((arg.to_f64() * 1.25).ceil() as u32).max(1);
    let tay = taylor_exp_lo_rat(k_exp, &arg);
    let raw = t_r.pow(8).div(&tay);
    let bound = compact_rat_ceil(&raw);
    let c = LagrangeMinCertRat {{
        mu: mu.clone(),
        t_l,
        t_r,
        k_exp,
        bound,
    }};
    assert!(check_lagrange_min_cert_rat(&c));
    c
}}

fn build_lagrange_mout_cert_rat(n: usize, mu: &BigRat) -> LagrangeMoutCertRat {{
    let eight = BigRat::from_int(8);
    let nm8 = BigRat::from_int((n - 8) as i128);
    let mu_f = mu.to_f64();
    let nm8_f = (n - 8) as f64;
    let mut lo = if mu_f > 1.0 {{ (0.5 / mu_f).powf(0.125).min(0.5) * 0.25 }} else {{ 1e-6f64 }};
    let mut hi = 1.0f64;
    for _ in 0..55 {{
        let mid = 0.5 * (lo + hi);
        let v = nm8_f * mid + mu_f * mid.powi(8) * (8.0 + 7.0 * mid) / (1.0 + mid);
        if v <= 8.0 {{
            lo = mid;
        }} else {{
            hi = mid;
        }}
    }}
    let t_star = 0.5 * (lo + hi);
    let p10 = ((-t_star.log10()).ceil() as i32 + 3).max(3) as u32;
    let den_bu = BigUint::from_u64(10).pow(p10);
    let den_f = 10.0f64.powi(p10 as i32);
    let mut kl = ((lo * den_f).floor() as u64).max(1);
    let mut tl = BigRat::from_big(false, BigUint::from_u64(kl), den_bu.clone());
    while nm8.mul(&tl).add(&mu.mul(&h_out_quartic_q_rat(&tl))) > eight {{
        if kl > 1 {{
            kl -= 1;
            tl = BigRat::from_big(false, BigUint::from_u64(kl), den_bu.clone());
        }} else {{
            tl = tl.div(&BigRat::from_int(2));
        }}
    }}
    let mut kr = ((hi * den_f).ceil() as u64).max(kl);
    let mut tr = BigRat::from_big(false, BigUint::from_u64(kr), den_bu.clone());
    if tr > BigRat::one() {{
        tr = BigRat::one();
    }}
    while tr < BigRat::one() && nm8.mul(&tr).add(&mu.mul(&h_out_quartic_q_rat(&tr))) < eight {{
        kr += 1;
        tr = BigRat::from_big(false, BigUint::from_u64(kr), den_bu.clone());
        if tr > BigRat::one() {{
            tr = BigRat::one();
        }}
    }}
    let arg = mu.mul(&rpp_w_quartic_tq_rat(&tl));
    let k_exp = if arg.is_zero() {{
        1
    }} else {{
        ((arg.to_f64() * 1.25).ceil() as u32).max(1)
    }};
    let tay = taylor_exp_lo_rat(k_exp, &arg);
    let raw = tr.pow(8).div(&BigRat::one().add(&tl).pow(n as u32).mul(&tay));
    let bound = compact_rat_ceil(&raw);
    let c = LagrangeMoutCertRat {{
        mu: mu.clone(),
        t_l: tl,
        t_r: tr,
        k_exp,
        bound,
    }};
    assert!(check_lagrange_mout_cert_rat(n, &c));
    c
}}

fn build_exp_endpoint_cert_rat(
    m: usize,
    mu: &BigRat,
    alpha: &BigRat,
    beta: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
) -> ExpEndpointCertRat {{
    let one_end = |w: &BigRat| -> (u32, BigRat) {{
        let x = mu.mul(&alpha.mul(w).sub(beta));
        let wm = w.pow(m as u32);
        if !x.is_pos() {{
            let nx = BigRat::zero().sub(&x);
            let k_e = if nx.is_zero() {{ 1 }} else {{ ((nx.to_f64() * 1.25).ceil() as u32).max(1) }};
            let tay = taylor_exp_lo_rat(k_e, &nx);
            (k_e, BigRat::one().div(&wm.mul(&tay)))
        }} else {{
            let mut k_e = ((x.to_f64() * 0.95).ceil() as u32).max(2);
            loop {{
                let step = taylor_exp_neg_lo_step_rat(&x.div(&BigRat::from_int(k_e as i128)));
                if step.is_pos() {{
                    return (k_e, BigRat::one().div(&wm.mul(&step.pow(k_e))));
                }}
                k_e = (k_e * 3) / 2 + 1;
            }}
        }}
    }};
    let (k_lo, r_lo) = one_end(w_lo);
    let (k_hi, r_hi) = one_end(w_hi);
    let raw = if r_lo >= r_hi {{ r_lo }} else {{ r_hi }};
    let bound = compact_rat_ceil(&raw);
    let c = ExpEndpointCertRat {{ k_lo, k_hi, bound }};
    assert!(check_exp_endpoint_cert_rat(m, mu, alpha, beta, w_lo, w_hi, &c));
    c
}}

struct LagrangeCertCache {{
    min_c: HashMap<BigRat, LagrangeMinCertRat>,
    mout_c: HashMap<BigRat, LagrangeMoutCertRat>,
    end_e: HashMap<(usize, BigRat, bool), ExpEndpointCertRat>,
    end_c: HashMap<(usize, BigRat, BigRat), ExpEndpointCertRat>,
}}

impl LagrangeCertCache {{
    fn new() -> Self {{
        LagrangeCertCache {{
            min_c: HashMap::new(),
            mout_c: HashMap::new(),
            end_e: HashMap::new(),
            end_c: HashMap::new(),
        }}
    }}

    fn get_min(&mut self, mu: &BigRat) -> LagrangeMinCertRat {{
        if let Some(v) = self.min_c.get(mu) {{
            return v.clone();
        }}
        let v = build_lagrange_min_cert_rat(mu);
        self.min_c.insert(mu.clone(), v.clone());
        v
    }}

    fn get_mout(&mut self, n: usize, mu: &BigRat) -> LagrangeMoutCertRat {{
        if let Some(v) = self.mout_c.get(mu) {{
            return v.clone();
        }}
        let v = build_lagrange_mout_cert_rat(n, mu);
        self.mout_c.insert(mu.clone(), v.clone());
        v
    }}

    fn get_end_e(
        &mut self,
        e: usize,
        mu: &BigRat,
        is_sharp: bool,
        w_lo: &BigRat,
        w_hi: &BigRat,
    ) -> ExpEndpointCertRat {{
        let key = (e, mu.clone(), is_sharp);
        if let Some(v) = self.end_e.get(&key) {{
            return v.clone();
        }}
        let beta_e_q = if is_sharp {{ BigRat::from_i128(1, 2) }} else {{ BigRat::zero() }};
        let v = build_exp_endpoint_cert_rat(e, mu, &BigRat::one(), &beta_e_q, w_lo, w_hi);
        self.end_e.insert(key, v.clone());
        v
    }}

    fn get_end_c(
        &mut self,
        k: usize,
        mu: &BigRat,
        rho_hi: &BigRat,
        w_lo: &BigRat,
        w_hi: &BigRat,
    ) -> ExpEndpointCertRat {{
        let key = (k, mu.clone(), rho_hi.clone());
        if let Some(v) = self.end_c.get(&key) {{
            return v.clone();
        }}
        let v = build_exp_endpoint_cert_rat(k, mu, rho_hi, &BigRat::zero(), w_lo, w_hi);
        self.end_c.insert(key, v.clone());
        v
    }}
}}

/// Build verified `Stage2LagrangeSplitCertRat` list + compact `lag_bound` across all `(r_C, r_E)` splits.
fn build_stage2_lagrange_splits_rat(
    cache: &mut LagrangeCertCache,
    mu_grid: &Stage2MuGrid,
    n: usize,
    k: usize,
    r: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    rho_hi: &BigRat,
    is_sharp: bool,
) -> (BigRat, Vec<Stage2LagrangeSplitCertRat>) {{
    let e = n - k;
    let r_c_min = r.saturating_sub(e);
    let r_c_max = r.min(k);
    let wl_f = w_lo.to_f64();
    let wh_f = w_hi.to_f64();
    let log_wlo = wl_f.ln();
    let log_whi = wh_f.ln();
    let rho_f = rho_hi.to_f64();

    let mut certs = Vec::with_capacity(r_c_max + 1 - r_c_min);
    let mut max_prod = BigRat::zero();

    for r_c in r_c_min..=r_c_max {{
        let r_e = r - r_c;
        let (mu_c_f, _) = mu_grid.min_c(k, r_c, wl_f, wh_f, log_wlo, log_whi, rho_f);
        let (mu_e_f, _) = mu_grid.min_e(n, e, r_e, wl_f, wh_f, log_wlo, log_whi, is_sharp);
        let mu_c = round_mu_compact(mu_c_f);
        let mu_e = round_mu_compact(mu_e_f);

        let min_c = cache.get_min(&mu_c);
        let mout_c = cache.get_mout(n, &mu_c);
        let end_c = cache.get_end_c(k, &mu_c, rho_hi, w_lo, w_hi);
        let min_e = cache.get_min(&mu_e);
        let mout_e = cache.get_mout(n, &mu_e);
        let end_e = cache.get_end_e(e, &mu_e, is_sharp, w_lo, w_hi);

        let c_part = end_c
            .bound
            .mul(&min_c.bound.pow(r_c as u32))
            .mul(&mout_c.bound.pow((k - r_c) as u32));
        let e_part = if is_sharp {{
            let b_in = if r_e >= 1 {{
                end_e
                    .bound
                    .mul(&min_e.bound.pow((r_e - 1) as u32))
                    .mul(&mout_e.bound.pow((e - r_e) as u32))
            }} else {{
                BigRat::zero()
            }};
            let b_out = if r_e <= e - 1 {{
                BigRat::from_i128(1, 2)
                    .pow(n as u32)
                    .mul(&end_e.bound)
                    .mul(&min_e.bound.pow(r_e as u32))
                    .mul(&mout_e.bound.pow((e - 1 - r_e) as u32))
            }} else {{
                BigRat::zero()
            }};
            if b_in >= b_out {{ b_in }} else {{ b_out }}
        }} else {{
            end_e
                .bound
                .mul(&min_e.bound.pow(r_e as u32))
                .mul(&mout_e.bound.pow((e - r_e) as u32))
        }};
        let prod = c_part.mul(&e_part);
        if prod > max_prod {{
            max_prod = prod;
        }}
        certs.push(Stage2LagrangeSplitCertRat {{
            min_c,
            mout_c,
            end_c,
            min_e,
            mout_e,
            end_e,
        }});
    }}
    let lag_bound = compact_rat_ceil(&max_prod);
    (lag_bound, certs)
}}

fn build_rat_log_cert_fast(x_u: &BigRat, b_tgt: &BigRat) -> Option<(BigRat, (u32, u32, BigRat))> {{
    let (b1, c1) = build_rat_log_cert_big(1, x_u, 10, 128);
    if b1 <= *b_tgt {{
        return Some((b1, c1));
    }}
    let (b2, c2) = build_rat_log_cert_big(1, x_u, 22, 2048);
    if b2 <= *b_tgt {{
        return Some((b2, c2));
    }}
    None
}}

fn try_build_stage2_dmax_row_quartic(
    cache: &mut LagrangeCertCache,
    mu_grid: &Stage2MuGrid,
    n: usize,
    j: usize,
    k: usize,
    r: usize,
    a: usize,
    shift_den: usize,
    d_max: u64,
    m_grid: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    lam_hi: &BigRat,
    b_tgt: &BigRat,
) -> Option<Stage2LagrangeDmaxRowRat> {{
    let f_j = compact_rat_ceil(&q_to_big(flag_fdelta_q_with(n, j, a, shift_den)));
    let th2 = th2_quartic_w_rat(m_grid, j, w_hi, &f_j);
    let dm = BigRat::from_int(d_max as i128);
    let rho_hi = dm.mul(&dm).mul(&th2);
    let sharp_thresh = BigRat::one().div(&BigRat::from_int(2).mul(w_hi));
    let is_sharp = rho_hi < sharp_thresh;
    // Quick float check first
    let log_lag_f = stage2_lagrange_log_bound_grid(mu_grid, n, k, r, w_lo.to_f64(), w_hi.to_f64(), rho_hi.to_f64(), is_sharp);
    let approx_b = 0.5 * (log_lag_f + (n as f64) * lam_hi.log_abs_f64());
    if approx_b >= b_tgt.to_f64() - 0.02 {{
        return None;
    }}
    let (lag_bound, split_certs) = build_stage2_lagrange_splits_rat(cache, mu_grid, n, k, r, w_lo, w_hi, &rho_hi, is_sharp);
    let x_u = lag_bound.mul(&lam_hi.pow(n as u32));
    if 0.5 * x_u.log_abs_f64() >= b_tgt.to_f64() {{
        return None;
    }}
    let (_, u_cert) = build_rat_log_cert_fast(&x_u, b_tgt)?;
    let row = Stage2LagrangeDmaxRowRat {{
        j,
        k,
        r,
        d_max,
        f_j,
        lag_bound,
        is_sharp,
        split_certs,
        lam_hi: lam_hi.clone(),
        u_cert,
    }};
    Some(row)
}}

fn verify_pdd_log_cert_rat(
    n_q: &BigUint,
    facs: &[(u64, u32)],
    k: usize,
    g_val: u64,
    b_thresh: &BigRat,
    cert: (u32, u32, u64, u64),
) -> bool {{
    let (m_c, k_c, c_c, d_c) = cert;
    if !(k >= 2 && g_val >= 1 && d_c > 0) {{
        return false;
    }}
    let pdd_n = BigUint::from_u64(g_val)
        .pow((k - 1) as u32)
        .mul(n_q)
        .mul(&pdd_bonus_list(facs, k as u32));
    if pdd_n.is_zero() {{
        return false;
    }}
    let lhs_b = b_thresh.add(&BigRat::from_i128((k_c as i128) * (c_c as i128), d_c as i128));
    if lhs_b > BigRat::from_int(m_c as i128) {{
        return false;
    }}
    let lhs_pow = BigUint::from_u64(EH_NUM_RED)
        .pow(m_c)
        .mul(&BigUint::from_u64(d_c).pow(k_c));
    let rhs_pow = pdd_n
        .mul(&BigUint::from_u64(EH_DEN_RED).pow(m_c))
        .mul(&BigUint::from_u64(c_c + d_c).pow(k_c));
    lhs_pow < rhs_pow
}}

fn check_stage2_rho_t3w_dmax_rat(
    n: usize,
    j: usize,
    k: usize,
    a: usize,
    shift_den: usize,
    m_grid: usize,
    d_max: u64,
    w_hi: &BigRat,
    f_j: &BigRat,
) -> bool {{
    if !(1 <= j && 2 <= k && k < n && d_max >= 1) {{
        return false;
    }}
    let num = shift_den * j + a;
    if num + 2 * shift_den >= shift_den * (n + 1) {{
        return false;
    }}
    let den = shift_den * (n + 1) - num;
    let th2 = th2_quartic_w_rat(m_grid, j, w_hi, f_j);
    let dm = BigRat::from_int(d_max as i128);
    let half = BigRat::from_i128(1, 2);
    let w_raw = dm.mul(&dm).mul(&th2).mul(w_hi);
    let w_c = if w_raw <= half {{ w_raw }} else {{ half }};
    if w_c.neg {{
        return false;
    }}
    let q_c = crate::rpp_w::q_quartic_of_w_up_rat(m_grid, &w_c);
    let num_r = BigRat::from_int(num as i128);
    let kp1_r = BigRat::from_int((k + 1) as i128);
    let nmk_r = BigRat::from_int((n - k) as i128);
    let den_r = BigRat::from_int(den as i128);
    q_c.mul(&num_r.mul(&num_r)).mul(&kp1_r.mul(&kp1_r)) <= nmk_r.mul(&nmk_r).mul(&den_r.mul(&den_r))
}}

fn verify_stage2_rho_t3w_pdd_row_rat(
    n: usize,
    m_grid: usize,
    shift_den: usize,
    n_q: &BigUint,
    facs: &[(u64, u32)],
    w_hi: &BigRat,
    b0: &BigRat,
    row: &Stage2RhoT3wPddRowRat,
) -> bool {{
    if row.g_p < 2 {{
        return false;
    }}
    verify_pdd_log_cert_rat(n_q, facs, row.k, row.g_p, b0, (row.m_c, row.k_c, row.c_c, row.d_c))
        && check_stage2_rho_t3w_dmax_rat(
            n, row.j, row.k, row.a, shift_den, m_grid, row.g_p - 1, w_hi, &row.f_j,
        )
}}

fn verify_stage2_lagrange_pdd_ladder_row_rat(
    vc: &mut Stage2VerifyCache,
    n: usize,
    m_grid: usize,
    dmax_tab: &[u64],
    n_q: &BigUint,
    facs: &[(u64, u32)],
    w_lo: &BigRat,
    w_hi: &BigRat,
    b0: &BigRat,
    b_tgt: &BigRat,
    row: &Stage2LagrangePddLadderRowRat,
) -> bool {{
    if row.buckets.is_empty() || row.g_top < 2 {{
        return false;
    }}
    let e = n - row.k;
    match row.top_pdd {{
        None => {{
            if !(e < dmax_tab.len() && row.g_top == dmax_tab[e] + 1) {{
                return false;
            }}
        }}
        Some(tc) => {{
            if !verify_pdd_log_cert_rat(n_q, facs, row.k, row.g_top, b0, tc) {{
                return false;
            }}
        }}
    }}
    let mut expected_g: u64 = 1;
    for bkt in &row.buckets {{
        if bkt.g_lo != expected_g || bkt.g_hi <= bkt.g_lo {{
            return false;
        }}
        match bkt.lo_pdd {{
            None => {{
                if !(bkt.g_lo == 1 && bkt.b_lo <= *b_tgt) {{
                    return false;
                }}
            }}
            Some(lc) => {{
                if !verify_pdd_log_cert_rat(n_q, facs, row.k, bkt.g_lo, &bkt.b_lo, lc) {{
                    return false;
                }}
            }}
        }}
        if bkt.row.d_max != bkt.g_hi - 1 || bkt.row.j != row.j || bkt.row.k != row.k || bkt.row.r != row.r {{
            return false;
        }}
        if !verify_stage2_lagrange_dmax_row_rat(vc, n, m_grid, w_lo, w_hi, &bkt.b_lo, &bkt.row) {{
            return false;
        }}
        expected_g = bkt.g_hi;
    }}
    expected_g == row.g_top
}}

fn build_pdd_log_cert_big(
    b_thresh: &BigRat,
    n_eff: &BigUint,
    k: usize,
    g_val: u64,
) -> Option<(u32, u32, u64, u64)> {{
    let mut m_pd_bu = b_thresh.floor_nonneg();
    if BigRat::from_big(false, m_pd_bu.clone(), BigUint::one()) < *b_thresh {{
        m_pd_bu.add_u64_assign(1);
    }}
    let m_c = m_pd_bu.to_u64().unwrap() as u32;
    let m_c_rat = BigRat::from_int(m_c as i128);
    let pdd_n = BigUint::from_u64(g_val).pow((k - 1) as u32).mul(n_eff);
    let eh_num_m = BigUint::from_u64(EH_NUM_RED).pow(m_c);
    let eh_den_m = BigUint::from_u64(EH_DEN_RED).pow(m_c);
    let rhs_base = pdd_n.mul(&eh_den_m);
    if m_c_rat == *b_thresh {{
        return if eh_num_m < rhs_base {{ Some((m_c, 0u32, 0u64, 1u64)) }} else {{ None }};
    }}
    let m_minus_b = m_c_rat.sub(b_thresh);
    for &k_c in &[1u32, 4, 16, 64, 256, 1024] {{
        let tgt = m_minus_b.div(&BigRat::from_int(k_c as i128));
        let t_den = tgt.den.to_u64().unwrap_or(1);
        let mut dens = vec![100u64, 1000, 10000];
        if !dens.contains(&t_den) && t_den <= 100_000 {{
            dens.push(t_den);
        }}
        if k_c <= 64 {{
            dens.push(100_000);
        }}
        for d_c in dens {{
            let Some(c_c) = tgt.num.mul_u64(d_c).div_rem(&tgt.den).0.to_u64() else {{
                continue;
            }};
            let lhs = eh_num_m.mul(&BigUint::from_u64(d_c).pow(k_c));
            let rhs = rhs_base.mul(&BigUint::from_u64(c_c + d_c).pow(k_c));
            if lhs < rhs {{
                return Some((m_c, k_c, c_c, d_c));
            }}
        }}
    }}
    None
}}

fn try_build_stage2_rho_t3w_pdd_row(
    n: usize,
    j: usize,
    k: usize,
    a: usize,
    shift_den: usize,
    m_grid: usize,
    w_hi: &BigRat,
    b0_rat: &BigRat,
    n_q: &BigUint,
    facs: &[(u64, u32)],
) -> Option<Stage2RhoT3wPddRowRat> {{
    let f_j = compact_rat_ceil(&q_to_big(flag_fdelta_q_with(n, j, a, shift_den)));
    let n_eff = n_q.mul(&pdd_bonus_list(facs, k as u32));
    let log_neff = n_eff.log_f64();
    let b0_f = b0_rat.to_f64();
    let g_min_f = ((b0_f + 0.04 - log_neff) / ((k - 1) as f64)).exp();
    if !g_min_f.is_finite() || g_min_f > 1e15 {{
        return None;
    }}
    let g_p_base = (g_min_f.ceil() as u64).max(2);
    for bump in 0..=4u64 {{
        let g_p = g_p_base + bump;
        if !check_stage2_rho_t3w_dmax_rat(n, j, k, a, shift_den, m_grid, g_p - 1, w_hi, &f_j) {{
            return None;
        }}
        if let Some((mc, kc, cc, dc)) = build_pdd_log_cert_big(b0_rat, &n_eff, k, g_p) {{
            let row = Stage2RhoT3wPddRowRat {{
                j, k, a, f_j, g_p, m_c: mc, k_c: kc, c_c: cc, d_c: dc,
            }};
            assert!(verify_stage2_rho_t3w_pdd_row_rat(n, m_grid, shift_den, n_q, facs, w_hi, b0_rat, &row));
            return Some(row);
        }}
    }}
    None
}}

fn try_build_stage2_pdd_row_quartic(
    cache: &mut LagrangeCertCache,
    mu_grid: &Stage2MuGrid,
    n: usize,
    j: usize,
    k: usize,
    r: usize,
    a: usize,
    shift_den: usize,
    m_grid: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    lam_hi: &BigRat,
    b0_rat: &BigRat,
    b_tgt: &BigRat,
    n_q: &BigUint,
    facs: &[(u64, u32)],
) -> Option<Stage2LagrangePddRowRat> {{
    let f_j = compact_rat_ceil(&q_to_big(flag_fdelta_q_with(n, j, a, shift_den)));
    let th2 = th2_quartic_w_rat(m_grid, j, w_hi, &f_j);
    let sharp_thresh = BigRat::one().div(&BigRat::from_int(2).mul(w_hi));
    let n_eff = n_q.mul(&pdd_bonus_list(facs, k as u32));
    let log_neff = n_eff.log_f64();
    let b0_f = b0_rat.to_f64();
    let g_min_f = ((b0_f + 0.04 - log_neff) / ((k - 1) as f64)).exp();
    if !g_min_f.is_finite() || g_min_f > 1e15 {{
        return None;
    }}
    let g_p_base = (g_min_f.ceil() as u64).max(2);
    for bump in 0..=4u64 {{
        let g_p = g_p_base + bump;
        let gm1 = BigRat::from_int((g_p - 1) as i128);
        let rho_hi = gm1.mul(&gm1).mul(&th2);
        let is_sharp = rho_hi < sharp_thresh;
        let log_lag_f = stage2_lagrange_log_bound_grid(mu_grid, n, k, r, w_lo.to_f64(), w_hi.to_f64(), rho_hi.to_f64(), is_sharp);
        if 0.5 * (log_lag_f + (n as f64) * lam_hi.log_abs_f64()) >= b_tgt.to_f64() - 0.01 {{
            return None;
        }}
        let Some((mc, kc, cc, dc)) = build_pdd_log_cert_big(b0_rat, &n_eff, k, g_p) else {{
            continue;
        }};
        let (lag_bound, split_certs) = build_stage2_lagrange_splits_rat(cache, mu_grid, n, k, r, w_lo, w_hi, &rho_hi, is_sharp);
        let x_u = lag_bound.mul(&lam_hi.pow(n as u32));
        if 0.5 * x_u.log_abs_f64() >= b_tgt.to_f64() {{
            continue;
        }}
        let Some((_, u_cert)) = build_rat_log_cert_fast(&x_u, b_tgt) else {{
            continue;
        }};
        let row = Stage2LagrangePddRowRat {{
            j, k, r, f_j, g_p, m_c: mc, k_c: kc, c_c: cc, d_c: dc,
            lag_bound, is_sharp, split_certs, lam_hi: lam_hi.clone(), u_cert,
        }};
        return Some(row);
    }}
    None
}}

fn build_stage2_pdd_ladder_row_quartic(
    cache: &mut LagrangeCertCache,
    mu_grid: &Stage2MuGrid,
    n: usize,
    j: usize,
    k: usize,
    r: usize,
    a: usize,
    shift_den: usize,
    m_grid: usize,
    dmax_tab: &[u64],
    w_lo: &BigRat,
    w_hi: &BigRat,
    lam_hi: &BigRat,
    b0_rat: &BigRat,
    b_tgt: &BigRat,
    n_q: &BigUint,
    facs: &[(u64, u32)],
) -> Stage2LagrangePddLadderRowRat {{
    let f_j = compact_rat_ceil(&q_to_big(flag_fdelta_q_with(n, j, a, shift_den)));
    let th2 = th2_quartic_w_rat(m_grid, j, w_hi, &f_j);
    let th2_f = th2.to_f64();
    let wl_f = w_lo.to_f64();
    let wh_f = w_hi.to_f64();
    let sharp_thresh_f = 0.5 / wh_f;
    let ll = lam_hi.log_abs_f64();
    let n_eff = n_q.mul(&pdd_bonus_list(facs, k as u32));
    let log_neff = n_eff.log_f64();
    let b0_f = b0_rat.to_f64();
    let e = n - k;

    // Choose `g_top`: min(PDD Gp, dmax_tab[e] + 1)
    let g_min_f = ((b0_f + 0.04 - log_neff) / ((k - 1) as f64)).exp();
    let g_p_opt = if g_min_f.is_finite() && g_min_f <= 1e15 {{
        let g_base = (g_min_f.ceil() as u64).max(2);
        let mut found_gp = None;
        for bump in 0..=6u64 {{
            let gp = g_base + bump;
            if let Some(cert) = build_pdd_log_cert_big(b0_rat, &n_eff, k, gp) {{
                found_gp = Some((gp, cert));
                break;
            }}
        }}
        found_gp
    }} else {{
        None
    }};
    let (g_top, top_pdd) = match (e < dmax_tab.len(), g_p_opt) {{
        (true, Some((gp, cert))) if gp < dmax_tab[e] + 1 => (gp, Some(cert)),
        (true, _) => ((dmax_tab[e] + 1).max(2), None),
        (false, Some((gp, cert))) => (gp, Some(cert)),
        (false, None) => panic!("build_stage2_pdd_ladder_row_quartic: no valid g_top at n={{}} j={{}} k={{}} r={{}}", n, j, k, r),
    }};

    // Build greedy exact buckets covering [1, g_top)
    let mut buckets: Vec<Stage2PddBucketRat> = Vec::new();
    let mut g_cur: u64 = 1;
    for _bkt in 0..16 {{
        let (b_lo_rat, lo_pdd) = if g_cur == 1 {{
            // Can use either `b_tgt` (lo_pdd = None) or `log_neff - 0.02` if larger!
            let b_neff_f = log_neff - 0.03;
            if b_neff_f > b_tgt.to_f64() + 0.02 {{
                let cand_b = BigRat::from_i128((b_neff_f * 1000.0).floor() as i128, 1000);
                if let Some(lc) = build_pdd_log_cert_big(&cand_b, &n_eff, k, 1) {{
                    (cand_b, Some(lc))
                }} else {{
                    (b_tgt.clone(), None)
                }}
            }} else {{
                (b_tgt.clone(), None)
            }}
        }} else {{
            let b_avail_f = log_neff + ((k - 1) as f64) * (g_cur as f64).ln() - 0.03;
            if b_avail_f <= b_tgt.to_f64() {{
                (b_tgt.clone(), None)
            }} else {{
                let mut chosen = None;
                for sub_milli in &[30i128, 80, 150, 300] {{
                    let cand_b = BigRat::from_i128(((log_neff + ((k - 1) as f64) * (g_cur as f64).ln()) * 1000.0).floor() as i128 - *sub_milli, 1000);
                    if let Some(lc) = build_pdd_log_cert_big(&cand_b, &n_eff, k, g_cur) {{
                        chosen = Some((cand_b, Some(lc)));
                        break;
                    }}
                }}
                chosen.unwrap_or_else(|| (b_tgt.clone(), None))
            }}
        }};
        // First try jumping all the way to g_top!
        if let Some(drow) = try_build_stage2_dmax_row_quartic(
            cache, mu_grid, n, j, k, r, a, shift_den, g_top - 1, m_grid, w_lo, w_hi, lam_hi, &b_lo_rat,
        ) {{
            buckets.push(Stage2PddBucketRat {{
                g_lo: g_cur, g_hi: g_top, b_lo: b_lo_rat, lo_pdd, row: drow,
            }});
            return Stage2LagrangePddLadderRowRat {{ j, k, r, f_j, g_top, top_pdd, buckets }};
        }}
        // Otherwise find largest g_next in (g_cur, g_top) that closes against b_lo_rat (float search then exact verify)
        let b_lo_f = b_lo_rat.to_f64();
        let mut lo_l = (g_cur as f64).ln();
        let mut hi_l = (g_top as f64).ln();
        for _ in 0..16 {{
            let mid_l = 0.5 * (lo_l + hi_l);
            let mid_g = (mid_l.exp().floor() as u64).clamp(g_cur, g_top);
            if mid_g <= g_cur {{
                lo_l = mid_l;
                continue;
            }}
            let rho_m = ((mid_g - 1) as f64).powi(2) * th2_f;
            let llag = stage2_lagrange_log_bound_grid(mu_grid, n, k, r, wl_f, wh_f, rho_m, rho_m < sharp_thresh_f * 0.999);
            if 0.5 * (llag + (n as f64) * ll) < b_lo_f - 0.08 {{
                lo_l = mid_l;
            }} else {{
                hi_l = mid_l;
            }}
        }}
        let mut g_try = (lo_l.exp().floor() as u64).min(g_top - 1);
        let mut built_row = None;
        for _shrink in 0..8 {{
            if g_try <= g_cur {{
                break;
            }}
            if let Some(drow) = try_build_stage2_dmax_row_quartic(
                cache, mu_grid, n, j, k, r, a, shift_den, g_try - 1, m_grid, w_lo, w_hi, lam_hi, &b_lo_rat,
            ) {{
                built_row = Some((g_try, drow));
                break;
            }}
            g_try = g_cur + ((g_try - g_cur) * 8) / 10;
        }}
        let (g_next, drow) = built_row.unwrap_or_else(|| {{
            panic!(
                "Stage-2 PDD ladder bucket failed at n={{}} j={{}} k={{}} r={{}} a={{}} g_cur={{}} g_top={{}} b_lo={{:.3}}",
                n, j, k, r, a, g_cur, g_top, b_lo_rat.to_f64()
            )
        }});
        buckets.push(Stage2PddBucketRat {{
            g_lo: g_cur, g_hi: g_next, b_lo: b_lo_rat, lo_pdd, row: drow,
        }});
        g_cur = g_next;
    }}
    panic!(
        "Stage-2 PDD ladder exceeded 16 buckets at n={{}} j={{}} k={{}} r={{}} a={{}} g_cur={{}} g_top={{}}",
        n, j, k, r, a, g_cur, g_top
    );
}}

// --- Fast Float Stage-2 Stepper (using `Lagrange-(C, E')` + `Subset-GCD Dmax` + `W`-coupled `th2`) ---

fn step_shifts_quartic_lagrange(
    mu_grid: &Stage2MuGrid,
    n: usize,
    max_j: usize,
    m_grid: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    a_prev_full: &[usize],
    a_cap_full: &[usize],
    shift_den: usize,
    b0_f: f64,
    dmax_tgt_f: f64,
    pd_tgt_f: f64,
    allow_pd: bool,
    pdd_logs: &[f64],
    log_lam_map: &BTreeMap<usize, f64>,
    dmax_tab: &[u64],
) -> Vec<usize> {{
    let q_max_q = Q128::new(2, 1);
    let wl_f = w_lo.to_f64();
    let wh_f = w_hi.to_f64();
    let log_wlo = wl_f.ln();
    let log_whi = wh_f.ln();
    let sharp_thresh_f = 0.5 / wh_f;
    let mut a_next = a_prev_full.to_vec();
    let max_r = log_lam_map.keys().copied().max().unwrap_or(0);

    let all_ranks_ok = |k: usize, rho_hi: f64, is_sh: bool, tgt_f: f64| -> bool {{
        let e = n - k;
        if log_lam_map.len() == 1 {{
            let (&r, &ll) = log_lam_map.iter().next().unwrap();
            let r_c_min = r.saturating_sub(e);
            let r_c_max = r.min(k);
            let mut llag = -1e18f64;
            for r_c in r_c_min..=r_c_max {{
                let vc = mu_grid.min_c(k, r_c, wl_f, wh_f, log_wlo, log_whi, rho_hi).1;
                let ve = mu_grid.min_e(n, e, r - r_c, wl_f, wh_f, log_wlo, log_whi, is_sh).1;
                let v = vc + ve;
                if v > llag {{
                    llag = v;
                }}
            }}
            return 0.5 * (llag + (n as f64) * ll) < tgt_f - 0.15;
        }}
        let max_rc = max_r.min(k);
        let max_re = max_r.min(e);
        let mut vc = vec![0.0f64; max_rc + 1];
        for r_c in 0..=max_rc {{
            vc[r_c] = mu_grid.min_c(k, r_c, wl_f, wh_f, log_wlo, log_whi, rho_hi).1;
        }}
        let mut ve = vec![0.0f64; max_re + 1];
        for r_e in 0..=max_re {{
            ve[r_e] = mu_grid.min_e(n, e, r_e, wl_f, wh_f, log_wlo, log_whi, is_sh).1;
        }}
        for (&r, &ll) in log_lam_map {{
            let r_c_min = r.saturating_sub(e);
            let r_c_max = r.min(k);
            let mut llag = -1e18f64;
            for r_c in r_c_min..=r_c_max {{
                let v = vc[r_c] + ve[r - r_c];
                if v > llag {{
                    llag = v;
                }}
            }}
            if 0.5 * (llag + (n as f64) * ll) >= tgt_f - 0.15 {{
                return false;
            }}
        }}
        true
    }};

    for j in 1..=max_j {{
        let a_start = a_prev_full[j - 1];
        let a_hi = a_cap_full[j - 1];
        let mut best_a = a_start;
        if a_start < a_hi {{
            let check_a = |a: usize| -> bool {{
                let f_j = compact_rat_ceil(&q_to_big(flag_fdelta_q_with(n, j, a, shift_den)));
                let th2_f = th2_quartic_w_rat(m_grid, j, w_hi, &f_j).to_f64();
                for k in 2..=(n - j) {{
                    if t3w_ok_q_qmax(q_max_q, n, j, k, a, shift_den) {{
                        continue;
                    }}
                    let e = n - k;
                    let r_num = (shift_den * j + a) as f64;
                    let r_den = (shift_den * (n + 1) - (shift_den * j + a)) as f64;
                    let r_sq = (r_num / ((n + 1) as f64 * r_den)).powi(2);
                    let t3w_rhs_sq = (((n - k) as f64) / (((k + 1) * (n + 1)) as f64)).powi(2);
                    if e < dmax_tab.len() {{
                        let dm_f = dmax_tab[e] as f64;
                        let rho_dm = dm_f * dm_f * th2_f;
                        // rho-coupled T3w: every i in C has w_i <= rho_dm * W_hi => q_i <= q_quartic(min(0.5, rho_dm * W_hi))!
                        let q_c_dm = crate::rpp_w::q_quartic_of_w_up_f64(m_grid, (rho_dm * wh_f).min(0.5));
                        if q_c_dm * r_sq <= t3w_rhs_sq * (1.0 - 1e-6) {{
                            continue;
                        }}
                        let is_sh = rho_dm < sharp_thresh_f * 0.999;
                        if all_ranks_ok(k, rho_dm, is_sh, dmax_tgt_f) {{
                            continue;
                        }}
                    }}
                    if !allow_pd {{
                        return false;
                    }}
                    let log_neff = pd_tgt_f - pdd_logs[k];
                    let g_min_f = ((b0_f + 0.08 - log_neff) / ((k - 1) as f64)).exp();
                    let g_p_pdd = if g_min_f.is_finite() && g_min_f <= 1e15 {{
                        Some((g_min_f.ceil() as u64).max(2))
                    }} else {{
                        None
                    }};
                    // If `e < dmax_tab.len()`, `gcd_le_subsetDmax_n` ALREADY caps `d <= dmax_tab[e]` (so `g_p <= dmax_tab[e] + 1`)!
                    let g_p = match (e < dmax_tab.len(), g_p_pdd) {{
                        (true, Some(gp)) => gp.min(dmax_tab[e] + 1).max(2),
                        (true, None) => (dmax_tab[e] + 1).max(2),
                        (false, Some(gp)) => gp,
                        (false, None) => return false,
                    }};
                    let rho_pd = ((g_p - 1) as f64).powi(2) * th2_f;
                    // rho-coupled T3w for d <= g_p - 1 (with PDD closing d >= g_p)!
                    let q_c_pd = crate::rpp_w::q_quartic_of_w_up_f64(m_grid, (rho_pd * wh_f).min(0.5));
                    if q_c_pd * r_sq <= t3w_rhs_sq * (1.0 - 1e-6) {{
                        continue;
                    }}
                    let is_sh_pd = rho_pd < sharp_thresh_f * 0.999;
                    if all_ranks_ok(k, rho_pd, is_sh_pd, dmax_tgt_f.max(log_neff)) {{
                        continue;
                    }}
                    // Multi-bucket dyadic PDD ladder `1 = g_0 < g_1 < ... < g_L = g_p`:
                    // Quick necessary check at endpoints `d = 1` (vs `max(dmax_tgt_f, log_neff)`) and `d = g_p - 1` (vs `b_top_avail`).
                    let b_bot = dmax_tgt_f.max(log_neff);
                    let rho_1 = th2_f;
                    if !all_ranks_ok(k, rho_1, rho_1 < sharp_thresh_f * 0.999, b_bot) {{
                        return false;
                    }}
                    let b_top_avail = b_bot.max(log_neff + ((k - 1) as f64) * ((g_p - 1) as f64).ln());
                    if !all_ranks_ok(k, rho_pd, is_sh_pd, b_top_avail) {{
                        return false;
                    }}
                    // Verify an explicit <= 10-bucket ladder reaches `g_p`
                    let mut g_cur: u64 = 1;
                    let mut ladder_ok = false;
                    for _bkt in 0..10 {{
                        let b_lo = if g_cur == 1 {{
                            b_bot
                        }} else {{
                            b_bot.max(log_neff + ((k - 1) as f64) * (g_cur as f64).ln() - 0.05)
                        }};
                        let rho_end = ((g_p - 1) as f64).powi(2) * th2_f;
                        if all_ranks_ok(k, rho_end, rho_end < sharp_thresh_f * 0.999, b_lo) {{
                            ladder_ok = true;
                            break;
                        }}
                        // Log-space binary search for largest g_next in (g_cur, g_p) with U(g_next - 1) < b_lo (~12 steps!)
                        let mut lo_l = (g_cur as f64).ln();
                        let mut hi_l = (g_p as f64).ln();
                        for _ in 0..12 {{
                            let mid_l = 0.5 * (lo_l + hi_l);
                            let mid_g = (mid_l.exp().floor() as u64).clamp(g_cur, g_p);
                            if mid_g <= g_cur {{
                                lo_l = mid_l;
                                continue;
                            }}
                            let rho_m = ((mid_g - 1) as f64).powi(2) * th2_f;
                            if all_ranks_ok(k, rho_m, rho_m < sharp_thresh_f * 0.999, b_lo) {{
                                lo_l = mid_l;
                            }} else {{
                                hi_l = mid_l;
                            }}
                        }}
                        let g_next = (lo_l.exp().floor() as u64).min(g_p);
                        if g_next <= g_cur {{
                            break;
                        }}
                        g_cur = g_next;
                    }}
                    if !ladder_ok {{
                        return false;
                    }}
                }}
                true
            }};
            if check_a(a_hi) {{
                best_a = a_hi;
            }} else {{
                let mut lo = a_start + 1;
                let mut hi = a_hi - 1;
                while lo <= hi {{
                    let mid = lo + (hi - lo) / 2;
                    if check_a(mid) {{
                        best_a = mid;
                        lo = mid + 1;
                    }} else {{
                        if mid == 0 {{
                            break;
                        }}
                        hi = mid - 1;
                    }}
                }}
            }}
        }}
        a_next[j - 1] = best_a;
    }}
    a_next
}}

fn solve_interval_quartic_lagrange(
    mu_grid: &Stage2MuGrid,
    n: usize,
    max_j: usize,
    m_grid: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    cells_f: &[CellFloatLin],
    a_cap_sub: &[usize],
    shift_den: usize,
    b_tgt_f: f64,
    pd_tgt_f: f64,
    pdd_logs: &[f64],
    dmax_tab: &[u64],
    eh: &EvalHelpersLin,
    max_rounds: usize,
) -> (bool, f64, Vec<(f64, bool, Vec<Vec<usize>>)>) {{
    let mut a_cap_full = vec![0usize; n - 1];
    a_cap_full[..a_cap_sub.len()].copy_from_slice(a_cap_sub);
    let a_zero = vec![0usize; n - 1];
    let (b0_f, _, _) = eval_cells_float_lin(n, cells_f, &a_zero, shift_den, eh, true);

    let run_round = |b_prior_in: f64, b_mid: f64, max_stages: usize| -> (bool, f64, Vec<Vec<usize>>) {{
        let mut a = a_zero.clone();
        let mut chain = vec![a.clone()];
        let mut bp = b_prior_in;
        for _ in 0..max_stages {{
            let (bsc, _, llm) = eval_cells_float_lin(n, cells_f, &a, shift_den, eh, true);
            if bsc <= b_mid - 0.015 {{
                return (true, bsc, chain);
            }}
            if bsc + 0.08 < bp {{
                bp = bsc + 0.08;
            }}
            let a_nxt = step_shifts_quartic_lagrange(
                mu_grid, n, max_j, m_grid, w_lo, w_hi, &a, &a_cap_full, shift_den, bp, b_mid,
                pd_tgt_f, true, pdd_logs, &llm, dmax_tab,
            );
            if a_nxt == a {{
                break;
            }}
            a = a_nxt;
            chain.push(a.clone());
        }}
        let (bfin, _, _) = eval_cells_float_lin(n, cells_f, &a, shift_den, eh, true);
        (bfin <= b_mid - 0.015, bfin, chain)
    }};

    let mut rounds: Vec<(f64, bool, Vec<Vec<usize>>)> = Vec::new();
    let mut b_prior_in = b0_f + 0.15;
    for _rd in 0..max_rounds {{
        let (ok_direct, bfin_direct, chain_direct) = run_round(b_prior_in, b_tgt_f, 45);
        if ok_direct {{
            rounds.push((b_tgt_f, false, chain_direct));
            return (true, bfin_direct, rounds);
        }}
        // Binary search smallest `b_mid` achievable in one round from `b_prior_in`
        let mut lo = b_tgt_f;
        let mut hi = b_prior_in;
        let mut any_ok = false;
        for _ in 0..9 {{
            let mid = 0.5 * (lo + hi);
            if run_round(b_prior_in, mid, 35).0 {{
                hi = mid;
                any_ok = true;
            }} else {{
                lo = mid;
            }}
        }}
        if !any_ok {{
            return (false, b_prior_in, rounds);
        }}
        let gap_hi = (b_prior_in - hi).max(0.0);
        let slack = (0.12 * gap_hi).clamp(0.4, 3.0);
        let b_next = (hi + slack).min(b_prior_in - 0.25);
        if b_next >= b_prior_in - 0.15 {{
            return (false, b_prior_in, rounds);
        }}
        let (ok_nxt, _, chain_nxt) = run_round(b_prior_in, b_next, 40);
        if !ok_nxt {{
            return (false, b_prior_in, rounds);
        }}
        rounds.push((b_next, false, chain_nxt));
        b_prior_in = b_next;
    }}
    (false, b_prior_in, rounds)
}}

#[derive(Clone, Debug)]
struct W17StageRecord {{
    stage: usize,
    a_prev: Vec<usize>,
    a_next: Vec<usize>,
    b_prior: BigRat,
    lam_list: Vec<(usize, BigRat)>,
    cells_prev: Vec<LinCellRecord>,
    rho_t3w_dmax_rows: Vec<Stage2RhoT3wDmaxRowRat>,
    rho_t3w_pdd_rows: Vec<Stage2RhoT3wPddRowRat>,
    dmax_rows: Vec<Stage2LagrangeDmaxRowRat>,
    pdd_rows: Vec<Stage2LagrangePddRowRat>,
    pdd_ladder_rows: Vec<Stage2LagrangePddLadderRowRat>,
}}

#[derive(Clone, Debug)]
struct W17RoundRecord {{
    b_mid: BigRat,
    b_prior_in: BigRat,
    stages: Vec<W17StageRecord>,
    cells_final: Vec<LinCellRecord>,
}}

#[derive(Clone, Debug)]
struct W17IntervalRecord {{
    w_lo: Q128,
    w_hi: Q128,
    a_final: Vec<usize>,
    b_scen: BigRat,
    schur_entries: Vec<SchurWTwoSidedEntry>,
    rounds: Vec<W17RoundRecord>,
    cells: Vec<LinCellRecord>,
}}

#[derive(Clone, Debug)]
struct W17TrackDivResult {{
    n: usize,
    divisor_d: u128,
    facs: Vec<(u64, u32)>,
    b_rppw_only_f: f64,
    b_scen: BigRat,
    b_target: BigRat,
    intervals: Vec<W17IntervalRecord>,
    prime_variants: Vec<LinPrimeVariant>,
}}

fn solve_track_div_w17_quartic(
    n: usize,
    max_j: usize,
    ranks: &[usize],
    shift_den: usize,
    m_h: usize,
    m_grid: usize,
    gmap: &BTreeMap<(usize, usize), usize>,
    d_val: u128,
    base_ints: &[(Q128, Q128)],
    calc_grids: &[GridDataTwoSided],
    cone_v3_caps: &BTreeMap<(usize, usize), usize>,
    dmax_tab: &[u64],
    rpp_cache: &Mutex<HashMap<(Q128, Q128), Vec<usize>>>,
    schur_cache: &Mutex<HashMap<(Q128, Q128), Vec<SchurWTwoSidedEntry>>>,
    workers: usize,
) -> (W17TrackDivResult, (usize, usize)) {{
    let metric = Metric::Mix50_25;
    let facs = factorize_d(d_val);
    assert!(check_dvd_facs(&BigUint::from_u128(d_val), &facs));
    let eh = EvalHelpersLin::new(n);
    let mu_grid = Stage2MuGrid::new(n);
    let d_big = BigUint::from_u128(d_val);
    let q_max_q = Q128::new(2, 1);

    let mut pdd_logs = vec![0.0f64; n + 1];
    for k in 2..=n {{
        let bon = pdd_bonus_list(&facs, k as u32);
        pdd_logs[k] = (d_val as f64).ln() - bon.log_f64();
    }}

    let get_rpp = |wl: Q128, wh: Q128| -> Vec<usize> {{
        {{
            let guard = rpp_cache.lock().unwrap();
            if let Some(v) = guard.get(&(wl, wh)) {{
                return v.clone();
            }}
        }}
        let (avec, _) = crate::rpp_w::compute_slice_coloop_quartic(n, max_j, m_h, m_grid, wl, wh, shift_den);
        rpp_cache.lock().unwrap().insert((wl, wh), avec.clone());
        avec
    }};

    let get_schur = |wl: Q128, wh: Q128| -> Vec<SchurWTwoSidedEntry> {{
        {{
            let guard = schur_cache.lock().unwrap();
            if let Some(v) = guard.get(&(wl, wh)) {{
                return v.clone();
            }}
        }}
        let ents: Vec<SchurWTwoSidedEntry> = ranks
            .iter()
            .map(|&r| solve_two_sided_best(metric, n, r, wl, wh, calc_grids))
            .collect();
        schur_cache.lock().unwrap().insert((wl, wh), ents.clone());
        ents
    }};

    let make_cf = |wl: Q128, wh: Q128| -> (Vec<SchurWTwoSidedEntry>, Vec<CellSpec>, Vec<CellFloatLin>) {{
        let ents = get_schur(wl, wh);
        let h_map: BTreeMap<usize, BigRat> = ents.iter().map(|e| (e.r, e.h_val.clone())).collect();
        let specs = build_cell_specs_w17(ranks, n, &h_map, cone_v3_caps, gmap);
        let cf: Vec<CellFloatLin> = specs
            .iter()
            .map(|s| CellFloatLin {{
                r: s.r,
                a_supp: s.a_supp,
                d_cell: s.d_cell,
                h_f: s.h_r.to_f64(),
                floor_f: s.last_f_floor.to_f64(),
            }})
            .collect();
        (ents, specs, cf)
    }};

    let mut fine_opt: Vec<Option<(Q128, Q128, Vec<usize>, Vec<CellFloatLin>, f64, (usize, usize))>> =
        (0..base_ints.len()).map(|_| None).collect();
    {{
        let f_mtx = Mutex::new(&mut fine_opt);
        let next_f = std::sync::atomic::AtomicUsize::new(0);
        let n_w = workers.clamp(1, 4).min(base_ints.len().max(1));
        thread::scope(|s| {{
            for _ in 0..n_w {{
                s.spawn(|| loop {{
                    let idx = next_f.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if idx >= base_ints.len() {{
                        break;
                    }}
                    let (wl, wh) = base_ints[idx];
                    let a_cap = get_rpp(wl, wh);
                    let (_, _, cf) = make_cf(wl, wh);
                    let (b, arg, _) = eval_cells_float_lin(n, &cf, &a_cap, shift_den, &eh, true);
                    f_mtx.lock().unwrap()[idx] = Some((wl, wh, a_cap, cf, b, arg));
                }});
            }}
        }});
    }}
    let mut b_rppw_only_f = -1e9f64;
    let mut binding_cell = (0usize, 0usize);
    let mut peak_w = (Q128::new(0, 1), Q128::new(0, 1));
    let mut fine_data: Vec<(Q128, Q128, Vec<usize>, Vec<CellFloatLin>)> = Vec::with_capacity(base_ints.len());
    for item in fine_opt {{
        let (wl, wh, a_cap, cf, b, arg) = item.unwrap();
        if b > b_rppw_only_f {{
            b_rppw_only_f = b;
            binding_cell = arg;
            peak_w = (wl, wh);
        }}
        fine_data.push((wl, wh, a_cap, cf));
    }}
    println!(
        "  [w17 n={{}}] fine Stage-1 peak b_rppw={{:.4}} at W=[{{:.4}}, {{:.4}}] cell=({{}}, {{}})",
        n, b_rppw_only_f, peak_w.0.num as f64 / peak_w.0.den as f64, peak_w.1.num as f64 / peak_w.1.den as f64, binding_cell.0, binding_cell.1
    );

    let pmin_list = w17_pmin_lists_for_n(n);

    let all_close_fine = |btgt: f64, pdtgt: f64, verbose: bool| -> bool {{
        let failed = std::sync::atomic::AtomicBool::new(false);
        let next_s = std::sync::atomic::AtomicUsize::new(0);
        let n_w = workers.clamp(1, 4).min(fine_data.len().max(1));
        thread::scope(|s| {{
            for _ in 0..n_w {{
                s.spawn(|| loop {{
                    if !verbose && failed.load(std::sync::atomic::Ordering::Relaxed) {{
                        break;
                    }}
                    let idx_s = next_s.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if idx_s >= fine_data.len() {{
                        break;
                    }}
                    let (wl, wh, ref a_cap, ref cf) = fine_data[idx_s];
                    let wlo_b = BigRat::from_i128(wl.num, wl.den);
                    let whi_b = BigRat::from_i128(wh.num, wh.den);
                    let (ok, bf, _) = solve_interval_quartic_lagrange(
                        &mu_grid, n, max_j, m_grid, &wlo_b, &whi_b, cf, a_cap, shift_den, btgt, pdtgt, &pdd_logs,
                        dmax_tab, &eh, 4,
                    );
                    if !ok {{
                        if verbose {{
                            println!(
                                "    [FAIL #{{}}] W=[{{:.4}}, {{:.4}}] btgt={{:.4}} bfin={{:.4}}",
                                idx_s, wl.num as f64 / wl.den as f64, wh.num as f64 / wh.den as f64, btgt, bf
                            );
                        }}
                        failed.store(true, std::sync::atomic::Ordering::Relaxed);
                    }}
                }});
            }}
        }});
        !failed.load(std::sync::atomic::Ordering::Relaxed)
    }};

    let b_plan = if all_close_fine(b_rppw_only_f + 0.02, b_rppw_only_f + 0.02, true) {{
        b_rppw_only_f
    }} else {{
        let mut lo = b_rppw_only_f;
        let mut hi = b_rppw_only_f + 40.0;
        for _ in 0..16 {{
            let mid = 0.5 * (lo + hi);
            if all_close_fine(mid, mid, false) {{
                hi = mid;
            }} else {{
                lo = mid;
            }}
        }}
        hi
    }};

    let cushion: f64 = w17_cushion_for_n(n);
    let b_tgt_rat = BigRat::from_i128(((b_plan + cushion) * 10000.0).ceil() as i128, 10000);
    let b_tgt_f = b_tgt_rat.to_f64();

    let mut prime_variants = Vec::new();
    for (pl_name, p_start) in &pmin_list {{
        let (primes, log_n, margin, cert_sub) =
            knapsack_prime_list(n + 1, &b_tgt_rat, d_val, *p_start, &[], &[]);
        assert!(verify_log_bound_cert_sub(&b_tgt_rat, &d_big, &primes, &cert_sub));
        prime_variants.push(LinPrimeVariant {{
            name: pl_name.clone(),
            p_min: *p_start,
            primes,
            log_n,
            margin,
            cert_sub,
        }});
    }}
    let primary_primes = &prime_variants[0].primes;
    let primary_nq: BigUint = primary_primes.iter().fold(BigUint::one(), |acc, &p| acc.mul_u64(p));
    let pd_tgt_f = (prime_variants[0].log_n - 0.05).max(b_tgt_f - 0.01);

    println!(
        "  [w17 n={{}}] b_plan={{:.4}} b_target={{:.4}} (starting greedy coarsening on {{}} base intervals)",
        n, b_plan, b_tgt_f, base_ints.len()
    );
    // Binary-search greedy interval coarsening preserving `b_tgt_f` (keeps finest slices right at the peak!)
    let merge_gap = (0.5 * cushion).min(0.016).max(0.008);
    let mut merged_ints: Vec<(Q128, Q128)> = Vec::new();
    let mut idx = 0usize;
    let can_merge = |idx_a: usize, end_b: usize| -> bool {{
        let wl = base_ints[idx_a].0;
        let wh = base_ints[end_b].1;
        let (_, _, cf) = make_cf(wl, wh);
        // Pointwise min of constituent a_caps is an upper bound on a_cap(wl, wh) => lower bound on b_rpp_m!
        let mut a_ub = fine_data[idx_a].2.clone();
        for m_i in (idx_a + 1)..=end_b {{
            for j_i in 0..a_ub.len() {{
                a_ub[j_i] = a_ub[j_i].min(fine_data[m_i].2[j_i]);
            }}
        }}
        let (b_lb, _, _) = eval_cells_float_lin(n, &cf, &a_ub, shift_den, &eh, true);
        if b_lb > b_tgt_f - merge_gap {{
            return false;
        }}
        let a_cap = get_rpp(wl, wh);
        let (b_rpp_m, _, _) = eval_cells_float_lin(n, &cf, &a_cap, shift_den, &eh, true);
        if b_rpp_m > b_tgt_f - merge_gap {{
            return false;
        }}
        let wlo_b = BigRat::from_i128(wl.num, wl.den);
        let whi_b = BigRat::from_i128(wh.num, wh.den);
        let (ok, bfin, _) = solve_interval_quartic_lagrange(
            &mu_grid, n, max_j, m_grid, &wlo_b, &whi_b, &cf, &a_cap, shift_den,
            b_tgt_f - 0.5 * merge_gap, pd_tgt_f, &pdd_logs, dmax_tab, &eh, 2,
        );
        ok && bfin <= b_tgt_f - merge_gap
    }};
    while idx < base_ints.len() {{
        let wl = base_ints[idx].0;
        let mut best_end = idx;
        let max_end = (idx + 16).min(base_ints.len() - 1);
        if idx < max_end {{
            // First check if even merging idx+1 works (avoids wasted wide calls near peak!)
            if can_merge(idx, idx + 1) {{
                best_end = idx + 1;
                if max_end > idx + 1 {{
                    if can_merge(idx, max_end) {{
                        best_end = max_end;
                    }} else {{
                        let mut lo = idx + 2;
                        let mut hi = max_end - 1;
                        while lo <= hi {{
                            let mid = lo + (hi - lo) / 2;
                            if can_merge(idx, mid) {{
                                best_end = mid;
                                lo = mid + 1;
                            }} else {{
                                hi = mid - 1;
                            }}
                        }}
                    }}
                }}
            }}
        }}
        merged_ints.push((wl, base_ints[best_end].1));
        idx = best_end + 1;
    }}
    println!(
        "  [w17 n={{}}] greedy coarsening done: {{}} -> {{}} merged intervals",
        n, base_ints.len(), merged_ints.len()
    );

    let mut intervals_opt: Vec<Option<W17IntervalRecord>> = vec![None; merged_ints.len()];
    let iv_mutex = Mutex::new(&mut intervals_opt);
    let next_iv = std::sync::atomic::AtomicUsize::new(0);
    let n_workers = workers.clamp(1, 4).min(merged_ints.len().max(1));

    thread::scope(|s| {{
        for _ in 0..n_workers {{
            s.spawn(|| loop {{
                let iv_idx = next_iv.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if iv_idx >= merged_ints.len() {{
                    break;
                }}
                let t_iv = Instant::now();
                let mut lag_cache = LagrangeCertCache::new();
                let (wl, wh) = merged_ints[iv_idx];
                let wlo_b = BigRat::from_i128(wl.num, wl.den);
                let whi_b = BigRat::from_i128(wh.num, wh.den);
                let a_cap = get_rpp(wl, wh);
                let (schur_entries, specs, cf) = make_cf(wl, wh);
                let (ok, _, raw_rounds) = solve_interval_quartic_lagrange(
                    &mu_grid, n, max_j, m_grid, &wlo_b, &whi_b, &cf, &a_cap, shift_den,
                    b_tgt_f - 0.003, pd_tgt_f, &pdd_logs, dmax_tab, &eh, 10,
                );
                assert!(
                    ok && !raw_rounds.is_empty(),
                    "Stage-2 Lagrange solver failed on [{{}}/{{}}, {{}}/{{}}] n={{}}",
                    wl.num, wl.den, wh.num, wh.den, n
                );

                let a_zero_vec = vec![0usize; n - 1];
                let cells_zero: Vec<LinCellRecord> = specs
                    .iter()
                    .map(|sp| evaluate_cell_exact_lin(n, sp, &a_zero_vec, shift_den, true))
                    .collect();
                let b0_exact = cells_zero.iter().map(|c| c.cell.b_prime.clone()).max().unwrap();

                let mut rounds_out: Vec<W17RoundRecord> = Vec::with_capacity(raw_rounds.len());
                let mut prev_round_b = b0_exact;

                for (r_idx, (b_mid_f, is_pb_only, chain)) in raw_rounds.iter().enumerate() {{
                    let is_last = r_idx + 1 == raw_rounds.len();
                    let b_mid_rat = if is_last {{
                        b_tgt_rat.clone()
                    }} else {{
                        BigRat::from_i128((b_mid_f * 1000.0).ceil() as i128, 1000)
                    }};
                    let b_prior_in = prev_round_b.clone();
                    let mut cur_b_prior = b_prior_in.clone();
                    let mut prev_cells: Vec<LinCellRecord> = specs
                        .iter()
                        .map(|sp| evaluate_cell_exact_lin(n, sp, &chain[0], shift_den, true))
                        .collect();
                    let mut stages = Vec::new();

                    for st_idx in 1..chain.len() {{
                        let a_prev = &chain[st_idx - 1];
                        let a_next = &chain[st_idx];
                        let b_cells_prev = prev_cells.iter().map(|c| c.cell.b_prime.clone()).max().unwrap();
                        if b_cells_prev < cur_b_prior {{
                            cur_b_prior = b_cells_prev;
                        }}
                        let lam_list: Vec<(usize, BigRat)> = compute_lam_map_from_lin_cells(&prev_cells)
                            .into_iter()
                            .map(|(r, l)| (r, compact_rat_ceil(&l)))
                            .collect();
                        assert!(check_lin_cell_lambda(&lam_list, &prev_cells));

                        let mut rho_t3w_dmax_rows = Vec::new();
                        let mut rho_t3w_pdd_rows = Vec::new();
                        let mut dmax_rows = Vec::new();
                        let mut pdd_rows = Vec::new();
                        let mut pdd_ladder_rows = Vec::new();
                        for j in 1..=max_j {{
                            let a = a_next[j - 1];
                            if a <= a_prev[j - 1] {{
                                continue;
                            }}
                            let f_j_cur = compact_rat_ceil(&q_to_big(flag_fdelta_q_with(n, j, a, shift_den)));
                            for k in 2..=(n - j) {{
                                if t3w_ok_q_qmax(q_max_q, n, j, k, a, shift_den) {{
                                    continue;
                                }}
                                let e = n - k;
                                // Mode 1: rho-coupled T3w with Subset-GCD Dmax (rank-independent!)
                                if e < dmax_tab.len()
                                    && check_stage2_rho_t3w_dmax_rat(
                                        n, j, k, a, shift_den, m_grid, dmax_tab[e], &whi_b, &f_j_cur,
                                    )
                                {{
                                    rho_t3w_dmax_rows.push(Stage2RhoT3wDmaxRowRat {{
                                        j, k, a, d_max: dmax_tab[e], f_j: f_j_cur.clone(),
                                    }});
                                    continue;
                                }}
                                // Mode 2: rho-coupled T3w with PDD split (rank-independent!)
                                if !*is_pb_only {{
                                    if let Some(rprow) = try_build_stage2_rho_t3w_pdd_row(
                                        n, j, k, a, shift_den, m_grid, &whi_b, &cur_b_prior, &primary_nq, &facs,
                                    ) {{
                                        rho_t3w_pdd_rows.push(rprow);
                                        continue;
                                    }}
                                }}
                                // Modes 3-5: per-rank Lagrange-(C, E') (Dmax, single-bucket PDD, or multi-bucket dyadic PDD)
                                for &(r_rank, ref lam_hi) in &lam_list {{
                                    let mut closed_r = false;
                                    if e < dmax_tab.len() {{
                                        if let Some(drow) = try_build_stage2_dmax_row_quartic(
                                            &mut lag_cache, &mu_grid, n, j, k, r_rank, a, shift_den, dmax_tab[e], m_grid,
                                            &wlo_b, &whi_b, lam_hi, &b_mid_rat,
                                        ) {{
                                            dmax_rows.push(drow);
                                            closed_r = true;
                                        }}
                                    }}
                                    if !closed_r {{
                                        assert!(!*is_pb_only, "PB-only round failed Dmax closure at n={{}} j={{}} k={{}} r={{}}", n, j, k, r_rank);
                                        if let Some(prow) = try_build_stage2_pdd_row_quartic(
                                            &mut lag_cache, &mu_grid, n, j, k, r_rank, a, shift_den, m_grid,
                                            &wlo_b, &whi_b, lam_hi, &cur_b_prior, &b_mid_rat,
                                            &primary_nq, &facs,
                                        ) {{
                                            pdd_rows.push(prow);
                                        }} else {{
                                            let lrow = build_stage2_pdd_ladder_row_quartic(
                                                &mut lag_cache, &mu_grid, n, j, k, r_rank, a, shift_den, m_grid, dmax_tab,
                                                &wlo_b, &whi_b, lam_hi, &cur_b_prior, &b_mid_rat,
                                                &primary_nq, &facs,
                                            );
                                            pdd_ladder_rows.push(lrow);
                                        }}
                                    }}
                                }}
                            }}
                        }}
                        stages.push(W17StageRecord {{
                            stage: st_idx,
                            a_prev: a_prev[..max_j].to_vec(),
                            a_next: a_next[..max_j].to_vec(),
                            b_prior: cur_b_prior.clone(),
                            lam_list,
                            cells_prev: prev_cells,
                            rho_t3w_dmax_rows,
                            rho_t3w_pdd_rows,
                            dmax_rows,
                            pdd_rows,
                            pdd_ladder_rows,
                        }});
                        prev_cells = specs
                            .iter()
                            .map(|sp| evaluate_cell_exact_lin(n, sp, a_next, shift_den, true))
                            .collect();
                    }}

                    let b_rd_fin = prev_cells.iter().map(|c| c.cell.b_prime.clone()).max().unwrap();
                    assert!(
                        b_rd_fin <= b_mid_rat,
                        "Round {{}} on [{{}}/{{}}, {{}}/{{}}] failed: B_fin={{:.4}} > B_mid={{:.4}}",
                        r_idx, wl.num, wl.den, wh.num, wh.den, b_rd_fin.to_f64(), b_mid_rat.to_f64()
                    );
                    prev_round_b = b_mid_rat.clone();
                    rounds_out.push(W17RoundRecord {{
                        b_mid: b_mid_rat,
                        b_prior_in,
                        stages,
                        cells_final: prev_cells,
                    }});
                }}

                let last_round = rounds_out.last().unwrap();
                let b_iv = last_round
                    .cells_final
                    .iter()
                    .map(|c| c.cell.b_prime.clone())
                    .max()
                    .unwrap();
                assert!(b_iv <= b_tgt_rat);
                let a_final = raw_rounds.last().unwrap().2.last().unwrap()[..max_j].to_vec();
                let cells_fin = last_round.cells_final.clone();
                let rec = W17IntervalRecord {{
                    w_lo: wl,
                    w_hi: wh,
                    a_final,
                    b_scen: b_iv,
                    schur_entries,
                    rounds: rounds_out,
                    cells: cells_fin,
                }};
                iv_mutex.lock().unwrap()[iv_idx] = Some(rec);
                println!("  [w17 n={{}}] exact BigRat iv {{}}/{{}} done ({{:.1}}s)", n, iv_idx + 1, merged_ints.len(), t_iv.elapsed().as_secs_f64());
            }});
        }}
    }});

    let intervals: Vec<W17IntervalRecord> = intervals_opt.into_iter().map(|x| x.unwrap()).collect();
    let b_scen_max = intervals
        .iter()
        .map(|iv| iv.b_scen.clone())
        .max()
        .unwrap_or_else(BigRat::zero);

    let td = W17TrackDivResult {{
        n,
        divisor_d: d_val,
        facs,
        b_rppw_only_f,
        b_scen: b_scen_max,
        b_target: b_tgt_rat,
        intervals,
        prime_variants,
    }};
    verify_w17_track_div_exact(shift_den, m_grid, dmax_tab, calc_grids, &td, workers);
    (td, binding_cell)
}}

fn verify_w17_track_div_exact(
    shift_den: usize,
    m_grid: usize,
    dmax_tab: &[u64],
    calc_grids: &[GridDataTwoSided],
    td: &W17TrackDivResult,
    workers: usize,
) {{
    let t_ver = Instant::now();
    let metric = Metric::Mix50_25;
    let n = td.n;
    let q_max_q = Q128::new(2, 1);
    let grid_map: HashMap<&str, &GridDataTwoSided> =
        calc_grids.iter().map(|g| (g.ctag.as_str(), g)).collect();
    let d_big = BigUint::from_u128(td.divisor_d);
    assert!(check_dvd_facs(&d_big, &td.facs));
    let iv_pairs: Vec<(Q128, Q128)> = td.intervals.iter().map(|iv| (iv.w_lo, iv.w_hi)).collect();
    assert!(check_w_cover_metric(metric, n, &iv_pairs));
    assert!(td.b_scen <= td.b_target);

    for pv in &td.prime_variants {{
        assert!(verify_log_bound_cert_sub(&td.b_target, &d_big, &pv.primes, &pv.cert_sub));
    }}
    let mut n_q = BigUint::one();
    for &p in &td.prime_variants[0].primes {{
        n_q = n_q.mul_u64(p);
    }}

    let next_iv = std::sync::atomic::AtomicUsize::new(0);
    let n_w = workers.clamp(1, 4).min(td.intervals.len().max(1));
    thread::scope(|s| {{
        for _ in 0..n_w {{
            s.spawn(|| {{
                let mut vc = Stage2VerifyCache::new();
                loop {{
                    let idx_iv = next_iv.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if idx_iv >= td.intervals.len() {{
                        break;
                    }}
                    let iv = &td.intervals[idx_iv];
                    let wlo_b = BigRat::from_i128(iv.w_lo.num, iv.w_lo.den);
                    let whi_b = BigRat::from_i128(iv.w_hi.num, iv.w_hi.den);
                    for se in &iv.schur_entries {{
                        let gd = grid_map[se.ctag.as_str()];
                        assert!(check_two_sided_entry_tail(gd, se));
                    }}
                    assert!(!iv.rounds.is_empty());
                    let mut expected_prior_in: Option<BigRat> = None;
                    for rd in &iv.rounds {{
                        if let Some(ref exp_p) = expected_prior_in {{
                            assert!(exp_p <= &rd.b_prior_in);
                        }}
                        for c in &rd.cells_final {{
                            assert!(check_lin_cell_final(n, c, &rd.b_mid));
                        }}
                        let mut running_prior = rd.b_prior_in.clone();
                        for st in &rd.stages {{
                            let b_prev_max = st.cells_prev.iter().map(|c| c.cell.b_prime.clone()).max().unwrap();
                            if b_prev_max < running_prior {{
                                running_prior = b_prev_max;
                            }}
                            assert!(running_prior <= st.b_prior);
                            for c in &st.cells_prev {{
                                assert!(check_lin_cell_final(n, c, &c.cell.b_prime));
                            }}
                            assert!(check_lin_cell_lambda(&st.lam_list, &st.cells_prev));
                            let mut covered_all_r: BTreeSet<(usize, usize)> = BTreeSet::new();
                            for rdr in &st.rho_t3w_dmax_rows {{
                                let e = n - rdr.k;
                                assert!(e < dmax_tab.len() && rdr.d_max == dmax_tab[e]);
                                assert_eq!(rdr.a, st.a_next[rdr.j - 1]);
                                assert!(q_to_big(flag_fdelta_q_with(n, rdr.j, rdr.a, shift_den)) <= rdr.f_j);
                                assert!(check_stage2_rho_t3w_dmax_rat(
                                    n, rdr.j, rdr.k, rdr.a, shift_den, m_grid, rdr.d_max, &whi_b, &rdr.f_j,
                                ));
                                covered_all_r.insert((rdr.j, rdr.k));
                            }}
                            for rpr in &st.rho_t3w_pdd_rows {{
                                assert_eq!(rpr.a, st.a_next[rpr.j - 1]);
                                assert!(q_to_big(flag_fdelta_q_with(n, rpr.j, rpr.a, shift_den)) <= rpr.f_j);
                                assert!(verify_stage2_rho_t3w_pdd_row_rat(
                                    n, m_grid, shift_den, &n_q, &td.facs, &whi_b, &st.b_prior, rpr,
                                ));
                                covered_all_r.insert((rpr.j, rpr.k));
                            }}
                            let mut covered: BTreeSet<(usize, usize, usize)> = BTreeSet::new();
                            for dr in &st.dmax_rows {{
                                assert!(q_to_big(flag_fdelta_q_with(n, dr.j, st.a_next[dr.j - 1], shift_den)) <= dr.f_j);
                                assert!(verify_stage2_lagrange_dmax_row_rat(&mut vc, n, m_grid, &wlo_b, &whi_b, &rd.b_mid, dr));
                                covered.insert((dr.j, dr.k, dr.r));
                            }}
                            for pr in &st.pdd_rows {{
                                assert!(q_to_big(flag_fdelta_q_with(n, pr.j, st.a_next[pr.j - 1], shift_den)) <= pr.f_j);
                                assert!(verify_stage2_lagrange_pdd_row_rat(
                                    &mut vc, n, m_grid, &n_q, &td.facs, &wlo_b, &whi_b, &st.b_prior, &rd.b_mid, pr
                                ));
                                covered.insert((pr.j, pr.k, pr.r));
                            }}
                            for lr in &st.pdd_ladder_rows {{
                                assert!(q_to_big(flag_fdelta_q_with(n, lr.j, st.a_next[lr.j - 1], shift_den)) <= lr.f_j);
                                assert!(verify_stage2_lagrange_pdd_ladder_row_rat(
                                    &mut vc, n, m_grid, dmax_tab, &n_q, &td.facs, &wlo_b, &whi_b, &st.b_prior, &rd.b_mid, lr
                                ));
                                covered.insert((lr.j, lr.k, lr.r));
                            }}
                            for j in 1..=st.a_next.len() {{
                                let a = st.a_next[j - 1];
                                if a <= st.a_prev[j - 1] {{
                                    continue;
                                }}
                                for k in 2..=(n - j) {{
                                    if !t3w_ok_q_qmax(q_max_q, n, j, k, a, shift_den) && !covered_all_r.contains(&(j, k)) {{
                                        for &(r_rank, _) in &st.lam_list {{
                                            assert!(covered.contains(&(j, k, r_rank)));
                                        }}
                                    }}
                                }}
                            }}
                        }}
                        expected_prior_in = Some(rd.b_mid.clone());
                    }}
                    assert_eq!(iv.rounds.last().unwrap().b_mid, td.b_target);
                    for c in &iv.cells {{
                        assert!(check_lin_cell_final(n, c, &td.b_scen));
                    }}
                }}
            }});
        }}
    }});
    println!("  [w17 n={{}}] verify_w17_track_div_exact PASSED ALL {{}} intervals in {{:.2}}s", n, td.intervals.len(), t_ver.elapsed().as_secs_f64());
}}

fn fmt_split_cert_lean(sc: &Stage2LagrangeSplitCertRat) -> String {{
    format!(
        "⟨⟨{{}}, {{}}, {{}}, {{}}, {{}}⟩, ⟨{{}}, {{}}, {{}}, {{}}, {{}}⟩, ⟨{{}}, {{}}, {{}}⟩, ⟨{{}}, {{}}, {{}}, {{}}, {{}}⟩, ⟨{{}}, {{}}, {{}}, {{}}, {{}}⟩, ⟨{{}}, {{}}, {{}}⟩⟩",
        fmt_rat_big(&sc.min_c.mu), fmt_rat_big(&sc.min_c.t_l), fmt_rat_big(&sc.min_c.t_r), sc.min_c.k_exp, fmt_rat_big(&sc.min_c.bound),
        fmt_rat_big(&sc.mout_c.mu), fmt_rat_big(&sc.mout_c.t_l), fmt_rat_big(&sc.mout_c.t_r), sc.mout_c.k_exp, fmt_rat_big(&sc.mout_c.bound),
        sc.end_c.k_lo, sc.end_c.k_hi, fmt_rat_big(&sc.end_c.bound),
        fmt_rat_big(&sc.min_e.mu), fmt_rat_big(&sc.min_e.t_l), fmt_rat_big(&sc.min_e.t_r), sc.min_e.k_exp, fmt_rat_big(&sc.min_e.bound),
        fmt_rat_big(&sc.mout_e.mu), fmt_rat_big(&sc.mout_e.t_l), fmt_rat_big(&sc.mout_e.t_r), sc.mout_e.k_exp, fmt_rat_big(&sc.mout_e.bound),
        sc.end_e.k_lo, sc.end_e.k_hi, fmt_rat_big(&sc.end_e.bound),
    )
}}

fn fmt_stage2_dmax_row_lean(dr: &Stage2LagrangeDmaxRowRat) -> String {{
    let scs: Vec<String> = dr.split_certs.iter().map(fmt_split_cert_lean).collect();
    let is_sh = if dr.is_sharp {{ "true" }} else {{ "false" }};
    let (uk, um, ref up) = dr.u_cert;
    format!(
        "⟨{{}}, {{}}, [{{}}], {{}}, ⟨{{}}, {{}}, {{}}⟩⟩",
        fmt_rat_big(&dr.lag_bound), is_sh, scs.join(", "), fmt_rat_big(&dr.lam_hi), uk, um, fmt_rat_big(up)
    )
}}

fn fmt_stage2_pdd_row_lean(pr: &Stage2LagrangePddRowRat) -> String {{
    let scs: Vec<String> = pr.split_certs.iter().map(fmt_split_cert_lean).collect();
    let is_sh = if pr.is_sharp {{ "true" }} else {{ "false" }};
    let (uk, um, ref up) = pr.u_cert;
    format!(
        "⟨{{}}, {{}}, {{}}, {{}}, {{}}, {{}}, {{}}, [{{}}], {{}}, ⟨{{}}, {{}}, {{}}⟩⟩",
        pr.g_p, pr.m_c, pr.k_c, pr.c_c, pr.d_c, fmt_rat_big(&pr.lag_bound), is_sh, scs.join(", "), fmt_rat_big(&pr.lam_hi), uk, um, fmt_rat_big(up)
    )
}}

fn fmt_stage2_rho_t3w_pdd_row_lean(rr: &Stage2RhoT3wPddRowRat) -> String {{
    format!("⟨{{}}, {{}}, {{}}, {{}}, {{}}⟩", rr.g_p, rr.m_c, rr.k_c, rr.c_c, rr.d_c)
}}

fn fmt_stage2_pdd_bucket_lean(b: &Stage2PddBucketRat) -> String {{
    let scs: Vec<String> = b.row.split_certs.iter().map(fmt_split_cert_lean).collect();
    let is_sh = if b.row.is_sharp {{ "true" }} else {{ "false" }};
    let (uk, um, ref up) = b.row.u_cert;
    let (mc, kc, cc, dc) = b.lo_pdd.unwrap_or((0, 0, 0, 0));
    format!(
        "⟨{{}}, {{}}, {{}}, {{}}, {{}}, {{}}, {{}}, {{}}, {{}}, [{{}}], {{}}, ⟨{{}}, {{}}, {{}}⟩⟩",
        b.g_lo, b.g_hi - 1, fmt_rat_big(&b.b_lo), mc, kc, cc, dc,
        fmt_rat_big(&b.row.lag_bound), is_sh, scs.join(", "), fmt_rat_big(&b.row.lam_hi), uk, um, fmt_rat_big(up)
    )
}}

fn fmt_stage2_pdd_ladder_row_lean(lr: &Stage2LagrangePddLadderRowRat) -> String {{
    let top_s = match lr.top_pdd {{
        None => "none".to_string(),
        Some((m, k, c, d)) => format!("some ({{}}, {{}}, {{}}, {{}})", m, k, c, d),
    }};
    let bkts: Vec<String> = lr.buckets.iter().map(fmt_stage2_pdd_bucket_lean).collect();
    format!("⟨{{}}, {{}}, [{{}}]⟩", lr.g_top, top_s, bkts.join(", "))
}}

fn emit_staged_cells_w17_quartic_lean(
    n: usize,
    m_h: usize,
    m_grid: usize,
    shift_den: usize,
    dmax_tab: &[u64],
    genum_entries: &[(usize, usize, usize)],
    cone_v3_entries: &[(usize, usize, usize)],
    calc_meta: &[(&str, bool, u64, u64, u64, u64, u64, u64, &str)],
    rpp_section: &str,
    td: &W17TrackDivResult,
) -> String {{
    let k = n + 1;
    let mod_name = format!("LonelyRunner.StagedCellsW17Quartic{{}}", k);
    let slug = format!("{{}}_G_quartic_baseLcm", n);
    let cap_table_expr = format!("GenumCapsW15R6.genumCaps{{}}_w15", n);
    let cone_expr = format!("RelationCapsSpecConeV3.scCapConeV3_{{}}", n);
    let cone_thm = format!("RelationCapsSpecConeV3.rankR_det_le_scCapConeV3_{{}}", n);

    let mut out: Vec<String> = Vec::new();
    out.push("module".to_string());
    out.push(String::new());
    out.push("public import Mathlib".to_string());
    out.push("public import LonelyRunner.Sieve.QuarticColoopBridge".to_string());
    out.push("public import LonelyRunner.Sieve.GenumCapsW15R6".to_string());
    out.push("public import LonelyRunner.Sieve.RelationCapsSpecConeV3".to_string());
    out.push(String::new());
    out.push("@[expose] public section".to_string());
    out.push(String::new());
    out.push("/-!".to_string());
    out.push(format!(
        "# Pure-Kernel Wave D4 `Mix(.50, 1/4)` + `Coloop λ-Shift` + `Vor2D` + `Lagrange-(C, E')` Certificates (`k = {{}}`, `n = {{}}`, Track `G`)",
        k, n
    ));
    out.push(String::new());
    out.push(format!(
        "Generated deterministically by `scripts/emit_w17_quartic_k18_19.py` (`k = {{}}`, `n = {{}}`).",
        k, n
    ));
    out.push("Stacks ALL Campaign D breakthroughs via `QuarticColoopBridge.lean`, `RelationCapsSpecConeV3.lean`, and `GenumCapsW15R6.lean`:".to_string());
    out.push("- `Mix(.50, 1/4)` quartic speed-weight metric (`q(u) = 1 + u^(1/4)`, `Q_max = 2`, `w_max = 1/2`),".to_string());
    out.push(format!(
        "- Breakthrough #1: `Coloop λ-Shift R++` (`checkRppColoopQuarticLevelQ`, `M_H = {{}}`, `M = {{}}`),",
        m_h, m_grid
    ));
    out.push("- Exact 1-variable calculus `H_W` (`checkQuarticBotCalculusPos` / `checkQuarticBotCalculusNeg`),".to_string());
    out.push("- `Voronoi2DPooling` (`vor2dCert16` + 7-candidate `ρ`-swept PAV lower envelope),".to_string());
    out.push("- Breakthrough #2: 100% Stage-2 CLOSED via `Lagrange-(C, E')` + `Subset-GCD Dmax` + `W`-coupled `th2QuarticW` + `PddWaste`,".to_string());
    out.push(format!(
        "- Caps: Pointwise `min({{}}, {{}})`,",
        cone_expr, cap_table_expr
    ));
    out.push(format!(
        "- Track `G` `baseLcm` (`D = {{}}`, analytic `log B` ONLY, zero `+PP`/`+Cherry`): `B_scen = {{:.4}}`, `B_target = {{:.4}}` (`{{}}` `W`-intervals).",
        td.divisor_d, td.b_scen.to_f64(), td.b_target.to_f64(), td.intervals.len()
    ));
    out.push(String::new());
    out.push("All proofs are purely kernel-checked (`decide +kernel`), zero `sorry`, zero `native_decide`,".to_string());
    out.push("and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.".to_string());
    out.push("-/".to_string());
    out.push(String::new());
    out.push(format!("namespace {{}}", mod_name));
    out.push(String::new());
    out.push("open scoped BigOperators Matrix".to_string());
    out.push("open LonelyRunner".to_string());
    out.push("open LonelyRunner.WeightedRounding".to_string());
    out.push("open LonelyRunner.Staged".to_string());
    out.push("open LonelyRunner.FlagGeometry".to_string());
    out.push("open LonelyRunner.PddWaste".to_string());
    out.push("open LonelyRunner.LinearMetricW".to_string());
    out.push("open LonelyRunner.Hkz3Pooling".to_string());
    out.push("open LonelyRunner.GenumCapsExtra".to_string());
    out.push("open LonelyRunner.Voronoi2DPooling".to_string());
    out.push("open LonelyRunner.ColoopLambdaShift".to_string());
    out.push("open LonelyRunner.QuarticSharpCore".to_string());
    out.push("open LonelyRunner.QuarticColoopBridge".to_string());
    out.push("open LonelyRunner.GenumCapsW15R6".to_string());
    out.push("open LonelyRunner.RelationCapsSpecConeV3".to_string());
    out.push(String::new());
    out.push("set_option exponentiation.threshold 8192".to_string());
    out.push(String::new());

    // §1 Cap definitions, audits, and subsetDmaxTable audit
    out.push(format!(
        "/-! ## §1  Pointwise-Min Caps (`{{}}` ∧ `{{}}`) & Subset-GCD `Dmax` Audit -/",
        cone_expr, cap_table_expr
    ));
    out.push(String::new());
    out.push("section CapAudits".to_string());
    out.push(String::new());
    out.push(format!("def capW17_{{}} (r a : ℕ) : ℕ :=", n));
    out.push(format!("  min ({{}} r a) (capFromList {{}} {{}} r a)", cone_expr, cap_table_expr, cone_expr));
    out.push(String::new());
    out.push(format!("theorem hasCapSound_capW17_{{}}", n));
    out.push(format!("    (hcone : HasCapSound {{}} {{}})", n, cone_expr));
    out.push(format!("    (hgen : GenumCaps.HasRelationCellCaps {{}} {{}}) :", n, cap_table_expr));
    out.push(format!("    HasCapSound {{}} capW17_{{}} :=", n, n));
    out.push("  hasCapSound_min hcone (hasCapSound_of_hasRelationCellCaps hgen hcone)".to_string());
    out.push(String::new());
    let dmax_s: Vec<String> = dmax_tab.iter().map(|d| d.to_string()).collect();
    out.push(format!(
        "theorem subsetDmax_{{}}_audit : subsetDmaxTable {{}} = [{{}}] := rfl",
        n, n, dmax_s.join(", ")
    ));
    out.push(String::new());
    for &(r, a, mg) in genum_entries {{
        out.push(format!(
            "theorem capAudit_{{}}_w15_r{{}}_a{{}} : GenumCaps.cellMaxg? {{}} {{}} {{}} = some {{}} := rfl",
            n, r, a, cap_table_expr, r, a, mg
        ));
    }}
    out.push(String::new());
    let cone_checks: Vec<String> = cone_v3_entries
        .iter()
        .map(|&(r, a, sc)| format!("({{}} {{}} {{}} == {{}})", cone_expr, r, a, sc))
        .collect();
    out.push(format!("theorem scCapConeV3_{{}}_audit :", n));
    out.push(format!("    [{{}}].all id = true := by", cone_checks.join(", ")));
    out.push("  decide +kernel".to_string());
    out.push(String::new());
    out.push(format!(
        "/-- Direct pure-kernel bridge to `{{}}` (`4 ≤ r ≤ 11`, `r + 1 ≤ a ≤ {{}}`). -/",
        cone_thm, n
    ));
    out.push(format!("abbrev scCapConeV3_{{}}_sound :=", n));
    out.push(format!("  @{{}}", cone_thm));
    out.push(String::new());
    out.push("end CapAudits".to_string());
    out.push(String::new());

    // §1b Stage-2 Extensions: ρ-coupled T3w & multi-bucket dyadic PDD ladder
    out.push("/-! ## §1b  Stage-2 Extensions (`ρ`-Coupled `T3w` & Multi-Bucket Dyadic PDD Ladder) -/".to_string());
    out.push(String::new());
    out.push("section Stage2Extensions".to_string());
    out.push(String::new());
    out.push(r#"theorem theorem_G_T3w_of_qC {{n : ℕ}} {{v : Fin n → ℕ}} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (S C : Finset (Fin n))
    {{R R_δ ML qC : ℝ}} (hR0 : 0 ≤ R) (hRR : R ≤ R_δ)
    (hqC : ∀ k ∈ C, q k ≤ qC)
    (hmargin : ∃ θ ∈ V,
      (∀ k, k ∉ S → k ∉ C →
        1 / ((n : ℝ) + 1) +
          R_δ * Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            dist1 (θ k)) ∧
      (∀ k ∈ C, ML ≤ dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)))
    (hC : C.Nonempty → Real.sqrt qC * R_δ ≤ ML - 1 / ((n : ℝ) + 1))
    (hS : S.Nonempty → Real.sqrt 2 * R_δ ≤ 1 / 2 - 1 / ((n : ℝ) + 1))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2) :
    False := by
  rcases hmargin with ⟨θ, hθV, hθ_out, hθ_C, hθ_S⟩
  refine theorem_G_T1 hv q hq hq2 V hvV S hR0 hRR ⟨θ, hθV, ?_, hθ_S⟩ hS hround
  intro k hkS
  by_cases hkC : k ∈ C
  · set L := V ⊓ wOrthogonal q (fun i => (v i : ℝ))
    have hRδ0 : 0 ≤ R_δ := le_trans hR0 hRR
    have hqh_le : q k * leverageScore q hq L k ≤ qC := by
      calc q k * leverageScore q hq L k
          ≤ q k * 1 := mul_le_mul_of_nonneg_left (leverageScore_le_one q hq L k) (hq k).le
        _ = q k := mul_one _
        _ ≤ qC := hqC k hkC
    have hsqrt_le : Real.sqrt (q k * leverageScore q hq L k) ≤ Real.sqrt qC :=
      Real.sqrt_le_sqrt hqh_le
    have h1 : R_δ * Real.sqrt (q k * leverageScore q hq L k) ≤ ML - 1 / ((n : ℝ) + 1) := by
      calc R_δ * Real.sqrt (q k * leverageScore q hq L k)
          ≤ R_δ * Real.sqrt qC := mul_le_mul_of_nonneg_left hsqrt_le hRδ0
        _ = Real.sqrt qC * R_δ := mul_comm _ _
        _ ≤ ML - 1 / ((n : ℝ) + 1) := hC ⟨k, hkC⟩
    have h2 := hθ_C k hkC
    linarith
  · exact hθ_out k hkS hkC

theorem speedWeightQuartic_le_qC_of_share {{n M : ℕ}} (hM : 0 < M)
    {{u : Fin n → ℝ}} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {{C : Finset (Fin n)}} {{W_hi rho_hi : ℚ}}
    (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    (hρ_le : classWeightShareQuartic u C ≤ (rho_hi : ℝ))
    (hρ_nn : (0 : ℚ) ≤ rho_hi) :
    ∀ i ∈ C, speedWeightQuartic (u i) ≤
      (qQuarticOfWUpQ M (min (1 / 2 : ℚ) (rho_hi * W_hi)) : ℝ) := by
  intro i hi
  have hW_pos_R : 0 < totalWQuartic u := by
    have hsingle : rppWQuartic (u i) ≤ totalWQuartic u :=
      Finset.single_le_sum (fun j _ => rppWQuartic_nonneg (u j)) (Finset.mem_univ i)
    have hwi_pos : 0 < rppWQuartic (u i) := by
      unfold rppWQuartic
      exact div_pos (sq_pos_of_pos (hu i).1) (speedWeightQuartic_pos (u i))
    linarith
  have hsum_le : ∑ s ∈ C, rppWQuartic (u s) ≤ (rho_hi : ℝ) * (W_hi : ℝ) := by
    have h1 : (∑ s ∈ C, rppWQuartic (u s)) / totalWQuartic u ≤ (rho_hi : ℝ) := hρ_le
    have h2 : ∑ s ∈ C, rppWQuartic (u s) ≤ (rho_hi : ℝ) * totalWQuartic u :=
      (div_le_iff₀ hW_pos_R).mp h1
    exact h2.trans (mul_le_mul_of_nonneg_left hW_hi (by exact_mod_cast hρ_nn))
  have hwi_le_sum : rppWQuartic (u i) ≤ ∑ s ∈ C, rppWQuartic (u s) :=
    Finset.single_le_sum (fun s _ => rppWQuartic_nonneg (u s)) hi
  have hwi_le_half : rppWQuartic (u i) ≤ (1 / 2 : ℝ) :=
    (rppWQuartic_bounds (hu i).1.le (hu i).2).2
  set wCap : ℚ := min (1 / 2 : ℚ) (rho_hi * W_hi)
  have hwi_le_cap : rppWQuartic (u i) ≤ (wCap : ℝ) := by
    rw [show (wCap : ℝ) = min ((1 / 2 : ℚ) : ℝ) ((rho_hi * W_hi : ℚ) : ℝ) by
      simp [wCap]]
    push_cast
    exact le_min hwi_le_half (hwi_le_sum.trans hsum_le)
  have ht0 : 0 ≤ qdrtPos (u i) := (qdrtPos_pos (hu i).1).le
  have ht1 : qdrtPos (u i) ≤ 1 := (qdrtPos_mono (hu i).2).trans_eq qdrtPos_one
  rw [speedWeightQuartic_eq_T_qdrt (u i)]
  rw [rppWQuartic_eq_rppWQuarticT (hu i).1.le] at hwi_le_cap
  exact speedWeightQuarticT_le_qQuarticOfWUpQ hM ht0 ht1 hwi_le_cap

def checkStage2RhoT3wDmaxRowQ (n j k a shiftDen M dMax : ℕ) (W_hi Fj : ℚ) : Bool :=
  let num : ℕ := shiftDen * j + a
  let den : ℕ := shiftDen * (n + 1) - num
  let th2 : ℚ := th2QuarticW M j W_hi Fj 1
  let wCap : ℚ := min (1 / 2 : ℚ) ((dMax : ℚ) ^ 2 * th2 * W_hi)
  let qC : ℚ := qQuarticOfWUpQ M wCap
  decide (1 ≤ j ∧ 2 ≤ k ∧ k < n ∧ 1 ≤ dMax ∧ 0 < shiftDen ∧ 0 < M ∧
    num + 2 * shiftDen < shiftDen * (n + 1) ∧ 0 ≤ th2 ∧ 0 < W_hi) &&
  decide (qC * ((num : ℚ) ^ 2) * (((k + 1 : ℕ) : ℚ) ^ 2) ≤
    (((n - k : ℕ) : ℚ) ^ 2) * ((den : ℚ) ^ 2))

theorem stage2_rhoT3w_dmax_margin {{n j k a shiftDen M dMax : ℕ}} {{W_hi Fj : ℚ}}
    (hchk : checkStage2RhoT3wDmaxRowQ n j k a shiftDen M dMax W_hi Fj = true) :
    let th2 : ℚ := th2QuarticW M j W_hi Fj 1
    let qC : ℚ := qQuarticOfWUpQ M (min (1 / 2 : ℚ) ((dMax : ℚ) ^ 2 * th2 * W_hi))
    Real.sqrt (qC : ℝ) * (RqQ shiftDen n j a : ℝ) ≤
      1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
  unfold checkStage2RhoT3wDmaxRowQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨_, _, hkn, _, hQpos, _, hden2, _, _⟩, hineq⟩
  set num : ℕ := shiftDen * j + a
  set den : ℕ := shiftDen * (n + 1) - num
  set th2 : ℚ := th2QuarticW M j W_hi Fj 1
  set qC : ℚ := qQuarticOfWUpQ M (min (1 / 2 : ℚ) ((dMax : ℚ) ^ 2 * th2 * W_hi))
  have hQ_posR : (0 : ℝ) < (shiftDen : ℝ) := Nat.cast_pos.mpr hQpos
  have hden_posN : 0 < den := by omega
  have hden_posR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_posN
  have hnp1_posR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hkp1_posR : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hRq_eq : (RqQ shiftDen n j a : ℝ) = (num : ℝ) / (((n : ℝ) + 1) * (den : ℝ)) := by
    unfold RqQ deltaqQ gq denQ
    push_cast
    have hden_cast : (den : ℝ) = (shiftDen : ℝ) * ((n : ℝ) + 1) - ((shiftDen : ℝ) * (j : ℝ) + (a : ℝ)) := by
      have hle : num ≤ shiftDen * (n + 1) := by omega
      have h := Nat.cast_sub (R := ℝ) hle
      simp only [num, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h ⊢
      linarith
    have hdenQ_eq : (n : ℝ) + 1 - (j : ℝ) - (a : ℝ) / (shiftDen : ℝ) = (den : ℝ) / (shiftDen : ℝ) := by
      rw [hden_cast]; field_simp [hQ_posR.ne']; ring
    rw [hdenQ_eq]
    have hnum_cast : (num : ℝ) = (shiftDen : ℝ) * (j : ℝ) + (a : ℝ) := by
      simp [num]
    rw [hnum_cast]
    field_simp [hQ_posR.ne', hden_posR.ne', hnp1_posR.ne']
    linarith [hden_cast]
  have hrhs_eq : 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1) =
      (((n - k : ℕ) : ℝ)) / (((k : ℝ) + 1) * ((n : ℝ) + 1)) := by
    have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
    rw [hsub]; field_simp [hkp1_posR.ne', hnp1_posR.ne']; ring
  have hqC_nn : (0 : ℝ) ≤ (qC : ℝ) := by exact_mod_cast (qQuarticOfWUpQ_pos M _).le
  have hineqR : (qC : ℝ) * (num : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 ≤
      (((n - k : ℕ) : ℝ) ^ 2) * (den : ℝ) ^ 2 := by
    have h := Rat.cast_le (K := ℝ).mpr hineq
    push_cast at h
    exact h
  have hsq_le : (Real.sqrt (qC : ℝ) * (RqQ shiftDen n j a : ℝ)) ^ 2 ≤
      (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)) ^ 2 := by
    rw [hRq_eq, hrhs_eq, mul_pow, Real.sq_sqrt hqC_nn, div_pow, div_pow, ← mul_div_assoc]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hineqR, sq_nonneg ((n : ℝ) + 1)]
  have hrhs_nn : 0 ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
    rw [hrhs_eq]; positivity
  nlinarith [sq_nonneg (Real.sqrt (qC : ℝ) * (RqQ shiftDen n j a : ℝ) -
    (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1))),
    mul_nonneg (Real.sqrt_nonneg (qC : ℝ)) (by rw [hRq_eq]; positivity : 0 ≤ (RqQ shiftDen n j a : ℝ))]

structure Stage2RhoT3wPddRow where
  Gp : ℕ
  m_c : ℕ
  k_c : ℕ
  c_c : ℕ
  d_c : ℕ
  deriving DecidableEq, Repr

def checkPddLogCertQ (k N_Q : ℕ) (facs : List (ℕ × ℕ)) (gVal : ℕ) (bThresh : ℚ)
    (m_c k_c c_c d_c : ℕ) : Bool :=
  let pddN : ℕ := gVal ^ (k - 1) * N_Q * pddBonusList facs k
  decide (2 ≤ k ∧ 1 ≤ gVal ∧ 0 < d_c ∧ 0 < pddN) &&
  decide (bThresh + ((k_c * c_c : ℕ) : ℚ) / (d_c : ℚ) ≤ (m_c : ℚ)) &&
  decide (13591409143 ^ m_c * d_c ^ k_c <
    pddN * 5000000000 ^ m_c * (c_c + d_c) ^ k_c)

def checkStage2RhoT3wPddRowQ (n j k a shiftDen M N_Q : ℕ) (facs : List (ℕ × ℕ))
    (W_hi Fj B0 : ℚ) (row : Stage2RhoT3wPddRow) : Bool :=
  decide (2 ≤ row.Gp) &&
  checkPddLogCertQ k N_Q facs row.Gp B0 row.m_c row.k_c row.c_c row.d_c &&
  checkStage2RhoT3wDmaxRowQ n j k a shiftDen M (row.Gp - 1) W_hi Fj

theorem pdd_log_gt_of_checkPddLogCertQ {{n k D N_Q gVal m_c k_c c_c d_c : ℕ}}
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : ∏ q ∈ Q, q = N_Q)
    (facs : List (ℕ × ℕ)) (hfacs : checkDvdFacs D facs = true)
    (hdvd : D * (∏ q ∈ Q, q) ∣ speedProd v)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {{bThresh : ℚ}} (hd_ge : gVal ≤ C.gcd v)
    (hchk : checkPddLogCertQ k N_Q facs gVal bThresh m_c k_c c_c d_c = true) :
    (bThresh : ℝ) < Real.log (speedProd v : ℝ) := by
  unfold checkPddLogCertQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hk2, hg1, hdc_pos, hpddN_pos⟩, hB_le⟩, hpow_lt⟩
  have hD1 : 1 ≤ D := (checkDvdFacs_sound hfacs).1
  have hd1 : 1 ≤ C.gcd v := by omega
  have hbonus_eq : pddBonusProd D C.card = pddBonusList facs k := by
    rw [hk_eq]; exact pddBonusProd_eq_of_facs hfacs k
  have hpdd_log := pdd_log_speedProd v hv D hD1 Q hQ hdvd (C.gcd v) hd1 C
    (fun i hi => Finset.gcd_dvd hi) (by omega)
  rw [hNQ, hbonus_eq, hk_eq] at hpdd_log
  have hlog_pddN : (bThresh : ℝ) < Real.log ((gVal ^ (k - 1) * N_Q * pddBonusList facs k : ℕ) : ℝ) := by
    have h1 := log_rat_gt_of_cert_sub_lin m_c k_c c_c d_c
      (gVal ^ (k - 1) * N_Q * pddBonusList facs k) 1 bThresh hdc_pos hpddN_pos one_pos
      hB_le (by simpa using hpow_lt)
    simpa using h1
  have hg_pos : (0 : ℝ) < (gVal : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNB_pos : (0 : ℕ) < N_Q * pddBonusList facs k := by
    rcases Nat.eq_zero_or_pos (N_Q * pddBonusList facs k) with h0 | hp
    · rw [mul_assoc, h0, mul_zero] at hpddN_pos; omega
    · exact hp
  have hNB_ne : ((N_Q * pddBonusList facs k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNB_pos.ne'
  have hg_ne : ((gVal ^ (k - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hlog_split :
      Real.log ((gVal ^ (k - 1) * N_Q * pddBonusList facs k : ℕ) : ℝ) =
      Real.log ((N_Q * pddBonusList facs k : ℕ) : ℝ) + ((k : ℝ) - 1) * Real.log (gVal : ℝ) := by
    have heq : gVal ^ (k - 1) * N_Q * pddBonusList facs k =
        (N_Q * pddBonusList facs k) * gVal ^ (k - 1) := by ring
    rw [heq, Nat.cast_mul, Real.log_mul hNB_ne hg_ne, Nat.cast_pow, Real.log_pow,
      Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  have hlog_mono : ((k : ℝ) - 1) * Real.log (gVal : ℝ) ≤
      ((k : ℝ) - 1) * Real.log ((C.gcd v : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hg_pos (by exact_mod_cast hd_ge))
      (by have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2; linarith)
  linarith

structure Stage2LagrangePddBucket where
  dLo : ℕ
  dHi : ℕ
  bLower : ℚ
  m_c : ℕ
  k_c : ℕ
  c_c : ℕ
  d_c : ℕ
  lagBound : ℚ
  isSharp : Bool
  splitCerts : List Stage2LagrangeSplitCert
  lamHi : ℚ
  uCert : RatLogCert
  deriving DecidableEq, Repr

structure Stage2LagrangePddLadderRow where
  gTop : ℕ
  topPdd : Option (ℕ × ℕ × ℕ × ℕ)
  buckets : List Stage2LagrangePddBucket
  deriving DecidableEq, Repr

def checkPddLadderBucketsQ (n k r j M N_Q : ℕ) (facs : List (ℕ × ℕ))
    (W_lo W_hi Fj B_tgt : ℚ) (curD gTop : ℕ) : List Stage2LagrangePddBucket → Bool
  | [] => decide (gTop ≤ curD)
  | b :: rest =>
    let th2 : ℚ := th2QuarticW M j W_hi Fj 1
    let rho_hi : ℚ := (b.dHi : ℚ) ^ 2 * th2
    let xU : ℚ := b.lagBound * b.lamHi ^ n
    let pddOk : Bool :=
      if b.dLo ≤ 1 then decide (b.bLower ≤ B_tgt)
      else checkPddLogCertQ k N_Q facs b.dLo b.bLower b.m_c b.k_c b.c_c b.d_c
    decide (b.dLo ≤ curD ∧ curD ≤ b.dHi ∧ 0 ≤ th2 ∧ 0 < b.lagBound ∧ 0 < b.lamHi) &&
    pddOk &&
    checkStage2LagrangeSplitsQ n k r W_lo W_hi rho_hi b.isSharp b.lagBound b.splitCerts &&
    checkRatLogCert 1 xU b.bLower b.uCert &&
    checkPddLadderBucketsQ n k r j M N_Q facs W_lo W_hi Fj B_tgt (b.dHi + 1) gTop rest

def checkStage2LagrangePddLadderRowQ (n k r j M N_Q : ℕ) (facs : List (ℕ × ℕ))
    (W_lo W_hi Fj B0 B_tgt : ℚ) (row : Stage2LagrangePddLadderRow) : Bool :=
  let topOk : Bool := match row.topPdd with
    | none => decide (n - k < (subsetDmaxTable n).length ∧
        row.gTop = (subsetDmaxTable n).getD (n - k) 1 + 1)
    | some (mT, kT, cT, dT) => checkPddLogCertQ k N_Q facs row.gTop B0 mT kT cT dT
  decide (2 ≤ k ∧ 2 ≤ row.gTop) && topOk &&
  checkPddLadderBucketsQ n k r j M N_Q facs W_lo W_hi Fj B_tgt 1 row.gTop row.buckets

theorem exists_bucket_of_checkPddLadderBucketsQ {{n k r j M N_Q : ℕ}} {{facs : List (ℕ × ℕ)}}
    {{W_lo W_hi Fj B_tgt : ℚ}} :
    ∀ {{buckets : List Stage2LagrangePddBucket}} {{curD gTop d : ℕ}},
      curD ≤ d → d < gTop →
      checkPddLadderBucketsQ n k r j M N_Q facs W_lo W_hi Fj B_tgt curD gTop buckets = true →
      ∃ b ∈ buckets, b.dLo ≤ d ∧ d ≤ b.dHi ∧
        (if b.dLo ≤ 1 then b.bLower ≤ B_tgt
          else checkPddLogCertQ k N_Q facs b.dLo b.bLower b.m_c b.k_c b.c_c b.d_c = true) ∧
        checkStage2LagrangeDmaxRowQ n k r j M b.dHi W_lo W_hi Fj b.bLower
          ⟨b.lagBound, b.isSharp, b.splitCerts, b.lamHi, b.uCert⟩ = true
  | [], curD, gTop, d, hd_lo, hd_hi, hchk => by
    unfold checkPddLadderBucketsQ at hchk
    simp only [decide_eq_true_eq] at hchk
    omega
  | b :: rest, curD, gTop, d, hd_lo, hd_hi, hchk => by
    unfold checkPddLadderBucketsQ at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hdlo_le, _, hth_nn, hlag_pos, hlam_pos⟩, hpdd_ok⟩, hsplits⟩, hcert⟩, hrest⟩
    by_cases hle : d ≤ b.dHi
    · refine ⟨b, List.mem_cons_self, le_trans hdlo_le hd_lo, hle, ?_, ?_⟩
      · by_cases h1 : b.dLo ≤ 1
        · simp only [h1, ↓reduceIte] at hpdd_ok ⊢
          exact of_decide_eq_true hpdd_ok
        · simp only [h1, ↓reduceIte] at hpdd_ok ⊢
          exact hpdd_ok
      · unfold checkStage2LagrangeDmaxRowQ
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hth_nn, hlag_pos, hlam_pos⟩, hsplits⟩, hcert⟩
    · rcases exists_bucket_of_checkPddLadderBucketsQ (by omega) hd_hi hrest with
        ⟨b', hb', h1, h2, h3, h4⟩
      exact ⟨b', List.mem_cons_of_mem _ hb', h1, h2, h3, h4⟩

theorem stage2_lagrange_pddLadder_closed {{n k r m j M D N_Q : ℕ}}
    (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : ∏ q ∈ Q, q = N_Q)
    (facs : List (ℕ × ℕ)) (hfacs : checkDvdFacs D facs = true)
    (hdvd : D * (∏ q ∈ Q, q) ∣ speedProd v)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun i => (v i : ℝ)) (fun l i => (z l i : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i₁ i₂ : Fin (n - 1)⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ l : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {{i : Fin (n - 1) | i < l}}))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => (h a i : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ i : Fin n, h a i * z ⟨l.1, by omega⟩ i = 0)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {{W_lo W_hi Fj B0 B_tgt : ℚ}} {{D_cell : ℝ}} {{row : Stage2LagrangePddLadderRow}}
    (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj 1 : ℝ))
    (hlam_all : ∀ b ∈ row.buckets, D_cell / (∏ i : Fin m, wNormSq
      (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) ≤ (b.lamHi : ℝ))
    (hd_top : row.topPdd = none → C.gcd v ≤ (subsetDmaxTable n).getD (n - k) 1)
    (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (hlog_lb : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    (hchk : checkStage2LagrangePddLadderRowQ n k r j M N_Q facs W_lo W_hi Fj B0 B_tgt row = true) :
    False := by
  unfold checkStage2LagrangePddLadderRowQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hk2, _⟩, htop_ok⟩, hbuckets⟩
  by_cases hge : row.gTop ≤ C.gcd v
  · cases htp : row.topPdd with
    | none =>
      rw [htp] at htop_ok
      simp only [decide_eq_true_eq] at htop_ok
      have hdle := hd_top htp
      omega
    | some tc =>
      rcases tc with ⟨mT, kT, cT, dT⟩
      rw [htp] at htop_ok
      have hlt := pdd_log_gt_of_checkPddLogCertQ v hv Q hQ hNQ facs hfacs hdvd C hk_eq hge htop_ok
      linarith
  · have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
    have hd_pos : 1 ≤ C.gcd v := by
      rcases hC_ne with ⟨i₀, hi₀⟩
      exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hi₀) (hv i₀)
    rcases exists_bucket_of_checkPddLadderBucketsQ hd_pos (by omega) hbuckets with
      ⟨b, hb_mem, hdlo_le, hdhi_ge, hpdd_ok, hdrow_ok⟩
    have hb_lb : (b.bLower : ℝ) ≤ Real.log (speedProd v : ℝ) := by
      by_cases h1 : b.dLo ≤ 1
      · simp only [h1, ↓reduceIte] at hpdd_ok
        exact (Rat.cast_le (K := ℝ).mpr hpdd_ok).trans hlog_lb
      · simp only [h1, ↓reduceIte] at hpdd_ok
        exact (pdd_log_gt_of_checkPddLogCertQ v hv Q hQ hNQ facs hfacs hdvd C hk_eq
          hdlo_le hpdd_ok).le
    let drow : Stage2LagrangeDmaxRow := ⟨b.lagBound, b.isSharp, b.splitCerts, b.lamHi, b.uCert⟩
    exact stage2_lagrange_dmax_closed (row := drow) hn hmr v hv k₀ hmax z hdet bStar horth hgs
      h hh_li hh_v hh_z C hk_eq hD_nn hdetH_le hW_lo hW_hi hdhi_ge hshare
      (hlam_all b hb_mem) hb_lb hdrow_ok"#.to_string());
    out.push(String::new());
    out.push("end Stage2Extensions".to_string());
    out.push(String::new());

    // Collect only used calculus bases
    let mut used_ctags: BTreeSet<String> = BTreeSet::new();
    for iv in &td.intervals {{
        for se in &iv.schur_entries {{
            used_ctags.insert(se.ctag.clone());
        }}
    }}

    // §2 Exact 1-variable calculus H_W certificates
    out.push("/-! ## §2  Exact 1-Variable Calculus `H_W` Certificates (`QuarticCalcPosCert` / `QuarticCalcNegCert`) -/".to_string());
    out.push(String::new());
    out.push("section CalcCerts".to_string());
    out.push(String::new());
    let calc_map: HashMap<&str, &(&str, bool, u64, u64, u64, u64, u64, u64, &str)> =
        calc_meta.iter().map(|row| (row.0, row)).collect();
    for tag in &used_ctags {{
        let &(_, is_pos, b_num, b_den, cb_num, cb_den, ci_num, ci_den, lcert) = calc_map[tag.as_str()];
        let ok_name = format!("quarticCalcOk_{{}}_{{}}", n, tag);
        let chk_fn = if is_pos {{ "checkQuarticBotCalculusPos" }} else {{ "checkQuarticBotCalculusNeg" }};
        out.push(format!(
            "theorem {{}} : {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} = true := by",
            ok_name, chk_fn, n, b_num, b_den, cb_num, cb_den, ci_num, ci_den, lcert
        ));
        out.push("  decide +kernel".to_string());
        out.push(String::new());
    }}
    out.push("end CalcCerts".to_string());
    out.push(String::new());

    // §2b RppColoopQuarticSlices
    out.push(rpp_section.to_string());

    // §3 Staged Certificates
    out.push(format!(
        "/-! ## §3  Track `G` (`{{}}` ∧ `{{}}`) / Divisor `baseLcm` (`B_scen = {{:.4}}`, `B_target = {{:.4}}`, `{{}}` intervals) -/",
        cone_expr, cap_table_expr, td.b_scen.to_f64(), td.b_target.to_f64(), td.intervals.len()
    ));
    out.push(String::new());
    out.push(format!("section Track_{{}}", slug));
    out.push(String::new());

    out.push(format!("def B_scen_{{}} : ℚ := {{}}", slug, fmt_rat_big(&td.b_scen)));
    out.push(format!("def B_target_{{}} : ℚ := {{}}", slug, fmt_rat_big(&td.b_target)));
    out.push(format!(
        "theorem B_scen_le_target_{{}} : B_scen_{{}} ≤ B_target_{{}} := by decide +kernel",
        slug, slug, slug
    ));
    out.push(String::new());

    let facs_s: Vec<String> = td.facs.iter().map(|(p, e)| format!("({{}}, {{}})", p, e)).collect();
    out.push(format!("def facs_{{}} : List (ℕ × ℕ) := [{{}}]", slug, facs_s.join(", ")));
    out.push(format!(
        "theorem facs_{{}}_ok : PddWaste.checkDvdFacs {{}} facs_{{}} = true := by decide +kernel",
        slug, td.divisor_d, slug
    ));
    out.push(String::new());

    for pv in &td.prime_variants {{
        let pslug = format!("{{}}_{{}}", slug, pv.name);
        let p_str: Vec<String> = pv.primes.iter().map(|p| p.to_string()).collect();
        let (mc, kc, cc, dc, ref nc) = pv.cert_sub;
        out.push(format!("def primes_{{}} : List ℕ := [{{}}]", pslug, p_str.join(", ")));
        out.push(format!("def modulus_{{}} : ℕ := {{}}", pslug, nc));
        out.push(format!("def primeCert_{{}} : W17QuarticPrimeCert :=", pslug));
        out.push(format!(
            "  ⟨{{}}, B_target_{{}}, primes_{{}}, {{}}, {{}}, {{}}, {{}}, modulus_{{}}⟩",
            td.divisor_d, slug, pslug, mc, kc, cc, dc, pslug
        ));
        out.push(format!(
            "theorem primeCert_{{}}_ok : primeCert_{{}}.check = true := by",
            pslug, pslug
        ));
        out.push("  decide +kernel".to_string());
        out.push(String::new());
    }}
    let primary_pslug = format!("{{}}_{{}}", slug, td.prime_variants[0].name);
    let primary_nq: BigUint = td.prime_variants[0]
        .primes
        .iter()
        .fold(BigUint::one(), |acc, &p| acc.mul_u64(p));
    out.push(format!("def NQ_{{}} : ℕ := {{}}", slug, primary_nq));
    out.push(format!(
        "theorem NQ_{{}}_eq : (∏ q ∈ primes_{{}}.toFinset, q) = NQ_{{}} := by decide +kernel",
        slug, primary_pslug, slug
    ));
    out.push(String::new());

    let bn_idx = td
        .intervals
        .iter()
        .enumerate()
        .max_by(|(_, a), (_, b)| a.b_scen.cmp(&b.b_scen))
        .map(|(idx, _)| idx)
        .unwrap_or(0);
    let mut iv_defs: Vec<(Q128, Q128, String, String)> = Vec::new();

    for (iidx, iv) in td.intervals.iter().enumerate() {{
        let islug = format!("{{}}_i{{}}", slug, iidx);
        let wl_s = fmt_q128(iv.w_lo);
        let wh_s = fmt_q128(iv.w_hi);

        for se in &iv.schur_entries {{
            let &(_, is_pos, _, _, _, _, _, _, _) = calc_map[se.ctag.as_str()];
            let ok_name = format!("quarticCalcOk_{{}}_{{}}", n, se.ctag);
            let h_s = fmt_rat_big(&se.h_val);
            let sthm = format!("schurQuartic_{{}}_r{{}}", islug, se.r);
            match se.kind {{
                CertKindTwoSided::DirectW {{ fac_num, fac_den }} => {{
                    out.push(format!("theorem {{}} :", sthm));
                    out.push(format!("    ∀ (u : Fin {{}} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →", n));
                    out.push(format!("      (({{}} : ℚ) : ℝ) ≤ totalWQuartic u → totalWQuartic u ≤ (({{}} : ℚ) : ℝ) →", wl_s, wh_s));
                    out.push(format!("      (({{}} : ℚ) : ℝ) * (∏ i : Fin {{}}, u i) ^ ((2 : ℝ) / (({{}} : ℕ) : ℝ)) ≤", h_s, n, n));
                    out.push(format!("        totalWQuartic u * ∏ j : Fin {{}}, speedWeightQuartic (u ⟨{{}} + j.1, by omega⟩) := by", n - se.r, se.r));
                    if is_pos {{
                        out.push("  intro u hu0 hu hWlo _hWhi".to_string());
                        out.push(format!(
                            "  exact direct_W_quartic_pos_of_calc (n := {{}}) (r := {{}}) (by omega) (by omega) (by omega) (W_lo := {{}}) (H_val := {{}}) (R_lo_num := {{}}) (R_lo_den := {{}}) {{}} (by decide +kernel) u hu0 hu hWlo",
                            n, se.r, wl_s, h_s, fac_num, fac_den, ok_name
                        ));
                    }} else {{
                        out.push("  intro u hu0 hu hWlo hWhi".to_string());
                        out.push(format!(
                            "  exact direct_W_quartic_neg_of_calc (n := {{}}) (r := {{}}) (by omega) (by omega) (by omega) (W_lo := {{}}) (W_hi := {{}}) (H_val := {{}}) (e_min_num := {{}}) (e_min_den := {{}}) {{}} (by decide +kernel) u hu0 hu hWlo hWhi",
                            n, se.r, wl_s, wh_s, h_s, fac_num, fac_den, ok_name
                        ));
                    }}
                    out.push(String::new());
                }}
                CertKindTwoSided::SchurWJensen {{ u0_num, u0_den, s2_num, s2_den, r_end_num, r_end_den }} => {{
                    out.push(format!("theorem {{}} :", sthm));
                    out.push(format!("    ∀ (u : Fin {{}} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →", n));
                    out.push(format!("      (({{}} : ℚ) : ℝ) ≤ totalWQuartic u → totalWQuartic u ≤ (({{}} : ℚ) : ℝ) →", wl_s, wh_s));
                    out.push(format!("      (({{}} : ℚ) : ℝ) * (∏ i : Fin {{}}, u i) ^ ((2 : ℝ) / (({{}} : ℕ) : ℝ)) ≤", h_s, n, n));
                    out.push(format!("        (∑ i : Fin {{}}, u i ^ 2) * ∏ j : Fin {{}}, speedWeightQuartic (u ⟨{{}} + 1 + j.1, by omega⟩) := by", n, n - 1 - se.r, se.r));
                    if is_pos {{
                        out.push("  intro u hu0 hu hWlo _hWhi".to_string());
                        out.push(format!(
                            "  exact schur_W_jensen_quartic_pos_of_calc (n := {{}}) (r := {{}}) (by omega) (by omega) (by omega) (W_lo := {{}}) (H_val := {{}}) (t0Num := {{}}) (t0Den := {{}}) (s2_lo_num := {{}}) (s2_lo_den := {{}}) (R_lo_num := {{}}) (R_lo_den := {{}}) {{}} (by decide +kernel) u hu0 hu hWlo",
                            n, se.r, wl_s, h_s, u0_num, u0_den, s2_num, s2_den, r_end_num, r_end_den, ok_name
                        ));
                    }} else {{
                        out.push("  intro u hu0 hu hWlo hWhi".to_string());
                        out.push(format!(
                            "  exact schur_W_jensen_quartic_neg_of_calc (n := {{}}) (r := {{}}) (by omega) (by omega) (by omega) (W_lo := {{}}) (W_hi := {{}}) (H_val := {{}}) (t0Num := {{}}) (t0Den := {{}}) (s2_lo_num := {{}}) (s2_lo_den := {{}}) (R_hi_num := {{}}) (R_hi_den := {{}}) {{}} (by decide +kernel) u hu0 hu hWlo hWhi",
                            n, se.r, wl_s, wh_s, h_s, u0_num, u0_den, s2_num, s2_den, r_end_num, r_end_den, ok_name
                        ));
                    }}
                    out.push(String::new());
                }}
            }}
        }}

        let cname = format!("cells_{{}}", islug);
        let cok = format!("{{}}_ok", cname);
        iv_defs.push((iv.w_lo, iv.w_hi, cname.clone(), cok.clone()));
        out.push(format!("def {{}} : List CellRowHkz3 := [", cname));
        let crows: Vec<String> = iv.cells.iter().map(fmt_cell_row_lean).collect();
        out.push(crows.join(",\\n"));
        out.push("]".to_string());
        out.push(String::new());
        emit_pred_list_split(
            &mut out,
            &cok,
            &cname,
            &format!("checkCellRowVor2D {{}} B_scen_{{}}", n, slug),
            iv.cells.len(),
            12,
        );

        // Emit complete pure-kernel Stage-2 Lagrange-(C, E') witness checks on the bottleneck slice
        if iidx == bn_idx {{
            if let Some(rd) = iv.rounds.last() {{
                if let Some(st) = rd.stages.last() {{
                    let sslug = format!("{{}}_s{{}}", islug, st.stage);
                    let pc_name = format!("prevCells_{{}}", sslug);
                    let bp_name = format!("bPrior_{{}}", sslug);
                    let lam_name = format!("lamList_{{}}", sslug);
                    out.push(format!("def {{}} : ℚ := {{}}", bp_name, fmt_rat_big(&st.b_prior)));
                    out.push(format!("def {{}} : List CellRowHkz3 := [", pc_name));
                    let pcrows: Vec<String> = st.cells_prev.iter().map(fmt_cell_row_lean).collect();
                    out.push(pcrows.join(",\\n"));
                    out.push("]".to_string());
                    out.push(String::new());
                    emit_pred_list_split(
                        &mut out,
                        &format!("{{}}_ok", pc_name),
                        &pc_name,
                        &format!("checkCellRowVor2D {{}} {{}}", n, bp_name),
                        st.cells_prev.len(),
                        12,
                    );
                    let lams_s: Vec<String> = st
                        .lam_list
                        .iter()
                        .map(|(r, q)| format!("({{}}, {{}})", r, fmt_rat_big(q)))
                        .collect();
                    out.push(format!("def {{}} : List (ℕ × ℚ) := [{{}}]", lam_name, lams_s.join(", ")));
                    emit_pred_list_split(
                        &mut out,
                        &format!("{{}}_ok", lam_name),
                        &pc_name,
                        &format!("checkCellRowLamHkz3 {{}}", lam_name),
                        st.cells_prev.len(),
                        14,
                    );
                    if !st.rho_t3w_dmax_rows.is_empty() {{
                        let rdm_name = format!("stage2RhoT3wDmax_{{}}", sslug);
                        out.push(format!(
                            "def {{}} : List (ℕ × ℕ × ℕ × ℕ × ℚ) := [",
                            rdm_name
                        ));
                        let rdmrows: Vec<String> = st
                            .rho_t3w_dmax_rows
                            .iter()
                            .map(|rr| {{
                                format!(
                                    "  ({{}}, {{}}, {{}}, {{}}, {{}})",
                                    rr.j, rr.k, rr.a, rr.d_max, fmt_rat_big(&rr.f_j)
                                )
                            }})
                            .collect();
                        out.push(rdmrows.join(",\\n"));
                        out.push("]".to_string());
                        out.push(String::new());
                        emit_pred_list_split(
                            &mut out,
                            &format!("{{}}_ok", rdm_name),
                            &rdm_name,
                            &format!(
                                "(fun x => checkStage2RhoT3wDmaxRowQ {{}} x.1 x.2.1 x.2.2.1 {{}} {{}} x.2.2.2.1 ({{}}) x.2.2.2.2)",
                                n, shift_den, m_grid, wh_s
                            ),
                            st.rho_t3w_dmax_rows.len(),
                            12,
                        );
                    }}
                    if !st.rho_t3w_pdd_rows.is_empty() {{
                        let rpd_name = format!("stage2RhoT3wPdd_{{}}", sslug);
                        out.push(format!(
                            "def {{}} : List (ℕ × ℕ × ℕ × ℚ × Stage2RhoT3wPddRow) := [",
                            rpd_name
                        ));
                        let rpdrows: Vec<String> = st
                            .rho_t3w_pdd_rows
                            .iter()
                            .map(|rr| {{
                                format!(
                                    "  ({{}}, {{}}, {{}}, {{}}, {{}})",
                                    rr.j, rr.k, rr.a, fmt_rat_big(&rr.f_j), fmt_stage2_rho_t3w_pdd_row_lean(rr)
                                )
                            }})
                            .collect();
                        out.push(rpdrows.join(",\\n"));
                        out.push("]".to_string());
                        out.push(String::new());
                        emit_pred_list_split(
                            &mut out,
                            &format!("{{}}_ok", rpd_name),
                            &rpd_name,
                            &format!(
                                "(fun x => checkStage2RhoT3wPddRowQ {{}} x.1 x.2.1 x.2.2.1 {{}} {{}} NQ_{{}} facs_{{}} ({{}}) x.2.2.2.1 {{}} x.2.2.2.2)",
                                n, shift_den, m_grid, slug, slug, wh_s, bp_name
                            ),
                            st.rho_t3w_pdd_rows.len(),
                            8,
                        );
                    }}
                    if !st.dmax_rows.is_empty() {{
                        let dw_name = format!("stage2Dmax_{{}}", sslug);
                        out.push(format!(
                            "def {{}} : List (ℕ × ℕ × ℕ × ℕ × ℚ × Stage2LagrangeDmaxRow) := [",
                            dw_name
                        ));
                        let dwrows: Vec<String> = st
                            .dmax_rows
                            .iter()
                            .map(|dr| {{
                                format!(
                                    "  ({{}}, {{}}, {{}}, {{}}, {{}}, {{}})",
                                    dr.k, dr.r, dr.j, dr.d_max, fmt_rat_big(&dr.f_j), fmt_stage2_dmax_row_lean(dr)
                                )
                            }})
                            .collect();
                        out.push(dwrows.join(",\\n"));
                        out.push("]".to_string());
                        out.push(String::new());
                        emit_pred_list_split(
                            &mut out,
                            &format!("{{}}_ok", dw_name),
                            &dw_name,
                            &format!(
                                "(fun x => checkStage2LagrangeDmaxRowQ {{}} x.1 x.2.1 x.2.2.1 {{}} x.2.2.2.1 ({{}}) ({{}}) x.2.2.2.2.1 B_target_{{}} x.2.2.2.2.2)",
                                n, m_grid, wl_s, wh_s, slug
                            ),
                            st.dmax_rows.len(),
                            6,
                        );
                    }}
                    if !st.pdd_rows.is_empty() {{
                        let pw_name = format!("stage2Pdd_{{}}", sslug);
                        out.push(format!(
                            "def {{}} : List (ℕ × ℕ × ℕ × ℚ × Stage2LagrangePddRow) := [",
                            pw_name
                        ));
                        let pwrows: Vec<String> = st
                            .pdd_rows
                            .iter()
                            .map(|pr| {{
                                format!(
                                    "  ({{}}, {{}}, {{}}, {{}}, {{}})",
                                    pr.k, pr.r, pr.j, fmt_rat_big(&pr.f_j), fmt_stage2_pdd_row_lean(pr)
                                )
                            }})
                            .collect();
                        out.push(pwrows.join(",\\n"));
                        out.push("]".to_string());
                        out.push(String::new());
                        emit_pred_list_split(
                            &mut out,
                            &format!("{{}}_ok", pw_name),
                            &pw_name,
                            &format!(
                                "(fun x => checkStage2LagrangePddRowQ {{}} x.1 x.2.1 x.2.2.1 {{}} NQ_{{}} facs_{{}} ({{}}) ({{}}) x.2.2.2.1 {{}} B_target_{{}} x.2.2.2.2)",
                                n, m_grid, slug, slug, wl_s, wh_s, bp_name, slug
                            ),
                            st.pdd_rows.len(),
                            4,
                        );
                    }}
                    if !st.pdd_ladder_rows.is_empty() {{
                        let pl_name = format!("stage2PddLadder_{{}}", sslug);
                        out.push(format!(
                            "def {{}} : List (ℕ × ℕ × ℕ × ℚ × Stage2LagrangePddLadderRow) := [",
                            pl_name
                        ));
                        let plrows: Vec<String> = st
                            .pdd_ladder_rows
                            .iter()
                            .map(|lr| {{
                                format!(
                                    "  ({{}}, {{}}, {{}}, {{}}, {{}})",
                                    lr.k, lr.r, lr.j, fmt_rat_big(&lr.f_j), fmt_stage2_pdd_ladder_row_lean(lr)
                                )
                            }})
                            .collect();
                        out.push(plrows.join(",\\n"));
                        out.push("]".to_string());
                        out.push(String::new());
                        emit_pred_list_split(
                            &mut out,
                            &format!("{{}}_ok", pl_name),
                            &pl_name,
                            &format!(
                                "(fun x => checkStage2LagrangePddLadderRowQ {{}} x.1 x.2.1 x.2.2.1 {{}} NQ_{{}} facs_{{}} ({{}}) ({{}}) x.2.2.2.1 {{}} B_target_{{}} x.2.2.2.2)",
                                n, m_grid, slug, slug, wl_s, wh_s, bp_name, slug
                            ),
                            st.pdd_ladder_rows.len(),
                            2,
                        );
                    }}
                }}
            }}
        }}
    }}

    let tab_name = format!("tables_{{}}", slug);
    out.push(format!("def {{}} : List WIntervalCellsLinHkz3 := [", tab_name));
    for (idx, (wl, wh, cname, _)) in iv_defs.iter().enumerate() {{
        let comma = if idx + 1 < iv_defs.len() {{ "," }} else {{ "" }};
        out.push(format!("  ⟨{{}}, {{}}, {{}}⟩{{}}", fmt_q128(*wl), fmt_q128(*wh), cname, comma));
    }}
    out.push("]".to_string());
    out.push(String::new());
    out.push(format!("theorem {{}}_cover :", tab_name));
    out.push(format!("    checkWCoverQuartic {{}} ({{}}.map fun t => (t.lo, t.hi)) = true := by", n, tab_name));
    out.push("  decide +kernel".to_string());
    out.push(String::new());
    out.push(format!("theorem {{}}_all_ok :", tab_name));
    out.push(format!("    ∀ t ∈ {{}}, t.rows.all (checkCellRowVor2D {{}} B_scen_{{}}) = true := by", tab_name, n, slug));
    out.push("  intro t ht".to_string());
    out.push(format!("  simp only [{{}}, List.mem_cons, List.not_mem_nil, or_false] at ht", tab_name));
    let rfls = vec!["rfl"; iv_defs.len()].join(" | ");
    out.push(format!("  rcases ht with {{}}", rfls));
    for (_, _, _, cok) in &iv_defs {{
        out.push(format!("  · exact {{}}", cok));
    }}
    out.push(String::new());

    // Flagship endpoints via `QuarticColoopBridge.lonelyRunnerPosInt_W17Quartic_of_primeCert`
    for pv in &td.prime_variants {{
        let pslug = format!("{{}}_{{}}", slug, pv.name);
        out.push(format!(
            "/-- End-to-end `LonelyRunnerPosInt {{}}` Wave D4 Quartic (`Mix(.50, 1/4)` + `Coloop λ-Shift` + `Vor2D` + `Lagrange-(C, E')` + `{{}}` ∧ `{{}}`) Stage-2-CLOSED endpoint for `G_quartic/baseLcm/{{}}`",
            n, cone_expr, cap_table_expr, pv.name
        ));
        out.push(format!(
            "(`D = {{}}`, `B_scen = {{:.4}}`, `B_target = {{:.4}}`, `{{}}` primes in `[{{}}..{{}}]`). -/",
            td.divisor_d, td.b_scen.to_f64(), td.b_target.to_f64(), pv.primes.len(), pv.primes[0], pv.primes.last().unwrap()
        ));
        out.push(format!("theorem lonelyRunnerPosInt_W17Quartic_{{}}", pslug));
        out.push(format!("    (hcone : HasCapSound {{}} {{}})", n, cone_expr));
        out.push(format!("    (hgen : GenumCaps.HasRelationCellCaps {{}} {{}})", n, cap_table_expr));
        out.push(format!(
            "    (hD : ∀ v : Fin {{}} → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → {{}} ∣ speedProd v)",
            n, td.divisor_d
        ));
        out.push(format!(
            "    (hq : ∀ v : Fin {{}} → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → ∀ q ∈ primes_{{}}.toFinset, q ∣ speedProd v)",
            n, pslug
        ));
        out.push("    (S₂ : WIntervalCellsLinHkz3 → ℕ)".to_string());
        out.push("    (F₂_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : {{ c : CellRowHkz3 // c ∈ t.rows }}, Fin c.1.m → ℚ)".to_string());
        out.push("    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)".to_string());
        out.push(format!(
            "    (hcell₂ : HasCapSound {{}} capW17_{{}} → ∀ t ∈ {{}}, ∀ v : Fin {{}} → ℕ, ∀ k₀ : Fin {{}}, (∀ i, v i ≤ v k₀) →",
            n, n, tab_name, n, n
        ));
        out.push("      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →".to_string());
        out.push("      (t.lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) →".to_string());
        out.push("      totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →".to_string());
        out.push(format!("      (primeCert_{{}}.D * ∏ q ∈ primeCert_{{}}.primes.toFinset, q) ∣ speedProd v →", pslug, pslug));
        out.push(format!("      (B_target_{{}} : ℝ) ≤ Real.log (speedProd v : ℝ) →", slug));
        out.push("      ∃ (c : {{ c : CellRowHkz3 // c ∈ t.rows }}) (tVor : Fin c.1.m → ℝ),".to_string());
        out.push("        SectionBoundHoldsVor2D v c.1.r c.1.m c.1.X tVor ∧".to_string());
        out.push("        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tVor j) ∧".to_string());
        out.push(format!(
            "        (∀ s < S₂ t, (B_target_{{}} : ℝ) ≤ Real.log (speedProd v : ℝ) →",
            slug
        ));
        out.push("          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tVor j) →".to_string());
        out.push("          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tVor j))) :".to_string());
        out.push(format!("    LonelyRunnerPosInt {{}} ((1 : ℝ) / ({{}} + 1)) := by", n, n));
        out.push(format!(
            "  exact lonelyRunnerPosInt_W17Quartic_of_primeCert (by omega) capW17_{{}} (hasCapSound_capW17_{{}} hcone hgen) {{}} B_target_{{}} B_scen_{{}} primeCert_{{}} primeCert_{{}}_ok le_rfl B_scen_le_target_{{}} {{}}_cover {{}}_all_ok hD hq S₂ F₂_stage hF₂_end hcell₂",
            n, n, tab_name, slug, slug, pslug, pslug, slug, tab_name, tab_name
        ));
        out.push(String::new());
    }}

    out.push(format!("end Track_{{}}", slug));
    out.push(String::new());
    out.push(format!("end {{}}", mod_name));
    out.push(String::new());
    out.join("\\n")
}}

pub fn run_cli_emit_w17_quartic(
    ns: &[usize],
    out_dir: &Path,
    workers: usize,
    probe_only: bool,
) {{
    let metric = Metric::Mix50_25;
    let shift_den = {shift_den}usize;
    let m_h = {m_h}usize;
    let m_grid = {m_grid}usize;
    let workers_capped = workers.clamp(1, 4);

    for &n in ns {{
        let tn = Instant::now();
        let ranks = w17_ranks_for_n(n);
        let max_j = w17_max_j_for_n(n);
        let dmax_tab = w17_subset_dmax_table(n);
        let grid_pts = metric.w_grid_for_n(n, true);
        let base_ints: Vec<(Q128, Q128)> = grid_pts.windows(2).map(|w| (w[0], w[1])).collect();

        let calc_meta = w17_calc_table(n);
        let calc_grids: Vec<GridDataTwoSided> = calc_meta
            .iter()
            .map(|&(ctag, is_pos, b_num, b_den, cb_num, cb_den, ci_num, ci_den, _)| GridDataTwoSided {{
                metric: Metric::Mix50_25,
                n,
                ctag: ctag.to_string(),
                is_pos,
                b_num,
                b_den,
                cb_num,
                cb_den,
                ci_num,
                ci_den,
                grid: Vec::new(),
            }})
            .collect();

        let cone_v3_entries = w17_cone_v3_entries(n);
        let cone_v3_caps: BTreeMap<(usize, usize), usize> =
            cone_v3_entries.iter().map(|&(r, a, sc)| ((r, a), sc)).collect();
        let genum_entries = w17_genum_caps_entries(n);
        let gm: BTreeMap<(usize, usize), usize> =
            genum_entries.iter().map(|&(r, a, mg)| ((r, a), mg)).collect();

        let rpp_cache: Mutex<HashMap<(Q128, Q128), Vec<usize>>> = Mutex::new(HashMap::new());
        let schur_cache: Mutex<HashMap<(Q128, Q128), Vec<SchurWTwoSidedEntry>>> = Mutex::new(HashMap::new());
        {{
            let w = workers_capped.min(base_ints.len().max(1));
            let next_i = std::sync::atomic::AtomicUsize::new(0);
            thread::scope(|s| {{
                for _ in 0..w {{
                    s.spawn(|| loop {{
                        let idx = next_i.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if idx >= base_ints.len() {{
                            break;
                        }}
                        let (wl, wh) = base_ints[idx];
                        let (avec, _) = crate::rpp_w::compute_slice_coloop_quartic(n, max_j, m_h, m_grid, wl, wh, shift_den);
                        rpp_cache.lock().unwrap().insert((wl, wh), avec);
                        let ents: Vec<SchurWTwoSidedEntry> = ranks
                            .iter()
                            .map(|&r| solve_two_sided_best(metric, n, r, wl, wh, &calc_grids))
                            .collect();
                        schur_cache.lock().unwrap().insert((wl, wh), ents);
                    }});
                }}
            }});
        }}

        let (td, bind) = solve_track_div_w17_quartic(
            n,
            max_j,
            &ranks,
            shift_den,
            m_h,
            m_grid,
            &gm,
            base_lcm(n),
            &base_ints,
            &calc_grids,
            &cone_v3_caps,
            &dmax_tab,
            &rpp_cache,
            &schur_cache,
            workers_capped,
        );
        let p0 = &td.prime_variants[0];
        let tot_rdm: usize = td.intervals.iter().flat_map(|iv| iv.rounds.iter()).flat_map(|rd| rd.stages.iter()).map(|st| st.rho_t3w_dmax_rows.len()).sum();
        let tot_rpd: usize = td.intervals.iter().flat_map(|iv| iv.rounds.iter()).flat_map(|rd| rd.stages.iter()).map(|st| st.rho_t3w_pdd_rows.len()).sum();
        let tot_dm: usize = td.intervals.iter().flat_map(|iv| iv.rounds.iter()).flat_map(|rd| rd.stages.iter()).map(|st| st.dmax_rows.len()).sum();
        let tot_pd: usize = td.intervals.iter().flat_map(|iv| iv.rounds.iter()).flat_map(|rd| rd.stages.iter()).map(|st| st.pdd_rows.len()).sum();
        let tot_pl: usize = td.intervals.iter().flat_map(|iv| iv.rounds.iter()).flat_map(|rd| rd.stages.iter()).map(|st| st.pdd_ladder_rows.len()).sum();
        let tot_rows: usize = td.intervals.iter().map(|iv| iv.cells.len()).sum();
        println!(
            "SUMMARY n={{}} k={{}} track=G_quartic D={{}} rppW={{:.4}} b_scen={{:.4}} b_target={{:.4}} b_scen_rat={{}} b_target_rat={{}} ints={{}} rows={{}} bind=({{}},{{}}) rhoDm={{}} rhoPd={{}} dmax={{}} pd={{}} pdLad={{}} p0={{}} [..{{}}]",
            n,
            n + 1,
            td.divisor_d,
            td.b_rppw_only_f,
            td.b_scen.to_f64(),
            td.b_target.to_f64(),
            fmt_rat_big(&td.b_scen),
            fmt_rat_big(&td.b_target),
            td.intervals.len(),
            tot_rows,
            bind.0,
            bind.1,
            tot_rdm,
            tot_rpd,
            tot_dm,
            tot_pd,
            tot_pl,
            p0.primes.len(),
            p0.primes.last().unwrap(),
        );
        for pv in &td.prime_variants {{
            println!(
                "  PRIME_VARIANT n={{}} name={{}} count={{}} p_min={{}} p_max={{}} log_n={{:.4}} margin=+{{:.4}}",
                n, pv.name, pv.primes.len(), pv.primes[0], pv.primes.last().unwrap(), pv.log_n, pv.margin
            );
        }}

        if !probe_only {{
            // Build final ColoopQuarticLevelCerts for the merged intervals in parallel (<= 4 workers)
            let iv_list: Vec<(Q128, Q128, Vec<usize>)> = td
                .intervals
                .iter()
                .map(|iv| (iv.w_lo, iv.w_hi, iv.a_final.clone()))
                .collect();
            let mut rpp_slices_opt: Vec<Option<(Q128, Q128, Vec<crate::rpp_w::ColoopQuarticLevelCertRat>)>> =
                vec![None; iv_list.len()];
            let rpp_mu = Mutex::new(&mut rpp_slices_opt);
            let next_s = std::sync::atomic::AtomicUsize::new(0);
            let w_rpp = workers_capped.min(iv_list.len().max(1));
            thread::scope(|s| {{
                for _ in 0..w_rpp {{
                    s.spawn(|| loop {{
                        let sidx = next_s.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if sidx >= iv_list.len() {{
                            break;
                        }}
                        let (wl, wh, ref a_fin) = iv_list[sidx];
                        let wl_b = BigRat::from_i128(wl.num, wl.den);
                        let wh_b = BigRat::from_i128(wh.num, wh.den);
                        let mut certs = Vec::with_capacity(a_fin.len());
                        for j in 1..=a_fin.len() {{
                            let cert = crate::rpp_w::build_coloop_quartic_level_cert(
                                n, j, m_h, m_grid, a_fin[j - 1], shift_den, &wl_b, &wh_b,
                            )
                            .unwrap_or_else(|| {{
                                panic!(
                                    "Final ColoopQuarticLevelCert build failed for n={{}}, sidx={{}}, j={{}}, a={{}}",
                                    n, sidx, j, a_fin[j - 1]
                                )
                            }});
                            certs.push(cert);
                        }}
                        rpp_mu.lock().unwrap()[sidx] = Some((wl, wh, certs));
                    }});
                }}
            }});
            let rpp_slices: Vec<(Q128, Q128, Vec<crate::rpp_w::ColoopQuarticLevelCertRat>)> =
                rpp_slices_opt.into_iter().map(|x| x.unwrap()).collect();
            let total_coloop_cells: usize = rpp_slices
                .iter()
                .flat_map(|(_, _, cs)| cs.iter())
                .flat_map(|c| c.coloop_rows.iter())
                .map(|(a, b)| a.len() + b.len())
                .sum();
            let rpp_section = crate::rpp_w::emit_rpp_coloop_quartic_slices_section(n, m_h, m_grid, &rpp_slices);
            let lean_src = emit_staged_cells_w17_quartic_lean(
                n,
                m_h,
                m_grid,
                shift_den,
                &dmax_tab,
                &genum_entries,
                &cone_v3_entries,
                &calc_meta,
                &rpp_section,
                &td,
            );
            let target_path = out_dir.join(format!("StagedCellsW17Quartic{{}}.lean", n + 1));
            let nlines = lean_src.lines().count();
            fs::write(&target_path, lean_src).unwrap();
            println!(
                "EMITTED file={{}} slices={{}} coloop_cells={{}} lines={{}} elapsed_s={{:.2}}",
                target_path.display(),
                rpp_slices.len(),
                total_coloop_cells,
                nlines,
                tn.elapsed().as_secs_f64()
            );
        }}
    }}
}}
"""


def main() -> None:
    ap = argparse.ArgumentParser(
        description=(
            "Emit Campaign D Wave D4 Pure-Kernel Certificates "
            "(QuarticColoopBridge + RelationCapsSpecConeV3 + GenumCapsW15R6) "
            "for k = 18, 19 (StagedCellsW17Quartic18.lean, StagedCellsW17Quartic19.lean)."
        )
    )
    ap.add_argument(
        "--k",
        type=int,
        nargs="+",
        default=None,
        help="Runner counts k in {18, 19} (overrides --n; default: [18, 19])",
    )
    ap.add_argument(
        "--n",
        type=int,
        nargs="+",
        default=None,
        help="Dimension n = k - 1 in {17, 18}",
    )
    ap.add_argument(
        "--cushion-17",
        type=float,
        default=0.024,
        help="B_target slack above b_plan for n=17 (k=18) (default: 0.024)",
    )
    ap.add_argument(
        "--cushion-18",
        type=float,
        default=0.024,
        help="B_target slack above b_plan for n=18 (k=19) (default: 0.024)",
    )
    ap.add_argument(
        "--no-peak-80",
        action="store_true",
        help="Disable adaptive 1/80 W-refinement across peak [2.70, 3.15]",
    )
    ap.add_argument(
        "--max-rank",
        type=int,
        default=11,
        help="Maximum relation rank r included in cell tables (default: 11; 5..=max_rank)",
    )
    ap.add_argument(
        "--m-h",
        type=int,
        default=8,
        help="Coloop R++ W_H subcell count M_H (default: 8)",
    )
    ap.add_argument(
        "--m-grid",
        type=int,
        default=1024,
        help="Quartic qQuarticOfWUpQ t-grid resolution M (default: 1024)",
    )
    ap.add_argument(
        "--shift-den",
        type=int,
        default=1024,
        help="R++ shift denominator Q (default: 1024)",
    )
    ap.add_argument(
        "--workers",
        type=int,
        default=4,
        help="Parallel solver threads (strictly capped at <= 4; default: 4)",
    )
    ap.add_argument(
        "--probe",
        action="store_true",
        help="Solve and print exact summary tables without writing Lean files",
    )
    ap.add_argument(
        "--out-dir",
        type=Path,
        default=SIEVE_DIR,
        help="Output directory for StagedCellsW17Quartic{18,19}.lean (default: LonelyRunner/Sieve)",
    )
    args = ap.parse_args()

    workers = max(1, min(args.workers, 4))
    if args.k is not None:
        ns = [k - 1 for k in args.k]
    elif args.n is not None:
        ns = list(args.n)
    else:
        ns = [17, 18]

    for n in ns:
        if n not in (17, 18):
            raise SystemExit(f"Unsupported n={n} (k={n+1}); expected n in {{17, 18}} (k in {{18, 19}})")

    t0 = time.time()
    genum_by_n: Dict[int, List[Tuple[int, int, int]]] = {}
    cone_v3_by_n: Dict[int, List[Tuple[int, int, int]]] = {}
    calc_by_n: Dict[int, List[Tuple[str, bool, int, int, int, int, int, int, str]]] = {}

    for n in ns:
        genum_by_n[n] = load_w15_genum_caps_for_n(n)
        cone_v3_by_n[n] = parse_sc_cap_cone_v3(n)
        calc_by_n[n] = synthesize_quartic_calc_table_for_n(n)
        print(
            f"[emit_w17_quartic_k18_19] n={n} (k={n+1}): genumW15={len(genum_by_n[n])}, "
            f"scCapConeV3={len(cone_v3_by_n[n])}, calcCerts={len(calc_by_n[n])} (all Python-verified)",
            flush=True,
        )

    cushion_by_n = {17: args.cushion_17, 18: args.cushion_18}
    staged_patch = build_staged_w17_quartic_patch(
        genum_by_n=genum_by_n,
        cone_v3_by_n=cone_v3_by_n,
        calc_by_n=calc_by_n,
        cushion_by_n=cushion_by_n,
        m_h=args.m_h,
        m_grid=args.m_grid,
        shift_den=args.shift_den,
        max_rank=args.max_rank,
    )

    env = os.environ.copy()
    cargo_bin = str(Path.home() / ".cargo" / "bin")
    env["PATH"] = f"{cargo_bin}:{env.get('PATH', '')}"

    with tempfile.TemporaryDirectory(prefix="lr_wbounds_w17_k18_19_") as tmp:
        wb_copy = Path(tmp) / "wbounds"
        shutil.copytree(
            WBOUNDS_DIR,
            wb_copy,
            ignore=shutil.ignore_patterns("target"),
        )

        # 1. Patch metric.rs with Metric::Mix50_25 + adaptive mid-W [2.25, 4.25] @ 1/20 & peak refinement
        metric_rs = wb_copy / "src" / "metric.rs"
        metric_rs.write_text(patch_metric_rs(metric_rs.read_text(), peak_step_80=not args.no_peak_80))

        # 2. Patch rpp_w.rs with Mix50_25 Coloop lambda-Shift R++ certifier & Lean emitter
        rpp_rs = wb_copy / "src" / "rpp_w.rs"
        rpp_txt = rpp_rs.read_text()
        rpp_anchor = "        Metric::Mix70_50 => {"
        assert rpp_anchor in rpp_txt, "rpp_w.rs anchor not found"
        rpp_txt = rpp_txt.replace(
            rpp_anchor,
            '        Metric::Mix50_25 => {\n            panic!("use compute_slice_coloop_quartic");\n        }\n'
            + rpp_anchor,
            1,
        )
        rpp_rs.write_text(rpp_txt + "\n" + RPP_COLOOP_QUARTIC_PATCH)

        # 3. Patch schur_w.rs with Mix50_25 match arm
        schur_rs = wb_copy / "src" / "schur_w.rs"
        schur_txt = schur_rs.read_text()
        schur_anchor = "        Metric::Mix70_100 | Metric::Mix70_50 => &["
        assert schur_anchor in schur_txt, "schur_w.rs anchor not found"
        schur_txt = schur_txt.replace(
            schur_anchor,
            "        Metric::Mix70_100 | Metric::Mix70_50 | Metric::Mix50_25 => &[",
            1,
        )
        schur_rs.write_text(schur_txt)

        # 4. Patch staged_lin.rs with Vor2D pooling + W17Quartic solver & Lean emitter
        sl_rs = wb_copy / "src" / "staged_lin.rs"
        sl_patched = patch_staged_lin_vor2d(sl_rs.read_text())
        sl_rs.write_text(sl_patched + "\n" + staged_patch)

        # 5. Wire `emit-w17-quartic` subcommand into main.rs
        main_rs = wb_copy / "src" / "main.rs"
        main_txt = main_rs.read_text()
        needle = '"pick-primes" => staged_w::run_cli_pick_primes(&args[2..]),'
        assert needle in main_txt, "Unexpected tools/wbounds/src/main.rs layout"
        dispatch = (
            needle
            + '\n        "emit-w17-quartic" => {\n'
            + "            let mut ns: Vec<usize> = Vec::new();\n"
            + '            let mut out_dir = std::path::PathBuf::from("LonelyRunner/Sieve");\n'
            + "            let mut workers = 4usize;\n"
            + "            let mut probe = false;\n"
            + "            let mut i = 2usize;\n"
            + "            while i < args.len() {\n"
            + "                match args[i].as_str() {\n"
            + '                    "--n" => { i += 1; while i < args.len() && !args[i].starts_with("--") { ns.push(args[i].parse().unwrap()); i += 1; } }\n'
            + '                    "--out-dir" => { out_dir = std::path::PathBuf::from(&args[i + 1]); i += 2; }\n'
            + '                    "--workers" => { workers = args[i + 1].parse().unwrap(); i += 2; }\n'
            + '                    "--probe" => { probe = true; i += 1; }\n'
            + '                    other => panic!("Unknown arg: {}", other),\n'
            + "                }\n"
            + "            }\n"
            + "            staged_lin::run_cli_emit_w17_quartic(&ns, &out_dir, workers, probe);\n"
            + "        },"
        )
        main_rs.write_text(main_txt.replace(needle, dispatch, 1))

        print("[emit_w17_quartic_k18_19] Compiling patched lr-wbounds in scratch dir...", flush=True)
        subprocess.run(
            ["cargo", "build", "--release"],
            cwd=wb_copy,
            env=env,
            check=True,
        )
        bin_path = wb_copy / "target" / "release" / "lr-wbounds"

        cmd = [
            str(bin_path),
            "emit-w17-quartic",
            "--n",
            *[str(n) for n in ns],
            "--out-dir",
            str(args.out_dir),
            "--workers",
            str(workers),
        ]
        if args.probe:
            cmd.append("--probe")

        print(f"[emit_w17_quartic_k18_19] Running: {' '.join(cmd)}", flush=True)
        subprocess.run(cmd, cwd=REPO_ROOT, env=env, check=True)

    print(f"[emit_w17_quartic_k18_19] Done in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
