#!/usr/bin/env python3
"""Deterministic pure-kernel emitter for Campaign D Wave D4 back-port (`k = 12..17`, `n = 11..16`):
`LonelyRunner/Sieve/StagedCellsW17Quartic{12..17}.lean`.

Back-ports our universal `QuarticColoopBridge.lean` stack onto `k = 12..17`:
  1. `QuarticSharpCore.lean` (`Mix(.50, 1/4)` quartic speed-weight metric `q(u) = 1 + u^{1/4}`,
     `Q_max = 2`, `w_max = 1/2`):
     - Exact 1-variable calculus `H_W` (`QuarticCalcPosCert` / `QuarticCalcNegCert`,
       `direct_W_quartic_{pos,neg}_of_calc`, `schur_W_jensen_quartic_{pos,neg}_of_calc`),
     - Stage-2 `Lagrange-(C, E')` (`Stage2LagrangeSplitCert`, `checkStage2LagrangeSplitsQ`),
     - Inductive Subset-GCD `Dmax` (`QuarticSharpCore.subsetDmaxTable`),
     - `W`-coupled `th2` (`th2QuarticW`),
     - Silver Lemma 3.1 `PddWaste` (`Stage2LagrangePddRow`).
  2. `ColoopLambdaShift.lean` + `QuarticColoopBridge.checkRppColoopQuarticLevelQ`:
     - Universal Coloop `λ`-Shift `R++` (`ColoopQuarticLevelCert`) with optimal greedy
       `W_F`-partitions and adaptive per-level `(M, M_H)` resolution.
  3. `Voronoi2DPooling` (`ρ = 1` 7-candidate PAV lower envelope + exact `L^L` for `1 <= L <= 8`
     + `HKZ-3` for `9 <= L <= 16`).
  4. Relation caps:
     - `k = 12` (`n = 11`): Track `P` (zero `GenumCaps`, `baseLcm = 27,720`).
     - `k = 13..15` (`n = 12..14`): Track `G` (`RelationCapsSpecCone.scCapCone{12..14}` +
       `GenumCapsDeg2Low.genumCaps{12..14}_deg2`, `baseLcm`).
     - `k = 16..17` (`n = 15..16`): Track `G` (`RelationCapsSpecConeV3.scCapConeV3_{15,16}` +
       `GenumCapsDeg2Low.genumCaps{15,16}_deg2` + pure-Euclidean `RelationRankTierB` `w = 1/2`
       clearance splits + `QuarticColoopBridge.log_speedProd_lt_of_rank4_tierB_{15,16}`, `baseLcm`).

Never modifies `tools/wbounds/` or any existing Lean/Rust/fleet file: compiles a temporary scratch
copy of `tools/wbounds/` inside `tempfile.TemporaryDirectory`. Python 3.9+ clean, workers <= 4.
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
import sys
import tempfile
import time
from typing import Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
WBOUNDS_DIR = REPO_ROOT / "tools" / "wbounds"
SIEVE_DIR = REPO_ROOT / "LonelyRunner" / "Sieve"
GENUM_CAPS_LOW_LEAN = SIEVE_DIR / "GenumCapsLow.lean"
SPEC_CONE_LEAN = SIEVE_DIR / "RelationCapsSpecCone.lean"
SPEC_CONE_V3_LEAN = SIEVE_DIR / "RelationCapsSpecConeV3.lean"


# ==============================================================================
# 1. Exact Cap Table Loaders (Read-Only from Repo Lean Files)
# ==============================================================================

EXTRA_CAPS_BY_N: Dict[int, List[Tuple[int, int, int]]] = {
    11: [(4, 9, 1029)],
    12: [(4, 10, 729)],
    13: [(4, 11, 828), (5, 8, 2940)],
    14: [(5, 9, 2999), (5, 10, 3999)],
    15: [(6, 9, 29999)],
    16: [],
}

DEG2_OVERRIDES_BY_N: Dict[int, Dict[Tuple[int, int], int]] = {
    11: {(3, 6): 49, (4, 6): 349},
    12: {(3, 6): 45, (4, 6): 225},
    13: {(3, 5): 24, (4, 5): 0, (4, 6): 225},
    14: {(3, 6): 0, (4, 6): 133, (4, 7): 179},
    15: {(4, 7): 0},
    16: {(4, 6): 48, (5, 6): 0},
}

EXPECTED_DEG2_COUNTS: Dict[int, int] = {
    11: 21,
    12: 26,
    13: 20,
    14: 26,
    15: 22,
    16: 27,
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


def load_deg2_caps_for_n(n: int) -> List[Tuple[int, int, int]]:
    """Load exact `GenumCapsDeg2Low.genumCaps{n}_deg2` entries matching Lean bit-for-bit."""
    entries = parse_cell_cap_list(GENUM_CAPS_LOW_LEAN, f"genumCaps{n}_clean")
    entries.extend(EXTRA_CAPS_BY_N[n])
    ovs = DEG2_OVERRIDES_BY_N[n]
    merged: List[Tuple[int, int, int]] = [(r, a, ovs.get((r, a), mg)) for (r, a, mg) in entries]
    assert len(merged) == EXPECTED_DEG2_COUNTS[n], (
        f"Expected {EXPECTED_DEG2_COUNTS[n]} deg2 caps for n={n}, got {len(merged)}"
    )
    return merged


def parse_sc_cap_cone(n: int) -> List[Tuple[int, int, int]]:
    """Parse exact `scCapCone{n}` (`n = 12..14`) or `scCapConeV3_{n}` (`n = 15..16`) from Lean."""
    if n < 12:
        return []
    if n >= 15:
        txt = SPEC_CONE_V3_LEAN.read_text()
        def_name = f"scCapConeV3_{n}"
    else:
        txt = SPEC_CONE_LEAN.read_text()
        def_name = f"scCapCone{n}"
    m = re.search(
        rf"def {re.escape(def_name)}\s*\(r a : ℕ\) : ℕ :=\s*match r with(.*?)\|\s*_ => 0",
        txt,
        re.S,
    )
    if m is None:
        raise ValueError(f"{def_name} not found")
    out: List[Tuple[int, int, int]] = []
    for rm in re.finditer(r"\|\s*(\d+)\s*=>\s*lookupCap a\s*\[(.*?)\]", m.group(1)):
        r = int(rm.group(1))
        for am in re.finditer(r"\((\d+),\s*(\d+)\)", rm.group(2)):
            out.append((r, int(am.group(1)), int(am.group(2))))
    if not out:
        raise ValueError(f"Parsed 0 entries for {def_name}")
    return out


# ==============================================================================
# 2. Exact 1-Variable Calculus H_W Synthesizer (`QuarticSharpCore.lean`)
# ==============================================================================

CALC_NEG_BASES: List[Tuple[int, int]] = [
    (21, 20), (11, 10), (23, 20), (6, 5), (5, 4), (13, 10), (7, 5), (3, 2),
    (8, 5), (17, 10), (9, 5), (39, 20), (21, 10), (9, 4), (5, 2), (11, 4),
    (3, 1), (7, 2), (4, 1), (5, 1), (6, 1), (8, 1), (12, 1), (20, 1),
    (40, 1), (100, 1), (300, 1), (1000, 1), (4000, 1),
]
CALC_POS_BASES: List[Tuple[int, int]] = [
    (1, 1), (11, 10), (6, 5), (5, 4), (7, 5), (8, 5), (9, 5), (11, 5),
    (11, 4), (7, 2), (5, 1), (7, 1), (10, 1),
]


def speed_weight_quartic_tq(t: Fraction) -> Fraction:
    return Fraction(1, 1) + t


def rpp_w_quartic_tq(t: Fraction) -> Fraction:
    return (t ** 8) / (Fraction(1, 1) + t)


def hi_quartic_q(t: Fraction) -> Fraction:
    return (t ** 8) * (8 + 7 * t) / ((1 + t) ** 2)


def psi_quartic_q(t: Fraction) -> Fraction:
    return (t ** 7) * (64 + 111 * t + 49 * (t ** 2)) / (1 + t)


def taylor_exp_lo_step_q(y: Fraction) -> Fraction:
    y2 = y * y
    return Fraction(1, 1) + y + y2 / 2 + (y2 * y) / 6 + (y2 * y2) / 24


def taylor_exp_lo_q(k_steps: int, x: Fraction) -> Fraction:
    return taylor_exp_lo_step_q(x / k_steps) ** k_steps


def taylor_exp_neg_lo_step_q(y: Fraction) -> Fraction:
    y2 = y * y
    y4 = y2 * y2
    return Fraction(1, 1) - y + y2 / 2 - (y2 * y) / 6 + y4 / 24 - (y4 * y) / 120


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
    """Compact rational bracket `(lo, hi, K)` certified by `taylorExpNegLoStepQ` and `taylorExpLoQ`."""
    if num == den:
        return Fraction(0, 1), Fraction(0, 1), 1
    val = math.log(num / den)
    # Keep k_steps modest for snappy Lean decide +kernel!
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


def synthesize_quartic_calc_neg_cert(
    n: int, d_num: int, d_den: int, t_den: int = 10000, c_den: int = 50000
) -> Tuple[int, int, int, int, Dict[str, object]]:
    mu_lo, mu_hi, k_mu = _bracket_log_rat(d_num, d_den)
    mu_lo_f = float(mu_lo)
    mu_hi_f = float(mu_hi)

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
        n, d_num, d_den, cb_fr.numerator, cb_fr.denominator, ci_fr.numerator, ci_fr.denominator, cert
    ), f"QuarticCalcNeg cert failed for n={n}, D={d_num}/{d_den}"
    return cb_fr.numerator, cb_fr.denominator, ci_fr.numerator, ci_fr.denominator, cert


def synthesize_quartic_calc_pos_cert(
    n: int, c_num: int, c_den: int, t_den: int = 10000, cb_scale: int = 50000
) -> Tuple[int, int, int, int, Dict[str, object]]:
    lam_lo, lam_hi, k_lam = _bracket_log_rat(c_num, c_den)
    lam_lo_f = float(lam_lo)
    lam_hi_f = float(lam_hi)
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
        cert: Dict[str, object] = {
            "lamLo": lam_lo,
            "lamHi": lam_hi,
            "kLam": k_lam,
            "isMonoDec": True,
            "tL": tp_l,
            "tR": tp_r,
            "kB": 1,
        }
        assert check_quartic_bot_calculus_pos(
            n, c_num, c_den, cb_fr.numerator, cb_fr.denominator, ci_fr.numerator, ci_fr.denominator, cert
        )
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
    assert step_b > 0

    cb_box_f = float(speed_weight_quartic_tq(t_l)) * (float(step_b) ** k_b) * (float(t_r) ** (-8.0 / n))
    cb_num = min(cb1_num, max(1, int(math.floor(cb_box_f * cb_scale))))
    while (Fraction(cb_num, cb_scale) ** n) * (t_r ** 8) > (speed_weight_quartic_tq(t_l) ** n) * ((step_b ** k_b) ** n):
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
    assert check_quartic_bot_calculus_pos(
        n, c_num, c_den, cb_fr.numerator, cb_fr.denominator, ci_fr.numerator, ci_fr.denominator, cert
    ), f"QuarticCalcPos cert failed for n={n}, C={c_num}/{c_den}"
    return cb_fr.numerator, cb_fr.denominator, ci_fr.numerator, ci_fr.denominator, cert


def _fmt_rat_lean(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"({q.numerator} : ℚ) / {q.denominator}"


def _fmt_neg_cert_lean(c: Dict[str, object]) -> str:
    return (
        f"⟨{_fmt_rat_lean(c['muLo'])}, {_fmt_rat_lean(c['muHi'])}, {c['kMu']}, "  # type: ignore[arg-type]
        f"{_fmt_rat_lean(c['tbL'])}, {_fmt_rat_lean(c['tbR'])}, {c['kB']}, "  # type: ignore[arg-type]
        f"{_fmt_rat_lean(c['tiL'])}, {_fmt_rat_lean(c['tiR'])}, {c['kI']}⟩"  # type: ignore[arg-type]
    )


def _fmt_pos_cert_lean(c: Dict[str, object]) -> str:
    mode = "true" if c["isMonoDec"] else "false"
    return (
        f"⟨{_fmt_rat_lean(c['lamLo'])}, {_fmt_rat_lean(c['lamHi'])}, {c['kLam']}, "  # type: ignore[arg-type]
        f"{mode}, {_fmt_rat_lean(c['tL'])}, {_fmt_rat_lean(c['tR'])}, {c['kB']}⟩"  # type: ignore[arg-type]
    )


def synthesize_quartic_calc_table_for_n(
    n: int,
) -> List[Tuple[str, bool, int, int, int, int, int, int, str]]:
    rows: List[Tuple[str, bool, int, int, int, int, int, int, str]] = []
    for d_num, d_den in CALC_NEG_BASES:
        cb_n, cb_d, ci_n, ci_d, cert = synthesize_quartic_calc_neg_cert(n, d_num, d_den)
        tag = f"n{int(round(100.0 * d_num / d_den))}"
        rows.append((tag, False, d_num, d_den, cb_n, cb_d, ci_n, ci_d, _fmt_neg_cert_lean(cert)))
    for c_num, c_den in CALC_POS_BASES:
        cb_n, cb_d, ci_n, ci_d, cert = synthesize_quartic_calc_pos_cert(n, c_num, c_den)
        tag = f"p{int(round(100.0 * c_num / c_den))}"
        rows.append((tag, True, c_num, c_den, cb_n, cb_d, ci_n, ci_d, _fmt_pos_cert_lean(cert)))
    return rows


# ==============================================================================
# 3. Scratch `tools/wbounds` Rust Patches (Zero Edits to Repo `tools/wbounds/`)
# ==============================================================================


def patch_metric_rs(src: str) -> str:
    """Add `Metric::Mix50_25` (`q(u) = 1 + u^{1/4}`, `Q_max = 2`, `w_max = 1/2`) with peak `1/80` W-grid."""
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
            "            Metric::Mix70_100 | Metric::Mix70_50 => Q128::new(10, 7),",
            "            Metric::Mix70_100 | Metric::Mix70_50 => Q128::new(10, 7),\n"
            "            Metric::Mix50_25 => Q128::new(2, 1),",
        ),
        (
            "            Metric::Mix70_100 | Metric::Mix70_50 => Q128::new(7, 10),",
            "            Metric::Mix70_100 | Metric::Mix70_50 => Q128::new(7, 10),\n"
            "            Metric::Mix50_25 => Q128::new(1, 2),",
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
            "                if n <= 15 {\n"
            "                    BigRat::from_i128(1, 2).pow(n as u32)\n"
            "                } else {\n"
            "                    let num = BigUint::from_u64(16_777_216)\n"
            "                        .mul(&BigUint::from_u64((n - 8) as u64).pow((n - 8) as u32));\n"
            "                    let den = BigUint::from_u64(n as u64).pow(n as u32);\n"
            "                    BigRat::from_big(false, num, den)\n"
            "                }\n"
            "            }\n"
            "        }\n    }",
        ),
        (
            "                Some((alpha, beta))\n            }\n        }\n    }",
            "                Some((alpha, beta))\n            }\n"
            "            Metric::Mix50_25 => {\n"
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
            "                // 1/20 steps across [0.50, 2.50]\n"
            "                for num in 10..=50i128 {\n"
            "                    let q = Q128::new(num, 20);\n"
            "                    if q >= w_min && q <= cap {\n"
            "                        g.push(q);\n"
            "                    }\n"
            "                }\n"
            "                if fine_w {\n"
            "                    // 1/40 steps across [0.55, 1.80]\n"
            "                    for num in 22..=72i128 {\n"
            "                        let q = Q128::new(num, 40);\n"
            "                        if q >= w_min && q <= cap {\n"
            "                            g.push(q);\n"
            "                        }\n"
            "                    }\n"
            "                    // Adaptive 1/80 peak refinement across [0.70, 1.15]\n"
            "                    for num in 56..=92i128 {\n"
            "                        let q = Q128::new(num, 80);\n"
            "                        if q >= w_min && q <= cap {\n"
            "                            g.push(q);\n"
            "                        }\n"
            "                    }\n"
            "                }\n"
            "                for &(a, b) in &[(11, 4), (3, 1), (7, 2), (4, 1), (9, 2), (5, 1), (6, 1), (7, 1), (8, 1)] {\n"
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
    7-candidate `ρ`-swept PAV lower envelope."""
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
    new_cert = """pub fn hkz3_cert_c16(l: usize) -> (u128, u64) {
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


RPP_QUARTIC_COLOOP_PATCH = r"""
// ==============================================================================
// Pure-Rational `ColoopLambdaShift` + `QuarticSharpCore` R++ Engine (BigRat)
// Bit-for-bit mirror of `QuarticColoopBridge.checkRppColoopQuarticLevelQ`
// ==============================================================================

use crate::bigint::BigRat;

#[derive(Clone, Debug)]
pub struct ColoopWfCellRs {
    pub wf_lo: BigRat,
    pub wf_hi: BigRat,
    pub lam: BigRat,
}

#[derive(Clone, Debug)]
pub struct ColoopLevelCertRs {
    pub j: usize,
    pub a: usize,
    pub m_grid: usize,
    pub m_h: usize,
    pub r: BigRat,
    pub coloop_rows: Vec<(Vec<ColoopWfCellRs>, Vec<ColoopWfCellRs>)>,
}

/// Bit-for-bit mirror of `QuarticSharpCore.findTCeilWQuartic` (15-step binary search).
pub fn find_t_ceil_w_quartic_big(m_grid: usize, w_num: &BigUint, w_den: &BigUint) -> usize {
    if *w_den <= w_num.mul_u64(2) {
        return m_grid;
    }
    let m_big = BigUint::from_u64(m_grid as u64);
    let m2 = m_big.mul(&m_big);
    let m4 = m2.mul(&m2);
    let m7 = m4.mul(&m2).mul(&m_big);
    let wn_m7 = w_num.mul(&m7);
    let mut lo = 0usize;
    let mut hi = m_grid;
    for _ in 0..15 {
        if hi <= lo {
            return hi;
        }
        let mid = (lo + hi) / 2;
        let mid_b = BigUint::from_u64(mid as u64);
        let mid2 = mid_b.mul(&mid_b);
        let mid4 = mid2.mul(&mid2);
        let mid8 = mid4.mul(&mid4);
        let lhs = wn_m7.mul(&BigUint::from_u64((m_grid + mid) as u64));
        let rhs = mid8.mul(w_den);
        if lhs <= rhs {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    hi
}

/// Bit-for-bit mirror of `QuarticSharpCore.qQuarticOfWUpQ`.
pub fn q_quartic_of_w_up_big(m_grid: usize, w: &BigRat) -> BigRat {
    if m_grid == 0 {
        return BigRat::from_int(2);
    }
    if !w.is_pos() {
        return BigRat::one();
    }
    let m = find_t_ceil_w_quartic_big(m_grid, &w.num, &w.den);
    BigRat::from_i128((m_grid + m) as i128, m_grid as i128)
}

#[inline]
fn br_min(a: &BigRat, b: &BigRat) -> BigRat {
    if *a <= *b { a.clone() } else { b.clone() }
}

#[inline]
fn br_max(a: &BigRat, b: &BigRat) -> BigRat {
    if *a >= *b { a.clone() } else { b.clone() }
}

/// Bit-for-bit mirror of `ColoopLambdaShift.qSumUpperQ (quarticMetricUpperQ M)`.
pub fn q_sum_upper_quartic(m_grid: usize, has_k0: bool, k: usize, w_hi: &BigRat) -> BigRat {
    if k == 0 {
        return BigRat::zero();
    }
    let half = BigRat::from_i128(1, 2);
    if has_k0 {
        if k <= 1 {
            return BigRat::from_int(2);
        }
        let diff = w_hi.sub(&half);
        let avg = diff.div(&BigRat::from_int((k - 1) as i128));
        let capped = br_max(&BigRat::zero(), &br_min(&half, &avg));
        BigRat::from_int(2).add(&BigRat::from_int((k - 1) as i128).mul(&q_quartic_of_w_up_big(m_grid, &capped)))
    } else {
        let avg = w_hi.div(&BigRat::from_int(k as i128));
        let capped = br_min(&half, &avg);
        BigRat::from_int(k as i128).mul(&q_quartic_of_w_up_big(m_grid, &capped))
    }
}

/// Bit-for-bit mirror of `ColoopLambdaShift.qHSubcellUpperQ (quarticMetricUpperQ M)`.
pub fn q_h_subcell_upper_quartic(
    m_grid: usize,
    case_a: bool,
    k: usize,
    wf_hi: &BigRat,
    wh_lo: &BigRat,
    wh_hi: &BigRat,
) -> BigRat {
    let half = BigRat::from_i128(1, 2);
    if !case_a || *wh_hi < half {
        q_sum_upper_quartic(m_grid, false, k, wh_hi)
    } else if wf_hi.sub(&half) < *wh_lo {
        q_sum_upper_quartic(m_grid, true, k, wh_hi)
    } else {
        let a = q_sum_upper_quartic(m_grid, true, k, wh_hi);
        let b = q_sum_upper_quartic(m_grid, false, k, wh_hi);
        br_max(&a, &b)
    }
}

/// Bit-for-bit mirror of `ColoopLambdaShift.coloopAlphaQ`.
pub fn coloop_alpha_big(lam: &BigRat, wf_lo: &BigRat, w_hi: &BigRat) -> BigRat {
    let inv_whi = BigRat::one().div(w_hi);
    if lam.is_zero() {
        return BigRat::zero().sub(&inv_whi);
    }
    let oml = BigRat::one().sub(lam);
    lam.mul(lam).div(wf_lo).sub(&oml.mul(&oml).div(w_hi))
}

/// Bit-for-bit mirror of `ColoopLambdaShift.interLevUpperQ`.
pub fn inter_lev_upper_big(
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
    let one_m_oml2 = BigRat::one().sub(&oml2);
    let omw = br_max(&BigRat::zero(), &BigRat::one().sub(&wf_lo.div(w_hi)));
    let frac_hi = if wf_lo.is_pos() {
        br_min(&BigRat::one(), &wh_hi.div(wf_lo))
    } else {
        BigRat::one()
    };
    let b1 = BigRat::from_int(rho as i128)
        .sub(&one_m_oml2.mul(&wh_lo.div(wf_hi)))
        .sub(&oml2.mul(&wh_lo.div(w_hi)));
    let b2 = BigRat::from_int((j - s) as i128).add(&oml2.mul(&frac_hi).mul(&omw));
    br_max(&BigRat::zero(), &br_min(&b1, &b2))
}

/// Bit-for-bit mirror of `QuarticColoopBridge.checkRppS0QuarticQ`.
pub fn check_rpp_s0_quartic_big(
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
    let half = BigRat::from_i128(1, 2);
    let four_r2 = BigRat::from_int(4).mul(&r.mul(r));
    let q_all = q_sum_upper_quartic(m_grid, true, n, w_hi);
    let two_n_g = BigRat::from_int((2 * n) as i128).mul(g);
    let jp1 = BigRat::from_int((j + 1) as i128);
    if two_n_g > jp1 {
        return false;
    }
    let diff_full = jp1.sub(&two_n_g);
    if four_r2.mul(&q_all).mul(&BigRat::from_int(j as i128)) > diff_full.mul(&diff_full) {
        return false;
    }
    if j < 2 {
        return true;
    }
    for rho in 2..=j {
        let k_max = (n - 1).min(n + rho - (j + 2));
        for k in 1..=k_max {
            if k + j + 2 > n + rho {
                continue;
            }
            let wg_min = br_max(&BigRat::zero(), &w_lo.sub(&BigRat::from_int((n - k) as i128).mul(&half)));
            let wg_max = br_min(&BigRat::from_int(k as i128).mul(&half), w_hi);
            if wg_max < wg_min {
                continue;
            }
            if m_h == 0 {
                return false;
            }
            let step = wg_max.sub(&wg_min).div(&BigRat::from_int(m_h as i128));
            let two_k_g = BigRat::from_int((2 * k) as i128).mul(g);
            let rho_r = BigRat::from_int(rho as i128);
            if two_k_g > rho_r {
                return false;
            }
            let diff = rho_r.sub(&two_k_g);
            let diff2 = diff.mul(&diff);
            for p in 0..m_h {
                let wg_lo = wg_min.add(&BigRat::from_int(p as i128).mul(&step));
                let wg_hi = if p + 1 == m_h {
                    wg_max.clone()
                } else {
                    wg_min.add(&BigRat::from_int((p + 1) as i128).mul(&step))
                };
                let q_g = q_h_subcell_upper_quartic(m_grid, true, k, w_hi, &wg_lo, &wg_hi);
                let h_g = br_max(
                    &BigRat::zero(),
                    &br_min(&rho_r.sub(&wg_lo.div(w_hi)), &BigRat::from_int(j as i128)),
                );
                if four_r2.mul(&q_g).mul(&h_g) > diff2 {
                    return false;
                }
            }
        }
    }
    true
}

/// Bit-for-bit mirror of `ColoopLambdaShift.checkColoopLambdaCellQ (quarticMetricUpperQ M)`.
pub fn check_coloop_lambda_cell_quartic(
    m_grid: usize,
    n: usize,
    j: usize,
    s: usize,
    m_h: usize,
    g: &BigRat,
    r: &BigRat,
    w_hi: &BigRat,
    case_a: bool,
    cell: &ColoopWfCellRs,
) -> bool {
    let half = BigRat::from_i128(1, 2);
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
        br_max(&BigRat::zero(), &br_min(&half, &w_hi.sub(wf_lo)))
    } else {
        half.clone()
    };
    let q_cap = if case_a {
        q_quartic_of_w_up_big(m_grid, &w_cap)
    } else {
        BigRat::from_int(2)
    };
    let rhs_col = half.sub(g);
    let rhs_col2 = rhs_col.mul(&rhs_col);
    let r2 = r.mul(r);
    let r2_qcap = r2.mul(&q_cap);
    if r2_qcap > rhs_col2 {
        return false;
    }
    let alpha_hi = coloop_alpha_big(lam, wf_lo, w_hi);
    if r2_qcap.mul(&BigRat::one().add(&w_cap.mul(&alpha_hi))) > rhs_col2 {
        return false;
    }
    let four_r2 = BigRat::from_int(4).mul(&r2);
    let q_f = q_sum_upper_quartic(m_grid, case_a, k_f, wf_hi);
    let oml = BigRat::one().sub(lam);
    let h_f = BigRat::from_int((j - s) as i128)
        .add(&oml.mul(&oml).mul(&br_max(&BigRat::zero(), &BigRat::one().sub(&wf_lo.div(w_hi)))));
    let two_kf_g = BigRat::from_int((2 * k_f) as i128).mul(g);
    let rho_f_r = BigRat::from_int(rho_f as i128);
    if two_kf_g > rho_f_r {
        return false;
    }
    let diff_f = rho_f_r.sub(&two_kf_g);
    if four_r2.mul(&q_f).mul(&h_f) > diff_f.mul(&diff_f) {
        return false;
    }
    if j - s >= 2 {
        for rho in 2..=(j - s) {
            let k_max = (k_f - 1).min(n + rho - (j + 2));
            for k in 1..=k_max {
                if k + j + 2 > n + rho {
                    continue;
                }
                let wh_min = br_max(&BigRat::zero(), &wf_lo.sub(&BigRat::from_int((k_f - k) as i128).mul(&half)));
                let wh_max = br_min(&BigRat::from_int(k as i128).mul(&half), wf_hi);
                if wh_max < wh_min {
                    continue;
                }
                if m_h == 0 {
                    return false;
                }
                let step = wh_max.sub(&wh_min).div(&BigRat::from_int(m_h as i128));
                let two_k_g = BigRat::from_int((2 * k) as i128).mul(g);
                let rho_r = BigRat::from_int(rho as i128);
                if two_k_g > rho_r {
                    return false;
                }
                let diff = rho_r.sub(&two_k_g);
                let diff2 = diff.mul(&diff);
                for p in 0..m_h {
                    let wh_lo = wh_min.add(&BigRat::from_int(p as i128).mul(&step));
                    let wh_hi = if p + 1 == m_h {
                        wh_max.clone()
                    } else {
                        wh_min.add(&BigRat::from_int((p + 1) as i128).mul(&step))
                    };
                    let q_h = q_h_subcell_upper_quartic(m_grid, case_a, k, wf_hi, &wh_lo, &wh_hi);
                    let h_h = inter_lev_upper_big(j, s, rho, lam, wf_lo, wf_hi, w_hi, &wh_lo, &wh_hi);
                    if four_r2.mul(&q_h).mul(&h_h) > diff2 {
                        return false;
                    }
                }
            }
        }
    }
    true
}

pub fn check_cells_cover_big(lo: &BigRat, hi: &BigRat, cells: &[ColoopWfCellRs]) -> bool {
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

pub fn check_coloop_lambda_case_quartic(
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
    cells: &[ColoopWfCellRs],
) -> bool {
    let half = BigRat::from_i128(1, 2);
    let k_f = n - s;
    let s_half = BigRat::from_int(s as i128).mul(&half);
    let wf_min = if case_a {
        br_max(&half, &w_lo.sub(&s_half))
    } else {
        br_max(&BigRat::zero(), &w_lo.sub(&s_half))
    };
    let wf_max = if case_a {
        br_min(&BigRat::from_int(k_f as i128).mul(&half), w_hi)
    } else {
        br_min(&BigRat::from_int(k_f as i128).mul(&half), &w_hi.sub(&half))
    };
    check_cells_cover_big(&wf_min, &wf_max, cells)
        && cells
            .iter()
            .all(|c| check_coloop_lambda_cell_quartic(m_grid, n, j, s, m_h, g, r, w_hi, case_a, c))
}

/// Bit-for-bit mirror of `QuarticColoopBridge.checkRppColoopQuarticLevelQ`.
pub fn check_rpp_coloop_quartic_level_big(
    n: usize,
    j: usize,
    m_h: usize,
    m_grid: usize,
    r: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    coloop_rows: &[(Vec<ColoopWfCellRs>, Vec<ColoopWfCellRs>)],
) -> bool {
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::from_i128(1, 2);
    let rhs_col = half.sub(&g);
    if r.neg || BigRat::from_int(2).mul(&r.mul(r)) > rhs_col.mul(&rhs_col) || coloop_rows.len() < j - 1 {
        return false;
    }
    if !check_rpp_s0_quartic_big(n, j, m_h, m_grid, &g, r, w_lo, w_hi) {
        return false;
    }
    for s in 1..j {
        let (ref ca, ref cb) = coloop_rows[s - 1];
        if !(check_coloop_lambda_case_quartic(m_grid, n, j, s, m_h, &g, r, w_lo, w_hi, true, ca)
            && check_coloop_lambda_case_quartic(m_grid, n, j, s, m_h, &g, r, w_lo, w_hi, false, cb))
        {
            return false;
        }
    }
    true
}

fn opt_lam_quartic(
    m_grid: usize,
    g: &BigRat,
    r: &BigRat,
    w_hi: &BigRat,
    case_a: bool,
    wf_lo: &BigRat,
) -> BigRat {
    if !wf_lo.is_pos() {
        return BigRat::zero();
    }
    let half = BigRat::from_i128(1, 2);
    let w_cap = if case_a {
        br_max(&BigRat::zero(), &br_min(&half, &w_hi.sub(wf_lo)))
    } else {
        half.clone()
    };
    if !w_cap.is_pos() {
        return BigRat::one();
    }
    let q_cap = if case_a {
        q_quartic_of_w_up_big(m_grid, &w_cap)
    } else {
        BigRat::from_int(2)
    };
    let rhs_col = half.sub(g);
    let rhs_col2 = rhs_col.mul(&rhs_col);
    let r2_qcap = r.mul(r).mul(&q_cap);
    if r2_qcap > rhs_col2 {
        return BigRat::zero();
    }
    let k_f = rhs_col2.to_f64() / r2_qcap.to_f64() - 1.0;
    if k_f < 0.0 {
        return BigRat::zero();
    }
    let wfl = wf_lo.to_f64();
    let whi = w_hi.to_f64();
    let wc = w_cap.to_f64();
    let a_c = 1.0 / wfl - 1.0 / whi;
    let b_c = 2.0 / whi;
    let c_c = -(1.0 / whi + k_f / wc);
    let lam_f = if a_c > 1e-12 {
        ((-b_c + (b_c * b_c - 4.0 * a_c * c_c).max(0.0).sqrt()) / (2.0 * a_c)).clamp(0.0, 1.0)
    } else {
        (-c_c / b_c).clamp(0.0, 1.0)
    };
    for &den in &[32i128, 128, 1024] {
        let mut num = (lam_f * den as f64).floor() as i128;
        while num >= 0 {
            let lq = BigRat::from_i128(num, den);
            let alpha = coloop_alpha_big(&lq, wf_lo, w_hi);
            if r2_qcap.mul(&BigRat::one().add(&w_cap.mul(&alpha))) <= rhs_col2 {
                return lq;
            }
            num -= 1;
        }
    }
    BigRat::zero()
}

fn clean_rat_in(lo_f: f64, hi_f: f64, wf_min: &BigRat, hi: &BigRat) -> Option<BigRat> {
    if hi_f <= lo_f {
        return None;
    }
    for &den in &[
        16i128, 32, 64, 128, 256, 512, 1024, 2048, 4096, 16384, 65536, 262144, 1048576, 1 << 24, 1 << 30,
    ] {
        let n_lo = (lo_f * den as f64).ceil() as i128;
        let n_hi = (hi_f * den as f64).floor() as i128;
        if n_lo <= n_hi {
            let cand = BigRat::from_i128(n_lo, den);
            if cand >= *wf_min && cand < *hi {
                return Some(cand);
            }
        }
    }
    None
}

/// Optimal greedy right-to-left `W_F`-partition builder producing minimal cell counts with small denominators.
pub fn build_coloop_case_greedy(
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
) -> Option<Vec<ColoopWfCellRs>> {
    let half = BigRat::from_i128(1, 2);
    let k_f = n - s;
    let s_half = BigRat::from_int(s as i128).mul(&half);
    let wf_min = if case_a {
        br_max(&half, &w_lo.sub(&s_half))
    } else {
        br_max(&BigRat::zero(), &w_lo.sub(&s_half))
    };
    let wf_max = if case_a {
        br_min(&BigRat::from_int(k_f as i128).mul(&half), w_hi)
    } else {
        br_min(&BigRat::from_int(k_f as i128).mul(&half), &w_hi.sub(&half))
    };
    if wf_max < wf_min {
        return Some(Vec::new());
    }
    if wf_max.is_zero() {
        return None;
    }
    let mut rev_cells: Vec<ColoopWfCellRs> = Vec::new();
    let mut hi = wf_max;
    while rev_cells.len() < max_cells {
        let lam_min = opt_lam_quartic(m_grid, g, r, w_hi, case_a, &wf_min);
        let full_c = ColoopWfCellRs {
            wf_lo: wf_min.clone(),
            wf_hi: hi.clone(),
            lam: lam_min,
        };
        if check_coloop_lambda_cell_quartic(m_grid, n, j, s, m_h, g, r, w_hi, case_a, &full_c) {
            rev_cells.push(full_c);
            rev_cells.reverse();
            return Some(rev_cells);
        }
        if rev_cells.len() + 1 >= max_cells {
            return None;
        }
        let hi_f = hi.to_f64();
        let lo_bound = wf_min.to_f64();
        if lo_bound == 0.0 {
            let mut l_lo = (1e-10f64.min(hi_f * 1e-6)).ln();
            let mut l_hi = hi_f.ln();
            let mut best: Option<(BigRat, BigRat)> = None;
            for _ in 0..26 {
                let mid_f = (0.5 * (l_lo + l_hi)).exp();
                let cand_opt = clean_rat_in(mid_f * 0.999, (hi_f * 0.9999).min(mid_f * 1.001 + 1e-12), &wf_min, &hi);
                let Some(cand) = cand_opt else {
                    l_lo = mid_f.ln();
                    continue;
                };
                if cand <= wf_min || cand >= hi {
                    l_lo = mid_f.ln();
                    continue;
                }
                let lam = opt_lam_quartic(m_grid, g, r, w_hi, case_a, &cand);
                let c_try = ColoopWfCellRs {
                    wf_lo: cand.clone(),
                    wf_hi: hi.clone(),
                    lam: lam.clone(),
                };
                if check_coloop_lambda_cell_quartic(m_grid, n, j, s, m_h, g, r, w_hi, case_a, &c_try) {
                    l_hi = cand.to_f64().ln();
                    best = Some((cand, lam));
                } else {
                    l_lo = mid_f.ln();
                }
            }
            let (mut b_lo, mut b_lam) = best?;
            // Try slightly cleaner denominator up to +15% right
            if let Some(cc) = clean_rat_in(b_lo.to_f64(), (hi_f * 0.99).min(b_lo.to_f64() * 1.15), &wf_min, &hi) {
                if cc < hi {
                    let lc = opt_lam_quartic(m_grid, g, r, w_hi, case_a, &cc);
                    let c_try = ColoopWfCellRs {
                        wf_lo: cc.clone(),
                        wf_hi: hi.clone(),
                        lam: lc.clone(),
                    };
                    if check_coloop_lambda_cell_quartic(m_grid, n, j, s, m_h, g, r, w_hi, case_a, &c_try) {
                        b_lo = cc;
                        b_lam = lc;
                    }
                }
            }
            rev_cells.push(ColoopWfCellRs {
                wf_lo: b_lo.clone(),
                wf_hi: hi,
                lam: b_lam,
            });
            hi = b_lo;
        } else {
            let mut a_lo = lo_bound;
            let mut a_hi = hi_f;
            let mut best: Option<(BigRat, BigRat)> = None;
            for _ in 0..22 {
                let mid_f = 0.5 * (a_lo + a_hi);
                let cand_opt = clean_rat_in(mid_f, hi_f.min(mid_f + (a_hi - a_lo) * 0.1 + 1e-9), &wf_min, &hi);
                let Some(cand) = cand_opt else {
                    a_lo = mid_f;
                    continue;
                };
                if cand <= wf_min || cand >= hi {
                    a_lo = mid_f;
                    continue;
                }
                let lam = opt_lam_quartic(m_grid, g, r, w_hi, case_a, &cand);
                let c_try = ColoopWfCellRs {
                    wf_lo: cand.clone(),
                    wf_hi: hi.clone(),
                    lam: lam.clone(),
                };
                if check_coloop_lambda_cell_quartic(m_grid, n, j, s, m_h, g, r, w_hi, case_a, &c_try) {
                    a_hi = cand.to_f64();
                    best = Some((cand, lam));
                } else {
                    a_lo = mid_f;
                }
            }
            let (b_lo, b_lam) = best?;
            rev_cells.push(ColoopWfCellRs {
                wf_lo: b_lo.clone(),
                wf_hi: hi,
                lam: b_lam,
            });
            hi = b_lo;
        }
    }
    None
}

pub fn try_build_coloop_level_cert(
    n: usize,
    j: usize,
    a: usize,
    shift_den: usize,
    m_grid: usize,
    m_h: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    max_cells: usize,
) -> Option<ColoopLevelCertRs> {
    let rq_q = rq_with(n, j, a, shift_den);
    let r = BigRat::from_i128(rq_q.num, rq_q.den);
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::from_i128(1, 2);
    let rhs_col = half.sub(&g);
    if BigRat::from_int(2).mul(&r.mul(&r)) > rhs_col.mul(&rhs_col) {
        return None;
    }
    if !check_rpp_s0_quartic_big(n, j, m_h, m_grid, &g, &r, w_lo, w_hi) {
        return None;
    }
    let mut rows = Vec::with_capacity(j - 1);
    for s in 1..j {
        let ca = build_coloop_case_greedy(m_grid, n, j, s, m_h, &g, &r, w_lo, w_hi, true, max_cells)?;
        let cb = build_coloop_case_greedy(m_grid, n, j, s, m_h, &g, &r, w_lo, w_hi, false, max_cells)?;
        rows.push((ca, cb));
    }
    assert!(check_rpp_coloop_quartic_level_big(n, j, m_h, m_grid, &r, w_lo, w_hi, &rows));
    Some(ColoopLevelCertRs {
        j,
        a,
        m_grid,
        m_h,
        r,
        coloop_rows: rows,
    })
}

/// Fast `f64` mirror of `q_quartic_of_w_up_big`.
#[inline]
fn q_quartic_of_w_up_f64(m_grid: usize, w: f64) -> f64 {
    if m_grid == 0 {
        return 2.0;
    }
    if w <= 0.0 {
        return 1.0;
    }
    let mg = m_grid as f64;
    let mut lo = 0usize;
    let mut hi = m_grid;
    while lo < hi {
        let mid = (lo + hi) / 2;
        let t = (mid as f64) / mg;
        let t2 = t * t;
        let t4 = t2 * t2;
        let t8 = t4 * t4;
        if w * (1.0 + t) <= t8 {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    1.0 + (hi as f64) / mg
}

#[inline]
fn q_sum_upper_quartic_f64(m_grid: usize, has_k0: bool, k: usize, w_hi: f64) -> f64 {
    if k == 0 {
        return 0.0;
    }
    if has_k0 {
        if k <= 1 {
            return 2.0;
        }
        let avg = ((w_hi - 0.5) / ((k - 1) as f64)).clamp(0.0, 0.5);
        2.0 + ((k - 1) as f64) * q_quartic_of_w_up_f64(m_grid, avg)
    } else {
        let avg = (w_hi / (k as f64)).clamp(0.0, 0.5);
        (k as f64) * q_quartic_of_w_up_f64(m_grid, avg)
    }
}

#[inline]
fn q_h_subcell_upper_quartic_f64(
    m_grid: usize,
    case_a: bool,
    k: usize,
    wf_hi: f64,
    wh_lo: f64,
    wh_hi: f64,
) -> f64 {
    if !case_a || wh_hi < 0.5 {
        q_sum_upper_quartic_f64(m_grid, false, k, wh_hi)
    } else if wf_hi - 0.5 < wh_lo {
        q_sum_upper_quartic_f64(m_grid, true, k, wh_hi)
    } else {
        q_sum_upper_quartic_f64(m_grid, true, k, wh_hi).max(q_sum_upper_quartic_f64(m_grid, false, k, wh_hi))
    }
}

fn check_rpp_s0_quartic_f64(n: usize, j: usize, m_h: usize, m_grid: usize, g: f64, r: f64, w_lo: f64, w_hi: f64) -> bool {
    let four_r2 = 4.0 * r * r;
    let q_all = q_sum_upper_quartic_f64(m_grid, true, n, w_hi);
    let diff_full = (j + 1) as f64 - (2 * n) as f64 * g;
    if diff_full < 0.0 || four_r2 * q_all * (j as f64) > diff_full * diff_full {
        return false;
    }
    if j < 2 {
        return true;
    }
    for rho in 2..=j {
        let k_max = (n - 1).min(n + rho - (j + 2));
        for k in 1..=k_max {
            if k + j + 2 > n + rho {
                continue;
            }
            let wg_min = (w_lo - 0.5 * (n - k) as f64).max(0.0);
            let wg_max = (0.5 * k as f64).min(w_hi);
            if wg_max < wg_min {
                continue;
            }
            let diff = (rho as f64) - (2 * k) as f64 * g;
            if diff < 0.0 {
                return false;
            }
            let diff2 = diff * diff;
            let step = (wg_max - wg_min) / (m_h as f64);
            for p in 0..m_h {
                let wg_lo = wg_min + (p as f64) * step;
                let wg_hi = if p + 1 == m_h { wg_max } else { wg_min + ((p + 1) as f64) * step };
                let q_g = q_h_subcell_upper_quartic_f64(m_grid, true, k, w_hi, wg_lo, wg_hi);
                let h_g = ((rho as f64) - wg_lo / w_hi).min(j as f64).max(0.0);
                if four_r2 * q_g * h_g > diff2 {
                    return false;
                }
            }
        }
    }
    true
}

fn check_coloop_cell_f64(
    m_grid: usize,
    n: usize,
    j: usize,
    s: usize,
    m_h: usize,
    g: f64,
    r: f64,
    w_hi: f64,
    case_a: bool,
    wf_lo: f64,
    wf_hi: f64,
) -> bool {
    let k_f = n - s;
    let rho_f = j - s + 1;
    let w_cap = if case_a { (w_hi - wf_lo).clamp(0.0, 0.5) } else { 0.5 };
    let q_cap = if case_a { q_quartic_of_w_up_f64(m_grid, w_cap) } else { 2.0 };
    let rhs_col = 0.5 - g;
    let rhs_col2 = rhs_col * rhs_col;
    let r2 = r * r;
    let r2_qcap = r2 * q_cap;
    if r2_qcap > rhs_col2 {
        return false;
    }
    let lam = if wf_lo <= 0.0 {
        0.0
    } else if w_cap <= 0.0 {
        1.0
    } else {
        let k_f_val = rhs_col2 / r2_qcap - 1.0;
        let a_c = 1.0 / wf_lo - 1.0 / w_hi;
        let b_c = 2.0 / w_hi;
        let c_c = -(1.0 / w_hi + k_f_val / w_cap);
        if a_c > 1e-12 {
            ((-b_c + (b_c * b_c - 4.0 * a_c * c_c).max(0.0).sqrt()) / (2.0 * a_c)).clamp(0.0, 1.0)
        } else {
            (-c_c / b_c).clamp(0.0, 1.0)
        }
    };
    let oml = 1.0 - lam;
    let four_r2 = 4.0 * r2;
    let q_f = q_sum_upper_quartic_f64(m_grid, case_a, k_f, wf_hi);
    let h_f = (j - s) as f64 + oml * oml * (1.0 - wf_lo / w_hi).max(0.0);
    let diff_f = (rho_f as f64) - (2 * k_f) as f64 * g;
    if diff_f < 0.0 || four_r2 * q_f * h_f > diff_f * diff_f {
        return false;
    }
    if j - s >= 2 {
        let alpha_hi = if lam == 0.0 { -1.0 / w_hi } else { lam * lam / wf_lo - oml * oml / w_hi };
        for rho in 2..=(j - s) {
            let k_max = (k_f - 1).min(n + rho - (j + 2));
            for k in 1..=k_max {
                if k + j + 2 > n + rho {
                    continue;
                }
                let wh_min = (wf_lo - 0.5 * (k_f - k) as f64).max(0.0);
                let wh_max = (0.5 * k as f64).min(wf_hi);
                if wh_max < wh_min {
                    continue;
                }
                let diff = (rho as f64) - (2 * k) as f64 * g;
                if diff < 0.0 {
                    return false;
                }
                let diff2 = diff * diff;
                let step = (wh_max - wh_min) / (m_h as f64);
                for p in 0..m_h {
                    let wh_lo = wh_min + (p as f64) * step;
                    let wh_hi = if p + 1 == m_h { wh_max } else { wh_min + ((p + 1) as f64) * step };
                    let q_h = q_h_subcell_upper_quartic_f64(m_grid, case_a, k, wf_hi, wh_lo, wh_hi);
                    let t_hi = if alpha_hi >= 0.0 {
                        (rho as f64) + alpha_hi * wh_hi
                    } else {
                        (rho as f64) + alpha_hi * wh_lo
                    };
                    let h_h = if wf_lo > 0.0 {
                        let t1 = (rho as f64) - wh_lo / wf_hi + oml * oml * (wh_hi / wf_lo - wh_lo / w_hi);
                        t1.min(t_hi).min((j - s + 1) as f64).max(0.0)
                    } else {
                        t_hi.min((j - s + 1) as f64).max(0.0)
                    };
                    if four_r2 * q_h * h_h > diff2 {
                        return false;
                    }
                }
            }
        }
    }
    true
}

fn check_coloop_case_f64(
    m_grid: usize,
    n: usize,
    j: usize,
    s: usize,
    m_h: usize,
    g: f64,
    r: f64,
    w_lo: f64,
    w_hi: f64,
    case_a: bool,
    max_cells: usize,
) -> bool {
    let k_f = n - s;
    let wf_min = if case_a {
        0.5f64.max(w_lo - 0.5 * s as f64)
    } else {
        0.0f64.max(w_lo - 0.5 * s as f64)
    };
    let wf_max = if case_a {
        (0.5 * k_f as f64).min(w_hi)
    } else {
        (0.5 * k_f as f64).min(w_hi - 0.5)
    };
    if wf_max < wf_min {
        return true;
    }
    if wf_max <= 0.0 {
        return false;
    }
    let mut hi = wf_max;
    for step_idx in 0..max_cells {
        if check_coloop_cell_f64(m_grid, n, j, s, m_h, g, r, w_hi, case_a, wf_min, hi) {
            return true;
        }
        if step_idx + 1 >= max_cells {
            return false;
        }
        if wf_min == 0.0 {
            let mut l_lo = (1e-10f64.min(hi * 1e-6)).ln();
            let mut l_hi = hi.ln();
            let mut found = false;
            let mut best = hi;
            for _ in 0..22 {
                let mid = (0.5 * (l_lo + l_hi)).exp();
                if check_coloop_cell_f64(m_grid, n, j, s, m_h, g, r, w_hi, case_a, mid, hi) {
                    l_hi = mid.ln();
                    best = mid;
                    found = true;
                } else {
                    l_lo = mid.ln();
                }
            }
            if !found {
                return false;
            }
            hi = best;
        } else {
            let mut a_lo = wf_min;
            let mut a_hi = hi;
            let mut found = false;
            let mut best = hi;
            for _ in 0..18 {
                let mid = 0.5 * (a_lo + a_hi);
                if check_coloop_cell_f64(m_grid, n, j, s, m_h, g, r, w_hi, case_a, mid, hi) {
                    a_hi = mid;
                    best = mid;
                    found = true;
                } else {
                    a_lo = mid;
                }
            }
            if !found {
                return false;
            }
            hi = best;
        }
    }
    false
}

fn check_coloop_level_f64(
    n: usize,
    j: usize,
    a: usize,
    shift_den: usize,
    m_grid: usize,
    m_h: usize,
    w_lo: f64,
    w_hi: f64,
    max_cells: usize,
) -> bool {
    let rq_q = rq_with(n, j, a, shift_den);
    let r = (rq_q.num as f64) / (rq_q.den as f64);
    let g = 1.0 / ((n + 1) as f64);
    let rhs_col = 0.5 - g;
    if 2.0 * r * r > rhs_col * rhs_col {
        return false;
    }
    if !check_rpp_s0_quartic_f64(n, j, m_h, m_grid, g, r, w_lo, w_hi) {
        return false;
    }
    for s in 1..j {
        if !check_coloop_case_f64(m_grid, n, j, s, m_h, g, r, w_lo, w_hi, true, max_cells) {
            return false;
        }
        if !check_coloop_case_f64(m_grid, n, j, s, m_h, g, r, w_lo, w_hi, false, max_cells) {
            return false;
        }
    }
    true
}

/// Fast `f64`-only `a_j` (`j = 1..=max_j`) for quick merge-trial filtering.
pub fn compute_slice_coloop_quartic_avec_f64(
    n: usize,
    max_j: usize,
    m_grid: usize,
    m_h: usize,
    w_lo: Q128,
    w_hi: Q128,
    shift_den: usize,
    max_cells: usize,
) -> Vec<usize> {
    let wlo_f = (w_lo.num as f64) / (w_lo.den as f64);
    let whi_f = (w_hi.num as f64) / (w_hi.den as f64);
    let mut avec = vec![0usize; max_j];
    for j in 1..=max_j {
        let a_max = shift_den * (n - j) - (shift_den + 1);
        let mut lo = 0usize;
        let mut hi = a_max;
        let mut best_f = 0usize;
        while lo <= hi {
            let mid = lo + (hi - lo) / 2;
            if check_coloop_level_f64(n, j, mid, shift_den, m_grid, m_h, wlo_f, whi_f, max_cells) {
                best_f = mid;
                lo = mid + 1;
            } else if mid == 0 {
                break;
            } else {
                hi = mid - 1;
            }
        }
        avec[j - 1] = best_f;
    }
    avec
}

/// Fast `f64` pre-search + exact `BigRat` refinement for optimal `a_j` (`j = 1..=max_j`).
pub fn compute_slice_coloop_quartic_avec(
    n: usize,
    max_j: usize,
    m_grid: usize,
    m_h: usize,
    w_lo: Q128,
    w_hi: Q128,
    shift_den: usize,
    max_cells: usize,
) -> Vec<usize> {
    let wlo_f = (w_lo.num as f64) / (w_lo.den as f64);
    let whi_f = (w_hi.num as f64) / (w_hi.den as f64);
    let wlo_b = BigRat::from_i128(w_lo.num, w_lo.den);
    let whi_b = BigRat::from_i128(w_hi.num, w_hi.den);
    let mut avec = vec![0usize; max_j];
    for j in 1..=max_j {
        let a_max = shift_den * (n - j) - (shift_den + 1);
        let mut lo = 0usize;
        let mut hi = a_max;
        let mut best_f = 0usize;
        while lo <= hi {
            let mid = lo + (hi - lo) / 2;
            if check_coloop_level_f64(n, j, mid, shift_den, m_grid, m_h, wlo_f, whi_f, max_cells) {
                best_f = mid;
                lo = mid + 1;
            } else if mid == 0 {
                break;
            } else {
                hi = mid - 1;
            }
        }
        // Refine around `best_f` with exact BigRat certifier (usually 1-2 calls!)
        let mut cur = best_f.min(a_max);
        if try_build_coloop_level_cert(n, j, cur, shift_den, m_grid, m_h, &wlo_b, &whi_b, max_cells).is_some() {
            while cur < a_max
                && try_build_coloop_level_cert(n, j, cur + 1, shift_den, m_grid, m_h, &wlo_b, &whi_b, max_cells)
                    .is_some()
            {
                cur += 1;
            }
            avec[j - 1] = cur;
        } else {
            // Binary search in `[0, cur - 1]` if `cur > 0`
            let mut b_lo = 0usize;
            let mut b_hi = cur.saturating_sub(1);
            let mut best = 0usize;
            // Try stepping down a few first before full bisection
            let mut stepped = false;
            for d in 1..=4usize {
                if cur >= d {
                    let cand = cur - d;
                    if try_build_coloop_level_cert(n, j, cand, shift_den, m_grid, m_h, &wlo_b, &whi_b, max_cells)
                        .is_some()
                    {
                        best = cand;
                        stepped = true;
                        break;
                    }
                    b_hi = cand.saturating_sub(1);
                }
            }
            if !stepped && cur > 4 {
                while b_lo <= b_hi {
                    let mid = b_lo + (b_hi - b_lo) / 2;
                    if try_build_coloop_level_cert(n, j, mid, shift_den, m_grid, m_h, &wlo_b, &whi_b, max_cells)
                        .is_some()
                    {
                        best = mid;
                        b_lo = mid + 1;
                    } else if mid == 0 {
                        break;
                    } else {
                        b_hi = mid - 1;
                    }
                }
            }
            avec[j - 1] = best;
        }
    }
    avec
}

/// Build fastest-to-check Lean `ColoopLevelCertRs` for a fixed `(n, j, a, [w_lo, w_hi])` by trying
/// increasing `(m_grid, m_h, max_cells)` tiers (minimizing Lean `decide +kernel` runtime while
/// certifying the EXACT `a`!).
pub fn build_fastest_coloop_level_cert(
    n: usize,
    j: usize,
    a: usize,
    shift_den: usize,
    w_lo: Q128,
    w_hi: Q128,
) -> ColoopLevelCertRs {
    let wlo_b = BigRat::from_i128(w_lo.num, w_lo.den);
    let whi_b = BigRat::from_i128(w_hi.num, w_hi.den);
    let tiers: &[(usize, usize, usize)] = &[
        (128, 1, 5),
        (256, 1, 6),
        (512, 1, 8),
        (256, 2, 6),
        (512, 2, 8),
        (512, 4, 10),
        (512, 4, 16),
    ];
    for &(mg, mh, mc) in tiers {
        if let Some(cert) = try_build_coloop_level_cert(n, j, a, shift_den, mg, mh, &wlo_b, &whi_b, mc) {
            return cert;
        }
    }
    panic!(
        "build_fastest_coloop_level_cert failed for n={} j={} a={} [{}/{}, {}/{}]",
        n, j, a, w_lo.num, w_lo.den, w_hi.num, w_hi.den
    );
}
"""


def build_staged_w17_quartic_patch(
    deg2_by_n: Dict[int, List[Tuple[int, int, int]]],
    cone_by_n: Dict[int, List[Tuple[int, int, int]]],
    calc_by_n: Dict[int, List[Tuple[str, bool, int, int, int, int, int, int, str]]],
    cushion: float,
    m_grid: int,
    m_h: int,
    shift_den: int,
) -> str:
    """Build Rust patch appended to `staged_lin.rs` for W17Quartic `k = 12..17` (`n = 11..16`)."""
    deg2_arms = []
    for n, entries in sorted(deg2_by_n.items()):
        ent_s = ", ".join(f"({r}, {a}, {mg})" for (r, a, mg) in entries)
        deg2_arms.append(f"        {n} => vec![{ent_s}],")
    deg2_match_rs = "\n".join(deg2_arms)

    cone_arms = []
    for n, entries in sorted(cone_by_n.items()):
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

    return f"""
// ==============================================================================
// Campaign D Wave D4 Back-Port (`k = 12..17`, `n = 11..16`):
// `QuarticColoopBridge` (`Mix(.50, 1/4)` + `ColoopLambdaShift` + `Lagrange-(C, E')`
//  + `Subset-GCD Dmax` + `W`-coupled `th2` + `Vor2D` + `SpecConeV3`)
// ==============================================================================

fn w17_deg2_caps_entries(n: usize) -> Vec<(usize, usize, usize)> {{
    match n {{
{deg2_match_rs}
        _ => Vec::new(),
    }}
}}

fn w17_cone_caps_entries(n: usize) -> Vec<(usize, usize, usize)> {{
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

fn w17_subset_dmax_table(n: usize) -> Vec<u64> {{
    // Bit-for-bit mirror of `QuarticSharpCore.subsetDmaxTable n`
    match n {{
        11 => vec![1, 1, 2, 4, 14, 104],
        12 => vec![1, 1, 2, 4, 14, 63],
        13 => vec![1, 1, 2, 4, 9, 36, 288],
        14 => vec![1, 1, 2, 4, 9, 36, 288],
        15 => vec![1, 1, 2, 4, 9, 36, 180],
        16 => vec![1, 1, 2, 4, 9, 36, 180],
        _ => panic!("w17_subset_dmax_table: unsupported n={{}}", n),
    }}
}}

fn w17_pmin_lists_for_n(n: usize) -> Vec<(String, u64)> {{
    match n {{
        11 => vec![("p_gt_12".into(), 13), ("B47".into(), 47), ("B137".into(), 137)],
        12 => vec![("p_gt_13".into(), 17), ("B157".into(), 157), ("B167".into(), 167)],
        13 => vec![("p_gt_14".into(), 17), ("B191".into(), 191)],
        14 => vec![("p_gt_15".into(), 17), ("p_ge_191".into(), 191), ("B211".into(), 211)],
        15 => vec![("p_gt_16".into(), 17), ("p_ge_181".into(), 181), ("p_ge_191".into(), 191)],
        16 => vec![("p_gt_17".into(), 19), ("p_ge_211".into(), 211), ("p_ge_257".into(), 257)],
        _ => panic!("w17_pmin_lists_for_n: unsupported n={{}}", n),
    }}
}}

fn w17_ranks_for_n(n: usize) -> Vec<usize> {{
    match n {{
        11 => vec![2, 3, 4, 5, 6, 7],
        12 => vec![3, 4, 5, 6, 7, 8],
        13 => vec![3, 4, 5, 6, 7, 8],
        14 => vec![4, 5, 6, 7, 8, 9],
        15 => vec![4, 5, 6, 7, 8, 9],
        16 => vec![4, 5, 6, 7, 8, 9],
        _ => panic!("w17_ranks_for_n: unsupported n={{}}", n),
    }}
}}

fn w17_max_j_for_n(n: usize) -> usize {{
    match n {{
        11 => 9,
        12 => 9,
        13 => 10,
        14 => 10,
        15 => 11,
        16 => 12,
        _ => panic!("w17_max_j_for_n: unsupported n={{}}", n),
    }}
}}

fn build_cell_specs_w17(
    n: usize,
    dp_cells: &[(usize, usize, usize)],
    h_map: &BTreeMap<usize, BigRat>,
    cone_caps: &BTreeMap<(usize, usize), usize>,
    gmap: Option<&BTreeMap<(usize, usize), usize>>,
) -> Vec<CellSpec> {{
    let q14 = BigRat::from_i128(((n - 3) * (n - 3)) as i128, (4 * (n + 1) * (n + 1)) as i128);
    let q29 = BigRat::from_i128(
        4 * ((2 * n as i128 - 7) * (2 * n as i128 - 7)),
        (81 * (n + 1) * (n + 1)) as i128,
    );
    let mut out = Vec::new();
    for &(r, a_supp, dc_dp) in dp_cells {{
        let mut dc = dc_dp;
        if let Some(&sc) = cone_caps.get(&(r, a_supp)) {{
            dc = dc.min(sc);
        }}
        if let Some(gm) = gmap {{
            if let Some(&gcap) = gm.get(&(r, a_supp)) {{
                if gcap == 0 {{
                    continue;
                }}
                dc = dc.min(gcap);
            }}
        }}
        if dc == 0 {{
            continue;
        }}
        let h_r = h_map[&r].clone();
        if n <= 14 {{
            out.push(CellSpec {{
                r,
                a_supp,
                d_cell: dc,
                h_r,
                last_f_floor: BigRat::zero(),
            }});
            continue;
        }}
        // n == 15 or n == 16 (`rieszDelta > 5.13`, `w = 1/2 = 1/Q_max` via `half_mul_euclid_le_wNormSq_quartic`)
        if r == 4 && a_supp >= 8 && dc <= 175 * (a_supp - 5) {{
            out.push(CellSpec {{
                r,
                a_supp,
                d_cell: dc,
                h_r: h_r.clone(),
                last_f_floor: q14.clone(),
            }});
            if n == 15 && a_supp == 8 {{
                out.push(CellSpec {{
                    r,
                    a_supp,
                    d_cell: dc.min(285),
                    h_r,
                    last_f_floor: q29.clone(),
                }});
            }}
            continue;
        }}
        if r == 4 && a_supp == 6 {{
            let dcap = if n == 15 {{ 225 }} else {{ 133 }};
            let dc_eff = dc.min(dcap);
            out.push(CellSpec {{
                r,
                a_supp,
                d_cell: dc_eff,
                h_r: h_r.clone(),
                last_f_floor: q14.clone(),
            }});
            let ex_list: &[(usize, i128)] = if n == 15 {{
                &[
                    (48, 696),
                    (64, 1680),
                    (72, 1149),
                    (120, 1462),
                    (147, 1093),
                    (174, 1276),
                    (193, 1258),
                    (225, 1258),
                ]
            }} else {{
                &[
                    (48, 735),
                    (64, 1734),
                    (72, 1207),
                    (120, 1507),
                ]
            }};
            for &(dex, cnum) in ex_list {{
                if dex <= dc_eff {{
                    out.push(CellSpec {{
                        r,
                        a_supp,
                        d_cell: dex,
                        h_r: h_r.clone(),
                        last_f_floor: BigRat::from_i128(cnum, 10000),
                    }});
                }}
            }}
            continue;
        }}
        if r == 4 && a_supp == 7 {{
            let dcap = if n == 15 {{ 225 }} else {{ 171 }};
            out.push(CellSpec {{
                r,
                a_supp,
                d_cell: dc.min(dcap),
                h_r: h_r.clone(),
                last_f_floor: q14.clone(),
            }});
            out.push(CellSpec {{
                r,
                a_supp,
                d_cell: dc.min(126),
                h_r,
                last_f_floor: q29.clone(),
            }});
            continue;
        }}
        out.push(CellSpec {{
            r,
            a_supp,
            d_cell: dc,
            h_r,
            last_f_floor: BigRat::zero(),
        }});
    }}
    out
}}

// ==============================================================================
// Stage-2 `Lagrange-(C, E')` + `Subset-GCD Dmax` + `W`-Coupled `th2` + PDD
// Bit-for-bit mirrors of `QuarticSharpCore` & `QuarticColoopBridge`
// ==============================================================================

const M_STAGE2_TH2: usize = 256;

fn q_prod_nok0_cap_w_quartic(m_grid: usize, w_hi: &BigRat, s: usize) -> BigRat {{
    if s == 0 {{
        return BigRat::one();
    }}
    let half = BigRat::from_i128(1, 2);
    let diff = w_hi.sub(&half);
    let w_avg = if !diff.is_pos() {{
        BigRat::zero()
    }} else {{
        let raw = diff.div(&BigRat::from_int(s as i128));
        if raw > half {{ half }} else {{ raw }}
    }};
    crate::rpp_w::q_quartic_of_w_up_big(m_grid, &w_avg).pow(s as u32)
}}

fn q_prod_cap_w_quartic(m_grid: usize, w_hi: &BigRat, r: usize) -> BigRat {{
    if r == 0 {{
        BigRat::one()
    }} else if r == 1 {{
        BigRat::from_int(2)
    }} else {{
        BigRat::from_int(2).mul(&q_prod_nok0_cap_w_quartic(m_grid, w_hi, r - 1))
    }}
}}

fn th2_quartic_w_rat(m_grid: usize, j: usize, w_hi: &BigRat, fj: &BigRat) -> BigRat {{
    q_prod_cap_w_quartic(m_grid, w_hi, j).mul(&fj.div(&BigRat::from_int(j as i128)).pow(j as u32))
}}

#[inline]
fn rpp_w_quartic_tq_big(t: &BigRat) -> BigRat {{
    t.pow(8).div(&BigRat::one().add(t))
}}

#[inline]
fn hi_quartic_q_big(t: &BigRat) -> BigRat {{
    let one_t = BigRat::one().add(t);
    t.pow(8)
        .mul(&BigRat::from_int(8).add(&BigRat::from_int(7).mul(t)))
        .div(&one_t.mul(&one_t))
}}

#[inline]
fn h_out_quartic_q_big(t: &BigRat) -> BigRat {{
    t.pow(8)
        .mul(&BigRat::from_int(8).add(&BigRat::from_int(7).mul(t)))
        .div(&BigRat::one().add(t))
}}

fn taylor_exp_lo_step_big(y: &BigRat) -> BigRat {{
    let y2 = y.mul(y);
    let y3 = y2.mul(y);
    let y4 = y2.mul(&y2);
    BigRat::one()
        .add(y)
        .add(&y2.div(&BigRat::from_int(2)))
        .add(&y3.div(&BigRat::from_int(6)))
        .add(&y4.div(&BigRat::from_int(24)))
}}

fn taylor_exp_lo_big(k_steps: usize, x: &BigRat) -> BigRat {{
    taylor_exp_lo_step_big(&x.div(&BigRat::from_int(k_steps as i128))).pow(k_steps as u32)
}}

fn taylor_exp_neg_lo_step_big(y: &BigRat) -> BigRat {{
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

#[derive(Clone, Debug)]
struct LagrangeMinCertRs {{
    mu: BigRat,
    t_l: BigRat,
    t_r: BigRat,
    k_exp: usize,
    bound: BigRat,
}}

#[derive(Clone, Debug)]
struct LagrangeMoutCertRs {{
    mu: BigRat,
    t_l: BigRat,
    t_r: BigRat,
    k_exp: usize,
    bound: BigRat,
}}

#[derive(Clone, Debug)]
struct ExpEndpointCertRs {{
    k_lo: usize,
    k_hi: usize,
    bound: BigRat,
}}

#[derive(Clone, Debug)]
struct Stage2LagrangeSplitCertRs {{
    min_c: LagrangeMinCertRs,
    mout_c: LagrangeMoutCertRs,
    end_c: ExpEndpointCertRs,
    min_e: LagrangeMinCertRs,
    mout_e: LagrangeMoutCertRs,
    end_e: ExpEndpointCertRs,
}}

#[derive(Clone, Debug)]
struct Stage2LagrangeDmaxRowRs {{
    k: usize,
    r: usize,
    j: usize,
    a: usize,
    d_max: u64,
    lag_bound: BigRat,
    is_sharp: bool,
    split_certs: Vec<Stage2LagrangeSplitCertRs>,
    lam_hi: BigRat,
    u_cert: (u32, u32, BigRat),
}}

#[derive(Clone, Debug)]
struct Stage2LagrangePddRowRs {{
    k: usize,
    r: usize,
    j: usize,
    a: usize,
    gp: u64,
    m_c: u32,
    k_c: u32,
    c_c: u64,
    d_c: u64,
    lag_bound: BigRat,
    is_sharp: bool,
    split_certs: Vec<Stage2LagrangeSplitCertRs>,
    lam_hi: BigRat,
    u_cert: (u32, u32, BigRat),
}}

/// Compact rational upper bound `>= raw_num / raw_den` with ~10 bits mantissa, ZERO `BigUint::gcd`s!
fn compact_rat_upper_num_den(raw_num: &BigUint, raw_den: &BigUint) -> BigRat {{
    assert!(!raw_num.is_zero() && !raw_den.is_zero());
    let log2_f = (raw_num.log_f64() - raw_den.log_f64()) / std::f64::consts::LN_2;
    if log2_f.is_finite() && log2_f > -900.0 && log2_f < 900.0 {{
        let k2 = (10.0 - log2_f).ceil() as i32;
        if k2 >= 0 {{
            let shift = k2 as usize;
            let scaled = raw_num.shl(shift);
            let (q, rem) = scaled.div_rem(raw_den);
            let num = if rem.is_zero() {{ q }} else {{ q.add(&BigUint::one()) }};
            let den = BigUint::one().shl(shift);
            return BigRat::from_big(false, num, den);
        }} else {{
            let shift = (-k2) as usize;
            let den_s = raw_den.shl(shift);
            let (q, rem) = raw_num.div_rem(&den_s);
            let num = (if rem.is_zero() {{ q }} else {{ q.add(&BigUint::one()) }}).shl(shift);
            return BigRat::from_big(false, num, BigUint::one());
        }}
    }}
    BigRat::from_big(false, raw_num.clone(), raw_den.clone())
}}

/// Compact rational upper bound `>= raw` with ~10 bits mantissa and power-of-2 scale (fast in Lean kernel).
fn compact_rat_upper(raw: &BigRat) -> BigRat {{
    assert!(raw.is_pos());
    compact_rat_upper_num_den(&raw.num, &raw.den)
}}

fn check_lagrange_min_cert(cert: &LagrangeMinCertRs) -> bool {{
    if cert.mu.neg || cert.k_exp == 0 || !cert.bound.is_pos() {{
        return false;
    }}
    if !cert.t_l.is_pos() || cert.t_l > cert.t_r || cert.t_r > BigRat::one() {{
        return false;
    }}
    let eight = BigRat::from_int(8);
    if cert.mu.mul(&hi_quartic_q_big(&cert.t_l)) > eight {{
        return false;
    }}
    if cert.t_r != BigRat::one() && cert.mu.mul(&hi_quartic_q_big(&cert.t_r)) < eight {{
        return false;
    }}
    let tay = taylor_exp_lo_big(cert.k_exp, &cert.mu.mul(&rpp_w_quartic_tq_big(&cert.t_l)));
    cert.t_r.pow(8) <= cert.bound.mul(&tay)
}}

fn check_lagrange_mout_cert(n: usize, cert: &LagrangeMoutCertRs) -> bool {{
    if n < 8 || cert.mu.neg || cert.k_exp == 0 || !cert.bound.is_pos() {{
        return false;
    }}
    if !cert.t_l.is_pos() || cert.t_l > cert.t_r || cert.t_r > BigRat::one() {{
        return false;
    }}
    let eight = BigRat::from_int(8);
    let nm8 = BigRat::from_int((n - 8) as i128);
    if nm8.mul(&cert.t_l).add(&cert.mu.mul(&h_out_quartic_q_big(&cert.t_l))) > eight {{
        return false;
    }}
    if cert.t_r != BigRat::one()
        && nm8.mul(&cert.t_r).add(&cert.mu.mul(&h_out_quartic_q_big(&cert.t_r))) < eight
    {{
        return false;
    }}
    let tay = taylor_exp_lo_big(cert.k_exp, &cert.mu.mul(&rpp_w_quartic_tq_big(&cert.t_l)));
    cert.t_r.pow(8) <= cert.bound.mul(&BigRat::one().add(&cert.t_l).pow(n as u32)).mul(&tay)
}}

fn check_exp_div_pow_q(k_exp: usize, m: usize, x: &BigRat, w: &BigRat, cap: &BigRat) -> bool {{
    if k_exp == 0 || !w.is_pos() || !cap.is_pos() {{
        return false;
    }}
    let cw = cap.mul(&w.pow(m as u32));
    if !x.is_pos() {{
        let neg_x = BigRat::zero().sub(x);
        let step = taylor_exp_lo_step_big(&neg_x.div(&BigRat::from_int(k_exp as i128)));
        cw.den.mul(&step.den.pow(k_exp as u32)) <= cw.num.mul(&step.num.pow(k_exp as u32))
    }} else {{
        let step = taylor_exp_neg_lo_step_big(&x.div(&BigRat::from_int(k_exp as i128)));
        step.is_pos() && cw.den.mul(&step.den.pow(k_exp as u32)) <= cw.num.mul(&step.num.pow(k_exp as u32))
    }}
}}

fn check_exp_endpoint_cert(
    m: usize,
    mu: &BigRat,
    alpha: &BigRat,
    beta: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    cert: &ExpEndpointCertRs,
) -> bool {{
    let x_lo = mu.mul(&alpha.mul(w_lo).sub(beta));
    let x_hi = mu.mul(&alpha.mul(w_hi).sub(beta));
    check_exp_div_pow_q(cert.k_lo, m, &x_lo, w_lo, &cert.bound)
        && check_exp_div_pow_q(cert.k_hi, m, &x_hi, w_hi, &cert.bound)
}}

fn check_stage2_lagrange_split_cert(
    n: usize,
    k: usize,
    r_c: usize,
    r_e: usize,
    is_sharp: bool,
    w_lo: &BigRat,
    w_hi: &BigRat,
    rho_hi: &BigRat,
    bound: &BigRat,
    cert: &Stage2LagrangeSplitCertRs,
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
        let b_out = if r_e + 1 <= e {{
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
    check_lagrange_min_cert(&cert.min_c)
        && check_lagrange_mout_cert(n, &cert.mout_c)
        && check_exp_endpoint_cert(k, &cert.min_c.mu, rho_hi, &BigRat::zero(), w_lo, w_hi, &cert.end_c)
        && check_lagrange_min_cert(&cert.min_e)
        && check_lagrange_mout_cert(n, &cert.mout_e)
        && check_exp_endpoint_cert(e, &cert.min_e.mu, &BigRat::one(), &beta_e, w_lo, w_hi, &cert.end_e)
}}

fn check_stage2_lagrange_splits_q(
    n: usize,
    k: usize,
    r: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    rho_hi: &BigRat,
    is_sharp: bool,
    bound: &BigRat,
    split_certs: &[Stage2LagrangeSplitCertRs],
) -> bool {{
    let rc_min = r.saturating_sub(n - k);
    let rc_max = r.min(k);
    if k > n || r > n || rc_min > rc_max {{
        return false;
    }}
    let count = rc_max + 1 - rc_min;
    if split_certs.len() < count {{
        return false;
    }}
    for idx in 0..count {{
        let r_c = rc_min + idx;
        let r_e = r - r_c;
        if !check_stage2_lagrange_split_cert(
            n, k, r_c, r_e, is_sharp, w_lo, w_hi, rho_hi, bound, &split_certs[idx],
        ) {{
            return false;
        }}
    }}
    true
}}

fn synth_lagrange_min_cert(mu: &BigRat, tight: bool) -> LagrangeMinCertRs {{
    if mu.is_zero() || mu.to_f64() * 15.0 / 4.0 <= 8.0 {{
        let arg = mu.mul(&BigRat::from_i128(1, 2));
        let k_exp = if arg.is_zero() {{
            1
        }} else {{
            ((arg.to_f64() / if tight {{ 0.25 }} else {{ 0.55 }}).ceil() as usize).max(1)
        }};
        let raw = BigRat::one().div(&taylor_exp_lo_big(k_exp, &arg));
        let bound = if mu.is_zero() {{ BigRat::one() }} else {{ compact_rat_upper(&raw) }};
        let cert = LagrangeMinCertRs {{
            mu: mu.clone(),
            t_l: BigRat::one(),
            t_r: BigRat::one(),
            k_exp,
            bound,
        }};
        assert!(check_lagrange_min_cert(&cert));
        return cert;
    }}
    let mu_f = mu.to_f64();
    let mut lo = 1e-7f64;
    let mut hi = 1.0f64;
    for _ in 0..56 {{
        let mid = 0.5 * (lo + hi);
        if mu_f * mid.powi(8) * (8.0 + 7.0 * mid) / ((1.0 + mid) * (1.0 + mid)) <= 8.0 {{
            lo = mid;
        }} else {{
            hi = mid;
        }}
    }}
    let raw_d = if tight {{
        (1024.0 / lo).ceil().clamp(512.0, 2_097_152.0) as u32
    }} else {{
        (128.0 / lo).ceil().clamp(128.0, 524_288.0) as u32
    }};
    let t_den = raw_d.next_power_of_two() as i128;
    let eight = BigRat::from_int(8);
    let mut t_l = BigRat::from_i128(((lo * t_den as f64).floor() as i128).max(1), t_den);
    while mu.mul(&hi_quartic_q_big(&t_l)) > eight {{
        let nl = (t_l.to_f64() * t_den as f64).round() as i128 - 1;
        t_l = BigRat::from_i128(nl.max(1), t_den);
        if nl <= 1 {{
            break;
        }}
    }}
    let mut t_r = BigRat::from_i128(((hi * t_den as f64).ceil() as i128).min(t_den), t_den);
    if t_r < t_l {{
        t_r = t_l.clone();
    }}
    while t_r < BigRat::one() && mu.mul(&hi_quartic_q_big(&t_r)) < eight {{
        let nr = (t_r.to_f64() * t_den as f64).round() as i128 + 1;
        t_r = BigRat::from_i128(nr.min(t_den), t_den);
    }}
    let arg = mu.mul(&rpp_w_quartic_tq_big(&t_l));
    let k_exp = ((arg.to_f64() / if tight {{ 0.25 }} else {{ 0.55 }}).ceil() as usize).max(1);
    let tay = taylor_exp_lo_big(k_exp, &arg);
    let raw = t_r.pow(8).div(&tay);
    let bound = compact_rat_upper(&raw);
    let cert = LagrangeMinCertRs {{
        mu: mu.clone(),
        t_l,
        t_r,
        k_exp,
        bound,
    }};
    assert!(check_lagrange_min_cert(&cert));
    cert
}}

fn synth_lagrange_mout_cert(n: usize, mu: &BigRat, tight: bool) -> LagrangeMoutCertRs {{
    let mu_f = mu.to_f64();
    let nm8_f = (n - 8) as f64;
    if nm8_f + mu_f * 15.0 / 2.0 <= 8.0 {{
        let arg = mu.mul(&BigRat::from_i128(1, 2));
        let k_exp = if arg.is_zero() {{
            1
        }} else {{
            ((arg.to_f64() / if tight {{ 0.25 }} else {{ 0.55 }}).ceil() as usize).max(1)
        }};
        let raw = BigRat::one().div(&BigRat::from_int(2).pow(n as u32).mul(&taylor_exp_lo_big(k_exp, &arg)));
        let bound = if mu.is_zero() {{ raw }} else {{ compact_rat_upper(&raw) }};
        let cert = LagrangeMoutCertRs {{
            mu: mu.clone(),
            t_l: BigRat::one(),
            t_r: BigRat::one(),
            k_exp,
            bound,
        }};
        assert!(check_lagrange_mout_cert(n, &cert));
        return cert;
    }}
    let mut lo = 1e-7f64;
    let mut hi = 1.0f64;
    for _ in 0..56 {{
        let mid = 0.5 * (lo + hi);
        if nm8_f * mid + mu_f * mid.powi(8) * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0 {{
            lo = mid;
        }} else {{
            hi = mid;
        }}
    }}
    let raw_d = if tight {{
        (1024.0 / lo).ceil().clamp(512.0, 2_097_152.0) as u32
    }} else {{
        (128.0 / lo).ceil().clamp(128.0, 524_288.0) as u32
    }};
    let t_den = raw_d.next_power_of_two() as i128;
    let eight = BigRat::from_int(8);
    let nm8 = BigRat::from_int((n - 8) as i128);
    let mut t_l = BigRat::from_i128(((lo * t_den as f64).floor() as i128).max(1), t_den);
    while nm8.mul(&t_l).add(&mu.mul(&h_out_quartic_q_big(&t_l))) > eight {{
        let nl = (t_l.to_f64() * t_den as f64).round() as i128 - 1;
        t_l = BigRat::from_i128(nl.max(1), t_den);
        if nl <= 1 {{
            break;
        }}
    }}
    let mut t_r = BigRat::from_i128(((hi * t_den as f64).ceil() as i128).min(t_den), t_den);
    if t_r < t_l {{
        t_r = t_l.clone();
    }}
    while t_r < BigRat::one() && nm8.mul(&t_r).add(&mu.mul(&h_out_quartic_q_big(&t_r))) < eight {{
        let nr = (t_r.to_f64() * t_den as f64).round() as i128 + 1;
        t_r = BigRat::from_i128(nr.min(t_den), t_den);
    }}
    let arg = mu.mul(&rpp_w_quartic_tq_big(&t_l));
    let k_exp = if arg.is_zero() {{
        1
    }} else {{
        ((arg.to_f64() / if tight {{ 0.25 }} else {{ 0.55 }}).ceil() as usize).max(1)
    }};
    let tay = taylor_exp_lo_big(k_exp, &arg);
    let raw = t_r
        .pow(8)
        .div(&BigRat::one().add(&t_l).pow(n as u32).mul(&tay));
    let bound = compact_rat_upper(&raw);
    let cert = LagrangeMoutCertRs {{
        mu: mu.clone(),
        t_l,
        t_r,
        k_exp,
        bound,
    }};
    assert!(check_lagrange_mout_cert(n, &cert));
    cert
}}

fn synth_exp_endpoint_cert(
    m: usize,
    mu: &BigRat,
    alpha: &BigRat,
    beta: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    tight: bool,
) -> ExpEndpointCertRs {{
    let step_div = if tight {{ 0.25 }} else {{ 0.65 }};
    let one_end = |x: &BigRat, w: &BigRat| -> (usize, BigRat) {{
        let xf = x.to_f64();
        let k_exp = if xf.abs() < 1e-12 {{
            1
        }} else {{
            ((xf.abs() / step_div).ceil() as usize).max(1)
        }};
        if !x.is_pos() {{
            let neg_x = BigRat::zero().sub(x);
            let step = taylor_exp_lo_step_big(&neg_x.div(&BigRat::from_int(k_exp as i128)));
            let r_num = w.den.pow(m as u32).mul(&step.den.pow(k_exp as u32));
            let r_den = w.num.pow(m as u32).mul(&step.num.pow(k_exp as u32));
            (k_exp, compact_rat_upper_num_den(&r_num, &r_den))
        }} else {{
            let mut k_use = k_exp;
            loop {{
                let step = taylor_exp_neg_lo_step_big(&x.div(&BigRat::from_int(k_use as i128)));
                if step.is_pos() {{
                    let r_num = w.den.pow(m as u32).mul(&step.den.pow(k_use as u32));
                    let r_den = w.num.pow(m as u32).mul(&step.num.pow(k_use as u32));
                    return (k_use, compact_rat_upper_num_den(&r_num, &r_den));
                }}
                k_use *= 2;
            }}
        }}
    }};
    let x_lo = mu.mul(&alpha.mul(w_lo).sub(beta));
    let x_hi = mu.mul(&alpha.mul(w_hi).sub(beta));
    let (k_lo, v_lo) = one_end(&x_lo, w_lo);
    let (k_hi, v_hi) = one_end(&x_hi, w_hi);
    let bound = if v_lo >= v_hi {{ v_lo }} else {{ v_hi }};
    let cert = ExpEndpointCertRs {{ k_lo, k_hi, bound }};
    assert!(check_exp_endpoint_cert(m, mu, alpha, beta, w_lo, w_hi, &cert));
    cert
}}

struct LagrangeMuTable {{
    n: usize,
    mus: Vec<f64>,
    mu_rats: Vec<BigRat>,
    log_min: Vec<f64>,
    log_mout: Vec<f64>,
    certs_fast: Vec<Mutex<Option<(LagrangeMinCertRs, LagrangeMoutCertRs)>>>,
    certs_tight: Vec<Mutex<Option<(LagrangeMinCertRs, LagrangeMoutCertRs)>>>,
}}

impl LagrangeMuTable {{
    fn new(n: usize) -> Self {{
        let mut mus = Vec::with_capacity(257);
        mus.push(0.0);
        let l0 = 0.05f64.ln();
        let l1 = 1e26f64.ln();
        for i in 0..256 {{
            let frac = i as f64 / 255.0;
            mus.push((l0 * (1.0 - frac) + l1 * frac).exp());
        }}
        let mu_rats: Vec<BigRat> = mus.iter().map(|&m| clean_mu_rat(m)).collect();
        let nm8 = (n - 8) as f64;
        let nf = n as f64;
        let mut log_min = Vec::with_capacity(mus.len());
        let mut log_mout = Vec::with_capacity(mus.len());
        for &mu in &mus {{
            let lmin = if mu * 15.0 / 4.0 <= 8.0 {{
                -mu * 0.5
            }} else {{
                let mut lo = 1e-7f64;
                let mut hi = 1.0f64;
                for _ in 0..56 {{
                    let mid = 0.5 * (lo + hi);
                    let m2 = mid * mid;
                    let m4 = m2 * m2;
                    let m8 = m4 * m4;
                    if mu * m8 * (8.0 + 7.0 * mid) <= 8.0 * (1.0 + mid) * (1.0 + mid) {{
                        lo = mid;
                    }} else {{
                        hi = mid;
                    }}
                }}
                let t = 0.5 * (lo + hi);
                8.0 * t.ln() - mu * t.powi(8) / (1.0 + t)
            }};
            let lmout = if nm8 + mu * 15.0 / 2.0 <= 8.0 {{
                -nf * 2.0f64.ln() - mu * 0.5
            }} else {{
                let mut lo = 1e-7f64;
                let mut hi = 1.0f64;
                for _ in 0..56 {{
                    let mid = 0.5 * (lo + hi);
                    let m2 = mid * mid;
                    let m4 = m2 * m2;
                    let m8 = m4 * m4;
                    if nm8 * mid * (1.0 + mid) + mu * m8 * (8.0 + 7.0 * mid) <= 8.0 * (1.0 + mid) {{
                        lo = mid;
                    }} else {{
                        hi = mid;
                    }}
                }}
                let t = 0.5 * (lo + hi);
                8.0 * t.ln() - nf * (1.0 + t).ln() - mu * t.powi(8) / (1.0 + t)
            }};
            log_min.push(lmin);
            log_mout.push(lmout);
        }}
        let certs_fast = (0..mus.len()).map(|_| Mutex::new(None)).collect();
        let certs_tight = (0..mus.len()).map(|_| Mutex::new(None)).collect();
        Self {{ n, mus, mu_rats, log_min, log_mout, certs_fast, certs_tight }}
    }}

    fn get_certs(&self, idx: usize, tight: bool) -> (BigRat, LagrangeMinCertRs, LagrangeMoutCertRs) {{
        let slot = if tight {{ &self.certs_tight[idx] }} else {{ &self.certs_fast[idx] }};
        let mut g = slot.lock().unwrap();
        if let Some((ref mn, ref mo)) = *g {{
            return (self.mu_rats[idx].clone(), mn.clone(), mo.clone());
        }}
        let mu_q = &self.mu_rats[idx];
        let mn = synth_lagrange_min_cert(mu_q, tight);
        let mo = synth_lagrange_mout_cert(self.n, mu_q, tight);
        *g = Some((mn.clone(), mo.clone()));
        (mu_q.clone(), mn, mo)
    }}
}}

/// Ultra-fast unimodal binary-search evaluator of Stage-2 `Lagrange-(C, E')` `log(LHS)`.
fn lagrange_stage2_log_f64(
    mu_tab: &LagrangeMuTable,
    n: usize,
    k: usize,
    r: usize,
    w_lo: f64,
    w_hi: f64,
    rho_hi: f64,
    is_sharp: bool,
) -> f64 {{
    let e = n - k;
    let mut best_worst = -1e300f64;
    let rc_min = r.saturating_sub(e);
    let rc_max = r.min(k);
    let log_wlo = w_lo.ln();
    let log_whi = w_hi.ln();
    let log_2 = 2.0f64.ln();
    let nf = n as f64;
    let kf = k as f64;
    let ef = e as f64;
    let mlen = mu_tab.mus.len();
    let e_len = mlen.min(96);

    for r_c in rc_min..=rc_max {{
        let r_e = r - r_c;
        let rc_f = r_c as f64;
        let k_m_rc = (k - r_c) as f64;
        let eval_c = |idx: usize| -> f64 {{
            let mu = mu_tab.mus[idx];
            let end_c = (mu * rho_hi * w_lo - kf * log_wlo).max(mu * rho_hi * w_hi - kf * log_whi);
            end_c + rc_f * mu_tab.log_min[idx] + k_m_rc * mu_tab.log_mout[idx]
        }};
        // Unimodal discrete convex minimization on `idx ∈ [0, mlen - 1]` (8 evals instead of 145!)
        let mut lo = 0usize;
        let mut hi = mlen - 1;
        while lo + 2 < hi {{
            let mid = (lo + hi) / 2;
            if eval_c(mid) <= eval_c(mid + 1) {{
                hi = mid + 1;
            }} else {{
                lo = mid;
            }}
        }}
        let mut best_c = eval_c(lo);
        for idx in (lo + 1)..=hi {{
            let v = eval_c(idx);
            if v < best_c {{ best_c = v; }}
        }}

        let re_f = r_e as f64;
        let e_m_re = (e - r_e) as f64;
        let eval_e = |idx: usize| -> f64 {{
            let mu = mu_tab.mus[idx];
            if is_sharp {{
                let end_e = (mu * (w_lo - 0.5) - ef * log_wlo).max(mu * (w_hi - 0.5) - ef * log_whi);
                let mut v = -1e300f64;
                if r_e >= 1 {{
                    let b_in = end_e + ((r_e - 1) as f64) * mu_tab.log_min[idx] + e_m_re * mu_tab.log_mout[idx];
                    if b_in > v {{ v = b_in; }}
                }}
                if r_e + 1 <= e {{
                    let b_out = -nf * log_2
                        + end_e
                        + re_f * mu_tab.log_min[idx]
                        + ((e - 1 - r_e) as f64) * mu_tab.log_mout[idx];
                    if b_out > v {{ v = b_out; }}
                }}
                v
            }} else {{
                let end_e = (mu * w_lo - ef * log_wlo).max(mu * w_hi - ef * log_whi);
                end_e + re_f * mu_tab.log_min[idx] + e_m_re * mu_tab.log_mout[idx]
            }}
        }};
        let mut elo = 0usize;
        let mut ehi = e_len - 1;
        while elo + 2 < ehi {{
            let mid = (elo + ehi) / 2;
            if eval_e(mid) <= eval_e(mid + 1) {{
                ehi = mid + 1;
            }} else {{
                elo = mid;
            }}
        }}
        let mut best_e = eval_e(elo);
        for idx in (elo + 1)..=ehi {{
            let v = eval_e(idx);
            if v < best_e {{ best_e = v; }}
        }}
        if best_c + best_e > best_worst {{
            best_worst = best_c + best_e;
        }}
    }}
    best_worst
}}

fn clean_mu_rat(mu_f: f64) -> BigRat {{
    if mu_f <= 1e-4 {{
        return BigRat::zero();
    }}
    if mu_f < 1.0 {{
        let n = (mu_f * 16.0).round() as i128;
        return BigRat::from_i128(n.max(1), 16);
    }}
    if mu_f < 64.0 {{
        let n = (mu_f * 4.0).round() as i128;
        return BigRat::from_i128(n, 4);
    }}
    let exp = mu_f.log10().floor() as i32;
    let step = 10f64.powi((exp - 2).max(0));
    let val = ((mu_f / step).round() * step).round() as i128;
    BigRat::from_int(val.max(1))
}}

/// Build and exact-verify a full `Stage2LagrangeSplitsQ` witness for `(n, k, r, W_lo, W_hi, rho_hi, is_sharp)`.
fn build_stage2_lagrange_splits_exact(
    mu_tab: &LagrangeMuTable,
    n: usize,
    k: usize,
    r: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    rho_hi: &BigRat,
    is_sharp: bool,
    tight: bool,
) -> (BigRat, Vec<Stage2LagrangeSplitCertRs>) {{
    let e = n - k;
    let rc_min = r.saturating_sub(e);
    let rc_max = r.min(k);
    let wlo_f = w_lo.to_f64();
    let whi_f = w_hi.to_f64();
    let rho_f = rho_hi.to_f64();

    let log_wlo = wlo_f.ln();
    let log_whi = whi_f.ln();
    let log_2 = 2.0f64.ln();
    let beta_e = if is_sharp {{ BigRat::from_i128(1, 2) }} else {{ BigRat::zero() }};

    let mut split_certs = Vec::with_capacity(rc_max + 1 - rc_min);
    let mut max_prod = BigRat::zero();

    for r_c in rc_min..=rc_max {{
        let r_e = r - r_c;
        // Choose best mu_C index from precomputed exact table
        let mut best_c_val = 1e300f64;
        let mut best_c_idx = 0usize;
        for (idx, &mu) in mu_tab.mus.iter().enumerate() {{
            let end_c = (mu * rho_f * wlo_f - (k as f64) * log_wlo)
                .max(mu * rho_f * whi_f - (k as f64) * log_whi);
            let v = end_c + (r_c as f64) * mu_tab.log_min[idx] + ((k - r_c) as f64) * mu_tab.log_mout[idx];
            if v < best_c_val {{
                best_c_val = v;
                best_c_idx = idx;
            }}
        }}
        // Choose best mu_E index (prefer idx=0 if within 0.08 nats of optimum unless tight!)
        let mut best_e_val = 1e300f64;
        let mut best_e_idx = 0usize;
        let mut e0_val = 1e300f64;
        for (idx, &mu) in mu_tab.mus.iter().enumerate() {{
            if mu > 1e7 {{
                break;
            }}
            let v = if is_sharp {{
                let end_e = (mu * (wlo_f - 0.5) - (e as f64) * log_wlo)
                    .max(mu * (whi_f - 0.5) - (e as f64) * log_whi);
                let mut m_v = -1e300f64;
                if r_e >= 1 {{
                    m_v = m_v.max(end_e + ((r_e - 1) as f64) * mu_tab.log_min[idx] + ((e - r_e) as f64) * mu_tab.log_mout[idx]);
                }}
                if r_e + 1 <= e {{
                    m_v = m_v.max(
                        -(n as f64) * log_2
                            + end_e
                            + (r_e as f64) * mu_tab.log_min[idx]
                            + ((e - 1 - r_e) as f64) * mu_tab.log_mout[idx],
                    );
                }}
                m_v
            }} else {{
                let end_e = (mu * wlo_f - (e as f64) * log_wlo).max(mu * whi_f - (e as f64) * log_whi);
                end_e + (r_e as f64) * mu_tab.log_min[idx] + ((e - r_e) as f64) * mu_tab.log_mout[idx]
            }};
            if idx == 0 {{
                e0_val = v;
            }}
            if v < best_e_val {{
                best_e_val = v;
                best_e_idx = idx;
            }}
        }}
        if !tight && e0_val <= best_e_val + 0.08 {{
            best_e_idx = 0;
        }}
        let (mu_c_q, min_c, mout_c) = mu_tab.get_certs(best_c_idx, tight);
        let end_c = synth_exp_endpoint_cert(k, &mu_c_q, rho_hi, &BigRat::zero(), w_lo, w_hi, tight);
        let (mu_e_q, min_e, mout_e) = mu_tab.get_certs(best_e_idx, tight);
        let end_e = synth_exp_endpoint_cert(e, &mu_e_q, &BigRat::one(), &beta_e, w_lo, w_hi, tight);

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
            let b_out = if r_e + 1 <= e {{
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
        split_certs.push(Stage2LagrangeSplitCertRs {{
            min_c,
            mout_c,
            end_c,
            min_e,
            mout_e,
            end_e,
        }});
    }}
    let lag_bound = compact_rat_upper(&max_prod);
    assert!(check_stage2_lagrange_splits_q(
        n, k, r, w_lo, w_hi, rho_hi, is_sharp, &lag_bound, &split_certs
    ));
    (lag_bound, split_certs)
}}

fn check_stage2_dmax_row_exact(
    n: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    shift_den: usize,
    b_tgt: &BigRat,
    row: &Stage2LagrangeDmaxRowRs,
) -> bool {{
    let fj = q_to_big(flag_fdelta_q_with(n, row.j, row.a, shift_den));
    let th2 = th2_quartic_w_rat(M_STAGE2_TH2, row.j, w_hi, &fj);
    let rho_hi = BigRat::from_int((row.d_max as i128) * (row.d_max as i128)).mul(&th2);
    let x_u = row.lag_bound.mul(&row.lam_hi.pow(n as u32));
    !th2.neg
        && row.lag_bound.is_pos()
        && row.lam_hi.is_pos()
        && check_stage2_lagrange_splits_q(
            n, row.k, row.r, w_lo, w_hi, &rho_hi, row.is_sharp, &row.lag_bound, &row.split_certs,
        )
        && check_rat_log_cert(1, &x_u, b_tgt, &row.u_cert)
}}

fn check_stage2_pdd_row_exact(
    n: usize,
    n_q: &BigUint,
    facs: &[(u64, u32)],
    w_lo: &BigRat,
    w_hi: &BigRat,
    shift_den: usize,
    b0: &BigRat,
    b_tgt: &BigRat,
    row: &Stage2LagrangePddRowRs,
) -> bool {{
    if row.k < 2 || row.gp < 2 || row.d_c == 0 || !row.lag_bound.is_pos() || !row.lam_hi.is_pos() {{
        return false;
    }}
    let fj = q_to_big(flag_fdelta_q_with(n, row.j, row.a, shift_den));
    let th2 = th2_quartic_w_rat(M_STAGE2_TH2, row.j, w_hi, &fj);
    let gm1 = (row.gp - 1) as i128;
    let rho_hi = BigRat::from_int(gm1 * gm1).mul(&th2);
    let pdd_n = BigUint::from_u64(row.gp)
        .pow((row.k - 1) as u32)
        .mul(n_q)
        .mul(&pdd_bonus_list(facs, row.k as u32));
    if pdd_n.is_zero() || th2.neg {{
        return false;
    }}
    let b0_rhs = BigRat::from_int(row.m_c as i128)
        .sub(&BigRat::from_i128((row.k_c as i128) * (row.c_c as i128), row.d_c as i128));
    if *b0 > b0_rhs {{
        return false;
    }}
    let lhs = BigUint::from_u64(EH_NUM_RED)
        .pow(row.m_c)
        .mul(&BigUint::from_u64(row.d_c).pow(row.k_c));
    let rhs = pdd_n
        .mul(&BigUint::from_u64(EH_DEN_RED).pow(row.m_c))
        .mul(&BigUint::from_u64(row.c_c + row.d_c).pow(row.k_c));
    if !(lhs < rhs) {{
        return false;
    }}
    let x_u = row.lag_bound.mul(&row.lam_hi.pow(n as u32));
    check_stage2_lagrange_splits_q(
        n, row.k, row.r, w_lo, w_hi, &rho_hi, row.is_sharp, &row.lag_bound, &row.split_certs,
    ) && check_rat_log_cert(1, &x_u, b_tgt, &row.u_cert)
}}

fn build_pdd_log_cert_nat(b0: &BigRat, pdd_n: &BigUint) -> Option<(u32, u32, u64, u64)> {{
    let mut m_pd_bu = b0.floor_nonneg();
    if BigRat::from_big(false, m_pd_bu.clone(), BigUint::one()) < *b0 {{
        m_pd_bu.add_u64_assign(1);
    }}
    let m_pd = m_pd_bu.to_u64()? as u32;
    let m_pd_rat = BigRat::from_int(m_pd as i128);
    let eh_num_m = BigUint::from_u64(EH_NUM_RED).pow(m_pd);
    let eh_den_m = BigUint::from_u64(EH_DEN_RED).pow(m_pd);
    let rhs_base = pdd_n.mul(&eh_den_m);
    if m_pd_rat == *b0 {{
        return if eh_num_m < rhs_base {{ Some((m_pd, 0, 0, 1)) }} else {{ None }};
    }}
    let m_minus_b0 = m_pd_rat.sub(b0);
    for &k_pd in &[1u32, 4, 16, 64, 256, 1024, 4096] {{
        let tgt = m_minus_b0.div(&BigRat::from_int(k_pd as i128));
        let t_den = tgt.den.to_u64().unwrap_or(1);
        let mut dens = vec![100u64, 1000, 10000, 100_000];
        if !dens.contains(&t_den) && t_den <= 10_000_000 {{
            dens.push(t_den);
        }}
        for d_pd in dens {{
            let c_pd_bu = tgt.num.mul_u64(d_pd).div_rem(&tgt.den).0;
            let Some(c_pd) = c_pd_bu.to_u64() else {{ continue; }};
            let lhs = eh_num_m.mul(&BigUint::from_u64(d_pd).pow(k_pd));
            let rhs = rhs_base.mul(&BigUint::from_u64(c_pd + d_pd).pow(k_pd));
            if lhs < rhs {{
                return Some((m_pd, k_pd, c_pd, d_pd));
            }}
        }}
    }}
    None
}}

/// Fast `t = 6` Stage-2 `RatLogCert` builder (15x faster in Rust & Lean `decide +kernel`, `< 0.002` nat cost),
/// with automatic fallback to `build_rat_log_cert_big(..., 22, 2048)` if tight.
fn build_stage2_log_cert_fast(x_u: &BigRat, b_tgt: &BigRat) -> (BigRat, (u32, u32, BigRat)) {{
    let (bp, cert) = build_rat_log_cert_big(1, x_u, 6, 128);
    if bp <= *b_tgt {{
        return (bp, cert);
    }}
    build_rat_log_cert_big(1, x_u, 22, 2048)
}}

fn try_build_stage2_dmax_row(
    mu_tab: &LagrangeMuTable,
    n: usize,
    k: usize,
    r: usize,
    j: usize,
    a: usize,
    d_max: u64,
    shift_den: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    lam_hi: &BigRat,
    b_tgt: &BigRat,
) -> Option<Stage2LagrangeDmaxRowRs> {{
    let fj = q_to_big(flag_fdelta_q_with(n, j, a, shift_den));
    let th2 = th2_quartic_w_rat(M_STAGE2_TH2, j, w_hi, &fj);
    let rho_hi = BigRat::from_int((d_max as i128) * (d_max as i128)).mul(&th2);
    if rho_hi >= BigRat::one() {{
        return None;
    }}
    let sharp_thresh = BigRat::one().div(&BigRat::from_int(2).mul(w_hi));
    let is_sharp = rho_hi < sharp_thresh;
    // Quick float filter
    let log_lag = lagrange_stage2_log_f64(mu_tab, n, k, r, w_lo.to_f64(), w_hi.to_f64(), rho_hi.to_f64(), is_sharp);
    if 0.5 * (log_lag + (n as f64) * lam_hi.log_abs_f64()) >= b_tgt.to_f64() - 0.02 {{
        return None;
    }}
    for &tight in &[false, true] {{
        let (lag_bound, split_certs) = build_stage2_lagrange_splits_exact(mu_tab, n, k, r, w_lo, w_hi, &rho_hi, is_sharp, tight);
        let x_u = lag_bound.mul(&lam_hi.pow(n as u32));
        if 0.5 * x_u.log_abs_f64() >= b_tgt.to_f64() {{
            continue;
        }}
        let (b_prime, u_cert) = build_stage2_log_cert_fast(&x_u, b_tgt);
        if b_prime <= *b_tgt {{
            let row = Stage2LagrangeDmaxRowRs {{
                k,
                r,
                j,
                a,
                d_max,
                lag_bound,
                is_sharp,
                split_certs,
                lam_hi: lam_hi.clone(),
                u_cert,
            }};
            assert!(check_stage2_dmax_row_exact(n, w_lo, w_hi, shift_den, b_tgt, &row));
            return Some(row);
        }}
    }}
    None
}}

fn build_stage2_pdd_row_pre(
    mu_tab: &LagrangeMuTable,
    n: usize,
    k: usize,
    r: usize,
    j: usize,
    a: usize,
    shift_den: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    lam_hi: &BigRat,
    b0: &BigRat,
    b_tgt: &BigRat,
    n_q: &BigUint,
    facs: &[(u64, u32)],
    gp_use: u64,
    pdd_cert: (u32, u32, u64, u64),
    rho_hi: &BigRat,
    is_sharp: bool,
) -> Stage2LagrangePddRowRs {{
    let (m_c, k_c, c_c, d_c) = pdd_cert;
    let (mut lag_bound, mut split_certs) = build_stage2_lagrange_splits_exact(mu_tab, n, k, r, w_lo, w_hi, rho_hi, is_sharp, false);
    let mut x_u = lag_bound.mul(&lam_hi.pow(n as u32));
    let (mut b_prime, mut u_cert) = build_stage2_log_cert_fast(&x_u, b_tgt);
    if b_prime > *b_tgt {{
        let (lb2, sc2) = build_stage2_lagrange_splits_exact(mu_tab, n, k, r, w_lo, w_hi, rho_hi, is_sharp, true);
        let xu2 = lb2.mul(&lam_hi.pow(n as u32));
        let (bp2, uc2) = build_rat_log_cert_big(1, &xu2, 22, 2048);
        lag_bound = lb2;
        split_certs = sc2;
        x_u = xu2;
        b_prime = bp2;
        u_cert = uc2;
    }}
    let _ = &x_u;
    assert!(
        b_prime <= *b_tgt,
        "Stage2 PDD Lagrange failed at n={{}} j={{}} k={{}} r={{}} Gp={{}}: b'={{:.4}} > b_tgt={{:.4}}",
        n, j, k, r, gp_use, b_prime.to_f64(), b_tgt.to_f64()
    );
    let row = Stage2LagrangePddRowRs {{
        k,
        r,
        j,
        a,
        gp: gp_use,
        m_c,
        k_c,
        c_c,
        d_c,
        lag_bound,
        is_sharp,
        split_certs,
        lam_hi: lam_hi.clone(),
        u_cert,
    }};
    assert!(check_stage2_pdd_row_exact(n, n_q, facs, w_lo, w_hi, shift_den, b0, b_tgt, &row));
    row
}}

// --- Fast float Stage-2 step & chain solver (exact mirror of Lagrange-(C, E') + Integer Gp) ---

fn step_shifts_quartic_lagrange(
    mu_tab: &LagrangeMuTable,
    n: usize,
    max_j: usize,
    wlo_f: f64,
    whi_f: f64,
    qpc_arr: &[f64],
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
    let sharp_thresh_f = 0.5 / whi_f;
    let mut a_next = a_prev_full.to_vec();
    for j in 1..=max_j {{
        let a_start = a_prev_full[j - 1];
        let a_hi = a_cap_full[j - 1];
        let mut best_a = a_start;
        if a_start < a_hi {{
            let qpc_f = qpc_arr[j];
            let inv_j = 1.0 / (j as f64);
            let check_a = |a: usize| -> bool {{
                let fq = flag_fdelta_q_with(n, j, a, shift_den);
                let fj_f = (fq.num as f64) / (fq.den as f64);
                let th2_f = qpc_f * (fj_f * inv_j).powi(j as i32);
                for k in 2..=(n - j) {{
                    if crate::staged_w::t3w_ok_q_with(n, j, k, a, shift_den) {{
                        continue;
                    }}
                    let e = n - k;
                    let mut closed_dmax = false;
                    if e < dmax_tab.len() {{
                        let dm = dmax_tab[e] as f64;
                        let rho = dm * dm * th2_f;
                        if rho < 1.0 {{
                            let is_sh = rho < sharp_thresh_f;
                            let mut all_r = true;
                            for (&rc, &ll) in log_lam_map {{
                                let lg = lagrange_stage2_log_f64(mu_tab, n, k, rc, wlo_f, whi_f, rho, is_sh);
                                if 0.5 * (lg + (n as f64) * ll) >= dmax_tgt_f - 0.35 {{
                                    all_r = false;
                                    break;
                                }}
                            }}
                            if all_r {{
                                closed_dmax = true;
                            }}
                        }}
                    }}
                    if closed_dmax {{
                        continue;
                    }}
                    if !allow_pd {{
                        return false;
                    }}
                    // Integer Gp from PDD: Gp > exp((b0_f - (pd_tgt_f - pdd_logs[k])) / (k - 1))
                    let log_neff = pd_tgt_f - pdd_logs[k];
                    let g_min = ((b0_f - log_neff) / ((k - 1) as f64)).exp();
                    let gp = ((g_min.floor() as i64) + 1).max(2) as f64;
                    let gm1 = gp - 1.0;
                    let rho = gm1 * gm1 * th2_f;
                    if rho >= 1.0 {{
                        return false;
                    }}
                    let is_sh = rho < sharp_thresh_f;
                    for (&rc, &ll) in log_lam_map {{
                        let lg = lagrange_stage2_log_f64(mu_tab, n, k, rc, wlo_f, whi_f, rho, is_sh);
                        if 0.5 * (lg + (n as f64) * ll) >= dmax_tgt_f - 0.35 {{
                            return false;
                        }}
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
                        if mid == 0 {{ break; }}
                        hi = mid - 1;
                    }}
                }}
            }}
        }}
        a_next[j - 1] = best_a;
    }}
    a_next
}}

/// Adaptive 100%-sound `B`-ladder starting from `a = 0` at every round.
/// Each round `r` takes `log(speedProd) < B_{{r-1}}` (unconditional `b(a=0)` for `r = 0`),
/// assumes `B_r ≤ log(speedProd)` for contradiction, runs `a = 0 → a_final(r)` using
/// `t3w + Dmax(< B_r) + PDD(min(B_{{r-1}}, b_cells), N_Q, < B_r)`, and proves `log(speedProd) < B_r`.
fn solve_interval_ladder_quartic(
    mu_tab: &LagrangeMuTable,
    n: usize,
    max_j: usize,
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
) -> (bool, f64, Vec<(f64, Vec<Vec<usize>>)>) {{
    let wlo_f = w_lo.to_f64();
    let whi_f = w_hi.to_f64();
    let mut qpc_arr = vec![1.0f64; max_j + 1];
    for j in 1..=max_j {{
        qpc_arr[j] = q_prod_cap_w_quartic(M_STAGE2_TH2, w_hi, j).to_f64();
    }}
    let mut a_cap_full = vec![0usize; n - 1];
    a_cap_full[..a_cap_sub.len()].copy_from_slice(a_cap_sub);
    let a_zero = vec![0usize; n - 1];
    let (b0_f, _, _) = eval_cells_float_lin(n, cells_f, &a_zero, shift_den, eh, true);

    let run_round = |b_prior_in: f64, b_mid: f64| -> (bool, f64, Vec<Vec<usize>>) {{
        let mut a = a_zero.clone();
        let mut chain = vec![a.clone()];
        let mut b_prior = b_prior_in;
        for _ in 0..16 {{
            let (bsc, _, llm) = eval_cells_float_lin(n, cells_f, &a, shift_den, eh, true);
            if bsc < b_prior {{
                b_prior = bsc;
            }}
            if bsc <= b_mid {{
                return (true, bsc, chain);
            }}
            let a_nxt = step_shifts_quartic_lagrange(
                mu_tab, n, max_j, wlo_f, whi_f, &qpc_arr, &a, &a_cap_full, shift_den, b_prior, b_mid, pd_tgt_f, true,
                pdd_logs, &llm, dmax_tab,
            );
            if a_nxt == a {{
                break;
            }}
            a = a_nxt;
            chain.push(a.clone());
        }}
        let (bfin, _, _) = eval_cells_float_lin(n, cells_f, &a, shift_den, eh, true);
        (bfin <= b_mid, bfin, chain)
    }};

    let mut rounds: Vec<(f64, Vec<Vec<usize>>)> = Vec::new();
    let mut b_prior_in = b0_f + 0.02;
    for _ in 0..24 {{
        let (ok_fin, b_fin, chain_fin) = run_round(b_prior_in, b_tgt_f);
        if ok_fin {{
            rounds.push((b_tgt_f, chain_fin));
            return (true, b_fin, rounds);
        }}
        // Binary-search minimum `b_mid` in `[b_tgt_f, b_prior_in - 0.04]` that closes from `a = 0`
        let hi_try = b_prior_in - 0.04;
        if hi_try <= b_tgt_f {{
            return (false, b_fin, rounds);
        }}
        let (ok_hi, _, ch_hi) = run_round(b_prior_in, hi_try);
        if !ok_hi {{
            return (false, b_prior_in, rounds);
        }}
        let mut lo = b_tgt_f;
        let mut hi = hi_try;
        let mut best_mid = hi_try;
        let mut best_ch = ch_hi;
        for _ in 0..5 {{
            let mid = 0.5 * (lo + hi);
            let (ok_m, _, ch_m) = run_round(b_prior_in, mid);
            if ok_m {{
                best_mid = mid;
                best_ch = ch_m;
                hi = mid;
            }} else {{
                lo = mid;
            }}
        }}
        let b_next = (best_mid + 0.04).min(b_prior_in - 0.03);
        let (ok_bn, _, ch_bn) = run_round(b_prior_in, b_next);
        let ch_use = if ok_bn {{ ch_bn }} else {{ best_ch }};
        rounds.push((b_next, ch_use));
        b_prior_in = b_next;
    }}
    (false, b_prior_in, rounds)
}}

#[derive(Clone, Debug)]
struct QuarticStageRecord {{
    stage: usize,
    a_prev: Vec<usize>,
    a_next: Vec<usize>,
    b_prior: BigRat,
    lam_list: Vec<(usize, BigRat)>,
    cells_prev: Vec<LinCellRecord>,
    dmax_rows: Vec<Stage2LagrangeDmaxRowRs>,
    pdd_rows: Vec<Stage2LagrangePddRowRs>,
}}

#[derive(Clone, Debug)]
struct QuarticRoundRecord {{
    round: usize,
    b_mid: BigRat,
    b_prior_in: BigRat,
    stages: Vec<QuarticStageRecord>,
    cells_final: Vec<LinCellRecord>,
}}

#[derive(Clone, Debug)]
struct QuarticIntervalRecord {{
    w_lo: Q128,
    w_hi: Q128,
    a_final: Vec<usize>,
    b_scen: BigRat,
    schur_entries: Vec<SchurWTwoSidedEntry>,
    rounds: Vec<QuarticRoundRecord>,
    cells: Vec<LinCellRecord>,
}}

#[derive(Clone, Debug)]
struct QuarticTrackDivResult {{
    n: usize,
    track_name: String,
    divisor_d: u128,
    facs: Vec<(u64, u32)>,
    b_rppw_only_f: f64,
    b_scen: BigRat,
    b_target: BigRat,
    intervals: Vec<QuarticIntervalRecord>,
    prime_variants: Vec<LinPrimeVariant>,
}}

fn solve_track_div_w17_quartic(
    n: usize,
    max_j: usize,
    ranks: &[usize],
    shift_den: usize,
    m_grid: usize,
    m_h: usize,
    track_name: &str,
    gmap: Option<&BTreeMap<(usize, usize), usize>>,
    d_val: u128,
    base_ints: &[(Q128, Q128)],
    calc_grids: &[GridDataTwoSided],
    dp_cells: &[(usize, usize, usize)],
    cone_caps: &BTreeMap<(usize, usize), usize>,
    dmax_tab: &[u64],
    rpp_cache: &Mutex<HashMap<(Q128, Q128), Vec<usize>>>,
    schur_cache: &Mutex<HashMap<(Q128, Q128), Vec<SchurWTwoSidedEntry>>>,
    workers: usize,
    probe_only: bool,
) -> (QuarticTrackDivResult, (usize, usize)) {{
    let metric = Metric::Mix50_25;
    let mu_tab = LagrangeMuTable::new(n);
    let facs = factorize_d(d_val);
    assert!(check_dvd_facs(&BigUint::from_u128(d_val), &facs));
    let eh = EvalHelpersLin::new(n);
    let d_big = BigUint::from_u128(d_val);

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
        let avec = crate::rpp_w::compute_slice_coloop_quartic_avec(n, max_j, m_grid, m_h, wl, wh, shift_den, 12);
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
        let specs = build_cell_specs_w17(n, dp_cells, &h_map, cone_caps, gmap);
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

    let mut b_rppw_only_f = -1e9f64;
    let mut binding_cell = (0usize, 0usize);
    let mut fine_data: Vec<(Q128, Q128, Vec<usize>, Vec<CellFloatLin>, f64)> = Vec::with_capacity(base_ints.len());
    for &(wl, wh) in base_ints {{
        let a_cap = get_rpp(wl, wh);
        let (_, _, cf) = make_cf(wl, wh);
        let (b, arg, _) = eval_cells_float_lin(n, &cf, &a_cap, shift_den, &eh, true);
        if b > b_rppw_only_f {{
            b_rppw_only_f = b;
            binding_cell = arg;
        }}
        fine_data.push((wl, wh, a_cap, cf, b));
    }}
    // Order check indices by descending `b_rpp` so failing thresholds short-circuit immediately
    let mut check_order: Vec<usize> = (0..fine_data.len()).collect();
    check_order.sort_by(|&a, &b| fine_data[b].4.partial_cmp(&fine_data[a].4).unwrap());

    let pmin_list = w17_pmin_lists_for_n(n);

    let mut b_plan = b_rppw_only_f;
    loop {{
        let mut worst_fail: Option<usize> = None;
        for &i in &check_order {{
            let (wl, wh, ref a_cap, ref cf, _) = fine_data[i];
            let wlo_b = BigRat::from_i128(wl.num, wl.den);
            let whi_b = BigRat::from_i128(wh.num, wh.den);
            let bt = b_plan + 0.02;
            let (ok_t, _, _) = solve_interval_ladder_quartic(&mu_tab, n, max_j, &wlo_b, &whi_b, cf, a_cap, shift_den, bt, bt, &pdd_logs, dmax_tab, &eh);
            if !ok_t {{
                worst_fail = Some(i);
                break;
            }}
        }}
        let Some(fi) = worst_fail else {{
            break;
        }};
        let (wl, wh, ref a_cap, ref cf, _) = fine_data[fi];
        let wlo_b = BigRat::from_i128(wl.num, wl.den);
        let whi_b = BigRat::from_i128(wh.num, wh.den);
        let mut lo = b_plan;
        let mut hi = b_plan + 40.0;
        for _ in 0..14 {{
            let mid = 0.5 * (lo + hi);
            if solve_interval_ladder_quartic(&mu_tab, n, max_j, &wlo_b, &whi_b, cf, a_cap, shift_den, mid, mid, &pdd_logs, dmax_tab, &eh).0 {{
                hi = mid;
            }} else {{
                lo = mid;
            }}
        }}
        b_plan = hi;
    }}

    let cushion: f64 = {cushion};
    let b_tgt_rat = BigRat::from_i128(((b_plan + cushion) * 10000.0).ceil() as i128, 10000);
    let b_tgt_f = b_tgt_rat.to_f64();
    eprintln!(
        "  [diag n={{}}] b_rppw_only_f={{:.4}} binding={{:?}} b_plan={{:.4}} b_tgt={{:.4}}",
        n, b_rppw_only_f, binding_cell, b_plan, b_tgt_f
    );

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
    let mut primary_nq = BigUint::one();
    for &p in primary_primes {{
        primary_nq = primary_nq.mul_u64(p);
    }}
    let pd_tgt_f = (prime_variants[0].log_n - 0.05).max(b_tgt_f - 0.01);

    // Fast exponential+binary greedy interval coarsening preserving `b_tgt_f` (keeps 1/80 slices right at the peak!)
    let mut merged_ints: Vec<(Q128, Q128)> = Vec::new();
    let mut idx = 0usize;
    let can_merge = |wl: Q128, wh: Q128| -> bool {{
        let a_cap_f = crate::rpp_w::compute_slice_coloop_quartic_avec_f64(n, max_j, m_grid, m_h, wl, wh, shift_den, 12);
        let (_, _, cf) = make_cf(wl, wh);
        let (b_rpp_f, _, _) = eval_cells_float_lin(n, &cf, &a_cap_f, shift_den, &eh, true);
        if b_rpp_f > b_tgt_f - 0.02 {{
            return false;
        }}
        let a_cap = get_rpp(wl, wh);
        let (b_rpp_m, _, _) = eval_cells_float_lin(n, &cf, &a_cap, shift_den, &eh, true);
        if b_rpp_m > b_tgt_f - 0.02 {{
            return false;
        }}
        let wlo_b = BigRat::from_i128(wl.num, wl.den);
        let whi_b = BigRat::from_i128(wh.num, wh.den);
        let (ok, bfin, _) = solve_interval_ladder_quartic(
            &mu_tab, n, max_j, &wlo_b, &whi_b, &cf, &a_cap, shift_den, b_tgt_f - 0.01, pd_tgt_f, &pdd_logs, dmax_tab, &eh,
        );
        ok && bfin <= b_tgt_f - 0.02
    }};
    while idx < base_ints.len() {{
        let wl = base_ints[idx].0;
        let mut best_end = idx;
        if idx + 1 < base_ints.len() && can_merge(wl, base_ints[idx + 1].1) {{
            best_end = idx + 1;
            let mut step = 2usize;
            while idx + step < base_ints.len() && can_merge(wl, base_ints[idx + step].1) {{
                best_end = idx + step;
                step *= 2;
            }}
            let mut lo = best_end + 1;
            let mut hi = (idx + step).min(base_ints.len()) - 1;
            while lo <= hi {{
                let mid = lo + (hi - lo) / 2;
                if can_merge(wl, base_ints[mid].1) {{
                    best_end = mid;
                    lo = mid + 1;
                }} else {{
                    if mid == 0 {{ break; }}
                    hi = mid - 1;
                }}
            }}
        }}
        merged_ints.push((wl, base_ints[best_end].1));
        idx = best_end + 1;
    }}
    eprintln!("  [diag n={{}}] coarsened {{}} -> {{}} merged intervals", n, base_ints.len(), merged_ints.len());

    let mut intervals_opt: Vec<Option<QuarticIntervalRecord>> = vec![None; merged_ints.len()];
    let iv_mutex = Mutex::new(&mut intervals_opt);
    let next_iv = std::sync::atomic::AtomicUsize::new(0);
    let n_workers = workers.max(1).min(4).min(merged_ints.len().max(1));

    thread::scope(|s| {{
        for _ in 0..n_workers {{
            s.spawn(|| loop {{
                let iv_idx = next_iv.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if iv_idx >= merged_ints.len() {{
                    break;
                }}
                let (wl, wh) = merged_ints[iv_idx];
                let wlo_b = BigRat::from_i128(wl.num, wl.den);
                let whi_b = BigRat::from_i128(wh.num, wh.den);
                let a_cap = get_rpp(wl, wh);
                let (schur_entries, specs, cf) = make_cf(wl, wh);
                let (ok, _, raw_rounds) = {{
                    let r1 = solve_interval_ladder_quartic(
                        &mu_tab, n, max_j, &wlo_b, &whi_b, &cf, &a_cap, shift_den, b_tgt_f - 0.01, pd_tgt_f,
                        &pdd_logs, dmax_tab, &eh,
                    );
                    if r1.0 {{
                        r1
                    }} else {{
                        let r2 = solve_interval_ladder_quartic(
                            &mu_tab, n, max_j, &wlo_b, &whi_b, &cf, &a_cap, shift_den, b_tgt_f - 0.005, pd_tgt_f,
                            &pdd_logs, dmax_tab, &eh,
                        );
                        if r2.0 {{
                            r2
                        }} else {{
                            solve_interval_ladder_quartic(
                                &mu_tab, n, max_j, &wlo_b, &whi_b, &cf, &a_cap, shift_den, b_tgt_f, pd_tgt_f,
                                &pdd_logs, dmax_tab, &eh,
                            )
                        }}
                    }}
                }};
                assert!(
                    ok && !raw_rounds.is_empty(),
                    "Stage-2 ladder failed on [{{}}/{{}}, {{}}/{{}}] n={{}}",
                    wl.num, wl.den, wh.num, wh.den, n
                );

                let a_zero_vec = vec![0usize; n - 1];
                let cells_zero: Vec<LinCellRecord> = specs
                    .iter()
                    .map(|sp| evaluate_cell_exact_lin(n, sp, &a_zero_vec, shift_den, true))
                    .collect();
                let mut prev_round_b = cells_zero.iter().map(|c| c.cell.b_prime.clone()).max().unwrap();
                let mut rounds_out: Vec<QuarticRoundRecord> = Vec::with_capacity(raw_rounds.len());

                for (r_idx, (b_mid_f, chain)) in raw_rounds.iter().enumerate() {{
                    let is_last = r_idx + 1 == raw_rounds.len();
                    let b_mid_rat = if is_last {{
                        b_tgt_rat.clone()
                    }} else {{
                        BigRat::from_i128((*b_mid_f * 1000.0).ceil() as i128, 1000)
                    }};
                    let b_prior_in = prev_round_b.clone();
                    let mut cur_b_prior = b_prior_in.clone();
                    let mut prev_cells = cells_zero.clone();
                    let mut stages = Vec::new();

                    for st_idx in 1..chain.len() {{
                        let a_prev = &chain[st_idx - 1];
                        let a_next = &chain[st_idx];
                        let b_prev = prev_cells.iter().map(|c| c.cell.b_prime.clone()).max().unwrap();
                        if b_prev < cur_b_prior {{
                            cur_b_prior = b_prev;
                        }}
                    let lam_raw = compute_lam_map_from_lin_cells(&prev_cells);
                    let lam_list: Vec<(usize, BigRat)> = lam_raw
                        .into_iter()
                        .map(|(r, q)| (r, compact_rat_upper(&q)))
                        .collect();
                    assert!(check_lin_cell_lambda(&lam_list, &prev_cells));

                    let mut dmax_rows = Vec::new();
                    let mut pdd_rows = Vec::new();

                    if is_last {{
                        let sharp_thresh = BigRat::one().div(&BigRat::from_int(2).mul(&whi_b));
                        for j in 1..=max_j {{
                            let a = a_next[j - 1];
                            if a <= a_prev[j - 1] {{
                                continue;
                            }}
                            let fj = q_to_big(flag_fdelta_q_with(n, j, a, shift_den));
                            let th2 = th2_quartic_w_rat(M_STAGE2_TH2, j, &whi_b, &fj);
                            for k in 2..=(n - j) {{
                                if crate::staged_w::t3w_ok_q_with(n, j, k, a, shift_den) {{
                                    continue;
                                }}
                                let e = n - k;
                                let mut pdd_pre: Option<(u64, (u32, u32, u64, u64), BigRat, bool)> = None;
                                for (rc, lam_hi) in &lam_list {{
                                    let mut done_dm = false;
                                    if e < dmax_tab.len() {{
                                        if let Some(dr) = try_build_stage2_dmax_row(
                                            &mu_tab, n, k, *rc, j, a, dmax_tab[e], shift_den, &wlo_b, &whi_b, lam_hi, &b_mid_rat,
                                        ) {{
                                            dmax_rows.push(dr);
                                            done_dm = true;
                                        }}
                                    }}
                                    if !done_dm {{
                                        let (gp_use, pdd_cert, ref rho_pdd, sh_pdd) = *pdd_pre.get_or_insert_with(|| {{
                                            let n_eff = primary_nq.mul(&pdd_bonus_list(&facs, k as u32));
                                            let g_min_f = ((cur_b_prior.to_f64() - n_eff.log_f64()) / ((k - 1) as f64)).exp();
                                            let mut gp = ((g_min_f.floor() as i64) + 1).max(2) as u64;
                                            let (gpu, cert) = loop {{
                                                let pdd_n = BigUint::from_u64(gp).pow((k - 1) as u32).mul(&n_eff);
                                                if let Some(c) = build_pdd_log_cert_nat(&cur_b_prior, &pdd_n) {{
                                                    break (gp, c);
                                                }}
                                                gp += 1;
                                                assert!(gp <= 1_000_000);
                                            }};
                                            let gm1 = (gpu - 1) as i128;
                                            let rho_h = BigRat::from_int(gm1 * gm1).mul(&th2);
                                            assert!(rho_h < BigRat::one());
                                            let sh = rho_h < sharp_thresh;
                                            (gpu, cert, rho_h, sh)
                                        }});
                                        let pr = build_stage2_pdd_row_pre(
                                            &mu_tab, n, k, *rc, j, a, shift_den, &wlo_b, &whi_b, lam_hi,
                                            &cur_b_prior, &b_mid_rat, &primary_nq, &facs,
                                            gp_use, pdd_cert, rho_pdd, sh_pdd,
                                        );
                                        pdd_rows.push(pr);
                                    }}
                                }}
                            }}
                        }}
                    }}

                        stages.push(QuarticStageRecord {{
                            stage: st_idx,
                            a_prev: a_prev[..max_j].to_vec(),
                            a_next: a_next[..max_j].to_vec(),
                            b_prior: cur_b_prior.clone(),
                            lam_list,
                            cells_prev: prev_cells,
                            dmax_rows,
                            pdd_rows,
                        }});
                        prev_cells = specs
                            .iter()
                            .map(|sp| evaluate_cell_exact_lin(n, sp, a_next, shift_den, true))
                            .collect();
                    }}

                    let b_rd_fin = prev_cells.iter().map(|c| c.cell.b_prime.clone()).max().unwrap();
                    assert!(
                        b_rd_fin <= b_mid_rat,
                        "Round {{}} on [{{}}/{{}}, {{}}/{{}}] B_fin={{:.4}} > B_mid={{:.4}}",
                        r_idx, wl.num, wl.den, wh.num, wh.den, b_rd_fin.to_f64(), b_mid_rat.to_f64()
                    );
                    prev_round_b = b_mid_rat.clone();
                    rounds_out.push(QuarticRoundRecord {{
                        round: r_idx,
                        b_mid: b_mid_rat,
                        b_prior_in,
                        stages,
                        cells_final: prev_cells,
                    }});
                }}

                let last_rd = rounds_out.last().unwrap();
                let b_iv = last_rd.cells_final.iter().map(|c| c.cell.b_prime.clone()).max().unwrap();
                assert!(
                    b_iv <= b_tgt_rat,
                    "Final interval [{{}}/{{}}, {{}}/{{}}] B_iv={{:.4}} > B_tgt={{:.4}}",
                    wl.num, wl.den, wh.num, wh.den, b_iv.to_f64(), b_tgt_rat.to_f64()
                );
                let a_final = raw_rounds.last().unwrap().1.last().unwrap()[..max_j].to_vec();
                let cells_fin = last_rd.cells_final.clone();
                let rec = QuarticIntervalRecord {{
                    w_lo: wl,
                    w_hi: wh,
                    a_final,
                    b_scen: b_iv,
                    schur_entries,
                    rounds: rounds_out,
                    cells: cells_fin,
                }};
                iv_mutex.lock().unwrap()[iv_idx] = Some(rec);
            }});
        }}
    }});

    let intervals: Vec<QuarticIntervalRecord> = intervals_opt.into_iter().map(|x| x.unwrap()).collect();
    let b_scen_max = intervals
        .iter()
        .map(|iv| iv.b_scen.clone())
        .max()
        .unwrap_or_else(BigRat::zero);

    let td = QuarticTrackDivResult {{
        n,
        track_name: track_name.to_string(),
        divisor_d: d_val,
        facs,
        b_rppw_only_f,
        b_scen: b_scen_max,
        b_target: b_tgt_rat,
        intervals,
        prime_variants,
    }};
    verify_quartic_track_div_exact(shift_den, calc_grids, &td, probe_only);
    (td, binding_cell)
}}

fn verify_quartic_track_div_exact(
    shift_den: usize,
    calc_grids: &[GridDataTwoSided],
    td: &QuarticTrackDivResult,
    probe_only: bool,
) {{
    let metric = Metric::Mix50_25;
    let n = td.n;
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

    for iv in &td.intervals {{
        let wlo_b = BigRat::from_i128(iv.w_lo.num, iv.w_lo.den);
        let whi_b = BigRat::from_i128(iv.w_hi.num, iv.w_hi.den);
        for se in &iv.schur_entries {{
            let gd = grid_map[se.ctag.as_str()];
            assert!(check_two_sided_entry_tail(gd, se));
        }}
        for (r_idx, rd) in iv.rounds.iter().enumerate() {{
            let is_last_rd = r_idx + 1 == iv.rounds.len();
            for c in &rd.cells_final {{
                assert!(check_lin_cell_final(n, c, &rd.b_mid));
            }}
            for st in &rd.stages {{
                for c in &st.cells_prev {{
                    assert!(check_lin_cell_final(n, c, &c.cell.b_prime));
                }}
                assert!(check_lin_cell_lambda(&st.lam_list, &st.cells_prev));
                if !is_last_rd {{
                    continue;
                }}
                let mut covered: BTreeSet<(usize, usize, usize)> = BTreeSet::new();
                for dr in &st.dmax_rows {{
                    assert!(check_stage2_dmax_row_exact(n, &wlo_b, &whi_b, shift_den, &rd.b_mid, dr));
                    covered.insert((dr.j, dr.k, dr.r));
                }}
                for pr in &st.pdd_rows {{
                    assert!(check_stage2_pdd_row_exact(
                        n, &n_q, &td.facs, &wlo_b, &whi_b, shift_den, &st.b_prior, &rd.b_mid, pr
                    ));
                    covered.insert((pr.j, pr.k, pr.r));
                }}
                for j in 1..=st.a_next.len() {{
                    let a = st.a_next[j - 1];
                    if a <= st.a_prev[j - 1] {{
                        continue;
                    }}
                    for k in 2..=(n - j) {{
                        if !crate::staged_w::t3w_ok_q_with(n, j, k, a, shift_den) {{
                            for (rc, _) in &st.lam_list {{
                                assert!(covered.contains(&(j, k, *rc)));
                            }}
                        }}
                    }}
                }}
            }}
        }}
        for c in &iv.cells {{
            assert!(check_lin_cell_final(n, c, &td.b_scen));
        }}
    }}
}}

// --- Lean Formatting Helpers ---

fn fmt_lag_min_lean(c: &LagrangeMinCertRs) -> String {{
    format!(
        "⟨{{}}, {{}}, {{}}, {{}}, {{}}⟩",
        fmt_rat_big(&c.mu), fmt_rat_big(&c.t_l), fmt_rat_big(&c.t_r), c.k_exp, fmt_rat_big(&c.bound)
    )
}}

fn fmt_lag_mout_lean(c: &LagrangeMoutCertRs) -> String {{
    format!(
        "⟨{{}}, {{}}, {{}}, {{}}, {{}}⟩",
        fmt_rat_big(&c.mu), fmt_rat_big(&c.t_l), fmt_rat_big(&c.t_r), c.k_exp, fmt_rat_big(&c.bound)
    )
}}

fn fmt_exp_end_lean(c: &ExpEndpointCertRs) -> String {{
    format!("⟨{{}}, {{}}, {{}}⟩", c.k_lo, c.k_hi, fmt_rat_big(&c.bound))
}}

fn fmt_split_cert_lean(c: &Stage2LagrangeSplitCertRs) -> String {{
    format!(
        "⟨{{}}, {{}}, {{}}, {{}}, {{}}, {{}}⟩",
        fmt_lag_min_lean(&c.min_c),
        fmt_lag_mout_lean(&c.mout_c),
        fmt_exp_end_lean(&c.end_c),
        fmt_lag_min_lean(&c.min_e),
        fmt_lag_mout_lean(&c.mout_e),
        fmt_exp_end_lean(&c.end_e),
    )
}}

fn fmt_coloop_cell_lean(c: &crate::rpp_w::ColoopWfCellRs) -> String {{
    format!(
        "⟨{{}}, {{}}, {{}}⟩",
        fmt_rat_big(&c.wf_lo),
        fmt_rat_big(&c.wf_hi),
        fmt_rat_big(&c.lam)
    )
}}

fn fmt_coloop_level_cert_lean(cert: &crate::rpp_w::ColoopLevelCertRs) -> String {{
    let rows_s: Vec<String> = cert
        .coloop_rows
        .iter()
        .map(|(ca, cb)| {{
            let sa: Vec<String> = ca.iter().map(fmt_coloop_cell_lean).collect();
            let sb: Vec<String> = cb.iter().map(fmt_coloop_cell_lean).collect();
            format!("([{{}}], [{{}}])", sa.join(", "), sb.join(", "))
        }})
        .collect();
    format!("⟨[{{}}]⟩", rows_s.join(", "))
}}

pub fn emit_staged_cells_w17_quartic_lean(
    n: usize,
    shift_den: usize,
    deg2_entries: &[(usize, usize, usize)],
    cone_entries: &[(usize, usize, usize)],
    calc_meta: &[(&str, bool, u64, u64, u64, u64, u64, u64, &str)],
    rpp_certs_by_iv: &[Vec<crate::rpp_w::ColoopLevelCertRs>],
    td: &QuarticTrackDivResult,
) -> String {{
    let k = n + 1;
    let is_track_g = n >= 12;
    let is_v3 = n >= 15;
    let mod_name = format!("LonelyRunner.StagedCellsW17Quartic{{}}", k);
    let slug = if is_track_g {{
        format!("{{}}_G_quartic_baseLcm", n)
    }} else {{
        format!("{{}}_P_quartic_baseLcm", n)
    }};
    let cap_table_expr = format!("GenumCapsDeg2Low.genumCaps{{}}_deg2", n);
    let cone_expr = if is_v3 {{
        format!("RelationCapsSpecConeV3.scCapConeV3_{{}}", n)
    }} else {{
        format!("RelationCapsSpecCone.scCapCone{{}}", n)
    }};

    let mut out: Vec<String> = Vec::new();
    out.push("module".to_string());
    out.push(String::new());
    out.push("public import Mathlib".to_string());
    out.push("public import LonelyRunner.Sieve.QuarticColoopBridge".to_string());
    if is_track_g {{
        out.push("public import LonelyRunner.Sieve.GenumCapsDeg2Low".to_string());
        if is_v3 {{
            out.push("public import LonelyRunner.Sieve.RelationCapsSpecConeV3".to_string());
        }} else {{
            out.push("public import LonelyRunner.Sieve.RelationCapsSpecCone".to_string());
        }}
    }}
    out.push(String::new());
    out.push("@[expose] public section".to_string());
    out.push(String::new());
    out.push("/-!".to_string());
    if is_track_g {{
        out.push(format!(
            "# Pure-Kernel Campaign D Wave D4 `QuarticColoopBridge` Certificates (`k = {{}}`, `n = {{}}`, Track `G`)",
            k, n
        ));
    }} else {{
        out.push(format!(
            "# Pure-Kernel Campaign D Wave D4 `QuarticColoopBridge` Certificates (`k = {{}}`, `n = {{}}`, Track `P`, Zero `GenumCaps`)",
            k, n
        ));
    }}
    out.push(String::new());
    out.push(format!(
        "Generated deterministically by `scripts/emit_w17_quartic_k12_17.py` (`k = {{}}`, `n = {{}}`).",
        k, n
    ));
    out.push("Stacks the universal Campaign D breakthroughs via `QuarticColoopBridge.lean`:".to_string());
    out.push("- `QuarticSharpCore` (`Mix(.50, 1/4)` quartic metric `q(u) = 1 + u^(1/4)`, `Q_max = 2`, `w_max = 1/2`),".to_string());
    out.push("- `ColoopLambdaShift` (`checkRppColoopQuarticLevelQ`, all-`s` `R++` closure),".to_string());
    out.push("- Exact 1-variable calculus `H_W` (`checkQuarticBotCalculusPos` / `checkQuarticBotCalculusNeg`),".to_string());
    out.push("- `Voronoi2DPooling` (`ρ = 1` 7-candidate PAV + exact `L^L` for `1 ≤ L ≤ 8` + `HKZ-3` for `9 ≤ L ≤ 16`),".to_string());
    out.push("- Stage-2 `Lagrange-(C, E')` + Inductive `Subset-GCD Dmax` + `W`-coupled `th2QuarticW` + `PddWaste`.".to_string());
    if is_track_g {{
        out.push(format!(
            "- Caps: Pointwise `min` of `{{}}` and `{{}}`.",
            cone_expr, cap_table_expr
        ));
        if is_v3 {{
            out.push(format!(
                "- Pure-Euclidean `RelationRankTierB` (`w = 1/2 = 1/Q_max`) + `log_speedProd_lt_of_rank4_tierB_{{}}`.",
                n
            ));
        }}
    }}
    out.push(String::new());
    out.push(format!(
        "Track `{{}}` (`baseLcm`, `D = {{}}`): `B_scen = {{:.4}}`, `B_target = {{:.4}}` (`{{}}` `W`-intervals).",
        td.track_name, td.divisor_d, td.b_scen.to_f64(), td.b_target.to_f64(), td.intervals.len()
    ));
    out.push("Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.".to_string());
    out.push("-/".to_string());
    out.push(String::new());
    out.push(format!("namespace {{}}", mod_name));
    out.push(String::new());
    out.push("open scoped BigOperators Matrix".to_string());
    out.push("open LonelyRunner".to_string());
    out.push("open LonelyRunner.Staged".to_string());
    out.push("open LonelyRunner.PddWaste".to_string());
    out.push("open LonelyRunner.LinearMetricW".to_string());
    out.push("open LonelyRunner.Hkz3Pooling".to_string());
    out.push("open LonelyRunner.GenumCapsExtra".to_string());
    out.push("open LonelyRunner.Voronoi2DPooling".to_string());
    out.push("open LonelyRunner.ColoopLambdaShift".to_string());
    out.push("open LonelyRunner.QuarticSharpCore".to_string());
    out.push("open LonelyRunner.QuarticColoopBridge".to_string());
    if is_track_g {{
        out.push("open LonelyRunner.GenumCapsDeg2Low".to_string());
        if is_v3 {{
            out.push("open LonelyRunner.RelationCapsSpecConeV3".to_string());
        }} else {{
            out.push("open LonelyRunner.RelationCapsSpecCone".to_string());
        }}
    }}
    out.push(String::new());
    out.push("set_option exponentiation.threshold 8192".to_string());
    out.push(String::new());

    // §1 Cap Audits & Optional Rank-4 TierB Clearance (n = 15, 16)
    if is_track_g {{
        out.push(format!("/-! ## §1  Cap-Table Audits (`{{}}` & `{{}}`) -/", cap_table_expr, cone_expr));
        out.push(String::new());
        out.push("section CapAudits".to_string());
        out.push(String::new());
        out.push(format!("def cap_{{}}_G (r a : ℕ) : ℕ :=", n));
        out.push(format!(
            "  min ({{}} r a) (capFromList {{}} {{}} r a)",
            cone_expr, cap_table_expr, cone_expr
        ));
        out.push(String::new());
        for &(r, a, mg) in deg2_entries {{
            out.push(format!(
                "theorem capAudit_{{}}_deg2_r{{}}_a{{}} : GenumCaps.cellMaxg? {{}} {{}} {{}} = some {{}} := rfl",
                n, r, a, cap_table_expr, r, a, mg
            ));
        }}
        out.push(String::new());
        let cone_checks: Vec<String> = cone_entries
            .iter()
            .map(|&(r, a, sc)| format!("({{}} {{}} {{}} == {{}})", cone_expr, r, a, sc))
            .collect();
        out.push(format!("theorem scCapAudit_{{}} :", n));
        out.push(format!("    [{{}}].all id = true := by", cone_checks.join(", ")));
        out.push("  decide +kernel".to_string());
        out.push(String::new());

        if is_v3 {{
            let (c_num, c_pow10): (u64, u32) = if n == 15 {{ (1135044, 33) }} else {{ (909567, 36) }};
            let inv_c = BigRat::from_big(false, BigUint::from_u64(10).pow(c_pow10), BigUint::from_u64(c_num));
            let (b_tb, cert_tb) = build_rat_log_cert_big(n, &inv_c, 16, 512);
            let b_tb_ceil = BigRat::from_int(b_tb.floor_nonneg().to_u64().unwrap() as i128 + 1);
            assert!(check_rat_log_cert(n, &inv_c, &b_tb_ceil, &cert_tb));
            out.push(format!(
                "/-- Pure-kernel `RelationRankTierB` rank-4 log-speed-product clearance (`n = {{}}`, `B = {{}}`). -/",
                n, fmt_rat_big(&b_tb_ceil)
            ));
            out.push(format!("theorem rank4_tierB_log_bound_{{}}", n));
            out.push(format!("    (hprev : ∀ m < {{}}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))", n));
            out.push(format!("    {{{{v : Fin {{}} → ℕ}}}} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)", n));
            out.push("    (hprim : speedGcd v = 1) (hce : ¬ HasLR v)".to_string());
            out.push(format!("    {{{{h : Fin 4 → Fin {{}} → ℤ}}}} (hh : GenumCaps.IsGreedyOddBasis v h) :", n));
            out.push(format!("    Real.log (speedProd v : ℝ) < (({{}} : ℚ) : ℝ) := by", fmt_rat_big(&b_tb_ceil)));
            out.push(format!(
                "  exact log_speedProd_lt_of_rank4_tierB_{{}} hprev hv_pos hv_inj hprim hce hh (cert := ⟨{{}}, {{}}, {{}}⟩) (by decide +kernel)",
                n, cert_tb.0, cert_tb.1, fmt_rat_big(&cert_tb.2)
            ));
            out.push(String::new());
        }}
        out.push("end CapAudits".to_string());
        out.push(String::new());
    }}

    // Collect only the calculus bases actually referenced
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

    // §2b Pure-Kernel Coloop λ-Shift R++ Certificates
    out.push("/-! ## §2b  Pure-Kernel `Coloop λ-Shift` `R++` Certificates (`checkRppColoopQuarticLevelQ`) -/".to_string());
    out.push(String::new());
    out.push("section RppColoopQuarticSlices".to_string());
    out.push(String::new());
    for (iidx, (iv, certs)) in td.intervals.iter().zip(rpp_certs_by_iv.iter()).enumerate() {{
        let wl_s = fmt_q128(iv.w_lo);
        let wh_s = fmt_q128(iv.w_hi);
        for c in certs {{
            let cname = format!("rppColoop_{{}}_i{{}}_j{{}}", n, iidx, c.j);
            out.push(format!("def {{}}_cert : ColoopQuarticLevelCert :=", cname));
            out.push(format!("  {{}}", fmt_coloop_level_cert_lean(c)));
            out.push(String::new());
            out.push("set_option maxHeartbeats 1600000 in".to_string());
            out.push(format!(
                "theorem {{}}_ok : checkRppColoopQuarticLevelQ {{}} {{}} {{}} {{}} ({{}}) ({{}}) ({{}}) {{}}_cert = true := by",
                cname, n, c.j, c.m_h, c.m_grid, fmt_rat_big(&c.r), wl_s, wh_s, cname
            ));
            out.push("  decide +kernel".to_string());
            out.push(String::new());
        }}
    }}
    out.push("end RppColoopQuarticSlices".to_string());
    out.push(String::new());

    // §3 Staged Certificates & Endpoints
    out.push(format!(
        "/-! ## §3  Track `{{}}` / `baseLcm` (`B_scen = {{:.4}}`, `B_target = {{:.4}}`, `{{}}` intervals) -/",
        td.track_name, td.b_scen.to_f64(), td.b_target.to_f64(), td.intervals.len()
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
            "theorem primeCert_{{}}_ok : primeCert_{{}}.check = true := by decide +kernel",
            pslug, pslug
        ));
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

        // Bottleneck interval Stage-2 Lagrange-(C, E') + Subset-GCD Dmax + W-coupled th2 + PDD proofs
        if iidx == bn_idx {{
            if let Some(last_rd) = iv.rounds.last() {{
                if let Some(st) = last_rd.stages.last() {{
                    let sslug = format!("{{}}_r{{}}_s{{}}", islug, last_rd.round, st.stage);
                    let pc_name = format!("prevCells_{{}}", sslug);
                    let bp_name = format!("bPrior_{{}}", sslug);
                    let bpc_name = format!("bPrevCells_{{}}", sslug);
                    let lam_name = format!("lamList_{{}}", sslug);
                    let b_cells_prev = st.cells_prev.iter().map(|c| c.cell.b_prime.clone()).max().unwrap();
                    out.push(format!("def {{}} : ℚ := {{}}", bp_name, fmt_rat_big(&st.b_prior)));
                    out.push(format!("def {{}} : ℚ := {{}}", bpc_name, fmt_rat_big(&b_cells_prev)));
                    out.push(format!("def {{}} : List CellRowHkz3 := [", pc_name));
                    let pcrows: Vec<String> = st.cells_prev.iter().map(fmt_cell_row_lean).collect();
                    out.push(pcrows.join(",\\n"));
                    out.push("]".to_string());
                    out.push(String::new());
                    emit_pred_list_split(
                        &mut out,
                        &format!("{{}}_ok", pc_name),
                        &pc_name,
                        &format!("checkCellRowVor2D {{}} {{}}", n, bpc_name),
                        st.cells_prev.len(),
                        12,
                    );
                    if st.b_prior < b_cells_prev && iv.rounds.len() >= 2 {{
                        let prev_rd = &iv.rounds[iv.rounds.len() - 2];
                        let prc_name = format!("prevRoundCells_{{}}_r{{}}", islug, prev_rd.round);
                        out.push(format!("def {{}} : List CellRowHkz3 := [", prc_name));
                        let prrows: Vec<String> = prev_rd.cells_final.iter().map(fmt_cell_row_lean).collect();
                        out.push(prrows.join(",\\n"));
                        out.push("]".to_string());
                        out.push(String::new());
                        emit_pred_list_split(
                            &mut out,
                            &format!("{{}}_ok", prc_name),
                            &prc_name,
                            &format!("checkCellRowVor2D {{}} {{}}", n, bp_name),
                            prev_rd.cells_final.len(),
                            12,
                        );
                    }}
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

                // Emit chunked kernel proofs for Stage-2 Dmax Lagrange rows
                if !st.dmax_rows.is_empty() {{
                    let dm_name = format!("stage2Dmax_{{}}", sslug);
                    out.push(format!(
                        "def {{}} : List (ℕ × ℕ × ℕ × ℚ × Stage2LagrangeDmaxRow) := [",
                        dm_name
                    ));
                    let dm_items: Vec<String> = st
                        .dmax_rows
                        .iter()
                        .map(|dr| {{
                            let fj = q_to_big(flag_fdelta_q_with(n, dr.j, dr.a, shift_den));
                            let scs: Vec<String> = dr.split_certs.iter().map(fmt_split_cert_lean).collect();
                            let sh = if dr.is_sharp {{ "true" }} else {{ "false" }};
                            format!(
                                "  ({{}}, {{}}, {{}}, {{}}, ⟨{{}}, {{}}, [{{}}], {{}}, ⟨{{}}, {{}}, {{}}⟩⟩)",
                                dr.k, dr.r, dr.j, fmt_rat_big(&fj),
                                fmt_rat_big(&dr.lag_bound), sh, scs.join(", "),
                                fmt_rat_big(&dr.lam_hi),
                                dr.u_cert.0, dr.u_cert.1, fmt_rat_big(&dr.u_cert.2)
                            )
                        }})
                        .collect();
                    out.push(dm_items.join(",\\n"));
                    out.push("]".to_string());
                    out.push(String::new());
                    emit_pred_list_split(
                        &mut out,
                        &format!("{{}}_ok", dm_name),
                        &dm_name,
                        &format!(
                            "(fun e => checkStage2LagrangeDmaxRowQ {{}} e.1 e.2.1 e.2.2.1 {{}} ((subsetDmaxTable {{}}).getD ({{}} - e.1) 1) ({{}}) ({{}}) e.2.2.2.1 B_target_{{}} e.2.2.2.2)",
                            n, M_STAGE2_TH2, n, n, wl_s, wh_s, slug
                        ),
                        st.dmax_rows.len(),
                        6,
                    );
                }}

                // Emit chunked kernel proofs for Stage-2 PDD Lagrange rows
                if !st.pdd_rows.is_empty() {{
                    let pd_name = format!("stage2Pdd_{{}}", sslug);
                    out.push(format!(
                        "def {{}} : List (ℕ × ℕ × ℕ × ℚ × Stage2LagrangePddRow) := [",
                        pd_name
                    ));
                    let pd_items: Vec<String> = st
                        .pdd_rows
                        .iter()
                        .map(|pr| {{
                            let fj = q_to_big(flag_fdelta_q_with(n, pr.j, pr.a, shift_den));
                            let scs: Vec<String> = pr.split_certs.iter().map(fmt_split_cert_lean).collect();
                            let sh = if pr.is_sharp {{ "true" }} else {{ "false" }};
                            format!(
                                "  ({{}}, {{}}, {{}}, {{}}, ⟨{{}}, {{}}, {{}}, {{}}, {{}}, {{}}, {{}}, [{{}}], {{}}, ⟨{{}}, {{}}, {{}}⟩⟩)",
                                pr.k, pr.r, pr.j, fmt_rat_big(&fj),
                                pr.gp, pr.m_c, pr.k_c, pr.c_c, pr.d_c,
                                fmt_rat_big(&pr.lag_bound), sh, scs.join(", "),
                                fmt_rat_big(&pr.lam_hi),
                                pr.u_cert.0, pr.u_cert.1, fmt_rat_big(&pr.u_cert.2)
                            )
                        }})
                        .collect();
                    out.push(pd_items.join(",\\n"));
                    out.push("]".to_string());
                    out.push(String::new());
                    emit_pred_list_split(
                        &mut out,
                        &format!("{{}}_ok", pd_name),
                        &pd_name,
                        &format!(
                            "(fun e => checkStage2LagrangePddRowQ {{}} e.1 e.2.1 e.2.2.1 {{}} NQ_{{}} facs_{{}} ({{}}) ({{}}) e.2.2.2.1 {{}} B_target_{{}} e.2.2.2.2)",
                            n, M_STAGE2_TH2, slug, slug, wl_s, wh_s, bp_name, slug
                        ),
                        st.pdd_rows.len(),
                        6,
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

    // Flagship end-to-end `lonelyRunnerPosInt_W17Quartic_*` endpoints via `QuarticColoopBridge.lonelyRunnerPosInt_W17Quartic_of_primeCert`
    for pv in &td.prime_variants {{
        let pslug = format!("{{}}_{{}}", slug, pv.name);
        if is_track_g {{
            out.push(format!(
                "/-- End-to-end `LonelyRunnerPosInt {{}}` Wave D4 `QuarticColoopBridge` (`{{}}` + `{{}}`) endpoint for `G_quartic/baseLcm/{{}}`",
                n, cone_expr, cap_table_expr, pv.name
            ));
            out.push(format!(
                "(`D = {{}}`, `B_scen = {{:.4}}`, `B_target = {{:.4}}`, `{{}}` primes in `[{{}}..{{}}]`). -/",
                td.divisor_d, td.b_scen.to_f64(), td.b_target.to_f64(), pv.primes.len(), pv.primes[0], pv.primes.last().unwrap()
            ));
        }} else {{
            out.push(format!(
                "/-- End-to-end `LonelyRunnerPosInt {{}}` Wave D4 `QuarticColoopBridge` Track `P` (zero `GenumCaps`) endpoint for `P_quartic/baseLcm/{{}}`",
                n, pv.name
            ));
            out.push(format!(
                "(`D = {{}}`, `B_scen = {{:.4}}`, `B_target = {{:.4}}`, `{{}}` primes in `[{{}}..{{}}]`). -/",
                td.divisor_d, td.b_scen.to_f64(), td.b_target.to_f64(), pv.primes.len(), pv.primes[0], pv.primes.last().unwrap()
            ));
        }}
        out.push(format!("theorem lonelyRunnerPosInt_W17Quartic_{{}}", pslug));
        if is_track_g {{
            out.push(format!("    (hgen : GenumCaps.HasRelationCellCaps {{}} {{}})", n, cap_table_expr));
            out.push(format!("    (hcone : HasCapSound {{}} {{}})", n, cone_expr));
        }} else {{
            out.push("    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound 11 cap)".to_string());
        }}
        out.push(format!(
            "    (hD : ∀ v : Fin {{}} → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → primeCert_{{}}.D ∣ speedProd v)",
            n, pslug
        ));
        out.push(format!(
            "    (hq : ∀ v : Fin {{}} → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → ∀ q ∈ primeCert_{{}}.primes.toFinset, q ∣ speedProd v)",
            n, pslug
        ));
        out.push("    (S_stages : WIntervalCellsLinHkz3 → ℕ)".to_string());
        out.push("    (F_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : {{ c : CellRowHkz3 // c ∈ t.rows }}, Fin c.1.m → ℚ)".to_string());
        out.push("    (hF_end : ∀ t c, F_stage t (S_stages t) c = listToFin c.1.m c.1.Fs)".to_string());
        let cap_arg = if is_track_g {{ format!("cap_{{}}_G", n) }} else {{ "cap".to_string() }};
        out.push(format!(
            "    (hcell : HasCapSound {{}} {{}} → ∀ t ∈ {{}}, ∀ v : Fin {{}} → ℕ, ∀ k₀ : Fin {{}}, (∀ i, v i ≤ v k₀) →",
            n, cap_arg, tab_name, n, n
        ));
        out.push("      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →".to_string());
        out.push("      (t.lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) →".to_string());
        out.push("      totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →".to_string());
        out.push(format!(
            "      (primeCert_{{}}.D * ∏ q ∈ primeCert_{{}}.primes.toFinset, q) ∣ speedProd v →",
            pslug, pslug
        ));
        out.push(format!("      (B_target_{{}} : ℝ) ≤ Real.log (speedProd v : ℝ) →", slug));
        out.push("      ∃ (c : {{ c : CellRowHkz3 // c ∈ t.rows }}) (tVor : Fin c.1.m → ℝ),".to_string());
        out.push("        SectionBoundHoldsVor2D v c.1.r c.1.m c.1.X tVor ∧".to_string());
        out.push("        (∀ j : Fin c.1.m, (F_stage t 0 c j : ℝ) ≤ tVor j) ∧".to_string());
        out.push(format!(
            "        (∀ s < S_stages t, (B_target_{{}} : ℝ) ≤ Real.log (speedProd v : ℝ) →",
            slug
        ));
        out.push("          (∀ j : Fin c.1.m, (F_stage t s c j : ℝ) ≤ tVor j) →".to_string());
        out.push("          (∀ j : Fin c.1.m, (F_stage t (s + 1) c j : ℝ) ≤ tVor j))) :".to_string());
        out.push(format!("    LonelyRunnerPosInt {{}} ((1 : ℝ) / ({{}} + 1)) := by", n, n));
        if is_track_g {{
            out.push(format!(
                "  have hcap : HasCapSound {{}} cap_{{}}_G :=",
                n, n
            ));
            out.push("    hasCapSound_min hcone (hasCapSound_of_hasRelationCellCaps hgen hcone)".to_string());
        }}
        out.push(format!(
            "  exact lonelyRunnerPosInt_W17Quartic_of_primeCert (by omega) {{}} hcap {{}} B_target_{{}} B_scen_{{}} primeCert_{{}} primeCert_{{}}_ok le_rfl B_scen_le_target_{{}} {{}}_cover {{}}_all_ok hD hq S_stages F_stage hF_end hcell",
            cap_arg, tab_name, slug, slug, pslug, pslug, slug, tab_name, tab_name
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
    let m_grid = {m_grid}usize;
    let m_h = {m_h}usize;
    let workers = workers.max(1).min(4);

    for &n in ns {{
        let tn = Instant::now();
        let is_track_g = n >= 12;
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

        let mut dp_cells = Vec::new();
        for &r in &ranks {{
            for a_supp in (r + 1)..=n {{
                let mp = (max_surviving_prod_dp(n, r, a_supp) as u128).min(g_full(r, a_supp)) as usize;
                if mp > 0 {{
                    dp_cells.push((r, a_supp, mp));
                }}
            }}
        }}
        let cone_entries = w17_cone_caps_entries(n);
        let cone_caps: BTreeMap<(usize, usize), usize> =
            cone_entries.iter().map(|&(r, a, sc)| ((r, a), sc)).collect();
        let deg2_entries = w17_deg2_caps_entries(n);
        let gm: BTreeMap<(usize, usize), usize> =
            deg2_entries.iter().map(|&(r, a, mg)| ((r, a), mg)).collect();
        let gmap_opt = if is_track_g {{ Some(&gm) }} else {{ None }};
        let track_name = if is_track_g {{ "G_quartic" }} else {{ "P_quartic" }};

        let rpp_cache: Mutex<HashMap<(Q128, Q128), Vec<usize>>> = Mutex::new(HashMap::new());
        let schur_cache: Mutex<HashMap<(Q128, Q128), Vec<SchurWTwoSidedEntry>>> = Mutex::new(HashMap::new());
        {{
            let w = workers.min(base_ints.len().max(1));
            let next_i = std::sync::atomic::AtomicUsize::new(0);
            thread::scope(|s| {{
                for _ in 0..w {{
                    s.spawn(|| loop {{
                        let idx = next_i.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if idx >= base_ints.len() {{
                            break;
                        }}
                        let (wl, wh) = base_ints[idx];
                        let avec = crate::rpp_w::compute_slice_coloop_quartic_avec(
                            n, max_j, m_grid, m_h, wl, wh, shift_den, 12,
                        );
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
        eprintln!(
            "  [n={{}}] precomputed {{}} base_ints (R++ + Schur) in {{:.2}}s",
            n, base_ints.len(), tn.elapsed().as_secs_f64()
        );

        let (td, bind) = solve_track_div_w17_quartic(
            n,
            max_j,
            &ranks,
            shift_den,
            m_grid,
            m_h,
            track_name,
            gmap_opt,
            base_lcm(n),
            &base_ints,
            &calc_grids,
            &dp_cells,
            &cone_caps,
            &dmax_tab,
            &rpp_cache,
            &schur_cache,
            workers,
            probe_only,
        );
        let p0 = &td.prime_variants[0];
        let tot_dm: usize = td.intervals.iter().flat_map(|iv| iv.rounds.iter()).flat_map(|rd| rd.stages.iter()).map(|st| st.dmax_rows.len()).sum();
        let tot_pd: usize = td.intervals.iter().flat_map(|iv| iv.rounds.iter()).flat_map(|rd| rd.stages.iter()).map(|st| st.pdd_rows.len()).sum();
        let tot_rows: usize = td.intervals.iter().map(|iv| iv.cells.len()).sum();
        println!(
            "SUMMARY n={{}} k={{}} track={{}} D={{}} rppW={{:.4}} b_scen={{:.4}} b_target={{:.4}} b_scen_rat={{}} b_target_rat={{}} ints={{}} rows={{}} bind=({{}},{{}}) dmax={{}} pd={{}} p0={{}} [..{{}}] elapsed={{:.1}}s",
            n,
            n + 1,
            track_name,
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
            tot_dm,
            tot_pd,
            p0.primes.len(),
            p0.primes.last().unwrap(),
            tn.elapsed().as_secs_f64(),
        );
        for pv in &td.prime_variants {{
            println!(
                "  PRIME_VARIANT n={{}} name={{}} count={{}} p_min={{}} p_max={{}} log_n={{:.4}} margin=+{{:.4}}",
                n, pv.name, pv.primes.len(), pv.primes[0], pv.primes.last().unwrap(), pv.log_n, pv.margin
            );
        }}

        if !probe_only {{
            // Build fastest-to-check ColoopLevelCertRs per (merged interval, j) in parallel (<= 4 threads)
            let mut rpp_certs_opt: Vec<Option<Vec<crate::rpp_w::ColoopLevelCertRs>>> = vec![None; td.intervals.len()];
            let rc_mutex = Mutex::new(&mut rpp_certs_opt);
            let next_rc = std::sync::atomic::AtomicUsize::new(0);
            let w = workers.min(td.intervals.len().max(1));
            thread::scope(|s| {{
                for _ in 0..w {{
                    s.spawn(|| loop {{
                        let iidx = next_rc.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if iidx >= td.intervals.len() {{
                            break;
                        }}
                        let iv = &td.intervals[iidx];
                        let mut lvls = Vec::with_capacity(iv.a_final.len());
                        for (j0, &a) in iv.a_final.iter().enumerate() {{
                            let j = j0 + 1;
                            lvls.push(crate::rpp_w::build_fastest_coloop_level_cert(
                                n, j, a, shift_den, iv.w_lo, iv.w_hi,
                            ));
                        }}
                        rc_mutex.lock().unwrap()[iidx] = Some(lvls);
                    }});
                }}
            }});
            let rpp_certs_by_iv: Vec<Vec<crate::rpp_w::ColoopLevelCertRs>> =
                rpp_certs_opt.into_iter().map(|x| x.unwrap()).collect();

            let lean_src = emit_staged_cells_w17_quartic_lean(
                n,
                shift_den,
                &deg2_entries,
                &cone_entries,
                &calc_meta,
                &rpp_certs_by_iv,
                &td,
            );
            let target_path = out_dir.join(format!("StagedCellsW17Quartic{{}}.lean", n + 1));
            let nlines = lean_src.lines().count();
            fs::write(&target_path, lean_src).unwrap();
            let tot_wf_cells: usize = rpp_certs_by_iv
                .iter()
                .flat_map(|v| v.iter())
                .flat_map(|c| c.coloop_rows.iter())
                .map(|(a, b)| a.len() + b.len())
                .sum();
            println!(
                "EMITTED file={{}} slices={{}} wf_cells={{}} lines={{}} elapsed_s={{:.2}}",
                target_path.display(),
                td.intervals.len(),
                tot_wf_cells,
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
            "Emit Campaign D Wave D4 QuarticColoopBridge pure-kernel Lean 4 certificates "
            "(StagedCellsW17Quartic{12..17}.lean)."
        )
    )
    ap.add_argument(
        "--k",
        type=int,
        nargs="+",
        default=None,
        help="Runner counts k in 12..17 (overrides --n; default: [12, 13, 14, 15, 16, 17])",
    )
    ap.add_argument(
        "--n",
        type=int,
        nargs="+",
        default=None,
        help="Dimension n = k - 1 in 11..16",
    )
    ap.add_argument(
        "--cushion",
        type=float,
        default=0.032,
        help="B_target slack above b_plan (default: 0.032)",
    )
    ap.add_argument(
        "--m-grid",
        type=int,
        default=512,
        help="Coloop R++ t-grid resolution M (default: 512)",
    )
    ap.add_argument(
        "--m-h",
        type=int,
        default=4,
        help="Coloop R++ interior W_H subcell count M_H (default: 4)",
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
        help="Parallel solver threads (capped <= 4; default: 4)",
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
        help="Output directory for StagedCellsW17Quartic{12..17}.lean (default: LonelyRunner/Sieve)",
    )
    args = ap.parse_args()
    workers = max(1, min(4, args.workers))

    if args.k is not None:
        ns = [k - 1 for k in args.k]
    elif args.n is not None:
        ns = list(args.n)
    else:
        ns = [11, 12, 13, 14, 15, 16]

    for n in ns:
        if n not in range(11, 17):
            raise SystemExit(f"Unsupported n={n} (k={n+1}); expected n in 11..16 (k in 12..17)")

    t0 = time.time()
    deg2_by_n: Dict[int, List[Tuple[int, int, int]]] = {}
    cone_by_n: Dict[int, List[Tuple[int, int, int]]] = {}
    calc_by_n: Dict[int, List[Tuple[str, bool, int, int, int, int, int, int, str]]] = {}

    for n in ns:
        deg2_by_n[n] = load_deg2_caps_for_n(n) if n >= 12 else []
        cone_by_n[n] = parse_sc_cap_cone(n)
        calc_by_n[n] = synthesize_quartic_calc_table_for_n(n)
        cone_lbl = f"scCapConeV3_{n}" if n >= 15 else (f"scCapCone{n}" if n >= 12 else "TrackP")
        print(
            f"[emit_w17_quartic] n={n} (k={n+1}): deg2={len(deg2_by_n[n])}, "
            f"{cone_lbl}={len(cone_by_n[n])}, calcCerts={len(calc_by_n[n])} (all Python-verified)",
            flush=True,
        )

    staged_patch = build_staged_w17_quartic_patch(
        deg2_by_n=deg2_by_n,
        cone_by_n=cone_by_n,
        calc_by_n=calc_by_n,
        cushion=args.cushion,
        m_grid=args.m_grid,
        m_h=args.m_h,
        shift_den=args.shift_den,
    )

    env = os.environ.copy()
    cargo_bin = str(Path.home() / ".cargo" / "bin")
    env["PATH"] = f"{cargo_bin}:{env.get('PATH', '')}"

    with tempfile.TemporaryDirectory(prefix="lr_wbounds_w17_quartic_") as tmp:
        wb_copy = Path(tmp) / "wbounds"
        shutil.copytree(
            WBOUNDS_DIR,
            wb_copy,
            ignore=shutil.ignore_patterns("target"),
        )

        # 1. Patch metric.rs with Metric::Mix50_25 + adaptive 1/80 W-grid
        metric_rs = wb_copy / "src" / "metric.rs"
        metric_rs.write_text(patch_metric_rs(metric_rs.read_text()))

        # 2. Patch rpp_w.rs with pure-rational ColoopLambdaShift + QuarticSharpCore engine
        rpp_rs = wb_copy / "src" / "rpp_w.rs"
        rpp_txt = rpp_rs.read_text()
        rpp_anchor = "        Metric::Mix70_50 => {"
        assert rpp_anchor in rpp_txt, "rpp_w.rs anchor not found"
        rpp_txt = rpp_txt.replace(
            rpp_anchor,
            '        Metric::Mix50_25 => {\n            panic!("use compute_slice_coloop_quartic_avec");\n        }\n'
            + rpp_anchor,
            1,
        )
        rpp_rs.write_text(rpp_txt + "\n" + RPP_QUARTIC_COLOOP_PATCH)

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

        print("[emit_w17_quartic] Compiling patched lr-wbounds in scratch dir...", flush=True)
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

        print(f"[emit_w17_quartic] Running: {' '.join(cmd)}", flush=True)
        subprocess.run(cmd, cwd=REPO_ROOT, env=env, check=True)

    print(f"[emit_w17_quartic] Done in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
