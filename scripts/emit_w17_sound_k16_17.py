#!/usr/bin/env python3
"""Deterministic pure-kernel 100%-sound W17Quartic emitter for k = 16, 17 (n = 15, 16):
  - LonelyRunner/Sieve/StagedCellsW17Sound16.lean  (k = 16, n = 15, r_hi = 10, Vor2D, B_target <= 356.85)
  - LonelyRunner/Sieve/StagedCellsW17Sound17.lean  (k = 17, n = 16, r_hi = 11, Vor2D, B_target <= 421.10)

Targets `LonelyRunner.QuarticFlagDispatchExt`, `LonelyRunner.SpecConeSound`, and
`LonelyRunner.GenumCapsDeg2Low` with ZERO `hcell` and ZERO `hcone`:
  1. `mode := .vor2D` (`checkCellRowVor2D`, `etaVor2D j = (16/27)^(j/2)`).
  2. Sound unshifted coloop-bounded R++ (`checkRppColoopQuarticLevelBoundedQ`:
     ALWAYS checks `s = 0` plus `1 <= s <= min(j - 1, sMax)`, NEVER drops `s = 0`).
  3. Sound Stage-0 (`(20 / 27 : ℚ) * Staged.flagFdelta n j 0`), dropping Tier-B `r = 4`.
  4. Full per-cell Stage-2 closure (`dmax`, `pdd`, `rhoT3wDmax`, `rhoT3wPdd`, `pddLadder`)
     with optional descending-`B` `rounds` across ALL W-intervals and ALL intermediate stages.
  5. Raised odd-Hadamard `r_hi = [10, 11]` + explicit `R > r_hi` `overflowCell`
     `(r_hi, (maxOddLe n)^r_hi)` + modular `checkWIntervalChainQuarticExt_of_parts`.

Never modifies `tools/wbounds/` or any existing Lean/Rust/fleet file: compiles a temporary
scratch copy of `tools/wbounds/` inside `tempfile.TemporaryDirectory`. Python 3.9+ clean.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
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
BUNDLES_DIR = REPO_ROOT / "proof_bundles"
GENUM_CAPS_LOW_LEAN = SIEVE_DIR / "GenumCapsLow.lean"
SPEC_CONE_V3_LEAN = SIEVE_DIR / "RelationCapsSpecConeV3.lean"


# ==============================================================================
# 1. Exact Cap Table & Audited Bundle Loaders (Read-Only)
# ==============================================================================

EXTRA_CAPS_BY_N: Dict[int, List[Tuple[int, int, int]]] = {
    15: [(6, 9, 29999)],
    16: [],
}

DEG2_OVERRIDES_BY_N: Dict[int, Dict[Tuple[int, int], int]] = {
    15: {(4, 7): 0},
    16: {(4, 6): 48, (5, 6): 0},
}

EXPECTED_DEG2_COUNTS: Dict[int, int] = {
    15: 22,
    16: 27,
}

# Audited prefix counts matching RustTrustV2.bundleCert_W17_k{16,17}:
#   k = 16 (n = 15): 59/62 primes [191..547], D = 720720, ln = 358.1367 (drops [557, 569, 571])
#   k = 17 (n = 16): 68/71 primes [31, 211..641], D = 208288080, ln = 422.7043 (drops [643, 659, 661])
AUDITED_PREFIX_COUNT_BY_N: Dict[int, int] = {
    15: 61,
    16: 68,
}

R_HI_BY_N: Dict[int, int] = {
    15: 10,
    16: 11,
}


def parse_cell_cap_list(lean_path: Path, def_name: str) -> List[Tuple[int, int, int]]:
    txt = lean_path.read_text(encoding="utf-8")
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
    entries = parse_cell_cap_list(GENUM_CAPS_LOW_LEAN, f"genumCaps{n}_clean")
    entries.extend(EXTRA_CAPS_BY_N[n])
    ovs = DEG2_OVERRIDES_BY_N[n]
    merged: List[Tuple[int, int, int]] = [(r, a, ovs.get((r, a), mg)) for (r, a, mg) in entries]
    assert len(merged) == EXPECTED_DEG2_COUNTS[n], (
        f"Expected {EXPECTED_DEG2_COUNTS[n]} deg2 caps for n={n}, got {len(merged)}"
    )
    return merged


def parse_sc_cap_cone_v3(n: int) -> List[Tuple[int, int, int]]:
    txt = SPEC_CONE_V3_LEAN.read_text(encoding="utf-8")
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


def load_audited_bundle_for_n(n: int) -> Tuple[int, List[int]]:
    k = n + 1
    manifest_path = BUNDLES_DIR / f"k{k}" / "manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    assert manifest["schema_version"] == "lr-proof-bundle-v2"
    assert manifest["audit_verdict"] == "NO GAP"
    assert int(manifest["k"]) == k and int(manifest["n"]) == n
    D = int(manifest["effective_base_d"])
    primes = [int(p) for p in manifest["primes"]]
    keep = AUDITED_PREFIX_COUNT_BY_N[n]
    assert keep <= len(primes)
    return D, primes[:keep]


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
    mu_lo, mu_hi, k_mu = _bracket_log_rat(d_num, d_den)
    mu_lo_f = float(mu_lo)
    mu_hi_f = float(mu_hi)

    def hb_f(t: float, mu: float) -> float:
        return n * t / (1.0 + t) + n * mu * (t ** 8) * (8.0 + 7.0 * t) / ((1.0 + t) ** 2)

    def hi_f(t: float, mu: float) -> float:
        return n * mu * (t ** 8) * (8.0 + 7.0 * t) / ((1.0 + t) ** 2)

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
    lam_lo, lam_hi, k_lam = _bracket_log_rat(c_num, c_den)
    lam_lo_f = float(lam_lo)
    lam_hi_f = float(lam_hi)
    C_f = c_num / c_den

    ci_q = max(Fraction(1, c_scale), _rat_floor(C_f ** (-0.5), c_scale))
    while (ci_q.numerator ** 2) * c_num > (ci_q.denominator ** 2) * c_den:
        ci_q -= Fraction(1, c_scale)

    cb_end = max(Fraction(1, c_scale), _rat_floor(2.0 * (C_f ** (-0.5)), c_scale))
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
            )
            return cb_end.numerator, cb_end.denominator, ci_q.numerator, ci_q.denominator, cert_mono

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
    )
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


def patch_metric_rs(src: str) -> str:
    """Add `Metric::Mix50_25` with fine W-grid around the k = 16, 17 peaks."""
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
            "                // 1/20 across [0.50, 3.00]\n"
            "                for num in 10..=60i128 {\n"
            "                    let q = Q128::new(num, 20);\n"
            "                    if q >= w_min && q <= cap {\n"
            "                        g.push(q);\n"
            "                    }\n"
            "                }\n"
            "                // 1/40 across peak regions [0.75, 1.40] and [1.80, 2.80]\n"
            "                for num in 30..=56i128 {\n"
            "                    let q = Q128::new(num, 40);\n"
            "                    if q >= w_min && q <= cap {\n"
            "                        g.push(q);\n"
            "                    }\n"
            "                }\n"
            "                for num in 72..=112i128 {\n"
            "                    let q = Q128::new(num, 40);\n"
            "                    if q >= w_min && q <= cap {\n"
            "                        g.push(q);\n"
            "                    }\n"
            "                }\n"
            "                for &(a, b) in &[(7, 2), (4, 1), (9, 2), (5, 1), (6, 1), (7, 1)] {\n"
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
    new_cert = old_cert + """

pub fn vor2d_cert_c16(l: usize) -> (u128, u64) {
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
    new_dp = """fn pool_dp_nat_from_fs_nat_mode(fs_nat: Vec<u64>, use_vor2d: bool) -> Hkz3PoolCert {
    let m = fs_nat.len();
    let mut ps_nat: Vec<BigUint> = Vec::with_capacity(m);
    for b in 0..m {
        let mut best: Option<BigUint> = None;
        for a in 0..=b {
            let l = b - a + 1;
            let (c_num_u, c_den_u) = if use_vor2d { vor2d_cert_c16(l) } else { hkz3_cert_c16(l) };
            let prev_f = if a == 0 { 0 } else { fs_nat[a - 1] };
            let df = BigUint::from_u64(fs_nat[b] - prev_f).pow(l as u32);
            let prev_p = if a == 0 { BigUint::one() } else { ps_nat[a - 1].clone() };
            let num = prev_p.mul(&df).mul_u64(c_den_u);
            let cand = num.div_rem(&BigUint::from_u128(c_num_u)).0;
            best = Some(match best {
                None => cand,
                Some(cur) => if cand < cur { cand } else { cur },
            });
        }
        let pb = best.unwrap();
        assert!(!pb.is_zero(), "ps_nat[{}] == 0", b);
        ps_nat.push(pb);
    }
    Hkz3PoolCert { fs_nat, ps_nat }
}

pub fn pool_dp_nat_mode(fs: &[BigRat], use_vor2d: bool) -> Hkz3PoolCert {
    let m = fs.len();
    assert!(m >= 1 && m <= 16, "pool_dp_nat_mode requires 1 <= m <= 16, got {}", m);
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
        let cert = pool_dp_nat_from_fs_nat_mode(fn_vec, use_vor2d);
        let better = match &best {
            None => true,
            Some(cur) => cert.ps_nat[m - 1] > cur.ps_nat[m - 1],
        };
        if better {
            best = Some(cert);
        }
    }
    best.expect("pool_dp_nat_mode failed to find valid candidate")
}

pub fn hkz3_dp_nat(fs: &[BigRat]) -> Hkz3PoolCert {
    pool_dp_nat_mode(fs, false)
}"""
    assert old_dp in out, "staged_lin.rs hkz3_dp_nat anchor not found"
    out = out.replace(old_dp, new_dp, 1)
    return out


# ==============================================================================
# 4. Rust Sound Coloop-Bounded R++ Exact Certifier (`rpp_w.rs` patch)
# ==============================================================================

RPP_SOUND_QUARTIC_PATCH = r"""
// ==============================================================================
// 100%-Sound Coloop-Bounded `Mix(.50, 1/4)` R++ Certifier:
// Bit-for-bit mirror of `QuarticFlagDispatch.checkRppColoopQuarticLevelBoundedQ`
// (ALWAYS checks `s = 0` plus `1 <= s <= min(j - 1, sMax)`, NEVER drops `s = 0`!)
// ==============================================================================

use crate::bigint::BigRat;

#[derive(Clone, Debug)]
pub struct ColoopWfCellRat {
    pub wf_lo: BigRat,
    pub wf_hi: BigRat,
    pub lam: BigRat,
}

#[derive(Clone, Debug)]
pub struct SoundRppEntryRat {
    pub j: usize,
    pub s_max: usize,
    pub m_h: usize,
    pub m_q: usize,
    pub r_rad: BigRat,
    pub coloop_rows: Vec<(Vec<ColoopWfCellRat>, Vec<ColoopWfCellRat>)>,
}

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

fn q_sum_upper_quartic_rat(m_grid: usize, has_k0: bool, k: usize, w_hi: &BigRat) -> BigRat {
    if k == 0 {
        return BigRat::zero();
    }
    let w_max = BigRat::from_i128(1, 2);
    if has_k0 {
        if k <= 1 {
            BigRat::from_int(2)
        } else {
            let k1 = BigRat::from_int((k - 1) as i128);
            let w_avg = rat_max(BigRat::zero(), rat_min(w_max, w_hi.sub(&BigRat::from_i128(1, 2)).div(&k1)));
            BigRat::from_int(2).add(&k1.mul(&q_quartic_of_w_up_rat(m_grid, &w_avg)))
        }
    } else {
        let kf = BigRat::from_int(k as i128);
        let w_avg = rat_min(w_max, w_hi.div(&kf));
        kf.mul(&q_quartic_of_w_up_rat(m_grid, &w_avg))
    }
}

fn q_h_subcell_upper_quartic_rat(
    m_grid: usize,
    case_a: bool,
    k: usize,
    wf_hi: &BigRat,
    wh_lo: &BigRat,
    wh_hi: &BigRat,
) -> BigRat {
    if !case_a {
        return q_sum_upper_quartic_rat(m_grid, false, k, wh_hi);
    }
    let w_max = BigRat::from_i128(1, 2);
    if *wh_hi < w_max {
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

fn coloop_alpha_rat(lam: &BigRat, wf_lo: &BigRat, w_hi: &BigRat) -> BigRat {
    if lam.is_zero() {
        BigRat::zero().sub(&BigRat::one().div(w_hi))
    } else {
        let oml = BigRat::one().sub(lam);
        lam.mul(lam).div(wf_lo).sub(&oml.mul(&oml).div(w_hi))
    }
}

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

pub fn check_rpp_coloop_bounded_rat(
    n: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    e: &SoundRppEntryRat,
) -> bool {
    if !(1 <= e.j && e.j <= n - 2 && e.m_q > 0) {
        return false;
    }
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let hmg = BigRat::from_i128(1, 2).sub(&g);
    let s_cap = (e.j - 1).min(e.s_max);
    if e.r_rad.neg || BigRat::from_int(2).mul(&e.r_rad.mul(&e.r_rad)) > hmg.mul(&hmg) {
        return false;
    }
    if e.coloop_rows.len() < s_cap {
        return false;
    }
    if !check_rpp_s0_quartic_rat(n, e.j, e.m_h, e.m_q, &g, &e.r_rad, w_lo, w_hi) {
        return false;
    }
    for idx in 0..s_cap {
        let s = idx + 1;
        let (ref ca, ref cb) = e.coloop_rows[idx];
        if !check_coloop_lambda_case_quartic_rat(e.m_q, n, e.j, s, 2, e.m_h, &g, &e.r_rad, w_lo, w_hi, true, ca) {
            return false;
        }
        if !check_coloop_lambda_case_quartic_rat(e.m_q, n, e.j, s, 2, e.m_h, &g, &e.r_rad, w_lo, w_hi, false, cb) {
            return false;
        }
    }
    true
}

fn best_lam_for_cell_rat(
    m_grid: usize,
    g: &BigRat,
    r: &BigRat,
    w_hi: &BigRat,
    case_a: bool,
    wf_lo: &BigRat,
) -> Option<BigRat> {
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
    if wf_lo.is_zero() {
        let alpha0 = coloop_alpha_rat(&BigRat::zero(), wf_lo, w_hi);
        if r2.mul(&q_cap).mul(&BigRat::one().add(&w_cap.mul(&alpha0))) <= rhs_col {
            return Some(BigRat::zero());
        } else {
            return None;
        }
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
    for &den in &[16i128, 64, 256, 1024, 4096] {
        let k = (lo * den as f64).floor() as i128;
        if k >= 0 {
            let cand = BigRat::from_i128(k.min(den), den);
            if ok_lam(&cand) {
                if den == 4096 || lo - cand.to_f64() <= 0.0005 {
                    return Some(cand);
                }
            }
        }
    }
    Some(BigRat::zero())
}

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
    let r2 = r * r;
    let mut pts: Vec<f64> = Vec::with_capacity(48);
    if wf_min == 0.0 {
        pts.push(0.0);
        for &e in &[
            1e-9f64, 1e-8, 3e-8, 1e-7, 3e-7, 1e-6, 3e-6, 1e-5, 2e-5, 3.5e-5, 6e-5,
            1e-4, 1.5e-4, 2.2e-4, 3.5e-4, 6e-4, 1e-3, 2e-3, 5e-3, 1e-2, 2e-2,
        ] {
            if e < wf_max {
                pts.push(e);
            }
        }
    }
    for t in 0..=24 {
        pts.push(wf_min + (wf_max - wf_min) * (t as f64) / 24.0);
    }
    for &wf in &pts {
        let w_cap = if case_a { (w_hi - wf).clamp(0.0, 0.5) } else { 0.5 };
        let q_cap = if case_a { q_quartic_of_w_up_f64(m_grid, w_cap) } else { 2.0 };
        if r2 * q_cap > rhs_col {
            return false;
        }
        let lam = if wf == 0.0 {
            if r2 * q_cap * (1.0 - w_cap / w_hi) > rhs_col {
                return false;
            }
            0.0
        } else if w_cap == 0.0 {
            1.0
        } else {
            let rhs_a = ((rhs_col / (r2 * q_cap)) - 1.0) / w_cap;
            if 1.0 / wf <= rhs_a {
                1.0
            } else if -1.0 / w_hi > rhs_a {
                return false;
            } else {
                let mut lo = 0.0f64;
                let mut hi = 1.0f64;
                for _ in 0..24 {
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
        let oml2 = (1.0 - lam) * (1.0 - lam);
        let q_f = q_sum(case_a, k_f, wf);
        let h_f = ((j - s) as f64) + oml2 * (1.0 - wf / w_hi).max(0.0);
        if 4.0 * r2 * q_f * h_f > edge_rhs * edge_rhs * (1.0 + 1e-9) {
            return false;
        }
        if j - s >= 2 {
            let omw = (1.0 - wf / w_hi).max(0.0);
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
                            let frac = if wf > 0.0 { (wh_hi / wf).min(1.0) } else { 1.0 };
                            let b1 = (rho as f64) - (1.0 - oml2) * (if wf > 0.0 { wh_lo / wf } else { 0.0 }) - oml2 * (wh_lo / w_hi);
                            let b2 = ((j - s) as f64) + oml2 * frac * omw;
                            let h_h = b1.min(b2).max(0.0);
                            if 4.0 * r2 * q_h * h_h > rhs * rhs * (1.0 + 1e-9) {
                                return false;
                            }
                        }
                    }
                }
            }
        }
    }
    true
}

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
        let full_cell = ColoopWfCellRat {
            wf_lo: cur.clone(),
            wf_hi: wf_max.clone(),
            lam: lam.clone(),
        };
        if check_coloop_lambda_cell_quartic_rat(m_grid, n, j, s, 2, m_h, g, r, w_hi, case_a, &full_cell) {
            cells.push(full_cell);
            return Some(cells);
        }
        let cur_f = cur.to_f64();
        let max_f = wf_max.to_f64();
        let mut lo_f = cur_f;
        let mut hi_f = max_f;
        let mut best_cell: Option<ColoopWfCellRat> = None;
        if cur.is_zero() {
            for &den in &[
                1_000i128, 10_000, 100_000, 1_000_000, 10_000_000,
                100_000_000, 1_000_000_000, 10_000_000_000, 1_000_000_000_000,
            ] {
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
        } else if cur_f < 1e-2 {
            // Try clean geometric jumps out of the wf -> 0+ boundary layer
            for &mult in &[4.0f64, 2.0, 1.5, 1.25, 1.1] {
                let target = (cur_f * mult).min(max_f);
                let scale: i128 = if target > 1e-3 {
                    100_000
                } else if target > 1e-5 {
                    10_000_000
                } else {
                    1_000_000_000
                };
                let cand_hi = BigRat::from_i128((target * scale as f64).floor() as i128, scale);
                if cand_hi <= cur || cand_hi > wf_max {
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
        for _ in 0..22 {
            let mid_f = 0.5 * (lo_f + hi_f);
            if mid_f <= cur_f + 1e-13 {
                break;
            }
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

/// Build an exact verified `SoundRppEntryRat` for `(n, j, s_max)` at radius `r_rad` on `[w_lo, w_hi]`.
pub fn build_sound_rpp_entry(
    n: usize,
    j: usize,
    s_max: usize,
    m_h: usize,
    m_q: usize,
    r_rad: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
) -> Option<SoundRppEntryRat> {
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let hmg = BigRat::from_i128(1, 2).sub(&g);
    if r_rad.neg || BigRat::from_int(2).mul(&r_rad.mul(r_rad)) > hmg.mul(&hmg) {
        return None;
    }
    if !check_rpp_s0_quartic_rat(n, j, m_h, m_q, &g, r_rad, w_lo, w_hi) {
        return None;
    }
    let s_cap = (j - 1).min(s_max);
    let mut rows: Vec<(Vec<ColoopWfCellRat>, Vec<ColoopWfCellRat>)> = Vec::with_capacity(s_cap);
    for s in 1..=s_cap {
        let max_c = if s + 1 == j { 48 } else { 24 };
        let ca = build_coloop_case_cells_rat(m_q, n, j, s, m_h, &g, r_rad, w_lo, w_hi, true, max_c)?;
        let cb = build_coloop_case_cells_rat(m_q, n, j, s, m_h, &g, r_rad, w_lo, w_hi, false, max_c)?;
        rows.push((ca, cb));
    }
    let s_max_stored = if s_cap == j - 1 { n } else { s_cap };
    let entry = SoundRppEntryRat {
        j,
        s_max: s_max_stored,
        m_h,
        m_q,
        r_rad: r_rad.clone(),
        coloop_rows: rows,
    };
    if check_rpp_coloop_bounded_rat(n, w_lo, w_hi, &entry) {
        Some(entry)
    } else {
        None
    }
}

/// Find the maximal float radius `r_rad` for `(n, j, s_cap)` on `[w_lo, w_hi]` (fast f64 search).
pub fn solve_rpp_radius_f64(
    n: usize,
    j: usize,
    s_cap: usize,
    m_h: usize,
    m_q: usize,
    wl_f: f64,
    wh_f: f64,
) -> f64 {
    let g_f = 1.0 / ((n + 1) as f64);
    let r_lim = (0.5 - g_f) / 2.0f64.sqrt();
    let mut lo = 0.0f64;
    let mut hi = r_lim;
    for _ in 0..26 {
        let mid = 0.5 * (lo + hi);
        let ok = fast_coloop_s0_ok_f64(n, j, m_h, m_q, mid, wl_f, wh_f)
            && (1..=s_cap).all(|s| {
                fast_coloop_case_feasible_f64(n, j, s, m_h, m_q, mid, wl_f, wh_f, true)
                    && fast_coloop_case_feasible_f64(n, j, s, m_h, m_q, mid, wl_f, wh_f, false)
            });
        if ok {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

/// Find and certify the maximal rational radius `k / r_den` for `(n, j, s_cap)` on `[w_lo, w_hi]`.
pub fn certify_max_sound_rpp_entry(
    n: usize,
    j: usize,
    s_cap: usize,
    m_h: usize,
    m_q: usize,
    r_den: i128,
    w_lo: &BigRat,
    w_hi: &BigRat,
) -> SoundRppEntryRat {
    let wl_f = w_lo.to_f64();
    let wh_f = w_hi.to_f64();
    let r_f = solve_rpp_radius_f64(n, j, s_cap, m_h, m_q, wl_f, wh_f);
    let k_start = ((r_f * (r_den as f64)).floor() as i128).max(1);
    let mut k = k_start;
    for _ in 0..32 {
        let r_q = BigRat::from_i128(k, r_den);
        if let Some(e) = build_sound_rpp_entry(n, j, s_cap, m_h, m_q, &r_q, w_lo, w_hi) {
            return e;
        }
        if k <= 1 {
            break;
        }
        k -= 1;
    }
    // Exact binary search fallback on [1, k]
    let mut lo = 1i128;
    let mut hi = k;
    let mut best: Option<SoundRppEntryRat> = None;
    while lo <= hi {
        let mid = lo + (hi - lo) / 2;
        let r_q = BigRat::from_i128(mid, r_den);
        if let Some(e) = build_sound_rpp_entry(n, j, s_cap, m_h, m_q, &r_q, w_lo, w_hi) {
            best = Some(e);
            lo = mid + 1;
        } else {
            hi = mid - 1;
        }
    }
    best.unwrap_or_else(|| {
        panic!(
            "certify_max_sound_rpp_entry failed for n={}, j={}, s_cap={}, W=[{:.4}, {:.4}]",
            n, j, s_cap, wl_f, wh_f
        )
    })
}

pub fn fmt_bigrat_lean_rpp(q: &BigRat) -> String {
    let s = if q.neg { "-" } else { "" };
    if q.den == BigUint::one() {
        format!("({}{} : ℚ)", s, q.num)
    } else {
        format!("({}{} : ℚ) / {}", s, q.num, q.den)
    }
}

pub fn fmt_sound_rpp_entry_lean(e: &SoundRppEntryRat) -> String {
    let fmt_cells = |cells: &[ColoopWfCellRat]| -> String {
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
    };
    let rows_s: Vec<String> = e
        .coloop_rows
        .iter()
        .map(|(ca, cb)| format!("({}, {})", fmt_cells(ca), fmt_cells(cb)))
        .collect();
    format!(
        "⟨{}, {}, {}, {}, {}, ⟨[{}]⟩⟩",
        e.j,
        e.s_max,
        e.m_h,
        e.m_q,
        fmt_bigrat_lean_rpp(&e.r_rad),
        rows_s.join(", ")
    )
}

// ============================================================================
// Fast 30-Tangent Support-Capped `R++` (`QuarticIgnitionBridge.QuarticRppKindIgnition.tang`)
// Exact mirror of `quarticTangentSpecs`, `checkRppS0TangQ`, `checkColoopLambdaTangCellQ`!
// ============================================================================

const QUARTIC_TANGENT_AB: [(i128, i128, i128, i128); 30] = [
    (201, 125, 5441, 2000),
    (3147, 2000, 4003, 1000),
    (657, 400, 3781, 2000),
    (1539, 1000, 12079, 2000),
    (1677, 1000, 2681, 2000),
    (3181, 2000, 6581, 2000),
    (3251, 2000, 1131, 500),
    (389, 250, 9801, 2000),
    (83, 50, 397, 250),
    (3389, 2000, 142, 125),
    (3043, 2000, 937, 125),
    (3423, 2000, 387, 400),
    (1729, 1000, 827, 1000),
    (873, 500, 1419, 2000),
    (3527, 2000, 611, 1000),
    (3561, 2000, 66, 125),
    (3613, 2000, 427, 1000),
    (733, 400, 139, 400),
    (1867, 1000, 267, 1000),
    (1487, 1000, 23643, 2000),
    (581, 400, 19307, 1000),
    (567, 400, 1643, 50),
    (2731, 2000, 1999, 25),
    (2627, 2000, 5609, 25),
    (2523, 2000, 766, 1),
    (2419, 2000, 3464, 1),
    (463, 400, 24561, 1),
    (221, 200, 396019, 1),
    (421, 400, 47669532, 1),
    (407, 400, 99854115480, 1),
];

fn quartic_tangents_rat() -> Vec<(BigRat, BigRat)> {
    QUARTIC_TANGENT_AB
        .iter()
        .map(|&(an, ad, bn, bd)| (BigRat::from_i128(an, ad), BigRat::from_i128(bn, bd)))
        .collect()
}

fn quartic_tangents_f64() -> [(f64, f64); 30] {
    let mut out = [(0.0f64, 0.0f64); 30];
    for i in 0..30 {
        let (an, ad, bn, bd) = QUARTIC_TANGENT_AB[i];
        out[i] = ((an as f64) / (ad as f64), (bn as f64) / (bd as f64));
    }
    out
}

fn check_quad_le_rat(
    r2_4: &BigRat,
    alpha: &BigRat,
    b: &BigRat,
    rho: &BigRat,
    c: &BigRat,
    lo: &BigRat,
    hi: &BigRat,
    rhs_sq: &BigRat,
) -> bool {
    let v_lo = alpha.add(&b.mul(lo)).mul(&rho.sub(&c.mul(lo)));
    let v_hi = alpha.add(&b.mul(hi)).mul(&rho.sub(&c.mul(hi)));
    if r2_4.mul(&v_lo) > *rhs_sq || r2_4.mul(&v_hi) > *rhs_sq {
        return false;
    }
    if !c.is_pos() || !b.is_pos() {
        return true;
    }
    let num = b.mul(rho).sub(&alpha.mul(c));
    let den = BigRat::from_int(2).mul(b).mul(c);
    if lo.mul(&den) < num && num < hi.mul(&den) {
        let s = alpha.mul(c).add(&b.mul(rho));
        r2_4.mul(&s).mul(&s) <= BigRat::from_int(4).mul(b).mul(c).mul(rhs_sq)
    } else {
        true
    }
}

fn check_tang_quad_pair_rat(
    tangs: &[(BigRat, BigRat)],
    has_k0: bool,
    k: usize,
    r: &BigRat,
    rho: &BigRat,
    c: &BigRat,
    lo: &BigRat,
    hi: &BigRat,
    rhs_sq: &BigRat,
) -> bool {
    if *hi < *lo {
        return true;
    }
    let r2_4 = BigRat::from_int(4).mul(&r.mul(r));
    let h_diff = rho.sub(&c.mul(lo));
    let h_max = if !h_diff.is_pos() { BigRat::zero() } else { h_diff };
    if r2_4.mul(&BigRat::from_int((2 * k) as i128)).mul(&h_max) <= *rhs_sq {
        return true;
    }
    if has_k0 && k == 1 {
        return r2_4.mul(&BigRat::from_int(2).mul(&h_max)) <= *rhs_sq;
    }
    let half = BigRat::from_i128(1, 2);
    for (a_t, b_t) in tangs {
        let alpha = if has_k0 {
            BigRat::from_int(2)
                .add(&BigRat::from_int((k - 1) as i128).mul(a_t))
                .sub(&b_t.mul(&half))
        } else {
            BigRat::from_int(k as i128).mul(a_t)
        };
        if check_quad_le_rat(&r2_4, &alpha, b_t, rho, c, lo, hi, rhs_sq) {
            return true;
        }
    }
    false
}

fn check_tang_edge_rat(
    tangs: &[(BigRat, BigRat)],
    has_k0: bool,
    k: usize,
    r: &BigRat,
    w_hi: &BigRat,
    h_up: &BigRat,
    rhs_sq: &BigRat,
) -> bool {
    if k == 0 {
        return true;
    }
    let r2_4 = BigRat::from_int(4).mul(&r.mul(r));
    if r2_4.mul(&BigRat::from_int((2 * k) as i128)).mul(h_up) <= *rhs_sq {
        return true;
    }
    if has_k0 && k == 1 {
        return r2_4.mul(&BigRat::from_int(2)).mul(h_up) <= *rhs_sq;
    }
    let half = BigRat::from_i128(1, 2);
    let w_rem = if *w_hi <= half { BigRat::zero() } else { w_hi.sub(&half) };
    for (a_t, b_t) in tangs {
        let q_up = if has_k0 {
            BigRat::from_int(2)
                .add(&BigRat::from_int((k - 1) as i128).mul(a_t))
                .add(&b_t.mul(&w_rem))
        } else {
            BigRat::from_int(k as i128).mul(a_t).add(&b_t.mul(w_hi))
        };
        if r2_4.mul(&q_up).mul(h_up) <= *rhs_sq {
            return true;
        }
    }
    false
}

pub fn check_rpp_s0_tang_rat(
    tangs: &[(BigRat, BigRat)],
    n: usize,
    j: usize,
    g: &BigRat,
    r: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
) -> bool {
    if g.neg || r.neg || !w_lo.is_pos() || *w_lo > *w_hi {
        return false;
    }
    let half = BigRat::from_i128(1, 2);
    let jp1 = BigRat::from_int((j + 1) as i128);
    let two_n_g = BigRat::from_int((2 * n) as i128).mul(g);
    if two_n_g > jp1 {
        return false;
    }
    let margin = jp1.sub(&two_n_g);
    if !check_tang_edge_rat(tangs, true, n, r, w_hi, &BigRat::from_int(j as i128), &margin.mul(&margin)) {
        return false;
    }
    let c = BigRat::one().div(w_hi);
    for dr in 0..(j + 1).saturating_sub(2) {
        let rho = 2 + dr;
        let rho_r = BigRat::from_int(rho as i128);
        let k_max = (n - 1).min((n + rho).saturating_sub(j + 2));
        for dk in 0..k_max {
            let k = dk + 1;
            if k + j + 2 <= n + rho {
                let wg_min = rat_max(BigRat::zero(), w_lo.sub(&BigRat::from_int((n - k) as i128).mul(&half)));
                let wg_max = rat_min(BigRat::from_int(k as i128).mul(&half), w_hi.clone());
                if wg_max < wg_min {
                    continue;
                }
                let two_k_g = BigRat::from_int((2 * k) as i128).mul(g);
                if two_k_g > rho_r {
                    return false;
                }
                let rhs = rho_r.sub(&two_k_g);
                let rhs_sq = rhs.mul(&rhs);
                if !check_tang_quad_pair_rat(tangs, false, k, r, &rho_r, &c, &wg_min, &rat_min(wg_max.clone(), w_hi.sub(&half)), &rhs_sq) {
                    return false;
                }
                if !check_tang_quad_pair_rat(tangs, true, k, r, &rho_r, &c, &rat_max(wg_min, half.clone()), &wg_max, &rhs_sq) {
                    return false;
                }
            }
        }
    }
    true
}

pub fn check_coloop_lambda_tang_cell_rat(
    tangs: &[(BigRat, BigRat)],
    n: usize,
    j: usize,
    s: usize,
    g: &BigRat,
    r: &BigRat,
    w_hi: &BigRat,
    case_a: bool,
    cell: &ColoopWfCellRat,
) -> bool {
    let half = BigRat::from_i128(1, 2);
    let two = BigRat::from_int(2);
    let k_f = n - s;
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
        rat_max(BigRat::zero(), rat_min(half.clone(), w_hi.sub(wf_lo)))
    } else {
        half.clone()
    };
    let alpha = coloop_alpha_rat(lam, wf_lo, w_hi);
    let hmg = half.sub(g);
    let rhs_col = hmg.mul(&hmg);
    let r2 = r.mul(r);
    let ok_col = if !case_a {
        r2.mul(&two) <= rhs_col && r2.mul(&two).mul(&BigRat::one().add(&half.mul(&alpha))) <= rhs_col
    } else {
        tangs.iter().any(|(a_t, b_t)| {
            let q_cap = rat_min(two.clone(), a_t.add(&b_t.mul(&w_cap)));
            r2.mul(&q_cap) <= rhs_col && r2.mul(&q_cap).mul(&BigRat::one().add(&w_cap.mul(&alpha))) <= rhs_col
        })
    };
    if !ok_col {
        return false;
    }
    let oml = BigRat::one().sub(lam);
    let oml2 = oml.mul(&oml);
    let h_f = BigRat::from_int((j - s) as i128)
        .add(&oml2.mul(&rat_max(BigRat::zero(), BigRat::one().sub(&wf_lo.div(w_hi)))));
    let rho_f_r = BigRat::from_int((j - s + 1) as i128);
    let two_kf_g = BigRat::from_int((2 * k_f) as i128).mul(g);
    if two_kf_g > rho_f_r {
        return false;
    }
    let edge_rhs = rho_f_r.sub(&two_kf_g);
    if !check_tang_edge_rat(tangs, case_a, k_f, r, wf_hi, &h_f, &edge_rhs.mul(&edge_rhs)) {
        return false;
    }
    let c_slope = BigRat::one().sub(&oml2).div(wf_hi).add(&oml2.div(w_hi));
    for dr in 0..(j - s + 1).saturating_sub(2) {
        let rho = 2 + dr;
        let rho_r = BigRat::from_int(rho as i128);
        let k_max = (k_f - 1).min((n + rho).saturating_sub(j + 2));
        for dk in 0..k_max {
            let k = dk + 1;
            if k + j + 2 <= n + rho {
                let wh_min = rat_max(BigRat::zero(), wf_lo.sub(&BigRat::from_int((k_f - k) as i128).mul(&half)));
                let wh_max = rat_min(BigRat::from_int(k as i128).mul(&half), wf_hi.clone());
                if wh_max < wh_min {
                    continue;
                }
                let two_k_g = BigRat::from_int((2 * k) as i128).mul(g);
                if two_k_g > rho_r {
                    return false;
                }
                let rhs = rho_r.sub(&two_k_g);
                let rhs_sq = rhs.mul(&rhs);
                if !case_a {
                    if !check_tang_quad_pair_rat(tangs, false, k, r, &rho_r, &c_slope, &wh_min, &wh_max, &rhs_sq) {
                        return false;
                    }
                } else {
                    if !check_tang_quad_pair_rat(tangs, false, k, r, &rho_r, &c_slope, &wh_min, &rat_min(wh_max.clone(), wf_hi.sub(&half)), &rhs_sq) {
                        return false;
                    }
                    if !check_tang_quad_pair_rat(tangs, true, k, r, &rho_r, &c_slope, &rat_max(wh_min, half.clone()), &wh_max, &rhs_sq) {
                        return false;
                    }
                }
            }
        }
    }
    true
}

fn best_lam_tang_for_cell_rat(
    tangs: &[(BigRat, BigRat)],
    g: &BigRat,
    r: &BigRat,
    w_hi: &BigRat,
    case_a: bool,
    wf_lo: &BigRat,
) -> Option<BigRat> {
    let half = BigRat::from_i128(1, 2);
    let two = BigRat::from_int(2);
    let w_cap = if case_a {
        rat_max(BigRat::zero(), rat_min(half.clone(), w_hi.sub(wf_lo)))
    } else {
        half
    };
    let q_cap = if case_a {
        tangs
            .iter()
            .map(|(a_t, b_t)| rat_min(two.clone(), a_t.add(&b_t.mul(&w_cap))))
            .fold(two.clone(), |acc, x| rat_min(acc, x))
    } else {
        two
    };
    let hmg = BigRat::from_i128(1, 2).sub(g);
    let rhs_col = hmg.mul(&hmg);
    let r2 = r.mul(r);
    if r2.mul(&q_cap) > rhs_col {
        return None;
    }
    if wf_lo.is_zero() {
        let alpha0 = coloop_alpha_rat(&BigRat::zero(), wf_lo, w_hi);
        return if r2.mul(&q_cap).mul(&BigRat::one().add(&w_cap.mul(&alpha0))) <= rhs_col {
            Some(BigRat::zero())
        } else {
            None
        };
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
    let wfl_f = wf_lo.to_f64();
    let whi_f = w_hi.to_f64();
    let rhs_alpha = ((rhs_col.to_f64() / (r2.to_f64() * q_cap.to_f64())) - 1.0) / w_cap.to_f64();
    let mut lo = 0.0f64;
    let mut hi = 1.0f64;
    for _ in 0..35 {
        let mid = 0.5 * (lo + hi);
        if (mid * mid) / wfl_f - ((1.0 - mid) * (1.0 - mid)) / whi_f <= rhs_alpha {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    for &den in &[16i128, 64, 256, 1024, 4096] {
        let k = (lo * den as f64).floor() as i128;
        if k >= 0 {
            let cand = BigRat::from_i128(k.min(den), den);
            if ok_lam(&cand) {
                if den == 4096 || lo - cand.to_f64() <= 0.0005 {
                    return Some(cand);
                }
            }
        }
    }
    Some(BigRat::zero())
}

fn build_coloop_tang_case_cells_rat(
    tangs: &[(BigRat, BigRat)],
    n: usize,
    j: usize,
    s: usize,
    g: &BigRat,
    r: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    case_a: bool,
    max_cells: usize,
) -> Option<Vec<ColoopWfCellRat>> {
    let half = BigRat::from_i128(1, 2);
    let k_f = n - s;
    let s_half = BigRat::from_int(s as i128).mul(&half);
    let wf_min = if case_a {
        rat_max(half.clone(), w_lo.sub(&s_half))
    } else {
        rat_max(BigRat::zero(), w_lo.sub(&s_half))
    };
    let wf_max = if case_a {
        rat_min(BigRat::from_int(k_f as i128).mul(&half), w_hi.clone())
    } else {
        rat_min(BigRat::from_int(k_f as i128).mul(&half), w_hi.sub(&half))
    };
    if wf_max < wf_min {
        return Some(Vec::new());
    }
    let mut cells: Vec<ColoopWfCellRat> = Vec::new();
    let mut cur = wf_min.clone();
    for _ in 0..max_cells {
        let lam = best_lam_tang_for_cell_rat(tangs, g, r, w_hi, case_a, &cur)?;
        let full_cell = ColoopWfCellRat {
            wf_lo: cur.clone(),
            wf_hi: wf_max.clone(),
            lam: lam.clone(),
        };
        if check_coloop_lambda_tang_cell_rat(tangs, n, j, s, g, r, w_hi, case_a, &full_cell) {
            cells.push(full_cell);
            return Some(cells);
        }
        let cur_f = cur.to_f64();
        let max_f = wf_max.to_f64();
        let mut lo_f = cur_f;
        let mut hi_f = max_f;
        let mut best_cell: Option<ColoopWfCellRat> = None;
        if cur.is_zero() {
            for &den in &[
                1_000i128, 10_000, 100_000, 1_000_000, 10_000_000,
                100_000_000, 1_000_000_000, 10_000_000_000, 1_000_000_000_000,
            ] {
                let cand_hi = BigRat::from_i128(1, den);
                if cand_hi > wf_max {
                    continue;
                }
                let c = ColoopWfCellRat { wf_lo: cur.clone(), wf_hi: cand_hi, lam: lam.clone() };
                if check_coloop_lambda_tang_cell_rat(tangs, n, j, s, g, r, w_hi, case_a, &c) {
                    lo_f = c.wf_hi.to_f64();
                    best_cell = Some(c);
                    break;
                }
            }
        } else if cur_f < 1e-2 {
            for &mult in &[4.0f64, 2.0, 1.5, 1.25, 1.1] {
                let target = (cur_f * mult).min(max_f);
                let scale: i128 = if target > 1e-3 { 100_000 } else if target > 1e-5 { 10_000_000 } else { 1_000_000_000 };
                let cand_hi = BigRat::from_i128((target * scale as f64).floor() as i128, scale);
                if cand_hi <= cur || cand_hi > wf_max { continue; }
                let c = ColoopWfCellRat { wf_lo: cur.clone(), wf_hi: cand_hi, lam: lam.clone() };
                if check_coloop_lambda_tang_cell_rat(tangs, n, j, s, g, r, w_hi, case_a, &c) {
                    lo_f = c.wf_hi.to_f64();
                    best_cell = Some(c);
                    break;
                }
            }
        }
        for _ in 0..22 {
            let mid_f = 0.5 * (lo_f + hi_f);
            if mid_f <= cur_f + 1e-13 { break; }
            let span = hi_f - lo_f;
            let scale: i128 = if span > 0.25 { 16 } else if span > 0.06 { 64 } else if span > 0.015 { 256 } else if span > 0.002 { 2048 } else if span > 1e-4 { 100_000 } else if span > 1e-6 { 10_000_000 } else { 1_000_000_000 };
            let cand_hi = BigRat::from_i128((mid_f * scale as f64).floor() as i128, scale);
            if cand_hi <= cur || cand_hi > wf_max { hi_f = mid_f; continue; }
            let c = ColoopWfCellRat { wf_lo: cur.clone(), wf_hi: cand_hi, lam: lam.clone() };
            if check_coloop_lambda_tang_cell_rat(tangs, n, j, s, g, r, w_hi, case_a, &c) {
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

pub fn build_sound_rpp_tang_entry(
    n: usize,
    j: usize,
    s_max: usize,
    r_rad: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
) -> Option<SoundRppEntryRat> {
    let tangs = quartic_tangents_rat();
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let hmg = BigRat::from_i128(1, 2).sub(&g);
    if r_rad.neg || BigRat::from_int(2).mul(&r_rad.mul(r_rad)) > hmg.mul(&hmg) {
        return None;
    }
    if !check_rpp_s0_tang_rat(&tangs, n, j, &g, r_rad, w_lo, w_hi) {
        return None;
    }
    let s_cap = (j - 1).min(s_max);
    let mut rows: Vec<(Vec<ColoopWfCellRat>, Vec<ColoopWfCellRat>)> = Vec::with_capacity(s_cap);
    for s in 1..=s_cap {
        let max_c = if s + 1 == j { 48 } else { 24 };
        let ca = build_coloop_tang_case_cells_rat(&tangs, n, j, s, &g, r_rad, w_lo, w_hi, true, max_c)?;
        let cb = build_coloop_tang_case_cells_rat(&tangs, n, j, s, &g, r_rad, w_lo, w_hi, false, max_c)?;
        rows.push((ca, cb));
    }
    let s_max_stored = if s_cap == j - 1 { n } else { s_cap };
    Some(SoundRppEntryRat {
        j,
        s_max: s_max_stored,
        m_h: 0,
        m_q: 0,
        r_rad: r_rad.clone(),
        coloop_rows: rows,
    })
}

#[inline]
fn check_quad_le_f64(r2_4: f64, alpha: f64, b: f64, rho: f64, c: f64, lo: f64, hi: f64, rhs_sq: f64) -> bool {
    let v_lo = (alpha + b * lo) * (rho - c * lo);
    let v_hi = (alpha + b * hi) * (rho - c * hi);
    if r2_4 * v_lo > rhs_sq * (1.0 + 1e-12) || r2_4 * v_hi > rhs_sq * (1.0 + 1e-12) {
        return false;
    }
    if c <= 0.0 || b <= 0.0 {
        return true;
    }
    let x_star = (b * rho - alpha * c) / (2.0 * b * c);
    if lo < x_star && x_star < hi {
        let s = alpha * c + b * rho;
        r2_4 * s * s <= 4.0 * b * c * rhs_sq * (1.0 + 1e-12)
    } else {
        true
    }
}

#[inline]
fn check_tang_quad_pair_f64(tangs: &[(f64, f64); 30], has_k0: bool, k: usize, r: f64, rho: f64, c: f64, lo: f64, hi: f64, rhs_sq: f64) -> bool {
    if hi < lo { return true; }
    let r2_4 = 4.0 * r * r;
    let h_max = (rho - c * lo).max(0.0);
    if r2_4 * ((2 * k) as f64) * h_max <= rhs_sq * (1.0 + 1e-12) { return true; }
    if has_k0 && k == 1 { return r2_4 * 2.0 * h_max <= rhs_sq * (1.0 + 1e-12); }
    for &(a_t, b_t) in tangs {
        let alpha = if has_k0 { 2.0 + ((k - 1) as f64) * a_t - 0.5 * b_t } else { (k as f64) * a_t };
        if check_quad_le_f64(r2_4, alpha, b_t, rho, c, lo, hi, rhs_sq) { return true; }
    }
    false
}

#[inline]
fn check_tang_edge_f64(tangs: &[(f64, f64); 30], has_k0: bool, k: usize, r: f64, w_hi: f64, h_up: f64, rhs_sq: f64) -> bool {
    if k == 0 { return true; }
    let r2_4 = 4.0 * r * r;
    if r2_4 * ((2 * k) as f64) * h_up <= rhs_sq * (1.0 + 1e-12) { return true; }
    if has_k0 && k == 1 { return r2_4 * 2.0 * h_up <= rhs_sq * (1.0 + 1e-12); }
    let w_rem = (w_hi - 0.5).max(0.0);
    for &(a_t, b_t) in tangs {
        let q_up = if has_k0 { 2.0 + ((k - 1) as f64) * a_t + b_t * w_rem } else { (k as f64) * a_t + b_t * w_hi };
        if r2_4 * q_up * h_up <= rhs_sq * (1.0 + 1e-12) { return true; }
    }
    false
}

fn fast_coloop_s0_tang_ok_f64(tangs: &[(f64, f64); 30], n: usize, j: usize, r: f64, w_lo: f64, w_hi: f64) -> bool {
    let g = 1.0 / ((n + 1) as f64);
    let m_full = (j + 1) as f64 - 2.0 * (n as f64) * g;
    if m_full < 0.0 || !check_tang_edge_f64(tangs, true, n, r, w_hi, j as f64, m_full * m_full) {
        return false;
    }
    let c = 1.0 / w_hi;
    for dr in 0..(j + 1).saturating_sub(2) {
        let rho = 2 + dr;
        let k_max = (n - 1).min((n + rho).saturating_sub(j + 2));
        for dk in 0..k_max {
            let k = dk + 1;
            if k + j + 2 <= n + rho {
                let wg_min = (w_lo - ((n - k) as f64) * 0.5).max(0.0);
                let wg_max = ((k as f64) * 0.5).min(w_hi);
                if wg_max < wg_min { continue; }
                let rhs = (rho as f64) - 2.0 * (k as f64) * g;
                if rhs < 0.0 { return false; }
                let rhs_sq = rhs * rhs;
                if !check_tang_quad_pair_f64(tangs, false, k, r, rho as f64, c, wg_min, wg_max.min(w_hi - 0.5), rhs_sq) {
                    return false;
                }
                if !check_tang_quad_pair_f64(tangs, true, k, r, rho as f64, c, wg_min.max(0.5), wg_max, rhs_sq) {
                    return false;
                }
            }
        }
    }
    true
}

fn fast_coloop_tang_case_feasible_f64(
    tangs: &[(f64, f64); 30],
    n: usize,
    j: usize,
    s: usize,
    r: f64,
    w_lo: f64,
    w_hi: f64,
    case_a: bool,
) -> bool {
    let g = 1.0 / ((n + 1) as f64);
    let k_f = n - s;
    let rho_f = j - s + 1;
    let wf_min = if case_a { 0.5f64.max(w_lo - (s as f64) * 0.5) } else { 0.0f64.max(w_lo - (s as f64) * 0.5) };
    let wf_max = if case_a { ((k_f as f64) * 0.5).min(w_hi) } else { ((k_f as f64) * 0.5).min(w_hi - 0.5) };
    if wf_max < wf_min { return true; }
    let rhs_col = (0.5 - g) * (0.5 - g);
    let edge_rhs = (rho_f as f64) - 2.0 * (k_f as f64) * g;
    if edge_rhs < 0.0 { return false; }
    let r2 = r * r;
    let mut pts: Vec<f64> = Vec::with_capacity(48);
    if wf_min == 0.0 {
        pts.push(0.0);
        for &e in &[
            1e-9f64, 1e-8, 3e-8, 1e-7, 3e-7, 1e-6, 3e-6, 1e-5, 2e-5, 3.5e-5, 6e-5,
            1e-4, 1.5e-4, 2.2e-4, 3.5e-4, 6e-4, 1e-3, 2e-3, 5e-3, 1e-2, 2e-2,
        ] {
            if e < wf_max { pts.push(e); }
        }
    }
    for t in 0..=24 {
        pts.push(wf_min + (wf_max - wf_min) * (t as f64) / 24.0);
    }
    for &wf in &pts {
        let w_cap = if case_a { (w_hi - wf).clamp(0.0, 0.5) } else { 0.5 };
        let q_cap = if case_a {
            tangs.iter().map(|&(a_t, b_t)| (a_t + b_t * w_cap).min(2.0)).fold(2.0f64, f64::min)
        } else {
            2.0
        };
        if r2 * q_cap > rhs_col { return false; }
        let lam = if wf == 0.0 {
            if r2 * q_cap * (1.0 - w_cap / w_hi) > rhs_col { return false; }
            0.0
        } else if w_cap == 0.0 {
            1.0
        } else {
            let rhs_a = ((rhs_col / (r2 * q_cap)) - 1.0) / w_cap;
            if 1.0 / wf <= rhs_a { 1.0 } else if -1.0 / w_hi > rhs_a { return false; } else {
                let mut lo = 0.0f64;
                let mut hi = 1.0f64;
                for _ in 0..24 {
                    let mid = 0.5 * (lo + hi);
                    if (mid * mid) / wf - ((1.0 - mid) * (1.0 - mid)) / w_hi <= rhs_a { lo = mid; } else { hi = mid; }
                }
                lo
            }
        };
        let oml2 = (1.0 - lam) * (1.0 - lam);
        let h_f = ((j - s) as f64) + oml2 * (1.0 - wf / w_hi).max(0.0);
        if !check_tang_edge_f64(tangs, case_a, k_f, r, wf, h_f, edge_rhs * edge_rhs) {
            return false;
        }
        if j - s >= 2 && wf > 0.0 {
            let c_slope = (1.0 - oml2) / wf + oml2 / w_hi;
            for dr in 0..(j - s + 1).saturating_sub(2) {
                let rho = 2 + dr;
                let k_max = (k_f - 1).min((n + rho).saturating_sub(j + 2));
                for dk in 0..k_max {
                    let k = dk + 1;
                    if k + j + 2 <= n + rho {
                        let wh_min = (wf - ((k_f - k) as f64) * 0.5).max(0.0);
                        let wh_max = ((k as f64) * 0.5).min(wf);
                        if wh_max < wh_min { continue; }
                        let rhs = (rho as f64) - 2.0 * (k as f64) * g;
                        if rhs < 0.0 { return false; }
                        let rhs_sq = rhs * rhs;
                        if !case_a {
                            if !check_tang_quad_pair_f64(tangs, false, k, r, rho as f64, c_slope, wh_min, wh_max, rhs_sq) {
                                return false;
                            }
                        } else {
                            if !check_tang_quad_pair_f64(tangs, false, k, r, rho as f64, c_slope, wh_min, wh_max.min(wf - 0.5), rhs_sq) {
                                return false;
                            }
                            if !check_tang_quad_pair_f64(tangs, true, k, r, rho as f64, c_slope, wh_min.max(0.5), wh_max, rhs_sq) {
                                return false;
                            }
                        }
                    }
                }
            }
        }
    }
    true
}

pub fn solve_rpp_tang_radius_f64(n: usize, j: usize, s_cap: usize, wl_f: f64, wh_f: f64) -> f64 {
    let tangs = quartic_tangents_f64();
    let g_f = 1.0 / ((n + 1) as f64);
    let r_lim = (0.5 - g_f) / 2.0f64.sqrt();
    let mut lo = 0.0f64;
    let mut hi = r_lim;
    for _ in 0..26 {
        let mid = 0.5 * (lo + hi);
        let ok = fast_coloop_s0_tang_ok_f64(&tangs, n, j, mid, wl_f, wh_f)
            && (1..=s_cap).all(|s| {
                fast_coloop_tang_case_feasible_f64(&tangs, n, j, s, mid, wl_f, wh_f, true)
                    && fast_coloop_tang_case_feasible_f64(&tangs, n, j, s, mid, wl_f, wh_f, false)
            });
        if ok { lo = mid; } else { hi = mid; }
    }
    lo
}

pub fn certify_max_sound_rpp_tang_entry(
    n: usize,
    j: usize,
    s_cap: usize,
    r_den: i128,
    w_lo: &BigRat,
    w_hi: &BigRat,
) -> SoundRppEntryRat {
    let wl_f = w_lo.to_f64();
    let wh_f = w_hi.to_f64();
    let r_f = solve_rpp_tang_radius_f64(n, j, s_cap, wl_f, wh_f);
    let k_start = ((r_f * (r_den as f64)).floor() as i128).max(1);
    let mut k = k_start;
    for _ in 0..32 {
        let r_q = BigRat::from_i128(k, r_den);
        if let Some(e) = build_sound_rpp_tang_entry(n, j, s_cap, &r_q, w_lo, w_hi) {
            return e;
        }
        if k <= 1 { break; }
        k -= 1;
    }
    let mut lo = 1i128;
    let mut hi = k;
    let mut best: Option<SoundRppEntryRat> = None;
    while lo <= hi {
        let mid = lo + (hi - lo) / 2;
        let r_q = BigRat::from_i128(mid, r_den);
        if let Some(e) = build_sound_rpp_tang_entry(n, j, s_cap, &r_q, w_lo, w_hi) {
            best = Some(e);
            lo = mid + 1;
        } else {
            hi = mid - 1;
        }
    }
    best.unwrap_or_else(|| {
        panic!("certify_max_sound_rpp_tang_entry failed for n={}, j={}, s_cap={}, W=[{:.4}, {:.4}]", n, j, s_cap, wl_f, wh_f)
    })
}

pub fn fmt_sound_rpp_tang_entry_lean(e: &SoundRppEntryRat) -> String {
    let fmt_cells = |cells: &[ColoopWfCellRat]| -> String {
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
    };
    let rows_s: Vec<String> = e
        .coloop_rows
        .iter()
        .map(|(ca, cb)| format!("({}, {})", fmt_cells(ca), fmt_cells(cb)))
        .collect();
    format!(
        "⟨.tang, {}, {}, {}, ⟨[{}]⟩⟩",
        e.j,
        e.s_max,
        fmt_bigrat_lean_rpp(&e.r_rad),
        rows_s.join(", ")
    )
}
"""


# ==============================================================================
# 5. Rust 100%-Sound `QuarticFlagDispatchExt` Solver & Lean Emitter
# ==============================================================================


def build_staged_sound_patch(
    genum_by_n: Dict[int, List[Tuple[int, int, int]]],
    cone_v3_by_n: Dict[int, List[Tuple[int, int, int]]],
    calc_by_n: Dict[int, List[Tuple[str, bool, int, int, int, int, int, int, str]]],
    bundle_by_n: Dict[int, Tuple[int, List[int]]],
    cushion_by_n: Dict[int, float],
    m_h: int,
    m_q: int,
    m_th2: int,
    r_den: int,
) -> str:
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

    bundle_arms = []
    for n, (d_val, primes) in sorted(bundle_by_n.items()):
        p_s = ", ".join(str(p) for p in primes)
        bundle_arms.append(f"        {n} => ({d_val}u128, vec![{p_s}]),")
    bundle_match_rs = "\n".join(bundle_arms)

    cushion_arms = "\n".join(f"        {n} => {c}," for n, c in sorted(cushion_by_n.items()))
    rhi_arms = "\n".join(f"        {n} => {R_HI_BY_N[n]}," for n in sorted(R_HI_BY_N.keys()))

    return f"""
// ==============================================================================
// 100%-Sound `QuarticFlagDispatchExt` Pure-Kernel Solver & Emitter (`k = 16, 17`)
// ==============================================================================

fn sound_genum_entries(n: usize) -> Vec<(usize, usize, usize)> {{
    match n {{
{genum_match_rs}
        _ => Vec::new(),
    }}
}}

fn sound_cone_v3_entries(n: usize) -> Vec<(usize, usize, usize)> {{
    match n {{
{cone_match_rs}
        _ => Vec::new(),
    }}
}}

fn sound_calc_table(n: usize) -> Vec<(&'static str, bool, u64, u64, u64, u64, u64, u64, &'static str)> {{
    match n {{
{calc_match_rs}
        _ => panic!("sound_calc_table: unsupported n={{}}", n),
    }}
}}

fn sound_audited_bundle(n: usize) -> (u128, Vec<u64>) {{
    match n {{
{bundle_match_rs}
        _ => panic!("sound_audited_bundle: unsupported n={{}}", n),
    }}
}}

fn sound_cushion_for_n(n: usize) -> f64 {{
    match n {{
{cushion_arms}
        _ => 0.04,
    }}
}}

fn sound_r_hi_for_n(n: usize) -> usize {{
    match n {{
{rhi_arms}
        _ => panic!("sound_r_hi_for_n: unsupported n={{}}", n),
    }}
}}

fn sound_subset_dmax_table(n: usize) -> Vec<u64> {{
    match n {{
        15 | 16 => vec![1, 1, 2, 4, 9, 36, 180],
        _ => panic!("sound_subset_dmax_table: unsupported n={{}}", n),
    }}
}}

fn sound_max_odd_le(x: usize) -> usize {{
    if x % 2 == 1 {{ x }} else {{ x - 1 }}
}}

/// Exact `capW17Sound_{{n}} r a` matching Lean bit-for-bit:
/// `min (oddHadamardCap r a) (min (scCapConeV3_{{n}}Full r a) (capFromList genumCaps{{n}}_deg2 scCapConeV3_{{n}}Full r a))`
fn sound_cap_val(
    n: usize,
    r: usize,
    a: usize,
    cone_map: &BTreeMap<(usize, usize), u64>,
    gmap: &BTreeMap<(usize, usize), u64>,
) -> u64 {{
    if r == 0 {{
        return 0;
    }}
    let sc_full: u64 = if r <= 9 {{
        *cone_map.get(&(r, a)).unwrap_or(&0)
    }} else if r + 1 <= a && a <= n {{
        (a as u64).pow(r as u32)
    }} else {{
        0
    }};
    let from_list = match gmap.get(&(r, a)) {{
        Some(&mg) => mg,
        None => sc_full,
    }};
    let odd_cap = (sound_max_odd_le(a) as u64).pow(r as u32);
    odd_cap.min(sc_full.min(from_list))
}}

#[inline]
fn eta_mode_rat(j: usize, use_vor2d: bool) -> BigRat {{
    if use_vor2d {{
        BigRat::from_i128(16, 27).pow((j / 2) as u32)
    }} else {{
        BigRat::one()
    }}
}}

#[inline]
fn eta_mode_f64(j: usize, use_vor2d: bool) -> f64 {{
    if use_vor2d {{
        (16.0f64 / 27.0f64).powi((j / 2) as i32)
    }} else {{
        1.0
    }}
}}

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

/// Exact `th2QuarticW M j W_hi Fj (mode.etaSq j)`.
fn th2_quartic_w_mode_rat(m_grid: usize, j: usize, w_hi: &BigRat, f_j: &BigRat, use_vor2d: bool) -> BigRat {{
    q_prod_cap_w_quartic_rat(m_grid, w_hi, j)
        .mul(&f_j.div(&BigRat::from_int(j as i128)).pow(j as u32))
        .div(&eta_mode_rat(j, use_vor2d))
}}

#[inline]
fn th2_quartic_w_mode_f64(m_grid: usize, j: usize, wh_f: f64, f_j: f64, use_vor2d: bool) -> f64 {{
    let qpc = if j == 0 {{
        1.0
    }} else if j == 1 {{
        2.0
    }} else {{
        let w_avg = ((wh_f - 0.5) / ((j - 1) as f64)).clamp(0.0, 0.5);
        2.0 * crate::rpp_w::q_quartic_of_w_up_f64(m_grid, w_avg).powi((j - 1) as i32)
    }};
    qpc * (f_j / (j as f64)).powi(j as i32) / eta_mode_f64(j, use_vor2d)
}}

#[inline]
fn stage0_f_exact_rat(n: usize, j: usize) -> BigRat {{
    BigRat::from_i128(20, 27).mul(&q_to_big(flag_fdelta_q_with(n, j, 0, 1)))
}}

#[inline]
fn stage0_f_f64(n: usize, j: usize) -> f64 {{
    let g = 1.0 / ((n + 1 - j) as f64) - 1.0 / ((n + 1) as f64);
    (20.0 / 27.0) * 4.0 * g * g
}}

#[inline]
fn check_t3w_fj_closed_rat(n: usize, k: usize, f_j: &BigRat) -> bool {{
    if f_j.neg || k > n {{
        return false;
    }}
    let gap = BigRat::from_i128(1, (k + 1) as i128).sub(&BigRat::from_i128(1, (n + 1) as i128));
    *f_j <= BigRat::from_int(2).mul(&gap.mul(&gap))
}}

#[inline]
fn check_t3w_fj_closed_f64(n: usize, k: usize, f_j: f64) -> bool {{
    let gap = 1.0 / ((k + 1) as f64) - 1.0 / ((n + 1) as f64);
    f_j <= 2.0 * gap * gap - 1e-12
}}

fn check_stage2_rho_t3w_mode_rat(
    n: usize,
    k: usize,
    j: usize,
    m_th2: usize,
    d_cap: u64,
    w_hi: &BigRat,
    f_j: &BigRat,
    use_vor2d: bool,
) -> bool {{
    if !(1 <= j && 2 <= k && k < n && d_cap >= 1 && m_th2 > 0 && !f_j.neg && w_hi.is_pos()) {{
        return false;
    }}
    let th2 = th2_quartic_w_mode_rat(m_th2, j, w_hi, f_j, use_vor2d);
    if th2.neg {{
        return false;
    }}
    let dc = BigRat::from_int(d_cap as i128);
    let half = BigRat::from_i128(1, 2);
    let w_raw = dc.mul(&dc).mul(&th2).mul(w_hi);
    let w_cap = if w_raw <= half {{ w_raw }} else {{ half }};
    let q_c = crate::rpp_w::q_quartic_of_w_up_rat(m_th2, &w_cap);
    let gap = BigRat::from_i128(1, (k + 1) as i128).sub(&BigRat::from_i128(1, (n + 1) as i128));
    q_c.mul(f_j) <= BigRat::from_int(4).mul(&gap.mul(&gap))
}}

// --- Compact Rational Rounding & Exact Stage-2 Lagrange Machinery ---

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
struct Stage2DmaxRat {{
    lag_bound: BigRat,
    is_sharp: bool,
    split_certs: Vec<Stage2LagrangeSplitCertRat>,
    lam_hi: BigRat,
    u_cert: (u32, u32, BigRat),
}}

#[derive(Clone, Debug)]
struct Stage2PddRat {{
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
struct Stage2RhoT3wPddRat {{
    g_p: u64,
    m_c: u32,
    k_c: u32,
    c_c: u64,
    d_c: u64,
}}

#[derive(Clone, Debug)]
struct Stage2PddBucketRat {{
    d_lo: u64,
    d_hi: u64,
    b_lower: BigRat,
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
struct Stage2PddLadderRat {{
    g_top: u64,
    top_pdd: Option<(u32, u32, u64, u64)>,
    buckets: Vec<Stage2PddBucketRat>,
}}

fn check_stage2_wcompl_mode_rat(
    n: usize,
    k: usize,
    j: usize,
    m_th2: usize,
    d_cap: u64,
    w_lo: &BigRat,
    w_hi: &BigRat,
    f_j: &BigRat,
    use_vor2d: bool,
) -> bool {{
    if !(1 <= j && 2 <= k && k <= n && d_cap >= 1 && m_th2 > 0 && w_lo.is_pos() && !f_j.neg) {{
        return false;
    }}
    let th2 = th2_quartic_w_mode_rat(m_th2, j, w_hi, f_j, use_vor2d);
    if th2.neg {{
        return false;
    }}
    let dc = BigRat::from_int(d_cap as i128);
    let rho_hi = dc.mul(&dc).mul(&th2);
    let lhs = BigRat::from_i128((n - k) as i128, 2);
    let rhs = BigRat::one().sub(&rho_hi).mul(w_lo);
    lhs < rhs
}}

#[derive(Clone, Debug)]
enum SoundS2WitnessRat {{
    Dmax(usize, Stage2DmaxRat),
    Pdd(usize, Stage2PddRat),
    RhoT3wDmax(usize),
    RhoT3wPdd(usize, Stage2RhoT3wPddRat),
    WComplDmax(usize),
    WComplPdd(usize, Stage2RhoT3wPddRat),
    PddLadder(usize, Stage2PddLadderRat),
}}

#[derive(Clone, Debug)]
struct SoundLevelAdvRat {{
    j_idx: usize,
    rpp_idx: usize,
    s2_certs: Vec<(usize, SoundS2WitnessRat)>,
}}

#[derive(Clone, Debug)]
struct SoundStageRowRat {{
    b_stage: BigRat,
    r: usize,
    m: usize,
    d_cell: u64,
    x: BigRat,
    fs: Vec<BigRat>,
    fs_nat: Vec<u64>,
    ps_nat: Vec<BigUint>,
    b_prime: BigRat,
    cert: (u32, u32, BigRat),
}}

#[derive(Clone, Debug)]
struct SoundStageStepRat {{
    next: SoundStageRowRat,
    advances: Vec<SoundLevelAdvRat>,
}}

#[derive(Clone, Debug)]
struct SoundLadderRoundRat {{
    b_mid: BigRat,
    steps: Vec<SoundStageStepRat>,
}}

#[derive(Clone, Debug)]
struct SoundCellChainRat {{
    use_vor2d: bool,
    r: usize,
    a: usize,
    d_cell: u64,
    s_max: usize,
    hw_idx: usize,
    init_stage: SoundStageRowRat,
    rounds: Vec<SoundLadderRoundRat>,
    steps: Vec<SoundStageStepRat>,
}}

#[derive(Clone, Debug)]
struct SoundIntervalCertRat {{
    w_lo: Q128,
    w_hi: Q128,
    b_scen: BigRat,
    hw_table: Vec<SchurWTwoSidedEntry>,
    rpp_table: Vec<crate::rpp_w::SoundRppEntryRat>,
    cells: Vec<SoundCellChainRat>,
    overflow_cell: SoundCellChainRat,
}}

#[derive(Clone, Debug)]
struct SoundGlobalRoundRat {{
    b_scen: BigRat,
    b_round: BigRat,
    intervals: Vec<SoundIntervalCertRat>,
}}

fn count_splits_in_step(st: &SoundStageStepRat) -> usize {{
    st.advances.iter().map(|adv| {{
        adv.s2_certs.iter().map(|(_, w)| match w {{
            SoundS2WitnessRat::Dmax(_, dm) => dm.split_certs.len(),
            SoundS2WitnessRat::Pdd(_, pd) => pd.split_certs.len(),
            SoundS2WitnessRat::PddLadder(_, lad) => lad.buckets.iter().map(|b| b.split_certs.len()).sum(),
            _ => 0,
        }}).sum::<usize>()
    }}).sum()
}}

fn count_splits_in_cell(c: &SoundCellChainRat) -> usize {{
    let rs: usize = c.rounds.iter().flat_map(|rd| rd.steps.iter()).map(count_splits_in_step).sum();
    let ss: usize = c.steps.iter().map(count_splits_in_step).sum();
    rs + ss
}}

fn count_steps_in_cell(c: &SoundCellChainRat) -> usize {{
    let rs: usize = c.rounds.iter().map(|rd| rd.steps.len()).sum();
    rs + c.steps.len()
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

fn compact_rat_ceil_digits(x: &BigRat, sig_digits: i32) -> BigRat {{
    assert!(x.is_pos());
    let xf = x.to_f64();
    if xf.is_finite() && xf > 1e-250 && xf < 1e250 {{
        let exp10 = xf.log10().floor() as i32;
        let target_dec = (sig_digits - 1) - exp10;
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

fn compact_rat_ceil(x: &BigRat) -> BigRat {{
    compact_rat_ceil_digits(x, 5)
}}

fn check_lagrange_min_cert_rat(c: &LagrangeMinCertRat) -> bool {{
    if c.mu.neg || c.k_exp == 0 || !c.bound.is_pos() || !c.t_l.is_pos() || c.t_l > c.t_r || c.t_r > BigRat::one() {{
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
    if n < 8 || c.mu.neg || c.k_exp == 0 || !c.bound.is_pos() || !c.t_l.is_pos() || c.t_l > c.t_r || c.t_r > BigRat::one() {{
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
        if v <= 8.0 {{ lo = mid; }} else {{ hi = mid; }}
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
        if v <= 8.0 {{ lo = mid; }} else {{ hi = mid; }}
    }}
    let t = 0.5 * (lo + hi);
    8.0 * t.ln() - (n as f64) * (1.0 + t).ln() - mu * t.powi(8) / (1.0 + t)
}}

struct Stage2MuGrid {{
    mus: Vec<f64>,
    lmi: Vec<f64>,
    lmo: Vec<f64>,
}}

impl Stage2MuGrid {{
    fn new(n: usize) -> Self {{
        let mut mus = Vec::with_capacity(560);
        mus.push(0.0);
        let mut m = 1e-4f64;
        while m <= 1e45 {{
            mus.push(m);
            m *= 1.25;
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
        let eval_i = |i: usize| -> f64 {{
            let mu = self.mus[i];
            let end_c = (mu * c_lo + b_lo).max(mu * c_hi + b_hi);
            end_c + rcf * self.lmi[i] + kmrf * self.lmo[i]
        }};
        let mut best_v = eval_i(0);
        let mut best_mu = 0.0f64;
        let mut lo = 1usize;
        let mut hi = self.mus.len() - 1;
        while hi - lo > 4 {{
            let m1 = lo + (hi - lo) / 3;
            let m2 = hi - (hi - lo) / 3;
            if eval_i(m1) < eval_i(m2) {{
                hi = m2;
            }} else {{
                lo = m1;
            }}
        }}
        for i in lo..=hi {{
            let v = eval_i(i);
            if v < best_v {{
                best_v = v;
                best_mu = self.mus[i];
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
        let eval_e = |i: usize| -> f64 {{
            let mu = self.mus[i];
            let end_e = (mu * c_lo + b_lo).max(mu * c_hi + b_hi);
            let lmi = self.lmi[i];
            let lmo = self.lmo[i];
            if is_sharp {{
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
            }}
        }};
        let mut best_v = eval_e(0);
        let mut best_mu = 0.0f64;
        let mut lo = 1usize;
        let mut hi = self.mus.len() - 1;
        while hi - lo > 4 {{
            let m1 = lo + (hi - lo) / 3;
            let m2 = hi - (hi - lo) / 3;
            if eval_e(m1) < eval_e(m2) {{
                hi = m2;
            }} else {{
                lo = m1;
            }}
        }}
        for i in lo..=hi {{
            let v = eval_e(i);
            if v < best_v {{
                best_v = v;
                best_mu = self.mus[i];
            }}
        }}
        (best_mu, best_v)
    }}
}}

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
    let scale: i128 = if mu_f >= 100.0 {{ 1 }} else if mu_f >= 10.0 {{ 10 }} else if mu_f >= 1.0 {{ 100 }} else {{ 1000 }};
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
            if v <= 8.0 {{ lo = mid; }} else {{ hi = mid; }}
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
        if tr > BigRat::one() {{ tr = BigRat::one(); }}
        while tr < BigRat::one() && mu.mul(&hi_quartic_q_rat(&tr)) < eight {{
            kr += 1;
            tr = BigRat::from_big(false, BigUint::from_u64(kr), den_bu.clone());
            if tr > BigRat::one() {{ tr = BigRat::one(); }}
        }}
        (tl, tr)
    }};
    let arg = mu.mul(&rpp_w_quartic_tq_rat(&t_l));
    let k_exp = ((arg.to_f64() * 1.25).ceil() as u32).max(1);
    let tay = taylor_exp_lo_rat(k_exp, &arg);
    let raw = t_r.pow(8).div(&tay);
    let bound = compact_rat_ceil(&raw);
    let c = LagrangeMinCertRat {{ mu: mu.clone(), t_l, t_r, k_exp, bound }};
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
        if v <= 8.0 {{ lo = mid; }} else {{ hi = mid; }}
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
    if tr > BigRat::one() {{ tr = BigRat::one(); }}
    while tr < BigRat::one() && nm8.mul(&tr).add(&mu.mul(&h_out_quartic_q_rat(&tr))) < eight {{
        kr += 1;
        tr = BigRat::from_big(false, BigUint::from_u64(kr), den_bu.clone());
        if tr > BigRat::one() {{ tr = BigRat::one(); }}
    }}
    let arg = mu.mul(&rpp_w_quartic_tq_rat(&tl));
    let k_exp = if arg.is_zero() {{ 1 }} else {{ ((arg.to_f64() * 1.25).ceil() as u32).max(1) }};
    let tay = taylor_exp_lo_rat(k_exp, &arg);
    let raw = tr.pow(8).div(&BigRat::one().add(&tl).pow(n as u32).mul(&tay));
    let bound = compact_rat_ceil(&raw);
    let c = LagrangeMoutCertRat {{ mu: mu.clone(), t_l: tl, t_r: tr, k_exp, bound }};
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
        if let Some(v) = self.min_c.get(mu) {{ return v.clone(); }}
        let v = build_lagrange_min_cert_rat(mu);
        self.min_c.insert(mu.clone(), v.clone());
        v
    }}
    fn get_mout(&mut self, n: usize, mu: &BigRat) -> LagrangeMoutCertRat {{
        if let Some(v) = self.mout_c.get(mu) {{ return v.clone(); }}
        let v = build_lagrange_mout_cert_rat(n, mu);
        self.mout_c.insert(mu.clone(), v.clone());
        v
    }}
    fn get_end_e(&mut self, e: usize, mu: &BigRat, is_sharp: bool, w_lo: &BigRat, w_hi: &BigRat) -> ExpEndpointCertRat {{
        let key = (e, mu.clone(), is_sharp);
        if let Some(v) = self.end_e.get(&key) {{ return v.clone(); }}
        let beta_e = if is_sharp {{ BigRat::from_i128(1, 2) }} else {{ BigRat::zero() }};
        let v = build_exp_endpoint_cert_rat(e, mu, &BigRat::one(), &beta_e, w_lo, w_hi);
        self.end_e.insert(key, v.clone());
        v
    }}
    fn get_end_c(&mut self, k: usize, mu: &BigRat, rho_hi: &BigRat, w_lo: &BigRat, w_hi: &BigRat) -> ExpEndpointCertRat {{
        let key = (k, mu.clone(), rho_hi.clone());
        if let Some(v) = self.end_c.get(&key) {{ return v.clone(); }}
        let v = build_exp_endpoint_cert_rat(k, mu, rho_hi, &BigRat::zero(), w_lo, w_hi);
        self.end_c.insert(key, v.clone());
        v
    }}
}}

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
                end_e.bound.mul(&min_e.bound.pow((r_e - 1) as u32)).mul(&mout_e.bound.pow((e - r_e) as u32))
            }} else {{
                BigRat::zero()
            }};
            let b_out = if r_e <= e - 1 {{
                BigRat::from_i128(1, 2).pow(n as u32).mul(&end_e.bound)
                    .mul(&min_e.bound.pow(r_e as u32))
                    .mul(&mout_e.bound.pow((e - 1 - r_e) as u32))
            }} else {{
                BigRat::zero()
            }};
            if b_in >= b_out {{ b_in }} else {{ b_out }}
        }} else {{
            end_e.bound.mul(&min_e.bound.pow(r_e as u32)).mul(&mout_e.bound.pow((e - r_e) as u32))
        }};
        let prod = c_part.mul(&e_part);
        if prod > max_prod {{
            max_prod = prod;
        }}
        certs.push(Stage2LagrangeSplitCertRat {{ min_c, mout_c, end_c, min_e, mout_e, end_e }});
    }}
    let lag_bound = compact_rat_ceil(&max_prod);
    (lag_bound, certs)
}}

fn build_rat_log_cert_fast(x_u: &BigRat, b_tgt: &BigRat) -> Option<(BigRat, (u32, u32, BigRat))> {{
    let (b1, c1) = build_rat_log_cert_big(1, x_u, 10, 128);
    if b1 <= *b_tgt {{ return Some((b1, c1)); }}
    let (b2, c2) = build_rat_log_cert_big(1, x_u, 22, 2048);
    if b2 <= *b_tgt {{ return Some((b2, c2)); }}
    None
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
            let Some(c_c) = tgt.num.mul_u64(d_c).div_rem(&tgt.den).0.to_u64() else {{ continue; }};
            let lhs = eh_num_m.mul(&BigUint::from_u64(d_c).pow(k_c));
            let rhs = rhs_base.mul(&BigUint::from_u64(c_c + d_c).pow(k_c));
            if lhs < rhs {{
                return Some((m_c, k_c, c_c, d_c));
            }}
        }}
    }}
    None
}}

fn try_build_dmax_mode(
    cache: &mut LagrangeCertCache,
    mu_grid: &Stage2MuGrid,
    n: usize,
    j: usize,
    k: usize,
    r: usize,
    d_max: u64,
    m_th2: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    f_j: &BigRat,
    lam_hi: &BigRat,
    b_lower: &BigRat,
    use_vor2d: bool,
) -> Option<Stage2DmaxRat> {{
    let th2 = th2_quartic_w_mode_rat(m_th2, j, w_hi, f_j, use_vor2d);
    let dm = BigRat::from_int(d_max as i128);
    let rho_hi = dm.mul(&dm).mul(&th2);
    let sharp_thresh = BigRat::one().div(&BigRat::from_int(2).mul(w_hi));
    let is_sharp = rho_hi < sharp_thresh;
    let log_lag_f = stage2_lagrange_log_bound_grid(mu_grid, n, k, r, w_lo.to_f64(), w_hi.to_f64(), rho_hi.to_f64(), is_sharp);
    if 0.5 * (log_lag_f + (n as f64) * lam_hi.log_abs_f64()) >= b_lower.to_f64() - 0.015 {{
        return None;
    }}
    let (lag_bound, split_certs) = build_stage2_lagrange_splits_rat(cache, mu_grid, n, k, r, w_lo, w_hi, &rho_hi, is_sharp);
    let x_u = lag_bound.mul(&lam_hi.pow(n as u32));
    if 0.5 * x_u.log_abs_f64() >= b_lower.to_f64() {{
        return None;
    }}
    let (_, u_cert) = build_rat_log_cert_fast(&x_u, b_lower)?;
    Some(Stage2DmaxRat {{ lag_bound, is_sharp, split_certs, lam_hi: lam_hi.clone(), u_cert }})
}}

fn try_build_rho_t3w_pdd_mode(
    n: usize,
    j: usize,
    k: usize,
    m_th2: usize,
    w_hi: &BigRat,
    f_j: &BigRat,
    b0_rat: &BigRat,
    n_q: &BigUint,
    facs: &[(u64, u32)],
    use_vor2d: bool,
) -> Option<Stage2RhoT3wPddRat> {{
    let n_eff = n_q.mul(&pdd_bonus_list(facs, k as u32));
    let log_neff = n_eff.log_f64();
    let g_min_f = ((b0_rat.to_f64() + 0.04 - log_neff) / ((k - 1) as f64)).exp();
    if !g_min_f.is_finite() || g_min_f > 1e15 {{
        return None;
    }}
    let g_p_base = (g_min_f.ceil() as u64).max(2);
    for bump in 0..=4u64 {{
        let g_p = g_p_base + bump;
        if !check_stage2_rho_t3w_mode_rat(n, k, j, m_th2, g_p - 1, w_hi, f_j, use_vor2d) {{
            return None;
        }}
        if let Some((mc, kc, cc, dc)) = build_pdd_log_cert_big(b0_rat, &n_eff, k, g_p) {{
            return Some(Stage2RhoT3wPddRat {{ g_p, m_c: mc, k_c: kc, c_c: cc, d_c: dc }});
        }}
    }}
    None
}}

fn try_build_wcompl_pdd_mode(
    n: usize,
    j: usize,
    k: usize,
    m_th2: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    f_j: &BigRat,
    b0_rat: &BigRat,
    n_q: &BigUint,
    facs: &[(u64, u32)],
    use_vor2d: bool,
) -> Option<Stage2RhoT3wPddRat> {{
    let n_eff = n_q.mul(&pdd_bonus_list(facs, k as u32));
    let log_neff = n_eff.log_f64();
    let g_min_f = ((b0_rat.to_f64() + 0.04 - log_neff) / ((k - 1) as f64)).exp();
    if !g_min_f.is_finite() || g_min_f > 1e15 {{
        return None;
    }}
    let g_p_base = (g_min_f.ceil() as u64).max(2);
    for bump in 0..=4u64 {{
        let g_p = g_p_base + bump;
        if !check_stage2_wcompl_mode_rat(n, k, j, m_th2, g_p - 1, w_lo, w_hi, f_j, use_vor2d) {{
            return None;
        }}
        if let Some((mc, kc, cc, dc)) = build_pdd_log_cert_big(b0_rat, &n_eff, k, g_p) {{
            return Some(Stage2RhoT3wPddRat {{ g_p, m_c: mc, k_c: kc, c_c: cc, d_c: dc }});
        }}
    }}
    None
}}

fn try_build_pdd_mode(
    cache: &mut LagrangeCertCache,
    mu_grid: &Stage2MuGrid,
    n: usize,
    j: usize,
    k: usize,
    r: usize,
    m_th2: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    f_j: &BigRat,
    lam_hi: &BigRat,
    b0_rat: &BigRat,
    b_lower: &BigRat,
    n_q: &BigUint,
    facs: &[(u64, u32)],
    use_vor2d: bool,
) -> Option<Stage2PddRat> {{
    let th2 = th2_quartic_w_mode_rat(m_th2, j, w_hi, f_j, use_vor2d);
    let sharp_thresh = BigRat::one().div(&BigRat::from_int(2).mul(w_hi));
    let n_eff = n_q.mul(&pdd_bonus_list(facs, k as u32));
    let log_neff = n_eff.log_f64();
    let g_min_f = ((b0_rat.to_f64() + 0.04 - log_neff) / ((k - 1) as f64)).exp();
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
        if 0.5 * (log_lag_f + (n as f64) * lam_hi.log_abs_f64()) >= b_lower.to_f64() - 0.01 {{
            return None;
        }}
        let Some((mc, kc, cc, dc)) = build_pdd_log_cert_big(b0_rat, &n_eff, k, g_p) else {{ continue; }};
        let (lag_bound, split_certs) = build_stage2_lagrange_splits_rat(cache, mu_grid, n, k, r, w_lo, w_hi, &rho_hi, is_sharp);
        let x_u = lag_bound.mul(&lam_hi.pow(n as u32));
        if 0.5 * x_u.log_abs_f64() >= b_lower.to_f64() {{ continue; }}
        let Some((_, u_cert)) = build_rat_log_cert_fast(&x_u, b_lower) else {{ continue; }};
        return Some(Stage2PddRat {{
            g_p, m_c: mc, k_c: kc, c_c: cc, d_c: dc,
            lag_bound, is_sharp, split_certs, lam_hi: lam_hi.clone(), u_cert,
        }});
    }}
    None
}}

fn try_build_pdd_ladder_mode(
    cache: &mut LagrangeCertCache,
    mu_grid: &Stage2MuGrid,
    n: usize,
    j: usize,
    k: usize,
    r: usize,
    m_th2: usize,
    dmax_tab: &[u64],
    w_lo: &BigRat,
    w_hi: &BigRat,
    f_j: &BigRat,
    lam_hi: &BigRat,
    b0_rat: &BigRat,
    b_lower: &BigRat,
    n_q: &BigUint,
    facs: &[(u64, u32)],
    use_vor2d: bool,
) -> Option<Stage2PddLadderRat> {{
    let th2 = th2_quartic_w_mode_rat(m_th2, j, w_hi, f_j, use_vor2d);
    let th2_f = th2.to_f64();
    let wl_f = w_lo.to_f64();
    let wh_f = w_hi.to_f64();
    let sharp_thresh_f = 0.5 / wh_f;
    let ll = lam_hi.log_abs_f64();
    let n_eff = n_q.mul(&pdd_bonus_list(facs, k as u32));
    let log_neff = n_eff.log_f64();
    let e = n - k;

    let g_min_f = ((b0_rat.to_f64() + 0.04 - log_neff) / ((k - 1) as f64)).exp();
    let g_p_opt = if g_min_f.is_finite() && g_min_f <= 1e15 {{
        let g_base = (g_min_f.ceil() as u64).max(2);
        let mut found = None;
        for bump in 0..=6u64 {{
            let gp = g_base + bump;
            if let Some(cert) = build_pdd_log_cert_big(b0_rat, &n_eff, k, gp) {{
                found = Some((gp, cert));
                break;
            }}
        }}
        found
    }} else {{
        None
    }};
    let (g_top, top_pdd) = match (e < dmax_tab.len(), g_p_opt) {{
        (true, Some((gp, cert))) if gp < dmax_tab[e] + 1 => (gp, Some(cert)),
        (true, _) => ((dmax_tab[e] + 1).max(2), None),
        (false, Some((gp, cert))) => (gp, Some(cert)),
        (false, None) => return None,
    }};

    let mut buckets: Vec<Stage2PddBucketRat> = Vec::new();
    let mut g_cur: u64 = 1;
    for _ in 0..16 {{
        // IMPORTANT: In QuarticFlagDispatchExt, when dLo <= 1 it checks `bLower <= B_lower` (no PDD)!
        let (b_lo_rat, lo_pdd) = if g_cur == 1 {{
            (b_lower.clone(), (0u32, 0u32, 0u64, 0u64))
        }} else {{
            let b_avail_f = log_neff + ((k - 1) as f64) * (g_cur as f64).ln();
            let mut chosen = None;
            for &sub_milli in &[30i128, 80, 150, 300] {{
                let cand_b = BigRat::from_i128((b_avail_f * 1000.0).floor() as i128 - sub_milli, 1000);
                if let Some(lc) = build_pdd_log_cert_big(&cand_b, &n_eff, k, g_cur) {{
                    chosen = Some((cand_b, lc));
                    break;
                }}
            }}
            chosen?
        }};
        if let Some(drow) = try_build_dmax_mode(
            cache, mu_grid, n, j, k, r, g_top - 1, m_th2, w_lo, w_hi, f_j, lam_hi, &b_lo_rat, use_vor2d,
        ) {{
            buckets.push(Stage2PddBucketRat {{
                d_lo: g_cur, d_hi: g_top - 1, b_lower: b_lo_rat,
                m_c: lo_pdd.0, k_c: lo_pdd.1, c_c: lo_pdd.2, d_c: lo_pdd.3,
                lag_bound: drow.lag_bound, is_sharp: drow.is_sharp,
                split_certs: drow.split_certs, lam_hi: drow.lam_hi, u_cert: drow.u_cert,
            }});
            return Some(Stage2PddLadderRat {{ g_top, top_pdd, buckets }});
        }}
        let b_lo_f = b_lo_rat.to_f64();
        let mut lo_l = (g_cur as f64).ln();
        let mut hi_l = (g_top as f64).ln();
        for _ in 0..16 {{
            let mid_l = 0.5 * (lo_l + hi_l);
            let mid_g = (mid_l.exp().floor() as u64).clamp(g_cur, g_top);
            if mid_g <= g_cur {{ lo_l = mid_l; continue; }}
            let rho_m = ((mid_g - 1) as f64).powi(2) * th2_f;
            let llag = stage2_lagrange_log_bound_grid(mu_grid, n, k, r, wl_f, wh_f, rho_m, rho_m < sharp_thresh_f * 0.999);
            if 0.5 * (llag + (n as f64) * ll) < b_lo_f - 0.015 {{
                lo_l = mid_l;
            }} else {{
                hi_l = mid_l;
            }}
        }}
        let mut g_try = (lo_l.exp().floor() as u64).max(g_cur + 1).min(g_top - 1);
        let mut built_row = None;
        for _ in 0..10 {{
            if g_try <= g_cur {{ break; }}
            if let Some(drow) = try_build_dmax_mode(
                cache, mu_grid, n, j, k, r, g_try - 1, m_th2, w_lo, w_hi, f_j, lam_hi, &b_lo_rat, use_vor2d,
            ) {{
                built_row = Some((g_try, drow));
                break;
            }}
            if g_try == g_cur + 1 {{ break; }}
            let nxt = g_cur + ((g_try - g_cur) * 7) / 10;
            g_try = if nxt >= g_try {{ g_try - 1 }} else {{ nxt.max(g_cur + 1) }};
        }}
        let (g_next, drow) = built_row?;
        buckets.push(Stage2PddBucketRat {{
            d_lo: g_cur, d_hi: g_next - 1, b_lower: b_lo_rat,
            m_c: lo_pdd.0, k_c: lo_pdd.1, c_c: lo_pdd.2, d_c: lo_pdd.3,
            lag_bound: drow.lag_bound, is_sharp: drow.is_sharp,
            split_certs: drow.split_certs, lam_hi: drow.lam_hi, u_cert: drow.u_cert,
        }});
        g_cur = g_next;
    }}
    None
}}

/// Build an exact `SoundStageRowRat` for arbitrary rational `fs` vector (length `m = n - 1 - r`)
/// and fixed `x` (`4*n^2*d_cell <= x * H_val`), passing `checkCellRowVor2D` or `checkCellRowHkz3`.
fn build_sound_stage_row(
    n: usize,
    r: usize,
    d_cell: u64,
    x: &BigRat,
    fs: Vec<BigRat>,
    use_vor2d: bool,
) -> SoundStageRowRat {{
    let m = n - 1 - r;
    assert_eq!(fs.len(), m);
    let hkz3 = pool_dp_nat_mode(&fs, use_vor2d);
    let p_last = hkz3_p_last_rat(m, &hkz3.ps_nat);
    let mut prod_c = BigRat::one();
    for j in 1..=m {{
        prod_c = prod_c.mul(&q_to_big(flag_c_q(n, j)));
    }}
    let gamma = p_last.div(&prod_c);
    let ratio = x
        .mul(&flag_tau_big(n, r))
        .div(&gamma)
        .div(&BigRat::from_int((4 * n * n) as i128))
        .div(&flag_k_big(n));
    let (b_prime, cert) = build_rat_log_cert_big(n, &ratio, 20, 512);
    assert!(check_rat_log_cert(n, &ratio, &b_prime, &cert));
    SoundStageRowRat {{
        b_stage: b_prime.clone(),
        r,
        m,
        d_cell,
        x: x.clone(),
        fs,
        fs_nat: hkz3.fs_nat,
        ps_nat: hkz3.ps_nat,
        b_prime,
        cert,
    }}
}}

/// Fast float pooling `log(P_last)` for arbitrary `fs_f` (`Vor2D` or `HKZ-3`).
fn eval_pool_log_plast_f64(fs_f: &[f64], use_vor2d: bool) -> f64 {{
    let m = fs_f.len();
    let log_cert: [f64; 17] = if use_vor2d {{
        [
            0.0,
            (1.0f64).ln(), (4.0f64).ln(), (27.0f64).ln(), (256.0f64).ln(),
            (3125.0f64).ln(), (46656.0f64).ln(), (823543.0f64).ln(), (16777216.0f64).ln(),
            (1852559191.0f64).ln(), (84149659974.0f64).ln(), (4746203859144.0f64).ln(),
            (332274225323762.0f64).ln(), (28875843235296767.0f64).ln(),
            (3117595285750683081.0f64).ln(), (418587598521110169008.0f64).ln(),
            (69978243607628398543942.0f64).ln(),
        ]
    }} else {{
        [
            0.0,
            (1.0f64).ln(), (49.0f64 / 12.0).ln(), (35823.0f64 / 1250.0).ln(), (738717.0f64 / 2500.0).ln(),
            (1028879.0f64 / 250.0).ln(), (749338867.0f64 / 10000.0).ln(), (1737500.0f64).ln(), (50767708.0f64).ln(),
            (1852559191.0f64).ln(), (84149659974.0f64).ln(), (4746203859144.0f64).ln(),
            (332274225323762.0f64).ln(), (28875843235296767.0f64).ln(),
            (3117595285750683081.0f64).ln(), (418587598521110169008.0f64).ln(),
            (69978243607628398543942.0f64).ln(),
        ]
    }};
    let mut cands: Vec<Vec<f64>> = Vec::with_capacity(7);
    cands.push(fs_f.to_vec());
    for &rho in &[1.0f64, 0.98, 0.95, 0.90, 0.85, 0.793] {{
        let g = pav_geom_rho_f64(fs_f, rho);
        let gn: Vec<f64> = (0..m).map(|j| fs_f[j].min(g[j])).collect();
        cands.push(gn);
    }}
    let mut best_lp = -1e18f64;
    let mut log_ps = vec![0.0f64; m];
    for mut cand in cands {{
        for j in (0..m.saturating_sub(1)).rev() {{
            if cand[j] >= cand[j + 1] {{
                cand[j] = cand[j + 1] * (1.0 - 1e-8);
            }}
        }}
        let mut ok = cand[0] > 1e-18;
        for j in 1..m {{
            if cand[j] <= cand[j - 1] + 1e-18 {{ ok = false; break; }}
        }}
        if !ok {{ continue; }}
        for b in 0..m {{
            let mut best_b = 1e18f64;
            for a in 0..=b {{
                let prev_f = if a > 0 {{ cand[a - 1] }} else {{ 0.0 }};
                let prev_lp = if a > 0 {{ log_ps[a - 1] }} else {{ 0.0 }};
                let len = b - a + 1;
                let v = prev_lp + (len as f64) * (cand[b] - prev_f).ln() - log_cert[len];
                if v < best_b {{ best_b = v; }}
            }}
            log_ps[b] = best_b;
        }}
        if log_ps[m - 1] > best_lp {{
            best_lp = log_ps[m - 1];
        }}
    }}
    best_lp
}}

/// Fast float check whether `(j, k)` closes at `f_j` for a single cell `(r, ll)` with `mode.etaSq j`.
fn stage2_jk_ok_f64(
    mu_grid: &Stage2MuGrid,
    n: usize,
    r: usize,
    j: usize,
    k: usize,
    m_th2: usize,
    wl_f: f64,
    wh_f: f64,
    f_j: f64,
    ll: f64,
    b0_f: f64,
    b_lower_f: f64,
    log_nq: f64,
    pdd_bonus_logs: &[f64],
    dmax_tab: &[u64],
    margin_pad: f64,
    use_vor2d: bool,
    allow_ladder: bool,
) -> bool {{
    if check_t3w_fj_closed_f64(n, k, f_j) {{
        return true;
    }}
    let gap_k = 1.0 / ((k + 1) as f64) - 1.0 / ((n + 1) as f64);
    let gap_k_sq = gap_k * gap_k;
    let th2_f = th2_quartic_w_mode_f64(m_th2, j, wh_f, f_j, use_vor2d);
    let sharp_thresh = 0.5 / wh_f;
    let e = n - k;
    let has_dmax = e < dmax_tab.len();
    let d_max = if has_dmax {{ dmax_tab[e] }} else {{ 0 }};

    if has_dmax {{
        let rho_dm = ((d_max as f64) * (d_max as f64)) * th2_f;
        let q_c = crate::rpp_w::q_quartic_of_w_up_f64(m_th2, (rho_dm * wh_f).min(0.5));
        if q_c * f_j <= 4.0 * gap_k_sq * (1.0 - 1e-6) {{
            return true;
        }}
        if ((n - k) as f64) * 0.5 < (1.0 - rho_dm) * wl_f - 1e-6 {{
            return true;
        }}
        let llag = stage2_lagrange_log_bound_grid(mu_grid, n, k, r, wl_f, wh_f, rho_dm, rho_dm < sharp_thresh * 0.999);
        if 0.5 * (llag + (n as f64) * ll) < b_lower_f - margin_pad {{
            return true;
        }}
    }}

    let log_neff = log_nq + pdd_bonus_logs[k];
    let g_p_opt = {{
        let arg = (b0_f + 0.06 - log_neff) / ((k - 1) as f64);
        if arg <= 0.0 {{
            Some(2u64)
        }} else if arg <= 34.0 {{
            Some((arg.exp().ceil() as u64).max(2))
        }} else {{
            None
        }}
    }};
    let g_top = match (has_dmax, g_p_opt) {{
        (true, Some(gp)) => gp.min(d_max + 1).max(2),
        (true, None) => (d_max + 1).max(2),
        (false, Some(gp)) => gp,
        (false, None) => return false,
    }};
    let rho_top = (((g_top - 1) as f64).powi(2)) * th2_f;
    let q_c_pd = crate::rpp_w::q_quartic_of_w_up_f64(m_th2, (rho_top * wh_f).min(0.5));
    if q_c_pd * f_j <= 4.0 * gap_k_sq * (1.0 - 1e-6) {{
        return true;
    }}
    if ((n - k) as f64) * 0.5 < (1.0 - rho_top) * wl_f - 1e-6 {{
        return true;
    }}
    let llag_top = stage2_lagrange_log_bound_grid(mu_grid, n, k, r, wl_f, wh_f, rho_top, rho_top < sharp_thresh * 0.999);
    if 0.5 * (llag_top + (n as f64) * ll) < b_lower_f - margin_pad {{
        return true;
    }}
    if allow_ladder && g_top >= 3 {{
        let b_top_avail = b_lower_f.max(log_neff + ((k - 1) as f64) * ((g_top - 1) as f64).ln() - 0.04);
        if 0.5 * (llag_top + (n as f64) * ll) >= b_top_avail - margin_pad {{
            return false;
        }}
        let mut g_cur = 1u64;
        for _ in 0..16 {{
            let b_lo = if g_cur == 1 {{
                b_lower_f
            }} else {{
                log_neff + ((k - 1) as f64) * (g_cur as f64).ln() - 0.04
            }};
            if 0.5 * (llag_top + (n as f64) * ll) < b_lo - margin_pad {{
                return true;
            }}
            // Check smallest step g_cur -> g_cur + 1
            let rho_1 = ((g_cur as f64) * (g_cur as f64)) * th2_f;
            let lg_1 = stage2_lagrange_log_bound_grid(mu_grid, n, k, r, wl_f, wh_f, rho_1, rho_1 < sharp_thresh * 0.999);
            if 0.5 * (lg_1 + (n as f64) * ll) >= b_lo - margin_pad {{
                break;
            }}
            // Exponential bracketing + exact binary search for largest passing g_next <= g_top
            let mut lo_g = g_cur + 1;
            let mut step = 1u64;
            let mut hi_g = g_top;
            while lo_g + step < g_top {{
                let cand = (lo_g + step).min(g_top);
                let rho_c = (((cand - 1) as f64).powi(2)) * th2_f;
                let lg_c = stage2_lagrange_log_bound_grid(mu_grid, n, k, r, wl_f, wh_f, rho_c, rho_c < sharp_thresh * 0.999);
                if 0.5 * (lg_c + (n as f64) * ll) < b_lo - margin_pad {{
                    lo_g = cand;
                    step = step.saturating_mul(2).max(lo_g / 2);
                }} else {{
                    hi_g = cand;
                    break;
                }}
            }}
            // Refine in [lo_g, hi_g) (exact integer bisection when narrow)
            for _ in 0..12 {{
                if hi_g <= lo_g + 1 {{ break; }}
                let mid_g = lo_g + (hi_g - lo_g) / 2;
                let rho_m = (((mid_g - 1) as f64).powi(2)) * th2_f;
                let lg_m = stage2_lagrange_log_bound_grid(mu_grid, n, k, r, wl_f, wh_f, rho_m, rho_m < sharp_thresh * 0.999);
                if 0.5 * (lg_m + (n as f64) * ll) < b_lo - margin_pad {{
                    lo_g = mid_g;
                }} else {{
                    hi_g = mid_g;
                }}
            }}
            if lo_g <= g_cur {{ break; }}
            g_cur = lo_g;
        }}
    }}
    false
}}

/// Fast float per-cell Stage-0 -> Final Stage solver for a specific `use_vor2d` mode.
fn solve_cell_float_chain_mode(
    mu_grid: &Stage2MuGrid,
    n: usize,
    r: usize,
    d_cell: u64,
    s_max: usize,
    h_f: f64,
    f_cap: &[f64],
    m_th2: usize,
    wl_f: f64,
    wh_f: f64,
    b_prior_glob: Option<f64>,
    b_tgt_f: f64,
    log_nq: f64,
    pdd_bonus_logs: &[f64],
    dmax_tab: &[u64],
    use_vor2d: bool,
) -> (bool, f64, Vec<(f64, Vec<Vec<f64>>)>) {{
    let m = n - 1 - r;
    let log_d = (d_cell as f64).ln();
    let log_h = h_f.ln();
    let eval_f = |fv: &[f64]| -> (f64, f64) {{
        let lp = eval_pool_log_plast_f64(fv, use_vor2d);
        (0.5 * (n as f64) * (log_d - log_h - lp), log_d - lp)
    }};
    let f0: Vec<f64> = (1..=m).map(|j| stage0_f_f64(n, j)).collect();
    let (b0, _) = eval_f(&f0);
    if b0 <= b_tgt_f - 0.01 {{
        return (true, b0, vec![(b_tgt_f, vec![f0])]);
    }}
    let f_top: Vec<f64> = (0..m).map(|i| f0[i].max(f_cap[i])).collect();
    let (b_top, _) = eval_f(&f_top);
    if b_top > b_tgt_f - 0.005 {{
        return (false, b_top, Vec::new());
    }}
    let b_prior_start = match b_prior_glob {{
        Some(bp) => bp.min(b0 + 0.05),
        None => b0 + 0.05,
    }};

    let run_ladder = |allow_ladder: bool| -> (bool, f64, Vec<(f64, Vec<Vec<f64>>)>) {{
        let run_round = |b_prior_in: f64, b_mid: f64| -> (bool, f64, Vec<Vec<f64>>) {{
            let mut f_cur = f0.clone();
            let mut chain = vec![f_cur.clone()];
            let (mut b_cur, mut ll_cur) = eval_f(&f_cur);
            for _ in 0..12 {{
                if b_cur <= b_mid - 0.005 {{
                    return (true, b_cur, chain);
                }}
                let b0_step = b_prior_in.min(b_cur + 0.02);
                let mut f_nxt = f_cur.clone();
                let mut big_moved = false;
                let mut small_cands: Vec<(usize, f64)> = Vec::new();
                for j in (1..=m).rev() {{
                    let f_hi = f_top[j - 1];
                    if f_cur[j - 1] >= f_hi - 1e-12 {{
                        continue;
                    }}
                    let ok_at = |fv: f64| -> bool {{
                        let k_max = if s_max < j {{ n - j - 1 }} else {{ n - j }};
                        for k in 2..=k_max {{
                            if !stage2_jk_ok_f64(
                                mu_grid, n, r, j, k, m_th2, wl_f, wh_f, fv, ll_cur, b0_step, b_mid,
                                log_nq, pdd_bonus_logs, dmax_tab, 0.05, use_vor2d, allow_ladder,
                            ) {{
                                return false;
                            }}
                        }}
                        true
                    }};
                    if ok_at(f_hi) {{
                        f_nxt[j - 1] = f_hi;
                        big_moved = true;
                        if eval_f(&f_nxt).0 <= b_mid - 0.015 {{ break; }}
                    }} else {{
                        let mut lo = f_cur[j - 1];
                        let mut hi = f_hi;
                        let mut best = lo;
                        for _ in 0..7 {{
                            let mid = 0.5 * (lo + hi);
                            if ok_at(mid) {{ best = mid; lo = mid; }} else {{ hi = mid; }}
                        }}
                        if best >= f_cur[j - 1] * 1.15 {{
                            f_nxt[j - 1] = best;
                            big_moved = true;
                            if eval_f(&f_nxt).0 <= b_mid - 0.015 {{ break; }}
                        }} else if best > f_cur[j - 1] * 1.005 {{
                            small_cands.push((j - 1, best));
                        }}
                    }}
                }}
                let mut moved = big_moved;
                if !moved && !small_cands.is_empty() {{
                    for (idx_s, val_s) in small_cands {{
                        f_nxt[idx_s] = val_s;
                    }}
                    moved = true;
                }}
                if !moved {{
                    break;
                }}
                let prev_b = b_cur;
                f_cur = f_nxt;
                let (bn, lln) = eval_f(&f_cur);
                b_cur = bn;
                ll_cur = lln;
                chain.push(f_cur.clone());
                if b_cur <= b_mid - 0.005 {{
                    return (true, b_cur, chain);
                }}
                if prev_b - b_cur < 0.02 {{
                    break;
                }}
            }}
            (b_cur <= b_mid - 0.005, b_cur, chain)
        }};

        let mut rounds: Vec<(f64, Vec<Vec<f64>>)> = Vec::new();
        let mut b_prior = b_prior_start;
        for _ in 0..16 {{
            let (ok_d, bf_d, ch_d) = run_round(b_prior, b_tgt_f);
            if ok_d {{
                rounds.push((b_tgt_f, ch_d));
                return (true, bf_d, rounds);
            }}
            let mut lo = b_tgt_f;
            let mut hi = b_prior - 0.08;
            if hi <= lo {{
                return (false, bf_d, rounds);
            }}
            let mut best_mid: Option<(f64, Vec<Vec<f64>>)> = None;
            for _ in 0..7 {{
                let mid = 0.5 * (lo + hi);
                let (ok_m, _, ch_m) = run_round(b_prior, mid);
                if ok_m {{
                    best_mid = Some((mid, ch_m));
                    hi = mid;
                }} else {{
                    lo = mid;
                }}
            }}
            let Some((bm_raw, ch_raw)) = best_mid else {{
                return (false, b_prior, rounds);
            }};
            // Bump intermediate `b_mid` comfortably above the razor edge so exact BigRat closes in 1 shot
            let (b_mid, ch_r) = {{
                let pad = ((b_prior - bm_raw) * 0.25).min(4.0).max(0.25);
                let bumped = bm_raw + pad;
                if bumped < b_prior - 0.05 {{
                    let (ok_b, _, ch_b) = run_round(b_prior, bumped);
                    if ok_b {{ (bumped, ch_b) }} else {{ (bm_raw, ch_raw) }}
                }} else {{
                    (bm_raw, ch_raw)
                }}
            }};
            if b_mid >= b_prior - 0.02 {{
                return (false, b_prior, rounds);
            }}
            rounds.push((b_mid, ch_r));
            b_prior = b_mid;
        }}
        (false, b_prior, rounds)
    }};

    // First try 0-round direct closure (no ladder, then with ladder) to avoid needless multi-round bloat!
    let run_direct = |allow_ladder: bool| -> Option<(f64, Vec<(f64, Vec<Vec<f64>>)>)> {{
        let mut f_cur = f0.clone();
        let mut chain = vec![f_cur.clone()];
        let (mut b_cur, mut ll_cur) = eval_f(&f_cur);
        let b_prior_in = b_prior_start;
        for _ in 0..12 {{
            if b_cur <= b_tgt_f - 0.005 {{
                return Some((b_cur, vec![(b_tgt_f, chain)]));
            }}
            let b0_step = b_prior_in.min(b_cur + 0.02);
            let mut f_nxt = f_cur.clone();
            let mut big_moved = false;
            let mut small_cands: Vec<(usize, f64)> = Vec::new();
            for j in (1..=m).rev() {{
                let f_hi = f_top[j - 1];
                if f_cur[j - 1] >= f_hi - 1e-12 {{ continue; }}
                let ok_at = |fv: f64| -> bool {{
                    let k_max = if s_max < j {{ n - j - 1 }} else {{ n - j }};
                    for k in 2..=k_max {{
                        if !stage2_jk_ok_f64(
                            mu_grid, n, r, j, k, m_th2, wl_f, wh_f, fv, ll_cur, b0_step, b_tgt_f,
                            log_nq, pdd_bonus_logs, dmax_tab, 0.05, use_vor2d, allow_ladder,
                        ) {{ return false; }}
                    }}
                    true
                }};
                if ok_at(f_hi) {{
                    f_nxt[j - 1] = f_hi;
                    big_moved = true;
                    if eval_f(&f_nxt).0 <= b_tgt_f - 0.015 {{ break; }}
                }} else {{
                    let mut lo = f_cur[j - 1];
                    let mut hi = f_hi;
                    let mut best = lo;
                    for _ in 0..7 {{
                        let mid = 0.5 * (lo + hi);
                        if ok_at(mid) {{ best = mid; lo = mid; }} else {{ hi = mid; }}
                    }}
                    if best >= f_cur[j - 1] * 1.15 {{
                        f_nxt[j - 1] = best;
                        big_moved = true;
                        if eval_f(&f_nxt).0 <= b_tgt_f - 0.015 {{ break; }}
                    }} else if best > f_cur[j - 1] * 1.005 {{
                        small_cands.push((j - 1, best));
                    }}
                }}
            }}
            let mut moved = big_moved;
            if !moved && !small_cands.is_empty() {{
                for (idx_s, val_s) in small_cands {{ f_nxt[idx_s] = val_s; }}
                moved = true;
            }}
            if !moved {{ break; }}
            let prev_b = b_cur;
            f_cur = f_nxt;
            let (bn, lln) = eval_f(&f_cur);
            b_cur = bn; ll_cur = lln;
            chain.push(f_cur.clone());
            if b_cur <= b_tgt_f - 0.005 {{
                return Some((b_cur, vec![(b_tgt_f, chain)]));
            }}
            if prev_b - b_cur < 0.02 {{ break; }}
        }}
        None
    }};
    if let Some((bf, rds)) = run_direct(false) {{
        return (true, bf, rds);
    }}
    if let Some((bf, rds)) = run_direct(true) {{
        return (true, bf, rds);
    }}
    // Multi-round fallback: use `allow_ladder = true` directly so it finishes in 1–2 rounds instead of 10+!
    run_ladder(true)
}}

/// Per-cell hybrid mode dispatch: tries `.hkz3` (`etaSq = 1`, fastest Stage-2 closure) first;
/// only falls back to `.vor2D` (`etaVor2D`) on peak-W cells where `.hkz3`'s Stage-1 ceiling exceeds `b_tgt_f`.
fn solve_cell_float_chain(
    mu_grid: &Stage2MuGrid,
    n: usize,
    r: usize,
    d_cell: u64,
    s_max: usize,
    h_f: f64,
    f_cap: &[f64],
    m_th2: usize,
    wl_f: f64,
    wh_f: f64,
    b_prior_glob: Option<f64>,
    b_tgt_f: f64,
    log_nq: f64,
    pdd_bonus_logs: &[f64],
    dmax_tab: &[u64],
) -> (bool, bool, f64, Vec<(f64, Vec<Vec<f64>>)>) {{
    let (ok_h, bf_h, rds_h) = solve_cell_float_chain_mode(
        mu_grid, n, r, d_cell, s_max, h_f, f_cap, m_th2, wl_f, wh_f, b_prior_glob, b_tgt_f,
        log_nq, pdd_bonus_logs, dmax_tab, false,
    );
    if ok_h {{
        return (true, false, bf_h, rds_h);
    }}
    // Only try .vor2D if .hkz3 failed due to Stage-1 ceiling (`rds_h.is_empty()`), since .vor2D has strictly harder Stage-2!
    if rds_h.is_empty() {{
        let (ok_v, bf_v, rds_v) = solve_cell_float_chain_mode(
            mu_grid, n, r, d_cell, s_max, h_f, f_cap, m_th2, wl_f, wh_f, b_prior_glob, b_tgt_f,
            log_nq, pdd_bonus_logs, dmax_tab, true,
        );
        if ok_v {{
            return (true, true, bf_v, rds_v);
        }}
        return (false, true, bf_v, rds_v);
    }}
    (false, false, bf_h, rds_h)
}}

/// Build exact verified `SoundCellChainRat` for one merged cell `(r, a_rep, d_cell, s_max)`!
fn certify_sound_cell_chain(
    cache: &mut LagrangeCertCache,
    mu_grid: &Stage2MuGrid,
    n: usize,
    r: usize,
    a_rep: usize,
    d_cell: u64,
    s_max: usize,
    hw_idx: usize,
    h_val: &BigRat,
    rpp_idx_by_js: &BTreeMap<(usize, usize), usize>,
    rpp_table: &[crate::rpp_w::SoundRppEntryRat],
    m_th2: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    b_prior_glob: Option<&BigRat>,
    b_scen_cap: &BigRat,
    b_tgt_rat: &BigRat,
    n_q: &BigUint,
    facs: &[(u64, u32)],
    dmax_tab: &[u64],
    pdd_bonus_logs: &[f64],
) -> Result<SoundCellChainRat, String> {{
    let m = n - 1 - r;
    let raw_x = BigRat::from_int((4 * n * n) as i128)
        .mul(&BigRat::from_int(d_cell as i128))
        .div(h_val);
    let x = compact_rat_ceil_digits(&raw_x, 6);
    assert!(
        BigRat::from_int((4 * n * n) as i128).mul(&BigRat::from_int(d_cell as i128)) <= x.mul(h_val)
    );

    // Exact Stage-0 (check .hkz3 first, then .vor2D)
    let f0_rat: Vec<BigRat> = (1..=m).map(|j| stage0_f_exact_rat(n, j)).collect();
    let init_stage_hkz3 = build_sound_stage_row(n, r, d_cell, &x, f0_rat.clone(), false);
    if init_stage_hkz3.b_stage <= *b_scen_cap {{
        return Ok(SoundCellChainRat {{
            use_vor2d: false,
            r, a: a_rep, d_cell, s_max, hw_idx,
            init_stage: init_stage_hkz3,
            rounds: Vec::new(),
            steps: Vec::new(),
        }});
    }}
    let init_stage_vor2d = build_sound_stage_row(n, r, d_cell, &x, f0_rat.clone(), true);
    if init_stage_vor2d.b_stage <= *b_scen_cap {{
        return Ok(SoundCellChainRat {{
            use_vor2d: true,
            r, a: a_rep, d_cell, s_max, hw_idx,
            init_stage: init_stage_vor2d,
            rounds: Vec::new(),
            steps: Vec::new(),
        }});
    }}

    // Per-j maximal certified `4 * r_rad^2` and corresponding `rppIdx`
    let mut rpp_for_j: Vec<usize> = Vec::with_capacity(m);
    let mut f_cap_rat: Vec<BigRat> = Vec::with_capacity(m);
    let mut f_cap_f: Vec<f64> = Vec::with_capacity(m);
    for j in 1..=m {{
        let s_cap = (j - 1).min(s_max);
        let rpp_idx = rpp_idx_by_js[&(j, s_cap)];
        let rpp = &rpp_table[rpp_idx];
        assert!(rpp.j == j && s_max <= rpp.s_max);
        let f_max = BigRat::from_int(4).mul(&rpp.r_rad.mul(&rpp.r_rad));
        rpp_for_j.push(rpp_idx);
        f_cap_f.push(f_max.to_f64());
        f_cap_rat.push(f_max);
    }}

    let log_nq = n_q.log_f64();
    let b_prior_glob_f = b_prior_glob.map(|q| q.to_f64());
    let (ok_f, use_vor2d, bf_f, raw_rounds) = solve_cell_float_chain(
        mu_grid, n, r, d_cell, s_max, h_val.to_f64(), &f_cap_f, m_th2,
        w_lo.to_f64(), w_hi.to_f64(), b_prior_glob_f, b_scen_cap.to_f64(),
        log_nq, pdd_bonus_logs, dmax_tab,
    );
    if !(ok_f && !raw_rounds.is_empty()) {{
        return Err(format!(
            "Float chain failed for n={{}} r={{}} a={{}} d={{}} sMax={{}} W=[{{:.4}}, {{:.4}}] bf={{:.4}} b_scen={{:.4}}",
            n, r, a_rep, d_cell, s_max, w_lo.to_f64(), w_hi.to_f64(), bf_f, b_scen_cap.to_f64()
        ));
    }}
    let init_stage = if use_vor2d {{ init_stage_vor2d }} else {{ init_stage_hkz3 }};

    let scale_pow_m = BigRat::from_big(false, BigUint::from_u64(HKZ3_SCALE).pow(m as u32), BigUint::one());
    let d_rat = BigRat::from_int(d_cell as i128);
    let log_d_h = (d_cell as f64).ln() - h_val.to_f64().ln();

    // Helper: certify one round's steps from `init_stage` with `(b_prior_in, b_end, b_lower)`
    let mut certify_steps = |b_prior_in: &BigRat, b_end: &BigRat, b_lower: &BigRat, f_seq: &[Vec<f64>]| -> Result<Vec<SoundStageStepRat>, String> {{
        let mut steps_out: Vec<SoundStageStepRat> = Vec::new();
        let mut curr = init_stage.clone();
        let mut try_one_step = |curr_row: &SoundStageRowRat, targets: Option<&[f64]>| -> Option<SoundStageStepRat> {{
            let b0_rat = if *b_prior_in <= curr_row.b_stage {{ b_prior_in.clone() }} else {{ curr_row.b_stage.clone() }};
            let p_prev = &curr_row.ps_nat[m - 1];
            let raw_lam = d_rat.mul(&scale_pow_m).div(&BigRat::from_big(false, p_prev.clone(), BigUint::one()));
            let lam_hi = compact_rat_ceil(&raw_lam);
            assert!(
                d_rat.mul(&scale_pow_m) <= lam_hi.mul(&BigRat::from_big(false, p_prev.clone(), BigUint::one()))
            );

            let mut next_fs = curr_row.fs.clone();
            let mut next_fs_f: Vec<f64> = next_fs.iter().map(|q| q.to_f64()).collect();
            let mut advances: Vec<SoundLevelAdvRat> = Vec::new();
            for j_idx in (0..m).rev() {{
                let j = j_idx + 1;
                let f_prev = &curr_row.fs[j_idx];
                let f_cap = &f_cap_rat[j_idx];
                if *f_cap <= *f_prev {{
                    continue;
                }}
                let f_base = match targets {{
                    Some(ts) => {{
                        let target_f = ts[j_idx];
                        if target_f >= f_cap.to_f64() * 0.9995 {{
                            f_cap.clone()
                        }} else {{
                            let q_try = BigRat::from_i128((target_f * 1_000_000.0).floor() as i128, 1_000_000);
                            if q_try > *f_cap {{ f_cap.clone() }} else {{ q_try }}
                        }}
                    }}
                    None => f_cap.clone(),
                }};
                if f_base <= *f_prev {{
                    continue;
                }}
                let mut built_adv: Option<(BigRat, SoundLevelAdvRat)> = None;
                for &pm in &[1000i128, 995, 985, 965, 930, 880, 800, 700, 550, 400, 250, 100] {{
                    let f_cand = if pm == 1000 {{
                        f_base.clone()
                    }} else {{
                        let frac = BigRat::from_i128(pm, 1000);
                        let interp = f_prev.add(&f_base.sub(f_prev).mul(&frac));
                        let q_try = BigRat::from_i128((interp.to_f64() * 1_000_000.0).floor() as i128, 1_000_000);
                        if q_try > *f_cap {{ f_cap.clone() }} else {{ q_try }}
                    }};
                    if f_cand <= *f_prev || f_cand > *f_cap {{
                        continue;
                    }}
                    let mut s2_certs: Vec<(usize, SoundS2WitnessRat)> = Vec::new();
                    let mut all_k_ok = true;
                    let k_max = if s_max < j {{ n - j - 1 }} else {{ n - j }};
                    for k in 2..=k_max {{
                        if check_t3w_fj_closed_rat(n, k, &f_cand) {{
                            continue;
                        }}
                        let e = n - k;
                        // 1. rhoT3wDmax (tiny, fastest!)
                        if e < dmax_tab.len() && check_stage2_rho_t3w_mode_rat(n, k, j, m_th2, dmax_tab[e], w_hi, &f_cand, use_vor2d) {{
                            s2_certs.push((k, SoundS2WitnessRat::RhoT3wDmax(m_th2)));
                            continue;
                        }}
                        // 2. wComplDmax (Lever L5a: zero-lamHi, tiny!)
                        if e < dmax_tab.len() && check_stage2_wcompl_mode_rat(n, k, j, m_th2, dmax_tab[e], w_lo, w_hi, &f_cand, use_vor2d) {{
                            s2_certs.push((k, SoundS2WitnessRat::WComplDmax(m_th2)));
                            continue;
                        }}
                        // 3. rhoT3wPdd (tiny!)
                        if let Some(rp) = try_build_rho_t3w_pdd_mode(n, j, k, m_th2, w_hi, &f_cand, &b0_rat, n_q, facs, use_vor2d) {{
                            s2_certs.push((k, SoundS2WitnessRat::RhoT3wPdd(m_th2, rp)));
                            continue;
                        }}
                        // 4. wComplPdd (Lever L5a: zero-lamHi + PDD, tiny!)
                        if let Some(wp) = try_build_wcompl_pdd_mode(n, j, k, m_th2, w_lo, w_hi, &f_cand, &b0_rat, n_q, facs, use_vor2d) {{
                            s2_certs.push((k, SoundS2WitnessRat::WComplPdd(m_th2, wp)));
                            continue;
                        }}
                        // 5. Lagrange Dmax
                        if e < dmax_tab.len() {{
                            if let Some(dm) = try_build_dmax_mode(
                                cache, mu_grid, n, j, k, r, dmax_tab[e], m_th2, w_lo, w_hi, &f_cand, &lam_hi, b_lower, use_vor2d,
                            ) {{
                                s2_certs.push((k, SoundS2WitnessRat::Dmax(m_th2, dm)));
                                continue;
                            }}
                        }}
                        // 6. Single-bucket Lagrange PDD
                        if let Some(pd) = try_build_pdd_mode(
                            cache, mu_grid, n, j, k, r, m_th2, w_lo, w_hi, &f_cand, &lam_hi, &b0_rat, b_lower, n_q, facs, use_vor2d,
                        ) {{
                            s2_certs.push((k, SoundS2WitnessRat::Pdd(m_th2, pd)));
                            continue;
                        }}
                        // 7. Multi-bucket dyadic PddLadder
                        if let Some(lad) = try_build_pdd_ladder_mode(
                            cache, mu_grid, n, j, k, r, m_th2, dmax_tab, w_lo, w_hi, &f_cand, &lam_hi, &b0_rat, b_lower, n_q, facs, use_vor2d,
                        ) {{
                            s2_certs.push((k, SoundS2WitnessRat::PddLadder(m_th2, lad)));
                            continue;
                        }}
                        all_k_ok = false;
                        break;
                    }}
                    if all_k_ok {{
                        built_adv = Some((
                            f_cand.clone(),
                            SoundLevelAdvRat {{ j_idx, rpp_idx: rpp_for_j[j_idx], s2_certs }},
                        ));
                        break;
                    }}
                }}
                if let Some((f_ok, adv)) = built_adv {{
                    next_fs_f[j_idx] = f_ok.to_f64();
                    next_fs[j_idx] = f_ok;
                    advances.push(adv);
                    // Early-stop on final closing step as soon as exact `b_stage <= b_end`!
                    let b_est = 0.5 * (n as f64) * (log_d_h - eval_pool_log_plast_f64(&next_fs_f, use_vor2d));
                    if b_est <= b_end.to_f64() - 0.025 {{
                        let cand_row = build_sound_stage_row(n, r, d_cell, &x, next_fs.clone(), use_vor2d);
                        if cand_row.b_stage <= *b_end {{
                            advances.sort_by_key(|a| a.j_idx);
                            return Some(SoundStageStepRat {{ next: cand_row, advances }});
                        }}
                    }}
                }}
            }}
            if advances.is_empty() {{
                return None;
            }}
            advances.sort_by_key(|a| a.j_idx);
            let next_row = build_sound_stage_row(n, r, d_cell, &x, next_fs, use_vor2d);
            Some(SoundStageStepRat {{ next: next_row, advances }})
        }};

        for st_idx in 1..f_seq.len() {{
            if curr.b_stage <= *b_end {{
                break;
            }}
            let Some(step) = try_one_step(&curr, Some(&f_seq[st_idx])) else {{
                break;
            }};
            curr = step.next.clone();
            steps_out.push(step);
        }}
        // Extra greedy cleanup steps toward full `f_cap_rat` if any coordinate shrunk on rational rounding
        for _ in 0..8 {{
            if curr.b_stage <= *b_end {{
                break;
            }}
            let Some(step) = try_one_step(&curr, None) else {{
                break;
            }};
            curr = step.next.clone();
            steps_out.push(step);
        }}
        if curr.b_stage > *b_end {{
            return Err(format!(
                "Exact round failed to reach b_end={{:.4}} (got {{:.4}}) for n={{}} r={{}} a={{}} d={{}} W=[{{:.4}}, {{:.4}}]",
                b_end.to_f64(), curr.b_stage.to_f64(), n, r, a_rep, d_cell, w_lo.to_f64(), w_hi.to_f64()
            ));
        }}
        Ok(steps_out)
    }};

    let mut b_prior = match b_prior_glob {{
        Some(bp) if *bp < init_stage.b_stage => bp.clone(),
        _ => init_stage.b_stage.clone(),
    }};
    let mut rounds_out: Vec<SoundLadderRoundRat> = Vec::new();
    let n_rds = raw_rounds.len();
    for (r_idx, (b_mid_f, f_seq)) in raw_rounds.iter().enumerate() {{
        if r_idx + 1 < n_rds {{
            let bp_f = b_prior.to_f64();
            let mut built_rd: Option<(BigRat, Vec<SoundStageStepRat>)> = None;
            let mut last_err = String::new();
            for &extra in &[0.0f64, 3.0, 10.0, 25.0, 50.0] {{
                let cand_f = b_mid_f + extra;
                if cand_f >= bp_f - 0.25 {{ continue; }}
                let b_mid_rat = BigRat::from_i128((cand_f * 1000.0).ceil() as i128, 1000);
                let seq_arg: &[Vec<f64>] = if extra == 0.0 {{ f_seq }} else {{ &f_seq[..1] }};
                match certify_steps(&b_prior, &b_mid_rat, &b_mid_rat, seq_arg) {{
                    Ok(steps) => {{ built_rd = Some((b_mid_rat, steps)); break; }}
                    Err(e) => {{ last_err = e; }}
                }}
            }}
            if built_rd.is_none() {{
                let mid_f = 0.5 * (b_mid_f + bp_f);
                if mid_f < bp_f - 0.25 {{
                    let b_mid_rat = BigRat::from_i128((mid_f * 1000.0).ceil() as i128, 1000);
                    match certify_steps(&b_prior, &b_mid_rat, &b_mid_rat, &f_seq[..1]) {{
                        Ok(steps) => {{ built_rd = Some((b_mid_rat, steps)); }}
                        Err(e) => {{ last_err = e; }}
                    }}
                }}
            }}
            let (b_mid_rat, steps) = match built_rd {{
                Some(x) => x,
                None => return Err(last_err),
            }};
            if b_mid_rat < b_prior {{
                b_prior = b_mid_rat.clone();
            }}
            rounds_out.push(SoundLadderRoundRat {{ b_mid: b_mid_rat, steps }});
        }} else {{
            // Try closing directly; if an intermediate round bumped `b_prior`, insert up to 4 adaptive bridging rounds!
            for extra_rd in 0..5 {{
                let seq_arg: &[Vec<f64>] = if extra_rd == 0 {{ f_seq }} else {{ &f_seq[..1] }};
                match certify_steps(&b_prior, b_scen_cap, b_tgt_rat, seq_arg) {{
                    Ok(steps) => {{
                        return Ok(SoundCellChainRat {{
                            use_vor2d,
                            r, a: a_rep, d_cell, s_max, hw_idx,
                            init_stage,
                            rounds: rounds_out,
                            steps,
                        }});
                    }}
                    Err(e) => {{
                        if extra_rd == 4 {{ return Err(e); }}
                        let bp_f = b_prior.to_f64();
                        let bt_f = b_tgt_rat.to_f64();
                        if bp_f <= bt_f + 0.5 {{ return Err(e); }}
                        let mut bridged = false;
                        for &frac in &[0.20f64, 0.40, 0.60, 0.80] {{
                            let cand_f = bt_f + frac * (bp_f - bt_f);
                            if cand_f >= bp_f - 0.25 {{ continue; }}
                            let b_mid_rat = BigRat::from_i128((cand_f * 1000.0).ceil() as i128, 1000);
                            if let Ok(steps) = certify_steps(&b_prior, &b_mid_rat, &b_mid_rat, &f_seq[..1]) {{
                                b_prior = b_mid_rat.clone();
                                rounds_out.push(SoundLadderRoundRat {{ b_mid: b_mid_rat, steps }});
                                bridged = true;
                                break;
                            }}
                        }}
                        if !bridged {{ return Err(e); }}
                    }}
                }}
            }}
        }}
    }}
    unreachable!()
}}

/// Greedy sound merging of active `(a, d)` cells for a fixed rank `r`:
/// merges adjacent `a`'s into `(a_rep, d_max, s_max)` whenever the merged cell still closes `<= b_lim`.
fn merge_cells_for_rank(
    mu_grid: &Stage2MuGrid,
    n: usize,
    r: usize,
    active_ad: &[(usize, u64)],
    h_f: f64,
    rpp_f_by_js: &BTreeMap<(usize, usize), f64>,
    m_th2: usize,
    wl_f: f64,
    wh_f: f64,
    b_prior_glob: Option<f64>,
    b_lim: f64,
    log_nq: f64,
    pdd_bonus_logs: &[f64],
    dmax_tab: &[u64],
) -> Vec<(usize, u64, usize)> {{
    let m = n - 1 - r;
    let closes = |d_cell: u64, s_max: usize| -> bool {{
        let f_cap: Vec<f64> = (1..=m).map(|j| rpp_f_by_js[&(j, (j - 1).min(s_max))]).collect();
        let (ok, _, bf, _) = solve_cell_float_chain(
            mu_grid, n, r, d_cell, s_max, h_f, &f_cap, m_th2, wl_f, wh_f, b_prior_glob, b_lim,
            log_nq, pdd_bonus_logs, dmax_tab,
        );
        ok && bf <= b_lim - 0.01
    }};
    let mut out: Vec<(usize, u64, usize)> = Vec::new();
    let mut i = 0usize;
    while i < active_ad.len() {{
        let a_first = active_ad[i].0;
        let s_max = n - a_first; // largest s_max in group starting at i
        // Try merging the widest range [i..=end]
        let mut best_end = i;
        let mut best_d = active_ad[i].1;
        // First try jumping all the way to the end!
        let d_all = active_ad[i..].iter().map(|&(_, d)| d).max().unwrap();
        if i + 1 < active_ad.len() && closes(d_all, s_max) {{
            best_end = active_ad.len() - 1;
            best_d = d_all;
        }} else {{
            let mut cur_d = active_ad[i].1;
            for j in (i + 1)..active_ad.len() {{
                cur_d = cur_d.max(active_ad[j].1);
                if closes(cur_d, s_max) {{
                    best_end = j;
                    best_d = cur_d;
                }} else {{
                    break;
                }}
            }}
        }}
        out.push((a_first, best_d, s_max));
        i = best_end + 1;
    }}
    out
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

fn fmt_sound_s2_witness_lean(w: &SoundS2WitnessRat) -> String {{
    match w {{
        SoundS2WitnessRat::RhoT3wDmax(m) => format!(".rhoT3wDmax {{}}", m),
        SoundS2WitnessRat::RhoT3wPdd(m, rp) => format!(
            ".rhoT3wPdd {{}} ⟨{{}}, {{}}, {{}}, {{}}, {{}}⟩",
            m, rp.g_p, rp.m_c, rp.k_c, rp.c_c, rp.d_c
        ),
        SoundS2WitnessRat::WComplDmax(m) => format!(".wComplDmax {{}}", m),
        SoundS2WitnessRat::WComplPdd(m, rp) => format!(
            ".wComplPdd {{}} ⟨{{}}, {{}}, {{}}, {{}}, {{}}⟩",
            m, rp.g_p, rp.m_c, rp.k_c, rp.c_c, rp.d_c
        ),
        SoundS2WitnessRat::Dmax(m, dm) => {{
            let scs: Vec<String> = dm.split_certs.iter().map(fmt_split_cert_lean).collect();
            let sh = if dm.is_sharp {{ "true" }} else {{ "false" }};
            let (uk, um, ref up) = dm.u_cert;
            format!(
                ".dmax {{}} ⟨{{}}, {{}}, [{{}}], {{}}, ⟨{{}}, {{}}, {{}}⟩⟩",
                m, fmt_rat_big(&dm.lag_bound), sh, scs.join(", "), fmt_rat_big(&dm.lam_hi), uk, um, fmt_rat_big(up)
            )
        }}
        SoundS2WitnessRat::Pdd(m, pd) => {{
            let scs: Vec<String> = pd.split_certs.iter().map(fmt_split_cert_lean).collect();
            let sh = if pd.is_sharp {{ "true" }} else {{ "false" }};
            let (uk, um, ref up) = pd.u_cert;
            format!(
                ".pdd {{}} ⟨{{}}, {{}}, {{}}, {{}}, {{}}, {{}}, {{}}, [{{}}], {{}}, ⟨{{}}, {{}}, {{}}⟩⟩",
                m, pd.g_p, pd.m_c, pd.k_c, pd.c_c, pd.d_c,
                fmt_rat_big(&pd.lag_bound), sh, scs.join(", "), fmt_rat_big(&pd.lam_hi), uk, um, fmt_rat_big(up)
            )
        }}
        SoundS2WitnessRat::PddLadder(m, lad) => {{
            let top_s = match lad.top_pdd {{
                None => "none".to_string(),
                Some((mc, kc, cc, dc)) => format!("some ({{}}, {{}}, {{}}, {{}})", mc, kc, cc, dc),
            }};
            let bkts: Vec<String> = lad.buckets.iter().map(|b| {{
                let scs: Vec<String> = b.split_certs.iter().map(fmt_split_cert_lean).collect();
                let sh = if b.is_sharp {{ "true" }} else {{ "false" }};
                let (uk, um, ref up) = b.u_cert;
                format!(
                    "⟨{{}}, {{}}, {{}}, {{}}, {{}}, {{}}, {{}}, {{}}, {{}}, [{{}}], {{}}, ⟨{{}}, {{}}, {{}}⟩⟩",
                    b.d_lo, b.d_hi, fmt_rat_big(&b.b_lower), b.m_c, b.k_c, b.c_c, b.d_c,
                    fmt_rat_big(&b.lag_bound), sh, scs.join(", "), fmt_rat_big(&b.lam_hi), uk, um, fmt_rat_big(up)
                )
            }}).collect();
            format!(".pddLadder {{}} ⟨{{}}, {{}}, [{{}}]⟩", m, lad.g_top, top_s, bkts.join(", "))
        }}
    }}
}}

fn fmt_sound_stage_row_lean(st: &SoundStageRowRat) -> String {{
    let fs_s: Vec<String> = st.fs.iter().map(fmt_rat_big).collect();
    let fn_s: Vec<String> = st.fs_nat.iter().map(|x| x.to_string()).collect();
    let pn_s: Vec<String> = st.ps_nat.iter().map(|x| x.to_string()).collect();
    let (cm, ct, ref cr) = st.cert;
    format!(
        "⟨{{}}, ⟨{{}}, {{}}, {{}}, {{}}, [{{}}], [{{}}], [{{}}], {{}}, ⟨{{}}, {{}}, {{}}⟩⟩⟩",
        fmt_rat_big(&st.b_stage),
        st.r, st.m, st.d_cell, fmt_rat_big(&st.x),
        fs_s.join(", "), fn_s.join(", "), pn_s.join(", "),
        fmt_rat_big(&st.b_prime), cm, ct, fmt_rat_big(cr)
    )
}}

fn fmt_sound_stage_step_lean(step: &SoundStageStepRat) -> String {{
    let advs: Vec<String> = step.advances.iter().map(|a| {{
        let certs_s: Vec<String> = a.s2_certs.iter()
            .map(|(k, w)| format!("({{}}, {{}})", k, fmt_sound_s2_witness_lean(w)))
            .collect();
        format!("⟨{{}}, {{}}, [{{}}]⟩", a.j_idx, a.rpp_idx, certs_s.join(", "))
    }}).collect();
    format!("⟨{{}}, [{{}}]⟩", fmt_sound_stage_row_lean(&step.next), advs.join(", "))
}}

fn fmt_sound_cell_chain_lean(c: &SoundCellChainRat) -> String {{
    let mode_s = if c.use_vor2d {{ ".vor2D" }} else {{ ".hkz3" }};
    let rds: Vec<String> = c.rounds.iter().map(|rd| {{
        let ss: Vec<String> = rd.steps.iter().map(fmt_sound_stage_step_lean).collect();
        format!("⟨{{}}, [{{}}]⟩", fmt_rat_big(&rd.b_mid), ss.join(", "))
    }}).collect();
    let steps: Vec<String> = c.steps.iter().map(fmt_sound_stage_step_lean).collect();
    format!(
        "⟨{{}}, {{}}, {{}}, {{}}, {{}}, {{}}, {{}}, [{{}}], [{{}}]⟩",
        mode_s, c.r, c.a, c.d_cell, c.s_max, c.hw_idx,
        fmt_sound_stage_row_lean(&c.init_stage),
        rds.join(", "),
        steps.join(", "),
    )
}}

fn fmt_hw_entry_lean(
    se: &SchurWTwoSidedEntry,
    calc_map: &HashMap<&str, &(&str, bool, u64, u64, u64, u64, u64, u64, &str)>,
) -> String {{
    let &(_, is_pos, b_num, b_den, cb_num, cb_den, ci_num, ci_den, lcert) = calc_map[se.ctag.as_str()];
    let cert_expr = match se.kind {{
        CertKindTwoSided::DirectW {{ fac_num, fac_den }} => {{
            if is_pos {{
                format!(".directPos {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}}",
                    b_num, b_den, fac_num, fac_den, cb_num, cb_den, ci_num, ci_den, lcert)
            }} else {{
                format!(".directNeg {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}}",
                    b_num, b_den, fac_num, fac_den, cb_num, cb_den, ci_num, ci_den, lcert)
            }}
        }}
        CertKindTwoSided::SchurWJensen {{ u0_num, u0_den, s2_num, s2_den, r_end_num, r_end_den }} => {{
            if is_pos {{
                format!(".schurPos {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}}",
                    u0_num, u0_den, s2_num, s2_den, b_num, b_den, r_end_num, r_end_den, cb_num, cb_den, ci_num, ci_den, lcert)
            }} else {{
                format!(".schurNeg {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}}",
                    u0_num, u0_den, s2_num, s2_den, b_num, b_den, r_end_num, r_end_den, cb_num, cb_den, ci_num, ci_den, lcert)
            }}
        }}
    }};
    format!("⟨{{}}, {{}}, {{}}⟩", se.r, fmt_rat_big(&se.h_val), cert_expr)
}}

fn emit_staged_cells_w17_sound_lean(
    n: usize,
    r_hi: usize,
    d_val: u128,
    facs: &[(u64, u32)],
    n_q: &BigUint,
    b_target: &BigRat,
    calc_meta: &[(&str, bool, u64, u64, u64, u64, u64, u64, &str)],
    rounds: &[SoundGlobalRoundRat],
) -> String {{
    let k = n + 1;
    let mod_name = format!("LonelyRunner.StagedCellsW17Sound{{}}", k);
    let calc_map: HashMap<&str, &(&str, bool, u64, u64, u64, u64, u64, u64, &str)> =
        calc_meta.iter().map(|row| (row.0, row)).collect();
    let riesz_thm = if n == 15 {{ "rieszDelta_fifteen_ge" }} else {{ "rieszDelta_sixteen_ge" }};
    let last_g = rounds.len() - 1;
    let b_scen_final = &rounds[last_g].b_scen;
    let tot_ints: usize = rounds.iter().map(|rd| rd.intervals.len()).sum();

    let mut out: Vec<String> = Vec::new();
    out.push("module".to_string());
    out.push(String::new());
    out.push("public import LonelyRunner.Sieve.QuarticIgnitionBridge".to_string());
    out.push("public import LonelyRunner.Sieve.SpecConeSound".to_string());
    out.push("public import LonelyRunner.Sieve.GenumCapsDeg2Low".to_string());
    out.push(String::new());
    out.push("@[expose] public section".to_string());
    out.push(String::new());
    out.push("/-!".to_string());
    out.push(format!(
        "# 100%-Sound Zero-`hcell` Zero-`hcone` `W17Quartic` Certificates (`k = {{}}`, `n = {{}}`, Track `G`)",
        k, n
    ));
    out.push(String::new());
    out.push(format!(
        "Generated deterministically by `scripts/emit_w17_sound_k16_17.py` (`k = {{}}`, `n = {{}}`, `r_hi = {{}}`).",
        k, n, r_hi
    ));
    out.push("- Engine: `LonelyRunner.QuarticIgnitionBridge` (multi-round `GlobalIgnitionRound` descending-`B` ladder, 30-tangent support-capped `R++` `.tang` ALWAYS checking `s = 0`, `L5b` Coloop-Complement, `L5a` `W`-Complement, `rhoT3w + PddLadder`, per-cell hybrid `.hkz3`/`.vor2D`),".to_string());
    out.push(format!(
        "- Stage-0: `(20/27) * flagFdelta n j 0`, Tier-B `r = 4` dropped, raised odd-Hadamard `r_hi = {{}}` + explicit `overflowCell`,",
        r_hi
    ));
    out.push(format!(
        "- Caps: `SpecConeSound.scCapConeV3_{{}}Full_sound` ∧ `GenumCapsDeg2Low.genumCaps{{}}_deg2` ∧ `QuarticIgnitionBridge.oddHadamardCap` (ZERO `hcone`!),",
        n, n
    ));
    let rd_desc: Vec<String> = rounds
        .iter()
        .map(|rd| format!("{{:.2}} ({{}} ivs)", rd.b_round.to_f64(), rd.intervals.len()))
        .collect();
    out.push(format!(
        "- Global ladder ({{}} rounds, {{}} total `W`-intervals): {{}}; final `B_scen = {{:.4}} ≤ B_target = {{:.4}}` (`D = {{}}`).",
        rounds.len(), tot_ints, rd_desc.join(" -> "), b_scen_final.to_f64(), b_target.to_f64(), d_val
    ));
    out.push(String::new());
    out.push("All proofs are pure-kernel (`decide +kernel`), zero `sorry`, zero `native_decide`,".to_string());
    out.push("and strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.".to_string());
    out.push("-/".to_string());
    out.push(String::new());
    out.push(format!("namespace {{}}", mod_name));
    out.push(String::new());
    out.push("open scoped BigOperators Matrix".to_string());
    out.push("open LonelyRunner".to_string());
    out.push("open LonelyRunner.WeightedRounding".to_string());
    out.push("open LonelyRunner.GenumCaps".to_string());
    out.push("open LonelyRunner.FlagDispatch".to_string());
    out.push("open LonelyRunner.QuarticColoopBridge".to_string());
    out.push("open LonelyRunner.QuarticFlagDispatch".to_string());
    out.push("open LonelyRunner.QuarticFlagDispatchExt".to_string());
    out.push("open LonelyRunner.QuarticIgnitionBridge".to_string());
    out.push("open LonelyRunner.SpecConeSound".to_string());
    out.push("open LonelyRunner.GenumCapsDeg2Low".to_string());
    out.push(String::new());
    out.push("set_option exponentiation.threshold 8192".to_string());
    out.push(String::new());

    // §1 Caps & Soundness (ZERO hcone!)
    out.push("/-! ## §1  Pure-Kernel Caps (`SpecConeSound` ∧ `GenumCapsDeg2Low` ∧ `oddHadamardCap`, ZERO `hcone`) -/".to_string());
    out.push(String::new());
    out.push("section SoundCaps".to_string());
    out.push(String::new());
    out.push(format!("def capW17Sound_{{}} (r a : ℕ) : ℕ :=", n));
    out.push(format!(
        "  min (QuarticIgnitionBridge.oddHadamardCap {{}} r a) (min (SpecConeSound.scCapConeV3_{{}}Full r a) (capFromList GenumCapsDeg2Low.genumCaps{{}}_deg2 SpecConeSound.scCapConeV3_{{}}Full r a))",
        n, n, n, n
    ));
    out.push(String::new());
    out.push(format!("theorem hasCapSound_capW17Sound_{{}}", n));
    out.push(format!("    (hgen : GenumCaps.HasRelationCellCaps {{}} GenumCapsDeg2Low.genumCaps{{}}_deg2) :", n, n));
    out.push(format!("    HasCapSound {{}} capW17Sound_{{}} :=", n, n));
    out.push(format!(
        "  hasCapSound_min (QuarticIgnitionBridge.oddHadamardCap_sound (by omega) (by have h := LonelyRunner.{{}}; push_cast at h; linarith)) (hasCapSound_min SpecConeSound.scCapConeV3_{{}}Full_sound (hasCapSound_of_hasRelationCellCaps hgen SpecConeSound.scCapConeV3_{{}}Full_sound))",
        riesz_thm, n, n
    ));
    out.push(String::new());
    out.push("end SoundCaps".to_string());
    out.push(String::new());

    // §2 Targets & PDD Context
    out.push("/-! ## §2  Exact Certified Bounds & PDD Context -/".to_string());
    out.push(String::new());
    out.push(format!("def B_target_{{}} : ℚ := {{}}", n, fmt_rat_big(b_target)));
    for (gidx, rd) in rounds.iter().enumerate() {{
        out.push(format!("def B_scen_r{{}}_{{}} : ℚ := {{}}", gidx, n, fmt_rat_big(&rd.b_scen)));
        if gidx == last_g {{
            out.push(format!("def B_round_r{{}}_{{}} : ℚ := B_target_{{}}", gidx, n, n));
        }} else {{
            out.push(format!("def B_round_r{{}}_{{}} : ℚ := {{}}", gidx, n, fmt_rat_big(&rd.b_round)));
        }}
        out.push(format!(
            "private theorem B_scen_le_round_r{{}}_{{}} : B_scen_r{{}}_{{}} ≤ B_round_r{{}}_{{}} := by decide +kernel",
            gidx, n, gidx, n, gidx, n
        ));
    }}
    out.push(format!("def B_scen_{{}} : ℚ := B_scen_r{{}}_{{}}", n, last_g, n));
    out.push(format!("theorem B_scen_le_target_{{}} : B_scen_{{}} ≤ B_target_{{}} := B_scen_le_round_r{{}}_{{}}", n, n, n, last_g, n));
    out.push(String::new());
    let facs_s: Vec<String> = facs.iter().map(|(p, e)| format!("({{}}, {{}})", p, e)).collect();
    out.push(format!("def D_{{}} : ℕ := {{}}", n, d_val));
    out.push(format!("def facs_{{}} : List (ℕ × ℕ) := [{{}}]", n, facs_s.join(", ")));
    out.push(format!("theorem facs_{{}}_ok : PddWaste.checkDvdFacs D_{{}} facs_{{}} = true := by decide +kernel", n, n, n));
    out.push(format!("def NQ_{{}} : ℕ := {{}}", n, n_q));
    out.push(String::new());

    // §3 Modular Per-Round & Per-Interval Certificates
    out.push("/-! ## §3  Modular Global Descending-`B` Ladder Rounds (`WIntervalChainIgnition`) -/".to_string());
    out.push(String::new());
    let mut round_names: Vec<String> = Vec::new();

    for (gidx, rd) in rounds.iter().enumerate() {{
        let b_prior_lean = if gidx == 0 {{
            "none".to_string()
        }} else {{
            format!("(some B_round_r{{}}_{{}})", gidx - 1, n)
        }};
        let b_scen_def = format!("B_scen_r{{}}_{{}}", gidx, n);
        let b_round_def = format!("B_round_r{{}}_{{}}", gidx, n);
        out.push(format!(
            "section GlobalRound_{{}} -- bPrior={{}} -> B_round={{:.4}} ({{}} intervals)",
            gidx, b_prior_lean, rd.b_round.to_f64(), rd.intervals.len()
        ));
        out.push(String::new());

        let mut chain_names: Vec<String> = Vec::new();
        let mut chain_ok_names: Vec<String> = Vec::new();
        let mut interval_pairs: Vec<String> = Vec::new();

        for (iidx, iv) in rd.intervals.iter().enumerate() {{
            let wl_s = fmt_q128(iv.w_lo);
            let wh_s = fmt_q128(iv.w_hi);
            interval_pairs.push(format!("({{}}, {{}})", wl_s, wh_s));
            let tag = format!("r{{}}_i{{}}", gidx, iidx);
            out.push(format!(
                "section Interval_{{}} -- W ∈ [{{:.4}}, {{:.4}}], B_scen = {{:.4}}, {{}} cells, {{}} rpp",
                tag, iv.w_lo.num as f64 / iv.w_lo.den as f64, iv.w_hi.num as f64 / iv.w_hi.den as f64,
                iv.b_scen.to_f64(), iv.cells.len(), iv.rpp_table.len()
            ));
            out.push(String::new());

            // hwTable
            let mut hw_names = Vec::new();
            let mut hw_oks = Vec::new();
            for (hidx, se) in iv.hw_table.iter().enumerate() {{
                let hname = format!("hw_{{}}_{{}}_{{}}", n, tag, hidx);
                let hok = format!("{{}}_ok", hname);
                out.push(format!("def {{}} : QuarticHWEntryIgnition := QuarticHWEntryIgnition.ofStd ({{}})", hname, fmt_hw_entry_lean(se, &calc_map)));
                out.push(format!(
                    "private theorem {{}} : QuarticHWEntryIgnition.check {{}} ({{}}) ({{}}) none {{}} = true := by decide +kernel",
                    hok, n, wl_s, wh_s, hname
                ));
                hw_names.push(hname);
                hw_oks.push(hok);
            }}
            let hw_tab = format!("hwTable_{{}}_{{}}", n, tag);
            let hw_tab_ok = format!("{{}}_ok", hw_tab);
            out.push(format!("def {{}} : List QuarticHWEntryIgnition := [{{}}]", hw_tab, hw_names.join(", ")));
            out.push(format!(
                "private theorem {{}} : {{}}.all (QuarticHWEntryIgnition.check {{}} ({{}}) ({{}}) none) = true := by",
                hw_tab_ok, hw_tab, n, wl_s, wh_s
            ));
            out.push(format!("  simp only [{{}}, List.all_cons, List.all_nil, Bool.and_true, {{}}]", hw_tab, hw_oks.join(", ")));
            out.push(String::new());

            // rppTable (30-tangent `.tang`)
            let mut rpp_names = Vec::new();
            let mut rpp_oks = Vec::new();
            for (ridx, re) in iv.rpp_table.iter().enumerate() {{
                let rname = format!("rpp_{{}}_{{}}_{{}}", n, tag, ridx);
                let rok = format!("{{}}_ok", rname);
                out.push(format!("def {{}} : QuarticRppEntryIgnition := {{}}", rname, crate::rpp_w::fmt_sound_rpp_tang_entry_lean(re)));
                out.push("set_option maxRecDepth 400000 in".to_string());
                out.push("set_option maxHeartbeats 1600000 in".to_string());
                out.push(format!(
                    "private theorem {{}} : QuarticRppEntryIgnition.check {{}} ({{}}) ({{}}) none {{}} = true := by decide +kernel",
                    rok, n, wl_s, wh_s, rname
                ));
                rpp_names.push(rname);
                rpp_oks.push(rok);
            }}
            let rpp_tab = format!("rppTable_{{}}_{{}}", n, tag);
            let rpp_tab_ok = format!("{{}}_ok", rpp_tab);
            out.push(format!("def {{}} : List QuarticRppEntryIgnition := [{{}}]", rpp_tab, rpp_names.join(", ")));
            if rpp_oks.is_empty() {{
                out.push(format!(
                    "private theorem {{}} : {{}}.all (QuarticRppEntryIgnition.check {{}} ({{}}) ({{}}) none) = true := rfl",
                    rpp_tab_ok, rpp_tab, n, wl_s, wh_s
                ));
            }} else {{
                out.push(format!(
                    "private theorem {{}} : {{}}.all (QuarticRppEntryIgnition.check {{}} ({{}}) ({{}}) none) = true := by",
                    rpp_tab_ok, rpp_tab, n, wl_s, wh_s
                ));
                out.push(format!("  simp only [{{}}, List.all_cons, List.all_nil, Bool.and_true, {{}}]", rpp_tab, rpp_oks.join(", ")));
            }}
            out.push(String::new());

            // cells
            let mut cell_names = Vec::new();
            let mut cell_oks = Vec::new();
            for (cidx, c) in iv.cells.iter().enumerate() {{
                let cname = format!("cell_{{}}_{{}}_{{}}", n, tag, cidx);
                let cok = format!("{{}}_ok", cname);
                out.push("set_option maxRecDepth 400000 in".to_string());
                out.push("set_option maxHeartbeats 1600000 in".to_string());
                out.push(format!("def {{}} : QuarticCellChainIgnitionCert := {{}}", cname, fmt_sound_cell_chain_lean(c)));
                out.push("set_option maxRecDepth 400000 in".to_string());
                out.push("set_option maxHeartbeats 1600000 in".to_string());
                out.push(format!(
                    "private theorem {{}} : checkQuarticCellChainIgnition {{}} ({{}}) ({{}}) {{}} {{}} {{}} (some (NQ_{{}}, facs_{{}})) {{}} {{}} {{}} = true := by decide +kernel",
                    cok, n, wl_s, wh_s, b_prior_lean, b_scen_def, b_round_def, n, n, hw_tab, rpp_tab, cname
                ));
                cell_names.push(cname);
                cell_oks.push(cok);
            }}
            let cells_tab = format!("cells_{{}}_{{}}", n, tag);
            let cells_tab_ok = format!("{{}}_ok", cells_tab);
            out.push(format!("def {{}} : List QuarticCellChainIgnitionCert := [{{}}]", cells_tab, cell_names.join(", ")));
            out.push(format!(
                "private theorem {{}} : {{}}.all (checkQuarticCellChainIgnition {{}} ({{}}) ({{}}) {{}} {{}} {{}} (some (NQ_{{}}, facs_{{}})) {{}} {{}}) = true := by",
                cells_tab_ok, cells_tab, n, wl_s, wh_s, b_prior_lean, b_scen_def, b_round_def, n, n, hw_tab, rpp_tab
            ));
            out.push(format!("  simp only [{{}}, List.all_cons, List.all_nil, Bool.and_true, {{}}]", cells_tab, cell_oks.join(", ")));
            out.push(String::new());

            // overflowCell
            let over_name = format!("over_{{}}_{{}}", n, tag);
            let over_ok = format!("{{}}_ok", over_name);
            out.push("set_option maxRecDepth 400000 in".to_string());
            out.push("set_option maxHeartbeats 1600000 in".to_string());
            out.push(format!("def {{}} : QuarticCellChainIgnitionCert := {{}}", over_name, fmt_sound_cell_chain_lean(&iv.overflow_cell)));
            out.push("set_option maxRecDepth 400000 in".to_string());
            out.push("set_option maxHeartbeats 1600000 in".to_string());
            out.push(format!(
                "private theorem {{}} : checkQuarticCellChainIgnition {{}} ({{}}) ({{}}) {{}} {{}} {{}} (some (NQ_{{}}, facs_{{}})) {{}} {{}} {{}} = true := by decide +kernel",
                over_ok, n, wl_s, wh_s, b_prior_lean, b_scen_def, b_round_def, n, n, hw_tab, rpp_tab, over_name
            ));
            out.push(String::new());

            // Combined WIntervalChainIgnition
            let ch_name = format!("chain_{{}}_{{}}", n, tag);
            let cov_ok = format!("capCover_{{}}_{{}}_ok", n, tag);
            let ch_ok = format!("{{}}_ok", ch_name);
            out.push(format!(
                "def {{}} : WIntervalChainIgnition := ⟨{{}}, {{}}, {{}}, {{}}, {{}}, {{}}⟩",
                ch_name, wl_s, wh_s, hw_tab, rpp_tab, cells_tab, over_name
            ));
            out.push(format!(
                "private theorem {{}} : checkCapCoverIgnition {{}} {{}} capW17Sound_{{}} {{}} = true := by decide +kernel",
                cov_ok, n, r_hi, n, ch_name
            ));
            out.push(format!(
                "private theorem {{}} : checkWIntervalChainIgnition {{}} {{}} capW17Sound_{{}} {{}} {{}} {{}} none none (some (NQ_{{}}, facs_{{}})) {{}} = true :=",
                ch_ok, n, r_hi, n, b_prior_lean, b_scen_def, b_round_def, n, n, ch_name
            ));
            out.push(format!(
                "  checkWIntervalChainIgnition_of_parts {{}} {{}} {{}} {{}} {{}}",
                hw_tab_ok, rpp_tab_ok, cov_ok, cells_tab_ok, over_ok
            ));
            out.push(String::new());
            out.push(format!("end Interval_{{}}", tag));
            out.push(String::new());

            chain_names.push(ch_name);
            chain_ok_names.push(ch_ok);
        }}

        // Assemble round gidx for n
        let chains_def = format!("chains_r{{}}_{{}}", gidx, n);
        let subcov_thm = format!("{{}}_subcover", chains_def);
        let all_ok_thm = format!("{{}}_all_ok", chains_def);
        let rd_name = format!("round{{}}_{{}}", gidx, n);
        let rd_cov = format!("{{}}_cover", rd_name);
        let rd_regs = format!("{{}}_regs", rd_name);

        out.push(format!("def {{}} : List WIntervalChainIgnition := [{{}}]", chains_def, chain_names.join(", ")));
        out.push(format!(
            "private theorem {{}} : checkWSubCoverQ (1 / 2) (({{}} : ℚ) / 2) ({{}}.map fun iv => (iv.lo, iv.hi)) = true := by",
            subcov_thm, n, chains_def
        ));
        out.push(format!(
            "  simpa only [{{}}, {{}}, List.map_cons, List.map_nil] using (by decide +kernel : checkWSubCoverQ (1 / 2) (({{}} : ℚ) / 2) [{{}}] = true)",
            chains_def, chain_names.join(", "), n, interval_pairs.join(", ")
        ));
        out.push(format!(
            "private theorem {{}} : ∀ iv ∈ {{}}, checkWIntervalChainIgnition {{}} {{}} capW17Sound_{{}} {{}} {{}} {{}} none none (some (NQ_{{}}, facs_{{}})) iv = true := by",
            all_ok_thm, chains_def, n, r_hi, n, b_prior_lean, b_scen_def, b_round_def, n, n
        ));
        out.push("  intro iv hiv".to_string());
        out.push(format!("  simp only [{{}}, List.mem_cons, List.not_mem_nil, or_false] at hiv", chains_def));
        if chain_ok_names.len() == 1 {{
            out.push("  subst hiv".to_string());
            out.push(format!("  exact {{}}", chain_ok_names[0]));
        }} else {{
            let rfls = vec!["rfl"; chain_ok_names.len()].join(" | ");
            out.push(format!("  rcases hiv with {{}}", rfls));
            for cok in &chain_ok_names {{
                out.push(format!("  · exact {{}}", cok));
            }}
        }}
        out.push(format!(
            "def {{}} : GlobalIgnitionRound := GlobalIgnitionRound.ofChains {{}} {{}} {{}} {{}} {{}}",
            rd_name, n, r_hi, b_scen_def, b_round_def, chains_def
        ));
        out.push(format!(
            "private theorem {{}} : checkWCoverQuartic {{}} ({{}}.regions.map fun reg => (reg.lo, reg.hi)) = true := by",
            rd_cov, n, rd_name
        ));
        out.push(format!(
            "  simp only [{{}}, GlobalIgnitionRound.ofChains, WRegionIgnition.uncut, List.map_cons, List.map_nil]",
            rd_name
        ));
        out.push("  decide +kernel".to_string());
        out.push(format!(
            "private theorem {{}} : ∀ reg ∈ {{}}.regions, checkWRegionIgnition {{}} {{}} capW17Sound_{{}} {{}} {{}} {{}} (some (NQ_{{}}, facs_{{}})) reg = true := by",
            rd_regs, rd_name, n, r_hi, n, b_prior_lean, b_scen_def, b_round_def, n, n
        ));
        out.push("  intro reg hreg".to_string());
        out.push(format!(
            "  simp only [{{}}, GlobalIgnitionRound.ofChains, List.mem_cons, List.not_mem_nil, or_false] at hreg",
            rd_name
        ));
        out.push("  subst hreg".to_string());
        out.push(format!("  exact checkWRegionIgnition_uncut {{}} {{}}", subcov_thm, all_ok_thm));
        out.push(String::new());
        out.push(format!("end GlobalRound_{{}}", gidx));
        out.push(String::new());

        round_names.push(rd_name);
    }}

    // §4 Combined Global Ladder & Flagship Zero-hcell Zero-hcone Theorem
    out.push("/-! ## §4  Global Ladder Validity & Unconditional Zero-`hcell` Zero-`hcone` Endpoint -/".to_string());
    out.push(String::new());
    out.push(format!("def rounds_{{}} : List GlobalIgnitionRound := [{{}}]", n, round_names.join(", ")));
    out.push(String::new());
    out.push(format!(
        "theorem rounds_{{}}_valid : GlobalIgnitionLadderValid {{}} capW17Sound_{{}} (some (NQ_{{}}, facs_{{}})) B_target_{{}} none rounds_{{}} :=",
        n, n, n, n, n, n, n
    ));
    let mut ladder_term = "le_rfl".to_string();
    for gidx in (0..rounds.len()).rev() {{
        ladder_term = format!(
            "⟨by dsimp only [round{{}}_{{}}, GlobalIgnitionRound.ofChains]; omega, by dsimp only [round{{}}_{{}}, GlobalIgnitionRound.ofChains]; omega, B_scen_le_round_r{{}}_{{}}, round{{}}_{{}}_cover, round{{}}_{{}}_regs, {{}}⟩",
            gidx, n, gidx, n, gidx, n, gidx, n, gidx, n, ladder_term
        );
    }}
    out.push(format!("  {{}}", ladder_term));
    out.push(String::new());
    out.push(format!(
        "/-- **Flagship 100%-Sound Zero-`hcell` Zero-`hcone` `LonelyRunnerPosInt {{}}` (`k = {{}}`, Track `G`):**",
        n, k
    ));
    out.push(format!(
        "`B_scen = {{:.4}} ≤ B_target = {{:.4}}` via {{}}-round global descending-`B` ladder in `QuarticIgnitionBridge`",
        b_scen_final.to_f64(), b_target.to_f64(), rounds.len()
    ));
    out.push(format!(
        "and `SpecConeSound.scCapConeV3_{{}}Full_sound`. Strictly `[propext, Classical.choice, Quot.sound]`. -/",
        n
    ));
    out.push(format!("theorem lonelyRunnerPosInt_W17Sound_{{}}", n));
    out.push(format!("    (hprev : ∀ m < {{}}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))", n));
    out.push(format!("    (hgen : GenumCaps.HasRelationCellCaps {{}} GenumCapsDeg2Low.genumCaps{{}}_deg2)", n, n));
    out.push("    (pc : W17QuarticPrimeCert)".to_string());
    out.push("    (hprime : pc.check = true)".to_string());
    out.push(format!("    (hfacs : PddWaste.checkDvdFacs pc.D facs_{{}} = true)", n));
    out.push(format!("    (hNQ : pc.primes.prod = NQ_{{}})", n));
    out.push(format!("    (hB_cert : B_target_{{}} ≤ pc.B_cert)", n));
    out.push(format!(
        "    (hD : ∀ v : Fin {{}} → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)",
        n
    ));
    out.push(format!(
        "    (hq : ∀ v : Fin {{}} → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :",
        n
    ));
    out.push(format!("    LonelyRunnerPosInt {{}} ((1 : ℝ) / ({{}} + 1)) := by", n, n));
    out.push(format!(
        "  exact lonelyRunnerPosInt_W17Ignition_ladder_primeCert_uncond (n := {{}}) (by omega) hprev capW17Sound_{{}} (hasCapSound_capW17Sound_{{}} hgen) rounds_{{}} B_target_{{}} pc facs_{{}} hprime hfacs hB_cert (by rw [hNQ]; exact rounds_{{}}_valid) hD hq",
        n, n, n, n, n, n, n
    ));
    out.push(String::new());
    out.push(format!("end {{}}", mod_name));
    out.push(String::new());
    out.join("\\n")
}}

pub fn run_cli_emit_w17_sound(
    ns: &[usize],
    out_dir: &Path,
    workers: usize,
    probe_only: bool,
) {{
    let metric = Metric::Mix50_25;
    let _m_h = {m_h}usize;
    let _m_q = {m_q}usize;
    let m_th2 = {m_th2}usize;
    let r_den = {r_den}i128;
    let workers_capped = workers.clamp(1, 6);

    for &n in ns {{
        let tn = Instant::now();
        let r_hi = sound_r_hi_for_n(n);
        let ranks: Vec<usize> = (4..=r_hi).collect();
        let max_m = n - 1 - 4;
        let dmax_tab = sound_subset_dmax_table(n);
        let (d_val, audited_primes) = sound_audited_bundle(n);
        let facs = factorize_d(d_val);
        assert!(check_dvd_facs(&BigUint::from_u128(d_val), &facs));
        let n_q: BigUint = audited_primes.iter().fold(BigUint::one(), |acc, &p| acc.mul_u64(p));
        let log_nq = n_q.log_f64();
        let mut pdd_bonus_logs = vec![0.0f64; n + 1];
        for k in 2..=n {{
            pdd_bonus_logs[k] = pdd_bonus_list(&facs, k as u32).log_f64();
        }}

        let cone_entries = sound_cone_v3_entries(n);
        let cone_map: BTreeMap<(usize, usize), u64> = cone_entries.iter().map(|&(r, a, d)| ((r, a), d as u64)).collect();
        let genum_entries = sound_genum_entries(n);
        let gmap: BTreeMap<(usize, usize), u64> = genum_entries.iter().map(|&(r, a, d)| ((r, a), d as u64)).collect();

        // Build per-rank active (a, d) tables matching capW17Sound_{{n}} bit-for-bit
        let mut active_by_r: BTreeMap<usize, Vec<(usize, u64)>> = BTreeMap::new();
        for &r in &ranks {{
            let mut v = Vec::new();
            for a in (r + 1)..=n {{
                let d = sound_cap_val(n, r, a, &cone_map, &gmap);
                if d > 0 {{
                    v.push((a, d));
                }}
            }}
            active_by_r.insert(r, v);
        }}
        let over_d = (sound_max_odd_le(n) as u64).pow(r_hi as u32);
        let over_smax = n - 1 - r_hi;

        let calc_meta = sound_calc_table(n);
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

        let grid_pts = metric.w_grid_for_n(n, true);
        let base_ints: Vec<(Q128, Q128)> = grid_pts.windows(2).map(|w| (w[0], w[1])).collect();
        let mu_grid = Stage2MuGrid::new(n);

        // Cache float F_cap = 4 * r_rad^2 for (wl, wh) -> BTreeMap<(j, s_cap), f64>
        let rpp_f_cache: Mutex<HashMap<(Q128, Q128), BTreeMap<(usize, usize), f64>>> = Mutex::new(HashMap::new());
        let schur_cache: Mutex<HashMap<(Q128, Q128), Vec<SchurWTwoSidedEntry>>> = Mutex::new(HashMap::new());

        let get_rpp_f = |wl: Q128, wh: Q128| -> BTreeMap<(usize, usize), f64> {{
            {{
                let g = rpp_f_cache.lock().unwrap();
                if let Some(v) = g.get(&(wl, wh)) {{ return v.clone(); }}
            }}
            let wl_f = wl.num as f64 / wl.den as f64;
            let wh_f = wh.num as f64 / wh.den as f64;
            let mut mp = BTreeMap::new();
            for j in 1..=max_m {{
                for s_cap in 0..j {{
                    let r_f = crate::rpp_w::solve_rpp_tang_radius_f64(n, j, s_cap, wl_f, wh_f);
                    // Floor matching exact certified r_rad quantization
                    let r_q = ((r_f * (r_den as f64)).floor().max(1.0)) / (r_den as f64);
                    mp.insert((j, s_cap), 4.0 * r_q * r_q);
                }}
            }}
            rpp_f_cache.lock().unwrap().insert((wl, wh), mp.clone());
            mp
        }};

        let get_schur = |wl: Q128, wh: Q128| -> Vec<SchurWTwoSidedEntry> {{
            {{
                let g = schur_cache.lock().unwrap();
                if let Some(v) = g.get(&(wl, wh)) {{ return v.clone(); }}
            }}
            let ents: Vec<SchurWTwoSidedEntry> = ranks
                .iter()
                .map(|&r| solve_two_sided_best(metric, n, r, wl, wh, &calc_grids))
                .collect();
            schur_cache.lock().unwrap().insert((wl, wh), ents.clone());
            ents
        }};

        // Evaluate Stage-1 ceiling on all base intervals in parallel
        let mut fine_b1: Vec<(f64, usize, usize)> = vec![(0.0, 0, 0); base_ints.len()];
        {{
            let fb_mu = Mutex::new(&mut fine_b1);
            let next_i = std::sync::atomic::AtomicUsize::new(0);
            let nw = workers_capped.min(base_ints.len().max(1));
            thread::scope(|s| {{
                for _ in 0..nw {{
                    s.spawn(|| loop {{
                        let idx = next_i.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if idx >= base_ints.len() {{ break; }}
                        let (wl, wh) = base_ints[idx];
                        let rpp_f = get_rpp_f(wl, wh);
                        let schur = get_schur(wl, wh);
                        let h_map: BTreeMap<usize, f64> = schur.iter().map(|e| (e.r, e.h_val.to_f64())).collect();
                        let mut bmax = -1e18f64;
                        let mut br = 0usize;
                        let mut ba = 0usize;
                        for (&r, ads) in &active_by_r {{
                            let m = n - 1 - r;
                            let lh = h_map[&r].ln();
                            for &(a, d) in ads {{
                                let sm = n - a;
                                let fv: Vec<f64> = (1..=m).map(|j| stage0_f_f64(n, j).max(rpp_f[&(j, (j - 1).min(sm))])).collect();
                                let lp = eval_pool_log_plast_f64(&fv, true);
                                let bc = 0.5 * (n as f64) * ((d as f64).ln() - lh - lp);
                                if bc > bmax {{ bmax = bc; br = r; ba = a; }}
                            }}
                        }}
                        // Overflow cell
                        {{
                            let m = n - 1 - r_hi;
                            let lh = h_map[&r_hi].ln();
                            let fv: Vec<f64> = (1..=m).map(|j| stage0_f_f64(n, j).max(rpp_f[&(j, (j - 1).min(over_smax))])).collect();
                            let lp = eval_pool_log_plast_f64(&fv, true);
                            let bc = 0.5 * (n as f64) * ((over_d as f64).ln() - lh - lp);
                            if bc > bmax {{ bmax = bc; br = r_hi; ba = 0; }}
                        }}
                        fb_mu.lock().unwrap()[idx] = (bmax, br, ba);
                    }});
                }}
            }});
        }}
        let (b_s1_max, bind_r, bind_a) = fine_b1.iter().copied().max_by(|a, b| a.0.partial_cmp(&b.0).unwrap()).unwrap();
        println!(
            "  [sound n={{}} k={{}}] Stage-1 ceiling b_s1={{:.4}} bind=(r={{}}, a={{}}) over {{}} base intervals",
            n, n + 1, b_s1_max, bind_r, bind_a, base_ints.len()
        );

        // Find minimum b_plan where ALL cells on ALL base intervals close in float Stage-2
        let all_close_base = |b_try: f64| -> bool {{
            let failed = std::sync::atomic::AtomicBool::new(false);
            let next_i = std::sync::atomic::AtomicUsize::new(0);
            let nw = workers_capped.min(base_ints.len().max(1));
            thread::scope(|s| {{
                for _ in 0..nw {{
                    s.spawn(|| loop {{
                        if failed.load(std::sync::atomic::Ordering::Relaxed) {{ break; }}
                        let idx = next_i.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if idx >= base_ints.len() {{ break; }}
                        let (wl, wh) = base_ints[idx];
                        let wl_f = wl.num as f64 / wl.den as f64;
                        let wh_f = wh.num as f64 / wh.den as f64;
                        let rpp_f = get_rpp_f(wl, wh);
                        let schur = get_schur(wl, wh);
                        let h_map: BTreeMap<usize, f64> = schur.iter().map(|e| (e.r, e.h_val.to_f64())).collect();
                        for (&r, ads) in &active_by_r {{
                            let m = n - 1 - r;
                            let h_f = h_map[&r];
                            for &(a, d) in ads {{
                                let sm = n - a;
                                let f_cap: Vec<f64> = (1..=m).map(|j| rpp_f[&(j, (j - 1).min(sm))]).collect();
                                let (ok, _, bf_dbg, rds_dbg) = solve_cell_float_chain(
                                    &mu_grid, n, r, d, sm, h_f, &f_cap, m_th2, wl_f, wh_f, None, b_try,
                                    log_nq, &pdd_bonus_logs, &dmax_tab,
                                );
                                if !ok {{
                                    if !failed.swap(true, std::sync::atomic::Ordering::Relaxed) && b_try > b_s1_max + 0.5 {{
                                        println!(
                                            "    [diag n={{}}] FAIL b_try={{:.4}} idx={{}} W=[{{:.4}},{{:.4}}] r={{}} a={{}} d={{}} sm={{}} h={{:.2}} bf={{:.4}} rds={{}}",
                                            n, b_try, idx, wl_f, wh_f, r, a, d, sm, h_f, bf_dbg, rds_dbg.len()
                                        );
                                    }}
                                    return;
                                }}
                            }}
                        }}
                        // Overflow cell
                        {{
                            let m = n - 1 - r_hi;
                            let f_cap: Vec<f64> = (1..=m).map(|j| rpp_f[&(j, (j - 1).min(over_smax))]).collect();
                            let (ok, _, _, _) = solve_cell_float_chain(
                                &mu_grid, n, r_hi, over_d, over_smax, h_map[&r_hi], &f_cap, m_th2, wl_f, wh_f, None, b_try,
                                log_nq, &pdd_bonus_logs, &dmax_tab,
                            );
                            if !ok {{
                                failed.store(true, std::sync::atomic::Ordering::Relaxed);
                                return;
                            }}
                        }}
                    }});
                }}
            }});
            !failed.load(std::sync::atomic::Ordering::Relaxed)
        }};

        let b_plan = if all_close_base(b_s1_max + 0.03) {{
            b_s1_max + 0.03
        }} else {{
            let mut lo = b_s1_max + 0.03;
            let mut hi = b_s1_max + 0.50;
            while !all_close_base(hi) && hi < b_s1_max + 10.0 {{
                lo = hi;
                hi = (hi + 1.50).min(b_s1_max + 10.0);
            }}
            for _ in 0..6 {{
                let mid = 0.5 * (lo + hi);
                if all_close_base(mid) {{ hi = mid; }} else {{ lo = mid; }}
            }}
            hi
        }};

        let cushion = sound_cushion_for_n(n);
        let b_tgt_rat = BigRat::from_i128(((b_plan + cushion) * 10000.0).ceil() as i128, 10000);
        let b_tgt_f = b_tgt_rat.to_f64();
        println!(
            "  [sound n={{}}] b_plan={{:.4}} b_target={{:.4}} (cushion={{:.3}})",
            n, b_plan, b_tgt_f, cushion
        );

        // Build global descending-B ladder schedule: coarse rounds eliminate inner rounds & PddLadders!
        let coarse_targets: Vec<f64> = match n {{
            15 => vec![445.0, 395.0, 370.0],
            16 => vec![510.0, 460.0, 434.0],
            _ => Vec::new(),
        }};
        let mut round_targets: Vec<(BigRat, usize, f64)> = Vec::new();
        for &ct in &coarse_targets {{
            if ct > b_tgt_f + 3.0 {{
                round_targets.push((BigRat::from_int(ct as i128), 64, 100.0));
            }}
        }}
        round_targets.push((b_tgt_rat.clone(), 30, 100.0));

        // Certify one global round `(b_prior_glob -> b_round_rat)` with interval coarsening + adaptive splitting
        let certify_global_round = |g_idx: usize, b_prior_glob: Option<&BigRat>, b_round_rat: &BigRat, max_span: usize, max_w_ratio: f64| -> SoundGlobalRoundRat {{
            let trd = Instant::now();
            let b_prior_f = b_prior_glob.map(|q| q.to_f64());
            let b_round_f = b_round_rat.to_f64();
            let b_scen_cap_rat = BigRat::from_i128(((b_round_f - 0.005) * 10000.0).floor() as i128, 10000);
            let merge_lim = b_scen_cap_rat.to_f64() - 0.03;

            let can_merge = |ia: usize, ib: usize| -> bool {{
                let wl = base_ints[ia].0;
                let wh = base_ints[ib].1;
                let wl_f = wl.num as f64 / wl.den as f64;
                let wh_f = wh.num as f64 / wh.den as f64;
                if ib > ia && wh_f > max_w_ratio * wl_f {{
                    return false;
                }}
                let rpp_f = get_rpp_f(wl, wh);
                let schur = get_schur(wl, wh);
                let h_map: BTreeMap<usize, f64> = schur.iter().map(|e| (e.r, e.h_val.to_f64())).collect();
                for (&r, ads) in &active_by_r {{
                    let m = n - 1 - r;
                    let h_f = h_map[&r];
                    for &(a, d) in ads {{
                        let sm = n - a;
                        let f_cap: Vec<f64> = (1..=m).map(|j| rpp_f[&(j, (j - 1).min(sm))]).collect();
                        let (ok, _, bf, _) = solve_cell_float_chain(
                            &mu_grid, n, r, d, sm, h_f, &f_cap, m_th2, wl_f, wh_f, b_prior_f, merge_lim,
                            log_nq, &pdd_bonus_logs, &dmax_tab,
                        );
                        if !ok || bf > merge_lim {{
                            return false;
                        }}
                    }}
                }}
                let m = n - 1 - r_hi;
                let f_cap: Vec<f64> = (1..=m).map(|j| rpp_f[&(j, (j - 1).min(over_smax))]).collect();
                let (ok, _, bf, _) = solve_cell_float_chain(
                    &mu_grid, n, r_hi, over_d, over_smax, h_map[&r_hi], &f_cap, m_th2, wl_f, wh_f, b_prior_f, merge_lim,
                    log_nq, &pdd_bonus_logs, &dmax_tab,
                );
                ok && bf <= merge_lim
            }};

            let mut merged_ranges: Vec<(usize, usize)> = Vec::new();
            let mut idx = 0usize;
            while idx < base_ints.len() {{
                let mut best_end = idx;
                let max_end = (idx + max_span).min(base_ints.len() - 1);
                if idx < max_end && can_merge(idx, idx + 1) {{
                    best_end = idx + 1;
                    if max_end > idx + 1 {{
                        if can_merge(idx, max_end) {{
                            best_end = max_end;
                        }} else {{
                            let mut lo = idx + 2;
                            let mut hi = max_end - 1;
                            while lo <= hi {{
                                let mid = lo + (hi - lo) / 2;
                                if can_merge(idx, mid) {{ best_end = mid; lo = mid + 1; }} else {{ hi = mid - 1; }}
                            }}
                        }}
                    }}
                }}
                merged_ranges.push((idx, best_end));
                idx = best_end + 1;
            }}
            println!(
                "  [sound n={{}} R{{}}] bPrior={{:?}} -> B_round={{:.4}}: coarsened {{}} -> {{}} merged W-intervals",
                n, g_idx, b_prior_f, b_round_f, base_ints.len(), merged_ranges.len()
            );

            let try_certify_single = |ia: usize, ib: usize, lag_cache: &mut LagrangeCertCache| -> Result<SoundIntervalCertRat, String> {{
                let wl = base_ints[ia].0;
                let wh = base_ints[ib].1;
                let wlo_b = BigRat::from_i128(wl.num, wl.den);
                let whi_b = BigRat::from_i128(wh.num, wh.den);
                let wl_f = wl.num as f64 / wl.den as f64;
                let wh_f = wh.num as f64 / wh.den as f64;

                let hw_table = get_schur(wl, wh);
                let h_map: BTreeMap<usize, f64> = hw_table.iter().map(|e| (e.r, e.h_val.to_f64())).collect();
                let hw_idx_by_r: BTreeMap<usize, usize> = hw_table.iter().enumerate().map(|(i, e)| (e.r, i)).collect();

                let mut needed_js: BTreeSet<(usize, usize)> = BTreeSet::new();
                for (&r, ads) in &active_by_r {{
                    let m = n - 1 - r;
                    let f0_f: Vec<f64> = (1..=m).map(|j| stage0_f_f64(n, j)).collect();
                    let lp0 = eval_pool_log_plast_f64(&f0_f, true);
                    let lh = h_map[&r].ln();
                    for &(a, d_c) in ads {{
                        let b0_f = 0.5 * (n as f64) * ((d_c as f64).ln() - lh - lp0);
                        if b0_f <= b_scen_cap_rat.to_f64() - 0.15 {{
                            continue;
                        }}
                        let sm = n - a;
                        for j in 1..=m {{
                            needed_js.insert((j, (j - 1).min(sm)));
                        }}
                    }}
                }}
                {{
                    let m = n - 1 - r_hi;
                    let f0_f: Vec<f64> = (1..=m).map(|j| stage0_f_f64(n, j)).collect();
                    let lp0 = eval_pool_log_plast_f64(&f0_f, true);
                    let b0_f = 0.5 * (n as f64) * ((over_d as f64).ln() - h_map[&r_hi].ln() - lp0);
                    if b0_f > b_scen_cap_rat.to_f64() - 0.15 {{
                        for j in 1..=m {{
                            needed_js.insert((j, (j - 1).min(over_smax)));
                        }}
                    }}
                }}

                let mut rpp_table: Vec<crate::rpp_w::SoundRppEntryRat> = Vec::new();
                let mut rpp_idx_by_js: BTreeMap<(usize, usize), usize> = BTreeMap::new();
                let mut exact_rpp_f: BTreeMap<(usize, usize), f64> = get_rpp_f(wl, wh);
                for &(j, s_cap) in &needed_js {{
                    let entry = crate::rpp_w::certify_max_sound_rpp_tang_entry(
                        n, j, s_cap, r_den, &wlo_b, &whi_b,
                    );
                    let rf = entry.r_rad.to_f64();
                    exact_rpp_f.insert((j, s_cap), 4.0 * rf * rf);
                    let ridx = rpp_table.len();
                    rpp_table.push(entry);
                    rpp_idx_by_js.insert((j, s_cap), ridx);
                }}

                let mut merged_specs: Vec<(usize, usize, u64, usize)> = Vec::new();
                for (&r, ads) in &active_by_r {{
                    let grps = merge_cells_for_rank(
                        &mu_grid, n, r, ads, h_map[&r], &exact_rpp_f, m_th2, wl_f, wh_f,
                        b_prior_f, b_scen_cap_rat.to_f64() - 0.02, log_nq, &pdd_bonus_logs, &dmax_tab,
                    );
                    for (a_rep, d_c, sm) in grps {{
                        merged_specs.push((r, a_rep, d_c, sm));
                    }}
                }}

                for &(r, _, _, sm) in &merged_specs {{
                    let m = n - 1 - r;
                    for j in 1..=m {{
                        let key = (j, (j - 1).min(sm));
                        if !rpp_idx_by_js.contains_key(&key) {{
                            let entry = crate::rpp_w::certify_max_sound_rpp_tang_entry(
                                n, j, key.1, r_den, &wlo_b, &whi_b,
                            );
                            let ridx = rpp_table.len();
                            rpp_table.push(entry);
                            rpp_idx_by_js.insert(key, ridx);
                        }}
                    }}
                }}
                {{
                    let m = n - 1 - r_hi;
                    for j in 1..=m {{
                        let key = (j, (j - 1).min(over_smax));
                        if !rpp_idx_by_js.contains_key(&key) {{
                            let entry = crate::rpp_w::certify_max_sound_rpp_tang_entry(
                                n, j, key.1, r_den, &wlo_b, &whi_b,
                            );
                            let ridx = rpp_table.len();
                            rpp_table.push(entry);
                            rpp_idx_by_js.insert(key, ridx);
                        }}
                    }}
                }}

                let mut cell_chains: Vec<SoundCellChainRat> = Vec::with_capacity(merged_specs.len());
                let mut b_iv_max = BigRat::zero();
                for &(r, a_rep, d_c, sm) in &merged_specs {{
                    let hwi = hw_idx_by_r[&r];
                    let ch = certify_sound_cell_chain(
                        lag_cache, &mu_grid, n, r, a_rep, d_c, sm, hwi, &hw_table[hwi].h_val,
                        &rpp_idx_by_js, &rpp_table, m_th2, &wlo_b, &whi_b, b_prior_glob, &b_scen_cap_rat, b_round_rat,
                        &n_q, &facs, &dmax_tab, &pdd_bonus_logs,
                    )?;
                    let b_end = ch.steps.last().map(|s| s.next.b_stage.clone()).unwrap_or_else(|| ch.init_stage.b_stage.clone());
                    if b_end > b_iv_max {{ b_iv_max = b_end; }}
                    cell_chains.push(ch);
                }}

                let hwi_over = hw_idx_by_r[&r_hi];
                let mut overflow_cell = certify_sound_cell_chain(
                    lag_cache, &mu_grid, n, r_hi, r_hi + 1, over_d, over_smax, hwi_over, &hw_table[hwi_over].h_val,
                    &rpp_idx_by_js, &rpp_table, m_th2, &wlo_b, &whi_b, b_prior_glob, &b_scen_cap_rat, b_round_rat,
                    &n_q, &facs, &dmax_tab, &pdd_bonus_logs,
                )?;
                let b_ov = overflow_cell.steps.last().map(|s| s.next.b_stage.clone()).unwrap_or_else(|| overflow_cell.init_stage.b_stage.clone());
                if b_ov > b_iv_max {{ b_iv_max = b_ov; }}

                let mut used_rpp: BTreeSet<usize> = BTreeSet::new();
                let collect_used = |c: &SoundCellChainRat, set: &mut BTreeSet<usize>| {{
                    for rd in &c.rounds {{
                        for st in &rd.steps {{
                            for adv in &st.advances {{ set.insert(adv.rpp_idx); }}
                        }}
                    }}
                    for st in &c.steps {{
                        for adv in &st.advances {{ set.insert(adv.rpp_idx); }}
                    }}
                }};
                for c in &cell_chains {{ collect_used(c, &mut used_rpp); }}
                collect_used(&overflow_cell, &mut used_rpp);
                let mut new_rpp_table = Vec::with_capacity(used_rpp.len());
                let mut remap: BTreeMap<usize, usize> = BTreeMap::new();
                for &old_i in &used_rpp {{
                    remap.insert(old_i, new_rpp_table.len());
                    new_rpp_table.push(rpp_table[old_i].clone());
                }}
                let apply_remap = |c: &mut SoundCellChainRat| {{
                    for rd in &mut c.rounds {{
                        for st in &mut rd.steps {{
                            for adv in &mut st.advances {{ adv.rpp_idx = remap[&adv.rpp_idx]; }}
                        }}
                    }}
                    for st in &mut c.steps {{
                        for adv in &mut st.advances {{ adv.rpp_idx = remap[&adv.rpp_idx]; }}
                    }}
                }};
                for c in &mut cell_chains {{ apply_remap(c); }}
                apply_remap(&mut overflow_cell);

                Ok(SoundIntervalCertRat {{
                    w_lo: wl, w_hi: wh, b_scen: b_iv_max,
                    hw_table, rpp_table: new_rpp_table, cells: cell_chains, overflow_cell,
                }})
            }};

            let mut iv_certs_opt: Vec<Option<Vec<SoundIntervalCertRat>>> = vec![None; merged_ranges.len()];
            let iv_mu = Mutex::new(&mut iv_certs_opt);
            let next_iv = std::sync::atomic::AtomicUsize::new(0);
            let nw = workers_capped.min(merged_ranges.len().max(1));

            thread::scope(|s| {{
                for _ in 0..nw {{
                    s.spawn(|| loop {{
                        let iv_idx = next_iv.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if iv_idx >= merged_ranges.len() {{ break; }}
                        let (ia0, ib0) = merged_ranges[iv_idx];
                        let mut out_certs: Vec<SoundIntervalCertRat> = Vec::new();
                        let mut stack: Vec<(usize, usize)> = vec![(ia0, ib0)];
                        while let Some((ia, ib)) = stack.pop() {{
                            // Fresh LagrangeCertCache per (ia, ib) because end_c/end_e depend on (w_lo, w_hi)!
                            let mut lag_cache = LagrangeCertCache::new();
                            match try_certify_single(ia, ib, &mut lag_cache) {{
                                Ok(cert) => out_certs.push(cert),
                                Err(msg) => {{
                                    if ia < ib {{
                                        let mid = ia + (ib - ia) / 2;
                                        println!(
                                            "    [sound n={{}} R{{}}] iv {{}}/{{}} splitting [{{}}..={{}}] -> [{{}}..={{}}] + [{{}}..={{}}]: {{}}",
                                            n, g_idx, iv_idx + 1, merged_ranges.len(), ia, ib, ia, mid, mid + 1, ib, msg
                                        );
                                        stack.push((mid + 1, ib));
                                        stack.push((ia, mid));
                                    }} else {{
                                        panic!(
                                            "Single base interval [{{}}] failed exact certification (R{{}}): {{}}",
                                            ia, g_idx, msg
                                        );
                                    }}
                                }}
                            }}
                        }}
                        iv_mu.lock().unwrap()[iv_idx] = Some(out_certs);
                    }});
                }}
            }});

            let intervals: Vec<SoundIntervalCertRat> = iv_certs_opt.into_iter().flat_map(|x| x.unwrap()).collect();
            let b_scen_max = intervals.iter().map(|iv| iv.b_scen.clone()).max().unwrap();
            assert!(b_scen_max <= *b_round_rat);
            let n_cells: usize = intervals.iter().map(|iv| iv.cells.len()).sum();
            let n_rpp: usize = intervals.iter().map(|iv| iv.rpp_table.len()).sum();
            let n_inner: usize = intervals.iter().flat_map(|iv| iv.cells.iter()).filter(|c| !c.rounds.is_empty()).count();
            let n_steps: usize = intervals.iter().map(|iv| {{
                iv.cells.iter().map(count_steps_in_cell).sum::<usize>() + count_steps_in_cell(&iv.overflow_cell)
            }}).sum();
            let n_splits: usize = intervals.iter().map(|iv| {{
                iv.cells.iter().map(count_splits_in_cell).sum::<usize>() + count_splits_in_cell(&iv.overflow_cell)
            }}).sum();
            println!(
                "  [sound n={{}} R{{}}] DONE b_scen={{:.4}} <= {{:.4}} ints={{}} cells={{}} rpp={{}} inner_rds={{}} steps={{}} splits={{}} ({{:.2}}s)",
                n, g_idx, b_scen_max.to_f64(), b_round_f, intervals.len(), n_cells, n_rpp, n_inner, n_steps, n_splits, trd.elapsed().as_secs_f64()
            );
            SoundGlobalRoundRat {{
                b_scen: b_scen_max,
                b_round: b_round_rat.clone(),
                intervals,
            }}
        }};

        if probe_only {{
            println!(
                "PROBE n={{}} k={{}} r_hi={{}} b_s1={{:.4}} b_plan={{:.4}} b_target={{:.4}} rounds={{}} elapsed_s={{:.2}}",
                n, n + 1, r_hi, b_s1_max, b_plan, b_tgt_f, round_targets.len(), tn.elapsed().as_secs_f64()
            );
            continue;
        }}

        let mut global_rounds: Vec<SoundGlobalRoundRat> = Vec::with_capacity(round_targets.len());
        let mut prev_b: Option<BigRat> = None;
        for (g_idx, (b_rd, max_span, max_w_ratio)) in round_targets.iter().enumerate() {{
            let rd = certify_global_round(g_idx, prev_b.as_ref(), b_rd, *max_span, *max_w_ratio);
            prev_b = Some(rd.b_round.clone());
            global_rounds.push(rd);
        }}

        let tot_ints: usize = global_rounds.iter().map(|rd| rd.intervals.len()).sum();
        let tot_cells: usize = global_rounds.iter().flat_map(|rd| rd.intervals.iter()).map(|iv| iv.cells.len()).sum();
        let tot_rpp: usize = global_rounds.iter().flat_map(|rd| rd.intervals.iter()).map(|iv| iv.rpp_table.len()).sum();
        let tot_splits: usize = global_rounds.iter().flat_map(|rd| rd.intervals.iter()).map(|iv| {{
            iv.cells.iter().map(count_splits_in_cell).sum::<usize>() + count_splits_in_cell(&iv.overflow_cell)
        }}).sum();
        let b_scen_final = global_rounds.last().unwrap().b_scen.to_f64();

        let lean_src = emit_staged_cells_w17_sound_lean(
            n, r_hi, d_val, &facs, &n_q, &b_tgt_rat, &calc_meta, &global_rounds,
        );
        let target_path = out_dir.join(format!("StagedCellsW17Sound{{}}.lean", n + 1));
        let nlines = lean_src.lines().count();
        let nbytes = lean_src.len();
        fs::write(&target_path, lean_src).unwrap();
        println!(
            "EMITTED file={{}} n={{}} k={{}} r_hi={{}} rounds={{}} b_scen={{:.4}} b_target={{:.4}} ints={{}} cells={{}} rpp={{}} splits={{}} bytes={{}} lines={{}} elapsed_s={{:.2}}",
            target_path.display(), n, n + 1, r_hi, global_rounds.len(), b_scen_final, b_tgt_rat.to_f64(),
            tot_ints, tot_cells, tot_rpp, tot_splits, nbytes, nlines, tn.elapsed().as_secs_f64()
        );
    }}
}}
"""


def main() -> None:
    ap = argparse.ArgumentParser(
        description=(
            "Emit 100%-sound, zero-hcell, zero-hcone W17Quartic certificates for k = 16, 17 "
            "(StagedCellsW17Sound16.lean, StagedCellsW17Sound17.lean)."
        )
    )
    ap.add_argument("--k", type=int, nargs="+", default=None, help="Runner counts k in {16, 17}")
    ap.add_argument("--n", type=int, nargs="+", default=None, help="Dimensions n in {15, 16}")
    ap.add_argument("--cushion-15", type=float, default=0.82, help="B_target slack for n=15 (k=16, target <= 356.85)")
    ap.add_argument("--cushion-16", type=float, default=4.30, help="B_target slack for n=16 (k=17, target <= 421.10)")
    ap.add_argument("--m-h", type=int, default=12, help="Legacy grid M_H (unused in 30-tangent .tang mode)")
    ap.add_argument("--m-q", type=int, default=1024, help="Legacy grid M_q (unused in 30-tangent .tang mode)")
    ap.add_argument("--m-th2", type=int, default=64, help="Stage-2 th2QuarticW grid M_th2 (default: 64)")
    ap.add_argument("--r-den", type=int, default=8000, help="R++ radius denominator (default: 8000)")
    ap.add_argument("--workers", type=int, default=4, help="Parallel solver threads (<= 6; default: 4)")
    ap.add_argument("--probe", action="store_true", help="Probe exact bounds without emitting Lean files")
    ap.add_argument("--out-dir", type=Path, default=SIEVE_DIR, help="Output directory (default: LonelyRunner/Sieve)")
    args = ap.parse_args()

    workers = max(1, min(args.workers, 6))
    if args.k is not None:
        ns = [k - 1 for k in args.k]
    elif args.n is not None:
        ns = list(args.n)
    else:
        ns = [15, 16]

    for n in ns:
        if n not in (15, 16):
            raise SystemExit(f"Unsupported n={n} (k={n+1}); expected n in {{15, 16}} (k in {{16, 17}})")

    t0 = time.time()
    genum_by_n: Dict[int, List[Tuple[int, int, int]]] = {}
    cone_v3_by_n: Dict[int, List[Tuple[int, int, int]]] = {}
    calc_by_n: Dict[int, List[Tuple[str, bool, int, int, int, int, int, int, str]]] = {}
    bundle_by_n: Dict[int, Tuple[int, List[int]]] = {}

    for n in ns:
        genum_by_n[n] = load_deg2_caps_for_n(n)
        cone_v3_by_n[n] = parse_sc_cap_cone_v3(n)
        calc_by_n[n] = synthesize_quartic_calc_table_for_n(n)
        bundle_by_n[n] = load_audited_bundle_for_n(n)
        d_val, ps = bundle_by_n[n]
        print(
            f"[emit_w17_sound_k16_17] n={n} (k={n+1}): deg2={len(genum_by_n[n])}, "
            f"scCapConeV3={len(cone_v3_by_n[n])}, calcCerts={len(calc_by_n[n])}, "
            f"bundle D={d_val} ({len(ps)} primes, p_max={ps[-1]})",
            flush=True,
        )

    cushion_by_n = {15: args.cushion_15, 16: args.cushion_16}
    staged_patch = build_staged_sound_patch(
        genum_by_n=genum_by_n,
        cone_v3_by_n=cone_v3_by_n,
        calc_by_n=calc_by_n,
        bundle_by_n=bundle_by_n,
        cushion_by_n=cushion_by_n,
        m_h=args.m_h,
        m_q=args.m_q,
        m_th2=args.m_th2,
        r_den=args.r_den,
    )

    env = os.environ.copy()
    cargo_bin = str(Path.home() / ".cargo" / "bin")
    env["PATH"] = f"{cargo_bin}:{env.get('PATH', '')}"

    with tempfile.TemporaryDirectory(prefix="lr_wbounds_sound_k16_17_") as tmp:
        wb_copy = Path(tmp) / "wbounds"
        shutil.copytree(
            WBOUNDS_DIR,
            wb_copy,
            ignore=shutil.ignore_patterns("target"),
        )

        # 1. Patch metric.rs
        metric_rs = wb_copy / "src" / "metric.rs"
        metric_rs.write_text(patch_metric_rs(metric_rs.read_text(encoding="utf-8")), encoding="utf-8")

        # 2. Patch rpp_w.rs
        rpp_rs = wb_copy / "src" / "rpp_w.rs"
        rpp_txt = rpp_rs.read_text(encoding="utf-8")
        rpp_anchor = "        Metric::Mix70_50 => {"
        assert rpp_anchor in rpp_txt, "rpp_w.rs anchor not found"
        rpp_txt = rpp_txt.replace(
            rpp_anchor,
            '        Metric::Mix50_25 => {\n            panic!("use certify_max_sound_rpp_entry");\n        }\n'
            + rpp_anchor,
            1,
        )
        rpp_rs.write_text(rpp_txt + "\n" + RPP_SOUND_QUARTIC_PATCH, encoding="utf-8")

        # 3. Patch schur_w.rs
        schur_rs = wb_copy / "src" / "schur_w.rs"
        schur_txt = schur_rs.read_text(encoding="utf-8")
        schur_anchor = "        Metric::Mix70_100 | Metric::Mix70_50 => &["
        assert schur_anchor in schur_txt, "schur_w.rs anchor not found"
        schur_txt = schur_txt.replace(
            schur_anchor,
            "        Metric::Mix70_100 | Metric::Mix70_50 | Metric::Mix50_25 => &[",
            1,
        )
        schur_rs.write_text(schur_txt, encoding="utf-8")

        # 4. Patch staged_lin.rs
        sl_rs = wb_copy / "src" / "staged_lin.rs"
        sl_patched = patch_staged_lin_vor2d(sl_rs.read_text(encoding="utf-8"))
        sl_rs.write_text(sl_patched + "\n" + staged_patch, encoding="utf-8")

        # 5. Wire `emit-w17-sound` subcommand into main.rs
        main_rs = wb_copy / "src" / "main.rs"
        main_txt = main_rs.read_text(encoding="utf-8")
        needle = '"pick-primes" => staged_w::run_cli_pick_primes(&args[2..]),'
        assert needle in main_txt, "Unexpected tools/wbounds/src/main.rs layout"
        dispatch = (
            needle
            + '\n        "emit-w17-sound" => {\n'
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
            + "            staged_lin::run_cli_emit_w17_sound(&ns, &out_dir, workers, probe);\n"
            + "        },"
        )
        main_rs.write_text(main_txt.replace(needle, dispatch, 1), encoding="utf-8")

        print("[emit_w17_sound_k16_17] Compiling patched lr-wbounds in scratch dir...", flush=True)
        subprocess.run(["cargo", "build", "--release"], cwd=wb_copy, env=env, check=True)
        bin_path = wb_copy / "target" / "release" / "lr-wbounds"

        cmd = [
            str(bin_path),
            "emit-w17-sound",
            "--n",
            *[str(n) for n in ns],
            "--out-dir",
            str(args.out_dir),
            "--workers",
            str(workers),
        ]
        if args.probe:
            cmd.append("--probe")

        print(f"[emit_w17_sound_k16_17] Running: {' '.join(cmd)}", flush=True)
        subprocess.run(cmd, cwd=REPO_ROOT, env=env, check=True)

    print(f"[emit_w17_sound_k16_17] Done in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
