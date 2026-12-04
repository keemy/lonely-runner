#!/usr/bin/env python3
"""
Lowered Prime Floors (`p >= 163..211`) & Screened Prime-Power (`q^e`) Stage-2 Track A Certificates
==================================================================================================

Reads `scripts/staged_cells_data.json` (using its exact Stage-1 `strict_PB_Dmax` priors, cell
tables, sharp `M_n`, `D_max`, and `PB -> PD` T8 mechanics from `build_staged_cells.py`) and
builds & pure-`Fraction`-verifies lowered-floor prime lists, `log_bound_of_cert_sub` certificates,
and stage-wise cell-coupled `checkPDWitnessCellSharp` witnesses for Stage 2 Track A (`Strict -> PD`,
zero `hcoloop`) at `k = 18, 19, 20` (`n = 17, 18, 19`):

  * `k = 18` (`n = 17`, `B_target = 542.2157`):
      - `p >= 173` on `baseLcm 17` (`12252240`) and `D_17` (`1764322560`, Silver tail `[173..701]`)
      - `p >= 173` and `p >= 257` with screened `q^e = 289` (`17^2`, adding `* 17` via `Nat.lcm`)
  * `k = 19` (`n = 18`, `B_target = 632.0334` / `632.8584`):
      - `C.2 + W` floor `p >= 163` on `baseLcm 18` (`232792560`) and `D_18` (`33522128640`)
      - `ell = 16 W` floor `p >= 211` on `baseLcm 18` and `D_18`
      - `p >= 211` and `p >= 331` with screened `361` (`19^2`) + `289` (`17^2`)
      - `p >= 331` with screened `361` (`19^2`) + `289` (`17^2`) + `343` (`7^3`)
  * `k = 20` (`n = 19`, `B_target = 730.3239`):
      - Mid-floor `p >= 211` on `baseLcm 19` (`232792560`) and `D_19` (`1005663859200`, `p_max < 1025`)

Emits `LonelyRunner/Sieve/StagedPrimeFloors.lean` (importing `LonelyRunner.Sieve.StagedCells`,
purely kernel-checked via `decide +kernel`, zero `sorry`, zero `native_decide`).

Usage:
    python3 scripts/build_prime_floors.py
    python3 scripts/build_prime_floors.py --verify
    python3 scripts/build_prime_floors.py --verify-only
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import json
import math
import os
import re
import sys
import textwrap
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.dirname(SCRIPT_DIR)
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import build_staged_cells as bsc  # noqa: E402

DEFAULT_WORKERS = min(4, max(1, (os.cpu_count() or 4) // 2))
DEFAULT_JSON = os.path.join(SCRIPT_DIR, "staged_cells_data.json")
DEFAULT_LEAN = os.path.join(REPO_ROOT, "LonelyRunner", "Sieve", "StagedPrimeFloors.lean")

NWORD = {
    17: "Seventeen",
    18: "Eighteen",
    19: "Nineteen",
}

BASE_PRIMES = {
    17: [2, 3, 5, 7, 11, 13, 17],
    18: [2, 3, 5, 7, 11, 13, 17, 19],
    19: [2, 3, 5, 7, 11, 13, 17, 19],
}

# Exact specification of all Stage 2 Track A (`Strict -> PD`, zero `hcoloop`) variants:
#   (n, div_label, extra_qpow, p_min, note)
FLOOR_SPECS: List[Tuple[int, str, Tuple[int, ...], int, str]] = [
    # k = 18 (n = 17)
    (17, "baseLcm", (), 173, "k=18 Silver/W floor p >= 173 (baseLcm 17)"),
    (17, "D_forced", (), 173, "k=18 Silver/W floor p >= 173 (D_17, Silver tail [173..701])"),
    (17, "baseLcm", (289,), 173, "k=18 floor p >= 173 + screened 17^2 = 289 (baseLcm 17)"),
    (17, "D_forced", (289,), 173, "k=18 floor p >= 173 + screened 17^2 = 289 (D_17)"),
    (17, "baseLcm", (289,), 257, "k=18 TightOrbit floor p >= 257 + screened 17^2 = 289 (baseLcm 17)"),
    (17, "D_forced", (289,), 257, "k=18 TightOrbit floor p >= 257 + screened 17^2 = 289 (D_17)"),
    # k = 19 (n = 18)
    (18, "baseLcm", (), 163, "k=19 C.2+W floor p >= 163 (baseLcm 18)"),
    (18, "D_forced", (), 163, "k=19 C.2+W floor p >= 163 (D_18)"),
    (18, "baseLcm", (), 211, "k=19 ell=16 W floor p >= 211 (baseLcm 18)"),
    (18, "D_forced", (), 211, "k=19 ell=16 W floor p >= 211 (D_18)"),
    (18, "baseLcm", (361, 289), 211, "k=19 ell=16 W floor p >= 211 + screened 19^2, 17^2 (baseLcm 18)"),
    (18, "D_forced", (361, 289), 211, "k=19 ell=16 W floor p >= 211 + screened 19^2, 17^2 (D_18)"),
    (18, "baseLcm", (361, 289), 331, "k=19 TightOrbit p >= 331 + screened 19^2, 17^2 (baseLcm 18)"),
    (18, "D_forced", (361, 289), 331, "k=19 TightOrbit p >= 331 + screened 19^2, 17^2 (D_18)"),
    (18, "baseLcm", (361, 289, 343), 331, "k=19 TightOrbit p >= 331 + screened 19^2, 17^2, 7^3 (baseLcm 18)"),
    (18, "D_forced", (361, 289, 343), 331, "k=19 TightOrbit p >= 331 + screened 19^2, 17^2, 7^3 (D_18)"),
    # k = 20 (n = 19)
    (19, "baseLcm", (), 211, "k=20 mid-floor p >= 211 (baseLcm 19, p_max < 1025)"),
    (19, "D_forced", (), 211, "k=20 mid-floor p >= 211 (D_19, p_max < 1025)"),
]


def ctx_key_str(n: int, div_label: str, extra_qpow: Tuple[int, ...]) -> str:
    div_tag = "base" if div_label == "baseLcm" else "forced"
    if not extra_qpow:
        return f"{n}_{div_tag}"
    return f"{n}_{div_tag}_q" + "_".join(str(q) for q in extra_qpow)


def prime_list_ident(n: int, div_label: str, extra_qpow: Tuple[int, ...], p_min: int) -> str:
    nw = NWORD[n]
    div_tag = "base" if div_label == "baseLcm" else "forced"
    q_part = "" if not extra_qpow else "_q" + "_".join(str(q) for q in extra_qpow)
    return f"primes{nw}StrictPD_{div_tag}{q_part}_B{p_min}"


def endpoint_suffix(n: int, div_label: str, extra_qpow: Tuple[int, ...], p_min: int) -> str:
    q_part = "" if not extra_qpow else "_q" + "_".join(str(q) for q in extra_qpow)
    return f"{n}_{div_label}{q_part}_B{p_min}"


def lcm_with_extras(D_base: int, extra_qpow: Sequence[int]) -> int:
    D_val = D_base
    for q in extra_qpow:
        D_val = math.lcm(D_val, q)
    return D_val


def _compute_context(
    task: Tuple[int, str, Tuple[int, ...], Dict[str, Any]]
) -> Tuple[Tuple[int, str, Tuple[int, ...]], Dict[str, Any]]:
    """
    Build (or load from staged_cells_data.json) the Stage-2 Track A context for
    (n, div_label, extra_qpow). Recomputes exact Stage-2 trace whenever extra_qpow != ()
    so diff_D and PD windows remain exact and verified.
    """
    n, div_label, extra_qpow, case_data = task
    dd = case_data["stage2_PB_PD"]["strict_PB_to_PD"][div_label]
    D_base = int(dd["divisor_D"])
    D_val = lcm_with_extras(D_base, extra_qpow)
    M_n_rat = Fraction(*case_data["sharp_M"]["M_n"])
    B0_rat = Fraction(*dd["B0_PB"])

    if not extra_qpow:
        ctx = {
            "n": n,
            "div_label": div_label,
            "extra_qpow": list(extra_qpow),
            "reused_from_staged_cells": True,
            "D_base": D_base,
            "D_val": D_val,
            "B0_PB": dd["B0_PB"],
            "a_stage2": dd["a_stage2"],
            "B_scen": dd["B_scen"],
            "B_target": dd["B_target"],
            "cells": dd["cells"],
            "base_cells": dd["cells"],
            "base_B_scen": dd["B_scen"],
            "stage_trace": dd["stage_trace"],
            "M_n": case_data["sharp_M"]["M_n"],
        }
        return (n, div_label, extra_qpow), ctx

    # Recompute exact Schur H_map and DP cells for n
    H_map: Dict[int, Fraction] = {}
    for r in range(3, 10):
        if n in bsc.HTAB_LEAN_QP and r in bsc.HTAB_LEAN_QP[n]:
            H_map[r] = bsc.HTAB_LEAN_QP[n][r]
        else:
            H_map[r], _ = bsc.solve_schur_amgm_cert(n, r)
    dp_list: List[Tuple[int, int, int]] = []
    for r in range(4, 9):
        for a_supp in range(r + 1, n + 1):
            mp, _ = bsc.max_surviving_prod_dp(n, r, a_supp)
            if mp > 0:
                dp_list.append((r, a_supp, min(mp, bsc.gFull(r, a_supp))))

    cells_active_ext = bsc.expand_tier_b_cells(n, dp_list, H_map)
    cells_f_act = [(r, a, Dc, float(Hr), float(fl)) for (r, a, Dc, Hr, fl) in cells_active_ext]
    init_cells = case_data["stage1_PB"]["strict_dmax_cells"]
    a_init_sub = case_data["shifts"]["a_strict_dmax"]
    a_rpp128 = case_data["shifts"]["a_rpp_M128"]
    dmax_tab = bsc.exact_D_max_table(n)
    M_n_f = float(M_n_rat)

    bt_plan, _ = bsc.solve_stage2_t8_plan(
        n, cells_f_act, a_init_sub, a_rpp128, float(B0_rat), D_val, 12, M_n_f
    )
    cushion = 0.02
    while True:
        B_tgt_try = bt_plan + cushion
        trace, a_opt, worst_req = bsc.build_exact_t8_trace(
            n, cells_active_ext, cells_f_act, init_cells, a_init_sub, a_rpp128,
            B0_rat, B_tgt_try, D_val, 12, M_n_rat,
        )
        cell_pd_certs = [
            bsc.evaluate_cell_exact(n, r, a, Dc, Hr, a_opt, last_F_floor=fl)
            for (r, a, Dc, Hr, fl) in cells_active_ext
        ]
        B_scen_rat = max(Fraction(*c["B_prime"]) for c in cell_pd_certs)
        B_scen_f = float(B_scen_rat)
        B_target_f = max(B_scen_f, worst_req + 0.002)
        B_target_rat = max(
            B_scen_rat,
            Fraction(int(math.ceil(B_target_f * 10000)), 10000),
        )
        if B_target_f <= B_tgt_try + 1e-6 or cushion > 0.5:
            break
        cushion += 0.03

    for st in trace:
        lam_st = st.pop("_lam_list_rat")
        dwits: List[Dict[str, Any]] = []
        for j in range(1, n - 3):
            a_j = st["a_next"][j - 1]
            if a_j <= st["a_prev"][j - 1]:
                continue
            for k in range(2, n - j + 1):
                if bsc.t3w_ok_Q(n, j, k, a_j):
                    continue
                e = n - k
                if e < len(dmax_tab):
                    dw = bsc.try_build_dmax_witness_cell(
                        n, j, k, a_j, dmax_tab[e], M_n_rat, lam_st, B_target_rat
                    )
                    if dw is not None:
                        dwits.append(dw)
        st["dmax_witnesses"] = dwits

    ctx = {
        "n": n,
        "div_label": div_label,
        "extra_qpow": list(extra_qpow),
        "reused_from_staged_cells": False,
        "D_base": D_base,
        "D_val": D_val,
        "B0_PB": [B0_rat.numerator, B0_rat.denominator],
        "a_stage2": a_opt,
        "B_scen": [B_scen_rat.numerator, B_scen_rat.denominator],
        "B_target": [B_target_rat.numerator, B_target_rat.denominator],
        "cells": cell_pd_certs,
        "base_cells": dd["cells"],
        "base_B_scen": dd["B_scen"],
        "stage_trace": trace,
        "M_n": case_data["sharp_M"]["M_n"],
    }
    return (n, div_label, extra_qpow), ctx


def _build_floor_variant(
    task: Tuple[int, Tuple[int, str, Tuple[int, ...], int, str], Dict[str, Any]]
) -> Tuple[int, Dict[str, Any]]:
    idx, spec, ctx = task
    n, div_label, extra_qpow, p_min, note = spec
    D_val = int(ctx["D_val"])
    B_target_rat = Fraction(*ctx["B_target"])
    M_n_rat = Fraction(*ctx["M_n"])
    trace = ctx["stage_trace"]

    pl = bsc.greedy_prime_list(B_target_rat, D_val, p_min)
    cert_t = tuple(pl["cert_sub"])
    assert bsc.verify_log_bound_cert_sub(B_target_rat, D_val, pl["primes"], cert_t)

    N_sqf = bsc.BASE_PRIMES_PROD[n]
    for p in pl["primes"]:
        N_sqf *= p

    pd_stages: List[Dict[str, Any]] = []
    total_wits = 0
    for st in trace:
        lam_st = bsc.deserialize_lam_list(st["lam_list"])
        B_stage_rat = Fraction(*st["B_prior"])
        skip_jk = [(dw["j"], dw["k"]) for dw in st["dmax_witnesses"]]
        wits = bsc.build_pd_witnesses_for_stage(
            n, st["a_prev"], st["a_next"], B_stage_rat, lam_st, pl["primes"],
            M_n_rat=M_n_rat, skip_jk=skip_jk,
        )
        pd_stages.append({"stage": st["stage"], "witnesses": wits})
        total_wits += len(wits)

    pl["pd_stages"] = pd_stages
    pl["num_t3w_failing_jk"] = total_wits
    pl["N_sqf"] = N_sqf

    variant = {
        "n": n,
        "k": n + 1,
        "div_label": div_label,
        "extra_qpow": list(extra_qpow),
        "p_min": p_min,
        "note": note,
        "ctx_key": ctx_key_str(n, div_label, extra_qpow),
        "pname": prime_list_ident(n, div_label, extra_qpow, p_min),
        "ep_suf": endpoint_suffix(n, div_label, extra_qpow, p_min),
        "D_base": ctx["D_base"],
        "D_val": D_val,
        "B_target": ctx["B_target"],
        "B_scen": ctx["B_scen"],
        "B_target_float": round(float(B_target_rat), 4),
        "pl": pl,
    }
    return idx, variant


def verify_context_pure_fraction(ctx: Dict[str, Any], init_cells: Sequence[Dict[str, Any]]) -> Tuple[int, int]:
    """Verify every cell, pool, lamList, and DmaxWitness of a Stage-2 context in pure Fraction/int."""
    n = int(ctx["n"])
    D_base = int(ctx["D_base"])
    D_val = int(ctx["D_val"])
    extra_qpow = [int(q) for q in ctx["extra_qpow"]]
    assert D_val == lcm_with_extras(D_base, extra_qpow)
    B0_rat = Fraction(*ctx["B0_PB"])
    B_scen_rat = Fraction(*ctx["B_scen"])
    B_target_rat = Fraction(*ctx["B_target"])
    assert B_scen_rat <= B_target_rat
    M_n_rat = Fraction(*ctx["M_n"])
    dmax_tab = bsc.exact_D_max_table(n)

    cells_checked = 0
    dmax_checked = 0

    def check_cells(cells: Sequence[Dict[str, Any]], B_lim: Fraction) -> None:
        nonlocal cells_checked
        for c in cells:
            r = int(c["r"])
            m = int(c["m"])
            H_r = Fraction(c["H_r"][0], c["H_r"][1])
            X = Fraction(4 * n * n * int(c["D_cell"])) / H_r
            assert X == Fraction(int(c["X"][0]), int(c["X"][1]))
            Fs = [Fraction(int(x[0]), int(x[1])) for x in c["Fs"]]
            ds = [Fraction(int(x[0]), int(x[1])) for x in c["ds"]]
            B_prime = Fraction(c["B_prime"][0], c["B_prime"][1])
            cert = (c["cert"][0], c["cert"][1], Fraction(c["cert"][2][0], c["cert"][2][1]))
            assert bsc.checkCellFinal(n, r, m, X, Fs, ds, B_prime, B_lim, cert)
            cells_checked += 1

    check_cells(ctx["cells"], B_scen_rat)
    cur_cells = init_cells
    prev_B_prior = B0_rat
    trace = ctx["stage_trace"]
    assert len(trace) >= 1
    for st_idx, st in enumerate(trace):
        assert st["stage"] == st_idx
        if st_idx > 0:
            assert st["a_prev"] == trace[st_idx - 1]["a_next"]
        B_prior_st = Fraction(*st["B_prior"])
        if st_idx == 0:
            assert B_prior_st == B0_rat
        else:
            assert B_prior_st <= prev_B_prior
            if "stage_cells" in st:
                check_cells(st["stage_cells"], B_prior_st)
                max_bp = max(Fraction(*c["B_prime"]) for c in st["stage_cells"])
                assert B_prior_st >= max_bp
                cur_cells = st["stage_cells"]
            else:
                assert B_prior_st == prev_B_prior
        prev_B_prior = B_prior_st
        lam_st = bsc.deserialize_lam_list(st["lam_list"])
        bsc._check_lam_list_against_cells(cur_cells, lam_st)
        Fs_p = [bsc.flagFdelta(n, j, st["a_prev"][j - 1]) for j in range(1, n)]
        assert Fs_p == [Fraction(int(x[0]), int(x[1])) for x in st["Fs_prev"]]
        ds_p = [Fraction(int(x[0]), int(x[1])) for x in st["ds_prev"]]
        assert bsc.checkPool(Fs_p, ds_p)
        gp = bsc.gammaFromPool(n, ds_p)
        assert gp == Fraction(int(st["gamma_prev"][0]), int(st["gamma_prev"][1]))
        inv_g = (Fraction(1) / (gp * bsc.flagK(n))) ** n
        assert inv_g == Fraction(int(st["inv_gamma_kn_pow_n"][0]), int(st["inv_gamma_kn_pow_n"][1]))
        for j, a_val in enumerate(st["a_next"][: n - 4], 1):
            assert a_val >= st["a_prev"][j - 1]
            assert all(bsc.RppAllOK(2, n, j, s, a_val, 64) or bsc.RppAllOK(2, n, j, s, a_val, 128) for s in range(0, j))
        for dw in st["dmax_witnesses"]:
            j_dw, k_dw = dw["j"], dw["k"]
            assert n - k_dw < len(dmax_tab) and dw["Dmax"] == dmax_tab[n - k_dw]
            F_dw = Fraction(int(dw["F"][0]), int(dw["F"][1]))
            eta_dw = Fraction(int(dw["etaSq"][0]), int(dw["etaSq"][1]))
            assert F_dw == bsc.flagFdelta(n, j_dw, dw["a"]) and eta_dw == Fraction(1)
            assert dw["a"] == st["a_next"][j_dw - 1]
            u_cert = (dw["u_cert"][0], dw["u_cert"][1], Fraction(*dw["u_cert"][2]))
            assert bsc.verify_dmax_witness_cell_sharp(
                n, j_dw, k_dw, dw["Dmax"], M_n_rat, F_dw, eta_dw, lam_st, B_target_rat, u_cert
            )
            dmax_checked += 1
    assert trace[-1]["a_next"][: n - 4] == ctx["a_stage2"]
    return cells_checked, dmax_checked


def verify_variant_pure_fraction(variant: Dict[str, Any], ctx: Dict[str, Any]) -> Tuple[int, int]:
    """Verify prime cert, basePDPrimes, and all stage PDWitnesses in pure Fraction/int."""
    n = int(variant["n"])
    D_val = int(variant["D_val"])
    B_target_rat = Fraction(*variant["B_target"])
    M_n_rat = Fraction(*ctx["M_n"])
    pl = variant["pl"]

    primes = pl["primes"]
    assert primes == sorted(primes) and len(primes) == len(set(primes))
    assert primes[0] >= variant["p_min"]
    for p in primes:
        assert bsc.is_prime(p) and (D_val % p != 0)
    for bp in BASE_PRIMES[n]:
        assert bsc.is_prime(bp) and (D_val % bp == 0)

    cert_sub = tuple(pl["cert_sub"])
    assert bsc.verify_log_bound_cert_sub(B_target_rat, D_val, primes, cert_sub)

    N_sqf = bsc.BASE_PRIMES_PROD[n]
    for p in primes:
        N_sqf *= p
    assert N_sqf == int(pl["N_sqf"])

    trace = ctx["stage_trace"]
    st_map = {x["stage"]: x["witnesses"] for x in pl["pd_stages"]}
    pd_checked = 0
    for st in trace:
        st_idx = st["stage"]
        assert st_idx in st_map
        wit_map = {(w["j"], w["k"]): w for w in st_map[st_idx]}
        dw_map = {(dw["j"], dw["k"]): dw for dw in st["dmax_witnesses"]}
        B_prior_st = Fraction(*st["B_prior"])
        lam_st = bsc.deserialize_lam_list(st["lam_list"])
        for j in range(1, n - 3):
            a_prev_j = st["a_prev"][j - 1]
            a_next_j = st["a_next"][j - 1]
            if a_next_j <= a_prev_j:
                continue
            for k in range(2, n - j + 1):
                if not bsc.t3w_ok_Q(n, j, k, a_next_j):
                    if (j, k) in dw_map:
                        continue
                    assert (j, k) in wit_map
                    w = wit_map[(j, k)]
                    G_p = Fraction(w["G_p"][0], w["G_p"][1])
                    u_cert = (w["u_cert"][0], w["u_cert"][1], Fraction(*w["u_cert"][2]))
                    pd_cert = tuple(w["pd_cert"])
                    assert bsc.verify_pd_witness_cell_sharp(
                        n, j, k, a_next_j, B_prior_st, M_n_rat, lam_st, N_sqf, G_p, u_cert, pd_cert
                    )
                    pd_checked += 1
    return 1, pd_checked


# ==============================================================================
# Lean Emitter for LonelyRunner/Sieve/StagedPrimeFloors.lean
# ==============================================================================


def fmt_rat(num: Any, den: Any) -> str:
    n = int(num)
    d = int(den)
    if d == 1:
        return f"({n} : ℚ)"
    return f"({n} : ℚ) / {d}"


def fmt_rat_pair(pair: Sequence[Any]) -> str:
    return fmt_rat(pair[0], pair[1])


def fmt_cell_row(c: Dict[str, Any], indent: str = "  ") -> str:
    fs_s = ", ".join(fmt_rat_pair(x) for x in c["Fs"])
    ds_s = ", ".join(fmt_rat_pair(x) for x in c["ds"])
    x_s = fmt_rat_pair(c["X"])
    bp_s = fmt_rat_pair(c["B_prime"])
    cm, ct, cr = c["cert"]
    cert_s = f"⟨{cm}, {ct}, {fmt_rat_pair(cr)}⟩"
    return f"{indent}⟨{c['r']}, {c['m']}, {c['D_cell']}, {x_s}, [{fs_s}], [{ds_s}], {bp_s}, {cert_s}⟩"


def fmt_pd_witness(w: Dict[str, Any], indent: str = "  ") -> str:
    gp = fmt_rat_pair(w["G_p"])
    um, ut, ur = w["u_cert"]
    ucert = f"⟨{um}, {ut}, {fmt_rat_pair(ur)}⟩"
    mpd, kpd, cpd, dpd = w["pd_cert"]
    return f"{indent}⟨{w['j']}, {w['k']}, {w['a']}, {gp}, {ucert}, {mpd}, {kpd}, {cpd}, {dpd}⟩"


def fmt_dmax_witness(w: Dict[str, Any], indent: str = "  ") -> str:
    f_s = fmt_rat_pair(w["F"])
    eta_s = fmt_rat_pair(w["etaSq"])
    um, ut, ur = w["u_cert"]
    ucert = f"⟨{um}, {ut}, {fmt_rat_pair(ur)}⟩"
    return f"{indent}⟨{w['j']}, {w['k']}, {w['a']}, {w['Dmax']}, {f_s}, {eta_s}, {ucert}⟩"


def fmt_lam_list(lam_list: Sequence[Any]) -> str:
    items = [f"({int(r)}, {fmt_rat_pair(pair)})" for r, pair in lam_list]
    return "[" + ", ".join(items) + "]"


def fmt_list_wrapped(items: Sequence[int], per_line: int = 16, indent: str = "  ") -> str:
    if not items:
        return "[]"
    lines = []
    for i in range(0, len(items), per_line):
        chunk = ", ".join(str(x) for x in items[i : i + per_line])
        lines.append(indent + chunk)
    return "[\n" + ",\n".join(lines) + "]"


def emit_pred_list_check(
    thm_name: str, list_name: str, pred_expr: str, num_items: int, doc: str = "", chunk: int = 20
) -> str:
    doc_comment = f"/-- {doc} -/\n" if doc else ""
    if num_items <= chunk:
        return textwrap.dedent(f"""\
        {doc_comment}theorem {thm_name} :
            {list_name}.all ({pred_expr}) = true := by
          decide +kernel
        """)

    def split_rec(name: str, expr: str, count: int) -> str:
        if count <= chunk:
            return textwrap.dedent(f"""\
            theorem {name} :
                {expr}.all ({pred_expr}) = true := by
              decide +kernel
            """)
        mid = count // 2
        p1 = split_rec(f"{name}_p1", f"({expr}.take {mid})", mid)
        p2 = split_rec(f"{name}_p2", f"({expr}.drop {mid})", count - mid)
        return p1 + "\n" + p2 + "\n" + textwrap.dedent(f"""\
            theorem {name} :
                {expr}.all ({pred_expr}) = true :=
              list_all_of_split {mid} {expr} ({pred_expr}) {name}_p1 {name}_p2
            """)

    return split_rec(thm_name, list_name, num_items)


def emit_allok_list_check(thm_name: str, list_name: str, n: int, B_expr: str, num_cells: int, doc: str) -> str:
    return emit_pred_list_check(thm_name, list_name, f"checkCellRow {n} ({B_expr})", num_cells, doc=doc, chunk=40)


def stage_refs_for_ctx(ctx: Dict[str, Any], st_idx: int) -> Dict[str, str]:
    n = int(ctx["n"])
    div_label = ctx["div_label"]
    div_suf = "_forced" if div_label == "D_forced" else ""
    st_tr = ctx["stage_trace"][st_idx]
    if ctx["reused_from_staged_cells"]:
        st_prefix = f"strictPd_{n}{div_suf}_s{st_idx}"
        if "stage_cells" in st_tr:
            cells_ref = f"{st_prefix}_cells"
            cells_ok_ref = f"{st_prefix}_cells_ok"
        else:
            cells_ref = f"strictDmaxCells_{n}"
            cells_ok_ref = f"strictDmaxCells_ok_{n}"
        return {
            "B_prior": f"{st_prefix}_B_prior",
            "cells": cells_ref,
            "cells_ok": cells_ok_ref,
            "lamList": f"{st_prefix}_lamList",
            "lam_ok": f"{st_prefix}_lam_ok",
        }
    ckey = ctx_key_str(n, div_label, tuple(ctx["extra_qpow"]))
    st_prefix = f"pfCtx_{ckey}_s{st_idx}"
    if "stage_cells" in st_tr:
        cells_ref = f"{st_prefix}_cells"
        cells_ok_ref = f"{st_prefix}_cells_ok"
    else:
        cells_ref = f"strictDmaxCells_{n}"
        cells_ok_ref = f"strictDmaxCells_ok_{n}"
    return {
        "B_prior": f"{st_prefix}_B_prior",
        "cells": cells_ref,
        "cells_ok": cells_ok_ref,
        "lamList": f"{st_prefix}_lamList",
        "lam_ok": f"{st_prefix}_lam_ok",
    }


def ctx_endpoint_refs(ctx: Dict[str, Any]) -> Dict[str, str]:
    n = int(ctx["n"])
    div_label = ctx["div_label"]
    div_suf = "_forced" if div_label == "D_forced" else ""
    if ctx["reused_from_staged_cells"]:
        return {
            "cells2": f"strictPdCells_{n}{div_suf}",
            "cells2_ok": f"strictPdCells_ok_{n}{div_suf}",
            "B_scen": f"strictPdBScen_{n}{div_suf}",
            "B_target": f"strictPdBTarget_{n}{div_suf}",
        }
    ckey = ctx_key_str(n, div_label, tuple(ctx["extra_qpow"]))
    return {
        "cells2": f"pfCtx_{ckey}_cells",
        "cells2_ok": f"pfCtx_{ckey}_cells_ok",
        "B_scen": f"pfCtx_{ckey}_BScen",
        "B_target": f"pfCtx_{ckey}_BTarget",
    }


def emit_lean_file(
    contexts: Dict[Tuple[int, str, Tuple[int, ...]], Dict[str, Any]],
    variants: Sequence[Dict[str, Any]],
    lean_path: str,
) -> None:
    out: List[str] = []
    out.append(textwrap.dedent("""\
    module

    public import Mathlib
    public import LonelyRunner.Sieve.StagedCells

    @[expose] public section

    /-!
    # Lowered Prime Floors (`p ≥ 163..211`) & Screened `q^e` Stage-2 Track A Certificates (`k = 18..20`)

    Generated deterministically from `scripts/staged_cells_data.json` by
    `scripts/build_prime_floors.py` (pure-kernel `decide +kernel`, zero `sorry`, zero `native_decide`,
    strictly `[propext, Classical.choice, Quot.sound]`).

    Contains Stage-2 Track A (`Strict → PD`, zero `hcoloop`) closures for:
    * **`k = 18` (`n = 17`):**
      - `p ≥ 173` on `baseLcm 17` (`12252240`) and `D₁₇` (`1764322560`, Silver tail `[173..701]`)
      - `p ≥ 173` and `p ≥ 257` with screened `q^e = 289 = 17²` (`Nat.lcm D 289`)
    * **`k = 19` (`n = 18`):**
      - `C.2 + W` floor `p ≥ 163` and `ℓ = 16 W` floor `p ≥ 211` on `baseLcm 18` and `D₁₈`
      - `p ≥ 211` and `p ≥ 331` with screened `361 = 19²` and `289 = 17²`
      - `p ≥ 331` with screened `361 = 19²`, `289 = 17²`, and `343 = 7³`
    * **`k = 20` (`n = 19`):**
      - Mid-floor `p ≥ 211` on `baseLcm 19` and `D₁₉` (`p_max < 1025`)
    -/

    namespace LonelyRunner.StagedPrimeFloors

    open scoped BigOperators Matrix
    open LonelyRunner
    open LonelyRunner.Staged
    open LonelyRunner.TorusRpp
    open LonelyRunner.StagedCells

    set_option exponentiation.threshold 2048

    /-! ## §1  Reusable `PDStageGoal`, `DmaxStageGoal`, and `Nat.lcm` Helpers -/

    section Helpers

    /-- Stage-wise cell-coupled `D_max` closure goal (prime-free). -/
    @[reducible] def DmaxStageGoal (n : ℕ) (cells : List CellRow)
        (Mn B_tgt : ℚ) (lamList : List (ℕ × ℚ)) (ws : List GcdShiftGen.DmaxWitness) : Prop :=
      ∀ (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
        (v : Fin n → ℕ) (_hv : ∀ i, 0 < v i) (_hprim : speedGcd v = 1) (_hce : ¬ HasLR v)
        (k₀ : Fin n) (_hmax : ∀ i, v i ≤ v k₀)
        (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
        (row : CellRow) (hmr : row.m + row.r = n - 1) (_hrow : row ∈ cells)
        (h : Fin row.r → (Fin n → ℤ))
        (_hcell : HasValidCellFlag hmr v k₀ z bStar (listToFin row.m row.Fs) h row.Dcell)
        (_hprior : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ)),
        ∀ w ∈ ws,
          ∀ (C : Finset (Fin n)), C.card = w.k →
          ∀ (d : ℕ), 1 ≤ d → (∀ i ∈ C, d ∣ v i) →
          ∀ (t_sub : Fin w.j → ℝ), (∀ i, 0 ≤ t_sub i) →
          (∑ i : Fin w.j, t_sub i ≤ (flagFdelta n w.j w.a : ℝ)) →
          ((2 : ℝ) ^ (-(w.j : ℤ)) *
              Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d : ℝ) ^ 2 ≤
            ∏ i : Fin w.j, t_sub i) →
          False

    theorem dmaxStage_closed_of_cell_table {n : ℕ} (hn6 : 6 ≤ n) (hn20 : n ≤ 20)
        {cells : List CellRow} {B_cells Mn B_tgt : ℚ}
        {lamList : List (ℕ × ℚ)} {ws : List GcdShiftGen.DmaxWitness}
        (hcells : cells.all (checkCellRow n B_cells) = true)
        (hlam : checkCellLambda lamList cells = true)
        (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
        (hall : ws.all (checkDmaxWitnessCellRow n (GcdShiftGen.dmaxTable n) Mn B_tgt lamList) = true) :
        DmaxStageGoal n cells Mn B_tgt lamList ws := by
      intro hprev v hv hprim hce k₀ hmax z bStar row hmr hrow h hcell hprior
        w hw C hk_eq d_div hd hdiv t_sub ht_sub hsum_sub hprod_sub
      have hwk : checkDmaxWitnessCellRow n (GcdShiftGen.dmaxTable n) Mn B_tgt lamList w = true :=
        (List.all_eq_true.mp hall) w hw
      have hpool : Staged.checkPool (listToFin row.m row.Fs) (listToFin row.m row.ds) = true :=
        checkPool_of_checkCellRow_all hcells hrow
      exact heavy_class_closed_Dmax_of_cell_row hn6 hn20 hprev v hv hprim hce k₀ hmax z bStar
        hmr hpool h hcell hrow hlam hMn_bound hwk
        C hk_eq d_div hd hdiv hprior t_sub ht_sub hsum_sub hprod_sub

    /-- Reusable stage-closure goal for cell-coupled sharp `PDWitness` tables. -/
    @[reducible] def PDStageGoal (n D : ℕ) (cells : List CellRow)
        (B0 : ℚ) (tailPrimes : List ℕ) (ws : List PDWitness) : Prop :=
      ∀ (v : Fin n → ℕ) (_hv : ∀ i, 0 < v i)
        (k₀ : Fin n) (_hmax : ∀ i, v i ≤ v k₀)
        (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
        (row : CellRow) (hmr : row.m + row.r = n - 1) (_hrow : row ∈ cells)
        (h : Fin row.r → (Fin n → ℤ))
        (_hcell : HasValidCellFlag hmr v k₀ z bStar (listToFin row.m row.Fs) h row.Dcell)
        (_hD : D ∣ speedProd v)
        (_htail : ∀ q ∈ tailPrimes.toFinset, q ∣ speedProd v)
        (_hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ)),
        ∀ w ∈ ws,
          ∀ (C : Finset (Fin n)), C.card = w.k →
          ∀ (d : ℕ), 1 ≤ d → (∀ i ∈ C, d ∣ v i) →
          ∀ (t_sub : Fin w.j → ℝ), (∀ i, 0 ≤ t_sub i) →
          (∑ i : Fin w.j, t_sub i ≤ (flagFdelta n w.j w.a : ℝ)) →
          ((2 : ℝ) ^ (-(w.j : ℤ)) *
              Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / (d : ℝ) ^ 2 ≤
            ∏ i : Fin w.j, t_sub i) →
          False

    theorem pdStage_closed_of_cell_table {n D Nsqf m k c d N : ℕ} {B_cert : ℚ}
        {basePrimes tailPrimes : List ℕ} {cells : List CellRow} {B_cells B0 Mn : ℚ}
        {lamList : List (ℕ × ℚ)} {ws : List PDWitness}
        (hcells : cells.all (checkCellRow n B_cells) = true)
        (hlam : checkCellLambda lamList cells = true)
        (hp : checkPrimeCert D B_cert tailPrimes m k c d N = true)
        (hb : checkBasePDPrimes D basePrimes tailPrimes Nsqf = true)
        (hMn_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (WeightedRounding.speedWeight x) ^ n ≤ (Mn : ℝ))
        (hall : ws.all (checkPDWitnessCellSharp n B0 Mn lamList Nsqf) = true) :
        PDStageGoal n D cells B0 tailPrimes ws := by
      intro v hv k₀ hmax z bStar row hmr hrow h hcell hD htail hprior
        w hw C hk_eq d_div hd hdiv t_sub ht_sub hsum_sub hprod_sub
      have hwk : checkPDWitnessCellSharp n B0 Mn lamList Nsqf w = true :=
        (List.all_eq_true.mp hall) w hw
      have hpool : Staged.checkPool (listToFin row.m row.Fs) (listToFin row.m row.ds) = true :=
        checkPool_of_checkCellRow_all hcells hrow
      exact heavy_class_closed_PD_of_cell_table v hv k₀ hmax z bStar
        hmr hpool h hcell hp hb hrow hlam hMn_bound hwk
        hD htail C hk_eq d_div hd hdiv hprior t_sub ht_sub hsum_sub hprod_sub

    /-- Combine base divisibility `D0 ∣ x` with extra screened prime powers `qs` via `Nat.lcm`. -/
    theorem dvd_of_lcm_foldl {x D0 : ℕ} {qs : List ℕ}
        (hD0 : D0 ∣ x) (hqs : ∀ q ∈ qs, q ∣ x) :
        qs.foldl Nat.lcm D0 ∣ x := by
      induction qs generalizing D0 with
      | nil => simpa using hD0
      | cons q qs ih =>
        simp only [List.foldl_cons]
        apply ih
        · exact Nat.lcm_dvd hD0 (hqs q (by simp))
        · intro r hr
          exact hqs r (by simp [hr])

    end Helpers
    """))

    # Section 2: Recomputed Stage-2 contexts for screened q^e moduli
    out.append("/-! ## §2  Screened `q^e` Stage-2 Track A Contexts & `Nat.lcm` Divisibility -/\n")
    out.append("section ScreenedContexts\n")
    for key in sorted(contexts.keys()):
        ctx = contexts[key]
        if ctx["reused_from_staged_cells"]:
            continue
        n = int(ctx["n"])
        div_label = ctx["div_label"]
        div_suf = "_forced" if div_label == "D_forced" else ""
        extra_qpow = [int(q) for q in ctx["extra_qpow"]]
        ckey = ctx_key_str(n, div_label, tuple(extra_qpow))
        D_base = int(ctx["D_base"])
        D_val = int(ctx["D_val"])
        qs_lit = "[" + ", ".join(str(q) for q in extra_qpow) + "]"

        out.append(textwrap.dedent(f"""\
        theorem lcm_{ckey}_eq : ({qs_lit} : List ℕ).foldl Nat.lcm {D_base} = {D_val} := by
          decide

        theorem dvd_{ckey}_of_base_pow {{x : ℕ}} (hD : {D_base} ∣ x)
            (hqs : ∀ q ∈ ({qs_lit} : List ℕ), q ∣ x) : {D_val} ∣ x := by
          rw [← lcm_{ckey}_eq]
          exact dvd_of_lcm_foldl hD hqs
        """))

        b_scen = Fraction(*ctx["B_scen"])
        b_tgt = Fraction(*ctx["B_target"])
        same_cells = (ctx["cells"] == ctx["base_cells"] and ctx["B_scen"] == ctx["base_B_scen"])
        same_scen = (ctx["B_scen"] == ctx["base_B_scen"])

        if same_scen:
            out.append(f"abbrev pfCtx_{ckey}_BScen : ℚ := strictPdBScen_{n}{div_suf}")
        else:
            out.append(f"def pfCtx_{ckey}_BScen : ℚ := {fmt_rat(b_scen.numerator, b_scen.denominator)}")

        if b_tgt == Fraction(*ctx["base_B_scen"]) or (same_cells and ctx["B_target"] == ctx["base_B_scen"]):
            out.append(f"def pfCtx_{ckey}_BTarget : ℚ := {fmt_rat(b_tgt.numerator, b_tgt.denominator)}\n")
        else:
            out.append(f"def pfCtx_{ckey}_BTarget : ℚ := {fmt_rat(b_tgt.numerator, b_tgt.denominator)}\n")

        if same_cells:
            out.append(textwrap.dedent(f"""\
            abbrev pfCtx_{ckey}_cells : List CellRow := strictPdCells_{n}{div_suf}
            abbrev pfCtx_{ckey}_cells_ok := strictPdCells_ok_{n}{div_suf}
            """))
        else:
            rows_s = ",\n".join(fmt_cell_row(c, indent="  ") for c in ctx["cells"])
            out.append(textwrap.dedent(f"""\
            def pfCtx_{ckey}_cells : List CellRow := [
            __ROWS__
            ]
            """).replace("__ROWS__", rows_s))
            out.append(emit_allok_list_check(
                f"pfCtx_{ckey}_cells_ok",
                f"pfCtx_{ckey}_cells",
                n,
                f"pfCtx_{ckey}_BScen",
                len(ctx["cells"]),
                f"Kernel `checkCellFinal` verification for `pfCtx_{ckey}_cells` (`D = {D_val}`).",
            ))

        cur_cells_len = len(ctx["cells"])  # placeholder for init len below
        for st in ctx["stage_trace"]:
            st_idx = st["stage"]
            st_prefix = f"pfCtx_{ckey}_s{st_idx}"
            b_prior_s = fmt_rat_pair(st["B_prior"])
            out.append(f"def {st_prefix}_B_prior : ℚ := {b_prior_s}")
            if "stage_cells" in st:
                sc = st["stage_cells"]
                sc_rows = ",\n".join(fmt_cell_row(c, indent="  ") for c in sc)
                cells_ref = f"{st_prefix}_cells"
                cells_ok_ref = f"{st_prefix}_cells_ok"
                cur_len = len(sc)
                out.append(textwrap.dedent(f"""\
                def {cells_ref} : List CellRow := [
                __ROWS__
                ]
                """).replace("__ROWS__", sc_rows))
                out.append(emit_allok_list_check(
                    cells_ok_ref,
                    cells_ref,
                    n,
                    f"{st_prefix}_B_prior",
                    cur_len,
                    f"Kernel `checkCellFinal` for `{cells_ref}`.",
                ))
            else:
                cells_ref = f"strictDmaxCells_{n}"
                cells_ok_ref = f"strictDmaxCells_ok_{n}"
                # number of cells in strictDmaxCells_{n}
                cur_len = len(ctx["cells"])
                # wait: retrieve exact strictDmaxCells length from first stage or init!
                # Use ctx["_init_cells_len"]!
                cur_len = int(ctx["_init_cells_len"])
            lam_s = fmt_lam_list(st["lam_list"])
            out.append(f"def {st_prefix}_lamList : List (ℕ × ℚ) := {lam_s}\n")
            out.append(emit_pred_list_check(
                f"{st_prefix}_lam_ok",
                cells_ref,
                f"checkCellLambdaRow {st_prefix}_lamList",
                cur_len,
                chunk=20,
            ))
            dwits = st["dmax_witnesses"]
            if dwits:
                ws_name = f"{st_prefix}_dmaxWitnesses"
                ws_s = ",\n".join(fmt_dmax_witness(w, indent="  ") for w in dwits)
                pred_expr = f"checkDmaxWitnessCellRow {n} (GcdShiftGen.dmaxTable {n}) sharpM_{n} pfCtx_{ckey}_BTarget {st_prefix}_lamList"
                ok_blk = emit_pred_list_check(f"{ws_name}_ok", ws_name, pred_expr, len(dwits), chunk=20)
                out.append(textwrap.dedent(f"""\
                def {ws_name} : List GcdShiftGen.DmaxWitness := [
                __WS__
                ]

                """).replace("__WS__", ws_s) + ok_blk + textwrap.dedent(f"""\

                theorem {st_prefix}_dmaxStage_closed :
                    DmaxStageGoal {n} {cells_ref} sharpM_{n} pfCtx_{ckey}_BTarget {st_prefix}_lamList {ws_name} :=
                  dmaxStage_closed_of_cell_table (by omega) (by omega)
                    {cells_ok_ref} {st_prefix}_lam_ok sharpM_{n}_bound {ws_name}_ok
                """))

    out.append("end ScreenedContexts\n")

    # Section 3: Lowered Prime Lists, PrimeCert, BasePDPrimes, and Stage-2 PDStageGoal closures
    out.append("/-! ## §3  Lowered-Floor & Screened-`q^e` Prime Lists, `PrimeCert` & `PDStageGoal` Closures -/\n")
    out.append("section PrimeFloorsAndPD\n")
    for var in variants:
        n = int(var["n"])
        k_val = int(var["k"])
        div_label = var["div_label"]
        extra_qpow = tuple(var["extra_qpow"])
        ctx = contexts[(n, div_label, extra_qpow)]
        ep_refs = ctx_endpoint_refs(ctx)
        tgt_ref = ep_refs["B_target"]
        scen_ref = ep_refs["B_scen"]
        D_val = int(var["D_val"])
        pname = var["pname"]
        N_name = f"modulus_{pname}"
        pl = var["pl"]
        primes = pl["primes"]
        m_c, k_c, c_c, d_c, N_c = pl["cert_sub"]
        nsqf_full = int(pl["N_sqf"])
        p_wrapped = fmt_list_wrapped(primes, per_line=16, indent="  ")

        out.append(textwrap.dedent(f"""\
        /-- {var['note']}: `{len(primes)}` primes `[{primes[0]}..{primes[-1]}]`,
        `D = {D_val}`, threshold `{var['B_target_float']:.4f}`, margin `+{pl['margin']:.4f}`. -/
        def {pname} : List ℕ := __PRIMES__

        def {N_name} : ℕ :=
          {N_c}

        theorem {pname}_primeCert_ok :
            checkPrimeCert {D_val} {tgt_ref} {pname} {m_c} {k_c} {c_c} {d_c} {N_name} = true := by
          decide +kernel

        theorem {pname}_primes_nodup : {pname}.Nodup :=
          (checkPrimeCert_sound {D_val} {tgt_ref} {pname} {m_c} {k_c} {c_c} {d_c} {N_name} {pname}_primeCert_ok).1

        theorem {pname}_primes_prime_coprime :
            ∀ q ∈ {pname}.toFinset, Nat.Prime q ∧ ¬ q ∣ {D_val} :=
          (checkPrimeCert_sound {D_val} {tgt_ref} {pname} {m_c} {k_c} {c_c} {d_c} {N_name} {pname}_primeCert_ok).2.1

        theorem {pname}_prod_eq :
            {D_val} * ∏ q ∈ {pname}.toFinset, q = {N_name} :=
          (checkPrimeCert_sound {D_val} {tgt_ref} {pname} {m_c} {k_c} {c_c} {d_c} {N_name} {pname}_primeCert_ok).2.2.1

        theorem log_mul_prod_gt_{pname} :
            ({tgt_ref} : ℝ) < Real.log (({D_val} * ∏ q ∈ {pname}.toFinset, q : ℕ) : ℝ) :=
          (checkPrimeCert_sound {D_val} {tgt_ref} {pname} {m_c} {k_c} {c_c} {d_c} {N_name} {pname}_primeCert_ok).2.2.2

        theorem max_lt_{pname} :
            max ({scen_ref} : ℝ) ({tgt_ref} : ℝ) <
              Real.log (({D_val} * ∏ q ∈ {pname}.toFinset, q : ℕ) : ℝ) := by
          have hs : ({scen_ref} : ℝ) ≤ ({tgt_ref} : ℝ) := by
            exact_mod_cast (by decide +kernel : {scen_ref} ≤ {tgt_ref})
          rw [max_eq_right hs]
          exact log_mul_prod_gt_{pname}

        def pdWitnesses_{pname}_Nsqf : ℕ := {nsqf_full}

        theorem {pname}_basePDPrimes_ok :
            checkBasePDPrimes {D_val} basePrimes_{n} {pname} pdWitnesses_{pname}_Nsqf = true := by
          decide +kernel
        """).replace("__PRIMES__", p_wrapped))

        for st_pd in pl["pd_stages"]:
            st_idx = st_pd["stage"]
            ws = st_pd["witnesses"]
            srefs = stage_refs_for_ctx(ctx, st_idx)
            swname = f"pdWitnesses_{pname}_s{st_idx}"
            if not ws:
                out.append(f"def {swname} : List PDWitness := []\n")
                continue
            ws_s = ",\n".join(fmt_pd_witness(w, indent="  ") for w in ws)
            pred_expr = f"checkPDWitnessCellSharp {n} {srefs['B_prior']} sharpM_{n} {srefs['lamList']} pdWitnesses_{pname}_Nsqf"
            ok_blk = emit_pred_list_check(f"{swname}_ok", swname, pred_expr, len(ws), chunk=20)
            out.append(textwrap.dedent(f"""\
            /-- Stage-{st_idx} `{len(ws)}` cell-coupled sharp/AM-GM `PDWitness` certificates for `{pname}`. -/
            def {swname} : List PDWitness := [
            __WS__
            ]

            """).replace("__WS__", ws_s) + ok_blk + textwrap.dedent(f"""\

            theorem {pname}_pdStage_{st_idx}_closed :
                PDStageGoal {n} {D_val} {srefs['cells']} {srefs['B_prior']} {pname} {swname} :=
              pdStage_closed_of_cell_table {srefs['cells_ok']} {srefs['lam_ok']}
                {pname}_primeCert_ok {pname}_basePDPrimes_ok sharpM_{n}_bound {swname}_ok
            """))

    out.append("end PrimeFloorsAndPD\n")

    # Section 4: Stage-2 Track A (`Strict -> PD`, zero `hcoloop`) closure & endpoint theorems
    out.append("/-! ## §4  Stage-2 Track A (`Strict → PD`, Zero `hcoloop`) Closures & Endpoints -/\n")
    out.append("section Endpoints\n")

    forced_helper = {
        17: (
            "D17_dvd_of_two_three",
            "(h2 : ∀ v : Fin 17 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2 ^ 8 ∣ speedProd v)\n"
            "    (h3 : ∀ v : Fin 17 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 3 ^ 4 ∣ speedProd v)",
            "D17_dvd_of_two_three hv.2 (h2 v hv hprim) (h3 v hv hprim)",
        ),
        18: (
            "D18_dvd_of_two_three",
            "(h2 : ∀ v : Fin 18 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2 ^ 8 ∣ speedProd v)\n"
            "    (h3 : ∀ v : Fin 18 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 3 ^ 4 ∣ speedProd v)",
            "D18_dvd_of_two_three hv.2 (h2 v hv hprim) (h3 v hv hprim)",
        ),
        19: (
            "D19_dvd_of_two_three_five",
            "(h2 : ∀ v : Fin 19 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 2 ^ 9 ∣ speedProd v)\n"
            "    (h3 : ∀ v : Fin 19 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 3 ^ 5 ∣ speedProd v)\n"
            "    (h5 : ∀ v : Fin 19 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → 5 ^ 2 ∣ speedProd v)",
            "D19_dvd_of_two_three_five hv.2 (h2 v hv hprim) (h3 v hv hprim) (h5 v hv hprim)",
        ),
    }

    for var in variants:
        n = int(var["n"])
        div_label = var["div_label"]
        extra_qpow = tuple(var["extra_qpow"])
        ctx = contexts[(n, div_label, extra_qpow)]
        ep_refs = ctx_endpoint_refs(ctx)
        cells2_ref = ep_refs["cells2"]
        cells2_ok_ref = ep_refs["cells2_ok"]
        bscen_ref = ep_refs["B_scen"]
        btgt_ref = ep_refs["B_target"]

        D_val = int(var["D_val"])
        D_base = int(var["D_base"])
        pname = var["pname"]
        N_name = f"modulus_{pname}"
        ep_suf = var["ep_suf"]
        m_c, k_c, c_c, d_c, _ = var["pl"]["cert_sub"]

        out.append(textwrap.dedent(f"""\
        theorem staged_pd_contradiction_strict_{ep_suf} {{S₂ : ℕ}}
            (v : Fin {n} → ℕ) (hv : ∀ i, 0 < v i)
            (hdvd : ({D_val} * ∏ q ∈ {pname}.toFinset, q) ∣ speedProd v)
            (hPB : Real.log (speedProd v : ℝ) < (B_strictDmax_{n} : ℝ))
            (F₂_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ {cells2_ref} }}, Fin c.1.m → ℚ)
            (hF₂_end : ∀ c, F₂_stage S₂ c = listToFin c.1.m c.1.Fs)
            (hcell₂ : Real.log (speedProd v : ℝ) < (B_strictDmax_{n} : ℝ) →
              (∀ q ∈ {pname}.toFinset, q ∣ speedProd v) →
              ∃ (c : {{ c : CellRow // c ∈ {cells2_ref} }}) (tSum : Fin c.1.m → ℝ),
                Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
                (∀ s < S₂, ({btgt_ref} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                  (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
                  (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
            False :=
          staged_pd_closure_of_table {cells2_ref} B_strictDmax_{n} {btgt_ref} {bscen_ref}
            {D_val} {btgt_ref} {pname} {m_c} {k_c} {c_c} {d_c} {N_name}
            {pname}_primeCert_ok le_rfl (by decide +kernel)
            {cells2_ok_ref} v hv hdvd hPB F₂_stage hF₂_end hcell₂

        theorem pb_pd_closure_strict_{ep_suf} {{S₁ S₂ : ℕ}}
            (v : Fin {n} → ℕ) (hv : ∀ i, 0 < v i)
            (hdvd : ({D_val} * ∏ q ∈ {pname}.toFinset, q) ∣ ∏ i : Fin {n}, v i)
            (F₁_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ strictDmaxCells_{n} }}, Fin c.1.m → ℚ)
            (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
            (B_prior : ℝ) (hprior : Real.log (∏ i : Fin {n}, (v i : ℝ)) < B_prior)
            (hcell₁ : Real.log (∏ i : Fin {n}, (v i : ℝ)) < B_prior →
              ∃ (c : {{ c : CellRow // c ∈ strictDmaxCells_{n} }}) (tSum : Fin c.1.m → ℝ),
                Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
                (∀ s < S₁, (B_strictDmax_{n} : ℝ) ≤ Real.log (∏ i : Fin {n}, (v i : ℝ)) →
                  (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
                  (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
            (F₂_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ {cells2_ref} }}, Fin c.1.m → ℚ)
            (hF₂_end : ∀ c, F₂_stage S₂ c = listToFin c.1.m c.1.Fs)
            (hcell₂ : Real.log (∏ i : Fin {n}, (v i : ℝ)) < (B_strictDmax_{n} : ℝ) →
              (∀ q ∈ {pname}.toFinset, q ∣ ∏ i : Fin {n}, v i) →
              ∃ (c : {{ c : CellRow // c ∈ {cells2_ref} }}) (tSum : Fin c.1.m → ℝ),
                Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
                (∀ s < S₂, ({btgt_ref} : ℝ) ≤ Real.log (∏ i : Fin {n}, (v i : ℝ)) →
                  (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
                  (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
            Real.log (∏ i : Fin {n}, (v i : ℝ)) < (B_strictDmax_{n} : ℝ) ∧
              Real.log (∏ i : Fin {n}, (v i : ℝ)) < max ({bscen_ref} : ℝ) ({btgt_ref} : ℝ) :=
          pb_pd_closure_of_tables strictDmaxCells_{n} {cells2_ref} B_strictDmax_{n} {btgt_ref} {bscen_ref}
            {D_val} {pname}.toFinset strictDmaxCells_ok_{n} {cells2_ok_ref}
            log_mul_prod_gt_{pname}.le v hv hdvd F₁_stage hF₁_end B_prior hprior hcell₁ F₂_stage hF₂_end hcell₂

        theorem lonelyRunnerPosInt_strict_{ep_suf} {{S₁ S₂ : ℕ}}
            (hD : ∀ v : Fin {n} → ℕ,
              WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → {D_val} ∣ speedProd v)
            (hq : ∀ v : Fin {n} → ℕ,
              WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                ∀ q ∈ {pname}.toFinset, q ∣ speedProd v)
            (F₁_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ strictDmaxCells_{n} }}, Fin c.1.m → ℚ)
            (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
            (B_prior : ℝ)
            (hprior : ∀ v : Fin {n} → ℕ,
              WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                Real.log (speedProd v : ℝ) < B_prior)
            (hcell₁ : ∀ v : Fin {n} → ℕ,
              WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
              Real.log (speedProd v : ℝ) < B_prior →
              ∃ (c : {{ c : CellRow // c ∈ strictDmaxCells_{n} }}) (tSum : Fin c.1.m → ℝ),
                Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
                (∀ s < S₁, (B_strictDmax_{n} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                  (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
                  (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
            (F₂_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ {cells2_ref} }}, Fin c.1.m → ℚ)
            (hF₂_end : ∀ c, F₂_stage S₂ c = listToFin c.1.m c.1.Fs)
            (hcell₂ : ∀ v : Fin {n} → ℕ,
              WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
              Real.log (speedProd v : ℝ) < (B_strictDmax_{n} : ℝ) →
              (∀ q ∈ {pname}.toFinset, q ∣ speedProd v) →
              ∃ (c : {{ c : CellRow // c ∈ {cells2_ref} }}) (tSum : Fin c.1.m → ℝ),
                Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
                (∀ s < S₂, ({btgt_ref} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                  (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
                  (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
            LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=
          lonelyRunnerPosInt_of_tables strictDmaxCells_{n} {cells2_ref} B_strictDmax_{n} {btgt_ref} {bscen_ref}
            {D_val} {btgt_ref} {pname} {m_c} {k_c} {c_c} {d_c} {N_name}
            {pname}_primeCert_ok le_rfl (by decide +kernel)
            strictDmaxCells_ok_{n} {cells2_ok_ref} hD hq F₁_stage hF₁_end B_prior hprior hcell₁ F₂_stage hF₂_end hcell₂
        """))

        if div_label == "D_forced" and not extra_qpow:
            _, fh_params, fh_call = forced_helper[n]
            fh_params_indented = "\n    ".join(fh_params.splitlines())
            out.append(textwrap.dedent(f"""\
            theorem lonelyRunnerPosInt_strict_{ep_suf}_of_forced {{S₁ S₂ : ℕ}}
                __FH_PARAMS__
                (hq : ∀ v : Fin {n} → ℕ,
                  WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                    ∀ q ∈ {pname}.toFinset, q ∣ speedProd v)
                (F₁_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ strictDmaxCells_{n} }}, Fin c.1.m → ℚ)
                (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
                (B_prior : ℝ)
                (hprior : ∀ v : Fin {n} → ℕ,
                  WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                    Real.log (speedProd v : ℝ) < B_prior)
                (hcell₁ : ∀ v : Fin {n} → ℕ,
                  WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                  Real.log (speedProd v : ℝ) < B_prior →
                  ∃ (c : {{ c : CellRow // c ∈ strictDmaxCells_{n} }}) (tSum : Fin c.1.m → ℝ),
                    Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                    (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
                    (∀ s < S₁, (B_strictDmax_{n} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                      (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
                      (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
                (F₂_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ {cells2_ref} }}, Fin c.1.m → ℚ)
                (hF₂_end : ∀ c, F₂_stage S₂ c = listToFin c.1.m c.1.Fs)
                (hcell₂ : ∀ v : Fin {n} → ℕ,
                  WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                  Real.log (speedProd v : ℝ) < (B_strictDmax_{n} : ℝ) →
                  (∀ q ∈ {pname}.toFinset, q ∣ speedProd v) →
                  ∃ (c : {{ c : CellRow // c ∈ {cells2_ref} }}) (tSum : Fin c.1.m → ℝ),
                    Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                    (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
                    (∀ s < S₂, ({btgt_ref} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                      (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
                      (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
                LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=
              lonelyRunnerPosInt_strict_{ep_suf}
                (fun v hv hprim => {fh_call})
                hq F₁_stage hF₁_end B_prior hprior hcell₁ F₂_stage hF₂_end hcell₂
            """).replace("__FH_PARAMS__", fh_params_indented))
        elif extra_qpow:
            ckey = ctx_key_str(n, div_label, extra_qpow)
            qs_lit = "[" + ", ".join(str(q) for q in extra_qpow) + "]"
            if div_label == "D_forced":
                _, fh_params, fh_call = forced_helper[n]
                fh_params_indented = "\n    ".join(fh_params.splitlines())
                base_proof = fh_call
                helper_name = f"lonelyRunnerPosInt_strict_{ep_suf}_of_forced_pow"
            else:
                fh_params_indented = (
                    f"(hD_base : ∀ v : Fin {n} → ℕ, WeightedRounding.IsCounterexample v → "
                    f"WeightedRounding.IsPrimitive v → {D_base} ∣ speedProd v)"
                )
                base_proof = "hD_base v hv hprim"
                helper_name = f"lonelyRunnerPosInt_strict_{ep_suf}_of_base_pow"
            out.append(textwrap.dedent(f"""\
            theorem {helper_name} {{S₁ S₂ : ℕ}}
                __FH_PARAMS__
                (hq_pow : ∀ v : Fin {n} → ℕ,
                  WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                    ∀ q ∈ ({qs_lit} : List ℕ), q ∣ speedProd v)
                (hq : ∀ v : Fin {n} → ℕ,
                  WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                    ∀ q ∈ {pname}.toFinset, q ∣ speedProd v)
                (F₁_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ strictDmaxCells_{n} }}, Fin c.1.m → ℚ)
                (hF₁_end : ∀ c, F₁_stage S₁ c = listToFin c.1.m c.1.Fs)
                (B_prior : ℝ)
                (hprior : ∀ v : Fin {n} → ℕ,
                  WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                    Real.log (speedProd v : ℝ) < B_prior)
                (hcell₁ : ∀ v : Fin {n} → ℕ,
                  WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                  Real.log (speedProd v : ℝ) < B_prior →
                  ∃ (c : {{ c : CellRow // c ∈ strictDmaxCells_{n} }}) (tSum : Fin c.1.m → ℝ),
                    Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                    (∀ j : Fin c.1.m, (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
                    (∀ s < S₁, (B_strictDmax_{n} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                      (∀ j : Fin c.1.m, (F₁_stage s c j : ℝ) ≤ tSum j) →
                      (∀ j : Fin c.1.m, (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
                (F₂_stage : ℕ → ∀ c : {{ c : CellRow // c ∈ {cells2_ref} }}, Fin c.1.m → ℚ)
                (hF₂_end : ∀ c, F₂_stage S₂ c = listToFin c.1.m c.1.Fs)
                (hcell₂ : ∀ v : Fin {n} → ℕ,
                  WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
                  Real.log (speedProd v : ℝ) < (B_strictDmax_{n} : ℝ) →
                  (∀ q ∈ {pname}.toFinset, q ∣ speedProd v) →
                  ∃ (c : {{ c : CellRow // c ∈ {cells2_ref} }}) (tSum : Fin c.1.m → ℝ),
                    Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
                    (∀ j : Fin c.1.m, (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
                    (∀ s < S₂, ({btgt_ref} : ℝ) ≤ Real.log (speedProd v : ℝ) →
                      (∀ j : Fin c.1.m, (F₂_stage s c j : ℝ) ≤ tSum j) →
                      (∀ j : Fin c.1.m, (F₂_stage (s + 1) c j : ℝ) ≤ tSum j))) :
                LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=
              lonelyRunnerPosInt_strict_{ep_suf}
                (fun v hv hprim => dvd_{ckey}_of_base_pow ({base_proof}) (hq_pow v hv hprim))
                hq F₁_stage hF₁_end B_prior hprior hcell₁ F₂_stage hF₂_end hcell₂
            """).replace("__FH_PARAMS__", fh_params_indented))

    out.append("end Endpoints\n\nend LonelyRunner.StagedPrimeFloors\n")

    os.makedirs(os.path.dirname(os.path.abspath(lean_path)), exist_ok=True)
    with open(lean_path, "w") as f:
        f.write("\n".join(out))


def verify_lean_against_variants(
    lean_path: str,
    contexts: Dict[Tuple[int, str, Tuple[int, ...]], Dict[str, Any]],
    variants: Sequence[Dict[str, Any]],
) -> None:
    """
    Parse the generated StagedPrimeFloors.lean and verify:
      - Zero `sorry`, zero `admit`, zero `native_decide`
      - Every prime list, modulus, cert_sub, N_sqf, stage PDWitnesses, and endpoint theorem
        is present and matches the pure-Fraction verified values.
    """
    with open(lean_path) as f:
        txt = f.read()
    # Strip Lean block comments (/- ... -/) and line comments (-- ...) before checking forbidden tactics
    code_only = re.sub(r"/-[!-]?[\s\S]*?-/", "", txt)
    code_only = re.sub(r"--[^\n]*", "", code_only)
    assert not re.search(r"\bsorry\b", code_only), "Found sorry in StagedPrimeFloors.lean!"
    assert not re.search(r"\badmit\b", code_only), "Found admit in StagedPrimeFloors.lean!"
    assert not re.search(r"\bnative_decide\b", code_only), "Found native_decide in StagedPrimeFloors.lean!"

    for var in variants:
        pname = var["pname"]
        ep_suf = var["ep_suf"]
        pl = var["pl"]
        D_val = int(var["D_val"])
        m_c, k_c, c_c, d_c, N_c = pl["cert_sub"]

        m_p = re.search(rf"def {re.escape(pname)} : List ℕ :=\s*\[(.*?)\]", txt, re.S)
        assert m_p is not None, f"Missing {pname} in {lean_path}"
        parsed_primes = [int(x.strip()) for x in m_p.group(1).split(",") if x.strip()]
        assert parsed_primes == pl["primes"], f"Prime list mismatch for {pname}"

        m_n = re.search(rf"def modulus_{re.escape(pname)} : ℕ :=\s*(\d+)", txt)
        assert m_n is not None and int(m_n.group(1)) == int(N_c), f"Modulus mismatch for {pname}"

        m_sq = re.search(rf"def pdWitnesses_{re.escape(pname)}_Nsqf : ℕ :=\s*(\d+)", txt)
        assert m_sq is not None and int(m_sq.group(1)) == int(pl["N_sqf"]), f"Nsqf mismatch for {pname}"

        for req_thm in [
            f"{pname}_primeCert_ok",
            f"{pname}_basePDPrimes_ok",
            f"log_mul_prod_gt_{pname}",
            f"staged_pd_contradiction_strict_{ep_suf}",
            f"pb_pd_closure_strict_{ep_suf}",
            f"lonelyRunnerPosInt_strict_{ep_suf}",
        ]:
            assert f"theorem {req_thm}" in txt, f"Missing theorem {req_thm} in {lean_path}"

        for st_pd in pl["pd_stages"]:
            st_idx = st_pd["stage"]
            if st_pd["witnesses"]:
                assert f"def pdWitnesses_{pname}_s{st_idx} : List PDWitness" in txt
                assert f"theorem pdWitnesses_{pname}_s{st_idx}_ok" in txt
                assert f"theorem {pname}_pdStage_{st_idx}_closed" in txt
            assert bsc.verify_log_bound_cert_sub(Fraction(*var["B_target"]), D_val, parsed_primes, tuple(pl["cert_sub"]))


def build_and_verify(
    json_path: str, lean_path: str, workers: int = DEFAULT_WORKERS, verify_only: bool = False
) -> None:
    t0 = time.time()
    with open(json_path) as f:
        data = json.load(f)

    unique_ctx_keys: List[Tuple[int, str, Tuple[int, ...]]] = []
    seen_ctx = set()
    for n, div_label, extra_qpow, _, _ in FLOOR_SPECS:
        k = (n, div_label, extra_qpow)
        if k not in seen_ctx:
            seen_ctx.add(k)
            unique_ctx_keys.append(k)

    ctx_tasks = [
        (n, div_label, extra_qpow, data["cases"][str(n)])
        for (n, div_label, extra_qpow) in unique_ctx_keys
    ]

    if workers > 1 and len(ctx_tasks) > 1:
        with ProcessPoolExecutor(max_workers=workers) as executor:
            ctx_results = list(executor.map(_compute_context, ctx_tasks))
    else:
        ctx_results = [_compute_context(t) for t in ctx_tasks]

    contexts: Dict[Tuple[int, str, Tuple[int, ...]], Dict[str, Any]] = {}
    for k, ctx in ctx_results:
        ctx["_init_cells_len"] = len(data["cases"][str(k[0])]["stage1_PB"]["strict_dmax_cells"])
        contexts[k] = ctx

    var_tasks = [
        (idx, spec, contexts[(spec[0], spec[1], spec[2])])
        for idx, spec in enumerate(FLOOR_SPECS)
    ]
    if workers > 1 and len(var_tasks) > 1:
        with ProcessPoolExecutor(max_workers=workers) as executor:
            var_results = list(executor.map(_build_floor_variant, var_tasks))
    else:
        var_results = [_build_floor_variant(t) for t in var_tasks]
    var_results.sort(key=lambda row: row[0])
    variants = [v for _, v in var_results]

    # Pure Fraction/int verification of every context and every variant
    tot_cells = 0
    tot_dm = 0
    tot_pc = 0
    tot_pd = 0
    for k in unique_ctx_keys:
        c_cnt, dm_cnt = verify_context_pure_fraction(
            contexts[k], data["cases"][str(k[0])]["stage1_PB"]["strict_dmax_cells"]
        )
        tot_cells += c_cnt
        tot_dm += dm_cnt
    for var in variants:
        k = (var["n"], var["div_label"], tuple(var["extra_qpow"]))
        pc_cnt, pd_cnt = verify_variant_pure_fraction(var, contexts[k])
        tot_pc += pc_cnt
        tot_pd += pd_cnt

    if not verify_only:
        emit_lean_file(contexts, variants, lean_path)
    verify_lean_against_variants(lean_path, contexts, variants)

    print(f"Summary table ({len(variants)} Stage-2 Track A prime-floor variants, workers={workers}, {time.time() - t0:.2f}s):")
    print("k  | n  | div      | extras        | p_min | #primes | p_max | B_target | margin  | Dm | PD | theorem")
    print("-" * 124)
    for var in variants:
        pl = var["pl"]
        ex_s = ",".join(str(q) for q in var["extra_qpow"]) if var["extra_qpow"] else "-"
        dm_tot = sum(len(st["dmax_witnesses"]) for st in contexts[(var["n"], var["div_label"], tuple(var["extra_qpow"]))]["stage_trace"])
        print(
            f"{var['k']:2d} | {var['n']:2d} | {var['div_label']:8s} | {ex_s:13s} | {var['p_min']:5d} | "
            f"{pl['count']:7d} | {pl['p_max']:5d} | {var['B_target_float']:8.4f} | +{pl['margin']:6.4f} | "
            f"{dm_tot:2d} | {pl['num_t3w_failing_jk']:3d} | lonelyRunnerPosInt_strict_{var['ep_suf']}"
        )
    print(
        f"VERIFIED 100% PASS in pure Fraction/int: "
        f"{len(unique_ctx_keys)} contexts ({tot_cells} cells, {tot_dm} DmaxWitnesses), "
        f"{tot_pc} log_bound_of_cert_sub certs, {tot_pd} PDWitnesses, "
        f"and {lean_path} consistency verified!"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Build & verify lowered prime floors & screened q^e Track A certificates.")
    parser.add_argument("--json", default=DEFAULT_JSON, help="Input staged_cells_data.json path")
    parser.add_argument("--lean-out", default=DEFAULT_LEAN, help="Output StagedPrimeFloors.lean path")
    parser.add_argument("--verify", action="store_true", help="Build, emit, and verify")
    parser.add_argument("--verify-only", action="store_true", help="Verify existing StagedPrimeFloors.lean without overwriting")
    parser.add_argument(
        "--workers",
        type=int,
        default=DEFAULT_WORKERS,
        help=f"Max worker processes (default: {DEFAULT_WORKERS}; 1 runs sequentially)",
    )
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be >= 1")

    build_and_verify(args.json, args.lean_out, workers=args.workers, verify_only=args.verify_only)


if __name__ == "__main__":
    main()
