#!/usr/bin/env python3
"""
Build exact Fraction Stage-2 W-sliced PB -> PD certificates across k = 18..21 (n = 17..20),
chaining from the already kernel-verified prime-free Stage 1 (`StagedCells.strictDmaxCells_{17..20}`)
and bounding every W-interval strictly by `a_cap_W(n, W_hi)` from `BudgetTablesW.lean`.

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932` / `10.5281/zenodo.24662550`).

Outputs `scripts/staged_cells_w_data.json` and runs full exact Fraction verification
(including `--verify-only` mode). Parallelizes across `n` using a bounded `ProcessPoolExecutor`.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
import json
import math
import os
from pathlib import Path
import re
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

SCRIPTS_DIR = Path(__file__).resolve().parent
ROOT_DIR = SCRIPTS_DIR.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import build_staged_cells as bsc  # noqa: E402

DEFAULT_OUT = SCRIPTS_DIR / "staged_cells_w_data.json"
GENUM_JSON = ROOT_DIR / "tools" / "genum" / "genum_caps_k18_k21.json"
BUDGET_W_LEAN = ROOT_DIR / "LonelyRunner" / "Sieve" / "BudgetTablesW.lean"
SCHUR_W_LEAN = ROOT_DIR / "LonelyRunner" / "Sieve" / "SchurShapeWCerts.lean"
REL_CAPS_LEAN = ROOT_DIR / "LonelyRunner" / "Sieve" / "RelationCaps.lean"
STAGED_JSON = SCRIPTS_DIR / "staged_cells_data.json"

DEFAULT_WORKERS = min(6, max(1, (os.cpu_count() or 4) // 2))

PMIN_LISTS: Dict[int, List[Tuple[str, int]]] = {
    17: [("p_gt_18", 19), ("p_ge_163", 163), ("p_ge_211", 211), ("p_ge_257", 257)],
    18: [("p_gt_19", 23), ("p_ge_211", 211), ("p_ge_331", 331)],
    19: [("p_gt_20", 23), ("p_ge_347", 347)],
    20: [("p_gt_21", 23), ("p_ge_401", 401)],
}

SILVER_Q18: List[int] = [31, 37, 53, 71, 73] + [
    p for p in range(127, 734) if bsc.is_prime(p) and p not in (139, 229, 233)
]


# ==============================================================================
# 1. Verified Table Parsers (BudgetTablesW, SchurShapeWCerts, RelationCaps)
# ==============================================================================


def _q(pair: Sequence[Any]) -> Fraction:
    return Fraction(int(pair[0]), int(pair[1]))


def parse_budget_tables_w() -> Dict[int, Dict[Fraction, List[int]]]:
    """Parse exact W-sliced R++ shift caps min_{0 <= s < j} a(n, j, s, W_hi) from BudgetTablesW.lean."""
    txt = BUDGET_W_LEAN.read_text(encoding="utf-8")
    tmap: Dict[str, List[Tuple[int, int, int, int]]] = {}
    for m in re.finditer(r"def (tableRppW_\d+_\d+_\d+) : List [^\n]+:=\s*\[(.*?)\]", txt, re.S):
        rows = [
            tuple(map(int, t))
            for t in re.findall(r"\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)", m.group(2))
        ]
        tmap[m.group(1)] = rows
    tables_body = txt.split("def rppWSliceTables")[1].split("]")[0]
    rpp_w: Dict[int, Dict[Fraction, List[int]]] = {}
    pat = r"\((\d+),\s*\((\d+)\s*:\s*ℚ\)(?:\s*/\s*(\d+))?,\s*(tableRppW_\d+_\d+_\d+)\)"
    for m in re.finditer(pat, tables_body):
        n = int(m.group(1))
        w_hi = Fraction(int(m.group(2)), int(m.group(3) or 1))
        by_j: Dict[int, int] = {}
        for _, j, _s, a in tmap[m.group(4)]:
            if j not in by_j or a < by_j[j]:
                by_j[j] = a
        rpp_w.setdefault(n, {})[w_hi] = [by_j[j] for j in range(1, n - 3)]
    return rpp_w


def parse_schur_w_table() -> Dict[Tuple[int, int, Fraction], Fraction]:
    """Parse verified (n, r, W_lo) -> max H_W from SchurShapeWCerts.lean."""
    txt = SCHUR_W_LEAN.read_text(encoding="utf-8")
    body = txt.split("def schurWTable")[1].split("]")[0]
    out: Dict[Tuple[int, int, Fraction], Fraction] = {}
    pat = r"⟨(\d+),\s*(\d+),\s*\((\d+)(?:\s*/\s*(\d+))?\s*:\s*ℚ\),\s*\((\d+)(?:\s*/\s*(\d+))?\s*:\s*ℚ\),"
    for m in re.finditer(pat, body):
        n, r = int(m.group(1)), int(m.group(2))
        w_lo = Fraction(int(m.group(3)), int(m.group(4) or 1))
        h_val = Fraction(int(m.group(5)), int(m.group(6) or 1))
        key = (n, r, w_lo)
        if key not in out or h_val > out[key]:
            out[key] = h_val
    return out


def parse_sc_caps() -> Dict[int, Dict[Tuple[int, int], int]]:
    """Parse verified scCap17..20 from RelationCaps.lean."""
    txt = REL_CAPS_LEAN.read_text(encoding="utf-8")
    out: Dict[int, Dict[Tuple[int, int], int]] = {}
    for n in (17, 18, 19, 20):
        part = txt.split(f"def scCap{n}")[1].split("def ")[0]
        caps: Dict[Tuple[int, int], int] = {}
        for m in re.finditer(r"\|\s*(\d+)\s*=>\s*lookupCap a \[(.*?)\]", part):
            r = int(m.group(1))
            for am in re.finditer(r"\((\d+),\s*(\d+)\)", m.group(2)):
                caps[(r, int(am.group(1)))] = int(am.group(2))
        out[n] = caps
    return out


# ==============================================================================
# 2. PDD Cofactor Bonus & Exact Fraction Verifiers (matching PddWaste.lean)
# ==============================================================================


def factorize_D(D: int) -> List[Tuple[int, int]]:
    """Prime-power factorization [(p, e)] sorted strictly by prime p."""
    facs: List[Tuple[int, int]] = []
    rem = D
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            e = 0
            while rem % d == 0:
                rem //= d
                e += 1
            facs.append((d, e))
        d += 1
    if rem > 1:
        facs.append((rem, 1))
    return facs


def pdd_exp_nat(vp: int, k: int) -> int:
    """Exact replica of PddWaste.pddExpNat."""
    best = vp
    for a in range(vp + 1):
        val = max(k * a, vp) - (k - 1) * a
        if val < best:
            best = val
    return best


def pdd_bonus_list(facs: Sequence[Tuple[int, int]], k: int) -> int:
    """Exact replica of PddWaste.pddBonusList."""
    acc = 1
    for p, vp in facs:
        acc *= p ** pdd_exp_nat(vp, k)
    return acc


def check_dvd_facs(D: int, facs: Sequence[Tuple[int, int]]) -> bool:
    """Exact replica of PddWaste.checkDvdFacs."""
    if D <= 0:
        return False
    ps = [p for p, _ in facs]
    if any(ps[i] >= ps[i + 1] for i in range(len(ps) - 1)):
        return False
    prod = 1
    for p, e in facs:
        if not bsc.is_prime(p):
            return False
        prod *= p ** e
    return prod == D


def check_w_cover(n: int, intervals: Sequence[Tuple[Fraction, Fraction]]) -> bool:
    """Exact replica of SchurShapeW.checkWCover."""
    if not intervals or intervals[0][0] > Fraction(1, 2):
        return False
    prev_hi = intervals[0][1]
    for lo, hi in intervals[1:]:
        if lo > prev_hi:
            return False
        prev_hi = hi
    return Fraction(n, 2) <= prev_hi


def check_cell_lambda(lam_list: Sequence[Tuple[int, Fraction]], cells: Sequence[Dict[str, Any]]) -> bool:
    """Exact replica of StagedCells.checkCellLambda."""
    lam_map = dict(lam_list)
    for c in cells:
        r, m, Dc = int(c["r"]), int(c["m"]), int(c["D_cell"])
        ds = [_q(x) for x in c["ds"]]
        if Dc <= 0 or len(ds) != m or (r == 0 and Dc != 1) or r not in lam_map:
            return False
        prod_ds = Fraction(1)
        for d in ds:
            prod_ds *= d
        if Fraction(Dc) / prod_ds > lam_map[r]:
            return False
    return True


def verify_pd_witness_cell_sharp_pdd(
    n: int,
    j: int,
    k: int,
    a: int,
    B0: Fraction,
    Mn: Fraction,
    lam_list: Sequence[Tuple[int, Fraction]],
    N_Q: int,
    facs: Sequence[Tuple[int, int]],
    G_p: Fraction,
    u_cert: Tuple[int, int, Fraction],
    pd_cert: Tuple[int, int, int, int],
) -> bool:
    """Exact rational replica of PddWaste.checkPDWitnessCellSharpPdd."""
    if not (G_p > 0 and Mn > 0 and 2 * Mn <= 1 and j >= 1 and k >= 2 and k < n):
        return False
    Fj = bsc.flagFdelta(n, j, a)
    if Fj <= 0:
        return False
    th2 = (Fraction(2) ** j) * ((Fj / Fraction(j)) ** j)
    gp2_th2 = (G_p ** 2) * th2
    if gp2_th2 >= 1:
        return False
    is_sharp = gp2_th2 < Fraction(1, n)
    inner = Fraction(n - k) * gp2_th2 / (Fraction(k) * (1 - gp2_th2))
    pref = bsc.max_cell_pref_pow_n_rat(n, k, Mn, is_sharp, lam_list)
    Xu = pref * (inner ** k)
    N_eff = N_Q * pdd_bonus_list(facs, k)
    if inner <= 0 or pref <= 0 or N_eff <= 0:
        return False
    m_pd, k_pd, c_pd, d_pd = pd_cert
    if d_pd <= 0:
        return False
    if B0 + Fraction(k_pd * c_pd, d_pd) > m_pd:
        return False
    lhs = (13591409143 ** m_pd) * (d_pd ** k_pd)
    rhs = Fraction(N_eff) * (G_p ** (k - 1)) * (5000000000 ** m_pd) * ((c_pd + d_pd) ** k_pd)
    if not (lhs < rhs):
        return False
    return bsc.checkRatLogCert(1, Xu, B0, u_cert)


def build_pd_witnesses_for_stage_pdd(
    n: int,
    a_prev_full: Sequence[int],
    a_next_full: Sequence[int],
    B0_rat: Fraction,
    lam_list: Sequence[Tuple[int, Fraction]],
    primes: Sequence[int],
    facs: Sequence[Tuple[int, int]],
    M_n_rat: Fraction,
    skip_jk: Sequence[Tuple[int, int]] = (),
) -> List[Dict[str, Any]]:
    """Construct verified PddWaste.checkPDWitnessCellSharpPdd witnesses for all non-Dmax failing (j, k)."""
    skip_set = set(skip_jk)
    N_Q = math.prod(primes)
    B0_f = float(B0_rat)
    M_val_f = float(M_n_rat)
    log_lam_map = {r: bsc.log_frac(lam) for r, lam in lam_list}
    witnesses: List[Dict[str, Any]] = []
    for j in range(1, n - 3):
        a = a_next_full[j - 1]
        if a <= a_prev_full[j - 1]:
            continue
        F = bsc.flagFdelta(n, j, a)
        th2 = (Fraction(2) ** j) * ((F / j) ** j)
        th2_f = float(th2)
        for k in range(2, n - j + 1):
            if bsc.t3w_ok_Q(n, j, k, a) or (j, k) in skip_set:
                continue
            N_eff = N_Q * pdd_bonus_list(facs, k)
            log_neff = math.log(N_eff)
            G_min = math.exp((B0_f - log_neff) / (k - 1))

            def gmax_for(is_sh: bool) -> float:
                log_pref = bsc.max_cell_log_pref_pow_n_float(n, k, M_val_f, is_sh, log_lam_map)
                logE = (2.0 * B0_f - log_pref) / k
                if logE > 400.0:
                    rho = (0.9999 / n) if is_sh else 0.999999
                else:
                    E = math.exp(logE)
                    rho = k * E / ((n - k) + k * E)
                    if is_sh:
                        rho = min(0.9999 / n, rho)
                return math.sqrt(rho / th2_f)

            G_max_am = gmax_for(False)
            G_max_sh = gmax_for(True)
            if G_min < G_max_sh:
                g_win_lo, g_win_hi = G_min, G_max_sh
            else:
                g_win_lo = max(G_min, math.sqrt(1.0 / (n * th2_f)))
                g_win_hi = G_max_am
            assert g_win_lo < g_win_hi, (
                f"PDD window empty at (n={n}, j={j}, k={k}, a={a}): "
                f"G_min={G_min:.6f}, sh={G_max_sh:.6f}, am={G_max_am:.6f}"
            )
            g_lo_f = g_win_lo + 0.1 * (g_win_hi - g_win_lo)
            g_hi_f = g_win_lo + 0.9 * (g_win_hi - g_win_lo)
            scale = 10000 if (g_hi_f - g_lo_f > 5e-4) else (10**6 if g_hi_f - g_lo_f > 1e-6 else 10**9)
            lo_q = Fraction(int(math.ceil(g_lo_f * scale)), scale)
            hi_q = Fraction(int(math.floor(g_hi_f * scale)), scale)
            G_p = bsc.simplest_in_interval(lo_q, hi_q)

            gp2_th2 = G_p * G_p * th2
            is_sharp = gp2_th2 < Fraction(1, n)
            inner = (Fraction(n - k) * gp2_th2) / (Fraction(k) * (1 - gp2_th2))
            X_u = bsc.max_cell_pref_pow_n_rat(n, k, M_n_rat, is_sharp, lam_list) * (inner ** k)
            _, u_cert = bsc.build_rat_log_cert(1, X_u, max_t=22, max_den_r=2048)

            rhs_rat = Fraction(N_eff) * (G_p ** (k - 1))
            m_pd = math.ceil(B0_f)
            if Fraction(m_pd) == B0_rat:
                pd_cert = (m_pd, 0, 0, 1)
            else:
                m_minus_B0 = Fraction(m_pd) - B0_rat
                found_pd = None
                for k_pd in [1, 4, 16, 64, 256, 1024]:
                    tgt = m_minus_B0 / k_pd
                    for d_pd in [100, 1000, 10000, tgt.denominator]:
                        c_pd = (tgt.numerator * d_pd) // tgt.denominator
                        if (Fraction(bsc.E_HI.numerator ** m_pd) * (d_pd ** k_pd)) < (
                            rhs_rat * (bsc.E_HI.denominator ** m_pd) * ((c_pd + d_pd) ** k_pd)
                        ):
                            found_pd = (m_pd, k_pd, c_pd, d_pd)
                            break
                    if found_pd is not None:
                        break
                assert found_pd is not None, f"PD E_HI cert failed at (n={n}, j={j}, k={k})"
                pd_cert = found_pd

            assert verify_pd_witness_cell_sharp_pdd(
                n, j, k, a, B0_rat, M_n_rat, lam_list, N_Q, facs, G_p, u_cert, pd_cert
            )
            witnesses.append({
                "j": j,
                "k": k,
                "a": a,
                "G_p": [G_p.numerator, G_p.denominator],
                "u_cert": [u_cert[0], u_cert[1], [u_cert[2].numerator, u_cert[2].denominator]],
                "pd_cert": list(pd_cert),
            })
    return witnesses


# ==============================================================================
# 3. Sound Stage-2 W-Sliced Solver (`a_strict_dmax -> a_cap_W(n, W_hi)`)
# ==============================================================================


def make_cells_for_interval(
    n: int,
    w_lo: Fraction,
    dp_cells: Sequence[Tuple[int, int, int]],
    H_uncond: Dict[int, Fraction],
    schur_w: Dict[Tuple[int, int, Fraction], Fraction],
    sc_caps: Dict[Tuple[int, int], int],
    gmap: Optional[Dict[Tuple[int, int], int]] = None,
) -> List[Tuple[int, int, int, Fraction, Fraction]]:
    """Expand W-sliced cells for [w_lo, w_hi], fixing max(H4_126_EFF, H_w[4]) on (4, 7)."""
    H_w: Dict[int, Fraction] = {}
    for r in range(4, 10):
        best = H_uncond[r]
        for (nn, rr, wl), hv in schur_w.items():
            if nn == n and rr == r and wl <= w_lo and hv > best:
                best = hv
        H_w[r] = best

    ext: List[Tuple[int, int, int, Fraction, Fraction]] = []
    for r, a_supp, Dc, Hr, fl in bsc.expand_tier_b_cells(n, dp_cells, H_w):
        if r == 4 and a_supp == 7 and Dc <= 126:
            Hr = max(Hr, H_w[4])
        cap = sc_caps.get((r, a_supp), Dc)
        if gmap is not None and (r, a_supp) in gmap:
            if gmap[(r, a_supp)] == 0:
                continue
            cap = min(cap, gmap[(r, a_supp)])
        ext.append((r, a_supp, min(Dc, cap), Hr, fl))
    return ext


def cells_to_float(cells_ext: Sequence[Tuple[int, int, int, Fraction, Fraction]]) -> List[Tuple[Any, ...]]:
    return [(r, a, Dc, float(Hr), float(fl)) for (r, a, Dc, Hr, fl) in cells_ext]


def step_shifts_pdd(
    n: int,
    a_prev_full: Sequence[int],
    a_cap_full: Sequence[int],
    B0_f: float,
    B_target_f: float,
    pdd_logs: Dict[int, float],
    M_f: float,
    log_lam_map: Dict[int, float],
    dmax_tab: Sequence[int],
) -> List[int]:
    """Single non-circular Stage-2 T8 shift advance capped strictly at a_cap_W(n, W_hi)."""
    a_next = list(a_prev_full)
    for j in range(1, n - 3):
        best_a = a_prev_full[j - 1]
        for a in range(a_prev_full[j - 1] + 1, a_cap_full[j - 1] + 1):
            ok = True
            for k in range(2, n - j + 1):
                if bsc.t3w_ok_Q(n, j, k, a):
                    continue
                e = n - k
                if e < len(dmax_tab) and bsc.u_bound_dmax_cell_float(
                    n, j, a, k, dmax_tab[e], M_f, log_lam_map
                ) < B_target_f - 0.001:
                    continue
                if bsc.class_pd_req_cell(n, j, a, k, B0_f, pdd_logs[k], M_f, log_lam_map) > B_target_f:
                    ok = False
                    break
            if ok:
                best_a = a
        a_next[j - 1] = best_a
    return a_next


def solve_interval_stage2_sound(
    n: int,
    cells_f: Sequence[Tuple[Any, ...]],
    a_init_sub: Sequence[int],
    a_cap_w_sub: Sequence[int],
    B0_init_f: float,
    B_tgt_f: float,
    pdd_logs: Dict[int, float],
    M_f: float,
    dmax_tab: Sequence[int],
    max_stages: int = 10,
    stop_at_target: bool = False,
) -> float:
    """Simulate a_strict_dmax -> a_cap_W with decreasing B_prior and cell-coupled PddWaste + Dmax."""
    a_cur = list(a_init_sub) + [0, 0, 0]
    a_cap_full = list(a_cap_w_sub) + [0, 0, 0]
    B_prior = B0_init_f
    for st_idx in range(max_stages):
        bsc_now, _, log_lam = bsc.eval_cells_float(n, cells_f, a_cur[: n - 4])
        if stop_at_target and bsc_now <= B_tgt_f - 0.002:
            return bsc_now
        if st_idx >= 1 and bsc_now + 0.02 < B_prior:
            B_prior = bsc_now + 0.02
        a_nxt = step_shifts_pdd(
            n, a_cur, a_cap_full, B_prior, B_tgt_f, pdd_logs, M_f, log_lam, dmax_tab
        )
        if a_nxt == a_cur:
            break
        a_cur = a_nxt
    return bsc.fast_eval_avec_float(n, cells_f, a_cur[: n - 4])[0]


def solve_global_stage2_plan(
    n: int,
    base_ints: Sequence[Tuple[Fraction, Fraction]],
    rpp_w_n: Dict[Fraction, List[int]],
    dp_cells: Sequence[Tuple[int, int, int]],
    H_uncond: Dict[int, Fraction],
    schur_w: Dict[Tuple[int, int, Fraction], Fraction],
    sc_caps: Dict[Tuple[int, int], int],
    gmap: Optional[Dict[Tuple[int, int], int]],
    a_init_sub: Sequence[int],
    B0_init_f: float,
    pdd_logs: Dict[int, float],
    M_f: float,
    dmax_tab: Sequence[int],
) -> float:
    """Binary-search minimum sound Stage-2 B_target across all base W intervals."""
    base_items = [
        (
            wl,
            wh,
            cells_to_float(make_cells_for_interval(n, wl, dp_cells, H_uncond, schur_w, sc_caps, gmap)),
        )
        for wl, wh in base_ints
    ]
    lo_floor = max(
        bsc.fast_eval_avec_float(n, cf, rpp_w_n[wh])[0]
        for _wl, wh, cf in base_items
    )
    if all(
        solve_interval_stage2_sound(
            n, cf, a_init_sub, rpp_w_n[wh], B0_init_f, lo_floor + 0.005, pdd_logs, M_f, dmax_tab
        ) <= lo_floor + 0.005
        for _wl, wh, cf in base_items
    ):
        return lo_floor
    lo, hi = lo_floor, B0_init_f
    for _ in range(22):
        mid = 0.5 * (lo + hi)
        if all(
            solve_interval_stage2_sound(
                n, cf, a_init_sub, rpp_w_n[wh], B0_init_f, mid, pdd_logs, M_f, dmax_tab
            ) <= mid
            for _wl, wh, cf in base_items
        ):
            hi = mid
        else:
            lo = mid
    return hi


def coarsen_intervals_stage2(
    n: int,
    base_ints: Sequence[Tuple[Fraction, Fraction]],
    rpp_w_n: Dict[Fraction, List[int]],
    dp_cells: Sequence[Tuple[int, int, int]],
    H_uncond: Dict[int, Fraction],
    schur_w: Dict[Tuple[int, int, Fraction], Fraction],
    sc_caps: Dict[Tuple[int, int], int],
    gmap: Optional[Dict[Tuple[int, int], int]],
    a_init_sub: Sequence[int],
    B0_init_f: float,
    B_tgt_f: float,
    pdd_logs: Dict[int, float],
    M_f: float,
    dmax_tab: Sequence[int],
) -> List[Tuple[Fraction, Fraction]]:
    """Greedily merge adjacent intervals when the merged interval still closes <= B_tgt_f - 0.02."""
    merged: List[Tuple[Fraction, Fraction]] = []
    for wl, wh in base_ints:
        if not merged:
            merged.append((wl, wh))
            continue
        cand_lo, cand_hi = merged[-1][0], wh
        cf = cells_to_float(make_cells_for_interval(n, cand_lo, dp_cells, H_uncond, schur_w, sc_caps, gmap))
        b_cand = solve_interval_stage2_sound(
            n, cf, a_init_sub, rpp_w_n[cand_hi], B0_init_f, B_tgt_f - 0.02, pdd_logs, M_f, dmax_tab,
            max_stages=8, stop_at_target=True,
        )
        if b_cand <= B_tgt_f - 0.02:
            merged[-1] = (cand_lo, cand_hi)
        else:
            merged.append((wl, wh))
    return merged


def evaluate_exact_interval_cells(
    n: int,
    cells_ext: Sequence[Tuple[int, int, int, Fraction, Fraction]],
    avec: Sequence[int],
) -> Tuple[List[Dict[str, Any]], Fraction]:
    certs = [
        bsc.evaluate_cell_exact(n, r, a, Dc, Hr, avec, last_F_floor=fl)
        for (r, a, Dc, Hr, fl) in cells_ext
    ]
    b_max = max(_q(c["B_prime"]) for c in certs)
    return certs, b_max


def build_exact_interval_stage2(
    n: int,
    w_lo: Fraction,
    w_hi: Fraction,
    cells_ext: Sequence[Tuple[int, int, int, Fraction, Fraction]],
    s1_cells: Sequence[Dict[str, Any]],
    a_init_sub: Sequence[int],
    a_cap_w_sub: Sequence[int],
    B0_rat: Fraction,
    B_tgt_rat: Fraction,
    D_val: int,
    facs: Sequence[Tuple[int, int]],
    M_n_rat: Fraction,
    dmax_tab: Sequence[int],
    primes: Sequence[int],
    pdd_logs: Dict[int, float],
) -> Dict[str, Any]:
    """Build exact Fraction cell tables, Dmax witnesses, and PddWaste PD witnesses for one W interval."""
    M_f = float(M_n_rat)
    B_tgt_f = float(B_tgt_rat)
    a_cur = list(a_init_sub) + [0, 0, 0]
    a_cap_full = list(a_cap_w_sub) + [0, 0, 0]

    # Precompute Stage-0 (a_strict_dmax) lambda map on this interval's cells (W-sliced/Genum capped!)
    # Note: strictDmaxCells_{n} is Stage-1 proved for any counterexample, and for Stage-2 cell-coupled
    # transitions at st_idx == 0 we either use s1_cells (exact strictDmaxCells_{n}) or cells_ext at a_init!
    # Using s1_cells keeps Stage-1 literally StagedCells.strictDmaxCells_{n}; let's also evaluate cells_ext
    # at a_init for B_prior tracking cleanly.
    s1_lam = bsc.compute_lam_map_from_cells(s1_cells)
    cells_init_w, b_init_rat = evaluate_exact_interval_cells(n, cells_ext, a_cur[: n - 4])

    stages: List[Dict[str, Any]] = []
    B_prior_rat = B0_rat
    cells_cur = cells_init_w if b_init_rat <= B0_rat else list(s1_cells)
    lam_cur = bsc.compute_lam_map_from_cells(cells_cur)
    b_cur_rat = min(b_init_rat, B0_rat)

    for st_idx in range(12):
        if st_idx >= 1:
            cand_cells, b_cand_rat = evaluate_exact_interval_cells(n, cells_ext, a_cur[: n - 4])
            cand_lam = bsc.compute_lam_map_from_cells(cand_cells)
            if b_cand_rat < B_prior_rat or cand_lam != lam_cur:
                if b_cand_rat < B_prior_rat:
                    B_prior_rat = b_cand_rat
                cells_cur = cand_cells
                lam_cur = cand_lam
            b_cur_rat = b_cand_rat
            if b_cur_rat <= B_tgt_rat:
                break

        log_lam = {r: bsc.log_frac(lam) for r, lam in lam_cur}
        a_next = step_shifts_pdd(
            n, a_cur, a_cap_full, float(B_prior_rat), B_tgt_f - 0.001, pdd_logs, M_f, log_lam, dmax_tab
        )
        assert a_next != a_cur, (
            f"Interval W=({w_lo},{w_hi}) stalled at stage {st_idx}, B={float(b_cur_rat):.4f} > target={B_tgt_f:.4f}"
        )
        dwits: List[Dict[str, Any]] = []
        skip_jk: List[Tuple[int, int]] = []
        for j in range(1, n - 3):
            a_j = a_next[j - 1]
            if a_j <= a_cur[j - 1]:
                continue
            for k in range(2, n - j + 1):
                if bsc.t3w_ok_Q(n, j, k, a_j):
                    continue
                e = n - k
                if e < len(dmax_tab):
                    dw = bsc.try_build_dmax_witness_cell(n, j, k, a_j, dmax_tab[e], M_n_rat, lam_cur, B_tgt_rat)
                    if dw is not None:
                        dwits.append(dw)
                        skip_jk.append((j, k))
        pd_wits = build_pd_witnesses_for_stage_pdd(
            n, a_cur, a_next, B_prior_rat, lam_cur, primes, facs, M_n_rat, skip_jk=skip_jk
        )
        stages.append({
            "stage": st_idx,
            "a_prev": list(a_cur[: n - 4]),
            "a_next": list(a_next[: n - 4]),
            "B_prior": [B_prior_rat.numerator, B_prior_rat.denominator],
            "lam_list": bsc.serialize_lam_list(lam_cur),
            "cells_prev": cells_cur if st_idx > 0 else None,
            "cells_prev_is_init": (st_idx == 0 and cells_cur is cells_init_w),
            "dmax_witnesses": dwits,
            "pd_witnesses": pd_wits,
        })
        a_cur = a_next

    final_certs, b_fin_rat = evaluate_exact_interval_cells(n, cells_ext, a_cur[: n - 4])
    assert b_fin_rat <= B_tgt_rat, (
        f"Failed to close W=({w_lo},{w_hi}): {float(b_fin_rat):.4f} > {float(B_tgt_rat):.4f}"
    )
    return {
        "W_lo": [w_lo.numerator, w_lo.denominator],
        "W_hi": [w_hi.numerator, w_hi.denominator],
        "a_init": list(a_init_sub),
        "a_final": list(a_cur[: n - 4]),
        "S": len(stages),
        "B_scen": [b_fin_rat.numerator, b_fin_rat.denominator],
        "B_scen_float": round(float(b_fin_rat), 4),
        "stages": stages,
        "cells": final_certs,
    }


def _solve_stage2_track_case(
    n: int,
    track_name: str,
    gmap: Optional[Dict[Tuple[int, int], int]],
    div_label: str,
    D_val: int,
    base_ints: Sequence[Tuple[Fraction, Fraction]],
    rpp_w_n: Dict[Fraction, List[int]],
    dp_cells: Sequence[Tuple[int, int, int]],
    H_uncond: Dict[int, Fraction],
    schur_w: Dict[Tuple[int, int, Fraction], Fraction],
    sc_caps: Dict[Tuple[int, int], int],
    s1_cells: Sequence[Dict[str, Any]],
    a_init_sub: Sequence[int],
    B0_rat: Fraction,
    M_n_rat: Fraction,
    dmax_tab: Sequence[int],
) -> Tuple[str, str, Dict[str, Any]]:
    """Build exact Stage-2 W-sliced solution + prime lists + PddWaste witnesses for one (track, divisor)."""
    facs = factorize_D(D_val)
    assert check_dvd_facs(D_val, facs)
    M_f = float(M_n_rat)
    B0_f = float(B0_rat)
    pdd_logs = {k: math.log(D_val) - math.log(pdd_bonus_list(facs, k)) for k in range(2, n + 1)}

    b_rppw_only = max(
        bsc.eval_cells_float(
            n, cells_to_float(make_cells_for_interval(n, wl, dp_cells, H_uncond, schur_w, sc_caps, gmap)), rpp_w_n[wh]
        )[0]
        for wl, wh in base_ints
    )

    b_plan = solve_global_stage2_plan(
        n, base_ints, rpp_w_n, dp_cells, H_uncond, schur_w, sc_caps, gmap,
        a_init_sub, B0_f, pdd_logs, M_f, dmax_tab,
    )
    cushion = 0.03
    while True:
        b_tgt_try = round(b_plan + cushion, 4)
        B_tgt_rat = Fraction(math.ceil(b_tgt_try * 10000), 10000)
        coarsened = coarsen_intervals_stage2(
            n, base_ints, rpp_w_n, dp_cells, H_uncond, schur_w, sc_caps, gmap,
            a_init_sub, B0_f, float(B_tgt_rat), pdd_logs, M_f, dmax_tab,
        )
        prime_variants: Dict[str, Any] = {}
        for pl_name, p_start in PMIN_LISTS[n]:
            pl = bsc.greedy_prime_list(B_tgt_rat, D_val, p_start)
            assert bsc.verify_log_bound_cert_sub(B_tgt_rat, D_val, pl["primes"], tuple(pl["cert_sub"]))
            prime_variants[pl_name] = pl

        if n == 18 and div_label == "baseLcm" and track_name in ("G_SetI", "G_SetII"):
            cert_q18 = bsc.build_log_bound_cert_sub(B_tgt_rat, D_val, SILVER_Q18)
            assert bsc.verify_log_bound_cert_sub(B_tgt_rat, D_val, SILVER_Q18, cert_q18)
            prime_variants["Silver_Q18"] = {
                "p_min": SILVER_Q18[0],
                "count": len(SILVER_Q18),
                "p_max": SILVER_Q18[-1],
                "primes": list(SILVER_Q18),
                "log_N": round(math.log(D_val) + sum(math.log(q) for q in SILVER_Q18), 6),
                "margin": round(math.log(D_val) + sum(math.log(q) for q in SILVER_Q18) - float(B_tgt_rat), 6),
                "cert_sub": list(cert_q18),
            }

        first_pl_key = PMIN_LISTS[n][0][0]
        try:
            interval_entries: List[Dict[str, Any]] = []
            for wl, wh in coarsened:
                ext = make_cells_for_interval(n, wl, dp_cells, H_uncond, schur_w, sc_caps, gmap)
                iv = build_exact_interval_stage2(
                    n, wl, wh, ext, s1_cells, a_init_sub, rpp_w_n[wh], B0_rat, B_tgt_rat,
                    D_val, facs, M_n_rat, dmax_tab, prime_variants[first_pl_key]["primes"], pdd_logs,
                )
                interval_entries.append(iv)
            for pl_name, pl in prime_variants.items():
                if pl_name == first_pl_key:
                    continue
                pl_wits: List[List[Dict[str, Any]]] = []
                for iv in interval_entries:
                    iv_st_wits: List[Dict[str, Any]] = []
                    for st in iv["stages"]:
                        lam_st = bsc.deserialize_lam_list(st["lam_list"])
                        Bp_st = _q(st["B_prior"])
                        skip_jk = [(dw["j"], dw["k"]) for dw in st["dmax_witnesses"]]
                        wits = build_pd_witnesses_for_stage_pdd(
                            n, st["a_prev"] + [0, 0, 0], st["a_next"] + [0, 0, 0],
                            Bp_st, lam_st, pl["primes"], facs, M_n_rat, skip_jk=skip_jk,
                        )
                        iv_st_wits.append({"stage": st["stage"], "witnesses": wits})
                    pl_wits.append(iv_st_wits)
                pl["interval_pd_witnesses"] = pl_wits
            break
        except AssertionError:
            cushion += 0.15
            if cushion > 2.5:
                raise

    b_scen_rat = max(_q(iv["B_scen"]) for iv in interval_entries)
    res = {
        "divisor_D": D_val,
        "facs": [[p, e] for p, e in facs],
        "B_rppW_only_float": round(b_rppw_only, 4),
        "B0_PB": [B0_rat.numerator, B0_rat.denominator],
        "B0_PB_float": round(B0_f, 4),
        "B_scen": [b_scen_rat.numerator, b_scen_rat.denominator],
        "B_scen_float": round(float(b_scen_rat), 4),
        "B_target": [B_tgt_rat.numerator, B_tgt_rat.denominator],
        "B_target_float": round(float(B_tgt_rat), 4),
        "num_intervals": len(interval_entries),
        "total_stages": sum(iv["S"] for iv in interval_entries),
        "total_dmax_witnesses": sum(len(st["dmax_witnesses"]) for iv in interval_entries for st in iv["stages"]),
        "total_pd_witnesses": sum(len(st["pd_witnesses"]) for iv in interval_entries for st in iv["stages"]),
        "intervals": interval_entries,
        "prime_lists": prime_variants,
    }
    return track_name, div_label, res


def _prepare_n_context(
    n: int,
    rpp_w_n: Dict[Fraction, List[int]],
    sc_caps_n: Dict[Tuple[int, int], int],
    genum_data: Dict[str, Any],
    old_case: Dict[str, Any],
) -> Dict[str, Any]:
    H_uncond = dict(bsc.HTAB_LEAN_QP.get(n, {}))
    for r in range(3, 10):
        if r not in H_uncond:
            H_uncond[r] = bsc.solve_schur_amgm_cert(n, r)[0]
    dp_cells = [
        (r, a_s, min(bsc.max_surviving_prod_dp(n, r, a_s)[0], bsc.gFull(r, a_s)))
        for r in range(4, 9)
        for a_s in range(r + 1, n + 1)
    ]
    dp_cells = [x for x in dp_cells if x[2] > 0]
    _, _, M_n_rat = bsc.sharp_M_bracket(n)
    dmax_tab = bsc.exact_D_max_table(n)
    s1_cells = old_case["stage1_PB"]["strict_dmax_cells"]
    B0_rat = _q(old_case["stage1_PB"]["B_PB_strict"])
    a_init_sub = list(old_case["shifts"]["a_strict_dmax"])
    w_his = sorted(rpp_w_n.keys())
    base_ints = [(Fraction(1, 2) if i == 0 else w_his[i - 1], w_his[i]) for i in range(len(w_his))]
    w_hi_max = max(rpp_w_n.keys())
    cells_r9 = [(9, a_s, sc_caps_n[(9, a_s)], float(H_uncond[9]), 0.0) for a_s in range(10, n + 1)]
    b_r9_max, arg_r9, _ = bsc.eval_cells_float(n, cells_r9, rpp_w_n[w_hi_max])

    track_defs: List[Tuple[str, Optional[Dict[Tuple[int, int], int]]]] = [("P", None)]
    if n == 18:
        track_defs.append(("G_SetI", {(c["r"], c["a"]): c["maxg"] for c in genum_data["n18_SetI"]["cells"]}))
        track_defs.append(("G_SetII", {(c["r"], c["a"]): c["maxg"] for c in genum_data["n18_SetII"]["cells"]}))
    else:
        track_defs.append(("G", {(c["r"], c["a"]): c["maxg"] for c in genum_data[f"n{n}"]["cells"]}))

    return {
        "n": n,
        "H_uncond": H_uncond,
        "dp_cells": dp_cells,
        "M_n_rat": M_n_rat,
        "dmax_tab": dmax_tab,
        "s1_cells": s1_cells,
        "B0_rat": B0_rat,
        "a_init_sub": a_init_sub,
        "base_ints": base_ints,
        "b_r9_max": b_r9_max,
        "arg_r9": list(arg_r9),
        "track_defs": track_defs,
    }


def _worker_solve_track_div(
    args: Tuple[
        int,
        str,
        Optional[Dict[Tuple[int, int], int]],
        str,
        int,
        Sequence[Tuple[Fraction, Fraction]],
        Dict[Fraction, List[int]],
        Sequence[Tuple[int, int, int]],
        Dict[int, Fraction],
        Dict[Tuple[int, int, Fraction], Fraction],
        Dict[Tuple[int, int], int],
        Sequence[Dict[str, Any]],
        Sequence[int],
        Fraction,
        Fraction,
        Sequence[int],
    ]
) -> Tuple[int, str, str, float, Dict[str, Any]]:
    t0 = time.time()
    (
        n, tname, gmap, div_label, D_val, base_ints, rpp_w_n,
        dp_cells, H_uncond, schur_w, sc_caps_n, s1_cells, a_init_sub, B0_rat, M_n_rat, dmax_tab,
    ) = args
    _, _, res = _solve_stage2_track_case(
        n, tname, gmap, div_label, D_val, base_ints, rpp_w_n,
        dp_cells, H_uncond, schur_w, sc_caps_n, s1_cells, a_init_sub, B0_rat, M_n_rat, dmax_tab,
    )
    return n, tname, div_label, round(time.time() - t0, 2), res


def verify_case(n: int, case: Dict[str, Any], s1_cells: Sequence[Dict[str, Any]]) -> None:
    """Re-verify every interval cover, cell cert, lambda, Dmax, PddWaste, and prime cert in case."""
    M_n_rat = _q(case["sharp_M"])
    B0_rat = _q(case["B_PB_strict"])

    for tname, divs in case["stage2_W"].items():
        for div_label, res in divs.items():
            D_val = int(res["divisor_D"])
            facs = [tuple(x) for x in res["facs"]]
            assert check_dvd_facs(D_val, facs)
            B_tgt_rat = _q(res["B_target"])
            B_scen_rat = _q(res["B_scen"])
            assert B_scen_rat <= B_tgt_rat
            s2_ints = [(_q(iv["W_lo"]), _q(iv["W_hi"])) for iv in res["intervals"]]
            assert check_w_cover(n, s2_ints), f"n={n} {tname}/{div_label} checkWCover failed"

            for pl in res["prime_lists"].values():
                assert bsc.verify_log_bound_cert_sub(B_tgt_rat, D_val, pl["primes"], tuple(pl["cert_sub"]))

            first_pl_key = PMIN_LISTS[n][0][0]
            N_Q_first = math.prod(res["prime_lists"][first_pl_key]["primes"])
            for iv_idx, iv in enumerate(res["intervals"]):
                for c in iv["cells"]:
                    assert bsc.checkCellFinal(
                        n, c["r"], c["m"], _q(c["X"]),
                        [_q(x) for x in c["Fs"]], [_q(x) for x in c["ds"]],
                        _q(c["B_prime"]), B_scen_rat,
                        (c["cert"][0], c["cert"][1], _q(c["cert"][2])),
                    )
                for st in iv["stages"]:
                    lam_st = bsc.deserialize_lam_list(st["lam_list"])
                    Bp_st = _q(st["B_prior"])
                    assert Bp_st <= B0_rat
                    if st["cells_prev"] is not None:
                        assert check_cell_lambda(lam_st, st["cells_prev"])
                    elif st["stage"] == 0 and not st.get("cells_prev_is_init", False):
                        assert check_cell_lambda(lam_st, s1_cells)
                    for dw in st["dmax_witnesses"]:
                        assert bsc.verify_dmax_witness_cell_sharp(
                            n, dw["j"], dw["k"], dw["Dmax"], M_n_rat,
                            _q(dw["F"]), _q(dw["etaSq"]), lam_st, B_tgt_rat,
                            (dw["u_cert"][0], dw["u_cert"][1], _q(dw["u_cert"][2])),
                        )
                    for pw in st["pd_witnesses"]:
                        assert verify_pd_witness_cell_sharp_pdd(
                            n, pw["j"], pw["k"], pw["a"], Bp_st, M_n_rat, lam_st,
                            N_Q_first, facs, _q(pw["G_p"]),
                            (pw["u_cert"][0], pw["u_cert"][1], _q(pw["u_cert"][2])),
                            tuple(pw["pd_cert"]),
                        )
                for pl in res["prime_lists"].values():
                    if "interval_pd_witnesses" not in pl:
                        continue
                    N_Q_pl = math.prod(pl["primes"])
                    for st_idx, st in enumerate(iv["stages"]):
                        lam_st = bsc.deserialize_lam_list(st["lam_list"])
                        Bp_st = _q(st["B_prior"])
                        for pw in pl["interval_pd_witnesses"][iv_idx][st_idx]["witnesses"]:
                            assert verify_pd_witness_cell_sharp_pdd(
                                n, pw["j"], pw["k"], pw["a"], Bp_st, M_n_rat, lam_st,
                                N_Q_pl, facs, _q(pw["G_p"]),
                                (pw["u_cert"][0], pw["u_cert"][1], _q(pw["u_cert"][2])),
                                tuple(pw["pd_cert"]),
                            )


def main() -> None:
    parser = argparse.ArgumentParser(description="Build sound W-sliced staged cells for k = 18..21.")
    parser.add_argument("--out", default=str(DEFAULT_OUT))
    parser.add_argument("--workers", type=int, default=DEFAULT_WORKERS)
    parser.add_argument("--n", type=int, nargs="*", default=[17, 18, 19, 20])
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()

    old_cases = json.loads(STAGED_JSON.read_text(encoding="utf-8"))["cases"]
    out_path = Path(args.out)

    if args.verify_only:
        data = json.loads(out_path.read_text(encoding="utf-8"))
        for n_s in sorted(data["cases"], key=int):
            verify_case(int(n_s), data["cases"][n_s], old_cases[n_s]["stage1_PB"]["strict_dmax_cells"])
            print(f"[verify-only] n={n_s} OK")
        print("All W-sliced JSON certificates verified cleanly.")
        return

    t_start = time.time()
    rpp_w = parse_budget_tables_w()
    schur_w = parse_schur_w_table()
    sc_caps = parse_sc_caps()
    genum_data = json.loads(GENUM_JSON.read_text(encoding="utf-8"))

    contexts: Dict[int, Dict[str, Any]] = {}
    tasks = []
    for n in sorted(args.n):
        ctx = _prepare_n_context(n, rpp_w[n], sc_caps[n], genum_data, old_cases[str(n)])
        contexts[n] = ctx
        schur_w_n = {k: v for k, v in schur_w.items() if k[0] == n}
        for tname, gmap in ctx["track_defs"]:
            for div_label, D_val in [("baseLcm", bsc.BASE_LCM[n]), ("D_forced", bsc.FORCED_DN[n])]:
                tasks.append((
                    n, tname, gmap, div_label, D_val, ctx["base_ints"], rpp_w[n],
                    ctx["dp_cells"], ctx["H_uncond"], schur_w_n, sc_caps[n],
                    ctx["s1_cells"], ctx["a_init_sub"], ctx["B0_rat"], ctx["M_n_rat"], ctx["dmax_tab"],
                ))

    stage2_by_n: Dict[int, Dict[str, Dict[str, Any]]] = {n: {} for n in contexts}
    workers = max(1, min(args.workers, len(tasks)))
    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers) as ex:
            futs = [ex.submit(_worker_solve_track_div, task) for task in tasks]
            for fut in as_completed(futs):
                n, tname, div_label, dt, res = fut.result()
                stage2_by_n[n].setdefault(tname, {})[div_label] = res
                print(
                    f"[done {dt}s] n={n} {tname}/{div_label}: scen={res['B_scen_float']:.4f}, "
                    f"tgt={res['B_target_float']:.4f}, ints={res['num_intervals']}, pd={res['total_pd_witnesses']}",
                    flush=True,
                )
    else:
        for task in tasks:
            n, tname, div_label, dt, res = _worker_solve_track_div(task)
            stage2_by_n[n].setdefault(tname, {})[div_label] = res
            print(
                f"[done {dt}s] n={n} {tname}/{div_label}: scen={res['B_scen_float']:.4f}, "
                f"tgt={res['B_target_float']:.4f}, ints={res['num_intervals']}, pd={res['total_pd_witnesses']}",
                flush=True,
            )

    cases: Dict[str, Any] = {}
    for n, ctx in contexts.items():
        M_n_rat = ctx["M_n_rat"]
        B0_rat = ctx["B0_rat"]
        # Preserve canonical track key ordering
        ordered_s2 = {tname: stage2_by_n[n][tname] for tname, _ in ctx["track_defs"]}
        cases[str(n)] = {
            "n": n,
            "k": n + 1,
            "sharp_M": [M_n_rat.numerator, M_n_rat.denominator],
            "B_PB_strict": [B0_rat.numerator, B0_rat.denominator],
            "B_PB_strict_float": round(float(B0_rat), 4),
            "a_strict_dmax": ctx["a_init_sub"],
            "r9_max_float": round(ctx["b_r9_max"], 4),
            "r9_worst_cell": ctx["arg_r9"],
            "stage2_W": ordered_s2,
        }

    for n_s in sorted(cases, key=int):
        verify_case(int(n_s), cases[n_s], old_cases[n_s]["stage1_PB"]["strict_dmax_cells"])
        c = cases[n_s]
        parts = []
        for tname, divs in c["stage2_W"].items():
            for dlab, dr in divs.items():
                pl0 = next(iter(dr["prime_lists"].values()))
                parts.append(
                    f"{tname}/{dlab}: scen={dr['B_scen_float']:.2f}, tgt={dr['B_target_float']:.2f} "
                    f"({dr['num_intervals']} ints, {dr['total_pd_witnesses']} pd, pmax={pl0['p_max']})"
                )
        print(f"n={n_s} (k={int(n_s)+1}, S1={c['B_PB_strict_float']}): " + " | ".join(parts))

    out_obj = {
        "metadata": {
            "algo": "Stage1(strictDmax) -> Stage2 W-sliced PB->PD (RppAllOKW M=64, PddWaste + Dmax)",
            "mit_attribution": "David H. Silver (github.com/silverdavi/lonely-runner, Zenodo 10.5281/zenodo.24822932)",
            "total_elapsed_s": round(time.time() - t_start, 2),
        },
        "cases": cases,
    }
    out_path.write_text(json.dumps(out_obj, indent=2), encoding="utf-8")
    print(f"Wrote {out_path} in {out_obj['metadata']['total_elapsed_s']}s")


if __name__ == "__main__":
    main()
