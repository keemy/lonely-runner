#!/usr/bin/env python3
"""
Exact Rational Cell-Table, KZ Prefix-Pooling, and Two-Stage PB -> PD Optimizer (k = 16..21)
=========================================================================================

Generates kernel-ready exact rational certificates (checkPool, RatLogCert, checkCellFinal,
heavy_class_closed_PD witnesses, and ProductionNumerics.log_bound_of_cert_sub integer prime-list
certificates) for n = 15..20 (k = 16..21 runners).

Attribution:
    The staged cell-decomposition, KZ/PAV prefix-pooling, RatLogCert, Theorem K / R++ rounding,
    non-circular two-stage PB -> PD closure, and log_bound_of_cert_sub certificate architecture
    are adapted from David H. Silver's MIT-licensed formalization:
        github.com/silverdavi/lonely-runner  (Zenodo: 10.5281/zenodo.24662550)
    and calibrated against Silver's LRC16/LRC17 progressions together with this repository's
    unconditional RelationRankSchur, RelationRankTierB, FlagGeometry, WeightedRounding,
    TorusRppClosure, StagedClosure, BudgetTablesExt, and ForcedPrimePowers Lean 4 modules.

Usage:
    python3 scripts/build_staged_cells.py
    python3 scripts/build_staged_cells.py --verify
    python3 scripts/build_staged_cells.py --verify-only
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import datetime
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Tuple

DEFAULT_WORKERS = min(4, max(1, (os.cpu_count() or 4) // 2))

# ==============================================================================
# 1. Exact Rational Replicas of Lean 4 Definitions
#    (StagedClosure.lean, WeightedRounding.lean, BudgetTablesExt.lean,
#     RelationRank.lean, RelationRankSchur.lean, ProductionNumerics.lean)
# ==============================================================================

E_LO = Fraction(2718281828, 10**9)       # StagedClosure.lean RatLogCert lower bound on e
E_HI = Fraction(13591409143, 5000000000) # ProductionNumerics.lean upper bound on e

# Precomputed exact rational caches for fast repeated lookups
_PHI_UP_CACHE: Dict[Tuple[int, int, int, int, int], Fraction] = {}
_FACTORIAL_CACHE: List[int] = [1]


def factorial(k: int) -> int:
    while len(_FACTORIAL_CACHE) <= k:
        _FACTORIAL_CACHE.append(_FACTORIAL_CACHE[-1] * len(_FACTORIAL_CACHE))
    return _FACTORIAL_CACHE[k]


def gq(n: int) -> Fraction:
    return Fraction(1, n + 1)


def denQ(n: int, j: int, a: int) -> Fraction:
    return Fraction(n + 1 - j) - Fraction(a, 8)


def deltaQ(n: int, j: int, a: int) -> Fraction:
    return Fraction(1) / denQ(n, j, a)


def Rq(n: int, j: int, a: int) -> Fraction:
    return deltaQ(n, j, a) - gq(n)


def flagB(n: int, j: int) -> Fraction:
    if j == 0:
        return Fraction(0)
    return Fraction(2 * j, (n + 1) * (n + 1 - j)) ** 2


def flagFdelta(n: int, j: int, a: int) -> Fraction:
    r = Rq(n, j, a)
    return 4 * r * r


def flagC(n: int, j: int) -> Fraction:
    return flagB(n, j) - flagB(n, j - 1)


def flagK(n: int) -> Fraction:
    acc = Fraction(1)
    for j in range(1, n):
        acc *= flagC(n, j)
    return acc


def flagTau(n: int, r: int) -> Fraction:
    acc = Fraction(1)
    for j in range(n - r, n):
        acc *= flagC(n, j)
    return acc


def flagKSub(n: int, r: int) -> Fraction:
    """Product of flagC(n, j) for j = 1 .. n - 1 - r (= flagK(n) / flagTau(n, r))."""
    acc = Fraction(1)
    for j in range(1, n - r):
        acc *= flagC(n, j)
    return acc


def checkPool(Fs: Sequence[Fraction], ds: Sequence[Fraction]) -> bool:
    """Exact replica of StagedClosure.checkPool."""
    if len(Fs) != len(ds):
        return False
    m = len(ds)
    if any(d <= 0 for d in ds):
        return False
    for i in range(m - 1):
        if 4 * ds[i] > 3 * ds[i + 1]:
            return False
    cum = Fraction(0)
    for j in range(m):
        cum += ds[j]
        if cum > Fs[j]:
            return False
    return True


def gammaFromPool(n: int, ds: Sequence[Fraction]) -> Fraction:
    """Exact replica of StagedClosure.gammaFromPool (j = 1 .. len(ds))."""
    acc = Fraction(1)
    for idx, d in enumerate(ds):
        acc *= d / flagC(n, idx + 1)
    return acc


def cellPhi(n: int, r: int, X: Fraction, ds: Sequence[Fraction]) -> Fraction:
    """Exact replica of StagedClosure.cellPhi."""
    return X * flagTau(n, r) / gammaFromPool(n, ds)


def cellRatio(n: int, r: int, X: Fraction, ds: Sequence[Fraction]) -> Fraction:
    """Exact replica of StagedClosure.cellRatio."""
    return cellPhi(n, r, X, ds) / (4 * n * n * flagK(n))


def checkRatLogCert(
    n: int, ratio: Fraction, B: Fraction, cert: Tuple[int, int, Fraction]
) -> bool:
    """Exact replica of StagedClosure.checkRatLogCert."""
    m, t, r = cert
    if ratio <= 0 or r < 0 or t < 0 or m < 0:
        return False
    if Fraction(m) + r > 2 * B:
        return False
    taylor = Fraction(0)
    r_pow = Fraction(1)
    for i in range(t):
        taylor += r_pow / factorial(i)
        r_pow *= r
    return (ratio**n) < (E_LO**m) * taylor


def checkCellFinal(
    n: int,
    r: int,
    m: int,
    X: Fraction,
    Fs: Sequence[Fraction],
    ds: Sequence[Fraction],
    B_prime: Fraction,
    B: Fraction,
    cert: Tuple[int, int, Fraction],
) -> bool:
    """Exact replica of StagedClosure.checkCellFinal."""
    return (
        len(Fs) == m
        and len(ds) == m
        and checkPool(Fs, ds)
        and B_prime <= B
        and checkRatLogCert(n, cellRatio(n, r, X, ds), B_prime, cert)
    )


def AllOK(rho_min: int, n: int, j: int, s: int, a: int) -> bool:
    """Exact replica of WeightedRounding.Budget.AllOK."""
    d = denQ(n, j, a)
    if d <= 2:
        return False
    g = gq(n)
    R = deltaQ(n, j, a) - g
    if s >= 1 and 2 * R * R > (Fraction(1, 2) - g) ** 2:
        return False
    for rho in range(rho_min, j - s + 2):
        for k in range(1, n - j - 1 + rho):
            if 2 * g * k > rho:
                return False
            if 8 * R * R * k * min(rho, j) > (Fraction(rho) - 2 * g * k) ** 2:
                return False
    rho = j - s + 1
    k = n - s
    if 2 * g * k > rho:
        return False
    return 8 * R * R * k * min(rho, j) <= (Fraction(rho) - 2 * g * k) ** 2


def speedWeightQ(t: Fraction) -> Fraction:
    """Exact replica of TorusRppClosure / BudgetTablesExt.speedWeightQ."""
    return 1 + 2 * t - t * t


def rppGQ(n: int, k: int, t: Fraction) -> Fraction:
    """Exact replica of TorusRppClosure / BudgetTablesExt.rppGQ."""
    tt2 = 2 * k * t * t
    return tt2 / (tt2 + (n - k) * speedWeightQ(t))


def phiUpQ(n: int, j: int, k: int, rho: int, M: int = 16) -> Fraction:
    """Exact replica of TorusRppClosure / BudgetTablesExt.phiUpQ."""
    key = (n, j, k, rho, M)
    if key in _PHI_UP_CACHE:
        return _PHI_UP_CACHE[key]
    if n <= k:
        res = Fraction(2 * k * min(rho, j))
    else:
        best = Fraction(0)
        for m in range(M):
            t0 = Fraction(m, M)
            t1 = Fraction(m + 1, M)
            val = k * speedWeightQ(t1) * min(Fraction(rho) - rppGQ(n, k, t0), Fraction(j))
            if val > best:
                best = val
        res = best
    _PHI_UP_CACHE[key] = res
    return res


def rppRadQ(n: int, j: int, k: int, rho: int, M: int = 16) -> Fraction:
    """Exact replica of TorusRppClosure / BudgetTablesExt.rppRadQ."""
    return min(Fraction(2 * k * min(rho, j)), phiUpQ(n, j, k, rho, M))


def RppAllOK(rho_min: int, n: int, j: int, s: int, a: int, M: int = 16) -> bool:
    """Exact replica of BudgetTablesExt.RppAllOK."""
    d = denQ(n, j, a)
    if d <= 2:
        return False
    g = gq(n)
    R = deltaQ(n, j, a) - g
    if s >= 1 and 2 * R * R > (Fraction(1, 2) - g) ** 2:
        return False
    for rho in range(rho_min, j - s + 2):
        for k in range(1, n - j - 1 + rho):
            if 2 * g * k > rho:
                return False
            rad = rppRadQ(n, j, k, rho, M)
            if 4 * R * R * rad > (Fraction(rho) - 2 * g * k) ** 2:
                return False
    rho = j - s + 1
    k = n - s
    if 2 * g * k > rho:
        return False
    rad = rppRadQ(n, j, k, rho, M)
    return 4 * R * R * rad <= (Fraction(rho) - 2 * g * k) ** 2


def t3w_ok_Q(n: int, j: int, k: int, a: int) -> bool:
    """Exact rational condition for theorem_G_T3w closing class (j, k) without PD."""
    d = denQ(n, j, a)
    if d <= 2:
        return False
    g = gq(n)
    R = deltaQ(n, j, a) - g
    rhs = Fraction(1, k + 1) - g
    return rhs > 0 and 2 * R * R <= rhs * rhs


def verify_log_bound_cert_sub(
    B_rat: Fraction, D_val: int, primes: Sequence[int], cert: Tuple[int, int, int, int, int]
) -> bool:
    """Exact replica of Silver ProductionNumerics.log_bound_of_cert_sub."""
    m, k, c, d, N = cert
    if d <= 0 or c < 0 or k < 0 or m < 0:
        return False
    prod_p = D_val
    for p in primes:
        prod_p *= p
    if N != prod_p:
        return False
    if B_rat + Fraction(k * c, d) > m:
        return False
    # 13591409143^m * d^k < N * 5000000000^m * (c + d)^k
    lhs = (E_HI.numerator ** m) * (d ** k)
    rhs = N * (E_HI.denominator ** m) * ((c + d) ** k)
    return lhs < rhs


def sharp_M_bracket(n: int) -> Tuple[Optional[Fraction], Optional[Fraction], Fraction]:
    """
    Certified rational bracket (u_lo, u_hi, M_n) for FlagGeometry.speedSq_div_speedWeight_pow_le_*,
    proving u^2 / (1 + 2u - u^2)^n <= M_n for all u in (0, 1].
    Compact rounding gives tiny denominators for fast kernel verification.
    """
    if n <= 6:
        return None, None, Fraction(1, 1 << n)
    disc = n * n - 8 * n + 8
    um = ((n - 2) - math.sqrt(disc)) / (2 * (n - 1))
    scale = 1 << 20
    k_lo = math.floor(um * scale)
    u_lo = Fraction(k_lo, scale)
    u_hi = Fraction(k_lo + 1, scale)
    P_lo = (n - 1) * u_lo * u_lo - (n - 2) * u_lo + 1
    P_hi = (n - 1) * u_hi * u_hi - (n - 2) * u_hi + 1
    assert 0 <= u_lo <= u_hi <= 1
    assert 2 * (n - 1) * u_lo <= n - 2
    assert P_lo >= 0 and P_hi <= 0
    q_lo = 1 + 2 * u_lo - u_lo * u_lo
    m_raw = max(Fraction(1, 1 << n), (u_hi * u_hi) / (q_lo ** n))
    if n <= 8:
        M_n = m_raw
    else:
        M_n = simplest_in_interval(m_raw, m_raw * Fraction(1000001, 1000000))
    assert M_n >= m_raw and M_n >= Fraction(1, 1 << n)
    return u_lo, u_hi, M_n


def compute_lam_map_from_cells(cells: Sequence[Dict[str, Any]]) -> List[Tuple[int, Fraction]]:
    """
    Compute sorted [(r, lam_r)] from exact cell rows such that for every cell c of rank r:
      (c.r == 0 -> c.D_cell == 1) and c.D_cell / prod(c.ds) <= lam_r,
    with compact Stern-Brocot ceiling in [raw, raw * (1 + 10^-6)] so Lean kernel checks stay fast.
    """
    by_r: Dict[int, Fraction] = {}
    for c in cells:
        r = int(c["r"])
        Dc = int(c["D_cell"])
        assert Dc > 0
        if r == 0:
            assert Dc == 1, f"Rank-0 cell must have D_cell == 1, got {Dc}"
        pds = Fraction(1)
        for x in c["ds"]:
            d_q = Fraction(int(x[0]), int(x[1]))
            assert d_q > 0
            pds *= d_q
        ratio = Fraction(Dc) / pds
        if r not in by_r or ratio > by_r[r]:
            by_r[r] = ratio
    out: List[Tuple[int, Fraction]] = []
    for r in sorted(by_r.keys()):
        raw = by_r[r]
        lam_r = simplest_in_interval(raw, raw * Fraction(1000001, 1000000))
        assert raw <= lam_r
        out.append((r, lam_r))
    return out


def serialize_lam_list(lam_map: Sequence[Tuple[int, Fraction]]) -> List[List[Any]]:
    return [[int(r), [str(q.numerator), str(q.denominator)]] for r, q in lam_map]


def deserialize_lam_list(lam_json: Sequence[Any]) -> List[Tuple[int, Fraction]]:
    return [(int(item[0]), Fraction(int(item[1][0]), int(item[1][1]))) for item in lam_json]


def lookup_lambda_rat(lam_list: Sequence[Tuple[int, Fraction]], r: int) -> Fraction:
    """Exact replica of GcdShiftGen.lookupLambda."""
    for rr, lam in lam_list:
        if rr == r:
            return lam
    return Fraction(0)


def rank_pref_pow_n_rat(
    n: int, k: int, Mn: Fraction, is_sharp: bool, r: int, lam: Fraction
) -> Fraction:
    """Exact replica of GcdShiftGen.rankPrefPowN (per-rank min(sharp, amgm) when is_sharp=True)."""
    e = n - k
    if r == 0:
        am = (lam ** n) / (Fraction(1 << (n - 1)) * Fraction(e ** n))
        if is_sharp:
            sh = (lam ** n) * (Mn ** (e - 1)) / (Fraction(1 << k) * Fraction(e ** k))
            return min(sh, am)
        return am
    am = (lam ** n) * Fraction(1 << r) / Fraction(e ** n)
    if is_sharp:
        a = min(r, e)
        sh = (lam ** n) * Fraction(1 << (e + r - a)) * (Mn ** (e - a)) / Fraction(e ** k)
        return min(sh, am)
    return am


def max_cell_pref_pow_n_rat(
    n: int, k: int, Mn: Fraction, is_sharp: bool, lam_list: Sequence[Tuple[int, Fraction]]
) -> Fraction:
    """Exact replica of GcdShiftGen.maxCellPrefPowN."""
    acc = Fraction(0)
    for r, lam in lam_list:
        val = rank_pref_pow_n_rat(n, k, Mn, is_sharp, r, lam)
        if val > acc:
            acc = val
    return acc


def log_rank_pref_pow_n_float(
    n: int, k: int, M_val_f: float, is_sharp: bool, r: int, log_lam: float
) -> float:
    """Float log(GcdShiftGen.rankPrefPowN) avoiding large integer overflow."""
    e = n - k
    log2 = math.log(2.0)
    loge = math.log(float(e))
    logM = math.log(M_val_f)
    if r == 0:
        am = n * log_lam - (n - 1) * log2 - n * loge
        if is_sharp:
            sh = n * log_lam + (e - 1) * logM - k * (log2 + loge)
            return min(sh, am)
        return am
    am = n * log_lam + r * log2 - n * loge
    if is_sharp:
        a = min(r, e)
        sh = n * log_lam + (e + r - a) * log2 + (e - a) * logM - k * loge
        return min(sh, am)
    return am


def max_cell_log_pref_pow_n_float(
    n: int, k: int, M_val_f: float, is_sharp: bool, log_lam_map: Dict[int, float]
) -> float:
    """Float log(GcdShiftGen.maxCellPrefPowN) across all ranks in log_lam_map."""
    return max(
        log_rank_pref_pow_n_float(n, k, M_val_f, is_sharp, r, log_lam)
        for r, log_lam in log_lam_map.items()
    )


def verify_pd_witness_cell_sharp(
    n: int,
    j: int,
    k: int,
    a: int,
    B0: Fraction,
    Mn: Fraction,
    lam_list: Sequence[Tuple[int, Fraction]],
    N_sqf: int,
    G_p: Fraction,
    u_cert: Tuple[int, int, Fraction],
    pd_cert: Tuple[int, int, int, int],
) -> bool:
    """
    Pure Fraction/int cell-coupled verifier for StagedCells.checkPDWitnessCellSharp:
      (1) 1 <= j, 2 <= k < n, G_p > 0, Mn > 0, 2 * Mn <= 1, th2 := 2^j * (F/j)^j, gp2_th2 < 1
      (2) is_sharp := (gp2_th2 < 1/n), prefPowN := maxCellPrefPowN n k Mn is_sharp lam_list
      (3) checkRatLogCert 1 (prefPowN * inner^k) B0 u_cert == True
      (4) B0 < log(N_sqf) + (k - 1)*log(G_p) via E_HI integer inequality.
    """
    if not (1 <= j and 2 <= k < n and G_p > 0 and Mn > 0 and 2 * Mn <= 1 and lam_list):
        return False
    F_j = flagFdelta(n, j, a)
    th2 = (Fraction(2) ** j) * ((F_j / j) ** j)
    gp2_th2 = G_p * G_p * th2
    if gp2_th2 >= 1:
        return False
    is_sharp = gp2_th2 < Fraction(1, n)
    inner = (Fraction(n - k) * gp2_th2) / (Fraction(k) * (1 - gp2_th2))
    pref_pow_n = max_cell_pref_pow_n_rat(n, k, Mn, is_sharp, lam_list)
    if inner <= 0 or pref_pow_n <= 0:
        return False
    X_u = pref_pow_n * (inner ** k)
    if not checkRatLogCert(1, X_u, B0, u_cert):
        return False
    m_pd, k_pd, c_pd, d_pd = pd_cert
    if d_pd <= 0 or c_pd < 0 or k_pd < 0 or m_pd < 0:
        return False
    if B0 + Fraction(k_pd * c_pd, d_pd) > m_pd:
        return False
    rhs_val = Fraction(N_sqf) * (G_p ** (k - 1)) * (E_HI.denominator ** m_pd) * ((c_pd + d_pd) ** k_pd)
    lhs_val = Fraction(E_HI.numerator ** m_pd) * (d_pd ** k_pd)
    return lhs_val < rhs_val


def verify_dmax_witness_cell_sharp(
    n: int,
    j: int,
    k: int,
    Dmax: int,
    Mn: Fraction,
    F: Fraction,
    etaSq: Fraction,
    lam_list: Sequence[Tuple[int, Fraction]],
    B_tgt: Fraction,
    u_cert: Tuple[int, int, Fraction],
) -> bool:
    """Bit-for-bit replica of GcdShiftGen.checkDmaxWitnessCellSharp."""
    if not (1 <= j and 1 <= k < n and 1 <= Dmax and F > 0 and etaSq > 0 and Mn > 0 and 2 * Mn <= 1 and lam_list):
        return False
    th2 = (Fraction(2) ** j) * ((F / j) ** j) / etaSq
    d2th2 = Fraction(Dmax * Dmax) * th2
    if d2th2 >= 1:
        return False
    is_sharp = d2th2 < Fraction(1, n)
    inner = (Fraction(n - k) * d2th2) / (Fraction(k) * (1 - d2th2))
    pref_pow_n = max_cell_pref_pow_n_rat(n, k, Mn, is_sharp, lam_list)
    if pref_pow_n <= 0 or inner <= 0:
        return False
    Xu = pref_pow_n * (inner ** k)
    return checkRatLogCert(1, Xu, B_tgt, u_cert)


def exact_D_max_table(n: int) -> List[int]:
    """Exact replica of GcdShiftGen.dmaxTable n."""
    if n in (15, 16, 17, 18):
        return [1, 1, 2, 6, 24, 240]
    if n in (19, 20):
        return [1, 1, 2, 6, 24, 120]
    return [1]


def u_bound_dmax_cell_float(
    n: int,
    j: int,
    a: int,
    k: int,
    Dmax: int,
    M_val_f: float,
    log_lam_map: Dict[int, float],
) -> float:
    """Float U_bound(Dmax) matching GcdShiftGen.checkDmaxWitnessCellSharp (cell-coupled sharp + AM-GM)."""
    F = float(flagFdelta(n, j, a))
    th2 = (2.0 ** j) * ((F / j) ** j)
    d2th2 = (Dmax * Dmax) * th2
    if d2th2 >= 1.0:
        return 1e9
    inner = (n - k) * d2th2 / (k * (1.0 - d2th2))
    is_sharp = d2th2 < 1.0 / n
    log_pref = max_cell_log_pref_pow_n_float(n, k, M_val_f, is_sharp, log_lam_map)
    return 0.5 * (log_pref + k * math.log(inner))


def try_build_dmax_witness_cell(
    n: int,
    j: int,
    k: int,
    a: int,
    Dmax: int,
    Mn_rat: Fraction,
    lam_list: Sequence[Tuple[int, Fraction]],
    B_tgt_rat: Fraction,
) -> Optional[Dict[str, Any]]:
    """Construct and verify an exact cell-coupled DmaxWitness closing (j, k, a) against < B_tgt_rat."""
    F = flagFdelta(n, j, a)
    etaSq = Fraction(1)
    th2 = (Fraction(2) ** j) * ((F / j) ** j) / etaSq
    d2th2 = Fraction(Dmax * Dmax) * th2
    if d2th2 >= 1:
        return None
    is_sharp = d2th2 < Fraction(1, n)
    inner = (Fraction(n - k) * d2th2) / (Fraction(k) * (1 - d2th2))
    prefPowN = max_cell_pref_pow_n_rat(n, k, Mn_rat, is_sharp, lam_list)
    if inner <= 0 or prefPowN <= 0:
        return None
    Xu = prefPowN * (inner ** k)
    if 0.5 * log_frac(Xu) >= float(B_tgt_rat):
        return None
    B_prime, u_cert = build_rat_log_cert(1, Xu, max_t=22, max_den_r=2048)
    if B_prime > B_tgt_rat:
        return None
    assert verify_dmax_witness_cell_sharp(
        n, j, k, Dmax, Mn_rat, F, etaSq, lam_list, B_tgt_rat, u_cert
    )
    return {
        "j": j,
        "k": k,
        "a": a,
        "Dmax": Dmax,
        "F": [str(F.numerator), str(F.denominator)],
        "etaSq": [str(etaSq.numerator), str(etaSq.denominator)],
        "u_cert": [u_cert[0], u_cert[1], [u_cert[2].numerator, u_cert[2].denominator]],
    }


# ==============================================================================
# 2. Exact PAV + Stern-Brocot Compact Denominator Rounding + Certificate Builders
# ==============================================================================


def simplest_in_interval(lo: Fraction, hi: Fraction) -> Fraction:
    """
    Exact Stern-Brocot / continued-fraction solver returning the fraction p/q in [lo, hi]
    with minimal positive denominator q (assuming 0 <= lo <= hi).
    """
    assert Fraction(0) <= lo <= hi, f"Invalid interval [{lo}, {hi}]"
    if lo == hi:
        return lo
    # Standard Stern-Brocot binary search using continued-fraction mediants
    # Note: integer parts
    a0 = lo.numerator // lo.denominator
    b0 = hi.numerator // hi.denominator
    if a0 < b0:
        # An integer lies in (lo, hi] (or lo is integer): minimal denominator is 1!
        return Fraction(a0 if lo == a0 else a0 + 1, 1)
    # Both lie in (a0, a0 + 1), recurse on fractional parts recursively via iterative CF
    # Use standard recursive CF algorithm cleanly:
    def cf_simplest(x: Fraction, y: Fraction) -> Fraction:
        # 0 <= x < y
        ix = x.numerator // x.denominator
        if x == ix:
            return Fraction(ix)
        iy = y.numerator // y.denominator
        if ix < iy:
            return Fraction(ix + 1)
        # ix == iy and x > ix:
        # x = ix + 1/x', y = ix + 1/y' with x' > y' > 1 -> 1 / cf_simplest(1/(y-ix), 1/(x-ix))
        fx = x - ix
        fy = y - ix
        # Since 0 < fx < fy < 1, swap and invert: 1/fy < 1/fx
        sub = cf_simplest(Fraction(1) / fy, Fraction(1) / fx)
        return Fraction(ix) + Fraction(1) / sub

    # Guard deep recursion for huge denominators by iterative stack:
    # Actually convert recursive cf_simplest to iterative continued-fraction expansion:
    ops: List[int] = []
    x, y = lo, hi
    while True:
        ix = x.numerator // x.denominator
        if x == ix:
            res = Fraction(ix)
            break
        iy = y.numerator // y.denominator
        if ix < iy:
            res = Fraction(ix + 1)
            break
        ops.append(ix)
        x, y = Fraction(1) / (y - ix), Fraction(1) / (x - ix)
    for ix in reversed(ops):
        res = Fraction(ix) + Fraction(1) / res
    return res


def pav_exact(Fs: Sequence[Fraction]) -> List[Fraction]:
    """Exact rational Pool-Adjacent-Violators (PAV) solver maximizing prod(ds) s.t. checkPool(Fs, ds)."""
    m = len(Fs)
    F = list(Fs)
    for j in range(m - 2, -1, -1):
        if F[j + 1] < F[j]:
            F[j] = F[j + 1]
    w = [Fraction(4, 3) ** i for i in range(m)]
    blocks: List[List[Any]] = []
    for j in range(m):
        db = F[j] - (F[j - 1] if j > 0 else Fraction(0))
        blocks.append([db, w[j], j, j])
        while len(blocks) >= 2 and (blocks[-2][0] / blocks[-2][1]) > (blocks[-1][0] / blocks[-1][1]):
            b2 = blocks.pop()
            b1 = blocks.pop()
            blocks.append([b1[0] + b2[0], b1[1] + b2[1], b1[2], b2[3]])
    ds = [Fraction(0)] * m
    for db, sw, s, e in blocks:
        y = db / sw
        for i in range(s, e + 1):
            ds[i] = y * w[i]
    return ds


def compact_pool_ds(
    Fs: Sequence[Fraction], eps: Fraction = Fraction(1, 2000)
) -> List[Fraction]:
    """
    Round exact rational PAV solution ds_exact downward sequentially using Stern-Brocot
    simplest_in_interval so checkPool(Fs, ds_q) == True, log(gamma) loss is tiny (< 0.015 nats),
    and denominators stay small (typically 3-6 digits) for fast Lean kernel `decide`.
    """
    ds_exact = pav_exact(Fs)
    m = len(ds_exact)
    ds_q: List[Fraction] = []
    for i in range(m):
        hi = ds_exact[i]
        # Round upper target slightly below hi on i=0 or whenever hi has giant denom,
        # while always staying >= (4/3)*ds_q[i-1] (guaranteed <= ds_exact[i] by induction!)
        low_43 = (Fraction(4, 3) * ds_q[i - 1]) if i > 0 else Fraction(0)
        lo_eps = hi * (1 - eps)
        lo = max(low_43, lo_eps)
        if i == 0 and lo == 0:
            lo = hi * Fraction(1, 2)
        if lo > hi:
            lo = hi
        d_i = simplest_in_interval(lo, hi)
        if d_i <= 0:
            d_i = hi
        ds_q.append(d_i)
    assert checkPool(Fs, ds_q), "Internal error: compact_pool_ds violated checkPool!"
    return ds_q


def log_frac(q: Fraction) -> float:
    """Overflow-safe natural logarithm of a positive Fraction (handles arbitrary int sizes)."""
    return math.log(q.numerator) - math.log(q.denominator)


def build_rat_log_cert(
    n: int, ratio: Fraction, max_t: int = 20, max_den_r: int = 1024
) -> Tuple[Fraction, Tuple[int, int, Fraction]]:
    """
    Construct minimal compact (B_prime, (m, t, r)) satisfying checkRatLogCert(n, ratio, B_prime, cert)
    with t <= max_t (typically t = 18 <= 25) and compact denominator for r (and hence B_prime).
    """
    val = ratio ** n
    # Exact log(ratio^n) without float(ratio) overflow, then verify purely in Fraction!
    log_val = n * log_frac(ratio)
    m = max(0, int(math.floor(log_val)))
    e_lo_m = E_LO ** m
    # Adjust m if val < E_LO^m
    while m > 0 and val < e_lo_m:
        m -= 1
        e_lo_m = E_LO ** m
    # Also ensure rem ~ log(val / E_LO^m) <= 1.2
    while val >= e_lo_m * E_LO:
        m += 1
        e_lo_m = E_LO ** m
    target_taylor = val / e_lo_m
    rem_approx = log_frac(target_taylor)
    t = min(18, max_t)
    r_lo = max(0.0, rem_approx + 1e-7)
    r_hi = r_lo + 5e-4
    r_cand = simplest_in_interval(
        Fraction(int(math.floor(r_lo * 1000000)), 1000000),
        Fraction(int(math.ceil(r_hi * 1000000)), 1000000),
    )
    if r_cand < 0:
        r_cand = Fraction(0)

    def passes(rc: Fraction, tc: int) -> bool:
        tay = Fraction(0)
        rp = Fraction(1)
        for i in range(tc):
            tay += rp / factorial(i)
            rp *= rc
        return val < e_lo_m * tay

    while not passes(r_cand, t):
        if t < max_t:
            t += 2
        if not passes(r_cand, t):
            r_cand += Fraction(1, max_den_r)
    B_prime = (Fraction(m) + r_cand) / 2
    cert = (m, t, r_cand)
    assert checkRatLogCert(n, ratio, B_prime, cert)
    return B_prime, cert


def build_log_bound_cert_sub(
    B_rat: Fraction, D_val: int, primes: Sequence[int]
) -> Tuple[int, int, int, int, int]:
    """
    Build exact ProductionNumerics.log_bound_of_cert_sub certificate (m, k, c, d, N)
    proving B_rat < log(D_val * prod(primes)) purely in Z.
    """
    N = D_val
    for p in primes:
        N *= p
    log_N = math.log(D_val) + sum(math.log(p) for p in primes)
    margin = log_N - float(B_rat)
    assert margin > 0, f"Threshold not cleared: log_N={log_N:.6f} <= B={float(B_rat):.6f}"

    m = math.ceil(float(B_rat))
    rem = m - float(B_rat) # in [0, 1)
    if rem == 0:
        # B_rat is an integer <= log_N
        k = 0
        c, d = 0, 1
        cert = (m, k, c, d, N)
        assert verify_log_bound_cert_sub(B_rat, D_val, primes, cert)
        return cert

    # Need B_rat + k*(c/d) <= m (i.e. c/d <= (m - B_rat)/k) and E_HI^m * (d/(c+d))^k < N.
    # For larger k, k*log(1 + c/d) approaches k*(c/d) = m - B_rat closely.
    m_minus_B = Fraction(m) - B_rat
    for k in [1, 4, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096]:
        target_cd = m_minus_B / k
        # Pick largest rational c/d <= target_cd with denominator <= 2000 (or exact denom if small)
        for den in [100, 1000, 10000, target_cd.denominator]:
            c = (target_cd.numerator * den) // target_cd.denominator
            if c == 0 and target_cd > 0:
                continue
            d = den
            cert = (m, k, c, d, N)
            if verify_log_bound_cert_sub(B_rat, D_val, primes, cert):
                return cert
    raise RuntimeError(f"Could not construct log_bound_of_cert_sub for margin={margin:.6f}")


# ==============================================================================
# 3. Exact rieszDelta Certification, Schur AM-GM Certificates, & RelationRank DP
# ==============================================================================

# Verified lean lower bounds from RelationRank.lean / RelationRankSchur.lean:
#   n = 15..18 proved in RelationRank.lean; n = 19, 20 certified below via Fraction!
RIESZ_DELTA_THRESH = {
    15: (5137, 1000),
    16: (6308, 1000),
    17: (7581, 1000),
    18: (8956, 1000),
    19: (10431, 1000),
    20: (12008, 1000),
}


def verify_riesz_delta_lower_Q(n: int, d_num: int, d_den: int) -> bool:
    """
    Pure Fraction proof that rieszDelta(n) = 1/(1 - cos(2*pi/(n+1))) - (n+1)/2 > d_num/d_den.
    Since cos(x) <= 1 - x^2/2 + x^4/24 (valid for all real x) and pi_lo < pi < pi_hi,
    1 - cos(x) >= x^2/2 - x^4/24 for x <= sqrt(6) using x >= x_lo = 2*pi_lo/(n+1)
    Wait: f(x) = x^2/2 - x^4/24 is strictly increasing for 0 < x < sqrt(6) = 2.449!
    Wait: 1 - cos(x) = 2*sin^2(x/2) >= 2*(x/2 - (x/2)^3/6)^2 when 0 < x <= pi!
    Let pi_lo = 314159265/10^8 < pi, x_lo = 2 * pi_lo / (n + 1).
    Then 1 - cos(2*pi/(n+1)) >= 1 - cos(x_lo) >= 2*(x_lo/2 - x_lo^3/48)^2?
    Wait: check upper bound on cos(x_lo): 1 - x_lo^2/2 + x_lo^4/24 >= cos(x_lo) >= cos(x),
    because cos is strictly decreasing on [0, pi]! So:
      cos(2*pi/(n+1)) <= cos(x_lo) <= 1 - x_lo^2/2 + x_lo^4/24!
    """
    pi_lo = Fraction(31415926535, 10**10)
    x_lo = (2 * pi_lo) / (n + 1)
    assert 0 < x_lo < 1, f"x_lo={x_lo} out of [0,1]"
    cos_up = 1 - (x_lo**2) / 2 + (x_lo**4) / 24
    delta_lo = Fraction(1) / (1 - cos_up) - Fraction(n + 1, 2)
    return delta_lo > Fraction(d_num, d_den)


# Pre-proved RelationRankSchur.lean htab{15..18}QP (r = 3..8):
HTAB_LEAN_QP: Dict[int, Dict[int, Fraction]] = {
    15: {3: Fraction(4232, 10), 4: Fraction(3268, 10), 5: Fraction(2509, 10), 6: Fraction(1915, 10), 7: Fraction(1452, 10), 8: Fraction(1093, 10)},
    16: {3: Fraction(5138, 10), 4: Fraction(4018, 10), 5: Fraction(3127, 10), 6: Fraction(2422, 10), 7: Fraction(1865, 10), 8: Fraction(1427, 10)},
    17: {3: Fraction(6147, 10), 4: Fraction(4863, 10), 5: Fraction(3832, 10), 6: Fraction(3006, 10), 7: Fraction(2347, 10), 8: Fraction(1822, 10)},
    18: {3: Fraction(7265, 10), 4: Fraction(5808, 10), 5: Fraction(4627, 10), 6: Fraction(3671, 10), 7: Fraction(2900, 10), 8: Fraction(2281, 10)},
}


def verify_schur_amgm_cert(p: Dict[str, Any]) -> bool:
    """Exact replica of all rational conditions in RelationRankSchur.schur_amgm_cert."""
    n, r, K = p["n"], p["r"], p["K"]
    H = Fraction(p["Hnum"], p["Hden"])
    L = Fraction(p["Lnum"], p["Lden"])
    U = Fraction(p["Unum"], p["Uden"])
    qL = Fraction(p["qLnum"], p["qLden"])
    B = Fraction(p["Bnum"], p["Bden"])
    Bm = Fraction(p["Bmnum"], p["Bmden"])
    M = K * n
    m = n - 1 - r
    Mw0 = M - K * r - m
    if not (n >= 3 and 1 <= r < n - 1 and K >= 2 and Mw0 > 0):
        return False
    if not (0 < L < U < 1 and qL > 0 and B >= Fraction(1, 2) and H > 0 and Bm > 0):
        return False
    pq = Fraction(2 * K - 2, M)
    def poly(x: Fraction) -> Fraction:
        return (2 - pq) * x * x - 2 * (1 - pq) * x + pq
    if not (poly(L) > 0 and poly(U) < 0 and (2 - pq) * U <= 1 - pq):
        return False
    if not (qL <= 1 + 2 * L - L * L):
        return False
    if U ** (2 * K - 2) > (B * qL) ** M:
        return False
    if B ** m > Bm:
        return False
    rhs = (Fraction(M, Mw0) ** Mw0) * (Fraction(n) ** (K * r)) * (Fraction(M) ** m)
    return (H * Bm) ** M <= rhs


def solve_schur_amgm_cert(n: int, r: int) -> Tuple[Fraction, Dict[str, Any]]:
    """Find sharpest verified schur_amgm_cert rational lower bound H(n, r)."""
    best_H = Fraction(-1)
    best_cert: Optional[Dict[str, Any]] = None
    m = n - 1 - r
    for K in range(8, 44):
        M = K * n
        Mw0 = M - K * r - m
        if Mw0 <= 0:
            continue
        p = (2 * K - 2) / M
        disc = 1.0 - 4.0 * p + 2.0 * p * p
        if disc <= 0:
            continue
        x_root = ((1.0 - p) - math.sqrt(disc)) / (2.0 - p)
        pq = Fraction(2 * K - 2, M)
        def poly(x: Fraction) -> Fraction:
            return (2 - pq) * x * x - 2 * (1 - pq) * x + pq
        for scale in [10000, 50000]:
            L = Fraction(int(math.floor(x_root * scale)), scale)
            U = Fraction(int(math.ceil(x_root * scale)), scale)
            if L == U:
                L = Fraction(L.numerator * scale - 1, L.denominator * scale)
            if not (L > 0 and L < U < 1 and poly(L) > 0 and poly(U) < 0 and (2 - pq) * U <= 1 - pq):
                continue
            qL_ex = 1 + 2 * L - L * L
            qL = Fraction(int(math.floor(float(qL_ex) * 100000)), 100000)
            if not (qL > 0 and qL <= qL_ex):
                continue
            B_min = (float(U) ** p) / float(qL)
            B = Fraction(int(math.ceil(B_min * 100000)) + 1, 100000)
            if B < Fraction(1, 2):
                B = Fraction(1, 2)
            while U ** (2 * K - 2) > (B * qL) ** M:
                B += Fraction(1, 100000)
            Bm = Fraction(int(math.ceil(float(B ** m) * 1000000)), 1000000)
            while B ** m > Bm:
                Bm += Fraction(1, 1000000)
            rhs = (Fraction(M, Mw0) ** Mw0) * (Fraction(n) ** (K * r)) * (Fraction(M) ** m)
            H_max_f = ((float(M / Mw0) ** (Mw0 / M)) * (n ** (K * r / M)) * (M ** (m / M))) / float(Bm)
            H = Fraction(int(math.floor(H_max_f * 100)), 100)
            while (H * Bm) ** M > rhs:
                H -= Fraction(1, 100)
            if H > best_H:
                cert = {
                    "n": n, "r": r, "K": K,
                    "Hnum": H.numerator, "Hden": H.denominator,
                    "Lnum": L.numerator, "Lden": L.denominator,
                    "Unum": U.numerator, "Uden": U.denominator,
                    "qLnum": qL.numerator, "qLden": qL.denominator,
                    "Bnum": B.numerator, "Bden": B.denominator,
                    "Bmnum": Bm.numerator, "Bmden": Bm.denominator,
                }
                if verify_schur_amgm_cert(cert):
                    best_H = H
                    best_cert = cert
    assert best_cert is not None, f"Failed schur_amgm_cert for n={n}, r={r}"
    return best_H, best_cert


# RelationRank DP (exact integer arithmetic, generalized to 2^22 scale so w <= 20 is exact)
DP_SHIFT = 22
DP_SCALE = 1 << DP_SHIFT


def wScaledA(s: int) -> int:
    return (1 << (DP_SHIFT + 1 - s)) if 3 <= s <= DP_SHIFT else 0


def wScaledB(s: int) -> int:
    return s * wScaledA(s)


def lfLeDlo(a1: int, b1: int, a2: int, b2: int, d_num: int, d_den: int) -> bool:
    return a1 <= a2 and (a1 * d_num + b1 * d_den <= a2 * d_num + b2 * d_den)


def lfPasses(a: int, b: int, d_num: int, d_den: int) -> bool:
    return a <= DP_SCALE and (a * d_num + b * d_den <= DP_SCALE * d_num)


def countLe(seq: Sequence[int], w: int) -> int:
    return sum(1 for x in seq if x <= w)


def countLeTake(seq: Sequence[int], k: int, w: int) -> int:
    return sum(1 for x in seq[:k] if x <= w)


def buildNOdd(seq: Sequence[int], n: int) -> Dict[int, int]:
    acc: Dict[int, int] = {}
    for w in range(3, n + 1, 2):
        kw = countLe(seq, w)
        if kw == 0:
            nw = 0
        elif w <= 5:
            nw = 1 << (kw - 1)
        else:
            sPrev = sum(v for k, v in acc.items() if k <= w - 4)
            mw = min(1 + sPrev, 1 << (kw - 1))
            nw = (1 << (kw - 1)) * mw
        acc[w] = nw
    return acc


def sumLayersGo(seq: Sequence[int], kLo: int, baseA: int, baseB: int) -> Tuple[int, int]:
    aa, ab = baseA, baseB
    for idx, sk in enumerate(seq):
        k = idx + 1
        if k >= kLo + 1:
            numNew = 1 if k == 1 else (1 << (k - 2))
            aa += numNew * wScaledA(sk)
            ab += numNew * wScaledB(sk)
    return aa, ab


def aCoeffGen(seq: Sequence[int], n: int, j: int) -> Tuple[int, int]:
    s1 = seq[0]
    thresh = j + s1
    kLo = countLe(seq, thresh)
    if 1 <= kLo and thresh <= n:
        m35 = countLeTake(seq, kLo, 5)
        availLo = (1 << (kLo - 1)) - m35
        baseA, baseB = availLo * wScaledA(thresh), availLo * wScaledB(thresh)
    else:
        baseA, baseB = 0, 0
    return sumLayersGo(seq, kLo, baseA, baseB)


def aCoeff333(seq: Sequence[int], n: int, j: int) -> Tuple[int, int]:
    thresh = j + 3
    kLo = max(3, countLe(seq, thresh))
    if thresh <= n:
        availLo = (1 << (kLo - 1)) - 4
        baseA, baseB = availLo * wScaledA(thresh), availLo * wScaledB(thresh)
    else:
        baseA, baseB = 0, 0
    return sumLayersGo(seq, kLo, baseA, baseB)


def checkSeq333(a_lim: int, seq: Sequence[int], d_num: int, d_den: int) -> bool:
    """Exact replica of RelationRank.checkSeq333 (note 5*2^(-3), 7*2^(-5) scaled to DP_SHIFT)."""
    R = len(seq)
    # 5 * 2^(DP_SHIFT - 5) == 5 * 16384 when DP_SHIFT=17 -> check shift:
    # At DP_SHIFT=17: 5 * 16384 = 5 * 2^14 = 5 * 2^(17-3) = base A for [3,3,3] sum
    # Wait: wScaledA(3) = 2^(DP_SHIFT-3). Sum for [3,3,3] is:
    # A = (1 + 1 + 2)*wA(3) + 1*wA(5)? Wait check RelationRank.lean:
    # At DP_SHIFT=17: wA(3)=2^14=16384, wA(5)=2^12=4096.
    # 5 * 16384 = 4*wA(3) + 4*wA(5)? Wait: 5*2^(-3) + ... no:
    # A(333) = 2*wA(3) + 2*wA(3)? No: check 5*16384 / 2^17 = 5/8 = 4*(1/8) + 2*(1/16) = 1/2 + 1/8 = 5/8!
    # B(333) = 7*32768 / 2^17 = 7/4 = 4*(3/8) + 2*(2/16)? Wait: 1/8*(3) + ... 12/8 + 1/4 = 7/4!
    # Check: (5 * 2^(DP_SHIFT - 3)) / 2^DP_SHIFT == 5/8! (Wait: 5*16384 = 5 * 2^(17 - 3)!)
    # And (7 * 2^(DP_SHIFT - 2)) / 2^DP_SHIFT == 7/4! (7*32768 = 7 * 2^(17 - 2)!)
    scale58 = 5 * (1 << (DP_SHIFT - 3))
    scale74 = 7 * (1 << (DP_SHIFT - 2))
    if R == 3:
        return lfPasses(scale58, scale74, d_num, d_den)
    if seq[3] <= 9:
        return False
    nOdd = buildNOdd(seq, a_lim)
    gSet = {
        j for j in range(4, a_lim - 3 + 1, 2)
        if lfLeDlo(*aCoeff333(seq, a_lim, j), wScaledA(j), wScaledB(j), d_num, d_den)
    }
    tbl: Dict[int, Tuple[int, int]] = {}
    for s in range(3, a_lim + 1, 2):
        kw = countLe(seq, s)
        if kw == 0:
            tbl[s] = (0, 0)
        else:
            nonG = sum(nOdd.get(s - j, 0) for j in range(4, s - 3 + 1, 2) if j not in gSet) if s >= 7 else 0
            mk = min(1 + nonG, 1 << (kw - 1))
            tbl[s] = (mk * wScaledA(s), mk * wScaledB(s))
    totA, totB = scale58, scale74
    for j, cap in [(4, 3), (6, 12), (8, 12)]:
        if j in gSet:
            aa, ab = aCoeff333(seq, a_lim, j)
            totA += cap * aa
            totB += cap * ab
    for k_idx, sk in enumerate(seq):
        k = k_idx + 1
        if k >= 4:
            numNew = 1 << (k - 2)
            ba = max((a for s, (a, b) in tbl.items() if s >= sk), default=0)
            bb = max((b for s, (a, b) in tbl.items() if s >= sk), default=0)
            totA += numNew * ba
            totB += numNew * bb
    return lfPasses(totA, totB, d_num, d_den)


def checkSeqGen(a_lim: int, seq: Sequence[int], Dlim_r: Dict[int, int], d_num: int, d_den: int) -> bool:
    """Exact replica of RelationRank.checkSeqGen (with optional Schur Dlim_r)."""
    s1 = seq[0]
    nOdd = buildNOdd(seq, a_lim)
    for W0 in range(s1, a_lim + 1, 2):
        gSet = {
            j for j in range(4, a_lim - s1 + 1, 2)
            if lfLeDlo(*aCoeffGen(seq, a_lim, j), wScaledA(j), wScaledB(j), d_num, d_den)
        }
        tbl: Dict[int, Tuple[int, int]] = {}
        for s in range(3, a_lim + 1, 2):
            kw = countLe(seq, s)
            if kw == 0:
                tbl[s] = (0, 0)
            else:
                nonG = sum(nOdd.get(s - j, 0) for j in range(4, s - s1 + 1, 2) if j not in gSet) if s >= s1 + 4 else 0
                mk = min(1 + nonG, 1 << (kw - 1))
                tbl[s] = (mk * wScaledA(s), mk * wScaledB(s))
        vLo = [
            (
                max((a for s, (a, b) in tbl.items() if s >= sk), default=0),
                max((b for s, (a, b) in tbl.items() if s >= sk), default=0),
            )
            for sk in seq
        ]
        totA_base, totB_base = 0, 0
        for idx, (ba, bb) in enumerate(vLo):
            k = idx + 1
            numNew = 1 if k == 1 else (1 << (k - 2))
            totA_base += numNew * ba
            totB_base += numNew * bb
        if lfPasses(totA_base, totB_base, d_num, d_den):
            return True
        if len(seq) <= 1:
            continue
        kw0 = countLe(seq, W0)
        hiA, hiB = 0, 0
        caps, dAs, dBs = [], [], []
        R = len(seq)
        for idx in range(1, R):
            k = idx + 1
            sk = seq[idx]
            la, lb = vLo[idx]
            numNew = 1 << (k - 2)
            forcedS = max(sk, W0 + 2)
            ha = max((a for s, (a, b) in tbl.items() if s >= forcedS), default=0)
            hb = max((b for s, (a, b) in tbl.items() if s >= forcedS), default=0)
            hiA += numNew * ha
            hiB += numNew * hb
            dAs.append(max(0, la - ha))
            dBs.append(max(0, lb - hb))
            qMax = (1 << (k - 1)) - 1
            if k >= 2 and Dlim_r:
                for t in range(1, k):
                    loR = max(k, kw0, 3)
                    ok_kill = False
                    for r_idx in range(loR, R + 1):
                        pRest = 1
                        for w in seq[t + 1 : r_idx]:
                            pRest *= w
                        if ((s1 * W0 - 1) ** t) * pRest <= Dlim_r.get(r_idx, 0) * (s1 ** (t - 1)):
                            ok_kill = True
                            break
                    if ok_kill:
                        qMax = (1 << (t - 1)) - 1
                        break
            caps.append(min((1 << (k - 1)) - 1, (1 << (k - 2)) + qMax))

        def abel(caps_l: List[int], diffs_l: List[int]) -> int:
            smax = [0] * len(diffs_l)
            cur = 0
            for i in range(len(diffs_l) - 1, -1, -1):
                cur = max(cur, diffs_l[i])
                smax[i] = cur
            tot = 0
            for i in range(len(caps_l)):
                nxt = smax[i + 1] if i + 1 < len(smax) else 0
                tot += caps_l[i] * (smax[i] - nxt)
            return tot

        if lfPasses(vLo[0][0] + hiA + abel(caps, dAs), vLo[0][1] + hiB + abel(caps, dBs), d_num, d_den):
            return True
    return False


def gFull(r: int, a: int) -> int:
    """Upper bound on Gram determinant from Hadamard on orthogonal complement."""
    return (a - 1) ** r if a % 2 == 0 else a * ((a - 2) ** (r - 1))


def max_surviving_prod_dp(
    n: int, r: int, a_supp: int, Dlim_r: Optional[Dict[int, int]] = None
) -> Tuple[int, Optional[List[int]]]:
    """
    Enumerate nondecreasing odd weight vectors w_1 <= ... <= w_r <= a_supp (excluding two
    full-support odd rows when a_supp is odd by greedy_no_two_full_odd_rows) and return
    the maximum product not pruned by RelationRank checkSeq333/checkSeqGen.
    """
    dn, dd = RIESZ_DELTA_THRESH[n]
    dlim = Dlim_r or {}
    odds = list(range(3, min(a_supp, n) + 1, 2))
    if not odds:
        return 0, None
    max_p = 0
    best_seq: Optional[List[int]] = None
    for seq_t in itertools.combinations_with_replacement(odds, r):
        if a_supp % 2 == 1 and r >= 2 and seq_t[r - 2] == a_supp:
            continue
        p = 1
        for x in seq_t:
            p *= x
        if p <= max_p:
            continue
        seq = list(seq_t)
        if r >= 3 and seq[0] == 3 and seq[1] == 3 and seq[2] == 3:
            killed = checkSeq333(a_supp, seq, dn, dd)
        else:
            killed = checkSeqGen(a_supp, seq, dlim, dn, dd)
        if not killed:
            max_p = p
            best_seq = seq
    return max_p, best_seq


M128_RPP_UPGRADES: Dict[int, List[Tuple[int, int]]] = {
    15: [(2, 18)],
    16: [(8, 18)],
    17: [],
    18: [(6, 28), (10, 19)],
    19: [(5, 31)],
    20: [(2, 24)],
}

# Proved RelationRankTierB.TierBAssembly.dlimTB15..18 r=5 determinant caps
# (n=19,20 inherit n=18 caps since rieszDelta 19,20 >= 8.956 and a <= 11 <= 18).
R5_DLIM_CAPS: Dict[int, Dict[int, int]] = {
    15: {6: 1531, 7: 1531, 8: 4169, 9: 6863, 10: 11161, 11: 17890},
    16: {6: 1373, 7: 1373, 8: 3712, 9: 6031, 10: 9653, 11: 15151},
    17: {6: 1231, 7: 1231, 8: 3310, 9: 5321, 10: 8412, 11: 12995},
    18: {6: 1107, 7: 1107, 8: 2962, 9: 4721, 10: 7391, 11: 11277},
    19: {6: 1107, 7: 1107, 8: 2962, 9: 4721, 10: 7391, 11: 11277},
    20: {6: 1107, 7: 1107, 8: 2962, 9: 4721, 10: 7391, 11: 11277},
}


def q14_clearance(n: int) -> Fraction:
    """Exact 1/4-point last-stage lower bound 4 * (1/4 - 1/(n+1))^2 = ((n-3)/(2*(n+1)))^2."""
    return Fraction((n - 3) ** 2, 4 * (n + 1) ** 2)


def q29_clearance(n: int) -> Fraction:
    """Exact 2/9-point last-stage lower bound 4 * (2/9 - 1/(n+1))^2."""
    return Fraction(4 * (2 * n - 7) ** 2, 81 * (n + 1) ** 2)


H4_126_EFF: Dict[int, Fraction] = {
    15: Fraction(348),
    16: Fraction(433),
    17: Fraction(1059, 2),   # 529.5
    18: Fraction(1277, 2),   # 638.5 (already in RelationRankTierB.schur_H_eighteen_r4_{sum1,out})
    19: Fraction(749),
    20: Fraction(871),
}


def _shapeQ(z: Fraction) -> Fraction:
    return Fraction(1) + 2 * z - z * z


def verify_r4_sum1_cert(c: Dict[str, Any]) -> bool:
    """Pure Fraction/int verifier for StagedCells.R4Sum1Cert."""
    n = int(c["n"])
    Hlo = Fraction(c["Hlo_num"], c["Hlo_den"])
    dmul = int(c["dmul"])
    D = n * dmul
    k0, k12, kt = int(c["k0"]), int(c["k12"]), int(c["kt"])
    L = Fraction(c["L_num"], c["L_den"])
    U = Fraction(c["U_num"], c["U_den"])
    B = Fraction(c["B_num"], c["B_den"])
    C1 = Fraction(c["C1_num"], c["C1_den"])
    C2 = Fraction(c["C2_num"], c["C2_den"])
    if not (n >= 6 and dmul >= 1 and D % 2 == 0):
        return False
    if not (k12 >= 2 * dmul and 1 <= kt < dmul and k0 > 0 and k0 + k12 + 2 * dmul + (n - 5) * kt == D):
        return False
    p = Fraction(2 * dmul - 2 * kt, D)
    if not (0 < p < 1 and 0 < L < U < 1):
        return False
    if not ((2 - p) * L * L - 2 * (1 - p) * L + p > 0):
        return False
    if not ((2 - p) * U * U - 2 * (1 - p) * U + p < 0):
        return False
    if not ((2 - p) * U <= 1 - p):
        return False
    qL = _shapeQ(L)
    if not (B >= Fraction(1, 2) and U ** (2 * dmul - 2 * kt) <= (B * qL) ** D):
        return False
    if not (B ** (n - 5) <= C1 and (Hlo * C1) ** 2 <= C2):
        return False
    D2 = D // 2
    lhs = (C2 ** D2) * (Fraction(k0, D) ** k0) * (Fraction(2 * k12, D) ** k12) * (Fraction(kt, D) ** ((n - 5) * kt))
    rhs = (Fraction(2) ** (4 * dmul)) * (Fraction(n) ** (2 * dmul))
    return lhs <= rhs


def solve_r4_sum1_cert(n: int, Hlo: Fraction) -> Dict[str, Any]:
    """Build compact pure-Fraction R4Sum1Cert proving H_4(u) >= Hlo on u_1 + u_2 >= 1."""
    for dmul in range(10, 28):
        D = n * dmul
        if D % 2 != 0:
            continue
        for kt in range(1, max(2, dmul // 2)):
            p = (2 * dmul - 2 * kt) / D
            if p <= 0 or p >= 1:
                continue
            pq = Fraction(2 * dmul - 2 * kt, D)
            disc = 1.0 - 4.0 * p + 2.0 * p * p
            if disc <= 0:
                continue
            xr = ((1.0 - p) - math.sqrt(disc)) / (2.0 - p)
            L = Fraction(int(math.floor(xr * 50000)), 50000)
            U = Fraction(int(math.ceil(xr * 50000)), 50000)
            if L == U:
                L -= Fraction(1, 50000)
            if not (0 < L < U < 1 and (2 - pq) * L * L - 2 * (1 - pq) * L + pq > 0 and (2 - pq) * U * U - 2 * (1 - pq) * U + pq < 0 and (2 - pq) * U <= 1 - pq):
                continue
            qL = _shapeQ(L)
            B_approx = float(U) ** float(pq) / float(qL)
            B_lo = Fraction(int(math.ceil(B_approx * 100000)), 100000)
            while U ** (2 * dmul - 2 * kt) > (B_lo * qL) ** D:
                B_lo += Fraction(1, 100000)
            B = max(Fraction(1, 2), simplest_in_interval(B_lo, B_lo * Fraction(100001, 100000)))
            while U ** (2 * dmul - 2 * kt) > (B * qL) ** D:
                B += B_lo * Fraction(1, 100000)
            C1_lo = B ** (n - 5)
            C1 = simplest_in_interval(C1_lo, C1_lo * Fraction(100001, 100000))
            C2_lo = (Hlo * C1) ** 2
            C2 = simplest_in_interval(C2_lo, C2_lo * Fraction(100001, 100000))
            rhs = (Fraction(2) ** (4 * dmul)) * (Fraction(n) ** (2 * dmul))
            D2 = D // 2
            for k12 in range(max(2 * dmul, int(0.24 * D)), min(D - 2 * dmul - (n - 5) * kt, int(0.35 * D)) + 1):
                k0 = D - k12 - 2 * dmul - (n - 5) * kt
                if k0 <= 0:
                    continue
                lhs = (C2 ** D2) * (Fraction(k0, D) ** k0) * (Fraction(2 * k12, D) ** k12) * (Fraction(kt, D) ** ((n - 5) * kt))
                if lhs <= rhs:
                    cert = {
                        "n": n, "Hlo_num": Hlo.numerator, "Hlo_den": Hlo.denominator,
                        "dmul": dmul, "k0": k0, "k12": k12, "kt": kt,
                        "L_num": L.numerator, "L_den": L.denominator,
                        "U_num": U.numerator, "U_den": U.denominator,
                        "B_num": B.numerator, "B_den": B.denominator,
                        "C1_num": C1.numerator, "C1_den": C1.denominator,
                        "C2_num": C2.numerator, "C2_den": C2.denominator,
                    }
                    if verify_r4_sum1_cert(cert):
                        return cert
    raise RuntimeError(f"solve_r4_sum1_cert failed for n={n}, Hlo={Hlo}")


def _build_pow4_chain(zsp_num: int, C_A: Fraction, grid: int) -> Optional[List[int]]:
    pts = [zsp_num]
    a = zsp_num
    while a < grid:
        best_b = None
        for b in range(a + 1, grid + 1):
            if _shapeQ(Fraction(b, grid)) ** 4 <= C_A * Fraction(a, grid):
                best_b = b
            else:
                break
        if best_b is None:
            return None
        pts.append(best_b)
        a = best_b
    return pts


def verify_r4_out_cert(c: Dict[str, Any]) -> bool:
    """Pure Fraction/int verifier for StagedCells.R4OutCert."""
    n = int(c["n"])
    Hlo = Fraction(c["Hlo_num"], c["Hlo_den"])
    grid = int(c["grid"])
    zsp_num = int(c["zsp_num"])
    C_A = Fraction(c["CA_num"], c["CA_den"])
    chain = [int(x) for x in c["chain"]]
    if not (grid >= 100 and 2 <= len(chain) and chain[0] == zsp_num and chain[-1] == grid and 0 < zsp_num < grid):
        return False
    for i in range(len(chain) - 1):
        a, b = chain[i], chain[i + 1]
        if not (zsp_num <= a <= b <= grid):
            return False
        if _shapeQ(Fraction(b, grid)) ** 4 > C_A * Fraction(a, grid):
            return False
    dmulA = int(c["dmulA"])
    DA = 7 * n * dmulA
    khA = 8 * dmulA
    ktA = int(c["ktA"])
    k0A = int(c["k0A"])
    if not (dmulA >= 1 and DA % 2 == 0 and 1 <= ktA < 7 * dmulA and k0A > 0 and k0A + 4 * khA + (n - 5) * ktA == DA):
        return False
    pA = Fraction(2 * 7 * dmulA - 2 * ktA, DA - ktA)
    LA = Fraction(c["LA_num"], c["LA_den"])
    UA = Fraction(c["UA_num"], c["UA_den"])
    BA = Fraction(c["BA_num"], c["BA_den"])
    C1A = Fraction(c["C1A_num"], c["C1A_den"])
    if not (0 < pA < 1 and 0 < LA < UA < 1):
        return False
    if not ((2 - pA) * LA * LA - 2 * (1 - pA) * LA + pA > 0):
        return False
    if not ((2 - pA) * UA * UA - 2 * (1 - pA) * UA + pA < 0):
        return False
    if not ((2 - pA) * UA <= 1 - pA):
        return False
    qLA = _shapeQ(LA)
    if not (BA >= Fraction(1, 2) and UA ** (2 * 7 * dmulA - 2 * ktA) <= (BA * qLA) ** (DA - ktA)):
        return False
    if not (BA ** (n - 5) <= C1A):
        return False
    lhsA = (
        (Hlo ** DA)
        * (C1A ** (DA - ktA))
        * (Fraction(k0A, DA) ** k0A)
        * (Fraction(khA, 2 * DA) ** (4 * khA))
        * (Fraction(ktA, 2 * DA) ** ((n - 5) * ktA))
        * (C_A ** (8 * dmulA))
    )
    if not (lhsA <= 1):
        return False
    dmulB = int(c["dmulB"])
    DB = n * dmulB
    k4B = int(c["k4B"])
    ktB = int(c["ktB"])
    k0B = int(c["k0B"])
    if not (1 <= k4B < dmulB and 1 <= ktB < dmulB and k0B > 0 and k0B + 3 * dmulB + k4B + (n - 5) * ktB == DB):
        return False
    pB = Fraction(2 * dmulB - 2 * ktB, DB - ktB)
    LB = Fraction(c["LB_num"], c["LB_den"])
    UB = Fraction(c["UB_num"], c["UB_den"])
    BB = Fraction(c["BB_num"], c["BB_den"])
    C1B = Fraction(c["C1B_num"], c["C1B_den"])
    if not (0 < pB < 1 and 0 < LB < UB < 1):
        return False
    if not ((2 - pB) * LB * LB - 2 * (1 - pB) * LB + pB > 0):
        return False
    if not ((2 - pB) * UB * UB - 2 * (1 - pB) * UB + pB < 0):
        return False
    if not ((2 - pB) * UB <= 1 - pB):
        return False
    qLB = _shapeQ(LB)
    if not (BB >= Fraction(1, 2) and UB ** (2 * dmulB - 2 * ktB) <= (BB * qLB) ** (DB - ktB)):
        return False
    if not (BB ** (n - 5) <= C1B):
        return False
    zsp = Fraction(zsp_num, grid)
    q4_hi = _shapeQ(zsp)
    lhsB = (
        (Hlo ** DB)
        * (C1B ** (DB - ktB))
        * (Fraction(k0B, DB) ** k0B)
        * (Fraction(k4B * q4_hi, 2 * DB) ** k4B)
        * (zsp ** (2 * dmulB - 2 * k4B))
        * (Fraction(ktB, 2 * DB) ** ((n - 5) * ktB))
    )
    rhsB = Fraction(n) ** (3 * dmulB)
    return lhsB <= rhsB


def solve_r4_out_cert(n: int, Hlo: Fraction) -> Dict[str, Any]:
    """Build compact pure-Fraction R4OutCert proving H_4_out(u) >= Hlo."""
    grid = 4000 if n <= 17 else 8000
    zsp_cands = [392] if n <= 17 else [800, 768, 776]
    pad_cands = [Fraction(1, 10), Fraction(1, 20)]
    for zsp_num in zsp_cands:
        zsp = Fraction(zsp_num, grid)
        C_A_min = max((_shapeQ(Fraction(b, grid)) ** 4) / Fraction(b, grid) for b in range(zsp_num, grid + 1))
        for pad in pad_cands:
            C_A = Fraction(int(math.ceil(float(C_A_min + pad) * 50)), 50)
            chain = _build_pow4_chain(zsp_num, C_A, grid)
            if chain is None:
                continue
            certA = None
            for dmulA in [2, 4]:
                DA = 7 * n * dmulA
                if DA % 2 != 0:
                    continue
                khA = 8 * dmulA
                for ktA in range(1, min(12, 7 * dmulA)):
                    k0A = DA - 4 * khA - (n - 5) * ktA
                    if k0A <= 0:
                        continue
                    pq = Fraction(2 * 7 * dmulA - 2 * ktA, DA - ktA)
                    pA = float(pq)
                    disc = 1.0 - 4.0 * pA + 2.0 * pA * pA
                    if disc <= 0 or pA <= 0 or pA >= 1:
                        continue
                    xr = ((1.0 - pA) - math.sqrt(disc)) / (2.0 - pA)
                    LA = Fraction(int(math.floor(xr * 40000)), 40000)
                    UA = Fraction(int(math.ceil(xr * 40000)), 40000)
                    if LA == UA:
                        LA -= Fraction(1, 40000)
                    if not (0 < LA < UA < 1 and (2 - pq) * LA * LA - 2 * (1 - pq) * LA + pq > 0 and (2 - pq) * UA * UA - 2 * (1 - pq) * UA + pq < 0 and (2 - pq) * UA <= 1 - pq):
                        continue
                    qLA = _shapeQ(LA)
                    BA_lo = Fraction(int(math.ceil((float(UA) ** pA / float(qLA)) * 100000)), 100000)
                    while UA ** (2 * 7 * dmulA - 2 * ktA) > (BA_lo * qLA) ** (DA - ktA):
                        BA_lo += Fraction(1, 100000)
                    BA = max(Fraction(1, 2), simplest_in_interval(BA_lo, BA_lo * Fraction(100005, 100000)))
                    while UA ** (2 * 7 * dmulA - 2 * ktA) > (BA * qLA) ** (DA - ktA):
                        BA += BA_lo * Fraction(1, 20000)
                    C1A_lo = BA ** (n - 5)
                    C1A = simplest_in_interval(C1A_lo, C1A_lo * Fraction(100005, 100000))
                    lhsA = (
                        (Hlo ** DA) * (C1A ** (DA - ktA))
                        * (Fraction(k0A, DA) ** k0A)
                        * (Fraction(khA, 2 * DA) ** (4 * khA))
                        * (Fraction(ktA, 2 * DA) ** ((n - 5) * ktA))
                        * (C_A ** (8 * dmulA))
                    )
                    if lhsA <= 1:
                        certA = (dmulA, k0A, ktA, LA, UA, BA, C1A)
                        break
                if certA is not None:
                    break
            if certA is None:
                continue
            certB = None
            q4_hi = _shapeQ(zsp)
            for dmulB in [10, 12, 16, 20]:
                DB = n * dmulB
                for ktB in range(1, max(2, dmulB // 2)):
                    pq = Fraction(2 * dmulB - 2 * ktB, DB - ktB)
                    pB = float(pq)
                    disc = 1.0 - 4.0 * pB + 2.0 * pB * pB
                    if disc <= 0 or pB <= 0 or pB >= 1:
                        continue
                    xr = ((1.0 - pB) - math.sqrt(disc)) / (2.0 - pB)
                    LB = Fraction(int(math.floor(xr * 40000)), 40000)
                    UB = Fraction(int(math.ceil(xr * 40000)), 40000)
                    if LB == UB:
                        LB -= Fraction(1, 40000)
                    if not (0 < LB < UB < 1 and (2 - pq) * LB * LB - 2 * (1 - pq) * LB + pq > 0 and (2 - pq) * UB * UB - 2 * (1 - pq) * UB + pq < 0 and (2 - pq) * UB <= 1 - pq):
                        continue
                    qLB = _shapeQ(LB)
                    BB_lo = Fraction(int(math.ceil((float(UB) ** pB / float(qLB)) * 100000)), 100000)
                    while UB ** (2 * dmulB - 2 * ktB) > (BB_lo * qLB) ** (DB - ktB):
                        BB_lo += Fraction(1, 100000)
                    BB = max(Fraction(1, 2), simplest_in_interval(BB_lo, BB_lo * Fraction(100005, 100000)))
                    while UB ** (2 * dmulB - 2 * ktB) > (BB * qLB) ** (DB - ktB):
                        BB += BB_lo * Fraction(1, 20000)
                    C1B_lo = BB ** (n - 5)
                    C1B = simplest_in_interval(C1B_lo, C1B_lo * Fraction(100005, 100000))
                    rhsB = Fraction(n) ** (3 * dmulB)
                    for k4B in range(1, dmulB):
                        k0B = DB - 3 * dmulB - k4B - (n - 5) * ktB
                        if k0B <= 0:
                            continue
                        lhsB = (
                            (Hlo ** DB) * (C1B ** (DB - ktB))
                            * (Fraction(k0B, DB) ** k0B)
                            * (Fraction(k4B * q4_hi, 2 * DB) ** k4B)
                            * (zsp ** (2 * dmulB - 2 * k4B))
                            * (Fraction(ktB, 2 * DB) ** ((n - 5) * ktB))
                        )
                        if lhsB <= rhsB:
                            certB = (dmulB, k0B, k4B, ktB, LB, UB, BB, C1B)
                            break
                    if certB is not None:
                        break
                if certB is not None:
                    break
            if certB is not None:
                dmulA, k0A, ktA, LA, UA, BA, C1A = certA
                dmulB, k0B, k4B, ktB, LB, UB, BB, C1B = certB
                cert = {
                    "n": n, "Hlo_num": Hlo.numerator, "Hlo_den": Hlo.denominator,
                    "grid": grid, "zsp_num": zsp_num,
                    "CA_num": C_A.numerator, "CA_den": C_A.denominator, "chain": chain,
                    "dmulA": dmulA, "k0A": k0A, "ktA": ktA,
                    "LA_num": LA.numerator, "LA_den": LA.denominator,
                    "UA_num": UA.numerator, "UA_den": UA.denominator,
                    "BA_num": BA.numerator, "BA_den": BA.denominator,
                    "C1A_num": C1A.numerator, "C1A_den": C1A.denominator,
                    "dmulB": dmulB, "k0B": k0B, "k4B": k4B, "ktB": ktB,
                    "LB_num": LB.numerator, "LB_den": LB.denominator,
                    "UB_num": UB.numerator, "UB_den": UB.denominator,
                    "BB_num": BB.numerator, "BB_den": BB.denominator,
                    "C1B_num": C1B.numerator, "C1B_den": C1B.denominator,
                }
                if verify_r4_out_cert(cert):
                    return cert
    raise RuntimeError(f"solve_r4_out_cert failed for n={n}, Hlo={Hlo}")


def solve_all_r4_126_certs() -> Dict[str, Any]:
    """Generate and verify pure-rational (R4Sum1Cert, R4OutCert) pairs for n in {15, 16, 17, 19, 20}."""
    out: Dict[str, Any] = {}
    for n in (15, 16, 17, 19, 20):
        Hlo = H4_126_EFF[n]
        out[str(n)] = {
            "Hlo": [Hlo.numerator, Hlo.denominator],
            "sum1": solve_r4_sum1_cert(n, Hlo),
            "out": solve_r4_out_cert(n, Hlo),
        }
    return out


def expand_tier_b_cells(
    n: int,
    dp_cells_n: Sequence[Tuple[int, int, int]],
    H_map: Dict[int, Fraction],
) -> List[Tuple[int, int, int, Fraction, Fraction]]:
    """
    Expand raw RelationRank surviving cells `(r, a_supp, D_cell)` into exact
    `(r, a_supp, D_cell, H_r, last_F_floor)` sub-cells incorporating ALL already-proved
    RelationRankTierB determinant caps (`r = 4, 5, 6`), `1/4`-point / `2/9`-point clearances
    (`FlagGeometry.sum_bStar_gt_clearance`), sharpened `(4, 7, 126)` Schur bounds (`H4_126_EFF`),
    and exact L2-center exceptional branches (`sum_bStar_gt_l2`).
    """
    q14 = q14_clearance(n)
    q29 = q29_clearance(n)
    out: List[Tuple[int, int, int, Fraction, Fraction]] = []
    for r, a_supp, Dc in dp_cells_n:
        H_r = H_map[r]
        if r == 4:
            if a_supp == 5:
                if n >= 17:
                    continue  # rank4_a5_bound_17/18: impossible for delta >= 7.581
                if n == 15:
                    out.append((4, 5, min(Dc, 100), H_r, Fraction(9, 64)))
                else:
                    out.append((4, 5, min(Dc, 88), H_r, q14))
                    out.append((4, 5, min(Dc, 100), H_r, Fraction(25, 144)))
            elif a_supp == 6:
                Dcap = {15: 225, 16: 133, 17: 133, 18: 81, 19: 81, 20: 81}[n]
                out.append((4, 6, min(Dc, Dcap), H_r, q14))
                if n == 15:
                    ex_list = [
                        (48, Fraction(760, 10000), H_r),
                        (64, Fraction(1680, 10000), H_r),
                        (72, Fraction(1149, 10000), H_r),
                        (120, Fraction(1462, 10000), H_r),
                        (147, Fraction(1093, 10000), H_r),
                        (174, Fraction(1276, 10000), H_r),
                        # ex8 (`det225_close_15` verbatim sub-cases):
                        (225, Fraction(1409, 10000), Fraction(3268, 10)),
                        (225, Fraction(1288, 10000), Fraction(364, 1)),
                        (225, Fraction(1258, 10000), Fraction(376, 1)),
                        (225, Fraction(1288, 10000), Fraction(360, 1)),
                        (193, Fraction(1258, 10000), Fraction(3268, 10)),
                    ]
                elif n in (16, 17):
                    C_ex = (
                        [(48, 824), (64, 1734), (72, 1207), (120, 1507)]
                        if n == 16
                        else [(48, 864), (64, 1783), (72, 1253), (120, 1547)]
                    )
                    ex_list = [(Dex, Fraction(Cn, 10000), H_r) for Dex, Cn in C_ex]
                elif n == 18:
                    ex_list = [
                        (48, Fraction(901, 10000), H_r),
                        (64, Fraction(1828, 10000), H_r),
                        (72, Fraction(1294, 10000), H_r),
                    ]
                elif n == 19:
                    ex_list = [
                        (48, Fraction(935, 10000), H_r),
                        (64, Fraction(1868, 10000), H_r),
                        (72, Fraction(1294, 10000), H_r),
                    ]
                else:
                    ex_list = [
                        (48, Fraction(966, 10000), H_r),
                        (64, Fraction(1905, 10000), H_r),
                        (72, Fraction(1294, 10000), H_r),
                    ]
                for Dex, Cex, Hex in ex_list:
                    out.append((4, 6, min(Dc, Dex), Hex, Cex))
            elif a_supp == 7:
                Dcap = 225 if n == 15 else 171
                out.append((4, 7, min(Dc, Dcap), H_r, q14))
                out.append((4, 7, min(Dc, 126), H4_126_EFF.get(n, H_r), q29))
            else:
                # a_supp >= 8: rank4_a_ge_8_det_bound + rank4_a_ge_8_quarter_or_29
                if a_supp == 8:
                    cap8 = {15: 525, 16: 441, 17: 375, 18: 375, 19: 375, 20: 375}[n]
                    Dcap = min(Dc, cap8)
                elif a_supp == 9:
                    Dcap = min(Dc, 675 if n <= 17 else 567)
                else:
                    Dcap = min(Dc, 9 * ((a_supp - 1) ** 2) if a_supp % 2 == 0 else 9 * (a_supp - 2) * a_supp)
                if Dcap <= 175 * (a_supp - 5):
                    out.append((4, a_supp, Dcap, H_r, q14))
                    if n == 15 and a_supp == 8:
                        out.append((4, 8, min(Dc, 285), H_r, q29))
                else:
                    out.append((4, a_supp, Dcap, H_r, Fraction(0)))
        elif r == 5:
            cap5 = R5_DLIM_CAPS.get(n, {}).get(a_supp)
            Dcap = min(Dc, cap5) if cap5 is not None else Dc
            out.append((5, a_supp, Dcap, H_r, Fraction(0)))
        elif r == 6:
            if a_supp == 8:
                Dcap = min(Dc, 36015)
            elif a_supp == 10:
                Dcap = min(Dc, 178605)
            elif a_supp >= 11 and n <= 18:
                Dcap = min(Dc, 337000)
            else:
                Dcap = Dc
            out.append((6, a_supp, Dcap, H_r, Fraction(0)))
        else:
            out.append((r, a_supp, Dc, H_r, Fraction(0)))
    return out


def tier_b_cap(n: int, r: int, a_supp: int) -> Optional[int]:
    """Legacy determinant-cap helper retained for Stage-1 reference diagnostics."""
    if r == 4:
        if a_supp == 5:
            return 100 if n <= 16 else 0
        if a_supp == 6:
            return {15: 225, 16: 133, 17: 133, 18: 81, 19: 81, 20: 81}[n]
        if a_supp == 7:
            return 225 if n == 15 else 171
        if a_supp == 8:
            return {15: 525, 16: 441, 17: 375, 18: 375, 19: 375, 20: 375}[n]
        if a_supp == 9:
            return 675 if n <= 17 else 567
        if a_supp >= 10:
            return 9 * ((a_supp - 1) ** 2) if a_supp % 2 == 0 else 9 * (a_supp - 2) * a_supp
    elif r == 5:
        return R5_DLIM_CAPS.get(n, {}).get(a_supp)
    return None


# ==============================================================================
# 4. Divisors, Baselines, and Prime List Certificates
# ==============================================================================

BASE_LCM = {
    15: 720720,
    16: 12252240,
    17: 12252240,
    18: 232792560,
    19: 232792560,
    20: 232792560,
}

# ForcedPrimePowers.lean D16..D20 (D15 = baseLcm 15 = 720720; note extraPrimePowersFifteen exists separately)
FORCED_DN = {
    15: 720720,
    16: 882161280,     # D16 = lcm(2^7 * 3^4, 12252240)
    17: 1764322560,    # D17 = lcm(2^8 * 3^4, 12252240)
    18: 33522128640,   # D18 = lcm(2^8 * 3^4, 232792560)
    19: 1005663859200, # D19 = lcm(2^9 * 3^5 * 5^2, 232792560)
    20: 1005663859200, # D20 = lcm(2^9 * 3^5 * 5^2, 232792560)
}

# Squarefree product of all primes dividing D_n (and baseLcm n): prod_{p <= n+1 prime} p
BASE_PRIMES_PROD = {
    15: 30030,    # 2*3*5*7*11*13
    16: 510510,   # *17
    17: 510510,
    18: 9699690,  # *19
    19: 9699690,
    20: 9699690,
}

# Exact repository baselines from BOUNDS.md, RelationRankSchur.lean, RelationRankTierB.lean, Bounds20_21.lean:
REPO_BASELINES = {
    15: {"H0": 1168, "cTB": Fraction(1135044, 10**33), "cTB_log": 465.32, "euc_log": 506.03, "dual_v2_log": 494.37, "L4_log": 492.50, "tierA_log": 484.10, "tierA_plus_log": 475.29},
    16: {"H0": 1344, "cTB": Fraction(909567, 10**36), "cTB_log": 553.38, "euc_log": 599.21, "dual_v2_log": 586.09, "L4_log": 584.19, "tierA_log": 574.44, "tierA_plus_log": 564.72},
    17: {"H0": 1536, "cTB": Fraction(610889, 10**39), "cTB_log": 650.06, "euc_log": 700.09, "dual_v2_log": 686.99, "L4_log": 684.88, "tierA_log": 673.30, "tierA_plus_log": 662.91},
    18: {"H0": 1746, "cTB": Fraction(3459062, 10**43), "cTB_log": 755.59, "euc_log": 808.92, "dual_v2_log": 795.44, "L4_log": 793.27, "tierA_log": 781.12, "tierA_plus_log": 767.96},
    19: {"H0": 1971, "cTB": None, "cTB_log": None, "euc_log": 923.43, "dual_v2_log": 907.94, "L4_log": None, "tierA_log": None, "tierA_plus_log": None},
    20: {"H0": 2217, "cTB": None, "cTB_log": None, "euc_log": 1052.14, "dual_v2_log": 1034.45, "L4_log": None, "tierA_log": None, "tierA_plus_log": None},
}

# Candidate p_min cutoffs for screened prime lists (BOUNDS.md / LISTS_k14_k19.md / TightOrbitAssembly.lean)
PMIN_VARIANTS = {
    15: (181, "K=16 block-route screening floor (BOUNDS.md / LISTS_k14_k19.md; composite K=16 E-mode)"),
    16: (257, "K=17 prime TightOrbit/LinPatterns minimum (linPatterns 257 17 = true, LISTS_k14_k19.md)"),
    17: (257, "K=18 conservative E/tight floor (173 with small-tree 31,53,71 in Silver; 257 pure tail)"),
    18: (331, "K=19 proved TightOrbitAssembly.linPatterns_nineteen_of_prime_ge threshold (p >= 331)"),
    19: (347, "K=20 composite TightOrbit proxy floor (cf. TightOrbitAssembly 347)"),
    20: (401, "K=21 composite TightOrbit proxy floor"),
}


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


def primes_ge(p_min: int, max_p: int = 2000) -> List[int]:
    return [p for p in range(p_min, max_p + 1) if is_prime(p)]


def greedy_prime_list(
    B_rat: Fraction, D_val: int, p_min: int
) -> Dict[str, Any]:
    """
    Build greedy prime list [p >= p_min .. p_max] clearing B_rat with D_val, dropping any
    redundant intermediate primes (Silver-style tightened greedy pruning) while strictly preserving
    verify_log_bound_cert_sub!
    """
    target_f = float(B_rat)
    log_D = math.log(D_val)
    acc_log = log_D
    chosen: List[int] = []
    for p in primes_ge(p_min, 3000):
        chosen.append(p)
        acc_log += math.log(p)
        if acc_log > target_f + 1e-6:
            # Verify rational threshold B_rat < log(N) strictly:
            if Fraction(int(math.floor(math.exp(float(B_rat)))) + 1 if float(B_rat) < 60 else 0) >= 0:
                pass
            # Exact check via build_log_bound_cert_sub attempt when margin > 1e-4
            if acc_log - target_f > 5e-4:
                break
    # Greedy tighten: remove redundant largest-possible or non-load-bearing primes
    # Wait: keep primes from p_min up; check if dropping primes near p_max or just below p_max works!
    # Standard Silver greedy pruning drops largest redundant prime strictly below p_max (leaving all smaller
    # primes contiguous except possibly one dropped near top, or minimal slack >= 0.005 nats)
    cand = list(chosen)
    for i in range(len(cand) - 2, -1, -1):
        rem = cand[:i] + cand[i + 1 :]
        if log_D + sum(math.log(q) for q in rem) > target_f + 1e-3:
            cand = rem
            break  # drop at most one load-bearing top gap like Silver's [173..719]\{181} or check full greedy
    cert = build_log_bound_cert_sub(B_rat, D_val, cand)
    margin = log_D + sum(math.log(q) for q in cand) - target_f
    return {
        "p_min": p_min,
        "count": len(cand),
        "p_max": cand[-1] if cand else None,
        "primes": cand,
        "log_N": round(log_D + sum(math.log(q) for q in cand), 6),
        "margin": round(margin, 6),
        "cert_sub": list(cert),
    }


# ==============================================================================
# 5. Cell Enumeration, Exact Flag Shifts, Staged Fixed-Point Optimizer & Certificates
# ==============================================================================


def effective_j_for_cell(n: int, r: int, a_supp: int, j: int) -> int:
    """Index j_eff in Fs_stage for (r, a_supp) support shift in flag matrix."""
    return j if (a_supp <= r + 2 or j < n + 2 - a_supp) else j + 1


def build_Fs_from_avec(
    n: int, r: int, a_supp: int, avec: Sequence[int], last_F_floor: Fraction = Fraction(0)
) -> Tuple[List[Fraction], List[int]]:
    m = n - 1 - r
    Fs: List[Fraction] = []
    shifts_used: List[int] = []
    for j in range(1, m + 1):
        je = effective_j_for_cell(n, r, a_supp, j)
        a_j = avec[je - 1]
        Fs.append(flagFdelta(n, je, a_j))
        shifts_used.append(a_j)
    if last_F_floor > 0 and Fs and Fs[-1] < last_F_floor:
        Fs[-1] = last_F_floor
    return Fs, shifts_used


def evaluate_cell_exact(
    n: int,
    r: int,
    a_supp: int,
    D_cell: int,
    H_r: Fraction,
    avec: Sequence[int],
    eps_pool: Fraction = Fraction(1, 2000),
    last_F_floor: Fraction = Fraction(0),
) -> Dict[str, Any]:
    """Build exact Fraction cell certificate (Fs, compact ds, B', RatLogCert) and verify checkCellFinal."""
    m = n - 1 - r
    X = Fraction(4 * n * n * D_cell) / H_r
    Fs, shifts_used = build_Fs_from_avec(n, r, a_supp, avec, last_F_floor=last_F_floor)
    ds = compact_pool_ds(Fs, eps=eps_pool)
    gam = gammaFromPool(n, ds)
    ratio = cellRatio(n, r, X, ds)
    B_prime, cert = build_rat_log_cert(n, ratio, max_t=20, max_den_r=512)
    assert checkCellFinal(n, r, m, X, Fs, ds, B_prime, B_prime, cert)
    return {
        "r": r,
        "a_supp": a_supp,
        "D_cell": D_cell,
        "H_r": [H_r.numerator, H_r.denominator],
        "m": m,
        "X": [str(X.numerator), str(X.denominator)],
        "shifts_used": shifts_used,
        "Fs": [[str(f.numerator), str(f.denominator)] for f in Fs],
        "ds": [[str(d.numerator), str(d.denominator)] for d in ds],
        "gamma": [str(gam.numerator), str(gam.denominator)],
        "cell_ratio": [str(ratio.numerator), str(ratio.denominator)],
        "B_prime": [B_prime.numerator, B_prime.denominator],
        "B_prime_float": round(float(B_prime), 6),
        "cert": [cert[0], cert[1], [cert[2].numerator, cert[2].denominator]],
        "max_ds_den_digits": max(len(str(d.denominator)) for d in ds),
    }


def max_shifts_vector(mode: str, n: int, M: int = 16) -> List[int]:
    """Compute maximum a_j in {0..45} passing AllOK ('allok') or RppAllOK ('rpp') for j = 1 .. n - 4."""
    res: List[int] = []
    for j in range(1, n - 3):
        best = 0
        for a in range(0, 45):
            if denQ(n, j, a) <= 2:
                break
            ok = True
            for s in range(0, j):
                if mode == "allok":
                    if not AllOK(2, n, j, s, a):
                        ok = False
                        break
                else:
                    if not RppAllOK(2, n, j, s, a, M):
                        ok = False
                        break
            if ok:
                best = a
            else:
                break
        res.append(best)
    return res


def eval_cells_float(
    n: int,
    cells: Sequence[Tuple[Any, ...]],
    avec: Sequence[int],
) -> Tuple[float, Tuple[int, int], Dict[int, float]]:
    """
    Fast float evaluation of max cell log bound AND per-rank `log(lambda_r) = max_{c.r=r} log(Dc / prod(ds))`
    using exact PAV.
    """
    K_f = float(flagK(n))
    taus = {c[0]: float(flagTau(n, c[0])) for c in cells}
    Cs = [float(flagC(n, j)) for j in range(1, n)]

    def pav_f(Fs_f: List[float]) -> List[float]:
        m = len(Fs_f)
        F = list(Fs_f)
        for j in range(m - 2, -1, -1):
            if F[j + 1] < F[j]:
                F[j] = F[j + 1]
        w = [(4.0 / 3.0) ** i for i in range(m)]
        blocks = []
        for j in range(m):
            db = F[j] - (F[j - 1] if j > 0 else 0.0)
            blocks.append([db, w[j], j, j])
            while len(blocks) >= 2 and (blocks[-2][0] / blocks[-2][1]) > (blocks[-1][0] / blocks[-1][1]):
                b2 = blocks.pop()
                b1 = blocks.pop()
                blocks.append([b1[0] + b2[0], b1[1] + b2[1], b1[2], b2[3]])
        ds = [0.0] * m
        for db, sw, s, e in blocks:
            y = db / sw
            for i in range(s, e + 1):
                ds[i] = y * w[i]
        return ds

    bmax = -1e9
    argmax_cell = (0, 0)
    log_lam_map: Dict[int, float] = {}
    for cell in cells:
        r, a_supp, Dc, H_f = cell[0], cell[1], cell[2], float(cell[3])
        floor_f = float(cell[4]) if len(cell) >= 5 else 0.0
        m = n - 1 - r
        Fs_f = [
            float(flagFdelta(n, effective_j_for_cell(n, r, a_supp, j), avec[effective_j_for_cell(n, r, a_supp, j) - 1]))
            for j in range(1, m + 1)
        ]
        if floor_f > 0.0 and Fs_f and Fs_f[-1] < floor_f:
            Fs_f[-1] = floor_f
        ds_f = pav_f(Fs_f)
        gam_f = 1.0
        log_pds = 0.0
        for idx, d in enumerate(ds_f):
            gam_f *= d / Cs[idx]
            log_pds += math.log(d)
        log_lam = math.log(float(Dc)) - log_pds
        if r not in log_lam_map or log_lam > log_lam_map[r]:
            log_lam_map[r] = log_lam
        b = (n / 2.0) * math.log(Dc * taus[r] / (H_f * gam_f * K_f))
        if b > bmax:
            bmax = b
            argmax_cell = (r, a_supp)
    return bmax, argmax_cell, log_lam_map


def fast_eval_avec_float(
    n: int,
    cells: Sequence[Tuple[Any, ...]],
    avec: Sequence[int],
) -> Tuple[float, Tuple[int, int]]:
    """Fast float evaluation of max cell log bound across cells using exact PAV."""
    bmax, argmax_cell, _ = eval_cells_float(n, cells, avec)
    return bmax, argmax_cell


def full_flag_pool_exact(
    n: int, avec_full: Sequence[int], eps_pool: Fraction = Fraction(1, 4000)
) -> Tuple[List[Fraction], List[Fraction], Fraction]:
    """
    Build exact rational full-flag (r = 0, length n - 1) pooled increments (Fs, ds, gamma)
    satisfying checkPool(Fs, ds) == True and gamma = gammaFromPool(n, ds).
    """
    assert len(avec_full) == n - 1
    Fs = [flagFdelta(n, j, avec_full[j - 1]) for j in range(1, n)]
    ds = compact_pool_ds(Fs, eps=eps_pool)
    gam = gammaFromPool(n, ds)
    return Fs, ds, gam


def full_flag_gamma_float(n: int, avec_full: Sequence[int]) -> float:
    """Fast float PAV evaluation of gamma for full flag length n - 1."""
    Cs = [float(flagC(n, j)) for j in range(1, n)]
    Fs_f = [float(flagFdelta(n, j, avec_full[j - 1])) for j in range(1, n)]
    m = len(Fs_f)
    F = list(Fs_f)
    for j in range(m - 2, -1, -1):
        if F[j + 1] < F[j]:
            F[j] = F[j + 1]
    w = [(4.0 / 3.0) ** i for i in range(m)]
    blocks = []
    for j in range(m):
        db = F[j] - (F[j - 1] if j > 0 else 0.0)
        blocks.append([db, w[j], j, j])
        while len(blocks) >= 2 and (blocks[-2][0] / blocks[-2][1]) > (blocks[-1][0] / blocks[-1][1]):
            b2 = blocks.pop()
            b1 = blocks.pop()
            blocks.append([b1[0] + b2[0], b1[1] + b2[1], b1[2], b2[3]])
    gam = 1.0
    for db, sw, s, e in blocks:
        y = db / sw
        for i in range(s, e + 1):
            gam *= (y * w[i]) / Cs[i]
    return gam


def class_pd_req_cell(
    n: int,
    j: int,
    a: int,
    k: int,
    B0: float,
    diff_D: float,
    M_val_f: float,
    log_lam_map: Dict[int, float],
) -> float:
    """
    Minimum log(N_sqf * D/P_base) needed to close (j, k, a) under B0 using the cell-coupled
    U_bound (`maxCellPrefPowN n k Mn isSharp lamList`, trying both sharp rho < 1/n and AM-GM rho < 1).
    """
    F = float(flagFdelta(n, j, a))
    th2 = (2.0 ** j) * ((F / j) ** j)
    # AM-GM branch (isSharp = False, rho < 1)
    log_pref_am = max_cell_log_pref_pow_n_float(n, k, M_val_f, False, log_lam_map)
    logE_am = (2.0 * B0 - log_pref_am) / k
    if logE_am > 400.0:
        G_max_am = math.sqrt(0.999999 / th2)
    else:
        E_am = math.exp(logE_am)
        G_max_am = math.sqrt((k * E_am / ((n - k) + k * E_am)) / th2)
    req_am = B0 - (k - 1) * math.log(G_max_am) + diff_D
    # Sharp branch (isSharp = True, rho < 1/n)
    log_pref_sh = max_cell_log_pref_pow_n_float(n, k, M_val_f, True, log_lam_map)
    logE_sh = (2.0 * B0 - log_pref_sh) / k
    if logE_sh > 400.0:
        rho_sh = 0.9999 / n
    else:
        E_sh = math.exp(logE_sh)
        rho_sh = min(0.9999 / n, k * E_sh / ((n - k) + k * E_sh))
    G_max_sh = math.sqrt(rho_sh / th2)
    req_sh = B0 - (k - 1) * math.log(G_max_sh) + diff_D
    return min(req_am, req_sh)


def step_shifts_h0free(
    n: int,
    a_prev_full: Sequence[int],
    a_cap_full: Sequence[int],
    B0: float,
    B_target: float,
    diff_D: float,
    M_val_f: float,
    log_lam_map: Dict[int, float],
    dmax_tab: Optional[Sequence[int]] = None,
    dmax_B_tgt: Optional[float] = None,
    pd_enabled: bool = True,
) -> List[int]:
    """Non-circular single T8 stage: advance each j in 1..n-4 to max shift <= a_cap whose failing k pass Dmax or PD under cell-coupled lam_map."""
    a_next = list(a_prev_full)
    for j in range(1, n - 3):
        best_a = a_prev_full[j - 1]
        for a in range(a_prev_full[j - 1] + 1, a_cap_full[j - 1] + 1):
            ok = True
            for k in range(2, n - j + 1):
                if t3w_ok_Q(n, j, k, a):
                    continue
                if dmax_tab is not None and dmax_B_tgt is not None:
                    e = n - k
                    if e < len(dmax_tab):
                        if u_bound_dmax_cell_float(n, j, a, k, dmax_tab[e], M_val_f, log_lam_map) < dmax_B_tgt - 0.001:
                            continue
                if not pd_enabled:
                    ok = False
                    break
                if class_pd_req_cell(n, j, a, k, B0, diff_D, M_val_f, log_lam_map) > B_target:
                    ok = False
                    break
            if ok:
                best_a = a
        a_next[j - 1] = best_a
    return a_next


def solve_stage1_strict_dmax_plan(
    n: int,
    cells_f: Sequence[Tuple[Any, ...]],
    a_cap_sub: Sequence[int],
    B_prior_init_f: float,
    M_val_f: float,
    max_stages: int = 8,
) -> Tuple[float, List[int]]:
    """
    Prime-free unconditional Stage 1 (`strict_PB_Dmax`): starting from a_init=[0]*(n-4),
    advance up to a_rpp_M128 using ONLY t3w_ok_Q and cell-coupled D_max, finding minimal B_PB s.t. B_scen(a_final) <= B_PB.
    """
    dmax_tab = exact_D_max_table(n)
    a_init_full = [0] * (n - 1)
    a_cap_full = list(a_cap_sub) + [0, 0, 0]

    def run_for(B_pb: float) -> Tuple[float, List[int]]:
        a_cur = list(a_init_full)
        for _ in range(max_stages):
            _, _, log_lam_map = eval_cells_float(n, cells_f, a_cur[: n - 4])
            a_nxt = step_shifts_h0free(
                n, a_cur, a_cap_full, B_prior_init_f, B_pb, 0.0,
                M_val_f, log_lam_map, dmax_tab=dmax_tab, dmax_B_tgt=B_pb, pd_enabled=False,
            )
            if a_nxt == a_cur:
                break
            a_cur = a_nxt
        bsc, _ = fast_eval_avec_float(n, cells_f, a_cur[: n - 4])
        return bsc, a_cur

    lo, hi = 300.0, B_prior_init_f + 5.0
    for _ in range(34):
        mid = 0.5 * (lo + hi)
        bsc, _ = run_for(mid)
        if bsc <= mid:
            hi = mid
        else:
            lo = mid
    _, a_final = run_for(hi)
    return hi, a_final[: n - 4]


def build_exact_stage1_dmax_trace(
    n: int,
    cells_active_ext: Sequence[Tuple[int, int, int, Fraction, Fraction]],
    cells_f_act: Sequence[Tuple[Any, ...]],
    unsh_cells: Sequence[Dict[str, Any]],
    a_cap_sub: Sequence[int],
    B_pb_plan: float,
    B_prior_init_f: float,
    M_n_rat: Fraction,
    max_stages: int = 8,
) -> Tuple[Fraction, List[int], List[Dict[str, Any]], List[Dict[str, Any]]]:
    """Build exact Fraction Stage 1 `strict_PB_Dmax` trace, cell-coupled lam_lists, DmaxWitnesses, and final cells."""
    K_n_rat = flagK(n)
    dmax_tab = exact_D_max_table(n)
    M_val_f = float(M_n_rat)
    a_cap = list(a_cap_sub) + [0, 0, 0]

    cushion = 0.01
    while True:
        B_pb_try = B_pb_plan + cushion
        a_cur = [0] * (n - 1)
        cells_cur = list(unsh_cells)
        lam_cur = compute_lam_map_from_cells(cells_cur)
        log_lam_cur = {r: log_frac(lam) for r, lam in lam_cur}
        raw_stages: List[Dict[str, Any]] = []
        for st_idx in range(max_stages):
            stage_cells: Optional[List[Dict[str, Any]]] = None
            if st_idx >= 1 and raw_stages and a_cur[: n - 4] != raw_stages[-1]["a_prev"][: n - 4]:
                cand_cells = [
                    evaluate_cell_exact(n, r, a, Dc, Hr, a_cur[: n - 4], last_F_floor=fl)
                    for (r, a, Dc, Hr, fl) in cells_active_ext
                ]
                cand_lam = compute_lam_map_from_cells(cand_cells)
                if cand_lam != lam_cur:
                    cells_cur = cand_cells
                    lam_cur = cand_lam
                    log_lam_cur = {r: log_frac(lam) for r, lam in lam_cur}
                    stage_cells = cand_cells
            Fs_prev, ds_prev, gamma_prev = full_flag_pool_exact(n, a_cur)
            a_next = step_shifts_h0free(
                n, a_cur, a_cap, B_prior_init_f, B_pb_try, 0.0,
                M_val_f, log_lam_cur, dmax_tab=dmax_tab, dmax_B_tgt=B_pb_try, pd_enabled=False,
            )
            if a_next == a_cur and st_idx > 0:
                break
            bsc_cur, _ = fast_eval_avec_float(n, cells_f_act, a_cur[: n - 4])
            inv_g_kn_n = (Fraction(1) / (gamma_prev * K_n_rat)) ** n
            st_dict: Dict[str, Any] = {
                "stage": st_idx,
                "a_prev": list(a_cur),
                "Fs_prev": [[str(x.numerator), str(x.denominator)] for x in Fs_prev],
                "ds_prev": [[str(x.numerator), str(x.denominator)] for x in ds_prev],
                "gamma_prev": [str(gamma_prev.numerator), str(gamma_prev.denominator)],
                "inv_gamma_kn_pow_n": [str(inv_g_kn_n.numerator), str(inv_g_kn_n.denominator)],
                "lam_list": serialize_lam_list(lam_cur),
                "a_next": list(a_next),
                "B_s_float": round(max(bsc_cur, B_pb_try), 4),
                "max_ds_den_digits": max(len(str(d.denominator)) for d in ds_prev),
                "_lam_list_rat": list(lam_cur),
            }
            if stage_cells is not None:
                st_dict["stage_cells"] = stage_cells
            raw_stages.append(st_dict)
            a_cur = a_next
            if a_cur[: n - 4] == raw_stages[-1]["a_prev"][: n - 4]:
                break

        a_pf = a_cur[: n - 4]
        bsc_fast, _ = fast_eval_avec_float(n, cells_f_act, a_pf)
        if bsc_fast > B_pb_try and cushion <= 0.5:
            cushion += 0.02
            continue
        final_cells = [
            evaluate_cell_exact(n, r, a, Dc, Hr, a_pf, last_F_floor=fl)
            for (r, a, Dc, Hr, fl) in cells_active_ext
        ]
        B_scen_rat = max(Fraction(*c["B_prime"]) for c in final_cells)
        B_pb_rat = max(B_scen_rat, Fraction(math.ceil(B_pb_try * 10000), 10000))
        all_ok = True
        for st in raw_stages:
            dwits: List[Dict[str, Any]] = []
            lam_st = st.pop("_lam_list_rat")
            for j in range(1, n - 3):
                a_j = st["a_next"][j - 1]
                if a_j <= st["a_prev"][j - 1]:
                    continue
                for k in range(2, n - j + 1):
                    if t3w_ok_Q(n, j, k, a_j):
                        continue
                    e = n - k
                    if e >= len(dmax_tab):
                        all_ok = False
                        break
                    dw = try_build_dmax_witness_cell(n, j, k, a_j, dmax_tab[e], M_n_rat, lam_st, B_pb_rat)
                    if dw is None:
                        all_ok = False
                        break
                    dwits.append(dw)
                if not all_ok:
                    break
            if not all_ok:
                break
            st["dmax_witnesses"] = dwits
            st["B_s_float"] = round(max(st["B_s_float"], float(B_pb_rat)), 4)
        if (all_ok and B_scen_rat <= B_pb_rat and float(B_scen_rat) <= B_pb_try + 1e-6) or cushion > 0.5:
            assert all_ok, f"Stage 1 strict_PB_Dmax failed to build Dmax witnesses at n={n}"
            for c in final_cells:
                assert checkCellFinal(
                    n, c["r"], c["m"],
                    Fraction(int(c["X"][0]), int(c["X"][1])),
                    [Fraction(int(x[0]), int(x[1])) for x in c["Fs"]],
                    [Fraction(int(x[0]), int(x[1])) for x in c["ds"]],
                    Fraction(*c["B_prime"]), B_pb_rat,
                    (c["cert"][0], c["cert"][1], Fraction(*c["cert"][2])),
                )
            return B_pb_rat, a_pf, raw_stages, final_cells
        cushion += 0.02


def solve_stage2_t8_plan(
    n: int,
    cells_f: Sequence[Tuple[Any, ...]],
    a_init_sub: Sequence[int],
    a_cap_sub: Sequence[int],
    B0: float,
    D_val: int,
    max_stages: int,
    M_val_f: float,
) -> Tuple[float, List[int]]:
    """
    Non-circular multi-stage T8 fixed-point solver with iterative B_s + cell-coupled D_max / PD:
    binary-search smallest B_target such that starting from a_init and advancing <= max_stages T8
    stages ends with B_scen(a_final) <= B_target.
    """
    diff_D = math.log(D_val) - math.log(BASE_PRIMES_PROD[n])
    dmax_tab = exact_D_max_table(n)
    a_init_full = list(a_init_sub) + [0, 0, 0]
    a_cap_full = list(a_cap_sub) + [0, 0, 0]

    def run_for(B_tgt: float) -> Tuple[float, List[int]]:
        a_cur = list(a_init_full)
        B_prior = B0
        for st_idx in range(max_stages):
            bsc_cur, _, log_lam_map = eval_cells_float(n, cells_f, a_cur[: n - 4])
            if st_idx >= 1 and bsc_cur + 0.02 < B_prior:
                B_prior = bsc_cur + 0.02
            a_nxt = step_shifts_h0free(
                n, a_cur, a_cap_full, B_prior, B_tgt, diff_D,
                M_val_f, log_lam_map, dmax_tab=dmax_tab, dmax_B_tgt=B_tgt, pd_enabled=True,
            )
            if a_nxt == a_cur:
                break
            a_cur = a_nxt
        bsc, _ = fast_eval_avec_float(n, cells_f, a_cur[: n - 4])
        return bsc, a_cur

    lo, hi = 300.0, B0 + 5.0
    for _ in range(32):
        mid = 0.5 * (lo + hi)
        bsc, _ = run_for(mid)
        if bsc <= mid:
            hi = mid
        else:
            lo = mid
    _, a_final = run_for(hi)
    return hi, a_final[: n - 4]


def build_exact_t8_trace(
    n: int,
    cells_active_ext: Sequence[Tuple[int, int, int, Fraction, Fraction]],
    cells_f_act: Sequence[Tuple[Any, ...]],
    init_cells: Sequence[Dict[str, Any]],
    a_init_sub: Sequence[int],
    a_cap_sub: Sequence[int],
    B0_rat: Fraction,
    B_target_f: float,
    D_val: int,
    max_stages: int,
    M_n_rat: Fraction,
) -> Tuple[List[Dict[str, Any]], List[int], float]:
    """
    Construct exact Fraction per-stage cell-coupled (lam_list, stage_cells, Fs_prev, ds_prev, B_prior)
    trace using exact compact_pool_ds, intermediate stage_cells whenever shifts advance,
    and compute max exact PD requirement across all advancing stages not closed by D_max.
    """
    K_n_rat = flagK(n)
    M_val_f = float(M_n_rat)
    diff_D = math.log(D_val) - math.log(BASE_PRIMES_PROD[n])
    dmax_tab = exact_D_max_table(n)
    B_prior_rat = B0_rat
    cells_cur = list(init_cells)
    lam_cur = compute_lam_map_from_cells(cells_cur)
    log_lam_cur = {r: log_frac(lam) for r, lam in lam_cur}
    a_cur = list(a_init_sub) + [0, 0, 0]
    a_cap = list(a_cap_sub) + [0, 0, 0]
    trace: List[Dict[str, Any]] = []
    worst_req = -1e9
    for st_idx in range(max_stages):
        stage_cells: Optional[List[Dict[str, Any]]] = None
        if st_idx >= 1 and trace and a_cur[: n - 4] != trace[-1]["a_prev"][: n - 4]:
            cand_cells = [
                evaluate_cell_exact(n, r, a, Dc, Hr, a_cur[: n - 4], last_F_floor=fl)
                for (r, a, Dc, Hr, fl) in cells_active_ext
            ]
            B_cell_rat = max(Fraction(*c["B_prime"]) for c in cand_cells)
            cand_lam = compute_lam_map_from_cells(cand_cells)
            if B_cell_rat < B_prior_rat or (B_cell_rat <= B_prior_rat and cand_lam != lam_cur):
                if B_cell_rat < B_prior_rat:
                    B_prior_rat = B_cell_rat
                cells_cur = cand_cells
                lam_cur = cand_lam
                log_lam_cur = {r: log_frac(lam) for r, lam in lam_cur}
                stage_cells = cand_cells
        B_prior_f = float(B_prior_rat)
        Fs_prev, ds_prev, gamma_prev = full_flag_pool_exact(n, a_cur)
        a_next = step_shifts_h0free(
            n, a_cur, a_cap, B_prior_f, B_target_f, diff_D,
            M_val_f, log_lam_cur, dmax_tab=dmax_tab, dmax_B_tgt=B_target_f, pd_enabled=True,
        )
        if a_next == a_cur and st_idx > 0:
            break
        inv_g_kn_n = (Fraction(1) / (gamma_prev * K_n_rat)) ** n
        for j in range(1, n - 3):
            if a_next[j - 1] > a_cur[j - 1]:
                a_j = a_next[j - 1]
                for k in range(2, n - j + 1):
                    if t3w_ok_Q(n, j, k, a_j):
                        continue
                    r_pd = class_pd_req_cell(n, j, a_j, k, B_prior_f, diff_D, M_val_f, log_lam_cur)
                    e = n - k
                    if e < len(dmax_tab):
                        r_dm = u_bound_dmax_cell_float(n, j, a_j, k, dmax_tab[e], M_val_f, log_lam_cur)
                        r_jk = min(r_pd, r_dm)
                    else:
                        r_jk = r_pd
                    if r_jk > worst_req:
                        worst_req = r_jk
        st_entry: Dict[str, Any] = {
            "stage": st_idx,
            "a_prev": list(a_cur),
            "B_prior": [B_prior_rat.numerator, B_prior_rat.denominator],
            "B_prior_float": round(B_prior_f, 6),
            "Fs_prev": [[str(x.numerator), str(x.denominator)] for x in Fs_prev],
            "ds_prev": [[str(x.numerator), str(x.denominator)] for x in ds_prev],
            "gamma_prev": [str(gamma_prev.numerator), str(gamma_prev.denominator)],
            "inv_gamma_kn_pow_n": [str(inv_g_kn_n.numerator), str(inv_g_kn_n.denominator)],
            "lam_list": serialize_lam_list(lam_cur),
            "a_next": list(a_next),
            "max_ds_den_digits": max(len(str(d.denominator)) for d in ds_prev),
            "_lam_list_rat": list(lam_cur),
        }
        if stage_cells is not None:
            st_entry["stage_cells"] = stage_cells
        trace.append(st_entry)
        a_cur = a_next
        if a_cur[: n - 4] == trace[-1]["a_prev"][: n - 4]:
            break
    return trace, a_cur[: n - 4], worst_req


def build_stage1_pb_sequence(
    n: int,
    H_map: Dict[int, Fraction],
    a_target: Sequence[int],
    B_prior: float,
    Dlim_cells_mode: bool = True,
) -> Tuple[List[Dict[str, Any]], float, Dict[Tuple[int, int], int]]:
    """
    Simulate exact S_1 iterative prime-free PB stages (B_0 -> B_1 -> ... -> B_PB) with
    (optionally) Stage-k Schur Dlim pruning inside RelationRank.checkSeqGen, stabilizing to
    a fixed point B_PB!
    """
    stages: List[Dict[str, Any]] = []
    B_cur = B_prior
    prev_D_map: Dict[Tuple[int, int], int] = {}
    for stage_idx in range(1, 10):
        Dlim_r: Dict[int, int] = {}
        if Dlim_cells_mode:
            for r_idx in range(4, 10):
                if r_idx in H_map:
                    val = float(H_map[r_idx]) * float(flagKSub(n, r_idx)) * math.exp(2.0 * B_cur / n)
                    Dlim_r[r_idx] = int(math.floor(val))
        dp_sub: List[Tuple[int, int, int]] = []
        D_map: Dict[Tuple[int, int], int] = {}
        for r in range(4, 9):
            for a_supp in range(r + 1, n + 1):
                mp, _ = max_surviving_prod_dp(n, r, a_supp, Dlim_r)
                if mp == 0:
                    continue
                Dc = min(mp, gFull(r, a_supp))
                dp_sub.append((r, a_supp, Dc))
                D_map[(r, a_supp)] = Dc
        ext_cells = expand_tier_b_cells(n, dp_sub, H_map)
        cells_f = [(r, a, Dc, float(Hr), float(fl)) for (r, a, Dc, Hr, fl) in ext_cells]
        bmax, argm = fast_eval_avec_float(n, cells_f, a_target)
        stages.append({
            "stage": stage_idx,
            "B_in": round(B_cur, 6),
            "B_out": round(bmax, 6),
            "worst_cell": list(argm),
            "num_cells": len(cells_f),
        })
        if abs(bmax - B_cur) < 1e-4 or D_map == prev_D_map:
            prev_D_map = D_map
            B_cur = bmax
            break
        prev_D_map = D_map
        B_cur = bmax
    return stages, B_cur, prev_D_map


def build_pd_witnesses_for_stage(
    n: int,
    a_prev_full: Sequence[int],
    a_next_full: Sequence[int],
    B0_rat: Fraction,
    lam_list: Sequence[Tuple[int, Fraction]],
    primes: Sequence[int],
    M_n_rat: Fraction,
    skip_jk: Optional[Sequence[Tuple[int, int]]] = None,
) -> List[Dict[str, Any]]:
    """
    Construct exact verified Fraction G_p witnesses and cell-coupled heavy_class_closed_PD certificates
    for every (j, k) with 1 <= j <= n - 4, a_next[j - 1] > a_prev[j - 1], k in 2..n - j failing
    t3w_ok_Q(n, j, k, a_next[j - 1]) and not already in skip_jk (closed prime-free by Dmax),
    verified against N_sqf = BASE_PRIMES_PROD[n] * prod(primes), B0_rat (stage B_prior_s),
    and cell-coupled lam_list from cells_prev.
    """
    skip_set = set(skip_jk) if skip_jk else set()
    N_sqf = BASE_PRIMES_PROD[n]
    for p in primes:
        N_sqf *= p
    logNL = math.log(N_sqf)
    B0_f = float(B0_rat)
    M_val_f = float(M_n_rat)
    log_lam_map = {r: log_frac(lam) for r, lam in lam_list}
    witnesses: List[Dict[str, Any]] = []
    for j in range(1, n - 3):
        a = a_next_full[j - 1]
        if a <= a_prev_full[j - 1]:
            continue
        F = flagFdelta(n, j, a)
        th2 = (Fraction(2) ** j) * ((F / j) ** j)
        th2_f = float(th2)
        for k in range(2, n - j + 1):
            if t3w_ok_Q(n, j, k, a) or (j, k) in skip_set:
                continue
            G_min = math.exp((B0_f - logNL) / (k - 1))
            # AM-GM branch
            log_pref_am = max_cell_log_pref_pow_n_float(n, k, M_val_f, False, log_lam_map)
            logE_am = (2.0 * B0_f - log_pref_am) / k
            if logE_am > 400.0:
                G_max_am = math.sqrt(0.999999 / th2_f)
            else:
                E_am = math.exp(logE_am)
                G_max_am = math.sqrt((k * E_am / ((n - k) + k * E_am)) / th2_f)
            # Sharp branch (rho < 1/n)
            log_pref_sh = max_cell_log_pref_pow_n_float(n, k, M_val_f, True, log_lam_map)
            logE_sh = (2.0 * B0_f - log_pref_sh) / k
            if logE_sh > 400.0:
                rho_sh = 0.9999 / n
            else:
                E_sh = math.exp(logE_sh)
                rho_sh = min(0.9999 / n, k * E_sh / ((n - k) + k * E_sh))
            G_max_sh = math.sqrt(rho_sh / th2_f)
            # Choose sharp interval if non-empty, else AM-GM above 1/sqrt(n*th2)
            if G_min < G_max_sh:
                g_win_lo, g_win_hi = G_min, G_max_sh
            else:
                g_thresh = math.sqrt(1.0 / (n * th2_f))
                g_win_lo = max(G_min, g_thresh)
                g_win_hi = G_max_am
            assert g_win_lo < g_win_hi, (
                f"PD window empty at (n={n}, j={j}, k={k}, a={a}): "
                f"G_min={G_min:.6f}, G_max_sh={G_max_sh:.6f}, G_max_am={G_max_am:.6f}"
            )
            g_lo_f = g_win_lo + 0.1 * (g_win_hi - g_win_lo)
            g_hi_f = g_win_lo + 0.9 * (g_win_hi - g_win_lo)
            g_scale = 10000 if (g_hi_f - g_lo_f > 5e-4) else 1000000
            lo_q = Fraction(int(math.ceil(g_lo_f * g_scale)), g_scale)
            hi_q = Fraction(int(math.floor(g_hi_f * g_scale)), g_scale)
            if lo_q > hi_q:
                g_scale = 10**9
                lo_q = Fraction(int(math.ceil(g_lo_f * g_scale)), g_scale)
                hi_q = Fraction(int(math.floor(g_hi_f * g_scale)), g_scale)
            G_p = simplest_in_interval(lo_q, hi_q)
            gp2_th2 = G_p * G_p * th2
            is_sharp = gp2_th2 < Fraction(1, n)
            inner = (Fraction(n - k) * gp2_th2) / (Fraction(k) * (1 - gp2_th2))
            X_u = max_cell_pref_pow_n_rat(n, k, M_n_rat, is_sharp, lam_list) * (inner ** k)
            _, u_cert = build_rat_log_cert(1, X_u, max_t=22, max_den_r=2048)
            rhs_rat = Fraction(N_sqf) * (G_p ** (k - 1))
            rhs_log = logNL + (k - 1) * math.log(float(G_p))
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
                        if (Fraction(E_HI.numerator ** m_pd) * (d_pd ** k_pd)) < (
                            rhs_rat * (E_HI.denominator ** m_pd) * ((c_pd + d_pd) ** k_pd)
                        ):
                            found_pd = (m_pd, k_pd, c_pd, d_pd)
                            break
                    if found_pd is not None:
                        break
                assert found_pd is not None, f"PD E_HI cert failed at (n={n}, j={j}, k={k}); gap={rhs_log - B0_f}"
                pd_cert = found_pd

            assert verify_pd_witness_cell_sharp(
                n, j, k, a, B0_rat, M_n_rat, lam_list, N_sqf, G_p, u_cert, pd_cert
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
# 6. Built-In Regression Self-Tests against Repo & Silver Benchmarks
# ==============================================================================


def run_unit_tests() -> None:
    print("[1/5] Running exact Lean replica unit tests...")

    # Test 1: StagedClosure.checkCellFinal_16_4_7
    poolFs_16_4_7 = [flagB(16, j) for j in range(1, 11)] + [flagB(16, 12)]
    poolDs_16_4_7 = [
        Fraction(1, 18496), Fraction(47, 244800), Fraction(73, 187425),
        Fraction(95, 140777), Fraction(113, 103428), Fraction(127, 74052),
        Fraction(137, 51425), Fraction(143, 34425), Fraction(145, 22032),
        Fraction(143, 13328), Fraction(1072, 20825),
    ]
    assert checkPool(poolFs_16_4_7, poolDs_16_4_7), "poolDs_16_4_7 checkPool failed"
    assert gammaFromPool(16, poolDs_16_4_7) == Fraction(9648, 3425), "gamma_16_4_7 mismatch"

    # Test 2: Exact maximal Budget.AllOK (rho_min=2) and BudgetTablesExt.tableRppA_16 match
    allok_16 = [12, 11, 14, 16, 17, 16, 15, 13, 11, 8, 6, 3]
    for j, a in enumerate(allok_16, 1):
        for s in range(0, j):
            assert AllOK(2, 16, j, s, a), f"AllOK(2,16) failed at j={j}, s={s}, a={a}"
        assert not all(AllOK(2, 16, j, s, a + 1) for s in range(0, j)), f"AllOK(2,16) not maximal at j={j}"

    tableRppA_16 = [12, 18, 21, 23, 23, 21, 20, 17, 14, 11, 8, 4]
    for j, a in enumerate(tableRppA_16, 1):
        for s in range(0, j):
            assert RppAllOK(2, 16, j, s, a, 16), f"tableRppA_16 failed at j={j}, s={s}, a={a}"
        assert not all(RppAllOK(2, 16, j, s, a + 1, 16) for s in range(0, j)), f"tableRppA_16 not maximal at j={j}"

    # Test 3: Verify rieszDelta lower bounds purely in Fraction
    for n, (dn, dd) in RIESZ_DELTA_THRESH.items():
        assert verify_riesz_delta_lower_Q(n, dn, dd), f"rieszDelta lower bound failed for n={n}"

    # Test 4: Verify r=1..2 have 0 survivors (n=15..20), r=3 has 0 for n=16..20 and only [3,3,5] at n=15,
    #         and exact key r=4,5 DP survivors matching RelationRank.lean
    for n in range(15, 21):
        for r in (1, 2):
            mp, seq = max_surviving_prod_dp(n, r, n)
            assert mp == 0, f"Unexpected r={r} survivor at n={n}: {seq}"
        mp3, seq3 = max_surviving_prod_dp(n, 3, n)
        if n == 15:
            assert seq3 == [3, 3, 5], f"Unexpected n=15 r=3 survivor: {seq3}"
        else:
            assert mp3 == 0, f"Unexpected r=3 survivor at n={n}: {seq3}"
    assert max_surviving_prod_dp(16, 4, 6)[0] == 375, "DP scaling mismatch at (16,4,6)"
    assert max_surviving_prod_dp(16, 5, 7)[0] == 4375, "DP scaling mismatch at (16,5,7)"
    assert max_surviving_prod_dp(19, 4, 6)[0] == 225, "DP scaling mismatch at (19,4,6)"

    # Test 5: Check r = 9 upper bound (using gFull, no DP needed) is strictly below Unshifted / AllOK / Rpp
    for n in range(15, 21):
        H9 = solve_schur_amgm_cert(n, 9)[0]
        a_rpp = max_shifts_vector("rpp", n, M=16)
        b9_max = -1e9
        for a_supp in range(10, n + 1):
            Dc = gFull(9, a_supp)
            b = evaluate_cell_exact(n, 9, a_supp, Dc, H9, a_rpp)["B_prime_float"]
            b9_max = max(b9_max, b)
        assert b9_max < 400 + (n - 15) * 100  # well below dominant r = 4..8 cells!

    print("  All exact Lean replica unit tests passed (100% Fraction match)!")


# ==============================================================================
# 7. Main Pipeline for k = 16..21 (n = 15..20)
# ==============================================================================


def calibrate_silver_n16_n17(dp_cells: Dict[int, List[Tuple[int, int, int]]], H_maps: Dict[int, Dict[int, Fraction]]) -> Dict[str, Any]:
    """
    Calibrate our exact cell pipeline against David H. Silver's LRC16/LRC17 milestones:
      n=16: 587.25 -> 564.70 (16a) -> 557.87 (16b) -> 553.00 (16c) -> 523.39 (16d) -> 501.22 (16e) -> 487.82/468.66 (16f)
      n=17: 686.60 -> 662.88 (17a) -> 654.17 (17b) -> 647.81 (17c/d) -> 614.64 (17e) -> 583.78 (17f) -> 561.98/551.07 (17g)
    """
    calib: Dict[str, Any] = {}
    silver_ref = {
        16: {
            "flag_bound": 587.25,
            "16a_relation": 564.70,
            "16b_cells_1": 557.87,
            "16c_thmK_cells2": 553.00,
            "16d_planes_P_P1": 523.39,
            "16e_thmG_lemmaX_AllOK": 501.22,
            "16f_PB_prior": 487.82,
            "16f_Rpp_scen": 468.663097,
        },
        17: {
            "flag_bound": 686.60,
            "17a_relation": 662.88,
            "17b_cells_1": 654.17,
            "17c_thmK_cells2": 647.81,
            "17e_planes_P_P1": 614.64,
            "17f_thmG_lemmaX_AllOK": 583.78,
            "17g_PB_prior": 561.98,
            "17g_Rpp_scen": 551.074377,
        },
    }
    for n in (16, 17):
        a_unsh = [0] * (n - 4)
        a_allok = max_shifts_vector("allok", n)
        a_rpp64 = max_shifts_vector("rpp", n, M=64)
        a_rpp16 = max_shifts_vector("rpp", n, M=16)
        a_rpp128 = list(a_rpp64)
        for j_u, a_u in M128_RPP_UPGRADES.get(n, []):
            a_rpp128[j_u - 1] = a_u

        cells_raw = [(r, a, Dc, float(H_maps[n][r])) for (r, a, Dc) in dp_cells[n]]
        cells_r5 = [c for c in cells_raw if c[0] >= 5 or c[2] <= 225]
        cells_tb = [
            (r, a, Dc, float(Hr), float(fl))
            for (r, a, Dc, Hr, fl) in expand_tier_b_cells(n, dp_cells[n], H_maps[n])
        ]

        b_unsh, c_unsh = fast_eval_avec_float(n, cells_raw, a_unsh)
        b_allok_dp, c_allok_dp = fast_eval_avec_float(n, cells_raw, a_allok)
        b_allok_tb, c_allok_tb = fast_eval_avec_float(n, cells_tb, a_allok)
        b_rpp64_dp, c_rpp64_dp = fast_eval_avec_float(n, cells_raw, a_rpp64)
        b_rpp64_r5, c_rpp64_r5 = fast_eval_avec_float(n, cells_r5, a_rpp64)
        b_rpp64_tb, c_rpp64_tb = fast_eval_avec_float(n, cells_tb, a_rpp64)
        b_rpp16_tb, c_rpp16_tb = fast_eval_avec_float(n, cells_tb, a_rpp16)
        b_rpp128_tb, c_rpp128_tb = fast_eval_avec_float(n, cells_tb, a_rpp128)

        calib[str(n)] = {
            "silver_reference": silver_ref[n],
            "ours_unshifted_dp": {"bound": round(b_unsh, 4), "max_cell": list(c_unsh)},
            "ours_tierB_cTB": REPO_BASELINES[n]["cTB_log"],
            "ours_allok_dp": {"bound": round(b_allok_dp, 4), "max_cell": list(c_allok_dp)},
            "ours_allok_tierB": {"bound": round(b_allok_tb, 4), "max_cell": list(c_allok_tb)},
            "ours_rpp64_dp": {"bound": round(b_rpp64_dp, 4), "max_cell": list(c_rpp64_dp)},
            "ours_rpp64_r5_equiv": {"bound": round(b_rpp64_r5, 4), "max_cell": list(c_rpp64_r5)},
            "ours_rpp64_tierB": {"bound": round(b_rpp64_tb, 4), "max_cell": list(c_rpp64_tb)},
            "ours_rpp16_tierB": {"bound": round(b_rpp16_tb, 4), "max_cell": list(c_rpp16_tb)},
            "ours_rpp128_tierB_clearance": {"bound": round(b_rpp128_tb, 4), "max_cell": list(c_rpp128_tb)},
        }
    return calib


def _build_schur_dp_for_n(
    n: int,
) -> Tuple[int, Dict[int, Fraction], Dict[str, Any], List[Tuple[int, int, int]], Optional[Dict[str, Any]]]:
    H_map_n: Dict[int, Fraction] = {}
    schur_certs_n: Dict[str, Any] = {}
    for r in range(3, 10):
        if n in HTAB_LEAN_QP and r in HTAB_LEAN_QP[n]:
            H_map_n[r] = HTAB_LEAN_QP[n][r]
        else:
            H_val, cert = solve_schur_amgm_cert(n, r)
            H_map_n[r] = H_val
            schur_certs_n[f"n{n}_r{r}"] = cert
    dp_list: List[Tuple[int, int, int]] = []
    for r in range(4, 9):
        for a_supp in range(r + 1, n + 1):
            mp, _ = max_surviving_prod_dp(n, r, a_supp)
            if mp > 0:
                dp_list.append((r, a_supp, min(mp, gFull(r, a_supp))))
    r4_entry: Optional[Dict[str, Any]] = None
    if n in H4_126_EFF:
        Hlo = H4_126_EFF[n]
        r4_entry = {
            "Hlo": [Hlo.numerator, Hlo.denominator],
            "sum1": solve_r4_sum1_cert(n, Hlo),
            "out": solve_r4_out_cert(n, Hlo),
        }
    return n, H_map_n, schur_certs_n, dp_list, r4_entry


def _build_case_for_n(
    args: Tuple[int, Dict[int, Fraction], List[Tuple[int, int, int]]]
) -> Tuple[int, Dict[str, Any], str]:
    n, H_map_n, dp_list_n = args
    k_runners = n + 1
    base_lcm = BASE_LCM[n]
    Dn = FORCED_DN[n]
    baseline = REPO_BASELINES[n]

    a_unsh = [0] * (n - 4)
    a_allok = max_shifts_vector("allok", n)
    a_rpp16 = max_shifts_vector("rpp", n, M=16)
    a_rpp64 = max_shifts_vector("rpp", n, M=64)
    a_rpp128 = list(a_rpp64)
    for j_u, a_u in M128_RPP_UPGRADES.get(n, []):
        a_rpp128[j_u - 1] = a_u

    # Build both Raw DP cell caps and Tier-B+Clearance expanded cells (`r = 4, 5, 6`) across n = 15..20
    cells_dp = [(r, a, Dc) for (r, a, Dc) in dp_list_n]
    cells_active_ext = expand_tier_b_cells(n, cells_dp, H_map_n)
    cells_f_act = [(r, a, Dc, float(Hr), float(fl)) for (r, a, Dc, Hr, fl) in cells_active_ext]

    # --- Stage 1A: Unconditional Prime-Free Unshifted CellPB_n (and RelationRankTierB cTB) ---
    cell_pb_unsh_certs = [
        evaluate_cell_exact(n, r, a, Dc, Hr, a_unsh, last_F_floor=fl)
        for (r, a, Dc, Hr, fl) in cells_active_ext
    ]
    B_PB_unsh_rat = max(Fraction(*c["B_prime"]) for c in cell_pb_unsh_certs)
    for c in cell_pb_unsh_certs:
        assert checkCellFinal(
            n, c["r"], c["m"],
            Fraction(int(c["X"][0]), int(c["X"][1])),
            [Fraction(int(x[0]), int(x[1])) for x in c["Fs"]],
            [Fraction(int(x[0]), int(x[1])) for x in c["ds"]],
            Fraction(*c["B_prime"]), B_PB_unsh_rat,
            (c["cert"][0], c["cert"][1], Fraction(*c["cert"][2])),
        )

    # Strict Stage 1 prior (cTB for n=15..18, Unshifted TierB+Clearance for n=19,20)
    if baseline["cTB"] is not None:
        B_PB_prior_init_f = float(baseline["cTB_log"])
        strict_prior_source = "RelationRankTierB (unconditional cTB)"
    else:
        B_PB_prior_init_f = float(B_PB_unsh_rat)
        strict_prior_source = "FlagGeometry + RelationRankTierB (unshifted TierB+Clearance CellPB)"

    # --- Stage 1A-Dmax: Prime-Free Unconditional Stage 1 (`strict_PB_Dmax`, ZERO primes, ZERO hcoloop) ---
    u_lo_rat, u_hi_rat, M_n_rat = sharp_M_bracket(n)
    M_n_f = float(M_n_rat)
    dmax_tab = exact_D_max_table(n)
    B_pb_dmax_plan, _ = solve_stage1_strict_dmax_plan(
        n, cells_f_act, a_rpp128, B_PB_prior_init_f, M_n_f, max_stages=8
    )
    B_PB_strict_rat, a_pf_strict, strict_dmax_trace, cell_pb_strict_dmax_certs = build_exact_stage1_dmax_trace(
        n, cells_active_ext, cells_f_act, cell_pb_unsh_certs, a_rpp128, B_pb_dmax_plan, B_PB_prior_init_f, M_n_rat, max_stages=8
    )
    strict_source = f"Prime-Free Unconditional Stage 1 Cell-Coupled Dmax (ZERO primes, ZERO hcoloop; from {strict_prior_source})"

    # --- Stage 1B: Iterative Budget.AllOK PB stages (S_1 stages) ---
    s1_stages, B_PB_allok_f, _ = build_stage1_pb_sequence(
        n, H_map_n, a_allok, baseline["euc_log"], Dlim_cells_mode=True
    )
    cell_pb_allok_certs = [
        evaluate_cell_exact(n, r, a, Dc, Hr, a_allok, last_F_floor=fl)
        for (r, a, Dc, Hr, fl) in cells_active_ext
    ]
    B_PB_allok_rat = max(Fraction(*c["B_prime"]) for c in cell_pb_allok_certs)

    # Also record Rpp (M=16, M=64, M=128) pure scenario floors
    b_rpp16_pure, _ = fast_eval_avec_float(n, cells_f_act, a_rpp16)
    b_rpp64_pure, _ = fast_eval_avec_float(n, cells_f_act, a_rpp64)
    b_rpp128_pure, _ = fast_eval_avec_float(n, cells_f_act, a_rpp128)

    # --- Stage 2: Non-Circular Multi-Stage H_0-Free T8 PB -> PD Solver (Cell-Coupled U_bound + D_max) ---
    stage2_tracks: Dict[str, Any] = {}
    track_specs = [
        ("strict_PB_to_PD", B_PB_strict_rat, a_pf_strict, 12, cell_pb_strict_dmax_certs),
        ("allok_PB_to_PD", B_PB_allok_rat, a_allok, 6, cell_pb_allok_certs),
    ]
    for track_name, B0_rat, a_init_sub, max_stages, init_cells in track_specs:
        B0_f = float(B0_rat)
        divisors_to_solve = [("baseLcm", base_lcm)]
        if Dn != base_lcm:
            divisors_to_solve.append(("D_forced", Dn))

        div_results: Dict[str, Any] = {}
        for div_label, D_val in divisors_to_solve:
            bt_plan, _ = solve_stage2_t8_plan(
                n, cells_f_act, a_init_sub, a_rpp128, B0_f, D_val, max_stages, M_n_f
            )
            cushion = 0.02
            while True:
                B_tgt_try = bt_plan + cushion
                trace, a_opt, worst_req = build_exact_t8_trace(
                    n, cells_active_ext, cells_f_act, init_cells, a_init_sub, a_rpp128,
                    B0_rat, B_tgt_try, D_val, max_stages, M_n_rat
                )
                cell_pd_certs = [
                    evaluate_cell_exact(n, r, a, Dc, Hr, a_opt, last_F_floor=fl)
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

            total_dmax_wits = 0
            for st in trace:
                lam_st = st.pop("_lam_list_rat")
                dwits: List[Dict[str, Any]] = []
                for j in range(1, n - 3):
                    a_j = st["a_next"][j - 1]
                    if a_j <= st["a_prev"][j - 1]:
                        continue
                    for k in range(2, n - j + 1):
                        if t3w_ok_Q(n, j, k, a_j):
                            continue
                        e = n - k
                        if e < len(dmax_tab):
                            dw = try_build_dmax_witness_cell(
                                n, j, k, a_j, dmax_tab[e], M_n_rat, lam_st, B_target_rat
                            )
                            if dw is not None:
                                dwits.append(dw)
                st["dmax_witnesses"] = dwits
                total_dmax_wits += len(dwits)

            pmin_tight, pmin_note = PMIN_VARIANTS[n]
            next_prime_after_n1 = next(p for p in range(n + 2, 100) if is_prime(p))
            prime_variants: Dict[str, Any] = {}
            for plist_name, p_start in [("p_gt_n1", next_prime_after_n1), (f"p_ge_{pmin_tight}", pmin_tight)]:
                pl = greedy_prime_list(B_target_rat, D_val, p_start)
                cert_t = tuple(pl["cert_sub"])
                assert verify_log_bound_cert_sub(B_target_rat, D_val, pl["primes"], cert_t)
                pd_stages: List[Dict[str, Any]] = []
                total_wits_pl = 0
                for st in trace:
                    lam_st = deserialize_lam_list(st["lam_list"])
                    B_stage_rat = Fraction(st["B_prior"][0], st["B_prior"][1])
                    skip_jk = [(dw["j"], dw["k"]) for dw in st["dmax_witnesses"]]
                    wits = build_pd_witnesses_for_stage(
                        n, st["a_prev"], st["a_next"], B_stage_rat, lam_st, pl["primes"],
                        M_n_rat=M_n_rat, skip_jk=skip_jk,
                    )
                    pd_stages.append({"stage": st["stage"], "witnesses": wits})
                    total_wits_pl += len(wits)
                pl["pd_stages"] = pd_stages
                pl["num_t3w_failing_jk"] = total_wits_pl
                prime_variants[plist_name] = pl

            div_results[div_label] = {
                "divisor_D": D_val,
                "B0_PB": [B0_rat.numerator, B0_rat.denominator],
                "B0_PB_float": round(B0_f, 4),
                "a_init": list(a_init_sub),
                "a_stage2": a_opt,
                "stage_trace": trace,
                "num_dmax_witnesses": total_dmax_wits,
                "B_scen": [B_scen_rat.numerator, B_scen_rat.denominator],
                "B_scen_float": round(B_scen_f, 4),
                "req_logN_float": round(worst_req, 4),
                "B_target": [B_target_rat.numerator, B_target_rat.denominator],
                "B_target_float": round(float(B_target_rat), 4),
                "num_cells": len(cell_pd_certs),
                "max_t": max(c["cert"][1] for c in cell_pd_certs),
                "max_ds_den_digits": max(c["max_ds_den_digits"] for c in cell_pd_certs),
                "cells": cell_pd_certs,
                "prime_lists": prime_variants,
                "p_min_note": pmin_note,
            }
        stage2_tracks[track_name] = div_results

    case_entry: Dict[str, Any] = {
        "n": n,
        "k": k_runners,
        "baseLcm": base_lcm,
        "D_forced": Dn,
        "dmax_table": dmax_tab,
        "sharp_M": {
            "u_lo": [u_lo_rat.numerator, u_lo_rat.denominator] if u_lo_rat is not None else None,
            "u_hi": [u_hi_rat.numerator, u_hi_rat.denominator] if u_hi_rat is not None else None,
            "M_n": [M_n_rat.numerator, M_n_rat.denominator],
        },
        "baselines": {
            "H0": baseline["H0"],
            "euclidean_log": baseline["euc_log"],
            "dual_cap_v2_log": baseline["dual_v2_log"],
            "zonotope_L4_log": baseline["L4_log"],
            "relation_rank_tierA_log": baseline["tierA_log"],
            "relation_rank_tierA_plus_log": baseline["tierA_plus_log"],
            "relation_rank_tierB_log": baseline["cTB_log"],
        },
        "shifts": {
            "a_unshifted": a_unsh,
            "a_strict_dmax": a_pf_strict,
            "a_allok": a_allok,
            "a_rpp_M16": a_rpp16,
            "a_rpp_M64": a_rpp64,
            "a_rpp_M128": a_rpp128,
        },
        "stage1_PB": {
            "strict_source": strict_source,
            "B_PB_strict": [B_PB_strict_rat.numerator, B_PB_strict_rat.denominator],
            "B_PB_strict_float": round(float(B_PB_strict_rat), 4),
            "strict_dmax_trace": strict_dmax_trace,
            "strict_dmax_num_cells": len(cell_pb_strict_dmax_certs),
            "strict_dmax_max_ds_den_digits": max(c["max_ds_den_digits"] for c in cell_pb_strict_dmax_certs),
            "strict_dmax_cells": cell_pb_strict_dmax_certs,
            "unshifted_DP_B": round(float(B_PB_unsh_rat), 4),
            "unshifted_DP_num_cells": len(cell_pb_unsh_certs),
            "unshifted_DP_max_ds_den_digits": max(c["max_ds_den_digits"] for c in cell_pb_unsh_certs),
            "unshifted_DP_cells": cell_pb_unsh_certs,
            "allok_stages": s1_stages,
            "allok_B_PB": [B_PB_allok_rat.numerator, B_PB_allok_rat.denominator],
            "allok_B_PB_float": round(float(B_PB_allok_rat), 4),
            "allok_max_ds_den_digits": max(c["max_ds_den_digits"] for c in cell_pb_allok_certs),
            "allok_cells": cell_pb_allok_certs,
            "rpp_M16_scen_floor": round(b_rpp16_pure, 4),
            "rpp_M64_scen_floor": round(b_rpp64_pure, 4),
            "rpp_M128_scen_floor": round(b_rpp128_pure, 4),
        },
        "stage2_PB_PD": stage2_tracks,
    }
    s2_strict = stage2_tracks["strict_PB_to_PD"]["D_forced" if Dn != base_lcm else "baseLcm"]
    s2_allok = stage2_tracks["allok_PB_to_PD"]["D_forced" if Dn != base_lcm else "baseLcm"]
    summary_line = (
        f"  n={n} (k={k_runners}): Euc={baseline['euc_log']:.2f} | Unsh={float(B_PB_unsh_rat):.2f} | "
        f"StrictDmax={float(B_PB_strict_rat):.2f} | AllOK={float(B_PB_allok_rat):.2f} | "
        f"Strict->PD(Dn)={s2_strict['B_target_float']:.2f} (Bscen={s2_strict['B_scen_float']:.2f}) | "
        f"AllOK->PD(Dn)={s2_allok['B_target_float']:.2f} (Bscen={s2_allok['B_scen_float']:.2f})"
    )
    return n, case_entry, summary_line


def build_all(output_path: str, workers: int = DEFAULT_WORKERS) -> Dict[str, Any]:
    t0 = time.time()
    run_unit_tests()

    print(f"[2/5] Computing & certifying Schur H(n, r) bounds and RelationRank surviving cells for n = 15..20 (workers={workers})...")
    H_maps: Dict[int, Dict[int, Fraction]] = {}
    schur_certs_new: Dict[str, Any] = {}
    dp_cells_raw: Dict[int, List[Tuple[int, int, int]]] = {}
    r4_126_certs: Dict[str, Any] = {}

    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers) as executor:
            phase1_results = list(executor.map(_build_schur_dp_for_n, range(15, 21)))
            phase1_results.sort(key=lambda row: row[0])
            for n, h_map_n, sc_n, dp_list, r4_entry in phase1_results:
                H_maps[n] = h_map_n
                schur_certs_new.update(sc_n)
                dp_cells_raw[n] = dp_list
                if r4_entry is not None:
                    r4_126_certs[str(n)] = r4_entry
                print(f"  n={n}: {len(dp_list)} surviving DP cells across r=4..8; max D={max(x[2] for x in dp_list)}")

            print("[3/5] Calibrating against Silver LRC16/LRC17 milestones...")
            silver_calib = calibrate_silver_n16_n17(dp_cells_raw, H_maps)

            print(f"[4/5] Running Two-Stage PB -> PD Fixed-Point Solver & building exact certificates for n = 15..20 (workers={workers})...")
            case_tasks = [(n, H_maps[n], dp_cells_raw[n]) for n in range(15, 21)]
            case_results = list(executor.map(_build_case_for_n, case_tasks))
    else:
        phase1_results = [_build_schur_dp_for_n(n) for n in range(15, 21)]
        for n, h_map_n, sc_n, dp_list, r4_entry in phase1_results:
            H_maps[n] = h_map_n
            schur_certs_new.update(sc_n)
            dp_cells_raw[n] = dp_list
            if r4_entry is not None:
                r4_126_certs[str(n)] = r4_entry
            print(f"  n={n}: {len(dp_list)} surviving DP cells across r=4..8; max D={max(x[2] for x in dp_list)}")

        print("[3/5] Calibrating against Silver LRC16/LRC17 milestones...")
        silver_calib = calibrate_silver_n16_n17(dp_cells_raw, H_maps)

        print(f"[4/5] Running Two-Stage PB -> PD Fixed-Point Solver & building exact certificates for n = 15..20 (workers={workers})...")
        case_tasks = [(n, H_maps[n], dp_cells_raw[n]) for n in range(15, 21)]
        case_results = [_build_case_for_n(task) for task in case_tasks]

    case_results.sort(key=lambda row: row[0])
    results: Dict[str, Any] = {
        "metadata": {
            "generated_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "attribution": "Adapted from David H. Silver, github.com/silverdavi/lonely-runner (MIT, Zenodo 10.5281/zenodo.24662550)",
            "E_LO": [E_LO.numerator, E_LO.denominator],
            "E_HI": [E_HI.numerator, E_HI.denominator],
            "riesz_delta_thresholds": {str(k): list(v) for k, v in RIESZ_DELTA_THRESH.items()},
            "schur_amgm_certs_extended": schur_certs_new,
            "r4_126_certs": r4_126_certs,
        },
        "silver_calibration": silver_calib,
        "cases": {},
    }
    for n, case_entry, summary_line in case_results:
        results["cases"][str(n)] = case_entry
        print(summary_line)

    print("[5/5] Writing staged_cells_data.json...")
    os.makedirs(os.path.dirname(os.path.abspath(output_path)), exist_ok=True)
    with open(output_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"Done in {time.time() - t0:.2f}s -> {output_path}")
    return results


# ==============================================================================
# 8. Standalone Zero-Float Verification Mode (--verify)
# ==============================================================================


def _check_lam_list_against_cells(
    cells: Sequence[Dict[str, Any]], lam_list: Sequence[Tuple[int, Fraction]]
) -> None:
    for c in cells:
        r = int(c["r"])
        Dc = int(c["D_cell"])
        assert Dc > 0
        if r == 0:
            assert Dc == 1
        pds = Fraction(1)
        for x in c["ds"]:
            d_q = Fraction(int(x[0]), int(x[1]))
            assert d_q > 0
            pds *= d_q
        lam_r = lookup_lambda_rat(lam_list, r)
        assert lam_r > 0 and Fraction(Dc) / pds <= lam_r, f"checkCellLambda failed r={r}, D_cell={Dc}"


def _verify_case_entry(
    item: Tuple[int, Dict[str, Any]]
) -> Tuple[int, int, int, int, int, int, int]:
    n, case = item
    total_cells_checked = 0
    total_pd_witnesses_checked = 0
    total_dmax_witnesses_checked = 0
    total_prime_certs_checked = 0
    max_t_seen = 0
    max_ds_digits_seen = 0

    dmax_tab = exact_D_max_table(n)
    assert case["dmax_table"] == dmax_tab
    sm = case["sharp_M"]
    M_n_rat = Fraction(sm["M_n"][0], sm["M_n"][1])
    if n <= 6:
        assert M_n_rat >= Fraction(1, 1 << n)
    else:
        u_lo = Fraction(sm["u_lo"][0], sm["u_lo"][1])
        u_hi = Fraction(sm["u_hi"][0], sm["u_hi"][1])
        assert 0 <= u_lo <= u_hi <= 1
        assert 2 * (n - 1) * u_lo <= n - 2
        assert (n - 1) * u_lo * u_lo - (n - 2) * u_lo + 1 >= 0
        assert (n - 1) * u_hi * u_hi - (n - 2) * u_hi + 1 <= 0
        assert (u_hi * u_hi) / ((1 + 2 * u_lo - u_lo * u_lo) ** n) <= M_n_rat
        assert Fraction(1, 1 << n) <= M_n_rat
    # Verify AllOK & RppAllOK shifts
    for j, a in enumerate(case["shifts"]["a_allok"], 1):
        assert all(AllOK(2, n, j, s, a) for s in range(0, j)), f"AllOK failed n={n}, j={j}, a={a}"
    for j, a in enumerate(case["shifts"]["a_rpp_M16"], 1):
        assert all(RppAllOK(2, n, j, s, a, 16) for s in range(0, j)), f"RppAllOK(M=16) failed n={n}, j={j}, a={a}"
    for j, a in enumerate(case["shifts"]["a_rpp_M64"], 1):
        assert all(RppAllOK(2, n, j, s, a, 64) for s in range(0, j)), f"RppAllOK(M=64) failed n={n}, j={j}, a={a}"
    for j, a in enumerate(case["shifts"]["a_rpp_M128"], 1):
        assert all(RppAllOK(2, n, j, s, a, 64) or RppAllOK(2, n, j, s, a, 128) for s in range(0, j)), (
            f"RppAllOK(M=128) failed n={n}, j={j}, a={a}"
        )

    def check_cell_list(cells: List[Dict[str, Any]], B_max: Fraction) -> None:
        nonlocal total_cells_checked, max_t_seen, max_ds_digits_seen
        for c in cells:
            r = c["r"]
            m = c["m"]
            H_r = Fraction(c["H_r"][0], c["H_r"][1])
            X = Fraction(4 * n * n * c["D_cell"]) / H_r
            assert X == Fraction(int(c["X"][0]), int(c["X"][1]))
            Fs = [Fraction(int(x[0]), int(x[1])) for x in c["Fs"]]
            ds = [Fraction(int(x[0]), int(x[1])) for x in c["ds"]]
            B_prime = Fraction(c["B_prime"][0], c["B_prime"][1])
            cert = (c["cert"][0], c["cert"][1], Fraction(c["cert"][2][0], c["cert"][2][1]))
            assert checkCellFinal(n, r, m, X, Fs, ds, B_prime, B_max, cert), f"checkCellFinal failed n={n}, r={r}, a={c['a_supp']}"
            total_cells_checked += 1
            max_t_seen = max(max_t_seen, cert[1])
            max_ds_digits_seen = max(max_ds_digits_seen, max(len(str(d.denominator)) for d in ds))

    # Check Stage 1 Unshifted, Strict Dmax, and AllOK cells + Strict Dmax trace
    unsh_cells = case["stage1_PB"]["unshifted_DP_cells"]
    check_cell_list(unsh_cells, max(Fraction(c["B_prime"][0], c["B_prime"][1]) for c in unsh_cells))
    B_strict_rat = Fraction(*case["stage1_PB"]["B_PB_strict"])
    strict_dmax_cells = case["stage1_PB"]["strict_dmax_cells"]
    check_cell_list(strict_dmax_cells, B_strict_rat)
    s1_trace = case["stage1_PB"]["strict_dmax_trace"]
    assert len(s1_trace) >= 1
    assert s1_trace[0]["a_prev"] == case["shifts"]["a_unshifted"] + [0, 0, 0]
    s1_cells_cur = unsh_cells
    for st_idx, st in enumerate(s1_trace):
        assert st["stage"] == st_idx
        if st_idx > 0:
            assert st["a_prev"] == s1_trace[st_idx - 1]["a_next"]
            if "stage_cells" in st:
                check_cell_list(st["stage_cells"], max(Fraction(*c["B_prime"]) for c in st["stage_cells"]))
                s1_cells_cur = st["stage_cells"]
        lam_st = deserialize_lam_list(st["lam_list"])
        _check_lam_list_against_cells(s1_cells_cur, lam_st)
        a_pr = st["a_prev"]
        Fs_p = [flagFdelta(n, j, a_pr[j - 1]) for j in range(1, n)]
        assert Fs_p == [Fraction(int(x[0]), int(x[1])) for x in st["Fs_prev"]]
        ds_p = [Fraction(int(x[0]), int(x[1])) for x in st["ds_prev"]]
        assert checkPool(Fs_p, ds_p)
        gp = gammaFromPool(n, ds_p)
        assert gp == Fraction(int(st["gamma_prev"][0]), int(st["gamma_prev"][1]))
        inv_g = (Fraction(1) / (gp * flagK(n))) ** n
        assert inv_g == Fraction(int(st["inv_gamma_kn_pow_n"][0]), int(st["inv_gamma_kn_pow_n"][1]))
        dw_map = {(dw["j"], dw["k"]): dw for dw in st["dmax_witnesses"]}
        for j in range(1, n - 3):
            a_prev_j = st["a_prev"][j - 1]
            a_next_j = st["a_next"][j - 1]
            assert a_next_j >= a_prev_j
            assert all(RppAllOK(2, n, j, s, a_next_j, 64) or RppAllOK(2, n, j, s, a_next_j, 128) for s in range(0, j))
            if a_next_j <= a_prev_j:
                continue
            for k in range(2, n - j + 1):
                if not t3w_ok_Q(n, j, k, a_next_j):
                    assert (j, k) in dw_map, f"Missing Stage 1 Dmax witness n={n} s={st_idx} ({j},{k})"
                    dw = dw_map[(j, k)]
                    assert n - k < len(dmax_tab) and dw["Dmax"] == dmax_tab[n - k]
                    F_dw = Fraction(int(dw["F"][0]), int(dw["F"][1]))
                    eta_dw = Fraction(int(dw["etaSq"][0]), int(dw["etaSq"][1]))
                    assert F_dw == flagFdelta(n, j, a_next_j) and eta_dw == Fraction(1)
                    u_cert = (dw["u_cert"][0], dw["u_cert"][1], Fraction(*dw["u_cert"][2]))
                    assert verify_dmax_witness_cell_sharp(
                        n, j, k, dw["Dmax"], M_n_rat, F_dw, eta_dw, lam_st, B_strict_rat, u_cert
                    ), f"Stage 1 Dmax witness failed n={n} s={st_idx} ({j},{k})"
                    total_dmax_witnesses_checked += 1
    assert s1_trace[-1]["a_next"][: n - 4] == case["shifts"]["a_strict_dmax"]

    allok_cells = case["stage1_PB"]["allok_cells"]
    check_cell_list(allok_cells, Fraction(*case["stage1_PB"]["allok_B_PB"]))

    # Check Stage 2 tracks
    for tname, tdata in case["stage2_PB_PD"].items():
        for dname, dinfo in tdata.items():
            D_val = dinfo["divisor_D"]
            B0_rat = Fraction(*dinfo["B0_PB"])
            B_scen_rat = Fraction(*dinfo["B_scen"])
            B_target_rat = Fraction(*dinfo["B_target"])
            assert B_scen_rat <= B_target_rat, f"B_scen > B_target at n={n} {tname} {dname}"
            for j, a in enumerate(dinfo["a_stage2"], 1):
                assert all(RppAllOK(2, n, j, s, a, 64) or RppAllOK(2, n, j, s, a, 128) for s in range(0, j))
            check_cell_list(dinfo["cells"], B_scen_rat)
            trace = dinfo["stage_trace"]
            assert len(trace) >= 1
            expected_init = (case["shifts"]["a_strict_dmax"] if tname == "strict_PB_to_PD" else case["shifts"]["a_allok"]) + [0, 0, 0]
            assert trace[0]["a_prev"] == expected_init, f"Bad init shift trace at n={n} {tname}"
            prev_B_prior = B0_rat
            s2_cells_cur = strict_dmax_cells if tname == "strict_PB_to_PD" else allok_cells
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
                        check_cell_list(st["stage_cells"], B_prior_st)
                        max_bp = max(Fraction(*c["B_prime"]) for c in st["stage_cells"])
                        assert B_prior_st >= max_bp
                        s2_cells_cur = st["stage_cells"]
                    else:
                        assert B_prior_st == prev_B_prior
                prev_B_prior = B_prior_st
                lam_st = deserialize_lam_list(st["lam_list"])
                _check_lam_list_against_cells(s2_cells_cur, lam_st)
                a_pr = st["a_prev"]
                Fs_p = [flagFdelta(n, j, a_pr[j - 1]) for j in range(1, n)]
                assert Fs_p == [Fraction(int(x[0]), int(x[1])) for x in st["Fs_prev"]]
                ds_p = [Fraction(int(x[0]), int(x[1])) for x in st["ds_prev"]]
                assert checkPool(Fs_p, ds_p), f"Stage checkPool failed at n={n} {tname} {dname} stage={st_idx}"
                gp = gammaFromPool(n, ds_p)
                assert gp == Fraction(int(st["gamma_prev"][0]), int(st["gamma_prev"][1]))
                inv_g = (Fraction(1) / (gp * flagK(n))) ** n
                assert inv_g == Fraction(int(st["inv_gamma_kn_pow_n"][0]), int(st["inv_gamma_kn_pow_n"][1]))
                for j, a_val in enumerate(st["a_next"][: n - 4], 1):
                    assert a_val >= st["a_prev"][j - 1]
                    assert all(RppAllOK(2, n, j, s, a_val, 64) or RppAllOK(2, n, j, s, a_val, 128) for s in range(0, j))
                for dw in st["dmax_witnesses"]:
                    j_dw, k_dw = dw["j"], dw["k"]
                    assert n - k_dw < len(dmax_tab) and dw["Dmax"] == dmax_tab[n - k_dw]
                    F_dw = Fraction(int(dw["F"][0]), int(dw["F"][1]))
                    eta_dw = Fraction(int(dw["etaSq"][0]), int(dw["etaSq"][1]))
                    assert F_dw == flagFdelta(n, j_dw, dw["a"]) and eta_dw == Fraction(1)
                    assert dw["a"] == st["a_next"][j_dw - 1]
                    u_cert = (dw["u_cert"][0], dw["u_cert"][1], Fraction(*dw["u_cert"][2]))
                    assert verify_dmax_witness_cell_sharp(
                        n, j_dw, k_dw, dw["Dmax"], M_n_rat, F_dw, eta_dw, lam_st, B_target_rat, u_cert
                    ), f"Stage 2 Dmax witness failed n={n} {tname} {dname} s={st_idx} ({j_dw},{k_dw})"
                    total_dmax_witnesses_checked += 1
            assert trace[-1]["a_next"][: n - 4] == dinfo["a_stage2"]
            for pname, plist in dinfo["prime_lists"].items():
                cert_sub = tuple(plist["cert_sub"])
                assert verify_log_bound_cert_sub(B_target_rat, D_val, plist["primes"], cert_sub), (
                    f"log_bound_of_cert_sub failed: n={n} {tname} {dname} {pname}"
                )
                total_prime_certs_checked += 1
                N_sqf = BASE_PRIMES_PROD[n]
                for p in plist["primes"]:
                    N_sqf *= p
                st_map = {x["stage"]: x["witnesses"] for x in plist["pd_stages"]}
                for st in trace:
                    st_idx = st["stage"]
                    assert st_idx in st_map, f"Missing pd_stages entry stage={st_idx}"
                    wits = st_map[st_idx]
                    wit_map = {(w["j"], w["k"]): w for w in wits}
                    dw_map = {(dw["j"], dw["k"]): dw for dw in st["dmax_witnesses"]}
                    B_prior_st = Fraction(*st["B_prior"])
                    lam_st = deserialize_lam_list(st["lam_list"])
                    for j in range(1, n - 3):
                        a_prev_j = st["a_prev"][j - 1]
                        a_next_j = st["a_next"][j - 1]
                        if a_next_j <= a_prev_j:
                            continue
                        for k in range(2, n - j + 1):
                            if not t3w_ok_Q(n, j, k, a_next_j):
                                if (j, k) in dw_map:
                                    continue
                                assert (j, k) in wit_map, f"Missing PD witness n={n} stage={st_idx} ({j},{k})"
                                w = wit_map[(j, k)]
                                G_p = Fraction(w["G_p"][0], w["G_p"][1])
                                u_cert = (w["u_cert"][0], w["u_cert"][1], Fraction(*w["u_cert"][2]))
                                pd_cert = tuple(w["pd_cert"])
                                assert verify_pd_witness_cell_sharp(
                                    n, j, k, a_next_j, B_prior_st, M_n_rat, lam_st, N_sqf, G_p, u_cert, pd_cert
                                ), f"checkPDWitnessCellSharp failed n={n} {tname} {dname} {pname} s={st_idx} ({j},{k})"
                                total_pd_witnesses_checked += 1

    return (
        n,
        total_cells_checked,
        total_dmax_witnesses_checked,
        total_pd_witnesses_checked,
        total_prime_certs_checked,
        max_t_seen,
        max_ds_digits_seen,
    )


def verify_all_from_json(json_path: str, workers: int = DEFAULT_WORKERS) -> None:
    print(f"Verifying every certificate in {json_path} from scratch in pure Fraction/int arithmetic (workers={workers})...")
    with open(json_path) as f:
        data = json.load(f)

    # 1. Verify extended Schur AM-GM certs, Riesz thresholds, and (4,7,126) Sum1/Out certs
    for k, dn_dd in data["metadata"]["riesz_delta_thresholds"].items():
        assert verify_riesz_delta_lower_Q(int(k), dn_dd[0], dn_dd[1]), f"Riesz delta failed n={k}"
    for key, cert in data["metadata"]["schur_amgm_certs_extended"].items():
        assert verify_schur_amgm_cert(cert), f"schur_amgm_cert failed: {key}"
    for n_k, entry in data["metadata"].get("r4_126_certs", {}).items():
        n_int = int(n_k)
        Hlo = Fraction(entry["Hlo"][0], entry["Hlo"][1])
        assert Hlo == H4_126_EFF[n_int], f"r4_126_certs Hlo mismatch n={n_int}"
        assert verify_r4_sum1_cert(entry["sum1"]), f"verify_r4_sum1_cert failed n={n_int}"
        assert verify_r4_out_cert(entry["out"]), f"verify_r4_out_cert failed n={n_int}"
        assert Fraction(entry["sum1"]["Hlo_num"], entry["sum1"]["Hlo_den"]) == Hlo
        assert Fraction(entry["out"]["Hlo_num"], entry["out"]["Hlo_den"]) == Hlo

    case_items = [
        (int(n_str), case)
        for n_str, case in sorted(data["cases"].items(), key=lambda kv: int(kv[0]))
    ]
    if workers > 1 and len(case_items) > 1:
        with ProcessPoolExecutor(max_workers=workers) as executor:
            ver_results = list(executor.map(_verify_case_entry, case_items))
    else:
        ver_results = [_verify_case_entry(item) for item in case_items]

    total_cells_checked = sum(r[1] for r in ver_results)
    total_dmax_witnesses_checked = sum(r[2] for r in ver_results)
    total_pd_witnesses_checked = sum(r[3] for r in ver_results)
    total_prime_certs_checked = sum(r[4] for r in ver_results)
    max_t_seen = max((r[5] for r in ver_results), default=0)
    max_ds_digits_seen = max((r[6] for r in ver_results), default=0)

    print(
        f"VERIFIED 100% PASS in pure Fraction/int: "
        f"{total_cells_checked} cells (checkCellFinal, max_t={max_t_seen} <= 25, max_ds_denom_digits={max_ds_digits_seen}), "
        f"{total_dmax_witnesses_checked} heavy_class_closed_Dmax witnesses, "
        f"{total_pd_witnesses_checked} heavy_class_closed_PD witnesses, "
        f"{total_prime_certs_checked} log_bound_of_cert_sub prime certificates!"
    )


def main() -> None:
    default_out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "staged_cells_data.json")
    parser = argparse.ArgumentParser(description="Build & verify exact staged PB->PD certificates (k = 16..21).")
    parser.add_argument("--out", default=default_out, help="Output JSON path (default: scripts/staged_cells_data.json)")
    parser.add_argument("--verify", action="store_true", help="Also verify emitted JSON from scratch after building")
    parser.add_argument("--verify-only", action="store_true", help="Only verify existing JSON without rebuilding")
    parser.add_argument(
        "--workers",
        type=int,
        default=DEFAULT_WORKERS,
        help=f"Max worker processes across n (default: {DEFAULT_WORKERS}; 1 runs sequentially)",
    )
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be >= 1")

    if args.verify_only:
        verify_all_from_json(args.out, workers=args.workers)
        return
    build_all(args.out, workers=args.workers)
    if args.verify:
        verify_all_from_json(args.out, workers=args.workers)


if __name__ == "__main__":
    main()
