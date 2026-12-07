#!/usr/bin/env python3
"""
Exact Rational Single/Multi-Rank Cell-Table, KZ Prefix-Pooling, D_max, and Two-Stage PB -> PD Optimizer (k = 7..15)
=================================================================================================================

Upgraded lower-`k` (`n = 6..14`, `k = 7..15`) staged cell pipeline combining:
  * Workstream 2.2 + 2.3 + Silver #1:
    - Exact `dmaxTable` (`GcdShiftGen.dmaxTable n`) for `n = 6..14`
    - Exact rational `checkDmaxWitnessH0FreeSharp` generator & verifier (sharp `C^c` `M_n` + AM-GM fallback)
    - Prime-Free Stage 1 (`strict_PB_Dmax`): advancing from `[0..0]` and `B0` via `t3w_ok_Q` + `D_max`
      with iterative `B_s` updating
    - Track A (`Strict -> PD`, `S <= 12`) & Track B (`AllOK -> PD`, `S <= 6`) with iterative `B_s` updating
      (recording intermediate `stage_cells` when `B_s` drops >= 0.25 nats) + `D_max` prime-free closure
      whenever `(n - k) < len(dmaxTable n)` and `checkDmaxWitnessH0FreeSharp` passes (`< B_target`)
  * Workstream 2.4 (Multi-Rank `RelationRank` for `n = 11..14`, `k = 12..15`):
    - `n = 6..10`: `r = 0` (`SectionBoundHolds_of_projected_covol_r0`)
    - `n = 11, 12`: `r = 0` on Stage 1 / `strict_PB_Dmax` / Track A; multi-rank `r = 2..7` (`n = 11`) /
      `r = 2..8` (`n = 12`) on Track B (where `r >= 2` beats `r = 0` by ~0.41-0.44 nats)
    - `n = 13, 14`: multi-rank `r = 3..8` (`n = 13`) / `r = 3..9` (`n = 14`) across ALL tracks
      (beating `r = 0` by ~0.8-4.6 nats)
    - Certified `rieszDelta_{11..14}_ge` and `schur_amgm_cert` `H(n, r)` bounds; every multi-rank shift
      index `je` verified strictly in `1 .. n - 2` (`BudgetTablesLow` `s = 0` range)

Attribution:
    Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
    (Zenodo: 10.5281/zenodo.24662550), specifically `ProductionNumerics.lean`, `StagedBounds.lean`,
    `RppBound.lean`, and `Master.lean`, calibrated against this repository's `ZonotopeAssembly`,
    `RelationRankSchur`, `RelationRankLow`, `GcdShiftGen`, `ProductBound`, `ProductBoundExt`,
    `ProductBoundExtHigh`, `FlagGeometry`, `WeightedRounding`, `BudgetTablesExt`, `BudgetTablesLow`,
    `TorusRppClosure`, `StagedClosure`, and `StagedCells` Lean 4 modules.

Usage:
    python3 scripts/build_staged_cells_low.py --verify
    python3 scripts/build_staged_cells_low.py --verify-only
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import datetime
import itertools
import json
import math
import os
import time
from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Tuple

DEFAULT_WORKERS = min(4, max(1, (os.cpu_count() or 4) // 2))

# ==============================================================================
# 1. Exact Rational Replicas of Lean 4 Definitions
# ==============================================================================

E_LO = Fraction(2718281828, 10**9)        # StagedClosure.lean RatLogCert lower bound on e
E_HI = Fraction(13591409143, 5000000000)  # ProductionNumerics upper bound on e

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
    """1-indexed increment flagB(n, j) - flagB(n, j - 1) matching StagedClosure.flagC."""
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


def flagCDual_0idx(n: int, r: int) -> Fraction:
    """0-indexed DualCap + 2D HKZ Voronoi weight matching ZonotopeL4.flagCDual (0 <= r < n - 1)."""
    if r == n - 2:
        return Fraction(1, 3)
    if r == n - 3:
        return flagB(n, n - 1) - Fraction(1, 3) - flagB(n, n - 3)
    return flagB(n, r + 1) - flagB(n, r)


def flagKDual(n: int) -> Fraction:
    acc = Fraction(1)
    for r in range(n - 1):
        acc *= flagCDual_0idx(n, r)
    return acc


def checkPool(Fs: Sequence[Fraction], ds: Sequence[Fraction]) -> bool:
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
    acc = Fraction(1)
    for idx, d in enumerate(ds):
        acc *= d / flagC(n, idx + 1)
    return acc


def cellPhi(n: int, r: int, X: Fraction, ds: Sequence[Fraction]) -> Fraction:
    return X * flagTau(n, r) / gammaFromPool(n, ds)


def cellRatio(n: int, r: int, X: Fraction, ds: Sequence[Fraction]) -> Fraction:
    return cellPhi(n, r, X, ds) / (4 * n * n * flagK(n))


def checkRatLogCert(
    n: int, ratio: Fraction, B: Fraction, cert: Tuple[int, int, Fraction]
) -> bool:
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
    return (
        len(Fs) == m
        and len(ds) == m
        and checkPool(Fs, ds)
        and B_prime <= B
        and checkRatLogCert(n, cellRatio(n, r, X, ds), B_prime, cert)
    )


def AllOK(rho_min: int, n: int, j: int, s: int, a: int) -> bool:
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
    return 1 + 2 * t - t * t


def rppGQ(n: int, k: int, t: Fraction) -> Fraction:
    tt2 = 2 * k * t * t
    return tt2 / (tt2 + (n - k) * speedWeightQ(t))


def phiUpQ(n: int, j: int, k: int, rho: int, M: int = 16) -> Fraction:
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
    return min(Fraction(2 * k * min(rho, j)), phiUpQ(n, j, k, rho, M))


def RppAllOK(rho_min: int, n: int, j: int, s: int, a: int, M: int = 16) -> bool:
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
    lhs = (E_HI.numerator ** m) * (d ** k)
    rhs = N * (E_HI.denominator ** m) * ((c + d) ** k)
    return lhs < rhs


def sharp_M_bracket(n: int) -> Tuple[Optional[Fraction], Optional[Fraction], Fraction]:
    """Certified rational bracket (u_lo, u_hi, M_n) for FlagGeometry.speedSq_div_speedWeight_pow_le_*."""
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
    m_raw = max(Fraction(1, 1 << n), (u_hi * u_hi) / (q_lo**n))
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
        am = (lam**n) / (Fraction(1 << (n - 1)) * Fraction(e**n))
        if is_sharp:
            sh = (lam**n) * (Mn ** (e - 1)) / (Fraction(1 << k) * Fraction(e**k))
            return min(sh, am)
        return am
    am = (lam**n) * Fraction(1 << r) / Fraction(e**n)
    if is_sharp:
        a = min(r, e)
        sh = (lam**n) * Fraction(1 << (e + r - a)) * (Mn ** (e - a)) / Fraction(e**k)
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
    Pure Fraction/int cell-coupled verifier for StagedCellsLow.checkPDWitnessCellSharp:
      (1) 1 <= j, 2 <= k < n, G_p > 0, Mn > 0, 2 * Mn <= 1, th2 := 2^j * (F/j)^j, gp2_th2 < 1
      (2) is_sharp := (gp2_th2 < 1/n), prefPowN := maxCellPrefPowN n k Mn is_sharp lam_list
      (3) checkRatLogCert 1 (prefPowN * inner^k) B0 u_cert == True
      (4) B0 < log(N_sqf) + (k - 1)*log(G_p) via E_HI integer inequality.
    """
    if not (1 <= j and 2 <= k < n and G_p > 0 and Mn > 0 and 2 * Mn <= 1 and N_sqf > 0 and lam_list):
        return False
    F_j = flagFdelta(n, j, a)
    if F_j <= 0:
        return False
    th2 = (Fraction(2) ** j) * ((F_j / j) ** j)
    gp2_th2 = G_p * G_p * th2
    if gp2_th2 >= 1:
        return False
    is_sharp = gp2_th2 < Fraction(1, n)
    inner = (Fraction(n - k) * gp2_th2) / (Fraction(k) * (1 - gp2_th2))
    pref_pow_n = max_cell_pref_pow_n_rat(n, k, Mn, is_sharp, lam_list)
    if inner <= 0 or pref_pow_n <= 0:
        return False
    X_u = pref_pow_n * (inner**k)
    if not checkRatLogCert(1, X_u, B0, u_cert):
        return False
    m_pd, k_pd, c_pd, d_pd = pd_cert
    if d_pd <= 0 or c_pd < 0 or k_pd < 0 or m_pd < 0:
        return False
    if B0 + Fraction(k_pd * c_pd, d_pd) > m_pd:
        return False
    rhs_val = Fraction(N_sqf) * (G_p ** (k - 1)) * (E_HI.denominator**m_pd) * ((c_pd + d_pd) ** k_pd)
    lhs_val = Fraction(E_HI.numerator**m_pd) * (d_pd**k_pd)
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
    Xu = pref_pow_n * (inner**k)
    return checkRatLogCert(1, Xu, B_tgt, u_cert)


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
    th2 = (2.0**j) * ((F / j) ** j)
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
    return_b_prime: bool = False,
) -> Any:
    """Construct and verify an exact cell-coupled DmaxWitness closing (j, k, a) against < B_tgt_rat."""
    F = flagFdelta(n, j, a)
    etaSq = Fraction(1)
    th2 = (Fraction(2) ** j) * ((F / j) ** j) / etaSq
    d2th2 = Fraction(Dmax * Dmax) * th2
    if d2th2 >= 1:
        return (None, None) if return_b_prime else None
    is_sharp = d2th2 < Fraction(1, n)
    inner = (Fraction(n - k) * d2th2) / (Fraction(k) * (1 - d2th2))
    prefPowN = max_cell_pref_pow_n_rat(n, k, Mn_rat, is_sharp, lam_list)
    if inner <= 0 or prefPowN <= 0:
        return (None, None) if return_b_prime else None
    Xu = prefPowN * (inner**k)
    if 0.5 * log_frac(Xu) >= float(B_tgt_rat):
        return (None, None) if return_b_prime else None
    B_prime, u_cert = build_rat_log_cert(1, Xu, max_t=22, max_den_r=2048)
    if B_prime > B_tgt_rat:
        return (None, None) if return_b_prime else None
    assert verify_dmax_witness_cell_sharp(
        n, j, k, Dmax, Mn_rat, F, etaSq, lam_list, B_tgt_rat, u_cert
    )
    wit = {
        "j": j,
        "k": k,
        "a": a,
        "Dmax": Dmax,
        "F": [str(F.numerator), str(F.denominator)],
        "etaSq": [str(etaSq.numerator), str(etaSq.denominator)],
        "u_cert": [u_cert[0], u_cert[1], [u_cert[2].numerator, u_cert[2].denominator]],
    }
    return (wit, B_prime) if return_b_prime else wit


# ==============================================================================
# 2. Exact PAV + Stern-Brocot Compact Rounding + Certificate Builders
# ==============================================================================


def simplest_in_interval(lo: Fraction, hi: Fraction) -> Fraction:
    assert Fraction(0) <= lo <= hi, f"Invalid interval [{lo}, {hi}]"
    if lo == hi:
        return lo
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
    ds_exact = pav_exact(Fs)
    m = len(ds_exact)
    ds_q: List[Fraction] = []
    for i in range(m):
        hi = ds_exact[i]
        low_43 = (Fraction(4, 3) * ds_q[i - 1]) if i > 0 else Fraction(0)
        lo = max(low_43, hi * (1 - eps))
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
    return math.log(q.numerator) - math.log(q.denominator)


def build_rat_log_cert(
    n: int, ratio: Fraction, max_t: int = 20, max_den_r: int = 512
) -> Tuple[Fraction, Tuple[int, int, Fraction]]:
    val = ratio**n
    log_val = n * log_frac(ratio)
    m = max(0, int(math.floor(log_val)))
    e_lo_m = E_LO**m
    while m > 0 and val < e_lo_m:
        m -= 1
        e_lo_m = E_LO**m
    while val >= e_lo_m * E_LO:
        m += 1
        e_lo_m = E_LO**m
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
    N = D_val
    for p in primes:
        N *= p
    log_N = math.log(D_val) + sum(math.log(p) for p in primes)
    margin = log_N - float(B_rat)
    assert margin > 0, f"Threshold not cleared: log_N={log_N:.6f} <= B={float(B_rat):.6f}"

    m = math.ceil(float(B_rat))
    if Fraction(m) == B_rat:
        cert = (m, 0, 0, 1, N)
        assert verify_log_bound_cert_sub(B_rat, D_val, primes, cert)
        return cert

    m_minus_B = Fraction(m) - B_rat
    for k in [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096]:
        target_cd = m_minus_B / k
        for den in [100, 1000, 10000, target_cd.denominator]:
            c = (target_cd.numerator * den) // target_cd.denominator
            if c == 0 and target_cd > 0:
                continue
            cert = (m, k, c, den, N)
            if verify_log_bound_cert_sub(B_rat, D_val, primes, cert):
                return cert
    raise RuntimeError(f"Could not construct log_bound_of_cert_sub for margin={margin:.6f}")


# ==============================================================================
# 3. Exact Riesz Delta, Schur H(n, r), RelationRank DP, & D_max Tables
# ==============================================================================

DMAX_TABLE: Dict[int, List[int]] = {
    6: [1, 1, 4, 72],
    7: [1, 1, 2, 18],
    8: [1, 1, 2, 12, 384],
    9: [1, 1, 2, 12, 192],
    10: [1, 1, 2, 12, 144, 7200],
    11: [1, 1, 2, 6, 48, 1200],
    12: [1, 1, 2, 6, 48, 960],
    13: [1, 1, 2, 6, 48, 720],
    14: [1, 1, 2, 6, 48, 480],
}

RIESZ_DELTA_LOW: Dict[int, Tuple[int, int]] = {
    11: (1464, 1000),
    12: (2230, 1000),
    13: (3097, 1000),  # RelationRankLow.rieszDelta_thirteen_ge
    14: (4066, 1000),  # RelationRankLow.rieszDelta_fourteen_ge
}

MR_RANK_RANGE: Dict[int, Tuple[int, int]] = {
    11: (2, 7),
    12: (2, 8),
    13: (3, 8),
    14: (3, 9),
}


def verify_riesz_delta_lower_Q(n: int, d_num: int, d_den: int) -> bool:
    """Pure Fraction check that rieszDelta(n) > d_num / d_den."""
    pi_lo = Fraction(31415926535, 10**10)
    x_lo = (2 * pi_lo) / (n + 1)
    assert 0 < x_lo < 1
    cos_up = 1 - (x_lo**2) / 2 + (x_lo**4) / 24
    delta_lo = Fraction(1) / (1 - cos_up) - Fraction(n + 1, 2)
    return delta_lo > Fraction(d_num, d_den)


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
    if B**m > Bm:
        return False
    rhs = (Fraction(M, Mw0) ** Mw0) * (Fraction(n) ** (K * r)) * (Fraction(M) ** m)
    return (H * Bm) ** M <= rhs


def solve_schur_amgm_cert(n: int, r: int) -> Tuple[Fraction, Dict[str, Any]]:
    """Find sharpest verified schur_amgm_cert rational lower bound H(n, r)."""
    best_H = Fraction(-1)
    best_cert: Optional[Dict[str, Any]] = None
    m = n - 1 - r
    for K in range(6, 44):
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
            Bm = Fraction(int(math.ceil(float(B**m) * 1000000)), 1000000)
            while B**m > Bm:
                Bm += Fraction(1, 1000000)
            rhs = (Fraction(M, Mw0) ** Mw0) * (Fraction(n) ** (K * r)) * (Fraction(M) ** m)
            H_max_f = ((float(M / Mw0) ** (Mw0 / M)) * (n ** (K * r / M)) * (M ** (m / M))) / float(Bm)
            H = Fraction(int(math.floor(H_max_f * 100)), 100)
            while (H * Bm) ** M > rhs:
                H -= Fraction(1, 100)
            if H > best_H:
                cert = {
                    "n": n,
                    "r": r,
                    "K": K,
                    "Hnum": H.numerator,
                    "Hden": H.denominator,
                    "Lnum": L.numerator,
                    "Lden": L.denominator,
                    "Unum": U.numerator,
                    "Uden": U.denominator,
                    "qLnum": qL.numerator,
                    "qLden": qL.denominator,
                    "Bnum": B.numerator,
                    "Bden": B.denominator,
                    "Bmnum": Bm.numerator,
                    "Bmden": Bm.denominator,
                }
                if verify_schur_amgm_cert(cert):
                    best_H = H
                    best_cert = cert
    assert best_cert is not None, f"Failed schur_amgm_cert for n={n}, r={r}"
    return best_H, best_cert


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
    R = len(seq)
    scale58 = 5 * (1 << (DP_SHIFT - 3))
    scale74 = 7 * (1 << (DP_SHIFT - 2))
    if R == 3:
        return lfPasses(scale58, scale74, d_num, d_den)
    if seq[3] <= 9:
        return False
    nOdd = buildNOdd(seq, a_lim)
    gSet = {
        j
        for j in range(4, a_lim - 3 + 1, 2)
        if lfLeDlo(*aCoeff333(seq, a_lim, j), wScaledA(j), wScaledB(j), d_num, d_den)
    }
    tbl: Dict[int, Tuple[int, int]] = {}
    for s in range(3, a_lim + 1, 2):
        kw = countLe(seq, s)
        if kw == 0:
            tbl[s] = (0, 0)
        else:
            nonG = (
                sum(nOdd.get(s - j, 0) for j in range(4, s - 3 + 1, 2) if j not in gSet)
                if s >= 7
                else 0
            )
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
            ba = max((a for s, (a, _) in tbl.items() if s >= sk), default=0)
            bb = max((b for s, (_, b) in tbl.items() if s >= sk), default=0)
            totA += numNew * ba
            totB += numNew * bb
    return lfPasses(totA, totB, d_num, d_den)


def checkSeqGen(
    a_lim: int, seq: Sequence[int], Dlim_r: Dict[int, int], d_num: int, d_den: int
) -> bool:
    s1 = seq[0]
    nOdd = buildNOdd(seq, a_lim)
    for W0 in range(s1, a_lim + 1, 2):
        gSet = {
            j
            for j in range(4, a_lim - s1 + 1, 2)
            if lfLeDlo(*aCoeffGen(seq, a_lim, j), wScaledA(j), wScaledB(j), d_num, d_den)
        }
        tbl: Dict[int, Tuple[int, int]] = {}
        for s in range(3, a_lim + 1, 2):
            kw = countLe(seq, s)
            if kw == 0:
                tbl[s] = (0, 0)
            else:
                nonG = (
                    sum(nOdd.get(s - j, 0) for j in range(4, s - s1 + 1, 2) if j not in gSet)
                    if s >= s1 + 4
                    else 0
                )
                mk = min(1 + nonG, 1 << (kw - 1))
                tbl[s] = (mk * wScaledA(s), mk * wScaledB(s))
        vLo = [
            (
                max((a for s, (a, _) in tbl.items() if s >= sk), default=0),
                max((b for s, (_, b) in tbl.items() if s >= sk), default=0),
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
            ha = max((a for s, (a, _) in tbl.items() if s >= forcedS), default=0)
            hb = max((b for s, (_, b) in tbl.items() if s >= forcedS), default=0)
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
    """Maximum surviving product not pruned by RelationRank checkSeq333/checkSeqGen."""
    dn, dd = RIESZ_DELTA_LOW[n]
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


def effective_j_for_cell(n: int, r: int, a_supp: int, j: int) -> int:
    """Index j_eff in Fs_stage for (r, a_supp) support shift in flag matrix."""
    return j if (a_supp <= r + 2 or j < n + 2 - a_supp) else j + 1


# ==============================================================================
# 4. Exact Lower-k Constants, Divisors, Baselines, and Prime Lists (n = 6..14)
# ==============================================================================

H0_LOW: Dict[int, int] = {
    6: 101,
    7: 157,
    8: 228,
    9: 316,
    10: 416,
    11: 530,
    12: 659,
    13: 802,
    14: 961,
}

BASE_LCM_LOW: Dict[int, int] = {
    6: 420,
    7: 840,
    8: 2520,
    9: 2520,
    10: 27720,
    11: 27720,
    12: 360360,
    13: 360360,
    14: 360360,
}

BASE_PRIMES_LOW: Dict[int, List[int]] = {
    6: [2, 3, 5, 7],
    7: [2, 3, 5, 7],
    8: [2, 3, 5, 7],
    9: [2, 3, 5, 7],
    10: [2, 3, 5, 7, 11],
    11: [2, 3, 5, 7, 11],
    12: [2, 3, 5, 7, 11, 13],
    13: [2, 3, 5, 7, 11, 13],
    14: [2, 3, 5, 7, 11, 13],
}

BASE_PRIMES_PROD: Dict[int, int] = {
    6: 210,
    7: 210,
    8: 210,
    9: 210,
    10: 2310,
    11: 2310,
    12: 30030,
    13: 30030,
    14: 30030,
}

CRR2_14 = Fraction(404469, 10**31)

BASELINE_INFO: Dict[int, Dict[str, str]] = {
    6: {"lean_name": "ellipsoid_speed_product_bound_dual_v2_six", "kind": "DualCap+V2"},
    7: {"lean_name": "ellipsoid_speed_product_bound_dual_v2_seven", "kind": "DualCap+V2"},
    8: {"lean_name": "ellipsoid_speed_product_bound_dual_v2_eight", "kind": "DualCap+V2"},
    9: {"lean_name": "ellipsoid_speed_product_bound_dual_v2_nine", "kind": "DualCap+V2"},
    10: {"lean_name": "ellipsoid_speed_product_bound_dual_v2_ten", "kind": "DualCap+V2"},
    11: {"lean_name": "ellipsoid_speed_product_bound_dual_v2_eleven", "kind": "DualCap+V2"},
    12: {"lean_name": "ellipsoid_speed_product_bound_dual_v2_twelve", "kind": "DualCap+V2"},
    13: {"lean_name": "ellipsoid_speed_product_bound_dual_v2_thirteen", "kind": "DualCap+V2"},
    14: {"lean_name": "relation_rank_schur_bound_fourteen", "kind": "Tier A+ (cRR2_14)"},
}

PMIN_VARIANTS: Dict[int, List[Tuple[str, int, str]]] = {
    6: [
        ("B11", 11, "greedy p > n+1 (k=7)"),
        ("B43", 43, "Idea-B tight cutoff p >= 43 (p > 6*7, drops 41 from primesSix)"),
    ],
    7: [
        ("B11", 11, "greedy p > n+1 (k=8)"),
        ("B47", 47, "primesSeven floor p >= 47 (CoverChecker [2,2,2])"),
        ("B59", 59, "composite tight cutoff p > 7*8 (p >= 59)"),
    ],
    8: [
        ("B11", 11, "greedy p > n+1 (k=9)"),
        ("B53", 53, "primesEightUniform floor p >= 53 (FastSieve [3,3])"),
        ("B73", 73, "composite tight cutoff p > 8*9 (p >= 73)"),
    ],
    9: [
        ("B11", 11, "greedy p > n+1 (k=10)"),
        ("B97", 97, "composite tight cutoff p > 9*10 (p >= 97)"),
        ("B137", 137, "primesNineFast tail floor p >= 137 ([5,2])"),
    ],
    10: [
        ("B13", 13, "greedy p > n+1 (k=11)"),
        ("B113", 113, "Idea-B tight cutoff p > 110 (linPatterns_eleven_of_gt)"),
    ],
    11: [
        ("B13", 13, "greedy p > n+1 (k=12)"),
        ("B47", 47, "primesElevenTrust [2,2,3] floor p >= 47"),
        ("B137", 137, "composite tight cutoff p > 11*12 (p >= 137)"),
    ],
    12: [
        ("B17", 17, "greedy p > n+1 (k=13)"),
        ("B157", 157, "Idea-B tight cutoff p > 156 (p >= 157)"),
        ("B167", 167, "primesTwelveTrust O4 floor p >= 167"),
    ],
    13: [
        ("B17", 17, "greedy p > n+1 (k=14)"),
        ("B191", 191, "composite tight cutoff p > 13*14 (p >= 191)"),
    ],
    14: [
        ("B17", 17, "greedy p > n+1 (k=15)"),
        ("B211", 211, "composite tight cutoff p > 14*15 (p >= 211)"),
    ],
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
    tag: str, B_rat: Fraction, D_val: int, p_min: int, role: str
) -> Dict[str, Any]:
    target_f = float(B_rat)
    log_D = math.log(D_val)
    acc_log = log_D
    chosen: List[int] = []
    for p in primes_ge(p_min, 2000):
        chosen.append(p)
        acc_log += math.log(p)
        if acc_log - target_f > 5e-4:
            break
    cand = list(chosen)
    for i in range(len(cand) - 2, -1, -1):
        rem = cand[:i] + cand[i + 1 :]
        if log_D + sum(math.log(q) for q in rem) > target_f + 1e-3:
            cand = rem
            break
    cert = build_log_bound_cert_sub(B_rat, D_val, cand)
    log_N = log_D + sum(math.log(q) for q in cand)
    N_mod = D_val
    for q in cand:
        N_mod *= q
    return {
        "tag": tag,
        "p_min": p_min,
        "role": role,
        "count": len(cand),
        "p_max": cand[-1],
        "primes": cand,
        "N_modulus": str(N_mod),
        "log_N": round(log_N, 6),
        "margin": round(log_N - target_f, 6),
        "cert_sub": [cert[0], cert[1], cert[2], cert[3], str(cert[4])],
    }


# ==============================================================================
# 5. Cell Evaluation (r = 0 & Multi-Rank), Shift Extraction, Optimizer & Witnesses
# ==============================================================================


def max_s0_shifts_r0(mode: str, n: int, M: int = 16, a_max: int = 24) -> List[int]:
    """
    Maximal s = 0 shifts [a_1 .. a_{n-2}, 0] from BudgetTablesLow (a_j <= 24, a_{n-1} = 0)
    satisfying AllOK(2, n, j, 0, a_j) ('allok') or RppAllOK(2, n, j, 0, a_j, M) ('rpp').
    """
    res: List[int] = []
    for j in range(1, n - 1):
        best = -1
        for a in range(a_max + 1):
            ok = AllOK(2, n, j, 0, a) if mode == "allok" else RppAllOK(2, n, j, 0, a, M)
            if ok:
                best = a
            else:
                break
        assert best >= 0, f"No valid s=0 shift for mode={mode}, n={n}, j={j}"
        res.append(best)
    res.append(0)
    return res


def build_mr_cells_spec(n: int, H_map: Dict[int, Fraction]) -> List[Tuple[int, int, int, Fraction]]:
    """
    Build exact multi-rank DP cell specs (r, a_supp, D_cell, H_r) for n = 11..14.
    Verifies every shift index je <= n - 2 (strictly inside BudgetTablesLow s = 0 shifts).
    """
    r_min, r_max = MR_RANK_RANGE[n]
    specs: List[Tuple[int, int, int, Fraction]] = []
    for r in range(r_min, r_max):
        Hr = H_map[r]
        for a_supp in range(r + 1, n + 1):
            mp, _ = max_surviving_prod_dp(n, r, a_supp)
            if mp > 0:
                specs.append((r, a_supp, min(mp, gFull(r, a_supp)), Hr))
    Hr_top = H_map[r_max]
    for a_supp in range(r_max + 1, n + 1):
        specs.append((r_max, a_supp, gFull(r_max, a_supp), Hr_top))

    for r, a_supp, _, _ in specs:
        m = n - 1 - r
        for j in range(1, m + 1):
            je = effective_j_for_cell(n, r, a_supp, j)
            assert 1 <= je <= n - 2, f"Invalid je={je} for n={n}, r={r}, a={a_supp}, j={j}"
    return specs


def evaluate_cell_r0_exact(
    n: int, avec: Sequence[int], eps_pool: Fraction = Fraction(1, 2000)
) -> Dict[str, Any]:
    H0 = Fraction(H0_LOW[n])
    m = n - 1
    X = Fraction(4 * n * n) / H0
    Fs = [flagFdelta(n, j, avec[j - 1]) for j in range(1, n)]
    ds = compact_pool_ds(Fs, eps=eps_pool)
    gam = gammaFromPool(n, ds)
    ratio = cellRatio(n, 0, X, ds)
    B_prime, cert = build_rat_log_cert(n, ratio, max_t=20, max_den_r=512)
    assert checkCellFinal(n, 0, m, X, Fs, ds, B_prime, B_prime, cert)
    return {
        "r": 0,
        "a_supp": n,
        "D_cell": 1,
        "H_r": [H0.numerator, H0.denominator],
        "m": m,
        "X": [str(X.numerator), str(X.denominator)],
        "shifts_used": list(avec),
        "Fs": [[str(f.numerator), str(f.denominator)] for f in Fs],
        "ds": [[str(d.numerator), str(d.denominator)] for d in ds],
        "gamma": [str(gam.numerator), str(gam.denominator)],
        "cell_ratio": [str(ratio.numerator), str(ratio.denominator)],
        "B_prime": [B_prime.numerator, B_prime.denominator],
        "B_prime_float": round(float(B_prime), 6),
        "cert": [cert[0], cert[1], [cert[2].numerator, cert[2].denominator]],
        "max_ds_den_digits": max(len(str(d.denominator)) for d in ds),
    }


def evaluate_cell_mr_exact(
    n: int,
    r: int,
    a_supp: int,
    D_cell: int,
    H_r: Fraction,
    avec: Sequence[int],
    eps_pool: Fraction = Fraction(1, 2000),
) -> Dict[str, Any]:
    m = n - 1 - r
    X = Fraction(4 * n * n * D_cell) / H_r
    Fs: List[Fraction] = []
    shifts_used: List[int] = []
    for j in range(1, m + 1):
        je = effective_j_for_cell(n, r, a_supp, j)
        assert 1 <= je <= n - 2
        a_j = avec[je - 1]
        Fs.append(flagFdelta(n, je, a_j))
        shifts_used.append(a_j)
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


def evaluate_cells_exact(
    n: int,
    mr_specs: Optional[Sequence[Tuple[int, int, int, Fraction]]],
    avec: Sequence[int],
    eps_pool: Fraction = Fraction(1, 2000),
) -> Tuple[List[Dict[str, Any]], Fraction]:
    if mr_specs is None:
        c0 = evaluate_cell_r0_exact(n, avec, eps_pool=eps_pool)
        return [c0], Fraction(c0["B_prime"][0], c0["B_prime"][1])
    cells = [
        evaluate_cell_mr_exact(n, r, a_supp, Dc, Hr, avec, eps_pool=eps_pool)
        for (r, a_supp, Dc, Hr) in mr_specs
    ]
    bmax = max(Fraction(c["B_prime"][0], c["B_prime"][1]) for c in cells)
    return cells, bmax


def eval_cells_pav_float(
    n: int,
    mr_specs: Optional[Sequence[Tuple[int, int, int, Fraction]]],
    avec: Sequence[int],
) -> Tuple[float, Dict[int, float]]:
    """
    Fast float evaluation of max cell log bound AND per-rank `log(lambda_r) = max_{c.r=r} log(Dc / prod(ds))`
    using exact PAV.
    """
    if mr_specs is None:
        H0 = Fraction(H0_LOW[n])
        X = Fraction(4 * n * n) / H0
        Fs = [flagFdelta(n, j, avec[j - 1]) for j in range(1, n)]
        ds = pav_exact(Fs)
        ratio = cellRatio(n, 0, X, ds)
        log_pds = sum(log_frac(d) for d in ds)
        return (n / 2.0) * log_frac(ratio), {0: -log_pds}

    K_f = float(flagK(n))
    taus = {r: float(flagTau(n, r)) for (r, _, _, _) in mr_specs}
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
    log_lam_map: Dict[int, float] = {}
    for r, a_supp, Dc, Hr in mr_specs:
        m = n - 1 - r
        Fs_f = [
            float(flagFdelta(n, effective_j_for_cell(n, r, a_supp, j), avec[effective_j_for_cell(n, r, a_supp, j) - 1]))
            for j in range(1, m + 1)
        ]
        ds_f = pav_f(Fs_f)
        gam_f = 1.0
        log_pds = 0.0
        for idx, d in enumerate(ds_f):
            gam_f *= d / Cs[idx]
            log_pds += math.log(d)
        ll = math.log(float(Dc)) - log_pds
        if r not in log_lam_map or ll > log_lam_map[r]:
            log_lam_map[r] = ll
        b = (n / 2.0) * math.log(Dc * taus[r] / (float(Hr) * gam_f * K_f))
        if b > bmax:
            bmax = b
    return bmax, log_lam_map


def full_flag_pool_exact(
    n: int, avec_full: Sequence[int], eps_pool: Fraction = Fraction(1, 2000)
) -> Tuple[List[Fraction], List[Fraction], Fraction]:
    assert len(avec_full) == n - 1
    Fs = [flagFdelta(n, j, avec_full[j - 1]) for j in range(1, n)]
    ds = compact_pool_ds(Fs, eps=eps_pool)
    gam = gammaFromPool(n, ds)
    return Fs, ds, gam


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
    th2 = (2.0**j) * ((F / j) ** j)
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
    use_dmax: bool = True,
    allow_pd: bool = True,
    dmax_slack: float = 0.002,
) -> List[int]:
    """Single non-circular T8 stage: advance each j in 1..n-2 <= a_cap whose failing k pass T3w, cell-coupled D_max, or PD."""
    a_next = list(a_prev_full)
    dtab = DMAX_TABLE[n]
    for j in range(1, n - 1):
        best_a = a_prev_full[j - 1]
        for a in range(a_prev_full[j - 1] + 1, a_cap_full[j - 1] + 1):
            ok = True
            for k in range(2, n - j + 1):
                if t3w_ok_Q(n, j, k, a):
                    continue
                if use_dmax and (n - k) < len(dtab):
                    u_dm = u_bound_dmax_cell_float(n, j, a, k, dtab[n - k], M_val_f, log_lam_map)
                    if u_dm + dmax_slack < B_target:
                        continue
                if not allow_pd:
                    ok = False
                    break
                if class_pd_req_cell(n, j, a, k, B0, diff_D, M_val_f, log_lam_map) > B_target:
                    ok = False
                    break
            if ok:
                best_a = a
        a_next[j - 1] = best_a
    a_next[n - 2] = 0
    return a_next


def solve_stage2_t8_plan(
    n: int,
    mr_specs: Optional[Sequence[Tuple[int, int, int, Fraction]]],
    a_init_full: Sequence[int],
    a_cap_full: Sequence[int],
    B0: float,
    D_val: int,
    max_stages: int,
    M_val_f: float,
    use_dmax: bool = True,
    allow_pd: bool = True,
) -> Tuple[float, List[int]]:
    diff_D = math.log(D_val) - math.log(BASE_PRIMES_PROD[n])

    def run_for(B_tgt: float) -> Tuple[float, List[int]]:
        a_cur = list(a_init_full)
        B_cur = B0
        for st_idx in range(max_stages):
            b_cand, log_lam_map = eval_cells_pav_float(n, mr_specs, a_cur)
            if st_idx >= 1 and b_cand < B_cur:
                B_cur = b_cand
            a_nxt = step_shifts_h0free(
                n,
                a_cur,
                a_cap_full,
                B_cur,
                B_tgt,
                diff_D,
                M_val_f,
                log_lam_map,
                use_dmax=use_dmax,
                allow_pd=allow_pd,
            )
            if a_nxt == a_cur:
                break
            a_cur = a_nxt
        b_end, _ = eval_cells_pav_float(n, mr_specs, a_cur)
        return b_end, a_cur

    lo, hi = 10.0, B0 + 10.0
    for _ in range(36):
        mid = 0.5 * (lo + hi)
        bsc, _ = run_for(mid)
        if bsc <= mid:
            hi = mid
        else:
            lo = mid
    _, a_final = run_for(hi)
    return hi, a_final


def build_exact_t8_trace(
    n: int,
    mr_specs: Optional[Sequence[Tuple[int, int, int, Fraction]]],
    init_cells: Sequence[Dict[str, Any]],
    a_init_full: Sequence[int],
    a_cap_full: Sequence[int],
    B0_rat: Fraction,
    B_target_f: float,
    D_val: int,
    max_stages: int,
    M_n_rat: Fraction,
    use_dmax: bool = True,
    allow_pd: bool = True,
    emit_init_cells: bool = False,
) -> Tuple[List[Dict[str, Any]], List[int], float, int]:
    diff_D = math.log(D_val) - math.log(BASE_PRIMES_PROD[n])
    M_val_f = float(M_n_rat)

    B_prior_rat = B0_rat
    cells_cur = list(init_cells)
    lam_cur = compute_lam_map_from_cells(cells_cur)
    log_lam_cur = {r: log_frac(lam) for r, lam in lam_cur}
    a_cur = list(a_init_full)
    trace: List[Dict[str, Any]] = []
    worst_req = -1e9
    pd_fail_cnt = 0

    for st_idx in range(max_stages):
        stage_cells: Optional[List[Dict[str, Any]]] = None
        stage_cells_B: Optional[Fraction] = None
        if st_idx == 0 and emit_init_cells:
            stage_cells = cells_cur
            stage_cells_B = max(Fraction(*c["B_prime"]) for c in cells_cur)
        elif st_idx >= 1 and trace and a_cur != trace[-1]["a_prev"]:
            cand_cells, B_cell_rat = evaluate_cells_exact(
                n, mr_specs, a_cur, eps_pool=Fraction(1, 2000)
            )
            cand_lam = compute_lam_map_from_cells(cand_cells)
            if B_cell_rat < B_prior_rat or cand_lam != lam_cur:
                if B_cell_rat < B_prior_rat:
                    B_prior_rat = B_cell_rat
                cells_cur = cand_cells
                lam_cur = cand_lam
                log_lam_cur = {r: log_frac(lam) for r, lam in lam_cur}
                stage_cells = cand_cells
                stage_cells_B = B_cell_rat

        B_prior_f = float(B_prior_rat)
        a_next = step_shifts_h0free(
            n,
            a_cur,
            a_cap_full,
            B_prior_f,
            B_target_f,
            diff_D,
            M_val_f,
            log_lam_cur,
            use_dmax=use_dmax,
            allow_pd=allow_pd,
        )
        if a_next == a_cur and st_idx > 0:
            break

        dtab = DMAX_TABLE[n]
        for j in range(1, n - 1):
            if a_next[j - 1] > a_cur[j - 1]:
                a_j = a_next[j - 1]
                for k in range(2, n - j + 1):
                    if t3w_ok_Q(n, j, k, a_j):
                        continue
                    if use_dmax and (n - k) < len(dtab):
                        u_dm = u_bound_dmax_cell_float(n, j, a_j, k, dtab[n - k], M_val_f, log_lam_cur)
                        if u_dm + 0.002 < B_target_f:
                            continue
                    assert allow_pd, f"strict_PB_Dmax missed Dmax at n={n}, j={j}, k={k}, a={a_j}"
                    pd_fail_cnt += 1
                    r_jk = class_pd_req_cell(
                        n, j, a_j, k, B_prior_f, diff_D, M_val_f, log_lam_cur
                    )
                    if r_jk > worst_req:
                        worst_req = r_jk

        st_entry: Dict[str, Any] = {
            "stage": st_idx,
            "a_prev": list(a_cur),
            "B_prior": [B_prior_rat.numerator, B_prior_rat.denominator],
            "B_prior_float": round(B_prior_f, 6),
            "lam_list": serialize_lam_list(lam_cur),
            "_lam_list_rat": list(lam_cur),
            "a_next": list(a_next),
        }
        if stage_cells is not None and stage_cells_B is not None:
            st_entry["stage_cells"] = stage_cells
            st_entry["stage_cells_B"] = [stage_cells_B.numerator, stage_cells_B.denominator]
        trace.append(st_entry)
        a_cur = a_next
        if a_cur == trace[-1]["a_prev"]:
            break
    return trace, a_cur, worst_req, pd_fail_cnt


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
    skip_set = set(skip_jk) if skip_jk else set()
    N_sqf = BASE_PRIMES_PROD[n]
    for p in primes:
        N_sqf *= p
    logNL = math.log(N_sqf)
    B0_f = float(B0_rat)
    M_val_f = float(M_n_rat)
    log_lam_map = {r: log_frac(lam) for r, lam in lam_list}
    witnesses: List[Dict[str, Any]] = []
    for j in range(1, n - 1):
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
            X_u = max_cell_pref_pow_n_rat(n, k, M_n_rat, is_sharp, lam_list) * (inner**k)
            _, u_cert = build_rat_log_cert(1, X_u, max_t=22, max_den_r=2048)

            rhs_rat = Fraction(N_sqf) * (G_p ** (k - 1))
            rhs_log = logNL + (k - 1) * math.log(float(G_p))
            m_pd = math.ceil(B0_f)
            if Fraction(m_pd) == B0_rat:
                pd_cert = (m_pd, 0, 0, 1)
            else:
                m_minus_B0 = Fraction(m_pd) - B0_rat
                found_pd: Optional[Tuple[int, int, int, int]] = None
                for k_pd in [1, 4, 16, 64, 256, 1024]:
                    tgt = m_minus_B0 / k_pd
                    for d_pd in [100, 1000, 10000, tgt.denominator]:
                        c_pd = (tgt.numerator * d_pd) // tgt.denominator
                        if (Fraction(E_HI.numerator**m_pd) * (d_pd**k_pd)) < (
                            rhs_rat * (E_HI.denominator**m_pd) * ((c_pd + d_pd) ** k_pd)
                        ):
                            found_pd = (m_pd, k_pd, c_pd, d_pd)
                            break
                    if found_pd is not None:
                        break
                assert found_pd is not None, (
                    f"PD E_HI cert failed at (n={n}, j={j}, k={k}); gap={rhs_log - B0_f}"
                )
                pd_cert = found_pd

            assert verify_pd_witness_cell_sharp(
                n, j, k, a, B0_rat, M_n_rat, lam_list, N_sqf, G_p, u_cert, pd_cert
            )
            witnesses.append(
                {
                    "j": j,
                    "k": k,
                    "a": a,
                    "G_p": [str(G_p.numerator), str(G_p.denominator)],
                    "u_cert": [u_cert[0], u_cert[1], [u_cert[2].numerator, u_cert[2].denominator]],
                    "pd_cert": list(pd_cert),
                }
            )
    return witnesses


# ==============================================================================
# 6. Build Pipeline & Report Writer
# ==============================================================================


def build_track_data(
    n: int,
    track_name: str,
    model_mode: str,
    mr_specs: Optional[Sequence[Tuple[int, int, int, Fraction]]],
    init_cells: Sequence[Dict[str, Any]],
    B0_rat: Fraction,
    a_init_full: Sequence[int],
    a_rpp_max: Sequence[int],
    max_stages: int,
    M_n_rat: Fraction,
    use_dmax: bool = True,
    allow_pd: bool = True,
    emit_init_cells: bool = False,
) -> Dict[str, Any]:
    D_val = BASE_LCM_LOW[n]
    M_n_f = float(M_n_rat)
    dtab = DMAX_TABLE[n]
    bt_plan, _ = solve_stage2_t8_plan(
        n,
        mr_specs,
        a_init_full,
        a_rpp_max,
        float(B0_rat),
        D_val,
        max_stages,
        M_n_f,
        use_dmax=use_dmax,
        allow_pd=allow_pd,
    )
    cushion = 0.015
    while True:
        B_tgt_try = bt_plan + cushion
        trace, a_opt, worst_req, pd_fail_cnt = build_exact_t8_trace(
            n,
            mr_specs,
            init_cells,
            a_init_full,
            a_rpp_max,
            B0_rat,
            B_tgt_try,
            D_val,
            max_stages,
            M_n_rat,
            use_dmax=use_dmax,
            allow_pd=allow_pd,
            emit_init_cells=emit_init_cells,
        )
        cells, B_scen_rat = evaluate_cells_exact(n, mr_specs, a_opt, eps_pool=Fraction(1, 2000))
        B_scen_f = float(B_scen_rat)
        B_target_rat = B_scen_rat
        b_try_rat = Fraction(int(math.ceil(B_tgt_try * 10000)), 10000)
        if pd_fail_cnt > 0:
            req_rat = Fraction(int(math.ceil((worst_req + 0.002) * 5000)), 5000)
            if req_rat > B_target_rat:
                B_target_rat = req_rat

        # Try building cell-coupled Dmax witnesses against b_try_rat (or B_target_rat)
        dmax_lim_rat = max(B_target_rat, b_try_rat) if not allow_pd else B_target_rat
        all_dmax_ok = True
        dmax_cnt = 0
        max_dmax_b: Optional[Fraction] = None
        for st in trace:
            lam_st = st["_lam_list_rat"]
            dwits: List[Dict[str, Any]] = []
            for j in range(1, n - 1):
                a_j = st["a_next"][j - 1]
                if a_j <= st["a_prev"][j - 1]:
                    continue
                for k in range(2, n - j + 1):
                    if t3w_ok_Q(n, j, k, a_j):
                        continue
                    e = n - k
                    if use_dmax and e < len(dtab):
                        dw, bp_dm = try_build_dmax_witness_cell(
                            n, j, k, a_j, dtab[e], M_n_rat, lam_st, dmax_lim_rat, return_b_prime=True
                        )
                        if dw is not None:
                            dwits.append(dw)
                            dmax_cnt += 1
                            if max_dmax_b is None or bp_dm > max_dmax_b:
                                max_dmax_b = bp_dm
                            continue
                    if not allow_pd:
                        all_dmax_ok = False
                        break
                if not all_dmax_ok:
                    break
            if not all_dmax_ok:
                break
            st["dmax_witnesses"] = dwits

        if not allow_pd and max_dmax_b is not None and max_dmax_b > B_target_rat:
            B_target_rat = max_dmax_b
        B_target_f = float(B_target_rat)
        if (all_dmax_ok and B_target_f <= float(b_try_rat) + 1e-6) or cushion > 0.5:
            assert all_dmax_ok, f"strict_PB_Dmax failed Dmax witnesses at n={n}"
            break
        cushion += 0.03

    for st in trace:
        st.pop("_lam_list_rat")

    failing_jk_count = 0
    for st in trace:
        dm_set = {(dw["j"], dw["k"]) for dw in st["dmax_witnesses"]}
        for j in range(1, n - 1):
            a_j = st["a_next"][j - 1]
            if a_j <= st["a_prev"][j - 1]:
                continue
            for k in range(2, n - j + 1):
                if not t3w_ok_Q(n, j, k, a_j) and (j, k) not in dm_set:
                    failing_jk_count += 1

    prime_lists: Dict[str, Any] = {}
    if allow_pd:
        for tag, p_min, role in PMIN_VARIANTS[n]:
            pl = greedy_prime_list(tag, B_target_rat, D_val, p_min, role)
            pd_stages: List[Dict[str, Any]] = []
            total_wits = 0
            for st in trace:
                B_stage_rat = Fraction(st["B_prior"][0], st["B_prior"][1])
                lam_st = deserialize_lam_list(st["lam_list"])
                skip_jk = [(dw["j"], dw["k"]) for dw in st["dmax_witnesses"]]
                wits = build_pd_witnesses_for_stage(
                    n, st["a_prev"], st["a_next"], B_stage_rat, lam_st, pl["primes"],
                    M_n_rat=M_n_rat, skip_jk=skip_jk,
                )
                pd_stages.append({"stage": st["stage"], "witnesses": wits})
                total_wits += len(wits)
            N_sqf = BASE_PRIMES_PROD[n]
            for q in pl["primes"]:
                N_sqf *= q
            pl["N_sqf"] = str(N_sqf)
            pl["pd_stages"] = pd_stages
            pl["num_t3w_failing_jk"] = total_wits
            prime_lists[tag] = pl

    out: Dict[str, Any] = {
        "track": track_name,
        "model": model_mode,
        "divisor_D": D_val,
        "B0_PB": [B0_rat.numerator, B0_rat.denominator],
        "B0_PB_float": round(float(B0_rat), 6),
        "a_init": list(a_init_full),
        "a_stage2": a_opt,
        "stage_trace": trace,
        "cells": cells,
        "num_cells": len(cells),
        "B_scen": [B_scen_rat.numerator, B_scen_rat.denominator],
        "B_scen_float": round(B_scen_f, 6),
        "req_logN_float": round(worst_req, 6) if failing_jk_count > 0 else None,
        "dmax_witness_count": dmax_cnt,
        "failing_jk_count": failing_jk_count,
        "B_target": [B_target_rat.numerator, B_target_rat.denominator],
        "B_target_float": round(B_target_f, 6),
    }
    if allow_pd:
        out["prime_lists"] = prime_lists
    return out


M128_LOW_UPGRADES: Dict[int, List[Tuple[int, int]]] = {
    8: [(4, 10)],
    10: [(2, 19)],
    12: [(4, 21), (6, 16)],
    13: [(2, 25)],
}


def write_markdown_report(data: Dict[str, Any], report_path: str) -> None:
    lines: List[str] = [
        "# Wave 4 S4 — Staged KZ-Pooling, `D_max`, Multi-Rank (`k = 12..15`), Sharp `Cᶜ`, & `H₀`-Free T8 Thresholds (`k = 7..15`)",
        "",
        "Generated automatically from verified exact rational certificates in",
        "`scripts/staged_cells_low_data.json` by `scripts/build_staged_cells_low.py`",
        "(adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`,",
        "Zenodo `10.5281/zenodo.24662550`).",
        "",
        "Combines across `k = 7..15` (`n = 6..14`):",
        "- **`D_max` (`GcdShiftGen.dmaxTable` + `checkDmaxWitnessH0FreeSharp`):** prime-free closure",
        "  for heavy classes with `n - k < len(dmaxTable n)`, yielding a new **Prime-Free Stage 1 (`strict_PB_Dmax`)**",
        "  from `a = [0..0]` and `DualCap+V2` / `cRR2_14` (`-2.6` to `-15.2` nats prime-free!) and reducing",
        "  prime-dependent `PDWitness` counts across Track A (`Strict -> PD`, `S <= 12`) and Track B (`AllOK -> PD`).",
        "- **Iterative `B_s` updating** across `strict_PB_Dmax`, Track A, and Track B (recording intermediate",
        "  `stage_cells` whenever `B_s` drops by `>= 0.25` nats).",
        "- **Multi-rank `RelationRank` (`n = 11..14`, `k = 12..15`):** `r = 0` for `n = 6..10` (and `n = 11, 12`",
        "  Stage 1 / `strict_PB_Dmax` / Track A), multi-rank `r = 2..7` (`n = 11`) / `r = 2..8` (`n = 12`) on Track B",
        "  (`-0.41` / `-0.44` nats over `r = 0`), and multi-rank `r = 3..8` (`n = 13`) / `r = 3..9` (`n = 14`) across",
        "  ALL tracks (`-0.8` to `-4.6` nats over `r = 0`), with every multi-rank shift index `je <= n - 2`",
        "  proved inside `BudgetTablesLow` (`M = 128`, `s = 0`).",
        "- Verified in `LonelyRunner/Sieve/StagedCellsLow.lean` via pure-kernel `decide +kernel`, zero `sorry`,",
        "  zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.",
        "",
        "## 1. Staged Bounds Summary (`k = 7..15`, `n = 6..14`)",
        "",
        "| `k` | `n` | `H₀` | Euc `log B` | Uncond. Base | Prime-Free `strict_PB_Dmax` | Stage 1 `AllOK` PB | Track A `Strict -> PD` | Track B `AllOK -> PD` | `baseLcm n` |",
        "|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for n in range(6, 15):
        c = data["cases"][str(n)]
        k_val = c["k"]
        bA = c["baseline_PB"]
        sD = c["strict_PB_Dmax"]
        s1 = c["stage1_PB"]
        tA = c["trackA_strict_to_pd"]
        tB = c["trackB_allok_to_pd"]
        lines.append(
            f"| **{k_val}** | {n} | {c['H0']} | {c['euc_log']:.2f} | "
            f"{bA['exact_log']:.2f} (`{bA['cert_B0_float']:.2f}`) | "
            f"**{sD['B_target_float']:.2f}** (`{sD['model']}`, `{len(sD['stage_trace'])}` st., `{sD['dmax_witness_count']}` Dm) | "
            f"**{s1['B_PB_float']:.2f}** (`{s1['model']}`, {s1['B_PB_float'] - c['euc_log']:+.2f}) | "
            f"**{tA['B_target_float']:.2f}** (`{tA['model']}`, `{len(tA['stage_trace'])}` st., `{tA['dmax_witness_count']}` Dm / `{tA['failing_jk_count']}` PD) | "
            f"**{tB['B_target_float']:.2f}** (`{tB['model']}`, `{len(tB['stage_trace'])}` st., `{tB['dmax_witness_count']}` Dm / `{tB['failing_jk_count']}` PD) | "
            f"{c['baseLcm']:,} |"
        )
    lines.extend(
        [
            "",
            "> **Model note:** `r0` = single full-flag cell (`r = 0`, `m = n - 1`); `r2..7` / `r2..8` / `r3..8` / `r3..9` = multi-rank DP + Schur `H(n, r)` cells.",
            "> In `Track A` & `Track B`, `Dm` = prime-free `GcdShiftGen.checkDmaxWitnessH0FreeSharp` closures (`< B_target`), and `PD` = prime-dependent `checkPDWitnessH0FreeSharp` witnesses per stage.",
            "",
            "## 2. Tightened Prime Lists & `log_bound_of_cert_sub` Thresholds",
            "",
            "| `k` | `n` | Variant (`p_min`) | Track A `# / p_max` (`log N`, margin) | Track B `# / p_max` (`log N`, margin) | Track A/B PD Wits | Role |",
            "|---:|---:|---|---:|---:|---:|---|",
        ]
    )
    for n in range(6, 15):
        c = data["cases"][str(n)]
        k_val = c["k"]
        tA_pls = c["trackA_strict_to_pd"]["prime_lists"]
        tB_pls = c["trackB_allok_to_pd"]["prime_lists"]
        for tag, _, role in PMIN_VARIANTS[n]:
            pA = tA_pls[tag]
            pB = tB_pls[tag]
            lines.append(
                f"| {k_val} | {n} | `{tag}` (`p >= {pA['p_min']}`) | "
                f"**{pA['count']} / {pA['p_max']}** (`{pA['log_N']:.2f}`, `+{pA['margin']:.2f}`) | "
                f"**{pB['count']} / {pB['p_max']}** (`{pB['log_N']:.2f}`, `+{pB['margin']:.2f}`) | "
                f"{pA['num_t3w_failing_jk']} / {pB['num_t3w_failing_jk']} | {role} |"
            )

    lines.extend(
        [
            "",
            "## 3. Multi-Rank `RelationRank` Certificates (`n = 11..14`, `k = 12..15`)",
            "",
            "| `n` | `k` | `rieszDelta` LB | Rank Range | `# Cells` | Unsh `r0` vs `MR` | `AllOK` `r0` vs `MR` | `Rpp128` `r0` vs `MR` |",
            "|---:|---:|---:|---|---:|---:|---:|---:|",
        ]
    )
    for n in range(11, 15):
        c = data["cases"][str(n)]
        mr = c["multirank_summary"]
        dn, dd = RIESZ_DELTA_LOW[n]
        lines.append(
            f"| {n} | {n + 1} | `{dn}/{dd}` (`{dn/dd:.3f}`) | `r = {mr['r_min']}..{mr['r_max']}` | "
            f"{mr['num_cells']} | {mr['r0_unsh']:.2f} vs **{mr['mr_unsh']:.2f}** | "
            f"{mr['r0_allok']:.2f} vs **{mr['mr_allok']:.2f}** | "
            f"{mr['r0_rpp128']:.2f} vs **{mr['mr_rpp128']:.2f}** |"
        )
    os.makedirs(os.path.dirname(os.path.abspath(report_path)), exist_ok=True)
    with open(report_path, "w") as f:
        f.write("\n".join(lines) + "\n")


def _build_schur_mr_for_n(
    n: int,
) -> Tuple[int, Dict[int, Fraction], Dict[str, Any], List[Tuple[int, int, int, Fraction]]]:
    r_min, r_max = MR_RANK_RANGE[n]
    H_map_n: Dict[int, Fraction] = {}
    schur_certs_n: Dict[str, Any] = {}
    for r in range(r_min, r_max + 1):
        Hv, cert = solve_schur_amgm_cert(n, r)
        H_map_n[r] = Hv
        schur_certs_n[f"n{n}_r{r}"] = cert
    mr_specs = build_mr_cells_spec(n, H_map_n)
    return n, H_map_n, schur_certs_n, mr_specs


def _build_low_case_for_n(
    args: Tuple[int, Optional[Dict[int, Fraction]], Optional[List[Tuple[int, int, int, Fraction]]]]
) -> Tuple[int, Dict[str, Any], str]:
    n, H_map_n, mr_specs_n = args
    k_val = n + 1
    H0 = H0_LOW[n]
    euc_log = -(n / 2.0) * log_frac(Fraction(H0) * flagK(n))
    dual_v2_log = -(n / 2.0) * log_frac(Fraction(H0) * flagKDual(n))

    if n < 14:
        effPow = (Fraction(H0) * flagKDual(n)) ** n
        exact_log = dual_v2_log
    else:
        effPow = CRR2_14**14
        exact_log = -7.0 * log_frac(CRR2_14)
    B0_strict_rat, B0_cert = build_rat_log_cert(1, Fraction(1) / effPow, max_t=20, max_den_r=512)

    a_unsh = [0] * (n - 1)
    a_allok = max_s0_shifts_r0("allok", n, M=16, a_max=24)
    a_rpp16 = max_s0_shifts_r0("rpp", n, M=16, a_max=24)
    a_rpp64 = max_s0_shifts_r0("rpp", n, M=64, a_max=24)
    a_rpp128 = list(a_rpp64)
    for j_u, a_u in M128_LOW_UPGRADES.get(n, []):
        a_rpp128[j_u - 1] = a_u
    u_lo_rat, u_hi_rat, M_n_rat = sharp_M_bracket(n)

    use_mr_s1 = n >= 13
    use_mr_tA = n >= 13
    use_mr_tB = n >= 11

    s1_specs = mr_specs_n if use_mr_s1 else None
    tA_specs = mr_specs_n if use_mr_tA else None
    tB_specs = mr_specs_n if use_mr_tB else None

    s1_model = f"r{MR_RANK_RANGE[n][0]}..{MR_RANK_RANGE[n][1]}" if use_mr_s1 else "r0"
    tA_model = f"r{MR_RANK_RANGE[n][0]}..{MR_RANK_RANGE[n][1]}" if use_mr_tA else "r0"
    tB_model = f"r{MR_RANK_RANGE[n][0]}..{MR_RANK_RANGE[n][1]}" if use_mr_tB else "r0"

    unsh_cells, B_unsh_rat = evaluate_cells_exact(n, s1_specs, a_unsh, eps_pool=Fraction(1, 2000))
    s1_cells, B_allok_rat = evaluate_cells_exact(n, s1_specs, a_allok, eps_pool=Fraction(1, 2000))
    if tB_specs == s1_specs:
        tB_init_cells = s1_cells
        emit_tB_init = False
    else:
        tB_init_cells, _ = evaluate_cells_exact(n, tB_specs, a_allok, eps_pool=Fraction(1, 2000))
        emit_tB_init = True

    strict_dmax = build_track_data(
        n,
        "strict_PB_Dmax",
        s1_model,
        s1_specs,
        unsh_cells,
        B0_strict_rat,
        a_unsh,
        a_rpp128,
        max_stages=12,
        M_n_rat=M_n_rat,
        use_dmax=True,
        allow_pd=False,
    )
    trackA = build_track_data(
        n,
        "strict_PB_to_PD",
        tA_model,
        tA_specs,
        strict_dmax["cells"],
        Fraction(*strict_dmax["B_target"]),
        strict_dmax["a_stage2"],
        a_rpp128,
        max_stages=12,
        M_n_rat=M_n_rat,
        use_dmax=True,
        allow_pd=True,
    )
    trackB = build_track_data(
        n,
        "allok_PB_to_PD",
        tB_model,
        tB_specs,
        tB_init_cells,
        B_allok_rat,
        a_allok,
        a_rpp128,
        max_stages=6,
        M_n_rat=M_n_rat,
        use_dmax=True,
        allow_pd=True,
        emit_init_cells=emit_tB_init,
    )

    case_entry: Dict[str, Any] = {
        "n": n,
        "k": k_val,
        "H0": H0,
        "baseLcm": BASE_LCM_LOW[n],
        "basePrimes": BASE_PRIMES_LOW[n],
        "baseNsqf": BASE_PRIMES_PROD[n],
        "dmaxTable": DMAX_TABLE[n],
        "sharp_M": {
            "u_lo": [u_lo_rat.numerator, u_lo_rat.denominator] if u_lo_rat is not None else None,
            "u_hi": [u_hi_rat.numerator, u_hi_rat.denominator] if u_hi_rat is not None else None,
            "M_n": [M_n_rat.numerator, M_n_rat.denominator],
        },
        "euc_log": round(euc_log, 6),
        "dual_v2_log": round(dual_v2_log, 6),
        "shifts": {
            "a_unshifted_s0": a_unsh,
            "a_allok_s0": a_allok,
            "a_rpp_M16_s0": a_rpp16,
            "a_rpp_M64_s0": a_rpp64,
            "a_rpp_M128_s0": a_rpp128,
        },
        "baseline_PB": {
            "source": BASELINE_INFO[n]["lean_name"],
            "kind": BASELINE_INFO[n]["kind"],
            "effPow": [str(effPow.numerator), str(effPow.denominator)],
            "exact_log": round(exact_log, 6),
            "cert_B0": [B0_strict_rat.numerator, B0_strict_rat.denominator],
            "cert_B0_float": round(float(B0_strict_rat), 6),
            "cert": [B0_cert[0], B0_cert[1], [B0_cert[2].numerator, B0_cert[2].denominator]],
        },
        "unshifted_PB": {
            "model": s1_model,
            "B_PB": [B_unsh_rat.numerator, B_unsh_rat.denominator],
            "B_PB_float": round(float(B_unsh_rat), 6),
            "num_cells": len(unsh_cells),
            "cells": unsh_cells,
        },
        "stage1_PB": {
            "model": s1_model,
            "S1_fixed_point": 1,
            "B_PB": [B_allok_rat.numerator, B_allok_rat.denominator],
            "B_PB_float": round(float(B_allok_rat), 6),
            "num_cells": len(s1_cells),
            "cells": s1_cells,
        },
        "strict_PB_Dmax": strict_dmax,
        "trackA_strict_to_pd": trackA,
        "trackB_allok_to_pd": trackB,
    }
    if n >= 11:
        r_min, r_max = MR_RANK_RANGE[n]
        case_entry["multirank_summary"] = {
            "r_min": r_min,
            "r_max": r_max,
            "num_cells": len(mr_specs_n),
            "r0_unsh": round(eval_cells_pav_float(n, None, a_unsh)[0], 4),
            "mr_unsh": round(eval_cells_pav_float(n, mr_specs_n, a_unsh)[0], 4),
            "r0_allok": round(eval_cells_pav_float(n, None, a_allok)[0], 4),
            "mr_allok": round(eval_cells_pav_float(n, mr_specs_n, a_allok)[0], 4),
            "r0_rpp128": round(eval_cells_pav_float(n, None, a_rpp128)[0], 4),
            "mr_rpp128": round(eval_cells_pav_float(n, mr_specs_n, a_rpp128)[0], 4),
        }
    summary_line = (
        f"  n={n:2d} (k={k_val:2d}): Base={float(B0_strict_rat):6.2f} | "
        f"DmaxPB={strict_dmax['B_target_float']:6.2f} ({strict_dmax['model']}, {strict_dmax['dmax_witness_count']} Dm) | "
        f"AllOK={float(B_allok_rat):6.2f} ({s1_model}) | "
        f"Strict->PD={trackA['B_target_float']:6.2f} ({tA_model}, {trackA['dmax_witness_count']}Dm/{trackA['failing_jk_count']}PD) | "
        f"AllOK->PD={trackB['B_target_float']:6.2f} ({tB_model}, {trackB['dmax_witness_count']}Dm/{trackB['failing_jk_count']}PD)"
    )
    return n, case_entry, summary_line


def build_all(output_path: str, report_path: str, workers: int = DEFAULT_WORKERS) -> Dict[str, Any]:
    t0 = time.time()
    print(f"[1/4] Certifying Riesz delta & Schur H(n, r) bounds for n = 11..14 (workers={workers})...")
    for n, (dn, dd) in RIESZ_DELTA_LOW.items():
        assert verify_riesz_delta_lower_Q(n, dn, dd), f"rieszDelta failed n={n}"

    H_maps: Dict[int, Dict[int, Fraction]] = {}
    schur_certs: Dict[str, Any] = {}
    mr_specs_map: Dict[int, List[Tuple[int, int, int, Fraction]]] = {}
    mr_ns = sorted(MR_RANK_RANGE.keys())

    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers) as executor:
            mr_results = list(executor.map(_build_schur_mr_for_n, mr_ns))
            mr_results.sort(key=lambda row: row[0])
            for n, H_map_n, sc_n, mr_specs in mr_results:
                r_min, r_max = MR_RANK_RANGE[n]
                H_maps[n] = H_map_n
                schur_certs.update(sc_n)
                mr_specs_map[n] = mr_specs
                print(f"  n={n}: r={r_min}..{r_max}, {len(mr_specs)} multi-rank DP cells")

            print(f"[2/4] Computing Stage 1 AllOK, Prime-Free Dmax, & Track A/B PB -> PD (n = 6..14, workers={workers})...")
            case_tasks = [(n, H_maps.get(n), mr_specs_map.get(n)) for n in range(6, 15)]
            case_results = list(executor.map(_build_low_case_for_n, case_tasks))
    else:
        mr_results = [_build_schur_mr_for_n(n) for n in mr_ns]
        for n, H_map_n, sc_n, mr_specs in mr_results:
            r_min, r_max = MR_RANK_RANGE[n]
            H_maps[n] = H_map_n
            schur_certs.update(sc_n)
            mr_specs_map[n] = mr_specs
            print(f"  n={n}: r={r_min}..{r_max}, {len(mr_specs)} multi-rank DP cells")

        print(f"[2/4] Computing Stage 1 AllOK, Prime-Free Dmax, & Track A/B PB -> PD (n = 6..14, workers={workers})...")
        case_tasks = [(n, H_maps.get(n), mr_specs_map.get(n)) for n in range(6, 15)]
        case_results = [_build_low_case_for_n(task) for task in case_tasks]

    case_results.sort(key=lambda row: row[0])
    cases: Dict[str, Any] = {}
    for n, case_entry, summary_line in case_results:
        cases[str(n)] = case_entry
        print(summary_line)

    results = {
        "metadata": {
            "generated_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "scope": "n = 6..14 (k = 7..15), D_max + prime-free strict_PB_Dmax + iterative B_s + multi-rank (n=11..14) + Rpp M=128 + sharp C^c",
            "Rpp_M": 128,
            "E_LO": [E_LO.numerator, E_LO.denominator],
            "E_HI": [E_HI.numerator, E_HI.denominator],
            "dmax_table": {str(k): v for k, v in DMAX_TABLE.items()},
            "riesz_delta_thresholds": {str(k): list(v) for k, v in RIESZ_DELTA_LOW.items()},
            "schur_amgm_certs": schur_certs,
        },
        "cases": cases,
    }

    print(f"[3/4] Writing {output_path}...")
    os.makedirs(os.path.dirname(os.path.abspath(output_path)), exist_ok=True)
    with open(output_path, "w") as f:
        json.dump(results, f, indent=2)

    print(f"[4/4] Writing {report_path}...")
    write_markdown_report(results, report_path)
    print(f"Done in {time.time() - t0:.2f}s!")
    return results


# ==============================================================================
# 7. Pure-Fraction Zero-Float Verification Mode (--verify / --verify-only)
# ==============================================================================


def _verify_low_case_entry(
    item: Tuple[int, Dict[str, Any], Dict[Tuple[int, int], Fraction]]
) -> Tuple[int, int, int, int, int, int, int, int]:
    n, case, H_cert_map = item
    total_cells = 0
    total_dmax_wits = 0
    total_pd_wits = 0
    total_primes = 0
    total_base_certs = 0
    max_t = 0
    max_ds_digits = 0

    assert case["dmaxTable"] == DMAX_TABLE[n]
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

    assert len(case["shifts"]["a_allok_s0"]) == n - 1
    assert case["shifts"]["a_allok_s0"][-1] == 0
    for j, a in enumerate(case["shifts"]["a_allok_s0"][:-1], 1):
        assert AllOK(2, n, j, 0, a), f"AllOK failed n={n}, j={j}, a={a}"

    assert len(case["shifts"]["a_rpp_M16_s0"]) == n - 1
    assert case["shifts"]["a_rpp_M16_s0"][-1] == 0
    for j, a in enumerate(case["shifts"]["a_rpp_M16_s0"][:-1], 1):
        assert RppAllOK(2, n, j, 0, a, 16), f"RppAllOK(M=16) failed n={n}, j={j}, a={a}"

    assert len(case["shifts"]["a_rpp_M64_s0"]) == n - 1
    assert case["shifts"]["a_rpp_M64_s0"][-1] == 0
    for j, a in enumerate(case["shifts"]["a_rpp_M64_s0"][:-1], 1):
        assert RppAllOK(2, n, j, 0, a, 64), f"RppAllOK(M=64) failed n={n}, j={j}, a={a}"

    assert len(case["shifts"]["a_rpp_M128_s0"]) == n - 1
    assert case["shifts"]["a_rpp_M128_s0"][-1] == 0
    for j, a in enumerate(case["shifts"]["a_rpp_M128_s0"][:-1], 1):
        assert RppAllOK(2, n, j, 0, a, 128), f"RppAllOK(M=128) failed n={n}, j={j}, a={a}"

    bp = case["baseline_PB"]
    effPow = Fraction(int(bp["effPow"][0]), int(bp["effPow"][1]))
    if n < 14:
        assert effPow == (Fraction(H0_LOW[n]) * flagKDual(n)) ** n
    else:
        assert effPow == CRR2_14**14
    B0_base = Fraction(bp["cert_B0"][0], bp["cert_B0"][1])
    bcert = (bp["cert"][0], bp["cert"][1], Fraction(bp["cert"][2][0], bp["cert"][2][1]))
    assert checkRatLogCert(1, Fraction(1) / effPow, B0_base, bcert), f"Base B0 cert failed n={n}"
    total_base_certs += 1

    def verify_cell(c: Dict[str, Any], B_max: Fraction) -> None:
        nonlocal total_cells, max_t, max_ds_digits
        r = c["r"]
        m = c["m"]
        assert m == n - 1 - r
        D_cell = c["D_cell"]
        if r == 0:
            assert D_cell == 1
            H_r = Fraction(H0_LOW[n])
        else:
            H_r = H_cert_map[(n, r)]
            assert H_r == Fraction(c["H_r"][0], c["H_r"][1])
            for j_i in range(1, m + 1):
                je = effective_j_for_cell(n, r, c["a_supp"], j_i)
                assert 1 <= je <= n - 2
        X = Fraction(4 * n * n * D_cell) / H_r
        assert X == Fraction(int(c["X"][0]), int(c["X"][1]))
        Fs = [Fraction(int(x[0]), int(x[1])) for x in c["Fs"]]
        ds = [Fraction(int(x[0]), int(x[1])) for x in c["ds"]]
        B_prime = Fraction(c["B_prime"][0], c["B_prime"][1])
        cert = (c["cert"][0], c["cert"][1], Fraction(c["cert"][2][0], c["cert"][2][1]))
        assert checkCellFinal(n, r, m, X, Fs, ds, B_prime, B_max, cert), (
            f"checkCellFinal failed n={n}, r={r}, a={c['a_supp']}"
        )
        assert cellRatio(n, r, X, ds) == Fraction(int(c["cell_ratio"][0]), int(c["cell_ratio"][1]))
        total_cells += 1
        max_t = max(max_t, cert[1])
        max_ds_digits = max(max_ds_digits, max(len(str(d.denominator)) for d in ds))

    def check_lam_list_against_cells(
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
            assert lam_r > 0 and Fraction(Dc) / pds <= lam_r, (
                f"checkCellLambda failed n={n} r={r} D_cell={Dc}"
            )

    B_unsh = Fraction(*case["unshifted_PB"]["B_PB"])
    for c in case["unshifted_PB"]["cells"]:
        verify_cell(c, B_unsh)

    B_allok = Fraction(*case["stage1_PB"]["B_PB"])
    for c in case["stage1_PB"]["cells"]:
        verify_cell(c, B_allok)

    for tkey, allow_pd in [
        ("strict_PB_Dmax", False),
        ("trackA_strict_to_pd", True),
        ("trackB_allok_to_pd", True),
    ]:
        tr = case[tkey]
        D_val = tr["divisor_D"]
        assert D_val == BASE_LCM_LOW[n]
        B0_rat = Fraction(*tr["B0_PB"])
        B_scen_rat = Fraction(*tr["B_scen"])
        B_target_rat = Fraction(*tr["B_target"])
        assert B_scen_rat <= B_target_rat, f"B_scen > B_target at n={n} {tkey}"
        avec = tr["a_stage2"]
        assert len(avec) == n - 1 and avec[-1] == 0
        for j, a in enumerate(avec[:-1], 1):
            assert RppAllOK(2, n, j, 0, a, 64) or RppAllOK(2, n, j, 0, a, 128)
        for c in tr["cells"]:
            verify_cell(c, B_scen_rat)

        trace = tr["stage_trace"]
        assert len(trace) >= 1
        if tkey == "strict_PB_Dmax":
            expected_init = case["shifts"]["a_unshifted_s0"]
            s_cells_cur = case["unshifted_PB"]["cells"]
        elif tkey == "trackA_strict_to_pd":
            expected_init = case["strict_PB_Dmax"]["a_stage2"]
            s_cells_cur = case["strict_PB_Dmax"]["cells"]
            assert B0_rat == Fraction(*case["strict_PB_Dmax"]["B_target"])
        else:
            expected_init = case["shifts"]["a_allok_s0"]
            s_cells_cur = case["stage1_PB"]["cells"]
        assert trace[0]["a_prev"] == expected_init
        prev_B_prior = B0_rat
        for st_idx, st in enumerate(trace):
            assert st["stage"] == st_idx
            B_prior_st = Fraction(st["B_prior"][0], st["B_prior"][1])
            if st_idx == 0:
                assert B_prior_st == B0_rat
                if "stage_cells" in st:
                    scs = st["stage_cells"]
                    b_sc = Fraction(*st["stage_cells_B"])
                    bmax_sc = max(Fraction(sc["B_prime"][0], sc["B_prime"][1]) for sc in scs)
                    assert b_sc == bmax_sc
                    for sc in scs:
                        verify_cell(sc, b_sc)
                    s_cells_cur = scs
            else:
                assert st["a_prev"] == trace[st_idx - 1]["a_next"]
                if "stage_cells" in st:
                    scs = st["stage_cells"]
                    b_sc = Fraction(*st["stage_cells_B"])
                    bmax_sc = max(Fraction(sc["B_prime"][0], sc["B_prime"][1]) for sc in scs)
                    assert b_sc == bmax_sc
                    for sc in scs:
                        verify_cell(sc, b_sc)
                    assert B_prior_st == min(prev_B_prior, bmax_sc)
                    s_cells_cur = scs
                else:
                    assert B_prior_st == prev_B_prior
            prev_B_prior = B_prior_st

            lam_st = deserialize_lam_list(st["lam_list"])
            check_lam_list_against_cells(s_cells_cur, lam_st)

            assert len(st["a_next"]) == n - 1 and st["a_next"][-1] == 0
            for j, a_val in enumerate(st["a_next"][:-1], 1):
                assert a_val >= st["a_prev"][j - 1]
                assert RppAllOK(2, n, j, 0, a_val, 64) or RppAllOK(2, n, j, 0, a_val, 128)

            dm_map = {(dw["j"], dw["k"]): dw for dw in st["dmax_witnesses"]}
            for (_, _), dw in dm_map.items():
                e = n - dw["k"]
                assert 0 <= e < len(DMAX_TABLE[n])
                assert dw["Dmax"] == DMAX_TABLE[n][e]
                F_dw = Fraction(int(dw["F"][0]), int(dw["F"][1]))
                assert F_dw == flagFdelta(n, dw["j"], dw["a"])
                eta_dw = Fraction(int(dw["etaSq"][0]), int(dw["etaSq"][1]))
                assert eta_dw == Fraction(1)
                u_c = (dw["u_cert"][0], dw["u_cert"][1], Fraction(dw["u_cert"][2][0], dw["u_cert"][2][1]))
                assert verify_dmax_witness_cell_sharp(
                    n, dw["j"], dw["k"], dw["Dmax"], M_n_rat, F_dw, eta_dw, lam_st, B_target_rat, u_c
                ), f"checkDmaxWitnessCellSharp failed n={n} {tkey} s={st_idx}"
                total_dmax_wits += 1

            for j in range(1, n - 1):
                a_prev_j = st["a_prev"][j - 1]
                a_next_j = st["a_next"][j - 1]
                if a_next_j <= a_prev_j:
                    continue
                for k in range(2, n - j + 1):
                    if t3w_ok_Q(n, j, k, a_next_j):
                        continue
                    if (j, k) in dm_map:
                        assert dm_map[(j, k)]["a"] == a_next_j
                    else:
                        assert allow_pd, f"strict_PB_Dmax unclosed ({j},{k}) at n={n}, s={st_idx}"
        assert trace[-1]["a_next"] == avec

        if allow_pd:
            for pname, plist in tr["prime_lists"].items():
                cert_sub = (
                    plist["cert_sub"][0],
                    plist["cert_sub"][1],
                    plist["cert_sub"][2],
                    plist["cert_sub"][3],
                    int(plist["cert_sub"][4]),
                )
                assert verify_log_bound_cert_sub(B_target_rat, D_val, plist["primes"], cert_sub), (
                    f"log_bound_of_cert_sub failed n={n} {tkey} {pname}"
                )
                total_primes += 1
                N_sqf = BASE_PRIMES_PROD[n]
                for p in plist["primes"]:
                    assert is_prime(p) and (D_val % p != 0)
                    N_sqf *= p
                assert N_sqf == int(plist["N_sqf"])
                st_map = {x["stage"]: x["witnesses"] for x in plist["pd_stages"]}
                for st in trace:
                    st_idx = st["stage"]
                    assert st_idx in st_map, f"Missing pd_stages stage={st_idx}"
                    dm_set = {(dw["j"], dw["k"]) for dw in st["dmax_witnesses"]}
                    wit_map = {(w["j"], w["k"]): w for w in st_map[st_idx]}
                    B_stage_rat = Fraction(st["B_prior"][0], st["B_prior"][1])
                    lam_st = deserialize_lam_list(st["lam_list"])
                    for j in range(1, n - 1):
                        a_prev_j = st["a_prev"][j - 1]
                        a_next_j = st["a_next"][j - 1]
                        if a_next_j <= a_prev_j:
                            continue
                        for k in range(2, n - j + 1):
                            if t3w_ok_Q(n, j, k, a_next_j) or (j, k) in dm_set:
                                continue
                            assert (j, k) in wit_map, (
                                f"Missing PD witness n={n} {tkey} {pname} s={st_idx} ({j},{k})"
                            )
                            w = wit_map[(j, k)]
                            G_p = Fraction(int(w["G_p"][0]), int(w["G_p"][1]))
                            u_cert = (
                                w["u_cert"][0],
                                w["u_cert"][1],
                                Fraction(w["u_cert"][2][0], w["u_cert"][2][1]),
                            )
                            pd_cert = tuple(w["pd_cert"])
                            assert verify_pd_witness_cell_sharp(
                                n, j, k, a_next_j, B_stage_rat, M_n_rat, lam_st, N_sqf, G_p, u_cert, pd_cert
                            ), f"checkPDWitnessCellSharp failed n={n} {tkey} {pname} s={st_idx} ({j},{k})"
                            total_pd_wits += 1

    return (
        n,
        total_base_certs,
        total_cells,
        total_dmax_wits,
        total_pd_wits,
        total_primes,
        max_t,
        max_ds_digits,
    )


def verify_all_from_json(json_path: str, workers: int = DEFAULT_WORKERS) -> None:
    print(f"Verifying every certificate in {json_path} from scratch in pure Fraction/int arithmetic (workers={workers})...")
    with open(json_path) as f:
        data = json.load(f)

    meta = data["metadata"]
    for n_str, th in meta["riesz_delta_thresholds"].items():
        assert verify_riesz_delta_lower_Q(int(n_str), th[0], th[1]), f"rieszDelta failed n={n_str}"
    for key, cert in meta["schur_amgm_certs"].items():
        assert verify_schur_amgm_cert(cert), f"schur_amgm_cert failed: {key}"

    H_cert_map: Dict[Tuple[int, int], Fraction] = {}
    for _, cert in meta["schur_amgm_certs"].items():
        H_cert_map[(cert["n"], cert["r"])] = Fraction(cert["Hnum"], cert["Hden"])

    case_items = [
        (int(n_str), case, H_cert_map)
        for n_str, case in sorted(data["cases"].items(), key=lambda kv: int(kv[0]))
    ]
    if workers > 1 and len(case_items) > 1:
        with ProcessPoolExecutor(max_workers=workers) as executor:
            ver_results = list(executor.map(_verify_low_case_entry, case_items))
    else:
        ver_results = [_verify_low_case_entry(item) for item in case_items]

    total_base_certs = sum(r[1] for r in ver_results)
    total_cells = sum(r[2] for r in ver_results)
    total_dmax_wits = sum(r[3] for r in ver_results)
    total_pd_wits = sum(r[4] for r in ver_results)
    total_primes = sum(r[5] for r in ver_results)
    max_t = max((r[6] for r in ver_results), default=0)
    max_ds_digits = max((r[7] for r in ver_results), default=0)

    print(
        f"VERIFIED 100% PASS in pure Fraction/int: "
        f"{total_base_certs} baseline certs, {len(H_cert_map)} Schur H(n,r) certs, "
        f"{total_cells} cells (checkCellFinal, max_t={max_t} <= 25, max_ds_denom_digits={max_ds_digits}), "
        f"{total_dmax_wits} DmaxWitnesses (checkDmaxWitnessCellSharp), "
        f"{total_pd_wits} PDWitnesses (checkPDWitnessCellSharp), "
        f"{total_primes} log_bound_of_cert_sub prime certificates!"
    )


def main() -> None:
    script_dir = os.path.dirname(os.path.abspath(__file__))
    repo_root = os.path.dirname(script_dir)
    default_out = os.path.join(script_dir, "staged_cells_low_data.json")
    default_report = os.path.join(repo_root, "ideas", "S4_staged_bounds_k7_k15.md")
    parser = argparse.ArgumentParser(
        description="Build & verify exact staged PB->PD certificates with D_max and multi-rank (k = 7..15)."
    )
    parser.add_argument("--out", default=default_out, help="Output JSON path")
    parser.add_argument("--report", default=default_report, help="Output Markdown report path")
    parser.add_argument("--verify", action="store_true", help="Verify emitted JSON in pure Fraction/int")
    parser.add_argument("--verify-only", action="store_true", help="Only verify existing JSON")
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
    build_all(args.out, args.report, workers=args.workers)
    if args.verify:
        verify_all_from_json(args.out, workers=args.workers)


if __name__ == "__main__":
    main()
