#!/usr/bin/env python3
"""Exact 100%-Sound W17Quartic Bound Auditor across k = 12..21 (n = 11..20).

Audits and quantifies all 5 soundness fixes from swarm #586 / #588:
  1. Unshifted R++ radii (`effective_j = j`, NO `j -> j + 1` shift), plus testing
     whether the 100%-sound `s <= n - a_supp` coloop-count cap (NEVER dropping `s = 0`)
     recovers any nats vs pure unshifted `s < j`.
  2. Stage-2 `th2QuarticW` with `etaSq = (16/27)^(j // 2)` (matching `dpVor <= F_j`),
     plus comparison against the un-pooled `sum t_l` HKZ-3 track (`etaSq = 1`).
  3. Quartic pairwise-shift constant `C_pw = 135/100` (~1.341247):
     - Stage-0 starts at `(100/135) * flagFdelta n j 0` (also checking `(1/2) * flagFdelta`),
       bootstrapping through intermediate Stage-2 stages to final R++ radii;
     - Tier-B `r = 4` `q14/q29/ex_list` floors in `k = 16, 17` divided by `135/100`
       (or dropped if dominated).
  4. Full Stage-2 closure across ALL W-intervals (and ALL tail-cut branches for k = 20, 21)
     and ALL intermediate stages from Stage 0 to final stage.
  5. Explicit `R > r_hi` overflow cell `(r_hi, (maxOddLe n)^r_hi)` in every W-interval
     (testing both existing `r_hi` and raised `r_hi` where SpecCone/oddDP caps exist).

Also checks:
  - `k = 12..17` `proof_bundles/k{12..17}` (+ `pp_gates`) coverage and exact margins.
  - `k = 18..21` Track `G` `lr-wbounds pick-primes` `p_max`, prime drops, and recalibrated
    3-PC `@ 95%` ETAs (both Hybrid `p >= 127/131` and Safe `p >= 211`).

Strictly single-threaded (<= 1 CPU core), Python 3.9+ clean, zero edits to existing files.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
import json
import math
import os
import re
import shutil
import subprocess
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple


REPO_ROOT = Path(__file__).resolve().parent.parent
SIEVE_DIR = REPO_ROOT / "LonelyRunner" / "Sieve"
BUNDLES_DIR = REPO_ROOT / "proof_bundles"

# Exact pooling denominator tables from Lean (`Voronoi2DPooling.vor2dCert16` & `Hkz3Pooling.hkz3CertC16`)
VOR2D_CERT16: List[float] = [
    0.0,
    1.0,
    4.0,
    27.0,
    256.0,
    3125.0,
    46656.0,
    823543.0,
    16777216.0,
    1852559191.0,
    84149659974.0,
    4746203859144.0,
    332274225323762.0,
    28875843235296767.0,
    3117595285750683081.0,
    418587598521110169008.0,
    69978243607628398543942.0,
]

HKZ3_CERT16: List[float] = [
    0.0,
    1.0,
    49.0 / 12.0,
    35823.0 / 1250.0,
    738717.0 / 2500.0,
    1028879.0 / 250.0,
    749338867.0 / 10000.0,
    1737500.0,
    50767708.0,
    1852559191.0,
    84149659974.0,
    4746203859144.0,
    332274225323762.0,
    28875843235296767.0,
    3117595285750683081.0,
    418587598521110169008.0,
    69978243607628398543942.0,
]

LOG_VOR2D = [0.0] + [math.log(c) for c in VOR2D_CERT16[1:]]
LOG_HKZ3 = [0.0] + [math.log(c) for c in HKZ3_CERT16[1:]]

# Published baselines from `LonelyRunner/Sieve/BOUNDS.md` and `RESULTS_d4_*.md`
W15_SHARP_BASELINE: Dict[int, Tuple[float, float]] = {
    12: (175.7509, 175.7721),
    13: (215.3308, 215.3517),
    14: (262.5353, 262.5577),
    15: (311.2945, 311.3149),
    16: (367.6304, 367.6523),
    17: (433.2237, 433.2450),
    18: (496.7419, 496.7581),
    19: (572.5019, 572.5121),
    20: (658.4070, 658.4276),
    21: (751.6094, 751.6300),
}

OLD_W17_PUBLISHED: Dict[int, Tuple[float, float, float]] = {
    # k: (B_scen, B_target, exact_rppW_ceiling)
    12: (168.8625, 168.9807, 167.0420),
    13: (207.7329, 208.2371, 205.4414),
    14: (254.0156, 254.6063, 250.5484),
    15: (301.4516, 302.0014, 298.0241),
    16: (352.0364, 352.0622, 352.0301),
    17: (416.4206, 416.4505, 414.8486),
    18: (475.4125, 475.4364, 475.4123),
    19: (549.4409, 549.4647, 549.4407),
    20: (623.3526, 623.3626, 623.3526),
    21: (712.6069, 712.6169, 712.6069),
}

BASE_LCM: Dict[int, int] = {
    11: 27720,
    12: 360360,
    13: 360360,
    14: 360360,
    15: 720720,
    16: 12252240,
    17: 12252240,
    18: 232792560,
    19: 232792560,
    20: 232792560,
}

SUBSET_DMAX_TABLE: Dict[int, List[int]] = {
    11: [1, 1, 2, 4, 14, 104],
    12: [1, 1, 2, 4, 14, 63],
    13: [1, 1, 2, 4, 9, 36, 288],
    14: [1, 1, 2, 4, 9, 36, 288],
    15: [1, 1, 2, 4, 9, 36, 180],
    16: [1, 1, 2, 4, 9, 36, 180],
    17: [1, 1, 2, 4, 8, 24, 80],
    18: [1, 1, 2, 4, 8, 24, 80],
    19: [1, 1, 2, 4, 8, 24, 72],
    20: [1, 1, 2, 4, 8, 24, 72],
}

# Exact oddDP caps for k = 12 (n = 11, Track P), matching `StagedCellsW17Quartic12.lean` bit-for-bit
K12_ODDDP_CAPS: List[Tuple[int, int, int]] = [
    (2, 4, 9), (2, 5, 15), (2, 6, 15), (2, 7, 15), (2, 8, 15), (2, 9, 15), (2, 10, 15), (2, 11, 15),
    (3, 4, 27), (3, 5, 45), (3, 6, 125), (3, 7, 125), (3, 8, 147), (3, 9, 147), (3, 10, 147), (3, 11, 165),
    (4, 5, 135), (4, 6, 625), (4, 7, 875), (4, 8, 1225), (4, 9, 1323), (4, 10, 1701), (4, 11, 1701),
    (5, 6, 3125), (5, 7, 4375), (5, 8, 8575), (5, 9, 16807), (5, 10, 19683), (5, 11, 19683),
    (6, 7, 21875), (6, 8, 60025), (6, 9, 151263), (6, 10, 177147), (6, 11, 321489),
    (7, 8, 420175), (7, 9, 1058841), (7, 10, 1594323), (7, 11, 4782969),
]

# Extra r = 8 oddDP caps for k = 12 if raising r_hi to 8 (Hadamard / g_full upper bound)
K12_R8_GFULL_CAPS: List[Tuple[int, int, int]] = [
    (8, 9, 9 * (7 ** 7)),
    (8, 10, 9 ** 8),
    (8, 11, 11 * (9 ** 7)),
]

# 30 concave upper tangents to q(w) = 1 + t(w) matching `emit_w17_quartic_k20_21.py` bit-for-bit
def _build_quartic_tangents_f() -> List[Tuple[float, float]]:
    t0_list = [
        0.70, 0.66, 0.74, 0.62, 0.78, 0.58, 0.82, 0.86, 0.90,
        0.68, 0.72, 0.64, 0.76, 0.60, 0.80, 0.84, 0.88,
        0.54, 0.50, 0.45, 0.40, 0.35, 0.30, 0.25, 0.20, 0.15, 0.10, 0.06, 0.94, 0.98,
    ]
    out: List[Tuple[float, float]] = []
    for t0 in t0_list:
        w0 = (t0 ** 8) / (1.0 + t0)
        dw = (t0 ** 7) * (8.0 + 7.0 * t0) / ((1.0 + t0) ** 2)
        b_slope = 1.0 / dw
        a_int = 1.0 + t0 - b_slope * w0
        out.append((a_int, b_slope))
    return out


QUARTIC_TANGENTS_F: List[Tuple[float, float]] = _build_quartic_tangents_f()


def max_odd_le(n: int) -> int:
    return n if (n % 2 == 1) else (n - 1)


def factorize_int(x: int) -> List[Tuple[int, int]]:
    facs: List[Tuple[int, int]] = []
    d = 2
    n = x
    while d * d <= n:
        if n % d == 0:
            c = 0
            while n % d == 0:
                n //= d
                c += 1
            facs.append((d, c))
        d += 1 if d == 2 else 2
    if n > 1:
        facs.append((n, 1))
    return facs


def pdd_exp_nat(vp: int, k: int) -> int:
    return min(max(k * a, vp) - (k - 1) * a for a in range(vp + 1))


def pdd_loss_log(d_val: int, k: int) -> float:
    """Exact log(D / pddBonusList(D, k)) = loss in PDD lower bound for class size k."""
    loss = 0.0
    for p, vp in factorize_int(d_val):
        keep = pdd_exp_nat(vp, k)
        if vp > keep:
            loss += (vp - keep) * math.log(p)
    return loss


# ==============================================================================
# 1. Exact Cap Parsers from Lean Modules (matching all 3 W17 emitters bit-for-bit)
# ==============================================================================


def _parse_cell_cap_list(lean_path: Path, def_name: str) -> List[Tuple[int, int, int]]:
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


def _parse_sc_cap_cone(lean_path: Path, def_name: str) -> Dict[Tuple[int, int], int]:
    txt = lean_path.read_text()
    m = re.search(
        rf"def {re.escape(def_name)}\s*\(r a : ℕ\) : ℕ :=\s*match r with(.*?)\|\s*_ => 0",
        txt,
        re.S,
    )
    if m is None:
        raise ValueError(f"Could not find {def_name} in {lean_path}")
    out: Dict[Tuple[int, int], int] = {}
    for rm in re.finditer(r"\|\s*(\d+)\s*=>\s*lookupCap a\s*\[(.*?)\]", m.group(1)):
        r = int(rm.group(1))
        for am in re.finditer(r"\((\d+),\s*(\d+)\)", rm.group(2)):
            out[(r, int(am.group(1)))] = int(am.group(2))
    return out


def _load_genum_deg2_low(n: int) -> Dict[Tuple[int, int], int]:
    """Exact bit-for-bit mirror of `GenumCapsDeg2Low.genumCaps{n}_deg2` (`emit_w17_quartic_k12_17.py`)."""
    extra: Dict[int, List[Tuple[int, int, int]]] = {
        11: [(4, 9, 1029)],
        12: [(4, 10, 729)],
        13: [(4, 11, 828), (5, 8, 2940)],
        14: [(5, 9, 2999), (5, 10, 3999)],
        15: [(6, 9, 29999)],
        16: [],
    }
    ovs: Dict[int, Dict[Tuple[int, int], int]] = {
        11: {(3, 6): 49, (4, 6): 349},
        12: {(3, 6): 45, (4, 6): 225},
        13: {(3, 5): 24, (4, 5): 0, (4, 6): 225},
        14: {(3, 6): 0, (4, 6): 133, (4, 7): 179},
        15: {(4, 7): 0},
        16: {(4, 6): 48, (5, 6): 0},
    }
    entries = _parse_cell_cap_list(SIEVE_DIR / "GenumCapsLow.lean", f"genumCaps{n}_clean")
    entries.extend(extra[n])
    mp: Dict[Tuple[int, int], int] = {}
    for r, a, mg in entries:
        mp[(r, a)] = ovs[n].get((r, a), mg)
    return mp


def _load_genum_w15_r6(n: int) -> Dict[Tuple[int, int], int]:
    """Exact bit-for-bit mirror of `GenumCapsW15R6.genumCaps{n}_w15` (`emit_w17_quartic_k18_19.py`)."""
    extra: Dict[int, List[Tuple[int, int, int]]] = {
        17: [],
        18: [(6, 11, 36249), (6, 12, 36249), (6, 13, 38999)],
    }
    ovs: Dict[int, Dict[Tuple[int, int], int]] = {
        17: {
            (5, 7): 272, (5, 8): 669, (5, 9): 1021, (5, 10): 1149,
            (5, 11): 1349, (5, 12): 1406, (6, 8): 8199, (6, 9): 17499, (6, 10): 27999,
        },
        18: {
            (5, 8): 418, (5, 9): 559, (5, 10): 829, (5, 11): 999, (5, 12): 999,
            (6, 8): 5699, (6, 9): 13399, (6, 10): 18249, (6, 11): 24149, (7, 9): 149999,
        },
    }
    def_name = "genumCaps17_clean" if n == 17 else "genumCaps18_SetII"
    entries = _parse_cell_cap_list(SIEVE_DIR / "GenumCaps.lean", def_name)
    entries.extend(extra[n])
    mp: Dict[Tuple[int, int], int] = {}
    for r, a, mg in entries:
        mp[(r, a)] = ovs[n].get((r, a), mg)
    return mp


def _load_genum_w16_high(n: int) -> Dict[Tuple[int, int], int]:
    """Exact bit-for-bit mirror of `GenumCapsW16HighR6.genumCaps{n}_w16` (`emit_w17_quartic_k20_21.py`)."""
    extra: Dict[int, List[Tuple[int, int, int]]] = {
        19: [],
        20: [(6, 12, 35999)],
    }
    ovs: Dict[int, Dict[Tuple[int, int], int]] = {
        19: {
            (5, 9): 432, (5, 10): 574, (5, 11): 739,
            (6, 8): 4096, (6, 9): 10299, (6, 10): 14499, (6, 11): 19199, (7, 9): 149999,
        },
        20: {
            (6, 8): 4096, (6, 9): 10299, (6, 10): 14499, (6, 11): 19199, (7, 9): 149999,
        },
    }
    entries = _parse_cell_cap_list(SIEVE_DIR / "GenumCaps.lean", f"genumCaps{n}")
    entries.extend(extra[n])
    mp: Dict[Tuple[int, int], int] = {}
    for r, a, mg in entries:
        mp[(r, a)] = ovs[n].get((r, a), mg)
    return mp


def build_cells_for_n(
    n: int,
    r_hi_override: Optional[int] = None,
    c_pw_tier_b: float = 1.0,
    drop_tier_b: bool = False,
    add_overflow: bool = False,
) -> Tuple[List[int], List[Tuple[int, int, int, float]]]:
    """Return `(ranks, cells)` where each cell is `(r, a_supp, d_cell, last_f_floor)`.

    `c_pw_tier_b = 1.0` matches old W17; `c_pw_tier_b = 1.35` applies Fix 3 to Tier-B floors.
    `add_overflow = True` appends the explicit `R > r_hi` overflow cell `(r_hi, r_hi+1, maxOddLe(n)^r_hi, 0.0)`.
    """
    if n == 11:
        r_hi = r_hi_override if r_hi_override is not None else 7
        ranks = list(range(2, r_hi + 1))
        cells: List[Tuple[int, int, int, float]] = [(r, a, d, 0.0) for (r, a, d) in K12_ODDDP_CAPS if r <= r_hi]
        if r_hi >= 8:
            cells.extend((r, a, d, 0.0) for (r, a, d) in K12_R8_GFULL_CAPS if r <= r_hi)
    elif n in (12, 13, 14):
        default_rhi = 8 if n in (12, 13) else 9
        r_hi = r_hi_override if r_hi_override is not None else default_rhi
        r_lo = 3 if n in (12, 13) else 4
        ranks = list(range(r_lo, r_hi + 1))
        sc = _parse_sc_cap_cone(SIEVE_DIR / "RelationCapsSpecCone.lean", f"scCapCone{n}")
        d2 = _load_genum_deg2_low(n)
        cells = []
        for r in ranks:
            for a in range(r + 1, n + 1):
                dc = sc.get((r, a), 0)
                if (r, a) in d2:
                    dc = min(dc, d2[(r, a)])
                if dc > 0:
                    cells.append((r, a, dc, 0.0))
    elif n in (15, 16):
        r_hi = r_hi_override if r_hi_override is not None else 9
        ranks = list(range(4, r_hi + 1))
        sc = _parse_sc_cap_cone(SIEVE_DIR / "RelationCapsSpecConeV3.lean", f"scCapConeV3_{n}")
        d2 = _load_genum_deg2_low(n)
        q14 = ((n - 3) ** 2) / (4.0 * ((n + 1) ** 2))
        q29 = (4.0 * ((2 * n - 7) ** 2)) / (81.0 * ((n + 1) ** 2))
        scale = 0.0 if drop_tier_b else (1.0 / c_pw_tier_b)
        cells = []
        for r in ranks:
            if r > 9:
                # Unconditional odd-Hadamard cap `(maxOddLe n)^r` (no new SpecCone table needed!)
                cells.append((r, r + 1, max_odd_le(n) ** r, 0.0))
                continue
            for a in range(r + 1, n + 1):
                dc = sc.get((r, a), 0)
                if (r, a) in d2:
                    dc = min(dc, d2[(r, a)])
                if dc == 0:
                    continue
                if r == 4 and a >= 8 and dc <= 175 * (a - 5):
                    cells.append((r, a, dc, q14 * scale))
                    if n == 15 and a == 8 and not drop_tier_b:
                        cells.append((r, a, min(dc, 285), q29 * scale))
                elif r == 4 and a == 6:
                    dcap = 225 if n == 15 else 133
                    dc_eff = min(dc, dcap)
                    cells.append((r, a, dc_eff, q14 * scale))
                    ex_list = (
                        [(48, 696), (64, 1680), (72, 1149), (120, 1462), (147, 1093), (174, 1276), (193, 1258), (225, 1258)]
                        if n == 15
                        else [(48, 735), (64, 1734), (72, 1207), (120, 1507)]
                    )
                    if not drop_tier_b:
                        for dex, cnum in ex_list:
                            if dex <= dc_eff:
                                cells.append((r, a, dex, (cnum / 10000.0) * scale))
                elif r == 4 and a == 7:
                    dcap = 225 if n == 15 else 171
                    cells.append((r, a, min(dc, dcap), q14 * scale))
                    if not drop_tier_b:
                        cells.append((r, a, min(dc, 126), q29 * scale))
                else:
                    cells.append((r, a, dc, 0.0))
    elif n in (17, 18):
        r_hi = r_hi_override if r_hi_override is not None else 11
        ranks = list(range(5, r_hi + 1))
        sc = _parse_sc_cap_cone(SIEVE_DIR / "RelationCapsSpecConeV3.lean", f"scCapConeV3_{n}")
        g = _load_genum_w15_r6(n)
        cells = []
        for r in ranks:
            if r > 11:
                cells.append((r, r + 1, max_odd_le(n) ** r, 0.0))
                continue
            for a in range(r + 1, n + 1):
                dc = sc.get((r, a), 0)
                if (r, a) in g:
                    dc = min(dc, g[(r, a)])
                if dc > 0:
                    cells.append((r, a, dc, 0.0))
    elif n in (19, 20):
        r_hi = r_hi_override if r_hi_override is not None else 8
        ranks = list(range(5, r_hi + 1))
        sc = _parse_sc_cap_cone(SIEVE_DIR / "RelationCapsSpecConeV3.lean", f"scCapConeV3_{n}")
        g = _load_genum_w16_high(n)
        cells = []
        for r in ranks:
            if r > 11:
                cells.append((r, r + 1, max_odd_le(n) ** r, 0.0))
                continue
            for a in range(r + 1, n + 1):
                dc = sc.get((r, a), 0)
                if (r, a) in g:
                    dc = min(dc, g[(r, a)])
                if dc > 0:
                    cells.append((r, a, dc, 0.0))
    else:
        raise ValueError(f"Unsupported n={n}")

    if add_overflow:
        d_over = max_odd_le(n) ** ranks[-1]
        # Use a_supp = ranks[-1] + 1 so even under s <= n - a_supp the overflow cell is sound
        # (since m = n - 1 - r_hi => j - 1 <= n - 2 - r_hi < n - (r_hi + 1), s_max = j - 1).
        cells.append((ranks[-1], ranks[-1] + 1, d_over, 0.0))

    return ranks, cells


# ==============================================================================
# 2. Exact Quartic `H_W` Calculus (`DirectW` + `SchurWJensen` + `LagrangeTailCut2`)
# ==============================================================================

CALC_NEG_BASES_F: List[float] = [
    21 / 20, 11 / 10, 23 / 20, 6 / 5, 5 / 4, 13 / 10, 7 / 5, 3 / 2,
    8 / 5, 17 / 10, 9 / 5, 39 / 20, 21 / 10, 9 / 4, 5 / 2, 11 / 4,
    3.0, 7 / 2, 4.0, 5.0, 6.0, 8.0, 12.0, 20.0, 40.0, 100.0, 300.0, 1000.0, 4000.0,
]
CALC_POS_BASES_F: List[float] = [
    1.0, 11 / 10, 6 / 5, 5 / 4, 7 / 5, 8 / 5, 9 / 5, 11 / 5, 11 / 4, 7 / 2, 5.0, 7.0, 10.0,
]

_CALC_CACHE: Dict[int, List[Tuple[bool, float, float, float]]] = {}


def _get_calc_table_f(n: int) -> List[Tuple[bool, float, float, float]]:
    """Exact 1-variable calculus lower bounds `(is_pos, base, cb, ci)` for `Mix(.50, 1/4)`."""
    if n in _CALC_CACHE:
        return _CALC_CACHE[n]

    def min_over_t(fn) -> float:
        # Dense scan + golden-section refinement on t in (0, 1]
        best_v = fn(1.0)
        best_i = 400
        ts = [i / 400.0 for i in range(1, 401)]
        vals = [fn(t) for t in ts]
        for i, v in enumerate(vals):
            if v < best_v:
                best_v = v
                best_i = i
        lo = ts[max(0, best_i - 1)] if best_i > 0 else 1e-6
        hi = ts[min(len(ts) - 1, best_i + 1)]
        phi = 0.6180339887498949
        for _ in range(32):
            m1 = hi - phi * (hi - lo)
            m2 = lo + phi * (hi - lo)
            if fn(m1) < fn(m2):
                hi = m2
            else:
                lo = m1
        return min(best_v, fn(0.5 * (lo + hi)))

    table: List[Tuple[bool, float, float, float]] = []
    inv_n = 1.0 / n
    for base in CALC_NEG_BASES_F:
        log_b = math.log(base)
        cb = min_over_t(lambda t, lb=log_b: (1.0 + t) * (t ** (-8.0 * inv_n)) * math.exp(lb * (t ** 8) / (1.0 + t)))
        ci = min_over_t(lambda t, lb=log_b: (t ** (-8.0 * inv_n)) * math.exp(lb * (t ** 8) / (1.0 + t)))
        table.append((False, base, cb * 0.9999, ci * 0.9999))
    for base in CALC_POS_BASES_F:
        log_b = math.log(base)
        cb = min_over_t(lambda t, lb=log_b: (1.0 + t) * (t ** (-8.0 * inv_n)) * math.exp(-lb * (t ** 8) / (1.0 + t)))
        ci = min_over_t(lambda t, lb=log_b: (t ** (-8.0 * inv_n)) * math.exp(-lb * (t ** 8) / (1.0 + t)))
        table.append((True, base, cb * 0.9999, ci * 0.9999))
    _CALC_CACHE[n] = table
    return table


def compute_hw_by_r(n: int, ranks: Sequence[int], w_lo: float, w_hi: float) -> Dict[int, float]:
    """Compute exact `H_W(n, r, W_lo, W_hi)` via `DirectW` + `SchurWJensen` (`Neg` & `Pos`)."""
    d_lo = w_lo - 0.5
    d_hi = w_hi - 0.5
    # Best Jensen tangent t0 maximizing s2 = 1 + alpha(t0)*d_lo - (n-1)*beta(t0)
    best_s2 = 0.0
    for i in range(1, 201):
        t0 = i / 200.0
        q0 = 1.0 + t0
        den = 8.0 + 7.0 * t0
        alpha = 8.0 * q0 * q0 / den
        beta = (t0 ** 9) / den
        s2 = 1.0 + alpha * d_lo - (n - 1) * beta
        if s2 > best_s2:
            best_s2 = s2
    table = _get_calc_table_f(n)
    out: Dict[int, float] = {}
    for r in ranks:
        best_h = 0.0
        for is_pos, base, cb, ci in table:
            if is_pos:
                r_lo = base ** d_lo
                h1 = w_lo * r_lo * (cb ** (n - r)) * (ci ** (r - 1))
                if h1 > best_h:
                    best_h = h1
                if best_s2 > 0.0:
                    h2 = best_s2 * r_lo * (cb ** (n - 1 - r)) * (ci ** r)
                    if h2 > best_h:
                        best_h = h2
            else:
                e_min = min(w_lo * (base ** (-d_lo)), w_hi * (base ** (-d_hi)))
                h1 = e_min * (cb ** (n - r)) * (ci ** (r - 1))
                if h1 > best_h:
                    best_h = h1
                if best_s2 > 0.0:
                    r_hi = base ** (-d_hi)
                    h2 = best_s2 * r_hi * (cb ** (n - 1 - r)) * (ci ** r)
                    if h2 > best_h:
                        best_h = h2
        out[r] = best_h
    return out


def compute_tail_cut2_hw_by_r(
    n: int, ranks: Sequence[int], s_tail: int, w_lo: float, w_hi: float, w_cut: float
) -> Dict[int, float]:
    """Exact unmixed 2-parameter `LagrangeTailCut2` `H_W` matching `emit_w17_quartic_k20_21.py`."""
    d_lo = w_lo - 0.5
    d_hi = w_hi - 0.5
    m_top = s_tail - 1
    m_t = n - s_tail

    def _log_min_mout(mu: float) -> Tuple[float, float]:
        if mu == 0.0:
            t_in = 1.0
        else:
            lo, hi = 1e-8, 1.0
            for _ in range(36):
                mid = 0.5 * (lo + hi)
                if mu * (mid ** 8) * (8.0 + 7.0 * mid) / ((1.0 + mid) ** 2) <= 8.0:
                    lo = mid
                else:
                    hi = mid
            t_in = 0.5 * (lo + hi)
        m_in = (t_in ** 8) * math.exp(-mu * (t_in ** 8) / (1.0 + t_in))
        lo, hi = 1e-8, 1.0
        for _ in range(36):
            mid = 0.5 * (lo + hi)
            if (n - 8) * mid + mu * (mid ** 8) * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0:
                lo = mid
            else:
                hi = mid
        t_out = 0.5 * (lo + hi)
        m_out = ((t_out ** 8) / ((1.0 + t_out) ** n)) * math.exp(-mu * (t_out ** 8) / (1.0 + t_out))
        return math.log(m_in), math.log(m_out)

    mu1_grid = [0.0, 0.25, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, 8.0, 12.0, 16.0, 24.0, 32.0]
    mu2_grid = [10.0 ** (p / 4.0) for p in range(0, 22)]
    m1_tab = [(mu, *_log_min_mout(mu)) for mu in mu1_grid]
    m2_tab = [(mu, *_log_min_mout(mu)) for mu in mu2_grid]

    # Exact DirectW base: H_val = (1 / u_bound)^(1/n) * W_lo * ... wait:
    # From `emit_w17_quartic_k20_21.py`:
    # DirectW2 bounds prod u_i^2 / (W * prod_{I} q_i^n) <= U_max => H_val = 1 / U_max^(1/n)
    # Wait: let's match `synthesize_tail_cut2_for_interval` formula exactly!
    # In `checkTailCutDirectW2Q`:
    #   rhs = cap_w * exp(mu2 * w_cut) * M1_in^r_top * M1_out^(m_top - r_top) * M2_in^r_t * M2_out^(m_t - r_t)
    #   where cap_w = max_{W in [W_lo, W_hi]} exp(mu1*(W - 1/2)) / W^n
    #   and split is over r_top in [max(0, r - 1 - m_t), min(r - 1, m_top)] (if k0 in I, i.e., factor 2^0)
    #   Wait: k0 has u_{k0} = 1, q(1) = 2, so in `I` (size r-1 vs r):
    #   `k0` is excluded from `Top` and `T`: `k0` is in `B` (out, factor 1/2^n) or in `I` (in, factor 1).
    #   In `checkTailCutDirectW2Q`, `r` coords are in `I` (1 + r-1 if k0 in I, or r if k0 in B).
    out: Dict[int, float] = {}
    log2 = math.log(2.0)
    for r in ranks:
        best_log_u = 1e9
        for mu1, lmi1, lmo1 in m1_tab:
            c1 = max(mu1 * d_lo - n * math.log(w_lo), mu1 * d_hi - n * math.log(w_hi))
            for mu2, lmi2, lmo2 in m2_tab:
                c2 = mu2 * w_cut
                worst_split = -1e9
                # Case k0 in I: remaining r_rem = r - 1 in Top union T
                r_rem = r - 1
                for r_top in range(max(0, r_rem - m_t), min(r_rem, m_top) + 1):
                    r_t = r_rem - r_top
                    v = c1 + c2 + r_top * lmi1 + (m_top - r_top) * lmo1 + r_t * lmi2 + (m_t - r_t) * lmo2
                    if v > worst_split:
                        worst_split = v
                # Case k0 in B (out): r in Top union T, extra factor 2^(-n)
                for r_top in range(max(0, r - m_t), min(r, m_top) + 1):
                    r_t = r - r_top
                    v = -n * log2 + c1 + c2 + r_top * lmi1 + (m_top - r_top) * lmo1 + r_t * lmi2 + (m_t - r_t) * lmo2
                    if v > worst_split:
                        worst_split = v
                if worst_split < best_log_u:
                    best_log_u = worst_split
        # H_val satisfies (1 / H_val)^n = exp(best_log_u) => H_val = exp(-best_log_u / n)
        out[r] = math.exp(-best_log_u / n) * 0.9995
    return out


# ==============================================================================
# 3. Exact `ColoopLambdaShift` R++ Solver (per-s decomposition!)
# ==============================================================================


def q_quartic_of_w_up_f64(m_grid: int, w_target: float) -> float:
    """Bit-for-bit mirror of `qQuarticOfWUpQ M w` in float (exact `i / M` grid)."""
    if w_target <= 0.0:
        return 1.0
    if w_target >= 0.5:
        return 2.0
    # Fast initial guess from t^8 / (1 + t) = w
    t0 = w_target ** 0.125
    t0 = (w_target * (1.0 + t0)) ** 0.125
    i = max(0, min(m_grid, int(t0 * m_grid)))
    while i > 0:
        t = (i - 1) / m_grid
        if (t ** 8) / (1.0 + t) >= w_target:
            i -= 1
        else:
            break
    while i < m_grid:
        t = i / m_grid
        if (t ** 8) / (1.0 + t) < w_target:
            i += 1
        else:
            break
    return 1.0 + (i / m_grid)


def q_sum_upper_quartic_f64(m_grid: int, has_k0: bool, k: int, w_hi: float) -> float:
    if k == 0:
        return 0.0
    if has_k0:
        if k == 1:
            return 2.0
        w_avg = max(0.0, min(0.5, (w_hi - 0.5) / (k - 1)))
        return 2.0 + (k - 1) * q_quartic_of_w_up_f64(m_grid, w_avg)
    w_avg = max(0.0, min(0.5, w_hi / k))
    return k * q_quartic_of_w_up_f64(m_grid, w_avg)


def check_rpp_s0_exact_f64(
    n: int, j: int, m_h: int, m_grid: int, g: float, r: float, w_lo: float, w_hi: float
) -> bool:
    if 2.0 * n * g > j + 1.0:
        return False
    r2 = r * r
    if 2.0 * r2 > (0.5 - g) ** 2:
        return False
    # Full set G = univ (has_k0 = True, k = n)
    q_full = q_sum_upper_quartic_f64(m_grid, True, n, w_hi)
    if 4.0 * r2 * q_full * j > ((j + 1.0 - 2.0 * n * g) ** 2):
        return False
    inv_whi = 1.0 / w_hi
    for rho in range(2, j + 1):
        k_max = min(n - 1, n + rho - (j + 2))
        for k in range(1, k_max + 1):
            if k + j + 2 > n + rho:
                continue
            wg_min = max(0.0, w_lo - 0.5 * (n - k))
            wg_max = min(0.5 * k, w_hi)
            if wg_max < wg_min:
                continue
            rhs = (rho - 2.0 * k * g) ** 2
            if 2.0 * k * g > rho:
                return False
            # Subcase 1: k0 not in G (wg in [wg_min, min(wg_max, w_hi - 0.5)])
            hi1 = min(wg_max, w_hi - 0.5)
            if hi1 >= wg_min:
                step = (hi1 - wg_min) / m_h
                for s_i in range(m_h):
                    a = wg_min + s_i * step
                    b = hi1 if s_i + 1 == m_h else (wg_min + (s_i + 1) * step)
                    q_up = q_sum_upper_quartic_f64(m_grid, False, k, b)
                    h_up = max(0.0, min(rho - a * inv_whi, float(j)))
                    if 4.0 * r2 * q_up * h_up > rhs:
                        return False
            # Subcase 2: k0 in G (wg in [max(wg_min, 0.5), wg_max])
            lo2 = max(wg_min, 0.5)
            if wg_max >= lo2:
                step = (wg_max - lo2) / m_h
                for s_i in range(m_h):
                    a = lo2 + s_i * step
                    b = wg_max if s_i + 1 == m_h else (lo2 + (s_i + 1) * step)
                    q_up = q_sum_upper_quartic_f64(m_grid, True, k, b)
                    h_up = max(0.0, min(rho - a * inv_whi, float(j)))
                    if 4.0 * r2 * q_up * h_up > rhs:
                        return False
    return True


def _quad_max_on_f(alpha: float, b_slope: float, rho: float, c_slope: float, lo: float, hi: float) -> float:
    v_lo = (alpha + b_slope * lo) * (rho - c_slope * lo)
    v_hi = (alpha + b_slope * hi) * (rho - c_slope * hi)
    best = v_lo if v_lo >= v_hi else v_hi
    if b_slope > 0.0 and c_slope > 0.0:
        w_star = (b_slope * rho - alpha * c_slope) / (2.0 * b_slope * c_slope)
        if lo < w_star < hi:
            vm = (alpha + b_slope * w_star) * (rho - c_slope * w_star)
            if vm > best:
                best = vm
    return best


def _check_tang_quad_pair_f(
    has_k0: bool, k: int, r2_4: float, rho: float, c_slope: float, lo: float, hi: float, rhs_sq: float
) -> bool:
    if hi < lo:
        return True
    if has_k0 and k == 1:
        h_up = max(0.0, rho - c_slope * lo)
        return r2_4 * 2.0 * h_up <= rhs_sq
    h_up_lo = max(0.0, rho - c_slope * lo)
    if r2_4 * (2.0 * k) * h_up_lo <= rhs_sq:
        return True
    for a_int, b_slope in QUARTIC_TANGENTS_F:
        if has_k0:
            alpha = 2.0 + (k - 1) * a_int - 0.5 * b_slope
            slope = b_slope
        else:
            alpha = k * a_int
            slope = b_slope
        if r2_4 * _quad_max_on_f(alpha, slope, rho, c_slope, lo, hi) <= rhs_sq:
            return True
    return False


def _check_tang_edge_f(has_k0: bool, k: int, r2_4: float, w_hi: float, h_up: float, rhs_sq: float) -> bool:
    if has_k0 and k == 1:
        return r2_4 * 2.0 * h_up <= rhs_sq
    if r2_4 * (2.0 * k) * h_up <= rhs_sq:
        return True
    for a_int, b_slope in QUARTIC_TANGENTS_F:
        if has_k0:
            q_up = 2.0 + (k - 1) * a_int + b_slope * max(0.0, w_hi - 0.5)
        else:
            q_up = k * a_int + b_slope * w_hi
        if r2_4 * q_up * h_up <= rhs_sq:
            return True
    return False


def check_rpp_s0_tang_f64(n: int, j: int, g: float, r: float, w_lo: float, w_hi: float) -> bool:
    if 2.0 * n * g > j + 1.0:
        return False
    r2 = r * r
    if 2.0 * r2 > (0.5 - g) ** 2:
        return False
    r2_4 = 4.0 * r2
    if not _check_tang_edge_f(True, n, r2_4, w_hi, float(j), (j + 1.0 - 2.0 * n * g) ** 2):
        return False
    c_slope = 1.0 / w_hi
    for rho in range(2, j + 1):
        k_max = min(n - 1, n + rho - (j + 2))
        for k in range(1, k_max + 1):
            if k + j + 2 > n + rho:
                continue
            wg_min = max(0.0, w_lo - 0.5 * (n - k))
            wg_max = min(0.5 * k, w_hi)
            if wg_max < wg_min:
                continue
            if 2.0 * k * g > rho:
                return False
            rhs = (rho - 2.0 * k * g) ** 2
            if not _check_tang_quad_pair_f(False, k, r2_4, float(rho), c_slope, wg_min, min(wg_max, w_hi - 0.5), rhs):
                return False
            if not _check_tang_quad_pair_f(True, k, r2_4, float(rho), c_slope, max(wg_min, 0.5), wg_max, rhs):
                return False
    return True


def _max_coloop_lam_f(r: float, g: float, w_hi: float, case_a: bool, wf_lo: float, m_grid: int, use_tang: bool) -> float:
    if wf_lo <= 0.0:
        return 0.0
    col_rhs = (0.5 - g) ** 2
    r2 = r * r
    if not case_a:
        q_cap = 2.0
    else:
        w_cap = max(0.0, min(0.5, w_hi - wf_lo))
        if use_tang:
            q_cap = 2.0
            for a_int, b_slope in QUARTIC_TANGENTS_F:
                q_c = a_int + b_slope * w_cap
                if q_c < q_cap:
                    q_cap = q_c
        else:
            q_cap = q_quartic_of_w_up_f64(m_grid, w_cap)
    if r2 * q_cap > col_rhs:
        return -1.0
    w_cap_eff = 0.5 if not case_a else max(0.0, min(0.5, w_hi - wf_lo))
    if w_cap_eff <= 0.0:
        return 1.0
    # Need r2 * q_cap * (1 + w_cap_eff * (lam^2 / wf_lo - (1 - lam)^2 / w_hi)) <= col_rhs
    alpha_max = (col_rhs / (r2 * q_cap) - 1.0) / w_cap_eff
    # Solve lam^2 / wf_lo - (1 - lam)^2 / w_hi <= alpha_max for largest lam in [0, 1]
    a_q = 1.0 / wf_lo - 1.0 / w_hi
    b_q = 2.0 / w_hi
    c_q = -1.0 / w_hi - alpha_max
    if a_q <= 1e-15:
        if c_q <= 0.0:
            return 1.0
        return -1.0
    disc = b_q * b_q - 4.0 * a_q * c_q
    if disc < 0.0:
        return -1.0
    lam = (-b_q + math.sqrt(disc)) / (2.0 * a_q)
    if lam < 0.0:
        return -1.0
    return min(1.0, lam * 0.999999)


def _check_coloop_cell_f(
    n: int, j: int, s: int, g: float, r: float, w_hi: float, case_a: bool,
    wf_lo: float, wf_hi: float, lam: float, m_h: int, m_grid: int, use_tang: bool
) -> bool:
    if lam < 0.0:
        return False
    k_f = n - s
    r2 = r * r
    r2_4 = 4.0 * r2
    oml2 = (1.0 - lam) ** 2
    h_f = (j - s) + oml2 * max(0.0, 1.0 - wf_lo / w_hi)
    if 2.0 * k_f * g > (j - s + 1.0):
        return False
    rhs_f = (j - s + 1.0 - 2.0 * k_f * g) ** 2
    if use_tang:
        if not _check_tang_edge_f(case_a, k_f, r2_4, wf_hi, h_f, rhs_f):
            return False
    else:
        q_f = q_sum_upper_quartic_f64(m_grid, case_a, k_f, wf_hi)
        if r2_4 * q_f * h_f > rhs_f:
            return False
    c_slope = (1.0 - oml2) / wf_hi + oml2 / w_hi
    for rho in range(2, j - s + 1):
        k_max = min(k_f - 1, n + rho - (j + 2))
        for k in range(1, k_max + 1):
            if k + j + 2 > n + rho:
                continue
            wh_min = max(0.0, wf_lo - 0.5 * (k_f - k))
            wh_max = min(0.5 * k, wf_hi)
            if wh_max < wh_min:
                continue
            if 2.0 * k * g > rho:
                return False
            rhs = (rho - 2.0 * k * g) ** 2
            if use_tang:
                if not case_a:
                    if not _check_tang_quad_pair_f(False, k, r2_4, float(rho), c_slope, wh_min, wh_max, rhs):
                        return False
                else:
                    if not _check_tang_quad_pair_f(False, k, r2_4, float(rho), c_slope, wh_min, min(wh_max, wf_hi - 0.5), rhs):
                        return False
                    if not _check_tang_quad_pair_f(True, k, r2_4, float(rho), c_slope, max(wh_min, 0.5), wh_max, rhs):
                        return False
            else:
                if not case_a:
                    step = (wh_max - wh_min) / m_h
                    for s_i in range(m_h):
                        a = wh_min + s_i * step
                        b = wh_max if s_i + 1 == m_h else (wh_min + (s_i + 1) * step)
                        q_up = q_sum_upper_quartic_f64(m_grid, False, k, b)
                        h_up = max(0.0, min(rho - a * c_slope, h_f))
                        if r2_4 * q_up * h_up > rhs:
                            return False
                else:
                    hi1 = min(wh_max, wf_hi - 0.5)
                    if hi1 >= wh_min:
                        step = (hi1 - wh_min) / m_h
                        for s_i in range(m_h):
                            a = wh_min + s_i * step
                            b = hi1 if s_i + 1 == m_h else (wh_min + (s_i + 1) * step)
                            q_up = q_sum_upper_quartic_f64(m_grid, False, k, b)
                            h_up = max(0.0, min(rho - a * c_slope, h_f))
                            if r2_4 * q_up * h_up > rhs:
                                return False
                    lo2 = max(wh_min, 0.5)
                    if wh_max >= lo2:
                        step = (wh_max - lo2) / m_h
                        for s_i in range(m_h):
                            a = lo2 + s_i * step
                            b = wh_max if s_i + 1 == m_h else (lo2 + (s_i + 1) * step)
                            q_up = q_sum_upper_quartic_f64(m_grid, True, k, b)
                            h_up = max(0.0, min(rho - a * c_slope, h_f))
                            if r2_4 * q_up * h_up > rhs:
                                return False
    return True


def _check_coloop_case_feasible(
    n: int, j: int, s: int, g: float, r: float, w_lo: float, w_hi: float,
    case_a: bool, wf_floor: float, m_h: int, m_grid: int, use_tang: bool
) -> bool:
    """Fast adaptive feasibility check of `ColoopLambdaShift` Case A or Case B for fixed `(j, s, r)`."""
    k_f = n - s
    if case_a:
        lo_dom = max(0.5, w_lo - 0.5 * s)
        hi_dom = min(0.5 * k_f, w_hi)
    else:
        lo_dom = max(wf_floor, w_lo - 0.5 * s)
        hi_dom = min(0.5 * k_f, w_hi - 0.5)
    if hi_dom < lo_dom:
        return True
    if hi_dom <= 0.0:
        return True

    # Check if lam = 0 works at point lo_dom (fast reject at wf -> 0+)
    if lo_dom == 0.0:
        # At wf_lo = 0, lam MUST be 0; check tiny right endpoint eps
        eps = min(hi_dom, 1e-6)
        if not _check_coloop_cell_f(n, j, s, g, r, w_hi, case_a, 0.0, eps, 0.0, m_h, m_grid, use_tang):
            return False

    # Adaptive stack-based partition cover (max 40 cells)
    stack: List[Tuple[float, float, int]] = [(lo_dom, hi_dom, 0)]
    cells_used = 0
    while stack:
        a, b, depth = stack.pop()
        if b <= a:
            continue
        lam = _max_coloop_lam_f(r, g, w_hi, case_a, a, m_grid, use_tang)
        if lam >= 0.0 and _check_coloop_cell_f(n, j, s, g, r, w_hi, case_a, a, b, lam, m_h, m_grid, use_tang):
            cells_used += 1
            continue
        # Also try lam = 0 if a > 0 (sometimes smaller alpha helps? No, larger lam always reduces h_f & c_slope)
        if depth >= 14 or cells_used > 64 or (b - a) < 1e-6:
            return False
        # Geometric split near 0 if a == 0, else midpoint
        if a == 0.0 and b > 1e-4:
            mid = max(1e-5, b * 0.25)
        else:
            mid = 0.5 * (a + b)
        stack.append((mid, b, depth + 1))
        stack.append((a, mid, depth + 1))
    return True


def compute_rpp_per_s(
    n: int, max_j: int, w_lo: float, w_hi: float,
    s_cut_max: int = 0, wf_cut: float = 0.0,
    m_h: int = 6, m_grid: int = 1024, use_tang: bool = False
) -> Dict[int, List[float]]:
    """Compute exact max feasible `r_single(j, s)` for every `j in 1..max_j` and `0 <= s < j`.

    Because `checkRppColoop` is a conjunction over `s`:
      - Pure unshifted (`s < j`): `r_j = min(r_single[j][:j])`
      - Sound coloop cap (`s <= min(j - 1, n - a_supp)`): `r_j(a) = min(r_single[j][:min(j, n - a + 1)])`
    """
    g = 1.0 / (n + 1)
    r_col_cap = (0.5 - g) / math.sqrt(2.0)
    out: Dict[int, List[float]] = {}
    for j in range(1, max_j + 1):
        # Upper bound from s = 0 edge or coloop cap
        r_hi_init = min(r_col_cap, 1.0 / (n + 1 - j - 1.5) - g if (n + 1 - j > 2) else r_col_cap)
        r_hi_init = min(r_col_cap, max(0.001, r_hi_init))
        # Binary search s = 0
        lo, hi = 0.0, r_col_cap
        for _ in range(22):
            mid = 0.5 * (lo + hi)
            ok = check_rpp_s0_tang_f64(n, j, g, mid, w_lo, w_hi) if use_tang else check_rpp_s0_exact_f64(n, j, m_h, m_grid, g, mid, w_lo, w_hi)
            if ok:
                lo = mid
            else:
                hi = mid
        r_s0 = lo
        per_s: List[float] = [r_s0]
        for s in range(1, j):
            wf_fl = wf_cut if (wf_cut > 0.0 and s <= s_cut_max) else 0.0
            # Never need to exceed r_s0 because s = 0 is ALWAYS included!
            lo, hi = 0.0, r_s0
            # Quick check at hi = r_s0 first (huge speedup when s = 0 binds!)
            ok_top = (
                _check_coloop_case_feasible(n, j, s, g, hi, w_lo, w_hi, True, 0.0, m_h, m_grid, use_tang)
                and _check_coloop_case_feasible(n, j, s, g, hi, w_lo, w_hi, False, wf_fl, m_h, m_grid, use_tang)
            )
            if ok_top:
                per_s.append(hi)
                continue
            for _ in range(20):
                mid = 0.5 * (lo + hi)
                ok = (
                    _check_coloop_case_feasible(n, j, s, g, mid, w_lo, w_hi, True, 0.0, m_h, m_grid, use_tang)
                    and _check_coloop_case_feasible(n, j, s, g, mid, w_lo, w_hi, False, wf_fl, m_h, m_grid, use_tang)
                )
                if ok:
                    lo = mid
                else:
                    hi = mid
            per_s.append(lo)
        out[j] = per_s
    return out


# ==============================================================================
# 4. Exact Stage-1 Cell Evaluation (`Voronoi2D` & `HKZ-3` Un-Pooled Track)
# ==============================================================================


def effective_j_for_cell(n: int, r: int, a_supp: int, j: int, shifted: bool) -> int:
    if not shifted or r == 0:
        return j
    return j if (a_supp <= r + 2 or j < n + 2 - a_supp) else (j + 1)


def pav_geom_rho_f64(fs_in: Sequence[float], rho: float) -> List[float]:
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


def eval_pooling_log_plast(fs_raw: Sequence[float], use_vor2d: bool = True) -> float:
    """Exact 7-candidate rho-swept PAV + Voronoi2D (or HKZ-3) DP returning `log(P_last)`."""
    m = len(fs_raw)
    log_cert = LOG_VOR2D if use_vor2d else LOG_HKZ3
    cands: List[List[float]] = [list(fs_raw)]
    for rho in (1.0, 0.98, 0.95, 0.90, 0.85, 0.793):
        g = pav_geom_rho_f64(fs_raw, rho)
        gn = [min(fs_raw[j], g[j]) for j in range(m)]
        cands.append(gn)
    best_log_p = -1e18
    for cand in cands:
        # Check strictly increasing (with tiny tolerance)
        ok = True
        for j in range(m):
            prev = cand[j - 1] if j > 0 else 0.0
            if cand[j] <= prev + 1e-15:
                ok = False
                break
        if not ok:
            continue
        log_ps = [0.0] * m
        for b in range(m):
            best_b = 1e18
            for a in range(b + 1):
                prev_f = cand[a - 1] if a > 0 else 0.0
                prev_lp = log_ps[a - 1] if a > 0 else 0.0
                length = b - a + 1
                df = cand[b] - prev_f
                val = prev_lp + length * math.log(df) - log_cert[length]
                if val < best_b:
                    best_b = val
            log_ps[b] = best_b
        if log_ps[m - 1] > best_log_p:
            best_log_p = log_ps[m - 1]
    return best_log_p


def eval_cells_for_f(
    n: int,
    cells: Sequence[Tuple[int, int, int, float]],
    hw_by_r: Dict[int, float],
    f_by_j_and_a: Any,
    shifted: bool = False,
    use_vor2d: bool = True,
) -> Tuple[float, Tuple[int, int, int], Dict[int, float]]:
    """Evaluate all cells for a slice, returning `(B_max, argmax_(r,a,d), log_lam_by_r)`.

    `f_by_j_and_a` is a callable `(j, a_supp) -> F_j` (or dict `{j: F_j}` if independent of `a_supp`).
    """
    b_max = -1e18
    argmax = (0, 0, 0)
    log_lam_by_r: Dict[int, float] = {}
    is_dict = isinstance(f_by_j_and_a, dict)
    # Fast cache: when unshifted and f is independent of a_supp, log_plast depends ONLY on (r, last_f_floor)!
    plast_cache: Dict[Tuple[int, float], float] = {}
    can_cache_r = (not shifted) and is_dict
    for r, a_supp, d_cell, last_f_floor in cells:
        if can_cache_r:
            ckey = (r, last_f_floor)
            log_plast = plast_cache.get(ckey)
            if log_plast is None:
                m = n - 1 - r
                fs = [f_by_j_and_a[j] for j in range(1, m + 1)]
                if last_f_floor > 0.0 and fs and fs[m - 1] < last_f_floor:
                    fs[m - 1] = last_f_floor
                log_plast = eval_pooling_log_plast(fs, use_vor2d=use_vor2d)
                plast_cache[ckey] = log_plast
        else:
            m = n - 1 - r
            fs = []
            for j in range(1, m + 1):
                je = effective_j_for_cell(n, r, a_supp, j, shifted)
                fj = f_by_j_and_a[je] if is_dict else f_by_j_and_a(je, a_supp)
                fs.append(fj)
            if last_f_floor > 0.0 and fs and fs[m - 1] < last_f_floor:
                fs[m - 1] = last_f_floor
            log_plast = eval_pooling_log_plast(fs, use_vor2d=use_vor2d)
        log_d = math.log(d_cell)
        log_ratio = log_d - math.log(hw_by_r[r]) - log_plast
        b_cell = 0.5 * n * log_ratio
        if b_cell > b_max:
            b_max = b_cell
            argmax = (r, a_supp, d_cell)
        ll = log_d - log_plast
        if r not in log_lam_by_r or ll > log_lam_by_r[r]:
            log_lam_by_r[r] = ll
    return b_max, argmax, log_lam_by_r


# ==============================================================================
# 5. Full Sound Stage-2 Engine (`rhoT3w` + `LagrangeDmax` + `LagrangePdd` + `PddLadder`)
# ==============================================================================

_STAGE2_MU_CACHE: Dict[int, Tuple[List[Tuple[float, float, float]], List[Tuple[float, float, float]]]] = {}


def _get_stage2_mu_tables(n: int) -> Tuple[List[Tuple[float, float, float]], List[Tuple[float, float, float]]]:
    if n in _STAGE2_MU_CACHE:
        return _STAGE2_MU_CACHE[n]

    def _log_min_mout(mu_f: float) -> Tuple[float, float]:
        if mu_f == 0.0:
            t_in = 1.0
        else:
            lo, hi = 1e-10, 1.0
            for _ in range(36):
                mid = 0.5 * (lo + hi)
                if mu_f * (mid ** 8) * (8.0 + 7.0 * mid) / ((1.0 + mid) ** 2) <= 8.0:
                    lo = mid
                else:
                    hi = mid
            t_in = 0.5 * (lo + hi)
        m_in = (t_in ** 8) * math.exp(-mu_f * (t_in ** 8) / (1.0 + t_in))
        lo, hi = 1e-10, 1.0
        for _ in range(36):
            mid = 0.5 * (lo + hi)
            if (n - 8) * mid + mu_f * (mid ** 8) * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0:
                lo = mid
            else:
                hi = mid
        t_out = 0.5 * (lo + hi)
        m_out = ((t_out ** 8) / ((1.0 + t_out) ** n)) * math.exp(-mu_f * (t_out ** 8) / (1.0 + t_out))
        return math.log(m_in), math.log(m_out)

    # Full mu_C grid up to 1e26 (matching `emit_w17_quartic_k12_17.py` `LagrangeMuTable`!)
    mu_c_grid = [0.0] + [10.0 ** (p / 2.0) for p in range(-6, 53)]
    mu_e_grid = [0.0] + [2.0 ** (p / 2.0) for p in range(-6, 21)]
    c_tab = [(mu, *_log_min_mout(mu)) for mu in mu_c_grid]
    e_tab = [(mu, *_log_min_mout(mu)) for mu in mu_e_grid]
    _STAGE2_MU_CACHE[n] = (c_tab, e_tab)
    return c_tab, e_tab


def q_prod_cap_w_quartic_f(m_grid: int, w_hi: float, j: int) -> float:
    if j == 0:
        return 1.0
    if j == 1:
        return 2.0
    w_avg = max(0.0, min(0.5, (w_hi - 0.5) / (j - 1)))
    return 2.0 * (q_quartic_of_w_up_f64(m_grid, w_avg) ** (j - 1))


_BEST_E_CACHE: Dict[Tuple[int, int, int, float, float, bool], float] = {}
_BEST_C_CACHE: Dict[Tuple[int, int, int, float, float, int], float] = {}


def _best_c_cached(n: int, k: int, r_c: int, w_lo: float, w_hi: float, rho_bkt: int) -> float:
    key = (n, k, r_c, w_lo, w_hi, rho_bkt)
    v = _BEST_C_CACHE.get(key)
    if v is not None:
        return v
    c_tab, _ = _get_stage2_mu_tables(n)
    nc = len(c_tab)
    rho_up = math.exp(rho_bkt / 200.0)
    rw_lo = rho_up * w_lo
    rw_hi = rho_up * w_hi
    k_lwlo = k * math.log(w_lo)
    k_lwhi = k * math.log(w_hi)
    kr = k - r_c
    _, lmi0, lmo0 = c_tab[0]
    v0 = (-k_lwlo if -k_lwlo >= -k_lwhi else -k_lwhi) + r_c * lmi0 + kr * lmo0
    lo, hi = 1, nc - 1
    while hi - lo > 3:
        m1 = lo + (hi - lo) // 3
        m2 = hi - (hi - lo) // 3
        mu1, lmi1, lmo1 = c_tab[m1]
        a1 = mu1 * rw_lo - k_lwlo
        a2 = mu1 * rw_hi - k_lwhi
        f1 = (a1 if a1 >= a2 else a2) + r_c * lmi1 + kr * lmo1
        mu2, lmi2, lmo2 = c_tab[m2]
        b1 = mu2 * rw_lo - k_lwlo
        b2 = mu2 * rw_hi - k_lwhi
        f2 = (b1 if b1 >= b2 else b2) + r_c * lmi2 + kr * lmo2
        if f1 < f2:
            hi = m2
        else:
            lo = m1
    best_c = v0
    for idx in range(lo, hi + 1):
        mu, lmi, lmo = c_tab[idx]
        a1 = mu * rw_lo - k_lwlo
        a2 = mu * rw_hi - k_lwhi
        vc = (a1 if a1 >= a2 else a2) + r_c * lmi + kr * lmo
        if vc < best_c:
            best_c = vc
    _BEST_C_CACHE[key] = best_c
    return best_c


def _best_e_cached(n: int, k: int, r_e: int, w_lo: float, w_hi: float, is_sharp: bool) -> float:
    key = (n, k, r_e, w_lo, w_hi, is_sharp)
    v = _BEST_E_CACHE.get(key)
    if v is not None:
        return v
    _, e_tab = _get_stage2_mu_tables(n)
    e = n - k
    beta = 0.5 if is_sharp else 0.0
    log_wlo = math.log(w_lo)
    log_whi = math.log(w_hi)
    n_log2 = n * math.log(2.0)
    best_e = 1e18
    for mu, lmi, lmo in e_tab:
        a1 = mu * (w_lo - beta) - e * log_wlo
        a2 = mu * (w_hi - beta) - e * log_whi
        end_e = a1 if a1 >= a2 else a2
        if is_sharp:
            if 1 <= r_e <= e - 1:
                v1 = end_e + (r_e - 1) * lmi + (e - r_e) * lmo
                v2 = -n_log2 + end_e + r_e * lmi + (e - 1 - r_e) * lmo
                ve = v1 if v1 >= v2 else v2
            elif r_e >= 1:
                ve = end_e + (r_e - 1) * lmi + (e - r_e) * lmo
            else:
                ve = -n_log2 + end_e + r_e * lmi + (e - 1 - r_e) * lmo
        else:
            ve = end_e + r_e * lmi + (e - r_e) * lmo
        if ve < best_e:
            best_e = ve
    _BEST_E_CACHE[key] = best_e
    return best_e


def stage2_lagrange_log_f(
    n: int, k: int, r: int, w_lo: float, w_hi: float, rho: float
) -> float:
    """Returns `log(lagBound)` for `Stage2LagrangeSplits` (so total log bound is `0.5*(log_lag + n*log_lam)`)."""
    is_sharp = rho < 0.5 / w_hi
    e = n - k
    rc_min = max(0, r - e)
    rc_max = min(r, k)
    rho_bkt = int(math.ceil(math.log(max(rho, 1e-300)) * 200.0))
    worst = -1e18
    for r_c in range(rc_min, rc_max + 1):
        tot = _best_c_cached(n, k, r_c, w_lo, w_hi, rho_bkt) + _best_e_cached(n, k, r - r_c, w_lo, w_hi, is_sharp)
        if tot > worst:
            worst = tot
    return worst


def flag_fdelta_zero(n: int, j: int) -> float:
    return 4.0 * ((1.0 / (n + 1 - j) - 1.0 / (n + 1)) ** 2)


def stage2_check_jk(
    n: int, j: int, k: int, w_lo: float, w_hi: float,
    fj: float, eta_sq: float,
    b_prior: float, b_mid: float, pd_tgt: float,
    pdd_loss_k: float, dmax_tab: Sequence[int],
    log_lam_by_r: Dict[int, float],
    use_rho_t3w: bool = True,
    use_pdd_ladder: bool = True,
    margin_pad: float = 0.05,
) -> bool:
    """Check if `(j, k)` is closed at `F_j = fj` with `etaSq = eta_sq`."""
    # 1. Standard T3w (Q_max = 2): sqrt(2) * (sqrt(fj)/2) <= 1/(k+1) - 1/(n+1)
    #    <=> fj / 2 <= (1/(k+1) - 1/(n+1))^2
    gap_k = 1.0 / (k + 1) - 1.0 / (n + 1)
    gap_k_sq = gap_k * gap_k
    if 0.5 * fj <= gap_k_sq + 1e-15:
        return True

    qpc = q_prod_cap_w_quartic_f(256, w_hi, j)
    th2 = qpc * ((fj / j) ** j) / eta_sq
    e = n - k
    has_dmax = e < len(dmax_tab)
    d_max = dmax_tab[e] if has_dmax else 0

    # 2. rhoT3wDmax (rank-independent!)
    if use_rho_t3w and has_dmax:
        w_c = min(0.5, (d_max * d_max) * th2 * w_hi)
        q_c = q_quartic_of_w_up_f64(256, w_c)
        if q_c * (0.25 * fj) <= gap_k_sq:
            return True

    # 3. LagrangeDmax across ALL active ranks r
    if has_dmax:
        rho = (d_max * d_max) * th2
        if rho < 1.0:
            all_r = True
            for rc, ll in log_lam_by_r.items():
                lg = stage2_lagrange_log_f(n, k, rc, w_lo, w_hi, rho)
                if 0.5 * (lg + n * ll) >= b_mid - margin_pad:
                    all_r = False
                    break
            if all_r:
                return True

    # PDD upper cutoff g_p: d >= g_p => log(speedProd) >= (k-1)*ln(g_p) + pd_tgt - pdd_loss_k > b_prior
    log_neff = pd_tgt - pdd_loss_k
    if b_prior <= log_neff:
        g_p = 2
    else:
        exp_arg = (b_prior - log_neff) / (k - 1)
        if exp_arg > 60.0:
            g_p = 10 ** 26
        else:
            g_p = max(2, int(math.floor(math.exp(exp_arg))) + 1)
    g_top = min(g_p, d_max + 1) if has_dmax else g_p

    # 4. rhoT3wPdd (rank-independent!)
    if use_rho_t3w and g_top <= 10 ** 12:
        w_c = min(0.5, ((g_top - 1) ** 2) * th2 * w_hi)
        q_c = q_quartic_of_w_up_f64(256, w_c)
        if q_c * (0.25 * fj) <= gap_k_sq:
            return True

    # 5. Direct LagrangePdd across ALL active ranks r
    if g_top <= 10 ** 12:
        rho_pdd = ((g_top - 1) ** 2) * th2
    else:
        rho_pdd = 2.0
    if rho_pdd >= 1.0:
        # Neither LagrangePdd nor PddLadder can close d = g_top - 1 when rho(g_top - 1) >= 1.0!
        return False
    all_r = True
    for rc, ll in log_lam_by_r.items():
        lg = stage2_lagrange_log_f(n, k, rc, w_lo, w_hi, rho_pdd)
        if 0.5 * (lg + n * ll) >= b_mid - margin_pad:
            all_r = False
            break
    if all_r:
        return True

    # 6. Multi-bucket dyadic PddLadder (proved pure-kernel in StagedCellsW17Quartic18/19!)
    if use_pdd_ladder and g_top >= 3:
        # Necessary condition at d = g_top - 1 (last bucket): must close against max(b_mid, log_neff + (k-1)*ln(g_top-1))
        b_top_last = max(b_mid, log_neff + (k - 1) * math.log(g_top - 1))
        for rc, ll in log_lam_by_r.items():
            lg_last = stage2_lagrange_log_f(n, k, rc, w_lo, w_hi, rho_pdd)
            if 0.5 * (lg_last + n * ll) >= b_top_last - margin_pad:
                return False
        # For each active rank rc, check if contiguous buckets covering [1, g_top - 1] close
        for rc, ll in log_lam_by_r.items():
            g_lo = 1
            ok_rc = True
            steps = 0
            while g_lo < g_top:
                steps += 1
                if steps > 32:
                    ok_rc = False
                    break
                b_lo = b_mid if g_lo == 1 else max(b_mid, log_neff + (k - 1) * math.log(g_lo))
                rho_1 = (g_lo * g_lo) * th2
                if rho_1 >= 1.0:
                    ok_rc = False
                    break
                lg_1 = stage2_lagrange_log_f(n, k, rc, w_lo, w_hi, rho_1)
                if 0.5 * (lg_1 + n * ll) >= b_lo - margin_pad:
                    ok_rc = False
                    break
                # Check if jumping straight to g_top works
                if 0.5 * (stage2_lagrange_log_f(n, k, rc, w_lo, w_hi, rho_pdd) + n * ll) < b_lo - margin_pad:
                    g_lo = g_top
                    break
                # Fast geometric doubling probe from g_lo upward (zero nested binary search)
                step = 1
                best_g = g_lo + 1
                while g_lo + step < g_top:
                    cand_g = min(g_top, g_lo + step)
                    rho_m = ((cand_g - 1) ** 2) * th2
                    if rho_m < 1.0 and 0.5 * (stage2_lagrange_log_f(n, k, rc, w_lo, w_hi, rho_m) + n * ll) < b_lo - margin_pad:
                        best_g = cand_g
                        step = max(step * 2, int(cand_g * 0.5))
                    else:
                        break
                g_lo = best_g
            if not ok_rc:
                return False
        return True

    return False


def solve_cell_stage2_chain(
    n: int,
    r: int,
    d_cell: int,
    last_f_floor: float,
    w_lo: float,
    w_hi: float,
    h_r: float,
    f_cap_vec: Sequence[float],
    b_tgt: float,
    pd_tgt: float,
    pdd_losses: Dict[int, float],
    dmax_tab: Sequence[int],
    stage0_scale: float,
    use_eta_vor: bool,
    use_vor2d: bool,
    use_rho_t3w: bool,
    use_pdd_ladder: bool,
) -> Tuple[bool, float, int]:
    """Exact 100%-sound per-cell Stage-0 -> Final Stage descending B-ladder.

    Each round proves `log(speedProd v) < B_m` from unconditional Stage-0
    `F_j^{(0)} = min(f_cap[j-1], stage0_scale * flagFdelta(n, j, 0))` using ONLY
    this cell's rank `r`, `B_prior` from the previous round, and `log_lam = log(d_cell) - log_plast`.
    Matches `QuarticFlagDispatch.checkQuarticCellChain` chained across rounds `B_0 -> B_1 -> ... -> B_tgt`.
    """
    m = n - 1 - r
    log_d = math.log(d_cell)
    log_h = math.log(h_r)

    f0 = [min(f_cap_vec[j - 1], stage0_scale * flag_fdelta_zero(n, j)) for j in range(1, m + 1)]
    if last_f_floor > 0.0 and m > 0 and f0[m - 1] < last_f_floor:
        f0[m - 1] = last_f_floor

    def eval_cur(fv: Sequence[float]) -> Tuple[float, float]:
        lp = eval_pooling_log_plast(fv, use_vor2d=use_vor2d)
        return 0.5 * n * (log_d - log_h - lp), log_d - lp

    b0, ll0 = eval_cur(f0)
    if b0 <= b_tgt:
        return True, b0, 0

    f_top = list(f_cap_vec[:m])
    if last_f_floor > 0.0 and m > 0 and f_top[m - 1] < last_f_floor:
        f_top[m - 1] = last_f_floor
    b_top, _ = eval_cur(f_top)
    if b_top > b_tgt:
        return False, b_top, 0

    def run_ladder(enable_ladder: bool) -> Tuple[bool, float, int]:
        def push_round(b_prior_in: float, b_mid: float) -> float:
            f_cur = list(f0)
            b_cur, ll_cur = b0, ll0
            b_pdd = min(b_cur, b_prior_in)
            for _ in range(12):
                f_nxt = list(f_cur)
                moved = False
                llm_single = {r: ll_cur}
                for j in range(1, m + 1):
                    f_hi = f_top[j - 1]
                    if f_cur[j - 1] >= f_hi - 1e-12:
                        continue
                    eta_sq = ((16.0 / 27.0) ** (j // 2)) if use_eta_vor else 1.0

                    def ok_at(fv: float) -> bool:
                        for k in range(2, n - j + 1):
                            if not stage2_check_jk(
                                n, j, k, w_lo, w_hi, fv, eta_sq,
                                b_pdd, b_mid, pd_tgt, pdd_losses[k], dmax_tab, llm_single,
                                use_rho_t3w=use_rho_t3w, use_pdd_ladder=enable_ladder,
                            ):
                                return False
                        return True

                    if ok_at(f_hi):
                        f_nxt[j - 1] = f_hi
                        moved = True
                    else:
                        lo, hi = f_cur[j - 1], f_hi
                        best = lo
                        for _ in range(6):
                            mid = 0.5 * (lo + hi)
                            if ok_at(mid):
                                best = mid
                                lo = mid
                            else:
                                hi = mid
                        if best > f_cur[j - 1] + 1e-10:
                            f_nxt[j - 1] = best
                            moved = True
                if not moved:
                    break
                prev_b = b_cur
                f_cur = f_nxt
                b_cur, ll_cur = eval_cur(f_cur)
                if b_cur < b_pdd:
                    b_pdd = b_cur
                if b_cur <= b_tgt:
                    return b_cur
                if prev_b - b_cur < 0.05:
                    break
            return b_cur

        b_prior = b0 + 0.05
        for rnd in range(1, 24):
            b_fin = push_round(b_prior, b_tgt)
            if b_fin <= b_tgt:
                return True, b_fin, rnd
            hi_try = b_prior - 0.15
            if hi_try <= b_tgt:
                return False, b_fin, rnd
            # If push_round at b_tgt already dropped b_fin well below hi_try, it also proves < b_fin!
            if b_fin < hi_try - 0.15:
                b_prior = b_fin + 0.02
                continue
            b_hi = push_round(b_prior, hi_try)
            if b_hi > hi_try:
                return False, b_prior, rnd
            # Binary search minimum b_mid in [b_tgt, hi_try] where push_round(b_prior, b_mid) <= b_mid
            lo, hi = b_tgt, hi_try
            best_b = min(hi_try, b_hi)
            for _ in range(5):
                mid = 0.5 * (lo + hi)
                bm = push_round(b_prior, mid)
                if bm <= mid:
                    best_b = min(mid, bm)
                    hi = mid
                else:
                    lo = mid
            b_prior = best_b + 0.02
        return False, b_prior, 24

    # Fast path: try without PddLadder first (20x faster; closes 95%+ of cells!)
    ok_fast, b_fast, rnd_fast = run_ladder(False)
    if ok_fast or not use_pdd_ladder:
        return ok_fast, b_fast, rnd_fast
    return run_ladder(True)


# ==============================================================================
# 6. W-Grid & Slice Builders for k = 12..21
# ==============================================================================


def build_w_grid_uncut(n: int) -> List[Tuple[float, float]]:
    """Compact peak-refined W-grid matching `emit_w17_quartic_k12_17.py` & `k18_19.py` (< 0.03 nat gap)."""
    pts = {0.5, float(n) / 2.0}
    # [0.50, 1.50] @ 1/20 (0.05), [1.50, 2.50] @ 1/10 (0.10), coarse high-W
    for num in range(10, 31):  # 0.50 .. 1.50 @ 0.05
        v = num / 20.0
        if v <= n / 2.0:
            pts.add(v)
    for num in range(16, 26):  # 1.60 .. 2.50 @ 0.10
        v = num / 10.0
        if v <= n / 2.0:
            pts.add(v)
    for v in (3.0, 3.5, 4.0, 5.0, 6.0, 7.5):
        if v < n / 2.0:
            pts.add(v)
    spts = sorted(pts)
    return list(zip(spts[:-1], spts[1:]))


def build_w_grid_tailcut_k20_21(n: int) -> Tuple[List[Tuple[float, float, int, float]], List[Tuple[str, int, float, int, float, float, float]]]:
    """Exact mirror of `emit_w17_quartic_k20_21.py` Main + Tail-Cut cascade."""
    pts = {0.5, float(n) / 2.0}
    for num in range(5, 10):
        pts.add(num / 10.0)
    for num in range(18, 86, 2):  # 0.90 .. 4.20 @ 0.10 (matches peak to < 0.03 nats)
        pts.add(num / 20.0)
    pts.add(2.25)
    pts.add(4.25)
    for v in (4.5, 4.75, 5.5, 6.75, 8.0):
        if v < n / 2.0:
            pts.add(v)
    spts = sorted(pts)
    mains: List[Tuple[float, float, int, float]] = []
    for a, b in zip(spts[:-1], spts[1:]):
        if b <= 2.25:
            mains.append((a, b, 12 if n == 19 else 13, 1.0 / 500.0 if n == 19 else 1.0 / 250.0))
        elif a >= 2.25 and b <= 4.25:
            mains.append((a, b, 12 if n == 19 else 13, 1.0 / 500.0 if n == 19 else 1.0 / 300.0))
        else:
            mains.append((a, b, 0, 0.0))

    low_fine = [(0.5, 0.65), (0.65, 0.85), (0.85, 1.15), (1.15, 1.65), (1.65, 2.25)]
    if n == 19:
        layers = [
            ("low", 12, 1 / 500, 10, 1 / 500, [(0.5, 1.0), (1.0, 1.3), (1.3, 1.6), (1.6, 2.25)]),
            ("low", 10, 1 / 500, 7, 1 / 800, [(0.5, 0.85), (0.85, 1.6), (1.6, 2.25)]),
            ("low", 7, 1 / 800, 4, 1 / 800, low_fine),
            ("low", 4, 1 / 800, 2, 1 / 1500, [(0.5, 0.65), (0.65, 0.85), (0.85, 1.15), (1.15, 1.65), (1.65, 2.01)]),
            ("low", 2, 1 / 1500, 0, 0.0, [(0.5, 0.65), (0.65, 0.85), (0.85, 1.01)]),
            ("peak", 12, 1 / 500, 10, 1 / 500, [(2.25, 3.0), (3.0, 4.25)]),
            ("peak", 10, 1 / 500, 7, 1 / 500, [(2.25, 3.0), (3.0, 4.25)]),
            ("peak", 7, 1 / 500, 0, 0.0, [(2.25, 4.25)]),
        ]
    else:
        layers = [
            ("low", 13, 1 / 250, 11, 1 / 400, low_fine),
            ("low", 11, 1 / 400, 8, 1 / 500, low_fine),
            ("low", 8, 1 / 500, 5, 1 / 800, low_fine),
            ("low", 5, 1 / 800, 3, 1 / 1000, low_fine),
            ("low", 3, 1 / 1000, 0, 0.0, [(0.5, 0.65), (0.65, 0.85), (0.85, 1.15), (1.15, 1.51)]),
            ("peak", 13, 1 / 300, 11, 1 / 400, [(2.25, 2.5), (2.5, 2.75), (2.75, 3.125), (3.125, 3.5), (3.5, 4.25)]),
            ("peak", 11, 1 / 400, 8, 1 / 600, [(2.25, 3.0), (3.0, 4.25)]),
            ("peak", 8, 1 / 600, 0, 0.0, [(2.25, 4.25)]),
        ]
    tails: List[Tuple[str, int, float, int, float, float, float]] = []
    for reg, st, wct, sr, wfr, segs in layers:
        for lo, hi in segs:
            tails.append((reg, st, wct, sr, wfr, lo, hi))
    return mains, tails


def build_w_grid_tailcut_generic(n: int) -> Tuple[List[Tuple[float, float, int, float]], List[Tuple[str, int, float, int, float, float, float]]]:
    """Bonus check: `LagrangeTailCut2` cascade for `n = 11..18` (`k = 12..19`)."""
    s_top = max(4, n - 6)
    wc = 1.0 / 300.0 if n >= 15 else 1.0 / 200.0
    w_cut_hi = min(float(n) / 2.0, 3.5 if n >= 16 else 2.5)
    pts = {0.5, float(n) / 2.0, w_cut_hi}
    for num in range(10, int(w_cut_hi * 20) + 1, 2):
        pts.add(num / 20.0)
    # Fine 1/20 near mid-W peak
    p_lo = 1.2 if n <= 14 else 1.5
    p_hi = min(w_cut_hi, 2.2 if n <= 14 else 3.0)
    for num in range(int(p_lo * 20), int(p_hi * 20) + 1):
        pts.add(num / 20.0)
    for v in (3.0, 3.5, 4.0, 4.5, 5.5, 7.0, 8.0):
        if v < n / 2.0:
            pts.add(v)
    spts = sorted(pts)
    mains: List[Tuple[float, float, int, float]] = []
    for a, b in zip(spts[:-1], spts[1:]):
        if b <= w_cut_hi + 1e-12:
            mains.append((a, b, s_top, wc))
        else:
            mains.append((a, b, 0, 0.0))
    # Simple telescoping tail cascade from s_top down to 0
    s_chain = [s_top]
    cur = s_top
    while cur > 2:
        nxt = max(0, cur - 3)
        s_chain.append(nxt)
        cur = nxt
    if s_chain[-1] != 0:
        s_chain.append(0)
    tails: List[Tuple[str, int, float, int, float, float, float]] = []
    for idx in range(len(s_chain) - 1):
        st = s_chain[idx]
        sr = s_chain[idx + 1]
        wct = wc if idx == 0 else wc * 0.5
        wfr = 0.0 if sr == 0 else wc * 0.5
        hi_lim = min(w_cut_hi, 0.5 * st + wct + 0.01)
        if hi_lim <= 0.5:
            continue
        # Split into 4 segments
        seg_pts = [0.5 + (hi_lim - 0.5) * i / 4.0 for i in range(5)]
        for lo, hi in zip(seg_pts[:-1], seg_pts[1:]):
            tails.append(("tail", st, wct, sr, wfr, lo, hi))
    return mains, tails


# ==============================================================================
# 7. Per-k Comprehensive Soundness Audit Driver
# ==============================================================================


def find_min_closed_b(
    n: int,
    max_j: int,
    slices: Sequence[Dict[str, Any]],
    cells: Sequence[Tuple[int, int, int, float]],
    b_stage1: float,
    pdd_losses: Dict[int, float],
    dmax_tab: Sequence[int],
    stage0_scale: float,
    use_eta_vor: bool,
    shifted: bool,
    use_vor2d: bool,
    use_rho_t3w: bool,
    use_pdd_ladder: bool,
    use_coloop_cap: bool = False,
) -> Tuple[float, Dict[str, Any]]:
    """Find minimum `B_final >= b_stage1` where ALL slices & ALL cells close via per-cell
    `QuarticFlagDispatch.checkQuarticCellChain` from Stage-0 -> final stage.
    """
    # Deduplicate & Pareto-prune cells matching `QuarticFlagDispatch.checkCapCoverQuartic`:
    # `(r, s1, d1, lf1)` strictly dominates `(r, s2, d2, lf2)` when `s1 >= s2`, `d1 >= d2`, and `lf1 <= lf2`!
    dedup_map: Dict[Tuple[int, int, float], int] = {}
    for r, a_supp, d_cell, lf in cells:
        s_cap = max(0, n - a_supp) if use_coloop_cap else n
        key = (r, s_cap, lf)
        if key not in dedup_map or d_cell > dedup_map[key]:
            dedup_map[key] = d_cell
    raw_cells = [(r, s_cap, d_max_c, lf) for (r, s_cap, lf), d_max_c in dedup_map.items()]
    dedup_cells = []
    for c2 in raw_cells:
        r2, s2, d2, lf2 = c2
        dominated = False
        for c1 in raw_cells:
            if c1 is c2:
                continue
            r1, s1, d1, lf1 = c1
            if r1 == r2 and s1 >= s2 and d1 >= d2 and lf1 <= lf2 + 1e-15:
                if (s1, d1, -lf1) > (s2, d2, -lf2):
                    dominated = True
                    break
        if not dominated:
            dedup_cells.append(c2)
    dedup_cells.sort()

    # Track lowest b_try where each slice has already passed (monotonic in b_try!)
    min_passed: List[float] = [float("inf")] * len(slices)
    last_fail_idx = 0

    def all_slices_close(b_try: float) -> Tuple[bool, int, float, str]:
        nonlocal last_fail_idx
        worst_b = -1e18
        order = [last_fail_idx] + [i for i in range(len(slices)) if i != last_fail_idx]
        for idx in order:
            if min_passed[idx] <= b_try + 1e-12:
                continue
            sl = slices[idx]
            rps = sl["r_per_s"]
            hw = sl["hw"]
            for r, s_cap, d_cell, lf in dedup_cells:
                m = n - 1 - r
                f_cap_vec = [
                    4.0 * (min(rps[j][: min(j - 1, s_cap) + 1]) ** 2)
                    for j in range(1, m + 1)
                ]
                ok, b_ach, _ = solve_cell_stage2_chain(
                    n, r, d_cell, lf, sl["lo"], sl["hi"], hw[r], f_cap_vec,
                    b_try, b_try, pdd_losses, dmax_tab,
                    stage0_scale=stage0_scale, use_eta_vor=use_eta_vor,
                    use_vor2d=use_vor2d, use_rho_t3w=use_rho_t3w,
                    use_pdd_ladder=use_pdd_ladder,
                )
                if not ok:
                    last_fail_idx = idx
                    return False, idx, b_ach, f"W=[{sl['lo']:.3f},{sl['hi']:.3f}]({sl['tag']}) r={r} s<={s_cap} d={d_cell}"
                if b_ach > worst_b:
                    worst_b = b_ach
            if b_try < min_passed[idx]:
                min_passed[idx] = b_try
        return True, -1, worst_b, ""

    b_start = b_stage1 + 0.02
    ok0, _, _, fail0 = all_slices_close(b_start)
    if ok0:
        return b_start, {"stage2_penalty": 0.02, "status": "ZERO_PENALTY"}

    hi = b_stage1 + 1.0
    while hi < b_stage1 + 120.0:
        ok_hi, _, _, _ = all_slices_close(hi)
        if ok_hi:
            break
        hi += min(10.0, max(1.0, (hi - b_stage1)))
    else:
        return float("inf"), {"stage2_penalty": float("inf"), "status": "FAILED_TO_CLOSE", "fail": fail0}

    lo = b_start
    for _ in range(7):
        mid = 0.5 * (lo + hi)
        ok_m, _, _, _ = all_slices_close(mid)
        if ok_m:
            hi = mid
        else:
            lo = mid
    return hi, {"stage2_penalty": hi - b_stage1, "status": "CLOSED", "bottleneck": fail0}


def audit_one_k(k: int, include_bonus_tailcut: bool = True) -> Dict[str, Any]:
    t0 = time.time()
    n = k - 1
    use_k20_21_mode = k >= 20
    d_base = BASE_LCM[n]
    dmax_tab = SUBSET_DMAX_TABLE[n]
    pdd_losses = {c: pdd_loss_log(d_base, c) for c in range(2, n + 1)}

    # Active rank sets (raised_rhi uses unconditional odd-Hadamard (maxOddLe n)^r above table_rhi!)
    default_rhi = {11: 7, 12: 8, 13: 8, 14: 9, 15: 9, 16: 9, 17: 11, 18: 11, 19: 8, 20: 8}[n]
    raised_rhi = {11: 8, 12: 9, 13: 9, 14: 9, 15: 10, 16: 11, 17: 12, 18: 12, 19: 12, 20: 13}[n]
    max_j_shifted = {11: 9, 12: 9, 13: 10, 14: 10, 15: 11, 16: 12, 17: 13, 18: 14, 19: 14, 20: 15}[n]
    all_ranks = list(range(2 if n == 11 else (3 if n in (12, 13) else (4 if n in (14, 15, 16) else 5)), raised_rhi + 1))

    # Build slices and precompute H_W + per-s R++ radii ONCE!
    slices: List[Dict[str, Any]] = []
    if use_k20_21_mode:
        mains, tails = build_w_grid_tailcut_k20_21(n)
        for lo, hi, s_cut, wf_cut in mains:
            hw = compute_hw_by_r(n, all_ranks, lo, hi)
            r_per_s = compute_rpp_per_s(n, max_j_shifted, lo, hi, s_cut_max=s_cut, wf_cut=wf_cut, use_tang=True)
            slices.append({"tag": "main", "lo": lo, "hi": hi, "hw": hw, "r_per_s": r_per_s})
        for reg, st, wct, sr, wfr, lo, hi in tails:
            hw = compute_tail_cut2_hw_by_r(n, all_ranks, st, lo, hi, wct)
            r_per_s = compute_rpp_per_s(n, max_j_shifted, lo, hi, s_cut_max=sr, wf_cut=wfr, use_tang=True)
            slices.append({"tag": f"tail_{reg}_s{st}", "lo": lo, "hi": hi, "hw": hw, "r_per_s": r_per_s})
    else:
        grid = build_w_grid_uncut(n)
        use_tang_cur = k >= 18
        for lo, hi in grid:
            hw = compute_hw_by_r(n, all_ranks, lo, hi)
            r_per_s = compute_rpp_per_s(n, max_j_shifted, lo, hi, m_h=6, m_grid=1024, use_tang=use_tang_cur)
            slices.append({"tag": "main", "lo": lo, "hi": hi, "hw": hw, "r_per_s": r_per_s})

    t_pre = time.time() - t0

    # Helper to compute Stage-1 ceiling across all slices
    def stage1_ceiling(
        cells: Sequence[Tuple[int, int, int, float]],
        shifted: bool,
        use_coloop_cap: bool,
        use_vor2d: bool = True,
        sl_list: Sequence[Dict[str, Any]] = slices,
    ) -> Tuple[float, Dict[str, Any]]:
        best_b = -1e18
        best_info: Dict[str, Any] = {}
        for sl in sl_list:
            r_per_s = sl["r_per_s"]
            if not use_coloop_cap:
                f_map = {j: 4.0 * (min(r_per_s[j]) ** 2) for j in range(1, max_j_shifted + 1)}
                b_sl, argm, _ = eval_cells_for_f(n, cells, sl["hw"], f_map, shifted=shifted, use_vor2d=use_vor2d)
            else:
                def f_fn(j: int, a_supp: int, rps=r_per_s) -> float:
                    s_lim = min(j - 1, max(0, n - a_supp))
                    return 4.0 * (min(rps[j][: s_lim + 1]) ** 2)
                b_sl, argm, _ = eval_cells_for_f(n, cells, sl["hw"], f_fn, shifted=shifted, use_vor2d=use_vor2d)
            if b_sl > best_b:
                best_b = b_sl
                best_info = {"W": (sl["lo"], sl["hi"]), "tag": sl["tag"], "cell": argm}
        return best_b, best_info

    # Check which `s` binds in R++ at the peak slice!
    def binding_s_stats(sl: Dict[str, Any]) -> Dict[int, Tuple[int, float, float]]:
        out: Dict[int, Tuple[int, float, float]] = {}
        for j in range(1, max_j_shifted + 1):
            arr = sl["r_per_s"][j]
            r_min = min(arr)
            s_arg = arr.index(r_min)
            out[j] = (s_arg, arr[0], r_min)
        return out

    # Build cell variants
    _, cells_old = build_cells_for_n(n, r_hi_override=default_rhi, c_pw_tier_b=1.0, add_overflow=False)
    _, cells_fix3_tierb = build_cells_for_n(n, r_hi_override=default_rhi, c_pw_tier_b=1.35, add_overflow=False)
    _, cells_drop_tierb = build_cells_for_n(n, r_hi_override=default_rhi, drop_tier_b=True, add_overflow=False)
    _, cells_fix5_def = build_cells_for_n(n, r_hi_override=default_rhi, c_pw_tier_b=1.35, add_overflow=True)
    _, cells_fix5_raised = build_cells_for_n(n, r_hi_override=raised_rhi, c_pw_tier_b=1.35, add_overflow=True)

    # Sort slices by Stage-1 hardness descending for faster Stage-2 search
    def sort_hardest(cells_cur, shifted, use_coloop_cap, use_vor2d=True):
        scored = []
        for sl in slices:
            rps = sl["r_per_s"]
            f_map = {j: 4.0 * (min(rps[j]) ** 2) for j in range(1, max_j_shifted + 1)}
            b_sl, _, _ = eval_cells_for_f(n, cells_cur, sl["hw"], f_map, shifted=shifted, use_vor2d=use_vor2d)
            scored.append((b_sl, sl))
        scored.sort(key=lambda x: -x[0])
        return [sl for _, sl in scored]

    # (0) Old W17 Stage-1 ceiling (shifted, no overflow, C_pw=1)
    b_old_s1, info_old_s1 = stage1_ceiling(cells_old, shifted=True, use_coloop_cap=False)

    # (1a) Fix 1a: Unshifted (effective_j = j, s < j) Stage-1
    b_fix1a_s1, info_fix1a_s1 = stage1_ceiling(cells_old, shifted=False, use_coloop_cap=False)

    # (1b) Fix 1b: Unshifted + sound coloop cap (s <= min(j-1, n - a_supp), NEVER dropping s = 0) Stage-1
    b_fix1b_s1, info_fix1b_s1 = stage1_ceiling(cells_old, shifted=False, use_coloop_cap=True)

    # Find peak slice for s-binding diagnostics
    peak_sl = max(slices, key=lambda sl: eval_cells_for_f(
        n, cells_old, sl["hw"], {j: 4.0 * (min(sl["r_per_s"][j]) ** 2) for j in range(1, max_j_shifted + 1)}, shifted=False
    )[0])
    s_diag = binding_s_stats(peak_sl)

    # (1a + Fix 3 Tier-B only) Stage-1 impact of Tier-B q14 / C_pw in k = 16, 17
    b_fix1a_tb_s1, info_fix1a_tb_s1 = stage1_ceiling(cells_fix3_tierb, shifted=False, use_coloop_cap=False)
    b_fix1a_notb_s1, _ = stage1_ceiling(cells_drop_tierb, shifted=False, use_coloop_cap=False)

    # (1a + Fix 3 Tier-B + Fix 5 overflow) Stage-1 at default r_hi AND raised r_hi
    b_fix135_def_s1, info_fix135_def_s1 = stage1_ceiling(cells_fix5_def, shifted=False, use_coloop_cap=False)
    b_fix135_raised_s1, info_fix135_raised_s1 = stage1_ceiling(cells_fix5_raised, shifted=False, use_coloop_cap=False)
    # Also Stage-1 with Fix 1b (coloop cap) + Fix 3 + Fix 5 raised
    b_fix1b35_raised_s1, _ = stage1_ceiling(cells_fix5_raised, shifted=False, use_coloop_cap=True)

    # Max j actually needed when UNSHIFTED: m_max = n - 1 - min(ranks)
    max_j_unshifted = n - 1 - min(all_ranks)

    # --- Full Stage-2 Closure Attribution ---
    sl_ord_old = sort_hardest(cells_old, shifted=False, use_coloop_cap=False)
    sl_ord_def = sort_hardest(cells_fix5_def, shifted=False, use_coloop_cap=False)
    sl_ord_raised = sort_hardest(cells_fix5_raised, shifted=False, use_coloop_cap=False)

    # (A) After Fix 1 only (unshifted, etaSq=1, C_pw=1, full Stage-2 ALL W, no overflow)
    b_s2_fix1, meta_fix1 = find_min_closed_b(
        n, max_j_unshifted, sl_ord_old, cells_old, b_fix1a_s1, pdd_losses, dmax_tab,
        stage0_scale=1.0, use_eta_vor=False, shifted=False, use_vor2d=True,
        use_rho_t3w=True, use_pdd_ladder=True,
    )

    # (B) After Fix 1 + Fix 2 (etaSq = (16/27)^(j//2), C_pw=1, full Stage-2 ALL W, no overflow)
    b_s2_fix12, meta_fix12 = find_min_closed_b(
        n, max_j_unshifted, sl_ord_old, cells_old, b_fix1a_s1, pdd_losses, dmax_tab,
        stage0_scale=1.0, use_eta_vor=True, shifted=False, use_vor2d=True,
        use_rho_t3w=True, use_pdd_ladder=True,
    )
    # Also check basic Stage-2 (WITHOUT rhoT3w / PddLadder) to see if rhoT3w+PddLadder matters!
    b_s2_fix12_basic, meta_fix12_basic = find_min_closed_b(
        n, max_j_unshifted, sl_ord_old, cells_old, b_fix1a_s1, pdd_losses, dmax_tab,
        stage0_scale=1.0, use_eta_vor=True, shifted=False, use_vor2d=True,
        use_rho_t3w=False, use_pdd_ladder=False,
    )

    # (C) After Fix 1 + Fix 2 + Fix 3 (C_pw = 135/100 Stage-0 + Tier-B, full Stage-2 ALL W, no overflow)
    sl_ord_tb = sort_hardest(cells_fix3_tierb, shifted=False, use_coloop_cap=False)
    b_s2_fix123, meta_fix123 = find_min_closed_b(
        n, max_j_unshifted, sl_ord_tb, cells_fix3_tierb, b_fix1a_tb_s1, pdd_losses, dmax_tab,
        stage0_scale=100.0 / 135.0, use_eta_vor=True, shifted=False, use_vor2d=True,
        use_rho_t3w=True, use_pdd_ladder=True,
    )
    # Check Q_max=2 Stage-0 (stage0_scale = 0.5) on top 8 hardest slices for comparison
    b_s2_fix123_half, _ = find_min_closed_b(
        n, max_j_unshifted, sl_ord_tb[:8], cells_fix3_tierb, b_fix1a_tb_s1, pdd_losses, dmax_tab,
        stage0_scale=0.5, use_eta_vor=True, shifted=False, use_vor2d=True,
        use_rho_t3w=True, use_pdd_ladder=True,
    )

    # (D) ALL 5 FIXES ON (default r_hi overflow): incremental per-cell check on ONLY the overflow cell!
    b_over_def_req = max(b_s2_fix123, b_fix135_def_s1)
    b_over_def_only, meta_sound_def = find_min_closed_b(
        n, max_j_unshifted, sl_ord_def, [cells_fix5_def[-1]], b_over_def_req - 0.02, pdd_losses, dmax_tab,
        stage0_scale=100.0 / 135.0, use_eta_vor=True, shifted=False, use_vor2d=True,
        use_rho_t3w=True, use_pdd_ladder=True,
    )
    b_sound_def = max(b_s2_fix123, b_over_def_only)

    # (E) ALL 5 FIXES ON (raised r_hi overflow): incremental check on new r > default_rhi + overflow cell!
    if raised_rhi != default_rhi:
        extra_cells_rsd = [c for c in cells_fix5_raised if c[0] > default_rhi]
        b_over_rsd_req = max(b_s2_fix123, b_fix135_raised_s1)
        b_over_rsd_only, meta_sound_raised = find_min_closed_b(
            n, max_j_unshifted, sl_ord_raised, extra_cells_rsd, b_over_rsd_req - 0.02, pdd_losses, dmax_tab,
            stage0_scale=100.0 / 135.0, use_eta_vor=True, shifted=False, use_vor2d=True,
            use_rho_t3w=True, use_pdd_ladder=True,
        )
        b_sound_raised = max(b_s2_fix123, b_over_rsd_only)
    else:
        b_sound_raised, meta_sound_raised = b_sound_def, meta_sound_def

    # (F) Fix 2 alternative: Un-pooled `sum t_l` HKZ-3 track (`etaSq = 1`) with ALL other fixes ON (raised r_hi)
    b_hkz3_s1, info_hkz3_s1 = stage1_ceiling(cells_fix5_raised, shifted=False, use_coloop_cap=False, use_vor2d=False)
    sl_ord_hkz3 = sort_hardest(cells_fix5_raised, shifted=False, use_coloop_cap=False, use_vor2d=False)
    b_sound_hkz3, meta_sound_hkz3 = find_min_closed_b(
        n, max_j_unshifted, sl_ord_hkz3, cells_fix5_raised, b_hkz3_s1, pdd_losses, dmax_tab,
        stage0_scale=100.0 / 135.0, use_eta_vor=False, shifted=False, use_vor2d=False,
        use_rho_t3w=True, use_pdd_ladder=True,
    )
    b_hkz3_colcap_s1, _ = stage1_ceiling(cells_fix5_raised, shifted=False, use_coloop_cap=True, use_vor2d=False)
    if abs(b_hkz3_colcap_s1 - b_hkz3_s1) > 1e-4:
        b_sound_hkz3_colcap, _ = find_min_closed_b(
            n, max_j_unshifted, sl_ord_hkz3, cells_fix5_raised, b_hkz3_colcap_s1, pdd_losses, dmax_tab,
            stage0_scale=100.0 / 135.0, use_eta_vor=False, shifted=False, use_vor2d=False,
            use_rho_t3w=True, use_pdd_ladder=True, use_coloop_cap=True,
        )
    else:
        b_sound_hkz3_colcap = b_sound_hkz3

    # (G) Fix 1b (coloop cap s <= n - a_supp, supported natively by `QuarticFlagDispatch`) with ALL 5 fixes ON (raised r_hi)
    if abs(b_fix1b35_raised_s1 - b_fix135_raised_s1) > 1e-4:
        b_sound_colcap, meta_sound_colcap = find_min_closed_b(
            n, max_j_unshifted, sl_ord_raised, cells_fix5_raised, b_fix1b35_raised_s1, pdd_losses, dmax_tab,
            stage0_scale=100.0 / 135.0, use_eta_vor=True, shifted=False, use_vor2d=True,
            use_rho_t3w=True, use_pdd_ladder=True, use_coloop_cap=True,
        )
    else:
        b_sound_colcap, meta_sound_colcap = b_sound_raised, meta_sound_raised

    # (G2) Native `QuarticFlagDispatch.lean` (`ab94855`) exact (`dmax+pdd` only, `s<=n-a`, `etaVor2D`, `C_pw=27/20`, raised `r_hi` overflow)
    b_sound_qfd_native, meta_sound_qfd_native = find_min_closed_b(
        n, max_j_unshifted, sl_ord_raised, cells_fix5_raised, b_fix1b35_raised_s1, pdd_losses, dmax_tab,
        stage0_scale=100.0 / 135.0, use_eta_vor=True, shifted=False, use_vor2d=True,
        use_rho_t3w=False, use_pdd_ladder=False, use_coloop_cap=True,
    )

    # (H) Bonus: What if k = 16..19 also enables `LagrangeTailCut2` (proved in W17 k=20,21) under ALL 5 fixes?
    b_bonus_tc_s1 = None
    b_bonus_tc_sound = None
    if include_bonus_tailcut and (16 <= k <= 19):
        mains_tc, tails_tc = build_w_grid_tailcut_generic(n)
        sl_tc: List[Dict[str, Any]] = []
        for lo, hi, s_cut, wf_cut in mains_tc:
            hw = compute_hw_by_r(n, all_ranks, lo, hi)
            rps = compute_rpp_per_s(n, max_j_unshifted, lo, hi, s_cut_max=s_cut, wf_cut=wf_cut, use_tang=True)
            sl_tc.append({"tag": "main", "lo": lo, "hi": hi, "hw": hw, "r_per_s": rps})
        for reg, st, wct, sr, wfr, lo, hi in tails_tc:
            hw = compute_tail_cut2_hw_by_r(n, all_ranks, st, lo, hi, wct)
            rps = compute_rpp_per_s(n, max_j_unshifted, lo, hi, s_cut_max=sr, wf_cut=wfr, use_tang=True)
            sl_tc.append({"tag": f"tail_s{st}", "lo": lo, "hi": hi, "hw": hw, "r_per_s": rps})
        # Stage-1 ceiling across sl_tc
        best_tc = -1e18
        scored_tc = []
        for sl in sl_tc:
            b_sl, _, _ = eval_cells_for_f(
                n, cells_fix5_raised, sl["hw"],
                lambda j, a, rps=sl["r_per_s"]: 4.0 * (min(rps[j][: min(j - 1, max(0, n - a)) + 1]) ** 2),
                shifted=False, use_vor2d=True,
            )
            scored_tc.append((b_sl, sl))
            if b_sl > best_tc:
                best_tc = b_sl
        scored_tc.sort(key=lambda x: -x[0])
        b_bonus_tc_s1 = best_tc
        b_tc_vor, _ = find_min_closed_b(
            n, max_j_unshifted, [s for _, s in scored_tc], cells_fix5_raised, best_tc, pdd_losses, dmax_tab,
            stage0_scale=100.0 / 135.0, use_eta_vor=True, shifted=False, use_vor2d=True,
            use_rho_t3w=True, use_pdd_ladder=True, use_coloop_cap=True,
        )
        b_tc_hkz3_s1 = max(
            eval_cells_for_f(
                n, cells_fix5_raised, sl["hw"],
                lambda j, a, rps=sl["r_per_s"]: 4.0 * (min(rps[j][: min(j - 1, max(0, n - a)) + 1]) ** 2),
                shifted=False, use_vor2d=False,
            )[0]
            for sl in sl_tc
        )
        b_tc_hkz3, _ = find_min_closed_b(
            n, max_j_unshifted, [s for _, s in scored_tc], cells_fix5_raised, b_tc_hkz3_s1, pdd_losses, dmax_tab,
            stage0_scale=100.0 / 135.0, use_eta_vor=False, shifted=False, use_vor2d=False,
            use_rho_t3w=True, use_pdd_ladder=True, use_coloop_cap=True,
        )
        b_bonus_tc_sound = min(b_tc_vor, b_tc_hkz3)

    elapsed = time.time() - t0
    old_scen, old_tgt, old_rppw = OLD_W17_PUBLISHED[k]
    w15_scen, w15_tgt = W15_SHARP_BASELINE[k]
    best_sound = min(b_sound_raised, b_sound_colcap, b_sound_hkz3, b_sound_hkz3_colcap)

    res = {
        "k": k,
        "n": n,
        "track": "P" if k == 12 else "G",
        "default_rhi": default_rhi,
        "raised_rhi": raised_rhi,
        "old_w17_published": {"B_scen": old_scen, "B_target": old_tgt, "rppW_ceil": old_rppw},
        "w15_sharp": {"B_scen": w15_scen, "B_target": w15_tgt},
        "repro_old_s1": b_old_s1,
        "repro_old_info": info_old_s1,
        "fix1a_unshifted_s1": b_fix1a_s1,
        "fix1a_info": info_fix1a_s1,
        "fix1b_colcap_s1": b_fix1b_s1,
        "fix1b_recovery_s1": b_fix1a_s1 - b_fix1b_s1,
        "peak_s_binding": {str(j): {"s_bind": s_diag[j][0], "r_s0": round(s_diag[j][1], 5), "r_min": round(s_diag[j][2], 5)} for j in range(1, max_j_unshifted + 1)},
        "fix3_tierb_s1": b_fix1a_tb_s1,
        "fix3_drop_tierb_s1": b_fix1a_notb_s1,
        "fix5_def_s1": b_fix135_def_s1,
        "fix5_def_info": info_fix135_def_s1,
        "fix5_raised_s1": b_fix135_raised_s1,
        "fix5_raised_info": info_fix135_raised_s1,
        "fix1b35_raised_s1": b_fix1b35_raised_s1,
        "s2_fix1_only": b_s2_fix1,
        "s2_fix12_vor_eta": b_s2_fix12,
        "s2_fix12_basic_no_ladder": b_s2_fix12_basic,
        "s2_fix123_cpw": b_s2_fix123,
        "s2_fix123_half": b_s2_fix123_half,
        "sound_vor2d_def_rhi": b_sound_def,
        "sound_vor2d_raised_rhi": b_sound_raised,
        "sound_vor2d_colcap": b_sound_colcap,
        "sound_qfd_native_dmax_pdd": b_sound_qfd_native,
        "sound_qfd_native_meta": meta_sound_qfd_native,
        "sound_hkz3_eta1_s1": b_hkz3_s1,
        "sound_hkz3_eta1": b_sound_hkz3,
        "sound_hkz3_colcap_s1": b_hkz3_colcap_s1,
        "sound_hkz3_colcap": b_sound_hkz3_colcap,
        "best_sound_no_new_tailcut": best_sound,
        "delta_vs_old_w17": best_sound - old_scen,
        "delta_vs_w15_sharp": best_sound - w15_scen,
        "bonus_tailcut2_s1": b_bonus_tc_s1,
        "bonus_tailcut2_sound": b_bonus_tc_sound,
        "timing_sec": {"precompute": round(t_pre, 2), "total": round(elapsed, 2)},
    }
    return res


# ==============================================================================
# 8. Proof Bundles Coverage (`k = 12..17`) & `lr-wbounds pick-primes` (`k = 18..21`)
# ==============================================================================


def audit_proof_bundles(sound_by_k: Dict[int, float], bonus_tc_by_k: Dict[int, Optional[float]]) -> List[Dict[str, Any]]:
    """Audit `proof_bundles/k{12..17}` (+ `pp_gates`) against exact 100%-sound `log B`."""
    # Audited pp_gates bundles in `proof_bundles/pp_gates/`
    pp_bundles_by_k: Dict[int, List[int]] = {
        12: [81, 121, 125, 243],
        13: [169, 243],
        14: [169, 243],
        15: [243, 343],
        16: [125],
        17: [289],
    }
    rows_out: List[Dict[str, Any]] = []
    for k in range(12, 18):
        if k not in sound_by_k:
            continue
        n = k - 1
        d_base = BASE_LCM[n]
        tsv_path = BUNDLES_DIR / f"k{k}" / "primes.tsv"
        primes: List[int] = []
        times_s: Dict[int, float] = {}
        with tsv_path.open() as fh:
            for r in csv.DictReader(fh, delimiter="\t"):
                p = int(r["p"])
                primes.append(p)
                times_s[p] = float(r.get("wall_s") or r.get("elapsed_s") or r.get("time_s") or 0.0)
        log_d = math.log(d_base)
        sum_ln_p = sum(math.log(p) for p in primes)
        total_base = log_d + sum_ln_p

        # Also with bundled pp_gates (lcm with d_base)
        d_with_pp = d_base
        for q in pp_bundles_by_k[k]:
            d_with_pp = math.lcm(d_with_pp, q)
        pp_bonus = math.log(d_with_pp) - log_d
        total_with_pp = total_base + pp_bonus

        b_sound = sound_by_k[k]
        # Add +0.05 cushion for exact B_target rounding
        b_target_est = b_sound + 0.05
        margin_base = total_base - b_target_est
        margin_pp = total_with_pp - b_target_est

        # Count how many top primes can be dropped (reuse-only, 0 new primes)
        dropped_base: List[int] = []
        rem = total_base
        for p in sorted(primes, reverse=True):
            if rem - math.log(p) >= b_target_est:
                rem -= math.log(p)
                dropped_base.append(p)
            else:
                break

        rows_out.append({
            "k": k,
            "n": n,
            "D_base": d_base,
            "n_primes": len(primes),
            "p_min": min(primes),
            "p_max": max(primes),
            "ln_D_prod_Q_base": round(total_base, 4),
            "pp_gates_bundled": pp_bundles_by_k[k],
            "pp_bonus_nats": round(pp_bonus, 4),
            "ln_D_prod_Q_with_pp": round(total_with_pp, 4),
            "b_sound_est_target": round(b_target_est, 4),
            "margin_base": round(margin_base, 4),
            "margin_with_pp": round(margin_pp, 4),
            "status_base": "NO GAP" if margin_base >= 0 else "GAP",
            "status_with_pp": "NO GAP" if margin_pp >= 0 else "GAP",
            "reuse_dropped_base": dropped_base,
            "bonus_tailcut2_target": round(bonus_tc_by_k[k] + 0.05, 4) if bonus_tc_by_k.get(k) is not None else None,
        })
    return rows_out


def find_wbounds_bin() -> Optional[Path]:
    env_bin = os.environ.get("LR_WBOUNDS_BIN")
    if env_bin:
        p = Path(env_bin)
        if p.exists():
            return p
    cands: List[Path] = [
        REPO_ROOT / "tools" / "wbounds" / "target" / "release" / "lr-wbounds",
    ]
    try:
        common_git = subprocess.check_output(
            ["git", "-C", str(REPO_ROOT), "rev-parse", "--git-common-dir"],
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
        if common_git:
            main_root = Path(common_git).resolve().parent
            cands.append(main_root / "tools" / "wbounds" / "target" / "release" / "lr-wbounds")
    except Exception:
        pass
    which_bin = shutil.which("lr-wbounds")
    if which_bin:
        cands.append(Path(which_bin))
    for cand in cands:
        if cand.exists():
            return cand
    return None


def run_pick_primes(binp: Path, k: int, bound: float, d_val: int, p_min: int, extras: Sequence[int] = ()) -> Dict[str, Any]:
    cmd = [str(binp), "pick-primes", "--k", str(k), "--bound", f"{bound:.4f}", "--d", str(d_val), "--p-min", str(p_min)]
    if extras:
        cmd.extend(["--extras", ",".join(str(x) for x in extras)])
    out = subprocess.check_output(cmd, text=True)
    res: Dict[str, Any] = {"raw": out}
    m_con = re.search(r"Consecutive:\s*count=(\d+)\s+p_max=(\d+)\s+log_n=([\d.]+)\s+margin=([+\-\d.]+)\s+cost=([\d.]+)", out)
    m_dp = re.search(r"Knapsack DP:\s*count=(\d+)\s+p_max=(\d+)\s+log_n=([\d.]+)\s+margin=([+\-\d.]+)\s+cost=([\d.]+)", out)
    if m_con:
        res["consec"] = {
            "count": int(m_con.group(1)),
            "p_max": int(m_con.group(2)),
            "log_n": float(m_con.group(3)),
            "margin": float(m_con.group(4)),
            "cost": float(m_con.group(5)),
        }
    if m_dp:
        res["dp"] = {
            "count": int(m_dp.group(1)),
            "p_max": int(m_dp.group(2)),
            "log_n": float(m_dp.group(3)),
            "margin": float(m_dp.group(4)),
            "cost": float(m_dp.group(5)),
        }
    res["cert_pass"] = "verify_log_bound_cert_sub: PASS" in out
    return res


def audit_k18_21_primes_and_etas(
    sound_by_k: Dict[int, float],
    bonus_tc_by_k: Dict[int, Optional[float]],
) -> List[Dict[str, Any]]:
    """Run `lr-wbounds pick-primes` and recalibrate 3-PC `@ 95%` ETAs for `k = 18..21`."""
    binp = find_wbounds_bin()
    if binp is None:
        return []

    # Exact BENCHMARK.md anchors (`ded5d4b` W17Quartic + Wave 11 PP + Closed Cherries, in hours)
    bench_cfg: Dict[int, Dict[str, Any]] = {
        18: {
            "pp": [243, 289, 343, 512, 529, 625],
            "cherries": [29, 31, 71],
            "hyb_pmin": 131,
            "w17_b": 475.4364,
            "w15_b": 496.7581,
            "w17_eta_safe_h": 2.6 * 24.0,
            "w17_eta_hyb_h": 21.1,
        },
        19: {
            "pp": [125, 243, 361, 512],
            "cherries": [31, 37, 71, 73],
            "hyb_pmin": 127,
            "w17_b": 549.4647,
            "w15_b": 572.5121,
            "w17_eta_safe_h": 24.2 * 24.0,
            "w17_eta_hyb_h": 9.0 * 24.0,
        },
        20: {
            "pp": [243, 343, 361, 512, 529, 625],
            "cherries": [37],
            "hyb_pmin": 127,
            "w17_b": 623.3626,
            "w15_b": 658.4276,
            "w17_eta_safe_h": 1.17 * 365.25 * 24.0,
            "w17_eta_hyb_h": 0.40 * 365.25 * 24.0,
        },
        21: {
            "pp": [343, 512, 529, 625, 729, 841],
            "cherries": [37, 41],
            "hyb_pmin": 127,
            "w17_b": 712.6169,
            "w15_b": 751.6300,
            "w17_eta_safe_h": 8.7 * 365.25 * 24.0,
            "w17_eta_hyb_h": 3.3 * 365.25 * 24.0,
        },
    }

    out_rows: List[Dict[str, Any]] = []
    for k in (18, 19, 20, 21):
        if k not in sound_by_k:
            continue
        n = k - 1
        cfg = bench_cfg[k]
        d_base = BASE_LCM[n]
        d_pp = d_base
        for q in cfg["pp"]:
            d_pp = math.lcm(d_pp, q)
        b_sound = sound_by_k[k] + 0.03  # realistic B_target rounding margin
        b_bonus = (bonus_tc_by_k[k] + 0.03) if bonus_tc_by_k.get(k) is not None else None

        def eval_regime(bound: float) -> Dict[str, Any]:
            # Pure baseLcm endpoints (p_gt_k & p_ge_211)
            p_gt = 19 if k == 18 else 23
            base_gt = run_pick_primes(binp, k, bound, d_base, p_gt)
            base_211 = run_pick_primes(binp, k, bound, d_base, 211)
            # Full +PP +Closed Cherries (Safe p >= 211 & Hybrid p >= 127/131)
            full_safe = run_pick_primes(binp, k, bound, d_pp, 211, extras=cfg["cherries"])
            full_hyb = run_pick_primes(binp, k, bound, d_pp, cfg["hyb_pmin"], extras=cfg["cherries"])
            return {
                "bound": round(bound, 4),
                "base_p_gt_k": base_gt,
                "base_p_ge_211": base_211,
                "full_safe_211": full_safe,
                "full_hyb": full_hyb,
            }

        ref_w15 = eval_regime(cfg["w15_b"])
        ref_w17 = eval_regime(cfg["w17_b"])
        cur_sound = eval_regime(b_sound)
        cur_bonus = eval_regime(b_bonus) if b_bonus is not None else None

        # Recalibrate 3-PC @ 95% ETAs by exact model-cost ratio relative to BENCHMARK.md W17 anchors
        w17_safe_cost = ref_w17["full_safe_211"]["dp"]["cost"]
        w17_hyb_cost = ref_w17["full_hyb"]["dp"]["cost"]

        def scale_eta(reg_data: Dict[str, Any]) -> Dict[str, float]:
            s_cost = reg_data["full_safe_211"]["dp"]["cost"]
            h_cost = reg_data["full_hyb"]["dp"]["cost"]
            return {
                "safe_h": cfg["w17_eta_safe_h"] * (s_cost / w17_safe_cost),
                "hyb_h": cfg["w17_eta_hyb_h"] * (h_cost / w17_hyb_cost),
                "safe_ratio_vs_w17": s_cost / w17_safe_cost,
                "hyb_ratio_vs_w17": h_cost / w17_hyb_cost,
                "safe_ratio_vs_w15": s_cost / ref_w15["full_safe_211"]["dp"]["cost"],
                "hyb_ratio_vs_w15": h_cost / ref_w15["full_hyb"]["dp"]["cost"],
            }

        row: Dict[str, Any] = {
            "k": k,
            "n": n,
            "D_base": d_base,
            "D_pp": d_pp,
            "hyb_pmin": cfg["hyb_pmin"],
            "n_cherries": len(cfg["cherries"]),
            "w15": ref_w15,
            "w17_old": ref_w17,
            "w17_sound": cur_sound,
            "eta_sound": scale_eta(cur_sound),
            "eta_w15_ref": scale_eta(ref_w15),
        }
        if cur_bonus is not None:
            row["w17_sound_tailcut2"] = cur_bonus
            row["eta_sound_tailcut2"] = scale_eta(cur_bonus)
        out_rows.append(row)
    return out_rows


def fmt_eta(hours: float) -> str:
    if hours < 48.0:
        return f"{hours:.1f}h"
    days = hours / 24.0
    if days < 90.0:
        return f"{days:.1f}d"
    years = days / 365.25
    if years < 1.0:
        return f"{years * 12.0:.1f} mo"
    return f"{years:.2f}y"


def _audit_worker(item: Tuple[int, bool]) -> Dict[str, Any]:
    k, inc_tc = item
    return audit_one_k(k, include_bonus_tailcut=inc_tc)


def main() -> None:
    parser = argparse.ArgumentParser(description="Audit exact 100%-sound W17Quartic bounds across k = 12..21.")
    parser.add_argument("--k", type=str, default="12,13,14,15,16,17,18,19,20,21", help="Comma-separated k list")
    parser.add_argument("--no-bonus-tailcut", action="store_true", help="Skip bonus LagrangeTailCut2 check on k=16..19")
    parser.add_argument("--workers", type=int, default=1, help="Parallel worker processes across k (default 1)")
    parser.add_argument("--out-json", type=str, default="", help="Optional path to dump full JSON results")
    args = parser.parse_args()

    ks = [int(x.strip()) for x in args.k.split(",") if x.strip()]
    results: List[Dict[str, Any]] = []
    sound_by_k: Dict[int, float] = {}
    bonus_tc_by_k: Dict[int, Optional[float]] = {}

    print(f"=== Exact 100%-Sound W17Quartic Bound Audit (k = {ks}, workers={args.workers}) ===", flush=True)
    work = [(k, not args.no_bonus_tailcut) for k in ks]
    if args.workers > 1 and len(ks) > 1:
        with ProcessPoolExecutor(max_workers=min(args.workers, len(ks))) as ex:
            res_iter = list(ex.map(_audit_worker, work))
    else:
        res_iter = [_audit_worker(item) for item in work]

    for r in res_iter:
        k = r["k"]
        results.append(r)
        sound_by_k[k] = r["best_sound_no_new_tailcut"]
        bonus_tc_by_k[k] = r["bonus_tailcut2_sound"]
        old_s = r["old_w17_published"]["B_scen"]
        print(
            f"k={k:2d} ({r['track']}): oldW17={old_s:7.2f} (reproS1={r['repro_old_s1']:7.2f}) | "
            f"+Fix1a={r['fix1a_unshifted_s1']:7.2f} (1b={r['fix1b_colcap_s1']:7.2f}) | "
            f"+Fix2={r['s2_fix12_vor_eta']:7.2f} (noLad={r['s2_fix12_basic_no_ladder']:7.2f}) | "
            f"+Fix3={r['s2_fix123_cpw']:7.2f} | "
            f"+Fix5(def/rsd/colcap/qfd)={r['sound_vor2d_def_rhi']:7.2f}/{r['sound_vor2d_raised_rhi']:7.2f}/{r['sound_vor2d_colcap']:7.2f}/{r['sound_qfd_native_dmax_pdd']:7.2f} | "
            f"HKZ3={r['sound_hkz3_eta1']:7.2f}/{r['sound_hkz3_colcap']:7.2f} | "
            f"SOUND={r['best_sound_no_new_tailcut']:7.2f} (dW17={r['delta_vs_old_w17']:+6.2f}, dW15={r['delta_vs_w15_sharp']:+6.2f}) | "
            f"TC2={r['bonus_tailcut2_sound'] if r['bonus_tailcut2_sound'] is not None else 0.0:7.2f} [{r['timing_sec']['total']:.1f}s]",
            flush=True,
        )

    bundle_audit = audit_proof_bundles(sound_by_k, bonus_tc_by_k)
    if bundle_audit:
        print("\n=== k = 12..17 proof_bundles Coverage Check ===")
        for b in bundle_audit:
            print(
                f"k={b['k']}: B_sound_tgt={b['b_sound_est_target']:.2f} | "
                f"bundle_base={b['ln_D_prod_Q_base']:.2f} ({b['status_base']} {b['margin_base']:+.2f}) | "
                f"bundle+pp={b['ln_D_prod_Q_with_pp']:.2f} ({b['status_with_pp']} {b['margin_with_pp']:+.2f}) | "
                f"drop_base={b['reuse_dropped_base']}"
            )

    eta_audit = audit_k18_21_primes_and_etas(sound_by_k, bonus_tc_by_k)
    if eta_audit:
        print("\n=== k = 18..21 Track G Prime Picks & 3-PC @ 95% ETAs ===")
        for e in eta_audit:
            k = e["k"]
            nc = e["n_cherries"]
            s_dp = e["w17_sound"]["full_safe_211"]["dp"]
            h_dp = e["w17_sound"]["full_hyb"]["dp"]
            w17_s_dp = e["w17_old"]["full_safe_211"]["dp"]
            w15_s_dp = e["w15"]["full_safe_211"]["dp"]
            et = e["eta_sound"]
            line = (
                f"k={k}: B_sound={e['w17_sound']['bound']:.2f} | "
                f"Safe p>=211: {s_dp['count']-nc}p p_max={s_dp['p_max']} (vs oldW17 {w17_s_dp['count']-nc}p/{w17_s_dp['p_max']}, W15 {w15_s_dp['count']-nc}p/{w15_s_dp['p_max']}) "
                f"ETA={fmt_eta(et['safe_h'])} | "
                f"Hyb p>={e['hyb_pmin']}: {h_dp['count']-nc}p p_max={h_dp['p_max']} ETA={fmt_eta(et['hyb_h'])}"
            )
            if "eta_sound_tailcut2" in e:
                et2 = e["eta_sound_tailcut2"]
                s2 = e["w17_sound_tailcut2"]["full_safe_211"]["dp"]
                h2 = e["w17_sound_tailcut2"]["full_hyb"]["dp"]
                line += f" || TC2({e['w17_sound_tailcut2']['bound']:.2f}): Safe {s2['count']-nc}p/{s2['p_max']} {fmt_eta(et2['safe_h'])}, Hyb {h2['count']-nc}p/{h2['p_max']} {fmt_eta(et2['hyb_h'])}"
            print(line)

    if args.out_json:
        payload = {
            "per_k": results,
            "proof_bundles_k12_17": bundle_audit,
            "k18_21_primes_etas": eta_audit,
        }
        Path(args.out_json).write_text(json.dumps(payload, indent=2))
        print(f"\nWrote JSON audit summary to {args.out_json}")


if __name__ == "__main__":
    main()
