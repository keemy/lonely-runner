#!/usr/bin/env python3
"""Deterministic 100%-sound, zero-hcell, zero-hcone, 16-way sharded pure-kernel Wave N2 emitter
for `k = 18, 19, 20, 21` (`n = 17, 18, 19, 20`, Track `G`, RAW `baseLcm`):
  - `LonelyRunner/Sieve/StagedCellsN2Delta{k}_Shard00..15.lean`
  - `LonelyRunner/Sieve/StagedCellsN2Delta{k}.lean`

Targets:
  - `LonelyRunner.Sieve.QuarticN2Kernel` (`0c53e47`)
  - `LonelyRunner.Sieve.RelationCapsSpecConeV5` (`92e7647`)
  - `LonelyRunner.Sieve.GenumCapsN2` (`cc0b361`)

Stack:
  1. Pure-kernel `capN2_{n} = min (scCapConeV5_{n}Full) (capFromList genumCaps{n}_n2 ...)`
     (ZERO `hcell`, ZERO `hcone`, taking ONLY `hgen : HasRelationCellCaps n genumCaps{n}_n2`).
  2. Wave N2 `QuarticRppN2Entry.aniso` (HKZ-3 anisotropic `s = j - 1` and `s = j - 2` lifts
     via `checkRppN2Sjm1Q`, `checkRppN2Sjm2CellQ`, `liftAniso2Hkz3ExactQ`) + exact `sMax = n - a`.
  3. Wave N1c Stage-2 tail closure (`TailGe` class-weight cut `.tailGeDmax`/`.tailGePdd` and
     4-block `TailLe` Lagrange `.tailLeLagrangeDmax`/`.tailLeLagrangePdd`) on bi-directional
     `WTailLayerN2` cascades over RAW `baseLcm`.
  4. 16-way balanced sharding (`N2Shard` / `N2ShardedRound` / `N2ShardedLadderValid`) for safe
     4-at-a-time `lake build` compilation, with `n2ShardedLadderValid_mono_pdd` +
     `nqFloor_le_primes_prod_of_primeCert` discharging generic `of_primeCert` (ZERO `hPdd`)
     and concrete Track `G` / Hybrid prime-cert endpoints.

Python 3.9+ clean; `--workers` capped at `<= 4`.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import ctypes
from fractions import Fraction
from functools import lru_cache
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import emit_w17_quartic_k20_21 as e0  # noqa: E402
import emit_w17_sound_k20_21 as ew  # noqa: E402
import probe_sound_w17_bounds as ps  # noqa: E402

REPO_ROOT = SCRIPT_DIR.parent
SIEVE_DIR = REPO_ROOT / "LonelyRunner" / "Sieve"

HKZ3_SCALE = 100_000_000
N_SHARDS = 16

# Per-k configuration: (n, r_hi, D_base, facs_base, default_b_target, ladder_mids, prime_mins)
K_CONFIGS: Dict[int, Dict[str, Any]] = {
    18: {
        "n": 17,
        "r_hi": 13,
        "D": 12_252_240,
        "facs": [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)],
        "b_target": Fraction(46650, 100),  # 466.50 (QuarticStage0Boost -> 503 + 28-slice N2 aniso)
        "aniso_mids": [Fraction(499, 1), Fraction(496, 1), Fraction(494, 1), Fraction(492, 1), Fraction(486, 1), Fraction(478, 1), Fraction(471, 1)],
        "fine_ign_mids": [Fraction(503, 1)],
        "ladder_mids": [
            Fraction(590, 1), Fraction(545, 1), Fraction(510, 1),
        ],
        "prime_mins": [("p_gt_18", 19), ("p_ge_163", 163), ("p_ge_211", 211), ("p_ge_257", 257)],
        "genum_def": "genumCaps17_n2",
        "v5_def": "scCapConeV5_17Full",
        "v5_sound": "scCapConeV5_17Full_sound",
        "subset_dmax": [1, 1, 2, 4, 8, 24, 80, 2380, 161840],
    },
    19: {
        "n": 18,
        "r_hi": 13,
        "D": 232_792_560,
        "facs": [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)],
        "b_target": Fraction(54200, 100),  # 542.00 (QuarticStage0Boost -> 579 + 28-slice N2 aniso)
        "aniso_mids": [Fraction(576, 1), Fraction(573, 1), Fraction(569, 1), Fraction(563, 1), Fraction(555, 1), Fraction(548, 1)],
        "fine_ign_mids": [Fraction(579, 1)],
        "ladder_mids": [
            Fraction(692, 1), Fraction(655, 1), Fraction(615, 1), Fraction(592, 1),
        ],
        "prime_mins": [("p_gt_19", 23), ("p_ge_211", 211), ("p_ge_331", 331)],
        "genum_def": "genumCaps18_n2",
        "v5_def": "scCapConeV5_18Full",
        "v5_sound": "scCapConeV5_18Full_sound",
        "subset_dmax": [1, 1, 2, 4, 8, 24, 80, 2016, 96768],
    },
    20: {
        "n": 19,
        "r_hi": 14,
        "D": 232_792_560,
        "facs": [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)],
        "b_target": Fraction(62800, 100),  # 628.00 (QuarticStage0Boost -> 647.0 + 27-slice N2 aniso)
        "aniso_mids": [Fraction(635, 1)],
        "fine_ign_mids": [Fraction(671, 1), Fraction(660, 1), Fraction(647, 1)],
        "ladder_mids": [
            Fraction(815, 1), Fraction(775, 1), Fraction(745, 1), Fraction(710, 1), Fraction(680, 1),
        ],
        "prime_mins": [("p_gt_20", 23), ("p_ge_211", 211), ("p_ge_347", 347)],
        "genum_def": "genumCaps19_n2",
        "v5_def": "scCapConeV5_19Full",
        "v5_sound": "scCapConeV5_19Full_sound",
        "subset_dmax": [1, 1, 2, 4, 8, 24, 72, 1596, 60648],
    },
    21: {
        "n": 20,
        "r_hi": 14,
        "D": 232_792_560,
        "facs": [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)],
        "b_target": Fraction(72500, 100),  # 725.00 (QuarticStage0Boost -> 765 + 28-slice N2 aniso)
        "aniso_mids": [Fraction(760, 1), Fraction(755, 1), Fraction(749, 1), Fraction(743, 1), Fraction(737, 1), Fraction(731, 1)],
        "fine_ign_mids": [Fraction(765, 1)],
        "ladder_mids": [
            Fraction(920, 1), Fraction(860, 1), Fraction(800, 1), Fraction(780, 1),
        ],
        "prime_mins": [("p_gt_21", 23), ("p_ge_211", 211), ("p_ge_401", 401)],
        "genum_def": "genumCaps20_n2",
        "v5_def": "scCapConeV5_20Full",
        "v5_sound": "scCapConeV5_20Full_sound",
        "subset_dmax": [1, 1, 2, 4, 8, 24, 72, 1440, 46080],
    },
}

# Verified Wave N2 `GenumCapsN2` overrides on top of W15 (n=17,18) / W16 (n=19,20)
GENUM_N2_OVERRIDES: Dict[int, Dict[Tuple[int, int], int]] = {
    17: {(5, 10): 1140, (5, 11): 1287, (5, 13): 1553, (6, 9): 15299},
    18: {(5, 11): 839, (5, 13): 1009, (5, 14): 1009, (6, 9): 11699, (6, 10): 15999, (6, 11): 18799},
    19: {(6, 10): 12699, (6, 11): 16299},
    20: {(6, 9): 8999, (6, 10): 12699, (6, 11): 14999},
}

# Low-W Stage-2 bottom-up telescoping TailLe/TailGe cascade layers `(s_t, w_cut)`
LOW_W_S2_CASCADE: List[Tuple[int, Fraction]] = [
    (6, Fraction(1, 10 ** 22)),
    (6, Fraction(1, 10 ** 13)),
    (6, Fraction(1, 10 ** 8)),
    (6, Fraction(1, 10 ** 5)),
    (6, Fraction(1, 10 ** 3)),
    (6, Fraction(1, 10 ** 2)),
    (10, Fraction(1, 10 ** 9)),
    (14, Fraction(1, 10 ** 18)),
]


# ==============================================================================
# 1. Exact Compiled Cap Table Loader (`scCapConeV5_{n}Full` /\ `genumCaps{n}_n2`)
# ==============================================================================


def _parse_hi_rank_caps(n: int) -> Dict[Tuple[int, int], int]:
    txt = (SIEVE_DIR / "SpecConeV5Shards" / "HiRank.lean").read_text(encoding="utf-8")
    m = re.search(rf"def scCapHi_{n}\s*\(r a : ℕ\) : ℕ :=\s*match r with(.*?)\|\s*_ => 0", txt, re.S)
    if m is None:
        raise ValueError(f"Could not find scCapHi_{n} in HiRank.lean")
    out: Dict[Tuple[int, int], int] = {}
    for line in m.group(1).splitlines():
        rm = re.search(r"\|\s*(\d+)\s*=>\s*lookupCap\s+a\s*\[(.*?)\]", line)
        if rm:
            rv = int(rm.group(1))
            for am in re.finditer(r"\(\s*(\d+)\s*,\s*(\d+)\s*\)", rm.group(2)):
                out[(rv, int(am.group(1)))] = int(am.group(2))
    return out


def _parse_v5_r67_caps(n: int) -> Dict[Tuple[int, int], int]:
    txt = (SIEVE_DIR / "SpecConeV5Shards" / f"Cells{n}.lean").read_text(encoding="utf-8")
    m = re.search(rf"def scCapV5_{n}_r67\s*\(r a : ℕ\) : ℕ :=\s*match r, a with(.*?)\|\s*r, a =>", txt, re.S)
    if m is None:
        raise ValueError(f"Could not find scCapV5_{n}_r67 in Cells{n}.lean")
    out: Dict[Tuple[int, int], int] = {}
    for rm in re.finditer(r"\|\s*(\d+)\s*,\s*(\d+)\s*=>\s*(\d+)", m.group(1)):
        out[(int(rm.group(1)), int(rm.group(2)))] = int(rm.group(3))
    return out


def load_genum_n2_caps(n: int) -> Dict[Tuple[int, int], int]:
    # Start from W15/W16 base via probe_sound_w17_bounds, then apply exact GenumCapsN2 overrides
    base = ps._load_genum_w15_r6(n) if n in (17, 18) else ps._load_genum_w16_high(n)
    out = dict(base)
    out.update(GENUM_N2_OVERRIDES[n])
    return out


def rat_floor_sig(q: Fraction, sig: int = 3) -> Fraction:
    """Compact rational floor `<= q` with roughly `sig` significant decimal digits."""
    if q <= 0:
        return Fraction(0, 1)
    qf = float(q)
    if qf <= 0.0:
        return Fraction(0, 1)
    exp10 = int(math.floor(math.log10(qf))) - (sig - 1)
    if exp10 >= 0:
        step = 10 ** exp10
        num = q.numerator // (q.denominator * step)
        out = Fraction(num * step, 1)
    else:
        den = 10 ** (-exp10)
        num = (q.numerator * den) // q.denominator
        out = Fraction(num, den)
    assert out <= q
    return out


def rat_ceil_sig(q: Fraction, sig: int = 7) -> Fraction:
    """Compact rational ceiling `>= q` with roughly `sig` significant decimal digits."""
    if q <= 0:
        return Fraction(0, 1)
    qf = float(q)
    if qf <= 0.0:
        return Fraction(1, 10 ** max(1, sig))
    exp10 = int(math.floor(math.log10(qf))) - (sig - 1)
    if exp10 >= 0:
        step = 10 ** exp10
        num = (q.numerator + q.denominator * step - 1) // (q.denominator * step)
        out = Fraction(num * step, 1)
    else:
        den = 10 ** (-exp10)
        num = (q.numerator * den + q.denominator - 1) // q.denominator
        out = Fraction(num, den)
    assert out >= q
    return out


def synthesize_rat_log_cert_1(x_u: Fraction, b_q: Fraction) -> Optional[Tuple[int, int, Fraction]]:
    """Synthesize `(m, t, r_rem)` passing `checkRatLogCert 1 x_u b_q ⟨m, t, r_rem⟩`."""
    two_b = 2 * b_q
    m_int = int(math.floor(two_b))
    r_rem = two_b - m_int
    if ew._fast_check_rat_log_cert_1(x_u, b_q, m_int, 1, Fraction(0, 1)):
        return (m_int, 1, Fraction(0, 1))
    for t_terms in (4, 10, 18, 22, 26):
        if ew._fast_check_rat_log_cert_1(x_u, b_q, m_int, t_terms, r_rem):
            return (m_int, t_terms, r_rem)
    return None


def synthesize_rat_log_cert_2(ratio: Fraction, b_q: Fraction) -> Optional[Tuple[int, int, Fraction]]:
    """Synthesize `(m, t, r_rem)` passing `checkRatLogCert 2 ratio b_q ⟨m, t, r_rem⟩`."""
    two_b = 2 * b_q
    m_int = int(math.floor(two_b))
    r_rem = two_b - m_int
    for t_terms in (18, 22, 26):
        if e0.check_rat_log_cert(2, ratio, b_q, m_int, t_terms, r_rem):
            return (m_int, t_terms, r_rem)
    return None


def build_n2_caps(n: int, r_hi: int) -> Tuple[Dict[Tuple[int, int], int], List[Tuple[int, int, int]]]:
    """Exact mirror of `capN2_{n} r a = min (scCapConeV5_{n}Full r a) (capFromList genumCaps{n}_n2 ...)`."""
    sc3 = ps._parse_sc_cap_cone(SIEVE_DIR / "RelationCapsSpecConeV3.lean", f"scCapConeV3_{n}")
    hi = _parse_hi_rank_caps(n)
    r67 = _parse_v5_r67_caps(n)
    gm = load_genum_n2_caps(n)

    caps: Dict[Tuple[int, int], int] = {}
    active: List[Tuple[int, int, int]] = []
    for r in range(1, r_hi + 1):
        for a in range(r + 1, n + 1):
            # scCapConeV3_{n}Full
            if r <= 11:
                c_v3 = sc3.get((r, a), 0)
            else:
                c_v3 = a ** r
            # minCapOnRange 12 13 ... scCapHi_{n}
            if 12 <= r <= 13 and (r, a) in hi:
                c_v5 = min(c_v3, hi[(r, a)])
            else:
                c_v5 = c_v3
            # minCapOnRange 6 7 ... scCapV5_{n}_r67
            if 6 <= r <= 7 and (r, a) in r67:
                c_v5 = min(c_v5, r67[(r, a)])
            # min with GenumCapsN2
            g_val = gm.get((r, a), c_v5)
            d = min(c_v5, g_val)
            caps[(r, a)] = d
            if d > 0:
                active.append((r, a, d))
    return caps, active


# ==============================================================================
# 2. Exact Rational Mirrors of `QuarticN2Kernel.lean` (§1–§4)
# ==============================================================================


@lru_cache(maxsize=None)
def hkz3_tail_const(L: int) -> Fraction:
    if L <= 0:
        return Fraction(0, 1)
    if L == 1:
        return Fraction(1, 1)
    if L == 2:
        return Fraction(7, 4)
    if L == 3:
        return Fraction(29, 12)
    return 1 + Fraction(3, 4) * hkz3_tail_const(L - 1)


@lru_cache(maxsize=None)
def hkz3_adj_const(L: int) -> Fraction:
    if L <= 1:
        return Fraction(0, 1)
    if L == 2:
        return Fraction(1, 1)
    if L == 3:
        return Fraction(4, 3)
    return 1 + Fraction(3, 7) * (hkz3_tail_const(L - 1) - 1)


def lift_aniso2_pair_q(j: int, a: int, b: int, c2: Fraction, alpha_sq: Fraction, prev_fs: Sequence[Fraction]) -> Fraction:
    fa = Fraction(0, 1) if a == 0 else (prev_fs[a - 1] if a - 1 < len(prev_fs) else Fraction(0, 1))
    if b == a + 1:
        ca = hkz3_adj_const(j - a)
        return (c2 + ((1 - alpha_sq) / ca) * fa) / (alpha_sq + (1 - alpha_sq) / ca)
    fb = prev_fs[b - 1] if b - 1 < len(prev_fs) else Fraction(0, 1)
    ca = hkz3_tail_const(b - a)
    cb = hkz3_tail_const(j - b)
    if cb <= ca:
        return (c2 + (1 - alpha_sq) * (fa / ca + fb * (1 / cb - 1 / ca))) / (alpha_sq + (1 - alpha_sq) / cb)
    return (c2 + ((1 - alpha_sq) / ca) * fa) / (alpha_sq + (1 - alpha_sq) / ca)


def lift_aniso2_hkz3_exact_q(j: int, c2: Fraction, alpha_sq: Fraction, prev_fs: Sequence[Fraction]) -> Fraction:
    if j < 2:
        return Fraction(0, 1)
    best: Optional[Fraction] = None
    for a in range(j):
        for b in range(a + 1, j):
            v = lift_aniso2_pair_q(j, a, b, c2, alpha_sq, prev_fs)
            if best is None or v < best:
                best = v
    return best if best is not None else Fraction(0, 1)


def lift_aniso1_branch_q(j: int, a: int, c1: Fraction, alpha_sq: Fraction, prev_fs: Sequence[Fraction]) -> Fraction:
    """Exact mirror of `QuarticN2Kernel.liftAniso1BranchQ`."""
    if a == 0:
        return c1 / (alpha_sq + (1 - alpha_sq) / hkz3_tail_const(j))
    p_prev = prev_fs[a - 1] if a - 1 < len(prev_fs) else Fraction(0, 1)
    c_tail = hkz3_tail_const(j - a)
    num = c1 + ((1 - alpha_sq) / c_tail) * p_prev
    den = alpha_sq + (1 - alpha_sq) / c_tail
    return num / den


def lift_aniso1_hkz3_q(j: int, c1: Fraction, alpha_sq: Fraction, prev_fs: Sequence[Fraction]) -> Fraction:
    """Exact mirror of `QuarticN2Kernel.liftAniso1Hkz3Q`."""
    if j <= 0:
        return c1
    return min(lift_aniso1_branch_q(j, a, c1, alpha_sq, prev_fs) for a in range(j))


def max_non_sup_card_submod(n: int, j: int, s: int, k_star: int, rho: int) -> int:
    if rho <= j - s - 2:
        return max(0, n + rho - j - k_star)
    return max(0, n - s - k_star)


def max_non_sup_sdiff_card_submod(n: int, j: int, s: int, k_star: int, rho: int) -> int:
    if rho <= j - s - 1:
        return max(0, n + rho - j - 1 - k_star)
    return max(0, n - s - k_star)


def check_rpp_n2_cell_q(n: int, j: int, s: int, k_g: int, w_hi: Fraction, case_a: bool, c: Dict[str, Any]) -> bool:
    """Exact mirror of `QuarticN2Kernel.checkRppN2CellQ` (`2 <= j - s`, general `0 <= lam <= 1`)."""
    g = Fraction(1, n + 1)
    half = Fraction(1, 2)
    w_lo, w_hi_c = c["wLo"], c["wHi"]
    lam, a2, r1, r2 = c["lam"], c["alphaSq"], c["r1"], c["r2"]
    w_g_hi = min(w_hi_c, min(Fraction(k_g, 2), w_hi)) if case_a else min(w_hi_c, min(Fraction(k_g, 2), w_hi - half))
    w_off_hi = max(Fraction(0, 1), w_hi - max(half, w_lo)) if case_a else max(Fraction(0, 1), w_hi - w_lo)
    h_off_single = Fraction(1, 1) if lam == 0 else (Fraction(1, 1) + lam * lam * half / w_lo)
    h_g_up = Fraction(1, 1) + ((1 - lam) ** 2) * (Fraction(1, 1) - w_lo / w_hi)
    if not (
        2 <= j - s and j <= n - 2 and 2 <= k_g <= n - j and w_hi > 0
        and 0 <= w_lo <= w_hi_c and 0 <= lam <= 1 and (lam == 0 or w_lo > 0)
        and r1 >= 0 and r2 >= 0 and 0 < a2 <= 1 and r1 * r1 <= a2 * r2 * r2
        and 8 * r2 * r2 * h_off_single <= (1 - 2 * g) ** 2
        and 8 * r1 * r1 <= (1 - 2 * g) ** 2
        and h_g_up >= 0 and 2 * k_g * g <= 2
    ):
        return False
    if not e0.check_tang_edge_q(case_a, k_g, r1, w_g_hi, h_g_up, (Fraction(2, 1) - 2 * k_g * g) ** 2):
        return False
    # Superset H >= G_* (rho = 3..j-s+1): direct H bound OR split H = G_* U A
    for off in range(j - s - 1):
        rho = off + 3
        max_a = (n + rho - j - 2 - k_g) if rho <= j - s else (n - s - k_g)
        for k_a in range(1, max_a + 1):
            k_h = k_g + k_a
            w_a = min(Fraction(k_a, 2), w_off_hi)
            tl = Fraction(0, 1) if lam == 0 else (lam * lam * w_a / w_lo)
            h_a = Fraction(rho, 1) if lam == 0 else (Fraction(rho, 1) + lam * lam * w_a / w_lo)
            w_h_t = min(Fraction(k_h, 2), min(w_hi_c + Fraction(k_a, 2), w_hi))
            w_h_f = min(Fraction(k_h, 2), min(w_hi_c + Fraction(k_a, 2), w_hi - half))
            h_h_t = Fraction(rho - 1, 1) + ((1 - lam) ** 2) * max(Fraction(0, 1), Fraction(1, 1) - max(half, w_lo) / w_hi) + tl
            h_h_f = Fraction(rho - 1, 1) + ((1 - lam) ** 2) * max(Fraction(0, 1), Fraction(1, 1) - w_lo / w_hi) + tl
            direct_ok = (
                2 * k_h * g <= rho
                and e0.check_tang_edge_q(True, k_h, r2, w_h_t, h_h_t, (Fraction(rho, 1) - 2 * k_h * g) ** 2)
                and (case_a or e0.check_tang_edge_q(False, k_h, r2, w_h_f, h_h_f, (Fraction(rho, 1) - 2 * k_h * g) ** 2))
            )
            if direct_ok:
                continue
            split_ok = (
                2 * k_a * g <= rho - 2
                and e0.check_tang_edge_q(not case_a, k_a, r2, w_a, h_a, (Fraction(rho - 2, 1) - 2 * k_a * g) ** 2)
                and e0.check_tang_edge_q(False, k_a, r2, w_a, h_a, (Fraction(rho - 2, 1) - 2 * k_a * g) ** 2)
            )
            if not split_ok:
                return False
    # Non-superset H (rho = 2..j-s)
    for off in range(j - s - 1):
        rho = off + 2
        max_disj = max_non_sup_card_submod(n, j, s, k_g, rho)
        max_sd = max_non_sup_sdiff_card_submod(n, j, s, k_g, rho)
        for k_d in range(1, max_disj + 1):
            w_d = min(Fraction(k_d, 2), w_off_hi)
            h_d = Fraction(rho, 1) if lam == 0 else (Fraction(rho, 1) + lam * lam * w_d / w_lo)
            if 2 * k_d * g > rho:
                return False
            rhs = (Fraction(rho, 1) - 2 * k_d * g) ** 2
            if not e0.check_tang_edge_q(not case_a, k_d, r2, w_d, h_d, rhs):
                return False
            if not e0.check_tang_edge_q(False, k_d, r2, w_d, h_d, rhs):
                return False
        for k_a in range(1, max_sd + 1):
            w_a = min(Fraction(k_a, 2), w_off_hi)
            h_a = Fraction(rho, 1) if lam == 0 else (Fraction(rho, 1) + lam * lam * w_a / w_lo)
            if 2 * k_a * g > rho - 1:
                return False
            rhs = (Fraction(rho - 1, 1) - 2 * k_a * g) ** 2
            if not e0.check_tang_edge_q(not case_a, k_a, r2, w_a, h_a, rhs):
                return False
            if not e0.check_tang_edge_q(False, k_a, r2, w_a, h_a, rhs):
                return False
    return True


def check_rpp_s0_tang_skip_q(
    n: int, j: int, g: Fraction, r: Fraction, w_lo: Fraction, w_hi: Fraction, skip_min_k: int
) -> bool:
    """Exact mirror of `QuarticN2Kernel.checkRppS0TangSkipQ`."""
    if not (g >= 0 and r >= 0 and w_lo > 0 and w_lo <= w_hi):
        return False
    if 2 * n * g > j + 1:
        return False
    if not e0.check_tang_edge_q(True, n, r, w_hi, Fraction(j, 1), (Fraction(j + 1, 1) - 2 * n * g) ** 2):
        return False
    c_slope = Fraction(1, 1) / w_hi
    half = Fraction(1, 2)
    for rho in range(2, j + 1):
        k_max = min(n - 1, n + rho - (j + 2))
        for k in range(1, k_max + 1):
            if rho == 2 and k >= skip_min_k:
                continue
            if k + j + 2 <= n + rho:
                wg_min = max(Fraction(0, 1), w_lo - Fraction(n - k, 2))
                wg_max = min(Fraction(k, 2), w_hi)
                if wg_max < wg_min:
                    continue
                if 2 * k * g > rho:
                    return False
                rhs_sq = (Fraction(rho, 1) - 2 * k * g) ** 2
                if not e0.check_tang_quad_pair_q(False, k, r, Fraction(rho, 1), c_slope, wg_min, min(wg_max, w_hi - half), rhs_sq):
                    return False
                if not e0.check_tang_quad_pair_q(True, k, r, Fraction(rho, 1), c_slope, max(wg_min, half), wg_max, rhs_sq):
                    return False
    return True


def check_coloop_lambda_tang_cell_skip_q(
    n: int, j: int, s: int, g: Fraction, r: Fraction, w_hi: Fraction, skip_min_k: int, case_a: bool,
    wf_lo: Fraction, wf_hi: Fraction, lam: Fraction,
) -> bool:
    """Exact mirror of `QuarticN2Kernel.checkColoopLambdaTangCellSkipQ`."""
    if not (0 <= wf_lo <= wf_hi and wf_hi > 0 and 0 <= lam <= 1 and (lam == 0 or wf_lo > 0)):
        return False
    k_f = n - s
    half = Fraction(1, 2)
    w_cap = max(Fraction(0, 1), min(half, w_hi - wf_lo)) if case_a else half
    alpha = e0.coloop_alpha_q(lam, wf_lo, w_hi)
    col_rhs = (half - g) ** 2
    r2 = r * r
    if not case_a:
        if not (r2 * 2 <= col_rhs and r2 * 2 * (1 + half * alpha) <= col_rhs):
            return False
    else:
        ok_col = False
        for A, B in e0.QUARTIC_TANGENTS_Q:
            q_cap = min(Fraction(2, 1), A + B * w_cap)
            if r2 * q_cap <= col_rhs and r2 * q_cap * (1 + w_cap * alpha) <= col_rhs:
                ok_col = True
                break
        if not ok_col:
            return False
    h_f = Fraction(j - s, 1) + ((1 - lam) ** 2) * max(Fraction(0, 1), 1 - wf_lo / w_hi)
    if 2 * k_f * g > (j - s + 1):
        return False
    if not e0.check_tang_edge_q(case_a, k_f, r, wf_hi, h_f, (Fraction(j - s + 1, 1) - 2 * k_f * g) ** 2):
        return False
    oml2 = (1 - lam) ** 2
    c_slope = (1 - oml2) / wf_hi + oml2 / w_hi
    for rho in range(2, j - s + 1):
        k_max = min(k_f - 1, n + rho - (j + 2))
        for k in range(1, k_max + 1):
            if rho == 2 and k >= skip_min_k:
                continue
            if k + j + 2 <= n + rho:
                wh_min = max(Fraction(0, 1), wf_lo - Fraction(k_f - k, 2))
                wh_max = min(Fraction(k, 2), wf_hi)
                if wh_max < wh_min:
                    continue
                if 2 * k * g > rho:
                    return False
                rhs_sq = (Fraction(rho, 1) - 2 * k * g) ** 2
                if not case_a:
                    if not e0.check_tang_quad_pair_q(False, k, r, Fraction(rho, 1), c_slope, wh_min, wh_max, rhs_sq):
                        return False
                else:
                    if not e0.check_tang_quad_pair_q(False, k, r, Fraction(rho, 1), c_slope, wh_min, min(wh_max, wf_hi - half), rhs_sq):
                        return False
                    if not e0.check_tang_quad_pair_q(True, k, r, Fraction(rho, 1), c_slope, max(wh_min, half), wh_max, rhs_sq):
                        return False
    return True


def _synthesize_wf_partition_skip(
    n: int, j: int, s: int, g: Fraction, r: Fraction, w_hi: Fraction, skip_min_k: int,
    case_a: bool, wf_min: Fraction, wf_max: Fraction, max_cells: int = 24,
) -> Optional[List[Tuple[Fraction, Fraction, Fraction]]]:
    """Synthesize a `ColoopWfCell` cover passing `checkColoopLambdaTangCellSkipQ`."""
    if wf_max < wf_min:
        return []
    lams = [Fraction(0, 1), Fraction(1, 2), Fraction(3, 4), Fraction(7, 8), Fraction(1, 1)]

    def find_lam(lo: Fraction, hi: Fraction) -> Optional[Fraction]:
        for lv in lams:
            if lv > 0 and lo <= 0:
                continue
            if check_coloop_lambda_tang_cell_skip_q(n, j, s, g, r, w_hi, skip_min_k, case_a, lo, hi, lv):
                return lv
        return None

    out: List[Tuple[Fraction, Fraction, Fraction]] = []
    stack: List[Tuple[Fraction, Fraction, int]] = [(wf_min, wf_max, 0)]
    while stack:
        lo, hi, depth = stack.pop()
        lv = find_lam(lo, hi)
        if lv is not None:
            out.append((lo, hi, lv))
            if len(out) > max_cells:
                return None
            continue
        if depth >= 5 or len(out) + len(stack) >= max_cells:
            return None
        mid = (lo + hi) / 2
        stack.append((mid, hi, depth + 1))
        stack.append((lo, mid, depth + 1))
    out.sort(key=lambda x: x[0])
    return out


def t3w_eff_cap_for_fj(n: int, fj: Fraction) -> Optional[Fraction]:
    """Largest `2 * (1/(k+1) - 1/(n+1))^2` for the largest `k >= 2` with `check_t3w_fj_closed_q(n, k, fj)`."""
    best: Optional[Fraction] = None
    for k in range(2, n + 1):
        gap = Fraction(1, k + 1) - Fraction(1, n + 1)
        lim = 2 * gap * gap
        if fj <= lim:
            best = lim
        else:
            break
    return best


_QUARTIC_TANGENTS_F: List[Tuple[float, float]] = [(float(a), float(b)) for a, b in e0.QUARTIC_TANGENTS_Q]
_HKZ3_TAIL_F: Dict[int, float] = {L: float(hkz3_tail_const(L)) for L in range(1, 25)}
_HKZ3_ADJ_F: Dict[int, float] = {L: float(hkz3_adj_const(L)) for L in range(2, 25)}


@lru_cache(maxsize=32768)
def _q_tang_ub_f_cached(has_k0: bool, k: int, w_hi_key: int) -> float:
    w_hi_f = w_hi_key * 1e-5
    best = 2.0 * k
    w_rem = max(0.0, w_hi_f - 0.5)
    for a, b in _QUARTIC_TANGENTS_F:
        q_up = (2.0 + (k - 1) * a + b * w_rem) if has_k0 else (k * a + b * w_hi_f)
        if q_up < best:
            best = q_up
    return best


def _q_tang_ub_f(has_k0: bool, k: int, w_hi_f: float) -> float:
    if k <= 0:
        return 0.0
    if has_k0 and k == 1:
        return 2.0
    return _q_tang_ub_f_cached(has_k0, k, int(math.ceil(w_hi_f * 100000.0)))


def _lift_aniso1_f(j: int, c1: float, a2: float, prev_fs_f: Sequence[float]) -> float:
    if j <= 0:
        return c1
    om = 1.0 - a2
    ct0 = _HKZ3_TAIL_F[j]
    best = c1 / (a2 + om / ct0)
    for a in range(1, j):
        fa = prev_fs_f[a - 1] if a - 1 < len(prev_fs_f) else 0.0
        ct = _HKZ3_TAIL_F[j - a]
        v = (c1 + (om / ct) * fa) / (a2 + om / ct)
        if v < best:
            best = v
    return best


def _lift_aniso2_f(j: int, c2: float, a2: float, prev_fs_f: Sequence[float]) -> float:
    if j < 2:
        return 0.0
    om = 1.0 - a2
    best = 1e30
    for a in range(j):
        fa = 0.0 if a == 0 else (prev_fs_f[a - 1] if a - 1 < len(prev_fs_f) else 0.0)
        for b in range(a + 1, j):
            if b == a + 1:
                ca = _HKZ3_ADJ_F[j - a]
                v = (c2 + (om / ca) * fa) / (a2 + om / ca)
            else:
                fb = prev_fs_f[b - 1] if b - 1 < len(prev_fs_f) else 0.0
                ca = _HKZ3_TAIL_F[b - a]
                cb = _HKZ3_TAIL_F[j - b]
                if cb <= ca:
                    v = (c2 + om * (fa / ca + fb * (1.0 / cb - 1.0 / ca))) / (a2 + om / cb)
                else:
                    v = (c2 + (om / ca) * fa) / (a2 + om / ca)
            if v < best:
                best = v
    return best


def _est_r2_r1_f(
    n: int, j: int, s: int, k_g: int, w_hi_f: float, case_a: bool,
    cl_f: float, ch_f: float, lam_f: float, r_t3w_sq_cap_f: Optional[float],
) -> Tuple[float, float]:
    """Exact pure-float upper bound `(r1_est, r2_est)` mirroring `check_rpp_n2_cell_q`."""
    g = 1.0 / (n + 1)
    if 2.0 * k_g * g > 2.0:
        return 0.0, 0.0
    w_off_hi = max(0.0, w_hi_f - max(0.5, cl_f)) if case_a else max(0.0, w_hi_f - cl_f)
    h_off_s = 1.0 if lam_f == 0.0 else (1.0 + lam_f * lam_f * 0.5 / cl_f)
    r2_sq = ((1.0 - 2.0 * g) ** 2) / (8.0 * h_off_s)
    if r_t3w_sq_cap_f is not None:
        r2_sq = min(r2_sq, r_t3w_sq_cap_f / h_off_s)
    if r2_sq <= 0.0:
        return 0.0, 0.0
    om2 = (1.0 - lam_f) ** 2
    lam2 = lam_f * lam_f
    # Superset H >= G_*
    for off in range(j - s - 1):
        rho = off + 3
        max_a = (n + rho - j - 2 - k_g) if rho <= j - s else (n - s - k_g)
        for k_a in range(1, max_a + 1):
            k_h = k_g + k_a
            w_a = min(0.5 * k_a, w_off_hi)
            tl = 0.0 if lam_f == 0.0 else (lam2 * w_a / cl_f)
            h_a = rho + tl
            # directOk limit
            r2_dir = 0.0
            if 2.0 * k_h * g <= rho:
                rhs_d = (rho - 2.0 * k_h * g) ** 2
                w_ht = min(0.5 * k_h, min(ch_f + 0.5 * k_a, w_hi_f))
                h_ht = (rho - 1.0) + om2 * max(0.0, 1.0 - max(0.5, cl_f) / w_hi_f) + tl
                qt = _q_tang_ub_f(True, k_h, w_ht)
                r2_dir = rhs_d / (4.0 * qt * h_ht) if (qt > 0.0 and h_ht > 0.0) else 1e9
                if not case_a:
                    w_hf = min(0.5 * k_h, min(ch_f + 0.5 * k_a, w_hi_f - 0.5))
                    h_hf = (rho - 1.0) + om2 * max(0.0, 1.0 - cl_f / w_hi_f) + tl
                    qf = _q_tang_ub_f(False, k_h, w_hf)
                    if qf > 0.0 and h_hf > 0.0:
                        r2_dir = min(r2_dir, rhs_d / (4.0 * qf * h_hf))
            # splitOk limit
            r2_spl = 0.0
            if 2.0 * k_a * g <= rho - 2:
                rhs_s = (rho - 2.0 - 2.0 * k_a * g) ** 2
                q1 = _q_tang_ub_f(not case_a, k_a, w_a)
                q2 = _q_tang_ub_f(False, k_a, w_a)
                qm = max(q1, q2)
                r2_spl = rhs_s / (4.0 * qm * h_a) if (qm > 0.0 and h_a > 0.0) else 1e9
            lim = max(r2_dir, r2_spl)
            if lim < r2_sq:
                r2_sq = lim
                if r2_sq <= 0.0:
                    return 0.0, 0.0
    # Non-superset H
    for off in range(j - s - 1):
        rho = off + 2
        max_disj = max_non_sup_card_submod(n, j, s, k_g, rho)
        max_sd = max_non_sup_sdiff_card_submod(n, j, s, k_g, rho)
        for k_d in range(1, max_disj + 1):
            if 2.0 * k_d * g > rho:
                return 0.0, 0.0
            w_d = min(0.5 * k_d, w_off_hi)
            h_d = rho if lam_f == 0.0 else (rho + lam2 * w_d / cl_f)
            rhs = (rho - 2.0 * k_d * g) ** 2
            qm = max(_q_tang_ub_f(not case_a, k_d, w_d), _q_tang_ub_f(False, k_d, w_d))
            if qm > 0.0 and h_d > 0.0:
                lim = rhs / (4.0 * qm * h_d)
                if lim < r2_sq:
                    r2_sq = lim
        for k_a in range(1, max_sd + 1):
            if 2.0 * k_a * g > rho - 1:
                return 0.0, 0.0
            w_a = min(0.5 * k_a, w_off_hi)
            h_a = rho if lam_f == 0.0 else (rho + lam2 * w_a / cl_f)
            rhs = (rho - 1.0 - 2.0 * k_a * g) ** 2
            qm = max(_q_tang_ub_f(not case_a, k_a, w_a), _q_tang_ub_f(False, k_a, w_a))
            if qm > 0.0 and h_a > 0.0:
                lim = rhs / (4.0 * qm * h_a)
                if lim < r2_sq:
                    r2_sq = lim
        if r2_sq <= 0.0:
            return 0.0, 0.0
    # r1 limit on G_*
    w_g_hi = min(ch_f, min(0.5 * k_g, w_hi_f)) if case_a else min(ch_f, min(0.5 * k_g, w_hi_f - 0.5))
    h_g_up = 1.0 + om2 * (1.0 - cl_f / w_hi_f)
    if h_g_up <= 0.0:
        return 0.0, 0.0
    rhs_g = (2.0 - 2.0 * k_g * g) ** 2
    qg = _q_tang_ub_f(case_a, k_g, w_g_hi)
    r1_sq = min(r2_sq, ((1.0 - 2.0 * g) ** 2) / 8.0, rhs_g / (4.0 * qg * h_g_up) if qg > 0.0 else 1e9)
    if r1_sq <= 0.0:
        return 0.0, 0.0
    return math.sqrt(r1_sq), math.sqrt(r2_sq)


# ==============================================================================
# Optional Rust cdylib accelerator (zero external deps, exact i128 rationals
# with transparent Python Fraction fallback on overflow)
# ==============================================================================

_I64_LIM = (1 << 62) - 1


def _fits_i64(q: Fraction) -> bool:
    return -_I64_LIM <= q.numerator <= _I64_LIM and 0 < q.denominator <= _I64_LIM


_check_tang_edge_q_py = e0.check_tang_edge_q
_check_tang_quad_pair_q_py = e0.check_tang_quad_pair_q
_check_rpp_s0_tang_q_py = e0.check_rpp_s0_tang_q
_check_coloop_lambda_tang_cell_q_py = e0.check_coloop_lambda_tang_cell_q
_check_exp_div_pow_q_py = e0.check_exp_div_pow_q
_fast_synthesize_exp_div_pow_py = ew._fast_synthesize_exp_div_pow
ew._fast_synthesize_exp_div_pow = lru_cache(maxsize=65536)(_fast_synthesize_exp_div_pow_py)  # type: ignore[assignment]
_check_rpp_s0_tang_skip_q_py = check_rpp_s0_tang_skip_q
_check_coloop_lambda_tang_cell_skip_q_py = check_coloop_lambda_tang_cell_skip_q
_check_rpp_n2_cell_q_py = check_rpp_n2_cell_q
_est_r2_r1_f_py = _est_r2_r1_f
_N2_FAST_LIB: Optional[ctypes.CDLL] = None


def _load_n2_fast_lib() -> Optional[ctypes.CDLL]:
    global _N2_FAST_LIB
    if _N2_FAST_LIB is not None:
        return _N2_FAST_LIB
    rs_path = SCRIPT_DIR / "_n2_fast.rs"
    if not rs_path.exists():
        return None
    ext = ".dylib" if sys.platform == "darwin" else ".so"
    lib_path = Path(tempfile.gettempdir()) / f"libn2_fast{ext}"
    need_build = (not lib_path.exists()) or (lib_path.stat().st_mtime < rs_path.stat().st_mtime)
    if need_build:
        rustc = shutil.which("rustc")
        if rustc is None:
            cand = Path.home() / ".cargo" / "bin" / "rustc"
            if cand.exists():
                rustc = str(cand)
        if rustc is None:
            return None
        tmp_out = Path(tempfile.gettempdir()) / f"libn2_fast.{os.getpid()}{ext}"
        try:
            r = subprocess.run(
                [rustc, "-O", "--crate-type", "cdylib", "-o", str(tmp_out), str(rs_path)],
                capture_output=True, text=True, check=False,
            )
            if r.returncode != 0 or not tmp_out.exists():
                return None
            os.replace(tmp_out, lib_path)
        except OSError:
            return None
    try:
        lib = ctypes.CDLL(str(lib_path))
    except OSError:
        return None

    c_i32, c_i64, c_f64 = ctypes.c_int32, ctypes.c_int64, ctypes.c_double
    lib.n2_init_tangents.argtypes = [
        ctypes.c_size_t, ctypes.POINTER(c_i64), ctypes.POINTER(c_i64),
        ctypes.POINTER(c_i64), ctypes.POINTER(c_i64),
    ]
    lib.n2_init_tangents.restype = c_i32

    lib.n2_check_tang_edge.argtypes = [c_i32, c_i32] + [c_i64] * 8
    lib.n2_check_tang_edge.restype = c_i32

    lib.n2_check_tang_quad_pair.argtypes = [c_i32, c_i32] + [c_i64] * 12
    lib.n2_check_tang_quad_pair.restype = c_i32

    lib.n2_check_rpp_s0_tang_skip.argtypes = [c_i32, c_i32] + [c_i64] * 8 + [c_i32]
    lib.n2_check_rpp_s0_tang_skip.restype = c_i32

    lib.n2_check_coloop_lambda_tang_cell_skip.argtypes = (
        [c_i32, c_i32, c_i32] + [c_i64] * 6 + [c_i32, c_i32] + [c_i64] * 6
    )
    lib.n2_check_coloop_lambda_tang_cell_skip.restype = c_i32

    lib.n2_check_rpp_n2_cell.argtypes = [c_i32, c_i32, c_i32, c_i32, c_i64, c_i64, c_i32] + [c_i64] * 12
    lib.n2_check_rpp_n2_cell.restype = c_i32

    lib.n2_est_r2_r1_f.argtypes = [
        c_i32, c_i32, c_i32, c_i32, c_f64, c_i32, c_f64, c_f64, c_f64,
        c_i32, c_f64, ctypes.POINTER(c_f64), ctypes.POINTER(c_f64),
    ]
    lib.n2_est_r2_r1_f.restype = None

    lib.n2_lift_aniso1_ge.argtypes = [
        c_i32, c_i64, c_i64, c_i64, c_i64, ctypes.c_size_t,
        ctypes.POINTER(c_i64), ctypes.POINTER(c_i64), c_i64, c_i64,
    ]
    lib.n2_lift_aniso1_ge.restype = c_i32

    lib.n2_lift_aniso2_ge.argtypes = [
        c_i32, c_i64, c_i64, c_i64, c_i64, ctypes.c_size_t,
        ctypes.POINTER(c_i64), ctypes.POINTER(c_i64), c_i64, c_i64,
    ]
    lib.n2_lift_aniso2_ge.restype = c_i32

    lib.n2_check_exp_div_pow.argtypes = [c_i32, c_i32] + [c_i64] * 6
    lib.n2_check_exp_div_pow.restype = c_i32

    lib.n2_tail_le_screen_f.argtypes = [
        c_i32, c_i32, c_i32, c_i32, c_i32,
        c_f64, c_f64, c_f64, c_f64, c_f64,
        ctypes.c_size_t, ctypes.POINTER(c_f64), ctypes.POINTER(c_f64), ctypes.POINTER(c_f64),
        ctypes.c_size_t, ctypes.POINTER(c_f64), ctypes.POINTER(c_f64), ctypes.POINTER(c_f64),
        ctypes.c_size_t, ctypes.POINTER(c_f64), ctypes.POINTER(c_f64), ctypes.POINTER(c_f64),
        ctypes.POINTER(c_i32), ctypes.c_size_t,
    ]
    lib.n2_tail_le_screen_f.restype = ctypes.c_size_t

    lib.n2_split_choose_mu_f.argtypes = [
        c_i32, c_i32, c_i32, c_i32, c_i32,
        c_f64, c_f64, c_f64, c_i32, c_f64,
        ctypes.POINTER(c_f64), ctypes.POINTER(c_f64),
    ]
    lib.n2_split_choose_mu_f.restype = None

    lib.n2_check_t3w_boost.argtypes = [
        c_i32, c_i32, c_i32,
        c_i64, c_i64, c_i64, c_i64,
        ctypes.POINTER(c_i64), ctypes.POINTER(c_i64), ctypes.c_size_t,
    ]
    lib.n2_check_t3w_boost.restype = c_i32

    lib.n2_check_rho_t3w_boost_xmax.argtypes = [
        c_i32, c_i32, c_i32,
        c_i64, c_i64, c_i64, c_i64, c_i64, c_i64,
        ctypes.POINTER(c_i64), ctypes.POINTER(c_i64), ctypes.c_size_t,
    ]
    lib.n2_check_rho_t3w_boost_xmax.restype = c_i32

    c_u64 = ctypes.c_uint64
    lib.n2_check_exp_div_pow_big.argtypes = [
        c_i32, c_i32, c_i32,
        ctypes.POINTER(c_u64), c_i32, ctypes.POINTER(c_u64), c_i32,
        c_i64, c_i64,
        ctypes.POINTER(c_u64), c_i32, ctypes.POINTER(c_u64), c_i32,
    ]
    lib.n2_check_exp_div_pow_big.restype = c_i32

    lib.n2_synth_exp_div_pow_big.argtypes = [
        c_i32, c_i32,
        ctypes.POINTER(c_u64), c_i32, ctypes.POINTER(c_u64), c_i32,
        c_i64, c_i64,
        ctypes.POINTER(c_i32), ctypes.POINTER(c_i64), ctypes.POINTER(c_i64),
    ]
    lib.n2_synth_exp_div_pow_big.restype = c_i32

    specs = e0.QUARTIC_TANGENT_SPECS
    n_t = len(specs)
    a_n = (c_i64 * n_t)(*[s[2] for s in specs])
    a_d = (c_i64 * n_t)(*[s[3] for s in specs])
    b_n = (c_i64 * n_t)(*[s[4] for s in specs])
    b_d = (c_i64 * n_t)(*[s[5] for s in specs])
    if lib.n2_init_tangents(n_t, a_n, a_d, b_n, b_d) != 1:
        return None
    _N2_FAST_LIB = lib
    return lib


def _lift_aniso1_ge(j: int, c1: Fraction, alpha_sq: Fraction, prev_fs: Sequence[Fraction], fj_target: Fraction) -> bool:
    return lift_aniso1_hkz3_q(j, c1, alpha_sq, prev_fs) >= fj_target


def _lift_aniso2_ge(j: int, c2: Fraction, alpha_sq: Fraction, prev_fs: Sequence[Fraction], fj_target: Fraction) -> bool:
    return lift_aniso2_hkz3_exact_q(j, c2, alpha_sq, prev_fs) >= fj_target


_check_lagrange_min_cert_py = e0.check_lagrange_min_cert
_check_lagrange_mout_cert_py = e0.check_lagrange_mout_cert
_synthesize_stage2_split_cert_fast_py = ew.synthesize_stage2_split_cert_fast


def _install_n2_fast_accel() -> None:
    lib = _load_n2_fast_lib()
    if lib is None:
        return
    global check_rpp_s0_tang_skip_q, check_coloop_lambda_tang_cell_skip_q, check_rpp_n2_cell_q, _est_r2_r1_f
    global _lift_aniso1_ge, _lift_aniso2_ge

    fn_edge = lib.n2_check_tang_edge
    fn_quad = lib.n2_check_tang_quad_pair
    fn_s0 = lib.n2_check_rpp_s0_tang_skip
    fn_col = lib.n2_check_coloop_lambda_tang_cell_skip
    fn_cell = lib.n2_check_rpp_n2_cell
    fn_est = lib.n2_est_r2_r1_f
    fn_l1 = lib.n2_lift_aniso1_ge
    fn_l2 = lib.n2_lift_aniso2_ge
    fn_edp = lib.n2_check_exp_div_pow
    fn_edp_big = lib.n2_check_exp_div_pow_big
    fn_synth_edp_big = lib.n2_synth_exp_div_pow_big
    fn_split_mu = lib.n2_split_choose_mu_f
    c_i64 = ctypes.c_int64
    c_u64 = ctypes.c_uint64
    _synth_edp_py = ew._fast_synthesize_exp_div_pow

    def _to_u64_limbs(val: int):
        if val == 0:
            return None, 0
        n_limbs = (val.bit_length() + 63) >> 6
        b = val.to_bytes(n_limbs * 8, "little")
        return (c_u64 * n_limbs).from_buffer_copy(b), n_limbs

    def _fast_check_tang_edge(has_k0: bool, k: int, r: Fraction, w_hi: Fraction, h_up: Fraction, rhs_sq: Fraction) -> bool:
        if _fits_i64(r) and _fits_i64(w_hi) and _fits_i64(h_up) and _fits_i64(rhs_sq):
            res = fn_edge(
                1 if has_k0 else 0, k,
                r.numerator, r.denominator, w_hi.numerator, w_hi.denominator,
                h_up.numerator, h_up.denominator, rhs_sq.numerator, rhs_sq.denominator,
            )
            if res >= 0:
                return res == 1
        return _check_tang_edge_q_py(has_k0, k, r, w_hi, h_up, rhs_sq)

    def _fast_check_tang_quad_pair(
        has_k0: bool, k: int, r: Fraction, rho: Fraction, c_slope: Fraction,
        lo: Fraction, hi: Fraction, rhs_sq: Fraction,
    ) -> bool:
        if (
            _fits_i64(r) and _fits_i64(rho) and _fits_i64(c_slope)
            and _fits_i64(lo) and _fits_i64(hi) and _fits_i64(rhs_sq)
        ):
            res = fn_quad(
                1 if has_k0 else 0, k,
                r.numerator, r.denominator, rho.numerator, rho.denominator,
                c_slope.numerator, c_slope.denominator, lo.numerator, lo.denominator,
                hi.numerator, hi.denominator, rhs_sq.numerator, rhs_sq.denominator,
            )
            if res >= 0:
                return res == 1
        return _check_tang_quad_pair_q_py(has_k0, k, r, rho, c_slope, lo, hi, rhs_sq)

    def _fast_check_rpp_s0_tang(n: int, j: int, g: Fraction, r: Fraction, w_lo: Fraction, w_hi: Fraction) -> bool:
        if _fits_i64(g) and _fits_i64(r) and _fits_i64(w_lo) and _fits_i64(w_hi):
            res = fn_s0(
                n, j, g.numerator, g.denominator, r.numerator, r.denominator,
                w_lo.numerator, w_lo.denominator, w_hi.numerator, w_hi.denominator, n + 1,
            )
            if res >= 0:
                return res == 1
        return _check_rpp_s0_tang_q_py(n, j, g, r, w_lo, w_hi)

    def _fast_check_rpp_s0_tang_skip(
        n: int, j: int, g: Fraction, r: Fraction, w_lo: Fraction, w_hi: Fraction, skip_min_k: int
    ) -> bool:
        if _fits_i64(g) and _fits_i64(r) and _fits_i64(w_lo) and _fits_i64(w_hi):
            res = fn_s0(
                n, j, g.numerator, g.denominator, r.numerator, r.denominator,
                w_lo.numerator, w_lo.denominator, w_hi.numerator, w_hi.denominator, skip_min_k,
            )
            if res >= 0:
                return res == 1
        return _check_rpp_s0_tang_skip_q_py(n, j, g, r, w_lo, w_hi, skip_min_k)

    def _fast_check_coloop_cell(
        n: int, j: int, s: int, g: Fraction, r: Fraction, w_hi: Fraction, case_a: bool,
        wf_lo: Fraction, wf_hi: Fraction, lam: Fraction,
    ) -> bool:
        if (
            _fits_i64(g) and _fits_i64(r) and _fits_i64(w_hi)
            and _fits_i64(wf_lo) and _fits_i64(wf_hi) and _fits_i64(lam)
        ):
            res = fn_col(
                n, j, s, g.numerator, g.denominator, r.numerator, r.denominator,
                w_hi.numerator, w_hi.denominator, n + 1, 1 if case_a else 0,
                wf_lo.numerator, wf_lo.denominator, wf_hi.numerator, wf_hi.denominator,
                lam.numerator, lam.denominator,
            )
            if res >= 0:
                return res == 1
        return _check_coloop_lambda_tang_cell_q_py(n, j, s, g, r, w_hi, case_a, wf_lo, wf_hi, lam)

    def _fast_check_coloop_cell_skip(
        n: int, j: int, s: int, g: Fraction, r: Fraction, w_hi: Fraction, skip_min_k: int, case_a: bool,
        wf_lo: Fraction, wf_hi: Fraction, lam: Fraction,
    ) -> bool:
        if (
            _fits_i64(g) and _fits_i64(r) and _fits_i64(w_hi)
            and _fits_i64(wf_lo) and _fits_i64(wf_hi) and _fits_i64(lam)
        ):
            res = fn_col(
                n, j, s, g.numerator, g.denominator, r.numerator, r.denominator,
                w_hi.numerator, w_hi.denominator, skip_min_k, 1 if case_a else 0,
                wf_lo.numerator, wf_lo.denominator, wf_hi.numerator, wf_hi.denominator,
                lam.numerator, lam.denominator,
            )
            if res >= 0:
                return res == 1
        return _check_coloop_lambda_tang_cell_skip_q_py(
            n, j, s, g, r, w_hi, skip_min_k, case_a, wf_lo, wf_hi, lam
        )

    def _fast_check_rpp_n2_cell(
        n: int, j: int, s: int, k_g: int, w_hi: Fraction, case_a: bool, c: Dict[str, Any]
    ) -> bool:
        w_lo, w_hi_c = c["wLo"], c["wHi"]
        lam, a2, r1, r2 = c["lam"], c["alphaSq"], c["r1"], c["r2"]
        if (
            _fits_i64(w_hi) and _fits_i64(w_lo) and _fits_i64(w_hi_c)
            and _fits_i64(lam) and _fits_i64(a2) and _fits_i64(r1) and _fits_i64(r2)
        ):
            res = fn_cell(
                n, j, s, k_g, w_hi.numerator, w_hi.denominator, 1 if case_a else 0,
                w_lo.numerator, w_lo.denominator, w_hi_c.numerator, w_hi_c.denominator,
                lam.numerator, lam.denominator, a2.numerator, a2.denominator,
                r1.numerator, r1.denominator, r2.numerator, r2.denominator,
            )
            if res >= 0:
                return res == 1
        return _check_rpp_n2_cell_q_py(n, j, s, k_g, w_hi, case_a, c)

    def _fast_est_r2_r1_f(
        n: int, j: int, s: int, k_g: int, w_hi_f: float, case_a: bool,
        cl_f: float, ch_f: float, lam_f: float, r_t3w_sq_cap_f: Optional[float],
    ) -> Tuple[float, float]:
        o1 = ctypes.c_double(0.0)
        o2 = ctypes.c_double(0.0)
        fn_est(
            n, j, s, k_g, w_hi_f, 1 if case_a else 0, cl_f, ch_f, lam_f,
            1 if r_t3w_sq_cap_f is not None else 0,
            0.0 if r_t3w_sq_cap_f is None else r_t3w_sq_cap_f,
            ctypes.byref(o1), ctypes.byref(o2),
        )
        return o1.value, o2.value

    def _fast_lift_aniso1_ge(
        j: int, c1: Fraction, alpha_sq: Fraction, prev_fs: Sequence[Fraction], fj_target: Fraction
    ) -> bool:
        if _fits_i64(c1) and _fits_i64(alpha_sq) and _fits_i64(fj_target) and all(_fits_i64(x) for x in prev_fs):
            m_pf = len(prev_fs)
            if m_pf == 0:
                res = fn_l1(j, c1.numerator, c1.denominator, alpha_sq.numerator, alpha_sq.denominator, 0, None, None, fj_target.numerator, fj_target.denominator)
            else:
                pfn = (c_i64 * m_pf)(*[x.numerator for x in prev_fs])
                pfd = (c_i64 * m_pf)(*[x.denominator for x in prev_fs])
                res = fn_l1(j, c1.numerator, c1.denominator, alpha_sq.numerator, alpha_sq.denominator, m_pf, pfn, pfd, fj_target.numerator, fj_target.denominator)
            if res >= 0:
                return res == 1
        return lift_aniso1_hkz3_q(j, c1, alpha_sq, prev_fs) >= fj_target

    def _fast_lift_aniso2_ge(
        j: int, c2: Fraction, alpha_sq: Fraction, prev_fs: Sequence[Fraction], fj_target: Fraction
    ) -> bool:
        if _fits_i64(c2) and _fits_i64(alpha_sq) and _fits_i64(fj_target) and all(_fits_i64(x) for x in prev_fs):
            m_pf = len(prev_fs)
            if m_pf == 0:
                res = fn_l2(j, c2.numerator, c2.denominator, alpha_sq.numerator, alpha_sq.denominator, 0, None, None, fj_target.numerator, fj_target.denominator)
            else:
                pfn = (c_i64 * m_pf)(*[x.numerator for x in prev_fs])
                pfd = (c_i64 * m_pf)(*[x.denominator for x in prev_fs])
                res = fn_l2(j, c2.numerator, c2.denominator, alpha_sq.numerator, alpha_sq.denominator, m_pf, pfn, pfd, fj_target.numerator, fj_target.denominator)
            if res >= 0:
                return res == 1
        return lift_aniso2_hkz3_exact_q(j, c2, alpha_sq, prev_fs) >= fj_target

    @lru_cache(maxsize=65536)
    def _fast_check_exp_div_pow(k_exp: int, m: int, x: Fraction, w: Fraction, cap: Fraction) -> bool:
        if _fits_i64(x) and _fits_i64(w) and _fits_i64(cap):
            res = fn_edp(k_exp, m, x.numerator, x.denominator, w.numerator, w.denominator, cap.numerator, cap.denominator)
            if res >= 0:
                return res == 1
        if k_exp > 0 and m >= 0 and w > 0 and cap > 0 and _fits_i64(w):
            x_neg = 1 if x.numerator < 0 else 0
            xn_arr, xn_len = _to_u64_limbs(abs(x.numerator))
            xd_arr, xd_len = _to_u64_limbs(x.denominator)
            cn_arr, cn_len = _to_u64_limbs(cap.numerator)
            cd_arr, cd_len = _to_u64_limbs(cap.denominator)
            return fn_edp_big(
                k_exp, m, x_neg, xn_arr, xn_len, xd_arr, xd_len,
                w.numerator, w.denominator, cn_arr, cn_len, cd_arr, cd_len,
            ) == 1
        return _check_exp_div_pow_q_py(k_exp, m, x, w, cap)

    @lru_cache(maxsize=65536)
    def _fast_synth_exp_div_pow_rust(m: int, x: Fraction, w: Fraction) -> Tuple[int, Fraction]:
        if m >= 0 and w > 0 and _fits_i64(w):
            x_neg = 1 if x.numerator < 0 else 0
            xn_arr, xn_len = _to_u64_limbs(abs(x.numerator))
            xd_arr, xd_len = _to_u64_limbs(x.denominator)
            o_k = ctypes.c_int32(0)
            o_cn = c_i64(0)
            o_cd = c_i64(0)
            ok = fn_synth_edp_big(
                m, x_neg, xn_arr, xn_len, xd_arr, xd_len,
                w.numerator, w.denominator,
                ctypes.byref(o_k), ctypes.byref(o_cn), ctypes.byref(o_cd),
            )
            if ok == 1:
                return int(o_k.value), Fraction(int(o_cn.value), int(o_cd.value))
        return _synth_edp_py(m, x, w)

    _min_ok_cache: Dict[Tuple[Any, ...], bool] = {}
    _mout_ok_cache: Dict[Tuple[Any, ...], bool] = {}

    def _fast_check_lagrange_min_cert(cert: Dict[str, Any]) -> bool:
        key = (cert["mu"], cert["tL"], cert["tR"], cert["kExp"], cert["bound"])
        v = _min_ok_cache.get(key)
        if v is None:
            v = _check_lagrange_min_cert_py(cert)
            _min_ok_cache[key] = v
        return v

    def _fast_check_lagrange_mout_cert(n: int, cert: Dict[str, Any]) -> bool:
        key = (n, cert["mu"], cert["tL"], cert["tR"], cert["kExp"], cert["bound"])
        v = _mout_ok_cache.get(key)
        if v is None:
            v = _check_lagrange_mout_cert_py(n, cert)
            _mout_ok_cache[key] = v
        return v

    def _fast_synthesize_stage2_split_cert(
        n: int, k: int, r_c: int, r_e: int, is_sharp: bool, w_lo: Fraction, w_hi: Fraction, rho_hi: Fraction,
        budget_log: Optional[float] = None,
    ) -> Tuple[Fraction, Dict[str, Any]]:
        e = n - k
        o_mc = ctypes.c_double(0.0)
        o_me = ctypes.c_double(0.0)
        fn_split_mu(
            n, k, r_c, r_e, 1 if is_sharp else 0,
            float(w_lo), float(w_hi), float(rho_hi),
            1 if budget_log is not None else 0,
            0.0 if budget_log is None else float(budget_log),
            ctypes.byref(o_mc), ctypes.byref(o_me),
        )
        mu_c = ew._snap_clean_mu(o_mc.value)
        mu_e = ew._snap_clean_mu(o_me.value)
        beta = Fraction(1, 2) if is_sharp else Fraction(0, 1)

        min_c = ew._cached_min_cert(mu_c)
        mout_c = ew._cached_mout_cert(n, mu_c)
        k_lo_c, cap_lo_c = ew._fast_synthesize_exp_div_pow(k, mu_c * rho_hi * w_lo, w_lo)
        k_hi_c, cap_hi_c = ew._fast_synthesize_exp_div_pow(k, mu_c * rho_hi * w_hi, w_hi)
        end_c = {"kLo": k_lo_c, "kHi": k_hi_c, "bound": max(cap_lo_c, cap_hi_c)}

        min_e = ew._cached_min_cert(mu_e)
        mout_e = ew._cached_mout_cert(n, mu_e)
        k_lo_e, cap_lo_e = ew._fast_synthesize_exp_div_pow(e, mu_e * (w_lo - beta), w_lo)
        k_hi_e, cap_hi_e = ew._fast_synthesize_exp_div_pow(e, mu_e * (w_hi - beta), w_hi)
        end_e = {"kLo": k_lo_e, "kHi": k_hi_e, "bound": max(cap_lo_e, cap_hi_e)}

        c_val = end_c["bound"] * (min_c["bound"] ** r_c) * (mout_c["bound"] ** (k - r_c))
        if is_sharp:
            e_val = Fraction(0, 1)
            if r_e >= 1:
                v1 = end_e["bound"] * (min_e["bound"] ** (r_e - 1)) * (mout_e["bound"] ** (e - r_e))
                if v1 > e_val:
                    e_val = v1
            if r_e <= e - 1:
                v2 = Fraction(1, 2 ** n) * end_e["bound"] * (min_e["bound"] ** r_e) * (mout_e["bound"] ** (e - 1 - r_e))
                if v2 > e_val:
                    e_val = v2
        else:
            e_val = end_e["bound"] * (min_e["bound"] ** r_e) * (mout_e["bound"] ** (e - r_e))

        scert = {
            "rC": r_c, "rE": r_e,
            "muC": mu_c, "minC": min_c, "moutC": mout_c, "endC": end_c,
            "muE": mu_e, "minE": min_e, "moutE": mout_e, "endE": end_e,
        }
        return c_val * e_val, scert

    e0.check_tang_edge_q = _fast_check_tang_edge
    e0.check_tang_quad_pair_q = _fast_check_tang_quad_pair
    e0.check_rpp_s0_tang_q = _fast_check_rpp_s0_tang
    e0.check_coloop_lambda_tang_cell_q = _fast_check_coloop_cell
    e0.check_exp_div_pow_q = _fast_check_exp_div_pow
    ew._fast_synthesize_exp_div_pow = _fast_synth_exp_div_pow_rust
    e0.check_lagrange_min_cert = _fast_check_lagrange_min_cert
    e0.check_lagrange_mout_cert = _fast_check_lagrange_mout_cert
    ew.synthesize_stage2_split_cert_fast = _fast_synthesize_stage2_split_cert
    check_rpp_s0_tang_skip_q = _fast_check_rpp_s0_tang_skip
    check_coloop_lambda_tang_cell_skip_q = _fast_check_coloop_cell_skip
    check_rpp_n2_cell_q = _fast_check_rpp_n2_cell
    _est_r2_r1_f = _fast_est_r2_r1_f
    _lift_aniso1_ge = _fast_lift_aniso1_ge
    _lift_aniso2_ge = _fast_lift_aniso2_ge


_install_n2_fast_accel()


def synthesize_rpp_n2_rank2_entries(
    n: int, j: int, s: int, w_lo: Fraction, w_hi: Fraction,
    ge_list: Sequence[Tuple[int, Fraction]], prev_fs: Sequence[Fraction],
    skip_min_k: int, fj_target: Fraction,
    r_t3w_sq_cap: Optional[Fraction] = None,
) -> Optional[Tuple[List[Dict[str, Any]], Fraction]]:
    """Synthesize exact `List RppN2Rank2Entry` + `r_t3w_sq` passing `checkRppN2Rank2CoverQ` & `checkRppN2Rank2FjQ`."""
    if skip_min_k > n:
        return [], Fraction(0, 1)
    if j - s < 2:
        return None
    if skip_min_k > n - j:
        return [], Fraction(0, 1)
    g = Fraction(1, n + 1)
    half = Fraction(1, 2)
    r_den = 5000
    k_lo = max(2, skip_min_k)
    k_hi = n - j
    entries: List[Dict[str, Any]] = []
    max_t3w_sq = Fraction(0, 1)
    w_hi_f = float(w_hi)
    prev_fs_f = [float(x) for x in prev_fs]
    fj_target_f = float(fj_target)
    rt_cap_f = float(r_t3w_sq_cap) if r_t3w_sq_cap is not None else None

    for k_g in range(k_lo, k_hi + 1):
        lo_a = max(half, w_lo - Fraction(n - k_g, 2))
        hi_a = min(Fraction(k_g, 2), w_hi)
        lo_b = max(tail_ge_list_wf_floor(ge_list, n - k_g), w_lo - Fraction(n - k_g, 2))
        hi_b = min(Fraction(k_g, 2), w_hi - half)

        def make_cell(case_a: bool, cl: Fraction, ch: Fraction) -> Optional[Dict[str, Any]]:
            # Ordered so lam=0, 1, 1/2, 1/4 hit first; float pre-screen rejects hopeless lams in 0.03 ms!
            lam_cands = (
                [Fraction(0, 1), Fraction(1, 1), Fraction(1, 2), Fraction(1, 4), Fraction(3, 4), Fraction(3, 8), Fraction(1, 8), Fraction(1, 16)]
                if cl > 0
                else [Fraction(0, 1)]
            )
            cl_f, ch_f = float(cl), float(ch)
            for lam in lam_cands:
                lam_f = float(lam)
                r1_est, r2_est = _est_r2_r1_f(n, j, s, k_g, w_hi_f, case_a, cl_f, ch_f, lam_f, rt_cap_f)
                if r1_est <= 0.0 or r2_est <= 0.0:
                    continue
                a2_est = min(1.0, (r1_est * r1_est) / (r2_est * r2_est))
                lv_est = (
                    _lift_aniso1_f(j, 4.0 * r1_est * r1_est, a2_est, prev_fs_f)
                    if lam == 1
                    else _lift_aniso2_f(j, 4.0 * r1_est * r1_est, a2_est, prev_fs_f)
                )
                if lv_est < fj_target_f * 0.995:
                    continue
                h_off_s = Fraction(1, 1) if lam == 0 else (Fraction(1, 1) + lam * lam * half / cl)
                r2_cap = int(math.floor(math.sqrt(float(((1 - 2 * g) ** 2) / (8 * h_off_s))) * r_den))
                if r_t3w_sq_cap is not None:
                    r2_cap_t3w = int(math.floor(math.sqrt(float(r_t3w_sq_cap / h_off_s)) * r_den))
                    r2_cap = min(r2_cap, r2_cap_t3w)
                if r2_cap < 1:
                    continue
                # Fast 1-call path: test float-estimated (r1, r2) minus 1 tick directly!
                r2_i = min(r2_cap, max(1, int(r2_est * r_den) - 1))
                r1_i = min(r2_i, max(1, int(r1_est * r_den) - 1))
                r2q_f = Fraction(r2_i, r_den)
                r1q_f = Fraction(r1_i, r_den)
                ratio_f = (r1q_f * r1q_f) / (r2q_f * r2q_f)
                a2_f = min(Fraction(1, 1), Fraction(max(1, int(math.ceil(float(ratio_f) * 1000))), 1000))
                while a2_f < 1 and r1q_f * r1q_f > a2_f * r2q_f * r2q_f:
                    a2_f += Fraction(1, 1000)
                if a2_f > 1:
                    a2_f = Fraction(1, 1)
                lift_ok = (
                    _lift_aniso1_ge(j, 4 * r1q_f * r1q_f, a2_f, prev_fs, fj_target)
                    if lam == 1
                    else _lift_aniso2_ge(j, 4 * r1q_f * r1q_f, a2_f, prev_fs, fj_target)
                )
                if lift_ok and (r_t3w_sq_cap is None or r2q_f * r2q_f * h_off_s <= r_t3w_sq_cap):
                    cell_f = {"wLo": cl, "wHi": ch, "lam": lam, "alphaSq": a2_f, "r1": r1q_f, "r2": r2q_f}
                    if check_rpp_n2_cell_q(n, j, s, k_g, w_hi, case_a, cell_f):
                        return cell_f
                # Fallback local exact Fraction search (no upward +1..+3 probes)
                r2_start = min(r2_cap, max(1, int(r2_est * r_den)))
                best_r2 = 0
                c_s = {"wLo": cl, "wHi": ch, "lam": lam, "alphaSq": Fraction(1, 1), "r1": Fraction(0, 1), "r2": Fraction(r2_start, r_den)}
                if check_rpp_n2_cell_q(n, j, s, k_g, w_hi, case_a, c_s):
                    best_r2 = r2_start
                else:
                    lo2 = max(1, r2_start - 10)
                    c_s["r2"] = Fraction(lo2, r_den)
                    if not check_rpp_n2_cell_q(n, j, s, k_g, w_hi, case_a, c_s):
                        lo2 = 1
                    hi2 = r2_start - 1
                    while lo2 <= hi2:
                        mid2 = (lo2 + hi2) // 2
                        c_s["r2"] = Fraction(mid2, r_den)
                        if check_rpp_n2_cell_q(n, j, s, k_g, w_hi, case_a, c_s):
                            best_r2 = mid2
                            lo2 = mid2 + 1
                        else:
                            hi2 = mid2 - 1
                if best_r2 < 1:
                    continue
                r2q = Fraction(best_r2, r_den)
                # Local exact Fraction search around float-estimated r1_start
                w_g_hi = min(ch, min(Fraction(k_g, 2), w_hi)) if case_a else min(ch, min(Fraction(k_g, 2), w_hi - half))
                h_g_up = Fraction(1, 1) + ((1 - lam) ** 2) * (Fraction(1, 1) - cl / w_hi)
                rhs_g = (Fraction(2, 1) - 2 * k_g * g) ** 2
                r1_start = min(best_r2, max(1, int(r1_est * r_den)))
                best_r1 = 0
                r1q_s = Fraction(r1_start, r_den)
                if 8 * r1q_s * r1q_s <= (1 - 2 * g) ** 2 and e0.check_tang_edge_q(case_a, k_g, r1q_s, w_g_hi, h_g_up, rhs_g):
                    best_r1 = r1_start
                else:
                    lo1 = max(1, r1_start - 10)
                    r1q_lo = Fraction(lo1, r_den)
                    if not (8 * r1q_lo * r1q_lo <= (1 - 2 * g) ** 2 and e0.check_tang_edge_q(case_a, k_g, r1q_lo, w_g_hi, h_g_up, rhs_g)):
                        lo1 = 1
                    hi1 = r1_start - 1
                    while lo1 <= hi1:
                        mid1 = (lo1 + hi1) // 2
                        r1q = Fraction(mid1, r_den)
                        if 8 * r1q * r1q <= (1 - 2 * g) ** 2 and e0.check_tang_edge_q(case_a, k_g, r1q, w_g_hi, h_g_up, rhs_g):
                            best_r1 = mid1
                            lo1 = mid1 + 1
                        else:
                            hi1 = mid1 - 1
                if best_r1 < 1:
                    continue
                r1q = Fraction(best_r1, r_den)
                ratio = (r1q * r1q) / (r2q * r2q)
                a2 = min(Fraction(1, 1), Fraction(max(1, int(math.ceil(float(ratio) * 1000))), 1000))
                while a2 < 1 and r1q * r1q > a2 * r2q * r2q:
                    a2 += Fraction(1, 1000)
                if a2 > 1:
                    a2 = Fraction(1, 1)
                lift_ok2 = (
                    _lift_aniso1_ge(j, 4 * r1q * r1q, a2, prev_fs, fj_target)
                    if lam == 1
                    else _lift_aniso2_ge(j, 4 * r1q * r1q, a2, prev_fs, fj_target)
                )
                if not lift_ok2:
                    continue
                if r_t3w_sq_cap is not None and r2q * r2q * h_off_s > r_t3w_sq_cap:
                    continue
                cell = {"wLo": cl, "wHi": ch, "lam": lam, "alphaSq": a2, "r1": r1q, "r2": r2q}
                if check_rpp_n2_cell_q(n, j, s, k_g, w_hi, case_a, cell):
                    return cell
            return None

        def cover(case_a: bool, lo_r: Fraction, hi_r: Fraction) -> Optional[List[Dict[str, Any]]]:
            if hi_r < lo_r:
                return []
            out: List[Dict[str, Any]] = []
            # Boundary peeling near wLo = 0 so [0, 1/2000] closes with lam=0 and [1/2000, hi] with lam > 0
            p1, p2 = Fraction(1, 2000), Fraction(1, 40)
            if lo_r == 0 and hi_r > p2:
                stack: List[Tuple[Fraction, Fraction, int]] = [(p2, hi_r, 0), (p1, p2, 0), (lo_r, p1, 0)]
            elif lo_r == 0 and hi_r > p1:
                stack = [(p1, hi_r, 0), (lo_r, p1, 0)]
            else:
                stack = [(lo_r, hi_r, 0)]
            while stack:
                cl, ch, depth = stack.pop()
                c = make_cell(case_a, cl, ch)
                if c is not None:
                    out.append(c)
                    if len(out) > 24:
                        return None
                    continue
                if depth >= 5 or len(out) + len(stack) >= 24:
                    return None
                mid = (cl + ch) / 2
                stack.append((mid, ch, depth + 1))
                stack.append((cl, mid, depth + 1))
            out.sort(key=lambda x: x["wLo"])
            return out if check_rpp_n2_cover_q(lo_r, hi_r, out) else None

        ca = cover(True, lo_a, hi_a)
        if ca is None:
            return None
        cb = cover(False, lo_b, hi_b)
        if cb is None:
            return None
        for c in ca + cb:
            h_os = Fraction(1, 1) if c["lam"] == 0 else (Fraction(1, 1) + c["lam"] * c["lam"] * half / c["wLo"])
            v = c["r2"] * c["r2"] * h_os
            if v > max_t3w_sq:
                max_t3w_sq = v
        entries.append({"kG": k_g, "cellsA": ca, "cellsB": cb})
    return entries, rat_ceil_sig(max_t3w_sq, sig=6) if max_t3w_sq > 0 else Fraction(0, 1)


def check_rpp_n2_sjm1_q(n: int, j: int, w_lo: Fraction, w_hi: Fraction, c: Dict[str, Any]) -> bool:
    g = Fraction(1, n + 1)
    s = j - 1
    k_max = n - s
    half = Fraction(1, 2)
    wf_min = max(Fraction(0, 1), w_lo - Fraction(s, 2))
    whi_a = min(Fraction(k_max, 2), w_hi)
    whi_b = min(Fraction(k_max, 2), w_hi - half)
    r1, r2, a2 = c["r1"], c["r2"], c["alphaSq"]
    if not (
        2 <= j <= n - 2
        and w_hi > 0
        and r1 >= 0
        and r2 >= 0
        and 0 < a2 <= 1
        and c["lam"] == 0
        and r1 * r1 <= a2 * r2 * r2
        and 8 * r2 * r2 <= (1 - 2 * g) ** 2
        and 8 * r1 * r1 <= (1 - 2 * g) ** 2
        and 2 - max(half, wf_min) / w_hi >= 0
        and 2 - wf_min / w_hi >= 0
        and 2 - half / w_hi >= 0
        and 2 * k_max * g <= 2
    ):
        return False
    for k in range(2, k_max + 1):
        h_up_a = (2 - max(half, wf_min) / w_hi) if k == k_max else (2 - half / w_hi)
        h_up_b = (2 - wf_min / w_hi) if k == k_max else Fraction(2, 1)
        rhs = (2 - 2 * k * g) ** 2
        if not e0.check_tang_edge_q(True, k, r1, min(Fraction(k, 2), whi_a), h_up_a, rhs):
            return False
        if not e0.check_tang_edge_q(False, k, r1, min(Fraction(k, 2), whi_b), h_up_b, rhs):
            return False
    return True


def check_rpp_n2_sjm2_cell_q(n: int, j: int, w_hi: Fraction, case_a: bool, c: Dict[str, Any]) -> bool:
    g = Fraction(1, n + 1)
    s = j - 2
    k_max2 = n - j
    k_max3 = n - s
    half = Fraction(1, 2)
    whi_cell = min(c["wHi"], w_hi) if case_a else min(c["wHi"], w_hi - half)
    r1, r2, a2 = c["r1"], c["r2"], c["alphaSq"]
    if not (
        3 <= j <= n - 2
        and c["wLo"] > 0
        and c["wLo"] <= c["wHi"]
        and w_hi > 0
        and r1 >= 0
        and r2 >= 0
        and 0 < a2 <= 1
        and c["lam"] == 1
        and r1 * r1 <= a2 * r2 * r2
        and 8 * r2 * r2 * (1 + half / c["wLo"]) <= (1 - 2 * g) ** 2
        and 8 * r1 * r1 <= (1 - 2 * g) ** 2
        and 2 * k_max2 * g <= 2
        and 2 * k_max3 * g <= 3
    ):
        return False
    for k in range(2, k_max2 + 1):
        rhs2 = (2 - 2 * k * g) ** 2
        wk = min(Fraction(k, 2), whi_cell)
        if not e0.check_tang_edge_q(case_a, k, r1, wk, Fraction(2, 1), rhs2):
            return False
        if not e0.check_tang_edge_q(False, k, r1, wk, Fraction(2, 1), rhs2):
            return False
    for k in range(2, k_max3 + 1):
        rhs3 = (3 - 2 * k * g) ** 2
        wk = min(Fraction(k, 2), whi_cell)
        if not e0.check_tang_edge_q(case_a, k, r1, wk, Fraction(2, 1), rhs3):
            return False
        if not e0.check_tang_edge_q(False, k, r1, wk, Fraction(2, 1), rhs3):
            return False
    return True


def check_rpp_n2_cover_q(lo: Fraction, hi: Fraction, cells: Sequence[Dict[str, Any]]) -> bool:
    if hi < lo:
        return True
    if not cells:
        return False
    c0 = cells[0]
    if not (c0["wLo"] <= lo and c0["wLo"] <= c0["wHi"]):
        return False
    cur = c0["wHi"]
    for c in cells[1:]:
        if not (c["wLo"] <= cur and c["wLo"] <= c["wHi"]):
            return False
        cur = max(cur, c["wHi"])
    return hi <= cur


def tail_ge_list_wf_floor(ge_list: Sequence[Tuple[int, Fraction]], s: int) -> Fraction:
    acc = Fraction(0, 1)
    for sc, wc in ge_list:
        if s <= sc and wc > acc:
            acc = wc
    return acc


def synthesize_rpp_n2_sjm1_cell(
    n: int, j: int, w_lo: Fraction, w_hi: Fraction, prev_fs: Sequence[Fraction], r_den: int = 10000
) -> Optional[Tuple[Dict[str, Any], Fraction]]:
    """Synthesize maximal-lifted `s = j - 1` `RppN2CellQ` (`lam = 0`) for `checkRppN2Sjm1Q`."""
    g = Fraction(1, n + 1)
    r2_max_f = float(1 - 2 * g) / math.sqrt(8.0)
    r2 = Fraction(int(math.floor(r2_max_f * r_den)), r_den)
    while r2 > 0 and 8 * r2 * r2 > (1 - 2 * g) ** 2:
        r2 -= Fraction(1, r_den)
    if r2 <= 0:
        return None
    # Binary search max r1 <= r2 passing checkRppN2Sjm1Q with alphaSq = 1 first
    lo, hi = 1, int(math.floor(float(r2) * r_den))
    while lo < hi:
        mid = (lo + hi + 1) // 2
        r1_try = Fraction(mid, r_den)
        c_try = {"wLo": Fraction(0, 1), "wHi": w_hi, "lam": Fraction(0, 1), "alphaSq": Fraction(1, 1), "r1": r1_try, "r2": r2}
        if check_rpp_n2_sjm1_q(n, j, w_lo, w_hi, c_try):
            lo = mid
        else:
            hi = mid - 1
    r1 = Fraction(lo, r_den)
    # Choose smallest clean alphaSq in (0, 1] such that r1^2 <= alphaSq * r2^2 (maximizing HKZ-3 lift!)
    ratio = (r1 * r1) / (r2 * r2)
    a2_num = int(math.ceil(float(ratio) * 1000))
    a2 = min(Fraction(1, 1), Fraction(max(1, a2_num), 1000))
    while a2 < 1 and r1 * r1 > a2 * r2 * r2:
        a2 += Fraction(1, 1000)
    if a2 > 1:
        a2 = Fraction(1, 1)
    cell = {"wLo": Fraction(0, 1), "wHi": w_hi, "lam": Fraction(0, 1), "alphaSq": a2, "r1": r1, "r2": r2}
    if not check_rpp_n2_sjm1_q(n, j, w_lo, w_hi, cell):
        return None
    lifted = lift_aniso2_hkz3_exact_q(j, 4 * r1 * r1, a2, prev_fs)
    return cell, lifted


def synthesize_rpp_n2_sjm2_cells(
    n: int, j: int, w_lo: Fraction, w_hi: Fraction, ge_list: Sequence[Tuple[int, Fraction]],
    prev_fs: Sequence[Fraction], fj_target: Fraction, r_den: int = 10000,
) -> Optional[Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]]:
    """Synthesize compact `RppN2CellQ` covers `(cellsA, cellsB)` for `s = j - 2` (`lam = 1`)
    passing `checkRppN2Sjm2CellQ` and `4 * c.r1^2 <= fj_target <= liftAniso2Hkz3ExactQ(j, 4*c.r1^2, c.alphaSq, prev_fs)`."""
    if j < 3:
        return None
    g = Fraction(1, n + 1)
    s = j - 2
    half = Fraction(1, 2)
    wf_floor = tail_ge_list_wf_floor(ge_list, s)
    lo_a = max(max(half, wf_floor), w_lo - Fraction(s, 2))
    hi_a = min(Fraction(n - s, 2), w_hi)
    lo_b = max(max(Fraction(0, 1), wf_floor), w_lo - Fraction(s, 2))
    hi_b = min(Fraction(n - s, 2), w_hi - half)

    def make_one_cell(case_a: bool, cl: Fraction, ch: Fraction) -> Optional[Dict[str, Any]]:
        if cl <= 0:
            return None
        # Max r2 satisfying 8 * r2^2 * (1 + (1/2)/cl) <= (1 - 2g)^2
        r2_max_f = float(1 - 2 * g) / math.sqrt(8.0 * float(1 + half / cl))
        r2 = Fraction(int(math.floor(r2_max_f * r_den)), r_den)
        while r2 > 0 and 8 * r2 * r2 * (1 + half / cl) > (1 - 2 * g) ** 2:
            r2 -= Fraction(1, r_den)
        if r2 <= 0:
            return None
        # Max r1 <= min(r2, sqrt(fj_target)/2) passing checkRppN2Sjm2CellQ
        r1_cap = min(float(r2), math.sqrt(max(0.0, float(fj_target))) / 2.0)
        lo_i, hi_i = 1, max(1, int(math.floor(r1_cap * r_den)))
        c_test = {"wLo": cl, "wHi": ch, "lam": Fraction(1, 1), "alphaSq": Fraction(1, 1), "r1": Fraction(1, r_den), "r2": r2}
        if not check_rpp_n2_sjm2_cell_q(n, j, w_hi, case_a, c_test):
            return None
        while lo_i < hi_i:
            mid = (lo_i + hi_i + 1) // 2
            r1_try = Fraction(mid, r_den)
            c_try = {"wLo": cl, "wHi": ch, "lam": Fraction(1, 1), "alphaSq": Fraction(1, 1), "r1": r1_try, "r2": r2}
            if 4 * r1_try * r1_try <= fj_target and check_rpp_n2_sjm2_cell_q(n, j, w_hi, case_a, c_try):
                lo_i = mid
            else:
                hi_i = mid - 1
        r1 = Fraction(lo_i, r_den)
        ratio = (r1 * r1) / (r2 * r2)
        a2 = min(Fraction(1, 1), Fraction(max(1, int(math.ceil(float(ratio) * 1000))), 1000))
        while a2 < 1 and r1 * r1 > a2 * r2 * r2:
            a2 += Fraction(1, 1000)
        if a2 > 1:
            a2 = Fraction(1, 1)
        cell = {"wLo": cl, "wHi": ch, "lam": Fraction(1, 1), "alphaSq": a2, "r1": r1, "r2": r2}
        if not check_rpp_n2_sjm2_cell_q(n, j, w_hi, case_a, cell):
            return None
        if not (4 * r1 * r1 <= fj_target and _lift_aniso2_ge(j, 4 * r1 * r1, a2, prev_fs, fj_target)):
            return None
        return cell

    def cover_range(case_a: bool, lo_r: Fraction, hi_r: Fraction) -> Optional[List[Dict[str, Any]]]:
        if hi_r < lo_r:
            return []
        if lo_r <= 0:
            return None
        c1 = make_one_cell(case_a, lo_r, hi_r)
        if c1 is not None:
            return [c1]
        # Geometric partition up to 10 cells
        pts = [lo_r]
        cur = lo_r
        for _ in range(12):
            nxt = min(hi_r, cur * Fraction(3, 2))
            if nxt <= cur:
                break
            pts.append(nxt)
            cur = nxt
            if cur >= hi_r:
                break
        if pts[-1] < hi_r:
            pts.append(hi_r)
        out: List[Dict[str, Any]] = []
        for idx in range(len(pts) - 1):
            cl, ch = pts[idx], pts[idx + 1]
            c = make_one_cell(case_a, cl, ch)
            if c is None:
                # One level bisect
                mid = (cl + ch) / 2
                ca = make_one_cell(case_a, cl, mid)
                cb = make_one_cell(case_a, mid, ch)
                if ca is None or cb is None:
                    return None
                out.extend([ca, cb])
            else:
                out.append(c)
        return out if check_rpp_n2_cover_q(lo_r, hi_r, out) else None

    c_a = cover_range(True, lo_a, hi_a)
    if c_a is None:
        return None
    c_b = cover_range(False, lo_b, hi_b)
    if c_b is None:
        return None
    return (c_a, c_b)


def t3w_lim_for_k(n: int, k_req: int) -> Fraction:
    gap = Fraction(1, k_req + 1) - Fraction(1, n + 1)
    return 2 * gap * gap


def check_rpp_n2_sjm1_aniso1_q(n: int, j: int, w_hi: Fraction, case_a: bool, c: Dict[str, Any]) -> bool:
    g = Fraction(1, n + 1)
    half = Fraction(1, 2)
    k_f = n - (j - 1)
    w_hi_cell = min(c["wHi"], w_hi) if case_a else min(c["wHi"], w_hi - half)
    r1, r2, a2 = c["r1"], c["r2"], c["alphaSq"]
    if not (
        2 <= j <= n - 2 and c["wLo"] > 0 and c["wLo"] <= c["wHi"] and w_hi > 0
        and r1 >= 0 and r2 >= 0 and 0 < a2 <= 1 and c["lam"] == 1
        and r1 * r1 <= a2 * r2 * r2
        and 8 * r2 * r2 * (1 + half / c["wLo"]) <= (1 - 2 * g) ** 2
        and 8 * r1 * r1 <= (1 - 2 * g) ** 2
        and 2 * k_f * g <= 2
    ):
        return False
    return e0.check_tang_edge_q(case_a, k_f, r1, min(Fraction(k_f, 2), w_hi_cell), Fraction(1, 1), (2 - 2 * k_f * g) ** 2)


def check_rpp_n2_sjm1_aniso2_q(n: int, j: int, w_hi: Fraction, case_a: bool, c: Dict[str, Any]) -> bool:
    g = Fraction(1, n + 1)
    half = Fraction(1, 2)
    k_f = n - (j - 1)
    w_hi_cell = min(c["wHi"], w_hi) if case_a else min(c["wHi"], w_hi - half)
    h_f = 2 - c["wLo"] / w_hi
    r1, r2, a2 = c["r1"], c["r2"], c["alphaSq"]
    if not (
        2 <= j <= n - 2 and c["wLo"] >= 0 and c["wLo"] <= c["wHi"] and w_hi > 0
        and r1 >= 0 and r2 >= 0 and 0 < a2 <= 1 and c["lam"] == 0
        and r1 * r1 <= a2 * r2 * r2
        and 8 * r2 * r2 <= (1 - 2 * g) ** 2
        and 8 * r1 * r1 <= (1 - 2 * g) ** 2
        and h_f >= 0 and 2 * k_f * g <= 2
    ):
        return False
    return e0.check_tang_edge_q(case_a, k_f, r1, min(Fraction(k_f, 2), w_hi_cell), h_f, (2 - 2 * k_f * g) ** 2)


def check_rpp_n2_sjm2_aniso2_skip_q(n: int, j: int, s2_skip: int, w_hi: Fraction, case_a: bool, c: Dict[str, Any]) -> bool:
    g = Fraction(1, n + 1)
    half = Fraction(1, 2)
    k_f = n - (j - 2)
    k_lim2 = min(s2_skip - 1, n - j)
    w_hi_cell = min(c["wHi"], w_hi) if case_a else min(c["wHi"], w_hi - half)
    r1, r2, a2 = c["r1"], c["r2"], c["alphaSq"]
    if not (
        3 <= j <= n - 2 and c["wLo"] > 0 and c["wLo"] <= c["wHi"] and w_hi > 0
        and r1 >= 0 and r2 >= 0 and 0 < a2 <= 1 and c["lam"] == 1
        and r1 * r1 <= a2 * r2 * r2
        and 8 * r2 * r2 * (1 + half / c["wLo"]) <= (1 - 2 * g) ** 2
        and 8 * r1 * r1 <= (1 - 2 * g) ** 2
        and 2 * k_lim2 * g <= 2 and 2 * k_f * g <= 3
    ):
        return False
    if not e0.check_tang_edge_q(case_a, k_f, r1, min(Fraction(k_f, 2), w_hi_cell), Fraction(2, 1), (3 - 2 * k_f * g) ** 2):
        return False
    for k in range(2, k_lim2 + 1):
        wk = min(Fraction(k, 2), w_hi_cell)
        rhs2 = (2 - 2 * k * g) ** 2
        if not e0.check_tang_edge_q(case_a, k, r1, wk, Fraction(2, 1), rhs2):
            return False
        if not e0.check_tang_edge_q(False, k, r1, wk, Fraction(2, 1), rhs2):
            return False
    return True


def synthesize_rpp_n2_sjm1_wf_row(
    n: int, j: int, rq: Fraction, w_lo: Fraction, w_hi: Fraction,
    ge_list: Sequence[Tuple[int, Fraction]], prev_fs: Sequence[Fraction], fj_target: Fraction,
) -> Optional[Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]]:
    """Synthesize W_F-partitioned `(cellsA, cellsB)` of `RppN2WfCell` for `s = j - 1`."""
    if j < 2 or j > n - 2:
        return None
    g = Fraction(1, n + 1)
    half = Fraction(1, 2)
    s = j - 1
    k_f = n - s
    wff = tail_ge_list_wf_floor(ge_list, s)
    lo_a = max(max(half, wff), w_lo - Fraction(s, 2))
    hi_a = min(Fraction(k_f, 2), w_hi)
    lo_b = max(max(Fraction(0, 1), wff), w_lo - Fraction(s, 2))
    hi_b = min(Fraction(k_f, 2), w_hi - half)
    r_den = 5000
    lams_iso = [Fraction(0, 1), Fraction(1, 8), Fraction(1, 4), Fraction(3, 8), Fraction(1, 2), Fraction(3, 4), Fraction(7, 8), Fraction(1, 1)]

    def try_cell(case_a: bool, cl: Fraction, ch: Fraction) -> Optional[Dict[str, Any]]:
        # 1. Try isotropic ColoopWfCell first
        for lv in lams_iso:
            if lv > 0 and cl <= 0:
                continue
            if check_coloop_lambda_tang_cell_skip_q(n, j, s, g, rq, w_hi, n + 1, case_a, cl, ch, lv):
                return {"kind": "iso", "wLo": cl, "wHi": ch, "lam": lv}
        w_hi_cell = min(ch, w_hi) if case_a else min(ch, w_hi - half)
        r1_cap_fj = int(math.floor(math.sqrt(float(fj_target) / 4.0) * r_den))
        r1_cap_bud = int(math.floor(math.sqrt(float(((1 - 2 * g) ** 2) / 8)) * r_den))
        r1_hi_base = min(r1_cap_fj, r1_cap_bud)
        if r1_hi_base < 1:
            return None
        # 2. Try aniso1 (lam = 1, h_F = 1, dim E1 <= 1) when cl > 0
        if cl > 0:
            r2_max_i = int(math.floor(math.sqrt(float(((1 - 2 * g) ** 2) / (8 * (1 + half / cl)))) * r_den))
            if r2_max_i >= 1:
                r2q = Fraction(r2_max_i, r_den)
                lo1, hi1, best1 = 1, min(r1_hi_base, r2_max_i), 0
                rhs_f = (2 - 2 * k_f * g) ** 2
                w_kf = min(Fraction(k_f, 2), w_hi_cell)
                while lo1 <= hi1:
                    m1 = (lo1 + hi1) // 2
                    r1q = Fraction(m1, r_den)
                    if e0.check_tang_edge_q(case_a, k_f, r1q, w_kf, Fraction(1, 1), rhs_f):
                        best1 = m1
                        lo1 = m1 + 1
                    else:
                        hi1 = m1 - 1
                if best1 >= 1:
                    for mult in (100, 92, 84):
                        b1 = max(1, (best1 * mult) // 100)
                        r1q = Fraction(b1, r_den)
                        ratio = (r1q * r1q) / (r2q * r2q)
                        a2 = min(Fraction(1, 1), Fraction(max(1, int(math.ceil(float(ratio) * 1000))), 1000))
                        while a2 < 1 and r1q * r1q > a2 * r2q * r2q:
                            a2 += Fraction(1, 1000)
                        if 4 * r1q * r1q <= fj_target and _lift_aniso1_ge(j, 4 * r1q * r1q, a2, prev_fs, fj_target):
                            c = {"wLo": cl, "wHi": ch, "lam": Fraction(1, 1), "alphaSq": a2, "r1": r1q, "r2": r2q}
                            if check_rpp_n2_sjm1_aniso1_q(n, j, w_hi, case_a, c):
                                return {"kind": "aniso1", "wLo": cl, "wHi": ch, "cell": c}
        # 3. Try aniso2 (lam = 0, h_F = 2 - cl/w_hi, dim E1 <= 2) — works even at cl == 0!
        h_f0 = 2 - cl / w_hi
        if h_f0 >= 0:
            r2_max_i = r1_cap_bud
            r2q = Fraction(r2_max_i, r_den)
            lo1, hi1, best1 = 1, min(r1_hi_base, r2_max_i), 0
            rhs_f = (2 - 2 * k_f * g) ** 2
            w_kf = min(Fraction(k_f, 2), w_hi_cell)
            while lo1 <= hi1:
                m1 = (lo1 + hi1) // 2
                r1q = Fraction(m1, r_den)
                if e0.check_tang_edge_q(case_a, k_f, r1q, w_kf, h_f0, rhs_f):
                    best1 = m1
                    lo1 = m1 + 1
                else:
                    hi1 = m1 - 1
            if best1 >= 1:
                for mult in (100, 90):
                    b1 = max(1, (best1 * mult) // 100)
                    r1q = Fraction(b1, r_den)
                    ratio = (r1q * r1q) / (r2q * r2q)
                    a2 = min(Fraction(1, 1), Fraction(max(1, int(math.ceil(float(ratio) * 1000))), 1000))
                    while a2 < 1 and r1q * r1q > a2 * r2q * r2q:
                        a2 += Fraction(1, 1000)
                    if 4 * r1q * r1q <= fj_target and _lift_aniso2_ge(j, 4 * r1q * r1q, a2, prev_fs, fj_target):
                        c = {"wLo": cl, "wHi": ch, "lam": Fraction(0, 1), "alphaSq": a2, "r1": r1q, "r2": r2q}
                        if check_rpp_n2_sjm1_aniso2_q(n, j, w_hi, case_a, c):
                            return {"kind": "aniso2", "wLo": cl, "wHi": ch, "cell": c}
        return None

    def cover(case_a: bool, lo_r: Fraction, hi_r: Fraction) -> Optional[List[Dict[str, Any]]]:
        if hi_r < lo_r:
            return []
        out: List[Dict[str, Any]] = []
        p1, p2 = Fraction(1, 2000), Fraction(1, 40)
        if lo_r == 0 and hi_r > p2:
            stack: List[Tuple[Fraction, Fraction, int]] = [(p2, hi_r, 0), (p1, p2, 0), (lo_r, p1, 0)]
        elif lo_r == 0 and hi_r > p1:
            stack = [(p1, hi_r, 0), (lo_r, p1, 0)]
        else:
            stack = [(lo_r, hi_r, 0)]
        while stack:
            cl, ch, depth = stack.pop()
            cell = try_cell(case_a, cl, ch)
            if cell is not None:
                out.append(cell)
                if len(out) > 20:
                    return None
                continue
            if depth >= 5 or len(out) + len(stack) >= 20:
                return None
            mid = (cl + ch) / 2
            stack.append((mid, ch, depth + 1))
            stack.append((cl, mid, depth + 1))
        out.sort(key=lambda x: x["wLo"])
        return out if check_rpp_n2_cover_q(lo_r, hi_r, out) else None

    ca = cover(True, lo_a, hi_a)
    if ca is None:
        return None
    cb = cover(False, lo_b, hi_b)
    if cb is None:
        return None
    return (ca, cb)


def synthesize_rpp_n2_sjm2_wf_row(
    n: int, j: int, rq: Fraction, w_lo: Fraction, w_hi: Fraction,
    ge_list: Sequence[Tuple[int, Fraction]], prev_fs: Sequence[Fraction],
    fj_target: Fraction, r_t3w_sq_cap: Optional[Fraction] = None,
) -> Optional[Tuple[Tuple[List[Dict[str, Any]], List[Dict[str, Any]]], int, List[Dict[str, Any]], Fraction]]:
    """Synthesize `((cellsA, cellsB), s2Skip, s2Rank2, max_rt)` for `s = j - 2`."""
    if j < 3 or j > n - 2:
        return None
    g = Fraction(1, n + 1)
    half = Fraction(1, 2)
    s = j - 2
    k_f = n - s
    ku = (n - j) // 2 + 2
    wff = tail_ge_list_wf_floor(ge_list, s)
    lo_a = max(max(half, wff), w_lo - Fraction(s, 2))
    hi_a = min(Fraction(k_f, 2), w_hi)
    lo_b = max(max(Fraction(0, 1), wff), w_lo - Fraction(s, 2))
    hi_b = min(Fraction(k_f, 2), w_hi - half)
    r_den = 5000
    lams_iso = [Fraction(0, 1), Fraction(1, 8), Fraction(1, 4), Fraction(3, 8), Fraction(1, 2), Fraction(3, 4), Fraction(7, 8), Fraction(1, 1)]
    sk_cands = [n + 1] + (list(range(n - j, ku - 1, -1)) if ku <= n - j else [])

    for s2_skip in sk_cands:
        def try_cell(case_a: bool, cl: Fraction, ch: Fraction) -> Optional[Dict[str, Any]]:
            for lv in lams_iso:
                if lv > 0 and cl <= 0:
                    continue
                if check_coloop_lambda_tang_cell_skip_q(n, j, s, g, rq, w_hi, s2_skip, case_a, cl, ch, lv):
                    return {"kind": "iso", "wLo": cl, "wHi": ch, "lam": lv}
            if cl <= 0:
                return None
            r1_cap_fj = int(math.floor(math.sqrt(float(fj_target) / 4.0) * r_den))
            r1_cap_bud = int(math.floor(math.sqrt(float(((1 - 2 * g) ** 2) / 8)) * r_den))
            r2_max_i = int(math.floor(math.sqrt(float(((1 - 2 * g) ** 2) / (8 * (1 + half / cl)))) * r_den))
            hi1 = min(r1_cap_fj, r1_cap_bud, r2_max_i)
            if hi1 < 1 or r2_max_i < 1:
                return None
            r2q = Fraction(r2_max_i, r_den)
            lo1, best1 = 1, 0
            while lo1 <= hi1:
                m1 = (lo1 + hi1) // 2
                r1q = Fraction(m1, r_den)
                c_tst = {"wLo": cl, "wHi": ch, "lam": Fraction(1, 1), "alphaSq": Fraction(1, 1), "r1": r1q, "r2": r2q}
                if check_rpp_n2_sjm2_aniso2_skip_q(n, j, s2_skip, w_hi, case_a, c_tst):
                    best1 = m1
                    lo1 = m1 + 1
                else:
                    hi1 = m1 - 1
            if best1 >= 1:
                for mult in (100, 90):
                    b1 = max(1, (best1 * mult) // 100)
                    r1q = Fraction(b1, r_den)
                    ratio = (r1q * r1q) / (r2q * r2q)
                    a2 = min(Fraction(1, 1), Fraction(max(1, int(math.ceil(float(ratio) * 1000))), 1000))
                    while a2 < 1 and r1q * r1q > a2 * r2q * r2q:
                        a2 += Fraction(1, 1000)
                    if 4 * r1q * r1q <= fj_target and _lift_aniso2_ge(j, 4 * r1q * r1q, a2, prev_fs, fj_target):
                        c = {"wLo": cl, "wHi": ch, "lam": Fraction(1, 1), "alphaSq": a2, "r1": r1q, "r2": r2q}
                        if check_rpp_n2_sjm2_aniso2_skip_q(n, j, s2_skip, w_hi, case_a, c):
                            return {"kind": "aniso2", "wLo": cl, "wHi": ch, "cell": c}
            return None

        def cover(case_a: bool, lo_r: Fraction, hi_r: Fraction) -> Optional[List[Dict[str, Any]]]:
            if hi_r < lo_r:
                return []
            out: List[Dict[str, Any]] = []
            p1, p2 = Fraction(1, 2000), Fraction(1, 40)
            if lo_r == 0 and hi_r > p2:
                stack: List[Tuple[Fraction, Fraction, int]] = [(p2, hi_r, 0), (p1, p2, 0), (lo_r, p1, 0)]
            elif lo_r == 0 and hi_r > p1:
                stack = [(p1, hi_r, 0), (lo_r, p1, 0)]
            else:
                stack = [(lo_r, hi_r, 0)]
            while stack:
                cl, ch, depth = stack.pop()
                cell = try_cell(case_a, cl, ch)
                if cell is not None:
                    out.append(cell)
                    if len(out) > 20:
                        return None
                    continue
                if depth >= 5 or len(out) + len(stack) >= 20:
                    return None
                mid = (cl + ch) / 2
                stack.append((mid, ch, depth + 1))
                stack.append((cl, mid, depth + 1))
            out.sort(key=lambda x: x["wLo"])
            return out if check_rpp_n2_cover_q(lo_r, hi_r, out) else None

        ca = cover(True, lo_a, hi_a)
        if ca is None:
            continue
        cb = cover(False, lo_b, hi_b)
        if cb is None:
            continue
        r2_res = synthesize_rpp_n2_rank2_entries(
            n, j, s, w_lo, w_hi, ge_list, prev_fs, s2_skip, fj_target, r_t3w_sq_cap=r_t3w_sq_cap
        )
        if r2_res is None:
            continue
        s2_r2, rt_s2 = r2_res
        return ((ca, cb), s2_skip, s2_r2, rt_s2)
    return None


def synthesize_rpp_n2_entry(
    n: int, j: int, s_max: int, w_lo: Fraction, w_hi: Fraction,
    ge_list: Sequence[Tuple[int, Fraction]], prev_fs: Sequence[Fraction],
    k_t3w_req: Optional[int] = None,
    sub_cache: Optional[Dict[Any, Any]] = None,
) -> Tuple[Fraction, Dict[str, Any]]:
    """Synthesize maximal `Fj` and valid `QuarticRppN2Entry` (`.ign` or `.anisoFull` with W_F-partitioned sjm1/sjm2)."""
    sc = sub_cache if sub_cache is not None else {}
    pf_key = tuple(prev_fs)
    # 1. Baseline `.ign` entry (using head of ge_list, exact match to `tailGeListHead`)
    s_cut_head = ge_list[0][0] if ge_list else 0
    wf_cut_head = ge_list[0][1] if ge_list else Fraction(0, 1)
    ign_key = ("ign", j, s_max, w_lo, w_hi, s_cut_head, wf_cut_head)
    if ign_key in sc:
        r_ign, rows_ign = sc[ign_key]
    else:
        r_ign, rows_ign = ew.synthesize_rpp_level_tang_bounded(n, j, s_max, s_cut_head, w_lo, w_hi, wf_cut_head)
        sc[ign_key] = (r_ign, rows_ign)
    fj_ign = 4 * r_ign * r_ign
    best_fj = fj_ign
    best_ent: Dict[str, Any] = {
        "kind": "ign",
        "j": j,
        "sMax": s_max,
        "r_rad": r_ign,
        "rows": rows_ign,
    }

    # 2. `.anisoFull` for ALL `j >= 2` (with W_F-partitioned `sjm1Row`, decoupled `sjm2Row`, and `2 <= j - s` rank-2 cover!)
    if j >= 2:
        g = Fraction(1, n + 1)
        half = Fraction(1, 2)
        r_den = 5000
        ku = (n - j) // 2 + 2  # `kUniqRank2Submod n j`
        use_s1 = (2 <= j and j - 1 <= s_max)
        use_s2 = (3 <= j and j - 2 <= s_max)
        # Matches `sDirectMaxAnisoFull` in QuarticN2Kernel.lean!
        if use_s1 and use_s2:
            s_dir_f = min(s_max, j - 3)
        elif use_s1:
            s_dir_f = min(s_max, j - 2)
        elif use_s2 and s_max < j - 1:
            s_dir_f = min(s_max, j - 3)
        else:
            s_dir_f = min(s_max, j - 1)

        def _min_skip_s0(rq: Fraction) -> Optional[int]:
            ck = ("s0", j, rq, w_lo, w_hi)
            if ck in sc:
                return sc[ck]
            res_sk = None
            if 2 * rq * rq <= (half - g) ** 2:
                for sk in range(n - j + 1, ku - 1, -1):
                    sk_eff = (n + 1) if sk > n - j else sk
                    if check_rpp_s0_tang_skip_q(n, j, g, rq, w_lo, w_hi, sk_eff):
                        res_sk = sk_eff
                        break
            sc[ck] = res_sk
            return res_sk

        def _min_skip_s(s_v: int, rq: Fraction) -> Optional[Tuple[Any, Any, int]]:
            wff = tail_ge_list_wf_floor(ge_list, s_v)
            ck = ("s", j, s_v, rq, w_lo, w_hi, wff)
            if ck in sc:
                return sc[ck]
            kf = n - s_v
            lo_a, hi_a = max(max(half, wff), w_lo - Fraction(s_v, 2)), min(Fraction(kf, 2), w_hi)
            lo_b, hi_b = max(wff, w_lo - Fraction(s_v, 2)), min(Fraction(kf, 2), w_hi - half)
            sk_cands = [n + 1] + (list(range(n - j, ku - 1, -1)) if (j - s_v >= 2 and ku <= n - j) else [])
            res_s = None
            for sk_eff in sk_cands:
                ca = _synthesize_wf_partition_skip(n, j, s_v, g, rq, w_hi, sk_eff, True, lo_a, hi_a, max_cells=24)
                if ca is None:
                    continue
                cb = _synthesize_wf_partition_skip(n, j, s_v, g, rq, w_hi, sk_eff, False, lo_b, hi_b, max_cells=24)
                if cb is not None:
                    res_s = (ca, cb, sk_eff)
                    break
            sc[ck] = res_s
            return res_s

        lim_k_req = t3w_lim_for_k(n, k_t3w_req) if (k_t3w_req is not None and k_t3w_req > 0) else None

        def try_fj_full_at(fj_q: Fraction) -> Optional[Dict[str, Any]]:
            rq = Fraction(int(math.ceil(0.5 * math.sqrt(float(fj_q)) * r_den)), r_den)
            if 4 * rq * rq < fj_q:
                rq += Fraction(1, r_den)
            if 2 * rq * rq > (half - g) ** 2:
                return None
            if k_t3w_req == -1:
                rt_cap = fj_q * Fraction(999, 4000)
            elif lim_k_req is not None and fj_q <= lim_k_req:
                rt_cap = lim_k_req * Fraction(999, 4000)
            else:
                rt_cap = None
            # Check s = j - 1 first (fastest rejection when s_max >= j - 1!)
            s1_row = None
            if use_s1:
                wff1 = tail_ge_list_wf_floor(ge_list, j - 1)
                k1 = ("s1", j, rq, pf_key, fj_q, w_lo, w_hi, wff1)
                if k1 in sc:
                    s1_row = sc[k1]
                else:
                    s1_row = synthesize_rpp_n2_sjm1_wf_row(n, j, rq, w_lo, w_hi, ge_list, prev_fs, fj_q)
                    sc[k1] = s1_row
                if s1_row is None:
                    return None
            # Check s = j - 2 next (decoupled from s = j - 1!)
            s2_row = None
            max_rt = Fraction(0, 1)
            if use_s2:
                wff2 = tail_ge_list_wf_floor(ge_list, j - 2)
                k2 = ("s2", j, rq, pf_key, fj_q, rt_cap, w_lo, w_hi, wff2)
                if k2 in sc:
                    s2_res = sc[k2]
                else:
                    s2_res = synthesize_rpp_n2_sjm2_wf_row(n, j, rq, w_lo, w_hi, ge_list, prev_fs, fj_q, r_t3w_sq_cap=rt_cap)
                    sc[k2] = s2_res
                if s2_res is None:
                    return None
                s2_cells, s2_sk, s2_r2, rt_s2 = s2_res
                if rt_s2 > max_rt:
                    max_rt = rt_s2
                s2_row = (s2_cells, s2_sk, s2_r2)
            # Check s = 0
            s0_sk = _min_skip_s0(rq)
            if s0_sk is None:
                return None
            kr0 = ("r2", j, 0, s0_sk, pf_key, fj_q, rt_cap, w_lo, w_hi, Fraction(0, 1))
            if kr0 in sc:
                r0_res = sc[kr0]
            else:
                r0_res = synthesize_rpp_n2_rank2_entries(
                    n, j, 0, w_lo, w_hi, ge_list, prev_fs, s0_sk, fj_q, r_t3w_sq_cap=rt_cap
                )
                sc[kr0] = r0_res
            if r0_res is None:
                return None
            s0_r2, rt_0 = r0_res
            if rt_0 > max_rt:
                max_rt = rt_0
            # Check direct coloop rows 1 .. s_dir_f
            c_rows_full: List[Tuple[Any, int, List[Dict[str, Any]]]] = []
            for s_v in range(1, s_dir_f + 1):
                sr = _min_skip_s(s_v, rq)
                if sr is None:
                    return None
                ca, cb, sk_s = sr
                wff_s = tail_ge_list_wf_floor(ge_list, s_v)
                krs = ("r2", j, s_v, sk_s, pf_key, fj_q, rt_cap, w_lo, w_hi, wff_s)
                if krs in sc:
                    rs_res = sc[krs]
                else:
                    rs_res = synthesize_rpp_n2_rank2_entries(
                        n, j, s_v, w_lo, w_hi, ge_list, prev_fs, sk_s, fj_q, r_t3w_sq_cap=rt_cap
                    )
                    sc[krs] = rs_res
                if rs_res is None:
                    return None
                r2_s, rt_s = rs_res
                if rt_s > max_rt:
                    max_rt = rt_s
                c_rows_full.append(((ca, cb), sk_s, r2_s))
            return {
                "kind": "anisoFull",
                "j": j,
                "sMax": s_max,
                "r_rad": rq,
                "r_t3w_sq": max_rt,
                "s0Skip": s0_sk,
                "s0Rank2": s0_r2,
                "coloopRows": c_rows_full,
                "sjm2Row": s2_row,
                "sjm1Row": s1_row,
            }

        # Upper bound on fj_try: min(2*(half-g)^2, 2.2 * best_fj)
        fj_hi_f = min(float(2 * (half - g) ** 2), float(best_fj) * 2.2)
        if fj_hi_f > float(best_fj) * 1.01:
            lo_f = float(best_fj)
            hi_f = fj_hi_f
            for _ in range(5):
                mid_f = 0.5 * (lo_f + hi_f)
                mid_q = Fraction(int(math.floor(mid_f * 1_000_000)), 1_000_000)
                if mid_q <= best_fj:
                    lo_f = mid_f
                    continue
                ef = try_fj_full_at(mid_q)
                if ef is not None:
                    best_fj = mid_q
                    best_ent = ef
                    lo_f = mid_f
                else:
                    hi_f = mid_f

    return best_fj, best_ent


# ==============================================================================
# 3. Wave N2 Stage-2 Witnesses (`.tailGeDmax`, `.tailGePdd`, `.tailLeLagrange*`)
# ==============================================================================


def synthesize_stage2_tail_ge(
    n: int, k: int, j: int, n_q: int, facs: Sequence[Tuple[int, int]],
    w_hi: Fraction, fj: Fraction, eta_sq: Fraction, b0: Fraction,
    ge_list: Sequence[Tuple[int, Fraction]], subset_dmax: Sequence[int],
) -> Optional[Dict[str, Any]]:
    """Theorem S2-A: `rho_hi * W_hi < W_cut` against any `(s_t, W_cut) in ge_list` with `n - s_t <= k`."""
    if not ge_list:
        return None
    m_grid = 256
    th2 = e0.th2_quartic_w(m_grid, j, w_hi, fj, eta_sq)
    if th2 < 0:
        return None
    e_idx = n - k
    d_max = subset_dmax[e_idx] if e_idx < len(subset_dmax) else None

    for s_t, w_cut in ge_list:
        if not (1 <= s_t <= n and n - s_t <= k and 0 <= w_cut <= Fraction(1, 2)):
            continue
        # 1. Try tailGeDmax
        if d_max is not None:
            rho_hi = Fraction(d_max * d_max, 1) * th2
            if rho_hi * w_hi < w_cut:
                return {"kind": "tailGeDmax", "M": m_grid, "s_t": s_t, "W_cut": w_cut}
        # 2. Try tailGePdd
        gp = ew._smallest_valid_gp(k, n_q, facs, b0)
        if gp >= 2:
            d_cap = gp - 1
            rho_hi = Fraction(d_cap * d_cap, 1) * th2
            if rho_hi * w_hi < w_cut:
                pdd = ew.synthesize_fast_pdd_log_cert(k, n_q, facs, gp, b0)
                if pdd is not None:
                    return {"kind": "tailGePdd", "M": m_grid, "s_t": s_t, "W_cut": w_cut, "Gp": gp, "pdd": pdd}
    return None


def _check_tail_le_lagrange_cert_q(
    n: int, k: int, r: int, w_lo: Fraction, w_hi: Fraction, rho_hi: Fraction, bound: Fraction, cert: Dict[str, Any]
) -> bool:
    s_t, w_cut = cert["s_t"], cert["W_cut"]
    t_size = n - s_t
    mu_c = cert["minC"]["mu"]
    mu_t = cert["minT"]["mu"]
    mu_e = cert["minE"]["mu"]
    is_sharp = cert["isSharp"]
    if is_sharp and not (rho_hi < Fraction(1, 1) / (2 * w_hi)):
        return False
    n_a_lo = max(0, k + t_size - n)
    n_a_hi = min(k, t_size)
    end_b = cert["endCert"]["bound"]
    min_c, mout_c = cert["minC"]["bound"], cert["moutC"]["bound"]
    min_t, mout_t = cert["minT"]["bound"], cert["moutT"]["bound"]
    min_e, mout_e = cert["minE"]["bound"], cert["moutE"]["bound"]
    half_n = Fraction(1, 2) ** n

    for n_a in range(n_a_lo, n_a_hi + 1):
        n1 = k if mu_t <= mu_c else (k - n_a)
        n2 = (t_size - n_a) if mu_t <= mu_c else t_size
        n3 = n - n1 - n2
        for r1 in range(min(r, n1) + 1):
            for r2 in range(min(r - r1, n2) + 1):
                r3 = r - r1 - r2
                if n3 < r3:
                    continue
                p12 = end_b * (min_c ** r1) * (mout_c ** (n1 - r1)) * (min_t ** r2) * (mout_t ** (n2 - r2))
                if is_sharp:
                    b_in = (p12 * (min_e ** (r3 - 1)) * (mout_e ** (n3 - r3))) if r3 >= 1 else Fraction(0, 1)
                    b_out = (half_n * p12 * (min_e ** r3) * (mout_e ** (n3 - 1 - r3))) if r3 + 1 <= n3 else Fraction(0, 1)
                    if max(b_in, b_out) > bound:
                        return False
                else:
                    if p12 * (min_e ** r3) * (mout_e ** (n3 - r3)) > bound:
                        return False
    return True


def synthesize_stage2_tail_le_lagrange(
    n: int, k: int, r: int, j: int, n_q: int, facs: Sequence[Tuple[int, int]],
    w_lo: Fraction, w_hi: Fraction, fj: Fraction, eta_sq: Fraction,
    lam_hi: Fraction, b0: Fraction, b_lower: Fraction,
    tail_le_ctx: Optional[Tuple[int, Fraction]], subset_dmax: Sequence[int],
) -> Optional[Dict[str, Any]]:
    """Theorem S2-B: 4-block `Stage2LagrangeTailLeCert` (`tailLeLagrangeDmax` / `tailLeLagrangePdd`)."""
    if tail_le_ctx is None:
        return None
    s_t, w_cut = tail_le_ctx
    t_size = n - s_t
    m_grid = 256
    th2 = e0.th2_quartic_w(m_grid, j, w_hi, fj, eta_sq)
    if th2 < 0:
        return None

    def try_dcap(d_cap: int) -> Optional[Dict[str, Any]]:
        if d_cap <= 0:
            return None
        rho_hi = Fraction(d_cap * d_cap, 1) * th2
        if rho_hi >= 1:
            return None
        is_sharp = rho_hi < Fraction(1, 1) / (2 * w_hi)
        mu_c_opt = max(0.0, float(k) / max(float(rho_hi * w_hi), 1e-36))
        mu_t_opt = max(0.0, float(t_size) / max(float(w_cut), 1e-36))
        # Try optimal (mu_c_opt, mu_t_opt) FIRST so first exact hit returns immediately without 48x overhead!
        def _ordered_cands(opt_v: float) -> List[Fraction]:
            out: List[Fraction] = []
            for x in (opt_v, opt_v * 0.5, opt_v * 2.0, 0.0):
                q = ew._snap_clean_mu(x)
                if q not in out:
                    out.append(q)
            return out
        cands_c = _ordered_cands(mu_c_opt)
        cands_t = _ordered_cands(mu_t_opt)
        cands_e = [Fraction(2, 1), Fraction(0, 1), Fraction(8, 1)]
        target_log = 2.0 * float(b_lower) - n * (math.log(lam_hi.numerator) - math.log(lam_hi.denominator))

        n_a_lo = max(0, k + t_size - n)
        n_a_hi = min(k, t_size)
        half_n = Fraction(1, 2) ** n
        w_lo_f, w_hi_f = float(w_lo), float(w_hi)
        rho_f, w_cut_f = float(rho_hi), float(w_cut)
        lw_lo, lw_hi = math.log(w_lo_f), math.log(w_hi_f)
        n_log2 = n * math.log(2.0)

        def _qlog(q: Fraction) -> float:
            return math.log(q.numerator) - math.log(q.denominator)

        # Pre-cache min/mout certs and their float logs once per unique mu
        mu_info: Dict[Fraction, Tuple[Dict[str, Any], Dict[str, Any], float, float]] = {}
        for mu in set(cands_c) | set(cands_t) | set(cands_e):
            mc_ = ew._cached_min_cert(mu)
            mo_ = ew._cached_mout_cert(n, mu)
            mu_info[mu] = (mc_, mo_, _qlog(mc_["bound"]), _qlog(mo_["bound"]))

        passing_triples: List[Tuple[int, int, int]] = []
        nt, nc, ne = len(cands_t), len(cands_c), len(cands_e)
        if _N2_FAST_LIB is not None:
            c_f64, c_i32 = ctypes.c_double, ctypes.c_int32
            mu_t_arr = (c_f64 * nt)(*[float(x) for x in cands_t])
            lmin_t_arr = (c_f64 * nt)(*[mu_info[x][2] for x in cands_t])
            lmout_t_arr = (c_f64 * nt)(*[mu_info[x][3] for x in cands_t])
            mu_c_arr = (c_f64 * nc)(*[float(x) for x in cands_c])
            lmin_c_arr = (c_f64 * nc)(*[mu_info[x][2] for x in cands_c])
            lmout_c_arr = (c_f64 * nc)(*[mu_info[x][3] for x in cands_c])
            mu_e_arr = (c_f64 * ne)(*[float(x) for x in cands_e])
            lmin_e_arr = (c_f64 * ne)(*[mu_info[x][2] for x in cands_e])
            lmout_e_arr = (c_f64 * ne)(*[mu_info[x][3] for x in cands_e])
            max_out = nt * nc * ne
            out_idx = (c_i32 * max_out)()
            n_hit = _N2_FAST_LIB.n2_tail_le_screen_f(
                n, k, r, t_size, 1 if is_sharp else 0,
                w_lo_f, w_hi_f, rho_f, w_cut_f, target_log,
                nt, mu_t_arr, lmin_t_arr, lmout_t_arr,
                nc, mu_c_arr, lmin_c_arr, lmout_c_arr,
                ne, mu_e_arr, lmin_e_arr, lmout_e_arr,
                out_idx, max_out,
            )
            for idx_k in range(n_hit):
                code = out_idx[idx_k]
                it = code // (nc * ne)
                rem = code % (nc * ne)
                passing_triples.append((it, rem // ne, rem % ne))
        else:
            for it, mu_t in enumerate(cands_t):
                _, _, lmin_t, lmout_t = mu_info[mu_t]
                mu_t_f = float(mu_t)
                for ic, mu_c in enumerate(cands_c):
                    _, _, lmin_c, lmout_c = mu_info[mu_c]
                    mu_c_f = float(mu_c)
                    for ie, mu_e in enumerate(cands_e):
                        _, _, lmin_e, lmout_e = mu_info[mu_e]
                        mu_e_f = float(mu_e)
                        alpha_w_f = mu_c_f * rho_f + mu_e_f
                        beta_c_f = (0.5 * mu_e_f if is_sharp else 0.0) - mu_t_f * w_cut_f
                        end_log_f = max(
                            alpha_w_f * w_lo_f - beta_c_f - n * lw_lo,
                            alpha_w_f * w_hi_f - beta_c_f - n * lw_hi,
                        )
                        worst_f = -1e300
                        for n_a in range(n_a_lo, n_a_hi + 1):
                            n1 = k if mu_t <= mu_c else (k - n_a)
                            n2 = (t_size - n_a) if mu_t <= mu_c else t_size
                            n3 = n - n1 - n2
                            for r1 in range(min(r, n1) + 1):
                                for r2 in range(min(r - r1, n2) + 1):
                                    r3 = r - r1 - r2
                                    if n3 < r3:
                                        continue
                                    p12_f = end_log_f + r1 * lmin_c + (n1 - r1) * lmout_c + r2 * lmin_t + (n2 - r2) * lmout_t
                                    if is_sharp:
                                        bi_f = (p12_f + (r3 - 1) * lmin_e + (n3 - r3) * lmout_e) if r3 >= 1 else -1e300
                                        bo_f = (-n_log2 + p12_f + r3 * lmin_e + (n3 - 1 - r3) * lmout_e) if r3 + 1 <= n3 else -1e300
                                        vf = bi_f if bi_f >= bo_f else bo_f
                                    else:
                                        vf = p12_f + r3 * lmin_e + (n3 - r3) * lmout_e
                                    if vf > worst_f:
                                        worst_f = vf
                        if worst_f < target_log + 0.05:
                            passing_triples.append((it, ic, ie))

        for it, ic, ie in passing_triples:
            mu_t, mu_c, mu_e = cands_t[it], cands_c[ic], cands_e[ie]
            min_t, mout_t, _, _ = mu_info[mu_t]
            min_c, mout_c, _, _ = mu_info[mu_c]
            min_e, mout_e, _, _ = mu_info[mu_e]
            alpha_w = mu_c * rho_hi + mu_e
            beta_c = (mu_e * Fraction(1, 2) if is_sharp else Fraction(0, 1)) - mu_t * w_cut
            k_lo, b_lo = ew._fast_synthesize_exp_div_pow(n, alpha_w * w_lo - beta_c, w_lo)
            k_hi, b_hi = ew._fast_synthesize_exp_div_pow(n, alpha_w * w_hi - beta_c, w_hi)
            end_b = max(b_lo, b_hi)
            worst = Fraction(0, 1)
            for n_a in range(n_a_lo, n_a_hi + 1):
                n1 = k if mu_t <= mu_c else (k - n_a)
                n2 = (t_size - n_a) if mu_t <= mu_c else t_size
                n3 = n - n1 - n2
                for r1 in range(min(r, n1) + 1):
                    for r2 in range(min(r - r1, n2) + 1):
                        r3 = r - r1 - r2
                        if n3 < r3:
                            continue
                        p12 = (
                            end_b
                            * (min_c["bound"] ** r1)
                            * (mout_c["bound"] ** (n1 - r1))
                            * (min_t["bound"] ** r2)
                            * (mout_t["bound"] ** (n2 - r2))
                        )
                        if is_sharp:
                            bi = (p12 * (min_e["bound"] ** (r3 - 1)) * (mout_e["bound"] ** (n3 - r3))) if r3 >= 1 else Fraction(0, 1)
                            bo = (half_n * p12 * (min_e["bound"] ** r3) * (mout_e["bound"] ** (n3 - 1 - r3))) if r3 + 1 <= n3 else Fraction(0, 1)
                            val = max(bi, bo)
                        else:
                            val = p12 * (min_e["bound"] ** r3) * (mout_e["bound"] ** (n3 - r3))
                        if val > worst:
                            worst = val
            if worst <= 0:
                continue
            lg = math.log(worst.numerator) - math.log(worst.denominator)
            if lg < target_log - 1e-4:
                cert = {
                    "s_t": s_t, "W_cut": w_cut,
                    "minC": min_c, "moutC": mout_c,
                    "minT": min_t, "moutT": mout_t,
                    "minE": min_e, "moutE": mout_e,
                    "endCert": {"kLo": k_lo, "kHi": k_hi, "bound": end_b},
                    "isSharp": is_sharp,
                }
                lag_b = rat_ceil_sig(worst, sig=7)
                if not _check_tail_le_lagrange_cert_q(n, k, r, w_lo, w_hi, rho_hi, lag_b, cert):
                    continue
                x_u = lag_b * (lam_hi ** n)
                u_cert = synthesize_rat_log_cert_1(x_u, b_lower)
                if u_cert is not None:
                    return {"lamHi": lam_hi, "lagBound": lag_b, "cert": cert, "uCert": u_cert}
        return None

    # 1. Try Dmax
    e_idx = n - k
    if e_idx < len(subset_dmax):
        row = try_dcap(subset_dmax[e_idx])
        if row is not None:
            return {"kind": "tailLeLagrangeDmax", "M": m_grid, "row": row}
    # 2. Try PDD
    gp = ew._smallest_valid_gp(k, n_q, facs, b0)
    if gp >= 2:
        row = try_dcap(gp - 1)
        if row is not None:
            pdd = ew.synthesize_fast_pdd_log_cert(k, n_q, facs, gp, b0)
            if pdd is not None:
                return {"kind": "tailLeLagrangePdd", "M": m_grid, "Gp": gp, "pdd": pdd, "row": row}
    return None


_QUARTIC_TANGENTS_AB: List[Tuple[Fraction, Fraction]] = [
    (Fraction(s[2], s[3]), Fraction(s[4], s[5])) for s in e0.QUARTIC_TANGENT_SPECS
]
_QUARTIC_TANGENTS_F: List[Tuple[float, float]] = [(float(a), float(b)) for a, b in _QUARTIC_TANGENTS_AB]


def _quad_max_f(alpha: float, b_slope: float, c_slope: float, lo: float, hi: float) -> float:
    best = max((alpha + b_slope * lo) * (1.0 - c_slope * lo), (alpha + b_slope * hi) * (1.0 - c_slope * hi))
    if c_slope > 0.0 and b_slope > 0.0:
        xs = (b_slope - alpha * c_slope) / (2.0 * b_slope * c_slope)
        if lo < xs < hi:
            v_c = (alpha + b_slope * xs) * (1.0 - c_slope * xs)
            if v_c > best:
                best = v_c
    return best


def _t3w_boost_f(
    n: int, k: int, allow_ed: bool, w_hi_f: float, x_max_f: float, fv: float,
    cuts: Sequence[float] = (0.01, 0.05, 0.2, 0.4),
) -> bool:
    if k < 2 or k > n or w_hi_f < 0.5 or fv < 0.0:
        return False
    g = 1.0 / (n + 1)
    gap = 1.0 / (k + 1) - g
    one_m = 1.0 - 0.5 / w_hi_f
    if x_max_f >= 0.5:
        a_ok = (fv * one_m <= 2.0 * gap * gap)
        if not a_ok and allow_ed and 2 * k * g < 1.0:
            rhs = (1.0 - 2 * k * g) ** 2
            w_rem = max(0.0, w_hi_f - 0.5)
            for a, b in _QUARTIC_TANGENTS_F:
                if fv * one_m * (2.0 + (k - 1) * a + b * w_rem) <= rhs:
                    a_ok = True
                    break
        if not a_ok:
            return False
    hi = min(x_max_f, w_hi_f - 0.5)
    if hi < 0.0:
        return True
    c_slope = 1.0 / w_hi_f
    rhs_pt = 4.0 * gap * gap
    rhs_ed = (1.0 - 2 * k * g) ** 2 if (allow_ed and 2 * k * g < 1.0) else -1.0
    cur = 0.0
    for c in cuts:
        if c <= cur:
            continue
        seg_hi = hi if hi <= c else c
        seg_ok = False
        for a, b in _QUARTIC_TANGENTS_F:
            if fv * _quad_max_f(a, b, c_slope, cur, seg_hi) <= rhs_pt:
                seg_ok = True
                break
        if not seg_ok and rhs_ed > 0.0:
            for a, b in _QUARTIC_TANGENTS_F:
                if fv * _quad_max_f(k * a, b, c_slope, cur, seg_hi) <= rhs_ed:
                    seg_ok = True
                    break
        if not seg_ok:
            return False
        if hi <= c:
            return True
        cur = c
    for a, b in _QUARTIC_TANGENTS_F:
        if fv * _quad_max_f(a, b, c_slope, cur, hi) <= rhs_pt:
            return True
    if rhs_ed > 0.0:
        for a, b in _QUARTIC_TANGENTS_F:
            if fv * _quad_max_f(k * a, b, c_slope, cur, hi) <= rhs_ed:
                return True
    return False


def _check_t3w_boost_branch_a_py(n: int, k: int, allow_edmonds: bool, w_hi: Fraction, fj: Fraction) -> bool:
    if not (2 <= k <= n and Fraction(1, 2) <= w_hi and fj >= 0):
        return False
    g = Fraction(1, n + 1)
    gap = Fraction(1, k + 1) - g
    one_m = Fraction(1, 1) - Fraction(1, 2) / w_hi
    if fj * one_m <= 2 * gap * gap:
        return True
    if allow_edmonds and 2 * k * g < 1:
        rhs = (1 - 2 * k * g) ** 2
        w_rem = max(Fraction(0, 1), w_hi - Fraction(1, 2))
        for a, b in _QUARTIC_TANGENTS_AB:
            if fj * one_m * (2 + (k - 1) * a + b * w_rem) <= rhs:
                return True
    return False


def _quad_max_on_q_py(alpha: Fraction, b_slope: Fraction, rho: Fraction, c_slope: Fraction, lo: Fraction, hi: Fraction) -> Fraction:
    v_lo = (alpha + b_slope * lo) * (rho - c_slope * lo)
    v_hi = (alpha + b_slope * hi) * (rho - c_slope * hi)
    if c_slope <= 0 or b_slope <= 0:
        return max(v_lo, v_hi)
    x_star = (b_slope * rho - alpha * c_slope) / (2 * b_slope * c_slope)
    if lo < x_star < hi:
        v_c = (alpha + b_slope * x_star) * (rho - c_slope * x_star)
        return max(v_lo, v_hi, v_c)
    return max(v_lo, v_hi)


def _check_t3w_boost_branch_b_seg_py(
    n: int, k: int, allow_edmonds: bool, w_hi: Fraction, fj: Fraction, lo: Fraction, hi: Fraction
) -> bool:
    if hi < lo:
        return True
    g = Fraction(1, n + 1)
    gap = Fraction(1, k + 1) - g
    c_slope = Fraction(1, 1) / w_hi
    rhs_pt = 4 * gap * gap
    for a, b in _QUARTIC_TANGENTS_AB:
        if fj * _quad_max_on_q_py(a, b, Fraction(1, 1), c_slope, lo, hi) <= rhs_pt:
            return True
    if allow_edmonds and 2 * k * g < 1:
        rhs_ed = (1 - 2 * k * g) ** 2
        for a, b in _QUARTIC_TANGENTS_AB:
            if fj * _quad_max_on_q_py(k * a, b, Fraction(1, 1), c_slope, lo, hi) <= rhs_ed:
                return True
    return False


def _check_t3w_boost_branch_b_py(
    n: int, k: int, allow_edmonds: bool, w_hi: Fraction, x_max: Fraction, fj: Fraction, cuts: Sequence[Fraction]
) -> bool:
    if not (2 <= k <= n and Fraction(1, 2) <= w_hi and fj >= 0):
        return False
    hi = min(x_max, w_hi - Fraction(1, 2))
    if hi < 0:
        return True
    cur = Fraction(0, 1)
    for c in cuts:
        if c <= cur:
            continue
        if hi <= c:
            return _check_t3w_boost_branch_b_seg_py(n, k, allow_edmonds, w_hi, fj, cur, hi)
        if not _check_t3w_boost_branch_b_seg_py(n, k, allow_edmonds, w_hi, fj, cur, c):
            return False
        cur = c
    return _check_t3w_boost_branch_b_seg_py(n, k, allow_edmonds, w_hi, fj, cur, hi)


def check_t3w_boost_q(n: int, k: int, allow_edmonds: bool, w_hi: Fraction, fj: Fraction, cuts: Sequence[Fraction]) -> bool:
    lib = _N2_FAST_LIB
    if lib is not None and _fits_i64(w_hi) and _fits_i64(fj) and all(_fits_i64(c) for c in cuts):
        nc = len(cuts)
        c_i64 = ctypes.c_int64
        cn = (c_i64 * nc)(*[c.numerator for c in cuts]) if nc else None
        cd = (c_i64 * nc)(*[c.denominator for c in cuts]) if nc else None
        res = lib.n2_check_t3w_boost(
            n, k, 1 if allow_edmonds else 0,
            w_hi.numerator, w_hi.denominator, fj.numerator, fj.denominator,
            cn, cd, nc,
        )
        if res >= 0:
            return res == 1
    return (
        _check_t3w_boost_branch_a_py(n, k, allow_edmonds, w_hi, fj)
        and _check_t3w_boost_branch_b_py(n, k, allow_edmonds, w_hi, w_hi - Fraction(1, 2), fj, cuts)
    )


def check_rho_t3w_boost_eta_q(
    n: int, k: int, j: int, m_th2: int, d_cap: int, allow_edmonds: bool,
    w_hi: Fraction, fj: Fraction, eta_sq: Fraction, cuts: Sequence[Fraction],
) -> bool:
    if not (1 <= j and 2 <= k <= n and 1 <= d_cap and m_th2 > 0 and Fraction(1, 2) <= w_hi and fj >= 0):
        return False
    th2 = e0.th2_quartic_w(m_th2, j, w_hi, fj, eta_sq)
    if th2 < 0:
        return False
    x_max = (d_cap * d_cap) * th2 * w_hi
    lib = _N2_FAST_LIB
    if lib is not None and _fits_i64(w_hi) and _fits_i64(x_max) and _fits_i64(fj) and all(_fits_i64(c) for c in cuts):
        nc = len(cuts)
        c_i64 = ctypes.c_int64
        cn = (c_i64 * nc)(*[c.numerator for c in cuts]) if nc else None
        cd = (c_i64 * nc)(*[c.denominator for c in cuts]) if nc else None
        res = lib.n2_check_rho_t3w_boost_xmax(
            n, k, 1 if allow_edmonds else 0,
            w_hi.numerator, w_hi.denominator, x_max.numerator, x_max.denominator,
            fj.numerator, fj.denominator, cn, cd, nc,
        )
        if res >= 0:
            return res == 1
    a_ok = (x_max < Fraction(1, 2)) or _check_t3w_boost_branch_a_py(n, k, allow_edmonds, w_hi, fj)
    return a_ok and _check_t3w_boost_branch_b_py(n, k, allow_edmonds, w_hi, x_max, fj, cuts)


BOOST_CUT_CANDIDATES: List[List[Fraction]] = [
    [],
    [Fraction(1, 5)],
    [Fraction(1, 20), Fraction(1, 5)],
    [Fraction(1, 100), Fraction(1, 20), Fraction(1, 5), Fraction(2, 5)],
]


def synthesize_stage2_witness_boost(
    mode: str, n: int, k: int, r: int, m: int, j: int, d_cell: int, s_max: int,
    p_prev_nat: int, w_lo: Fraction, w_hi: Fraction, fj: Fraction,
    b0: Fraction, b_lower: Fraction, n_q: int, facs: Sequence[Tuple[int, int]],
    subset_dmax: Sequence[int],
    s2_cache: Optional[Dict[Any, Any]] = None,
) -> Optional[Dict[str, Any]]:
    """Synthesize a `QuarticStage2WitnessBoost` witness (`.t3wBoost`, `.rhoT3wBoostDmax`, `.rhoT3wBoostPdd`, or `.ign`)."""
    allow_ed = s_max < j
    b0_ceil = Fraction(int(math.ceil(float(b0) * 10)), 10)
    if s2_cache is not None:
        dmax_ind_k = ("s2b_dmax", mode, n, k, j, allow_ed, w_lo, w_hi, fj)
        if dmax_ind_k in s2_cache:
            return s2_cache[dmax_ind_k]
        pdd_ind_k = ("s2b_pdd", mode, n, k, j, allow_ed, w_lo, w_hi, fj, b0_ceil)
        if pdd_ind_k in s2_cache:
            return s2_cache[pdd_ind_k]
        full_k = ("s2b_full", mode, n, k, r, m, j, allow_ed, d_cell, p_prev_nat, w_lo, w_hi, fj, b0, b_lower)
        if full_k in s2_cache:
            return s2_cache[full_k]
    # 1. Unconditional `t3wBoost` (zero PDD, zero dMax, zero Lagrange!)
    for cuts in BOOST_CUT_CANDIDATES:
        if check_t3w_boost_q(n, k, allow_ed, w_hi, fj, cuts):
            res = {"kind": "t3wBoost", "cuts": list(cuts)}
            if s2_cache is not None:
                s2_cache[dmax_ind_k] = res
            return res
    eta_sq = ew.eta_for_mode(mode, j)
    w_hi_f = float(w_hi)
    fj_f = float(fj)
    eta_sq_f = float(eta_sq)
    qpc_f = ps.q_prod_cap_w_quartic_f(256, w_hi_f, j)
    th2_f = qpc_f * ((fj_f / j) ** j) / eta_sq_f
    e_idx = n - k
    # 2. `rhoT3wBoostDmax` (pre-screened in float so exact Fraction only runs when promising!)
    if e_idx < len(subset_dmax):
        d_max = subset_dmax[e_idx]
        x_max_dm_f = (d_max * d_max) * th2_f * w_hi_f * 0.995
        if _t3w_boost_f(n, k, allow_ed, w_hi_f, x_max_dm_f, fj_f * 0.999, cuts=(0.05, 0.2)):
            for cuts in BOOST_CUT_CANDIDATES[:3]:
                for m_th2 in (16, 64, 256):
                    if check_rho_t3w_boost_eta_q(n, k, j, m_th2, d_max, allow_ed, w_hi, fj, eta_sq, cuts):
                        res = {"kind": "rhoT3wBoostDmax", "M": m_th2, "cuts": list(cuts)}
                        if s2_cache is not None:
                            s2_cache[dmax_ind_k] = res
                        return res
    # 3. `rhoT3wBoostPdd` (pre-screened in float)
    gp = ew._smallest_valid_gp(k, n_q, facs, b0)
    if gp >= 2:
        x_max_gp_f = ((gp - 1) * (gp - 1)) * th2_f * w_hi_f * 0.995
        if _t3w_boost_f(n, k, allow_ed, w_hi_f, x_max_gp_f, fj_f * 0.999, cuts=(0.05, 0.2)):
            for cuts in BOOST_CUT_CANDIDATES[:3]:
                for m_th2 in (16, 64, 256):
                    if check_rho_t3w_boost_eta_q(n, k, j, m_th2, gp - 1, allow_ed, w_hi, fj, eta_sq, cuts):
                        pdd_c = None
                        valid_at_ceil = False
                        if ew._smallest_valid_gp(k, n_q, facs, b0_ceil) == gp:
                            pdd_c = ew.synthesize_fast_pdd_log_cert(k, n_q, facs, gp, b0_ceil)
                            if pdd_c is not None:
                                valid_at_ceil = True
                        if pdd_c is None:
                            pdd_c = ew.synthesize_fast_pdd_log_cert(k, n_q, facs, gp, b0)
                        if pdd_c is not None:
                            res = {"kind": "rhoT3wBoostPdd", "M": m_th2, "cuts": list(cuts), "Gp": gp, "pdd": pdd_c}
                            if s2_cache is not None:
                                s2_cache[full_k] = res
                                if valid_at_ceil:
                                    s2_cache[pdd_ind_k] = res
                            return res
    # 4. Existing `.ign` witnesses (wrapped as `.ign`)
    w_ign = ew.synthesize_stage2_witness(
        mode, n, k, r, m, j, d_cell, p_prev_nat, w_lo, w_hi, fj, b0, b_lower, n_q, facs,
        allow_pdd_ladder=True, dmax_override=subset_dmax,
    )
    if w_ign is not None:
        res = {"kind": "ign", "inner": w_ign}
        if s2_cache is not None:
            s2_cache[full_k] = res
            if w_ign["kind"] in ("wComplDmax", "rhoT3wDmax"):
                s2_cache[dmax_ind_k] = res
            elif w_ign["kind"] in ("wComplPdd", "rhoT3wPdd") and ew._fast_check_pdd_log_cert_q(
                k, n_q, facs, w_ign["Gp"], b0_ceil, *w_ign["pdd"]
            ):
                s2_cache[pdd_ind_k] = res
        return res
    if s2_cache is not None:
        s2_cache[full_k] = None
    return None


def synthesize_stage2_witness_n2(
    mode: str, n: int, k: int, r: int, m: int, j: int, d_cell: int, s_max: int,
    p_prev_nat: int, w_lo: Fraction, w_hi: Fraction, fj: Fraction,
    b0: Fraction, b_lower: Fraction, n_q: int, facs: Sequence[Tuple[int, int]],
    tail_le_ctx: Optional[Tuple[int, Fraction]], ge_list: Sequence[Tuple[int, Fraction]],
    subset_dmax: Sequence[int], allow_rho_t3w: bool = True,
    s2_cache: Optional[Dict[Any, Any]] = None,
) -> Optional[Dict[str, Any]]:
    """Try Theorem S2-A (`tailGe`), `.ign` mechanisms (filtering `rhoT3w*` if `not allow_rho_t3w`), then Theorem S2-B (`tailLeLagrange`)."""
    ge_t = tuple(ge_list)
    b0_ceil = Fraction(int(math.ceil(float(b0) * 10)), 10)
    lam_key = rat_ceil_sig(Fraction(d_cell * (HKZ3_SCALE ** m), p_prev_nat), sig=7) if p_prev_nat > 0 else None
    if s2_cache is not None:
        dmax_ind_k = ("s2_dmax", mode, n, k, j, w_lo, w_hi, fj, tail_le_ctx, ge_t, allow_rho_t3w)
        if dmax_ind_k in s2_cache:
            return s2_cache[dmax_ind_k]
        pdd_ind_k = ("s2_pdd", mode, n, k, j, w_lo, w_hi, fj, b0_ceil, tail_le_ctx, ge_t, allow_rho_t3w)
        if pdd_ind_k in s2_cache:
            return s2_cache[pdd_ind_k]
        full_k = ("s2_full", mode, n, k, r, m, j, d_cell, p_prev_nat, w_lo, w_hi, fj, b0, b_lower, tail_le_ctx, ge_t, allow_rho_t3w)
        if full_k in s2_cache:
            return s2_cache[full_k]

    def _ret(res: Optional[Dict[str, Any]]) -> Optional[Dict[str, Any]]:
        if s2_cache is not None:
            s2_cache[full_k] = res
            if res is not None:
                rk = res["kind"]
                if rk == "tailGeDmax" or (
                    rk == "ign" and res["inner"]["kind"] in ("wComplDmax", "rhoT3wDmax")
                ):
                    s2_cache[dmax_ind_k] = res
                elif rk == "tailGePdd" and ew._fast_check_pdd_log_cert_q(
                    k, n_q, facs, res["Gp"], b0_ceil, *res["pdd"]
                ):
                    s2_cache[pdd_ind_k] = res
                elif rk == "ign" and res["inner"]["kind"] in ("wComplPdd", "rhoT3wPdd") and ew._fast_check_pdd_log_cert_q(
                    k, n_q, facs, res["inner"]["Gp"], b0_ceil, *res["inner"]["pdd"]
                ):
                    s2_cache[pdd_ind_k] = res
        return res

    eta_sq = ew.eta_for_mode(mode, j)
    # 1. Fast Theorem S2-A (`tailGe`) first when active (zero Lagrange overhead!)
    w_tg = synthesize_stage2_tail_ge(n, k, j, n_q, facs, w_hi, fj, eta_sq, b0, ge_list, subset_dmax)
    if w_tg is not None:
        return _ret(w_tg)
    # 2. Existing `.ign` mechanisms
    if allow_rho_t3w:
        w_ign = ew.synthesize_stage2_witness(
            mode, n, k, r, m, j, d_cell, p_prev_nat, w_lo, w_hi, fj, b0, b_lower, n_q, facs,
            allow_pdd_ladder=True, dmax_override=subset_dmax,
        )
        if w_ign is not None:
            return _ret({"kind": "ign", "inner": w_ign})
    else:
        # When `effFj > Fj`, `checkQuarticLevelAdvanceN2` forbids `rhoT3wDmax`/`rhoT3wPdd`;
        # try `wComplDmax`, `wComplPdd`, `dmax`, `pdd`, `pddLadder` (all use true `Fj`!).
        w_ign = ew.synthesize_stage2_witness(
            mode, n, k, r, m, j, d_cell, p_prev_nat, w_lo, w_hi, fj, b0, b_lower, n_q, facs,
            allow_pdd_ladder=True, dmax_override=subset_dmax,
        )
        if w_ign is not None and w_ign["kind"] not in ("rhoT3wDmax", "rhoT3wPdd"):
            return _ret({"kind": "ign", "inner": w_ign})
        # Only enter manual fallback if `ew.synthesize_stage2_witness` picked forbidden `rhoT3w*`
        # OR returned None specifically because `check_t3w_fj_closed_q(n, k, fj)` was True!
        if (w_ign is not None and w_ign["kind"] in ("rhoT3wDmax", "rhoT3wPdd")) or (
            w_ign is None and ew.check_t3w_fj_closed_q(n, k, fj)
        ):
            e_idx = n - k
            if e_idx < len(subset_dmax):
                d_max = subset_dmax[e_idx]
                for m_th2 in (16, 64, 256):
                    if ew.check_stage2_wcompl_eta_q(n, k, j, m_th2, d_max, w_lo, w_hi, fj, eta_sq):
                        return _ret({"kind": "ign", "inner": {"kind": "wComplDmax", "M": m_th2}})
            gp = ew._smallest_valid_gp(k, n_q, facs, b0)
            if gp >= 2:
                for m_th2 in (16, 64, 256):
                    if ew.check_stage2_wcompl_eta_q(n, k, j, m_th2, gp - 1, w_lo, w_hi, fj, eta_sq):
                        pdd_c = ew.synthesize_fast_pdd_log_cert(k, n_q, facs, gp, b0)
                        if pdd_c is not None:
                            return _ret({"kind": "ign", "inner": {"kind": "wComplPdd", "M": m_th2, "Gp": gp, "pdd": pdd_c}})
            if p_prev_nat > 0:
                lam_hi = lam_key if lam_key is not None else rat_ceil_sig(Fraction(d_cell * (HKZ3_SCALE ** m), p_prev_nat), sig=7)
                if e_idx < len(subset_dmax):
                    for m_th2 in (16, 64, 256):
                        row_dm = ew.synthesize_stage2_dmax_eta_row(
                            n, k, r, j, subset_dmax[e_idx], w_lo, w_hi, fj, eta_sq, lam_hi, b_lower, m_th2,
                        )
                        if row_dm is not None:
                            return _ret({"kind": "ign", "inner": {"kind": "dmax", "M": m_th2, "row": row_dm}})
                if gp >= 2:
                    for m_th2 in (16, 64, 256):
                        row_pd = ew.synthesize_stage2_dmax_eta_row(
                            n, k, r, j, gp - 1, w_lo, w_hi, fj, eta_sq, lam_hi, b_lower, m_th2,
                        )
                        if row_pd is not None:
                            pdd_c = ew.synthesize_fast_pdd_log_cert(k, n_q, facs, gp, b0)
                            if pdd_c is not None:
                                return _ret({"kind": "ign", "inner": {"kind": "pdd", "M": m_th2, "Gp": gp, "pdd": pdd_c, "row": row_pd}})
    # 3. Theorem S2-B (`tailLeLagrange`) when `tail_le_ctx` is active
    if tail_le_ctx is not None and p_prev_nat > 0:
        lam_hi = lam_key if lam_key is not None else rat_ceil_sig(Fraction(d_cell * (HKZ3_SCALE ** m), p_prev_nat), sig=7)
        w_tl = synthesize_stage2_tail_le_lagrange(
            n, k, r, j, n_q, facs, w_lo, w_hi, fj, eta_sq, lam_hi, b0, b_lower, tail_le_ctx, subset_dmax
        )
        if w_tl is not None:
            return _ret(w_tl)
    return _ret(None)


# ==============================================================================
# 4. Per-Interval Wave N2 Solver (Multi-Step Aniso + Stage-2 Closure)
# ==============================================================================


def _wrap_ign_cell_to_n2(cell_ign: Dict[str, Any]) -> Dict[str, Any]:
    """Wrap every Stage-2 witness inside a `QuarticCellChainIgnitionCert` as `.ign`."""
    def wrap_steps(sts: Sequence[Dict[str, Any]]) -> List[Dict[str, Any]]:
        out_s: List[Dict[str, Any]] = []
        for st in sts:
            advs = [
                {
                    "jIdx": adv["jIdx"],
                    "rppIdx": adv["rppIdx"],
                    "s2Certs": [(kk, {"kind": "ign", "inner": w}) for kk, w in adv["s2Certs"]],
                }
                for adv in st["advances"]
            ]
            out_s.append({"next": st["next"], "advances": advs})
        return out_s

    return {
        "mode": cell_ign["mode"],
        "r": cell_ign["r"],
        "a": cell_ign["a"],
        "dCell": cell_ign["dCell"],
        "sMax": cell_ign["sMax"],
        "hwIdx": cell_ign["hwIdx"],
        "initStage": cell_ign["initStage"],
        "rounds": [{"B_mid": rd["B_mid"], "steps": wrap_steps(rd["steps"])} for rd in cell_ign["rounds"]],
        "steps": wrap_steps(cell_ign["steps"]),
    }


def _float_ign_round_closes(
    mode: str, n: int, r: int, s_max: int, d_cell: int, h_val: Fraction,
    w_lo: Fraction, w_hi: Fraction, f0_f: Sequence[float], fcap_f: Sequence[float],
    bp_f: float, b_lo_f: float, n_q: int, pdd_losses: Dict[int, float],
    dmax_tab: Sequence[int], pad_m: float = 0.04, use_pl: bool = False,
) -> Tuple[bool, float]:
    m = n - 1 - r
    use_vor = (mode == "vor2D")
    log_d, log_h = math.log(d_cell), e0.frac_log(h_val)
    log_nq_f = math.log(n_q)
    w_lo_f, w_hi_f = float(w_lo), float(w_hi)
    f_cur = list(f0_f)
    lp = ps.eval_pooling_log_plast(f_cur, use_vor)
    b_cur = 0.5 * n * (log_d - log_h - lp)
    ll_cur = log_d - lp
    b_pdd = min(b_cur, bp_f)
    if b_cur <= b_lo_f:
        return True, b_cur
    for _ in range(16):
        f_nxt = list(f_cur)
        moved = False
        for j in range(1, m + 1):
            if f_cur[j - 1] >= fcap_f[j - 1] - 1e-12:
                continue
            eta_sq_f = float(ew.eta_for_mode(mode, j))
            k_max = (n - j - 1) if (s_max < j) else (n - j)

            def ok_f(fv: float) -> bool:
                for kk in range(2, k_max + 1):
                    if not ew._fast_s2_check_jk_float(
                        n, j, kk, w_lo_f, w_hi_f, fv, eta_sq_f, b_pdd, b_lo_f,
                        log_nq_f, pdd_losses, dmax_tab, r, ll_cur, margin_pad=pad_m,
                        allow_pdd_ladder=use_pl,
                    ):
                        return False
                return True

            if ok_f(fcap_f[j - 1]):
                f_nxt[j - 1] = fcap_f[j - 1]
                moved = True
            else:
                lo_f, hi_f = f_cur[j - 1], fcap_f[j - 1]
                best_f = lo_f
                for _ in range(9):
                    mid_f = math.sqrt(lo_f * hi_f) if lo_f > 0.0 else 0.5 * (lo_f + hi_f)
                    if ok_f(mid_f):
                        best_f, lo_f = mid_f, mid_f
                    else:
                        hi_f = mid_f
                if best_f > f_cur[j - 1] * 1.003:
                    f_nxt[j - 1] = best_f
                    moved = True
        if not moved:
            break
        prev_b = b_cur
        f_cur = f_nxt
        lp = ps.eval_pooling_log_plast(f_cur, use_vor)
        b_cur = 0.5 * n * (log_d - log_h - lp)
        ll_cur = min(ll_cur, log_d - lp)
        b_pdd = min(b_pdd, b_cur)
        if b_cur <= b_lo_f:
            return True, b_cur
        if prev_b - b_cur < 0.02:
            break
    return b_cur <= b_lo_f, b_cur


def _synthesize_ign_adaptive_micro(
    mode: str, n: int, r: int, s_max: int, d_cell: int, h_val: Fraction, x_q: Fraction,
    w_lo: Fraction, w_hi: Fraction, init_st: Dict[str, Any], fcap_q: List[Fraction],
    rpp_idx_by_j: Dict[int, int], bp_start_q: Fraction, b_scen: Fraction, b_round: Fraction,
    n_q: int, facs: Sequence[Tuple[int, int]], pdd_losses: Dict[int, float],
    dmax_tab: Sequence[int], max_rounds: int = 14,
) -> Optional[Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]]:
    """Adaptive exact-verified `.ign` stepper supporting sub-1-nat ignition steps (`min_drop = 0.25`)
    with automatic upward backoff when exact rational synthesis lags float by 0.1–0.5 nats."""
    f0_f = [float(v) for v in init_st["row"]["Fs"]]
    fcap_f = [float(v) for v in fcap_q]
    bp_cur = bp_start_q
    rds_out: List[Dict[str, Any]] = []

    def try_exact_step(bp_in: Fraction, b_end_in: Fraction, b_lo_in: Fraction) -> Optional[List[Dict[str, Any]]]:
        _, ba0 = _float_ign_round_closes(
            mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, f0_f, fcap_f,
            float(bp_in), float(b_lo_in), n_q, pdd_losses, dmax_tab, pad_m=0.02, use_pl=False,
        )
        pl_order = (False, True) if (ba0 <= float(b_end_in) + 0.05) else (True,)
        for pl_try in pl_order:
            st = ew.synthesize_round_steps_rational(
                mode, n, r, d_cell, s_max, x_q, w_lo, w_hi, init_st, fcap_q, rpp_idx_by_j,
                bp_in, b_end_in, b_lo_in, n_q, facs, pdd_losses,
                allow_pdd_ladder=pl_try, dmax_override=dmax_tab,
            )
            if st is not None:
                return st
        return None

    for _rd in range(max_rounds + 1):
        # 1. Direct close check
        if _float_ign_round_closes(
            mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, f0_f, fcap_f,
            float(bp_cur), float(b_round), n_q, pdd_losses, dmax_tab, pad_m=0.01, use_pl=True,
        )[0]:
            st_fin = try_exact_step(bp_cur, b_scen, b_round)
            if st_fin is not None:
                return rds_out, st_fin
        if len(rds_out) >= max_rounds:
            return None
        # 2. Float binary search with `use_pl=True` (takes the full ignition drop!)
        lo_s = float(b_round)
        hi_s = float(bp_cur) - 0.25
        if hi_s <= lo_s:
            return None
        if not _float_ign_round_closes(
            mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, f0_f, fcap_f,
            float(bp_cur), hi_s, n_q, pdd_losses, dmax_tab, pad_m=0.04, use_pl=True,
        )[0]:
            return None
        best_s = hi_s
        hi_search = hi_s
        for _ in range(7):
            mid_s = 0.5 * (lo_s + hi_search)
            if _float_ign_round_closes(
                mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, f0_f, fcap_f,
                float(bp_cur), mid_s, n_q, pdd_losses, dmax_tab, pad_m=0.04, use_pl=True,
            )[0]:
                best_s = mid_s
                hi_search = mid_s
            else:
                lo_s = mid_s
        raw_cands = [
            Fraction(int(math.ceil((best_s + 0.25) * 4)), 4),
            Fraction(int(math.ceil((best_s + 0.75) * 4)), 4),
            Fraction(int(math.ceil((best_s + 1.50) * 4)), 4),
            Fraction(int(math.ceil(0.5 * (float(bp_cur) + best_s) * 4)), 4),
            bp_cur - Fraction(1, 2),
            bp_cur - Fraction(1, 4),
        ]
        cand_mids: List[Fraction] = []
        for bm in raw_cands:
            if b_round < bm < bp_cur and bm not in cand_mids:
                cand_mids.append(bm)
        stepped = False
        for bm in cand_mids:
            st_m = try_exact_step(bp_cur, bm - Fraction(1, 100), bm)
            if st_m is not None:
                rds_out.append({"B_mid": bm, "steps": st_m})
                bp_cur = bm
                stepped = True
                break
        if not stepped:
            return None
    return None


def _check_rpp_n2_wf_cell_fj_q(j: int, fj: Fraction, prev_fs: Sequence[Fraction], wf: Dict[str, Any]) -> bool:
    k = wf["kind"]
    if k == "iso":
        return True
    c = wf["cell"]
    c1 = 4 * c["r1"] * c["r1"]
    if fj < c1:
        return False
    if k == "aniso1":
        return _lift_aniso1_ge(j, c1, c["alphaSq"], prev_fs, fj)
    return _lift_aniso2_ge(j, c1, c["alphaSq"], prev_fs, fj)


def _check_rpp_n2_rank2_fj_q(j: int, fj: Fraction, prev_fs: Sequence[Fraction], entries: Sequence[Dict[str, Any]]) -> bool:
    for ent in entries:
        for c in list(ent["cellsA"]) + list(ent["cellsB"]):
            c1 = 4 * c["r1"] * c["r1"]
            ok = _lift_aniso1_ge(j, c1, c["alphaSq"], prev_fs, fj) if c["lam"] == 1 else _lift_aniso2_ge(j, c1, c["alphaSq"], prev_fs, fj)
            if not ok:
                return False
    return True


def _check_rpp_n2_entry_fj_bound_q(ent: Dict[str, Any], fj: Fraction, prev_fs: Sequence[Fraction]) -> bool:
    """Exact Python mirror of `QuarticRppN2Entry.checkFjBound` in `QuarticN2Kernel.lean`."""
    r_rad = ent["r_rad"]
    if fj < 0 or fj > 4 * r_rad * r_rad:
        return False
    kind = ent["kind"]
    if kind == "ign":
        return True
    j = ent["j"]
    s_max = ent["sMax"]
    if kind == "aniso":
        if ent["sjm2Cells"] is not None and 3 <= j and j - 2 <= s_max:
            ca, cb = ent["sjm2Cells"]
            for c in list(ca) + list(cb):
                c1 = 4 * c["r1"] * c["r1"]
                if fj < c1 or not _lift_aniso2_ge(j, c1, c["alphaSq"], prev_fs, fj):
                    return False
        if ent["sjm1Cell"] is not None and 2 <= j and j - 1 <= s_max:
            c = ent["sjm1Cell"]
            c1 = 4 * c["r1"] * c["r1"]
            if fj < c1 or not _lift_aniso2_ge(j, c1, c["alphaSq"], prev_fs, fj):
                return False
        return True
    # kind == "anisoFull"
    if not _check_rpp_n2_rank2_fj_q(j, fj, prev_fs, ent["s0Rank2"]):
        return False
    for (_, _), _, r2_list in ent["coloopRows"]:
        if not _check_rpp_n2_rank2_fj_q(j, fj, prev_fs, r2_list):
            return False
    if ent.get("sjm2Row") is not None and 3 <= j and j - 2 <= s_max:
        (ca2, cb2), _, s2_r2 = ent["sjm2Row"]
        for wf in list(ca2) + list(cb2):
            if not _check_rpp_n2_wf_cell_fj_q(j, fj, prev_fs, wf):
                return False
        if not _check_rpp_n2_rank2_fj_q(j, fj, prev_fs, s2_r2):
            return False
    if ent.get("sjm1Row") is not None and 2 <= j and j - 1 <= s_max:
        ca1, cb1 = ent["sjm1Row"]
        for wf in list(ca1) + list(cb1):
            if not _check_rpp_n2_wf_cell_fj_q(j, fj, prev_fs, wf):
                return False
    return True


def solve_interval_n2(
    n: int, r_hi: int, active_cells: Sequence[Tuple[int, int, int]],
    w_lo: Fraction, w_hi: Fraction, b_prior: Optional[Fraction],
    b_scen: Fraction, b_round: Fraction, n_q: int, facs: Sequence[Tuple[int, int]],
    tail_le_ctx: Optional[Tuple[int, Fraction]], ge_list: Sequence[Tuple[int, Fraction]],
    subset_dmax: Sequence[int], calc_table: List[Dict[str, Any]],
    pdd_losses: Dict[int, float], use_aniso_n2: bool = True,
    shared_sub_cache: Optional[Dict[Any, Any]] = None,
    extended_budget: bool = False,
) -> Optional[Dict[str, Any]]:
    """Build a complete verified `WIntervalChainN2` for `[w_lo, w_hi]` under `(tail_le_ctx, ge_list)`.
    Uses fast `ew.synthesize_cell_chain` + greedy cell merging first, falling back to `.anisoFull` HKZ-3
    and N2 Stage-2 witnesses (`tailGe` / `tailLeLagrange`) ONLY on tight cells when `use_aniso_n2=True`!"""
    ranks = sorted({r for r, _, _ in active_cells} | {r_hi})
    hw_by_r = ew.compute_best_hw_all_ranks(n, ranks, w_lo, w_hi, calc_table, tail_le=tail_le_ctx)
    hw_table: List[Dict[str, Any]] = []
    hw_idx_by_r: Dict[int, int] = {}
    for r in ranks:
        ent = dict(hw_by_r[r])
        ent["r"] = r
        hw_idx_by_r[r] = len(hw_table)
        hw_table.append(ent)

    dedup = ew.pareto_dedup_cells(n, active_cells)
    ov_spec = (r_hi, n, (ew.max_odd_le(n)) ** r_hi, n - 1 - r_hi)

    # Shared rppTable (both `.ign` and `.aniso`/`.anisoFull`)
    rpp_table: List[Dict[str, Any]] = []
    ign_rpp_cache: Dict[Tuple[int, int], Tuple[Fraction, int]] = {}
    aniso_rpp_cache: Dict[Tuple[int, int, Optional[int], Tuple[Fraction, ...]], Tuple[Fraction, int]] = {}
    rpp_sub_cache: Dict[Any, Any] = shared_sub_cache if shared_sub_cache is not None else {}
    s_cut_head = ge_list[0][0] if ge_list else 0
    wf_cut_head = ge_list[0][1] if ge_list else Fraction(0, 1)

    def get_ign_rpp(j: int, s_max: int) -> Tuple[Fraction, int]:
        s_cap = min(j - 1, s_max)
        key = (j, s_cap)
        if key not in ign_rpp_cache:
            r_den = 100000 if (w_lo >= Fraction(1, 2) and w_hi <= Fraction(5, 1) and j <= 3) else 10000
            sc_key = ("ign_b", j, s_cap, w_lo, w_hi, s_cut_head, wf_cut_head, r_den)
            if sc_key in rpp_sub_cache:
                r_rad, rows = rpp_sub_cache[sc_key]
            else:
                r_rad, rows = ew.synthesize_rpp_level_tang_bounded(n, j, s_cap, s_cut_head, w_lo, w_hi, wf_cut_head, r_den=r_den)
                rpp_sub_cache[sc_key] = (r_rad, rows)
            ent_smax = n if s_cap == j - 1 else s_cap
            idx = len(rpp_table)
            rpp_table.append({"kind": "ign", "j": j, "sMax": ent_smax, "r_rad": r_rad, "rows": rows, "_fj": 4 * r_rad * r_rad})
            ign_rpp_cache[key] = (r_rad, idx)
        return ign_rpp_cache[key]

    def get_rpp_entry(j: int, s_max: int, prev_fs: Tuple[Fraction, ...], k_t3w_req: Optional[int] = None) -> Tuple[Fraction, int]:
        pf_floor = tuple(rat_floor_sig(x, sig=2) for x in prev_fs[: j - 1])
        key = (j, s_max, k_t3w_req, pf_floor)
        if key in aniso_rpp_cache:
            return aniso_rpp_cache[key]
        fj, ent = synthesize_rpp_n2_entry(n, j, s_max, w_lo, w_hi, ge_list, pf_floor, k_t3w_req=k_t3w_req, sub_cache=rpp_sub_cache)
        ent["_fj"] = fj
        idx = len(rpp_table)
        rpp_table.append(ent)
        aniso_rpp_cache[key] = (fj, idx)
        return fj, idx

    max_j = n - 1 - min(ranks)
    rps_f = ps.compute_rpp_per_s(n, max_j, float(w_lo), float(w_hi), s_cut_max=s_cut_head, wf_cut=float(wf_cut_head), use_tang=True)

    def est_b_s1_ign(r: int, s_max: int, d_cell: int) -> float:
        m_rk = n - 1 - r
        fcap_f = [4.0 * (min(rps_f[j][: min(j - 1, s_max) + 1]) ** 2) for j in range(1, m_rk + 1)]
        lp = ps.eval_pooling_log_plast(fcap_f, True)
        return 0.5 * n * (math.log(d_cell) - e0.frac_log(hw_by_r[r]["H_val"]) - lp)

    def try_fast_ign_cell(r: int, s_max: int, d_cell: int, max_rounds: int = 14) -> Optional[Dict[str, Any]]:
        m = n - 1 - r
        hw_idx = hw_idx_by_r[r]
        h_val = hw_table[hw_idx]["H_val"]
        r_rad_by_j: Dict[int, Fraction] = {}
        rpp_idx_by_j: Dict[int, int] = {}
        for j in range(1, m + 1):
            rr, ridx = get_ign_rpp(j, s_max)
            r_rad_by_j[j] = rr
            rpp_idx_by_j[j] = ridx
        c_ign = ew.synthesize_cell_chain(
            n, r, s_max, d_cell, hw_idx, h_val, w_lo, w_hi,
            r_rad_by_j, rpp_idx_by_j, b_scen, b_round, n_q, facs, pdd_losses,
            max_rounds_allowed=(min(3, max_rounds) if not use_aniso_n2 else max_rounds),
            b_prior_opt=b_prior, dmax_override=subset_dmax,
        )
        if c_ign is not None:
            return _wrap_ign_cell_to_n2(c_ign)
        if not use_aniso_n2:
            return None
        # Fallback: adaptive exact-verified sub-1-nat micro-stepping
        if max_rounds <= 0:
            return None
        x_q = Fraction(4 * n * n * d_cell, 1) / h_val
        fcap_q = [4 * r_rad_by_j[j] * r_rad_by_j[j] for j in range(1, m + 1)]
        f0_q = [min(fcap_q[j - 1], ew.stage0_fj_q(n, j)) for j in range(1, m + 1)]
        for mode in ("hkz3", "vor2D"):
            top_st = ew.build_stage_row(mode, n, r, d_cell, x_q, fcap_q, b_cap=b_scen)
            if top_st is None or top_st["B_stage"] > b_scen:
                continue
            init_st = ew.build_stage_row(mode, n, r, d_cell, x_q, f0_q, b_cap=b_scen)
            if init_st is None:
                continue
            if init_st["B_stage"] <= b_scen:
                return _wrap_ign_cell_to_n2({
                    "mode": mode, "r": r, "a": n - s_max, "dCell": d_cell, "sMax": s_max,
                    "hwIdx": hw_idx, "initStage": init_st, "rounds": [], "steps": [],
                })
            bp_q = min(init_st["B_stage"], b_prior) if b_prior is not None else init_st["B_stage"]
            res_micro = _synthesize_ign_adaptive_micro(
                mode, n, r, s_max, d_cell, h_val, x_q, w_lo, w_hi, init_st, fcap_q, rpp_idx_by_j,
                bp_q, b_scen, b_round, n_q, facs, pdd_losses, subset_dmax, max_rounds=min(6, max_rounds),
            )
            if res_micro is not None:
                rds_out, st_fin = res_micro
                return _wrap_ign_cell_to_n2({
                    "mode": mode, "r": r, "a": n - s_max, "dCell": d_cell, "sMax": s_max,
                    "hwIdx": hw_idx, "initStage": init_st, "rounds": rds_out, "steps": st_fin,
                })
        return None

    def solve_cell_n2(r: int, a: int, d_cell: int, s_max: int, max_rounds: int = 14) -> Optional[Dict[str, Any]]:
        # 1. Fast `.ign` primary path via `ew.synthesize_cell_chain` (skip when `.ign` ceiling is already above `b_scen`!)
        if not (use_aniso_n2 and est_b_s1_ign(r, s_max, d_cell) > float(b_scen) + 0.05):
            c_fast = try_fast_ign_cell(r, s_max, d_cell, max_rounds=max_rounds)
            if c_fast is not None:
                return c_fast
        if not use_aniso_n2:
            # Boosted ignition fallback (`QuarticStage0Boost`: `Thm1_T3w` + Edmonds rank-1 sum, zero `.anisoFull`!)
            m_b = n - 1 - r
            hw_idx_b = hw_idx_by_r[r]
            h_val_b = hw_table[hw_idx_b]["H_val"]
            x_val_b = rat_ceil_sig(Fraction(4 * n * n * d_cell, 1) / h_val_b, sig=7)
            fs0_b = [ew.stage0_fj_q(n, j) for j in range(1, m_b + 1)]
            r_rad_b: Dict[int, Fraction] = {}
            rpp_idx_b: Dict[int, int] = {}
            for jj in range(1, m_b + 1):
                rr_b, ridx_b = get_ign_rpp(jj, s_max)
                r_rad_b[jj] = rr_b
                rpp_idx_b[jj] = ridx_b
            fcap_b = [4 * r_rad_b[jj] * r_rad_b[jj] for jj in range(1, m_b + 1)]
            fcap_b_f = [float(x) for x in fcap_b]
            fs0_b_f = [float(x) for x in fs0_b]
            w_lo_f = float(w_lo)
            w_hi_f = float(w_hi)
            log_nq_f = math.log(n_q)
            log_d_base = math.log(ew.BASE_LCM_D)
            log_scale_m = m_b * math.log(HKZ3_SCALE)
            log_d_cell = math.log(d_cell)
            log_h_b = e0.frac_log(h_val_b)
            qpc_by_j = [ps.q_prod_cap_w_quartic_f(256, w_hi_f, jj) for jj in range(1, m_b + 1)]

            def _screen_fj_boost_f(
                jj: int, k_max_b: int, allow_ed_b: bool, eta_sq_f: float, qpc_j: float,
                fv: float, b0_f: float, blow_f: float, ll_cur_f: float, gp_f_map: Dict[int, int],
                mpad: float = 0.10,
            ) -> bool:
                th2_f = qpc_j * ((fv / jj) ** jj) / eta_sq_f
                fv_pad = fv * 1.0005
                for k_sz in range(2, k_max_b + 1):
                    gap_k = 1.0 / (k_sz + 1) - 1.0 / (n + 1)
                    if 0.5 * fv <= gap_k * gap_k + 1e-15:
                        continue
                    if ew._fast_s2_check_jk_float(
                        n, jj, k_sz, w_lo_f, w_hi_f, fv, eta_sq_f, b0_f, blow_f,
                        log_nq_f, pdd_losses, subset_dmax, r, ll_cur_f,
                        margin_pad=mpad, allow_pdd_ladder=True,
                    ):
                        continue
                    if _t3w_boost_f(n, k_sz, allow_ed_b, w_hi_f, w_hi_f, fv_pad):
                        continue
                    e_idx = n - k_sz
                    d_eff = subset_dmax[e_idx] if e_idx < len(subset_dmax) else 0
                    gp_k = gp_f_map.get(k_sz)
                    if gp_k is None:
                        log_neff_k = log_nq_f + log_d_base - pdd_losses[k_sz]
                        lg = (b0_f + 0.03 - log_neff_k) / (k_sz - 1)
                        gp_k = 2 if b0_f <= log_neff_k else ((int(math.exp(lg)) + 1) if lg < 40.0 else 0)
                        gp_f_map[k_sz] = gp_k
                    if gp_k >= 2 and (d_eff == 0 or gp_k - 1 < d_eff):
                        d_eff = gp_k - 1
                    if d_eff >= 1 and _t3w_boost_f(
                        n, k_sz, allow_ed_b, w_hi_f, (d_eff * d_eff) * th2_f * w_hi_f * 1.001, fv_pad, cuts=(0.05, 0.2)
                    ):
                        continue
                    return False
                return True

            for mode_b in ("vor2D", "hkz3"):
                use_vor_b = mode_b == "vor2D"
                eta_by_j_f = [float(ew.eta_for_mode(mode_b, jj)) for jj in range(1, m_b + 1)]
                # 2ms pure-float feasibility gate before any exact rational synthesis!
                lp0_f = ps.eval_pooling_log_plast(fs0_b_f, use_vor_b)
                b0_init_f = 0.5 * n * (log_d_cell - log_h_b - lp0_f)
                b_cur_sim = min(float(b_prior), b0_init_f) if b_prior is not None else b0_init_f
                b_scen_f = float(b_scen)
                b_round_f = float(b_round)
                if b0_init_f > b_scen_f:
                    lp_top_f = ps.eval_pooling_log_plast(fcap_b_f, use_vor_b)
                    if 0.5 * n * (log_d_cell - log_h_b - lp_top_f) > b_scen_f + 0.15:
                        continue
                    boost_max_iters = 65 if extended_budget else 18
                    boost_sim_mpad = 0.005 if extended_budget else 0.05
                    boost_sim_bisect = 11 if extended_budget else 7

                    def _sim_one_pass(b_cur_p: float, b_low_p: float) -> float:
                        fs_sim = list(fs0_b_f)
                        for _si in range(boost_max_iters):
                            lp_s = ps.eval_pooling_log_plast(fs_sim, use_vor_b)
                            b_st_s = 0.5 * n * (log_d_cell - log_h_b - lp_s)
                            b0_s = min(b_cur_p, b_st_s)
                            ll_s = log_d_cell - lp_s
                            gp_map_s: Dict[int, int] = {}
                            mv = False
                            for ji in range(m_b):
                                jj = ji + 1
                                fp, ff = fs_sim[ji], fcap_b_f[ji]
                                if ff <= fp + 1e-12:
                                    continue
                                km = (n - jj - 1) if s_max < jj else (n - jj)
                                aed = s_max < jj
                                if _screen_fj_boost_f(jj, km, aed, eta_by_j_f[ji], qpc_by_j[ji], ff, b0_s, b_low_p, ll_s, gp_map_s, mpad=boost_sim_mpad):
                                    fs_sim[ji] = ff
                                    mv = True
                                else:
                                    lo_s, hi_s, bst = fp, ff, fp
                                    for _ in range(boost_sim_bisect):
                                        mid_s = math.sqrt(lo_s * hi_s) if lo_s > 0.0 else 0.5 * (lo_s + hi_s)
                                        if _screen_fj_boost_f(jj, km, aed, eta_by_j_f[ji], qpc_by_j[ji], mid_s, b0_s, b_low_p, ll_s, gp_map_s, mpad=boost_sim_mpad):
                                            bst = mid_s
                                            lo_s = mid_s
                                        else:
                                            hi_s = mid_s
                                    if bst > fp * 1.0001:
                                        fs_sim[ji] = bst
                                        mv = True
                            if not mv:
                                break
                        return 0.5 * n * (log_d_cell - log_h_b - ps.eval_pooling_log_plast(fs_sim, use_vor_b))

                    sim_ok = False
                    sim_mids: List[float] = []
                    for _sr in range(max_rounds + 1):
                        b_end_sim = _sim_one_pass(b_cur_sim, b_round_f)
                        if b_end_sim <= b_scen_f + 0.15:
                            sim_ok = True
                            break
                        if _sr >= max_rounds:
                            break
                        # If direct b_low=b_round_f stalled (PDD window too wide), step b_low down in ~10/6/3-nat chunks!
                        advanced_sim = False
                        cand_mids: List[float] = []
                        if b_end_sim < b_cur_sim - 0.5 and b_end_sim + 0.25 > b_round_f:
                            cand_mids.append(b_end_sim + 0.25)
                        for stp in (10.0, 6.0, 3.0, 1.5, 0.8):
                            bm_s = b_cur_sim - stp
                            if bm_s > b_round_f + 0.25:
                                cand_mids.append(bm_s)
                        for bm_s in sorted(set(cand_mids)):
                            if _sim_one_pass(b_cur_sim, bm_s) <= bm_s + 0.10:
                                sim_mids.append(bm_s)
                                b_cur_sim = bm_s
                                advanced_sim = True
                                break
                        if not advanced_sim:
                            break
                    if not sim_ok:
                        continue
                else:
                    sim_mids = []

                st0_b = ew.build_stage_row(mode_b, n, r, d_cell, x_val_b, fs0_b)
                if st0_b is None:
                    continue
                if st0_b["B_stage"] <= b_scen:
                    return {
                        "mode": mode_b, "r": r, "a": a, "dCell": d_cell, "sMax": s_max,
                        "hwIdx": hw_idx_b, "initStage": st0_b, "rounds": [], "steps": [],
                    }
                top_b = ew.build_stage_row(mode_b, n, r, d_cell, x_val_b, fcap_b, b_cap=b_scen)
                if top_b is None or top_b["B_stage"] > b_scen:
                    continue

                def run_one_boost_round(
                    b_cur_in: Fraction, b_goal_in: Fraction, b_low_in: Fraction
                ) -> Tuple[List[Dict[str, Any]], Dict[str, Any], bool]:
                    curr_b = st0_b
                    steps_b: List[Dict[str, Any]] = []
                    blow_f = float(b_low_in)
                    stall_steps = 0
                    cur_mpad = 0.005 if extended_budget else 0.04
                    boost_max_iters_ex = 65 if extended_budget else 18
                    boost_exact_bisect = 11 if extended_budget else 8
                    boost_stall_limit = 10 if extended_budget else 3
                    for _it in range(boost_max_iters_ex):
                        p_prev_b = curr_b["row"]["PsNat"][m_b - 1]
                        b0_b = min(b_cur_in, curr_b["B_stage"])
                        b0_f = float(b0_b)
                        ll_cur_f = (log_d_cell - math.log(p_prev_b) + log_scale_m) if p_prev_b > 0 else 1e9
                        gp_f_map: Dict[int, int] = {}
                        next_fs_b = list(curr_b["row"]["Fs"])
                        advs_b: List[Dict[str, Any]] = []
                        prog_b = False
                        for j_idx in range(m_b):
                            jj = j_idx + 1
                            f_prev_b = curr_b["row"]["Fs"][j_idx]
                            f_full_b = Fraction(int(math.floor(fcap_b_f[j_idx] * 1_000_000)), 1_000_000)
                            if f_full_b <= f_prev_b:
                                continue
                            k_max_b = (n - jj - 1) if s_max < jj else (n - jj)
                            allow_ed_b = s_max < jj
                            eta_sq_f = eta_by_j_f[j_idx]
                            qpc_j = qpc_by_j[j_idx]

                            def _try_fj_boost(f_cand: Fraction) -> Optional[List[Tuple[int, Dict[str, Any]]]]:
                                s2_list: List[Tuple[int, Dict[str, Any]]] = []
                                for k_sz in range(k_max_b, 1, -1):
                                    if ew.check_t3w_fj_closed_q(n, k_sz, f_cand):
                                        continue
                                    w_b = synthesize_stage2_witness_boost(
                                        mode_b, n, k_sz, r, m_b, jj, d_cell, s_max, p_prev_b,
                                        w_lo, w_hi, f_cand, b0_b, b_low_in, n_q, facs, subset_dmax,
                                        s2_cache=rpp_sub_cache,
                                    )
                                    if w_b is None:
                                        return None
                                    s2_list.append((k_sz, w_b))
                                s2_list.sort(key=lambda x: x[0])
                                return s2_list

                            # Pure-float 8-step log-space binary search (zero Fraction calls!)
                            best_q: Optional[Fraction] = None
                            if _screen_fj_boost_f(jj, k_max_b, allow_ed_b, eta_sq_f, qpc_j, float(f_full_b), b0_f, blow_f, ll_cur_f, gp_f_map, mpad=cur_mpad):
                                best_q = f_full_b
                            else:
                                lo_f = float(f_prev_b)
                                hi_f = float(f_full_b)
                                for _ in range(boost_exact_bisect):
                                    mid_f = math.sqrt(lo_f * hi_f) if lo_f > 0.0 else 0.5 * (lo_f + hi_f)
                                    mid_q = Fraction(int(math.floor(mid_f * 1_000_000)), 1_000_000)
                                    if mid_q <= f_prev_b:
                                        lo_f = mid_f
                                        continue
                                    if mid_q >= f_full_b:
                                        hi_f = mid_f
                                        continue
                                    if _screen_fj_boost_f(jj, k_max_b, allow_ed_b, eta_sq_f, qpc_j, float(mid_q), b0_f, blow_f, ll_cur_f, gp_f_map, mpad=cur_mpad):
                                        best_q = mid_q
                                        lo_f = mid_f
                                    else:
                                        hi_f = mid_f

                            chosen_f_b: Optional[Fraction] = None
                            chosen_s2_b: Optional[List[Tuple[int, Dict[str, Any]]]] = None
                            if best_q is not None:
                                s2_try = _try_fj_boost(best_q)
                                if s2_try is not None:
                                    chosen_f_b, chosen_s2_b = best_q, s2_try
                                else:
                                    lo_f = float(f_prev_b)
                                    hi_f = float(best_q)
                                    for alpha in (0.95, 0.88, 0.75, 0.55):
                                        cand_f = (lo_f ** (1.0 - alpha)) * (hi_f ** alpha) if lo_f > 0.0 else (lo_f + alpha * (hi_f - lo_f))
                                        cand_q = Fraction(int(math.floor(cand_f * 1_000_000)), 1_000_000)
                                        if cand_q <= f_prev_b or cand_q >= best_q:
                                            continue
                                        s2_mid = _try_fj_boost(cand_q)
                                        if s2_mid is not None:
                                            chosen_f_b, chosen_s2_b = cand_q, s2_mid
                                            break
                            if chosen_f_b is not None and chosen_s2_b is not None:
                                next_fs_b[j_idx] = chosen_f_b
                                advs_b.append({"jIdx": j_idx, "rppIdx": rpp_idx_b[jj], "s2Certs": chosen_s2_b})
                                prog_b = True
                        if not prog_b:
                            if cur_mpad > 0.005:
                                cur_mpad = 0.005
                                continue
                            break
                        st_next_b = ew.build_stage_row(mode_b, n, r, d_cell, x_val_b, next_fs_b, b_cap=b_goal_in)
                        if st_next_b is None:
                            break
                        steps_b.append({"next": st_next_b, "advances": advs_b})
                        prev_bb = curr_b["B_stage"]
                        curr_b = st_next_b
                        if curr_b["B_stage"] <= b_goal_in:
                            return steps_b, curr_b, True
                        if float(prev_bb - curr_b["B_stage"]) < 0.005:
                            stall_steps += 1
                            if stall_steps >= boost_stall_limit:
                                break
                        else:
                            stall_steps = 0
                    return steps_b, curr_b, False

                b_cur_b = min(b_prior, st0_b["B_stage"]) if b_prior is not None else st0_b["B_stage"]
                rds_b: List[Dict[str, Any]] = []
                # First replay any float-verified intermediate B_mid steps (avoids wasting exact runs on too-wide PDD windows!)
                for bm_f in sim_mids:
                    b_mid_b = Fraction(int(math.ceil(bm_f * 4)), 4)
                    if b_mid_b >= b_cur_b or b_mid_b <= b_round:
                        continue
                    sts_mid, _, ok_mid = run_one_boost_round(b_cur_b, b_mid_b, b_mid_b)
                    if not ok_mid and b_mid_b + Fraction(1, 1) < b_cur_b:
                        b_mid_b = b_mid_b + Fraction(1, 1)
                        sts_mid, _, ok_mid = run_one_boost_round(b_cur_b, b_mid_b, b_mid_b)
                    if not ok_mid:
                        break
                    rds_b.append({"B_mid": b_mid_b, "steps": sts_mid})
                    b_cur_b = min(b_cur_b, b_mid_b)
                for _rd_it in range(max_rounds + 1 - len(rds_b)):
                    sts_b, end_b, ok_b = run_one_boost_round(b_cur_b, b_scen, b_round)
                    if ok_b:
                        return {
                            "mode": mode_b, "r": r, "a": a, "dCell": d_cell, "sMax": s_max,
                            "hwIdx": hw_idx_b, "initStage": st0_b, "rounds": rds_b, "steps": sts_b,
                        }
                    if len(rds_b) >= max_rounds:
                        break
                    # Step down b_mid if direct b_low=b_round stalled
                    advanced_b = False
                    cand_q: List[Fraction] = []
                    if end_b["B_stage"] < b_cur_b - Fraction(1, 2):
                        bm0 = Fraction(int(math.ceil(float(end_b["B_stage"]) * 4 + 1)), 4)
                        if b_round < bm0 < b_cur_b:
                            cand_q.append(bm0)
                    for stp_q in (Fraction(8, 1), Fraction(4, 1), Fraction(2, 1), Fraction(1, 1), Fraction(1, 2)):
                        bm1 = b_cur_b - stp_q
                        if b_round < bm1 < b_cur_b:
                            cand_q.append(bm1)
                    for b_mid_b in sorted(set(cand_q)):
                        sts_mid, _, ok_mid = run_one_boost_round(b_cur_b, b_mid_b, b_mid_b)
                        if ok_mid:
                            rds_b.append({"B_mid": b_mid_b, "steps": sts_mid})
                            b_cur_b = min(b_cur_b, b_mid_b)
                            advanced_b = True
                            break
                    if not advanced_b:
                        break
            return None

        # 2. Wave N2 `.anisoFull` HKZ-3 + `tailGe`/`tailLeLagrange` solver with inner-round stepping
        m = n - 1 - r
        hw_idx = hw_idx_by_r[r]
        h_val = hw_table[hw_idx]["H_val"]
        x_val = rat_ceil_sig(Fraction(4 * n * n * d_cell, 1) / h_val, sig=7)
        fs0 = [ew.stage0_fj_q(n, j) for j in range(1, m + 1)]
        mode = "hkz3"
        st0 = ew.build_stage_row(mode, n, r, d_cell, x_val, fs0)
        if st0 is None:
            return None
        b_cur = min(b_prior, st0["B_stage"]) if b_prior is not None else st0["B_stage"]
        if st0["B_stage"] <= b_scen:
            return {
                "mode": mode, "r": r, "a": a, "dCell": d_cell, "sMax": s_max,
                "hwIdx": hw_idx, "initStage": st0, "rounds": [], "steps": [],
            }

        r_rad_ign: Dict[int, Fraction] = {}
        rpp_idx_ign: Dict[int, int] = {}
        for j in range(1, m + 1):
            rr, ridx = get_ign_rpp(j, s_max)
            r_rad_ign[j] = rr
            rpp_idx_ign[j] = ridx
        fcap_ign = [4 * r_rad_ign[j] * r_rad_ign[j] for j in range(1, m + 1)]
        st_ign_top = ew.build_stage_row(mode, n, r, d_cell, x_val, fcap_ign)
        f0_f = [float(v) for v in fs0]
        fcap_ign_f = [float(v) for v in fcap_ign]

        def run_one_n2_round(
            b_cur_in: Fraction, b_goal_in: Fraction, b_low_in: Fraction
        ) -> Tuple[List[Dict[str, Any]], Dict[str, Any], bool]:
            curr = st0
            steps: List[Dict[str, Any]] = []
            # Phase 2A: Float-screened warm-start with `.ign` steps (only when no tail_le_ctx / ge_list!)
            if (tail_le_ctx is None and not ge_list) and st_ign_top is not None and st_ign_top["B_stage"] < st0["B_stage"] - Fraction(1, 1):
                _, ba_nolad = _float_ign_round_closes(
                    mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, f0_f, fcap_ign_f,
                    float(b_cur_in), float(b_low_in), n_q, pdd_losses, subset_dmax, pad_m=0.02, use_pl=False,
                )
                _, ba_lad = _float_ign_round_closes(
                    mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, f0_f, fcap_ign_f,
                    float(b_cur_in), float(b_low_in), n_q, pdd_losses, subset_dmax, pad_m=0.02, use_pl=True,
                )
                ign_steps = None
                for add_q in (Fraction(1, 2), Fraction(4, 1), Fraction(12, 1), Fraction(30, 1)):
                    b_ign_goal = max(b_goal_in, st_ign_top["B_stage"] + add_q)
                    if b_ign_goal >= st0["B_stage"]:
                        continue
                    if ba_nolad <= float(b_ign_goal) + 0.05:
                        pl_chosen = False
                    elif ba_lad <= float(b_ign_goal) + 0.05:
                        pl_chosen = True
                    else:
                        continue
                    ign_steps = ew.synthesize_round_steps_rational(
                        mode, n, r, d_cell, s_max, x_val, w_lo, w_hi, st0, fcap_ign, rpp_idx_ign,
                        b_cur_in, b_ign_goal, b_low_in, n_q, facs, pdd_losses,
                        allow_pdd_ladder=pl_chosen, dmax_override=subset_dmax,
                    )
                    if ign_steps is not None:
                        break
                if ign_steps is not None:
                    for st_i in ign_steps:
                        steps.append({
                            "next": st_i["next"],
                            "advances": [
                                {
                                    "jIdx": adv["jIdx"],
                                    "rppIdx": adv["rppIdx"],
                                    "s2Certs": [(k_sz, {"kind": "ign", "inner": w}) for k_sz, w in adv["s2Certs"]],
                                }
                                for adv in st_i["advances"]
                            ],
                        })
                    if ign_steps:
                        curr = ign_steps[-1]["next"]
                    if curr["B_stage"] <= b_goal_in:
                        return steps, curr, True

            # Phase 2B: `.anisoFull` HKZ-3 lift + `tailGe`/`tailLeLagrange` steps
            n2_step_iters = (24 if not steps else 12) if extended_budget else (14 if not steps else 6)
            n2_stall_thresh = 0.003 if extended_budget else 0.01
            for _step_it in range(n2_step_iters):
                p_prev = curr["row"]["PsNat"][m - 1]
                b0 = min(b_cur_in, curr["B_stage"])
                prev_fs_t = tuple(curr["row"]["Fs"])
                next_fs = list(curr["row"]["Fs"])
                advances: List[Dict[str, Any]] = []
                progressed = False

                for j_idx in range(m):
                    j = j_idx + 1
                    f_prev = curr["row"]["Fs"][j_idx]
                    k_max = (n - j - 1) if s_max < j else (n - j)
                    k_req: Optional[int] = None
                    chosen_f: Optional[Fraction] = None
                    chosen_s2: Optional[List[Tuple[int, Dict[str, Any]]]] = None
                    chosen_rpp_idx: int = -1

                    for _k_try in range(4):
                        f_cand, rpp_idx = get_rpp_entry(j, s_max, prev_fs_t, k_t3w_req=k_req)
                        if f_cand <= f_prev:
                            break
                        rpp_ent = rpp_table[rpp_idx]
                        r_t3w_sq = rpp_ent.get("r_t3w_sq", Fraction(0, 1)) if rpp_ent["kind"] == "anisoFull" else Fraction(0, 1)

                        def _try_fj(f_val: Fraction) -> Tuple[Optional[List[Tuple[int, Dict[str, Any]]]], Optional[int], int]:
                            if f_val <= fcap_ign[j_idx]:
                                use_rpp_idx = rpp_idx_ign[j]
                                rt_sq_use = Fraction(0, 1)
                            else:
                                if not _check_rpp_n2_entry_fj_bound_q(rpp_ent, f_val, prev_fs_t):
                                    return None, None, rpp_idx
                                use_rpp_idx = rpp_idx
                                rt_sq_use = r_t3w_sq
                            eff_fj = max(f_val, 4 * rt_sq_use)
                            allow_rho = (eff_fj <= f_val)
                            s2_certs: List[Tuple[int, Dict[str, Any]]] = []
                            for k_sz in range(k_max, 1, -1):
                                if ew.check_t3w_fj_closed_q(n, k_sz, eff_fj):
                                    continue
                                w_cert = synthesize_stage2_witness_n2(
                                    mode, n, k_sz, r, m, j, d_cell, s_max, p_prev,
                                    w_lo, w_hi, f_val, b0, b_low_in, n_q, facs, tail_le_ctx, ge_list, subset_dmax,
                                    allow_rho_t3w=allow_rho, s2_cache=rpp_sub_cache,
                                )
                                if w_cert is None:
                                    return None, k_sz, use_rpp_idx
                                s2_certs.append((k_sz, w_cert))
                            return list(reversed(s2_certs)), None, use_rpp_idx

                        f_full = Fraction(int(math.floor(float(f_cand) * 1_000_000)), 1_000_000)
                        if f_full <= f_prev:
                            break
                        s2_res, k_fail, use_idx = _try_fj(f_full)
                        if s2_res is not None:
                            chosen_f, chosen_s2, chosen_rpp_idx = f_full, s2_res, use_idx
                            break
                        if k_fail is not None and ew.check_t3w_fj_closed_q(n, k_fail, f_full):
                            if k_req is None and not ew.check_t3w_fj_closed_q(n, 2, max(f_full, 4 * r_t3w_sq)):
                                k_req = 2
                                continue
                            if k_req is None or k_fail > k_req:
                                k_req = k_fail
                                continue
                        f_ign_q = Fraction(int(math.floor(float(fcap_ign[j_idx]) * 1_000_000)), 1_000_000)
                        if f_prev < f_ign_q < f_full:
                            s2_ign, _, use_ign = _try_fj(f_ign_q)
                            if s2_ign is not None:
                                chosen_f, chosen_s2, chosen_rpp_idx = f_ign_q, s2_ign, use_ign
                                break
                        lo_f = float(f_prev)
                        hi_f = float(f_full)
                        for alpha in (0.75, 0.50, 0.25, 0.12, 0.05):
                            cand_f = (lo_f ** (1.0 - alpha)) * (hi_f ** alpha) if lo_f > 0.0 else (lo_f + alpha * (hi_f - lo_f))
                            cand_q = Fraction(int(math.floor(cand_f * 1_000_000)), 1_000_000)
                            if cand_q <= f_prev or cand_q >= f_full:
                                continue
                            s2_mid, _, use_mid = _try_fj(cand_q)
                            if s2_mid is not None:
                                chosen_f, chosen_s2, chosen_rpp_idx = cand_q, s2_mid, use_mid
                                break
                        if chosen_f is None and f_prev < f_ign_q:
                            hi_ign_f = float(f_ign_q)
                            for alpha in (0.75, 0.50, 0.25, 0.12, 0.05):
                                cand_f = (lo_f ** (1.0 - alpha)) * (hi_ign_f ** alpha) if lo_f > 0.0 else (lo_f + alpha * (hi_ign_f - lo_f))
                                cand_q = Fraction(int(math.floor(cand_f * 1_000_000)), 1_000_000)
                                if cand_q <= f_prev or cand_q >= f_ign_q:
                                    continue
                                s2_mid, _, use_mid = _try_fj(cand_q)
                                if s2_mid is not None:
                                    chosen_f, chosen_s2, chosen_rpp_idx = cand_q, s2_mid, use_mid
                                    break
                        break

                    if chosen_f is not None and chosen_s2 is not None:
                        next_fs[j_idx] = chosen_f
                        advances.append({"jIdx": j_idx, "rppIdx": chosen_rpp_idx, "s2Certs": chosen_s2})
                        progressed = True

                if not progressed:
                    break
                st_next = ew.build_stage_row(mode, n, r, d_cell, x_val, next_fs, b_cap=b_goal_in)
                if st_next is None:
                    break
                steps.append({"next": st_next, "advances": advances})
                prev_b = curr["B_stage"]
                curr = st_next
                if curr["B_stage"] <= b_goal_in:
                    return steps, curr, True
                if float(prev_b - curr["B_stage"]) < n2_stall_thresh:
                    break
            return steps, curr, False

        # Try direct `.anisoFull` jump FIRST (avoids doubling cell steps with redundant pre-rounds!)
        d_steps, d_curr, d_ok = run_one_n2_round(b_cur, b_scen, b_round)
        if d_ok:
            return {
                "mode": mode, "r": r, "a": a, "dCell": d_cell, "sMax": s_max,
                "hwIdx": hw_idx, "initStage": st0, "rounds": [], "steps": d_steps,
            }
        last_reached = d_curr["B_stage"]

        # Fallback: adaptive exact-verified pure-`.ign` `"hkz3"` pre-stepping down to `st_ign_top + 0.75`
        rounds: List[Dict[str, Any]] = []
        if st_ign_top is not None and max_rounds > 0:
            b_ign_stop = max(b_round, Fraction(int(math.ceil(float(st_ign_top["B_stage"]) * 4 + 3)), 4))
            if b_cur > b_ign_stop + Fraction(1, 2):
                res_pre = _synthesize_ign_adaptive_micro(
                    mode, n, r, s_max, d_cell, h_val, x_val, w_lo, w_hi, st0, fcap_ign, rpp_idx_ign,
                    b_cur, b_ign_stop - Fraction(1, 100), b_ign_stop, n_q, facs, pdd_losses, subset_dmax,
                    max_rounds=min(6, max_rounds),
                )
                if res_pre is not None:
                    pre_rds, pre_fin = res_pre
                    all_pre = list(pre_rds) + ([{"B_mid": b_ign_stop, "steps": pre_fin}] if b_ign_stop > b_round else [])
                    for rd_p in all_pre:
                        wrapped = [
                            {
                                "next": st_i["next"],
                                "advances": [
                                    {
                                        "jIdx": adv["jIdx"],
                                        "rppIdx": adv["rppIdx"],
                                        "s2Certs": [(k_sz, {"kind": "ign", "inner": w}) for k_sz, w in adv["s2Certs"]],
                                    }
                                    for adv in st_i["advances"]
                                ],
                            }
                            for st_i in rd_p["steps"]
                        ]
                        rounds.append({"B_mid": rd_p["B_mid"], "steps": wrapped})
                        b_cur = rd_p["B_mid"]

        # Retry direct `.anisoFull` jump from lowered `b_cur` if pre-stepping lowered `b_cur`
        if rounds:
            d_steps, d_curr, d_ok = run_one_n2_round(b_cur, b_scen, b_round)
            if d_ok:
                return {
                    "mode": mode, "r": r, "a": a, "dCell": d_cell, "sMax": s_max,
                    "hwIdx": hw_idx, "initStage": st0, "rounds": rounds, "steps": d_steps,
                }
            last_reached = d_curr["B_stage"]

        # Guided inner-round `.anisoFull` stepping using `last_reached` (eliminates blind 15x retries!)
        rem_rounds = min(6 if extended_budget else 3, max(0, max_rounds - len(rounds)))
        for _rd_it in range(rem_rounds):
            if b_cur <= b_scen:
                break
            if _rd_it > 0:
                f_steps, f_curr, f_ok = run_one_n2_round(b_cur, b_scen, b_round)
                if f_ok:
                    return {
                        "mode": mode, "r": r, "a": a, "dCell": d_cell, "sMax": s_max,
                        "hwIdx": hw_idx, "initStage": st0, "rounds": rounds, "steps": f_steps,
                    }
                last_reached = f_curr["B_stage"]
            if last_reached >= b_cur - Fraction(1, 4):
                return None
            b_mid = min(b_cur - Fraction(1, 4), Fraction(int(math.ceil(float(last_reached) * 4)), 4) + Fraction(1, 4))
            cands: List[Fraction] = []
            if b_round < b_mid < b_cur:
                cands.append(b_mid)
            b_bak = b_mid + Fraction(1, 1)
            if b_round < b_bak < b_cur and b_bak not in cands:
                cands.append(b_bak)
            advanced_rd = False
            for bm in cands:
                r_steps, r_curr, r_ok = run_one_n2_round(b_cur, bm - Fraction(1, 100), bm)
                if r_ok:
                    rounds.append({"B_mid": bm, "steps": r_steps})
                    b_cur = bm
                    advanced_rd = True
                    break
            if not advanced_rd:
                return None
        return None

    # Greedy same-rank Pareto cell merging (cuts cell count 3x-5x when merged cell closes cleanly!)

    by_r: Dict[int, List[Tuple[int, int]]] = {}
    for r, sm, dc in dedup:
        by_r.setdefault(r, []).append((sm, dc))

    merged_groups: List[Tuple[int, int, int, List[Tuple[int, int]]]] = []
    for r in sorted(by_r.keys()):
        pts = sorted(by_r[r], key=lambda x: x[0])
        cur_sm, cur_dc = pts[0]
        min_sm, min_dc = cur_sm, cur_dc
        cur_grp = [(cur_sm, cur_dc)]
        for sm, dc in pts[1:]:
            m_sm, m_dc = max(cur_sm, sm), max(cur_dc, dc)
            new_min_sm, new_min_dc = min(min_sm, sm), min(min_dc, dc)
            if (
                est_b_s1_ign(r, m_sm, m_dc) <= float(b_scen) - 0.35
                and m_dc <= int(1.35 * new_min_dc)
                and (m_sm - new_min_sm) <= 2
            ):
                cur_sm, cur_dc = m_sm, m_dc
                min_sm, min_dc = new_min_sm, new_min_dc
                cur_grp.append((sm, dc))
            else:
                merged_groups.append((r, cur_sm, cur_dc, cur_grp))
                cur_sm, cur_dc = sm, dc
                min_sm, min_dc = sm, dc
                cur_grp = [(sm, dc)]
        merged_groups.append((r, cur_sm, cur_dc, cur_grp))

    # Sort tightest ranks (r in {5, 6}, largest d_cell first) first so failing cascade layers fast-fail in seconds!
    merged_groups.sort(key=lambda g: (0 if g[0] in (5, 6) else 1, g[0], -g[2]))

    cells_out: List[Dict[str, Any]] = []
    for r, sm_m, dc_m, grp in merged_groups:
        max_rds_grp = (6 if not use_aniso_n2 else 0) if len(grp) > 1 else 14
        c = solve_cell_n2(r, n - sm_m, dc_m, sm_m, max_rounds=max_rds_grp)
        if c is not None and (len(grp) == 1 or len(c["rounds"]) <= max_rds_grp):
            cells_out.append(c)
        elif len(grp) > 1:
            for sm_i, dc_i in grp:
                ci = solve_cell_n2(r, n - sm_i, dc_i, sm_i, max_rounds=14)
                if ci is None:
                    return None
                cells_out.append(ci)
        else:
            return None
    ov_cell = solve_cell_n2(ov_spec[0], ov_spec[1], ov_spec[2], ov_spec[3], max_rounds=14)
    if ov_cell is None:
        return None

    # Prune unused rppTable entries & remap rppIdx so `decide +kernel` checks zero dead R++ entries!
    used_rpp_idxs = set()
    for c in cells_out + [ov_cell]:
        for rd in c["rounds"]:
            for st in rd["steps"]:
                for adv in st["advances"]:
                    used_rpp_idxs.add(adv["rppIdx"])
        for st in c["steps"]:
            for adv in st["advances"]:
                used_rpp_idxs.add(adv["rppIdx"])
    sorted_used = sorted(used_rpp_idxs)
    remap = {old_i: new_i for new_i, old_i in enumerate(sorted_used)}
    pruned_rpp = [rpp_table[i] for i in sorted_used]
    for c in cells_out + [ov_cell]:
        for rd in c["rounds"]:
            for st in rd["steps"]:
                for adv in st["advances"]:
                    adv["rppIdx"] = remap[adv["rppIdx"]]
        for st in c["steps"]:
            for adv in st["advances"]:
                adv["rppIdx"] = remap[adv["rppIdx"]]

    return {
        "lo": w_lo, "hi": w_hi,
        "hwTable": hw_table, "rppTable": pruned_rpp,
        "cells": cells_out, "overflowCell": ov_cell,
    }


def solve_interval_with_bisect_n2(
    n: int, r_hi: int, active_cells: Sequence[Tuple[int, int, int]],
    w_lo: Fraction, w_hi: Fraction, b_prior: Optional[Fraction],
    b_scen: Fraction, b_round: Fraction, n_q: int, facs: Sequence[Tuple[int, int]],
    tail_le_ctx: Optional[Tuple[int, Fraction]], ge_list: Sequence[Tuple[int, Fraction]],
    subset_dmax: Sequence[int], calc_table: List[Dict[str, Any]],
    pdd_losses: Dict[int, float], use_aniso_n2: bool = True, depth: int = 0, max_depth: int = 3,
    shared_sub_cache: Optional[Dict[Any, Any]] = None,
    extended_budget: bool = False,
) -> Optional[List[Dict[str, Any]]]:
    iv = solve_interval_n2(
        n, r_hi, active_cells, w_lo, w_hi, b_prior, b_scen, b_round, n_q, facs,
        tail_le_ctx, ge_list, subset_dmax, calc_table, pdd_losses, use_aniso_n2=use_aniso_n2,
        shared_sub_cache=shared_sub_cache, extended_budget=extended_budget,
    )
    if iv is not None:
        return [iv]
    if depth >= max_depth:
        return None
    mid = (w_lo + w_hi) / 2
    left = solve_interval_with_bisect_n2(
        n, r_hi, active_cells, w_lo, mid, b_prior, b_scen, b_round, n_q, facs,
        tail_le_ctx, ge_list, subset_dmax, calc_table, pdd_losses, use_aniso_n2, depth + 1, max_depth,
        shared_sub_cache=shared_sub_cache, extended_budget=extended_budget,
    )
    if left is None:
        return None
    right = solve_interval_with_bisect_n2(
        n, r_hi, active_cells, mid, w_hi, b_prior, b_scen, b_round, n_q, facs,
        tail_le_ctx, ge_list, subset_dmax, calc_table, pdd_losses, use_aniso_n2, depth + 1, max_depth,
        shared_sub_cache=shared_sub_cache, extended_budget=extended_budget,
    )
    if right is None:
        return None
    return left + right


STAGE1_TAIL_CUTS: List[Tuple[int, Fraction]] = [
    (1, Fraction(2, 1000)),
    (2, Fraction(2, 1000)),
    (3, Fraction(5, 1000)),
]


def _solve_region_worker(args: Tuple[Any, ...]) -> Dict[str, Any]:
    (n, r_hi, active_cells, reg_lo, reg_hi, b_prior, b_scen, b_round, n_q, facs, subset_dmax, calc_table, pdd_losses, is_final, d_base) = args[:15]
    ew.BASE_LCM_D = d_base
    t_reg = time.time()
    shared_sc: Dict[Any, Any] = {}

    def _try_region(ext: bool) -> Optional[Dict[str, Any]]:
        tag = " (ext)" if ext else ""
        # 1. Try uncut region first (max_depth=0 on final/aniso rounds so cascade regions don't waste 10m bisecting!)
        ivs = solve_interval_with_bisect_n2(
            n, r_hi, active_cells, reg_lo, reg_hi, b_prior, b_scen, b_round, n_q, facs,
            None, [], subset_dmax, calc_table, pdd_losses, use_aniso_n2=is_final,
            max_depth=(0 if is_final else 1), shared_sub_cache=shared_sc, extended_budget=ext,
        )
        if ivs is not None:
            if is_final or ext:
                print(f"    [reg {float(reg_lo):.2f}..{float(reg_hi):.2f}] ok{tag} layers=1 ivs={len(ivs)} dt={time.time()-t_reg:.1f}s", flush=True)
            return {"lo": reg_lo, "hi": reg_hi, "layers": [{"s_cut": 0, "w_cut": Fraction(0, 1), "closeTailLe": False, "chains": ivs}]}

        # 2. On final/aniso rounds ONLY, apply bottom-up telescoping `WTailLayerN2` cascade!
        if is_final:
            cuts_to_try: List[Tuple[int, Fraction]] = []
            cuts_to_try.extend(STAGE1_TAIL_CUTS)
            if reg_lo <= Fraction(3, 2):
                cuts_to_try.extend(LOW_W_S2_CASCADE)
            layers: List[Dict[str, Any]] = []
            ge_accum: List[Tuple[int, Fraction]] = []
            for c_idx, (s_t, w_cut) in enumerate(cuts_to_try):
                eff_hi = min(reg_hi, Fraction(s_t, 2) + w_cut)
                if eff_hi < reg_lo:
                    continue
                le_ivs = solve_interval_with_bisect_n2(
                    n, r_hi, active_cells, reg_lo, eff_hi, b_prior, b_scen, b_round, n_q, facs,
                    (s_t, w_cut), ge_accum, subset_dmax, calc_table, pdd_losses, use_aniso_n2=True, max_depth=0,
                    shared_sub_cache=shared_sc, extended_budget=ext,
                )
                if le_ivs is None:
                    continue
                layers.append({"s_cut": s_t, "w_cut": w_cut, "closeTailLe": True, "chains": le_ivs})
                ge_accum = [(s_t, w_cut)] + ge_accum
                # Skip premature term_ivs checks on tiny early s_t=6 layers (< 1e-5) unless it's the final layer
                if (s_t <= 3) or (w_cut >= Fraction(1, 10 ** 5)) or (c_idx == len(cuts_to_try) - 1):
                    term_ivs = solve_interval_with_bisect_n2(
                        n, r_hi, active_cells, reg_lo, reg_hi, b_prior, b_scen, b_round, n_q, facs,
                        None, ge_accum, subset_dmax, calc_table, pdd_losses, use_aniso_n2=True, max_depth=0,
                        shared_sub_cache=shared_sc, extended_budget=ext,
                    )
                    if term_ivs is not None:
                        layers.append({"s_cut": 0, "w_cut": Fraction(0, 1), "closeTailLe": False, "chains": term_ivs})
                        print(f"    [reg {float(reg_lo):.2f}..{float(reg_hi):.2f}] ok{tag} layers={len(layers)} dt={time.time()-t_reg:.1f}s", flush=True)
                        return {"lo": reg_lo, "hi": reg_hi, "layers": layers}

            # 3. Last resort on final/aniso rounds: 1-level uncut bisect
            ivs2 = solve_interval_with_bisect_n2(
                n, r_hi, active_cells, reg_lo, reg_hi, b_prior, b_scen, b_round, n_q, facs,
                None, [], subset_dmax, calc_table, pdd_losses, use_aniso_n2=True, max_depth=1,
                shared_sub_cache=shared_sc, extended_budget=ext,
            )
            if ivs2 is not None:
                print(f"    [reg {float(reg_lo):.2f}..{float(reg_hi):.2f}] ok{tag} layers=1 ivs={len(ivs2)} dt={time.time()-t_reg:.1f}s", flush=True)
                return {"lo": reg_lo, "hi": reg_hi, "layers": [{"s_cut": 0, "w_cut": Fraction(0, 1), "closeTailLe": False, "chains": ivs2}]}
        return None

    res = _try_region(ext=False)
    if res is not None:
        return res

    # Failed-region retry fallback: extended budget (`tune.py` settings) + optional W-quartering on boost
    print(f"    [reg {float(reg_lo):.2f}..{float(reg_hi):.2f}] default failed (final={is_final}, B={float(b_round):.2f}); retrying extended budget", flush=True)
    res_ext = _try_region(ext=True)
    if res_ext is not None:
        return res_ext

    if not is_final:
        step = (reg_hi - reg_lo) / 4
        q_ivs: List[Dict[str, Any]] = []
        q_ok = True
        for qi in range(4):
            q_lo = reg_lo + step * qi
            q_hi = reg_lo + step * (qi + 1)
            sub_ivs = solve_interval_with_bisect_n2(
                n, r_hi, active_cells, q_lo, q_hi, b_prior, b_scen, b_round, n_q, facs,
                None, [], subset_dmax, calc_table, pdd_losses, use_aniso_n2=False,
                max_depth=0, shared_sub_cache=shared_sc, extended_budget=True,
            )
            if sub_ivs is None:
                q_ok = False
                break
            q_ivs.extend(sub_ivs)
        if q_ok and q_ivs:
            print(f"    [reg {float(reg_lo):.2f}..{float(reg_hi):.2f}] ok (ext+quarter) layers=1 ivs={len(q_ivs)} dt={time.time()-t_reg:.1f}s", flush=True)
            return {"lo": reg_lo, "hi": reg_hi, "layers": [{"s_cut": 0, "w_cut": Fraction(0, 1), "closeTailLe": False, "chains": q_ivs}]}

    raise RuntimeError(f"Failed to close region [{reg_lo}, {reg_hi}] at n={n} B={b_round} (bPrior={b_prior})")


def build_w_grid_for_round(n: int, is_coarse: bool) -> List[Tuple[Fraction, Fraction]]:
    half = Fraction(1, 2)
    hi_end = Fraction(n, 2)
    if is_coarse:
        cuts = [
            half, Fraction(5, 8), Fraction(3, 4), Fraction(88, 100),
            Fraction(1, 1), Fraction(112, 100), Fraction(126, 100), Fraction(145, 100),
            Fraction(175, 100), Fraction(210, 100), Fraction(255, 100),
            Fraction(310, 100), Fraction(380, 100), Fraction(465, 100),
            Fraction(570, 100), Fraction(700, 100), Fraction(820, 100), hi_end,
        ]
    else:
        cuts = [
            half, Fraction(54, 100), Fraction(59, 100), Fraction(62, 100), Fraction(65, 100),
            Fraction(725, 1000), Fraction(80, 100), Fraction(84, 100),
            Fraction(88, 100), Fraction(915, 1000), Fraction(95, 100),
            Fraction(975, 1000), Fraction(100, 100), Fraction(1025, 1000),
            Fraction(105, 100), Fraction(110, 100), Fraction(115, 100),
            Fraction(128, 100), Fraction(145, 100), Fraction(175, 100),
            Fraction(210, 100), Fraction(255, 100), Fraction(310, 100),
            Fraction(380, 100), Fraction(465, 100), Fraction(570, 100),
            Fraction(700, 100), Fraction(820, 100), hi_end,
        ]
    cuts = [c for c in cuts if half <= c <= hi_end]
    if cuts[-1] != hi_end:
        cuts.append(hi_end)
    return [(cuts[i], cuts[i + 1]) for i in range(len(cuts) - 1) if cuts[i] < cuts[i + 1]]


# ==============================================================================
# 5. Prime Certificate & NQ Floor Helpers
# ==============================================================================


def primes_list(limit: int = 2500) -> List[int]:
    sieve = [True] * (limit + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(limit ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = [False] * len(range(i * i, limit + 1, i))
    return [i for i, ok in enumerate(sieve) if ok]


def build_prime_cert_for_pmin(d_base: int, b_target: Fraction, p_min: int) -> Dict[str, Any]:
    ps_all = [p for p in primes_list(2500) if p >= p_min and math.gcd(p, d_base) == 1]
    chosen: List[int] = []
    prod = 1
    log_d = math.log(d_base)
    log_p = 0.0
    b_f = float(b_target)
    for p in ps_all:
        chosen.append(p)
        prod *= p
        log_p += math.log(p)
        if log_d + log_p > b_f + 1e-4:
            cert = ew.synthesize_fast_pdd_log_cert(2, prod, [], 1, b_target)
            # Check direct checkPrimeCert inequality: log(D * prod) > B_target
            mod = d_base * prod
            lcert = ew._fast_synthesize_log_gt_cert(b_target, mod)
            if lcert is not None:
                mc, kc, cc, dc = lcert
                return {
                    "D": d_base, "B_cert": b_target, "primes": chosen,
                    "m_c": mc, "k_c": kc, "c_c": cc, "d_c": dc, "modulus": mod,
                }
    raise RuntimeError(f"Could not synthesize prime cert for D={d_base} B={b_target} p_min={p_min}")


def compute_nq_floor(d_base: int, b_target: Fraction) -> Tuple[int, Tuple[int, int, Fraction]]:
    """Compute `N_Q_floor` with `log(D * N_Q_floor) < B_target` certified by `checkRatLogCert 2`."""
    # Exact integer floor of exp(B_target - 0.05) / D so RatLogCert passes cleanly
    log_nq = float(b_target) - math.log(d_base) - 0.05
    e10 = int(math.floor(log_nq / math.log(10.0)))
    mant = int(math.floor(math.exp(log_nq - e10 * math.log(10.0)) * 1000))
    nq = mant * (10 ** max(0, e10 - 3))
    while math.log(d_base * nq) >= float(b_target) - 0.01:
        nq = (nq * 99) // 100
    cert = synthesize_rat_log_cert_2(Fraction(d_base * nq, 1), b_target)
    if cert is None:
        raise RuntimeError("Failed to synthesize RatLogCert 2 for NQ_floor")
    return nq, cert


# ==============================================================================
# 6. Lean Formatting for 16-Way Sharded `StagedCellsN2Delta{k}_Shard00..15.lean`
# ==============================================================================


def fmt_rpp_n2_cell(c: Dict[str, Any]) -> str:
    return (
        f"⟨{ew.fmt_rat(c['wLo'])}, {ew.fmt_rat(c['wHi'])}, {ew.fmt_rat(c['lam'])}, "
        f"{ew.fmt_rat(c['alphaSq'])}, {ew.fmt_rat(c['r1'])}, {ew.fmt_rat(c['r2'])}⟩"
    )


def fmt_rpp_n2_rank2_entry(ent: Dict[str, Any]) -> str:
    ca_s = ", ".join(fmt_rpp_n2_cell(c) for c in ent["cellsA"])
    cb_s = ", ".join(fmt_rpp_n2_cell(c) for c in ent["cellsB"])
    return f"⟨{ent['kG']}, [{ca_s}], [{cb_s}]⟩"


def fmt_rpp_n2_wf_cell(cell: Dict[str, Any]) -> str:
    k = cell["kind"]
    if k == "iso":
        return f".iso {ew.fmt_rat(cell['wLo'])} {ew.fmt_rat(cell['wHi'])} {ew.fmt_rat(cell['lam'])}"
    if k == "aniso1":
        return f".aniso1 ({fmt_rpp_n2_cell(cell['cell'])})"
    return f".aniso2 ({fmt_rpp_n2_cell(cell['cell'])})"


def fmt_rpp_n2_entry(ent: Dict[str, Any]) -> str:
    if ent["kind"] == "ign":
        return f".ign ({ew.fmt_rpp_entry(ent)})"
    if ent["kind"] == "anisoFull":
        s0_r2_s = "[" + ", ".join(fmt_rpp_n2_rank2_entry(e) for e in ent["s0Rank2"]) + "]"
        c_items: List[str] = []
        for (ca, cb), sk_s, r2_list in ent["coloopRows"]:
            ca_s = e0._fmt_coloop_cells_lean(ca) if hasattr(e0, "_fmt_coloop_cells_lean") else "[" + ", ".join(f"⟨{ew.fmt_rat(a)}, {ew.fmt_rat(b)}, {ew.fmt_rat(l)}⟩" for a, b, l in ca) + "]"
            cb_s = e0._fmt_coloop_cells_lean(cb) if hasattr(e0, "_fmt_coloop_cells_lean") else "[" + ", ".join(f"⟨{ew.fmt_rat(a)}, {ew.fmt_rat(b)}, {ew.fmt_rat(l)}⟩" for a, b, l in cb) + "]"
            r2_s = "[" + ", ".join(fmt_rpp_n2_rank2_entry(e) for e in r2_list) + "]"
            c_items.append(f"(({ca_s}, {cb_s}), {sk_s}, {r2_s})")
        rows_s = "[" + ", ".join(c_items) + "]"
        if ent.get("sjm2Row") is None:
            s2_s = "none"
        else:
            (ca2, cb2), s2_sk, s2_r2 = ent["sjm2Row"]
            ca2_s = "[" + ", ".join(fmt_rpp_n2_wf_cell(c) for c in ca2) + "]"
            cb2_s = "[" + ", ".join(fmt_rpp_n2_wf_cell(c) for c in cb2) + "]"
            r2_s2 = "[" + ", ".join(fmt_rpp_n2_rank2_entry(e) for e in s2_r2) + "]"
            s2_s = f"some (({ca2_s}, {cb2_s}), {s2_sk}, {r2_s2})"
        if ent.get("sjm1Row") is None:
            s1_s = "none"
        else:
            ca1, cb1 = ent["sjm1Row"]
            ca1_s = "[" + ", ".join(fmt_rpp_n2_wf_cell(c) for c in ca1) + "]"
            cb1_s = "[" + ", ".join(fmt_rpp_n2_wf_cell(c) for c in cb1) + "]"
            s1_s = f"some ({ca1_s}, {cb1_s})"
        return (
            f".anisoFull {ent['j']} {ent['sMax']} {ew.fmt_rat(ent['r_rad'])} {ew.fmt_rat(ent['r_t3w_sq'])} "
            f"{ent['s0Skip']} {s0_r2_s} {rows_s} ({s2_s}) ({s1_s})"
        )
    rows_s = e0._fmt_coloop_level_cert_lean(ent["coloopRows"])
    if ent["sjm2Cells"] is None:
        s2_s = "none"
    else:
        ca, cb = ent["sjm2Cells"]
        s2_s = f"some ([{', '.join(fmt_rpp_n2_cell(c) for c in ca)}], [{', '.join(fmt_rpp_n2_cell(c) for c in cb)}])"
    s1_s = "none" if ent["sjm1Cell"] is None else f"some ({fmt_rpp_n2_cell(ent['sjm1Cell'])})"
    return f".aniso {ent['j']} {ent['sMax']} {ew.fmt_rat(ent['r_rad'])} {rows_s} ({s2_s}) ({s1_s})"


def fmt_stage2_witness_n2(
    w: Dict[str, Any], lmin_name: Dict[Tuple[Any, ...], str], lmout_name: Dict[Tuple[Any, ...], str]
) -> str:
    kind = w["kind"]
    if kind == "ign":
        return f".ign ({ew.fmt_stage2_witness(w['inner'], lmin_name, lmout_name)})"
    if kind == "tailGeDmax":
        return f".tailGeDmax {w['M']} {w['s_t']} {ew.fmt_rat(w['W_cut'])}"
    if kind == "tailGePdd":
        mc, kc, cc, dc = w["pdd"]
        return f".tailGePdd {w['M']} {w['s_t']} {ew.fmt_rat(w['W_cut'])} ⟨{w['Gp']}, {mc}, {kc}, {cc}, {dc}⟩"
    if kind in ("tailLeLagrangeDmax", "tailLeLagrangePdd"):
        row = w["row"]
        c = row["cert"]
        ec = c["endCert"]
        cert_s = (
            f"⟨{c['s_t']}, {ew.fmt_rat(c['W_cut'])}, "
            f"{lmin_name[ew._lag_min_key(c['minC'])]}, {lmout_name[ew._lag_min_key(c['moutC'])]}, "
            f"{lmin_name[ew._lag_min_key(c['minT'])]}, {lmout_name[ew._lag_min_key(c['moutT'])]}, "
            f"{lmin_name[ew._lag_min_key(c['minE'])]}, {lmout_name[ew._lag_min_key(c['moutE'])]}, "
            f"⟨{ec['kLo']}, {ec['kHi']}, {ew.fmt_rat(ec['bound'])}⟩, {'true' if c['isSharp'] else 'false'}⟩"
        )
        cm, ct, cr = row["uCert"]
        if kind == "tailLeLagrangeDmax":
            return f".tailLeLagrangeDmax {w['M']} ⟨{ew.fmt_rat(row['lamHi'])}, {ew.fmt_rat(row['lagBound'])}, {cert_s}, ⟨{cm}, {ct}, {ew.fmt_rat(cr)}⟩⟩"
        mc, kc, cc, dc = w["pdd"]
        return (
            f".tailLeLagrangePdd {w['M']} ⟨{w['Gp']}, {mc}, {kc}, {cc}, {dc}, "
            f"{ew.fmt_rat(row['lamHi'])}, {ew.fmt_rat(row['lagBound'])}, {cert_s}, ⟨{cm}, {ct}, {ew.fmt_rat(cr)}⟩⟩"
        )
    raise ValueError(f"Unknown N2 witness kind {kind}")


def fmt_stage2_witness_boost(
    w: Dict[str, Any], lmin_name: Dict[Tuple[Any, ...], str], lmout_name: Dict[Tuple[Any, ...], str]
) -> str:
    kind = w["kind"]
    if kind == "ign":
        return f".ign ({ew.fmt_stage2_witness(w['inner'], lmin_name, lmout_name)})"
    if kind == "t3wBoost":
        cuts_s = "[" + ", ".join(ew.fmt_rat(c) for c in w["cuts"]) + "]"
        return f".t3wBoost {cuts_s}"
    if kind == "rhoT3wBoostDmax":
        cuts_s = "[" + ", ".join(ew.fmt_rat(c) for c in w["cuts"]) + "]"
        return f".rhoT3wBoostDmax {w['M']} {cuts_s}"
    if kind == "rhoT3wBoostPdd":
        cuts_s = "[" + ", ".join(ew.fmt_rat(c) for c in w["cuts"]) + "]"
        mc, kc, cc, dc = w["pdd"]
        return f".rhoT3wBoostPdd {w['M']} {cuts_s} ⟨{w['Gp']}, {mc}, {kc}, {cc}, {dc}⟩"
    raise ValueError(f"Unknown Boost witness kind {kind}")


def fmt_cell_chain_boost(
    c: Dict[str, Any], lmin_name: Dict[Tuple[Any, ...], str], lmout_name: Dict[Tuple[Any, ...], str]
) -> str:
    mode_s = ".vor2D" if c["mode"] == "vor2D" else ".hkz3"

    def fmt_st(st: Dict[str, Any]) -> str:
        advs = []
        for adv in st["advances"]:
            s2s = ", ".join(f"({kk}, {fmt_stage2_witness_boost(w, lmin_name, lmout_name)})" for kk, w in adv["s2Certs"])
            advs.append(f"⟨{adv['jIdx']}, {adv['rppIdx']}, [{s2s}]⟩")
        return f"⟨{ew.fmt_stage_row(st['next'])}, [{', '.join(advs)}]⟩"

    rds_s = ", ".join(f"⟨{ew.fmt_rat(rd['B_mid'])}, [{', '.join(fmt_st(st) for st in rd['steps'])}]⟩" for rd in c["rounds"])
    sts_s = ", ".join(fmt_st(st) for st in c["steps"])
    return (
        f"⟨{mode_s}, {c['r']}, {c['a']}, {c['dCell']}, {c['sMax']}, {c['hwIdx']}, "
        f"{ew.fmt_stage_row(c['initStage'])}, [{rds_s}], [{sts_s}]⟩"
    )


def _collect_pools_from_region(
    reg: Dict[str, Any],
    lmin_pool: Dict[Tuple[Any, ...], Dict[str, Any]],
    lmout_pool: Dict[Tuple[Any, ...], Dict[str, Any]],
    calc_pool: Dict[str, Dict[str, Any]],
) -> None:
    def add_w(w: Dict[str, Any]) -> None:
        k = w["kind"]
        if k == "ign":
            wi = w["inner"]
            ki = wi["kind"]
            if ki in ("dmax", "pdd"):
                for s in wi["row"]["splitCerts"]:
                    lmin_pool[ew._lag_min_key(s["minC"])] = s["minC"]
                    lmout_pool[ew._lag_min_key(s["moutC"])] = s["moutC"]
                    lmin_pool[ew._lag_min_key(s["minE"])] = s["minE"]
                    lmout_pool[ew._lag_min_key(s["moutE"])] = s["moutE"]
            elif ki == "pddLadder":
                for bkt in wi["buckets"]:
                    for s in bkt["row"]["splitCerts"]:
                        lmin_pool[ew._lag_min_key(s["minC"])] = s["minC"]
                        lmout_pool[ew._lag_min_key(s["moutC"])] = s["moutC"]
                        lmin_pool[ew._lag_min_key(s["minE"])] = s["minE"]
                        lmout_pool[ew._lag_min_key(s["moutE"])] = s["moutE"]
        elif k in ("tailLeLagrangeDmax", "tailLeLagrangePdd"):
            c = w["row"]["cert"]
            for fld, pool in [("minC", lmin_pool), ("moutC", lmout_pool), ("minT", lmin_pool),
                              ("moutT", lmout_pool), ("minE", lmin_pool), ("moutE", lmout_pool)]:
                pool[ew._lag_min_key(c[fld])] = c[fld]

    for layer in reg["layers"]:
        for iv in layer["chains"]:
            for hw in iv["hwTable"]:
                if hw["mode"] != "tail_cut2":
                    calc_pool[hw["tag"]] = hw["calc"]
            for c in list(iv["cells"]) + [iv["overflowCell"]]:
                for rd in c["rounds"]:
                    for st in rd["steps"]:
                        for adv in st["advances"]:
                            for _, w in adv["s2Certs"]:
                                add_w(w)
                for st in c["steps"]:
                    for adv in st["advances"]:
                        for _, w in adv["s2Certs"]:
                            add_w(w)


def fmt_cell_chain_n2(
    c: Dict[str, Any], lmin_name: Dict[Tuple[Any, ...], str], lmout_name: Dict[Tuple[Any, ...], str]
) -> str:
    mode_s = ".vor2D" if c["mode"] == "vor2D" else ".hkz3"

    def fmt_st(st: Dict[str, Any]) -> str:
        advs = []
        for adv in st["advances"]:
            s2s = ", ".join(f"({kk}, {fmt_stage2_witness_n2(w, lmin_name, lmout_name)})" for kk, w in adv["s2Certs"])
            advs.append(f"⟨{adv['jIdx']}, {adv['rppIdx']}, [{s2s}]⟩")
        return f"⟨{ew.fmt_stage_row(st['next'])}, [{', '.join(advs)}]⟩"

    rds_s = ", ".join(f"⟨{ew.fmt_rat(rd['B_mid'])}, [{', '.join(fmt_st(st) for st in rd['steps'])}]⟩" for rd in c["rounds"])
    sts_s = ", ".join(fmt_st(st) for st in c["steps"])
    return (
        f"⟨{mode_s}, {c['r']}, {c['a']}, {c['dCell']}, {c['sMax']}, {c['hwIdx']}, "
        f"{ew.fmt_stage_row(c['initStage'])}, [{rds_s}], [{sts_s}]⟩"
    )


def fmt_interval_n2(
    iv: Dict[str, Any],
    calc_def_by_tag: Dict[str, str],
    lmin_name: Dict[Tuple[Any, ...], str],
    lmout_name: Dict[Tuple[Any, ...], str],
) -> str:
    hws = ", ".join(ew.fmt_hw_entry(h, calc_def_by_tag) for h in iv["hwTable"])
    rpps = ", ".join(fmt_rpp_n2_entry(r) for r in iv["rppTable"])
    cs = ", ".join(fmt_cell_chain_n2(c, lmin_name, lmout_name) for c in iv["cells"])
    ov = fmt_cell_chain_n2(iv["overflowCell"], lmin_name, lmout_name)
    return f"⟨{ew.fmt_rat(iv['lo'])}, {ew.fmt_rat(iv['hi'])}, [{hws}], [{rpps}], [{cs}], {ov}⟩"


def fmt_region_n2(
    reg: Dict[str, Any],
    calc_def_by_tag: Dict[str, str],
    lmin_name: Dict[Tuple[Any, ...], str],
    lmout_name: Dict[Tuple[Any, ...], str],
) -> str:
    ls = []
    for layer in reg["layers"]:
        chs = ", ".join(fmt_interval_n2(iv, calc_def_by_tag, lmin_name, lmout_name) for iv in layer["chains"])
        cl_s = "true" if layer["closeTailLe"] else "false"
        ls.append(f"⟨{layer['s_cut']}, {ew.fmt_rat(layer['w_cut'])}, {cl_s}, [{chs}]⟩")
    return f"⟨{ew.fmt_rat(reg['lo'])}, {ew.fmt_rat(reg['hi'])}, [{', '.join(ls)}]⟩"


def emit_k_n2_sharded(
    k: int,
    cfg: Dict[str, Any],
    b_target: Fraction,
    nq_floor: int,
    nq_cert: Tuple[int, int, Fraction],
    rounds_data: List[Dict[str, Any]],
    prime_certs: Dict[str, Dict[str, Any]],
    decide_tactic: str = "native_decide",
) -> List[Path]:
    n = cfg["n"]
    r_hi = cfg["r_hi"]
    d_base = cfg["D"]
    ew.BASE_LCM_D = d_base
    facs = cfg["facs"]
    genum_def = cfg["genum_def"]
    v5_def = cfg["v5_def"]
    v5_sound = cfg["v5_sound"]
    facs_s = "[" + ", ".join(f"({p}, {e})" for p, e in facs) + "]"
    written: List[Path] = []
    use_native = (decide_tactic == "native_decide")

    def _write_lean(path: Path, lines: Sequence[str]) -> None:
        if use_native:
            out: List[str] = []
            for ln in lines:
                if ln.strip() in ("module", "@[expose] public section"):
                    continue
                if ln.startswith("public import "):
                    ln = "import " + ln[len("public import "):]
                ln = ln.replace("by decide +kernel", "by native_decide")
                out.append(ln)
            path.write_text("\n".join(out), encoding="utf-8")
        else:
            path.write_text("\n".join(lines), encoding="utf-8")

    has_boost = any(rd.get("is_boost", False) for rd in rounds_data)
    boost_imp = ["public import LonelyRunner.Sieve.QuarticStage0Boost"] if has_boost else []
    boost_open = ["open LonelyRunner.QuarticStage0Boost"] if has_boost else []

    # 1. Shared base module `StagedCellsN2Delta{k}_Base.lean` (capN2_{n}, NQ_floor, facs, rounds metadata)
    base_mod = f"StagedCellsN2Delta{k}_Base"
    base_lines = [
        "module",
        "",
        "public import LonelyRunner.Sieve.QuarticN2Kernel",
        *boost_imp,
        "public import LonelyRunner.Sieve.RelationCapsSpecConeV5",
        "public import LonelyRunner.Sieve.GenumCapsN2",
        "",
        "@[expose] public section",
        "",
        f"namespace LonelyRunner.StagedCellsN2Delta{k}",
        "",
        "open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged",
        "open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling",
        "open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2",
        "open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore",
        "open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt",
        "open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge",
        "open LonelyRunner.QuarticN2Kernel LonelyRunner.RelationCapsSpecConeV5",
        *boost_open,
        "",
        f"def capN2_{n} (r a : ℕ) : ℕ :=",
        f"  min (RelationCapsSpecConeV5.{v5_def} r a)",
        f"    (capFromList GenumCapsN2.{genum_def} RelationCapsSpecConeV5.{v5_def} r a)",
        "",
        f"theorem hasCapSound_capN2_{n}",
        f"    (hgen : GenumCaps.HasRelationCellCaps {n} GenumCapsN2.{genum_def}) :",
        f"    HasCapSound {n} capN2_{n} :=",
        f"  hasCapSound_min RelationCapsSpecConeV5.{v5_sound}",
        f"    (hasCapSound_of_hasRelationCellCaps hgen RelationCapsSpecConeV5.{v5_sound})",
        "",
        f"def B_target_n2_{n} : ℚ := {ew.fmt_rat(b_target)}",
        f"def facs_n2_{n} : List (ℕ × ℕ) := {facs_s}",
        f"theorem facs_n2_{n}_ok : checkDvdFacs {d_base} facs_n2_{n} = true := by decide +kernel",
        f"def NQ_floor_n2_{n} : ℕ := {nq_floor}",
        f"def nqFloorCert_n2_{n} : RatLogCert := ⟨{nq_cert[0]}, {nq_cert[1]}, {ew.fmt_rat(nq_cert[2])}⟩",
        f"theorem nqFloorCert_n2_{n}_ok : checkRatLogCert 2 (({d_base} * NQ_floor_n2_{n} : ℕ) : ℚ) B_target_n2_{n} nqFloorCert_n2_{n} = true := by decide +kernel",
        f"def pddCtx_n2_{n} : Option (ℕ × List (ℕ × ℕ)) := some (NQ_floor_n2_{n}, facs_n2_{n})",
        "",
        "theorem checkWTailLayersN2_term_of_parts {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ}",
        "    {bPrior : Option ℚ} {B_scen B_lower : ℚ} {pddCtx : Option (ℕ × List (ℕ × ℕ))}",
        "    {regLo regHi : ℚ} {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}",
        "    {layer : WTailLayerN2} {rest : List WTailLayerN2}",
        "    (hs0 : layer.s_cut = 0)",
        "    (hsub : checkWSubCoverQ regLo (effRegHi regHi tailLeCtx) (layer.chains.map fun iv => (iv.lo, iv.hi)) = true)",
        "    (hch : layer.chains.all (checkWIntervalChainN2 n r_hi cap bPrior B_scen B_lower tailLeCtx geList pddCtx) = true) :",
        "    checkWTailLayersN2 n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi tailLeCtx geList (layer :: rest) = true := by",
        "  simp only [checkWTailLayersN2, hs0, ↓reduceIte, hsub, hch, Bool.and_true]",
        "",
        "theorem checkWTailLayersN2_tailLe_of_parts {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ}",
        "    {bPrior : Option ℚ} {B_scen B_lower : ℚ} {pddCtx : Option (ℕ × List (ℕ × ℕ))}",
        "    {regLo regHi : ℚ} {tailLeCtx : Option (ℕ × ℚ)} {geList : List (ℕ × ℚ)}",
        "    {layer : WTailLayerN2} {rest : List WTailLayerN2}",
        "    (hs0 : layer.s_cut ≠ 0) (hcl : layer.closeTailLe = true)",
        "    (hbnd : decide (1 ≤ layer.s_cut ∧ layer.s_cut ≤ n ∧ 0 ≤ layer.w_cut ∧ layer.w_cut ≤ 1 / 2) = true)",
        "    (hsub : checkWSubCoverQ regLo (effRegHi regHi (some (layer.s_cut, layer.w_cut)))",
        "      (layer.chains.map fun iv => (iv.lo, iv.hi)) = true)",
        "    (hch : layer.chains.all (checkWIntervalChainN2 n r_hi cap bPrior B_scen B_lower",
        "      (some (layer.s_cut, layer.w_cut)) geList pddCtx) = true)",
        "    (hrest : checkWTailLayersN2 n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi tailLeCtx",
        "      ((layer.s_cut, layer.w_cut) :: geList) rest = true) :",
        "    checkWTailLayersN2 n r_hi cap bPrior B_scen B_lower pddCtx regLo regHi tailLeCtx geList (layer :: rest) = true := by",
        "  simp only [checkWTailLayersN2, hs0, ↓reduceIte, hcl, hbnd, hsub, hch, hrest, Bool.and_true]",
        "",
        f"end LonelyRunner.StagedCellsN2Delta{k}",
        "",
    ]
    p_base = SIEVE_DIR / f"{base_mod}.lean"
    _write_lean(p_base, base_lines)
    written.append(p_base)

    # Remove stale shard files from any previous run
    for old_sh in SIEVE_DIR.glob(f"StagedCellsN2Delta{k}_Shard*.lean"):
        old_sh.unlink()

    # 2. Per-round size-bounded sharding (preserves ascending W order for `checkWCoverQuartic`!):
    #    - Coarse rounds: packed across 8 shared shards (Shard00..Shard07)
    #    - Non-final fine rounds: 2 contiguous regions per dedicated shard
    #    - Final `.anisoFull` round: 1 region per dedicated shard (keeps peak Lean RSS ~8-12 GB!)
    shard_rounds: List[List[Tuple[int, List[Dict[str, Any]]]]] = []
    round_shard_names: List[List[str]] = [[] for _ in range(len(rounds_data))]
    for r_idx, rd in enumerate(rounds_data):
        regs = rd["regions"]
        m_regs = len(regs)
        if not rd.get("is_fine", False):
            for i in range(0, m_regs, 3):
                s_idx = len(shard_rounds)
                shard_rounds.append([(r_idx, regs[i : i + 3])])
                round_shard_names[r_idx].append(f"shard_r{r_idx}_s{s_idx:02d}")
        elif not rd.get("is_final", False):
            for i in range(0, m_regs, 2):
                s_idx = len(shard_rounds)
                shard_rounds.append([(r_idx, regs[i : i + 2])])
                round_shard_names[r_idx].append(f"shard_r{r_idx}_s{s_idx:02d}")
        else:
            for i in range(m_regs):
                s_idx = len(shard_rounds)
                shard_rounds.append([(r_idx, [regs[i]])])
                round_shard_names[r_idx].append(f"shard_r{r_idx}_s{s_idx:02d}")

    n_total_shards = len(shard_rounds)

    # 3. Emit independent shard files `StagedCellsN2Delta{k}_Shard00..{n_total_shards-1:02d}.lean`
    #    For heavy shards (> 10 cells), sub-shard into `_Head` + `_C00.._C{m}` (<= 10 cells each) + thin `_Shard` wrapper
    #    so every Lean worker stays <= 3.5-4.5 GB RSS and compiles in ~2-5 min across 8 parallel cores!
    MAX_CELLS_PER_CHUNK = 64 if use_native else 8
    MAX_CHUNK_BYTES = 2_400_000 if use_native else 1_200_000
    SOLO_ITEM_BYTES = 1_200_000 if use_native else 500_000

    def _shard_header(imports: Sequence[str]) -> List[str]:
        return [
            "module",
            "",
            *[f"public import LonelyRunner.Sieve.{imp}" for imp in imports],
            "",
            "@[expose] public section",
            "",
            f"namespace LonelyRunner.StagedCellsN2Delta{k}",
            "",
            "open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged",
            "open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling",
            "open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore",
            "open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt",
            "open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge",
            "open LonelyRunner.QuarticN2Kernel",
            *boost_open,
            "",
            "set_option exponentiation.threshold 8192",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 0",
            "set_option Elab.async false",
            "set_option linter.all false",
            "",
        ]

    for s_idx in range(n_total_shards):
        mod_s = f"StagedCellsN2Delta{k}_Shard{s_idx:02d}"
        lmin_pool: Dict[Tuple[Any, ...], Dict[str, Any]] = {}
        lmout_pool: Dict[Tuple[Any, ...], Dict[str, Any]] = {}
        calc_pool: Dict[str, Dict[str, Any]] = {}
        total_cells_s = 0
        for _, regs in shard_rounds[s_idx]:
            for reg in regs:
                _collect_pools_from_region(reg, lmin_pool, lmout_pool, calc_pool)
                for layer in reg["layers"]:
                    for iv in layer["chains"]:
                        total_cells_s += len(iv["cells"])

        split_sub = (total_cells_s > 24) if use_native else (total_cells_s > MAX_CELLS_PER_CHUNK)

        # Build pool lines & lookup maps
        pool_lines: List[str] = []
        calc_def_by_tag: Dict[str, str] = {}
        for ci, (tag, cobj) in enumerate(sorted(calc_pool.items())):
            cname = f"calc_s{s_idx:02d}_{ci}"
            calc_def_by_tag[tag] = cname
            if cobj["is_pos"]:
                pool_lines.append(f"def {cname} : QuarticCalcPosCert := {e0._fmt_pos_cert_lean(cobj['cert'])}")
            else:
                pool_lines.append(f"def {cname} : QuarticCalcNegCert := {e0._fmt_neg_cert_lean(cobj['cert'])}")
        lmin_name: Dict[Tuple[Any, ...], str] = {}
        for li, (key, cobj) in enumerate(sorted(lmin_pool.items())):
            nm = f"lmin_s{s_idx:02d}_{li}"
            lmin_name[key] = nm
            pool_lines.append(f"def {nm} : LagrangeMinCert := {e0._fmt_lagrange_min_lean(cobj)}")
        lmout_name: Dict[Tuple[Any, ...], str] = {}
        for li, (key, cobj) in enumerate(sorted(lmout_pool.items())):
            nm = f"lmout_s{s_idx:02d}_{li}"
            lmout_name[key] = nm
            pool_lines.append(f"def {nm} : LagrangeMoutCert := {e0._fmt_lagrange_min_lean(cobj)}")
        pool_lines.append("")

        head_lines: List[str] = _shard_header([base_mod]) + pool_lines
        chunk_items: List[List[str]] = []  # each item is [def_line, theorem_line]
        wrap_lines: List[str] = []

        # Helper to route hw/rpp lines to head_lines (when split) or wrap_lines (when flat)
        hw_rpp_target = head_lines if split_sub else wrap_lines
        pub_pfx = "" if split_sub else "private "

        for r_idx, regs in shard_rounds[s_idx]:
            rd = rounds_data[r_idx]
            is_boost_rd = rd.get("is_boost", False)
            bp_s = "none" if rd["b_prior"] is None else f"(some {ew.fmt_rat(rd['b_prior'])})"
            bs_s = ew.fmt_rat(rd["b_scen"])
            br_s = ew.fmt_rat(rd["b_round"])
            sh_name = f"shard_r{r_idx}_s{s_idx:02d}"
            reg_names: List[str] = []
            for ri, reg in enumerate(regs):
                rname = f"reg_r{r_idx}_s{s_idx:02d}_{ri}"
                reg_names.append(rname)
                reg_lo_s = ew.fmt_rat(reg["lo"])
                reg_hi_s = ew.fmt_rat(reg["hi"])
                if is_boost_rd:
                    assert len(reg["layers"]) == 1, "Boosted rounds must have 1 uncut layer"
                    layer = reg["layers"][0]
                    lpfx = f"r{r_idx}_s{s_idx:02d}_{ri}_l0"
                    iv_names_b: List[str] = []
                    for ii, iv in enumerate(layer["chains"]):
                        pfx = f"{lpfx}_i{ii}"
                        lo_s = ew.fmt_rat(iv["lo"])
                        hi_s = ew.fmt_rat(iv["hi"])
                        hws_s = ", ".join(ew.fmt_hw_entry(h, calc_def_by_tag) for h in iv["hwTable"])
                        hw_rpp_target.append(f"def hw_{pfx} : List QuarticHWEntryIgnition := [{hws_s}]")
                        hw_rpp_target.append(
                            f"{pub_pfx}theorem hw_{pfx}_ok : hw_{pfx}.all (QuarticHWEntryIgnition.check {n} {lo_s} {hi_s} none) = true := by decide +kernel"
                        )
                        rpp_enames_b: List[str] = []
                        for ei, rpp_ent in enumerate(iv["rppTable"]):
                            enm = f"rpp_{pfx}_e{ei}"
                            rpp_enames_b.append(enm)
                            hw_rpp_target.append(f"def {enm} : QuarticRppEntryIgnition := {ew.fmt_rpp_entry(rpp_ent)}")
                            hw_rpp_target.append(
                                f"private theorem {enm}_ok : QuarticRppEntryIgnition.check {n} {lo_s} {hi_s} none {enm} = true := by decide +kernel"
                            )
                        hw_rpp_target.append(f"def rpp_{pfx} : List QuarticRppEntryIgnition := [{', '.join(rpp_enames_b)}]")
                        if not rpp_enames_b:
                            hw_rpp_target.append(
                                f"{pub_pfx}theorem rpp_{pfx}_ok : rpp_{pfx}.all (QuarticRppEntryIgnition.check {n} {lo_s} {hi_s} none) = true := rfl"
                            )
                        else:
                            hw_rpp_target.append(
                                f"{pub_pfx}theorem rpp_{pfx}_ok : rpp_{pfx}.all (QuarticRppEntryIgnition.check {n} {lo_s} {hi_s} none) = true := by"
                            )
                            hw_rpp_target.append(
                                f"  simp only [rpp_{pfx}, List.all_cons, List.all_nil, Bool.and_true, {', '.join(f'{enm}_ok' for enm in rpp_enames_b)}]"
                            )
                        cell_names_b: List[str] = []
                        for ci, cell in enumerate(iv["cells"]):
                            cnm = f"cell_{pfx}_c{ci}"
                            cell_names_b.append(cnm)
                            c_def = f"def {cnm} : QuarticCellChainBoostCert := {fmt_cell_chain_boost(cell, lmin_name, lmout_name)}"
                            c_thm = (
                                f"{pub_pfx}theorem {cnm}_ok : checkQuarticCellChainBoost {n} {lo_s} {hi_s} {bp_s} {bs_s} {br_s} pddCtx_n2_{n} hw_{pfx} rpp_{pfx} {cnm} = true := by decide +kernel"
                            )
                            if split_sub:
                                chunk_items.append([c_def, c_thm])
                            else:
                                wrap_lines.append(c_def)
                                wrap_lines.append(c_thm)
                        wrap_lines.append(f"def cells_{pfx} : List QuarticCellChainBoostCert := [{', '.join(cell_names_b)}]")
                        if not cell_names_b:
                            wrap_lines.append(
                                f"private theorem cells_{pfx}_ok : cells_{pfx}.all (checkQuarticCellChainBoost {n} {lo_s} {hi_s} {bp_s} {bs_s} {br_s} pddCtx_n2_{n} hw_{pfx} rpp_{pfx}) = true := rfl"
                            )
                        else:
                            wrap_lines.append(
                                f"private theorem cells_{pfx}_ok : cells_{pfx}.all (checkQuarticCellChainBoost {n} {lo_s} {hi_s} {bp_s} {bs_s} {br_s} pddCtx_n2_{n} hw_{pfx} rpp_{pfx}) = true := by"
                            )
                            wrap_lines.append(
                                f"  simp only [cells_{pfx}, List.all_cons, List.all_nil, Bool.and_true, {', '.join(f'{cnm}_ok' for cnm in cell_names_b)}]"
                            )
                        ov_def = f"def ov_{pfx} : QuarticCellChainBoostCert := {fmt_cell_chain_boost(iv['overflowCell'], lmin_name, lmout_name)}"
                        ov_thm = (
                            f"{pub_pfx}theorem ov_{pfx}_ok : checkQuarticCellChainBoost {n} {lo_s} {hi_s} {bp_s} {bs_s} {br_s} pddCtx_n2_{n} hw_{pfx} rpp_{pfx} ov_{pfx} = true := by decide +kernel"
                        )
                        if split_sub:
                            chunk_items.append([ov_def, ov_thm])
                        else:
                            wrap_lines.append(ov_def)
                            wrap_lines.append(ov_thm)
                        iv_nm = f"iv_{pfx}"
                        iv_names_b.append(iv_nm)
                        wrap_lines.append(f"def {iv_nm} : WIntervalChainBoost := ⟨{lo_s}, {hi_s}, hw_{pfx}, rpp_{pfx}, cells_{pfx}, ov_{pfx}⟩")
                        wrap_lines.append(
                            f"private theorem cov_{pfx}_ok : checkCapCoverBoost {n} {r_hi} capN2_{n} {iv_nm} = true := by decide +kernel"
                        )
                        wrap_lines.append(
                            f"private theorem {iv_nm}_ok : checkWIntervalChainBoost {n} {r_hi} capN2_{n} {bp_s} {bs_s} {br_s} none none pddCtx_n2_{n} {iv_nm} = true :="
                        )
                        wrap_lines.append(
                            f"  checkWIntervalChainBoost_of_parts (by decide +kernel) hw_{pfx}_ok rpp_{pfx}_ok cov_{pfx}_ok cells_{pfx}_ok ov_{pfx}_ok"
                        )
                    wrap_lines.append(f"def {rname} : WRegionBoost := ⟨{reg_lo_s}, {reg_hi_s}, [{', '.join(iv_names_b)}]⟩")
                    wrap_lines.append(
                        f"private theorem sub_{rname}_ok : checkWSubCoverQ {reg_lo_s} {reg_hi_s} ({rname}.chains.map fun iv => (iv.lo, iv.hi)) = true := by decide +kernel"
                    )
                    wrap_lines.append(
                        f"private theorem chs_{rname}_ok : {rname}.chains.all (checkWIntervalChainBoost {n} {r_hi} capN2_{n} {bp_s} {bs_s} {br_s} none none pddCtx_n2_{n}) = true := by"
                    )
                    wrap_lines.append(
                        f"  simp only [{rname}, List.all_cons, List.all_nil, Bool.and_true, {', '.join(f'{inm}_ok' for inm in iv_names_b)}]"
                    )
                    wrap_lines.append(
                        f"private theorem {rname}_ok : checkWRegionBoost {n} {r_hi} capN2_{n} {bp_s} {bs_s} {br_s} pddCtx_n2_{n} {rname} = true :="
                    )
                    wrap_lines.append(f"  checkWRegionBoost_of_parts sub_{rname}_ok chs_{rname}_ok")
                    continue
                ge_accum: List[Tuple[int, Fraction]] = []
                lay_metas: List[Dict[str, Any]] = []
                for li, layer in enumerate(reg["layers"]):
                    lpfx = f"r{r_idx}_s{s_idx:02d}_{ri}_l{li}"
                    s_cut = layer["s_cut"]
                    w_cut = layer["w_cut"]
                    close_tl = layer["closeTailLe"]
                    w_cut_s = ew.fmt_rat(w_cut)
                    cl_s = "true" if close_tl else "false"
                    tl_s = f"(some ({s_cut}, {w_cut_s}))" if (s_cut != 0 and close_tl) else "none"
                    ge_s = "[" + ", ".join(f"({sc}, {ew.fmt_rat(wc)})" for sc, wc in ge_accum) + "]"
                    iv_names: List[str] = []
                    for ii, iv in enumerate(layer["chains"]):
                        pfx = f"{lpfx}_i{ii}"
                        lo_s = ew.fmt_rat(iv["lo"])
                        hi_s = ew.fmt_rat(iv["hi"])
                        # 1. HW table
                        hws_s = ", ".join(ew.fmt_hw_entry(h, calc_def_by_tag) for h in iv["hwTable"])
                        hw_rpp_target.append(f"def hw_{pfx} : List QuarticHWEntryIgnition := [{hws_s}]")
                        hw_rpp_target.append(
                            f"{pub_pfx}theorem hw_{pfx}_ok : hw_{pfx}.all (QuarticHWEntryIgnition.check {n} {lo_s} {hi_s} {tl_s}) = true := by decide +kernel"
                        )
                        # 2. Per-entry R++ table
                        rpp_enames: List[str] = []
                        for ei, rpp_ent in enumerate(iv["rppTable"]):
                            enm = f"rpp_{pfx}_e{ei}"
                            rpp_enames.append(enm)
                            hw_rpp_target.append(f"def {enm} : QuarticRppN2Entry := {fmt_rpp_n2_entry(rpp_ent)}")
                            hw_rpp_target.append(
                                f"private theorem {enm}_ok : QuarticRppN2Entry.check {n} {lo_s} {hi_s} {ge_s} {enm} = true := by decide +kernel"
                            )
                        hw_rpp_target.append(f"def rpp_{pfx} : List QuarticRppN2Entry := [{', '.join(rpp_enames)}]")
                        if not rpp_enames:
                            hw_rpp_target.append(
                                f"{pub_pfx}theorem rpp_{pfx}_ok : rpp_{pfx}.all (QuarticRppN2Entry.check {n} {lo_s} {hi_s} {ge_s}) = true := rfl"
                            )
                        else:
                            hw_rpp_target.append(
                                f"{pub_pfx}theorem rpp_{pfx}_ok : rpp_{pfx}.all (QuarticRppN2Entry.check {n} {lo_s} {hi_s} {ge_s}) = true := by"
                            )
                            hw_rpp_target.append(
                                f"  simp only [rpp_{pfx}, List.all_cons, List.all_nil, Bool.and_true, {', '.join(f'{enm}_ok' for enm in rpp_enames)}]"
                            )
                        # 3. Per-cell chains
                        cell_names: List[str] = []
                        for ci, cell in enumerate(iv["cells"]):
                            cnm = f"cell_{pfx}_c{ci}"
                            cell_names.append(cnm)
                            c_def = f"def {cnm} : QuarticCellChainN2Cert := {fmt_cell_chain_n2(cell, lmin_name, lmout_name)}"
                            c_thm = (
                                f"{pub_pfx}theorem {cnm}_ok : checkQuarticCellChainN2 {n} {lo_s} {hi_s} {bp_s} {bs_s} {br_s} {tl_s} {ge_s} pddCtx_n2_{n} hw_{pfx} rpp_{pfx} {cnm} = true := by decide +kernel"
                            )
                            if split_sub:
                                chunk_items.append([c_def, c_thm])
                            else:
                                wrap_lines.append(c_def)
                                wrap_lines.append(c_thm)
                        wrap_lines.append(f"def cells_{pfx} : List QuarticCellChainN2Cert := [{', '.join(cell_names)}]")
                        if not cell_names:
                            wrap_lines.append(
                                f"private theorem cells_{pfx}_ok : cells_{pfx}.all (checkQuarticCellChainN2 {n} {lo_s} {hi_s} {bp_s} {bs_s} {br_s} {tl_s} {ge_s} pddCtx_n2_{n} hw_{pfx} rpp_{pfx}) = true := rfl"
                            )
                        else:
                            wrap_lines.append(
                                f"private theorem cells_{pfx}_ok : cells_{pfx}.all (checkQuarticCellChainN2 {n} {lo_s} {hi_s} {bp_s} {bs_s} {br_s} {tl_s} {ge_s} pddCtx_n2_{n} hw_{pfx} rpp_{pfx}) = true := by"
                            )
                            wrap_lines.append(
                                f"  simp only [cells_{pfx}, List.all_cons, List.all_nil, Bool.and_true, {', '.join(f'{cnm}_ok' for cnm in cell_names)}]"
                            )
                        # 4. Overflow cell & interval assembly
                        ov_def = f"def ov_{pfx} : QuarticCellChainN2Cert := {fmt_cell_chain_n2(iv['overflowCell'], lmin_name, lmout_name)}"
                        ov_thm = (
                            f"{pub_pfx}theorem ov_{pfx}_ok : checkQuarticCellChainN2 {n} {lo_s} {hi_s} {bp_s} {bs_s} {br_s} {tl_s} {ge_s} pddCtx_n2_{n} hw_{pfx} rpp_{pfx} ov_{pfx} = true := by decide +kernel"
                        )
                        if split_sub:
                            chunk_items.append([ov_def, ov_thm])
                        else:
                            wrap_lines.append(ov_def)
                            wrap_lines.append(ov_thm)
                        iv_nm = f"iv_{pfx}"
                        iv_names.append(iv_nm)
                        wrap_lines.append(f"def {iv_nm} : WIntervalChainN2 := ⟨{lo_s}, {hi_s}, hw_{pfx}, rpp_{pfx}, cells_{pfx}, ov_{pfx}⟩")
                        wrap_lines.append(
                            f"private theorem cov_{pfx}_ok : checkCapCoverN2 {n} {r_hi} capN2_{n} {iv_nm} = true := by decide +kernel"
                        )
                        wrap_lines.append(
                            f"private theorem {iv_nm}_ok : checkWIntervalChainN2 {n} {r_hi} capN2_{n} {bp_s} {bs_s} {br_s} {tl_s} {ge_s} pddCtx_n2_{n} {iv_nm} = true :="
                        )
                        wrap_lines.append(
                            f"  checkWIntervalChainN2_of_parts hw_{pfx}_ok rpp_{pfx}_ok cov_{pfx}_ok cells_{pfx}_ok ov_{pfx}_ok"
                        )
                    # Layer def + subcover + chain list
                    lay_nm = f"lay_{lpfx}"
                    wrap_lines.append(f"def {lay_nm} : WTailLayerN2 := ⟨{s_cut}, {w_cut_s}, {cl_s}, [{', '.join(iv_names)}]⟩")
                    wrap_lines.append(
                        f"private theorem sub_{lpfx}_ok : checkWSubCoverQ {reg_lo_s} (effRegHi {reg_hi_s} {tl_s}) ({lay_nm}.chains.map fun iv => (iv.lo, iv.hi)) = true := by decide +kernel"
                    )
                    wrap_lines.append(
                        f"private theorem chs_{lpfx}_ok : {lay_nm}.chains.all (checkWIntervalChainN2 {n} {r_hi} capN2_{n} {bp_s} {bs_s} {br_s} {tl_s} {ge_s} pddCtx_n2_{n}) = true := by"
                    )
                    wrap_lines.append(
                        f"  simp only [{lay_nm}, List.all_cons, List.all_nil, Bool.and_true, {', '.join(f'{inm}_ok' for inm in iv_names)}]"
                    )
                    if s_cut != 0 and close_tl:
                        wrap_lines.append(
                            f"private theorem bnd_{lpfx}_ok : decide (1 ≤ {lay_nm}.s_cut ∧ {lay_nm}.s_cut ≤ {n} ∧ 0 ≤ {lay_nm}.w_cut ∧ {lay_nm}.w_cut ≤ 1 / 2) = true := by decide +kernel"
                        )
                    lay_metas.append({
                        "lpfx": lpfx, "lay_nm": lay_nm, "s_cut": s_cut, "close_tl": close_tl, "ge_s": ge_s,
                    })
                    if s_cut != 0 and close_tl:
                        ge_accum = [(s_cut, w_cut)] + ge_accum
                # Combine layers backwards into region theorem
                lay_nms = [m["lay_nm"] for m in lay_metas]
                wrap_lines.append(f"def {rname} : WRegionN2 := ⟨{reg_lo_s}, {reg_hi_s}, [{', '.join(lay_nms)}]⟩")
                for li in reversed(range(len(lay_metas))):
                    lm = lay_metas[li]
                    sub_lays = ", ".join(lay_nms[li:])
                    tnm = f"tail_{rname}_{li}_ok"
                    if lm["s_cut"] == 0:
                        wrap_lines.append(
                            f"private theorem {tnm} : checkWTailLayersN2 {n} {r_hi} capN2_{n} {bp_s} {bs_s} {br_s} pddCtx_n2_{n} {reg_lo_s} {reg_hi_s} none {lm['ge_s']} [{sub_lays}] = true :="
                        )
                        wrap_lines.append(f"  checkWTailLayersN2_term_of_parts rfl sub_{lm['lpfx']}_ok chs_{lm['lpfx']}_ok")
                    else:
                        wrap_lines.append(
                            f"private theorem {tnm} : checkWTailLayersN2 {n} {r_hi} capN2_{n} {bp_s} {bs_s} {br_s} pddCtx_n2_{n} {reg_lo_s} {reg_hi_s} none {lm['ge_s']} [{sub_lays}] = true :="
                        )
                        wrap_lines.append(
                            f"  checkWTailLayersN2_tailLe_of_parts (by decide) rfl bnd_{lm['lpfx']}_ok sub_{lm['lpfx']}_ok chs_{lm['lpfx']}_ok tail_{rname}_{li + 1}_ok"
                        )
                wrap_lines.append(
                    f"private theorem {rname}_ok : checkWRegionN2 {n} {r_hi} capN2_{n} {bp_s} {bs_s} {br_s} pddCtx_n2_{n} {rname} = true := tail_{rname}_0_ok"
                )
            if is_boost_rd:
                wrap_lines.append(f"def {sh_name} : BoostedShard := ⟨[{', '.join(reg_names)}]⟩")
                if not reg_names:
                    wrap_lines.append(
                        f"theorem {sh_name}_ok : {sh_name}.check {n} {r_hi} capN2_{n} {bp_s} {bs_s} {br_s} pddCtx_n2_{n} = true := by decide +kernel"
                    )
                else:
                    wrap_lines.append(
                        f"theorem {sh_name}_ok : {sh_name}.check {n} {r_hi} capN2_{n} {bp_s} {bs_s} {br_s} pddCtx_n2_{n} = true := by"
                    )
                    wrap_lines.append(
                        f"  simp only [BoostedShard.check, {sh_name}, List.all_cons, List.all_nil, Bool.and_true, {', '.join(f'{rn}_ok' for rn in reg_names)}]"
                    )
            else:
                wrap_lines.append(f"def {sh_name} : N2Shard := ⟨[{', '.join(reg_names)}]⟩")
                if not reg_names:
                    wrap_lines.append(
                        f"theorem {sh_name}_ok : {sh_name}.check {n} {r_hi} capN2_{n} {bp_s} {bs_s} {br_s} pddCtx_n2_{n} = true := by decide +kernel"
                    )
                else:
                    wrap_lines.append(
                        f"theorem {sh_name}_ok : {sh_name}.check {n} {r_hi} capN2_{n} {bp_s} {bs_s} {br_s} pddCtx_n2_{n} = true := by"
                    )
                    wrap_lines.append(f"  simp only [N2Shard.check, {sh_name}, List.all_cons, List.all_nil, Bool.and_true, {', '.join(f'{rn}_ok' for rn in reg_names)}]")
            wrap_lines.append("")

        if not split_sub:
            full_lines = head_lines + wrap_lines + [f"end LonelyRunner.StagedCellsN2Delta{k}", ""]
            p_sh = SIEVE_DIR / f"{mod_s}.lean"
            _write_lean(p_sh, full_lines)
            written.append(p_sh)
        else:
            # 3a. Emit `_Head.lean`
            mod_head = f"{mod_s}_Head"
            p_head = SIEVE_DIR / f"{mod_head}.lean"
            _write_lean(p_head, head_lines + [f"end LonelyRunner.StagedCellsN2Delta{k}", ""])
            written.append(p_head)
            # 3b. Emit `_C00.._C{m}.lean` chunks (byte-aware: <= 8 cells, <= 1.2 MB; >500 KB items solo!)
            packed_chunks: List[List[List[str]]] = []
            cur_chunk: List[List[str]] = []
            cur_bytes = 0
            for item in chunk_items:
                item_bytes = sum(len(s) for s in item)
                if item_bytes > SOLO_ITEM_BYTES:
                    if cur_chunk:
                        packed_chunks.append(cur_chunk)
                        cur_chunk = []
                        cur_bytes = 0
                    packed_chunks.append([item])
                else:
                    if cur_chunk and (len(cur_chunk) >= MAX_CELLS_PER_CHUNK or cur_bytes + item_bytes > MAX_CHUNK_BYTES):
                        packed_chunks.append(cur_chunk)
                        cur_chunk = []
                        cur_bytes = 0
                    cur_chunk.append(item)
                    cur_bytes += item_bytes
            if cur_chunk:
                packed_chunks.append(cur_chunk)
            chunk_mods: List[str] = []
            for b_idx, ch_items in enumerate(packed_chunks):
                mod_c = f"{mod_s}_C{b_idx:02d}"
                chunk_mods.append(mod_c)
                c_lines = _shard_header([mod_head])
                for item in ch_items:
                    c_lines.extend(item)
                c_lines += ["", f"end LonelyRunner.StagedCellsN2Delta{k}", ""]
                p_c = SIEVE_DIR / f"{mod_c}.lean"
                _write_lean(p_c, c_lines)
                written.append(p_c)
            # 3c. Emit thin wrapper `Shard{s_idx:02d}.lean`
            w_lines = _shard_header([mod_head] + chunk_mods) + wrap_lines + [f"end LonelyRunner.StagedCellsN2Delta{k}", ""]
            p_sh = SIEVE_DIR / f"{mod_s}.lean"
            _write_lean(p_sh, w_lines)
            written.append(p_sh)

    # 4. Emit thin aggregator `StagedCellsN2Delta{k}.lean`
    agg_lines: List[str] = [
        "module",
        "",
        f"public import LonelyRunner.Sieve.{base_mod}",
        *[f"public import LonelyRunner.Sieve.StagedCellsN2Delta{k}_Shard{s_idx:02d}" for s_idx in range(n_total_shards)],
        "",
        "@[expose] public section",
        "",
        f"/-! # 100%-Sound Pure-Kernel Wave N2 Certificate (`k = {k}`, `n = {n}`, `B_target = {float(b_target):.2f}`) -/",
        "",
        f"namespace LonelyRunner.StagedCellsN2Delta{k}",
        "",
        "open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged",
        "open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling",
        "open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2",
        "open LonelyRunner.ColoopLambdaShift LonelyRunner.QuarticSharpCore",
        "open LonelyRunner.QuarticFlagDispatch LonelyRunner.QuarticFlagDispatchExt",
        "open LonelyRunner.QuarticColoopBridge LonelyRunner.QuarticIgnitionBridge",
        "open LonelyRunner.QuarticN2Kernel LonelyRunner.RelationCapsSpecConeV5",
        *boost_open,
        "",
        "set_option maxRecDepth 200000",
        "set_option Elab.async false",
        "",
    ]
    boost_indices = [i for i, rd in enumerate(rounds_data) if rd.get("is_boost", False)]
    n2_indices = [i for i, rd in enumerate(rounds_data) if not rd.get("is_boost", False)]
    if boost_indices:
        assert boost_indices == list(range(len(boost_indices))), "Boosted rounds must be contiguous at the start"
    for r_idx, rd in enumerate(rounds_data):
        is_b = rd.get("is_boost", False)
        bs_s = ew.fmt_rat(rd["b_scen"])
        br_s = ew.fmt_rat(rd["b_round"])
        bp_s = "none" if rd["b_prior"] is None else f"(some {ew.fmt_rat(rd['b_prior'])})"
        sh_names = round_shard_names[r_idx]
        sh_list = ", ".join(sh_names)
        rd_ty = "BoostedShardedRound" if is_b else "N2ShardedRound"
        rd_val = "BoostedShardedRoundValid" if is_b else "N2ShardedRoundValid"
        agg_lines.append(f"def round_n2_{n}_{r_idx} : {rd_ty} := ⟨{r_hi}, {bs_s}, {br_s}, [{sh_list}]⟩")
        agg_lines.append(
            f"theorem round_n2_{n}_{r_idx}_cover_ok : checkWCoverQuartic {n} (round_n2_{n}_{r_idx}.allRegions.map fun reg => (reg.lo, reg.hi)) = true := by decide +kernel"
        )
        agg_lines.append(
            f"theorem round_n2_{n}_{r_idx}_valid : {rd_val} {n} capN2_{n} pddCtx_n2_{n} {bp_s} round_n2_{n}_{r_idx} := by"
        )
        agg_lines.append(f"  refine ⟨by decide, by decide, by decide +kernel, round_n2_{n}_{r_idx}_cover_ok, fun sh hsh => ?_⟩")
        agg_lines.append(f"  simp only [round_n2_{n}_{r_idx}, List.mem_cons, List.not_mem_nil, or_false] at hsh")
        if len(sh_names) == 1:
            agg_lines.append(f"  subst hsh; exact {sh_names[0]}_ok")
        else:
            agg_lines.append(f"  rcases hsh with {' | '.join(['rfl'] * len(sh_names))}")
            for snm in sh_names:
                agg_lines.append(f"  · exact {snm}_ok")
        agg_lines.append("")

    if boost_indices:
        b_ign_val = rounds_data[boost_indices[-1]]["b_round"]
        agg_lines.append(f"def B_ign_n2_{n} : ℚ := {ew.fmt_rat(b_ign_val)}")
        brd_list = ", ".join(f"round_n2_{n}_{r_idx}" for r_idx in boost_indices)
        agg_lines.append(f"def rounds_boost_{n} : List BoostedShardedRound := [{brd_list}]")
        agg_lines.append(
            f"theorem rounds_boost_{n}_valid : BoostedLadderValid {n} capN2_{n} pddCtx_n2_{n} B_ign_n2_{n} none rounds_boost_{n} :="
        )
        bnest = "le_rfl"
        for r_idx in reversed(boost_indices):
            bnest = f"⟨round_n2_{n}_{r_idx}_valid, {bnest}⟩"
        agg_lines.append(f"  {bnest}")
        agg_lines.append("")
        nrd_list = ", ".join(f"round_n2_{n}_{r_idx}" for r_idx in n2_indices)
        agg_lines.append(f"def rounds_n2_{n} : List N2ShardedRound := [{nrd_list}]")
        agg_lines.append(
            f"theorem rounds_n2_{n}_valid : N2ShardedLadderValid {n} capN2_{n} pddCtx_n2_{n} B_target_n2_{n} (some B_ign_n2_{n}) rounds_n2_{n} :="
        )
        nnest = "le_rfl"
        for r_idx in reversed(n2_indices):
            nnest = f"⟨round_n2_{n}_{r_idx}_valid, {nnest}⟩"
        agg_lines.append(f"  {nnest}")
        agg_lines.append("")
    else:
        rd_list = ", ".join(f"round_n2_{n}_{r_idx}" for r_idx in range(len(rounds_data)))
        agg_lines.append(f"def rounds_n2_{n} : List N2ShardedRound := [{rd_list}]")
        agg_lines.append(
            f"theorem rounds_n2_{n}_valid : N2ShardedLadderValid {n} capN2_{n} pddCtx_n2_{n} B_target_n2_{n} none rounds_n2_{n} :="
        )
        nest = "le_rfl"
        for r_idx in reversed(range(len(rounds_data))):
            nest = f"⟨round_n2_{n}_{r_idx}_valid, {nest}⟩"
        agg_lines.append(f"  {nest}")
        agg_lines.append("")

    # NQ floor lemma & generic of_primeCert endpoints
    agg_lines += [
        f"private theorem nqFloor_n2_{n}_le_prod (pc : W17QuarticPrimeCert)",
        f"    (hpcD : pc.D = {d_base}) (hB : B_target_n2_{n} ≤ pc.B_cert) (hchk : pc.check = true) :",
        f"    NQ_floor_n2_{n} ≤ pc.primes.prod := by",
        f"  have hlt1 : Real.log (({d_base} * NQ_floor_n2_{n} : ℕ) : ℝ) < (B_target_n2_{n} : ℝ) := by",
        f"    have h := Staged.half_mul_log_lt_of_checkRatLogCert nqFloorCert_n2_{n}_ok; simpa using h",
        "  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hchk",
        "  have hprod : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by simpa using List.prod_toFinset id hpc.1",
        f"  have hgt : (B_target_n2_{n} : ℝ) < Real.log (({d_base} * pc.primes.prod : ℕ) : ℝ) := by",
        "    have h1 := lt_of_le_of_lt (Rat.cast_le (K := ℝ).mpr hB) hpc.2.2.2; rwa [hpcD, hprod] at h1",
        f"  have hlog_lt : Real.log (({d_base} * NQ_floor_n2_{n} : ℕ) : ℝ) < Real.log (({d_base} * pc.primes.prod : ℕ) : ℝ) := lt_trans hlt1 hgt",
        f"  have hpos1 : (0 : ℝ) < (({d_base} * NQ_floor_n2_{n} : ℕ) : ℝ) := by unfold NQ_floor_n2_{n}; positivity",
        f"  have hpos2 : (0 : ℝ) < (({d_base} * pc.primes.prod : ℕ) : ℝ) := by",
        "    by_contra hle; push Not at hle",
        f"    have h0 : (({d_base} * pc.primes.prod : ℕ) : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)",
        f"    rw [h0, Real.log_zero] at hgt; have hbp : (0 : ℝ) < (B_target_n2_{n} : ℝ) := by unfold B_target_n2_{n}; norm_num",
        "    linarith",
        f"  have hmul_lt : (({d_base} * NQ_floor_n2_{n} : ℕ) : ℝ) < (({d_base} * pc.primes.prod : ℕ) : ℝ) := by",
        "    by_contra hle; push Not at hle; linarith [Real.log_le_log hpos2 hle]",
        f"  have hmul_nat : {d_base} * NQ_floor_n2_{n} < {d_base} * pc.primes.prod := by exact_mod_cast hmul_lt",
        "  exact le_of_lt (Nat.lt_of_mul_lt_mul_left hmul_nat)",
        "",
        f"theorem lonelyRunnerPosInt_N2_{n}_of_primeCert",
        f"    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))",
        f"    (hgen : GenumCaps.HasRelationCellCaps {n} GenumCapsN2.{genum_def})",
        "    (pc : W17QuarticPrimeCert)",
        f"    (hpcD : pc.D = {d_base})",
        f"    (hB_cert : B_target_n2_{n} ≤ pc.B_cert)",
        "    (hprime : pc.check = true)",
        f"    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)",
        f"    (hq : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :",
        f"    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=",
        *(
            [
                f"  lonelyRunnerPosInt_of_boost_then_n2_primeCert (by omega) hprev capN2_{n} (hasCapSound_capN2_{n} hgen)",
                f"    rounds_boost_{n} rounds_n2_{n} B_ign_n2_{n} B_target_n2_{n} pc facs_n2_{n} hprime (hpcD ▸ facs_n2_{n}_ok) hB_cert",
                f"    (boostedLadderValid_mono_pdd (nqFloor_n2_{n}_le_prod pc hpcD hB_cert hprime) rounds_boost_{n}_valid)",
                f"    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_{n}_le_prod pc hpcD hB_cert hprime) rounds_n2_{n}_valid)",
                "    hD hq",
            ]
            if boost_indices
            else [
                f"  lonelyRunnerPosInt_N2_of_primeCert (by omega) hprev capN2_{n} (hasCapSound_capN2_{n} hgen)",
                f"    rounds_n2_{n} B_target_n2_{n} pc facs_n2_{n} hprime (hpcD ▸ facs_n2_{n}_ok) hB_cert",
                f"    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_{n}_le_prod pc hpcD hB_cert hprime) rounds_n2_{n}_valid)",
                "    hD hq",
            ]
        ),
        "",
        f"theorem lonelyRunnerPosInt_N2_{n}_of_primeCert_noImproper",
        f"    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))",
        f"    (hgen : GenumCaps.HasRelationCellCaps {n} GenumCapsN2.{genum_def})",
        "    (pc : W17QuarticPrimeCert)",
        f"    (hpcD : pc.D = {d_base})",
        f"    (hB_cert : B_target_n2_{n} ≤ pc.B_cert)",
        "    (hprime : pc.check = true)",
        f"    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)",
        f"    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin {n} → ℕ, ¬ isImproper ({n} + 1) q w) :",
        f"    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=",
        *(
            [
                f"  lonelyRunnerPosInt_of_boost_then_n2_primeCert_noImproper (by omega) hprev capN2_{n} (hasCapSound_capN2_{n} hgen)",
                f"    rounds_boost_{n} rounds_n2_{n} B_ign_n2_{n} B_target_n2_{n} pc facs_n2_{n} hprime (hpcD ▸ facs_n2_{n}_ok) hB_cert",
                f"    (boostedLadderValid_mono_pdd (nqFloor_n2_{n}_le_prod pc hpcD hB_cert hprime) rounds_boost_{n}_valid)",
                f"    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_{n}_le_prod pc hpcD hB_cert hprime) rounds_n2_{n}_valid)",
                "    hD hnoImp",
            ]
            if boost_indices
            else [
                f"  lonelyRunnerPosInt_N2_of_primeCert_noImproper (by omega) hprev capN2_{n} (hasCapSound_capN2_{n} hgen)",
                f"    rounds_n2_{n} B_target_n2_{n} pc facs_n2_{n} hprime (hpcD ▸ facs_n2_{n}_ok) hB_cert",
                f"    (n2ShardedLadderValid_mono_pdd (nqFloor_n2_{n}_le_prod pc hpcD hB_cert hprime) rounds_n2_{n}_valid)",
                "    hD hnoImp",
            ]
        ),
        "",
    ]

    # Concrete primeCert endpoints
    for label, pcd in prime_certs.items():
        ps_s = "[" + ", ".join(str(p) for p in pcd["primes"]) + "]"
        p_def = f"primes_n2_{n}_{label}"
        pc_def = f"primeCert_n2_{n}_{label}"
        agg_lines += [
            f"def {p_def} : List ℕ := {ps_s}",
            f"def {pc_def} : W17QuarticPrimeCert :=",
            f"  ⟨{pcd['D']}, {ew.fmt_rat(pcd['B_cert'])}, {p_def}, {pcd['m_c']}, {pcd['k_c']}, {pcd['c_c']}, {pcd['d_c']}, {pcd['modulus']}⟩",
            f"theorem {pc_def}_ok : {pc_def}.check = true := by decide +kernel",
            f"theorem lonelyRunnerPosInt_N2_{n}_{label}",
            f"    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))",
            f"    (hgen : GenumCaps.HasRelationCellCaps {n} GenumCapsN2.{genum_def})",
            f"    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → {d_base} ∣ speedProd v)",
            f"    (hq : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ {p_def}.toFinset, q ∣ speedProd v) :",
            f"    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=",
            f"  lonelyRunnerPosInt_N2_{n}_of_primeCert hprev hgen {pc_def} rfl le_rfl {pc_def}_ok hD hq",
            "",
        ]

    agg_lines += [f"end LonelyRunner.StagedCellsN2Delta{k}", ""]
    p_agg = SIEVE_DIR / f"StagedCellsN2Delta{k}.lean"
    _write_lean(p_agg, agg_lines)
    written.append(p_agg)
    return written


def emit_for_k(k: int, b_target_override: Optional[float], workers: int, decide_tactic: str = "native_decide") -> None:
    t0 = time.time()
    cfg = K_CONFIGS[k]
    n = cfg["n"]
    r_hi = cfg["r_hi"]
    d_base = cfg["D"]
    ew.BASE_LCM_D = d_base
    facs = cfg["facs"]
    b_target = Fraction(int(round(b_target_override * 100)), 100) if b_target_override is not None else cfg["b_target"]
    _, active_cells = build_n2_caps(n, r_hi)
    calc_table = e0.synthesize_calc_table_for_n(n)
    pdd_losses = {c: ps.pdd_loss_log(d_base, c) for c in range(2, n + 1)}
    nq_floor, nq_cert = compute_nq_floor(d_base, b_target)
    print(f"[N2 k={k} n={n}] r_hi={r_hi} active_cells={len(active_cells)} B_target={float(b_target):.2f} NQ_floor={nq_floor:.3e}", flush=True)

    # Multi-round descending-B ladder (coarse `.ign` -> fine `.ign` -> fine `.anisoFull` delta rounds)
    pending_targets: List[Tuple[Fraction, bool, bool]] = (
        [(b, False, False) for b in cfg["ladder_mids"]]
        + [(b, True, False) for b in cfg["fine_ign_mids"]]
        + [(b, True, True) for b in cfg.get("aniso_mids", [])]
        + [(b_target, True, True)]
    )
    rounds_data: List[Dict[str, Any]] = []
    b_prior: Optional[Fraction] = None
    w_cap = max(1, min(8, workers))

    while pending_targets:
        b_rd, is_fine_grid, is_final = pending_targets[0]
        b_scen = b_rd - (Fraction(1, 100) if is_final else Fraction(1, 10))
        grid = build_w_grid_for_round(n, is_coarse=not is_fine_grid)
        jobs = [
            (n, r_hi, active_cells, w_lo, w_hi, b_prior, b_scen, b_rd, nq_floor, facs, cfg["subset_dmax"], calc_table, pdd_losses, is_final, d_base)
            for (w_lo, w_hi) in grid
        ]
        t_r = time.time()
        try:
            ex = ProcessPoolExecutor(max_workers=w_cap)
            fut_to_idx: Dict[Any, int] = {}
            try:
                fut_to_idx = {ex.submit(_solve_region_worker, job): idx for idx, job in enumerate(jobs)}
                regions_opt: List[Optional[Dict[str, Any]]] = [None] * len(jobs)
                for fut in as_completed(fut_to_idx):
                    idx = fut_to_idx[fut]
                    regions_opt[idx] = fut.result()
                regions = [r for r in regions_opt if r is not None]
            except BaseException:
                for fut in fut_to_idx:
                    fut.cancel()
                ex.shutdown(wait=False, cancel_futures=True)
                raise
            else:
                ex.shutdown(wait=True)
        except RuntimeError as exc:
            if (b_prior is not None) and (float(b_prior - b_rd) >= 1.5) and (len(rounds_data) < 24):
                b_mid = Fraction(int(round(float(b_prior) + float(b_rd))), 2)
                if b_rd < b_mid < b_prior:
                    print(
                        f"  [R{len(rounds_data)} bisect] {float(b_prior):.1f} -> {float(b_rd):.1f} (aniso={is_final}) failed ({exc}); "
                        f"inserting midpoint {float(b_mid):.1f}",
                        flush=True,
                    )
                    pending_targets.insert(0, (b_mid, is_fine_grid, is_final))
                    continue
            if (not is_final) and is_fine_grid:
                aniso_tail = [(b_x, True, True) for (b_x, _, is_f) in pending_targets if is_f]
                if b_prior is not None and aniso_tail and float(b_prior - aniso_tail[0][0]) > 5.0:
                    b_br = Fraction(int(round(0.5 * (float(b_prior) + float(aniso_tail[0][0])))), 1)
                    aniso_tail.insert(0, (b_br, True, True))
                print(
                    f"  [R{len(rounds_data)} promote] fine_ign {float(b_rd):.1f} hit pure-.ign floor ({exc}); "
                    f"jumping to aniso targets {[float(x[0]) for x in aniso_tail]}",
                    flush=True,
                )
                pending_targets = aniso_tail
                continue
            raise
        pending_targets.pop(0)
        n_ivs = sum(sum(len(l["chains"]) for l in reg["layers"]) for reg in regions)
        n_casc = sum(1 for reg in regions if len(reg["layers"]) > 1)
        print(
            f"  [R{len(rounds_data)}] bPrior={b_prior} -> B_round={float(b_rd):.2f}: {len(regions)} regs, "
            f"{n_ivs} ivs, {n_casc} cascades [{time.time() - t_r:.1f}s]",
            flush=True,
        )
        rounds_data.append({
            "b_prior": b_prior, "b_scen": b_scen, "b_round": b_rd, "regions": regions,
            "is_fine": is_fine_grid, "is_final": is_final, "is_boost": (not is_final),
        })
        b_prior = b_rd

    prime_certs: Dict[str, Dict[str, Any]] = {}
    for label, p_min in cfg["prime_mins"]:
        pcd = build_prime_cert_for_pmin(d_base, b_target, p_min)
        prime_certs[label] = pcd
        print(f"  [PrimeCert {label}] {len(pcd['primes'])}p [{pcd['primes'][0]}..{pcd['primes'][-1]}]", flush=True)

    written = emit_k_n2_sharded(k, cfg, b_target, nq_floor, nq_cert, rounds_data, prime_certs, decide_tactic=decide_tactic)
    print(f"[N2 k={k}] DONE: wrote {len(written)} files in {time.time() - t0:.1f}s", flush=True)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--k", type=int, nargs="+", default=[18], help="k values to emit (18, 19, 20, 21)")
    ap.add_argument("--b-target", type=float, default=None, help="optional override B_target (single k)")
    ap.add_argument("--workers", type=int, default=4, help="parallel Python workers (capped at 8)")
    ap.add_argument("--decide-tactic", type=str, default="native_decide", choices=["native_decide", "decide +kernel"], help="decision tactic for generated certs")
    args = ap.parse_args()
    for k in args.k:
        emit_for_k(k, args.b_target if len(args.k) == 1 else None, args.workers, decide_tactic=args.decide_tactic)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
