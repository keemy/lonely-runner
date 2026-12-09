#!/usr/bin/env python3
"""
Deterministic emitter for unconditional multi-rank W-sliced rational-radius
Lean 4 certificates (`LonelyRunner.FlagDispatch.WIntervalChainRat`).

Targets `FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` and
`FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat` across n = 13..20
(k = 14..21), eliminating ALL external `hcell₁`, `hcell₂`, and `hcoloop`
parameters.

Supports:
  - Track P: pure-kernel `RelationCapsLow`/`RelationCaps` (zero `GenumCaps`).
  - Track G: parameterized cleanly on `GenumCaps.HasRelationCellCaps n <caps>`
    so Stage 1 `FastGenum` theorems plug in as a one-liner.
  - Multi-phase `B_prior` bootstrapping (prime-free -> coarse -> fine W-slice).
  - Adaptive W-interval partitioning snapped to `SchurShapeWCerts*` grid points.
  - Exact Python `Fraction` self-verification mirroring Lean's `checkRatCapsNat`,
    `checkWIntervalChainRat`, and `checkPrimeCert` bit-for-bit before emission.

Usage examples:
  # Probe achievable bounds for k=14 (n=13), Tracks P & G:
  python3 scripts/emit_multirank_w_certs.py --n 13 --probe

  # Emit LonelyRunner/Sieve/FourteenWCerts.lean:
  python3 scripts/emit_multirank_w_certs.py --n 13 --tracks P,G \\
    --M 128 --out LonelyRunner/Sieve/FourteenWCerts.lean

  # Emit k=18 (n=17) with custom target / primes:
  python3 scripts/emit_multirank_w_certs.py --n 17 --tracks P,G \\
    --M 128 --primes-G-preset p_gt_18 --out LonelyRunner/Sieve/EighteenWCerts.lean
"""

from __future__ import annotations

import argparse
import bisect
import functools
import json
import math
import pathlib
import re
import sys
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Tuple

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
SIEVE_DIR = REPO_ROOT / "LonelyRunner" / "Sieve"

# =============================================================================
# §1  Exact Math Constants & Per-n Repository Metadata (n = 13..20, k = 14..21)
# =============================================================================

DMAX_TABLES: Dict[int, List[int]] = {
    13: [1, 1, 2, 6, 48, 720],
    14: [1, 1, 2, 6, 48, 480],
    15: [1, 1, 2, 6, 24, 240],
    16: [1, 1, 2, 6, 24, 240],
    17: [1, 1, 2, 6, 24, 240],
    18: [1, 1, 2, 6, 24, 240],
    19: [1, 1, 2, 6, 24, 120],
    20: [1, 1, 2, 6, 24, 120],
}

SHARP_M: Dict[int, Tuple[Fraction, str]] = {
    13: (Fraction(59, 56596), "StagedCellsLow.sharpM_13"),
    14: (Fraction(20, 22737), "StagedCellsLow.sharpM_14"),
    15: (Fraction(29, 38546), "StagedCells.sharpM_15"),
    16: (Fraction(17, 26116), "StagedCells.sharpM_16"),
    17: (Fraction(22, 38677), "StagedCells.sharpM_17"),
    18: (Fraction(31, 61833), "StagedCells.sharpM_18"),
    19: (Fraction(16, 35935), "StagedCells.sharpM_19"),
    20: (Fraction(37, 92945), "StagedCells.sharpM_20"),
}

BASE_LCM: Dict[int, Tuple[int, List[Tuple[int, int]], str]] = {
    13: (360360, [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)], "baseLcm_thirteen"),
    14: (360360, [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)], "baseLcm_fourteen"),
    15: (720720, [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)], "baseLcm_fifteen"),
    16: (12252240, [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)], "baseLcm_sixteen"),
    17: (12252240, [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)], "baseLcm_seventeen"),
    18: (232792560, [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)], "baseLcm_eighteen"),
    19: (232792560, [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)], "baseLcm_nineteen"),
    20: (232792560, [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)], "baseLcm_twenty"),
}

N_WORD: Dict[int, str] = {
    13: "thirteen",
    14: "fourteen",
    15: "fifteen",
    16: "sixteen",
    17: "seventeen",
    18: "eighteen",
    19: "nineteen",
    20: "twenty",
}

K_CAMEL: Dict[int, str] = {
    13: "Fourteen",
    14: "Fifteen",
    15: "Sixteen",
    16: "Seventeen",
    17: "Eighteen",
    18: "Nineteen",
    19: "Twenty",
    20: "TwentyOne",
}

DEFAULT_R_HI: Dict[int, int] = {
    13: 8,
    14: 9,
    15: 9,
    16: 9,
    17: 11,
    18: 11,
    19: 11,
    20: 11,
}

H0_VALS: Dict[int, Tuple[int, str]] = {
    13: (802, "ProductBoundExt.lean"),
    14: (961, "ProductBoundExtHigh.lean"),
    15: (1133, "ProductBoundExtHigh.lean"),
    16: (1320, "ProductBoundExtHigh.lean"),
    17: (1522, "ProductBoundExtHigh.lean"),
    18: (1739, "ProductBoundExtHigh.lean"),
    19: (1971, "Bounds20_21.lean"),
    20: (2217, "Bounds20_21.lean"),
}

# Exact e rational bounds used by Lean's checkers
E_LO_NUM = 2718281828
E_LO_DEN = 1000000000
E_HI_NUM = 13591409143
E_HI_DEN = 5000000000


def max_odd_le(n: int) -> int:
    return n if n % 2 == 1 else n - 1


def r_lo_for(n: int) -> int:
    return 3 if n <= 14 else 4


def log_frac(q: Fraction) -> float:
    return math.log(q.numerator) - math.log(q.denominator)


def log_int(x: int) -> float:
    return math.log(x)


def fmt_q(q: Fraction) -> str:
    if q.denominator == 1:
        return str(q.numerator)
    return f"{q.numerator} / {q.denominator}"


def fmt_q_paren(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"({q.numerator} / {q.denominator} : ℚ)"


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


def next_prime(x: int) -> int:
    c = max(2, x)
    while not is_prime(c):
        c += 1
    return c


# =============================================================================
# §2  Repository Parsers: RelationCaps, GenumCaps, SchurShapeWCerts, Global H
# =============================================================================

@dataclass(frozen=True)
class ShapeCertRef:
    kind: str       # "global_schur", "schurW", "directW"
    r: int
    W_lo: Fraction
    H_val: Fraction
    thm_name: str   # qualified or open-able name


def parse_sc_caps(n: int) -> Dict[Tuple[int, int], int]:
    """Parse `scCap{n}` from RelationCapsLow.lean (n<=16) or RelationCapsCore.lean (n>=17)."""
    if n <= 16:
        path = SIEVE_DIR / "RelationCapsLow.lean"
    else:
        path = SIEVE_DIR / "RelationCapsCore.lean"
    txt = path.read_text()
    m = re.search(rf"def scCap{n}\b.*?\| _ => 0", txt, re.S)
    if not m:
        raise RuntimeError(f"Could not find scCap{n} in {path}")
    caps: Dict[Tuple[int, int], int] = {}
    for line in m.group(0).splitlines():
        rm = re.search(r"\|\s*(\d+)\s*=>\s*lookupCap a \[(.*?)\]", line)
        if rm:
            r = int(rm.group(1))
            for a, g in re.findall(r"\((\d+),\s*(\d+)\)", rm.group(2)):
                caps[(r, int(a))] = int(g)
    return caps


def parse_genum_caps(n: int, genum_name: str) -> Dict[Tuple[int, int], int]:
    """Parse `genumCaps*` from GenumCapsLow.lean (n<=16) or GenumCaps.lean (n>=17)."""
    path = SIEVE_DIR / ("GenumCapsLow.lean" if n <= 16 else "GenumCaps.lean")
    txt = path.read_text()
    m = re.search(rf"def {re.escape(genum_name)}\s*:.*?\]", txt, re.S)
    if not m:
        raise RuntimeError(f"Could not find {genum_name} in {path}")
    caps: Dict[Tuple[int, int], int] = {}
    for r, a, g in re.findall(
        r"r\s*:=\s*(\d+),\s*a\s*:=\s*(\d+),\s*maxg\s*:=\s*(\d+)", m.group(0)
    ):
        caps[(int(r), int(a))] = int(g)
    return caps


def parse_global_schur_h(n: int) -> Dict[int, ShapeCertRef]:
    """Parse global `schur_H_{word}_r{r}` theorems from StagedCellsLow/RelationRankSchur/StagedCells."""
    word = N_WORD[n]
    files = [
        (SIEVE_DIR / "StagedCellsLow.lean", "LonelyRunner"),
        (SIEVE_DIR / "RelationRankSchur.lean", "LonelyRunner"),
        (SIEVE_DIR / "StagedCells.lean", "LonelyRunner"),
    ]
    out: Dict[int, ShapeCertRef] = {}
    for path, ns in files:
        if not path.exists():
            continue
        txt = path.read_text()
        for m in re.finditer(
            rf"theorem\s+(schur_H_{word}_r(\d+))\b.*?:=\s*by", txt, re.S
        ):
            name = m.group(1)
            r = int(m.group(2))
            body = m.group(0)
            hm = re.search(r"\(\(\(\((\d+)\s*:\s*ℚ\)\s*/\s*(\d+)\s*:\s*ℚ\)\s*:\s*ℝ\)\)", body)
            if hm:
                H_val = Fraction(int(hm.group(1)), int(hm.group(2)))
            else:
                hm2 = re.search(r"\(\((\d+)\s*:\s*ℚ\)\s*/\s*(\d+)\s*:\s*ℝ\)", body)
                if hm2:
                    H_val = Fraction(int(hm2.group(1)), int(hm2.group(2)))
                else:
                    hm3 = re.search(r"\((\d+)\s*:\s*ℝ\)\s*\*\s*\(∏", body)
                    if not hm3:
                        continue
                    H_val = Fraction(int(hm3.group(1)), 1)
            qname = f"{ns}.{name}" if ns else name
            if r not in out or H_val > out[r].H_val:
                out[r] = ShapeCertRef("global_schur", r, Fraction(1, 2), H_val, qname)
    return out


def parse_schur_w_certs(n: int) -> List[ShapeCertRef]:
    """Parse W_lo-aware `directW_*` and `schurWJensen_*` theorems for dimension `n`."""
    if n <= 16:
        path = SIEVE_DIR / f"SchurShapeWCertsLow{n}.lean"
        ns = "SchurShapeWCertsLow"
    else:
        path = SIEVE_DIR / f"SchurShapeWCerts{n}.lean"
        ns = "SchurShapeWCerts"
    txt = path.read_text()
    # Parse table entries: ⟨n, r, (W_lo : ℚ), (H_val : ℚ), .directW/.schurWJensen⟩
    # AND verify matching theorem names exist!
    thm_set = set(re.findall(r"theorem\s+((?:directW|schurWJensen)_\S+)", txt))
    certs: List[ShapeCertRef] = []
    # Match theorem declarations directly to get exact H_val from the statement!
    pat = re.compile(
        r"theorem\s+((directW|schurWJensen)_" + str(n) + r"_r(\d+)_w(\d+)_(\d+))\b"
        r"(.*?)(?::=\s*by)",
        re.S,
    )
    for m in pat.finditer(txt):
        tname = m.group(1)
        kind_raw = m.group(2)
        r = int(m.group(3))
        wn = int(m.group(4))
        wd = int(m.group(5))
        sig = m.group(6)
        # Extract H rational from `((num / den : ℚ) : ℝ) * (∏ ...)` or `((num : ℚ) : ℝ) * (∏ ...)`
        hm = re.search(r"\(\((\d+)\s*/\s*(\d+)\s*:\s*ℚ\)\s*:\s*ℝ\)\s*\*\s*\(∏", sig)
        if hm:
            H_val = Fraction(int(hm.group(1)), int(hm.group(2)))
        else:
            hm2 = re.search(r"\(\((\d+)\s*:\s*ℚ\)\s*:\s*ℝ\)\s*\*\s*\(∏", sig)
            if hm2:
                H_val = Fraction(int(hm2.group(1)), 1)
            else:
                hm3 = re.search(r"\(\(\((\d+)\s*:\s*ℚ\)\s*/\s*(\d+)\s*:\s*ℚ\)\s*:\s*ℝ\)", sig)
                if hm3:
                    H_val = Fraction(int(hm3.group(1)), int(hm3.group(2)))
                else:
                    raise RuntimeError(f"Cannot parse H_val in {tname}: {sig[:200]}")
        kind = "directW" if kind_raw == "directW" else "schurW"
        certs.append(ShapeCertRef(kind, r, Fraction(wn, wd), H_val, f"{ns}.{tname}"))
    if not certs:
        raise RuntimeError(f"No SchurShapeWCerts parsed for n={n} from {path}")
    return certs


def parse_bot_grid_c1(n: int) -> Optional[Fraction]:
    """Parse `C_bot` rational from `theorem botGridOk_{n}_c1 : checkBotGridOk n 1 1 C_num C_den ...`."""
    path = SIEVE_DIR / (f"SchurShapeWCertsLow{n}.lean" if n <= 16 else f"SchurShapeWCerts{n}.lean")
    if not path.exists():
        return None
    txt = path.read_text()
    m = re.search(rf"theorem\s+botGridOk_{n}_c1\s*:\s*checkBotGridOk\s+{n}\s+1\s+1\s+(\d+)\s+(\d+)\s+botGrid_{n}_c1", txt)
    if not m:
        return None
    return Fraction(int(m.group(1)), int(m.group(2)))


def synthesize_w1_2_schur_certs(
    n: int,
    r_hi: int,
    global_h: Dict[int, ShapeCertRef],
    w_certs: List[ShapeCertRef],
) -> List[ShapeCertRef]:
    """For any rank `r <= r_hi` lacking a `W_lo = 1/2` cert (e.g. `r = 10, 11` for `n = 17..20`),
    synthesize a local `schurWJensen_{n}_r{r}_w1_2` cert using `botGridOk_{n}_c1`."""
    c_bot = parse_bot_grid_c1(n)
    if c_bot is None:
        return []
    r_lo = r_lo_for(n)
    synth: List[ShapeCertRef] = []
    for r in range(r_lo, r_hi + 1):
        has_half = (r in global_h) or any(c.r == r and c.W_lo <= Fraction(1, 2) for c in w_certs)
        if has_half:
            continue
        pw = c_bot ** (n - 1 - r)
        h_num = (pw.numerator * 100) // pw.denominator
        if h_num <= 0:
            continue
        H_val = Fraction(h_num, 100)
        synth.append(ShapeCertRef("schurW_synth", r, Fraction(1, 2), H_val, f"schurWJensen_{n}_r{r}_w1_2"))
    return synth


def emit_synth_w1_2_lean(n: int, c: ShapeCertRef) -> str:
    H_str = fmt_q(c.H_val)
    m = n - 1 - c.r
    return (
        f"private theorem {c.thm_name} :\n"
        f"    ∀ (u : Fin {n} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →\n"
        f"      ((1 / 2 : ℚ) : ℝ) ≤ totalW u →\n"
        f"      (({H_str} : ℚ) : ℝ) * (∏ i : Fin {n}, u i) ^ ((2 : ℝ) / {n}) ≤\n"
        f"        (∑ i : Fin {n}, u i ^ 2) * ∏ j : Fin {m}, shapeQ (u ⟨{c.r} + 1 + j.1, by omega⟩) := by\n"
        f"  intro u hu0 hu hW\n"
        f"  exact schur_W_jensen_cert_of_grid (n := {n}) (r := {c.r}) (by omega) (by omega) (by omega)\n"
        f"    (W_lo := (1 / 2 : ℚ)) (H_val := ({H_str} : ℚ))\n"
        f"    (u0Num := 0) (u0Den := 1) (s2_lo_num := 1) (s2_lo_den := 1) (R_lo_num := 1) (R_lo_den := 1)\n"
        f"    botGridOk_{n}_c1 (by decide +kernel) u hu0 hu hW\n"
    )


def best_shape_cert(
    r: int,
    W_lo: Fraction,
    global_h: Dict[int, ShapeCertRef],
    w_certs: List[ShapeCertRef],
) -> ShapeCertRef:
    cands: List[ShapeCertRef] = []
    if r in global_h:
        cands.append(global_h[r])
    for c in w_certs:
        if c.r == r and c.W_lo <= W_lo:
            cands.append(c)
    if not cands:
        raise RuntimeError(f"No shape cert for r={r}, W_lo={W_lo}")
    # Prefer strictly highest H_val; break ties by preferring global_schur then smallest W_lo
    cands.sort(key=lambda c: (c.H_val, 1 if c.kind == "global_schur" else 0, -c.W_lo), reverse=True)
    return cands[0]


def load_primes_preset(n: int, track: str, preset: str) -> List[int]:
    """Load prime list from JSON fleet/bundle files or existing StagedCellsW* Lean defs."""
    # Check file path directly
    p = pathlib.Path(preset)
    if not p.is_absolute():
        p_rel = REPO_ROOT / preset
    else:
        p_rel = p
    if p_rel.exists():
        data = json.loads(p_rel.read_text())
        if "primes" in data:
            return [int(x) for x in data["primes"]]
        raise RuntimeError(f"JSON {p_rel} has no 'primes' key")
    # Named convenience presets (exact fleet sets + minimal ∀s<j sound extensions)
    if preset == "k14_g":
        return load_primes_preset(n, track, "proof_bundles/k14/manifest.json")
    if preset == "k14_g_sound":
        return load_primes_preset(n, track, "k14_g") + [409, 419]
    if preset == "k14_p_sound":
        return load_primes_preset(n, track, "k14_g") + [409, 419, 421]
    if preset == "k15_g":
        return load_primes_preset(n, track, "tools/fleet/audit_k15.json")
    if preset == "k15_g_sound":
        return load_primes_preset(n, track, "k15_g") + [521, 523, 541]
    if preset == "k15_p_sound":
        return load_primes_preset(n, track, "k15_g") + [521, 523, 541, 547]
    if preset == "k16_g":
        return load_primes_preset(n, track, "tools/fleet/audit_k16.json")
    if preset == "k16_g_sound":
        return sorted(load_primes_preset(n, track, "k16_g") + [181, 577, 587])
    if preset == "k16_p_sound":
        return load_primes_preset(n, track, "k16_g") + [577, 587, 593]
    # Search StagedCellsW* Lean files for `def primes_{n}_{track}_baseLcm_{preset}` or exact def name
    search_files = [
        SIEVE_DIR / "StagedCellsWLow.lean",
        SIEVE_DIR / "StagedCellsWLowG.lean",
        SIEVE_DIR / f"StagedCellsW{n+1}.lean",
    ]
    def_names = [preset, f"primes_{n}_{track}_baseLcm_{preset}"]
    for sf in search_files:
        if not sf.exists():
            continue
        txt = sf.read_text()
        for dn in def_names:
            m = re.search(rf"def {re.escape(dn)}\s*:\s*List ℕ\s*:=\s*\[(.*?)\]", txt, re.S)
            if m:
                return [int(x) for x in re.findall(r"\d+", m.group(1))]
    raise RuntimeError(f"Could not resolve prime preset '{preset}' for n={n}, track={track}")


def parse_primes_arg(n: int, track: str, arg: Optional[str]) -> Optional[List[int]]:
    if arg is None:
        return None
    if re.fullmatch(r"\s*\d+(?:\s*,\s*\d+)*\s*", arg):
        return sorted(int(x.strip()) for x in arg.split(","))
    return sorted(load_primes_preset(n, track, arg))


# =============================================================================
# §3  Exact Pure-ℕ R++ W-Sliced Cap Computer (mirrors FlagDispatch.checkRatCapsNat)
# =============================================================================

@functools.lru_cache(maxsize=None)
def sw_n(M: int, m: int) -> int:
    return M * M + 2 * M * m - m * m


@functools.lru_cache(maxsize=None)
def rpp_rad_w_nat(n: int, j: int, k: int, rho: int, M: int, wp: int, wq: int) -> Tuple[int, int]:
    """Exact mirror of `RppWSlice.rppRadWNat` with monotone cutoff early-exit."""
    old = 2 * k * min(rho, j)
    if n <= k:
        return (old, 1)
    if rho == 0:
        return (0, 1)
    best_n, best_d = 0, 1
    M2 = M * M
    nk = n - k
    for m in range(M):
        swA = M2 + 2 * M * m - m * m
        km2 = k * m * m
        if wp * swA < wq * km2:
            # w(t) is strictly increasing on [0, 1], so all larger m are also impossible!
            break
        m1 = m + 1
        swB = M2 + 2 * M * m1 - m1 * m1
        if rho <= j:
            denG = 2 * km2 + nk * swA
            if 2 * wp * swA <= wq * denG:
                gN, gD = wq * km2, wp * swA
            else:
                gN, gD = 2 * km2, denG
            cn = k * swB * (rho * gD - gN)
            cd = M2 * gD
        else:
            cn = k * swB * j
            cd = M2
        if best_n * cd <= cn * best_d:
            best_n, best_d = cn, cd
    if old * best_d <= best_n:
        return (old, 1)
    return (best_n, best_d)


def phi_block_w_num_den(n: int, j: int, k: int, rho: int, M: int, lo: int, hi: int, wp: int, wq: int) -> Tuple[int, int]:
    """Exact mirror of `RppWSlice.phiBlockWNum` / `phiBlockWDen`."""
    M2 = M * M
    swA = M2 + 2 * M * lo - lo * lo
    klo2 = k * lo * lo
    if wp * swA < wq * klo2 or rho == 0:
        return (0, 1)
    swB = M2 + 2 * M * hi - hi * hi
    if rho <= j:
        denG = 2 * klo2 + (n - k) * swA
        if 2 * wp * swA <= wq * denG:
            gN, gD = wq * klo2, wp * swA
        else:
            gN, gD = 2 * klo2, denG
        return (k * swB * (rho * gD - gN), M2 * gD)
    return (k * swB * j, M2)


def check_phi_block_dyadic(
    n: int, j: int, k: int, rho: int, M: int, wp: int, wq: int,
    lhs_coeff: int, rhs_base: int, fuel: int, lo: int, hi: int,
) -> bool:
    """Exact mirror of `RppWSlice.checkPhiBlockDyadic`."""
    if hi <= lo:
        return True
    bn, bd = phi_block_w_num_den(n, j, k, rho, M, lo, hi, wp, wq)
    if lhs_coeff * bn <= rhs_base * bd:
        return True
    if fuel == 0 or hi <= lo + 1:
        return False
    mid = (lo + hi) // 2
    return (
        check_phi_block_dyadic(n, j, k, rho, M, wp, wq, lhs_coeff, rhs_base, fuel - 1, lo, mid)
        and check_phi_block_dyadic(n, j, k, rho, M, wp, wq, lhs_coeff, rhs_base, fuel - 1, mid, hi)
    )


def within_rpp_w_rat_nat_dyadic(n: int, j: int, rp: int, rq: int, k: int, rho: int, M: int, wp: int, wq: int) -> bool:
    """Exact mirror of `FlagDispatch.withinRppWRatNatDyadic`."""
    m1 = n + 1
    if rho * m1 < 2 * k:
        return False
    lhs_coeff = 4 * rp * rp * m1 * m1
    diff = rho * m1 - 2 * k
    rhs_base = diff * diff * rq * rq
    if lhs_coeff * (2 * k * min(rho, j)) <= rhs_base:
        return True
    if n <= k:
        return False
    return check_phi_block_dyadic(n, j, k, rho, M, wp, wq, lhs_coeff, rhs_base, 16, 0, M)


def within_rpp_w_rat_nat(n: int, j: int, rp: int, rq: int, k: int, rho: int, M: int, wp: int, wq: int) -> bool:
    m1 = n + 1
    if 2 * k > rho * m1:
        return False
    diff = rho * m1 - 2 * k
    lhs_base = 4 * rp * rp * m1 * m1
    rhs_base = diff * diff * rq * rq
    if lhs_base * (2 * k * min(rho, j)) <= rhs_base:
        return True
    rad_n, rad_d = rpp_rad_w_nat(n, j, k, rho, M, wp, wq)
    return lhs_base * rad_n <= rhs_base * rad_d


def check_rat_cap_at_j_nat(n: int, j: int, rp: int, rq: int, M: int, wp: int, wq: int) -> bool:
    if not (rq > 0 and M > 0 and wp > 0 and wq > 0 and n >= 2):
        return False
    if 8 * rp * rp * (n + 1) ** 2 > (n - 1) ** 2 * rq * rq:
        return False
    for s in range(j):
        if not within_rpp_w_rat_nat_dyadic(n, j, rp, rq, n - s, j - s + 1, M, wp, wq):
            return False
    for rho in range(2, j + 2):
        for k in range(1, n - j - 2 + rho + 1):
            if not within_rpp_w_rat_nat_dyadic(n, j, rp, rq, k, rho, M, wp, wq):
                return False
    return True


def check_rat_caps_nat(n: int, M: int, wp: int, wq: int, caps: List[Tuple[int, int]]) -> bool:
    if len(caps) != n - 1:
        return False
    for j0 in range(n - 2):
        rp, rq = caps[j0]
        if rp != 0 and not check_rat_cap_at_j_nat(n, j0 + 1, rp, rq, M, wp, wq):
            return False
    return True


def rpp_rad_w_float(n: int, j: int, k: int, rho: int, M: int, W_hi_f: float) -> float:
    """Fast floating-point estimate of `rppRadWQ n j k rho M W_hi` for initial cap bracketing."""
    old = float(2 * k * min(rho, j))
    if n <= k:
        return old
    if rho == 0:
        return 0.0
    invM = 1.0 / M
    nk_half = 0.5 * (n - k)
    best = 0.0
    # Monotone cutoff: k * t^2 / (1 + 2t - t^2) <= W_hi_f
    # Solve (k + W_hi_f) t^2 - 2 W_hi_f t - W_hi_f <= 0 => t_max = (W_hi_f + sqrt(W_hi_f^2 + W_hi_f*(k+W_hi_f))) / (k+W_hi_f)
    disc = W_hi_f * (2.0 * W_hi_f + k)
    t_max = (W_hi_f + math.sqrt(disc)) / (k + W_hi_f)
    m_max = min(M, int(t_max * M) + 2)
    if rho > j:
        # k * sw(b) * j is increasing in m, so maximum is at the largest valid m!
        for m in range(m_max - 1, -1, -1):
            a = m * invM
            swA = 1.0 + 2.0 * a - a * a
            if k * a * a <= W_hi_f * swA:
                b = (m + 1) * invM
                swB = 1.0 + 2.0 * b - b * b
                val = k * swB * j
                return old if val >= old else val
        return 0.0
    for m in range(m_max):
        a = m * invM
        swA = 1.0 + 2.0 * a - a * a
        ka2 = k * a * a
        if ka2 > W_hi_f * swA:
            break
        wF = ka2 / swA
        denG = wF + nk_half
        g = wF / (W_hi_f if W_hi_f <= denG else denG)
        b = (m + 1) * invM
        swB = 1.0 + 2.0 * b - b * b
        val = k * swB * (rho - g)
        if val > best:
            best = val
    return old if best >= old else best


def compute_rat_caps_nat(n: int, M: int, W_hi: Fraction, cap_den: int = 4000) -> List[Tuple[int, int]]:
    """Compute tightest rational caps (rp, rq) with denominator dividing `cap_den` passing `checkRatCapsNatDyadic`."""
    wp, wq = W_hi.numerator, W_hi.denominator
    W_hi_f = float(W_hi)
    m1 = n + 1
    col_lim = (n - 1) / (2.0 * math.sqrt(2.0) * m1)
    caps: List[Tuple[int, int]] = []
    for j in range(1, n - 1):
        # Compute upper bound in fast float first (edges for s < j, interior ONCE for rho in 2..j+1)
        rmax_f = col_lim
        for s in range(j):
            rmax = j - s + 1
            k = n - s
            if 2 * k > rmax * m1:
                rmax_f = 0.0
                break
            rad_f = rpp_rad_w_float(n, j, k, rmax, M, W_hi_f)
            if rad_f > 0.0:
                val = ((rmax * m1 - 2 * k) / (2.0 * m1)) / math.sqrt(rad_f)
                if val < rmax_f:
                    rmax_f = val
        if rmax_f > 0.0:
            for rho in range(2, j + 2):
                for kk in range(1, n - j - 2 + rho + 1):
                    if 2 * kk > rho * m1:
                        rmax_f = 0.0
                        break
                    rad_f = rpp_rad_w_float(n, j, kk, rho, M, W_hi_f)
                    if rad_f > 0.0:
                        val = ((rho * m1 - 2 * kk) / (2.0 * m1)) / math.sqrt(rad_f)
                        if val < rmax_f:
                            rmax_f = val
                if rmax_f == 0.0:
                    break
        num = int(math.floor(rmax_f * cap_den))
        # Adjust by exact dyadic integer test (exact bit-for-bit match with Lean's checkRatCapsNatDyadic)
        while num > 0 and not check_rat_cap_at_j_nat(n, j, num, cap_den, M, wp, wq):
            num -= 1
        while check_rat_cap_at_j_nat(n, j, num + 1, cap_den, M, wp, wq):
            num += 1
        if num <= 0:
            caps.append((0, 1))
        else:
            g = math.gcd(num, cap_den)
            caps.append((num // g, cap_den // g))
    caps.append((0, 1))  # j = n - 1 never shifts
    assert check_rat_caps_nat(n, M, wp, wq, caps), f"checkRatCapsNatDyadic failed for n={n}, M={M}, W_hi={W_hi}"
    return caps


# =============================================================================
# §4  Exact Lean-Matching Arithmetic: flagC/flagK/flagTau, PAV Pool, Certs
# =============================================================================

@functools.lru_cache(maxsize=None)
def flag_b(n: int, j: int) -> Fraction:
    return Fraction(2 * j, (n + 1) * (n + 1 - j)) ** 2


@functools.lru_cache(maxsize=None)
def flag_c(n: int, j: int) -> Fraction:
    return flag_b(n, j) - flag_b(n, j - 1)


@functools.lru_cache(maxsize=None)
def flag_k(n: int) -> Fraction:
    p = Fraction(1)
    for j in range(1, n):
        p *= flag_c(n, j)
    return p


@functools.lru_cache(maxsize=None)
def flag_tau(n: int, r: int) -> Fraction:
    p = Fraction(1)
    for j in range(n - r, n):
        p *= flag_c(n, j)
    return p


def base_rat_radii(n: int, m: int) -> List[Fraction]:
    return [Fraction(1, n - j0) - Fraction(1, n + 1) for j0 in range(m)]


def t3w_ok_rat(n: int, k: int, R: Fraction) -> bool:
    if not (k < n and R >= 0):
        return False
    rhs = Fraction(1, k + 1) - Fraction(1, n + 1)
    return 2 * R * R <= rhs * rhs


def pdd_exp_nat(vp: int, k: int) -> int:
    acc = vp
    for a in range(vp + 1):
        val = max(k * a, vp) - (k - 1) * a
        if val < acc:
            acc = val
    return acc


def pdd_bonus_list(facs: List[Tuple[int, int]], k: int) -> int:
    acc = 1
    for p, vp in facs:
        acc *= p ** pdd_exp_nat(vp, k)
    return acc


def rank_pref_pow_n(n: int, k: int, Mn: Fraction, is_sharp: bool, r: int, lam: Fraction) -> Fraction:
    e = n - k
    if r == 0:
        am = (lam ** n) / (Fraction(2 ** (n - 1)) * Fraction(e ** n))
        if is_sharp:
            sh = (lam ** n) * (Mn ** (e - 1)) / (Fraction(2 ** k) * Fraction(e ** k))
            return min(sh, am)
        return am
    else:
        am = (lam ** n) * Fraction(2 ** r) / Fraction(e ** n)
        if is_sharp:
            a = min(r, e)
            sh = (lam ** n) * Fraction(2 ** (e + r - a)) * (Mn ** (e - a)) / Fraction(e ** k)
            return min(sh, am)
        return am


def pav_optimal_ds(Rs: List[Fraction], d_den: int = 1000000) -> List[Fraction]:
    """
    Compute exact-optimal rational `ds` maximizing `∏ d_i` subject to:
      d_i > 0,  3 * d_{i+1} >= 4 * d_i,  sum_{i <= j} d_i <= 4 * R_j^2.
    Uses lower convex hull of `(S_k, F_{k-1})` where `S_k = sum_{i < k} (4/3)^i`,
    then rounds each `d_i` safely to denominator `d_den` while preserving `checkPool`.
    """
    m = len(Rs)
    Fs = [4 * R * R for R in Rs]
    # Cumulative weights S_k = sum_{i < k} (4/3)^i
    w = [Fraction(4, 3) ** i for i in range(m)]
    S = [Fraction(0)]
    for wi in w:
        S.append(S[-1] + wi)
    # Lower convex hull of points (S[k], y[k]) for k = 0..m where y[0] = 0, y[k] = Fs[k-1]
    pts = [(S[0], Fraction(0))] + [(S[k + 1], Fs[k]) for k in range(m)]
    hull: List[int] = []
    for idx in range(m + 1):
        while len(hull) >= 2:
            i0, i1 = hull[-2], hull[-1]
            x0, y0 = pts[i0]
            x1, y1 = pts[i1]
            x2, y2 = pts[idx]
            # Remove i1 if slope(i0->i1) >= slope(i1->idx)
            if (y1 - y0) * (x2 - x1) >= (y2 - y1) * (x1 - x0):
                hull.pop()
            else:
                break
        hull.append(idx)
    # Extract exact slopes c_i
    c_exact: List[Fraction] = [Fraction(0)] * m
    for h_pos in range(len(hull) - 1):
        a_idx, b_idx = hull[h_pos], hull[h_pos + 1]
        slope = (pts[b_idx][1] - pts[a_idx][1]) / (pts[b_idx][0] - pts[a_idx][0])
        for i in range(a_idx, b_idx):
            c_exact[i] = slope
    d_exact = [c_exact[i] * w[i] for i in range(m)]
    # Round `ds` conservatively to clean small rationals with denominator dividing `d_den`
    # while guaranteeing: (1) d_i > 0, (2) 3*d_{i+1} >= 4*d_i, (3) prefix sum <= Fs[j].
    # Strategy: slightly shrink by (1 - eps) then round to `1/d_den`, then enforce monotonicity upward/downward.
    for scale_num, scale_den in [
        (9999, 10000),
        (99999, 100000),
        (999999, 1000000),
        (9999999, 10000000),
    ]:
        # Scale all d_exact down slightly and floor to d_den, or use higher d_den if d_0 is tiny
        local_den = d_den
        min_d = float(d_exact[0])
        while min_d * local_den < 500:
            local_den *= 10
        cand = [Fraction(int(d * scale_num * local_den // scale_den), local_den) for d in d_exact]
        # Fix monotonicity backward: if 4*cand[i] > 3*cand[i+1], lower cand[i] to floor(3*cand[i+1]/4)
        for i in range(m - 2, -1, -1):
            if 4 * cand[i] > 3 * cand[i + 1]:
                # floor(3 * cand[i+1] / 4) on grid 1/local_den
                max_num = (3 * cand[i + 1].numerator * local_den) // (4 * cand[i + 1].denominator)
                cand[i] = Fraction(max_num, local_den)
        if check_pool(Fs, cand):
            return cand
    # Exact fallback (always satisfies checkPool!)
    assert check_pool(Fs, d_exact), "Exact PAV solution failed checkPool!"
    return d_exact


def check_pool(Fs: List[Fraction], ds: List[Fraction]) -> bool:
    m = len(Fs)
    if len(ds) != m:
        return False
    for d in ds:
        if d <= 0:
            return False
    for i in range(m - 1):
        if 3 * ds[i + 1] < 4 * ds[i]:
            return False
    s = Fraction(0)
    for j in range(m):
        s += ds[j]
        if s > Fs[j]:
            return False
    return True


def cell_ratio_q(n: int, r: int, X: Fraction, ds: List[Fraction]) -> Fraction:
    m = n - 1 - r
    assert len(ds) == m
    # Exact Lean definition:
    # gammaFromPool = prod (ds[j] / flagC n (j+1))
    # cellPhi = X * flagTau n r / gammaFromPool
    # cellRatio = cellPhi / (4 * n^2 * flagK n)
    # Mathematically identical to X / (4 * n^2 * prod ds)
    prod_ds = Fraction(1)
    for d in ds:
        prod_ds *= d
    return X / (Fraction(4 * n * n) * prod_ds)


def check_rat_log_cert(n: int, ratio: Fraction, B: Fraction, m: int, r_q: Fraction, t: int) -> bool:
    if not (ratio > 0 and r_q >= 0 and Fraction(m) + r_q <= 2 * B):
        return False
    # Exact cross-check matching `Staged.checkRatLogCert`
    # ratio^n < (E_LO_NUM / E_LO_DEN)^m * sum_{i < t} r_q^i / i!
    lhs = ratio ** n
    taylor = Fraction(0)
    fact = 1
    r_pow = Fraction(1)
    for i in range(t):
        if i > 0:
            fact *= i
            r_pow *= r_q
        taylor += r_pow / fact
    rhs = (Fraction(E_LO_NUM, E_LO_DEN) ** m) * taylor
    return lhs < rhs


def make_rat_log_cert(n: int, ratio: Fraction, B: Fraction, fast_dmax: bool = False) -> Tuple[int, Fraction, int]:
    """
    Construct a compact `RatLogCert { m, r, t }` passing `checkRatLogCert n ratio B cert`.
    Note: `m + r <= 2 * B`.
    """
    two_B = 2 * B
    if fast_dmax:
        # Try r = 0, t = 1 first (fastest possible in Lean kernel!)
        m0 = int(two_B.numerator // two_B.denominator)
        # Check if n * log(ratio) < m0 (with tiny safety for E_LO)
        n_log = n * log_frac(ratio)
        if n_log < m0 - 1e-6:
            if check_rat_log_cert(n, ratio, B, m0, Fraction(0), 1):
                return (m0, Fraction(0), 1)
    # Standard: m = floor(2 * B), r = 2 * B - m (or slightly smaller clean fraction)
    m = int(two_B.numerator // two_B.denominator)
    r_exact = two_B - m
    # Try coarse r first to keep denominator tiny, then exact r_exact
    r_cands: List[Fraction] = []
    if r_exact == 0:
        r_cands.append(Fraction(0))
    else:
        for den in [10, 50, 100, 500]:
            rn = int(r_exact.numerator * den // r_exact.denominator)
            rc = Fraction(rn, den)
            if rc not in r_cands:
                r_cands.append(rc)
        if r_exact not in r_cands:
            r_cands.append(r_exact)
    for t in [1, 2, 4, 6, 8]:
        for rc in r_cands:
            if t == 1 and rc != 0:
                continue
            if check_rat_log_cert(n, ratio, B, m, rc, t):
                return (m, rc, t)
    raise RuntimeError(
        f"Failed to build RatLogCert for n={n}, n*log(ratio)={n*log_frac(ratio):.6f}, 2B={float(two_B):.6f}"
    )


def make_log_lower_cert(B: Fraction, N_val: Fraction) -> Tuple[int, int, int, int]:
    """
    Build `(mPd, kPd, cPd, dPd)` such that:
      B + (kPd * cPd) / dPd <= mPd
      (13591409143)^mPd * dPd^kPd < N_val * (5000000000)^mPd * (cPd + dPd)^kPd.
    Matches BOTH `checkPDWitnessCellSharpPddF` (rational N_val = N_eff * Gp^(k-1))
    and `StagedCells.checkPrimeCert` (integer N_val = D * N_Q).
    """
    # Exact check helper
    def ok(m: int, k: int, c: int, d: int) -> bool:
        if d <= 0:
            return False
        if B + Fraction(k * c, d) > m:
            return False
        lhs = (Fraction(E_HI_NUM, E_HI_DEN) ** m) * (Fraction(d, c + d) ** k)
        return lhs < N_val

    # First try k = 0 (m = floor(B) if B is integer or m = ceil(B) with c=0)
    m_ceil = int((B.numerator + B.denominator - 1) // B.denominator)
    if ok(m_ceil, 0, 0, 1):
        return (m_ceil, 0, 0, 1)
    # Try small k with delta = m_ceil - B
    delta = Fraction(m_ceil) - B  # in [0, 1)
    # Note log((1 + c/d)^k) = k * log(1 + c/d) <= k * c / d <= delta.
    # For tighter gap between B and log(N_val), larger k reduces the quadratic error k*(c/d)^2/2.
    for m_off in [0, 1]:
        m = m_ceil + m_off
        gap_avail = Fraction(m) - B  # >= 0
        if gap_avail <= 0:
            continue
        for k in [1, 2, 4, 8, 16, 32, 64]:
            # Want c / d <= gap_avail / k
            target_cd = gap_avail / k
            for d in [10, 100, 1000, 10000]:
                c = int((target_cd.numerator * d) // target_cd.denominator)
                if c >= 0 and ok(m, k, c, d):
                    return (m, k, c, d)
    raise RuntimeError(
        f"Failed to build log-lower cert: B={float(B):.6f}, log(N)={log_frac(N_val):.6f}"
    )


def round_up_sig(q: Fraction, sig: int = 5) -> Fraction:
    """Round a positive rational strictly up to a clean integer/fraction with `sig` sig figs."""
    if q <= 0:
        return Fraction(1)
    log10_q = log_frac(q) / math.log(10.0)
    exp = int(math.floor(log10_q)) - (sig - 1)
    if exp >= 0:
        step = 10 ** exp
        val = int((q.numerator + q.denominator * step - 1) // (q.denominator * step)) * step
        res = Fraction(val, 1)
    else:
        den = 10 ** (-exp)
        num = int((q.numerator * den + q.denominator - 1) // q.denominator)
        res = Fraction(num, den)
    assert res >= q
    return res


def round_up_grid(val_f: float, den: int = 100) -> Fraction:
    return Fraction(int(math.ceil(val_f * den)), den)


# =============================================================================
# §5  Multi-Rank Stage-Chain Builder & Self-Verifier
# =============================================================================

@dataclass
class ClosureCert:
    j: int
    k: int
    kind: str  # "dmax" or "pdd"
    # dmax fields
    u_m: int = 0
    u_r: Fraction = Fraction(0)
    u_t: int = 1
    # pdd extra fields
    Gp: Fraction = Fraction(0)
    mPd: int = 0
    kPd: int = 0
    cPd: int = 0
    dPd: int = 1


@dataclass
class StageRow:
    Rs: List[Fraction]
    ds: List[Fraction]
    B_prime: Fraction
    cert_m: int
    cert_r: Fraction
    cert_t: int


@dataclass
class StageStep:
    lam_prev: Fraction
    next_row: StageRow
    closures: List[ClosureCert]


@dataclass
class WChain:
    r: int
    Dcell: int
    W_lo: Fraction
    W_hi: Fraction
    shape: ShapeCertRef
    X: Fraction
    init_row: StageRow
    steps: List[StageStep]

    @property
    def final_B(self) -> Fraction:
        return self.steps[-1].next_row.B_prime if self.steps else self.init_row.B_prime


def build_stage_row(
    n: int, r: int, X: Fraction, Rs: List[Fraction], B_grid_den: int = 200
) -> StageRow:
    ds = pav_optimal_ds(Rs)
    ratio = cell_ratio_q(n, r, X, ds)
    B_exact = 0.5 * n * log_frac(ratio)
    # Round B' strictly above B_exact on grid `1 / B_grid_den`
    B_prime = Fraction(int(math.floor(B_exact * B_grid_den)) + 1, B_grid_den)
    # Ensure strict gap for RatLogCert
    while True:
        try:
            cm, cr, ct = make_rat_log_cert(n, ratio, B_prime)
            break
        except RuntimeError:
            B_prime += Fraction(1, B_grid_den)
    return StageRow(Rs=list(Rs), ds=ds, B_prime=B_prime, cert_m=cm, cert_r=cr, cert_t=ct)


def try_close_jk(
    n: int,
    r: int,
    Mn: Fraction,
    dmax_tab: List[int],
    N_Q: int,
    facs: List[Tuple[int, int]],
    B_upper: Fraction,
    B_tgt: Fraction,
    lam_prev: Fraction,
    j: int,
    k: int,
    R: Fraction,
    allow_pdd: bool = True,
) -> Optional[ClosureCert]:
    """Try to close failing parallel class `(j, k)` at radius `R` via `.dmax` or `.pdd`."""
    F = 4 * R * R
    th2 = Fraction(2 ** j) * ((F / j) ** j)
    # 1) Try `.dmax` first (cheapest in Lean kernel!)
    if n - k < len(dmax_tab):
        dmax = dmax_tab[n - k]
        d2th2 = Fraction(dmax * dmax) * th2
        if d2th2 < 1:
            is_sharp = d2th2 < Fraction(1, n)
            inner = Fraction(n - k) * d2th2 / (Fraction(k) * (1 - d2th2))
            pref = rank_pref_pow_n(n, k, Mn, is_sharp, r, lam_prev)
            Xu = pref * (inner ** k)
            if Xu > 0 and 0.5 * log_frac(Xu) < float(B_tgt) - 1e-4:
                try:
                    um, ur, ut = make_rat_log_cert(1, Xu, B_tgt, fast_dmax=True)
                    return ClosureCert(j=j, k=k, kind="dmax", u_m=um, u_r=ur, u_t=ut)
                except RuntimeError:
                    pass
    if not allow_pdd:
        return None
    # 2) Try `.pdd` with `B_upper`
    N_eff = N_Q * pdd_bonus_list(facs, k)
    if N_eff <= 0:
        return None
    # Condition 1: N_eff * Gp^(k-1) > exp(B_upper)  =>  Gp > exp((B_upper - log N_eff)/(k-1))
    log_Neff = math.log(N_eff)
    B_up_f = float(B_upper)
    if k <= 1:
        return None
    log_gp_min = (B_up_f - log_Neff) / (k - 1)
    if log_gp_min > 700:
        return None
    gp_min_f = math.exp(log_gp_min)
    # Condition 2: gp2th2 < 1 and (1/2) * log(pref(is_sharp) * inner(Gp)^k) < B_upper
    log_th2 = log_frac(th2)
    # Compute Gp_max for BOTH sharp (if gp2th2 < 1/n) and AM-GM
    best_log_gp_max = -1e300
    for try_sharp in (True, False):
        pref_q = rank_pref_pow_n(n, k, Mn, try_sharp, r, lam_prev)
        log_pref = log_frac(pref_q)
        # Need pref * inner^k < exp(2 * B_up_f) => log(inner) < (2*B_up_f - log_pref)/k
        log_inner_max = (2.0 * B_up_f - log_pref) / k
        c_nk = (n - k) / k
        if log_inner_max > 60:
            x_max = 1.0
        elif log_inner_max < -700:
            continue
        else:
            inner_max = math.exp(log_inner_max)
            x_max = inner_max / (inner_max + c_nk)
        if try_sharp:
            x_max = min(x_max, 1.0 / n)
        else:
            x_max = min(x_max, 1.0)
        if x_max > 0:
            log_gp_lim = 0.5 * (math.log(x_max) - log_th2)
            if log_gp_lim > best_log_gp_max:
                best_log_gp_max = log_gp_lim
    if log_gp_min >= best_log_gp_max - 1e-4:
        return None
    # Pick Gp comfortably inside (gp_min, gp_max) with clean small rational!
    for alpha in [0.35, 0.5, 0.2, 0.7, 0.1, 0.85]:
        log_gp = (1.0 - alpha) * log_gp_min + alpha * best_log_gp_max
        if log_gp > 700 or log_gp < -700:
            continue
        gp_f = math.exp(log_gp)
        # Choose clean rational near gp_f
        exp10 = int(math.floor(log_gp / math.log(10.0)))
        for prec in [3, 4, 5, 6]:
            if exp10 - prec + 1 >= 0:
                step = 10 ** (exp10 - prec + 1)
                Gp = Fraction(int(round(gp_f / step)) * step, 1)
            else:
                den = 10 ** (prec - 1 - exp10)
                Gp = Fraction(int(round(gp_f * den)), den)
            if Gp <= 0:
                continue
            gp2th2 = Gp * Gp * th2
            if gp2th2 >= 1:
                continue
            is_sharp = gp2th2 < Fraction(1, n)
            inner = Fraction(n - k) * gp2th2 / (Fraction(k) * (1 - gp2th2))
            pref = rank_pref_pow_n(n, k, Mn, is_sharp, r, lam_prev)
            Xu = pref * (inner ** k)
            if Xu <= 0 or 0.5 * log_frac(Xu) >= B_up_f - 1e-6:
                continue
            N_rat = Fraction(N_eff) * (Gp ** (k - 1))
            if log_frac(N_rat) <= B_up_f + 1e-6:
                continue
            try:
                um, ur, ut = make_rat_log_cert(1, Xu, B_upper, fast_dmax=True)
                mPd, kPd, cPd, dPd = make_log_lower_cert(B_upper, N_rat)
                return ClosureCert(
                    j=j, k=k, kind="pdd",
                    u_m=um, u_r=ur, u_t=ut,
                    Gp=Gp, mPd=mPd, kPd=kPd, cPd=cPd, dPd=dPd,
                )
            except RuntimeError:
                continue
    return None


def max_closable_R_for_j(
    n: int,
    r: int,
    Mn: Fraction,
    dmax_tab: List[int],
    N_Q: int,
    facs: List[Tuple[int, int]],
    B_upper: Fraction,
    B_tgt: Fraction,
    lam_prev: Fraction,
    j: int,
    R_prev: Fraction,
    R_cap: Fraction,
    allow_pdd: bool,
    r_grid_den: int = 2000,
) -> Tuple[Fraction, List[ClosureCert]]:
    """Binary-search largest rational `R in [R_prev, R_cap]` (grid `1/r_grid_den` plus `R_cap`) whose failing classes all close."""
    if R_cap <= R_prev or j > n - 2:
        return R_prev, []

    def try_R(R_try: Fraction) -> Optional[List[ClosureCert]]:
        if R_try <= R_prev:
            return []
        if 2 * R_try * R_try > (Fraction(1, 2) - Fraction(1, n + 1)) ** 2:
            return None
        certs: List[ClosureCert] = []
        for k in range(2, n - j + 1):
            if t3w_ok_rat(n, k, R_try):
                continue
            c = try_close_jk(
                n, r, Mn, dmax_tab, N_Q, facs, B_upper, B_tgt, lam_prev, j, k, R_try, allow_pdd=allow_pdd
            )
            if c is None:
                return None
            certs.append(c)
        return certs

    # First check full cap directly! (Usually succeeds on final step!)
    c_cap = try_R(R_cap)
    if c_cap is not None:
        return R_cap, c_cap

    # Binary search on integer ticks `t / r_grid_den` in `(R_prev, R_cap)`
    lo_tick = int(R_prev.numerator * r_grid_den // R_prev.denominator)
    hi_tick = int(R_cap.numerator * r_grid_den // R_cap.denominator)
    if hi_tick <= lo_tick:
        return R_prev, []
    best_R = R_prev
    best_certs: List[ClosureCert] = []
    lo, hi = lo_tick + 1, hi_tick
    while lo <= hi:
        mid = (lo + hi) // 2
        R_mid = Fraction(mid, r_grid_den)
        res = try_R(R_mid)
        if res is not None:
            best_R = R_mid
            best_certs = res
            lo = mid + 1
        else:
            hi = mid - 1
    return best_R, best_certs


def build_w_chain(
    n: int,
    r: int,
    Dcell: int,
    W_lo: Fraction,
    W_hi: Fraction,
    shape: ShapeCertRef,
    caps_q: List[Fraction],
    Mn: Fraction,
    dmax_tab: List[int],
    N_Q: int,
    facs: List[Tuple[int, int]],
    B_tgt: Fraction,
    B_prior: Optional[Fraction],
    allow_pdd: bool = True,
    max_steps: int = 20,
    r_grid_den: int = 2000,
    B_grid_den: int = 200,
) -> WChain:
    """Build a complete multi-step `WIntervalChainRat` for one `(W-interval, r)` cell."""
    m = n - 1 - r
    # Exact X = 4 * n^2 * Dcell / H_val
    X = Fraction(4 * n * n * Dcell) / shape.H_val
    init_Rs = base_rat_radii(n, m)
    curr_row = build_stage_row(n, r, X, init_Rs, B_grid_den=B_grid_den)
    steps: List[StageStep] = []

    for _step_idx in range(max_steps):
        if curr_row.B_prime <= B_tgt:
            break
        prod_ds = Fraction(1)
        for d in curr_row.ds:
            prod_ds *= d
        lam_exact = Fraction(Dcell) / prod_ds
        lam_prev = round_up_sig(lam_exact, sig=5)
        B_upper = curr_row.B_prime if B_prior is None else min(curr_row.B_prime, B_prior)

        next_Rs = list(curr_row.Rs)
        step_closures: List[ClosureCert] = []
        changed = False
        for j0 in range(m):
            j = j0 + 1
            if j > n - 2:
                continue
            cap_j = caps_q[j0]
            if cap_j <= 0 or cap_j <= curr_row.Rs[j0]:
                continue
            R_new, certs_j = max_closable_R_for_j(
                n, r, Mn, dmax_tab, N_Q, facs, B_upper, B_tgt, lam_prev,
                j, curr_row.Rs[j0], cap_j, allow_pdd=allow_pdd, r_grid_den=r_grid_den,
            )
            if R_new > curr_row.Rs[j0]:
                next_Rs[j0] = R_new
                step_closures.extend(certs_j)
                changed = True
        if not changed:
            break
        next_row = build_stage_row(n, r, X, next_Rs, B_grid_den=B_grid_den)
        # If no improvement in B' and not closing, stop
        steps.append(StageStep(lam_prev=lam_prev, next_row=next_row, closures=step_closures))
        curr_row = next_row
        if curr_row.B_prime <= B_tgt:
            break

    return WChain(
        r=r, Dcell=Dcell, W_lo=W_lo, W_hi=W_hi, shape=shape, X=X,
        init_row=build_stage_row(n, r, X, init_Rs, B_grid_den=B_grid_den),
        steps=steps,
    )


def verify_w_chain_exact(
    n: int,
    dmax_tab: List[int],
    Mn: Fraction,
    N_Q: int,
    facs: List[Tuple[int, int]],
    B_tgt: Fraction,
    B_prior: Optional[Fraction],
    caps_q: List[Fraction],
    chain: WChain,
) -> bool:
    """Bit-for-bit Python mirror of `FlagDispatch.checkWIntervalChainRat`."""
    m = n - 1 - chain.r
    if not (chain.r <= n - 1 and chain.Dcell > 0 and (chain.r != 0 or chain.Dcell == 1)):
        return False
    if chain.init_row.Rs != base_rat_radii(n, m):
        return False

    def check_row(row: StageRow) -> bool:
        if not (chain.X > 0 and len(row.Rs) == m and len(row.ds) == m):
            return False
        Fs = [4 * R * R for R in row.Rs]
        if not check_pool(Fs, row.ds):
            return False
        ratio = cell_ratio_q(n, chain.r, chain.X, row.ds)
        return check_rat_log_cert(n, ratio, row.B_prime, row.cert_m, row.cert_r, row.cert_t)

    if not check_row(chain.init_row):
        return False
    prev = chain.init_row
    for step in chain.steps:
        B_upper = prev.B_prime if B_prior is None else min(prev.B_prime, B_prior)
        prod_ds = Fraction(1)
        for d in prev.ds:
            prod_ds *= d
        if not (step.lam_prev > 0 and len(prev.ds) == m and Fraction(chain.Dcell) / prod_ds <= step.lam_prev):
            return False
        if not check_row(step.next_row):
            return False
        cl_map: Dict[Tuple[int, int], List[ClosureCert]] = {}
        for c in step.closures:
            cl_map.setdefault((c.j, c.k), []).append(c)
        for j0 in range(m):
            j = j0 + 1
            Rp = prev.Rs[j0]
            Rn = step.next_row.Rs[j0]
            if Rn == Rp:
                continue
            cap = caps_q[j0]
            if not (j <= n - 2 and 0 <= Rn <= cap and cap != 0):
                return False
            if 2 * Rn * Rn > (Fraction(1, 2) - Fraction(1, n + 1)) ** 2:
                return False
            for k in range(2, n - j + 1):
                if t3w_ok_rat(n, k, Rn):
                    continue
                ok_k = False
                for c in cl_map.get((j, k), []):
                    F = 4 * Rn * Rn
                    th2 = Fraction(2 ** j) * ((F / j) ** j)
                    if c.kind == "dmax":
                        if n - k >= len(dmax_tab):
                            continue
                        dmax = dmax_tab[n - k]
                        d2th2 = Fraction(dmax * dmax) * th2
                        if d2th2 >= 1:
                            continue
                        is_sharp = d2th2 < Fraction(1, n)
                        inner = Fraction(n - k) * d2th2 / (Fraction(k) * (1 - d2th2))
                        pref = rank_pref_pow_n(n, k, Mn, is_sharp, chain.r, step.lam_prev)
                        Xu = pref * (inner ** k)
                        if Xu > 0 and check_rat_log_cert(1, Xu, B_tgt, c.u_m, c.u_r, c.u_t):
                            ok_k = True
                            break
                    elif c.kind == "pdd":
                        gp2th2 = c.Gp * c.Gp * th2
                        if not (c.Gp > 0 and gp2th2 < 1 and c.dPd > 0):
                            continue
                        is_sharp = gp2th2 < Fraction(1, n)
                        inner = Fraction(n - k) * gp2th2 / (Fraction(k) * (1 - gp2th2))
                        pref = rank_pref_pow_n(n, k, Mn, is_sharp, chain.r, step.lam_prev)
                        Xu = pref * (inner ** k)
                        N_eff = N_Q * pdd_bonus_list(facs, k)
                        if not (B_upper + Fraction(c.kPd * c.cPd, c.dPd) <= c.mPd):
                            continue
                        lhs_pd = (Fraction(E_HI_NUM) ** c.mPd) * (Fraction(c.dPd) ** c.kPd)
                        rhs_pd = (
                            Fraction(N_eff) * (c.Gp ** (k - 1))
                            * (Fraction(E_HI_DEN) ** c.mPd)
                            * (Fraction(c.cPd + c.dPd) ** c.kPd)
                        )
                        if lhs_pd < rhs_pd and check_rat_log_cert(1, Xu, B_upper, c.u_m, c.u_r, c.u_t):
                            ok_k = True
                            break
                if not ok_k:
                    return False
        prev = step.next_row
    return prev.B_prime <= B_tgt


# =============================================================================
# §6  Active Rank Cells & Adaptive W-Interval Solver
# =============================================================================

def active_rank_caps(
    n: int,
    r_hi: int,
    sc_caps: Dict[Tuple[int, int], int],
    genum_caps: Optional[Dict[Tuple[int, int], int]],
) -> List[Tuple[int, int]]:
    """
    Returns sorted list of `(r, Dcell)` for active ranks `r in r_lo..r_hi`.
    For `r < r_hi`: `Dcell = max_{a in r+1..n} eff_cap(r, a)` (dropped if 0).
    For `r = r_hi`: `Dcell = max(max_a eff_cap(r_hi, a), (maxOddLe n)^r_hi)` to absorb overflow `R > r_hi`.
    """
    r_lo = r_lo_for(n)
    d_over = max_odd_le(n) ** r_hi
    out: List[Tuple[int, int]] = []
    for r in range(r_lo, r_hi + 1):
        max_d = 0
        for a in range(r + 1, n + 1):
            sv = sc_caps.get((r, a), 0)
            if genum_caps is not None and (r, a) in genum_caps:
                eff = min(sv, genum_caps[(r, a)])
            else:
                eff = sv
            if eff > max_d:
                max_d = eff
        if r == r_hi:
            max_d = max(max_d, d_over)
        if max_d > 0:
            out.append((r, max_d))
    return out


@dataclass
class IntervalBundle:
    W_lo: Fraction
    W_hi: Fraction
    caps_nat: List[Tuple[int, int]]
    chains: List[WChain]  # ordered by active ranks

    @property
    def max_B(self) -> Fraction:
        return max(c.final_B for c in self.chains)


def solve_interval(
    n: int,
    M: int,
    W_lo: Fraction,
    W_hi: Fraction,
    rank_cells: List[Tuple[int, int]],
    global_h: Dict[int, ShapeCertRef],
    w_certs: List[ShapeCertRef],
    Mn: Fraction,
    dmax_tab: List[int],
    N_Q: int,
    facs: List[Tuple[int, int]],
    B_tgt: Fraction,
    B_prior: Optional[Fraction],
    allow_pdd: bool,
    cap_den: int = 4000,
    r_grid_den: int = 2000,
    B_grid_den: int = 200,
) -> IntervalBundle:
    caps_nat = compute_rat_caps_nat(n, M, W_hi, cap_den=cap_den)
    caps_q = [Fraction(p, q) for p, q in caps_nat]
    chains: List[WChain] = []
    for r, Dcell in rank_cells:
        sh = best_shape_cert(r, W_lo, global_h, w_certs)
        ch = build_w_chain(
            n, r, Dcell, W_lo, W_hi, sh, caps_q, Mn, dmax_tab,
            N_Q, facs, B_tgt, B_prior, allow_pdd=allow_pdd,
            r_grid_den=r_grid_den, B_grid_den=B_grid_den,
        )
        chains.append(ch)
    return IntervalBundle(W_lo=W_lo, W_hi=W_hi, caps_nat=caps_nat, chains=chains)


def solve_adaptive_intervals(
    n: int,
    M: int,
    rank_cells: List[Tuple[int, int]],
    global_h: Dict[int, ShapeCertRef],
    w_certs: List[ShapeCertRef],
    Mn: Fraction,
    dmax_tab: List[int],
    N_Q: int,
    facs: List[Tuple[int, int]],
    B_tgt: Fraction,
    B_prior: Optional[Fraction],
    allow_pdd: bool = True,
    init_cuts: Optional[List[Fraction]] = None,
    max_intervals: int = 24,
    cap_den: int = 4000,
    r_grid_den: int = 2000,
    B_grid_den: int = 200,
) -> List[IntervalBundle]:
    """
    Solve across `[1/2, n/2]` with adaptive splitting on `SchurShapeWCerts*` grid points
    until EVERY interval achieves `max_B <= B_tgt` (or `max_intervals` is reached).
    """
    w_grid = sorted(set(c.W_lo for c in w_certs) | {Fraction(1, 2), Fraction(n, 2)})
    # Also include 1/8 multiples in (1/2, n/2) as fallback split points
    for num in range(5, 4 * n):
        f = Fraction(num, 8)
        if f not in w_grid:
            w_grid.append(f)
    w_grid = sorted(set(w_grid))

    if init_cuts:
        cuts = sorted(set([Fraction(1, 2), Fraction(n, 2)] + list(init_cuts)))
    else:
        cuts = [Fraction(1, 2), Fraction(n, 2)]

    bundles: List[IntervalBundle] = []
    for i in range(len(cuts) - 1):
        bundles.append(
            solve_interval(
                n, M, cuts[i], cuts[i + 1], rank_cells, global_h, w_certs,
                Mn, dmax_tab, N_Q, facs, B_tgt, B_prior, allow_pdd=allow_pdd,
                cap_den=cap_den, r_grid_den=r_grid_den, B_grid_den=B_grid_den,
            )
        )

    while len(bundles) < max_intervals:
        # Find worst interval exceeding B_tgt
        failing = [(idx, b) for idx, b in enumerate(bundles) if b.max_B > B_tgt]
        if not failing:
            break
        failing.sort(key=lambda x: x[1].max_B, reverse=True)
        idx, worst = failing[0]
        # Candidate split points strictly inside (W_lo, W_hi)
        inner_pts = [w for w in w_grid if worst.W_lo < w < worst.W_hi]
        if not inner_pts:
            # Fine dyadic midpoint
            mid = (worst.W_lo + worst.W_hi) / 2
            split_w = Fraction(int(round(float(mid) * 16)), 16)
            if not (worst.W_lo < split_w < worst.W_hi):
                break
        else:
            # Pick point closest to midpoint (prefer points present in w_certs for the bottleneck rank!)
            bn_r = max(worst.chains, key=lambda c: c.final_B).r
            bn_pts = [w for w in sorted(set(c.W_lo for c in w_certs if c.r == bn_r)) if worst.W_lo < w < worst.W_hi]
            pool = bn_pts if bn_pts else inner_pts
            mid_f = 0.5 * (float(worst.W_lo) + float(worst.W_hi))
            split_w = min(pool, key=lambda w: abs(float(w) - mid_f))
        left = solve_interval(
            n, M, worst.W_lo, split_w, rank_cells, global_h, w_certs,
            Mn, dmax_tab, N_Q, facs, B_tgt, B_prior, allow_pdd=allow_pdd,
            cap_den=cap_den, r_grid_den=r_grid_den, B_grid_den=B_grid_den,
        )
        right = solve_interval(
            n, M, split_w, worst.W_hi, rank_cells, global_h, w_certs,
            Mn, dmax_tab, N_Q, facs, B_tgt, B_prior, allow_pdd=allow_pdd,
            cap_den=cap_den, r_grid_den=r_grid_den, B_grid_den=B_grid_den,
        )
        bundles = bundles[:idx] + [left, right] + bundles[idx + 1:]

    return bundles


@dataclass
class LadderRung:
    kind: str  # "r0_global", "mr_global", "mixed_2iv"
    B_mid: Fraction
    r0_chain: Optional[WChain] = None
    r0_caps_nat: Optional[List[Tuple[int, int]]] = None
    bundles: Optional[List[IntervalBundle]] = None  # for mr_global (1 interval) or mixed_2iv ([right_bundle])
    w_cut: Optional[Fraction] = None  # for mixed_2iv


def build_bootstrap_ladder(
    n: int,
    M: int,
    rank_cells: List[Tuple[int, int]],
    global_h: Dict[int, ShapeCertRef],
    w_certs: List[ShapeCertRef],
    Mn: Fraction,
    dmax_tab: List[int],
    N_Q: int,
    facs: List[Tuple[int, int]],
    B_tgt: Fraction,
    cap_den: int = 4000,
    r_grid_den: int = 2000,
    B_grid_den: int = 100,
) -> List[LadderRung]:
    """
    Build a graduated 3-stage `B_prior` bootstrap ladder:
      Stage A: Global `r = 0` (`H0_VALS[n]`) ladder on `[1/2, n/2]` via `log_lt_of_global_r0_chain_rat`.
      Stage B: Global multi-rank ladder on `[1/2, n/2]` via `log_lt_of_w_sliced_multirank_chains_rat`.
      Stage C: Mixed 2-interval ladder (`[1/2, 2]` `r = 0` + `[2, n/2]` multi-rank) if still > `B_tgt + 4`.
    """
    H0_val = H0_VALS[n][0]
    sh0 = ShapeCertRef("r0", 0, Fraction(1, 2), Fraction(H0_val, 1), f"h0_shape_{N_WORD[n]}_{H0_val}")
    caps_glob_nat = compute_rat_caps_nat(n, M, Fraction(n, 2), cap_den=cap_den)
    caps_glob_q = [Fraction(p, q) for p, q in caps_glob_nat]

    ladder: List[LadderRung] = []
    B_cur: Optional[Fraction] = None

    # Estimate upper bound for initial r=0 binary search
    init0_B = int(math.ceil(float(build_stage_row(n, 0, Fraction(4 * n * n, H0_val), base_rat_radii(n, n - 1)).B_prime)))

    # Stage A: r = 0 global on [1/2, n/2]
    for _ in range(8):
        if B_cur is not None and B_cur <= B_tgt + 4:
            break
        lo_b = int(math.ceil(float(B_tgt)))
        hi_b = init0_B if B_cur is None else int(math.floor(float(B_cur))) - 1
        if hi_b < lo_b:
            break
        best_b: Optional[Fraction] = None
        best_ch: Optional[WChain] = None
        while lo_b <= hi_b:
            mid = (lo_b + hi_b) // 2
            ch = build_w_chain(
                n, 0, 1, Fraction(1, 2), Fraction(n, 2), sh0, caps_glob_q,
                Mn, dmax_tab, N_Q, facs, Fraction(mid), B_cur,
                allow_pdd=True, max_steps=25, r_grid_den=r_grid_den, B_grid_den=B_grid_den,
            )
            if ch.final_B <= Fraction(mid):
                best_b, best_ch = Fraction(mid), ch
                hi_b = mid - 1
            else:
                lo_b = mid + 1
        if best_b is None or best_ch is None or (B_cur is not None and best_b >= B_cur):
            break
        ladder.append(LadderRung(kind="r0_global", B_mid=best_b, r0_chain=best_ch, r0_caps_nat=caps_glob_nat))
        B_cur = best_b

    # Stage B: multi-rank global on [1/2, n/2]
    for _ in range(8):
        if B_cur is None or B_cur <= B_tgt + 4:
            break
        lo_b = int(math.ceil(float(B_tgt)))
        hi_b = int(math.floor(float(B_cur))) - 1
        if hi_b < lo_b:
            break
        best_b = None
        best_iv: Optional[IntervalBundle] = None
        while lo_b <= hi_b:
            mid = (lo_b + hi_b) // 2
            iv = solve_interval(
                n, M, Fraction(1, 2), Fraction(n, 2), rank_cells, global_h, w_certs,
                Mn, dmax_tab, N_Q, facs, Fraction(mid), B_cur, allow_pdd=True,
                cap_den=cap_den, r_grid_den=r_grid_den, B_grid_den=B_grid_den,
            )
            if iv.max_B <= Fraction(mid):
                best_b, best_iv = Fraction(mid), iv
                hi_b = mid - 1
            else:
                lo_b = mid + 1
        if best_b is None or best_iv is None or best_b >= B_cur:
            break
        ladder.append(LadderRung(kind="mr_global", B_mid=best_b, bundles=[best_iv]))
        B_cur = best_b

    # Stage C: sliding mixed 2-interval ([1/2, w_cut] r=0, [w_cut, n/2] multi-rank) if still > B_tgt + 4
    cand_cuts = [
        w for w in [Fraction(3, 1), Fraction(2, 1)]
        if Fraction(1, 2) < w < Fraction(n, 2)
    ]
    cut_caps_cache: Dict[Fraction, Tuple[List[Tuple[int, int]], List[Fraction]]] = {}
    for _ in range(8):
        if B_cur is None or B_cur <= B_tgt + 2:
            break
        lo_b = int(math.ceil(float(B_tgt)))
        hi_b = int(math.floor(float(B_cur))) - 1
        if hi_b < lo_b:
            break
        best_overall: Optional[Tuple[Fraction, Fraction, WChain, List[Tuple[int, int]], IntervalBundle]] = None
        for w_cut in cand_cuts:
            if w_cut not in cut_caps_cache:
                c_nat = compute_rat_caps_nat(n, M, w_cut, cap_den=cap_den)
                cut_caps_cache[w_cut] = (c_nat, [Fraction(p, q) for p, q in c_nat])
            caps_c_nat, caps_c_q = cut_caps_cache[w_cut]
            # Quick check at current upper bound `hi_b` before binary searching
            cur_hi = hi_b if best_overall is None else int(best_overall[0]) - 1
            if cur_hi < lo_b:
                break
            ch_l_hi = build_w_chain(
                n, 0, 1, Fraction(1, 2), w_cut, sh0, caps_c_q,
                Mn, dmax_tab, N_Q, facs, Fraction(cur_hi), B_cur,
                allow_pdd=True, max_steps=25, r_grid_den=r_grid_den, B_grid_den=B_grid_den,
            )
            if ch_l_hi.final_B > Fraction(cur_hi):
                continue
            iv_r_hi = solve_interval(
                n, M, w_cut, Fraction(n, 2), rank_cells, global_h, w_certs,
                Mn, dmax_tab, N_Q, facs, Fraction(cur_hi), B_cur, allow_pdd=True,
                cap_den=cap_den, r_grid_den=r_grid_den, B_grid_den=B_grid_den,
            )
            if iv_r_hi.max_B > Fraction(cur_hi):
                continue
            # Binary search tightest mid for this w_cut
            best_b = Fraction(cur_hi)
            best_ch0 = ch_l_hi
            best_iv_r = iv_r_hi
            lo_w, hi_w = lo_b, cur_hi - 1
            while lo_w <= hi_w:
                mid = (lo_w + hi_w) // 2
                ch_l = build_w_chain(
                    n, 0, 1, Fraction(1, 2), w_cut, sh0, caps_c_q,
                    Mn, dmax_tab, N_Q, facs, Fraction(mid), B_cur,
                    allow_pdd=True, max_steps=25, r_grid_den=r_grid_den, B_grid_den=B_grid_den,
                )
                if ch_l.final_B > Fraction(mid):
                    lo_w = mid + 1
                    continue
                iv_r = solve_interval(
                    n, M, w_cut, Fraction(n, 2), rank_cells, global_h, w_certs,
                    Mn, dmax_tab, N_Q, facs, Fraction(mid), B_cur, allow_pdd=True,
                    cap_den=cap_den, r_grid_den=r_grid_den, B_grid_den=B_grid_den,
                )
                if iv_r.max_B <= Fraction(mid):
                    best_b, best_ch0, best_iv_r = Fraction(mid), ch_l, iv_r
                    hi_w = mid - 1
                else:
                    lo_w = mid + 1
            best_overall = (best_b, w_cut, best_ch0, caps_c_nat, best_iv_r)
        if best_overall is None or best_overall[0] >= B_cur:
            break
        best_b, best_wcut, best_ch0, best_caps_nat, best_iv_r = best_overall
        ladder.append(LadderRung(
            kind="mixed_2iv", B_mid=best_b, r0_chain=best_ch0, r0_caps_nat=best_caps_nat,
            bundles=[best_iv_r], w_cut=best_wcut,
        ))
        B_cur = best_b
        # Also re-check if mr_global now drops even further!
        lo_m = int(math.ceil(float(B_tgt)))
        hi_m = int(math.floor(float(B_cur))) - 1
        if hi_m >= lo_m:
            iv_m = solve_interval(
                n, M, Fraction(1, 2), Fraction(n, 2), rank_cells, global_h, w_certs,
                Mn, dmax_tab, N_Q, facs, Fraction(hi_m), B_cur, allow_pdd=True,
                cap_den=cap_den, r_grid_den=r_grid_den, B_grid_den=B_grid_den,
            )
            if iv_m.max_B <= Fraction(hi_m):
                best_mb, best_miv = Fraction(hi_m), iv_m
                lo_mm, hi_mm = lo_m, hi_m - 1
                while lo_mm <= hi_mm:
                    mid = (lo_mm + hi_mm) // 2
                    iv_t = solve_interval(
                        n, M, Fraction(1, 2), Fraction(n, 2), rank_cells, global_h, w_certs,
                        Mn, dmax_tab, N_Q, facs, Fraction(mid), B_cur, allow_pdd=True,
                        cap_den=cap_den, r_grid_den=r_grid_den, B_grid_den=B_grid_den,
                    )
                    if iv_t.max_B <= Fraction(mid):
                        best_mb, best_miv = Fraction(mid), iv_t
                        hi_mm = mid - 1
                    else:
                        lo_mm = mid + 1
                ladder.append(LadderRung(kind="mr_global", B_mid=best_mb, bundles=[best_miv]))
                B_cur = best_mb

    return ladder


def find_best_bound_track(
    n: int,
    M: int,
    rank_cells: List[Tuple[int, int]],
    global_h: Dict[int, ShapeCertRef],
    w_certs: List[ShapeCertRef],
    Mn: Fraction,
    dmax_tab: List[int],
    D_val: int,
    facs: List[Tuple[int, int]],
    primes: List[int],
    B_tgt: Optional[Fraction],
    B_prior_init: Fraction,
    init_cuts: Optional[List[Fraction]] = None,
    max_intervals: int = 20,
    cap_den: int = 4000,
    r_grid_den: int = 2000,
    B_grid_den: int = 200,
) -> Tuple[List[LadderRung], Fraction, List[IntervalBundle]]:
    """
    Run graduated 3-stage `B_prior` bootstrap ladder followed by fine Phase 2b
    across adaptive W-intervals targeting `B_tgt`.
    """
    N_Q = 1
    for p in primes:
        N_Q *= p
    ln_DNQ = math.log(D_val * N_Q)
    if B_tgt is None:
        B_tgt = Fraction(int(math.floor((ln_DNQ - 0.02) * 100)), 100)

    ladder = build_bootstrap_ladder(
        n, M, rank_cells, global_h, w_certs, Mn, dmax_tab,
        N_Q, facs, B_tgt,
        cap_den=cap_den, r_grid_den=r_grid_den, B_grid_den=100,
    )
    B_prior_fine: Optional[Fraction] = ladder[-1].B_mid if ladder else B_prior_init

    bundles = solve_adaptive_intervals(
        n, M, rank_cells, global_h, w_certs, Mn, dmax_tab,
        N_Q, facs, B_tgt, B_prior_fine, allow_pdd=True,
        init_cuts=init_cuts, max_intervals=max_intervals,
        cap_den=cap_den, r_grid_den=r_grid_den, B_grid_den=B_grid_den,
    )
    return ladder, B_tgt, bundles


# =============================================================================
# §7  Lean 4 Code Emitter (`v4.37.0-rc1`: `module`, `public import`, `@[expose]`)
# =============================================================================

def emit_closure_lean(c: ClosureCert) -> str:
    if c.kind == "dmax":
        return f"(({c.j}, {c.k}), .dmax {{ m := {c.u_m}, r := {fmt_q(c.u_r)}, t := {c.u_t} }})"
    return (
        f"(({c.j}, {c.k}), .pdd ({fmt_q(c.Gp)}) "
        f"{{ m := {c.u_m}, r := {fmt_q(c.u_r)}, t := {c.u_t} }} "
        f"{c.mPd} {c.kPd} {c.cPd} {c.dPd})"
    )


def emit_chain_lean(name: str, ch: WChain) -> str:
    lines: List[str] = []
    lines.append(f"def {name} : WIntervalChainRat := {{")
    lines.append(f"  r := {ch.r},")
    lines.append(f"  X := {fmt_q(ch.X)},")
    lines.append(f"  Dcell := {ch.Dcell},")
    lines.append(f"  W_lo := {fmt_q(ch.W_lo)},")
    lines.append(f"  W_hi := {fmt_q(ch.W_hi)},")
    lines.append("  initRow := {")
    lines.append("    Rs := [" + ", ".join(fmt_q(x) for x in ch.init_row.Rs) + "],")
    lines.append("    ds := [" + ", ".join(fmt_q(x) for x in ch.init_row.ds) + "],")
    lines.append(f"    B' := {fmt_q(ch.init_row.B_prime)},")
    lines.append(
        f"    cert := {{ m := {ch.init_row.cert_m}, r := {fmt_q(ch.init_row.cert_r)}, t := {ch.init_row.cert_t} }}"
    )
    lines.append("  },")
    if not ch.steps:
        lines.append("  steps := []")
    else:
        lines.append("  steps := [")
        for s_idx, st in enumerate(ch.steps):
            lines.append("    {")
            lines.append(f"      lamPrev := {fmt_q(st.lam_prev)},")
            lines.append("      nextRow := {")
            lines.append("        Rs := [" + ", ".join(fmt_q(x) for x in st.next_row.Rs) + "],")
            lines.append("        ds := [" + ", ".join(fmt_q(x) for x in st.next_row.ds) + "],")
            lines.append(f"        B' := {fmt_q(st.next_row.B_prime)},")
            lines.append(
                f"        cert := {{ m := {st.next_row.cert_m}, r := {fmt_q(st.next_row.cert_r)}, t := {st.next_row.cert_t} }}"
            )
            lines.append("      },")
            if not st.closures:
                lines.append("      closures := []")
            else:
                lines.append("      closures := [")
                for c_idx, cl in enumerate(st.closures):
                    comma = "," if c_idx + 1 < len(st.closures) else ""
                    lines.append(f"        {emit_closure_lean(cl)}{comma}")
                lines.append("      ]")
            comma_s = "," if s_idx + 1 < len(ch.steps) else ""
            lines.append(f"    }}{comma_s}")
        lines.append("  ]")
    lines.append("}")
    return "\n".join(lines)


def emit_shape_proof_lean(ch: WChain) -> List[str]:
    """Emit the exact proof term of `MultiRankShapeCert` for `ch`."""
    sh = ch.shape
    H_str = fmt_q(sh.H_val)
    if sh.kind == "global_schur":
        return [
            f"exact MultiRankShapeCert.schurW (by omega) ({H_str}) (by norm_num) (by norm_num)",
            f"  (fun u' hu0 hu _ => by",
            f"    have h := {sh.thm_name} u' hu0 hu",
            f"    simp only [Staged.speedWeight, shapeQ] at h ⊢",
            f"    exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)",
            f"      (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)",
        ]
    elif sh.kind in ("schurW", "schurW_synth"):
        w_hyp = "hW" if sh.W_lo == ch.W_lo else f"(le_trans (by push_cast; norm_num : (({fmt_q(sh.W_lo)} : ℚ) : ℝ) ≤ (({fmt_q(ch.W_lo)} : ℚ) : ℝ)) hW)"
        return [
            f"exact MultiRankShapeCert.schurW (by omega) ({H_str}) (by norm_num) (by norm_num)",
            f"  (fun u' hu0 hu hW => by",
            f"    have h := {sh.thm_name} u' hu0 hu {w_hyp}",
            f"    simp only [Staged.speedWeight, shapeQ] at h ⊢",
            f"    exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)",
            f"      (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)",
        ]
    else:  # directW
        w_hyp = "hW" if sh.W_lo == ch.W_lo else f"(le_trans (by push_cast; norm_num : (({fmt_q(sh.W_lo)} : ℚ) : ℝ) ≤ (({fmt_q(ch.W_lo)} : ℚ) : ℝ)) hW)"
        return [
            f"exact MultiRankShapeCert.directW (by omega) ({H_str}) (by norm_num) (by norm_num)",
            f"  (fun u' hu0 hu hW => by",
            f"    have h := {sh.thm_name} u' hu0 hu {w_hyp}",
            f"    simp only [Staged.speedWeight, shapeQ] at h ⊢",
            f"    exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)",
            f"      (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)",
        ]


def emit_cover_proof_lean(n: int, bundles: List[IntervalBundle], iv_type: str, iv_list: str, prefix: str) -> List[str]:
    """Emit `hcover` proof for `Fin k` interval indices."""
    lines: List[str] = ["intro w hw0 hw1"]
    k = len(bundles)
    if k == 1:
        lines.append(
            f"exact ⟨⟨0, by omega⟩, by simp [{iv_list}], by norm_num [Wlo_{prefix}]; linarith, by norm_num [Whi_{prefix}]; linarith⟩"
        )
        return lines
    indent = ""
    for i in range(k - 1):
        whi = fmt_q(bundles[i].W_hi)
        lines.append(f"{indent}by_cases h{i} : w ≤ ({whi} : ℝ)")
        lines.append(
            f"{indent}· exact ⟨⟨{i}, by omega⟩, by simp [{iv_list}], by norm_num [Wlo_{prefix}]; linarith, by norm_num [Whi_{prefix}]; linarith⟩"
        )
        lines.append(f"{indent}· push Not at h{i}")
        indent += "  "
    lines.append(
        f"{indent}exact ⟨⟨{k - 1}, by omega⟩, by simp [{iv_list}], by norm_num [Wlo_{prefix}]; linarith, by norm_num [Whi_{prefix}]; linarith⟩"
    )
    return lines


def emit_genum_partition_helper(n: int, r_hi: int, genum_qual: str) -> str:
    """
    Emit a self-contained pure-kernel helper theorem combining
    `GenumCaps.HasRelationCellCaps n <genum_qual>` with `scCap{n}` +
    `FlagDispatch.no_greedy_odd_rank_le_two` (and `_three` for n >= 15).
    Zero extra axioms, zero `sorry`, zero `native_decide`.
    """
    r_lo = r_lo_for(n)
    word = N_WORD[n]
    sc_name = f"scCap{n}"
    rankR_thm = f"rankR_det_le_scCap{n}"
    riesz_thm = f"LonelyRunner.rieszDelta_{word}_ge"
    d_over = max_odd_le(n) ** r_hi
    if r_lo == 3:
        delta_bnd_expr = "(3 : ℝ)"
        small_rank_proof = (
            "      exact (no_greedy_odd_rank_le_two hR1 (by omega) (by omega) hv.1 hv_inj hδ_lo\n"
            "        hriesz_orig hh_O hh_li hh_span).elim"
        )
    else:
        delta_bnd_expr = "(14 : ℝ) / 3"
        small_rank_proof = (
            "      by_cases hR3 : R = 3\n"
            "      · subst hR3\n"
            "        exact (no_greedy_odd_rank_three (by omega) hv.1 hv_inj hδ_lo\n"
            "          hriesz_orig hh_O hh_li hh_mono hh_span hh_greedy).elim\n"
            "      · exact (no_greedy_odd_rank_le_two hR1 (by omega) (by omega) hv.1 hv_inj (by linarith)\n"
            "          hriesz_orig hh_O hh_li hh_span).elim"
        )
    return f"""/-- Combined Track `G` relation-rank partition for `n = {n}` (`k = {n+1}`):
merges `GenumCaps.HasRelationCellCaps {n} {genum_qual}` (for cells present in `{genum_qual}`,
automatically eliminating `maxg = 0` cells) with `RelationCaps*.{rankR_thm}` (for all other cells),
plus sharp odd-weight Hadamard overflow `≤ ({max_odd_le(n)}) ^ {r_hi}` for `R > {r_hi}`. -/
private def effCapG_{n} (r a : ℕ) : ℕ :=
  match GenumCaps.cellMaxg? {genum_qual} r a with
  | some m => min ({sc_name} r a) m
  | none => {sc_name} r a

private theorem exists_dual_basis_genum_{n}
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps {n} {genum_qual})
    {{v : Fin {n} → ℕ}} (hv : IsCounterexample v) :
    (∃ (r a : ℕ) (h : Fin r → Fin {n} → ℤ),
      {r_lo} ≤ r ∧ r ≤ {r_hi} ∧ r + 1 ≤ a ∧ a ≤ {n} ∧ 0 < effCapG_{n} r a ∧
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin r, ∑ s : Fin {n}, h k s * (v s : ℤ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ (effCapG_{n} r a : ℝ)) ∨
    (∃ (h : Fin {r_hi} → Fin {n} → ℤ),
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin {r_hi}, ∑ s : Fin {n}, h k s * (v s : ℤ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ (({d_over} : ℕ) : ℝ)) := by
  classical
  have hv_inj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hδ_lo : {delta_bnd_expr} ≤ rieszDelta {n} := by
    have h := {riesz_thm}; push_cast at h; linarith
  have hδ_pos : 0 < rieszDelta {n} := by linarith
  obtain ⟨R, h_raw, _, hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ := exists_greedy_odd_basis v
  have hriesz_orig := riesz_odd_sub_even_gt_delta (by omega : 2 ≤ {n}) hv.1 hv.2
  have hR1 : 1 ≤ R := by
    by_contra hR0
    have hRz : R = 0 := by omega
    have hO_empty : (ternaryRels v).filter (fun z => Odd (l1Weight z)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hsp := hh_span x hx
      have h0 : vecQ x = 0 := by
        have hemp : (Set.range fun k : Fin R => vecQ (h_raw k)) = ∅ := by
          subst hRz; exact Set.range_eq_empty _
        rw [hemp, Submodule.span_empty, Submodule.mem_bot] at hsp
        exact hsp
      have hx0 : x = 0 := funext fun i => Int.cast_eq_zero.mp (congrFun h0 i)
      have hodd := (Finset.mem_filter.mp hx).2
      rw [hx0, l1Weight_zero] at hodd
      exact Nat.not_odd_zero hodd
    rw [hO_empty, Finset.sum_empty] at hriesz_orig
    have hE_nn : 0 ≤ ∑ h ∈ (ternaryRels v).filter (fun h => h ≠ 0 ∧ Even (l1Weight h)),
        (rieszDelta {n} + (l1Weight h : ℝ)) / (2 : ℝ) ^ l1Weight h :=
      Finset.sum_nonneg fun h _ => div_nonneg (by positivity) (by positivity)
    linarith
  let U : Submodule ℚ (Fin {n} → ℚ) := Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_raw k))
  let S : Finset (Fin {n}) := Finset.univ.filter fun s : Fin {n} => ∃ k : Fin R, h_raw k s ≠ 0
  have hS_eq_supp : suppSub U = S := by
    ext s
    simp only [suppSub, S, U, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, hus⟩
      by_contra hnone
      push Not at hnone
      have hu0 : u s = 0 := by
        refine Submodule.span_induction (p := fun y _ => y s = 0) ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨k, rfl⟩; simp [vecQ, hnone k]
        · simp
        · intro y₁ y₂ _ _ h1 h2; simp [h1, h2]
        · intro c y _ hy; simp [hy]
      exact hus hu0
    · rintro ⟨k, hk⟩
      exact ⟨vecQ (h_raw k), Submodule.subset_span ⟨k, rfl⟩, by simpa [vecQ] using hk⟩
  by_cases hlt : R < {r_lo}
  ·
{small_rank_proof}
  · by_cases hle : R ≤ {r_hi}
    · left
      let emb : Fin S.card ↪o Fin {n} := S.orderEmbOfFin rfl
      let v_sub : Fin S.card → ℕ := fun i => v (emb i)
      let h_sub : Fin R → Fin S.card → ℤ := fun k i => h_raw k (emb i)
      have hraw_zero_out : ∀ (k : Fin R) (s : Fin {n}), s ∉ S → h_raw k s = 0 := by
        intro k s hs; by_contra hne; exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨k, hne⟩⟩)
      have hspan_zero_out : ∀ {{x : Fin {n} → ℤ}}, vecQ x ∈ U → ∀ s ∉ S, x s = 0 := by
        intro x hx s hs
        have hq : vecQ x s = 0 := by
          refine Submodule.span_induction (p := fun y _ => y s = 0) ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨k, rfl⟩; simp [vecQ, hraw_zero_out k s hs]
          · simp
          · intro y₁ y₂ _ _ h1 h2; simp [h1, h2]
          · intro c y _ hy; simp [hy]
        exact Int.cast_eq_zero.mp hq
      have hO_zero_out : ∀ {{x : Fin {n} → ℤ}},
          x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) → ∀ s ∉ S, x s = 0 :=
        fun hx => hspan_zero_out (hh_span _ hx)
      have hext_restrict : ∀ {{x : Fin {n} → ℤ}}, (∀ s ∉ S, x s = 0) →
          extendFromSupport S rfl (fun i => x (emb i)) = x := by
        intro x hx; funext s; by_cases hs : s ∈ S
        · unfold extendFromSupport; simp only [hs, ↓reduceDIte]
          have hval : emb ((S.orderIsoOfFin rfl).symm ⟨s, hs⟩) = s := by
            change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨s, hs⟩)).1 = s; simp
          rw [hval]
        · rw [extendFromSupport_apply_notMem S rfl _ hs, hx s hs]
      have hrestrict_ext : ∀ (y : Fin S.card → ℤ),
          (fun i => extendFromSupport S rfl y (emb i)) = y := fun y => by
        funext i; exact extendFromSupport_apply_emb S rfl y i
      have hext_mem_ter : ∀ {{y : Fin S.card → ℤ}},
          y ∈ ternaryRels v_sub ↔ extendFromSupport S rfl y ∈ ternaryRels v := by
        intro y; rw [mem_ternaryRels, mem_ternaryRels, extendFromSupport_dot_eq S rfl y v]
        constructor
        · rintro ⟨hbox, hdot⟩; refine ⟨fun s => ?_, hdot⟩
          by_cases hs : s ∈ S
          · unfold extendFromSupport; simp only [hs, ↓reduceDIte]; exact hbox _
          · rw [extendFromSupport_apply_notMem S rfl y hs]; exact Or.inr (Or.inl rfl)
        · rintro ⟨hbox, hdot⟩; refine ⟨fun i => ?_, hdot⟩
          have h1 := hbox (emb i); rwa [extendFromSupport_apply_emb S rfl y i] at h1
      have hv_sub_pos : ∀ i, 0 < v_sub i := fun i => hv.1 (emb i)
      have hv_sub_inj : Function.Injective v_sub := fun i₁ i₂ h => emb.injective (hv_inj h)
      have hh_sub_li : LinearIndependent ℚ (fun k : Fin R => vecQ (h_sub k)) := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        refine Fintype.linearIndependent_iff.mp hh_li c ?_; funext s
        by_cases hs : s ∈ S
        · let i := (S.orderIsoOfFin rfl).symm ⟨s, hs⟩
          have hval : emb i = s := by
            change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨s, hs⟩)).1 = s; simp
          have hi := congrFun hc i
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecQ, h_sub, hval] using hi
        · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecQ]
          exact Finset.sum_eq_zero fun k _ => by simp [hraw_zero_out k s hs]
      have hh_sub_O : ∀ k : Fin R, h_sub k ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)) := by
        intro k; have hk := hh_O k
        have heq : extendFromSupport S rfl (h_sub k) = h_raw k := hext_restrict (hraw_zero_out k)
        rw [Finset.mem_filter] at hk ⊢
        refine ⟨hext_mem_ter.mpr (heq.symm ▸ hk.1), ?_⟩
        rw [← extendFromSupport_l1Weight S rfl (h_sub k), heq]; exact hk.2
      have hwt_sub_eq : ∀ k : Fin R, l1Weight (h_sub k) = l1Weight (h_raw k) := fun k => by
        rw [← extendFromSupport_l1Weight S rfl (h_sub k), hext_restrict (hraw_zero_out k)]
      have hRa : R + 1 ≤ S.card := by
        have hR_le_a : R ≤ S.card := by
          have h := hh_sub_li.fintype_card_le_finrank
          simpa [Module.finrank_pi, Fintype.card_fin] using h
        have ha_pos : 0 < S.card := by omega
        let f : Option (Fin R) → (Fin S.card → ℚ) := fun o =>
          match o with | none => fun i => (v_sub i : ℚ) | some k => vecQ (h_sub k)
        have hf_li : LinearIndependent ℚ f := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          have hdot_v : c none * (∑ i : Fin S.card, (v_sub i : ℚ) ^ 2) = 0 := by
            have h0 : ∑ i : Fin S.card, (∑ o : Option (Fin R), c o * f o i) * (v_sub i : ℚ) = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              have hi := congrFun hc i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
              rw [hi, zero_mul]
            have hsplit : ∑ i : Fin S.card, (∑ o : Option (Fin R), c o * f o i) * (v_sub i : ℚ) =
                c none * (∑ i : Fin S.card, (v_sub i : ℚ) ^ 2) +
                ∑ k : Fin R, c (some k) * (∑ i : Fin S.card, (h_sub k i : ℚ) * (v_sub i : ℚ)) := by
              simp_rw [Fintype.sum_option, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun i _ => by simp [f, sq]; ring
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by simp [f, vecQ]; ring
            have horth_k : ∀ k : Fin R, ∑ i : Fin S.card, (h_sub k i : ℚ) * (v_sub i : ℚ) = 0 := fun k => by
              have hZ := (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_sub_O k)).1).2
              have hQ : ((∑ i : Fin S.card, h_sub k i * (v_sub i : ℤ) : ℤ) : ℚ) = 0 := by exact_mod_cast hZ
              simpa [Int.cast_sum, Int.cast_mul] using hQ
            rw [hsplit] at h0; simp only [horth_k, mul_zero, Finset.sum_const_zero, add_zero] at h0; exact h0
          have hv2_pos : (0 : ℚ) < ∑ i : Fin S.card, (v_sub i : ℚ) ^ 2 :=
            Finset.sum_pos (fun i _ => sq_pos_of_pos (Nat.cast_pos.mpr (hv_sub_pos i))) ⟨⟨0, ha_pos⟩, Finset.mem_univ _⟩
          have hc_none : c none = 0 := (mul_eq_zero.mp hdot_v).resolve_right hv2_pos.ne'
          have hc_some : ∀ k : Fin R, c (some k) = 0 := by
            refine Fintype.linearIndependent_iff.mp hh_sub_li (fun k => c (some k)) ?_; funext i
            have hi := congrFun hc i
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fintype.sum_option, hc_none] using hi
          intro o; cases o with | none => exact hc_none | some k => exact hc_some k
        have hcard_le := hf_li.fintype_card_le_finrank
        simp only [Fintype.card_option, Fintype.card_fin, Module.finrank_pi] at hcard_le; omega
      have ha_le : S.card ≤ {n} := (Finset.card_le_univ S).trans (by simp)
      -- First obtain `scCap` bound via support restriction
      have hodd_sum_eq :
          ∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
            (rieszDelta {n} + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x =
          ∑ y ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
            (rieszDelta {n} + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y := by
        refine Finset.sum_bij (fun x _ => fun i => x (emb i))
          (fun x hx => by
            rw [Finset.mem_filter] at hx ⊢
            have heq := hext_restrict (hO_zero_out (Finset.mem_filter.mpr hx))
            refine ⟨hext_mem_ter.mpr (heq.symm ▸ hx.1), ?_⟩
            rw [← extendFromSupport_l1Weight S rfl (fun i => x (emb i)), heq]; exact hx.2)
          (fun x₁ hx₁ x₂ hx₂ h => by
            rw [← hext_restrict (hO_zero_out hx₁), ← hext_restrict (hO_zero_out hx₂), h])
          (fun y hy => by
            rw [Finset.mem_filter] at hy
            refine ⟨extendFromSupport S rfl y, ?_, hrestrict_ext y⟩
            rw [Finset.mem_filter, extendFromSupport_l1Weight]; exact ⟨hext_mem_ter.mp hy.1, hy.2⟩)
          (fun x hx => by
            rw [← extendFromSupport_l1Weight S rfl (fun i => x (emb i)), hext_restrict (hO_zero_out hx)])
      have heven_sum_le :
          ∑ y ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
            (rieszDelta {n} + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y ≤
          ∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
            (rieszDelta {n} + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
        let imgE := ((ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))).image (extendFromSupport S rfl)
        have hsubE : imgE ⊆ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          rw [Finset.mem_filter] at hy ⊢
          refine ⟨hext_mem_ter.mp hy.1, ?_, by rw [extendFromSupport_l1Weight]; exact hy.2.2⟩
          intro h0; apply hy.2.1; rw [← hrestrict_ext y, h0]; rfl
        have hEq_img :
            ∑ y ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
              (rieszDelta {n} + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y =
            ∑ x ∈ imgE, (rieszDelta {n} + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
          rw [Finset.sum_image (fun y₁ _ y₂ _ h => by rw [← hrestrict_ext y₁, ← hrestrict_ext y₂, h])]
          exact Finset.sum_congr rfl fun y _ => by rw [extendFromSupport_l1Weight]
        rw [hEq_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsubE fun x _ _ => div_nonneg (by positivity) (by positivity)
      have hriesz_sub :
          rieszDelta {n} <
            (∑ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
              (rieszDelta {n} + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
            (∑ x ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
              (rieszDelta {n} + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by linarith
      have hspan_iff : ∀ (m_k : ℕ) (hm_k : m_k ≤ R) (y : Fin S.card → ℤ),
          vecQ y ∈ Submodule.span ℚ (Set.range fun k : Fin m_k => vecQ (h_sub ⟨k.1, by omega⟩)) ↔
          vecQ (extendFromSupport S rfl y) ∈
            Submodule.span ℚ (Set.range fun k : Fin m_k => vecQ (h_raw ⟨k.1, by omega⟩)) := by
        intro m_k hm_k y; rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
        constructor
        · rintro ⟨c, hc⟩; refine ⟨c, ?_⟩; funext s
          by_cases hs : s ∈ S
          · let i := (S.orderIsoOfFin rfl).symm ⟨s, hs⟩
            have hval : emb i = s := by
              change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨s, hs⟩)).1 = s; simp
            have hi := congrFun hc i
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, h_sub, extendFromSupport, hs, hval] using hi
          · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ,
              extendFromSupport_apply_notMem S rfl y hs, Int.cast_zero]
            exact Finset.sum_eq_zero fun k _ => by simp [hraw_zero_out ⟨k.1, by omega⟩ s hs]
        · rintro ⟨c, hc⟩; refine ⟨c, ?_⟩; funext i
          have hi := congrFun hc (emb i)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, h_sub] at hi ⊢
          rwa [extendFromSupport_apply_emb S rfl y i] at hi
      obtain ⟨b_sc, hb_sc_li, hb_sc_v, _, hb_sc_det⟩ := {rankR_thm} (by omega) (by omega) hRa ha_le
        hv_sub_pos hv_sub_inj hriesz_sub hh_sub_O hh_sub_li
        (fun k₁ k₂ h12 => by rw [hwt_sub_eq k₁, hwt_sub_eq k₂]; exact hh_mono k₁ k₂ h12)
        (fun y hy => by
          rw [Finset.mem_filter] at hy
          exact (hspan_iff R le_rfl y).mpr (hh_span _ (by
            rw [Finset.mem_filter, extendFromSupport_l1Weight]; exact ⟨hext_mem_ter.mp hy.1, hy.2⟩)))
        (fun j y hy hnot => by
          rw [Finset.mem_filter] at hy
          have hmem_O : extendFromSupport S rfl y ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) := by
            rw [Finset.mem_filter, extendFromSupport_l1Weight]; exact ⟨hext_mem_ter.mp hy.1, hy.2⟩
          rw [hwt_sub_eq j, ← extendFromSupport_l1Weight S rfl y]
          exact hh_greedy j _ hmem_O (fun hm => hnot ((hspan_iff j.1 j.isLt.le y).mpr hm)))
        (fun i => (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl i)).2)
      have hext_sc := extend_dual_basis_from_support S rfl v b_sc hb_sc_li hb_sc_v
      have hsc_pos : 0 < {sc_name} R S.card := by
        have hposR : (0 : ℝ) < ({sc_name} R S.card : ℝ) :=
          lt_of_lt_of_le (gramMat_det_pos_of_linearIndependent hb_sc_li) hb_sc_det
        exact_mod_cast hposR
      -- Now combine with `GenumCaps.cellMaxg? {genum_qual} R S.card`!
      cases hopt : GenumCaps.cellMaxg? {genum_qual} R S.card with
      | none =>
        refine ⟨R, S.card, fun k => extendFromSupport S rfl (b_sc k),
          by omega, hle, hRa, ha_le, by simpa [effCapG_{n}, hopt] using hsc_pos,
          hext_sc.1, hext_sc.2.1, ?_⟩
        simpa [effCapG_{n}, hopt] using hext_sc.2.2.2.1.trans_le hb_sc_det
      | some m_g =>
        have hmem := GenumCaps.mem_of_cellMaxg?_eq_some hopt
        have hsupp_card : (suppSub (Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_raw k)))).card = S.card :=
          congrArg Finset.card hS_eq_supp
        obtain ⟨hm_ne0, b_g, hb_g_li, hb_g_v, _, hb_g_det⟩ :=
          hgenum v hv.1 hv_inj hv.2 ⟨R, S.card, m_g⟩ hmem h_raw
            ⟨hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ hsupp_card
        have hm_pos : 0 < m_g := Nat.pos_of_ne_zero hm_ne0
        have heff_pos : 0 < effCapG_{n} R S.card := by
          simp only [effCapG_{n}, hopt]; exact lt_min hsc_pos hm_pos
        by_cases hcmp : {sc_name} R S.card ≤ m_g
        · refine ⟨R, S.card, fun k => extendFromSupport S rfl (b_sc k),
            by omega, hle, hRa, ha_le, heff_pos, hext_sc.1, hext_sc.2.1, ?_⟩
          have hmin : effCapG_{n} R S.card = {sc_name} R S.card := by
            simp [effCapG_{n}, hopt, Nat.min_eq_left hcmp]
          rw [hmin]; exact hext_sc.2.2.2.1.trans_le hb_sc_det
        · refine ⟨R, S.card, b_g, by omega, hle, hRa, ha_le, heff_pos, hb_g_li, hb_g_v, ?_⟩
          have hmin : effCapG_{n} R S.card = m_g := by
            simp [effCapG_{n}, hopt, Nat.min_eq_right (Nat.le_of_not_ge hcmp)]
          rw [hmin, ← gramMat_eq_mul_transpose (fun k s => (b_g k s : ℝ))]
          exact hb_g_det
    · right
      let b_tr : Fin {r_hi} → Fin {n} → ℤ := fun k => h_raw ⟨k.1, by omega⟩
      have hb_liQ : LinearIndependent ℚ (fun k : Fin {r_hi} => vecQ (b_tr k)) :=
        hh_li.comp (fun k : Fin {r_hi} => (⟨k.1, by omega⟩ : Fin R))
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      have hb_liR : LinearIndependent ℝ (fun k : Fin {r_hi} => vecR (b_tr k)) :=
        linearIndependent_real_of_rat hb_liQ
      have hb_v : ∀ k : Fin {r_hi}, ∑ s : Fin {n}, b_tr k s * (v s : ℤ) = 0 :=
        fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).1).2
      have hdet_tr : (gramMat (fun k : Fin {r_hi} => vecR (b_tr k))).det ≤ (({d_over} : ℕ) : ℝ) := by
        have hhad := gramMat_det_le_prod_normSq (fun k : Fin {r_hi} => vecR (b_tr k))
        have hterm : ∀ k : Fin {r_hi}, normSq (vecR (b_tr k)) ≤ ({max_odd_le(n)} : ℝ) := fun k => by
          have hkO := Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)
          have htern := (mem_ternaryRels.mp hkO.1).1
          have hns_eq : normSq (vecR (b_tr k)) = (l1Weight (b_tr k) : ℝ) := by
            unfold normSq l1Weight vecR
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rcases htern s with hs | hs | hs <;> simp [b_tr, hs]
          rw [hns_eq]
          have hle_n : l1Weight (b_tr k) ≤ {n} := by
            unfold l1Weight
            calc ∑ s : Fin {n}, (b_tr k s).natAbs
                ≤ ∑ _s : Fin {n}, 1 := Finset.sum_le_sum fun s _ => by
                    rcases htern s with hs | hs | hs <;> simp [b_tr, hs]
              _ = {n} := by simp
          have hodd : l1Weight (b_tr k) % 2 = 1 := Nat.odd_iff.mp hkO.2
          exact_mod_cast (by omega : l1Weight (b_tr k) ≤ {max_odd_le(n)})
        have hprod : ∏ k : Fin {r_hi}, normSq (vecR (b_tr k)) ≤ (({d_over} : ℕ) : ℝ) := by
          calc ∏ k : Fin {r_hi}, normSq (vecR (b_tr k))
              ≤ ∏ _k : Fin {r_hi}, ({max_odd_le(n)} : ℝ) :=
                prod_le_prod_nonneg Finset.univ (fun k _ => normSq_nonneg _) (fun k _ => hterm k)
            _ = (({d_over} : ℕ) : ℝ) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
        exact hhad.trans hprod
      refine ⟨b_tr, hb_liR, hb_v, ?_⟩
      rw [← gramMat_eq_mul_transpose (fun k s => (b_tr k s : ℝ))]
      exact hdet_tr
"""


def emit_phase_block_lean(
    n: int,
    M: int,
    prefix: str,
    bundles: List[IntervalBundle],
    rank_cells: List[Tuple[int, int]],
    nq_expr: str,
    facs_expr: str,
    b_tgt_expr: str,
    b_prior_expr: str,
    Mn_name: str,
    caps_emitted: Dict[Tuple[int, int], str],
) -> Tuple[str, str]:
    """Emit deduplicated caps, chains, and `decide +kernel` checks for one phase (`bundles`)."""
    lines: List[str] = []
    num_iv = len(bundles)
    num_r = len(rank_cells)
    for iv_idx, b in enumerate(bundles):
        wp, wq = b.W_hi.numerator, b.W_hi.denominator
        cap_key = (wp, wq)
        if cap_key not in caps_emitted:
            cap_base = f"caps_{n}_w{wp}_{wq}"
            caps_emitted[cap_key] = cap_base
            pairs_str = ", ".join(f"({p}, {q})" for p, q in b.caps_nat)
            lines.append(f"def {cap_base}_pairs : List (ℕ × ℕ) :=")
            lines.append(f"  [{pairs_str}]")
            lines.append(f"def {cap_base} : List ℚ := ratCapsToList {cap_base}_pairs")
            lines.append(
                f"theorem {cap_base}_ok : checkRatCapsNatDyadic {n} {M} {wp} {wq} {cap_base}_pairs = true := by"
            )
            lines.append("  decide +kernel")
            lines.append("")
        cap_base = caps_emitted[cap_key]
        for ch in b.chains:
            cname = f"chain_{prefix}_i{iv_idx}_r{ch.r}"
            lines.append(emit_chain_lean(cname, ch))
            lines.append("")
            lines.append(f"theorem {cname}_ok :")
            lines.append(
                f"    checkWIntervalChainRat {n} (GcdShiftGen.dmaxTable {n}) {Mn_name} {nq_expr} {facs_expr}"
            )
            lines.append(
                f"      {b_tgt_expr} {b_prior_expr} {cap_base} {cname} = true := by"
            )
            lines.append("  decide +kernel")
            lines.append("")

    # Helper dispatch functions for this phase
    lines.append(f"private def Wlo_{prefix} (iv : Fin {num_iv}) : ℚ :=")
    lines.append("  match iv.1 with")
    for iv_idx, b in enumerate(bundles):
        pat = "_" if iv_idx == num_iv - 1 else str(iv_idx)
        lines.append(f"  | {pat} => {fmt_q(b.W_lo)}")
    lines.append("")
    lines.append(f"private def Whi_{prefix} (iv : Fin {num_iv}) : ℚ :=")
    lines.append("  match iv.1 with")
    for iv_idx, b in enumerate(bundles):
        pat = "_" if iv_idx == num_iv - 1 else str(iv_idx)
        lines.append(f"  | {pat} => {fmt_q(b.W_hi)}")
    lines.append("")
    lines.append(f"private def capsOf_{prefix} (iv : Fin {num_iv}) : List ℚ :=")
    lines.append("  match iv.1 with")
    for iv_idx, b in enumerate(bundles):
        pat = "_" if iv_idx == num_iv - 1 else str(iv_idx)
        cap_base = caps_emitted[(b.W_hi.numerator, b.W_hi.denominator)]
        lines.append(f"  | {pat} => {cap_base}")
    lines.append("")
    lines.append(f"private def chainOf_{prefix} (iv : Fin {num_iv}) (c : Fin {num_r}) : WIntervalChainRat :=")
    lines.append("  match iv.1, c.1 with")
    for iv_idx, b in enumerate(bundles):
        iv_pat = "_" if iv_idx == num_iv - 1 else str(iv_idx)
        for r_idx, ch in enumerate(b.chains):
            r_pat = "_" if r_idx == num_r - 1 else str(r_idx)
            lines.append(f"  | {iv_pat}, {r_pat} => chain_{prefix}_i{iv_idx}_r{ch.r}")
    lines.append("")
    lines.append(f"private def ivList_{prefix} : List (Fin {num_iv}) := List.finRange {num_iv}")
    lines.append("")
    return "\n".join(lines), prefix


def emit_multirank_subproofs(
    n: int,
    prefix: str,
    bundles: List[IntervalBundle],
    rank_cells: List[Tuple[int, int]],
    r_hi: int,
    is_track_g: bool,
    with_v_arg: bool,
) -> List[str]:
    """Emit the 6 tactic blocks (`hcover`, `hW_match`, `hdispatch`, `hshape`, `hcaps`, `hchk`) for `log_lt_of_w_sliced_multirank_chains_rat` or `lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat`."""
    lines: List[str] = []
    num_iv = len(bundles)
    num_r = len(rank_cells)
    r_lo = r_lo_for(n)
    word = N_WORD[n]
    d_over = max_odd_le(n) ** r_hi

    iv_sep = ";" if num_iv == 1 else "<;>"
    r_sep = ";" if num_r == 1 else "<;>"

    # 1) hcover
    lines.append("  · " + "\n    ".join(emit_cover_proof_lean(n, bundles, f"Fin {num_iv}", f"ivList_{prefix}", prefix)))

    # 2) hW_match
    lines.append("  · intro iv _ c")
    lines.append("    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩")
    lines.append(f"    interval_cases ivk {iv_sep} interval_cases ck {r_sep} exact ⟨rfl, rfl⟩")

    # 3) hdispatch
    if with_v_arg:
        lines.append("  · intro v hv _ iv _")
    else:
        lines.append("  · intro iv _")
    if not is_track_g:
        # Track P: use FlagDispatch.exists_dual_basis_of_profile_partition_ge{3,4}
        ge_thm = "exists_dual_basis_of_profile_partition_ge3" if r_lo == 3 else "exists_dual_basis_of_profile_partition_ge4"
        delta_bnd = "(3 : ℝ)" if r_lo == 3 else "(14 : ℝ) / 3"
        sc_name = f"scCap{n}"
        rankR_thm = f"rankR_det_le_scCap{n}"
        lines.append(f"    have hδ : {delta_bnd} ≤ rieszDelta {n} := by")
        lines.append(f"      have h := LonelyRunner.rieszDelta_{word}_ge; push_cast at h; linarith")
        lines.append(f"    have hpart := FlagDispatch.{ge_thm}")
        lines.append(f"      (n := {n}) (r_hi := {r_hi}) (by omega) hδ")
        lines.append(f"      {sc_name} {d_over} (by decide) hprev hv")
        lines.append(f"      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by")
        lines.append(f"        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := {rankR_thm} hr_lo (by omega) hra ha")
        lines.append(f"          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full")
        lines.append(f"        exact ⟨b, hb_li, hb_v, hb_det⟩)")
        lines.append(f"    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩")
        lines.append(f"    · have hrcap : {sc_name} r a ≤ (chainOf_{prefix} iv ⟨r - {r_lo}, by omega⟩).Dcell := by")
        lines.append(f"        rcases iv with ⟨ivk, hiv⟩")
        lines.append(f"        interval_cases r")
        for idx_r, (rv, dv) in enumerate(rank_cells):
            lines.append(f"        · have hrow : {sc_name} {rv} a ≤ {dv} := scCap{n}_P_rowCap_{rv} a hra ha_le")
            lines.append(f"          interval_cases ivk {iv_sep} exact hrow")
        lines.append(f"      have hr_eq : (chainOf_{prefix} iv ⟨r - {r_lo}, by omega⟩).r = r := by")
        if num_iv == 1:
            lines.append(f"        rcases iv with ⟨ivk, hiv⟩; interval_cases r {r_sep} (interval_cases ivk; rfl)")
        else:
            lines.append(f"        rcases iv with ⟨ivk, hiv⟩; interval_cases r {r_sep} interval_cases ivk <;> rfl")
        lines.append(f"      refine ⟨⟨r - {r_lo}, by omega⟩, fun k => h (Fin.cast hr_eq k),")
        lines.append(f"        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),")
        lines.append(f"        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩")
        lines.append(f"      have hM : ∀ {{r' : ℕ}} (heq : r' = r),")
        lines.append(f"          ((Matrix.of fun (k : Fin r') (s : Fin {n}) => (h (Fin.cast heq k) s : ℝ)) *")
        lines.append(f"            (Matrix.of fun (k : Fin r') (s : Fin {n}) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =")
        lines.append(f"          ((Matrix.of fun (k : Fin r) (s : Fin {n}) => (h k s : ℝ)) *")
        lines.append(f"            (Matrix.of fun (k : Fin r) (s : Fin {n}) => (h k s : ℝ))ᵀ).det := by")
        lines.append(f"        intro r' heq; cases heq; rfl")
        lines.append(f"      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)")
        # Overflow branch: last rank cell is r_hi with Dcell = d_over
        last_idx = num_r - 1
        lines.append(f"    · have hr_eq : (chainOf_{prefix} iv ⟨{last_idx}, by omega⟩).r = {r_hi} := by")
        lines.append(f"        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk {iv_sep} rfl")
        lines.append(f"      have hDc_eq : (chainOf_{prefix} iv ⟨{last_idx}, by omega⟩).Dcell = {d_over} := by")
        lines.append(f"        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk {iv_sep} rfl")
        lines.append(f"      refine ⟨⟨{last_idx}, by omega⟩, fun k => h (Fin.cast hr_eq k),")
        lines.append(f"        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),")
        lines.append(f"        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩")
        lines.append(f"      rw [hDc_eq]")
        lines.append(f"      have hM : ∀ {{r' : ℕ}} (heq : r' = {r_hi}),")
        lines.append(f"          ((Matrix.of fun (k : Fin r') (s : Fin {n}) => (h (Fin.cast heq k) s : ℝ)) *")
        lines.append(f"            (Matrix.of fun (k : Fin r') (s : Fin {n}) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =")
        lines.append(f"          ((Matrix.of fun (k : Fin {r_hi}) (s : Fin {n}) => (h k s : ℝ)) *")
        lines.append(f"            (Matrix.of fun (k : Fin {r_hi}) (s : Fin {n}) => (h k s : ℝ))ᵀ).det := by")
        lines.append(f"        intro r' heq; cases heq; rfl")
        lines.append(f"      rw [hM hr_eq]; exact hdet")
    else:
        # Track G: use exists_dual_basis_genum_{n}
        # Map each r in r_lo..r_hi to either contradiction (if eliminated!) or its active index in rank_cells
        active_map = {rv: (idx_r, dv) for idx_r, (rv, dv) in enumerate(rank_cells)}
        lines.append(f"    have hpart := exists_dual_basis_genum_{n} hprev hgenum hv")
        lines.append(f"    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩")
        lines.append(f"    · interval_cases r")
        for rv in range(r_lo, r_hi + 1):
            if rv not in active_map:
                # Eliminated rank! effCapG_{n} rv a = 0 for all a in rv+1..n!
                lines.append(f"      · exfalso; have hzero := effCapG_{n}_zero_{rv} a hra ha_le; omega")
            else:
                idx_r, dv = active_map[rv]
                lines.append(f"      · have hrow : effCapG_{n} {rv} a ≤ {dv} := effCapG_{n}_rowCap_{rv} a hra ha_le")
                lines.append(f"        have hr_eq : (chainOf_{prefix} iv ⟨{idx_r}, by omega⟩).r = {rv} := by")
                lines.append(f"          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk {iv_sep} rfl")
                lines.append(f"        have hDc_eq : (chainOf_{prefix} iv ⟨{idx_r}, by omega⟩).Dcell = {dv} := by")
                lines.append(f"          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk {iv_sep} rfl")
                lines.append(f"        refine ⟨⟨{idx_r}, by omega⟩, fun k => h (Fin.cast hr_eq k),")
                lines.append(f"          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),")
                lines.append(f"          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩")
                lines.append(f"        rw [hDc_eq]")
                lines.append(f"        have hM : ∀ {{r' : ℕ}} (heq : r' = {rv}),")
                lines.append(f"            ((Matrix.of fun (k : Fin r') (s : Fin {n}) => (h (Fin.cast heq k) s : ℝ)) *")
                lines.append(f"              (Matrix.of fun (k : Fin r') (s : Fin {n}) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =")
                lines.append(f"            ((Matrix.of fun (k : Fin {rv}) (s : Fin {n}) => (h k s : ℝ)) *")
                lines.append(f"              (Matrix.of fun (k : Fin {rv}) (s : Fin {n}) => (h k s : ℝ))ᵀ).det := by")
                lines.append(f"          intro r' heq; cases heq; rfl")
                lines.append(f"        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)")
        last_idx = num_r - 1
        lines.append(f"    · have hr_eq : (chainOf_{prefix} iv ⟨{last_idx}, by omega⟩).r = {r_hi} := by")
        lines.append(f"        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk {iv_sep} rfl")
        lines.append(f"      have hDc_eq : (chainOf_{prefix} iv ⟨{last_idx}, by omega⟩).Dcell = {d_over} := by")
        lines.append(f"        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk {iv_sep} rfl")
        lines.append(f"      refine ⟨⟨{last_idx}, by omega⟩, fun k => h (Fin.cast hr_eq k),")
        lines.append(f"        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),")
        lines.append(f"        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩")
        lines.append(f"      rw [hDc_eq]")
        lines.append(f"      have hM : ∀ {{r' : ℕ}} (heq : r' = {r_hi}),")
        lines.append(f"          ((Matrix.of fun (k : Fin r') (s : Fin {n}) => (h (Fin.cast heq k) s : ℝ)) *")
        lines.append(f"            (Matrix.of fun (k : Fin r') (s : Fin {n}) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =")
        lines.append(f"          ((Matrix.of fun (k : Fin {r_hi}) (s : Fin {n}) => (h k s : ℝ)) *")
        lines.append(f"            (Matrix.of fun (k : Fin {r_hi}) (s : Fin {n}) => (h k s : ℝ))ᵀ).det := by")
        lines.append(f"        intro r' heq; cases heq; rfl")
        lines.append(f"      rw [hM hr_eq]; exact hdet")

    # 4) hshape
    lines.append("  · intro iv _ c")
    lines.append("    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩")
    lines.append("    interval_cases ivk")
    for iv_idx, b in enumerate(bundles):
        lines.append("    · interval_cases ck")
        for r_idx, ch in enumerate(b.chains):
            cname = f"chain_{prefix}_i{iv_idx}_r{ch.r}"
            lines.append(
                f"      · rw [show chainOf_{prefix} ⟨{iv_idx}, hiv⟩ ⟨{r_idx}, hck⟩ = {cname} from rfl]; dsimp only [{cname}]"
            )
            for pl in emit_shape_proof_lean(ch):
                lines.append(f"        {pl}")

    # 5) hcaps
    lines.append("  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs")
    lines.append("    rcases iv with ⟨ivk, hiv⟩")
    lines.append("    interval_cases ivk")
    for iv_idx, b in enumerate(bundles):
        wp, wq = b.W_hi.numerator, b.W_hi.denominator
        cap_base = f"caps_{n}_w{wp}_{wq}"
        lines.append(
            f"    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic {cap_base}_ok j hj1 hjle R hR0"
        )
        lines.append(
            f"        (by simpa [capsOf_{prefix}, {cap_base}] using hRle) (by simpa [capsOf_{prefix}, {cap_base}] using hcap_ne) s hs"
        )
        lines.append(f"      simpa [Whi_{prefix}] using h")

    # 6) hchk
    lines.append("  · intro iv _ c")
    lines.append("    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩")
    lines.append("    interval_cases ivk")
    for iv_idx, b in enumerate(bundles):
        lines.append("    · interval_cases ck")
        for r_idx, ch in enumerate(b.chains):
            cname = f"chain_{prefix}_i{iv_idx}_r{ch.r}"
            lines.append(f"      · exact {cname}_ok")

    return lines


def emit_h0_shape_lean(n: int) -> str:
    """Extract the exact Bernstein-certified `r = 0` `H₀` shape theorem from `ProductBoundExt*` / `Bounds20_21`."""
    H0_val, fname = H0_VALS[n]
    word = N_WORD[n]
    src = (SIEVE_DIR / fname).read_text()
    thm_name = f"ellipsoid_speed_product_bound_{word}"
    idx = src.find(f"theorem {thm_name}")
    if idx == -1:
        raise RuntimeError(f"Could not find {thm_name} in {fname}")
    by_idx = src.find(":= by\n", idx)
    if by_idx == -1:
        raise RuntimeError(f"Could not find ':= by' in {thm_name}")
    # End at next top-level declaration or doc/section comment
    rem = src[by_idx + 6:]
    end_m = re.search(r"\n(?:/--|\n/-!|theorem |private theorem |def |end )", rem)
    body = rem[:end_m.start()].rstrip() if end_m else rem.rstrip()
    # Convert `refine ellipsoid_speed_product_bound` -> `refine h0_shape_of_ellipsoid_certs (n := n)`
    body = re.sub(
        r"refine\s+ellipsoid_speed_product_bound\b",
        f"refine h0_shape_of_ellipsoid_certs (n := {n})",
        body,
        count=1,
    )
    body = re.sub(
        r"hprev\s*\(flagC_pos_all\s*\(by omega\)\)\s*\(flagC_ratio_le_21\s*\(by omega\)\)\s*hv_pos\s*hprim\s*hce",
        "hv.1 hv.2 k₀ hmax",
        body,
        count=1,
    )
    body = body.replace("native_decide", "decide +kernel")
    if "h0_shape_of_ellipsoid_certs" not in body or "hv.1 hv.2 k₀ hmax" not in body:
        raise RuntimeError(f"Failed to rewrite {thm_name} body into h0_shape_of_ellipsoid_certs")
    header = (
        f"/-- Unconditional `H₀ = {H0_val}` `r = 0` shape inequality for any `n = {n}` counterexample,\n"
        f"reusing the exact Bernstein brackets of `{fname}` (`{thm_name}`). -/\n"
        f"theorem h0_shape_{word}_{H0_val} (v : Fin {n} → ℕ) (hv : IsCounterexample v)\n"
        f"    (k₀ : Fin {n}) (hmax : ∀ k, v k ≤ v k₀) :\n"
        f"    let u : Fin {n} → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)\n"
        f"    let q : Fin {n} → ℝ := fun i => Staged.speedWeight (u i)\n"
        f"    (({H0_val} : ℚ) : ℝ) * (∏ i : Fin {n}, u i) ^ ((2 : ℝ) / ({n} : ℝ)) ≤\n"
        f"      (∑ i : Fin {n}, u i ^ 2 / q i) * (∏ i : Fin {n}, q i) := by\n"
    )
    return header + body


def ensure_cap_emitted(
    n: int,
    M: int,
    W_hi: Fraction,
    caps_nat: List[Tuple[int, int]],
    caps_emitted: Dict[Tuple[int, int], str],
    lines: List[str],
) -> str:
    wp, wq = W_hi.numerator, W_hi.denominator
    cap_key = (wp, wq)
    if cap_key not in caps_emitted:
        cap_base = f"caps_{n}_w{wp}_{wq}"
        caps_emitted[cap_key] = cap_base
        pairs_str = ", ".join(f"({p}, {q})" for p, q in caps_nat)
        lines.append(f"def {cap_base}_pairs : List (ℕ × ℕ) :=")
        lines.append(f"  [{pairs_str}]")
        lines.append(f"def {cap_base} : List ℚ := ratCapsToList {cap_base}_pairs")
        lines.append(
            f"theorem {cap_base}_ok : checkRatCapsNatDyadic {n} {M} {wp} {wq} {cap_base}_pairs = true := by"
        )
        lines.append("  decide +kernel")
        lines.append("")
    return caps_emitted[cap_key]


def emit_ladder_rungs_lean(
    n: int,
    M: int,
    r_hi: int,
    track_tag: str,  # "P" or "G"
    is_track_g: bool,
    genum_qual: str,
    D_val: int,
    Mn_name: str,
    rank_cells: List[Tuple[int, int]],
    ladder: List[LadderRung],
    m_c: int,
    k_c: int,
    c_c: int,
    d_c: int,
    caps_emitted: Dict[Tuple[int, int], str],
) -> Tuple[List[str], str, str]:
    """Emit all `LadderRung` theorems (`r0_global`, `mr_global`, `mixed_2iv`) and return `(lines, final_prior_expr, final_prior_proof)`."""
    word = N_WORD[n]
    H0_val = H0_VALS[n][0]
    h0_thm = f"h0_shape_{word}_{H0_val}"
    out: List[str] = []
    prior_expr = "none"
    prior_proof = "(fun _ _ _ _ h => by cases h)"
    genum_param = f"    (hgenum : GenumCaps.HasRelationCellCaps {n} {genum_qual})\n" if is_track_g else ""
    genum_arg = "hgenum " if is_track_g else ""

    for rung_idx, rung in enumerate(ladder):
        r_tag = f"{n}_{track_tag}_m{rung_idx}"
        b_def = f"B_mid{rung_idx}_{word}_W_{track_tag}"
        out.append(f"def {b_def} : ℚ := {fmt_q(rung.B_mid)}")
        out.append("")
        prev_inline = (
            "(fun _ h => by cases h)"
            if rung_idx == 0
            else f"(fun Bp h => by cases h; exact log_speedProd_lt_{word}_W_{track_tag}_m{rung_idx - 1} hprev {genum_arg}hprime_divs v hv hprim)"
        )

        if rung.kind == "r0_global":
            assert rung.r0_chain is not None and rung.r0_caps_nat is not None
            cap_base = ensure_cap_emitted(n, M, rung.r0_chain.W_hi, rung.r0_caps_nat, caps_emitted, out)
            cname = f"chain_{r_tag}_r0"
            out.append(emit_chain_lean(cname, rung.r0_chain))
            out.append("")
            out.append(f"theorem {cname}_ok :")
            out.append(f"    checkWIntervalChainRat {n} (GcdShiftGen.dmaxTable {n}) {Mn_name} NQ_{word}_W_{track_tag} facsBase{n}")
            out.append(f"      {b_def} {prior_expr} {cap_base} {cname} = true := by")
            out.append("  decide +kernel")
            out.append("")
            out.append(f"private theorem log_speedProd_lt_{word}_W_{track_tag}_m{rung_idx}")
            out.append(f"    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))")
            if is_track_g:
                if rung_idx == 0:
                    out.append(f"    (_hgenum : GenumCaps.HasRelationCellCaps {n} {genum_qual})")
                else:
                    out.append(f"    (hgenum : GenumCaps.HasRelationCellCaps {n} {genum_qual})")
            out.append(f"    (hprime_divs : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v →")
            out.append(f"      ∀ q ∈ primes_{word}_W_{track_tag}.toFinset, q ∣ speedProd v)")
            out.append(f"    (v : Fin {n} → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :")
            out.append(f"    Real.log (speedProd v : ℝ) < ({b_def} : ℝ) := by")
            out.append(f"  have hpc := StagedCells.checkPrimeCert_sound {D_val} B_tgt_{word}_W_{track_tag} primes_{word}_W_{track_tag}")
            out.append(f"    {m_c} {k_c} {c_c} {d_c} modulus_{word}_W_{track_tag} primes_{word}_W_{track_tag}_primeCert_ok")
            out.append(f"  have hNQ : (∏ q ∈ primes_{word}_W_{track_tag}.toFinset, q) = NQ_{word}_W_{track_tag} :=")
            out.append(f"    Nat.eq_of_mul_eq_mul_left (by omega : 0 < {D_val}) (hpc.2.2.1.trans mod_{word}_W_{track_tag}_eq.symm)")
            out.append(f"  have hdvd : {D_val} * NQ_{word}_W_{track_tag} ∣ speedProd v := by")
            out.append("    rw [← hNQ]")
            out.append(f"    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_{n}_dvd_ce v hv) (hprime_divs v hv hprim)")
            out.append(f"  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := {n}) (M := {M})")
            out.append("    (by omega) hprev v hv hprim")
            out.append(f"    (D := {D_val}) (N_Q := NQ_{word}_W_{track_tag}) (Q := primes_{word}_W_{track_tag}.toFinset) (facs := facsBase{n})")
            out.append(f"    (tab := GcdShiftGen.dmaxTable {n}) (Mn := {Mn_name})")
            out.append(f"    (B_mid := {b_def}) (H0 := {H0_val}) (B_prior := {prior_expr})")
            out.append(f"    (by omega) hpc.2.1 hNQ checkDvdFacs_{n}_ok hdvd GcdShiftGen.checkDmaxTable_{n}_ok sharpM_{n}_bound_staged")
            out.append(f"    {prev_inline} (by norm_num)")
            out.append(f"    {cap_base} {cname}")
            out.append(f"    rfl (by norm_num [{cname}]) rfl (by norm_num [{cname}])")
            out.append(f"    (fun k₀ hmax => {h0_thm} v hv k₀ hmax)")
            out.append(f"    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by")
            out.append(f"      simpa [{cname}, {cap_base}] using rppAllOKWRat_of_checkRatCapsNatDyadic {cap_base}_ok j hj1 hjle R hR0")
            out.append(f"        (by simpa [{cap_base}] using hRle) (by simpa [{cap_base}] using hcap_ne) s hs)")
            out.append(f"    {cname}_ok")
            out.append("")

        elif rung.kind == "mr_global":
            assert rung.bundles is not None
            rung_code, _ = emit_phase_block_lean(
                n, M, r_tag, rung.bundles, rank_cells,
                f"NQ_{word}_W_{track_tag}", f"facsBase{n}", b_def, prior_expr, Mn_name, caps_emitted,
            )
            out.append(rung_code)
            out.append(f"private theorem log_speedProd_lt_{word}_W_{track_tag}_m{rung_idx}")
            out.append(f"    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))")
            if is_track_g:
                out.append(f"    (hgenum : GenumCaps.HasRelationCellCaps {n} {genum_qual})")
            out.append(f"    (hprime_divs : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v →")
            out.append(f"      ∀ q ∈ primes_{word}_W_{track_tag}.toFinset, q ∣ speedProd v)")
            out.append(f"    (v : Fin {n} → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :")
            out.append(f"    Real.log (speedProd v : ℝ) < ({b_def} : ℝ) := by")
            out.append(f"  have hpc := StagedCells.checkPrimeCert_sound {D_val} B_tgt_{word}_W_{track_tag} primes_{word}_W_{track_tag}")
            out.append(f"    {m_c} {k_c} {c_c} {d_c} modulus_{word}_W_{track_tag} primes_{word}_W_{track_tag}_primeCert_ok")
            out.append(f"  have hNQ : (∏ q ∈ primes_{word}_W_{track_tag}.toFinset, q) = NQ_{word}_W_{track_tag} :=")
            out.append(f"    Nat.eq_of_mul_eq_mul_left (by omega : 0 < {D_val}) (hpc.2.2.1.trans mod_{word}_W_{track_tag}_eq.symm)")
            out.append(f"  have hdvd : {D_val} * NQ_{word}_W_{track_tag} ∣ speedProd v := by")
            out.append("    rw [← hNQ]")
            out.append(f"    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_{n}_dvd_ce v hv) (hprime_divs v hv hprim)")
            out.append(f"  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := {n}) (M := {M})")
            out.append("    (by omega) hprev v hv hprim")
            out.append(f"    (D := {D_val}) (N_Q := NQ_{word}_W_{track_tag}) (Q := primes_{word}_W_{track_tag}.toFinset) (facs := facsBase{n})")
            out.append(f"    (tab := GcdShiftGen.dmaxTable {n}) (Mn := {Mn_name})")
            out.append(f"    (B_mid := {b_def}) (B_prior := {prior_expr})")
            out.append(f"    (by omega) hpc.2.1 hNQ checkDvdFacs_{n}_ok hdvd GcdShiftGen.checkDmaxTable_{n}_ok sharpM_{n}_bound_staged")
            out.append(f"    {prev_inline}")
            out.append(f"    ivList_{r_tag} Wlo_{r_tag} Whi_{r_tag} capsOf_{r_tag} (fun _ => Fin {len(rank_cells)}) chainOf_{r_tag}")
            out.append("    ?_ ?_ ?_ ?_ ?_ ?_")
            out.extend(emit_multirank_subproofs(n, r_tag, rung.bundles, rank_cells, r_hi, is_track_g, False))
            out.append("")

        elif rung.kind == "mixed_2iv":
            assert rung.r0_chain is not None and rung.r0_caps_nat is not None and rung.bundles is not None and rung.w_cut is not None
            right_b = rung.bundles[0]
            cap_l = ensure_cap_emitted(n, M, rung.w_cut, rung.r0_caps_nat, caps_emitted, out)
            cap_r = ensure_cap_emitted(n, M, right_b.W_hi, right_b.caps_nat, caps_emitted, out)
            c0_name = f"chain_{r_tag}_i0_r0"
            out.append(emit_chain_lean(c0_name, rung.r0_chain))
            out.append("")
            out.append(f"theorem {c0_name}_ok :")
            out.append(f"    checkWIntervalChainRat {n} (GcdShiftGen.dmaxTable {n}) {Mn_name} NQ_{word}_W_{track_tag} facsBase{n}")
            out.append(f"      {b_def} {prior_expr} {cap_l} {c0_name} = true := by")
            out.append("  decide +kernel")
            out.append("")
            for ch in right_b.chains:
                cname = f"chain_{r_tag}_i1_r{ch.r}"
                out.append(emit_chain_lean(cname, ch))
                out.append("")
                out.append(f"theorem {cname}_ok :")
                out.append(f"    checkWIntervalChainRat {n} (GcdShiftGen.dmaxTable {n}) {Mn_name} NQ_{word}_W_{track_tag} facsBase{n}")
                out.append(f"      {b_def} {prior_expr} {cap_r} {cname} = true := by")
                out.append("  decide +kernel")
                out.append("")
            num_r = len(rank_cells)
            out.append(f"private def Wlo_{r_tag} (iv : Fin 2) : ℚ := match iv.1 with | 0 => 1 / 2 | _ => {fmt_q(rung.w_cut)}")
            out.append(f"private def Whi_{r_tag} (iv : Fin 2) : ℚ := match iv.1 with | 0 => {fmt_q(rung.w_cut)} | _ => {fmt_q(right_b.W_hi)}")
            out.append(f"private def capsOf_{r_tag} (iv : Fin 2) : List ℚ := match iv.1 with | 0 => {cap_l} | _ => {cap_r}")
            out.append(f"private abbrev Cell_{r_tag} (iv : Fin 2) : Type := match iv.1 with | 0 => Unit | _ => Fin {num_r}")
            out.append(f"private def chainOf_{r_tag} (iv : Fin 2) : Cell_{r_tag} iv → WIntervalChainRat :=")
            out.append("  match iv with")
            out.append(f"  | ⟨0, _⟩ => fun _ => {c0_name}")
            out.append(f"  | ⟨1, _⟩ => fun c => match c.1 with")
            for r_idx, ch in enumerate(right_b.chains):
                r_pat = "_" if r_idx == num_r - 1 else str(r_idx)
                out.append(f"      | {r_pat} => chain_{r_tag}_i1_r{ch.r}")
            out.append(f"private def ivList_{r_tag} : List (Fin 2) := List.finRange 2")
            out.append("")
            out.append(f"private theorem log_speedProd_lt_{word}_W_{track_tag}_m{rung_idx}")
            out.append(f"    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))")
            if is_track_g:
                out.append(f"    (hgenum : GenumCaps.HasRelationCellCaps {n} {genum_qual})")
            out.append(f"    (hprime_divs : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v →")
            out.append(f"      ∀ q ∈ primes_{word}_W_{track_tag}.toFinset, q ∣ speedProd v)")
            out.append(f"    (v : Fin {n} → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :")
            out.append(f"    Real.log (speedProd v : ℝ) < ({b_def} : ℝ) := by")
            out.append(f"  have hpc := StagedCells.checkPrimeCert_sound {D_val} B_tgt_{word}_W_{track_tag} primes_{word}_W_{track_tag}")
            out.append(f"    {m_c} {k_c} {c_c} {d_c} modulus_{word}_W_{track_tag} primes_{word}_W_{track_tag}_primeCert_ok")
            out.append(f"  have hNQ : (∏ q ∈ primes_{word}_W_{track_tag}.toFinset, q) = NQ_{word}_W_{track_tag} :=")
            out.append(f"    Nat.eq_of_mul_eq_mul_left (by omega : 0 < {D_val}) (hpc.2.2.1.trans mod_{word}_W_{track_tag}_eq.symm)")
            out.append(f"  have hdvd : {D_val} * NQ_{word}_W_{track_tag} ∣ speedProd v := by")
            out.append("    rw [← hNQ]")
            out.append(f"    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_{n}_dvd_ce v hv) (hprime_divs v hv hprim)")
            out.append(f"  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := {n}) (M := {M})")
            out.append("    (by omega) hprev v hv hprim")
            out.append(f"    (D := {D_val}) (N_Q := NQ_{word}_W_{track_tag}) (Q := primes_{word}_W_{track_tag}.toFinset) (facs := facsBase{n})")
            out.append(f"    (tab := GcdShiftGen.dmaxTable {n}) (Mn := {Mn_name})")
            out.append(f"    (B_mid := {b_def}) (B_prior := {prior_expr})")
            out.append(f"    (by omega) hpc.2.1 hNQ checkDvdFacs_{n}_ok hdvd GcdShiftGen.checkDmaxTable_{n}_ok sharpM_{n}_bound_staged")
            out.append(f"    {prev_inline}")
            out.append(f"    ivList_{r_tag} Wlo_{r_tag} Whi_{r_tag} capsOf_{r_tag} Cell_{r_tag} chainOf_{r_tag}")
            out.append("    ?_ ?_ ?_ ?_ ?_ ?_")
            # 1) hcover
            out.append("  · intro w hw0 hw1")
            out.append(f"    by_cases h0 : w ≤ ({fmt_q(rung.w_cut)} : ℝ)")
            out.append(f"    · exact ⟨⟨0, by omega⟩, by simp [ivList_{r_tag}], by norm_num [Wlo_{r_tag}]; linarith, by norm_num [Whi_{r_tag}]; linarith⟩")
            out.append("    · push Not at h0")
            out.append(f"      exact ⟨⟨1, by omega⟩, by simp [ivList_{r_tag}], by norm_num [Wlo_{r_tag}]; linarith, by norm_num [Whi_{r_tag}]; linarith⟩")
            # 2) hW_match
            out.append("  · intro iv _ c")
            out.append("    rcases iv with ⟨ivk, hiv⟩")
            out.append("    interval_cases ivk")
            out.append("    · exact ⟨rfl, rfl⟩")
            out.append("    · rcases c with ⟨ck, hck⟩; interval_cases ck <;> exact ⟨rfl, rfl⟩")
            # 3) hdispatch
            out.append("  · intro iv _")
            out.append("    rcases iv with ⟨ivk, hiv⟩")
            out.append("    interval_cases ivk")
            out.append("    · dsimp only [Cell_" + r_tag + ", chainOf_" + r_tag + ", " + c0_name + "]")
            out.append("      refine ⟨(), fun k => Fin.elim0 k, linearIndependent_empty_type, fun k => Fin.elim0 k, ?_⟩")
            out.append("      exact le_of_eq (Matrix.det_fin_zero.trans Nat.cast_one.symm)")
            # Branch iv = 1: multi-rank dispatch
            r_lo = r_lo_for(n)
            d_over = max_odd_le(n) ** r_hi
            out.append("    · " + (f"have hpart := exists_dual_basis_genum_{n} hprev hgenum hv" if is_track_g else ""))
            if not is_track_g:
                out.pop()
                ge_thm = "exists_dual_basis_of_profile_partition_ge3" if r_lo == 3 else "exists_dual_basis_of_profile_partition_ge4"
                delta_bnd = "(3 : ℝ)" if r_lo == 3 else "(14 : ℝ) / 3"
                sc_name = f"scCap{n}"
                rankR_thm = f"rankR_det_le_scCap{n}"
                out.append(f"    · have hδ : {delta_bnd} ≤ rieszDelta {n} := by")
                out.append(f"        have h := LonelyRunner.rieszDelta_{word}_ge; push_cast at h; linarith")
                out.append(f"      have hpart := FlagDispatch.{ge_thm} (n := {n}) (r_hi := {r_hi}) (by omega) hδ")
                out.append(f"        {sc_name} {d_over} (by decide) hprev hv")
                out.append(f"        (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by")
                out.append(f"          obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := {rankR_thm} hr_lo (by omega) hra ha hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full")
                out.append(f"          exact ⟨b, hb_li, hb_v, hb_det⟩)")
                out.append(f"      rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩")
                out.append(f"      · have hrcap : {sc_name} r a ≤ (chainOf_{r_tag} ⟨1, hiv⟩ ⟨r - {r_lo}, by omega⟩).Dcell := by")
                out.append("          interval_cases r")
                for rv, dv in rank_cells:
                    out.append(f"          · exact scCap{n}_P_rowCap_{rv} a hra ha_le")
                out.append(f"        have hr_eq : (chainOf_{r_tag} ⟨1, hiv⟩ ⟨r - {r_lo}, by omega⟩).r = r := by interval_cases r <;> rfl")
                out.append(f"        refine ⟨⟨r - {r_lo}, by omega⟩, fun k => h (Fin.cast hr_eq k), hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq), fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩")
                out.append(f"        have hM : ∀ {{r' : ℕ}} (heq : r' = r), ((Matrix.of fun (k : Fin r') (s : Fin {n}) => (h (Fin.cast heq k) s : ℝ)) * (Matrix.of fun (k : Fin r') (s : Fin {n}) => (h (Fin.cast heq k) s : ℝ))ᵀ).det = ((Matrix.of fun (k : Fin r) (s : Fin {n}) => (h k s : ℝ)) * (Matrix.of fun (k : Fin r) (s : Fin {n}) => (h k s : ℝ))ᵀ).det := by intro r' heq; cases heq; rfl")
                out.append("        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)")
                last_idx = num_r - 1
                out.append(f"      · have hr_eq : (chainOf_{r_tag} ⟨1, hiv⟩ ⟨{last_idx}, by omega⟩).r = {r_hi} := rfl")
                out.append(f"        refine ⟨⟨{last_idx}, by omega⟩, fun k => h (Fin.cast hr_eq k), hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq), fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩")
                out.append(f"        have hM : ∀ {{r' : ℕ}} (heq : r' = {r_hi}), ((Matrix.of fun (k : Fin r') (s : Fin {n}) => (h (Fin.cast heq k) s : ℝ)) * (Matrix.of fun (k : Fin r') (s : Fin {n}) => (h (Fin.cast heq k) s : ℝ))ᵀ).det = ((Matrix.of fun (k : Fin {r_hi}) (s : Fin {n}) => (h k s : ℝ)) * (Matrix.of fun (k : Fin {r_hi}) (s : Fin {n}) => (h k s : ℝ))ᵀ).det := by intro r' heq; cases heq; rfl")
                out.append("        rw [hM hr_eq]; exact hdet")
            else:
                active_map = {rv: (idx_r, dv) for idx_r, (rv, dv) in enumerate(rank_cells)}
                out.append(f"      rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩")
                out.append("      · interval_cases r")
                for rv in range(r_lo, r_hi + 1):
                    if rv not in active_map:
                        out.append(f"        · exfalso; have hzero := effCapG_{n}_zero_{rv} a hra ha_le; omega")
                    else:
                        idx_r, dv = active_map[rv]
                        out.append(f"        · have hrow : effCapG_{n} {rv} a ≤ {dv} := effCapG_{n}_rowCap_{rv} a hra ha_le")
                        out.append(f"          have hr_eq : (chainOf_{r_tag} ⟨1, hiv⟩ ⟨{idx_r}, by omega⟩).r = {rv} := rfl")
                        out.append(f"          have hDc_eq : (chainOf_{r_tag} ⟨1, hiv⟩ ⟨{idx_r}, by omega⟩).Dcell = {dv} := rfl")
                        out.append(f"          refine ⟨⟨{idx_r}, by omega⟩, fun k => h (Fin.cast hr_eq k), hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq), fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩")
                        out.append("          rw [hDc_eq]")
                        out.append(f"          have hM : ∀ {{r' : ℕ}} (heq : r' = {rv}), ((Matrix.of fun (k : Fin r') (s : Fin {n}) => (h (Fin.cast heq k) s : ℝ)) * (Matrix.of fun (k : Fin r') (s : Fin {n}) => (h (Fin.cast heq k) s : ℝ))ᵀ).det = ((Matrix.of fun (k : Fin {rv}) (s : Fin {n}) => (h k s : ℝ)) * (Matrix.of fun (k : Fin {rv}) (s : Fin {n}) => (h k s : ℝ))ᵀ).det := by intro r' heq; cases heq; rfl")
                        out.append("          rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)")
                last_idx = num_r - 1
                out.append(f"      · have hr_eq : (chainOf_{r_tag} ⟨1, hiv⟩ ⟨{last_idx}, by omega⟩).r = {r_hi} := rfl")
                out.append(f"        have hDc_eq : (chainOf_{r_tag} ⟨1, hiv⟩ ⟨{last_idx}, by omega⟩).Dcell = {d_over} := rfl")
                out.append(f"        refine ⟨⟨{last_idx}, by omega⟩, fun k => h (Fin.cast hr_eq k), hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq), fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩")
                out.append("        rw [hDc_eq]")
                out.append(f"        have hM : ∀ {{r' : ℕ}} (heq : r' = {r_hi}), ((Matrix.of fun (k : Fin r') (s : Fin {n}) => (h (Fin.cast heq k) s : ℝ)) * (Matrix.of fun (k : Fin r') (s : Fin {n}) => (h (Fin.cast heq k) s : ℝ))ᵀ).det = ((Matrix.of fun (k : Fin {r_hi}) (s : Fin {n}) => (h k s : ℝ)) * (Matrix.of fun (k : Fin {r_hi}) (s : Fin {n}) => (h k s : ℝ))ᵀ).det := by intro r' heq; cases heq; rfl")
                out.append("        rw [hM hr_eq]; exact hdet")
            # 4) hshape
            out.append("  · intro iv _ c")
            out.append("    rcases iv with ⟨ivk, hiv⟩")
            out.append("    interval_cases ivk")
            out.append(f"    · dsimp only [chainOf_{r_tag}, {c0_name}]")
            out.append(f"      exact MultiRankShapeCert.r0 rfl rfl ({H0_val}) (by norm_num) (by norm_num) (fun v' hv' k₀ hmax _ => {h0_thm} v' hv' k₀ hmax)")
            out.append("    · rcases c with ⟨ck, hck⟩")
            out.append("      interval_cases ck")
            for r_idx, ch in enumerate(right_b.chains):
                cname = f"chain_{r_tag}_i1_r{ch.r}"
                out.append(f"      · rw [show chainOf_{r_tag} ⟨1, hiv⟩ ⟨{r_idx}, hck⟩ = {cname} from rfl]; dsimp only [{cname}]")
                for pl in emit_shape_proof_lean(ch):
                    out.append(f"        {pl}")
            # 5) hcaps
            out.append("  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs")
            out.append("    rcases iv with ⟨ivk, hiv⟩")
            out.append("    interval_cases ivk")
            out.append(f"    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic {cap_l}_ok j hj1 hjle R hR0 (by simpa [capsOf_{r_tag}, {cap_l}] using hRle) (by simpa [capsOf_{r_tag}, {cap_l}] using hcap_ne) s hs")
            out.append(f"      simpa [Whi_{r_tag}] using h")
            out.append(f"    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic {cap_r}_ok j hj1 hjle R hR0 (by simpa [capsOf_{r_tag}, {cap_r}] using hRle) (by simpa [capsOf_{r_tag}, {cap_r}] using hcap_ne) s hs")
            out.append(f"      simpa [Whi_{r_tag}] using h")
            # 6) hchk
            out.append("  · intro iv _ c")
            out.append("    rcases iv with ⟨ivk, hiv⟩")
            out.append("    interval_cases ivk")
            out.append(f"    · exact {c0_name}_ok")
            out.append("    · rcases c with ⟨ck, hck⟩")
            out.append("      interval_cases ck")
            for r_idx, ch in enumerate(right_b.chains):
                out.append(f"      · exact chain_{r_tag}_i1_r{ch.r}_ok")
            out.append("")

        prior_expr = f"(some {b_def})"
        prior_proof = f"(fun v hv hprim Bp h => by cases h; exact log_speedProd_lt_{word}_W_{track_tag}_m{rung_idx} hprev {genum_arg}hprime_divs v hv hprim)"

    if not ladder:
        prior_expr = f"(some B_pf_{word}_W)"
        prior_proof = f"(fun v hv hprim Bp h => by cases h; exact log_speedProd_lt_{word}_multirank_W hprev v hv hprim)"
    return out, prior_expr, prior_proof


def format_prime_list_lean(primes: List[int], indent: str = "  ") -> str:
    rows: List[str] = []
    for i in range(0, len(primes), 16):
        chunk = ", ".join(str(p) for p in primes[i:i + 16])
        rows.append(f"{indent}{chunk}")
    return "[\n" + ",\n".join(rows) + "\n]"


def emit_lean_file(
    n: int,
    M: int,
    r_hi: int,
    module_name: str,
    tracks: List[str],
    genum_name: str,
    pf_B: Fraction,
    pf_bundles: List[IntervalBundle],
    rank_cells_P: List[Tuple[int, int]],
    track_P_data: Optional[Tuple[List[int], Fraction, List[LadderRung], List[IntervalBundle]]],
    rank_cells_G: Optional[List[Tuple[int, int]]],
    track_G_data: Optional[Tuple[List[int], Fraction, List[LadderRung], List[IntervalBundle]]],
    extra_d_val: Optional[int] = None,
    extra_facs: Optional[List[Tuple[int, int]]] = None,
    synth_w_certs: Optional[List[ShapeCertRef]] = None,
) -> str:
    word = N_WORD[n]
    k = n + 1
    r_lo = r_lo_for(n)
    Mn_q, Mn_name = SHARP_M[n]
    D_val, facs, base_lcm_thm = BASE_LCM[n]
    if extra_d_val is not None:
        D_val = extra_d_val
    if extra_facs is not None:
        facs = extra_facs

    # Determine imports
    imports = [
        "LonelyRunner.Sieve.FlagDispatch",
        "LonelyRunner.Sieve.StagedCells" if n >= 15 else "LonelyRunner.Sieve.StagedCellsLow",
        f"LonelyRunner.Sieve.SchurShapeWCertsLow{n}" if n <= 16 else f"LonelyRunner.Sieve.SchurShapeWCerts{n}",
        "LonelyRunner.Sieve.RelationCapsLow" if n <= 16 else "LonelyRunner.Sieve.RelationCaps",
    ]
    if "G" in tracks:
        imports.append("LonelyRunner.Sieve.GenumCapsLow" if n <= 16 else "LonelyRunner.Sieve.GenumCaps")
    if n == 14:
        imports.append("LonelyRunner.Sieve.RelationRankSchur")
    if n >= 15 and n <= 18:
        imports.append("LonelyRunner.Sieve.RelationRankSchur")
    if n == 15:
        imports.append("LonelyRunner.Sieve.RelationRankLow")
    if n >= 13 and n <= 18:
        imports.append("LonelyRunner.Sieve.ProductBoundExt")
    else:
        imports.append("LonelyRunner.Sieve.Bounds20_21")
    # Deduplicate preserving order
    imports = list(dict.fromkeys(imports))

    schur_ns = "SchurShapeWCertsLow" if n <= 16 else "SchurShapeWCerts"
    rc_ns = "RelationCapsLow" if n <= 16 else "RelationCaps"
    gc_ns = "GenumCapsLow" if n <= 16 else "GenumCaps"
    genum_qual = f"{gc_ns}.{genum_name}"

    out: List[str] = []
    out.append("module")
    out.append("")
    for imp in imports:
        out.append(f"public import {imp}")
    out.append("")
    out.append("@[expose] public section")
    out.append("")
    out.append("/-!")
    out.append(f"# Unconditional Multi-Rank `W`-Sliced `k = {k}` (`n = {n}`) Certificates")
    out.append("")
    out.append("Generated deterministically by `scripts/emit_multirank_w_certs.py`.")
    out.append(f"Targets `FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` (M = {M},")
    out.append("exact rational radii `RppAllOKWRat 2` across all `0 ≤ s < j`, ZERO `hcell₁`/`hcell₂`/`hcoloop`).")
    out.append("")
    out.append(f"- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < {float(pf_B):.4f}`")
    if track_P_data is not None:
        psP, BtP, _, bP = track_P_data
        NQ_P = math.prod(psP)
        out.append(
            f"- **Track `P` (pure-kernel, zero `GenumCaps`):** `{len(psP)}` primes "
            f"`[{psP[0]}..{psP[-1]}]`, `ln(D · ∏ Q) = {math.log(D_val * NQ_P):.4f} > B_tgt = {float(BtP):.4f}` "
            f"across `{len(bP)}` `W`-intervals."
        )
    if track_G_data is not None:
        psG, BtG, _, bG = track_G_data
        NQ_G = math.prod(psG)
        out.append(
            f"- **Track `G` (parameterized on `GenumCaps.HasRelationCellCaps {n} {genum_qual}`):** "
            f"`{len(psG)}` primes `[{psG[0]}..{psG[-1]}]`, "
            f"`ln(D · ∏ Q) = {math.log(D_val * NQ_G):.4f} > B_tgt = {float(BtG):.4f}` "
            f"across `{len(bG)}` `W`-intervals."
        )
    out.append("")
    out.append("All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,")
    out.append("zero `sorry`, zero `admit`, and zero `native_decide`.")
    out.append("-/")
    out.append("")
    out.append(f"namespace {module_name}")
    out.append("")
    out.append("open scoped BigOperators Matrix")
    out.append("open LonelyRunner.FlagDispatch")
    out.append("open LonelyRunner.WeightedRounding")
    out.append("open LonelyRunner.SchurShapeW")
    out.append(f"open LonelyRunner.{schur_ns}")
    out.append("open LonelyRunner.RppWSlice")
    out.append("open LonelyRunner.RelationCaps")
    if n <= 16:
        out.append("open LonelyRunner.RelationCapsLow")
    if "G" in tracks:
        out.append("open LonelyRunner.GenumCaps")
        if n <= 16:
            out.append("open LonelyRunner.GenumCapsLow")
    out.append("")

    # §1 Base parameters & row-cap lemmas
    out.append(f"/-! ## §1  Base Parameters (`D = {D_val}`, `M_{n}`) and Profile Row Caps -/")
    out.append("")
    facs_str = ", ".join(f"({p}, {e})" for p, e in facs)
    out.append(f"def facsBase{n} : List (ℕ × ℕ) := [{facs_str}]")
    out.append("")
    out.append(f"theorem checkDvdFacs_{n}_ok : PddWaste.checkDvdFacs {D_val} facsBase{n} = true := by")
    out.append("  decide +kernel")
    out.append("")
    out.append("private theorem checkDvdFacs_one_ok : PddWaste.checkDvdFacs 1 [] = true := by")
    out.append("  decide +kernel")
    out.append("")
    out.append(f"private theorem baseLcm_{n}_dvd_ce (v : Fin {n} → ℕ) (hv : IsCounterexample v) :")
    out.append(f"    {D_val} ∣ speedProd v := by")
    out.append(f"  rw [← {base_lcm_thm}]")
    out.append("  exact WeightedRounding.baseLcm_dvd_speedProd_of_isCounterexample hv")
    out.append("")
    out.append(f"private theorem sharpM_{n}_bound_staged : ∀ x : ℝ, 0 < x → x ≤ 1 →")
    out.append(f"    x ^ 2 / (Staged.speedWeight x) ^ {n} ≤ ({Mn_name} : ℝ) := by")
    out.append("  intro x hx0 hx1")
    out.append(f"  simpa [Staged.speedWeight, WeightedRounding.speedWeight] using {Mn_name}_bound x hx0 hx1")
    out.append("")

    # Row-cap helper lemmas for Track P
    for rv, dv in rank_cells_P:
        out.append(f"private theorem scCap{n}_P_rowCap_{rv} : ∀ a, {rv + 1} ≤ a → a ≤ {n} → scCap{n} {rv} a ≤ {dv} := by")
        out.append("  decide +kernel")
    out.append("")

    # Synthesized W_lo = 1/2 Schur-Jensen certs for high ranks (e.g. r = 10, 11 at n = 17..20)
    if synth_w_certs:
        for sc_c in synth_w_certs:
            out.append(emit_synth_w1_2_lean(n, sc_c))
        out.append("")

    # Emit r = 0 H0 shape theorem if any track uses r0_global or mixed_2iv
    need_h0 = False
    for td in (track_P_data, track_G_data):
        if td is not None:
            for rg in td[2]:
                if rg.kind in ("r0_global", "mixed_2iv"):
                    need_h0 = True
    if need_h0:
        out.append(emit_h0_shape_lean(n))
        out.append("")

    # §2 Prime-free multi-rank log bound
    caps_emitted: Dict[Tuple[int, int], str] = {}
    out.append(f"/-! ## §2  Unconditional Prime-Free Multi-Rank Log Bound (`< {float(pf_B):.4f}`) -/")
    out.append("")
    out.append(f"def B_pf_{word}_W : ℚ := {fmt_q(pf_B)}")
    out.append("")
    pf_code, _ = emit_phase_block_lean(
        n, M, f"{n}_pf", pf_bundles, rank_cells_P,
        "1", "[]", f"B_pf_{word}_W", "none", Mn_name, caps_emitted,
    )
    out.append(pf_code)
    out.append(f"/-- **Unconditional Prime-Free Multi-Rank `W`-Sliced Log Bound for `n = {n}` (`k = {k}`):**")
    out.append(f"Proves `Real.log (speedProd v : ℝ) < {float(pf_B):.4f}` with ZERO `GenumCaps` and ZERO `hcell`/`hcoloop`. -/")
    out.append(f"theorem log_speedProd_lt_{word}_multirank_W")
    out.append(f"    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))")
    out.append(f"    (v : Fin {n} → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :")
    out.append(f"    Real.log (speedProd v : ℝ) < (B_pf_{word}_W : ℝ) := by")
    out.append(f"  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := {n}) (M := {M})")
    out.append("    (by omega) hprev v hv hprim")
    out.append("    (D := 1) (N_Q := 1) (Q := ∅) (facs := [])")
    out.append(f"    (tab := GcdShiftGen.dmaxTable {n}) (Mn := {Mn_name})")
    out.append(f"    (B_mid := B_pf_{word}_W) (B_prior := none)")
    out.append("    (by omega) (by intro q hq; simp at hq) (by simp)")
    out.append(f"    checkDvdFacs_one_ok (by simp) GcdShiftGen.checkDmaxTable_{n}_ok sharpM_{n}_bound_staged")
    out.append("    (fun _ h => by cases h)")
    out.append(f"    ivList_{n}_pf Wlo_{n}_pf Whi_{n}_pf capsOf_{n}_pf (fun _ => Fin {len(rank_cells_P)}) chainOf_{n}_pf")
    out.append("    ?_ ?_ ?_ ?_ ?_ ?_")
    out.extend(emit_multirank_subproofs(n, f"{n}_pf", pf_bundles, rank_cells_P, r_hi, False, False))
    out.append("")

    # §3 Track P (pure-kernel, zero GenumCaps)
    if track_P_data is not None:
        psP, BtP, p2aP, bP = track_P_data
        NQ_P = math.prod(psP)
        mod_P = D_val * NQ_P
        mPc, kPc, cPc, dPc = make_log_lower_cert(BtP, Fraction(mod_P, 1))
        out.append(f"/-! ## §3  Track `P` (Pure-Kernel, Zero `GenumCaps`, `{len(psP)}` primes, `B_tgt = {float(BtP):.4f}`) -/")
        out.append("")
        out.append(f"def B_tgt_{word}_W_P : ℚ := {fmt_q(BtP)}")
        out.append(f"def primes_{word}_W_P : List ℕ := {format_prime_list_lean(psP)}")
        out.append(f"def NQ_{word}_W_P : ℕ := {NQ_P}")
        out.append(f"def modulus_{word}_W_P : ℕ := {mod_P}")
        out.append("")
        out.append(f"theorem primes_{word}_W_P_primeCert_ok :")
        out.append(f"    StagedCells.checkPrimeCert {D_val} B_tgt_{word}_W_P primes_{word}_W_P")
        out.append(f"      {mPc} {kPc} {cPc} {dPc} modulus_{word}_W_P = true := by")
        out.append("  decide +kernel")
        out.append("")
        out.append(f"private theorem mod_{word}_W_P_eq : {D_val} * NQ_{word}_W_P = modulus_{word}_W_P := by")
        out.append("  decide +kernel")
        out.append("")

        rungs_P_lines, prior_expr_P, prior_proof_P = emit_ladder_rungs_lean(
            n, M, r_hi, "P", False, genum_qual, D_val, Mn_name, rank_cells_P,
            p2aP, mPc, kPc, cPc, dPc, caps_emitted,
        )
        out.extend(rungs_P_lines)

        p2bP_code, _ = emit_phase_block_lean(
            n, M, f"{n}_P", bP, rank_cells_P,
            f"NQ_{word}_W_P", f"facsBase{n}", f"B_tgt_{word}_W_P", prior_expr_P, Mn_name, caps_emitted,
        )
        out.append(p2bP_code)
        out.append(f"/-- **Unconditional Multi-Rank `W`-Sliced Track `P` Endpoint for `n = {n}` (`k = {k}`):**")
        out.append(f"ZERO `GenumCaps`, ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/")
        out.append(f"theorem posInt_{word}_multirank_W_P_of_primeDivs")
        out.append(f"    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))")
        out.append(f"    (hprime_divs : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v →")
        out.append(f"      ∀ q ∈ primes_{word}_W_P.toFinset, q ∣ speedProd v) :")
        out.append(f"    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) := by")
        out.append(f"  have hpc := StagedCells.checkPrimeCert_sound {D_val} B_tgt_{word}_W_P primes_{word}_W_P")
        out.append(f"    {mPc} {kPc} {cPc} {dPc} modulus_{word}_W_P primes_{word}_W_P_primeCert_ok")
        out.append(f"  have hNQ : (∏ q ∈ primes_{word}_W_P.toFinset, q) = NQ_{word}_W_P :=")
        out.append(f"    Nat.eq_of_mul_eq_mul_left (by omega : 0 < {D_val}) (hpc.2.2.1.trans mod_{word}_W_P_eq.symm)")
        out.append(f"  have hlog_ge : (B_tgt_{word}_W_P : ℝ) ≤ Real.log (({D_val} * NQ_{word}_W_P : ℕ) : ℝ) := by")
        out.append("    rw [← hNQ]; exact hpc.2.2.2.le")
        out.append(f"  have hdvd_ce : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v →")
        out.append(f"      {D_val} * NQ_{word}_W_P ∣ speedProd v := fun v hv hprim => by")
        out.append("    rw [← hNQ]")
        out.append(f"    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_{n}_dvd_ce v hv) (hprime_divs v hv hprim)")
        out.append(f"  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := {n}) (M := {M})")
        out.append("    (by omega) hprev")
        out.append(f"    (D := {D_val}) (N_Q := NQ_{word}_W_P) (Q := primes_{word}_W_P.toFinset) (facs := facsBase{n})")
        out.append(f"    (tab := GcdShiftGen.dmaxTable {n}) (Mn := {Mn_name})")
        out.append(f"    (B_tgt := B_tgt_{word}_W_P) (B_prior := {prior_expr_P})")
        out.append(f"    (by omega) hpc.2.1 hNQ checkDvdFacs_{n}_ok hdvd_ce hlog_ge")
        out.append(f"    {prior_proof_P}")
        out.append(f"    GcdShiftGen.checkDmaxTable_{n}_ok sharpM_{n}_bound_staged")
        out.append(f"    ivList_{n}_P Wlo_{n}_P Whi_{n}_P capsOf_{n}_P (fun _ => Fin {len(rank_cells_P)}) chainOf_{n}_P")
        out.append("    ?_ ?_ ?_ ?_ ?_ ?_")
        out.extend(emit_multirank_subproofs(n, f"{n}_P", bP, rank_cells_P, r_hi, False, True))
        out.append("")

    # §4 Track G (parameterized on GenumCaps.HasRelationCellCaps n genumCaps{n})
    if track_G_data is not None and rank_cells_G is not None:
        psG, BtG, p2aG, bG = track_G_data
        NQ_G = math.prod(psG)
        mod_G = D_val * NQ_G
        mGc, kGc, cGc, dGc = make_log_lower_cert(BtG, Fraction(mod_G, 1))
        out.append(f"/-! ## §4  Track `G` (`GenumCaps.HasRelationCellCaps {n} {genum_qual}`, `{len(psG)}` primes, `B_tgt = {float(BtG):.4f}`) -/")
        out.append("")
        out.append(emit_genum_partition_helper(n, r_hi, genum_qual))
        out.append("")
        active_map_G = {rv: dv for rv, dv in rank_cells_G}
        for rv in range(r_lo, r_hi + 1):
            if rv not in active_map_G:
                out.append(f"private theorem effCapG_{n}_zero_{rv} : ∀ a, {rv + 1} ≤ a → a ≤ {n} → effCapG_{n} {rv} a = 0 := by")
                out.append("  decide +kernel")
            else:
                dv = active_map_G[rv]
                out.append(f"private theorem effCapG_{n}_rowCap_{rv} : ∀ a, {rv + 1} ≤ a → a ≤ {n} → effCapG_{n} {rv} a ≤ {dv} := by")
                out.append("  decide +kernel")
        out.append("")
        out.append(f"def B_tgt_{word}_W_G : ℚ := {fmt_q(BtG)}")
        out.append(f"def primes_{word}_W_G : List ℕ := {format_prime_list_lean(psG)}")
        out.append(f"def NQ_{word}_W_G : ℕ := {NQ_G}")
        out.append(f"def modulus_{word}_W_G : ℕ := {mod_G}")
        out.append("")
        out.append(f"theorem primes_{word}_W_G_primeCert_ok :")
        out.append(f"    StagedCells.checkPrimeCert {D_val} B_tgt_{word}_W_G primes_{word}_W_G")
        out.append(f"      {mGc} {kGc} {cGc} {dGc} modulus_{word}_W_G = true := by")
        out.append("  decide +kernel")
        out.append("")
        out.append(f"private theorem mod_{word}_W_G_eq : {D_val} * NQ_{word}_W_G = modulus_{word}_W_G := by")
        out.append("  decide +kernel")
        out.append("")

        rungs_G_lines, prior_expr_G, prior_proof_G = emit_ladder_rungs_lean(
            n, M, r_hi, "G", True, genum_qual, D_val, Mn_name, rank_cells_G,
            p2aG, mGc, kGc, cGc, dGc, caps_emitted,
        )
        out.extend(rungs_G_lines)

        p2bG_code, _ = emit_phase_block_lean(
            n, M, f"{n}_G", bG, rank_cells_G,
            f"NQ_{word}_W_G", f"facsBase{n}", f"B_tgt_{word}_W_G", prior_expr_G, Mn_name, caps_emitted,
        )
        out.append(p2bG_code)
        out.append(f"/-- **Unconditional Multi-Rank `W`-Sliced Track `G` Endpoint for `n = {n}` (`k = {k}`):**")
        out.append(f"Parameterized cleanly on `GenumCaps.HasRelationCellCaps {n} {genum_qual}` (Stage 1 `FastGenum` plugs in as a one-liner),")
        out.append("ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/")
        out.append(f"theorem posInt_{word}_multirank_W_G_of_primeDivs")
        out.append(f"    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))")
        out.append(f"    (hgenum : GenumCaps.HasRelationCellCaps {n} {genum_qual})")
        out.append(f"    (hprime_divs : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v →")
        out.append(f"      ∀ q ∈ primes_{word}_W_G.toFinset, q ∣ speedProd v) :")
        out.append(f"    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) := by")
        out.append(f"  have hpc := StagedCells.checkPrimeCert_sound {D_val} B_tgt_{word}_W_G primes_{word}_W_G")
        out.append(f"    {mGc} {kGc} {cGc} {dGc} modulus_{word}_W_G primes_{word}_W_G_primeCert_ok")
        out.append(f"  have hNQ : (∏ q ∈ primes_{word}_W_G.toFinset, q) = NQ_{word}_W_G :=")
        out.append(f"    Nat.eq_of_mul_eq_mul_left (by omega : 0 < {D_val}) (hpc.2.2.1.trans mod_{word}_W_G_eq.symm)")
        out.append(f"  have hlog_ge : (B_tgt_{word}_W_G : ℝ) ≤ Real.log (({D_val} * NQ_{word}_W_G : ℕ) : ℝ) := by")
        out.append("    rw [← hNQ]; exact hpc.2.2.2.le")
        out.append(f"  have hdvd_ce : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v →")
        out.append(f"      {D_val} * NQ_{word}_W_G ∣ speedProd v := fun v hv hprim => by")
        out.append("    rw [← hNQ]")
        out.append(f"    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_{n}_dvd_ce v hv) (hprime_divs v hv hprim)")
        out.append(f"  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := {n}) (M := {M})")
        out.append("    (by omega) hprev")
        out.append(f"    (D := {D_val}) (N_Q := NQ_{word}_W_G) (Q := primes_{word}_W_G.toFinset) (facs := facsBase{n})")
        out.append(f"    (tab := GcdShiftGen.dmaxTable {n}) (Mn := {Mn_name})")
        out.append(f"    (B_tgt := B_tgt_{word}_W_G) (B_prior := {prior_expr_G})")
        out.append(f"    (by omega) hpc.2.1 hNQ checkDvdFacs_{n}_ok hdvd_ce hlog_ge")
        out.append(f"    {prior_proof_G}")
        out.append(f"    GcdShiftGen.checkDmaxTable_{n}_ok sharpM_{n}_bound_staged")
        out.append(f"    ivList_{n}_G Wlo_{n}_G Whi_{n}_G capsOf_{n}_G (fun _ => Fin {len(rank_cells_G)}) chainOf_{n}_G")
        out.append("    ?_ ?_ ?_ ?_ ?_ ?_")
        out.extend(emit_multirank_subproofs(n, f"{n}_G", bG, rank_cells_G, r_hi, True, True))
        out.append("")

    out.append(f"end {module_name}")
    out.append("")
    return "\n".join(out)


# =============================================================================
# §8  CLI Entrypoint
# =============================================================================

def parse_cuts_arg(s: Optional[str]) -> Optional[List[Fraction]]:
    if not s:
        return None
    return [Fraction(x.strip()) for x in s.split(",") if x.strip()]


def default_primes_preset(n: int, track: str) -> str:
    if n == 13:
        return "k14_g_sound" if track == "G" else "k14_p_sound"
    if n == 14:
        return "k15_g_sound" if track == "G" else "k15_p_sound"
    if n == 15:
        return "k16_g_sound" if track == "G" else "k16_p_sound"
    return f"p_gt_{n+1}"


def compute_full_cap_floor(
    n: int,
    M: int,
    rank_cells: List[Tuple[int, int]],
    global_h: Dict[int, ShapeCertRef],
    w_certs: List[ShapeCertRef],
    cap_den: int = 4000,
) -> float:
    w_pts = sorted(set([Fraction(1, 2), Fraction(n, 2)] + [c.W_lo for c in w_certs]))
    worst = 0.0
    for i in range(len(w_pts) - 1):
        wlo, whi = w_pts[i], w_pts[i + 1]
        caps_q = [Fraction(p, q) for p, q in compute_rat_caps_nat(n, M, whi, cap_den=cap_den)]
        for r, Dcell in rank_cells:
            sh = best_shape_cert(r, wlo, global_h, w_certs)
            X = Fraction(4 * n * n * Dcell) / sh.H_val
            init_Rs = base_rat_radii(n, n - 1 - r)
            full_Rs = [max(init_Rs[j0], caps_q[j0]) for j0 in range(n - 1 - r)]
            B = float(build_stage_row(n, r, X, full_Rs).B_prime)
            if B > worst:
                worst = B
    return worst


def auto_extend_primes(primes: List[int], D_val: int, target_ln: float) -> List[int]:
    ps = sorted(set(primes))
    ln = math.log(D_val) + sum(math.log(p) for p in ps)
    cand = (ps[-1] if ps else 2) + 1
    while ln < target_ln:
        while not is_prime(cand) or D_val % cand == 0 or cand in ps:
            cand += 1
        ps.append(cand)
        ln += math.log(cand)
        cand += 1
    return ps


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Emit unconditional multi-rank W-sliced rational-radius Lean 4 certificates."
    )
    ap.add_argument("--n", type=int, required=True, choices=range(13, 21), help="Moving runners n (k = n + 1)")
    ap.add_argument("--tracks", type=str, default="P,G", help="Comma-separated tracks: P, G, or P,G")
    ap.add_argument("--M", type=int, default=2048, help="R++ grid resolution M (default: 2048)")
    ap.add_argument("--cap-den", type=int, default=4000, help="Rational cap denominator (default: 4000)")
    ap.add_argument("--r-grid-den", type=int, default=2000, help="Stage radius search denominator (default: 2000)")
    ap.add_argument("--B-grid-den", type=int, default=200, help="Row B' rounding denominator (default: 200)")
    ap.add_argument("--r-hi", type=int, default=None, help="Highest relation rank r_hi (overflow absorbed at r_hi)")
    ap.add_argument("--genum-name", type=str, default=None, help="GenumCaps def name (default: genumCaps{n})")
    ap.add_argument("--primes-P", type=str, default=None, help="Track P primes: comma-list, JSON path, or preset")
    ap.add_argument("--primes-G", type=str, default=None, help="Track G primes: comma-list, JSON path, or preset")
    ap.add_argument("--B-tgt-P", type=str, default=None, help="Track P target bound rational (e.g. 27453/100)")
    ap.add_argument("--B-tgt-G", type=str, default=None, help="Track G target bound rational (e.g. 2655/10)")
    ap.add_argument("--cuts-P", type=str, default=None, help="Initial W cutpoints for Track P (e.g. 7/4,5/2,4)")
    ap.add_argument("--cuts-G", type=str, default=None, help="Initial W cutpoints for Track G (e.g. 3/2,2,3)")
    ap.add_argument("--max-intervals", type=int, default=18, help="Max adaptive W-intervals per track (default: 18)")
    ap.add_argument("--module", type=str, default=None, help="Lean namespace (default: LonelyRunner.<K>WCerts)")
    ap.add_argument("--out", type=str, default=None, help="Output Lean file path")
    ap.add_argument("--probe", action="store_true", help="Probe bounds and exit without writing Lean")
    ap.add_argument("--auto-extend-primes", action="store_true", help="Auto-extend prime list upward if ln(D*NQ) < ∀s<j floor + auto-margin")
    ap.add_argument("--auto-margin", type=float, default=0.5, help="Safety margin (nats) above ∀s<j floor when --auto-extend-primes is set (default: 0.5)")
    ap.add_argument("--json-summary", type=str, default=None, help="Optional JSON summary output path")
    args = ap.parse_args()

    n = args.n
    k = n + 1
    tracks = [t.strip().upper() for t in args.tracks.split(",") if t.strip()]
    for t in tracks:
        if t not in ("P", "G"):
            raise SystemExit(f"Unsupported track '{t}' (expected P or G)")
    r_hi = args.r_hi if args.r_hi is not None else DEFAULT_R_HI[n]
    genum_name = args.genum_name or f"genumCaps{n}"
    module_name = args.module or f"LonelyRunner.{K_CAMEL[n]}WCerts"
    Mn_q, Mn_name = SHARP_M[n]
    D_val, facs, _ = BASE_LCM[n]
    dmax_tab = DMAX_TABLES[n]

    print(f"[emit_multirank_w_certs] n={n} (k={k}), M={args.M}, r_hi={r_hi}, tracks={tracks}, genum={genum_name}", flush=True)

    sc_caps = parse_sc_caps(n)
    global_h = parse_global_schur_h(n)
    w_certs = parse_schur_w_certs(n)
    synth_w_certs = synthesize_w1_2_schur_certs(n, r_hi, global_h, w_certs)
    if synth_w_certs:
        w_certs = w_certs + synth_w_certs
    rank_cells_P = active_rank_caps(n, r_hi, sc_caps, None)
    print(f"  Track P active ranks ({len(rank_cells_P)}): {rank_cells_P}", flush=True)

    # Phase 1: Prime-free unconditional bound on single interval [1/2, n/2]
    # Compute initial B_0 (0 steps) to bracket binary search for tightest prime-free integer B_pf
    pf_init = solve_interval(
        n, args.M, Fraction(1, 2), Fraction(n, 2), rank_cells_P, global_h, w_certs,
        Mn_q, dmax_tab, 1, [], Fraction(10000), None, allow_pdd=False,
        cap_den=args.cap_den, r_grid_den=args.r_grid_den, B_grid_den=100,
    )
    init_B_pf = int(math.ceil(float(max(c.init_row.B_prime for c in pf_init.chains))))
    best_pf_B = Fraction(init_B_pf, 1)
    best_pf_bundles: List[IntervalBundle] = [pf_init]
    lo_pf = max(100, init_B_pf - 60)
    hi_pf = init_B_pf
    while lo_pf <= hi_pf:
        mid_pf = (lo_pf + hi_pf) // 2
        b_try = solve_interval(
            n, args.M, Fraction(1, 2), Fraction(n, 2), rank_cells_P, global_h, w_certs,
            Mn_q, dmax_tab, 1, [], Fraction(mid_pf, 1), None, allow_pdd=False,
            cap_den=args.cap_den, r_grid_den=args.r_grid_den, B_grid_den=100,
        )
        if b_try.max_B <= Fraction(mid_pf, 1):
            best_pf_B = Fraction(mid_pf, 1)
            best_pf_bundles = [b_try]
            hi_pf = mid_pf - 1
        else:
            lo_pf = mid_pf + 1
    # Self-verify prime-free chains!
    for b in best_pf_bundles:
        caps_q = [Fraction(p, q) for p, q in b.caps_nat]
        for ch in b.chains:
            assert verify_w_chain_exact(n, dmax_tab, Mn_q, 1, [], best_pf_B, None, caps_q, ch), (
                f"Self-verify failed on prime-free r={ch.r}"
            )
    print(
        f"  Phase 1 (prime-free): B_pf = {float(best_pf_B):.2f} "
        f"(actual max_B = {float(best_pf_bundles[0].max_B):.4f}, verified=OK)",
        flush=True,
    )

    summary: Dict[str, object] = {
        "n": n, "k": k, "M": args.M, "r_hi": r_hi,
        "B_pf": str(best_pf_B), "B_pf_float": float(best_pf_B),
    }

    # Track P
    track_P_data = None
    if "P" in tracks:
        p_arg = args.primes_P or default_primes_preset(n, "P")
        psP = parse_primes_arg(n, "P", p_arg)
        assert psP is not None
        if args.auto_extend_primes:
            flP = compute_full_cap_floor(n, args.M, rank_cells_P, global_h, w_certs, cap_den=args.cap_den)
            psP = auto_extend_primes(psP, D_val, flP + args.auto_margin)
        BtP = Fraction(args.B_tgt_P) if args.B_tgt_P else None
        p2aP, BtP_final, bP = find_best_bound_track(
            n, args.M, rank_cells_P, global_h, w_certs, Mn_q, dmax_tab,
            D_val, facs, psP, BtP, best_pf_B,
            init_cuts=parse_cuts_arg(args.cuts_P),
            max_intervals=args.max_intervals,
            cap_den=args.cap_den, r_grid_den=args.r_grid_den, B_grid_den=args.B_grid_den,
        )
        max_BP = max(b.max_B for b in bP)
        ln_P = math.log(D_val * math.prod(psP))
        ok_P = max_BP <= BtP_final and float(BtP_final) < ln_P
        ladder_str = "->".join(f"{rg.kind}:{float(rg.B_mid):.0f}" for rg in p2aP) if p2aP else "none"
        print(
            f"  Track P: {len(psP)}p [{psP[0]}..{psP[-1]}], ln(D*NQ)={ln_P:.4f}, "
            f"B_tgt={float(BtP_final):.4f}, achieved max_B={float(max_BP):.4f}, "
            f"intervals={len(bP)}, ladder=[{ladder_str}], PASS={ok_P}",
            flush=True,
        )
        for idx_b, b in enumerate(bP):
            bn = max(b.chains, key=lambda c: c.final_B)
            print(
                f"    P i{idx_b} [{fmt_q(b.W_lo)}, {fmt_q(b.W_hi)}]: "
                f"max_B={float(b.max_B):.4f} (bottleneck r={bn.r}, steps={len(bn.steps)}, shape={bn.shape.kind}:{float(bn.shape.H_val):.2f})",
                flush=True,
            )
        if not args.probe:
            assert ok_P, f"Track P failed to close: max_B={float(max_BP):.4f} > B_tgt={float(BtP_final):.4f} (ln={ln_P:.4f})"
            NQ_P = math.prod(psP)
            B_pr: Optional[Fraction] = None
            for rg in p2aP:
                if rg.r0_chain is not None and rg.r0_caps_nat is not None:
                    cq0 = [Fraction(p, q) for p, q in rg.r0_caps_nat]
                    assert verify_w_chain_exact(n, dmax_tab, Mn_q, NQ_P, facs, rg.B_mid, B_pr, cq0, rg.r0_chain)
                if rg.bundles is not None:
                    for b in rg.bundles:
                        cq = [Fraction(p, q) for p, q in b.caps_nat]
                        for ch in b.chains:
                            assert verify_w_chain_exact(n, dmax_tab, Mn_q, NQ_P, facs, rg.B_mid, B_pr, cq, ch)
                B_pr = rg.B_mid
            if B_pr is None:
                B_pr = best_pf_B
            for b in bP:
                cq = [Fraction(p, q) for p, q in b.caps_nat]
                for ch in b.chains:
                    assert verify_w_chain_exact(n, dmax_tab, Mn_q, NQ_P, facs, BtP_final, B_pr, cq, ch)
        track_P_data = (psP, BtP_final, p2aP, bP)
        summary["track_P"] = {
            "primes_count": len(psP), "min_p": psP[0], "max_p": psP[-1],
            "ln_D": round(ln_P, 6), "B_tgt": float(BtP_final),
            "max_B": float(max_BP), "intervals": len(bP), "passed": ok_P,
        }

    # Track G
    track_G_data = None
    rank_cells_G = None
    if "G" in tracks:
        genum_caps = parse_genum_caps(n, genum_name)
        rank_cells_G = active_rank_caps(n, r_hi, sc_caps, genum_caps)
        print(f"  Track G active ranks ({len(rank_cells_G)}): {rank_cells_G}", flush=True)
        g_arg = args.primes_G or default_primes_preset(n, "G")
        psG = parse_primes_arg(n, "G", g_arg)
        assert psG is not None
        if args.auto_extend_primes:
            flG = compute_full_cap_floor(n, args.M, rank_cells_G, global_h, w_certs, cap_den=args.cap_den)
            psG = auto_extend_primes(psG, D_val, flG + args.auto_margin)
        BtG = Fraction(args.B_tgt_G) if args.B_tgt_G else None
        p2aG, BtG_final, bG = find_best_bound_track(
            n, args.M, rank_cells_G, global_h, w_certs, Mn_q, dmax_tab,
            D_val, facs, psG, BtG, best_pf_B,
            init_cuts=parse_cuts_arg(args.cuts_G),
            max_intervals=args.max_intervals,
            cap_den=args.cap_den, r_grid_den=args.r_grid_den, B_grid_den=args.B_grid_den,
        )
        max_BG = max(b.max_B for b in bG)
        ln_G = math.log(D_val * math.prod(psG))
        ok_G = max_BG <= BtG_final and float(BtG_final) < ln_G
        ladder_str_G = "->".join(f"{rg.kind}:{float(rg.B_mid):.0f}" for rg in p2aG) if p2aG else "none"
        print(
            f"  Track G: {len(psG)}p [{psG[0]}..{psG[-1]}], ln(D*NQ)={ln_G:.4f}, "
            f"B_tgt={float(BtG_final):.4f}, achieved max_B={float(max_BG):.4f}, "
            f"intervals={len(bG)}, ladder=[{ladder_str_G}], PASS={ok_G}",
            flush=True,
        )
        for idx_b, b in enumerate(bG):
            bn = max(b.chains, key=lambda c: c.final_B)
            print(
                f"    G i{idx_b} [{fmt_q(b.W_lo)}, {fmt_q(b.W_hi)}]: "
                f"max_B={float(b.max_B):.4f} (bottleneck r={bn.r}, steps={len(bn.steps)}, shape={bn.shape.kind}:{float(bn.shape.H_val):.2f})",
                flush=True,
            )
        if not args.probe:
            assert ok_G, f"Track G failed to close: max_B={float(max_BG):.4f} > B_tgt={float(BtG_final):.4f} (ln={ln_G:.4f})"
            NQ_G = math.prod(psG)
            B_pr_G: Optional[Fraction] = None
            for rg in p2aG:
                if rg.r0_chain is not None and rg.r0_caps_nat is not None:
                    cq0 = [Fraction(p, q) for p, q in rg.r0_caps_nat]
                    assert verify_w_chain_exact(n, dmax_tab, Mn_q, NQ_G, facs, rg.B_mid, B_pr_G, cq0, rg.r0_chain)
                if rg.bundles is not None:
                    for b in rg.bundles:
                        cq = [Fraction(p, q) for p, q in b.caps_nat]
                        for ch in b.chains:
                            assert verify_w_chain_exact(n, dmax_tab, Mn_q, NQ_G, facs, rg.B_mid, B_pr_G, cq, ch)
                B_pr_G = rg.B_mid
            if B_pr_G is None:
                B_pr_G = best_pf_B
            for b in bG:
                cq = [Fraction(p, q) for p, q in b.caps_nat]
                for ch in b.chains:
                    assert verify_w_chain_exact(n, dmax_tab, Mn_q, NQ_G, facs, BtG_final, B_pr_G, cq, ch)
        track_G_data = (psG, BtG_final, p2aG, bG)
        summary["track_G"] = {
            "primes_count": len(psG), "min_p": psG[0], "max_p": psG[-1],
            "ln_D": round(ln_G, 6), "B_tgt": float(BtG_final),
            "max_B": float(max_BG), "intervals": len(bG), "passed": ok_G,
        }

    if args.json_summary:
        pathlib.Path(args.json_summary).write_text(json.dumps(summary, indent=2) + "\n")

    if args.probe or not args.out:
        return 0

    lean_src = emit_lean_file(
        n=n, M=args.M, r_hi=r_hi, module_name=module_name,
        tracks=tracks, genum_name=genum_name,
        pf_B=best_pf_B, pf_bundles=best_pf_bundles,
        rank_cells_P=rank_cells_P, track_P_data=track_P_data,
        rank_cells_G=rank_cells_G, track_G_data=track_G_data,
        synth_w_certs=synth_w_certs,
    )
    out_path = pathlib.Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(lean_src)
    print(f"[emit_multirank_w_certs] Wrote {out_path} ({len(lean_src.splitlines())} lines)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
