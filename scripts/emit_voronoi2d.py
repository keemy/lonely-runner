#!/usr/bin/env python3
"""Deterministic pure-kernel emitter & auditor for Wave 12 Lever C:
Universal 2D-Block Voronoi lattice rounding (`Voronoi2DPooling.lean`) stacked on
`Mix(.70, .50)` (`SqrtMetricW.lean`) + `HKZ-3 (γ₃³ = 2)` + `GenumCapsDeg2High`.

Generates `LonelyRunner/Sieve/StagedCellsWVor2D19.lean` (`k = 19`, `n = 18`, Track `G`)
reusing all 20 exact kernel-verified `W`-intervals, `Fs` thresholds, and `X` values
from `StagedCellsWSqrt19Deg2.lean` / `StagedCellsWSqrt19.lean` without modifying any
frozen files.

Also provides `--audit` to quantify exact Track `G` savings (`k ≥ 13`, including
`k = 19, 20, 21`).
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import math
from pathlib import Path
import re
import time
from typing import Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
WSQRT19_DEG2_LEAN = REPO_ROOT / "LonelyRunner" / "Sieve" / "StagedCellsWSqrt19Deg2.lean"
DEFAULT_OUT = REPO_ROOT / "LonelyRunner" / "Sieve" / "StagedCellsWVor2D19.lean"

# Exact integer constants matching `GenumCapsExtra.hkz3Scale` and `Voronoi2DPooling.vor2dCert16`
HKZ3_SCALE = 10**8
HKZ3_NUM16 = [
    0,
    1,
    4,
    27,
    256,
    3125,
    46656,
    1008422,
    50767708,
    1852559191,
    84149659974,
    4746203859144,
    332274225323762,
    28875843235296767,
    3117595285750683081,
    418587598521110169008,
    69978243607628398543942,
]
# Exact `vor2dCert16 L`: `L^L` for `1 ≤ L ≤ 8`, `hkz3CertNum16 (L - 1)` for `9 ≤ L ≤ 16`.
VOR2D_CERT16 = [0] + [L**L for L in range(1, 9)] + HKZ3_NUM16[9:17]
IDEAL_CERT16 = [0] + [L**L for L in range(1, 17)]

E_LOWER = Fraction(2718281828, 1000000000)
E_UPPER_NUM = 13591409143
E_UPPER_DEN = 5000000000


def parse_q_expr(expr: str) -> Fraction:
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        balanced = True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            if depth == 0 and i < len(s) - 1:
                balanced = False
                break
        if balanced:
            s = s[1:-1].strip()
        else:
            break
    m = re.fullmatch(r"\(\s*(\d+)\s*:\s*ℚ\s*\)\s*/\s*(\d+)", s)
    if m:
        return Fraction(int(m.group(1)), int(m.group(2)))
    m = re.fullmatch(r"(\d+)\s*:\s*ℚ", s)
    if m:
        return Fraction(int(m.group(1)), 1)
    raise ValueError(f"Cannot parse rational expr: {expr!r}")


def fmt_q(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"({q.numerator} : ℚ) / {q.denominator}"


def is_prime(x: int) -> bool:
    if x < 2:
        return False
    if x < 4:
        return True
    if x % 2 == 0 or x % 3 == 0:
        return False
    d = 5
    while d * d <= x:
        if x % d == 0 or x % (d + 2) == 0:
            return False
        d += 6
    return True


def base_lcm(n: int) -> int:
    v = 1
    for i in range(1, n + 2):
        v = v * i // math.gcd(v, i)
    return v


def pav_geom(fs_f: List[float], rho: float) -> List[float]:
    """Sound PAV lower envelope `G ≤ F` with geometric step ratio `1 / rho`."""
    m = len(fs_f)
    f = list(fs_f)
    for j in range(m - 2, -1, -1):
        if f[j + 1] < f[j]:
            f[j] = f[j + 1]
    r = 1.0 / rho
    w = [r**i for i in range(m)]
    blocks: List[List[float]] = []
    for j in range(m):
        db = f[j] - (f[j - 1] if j > 0 else 0.0)
        blocks.append([db, w[j], float(j), float(j)])
        while (
            len(blocks) >= 2
            and blocks[-2][0] / blocks[-2][1] > blocks[-1][0] / blocks[-1][1]
        ):
            b2 = blocks.pop()
            b1 = blocks.pop()
            blocks.append([b1[0] + b2[0], b1[1] + b2[1], b1[2], b2[3]])
    g: List[float] = []
    acc = 0.0
    for db, sw, s, e in blocks:
        y = db / sw
        for i in range(int(s), int(e) + 1):
            acc += y * w[i]
            g.append(acc)
    return g


def dp_from_fs_nat(fs_nat: List[int], certs: List[int]) -> List[int]:
    """Exact pure-integer `checkPoolVor2DNat` DP."""
    m = len(fs_nat)
    ps: List[int] = []
    for b in range(m):
        best: Optional[int] = None
        for a in range(b + 1):
            L = b - a + 1
            prev_f = 0 if a == 0 else fs_nat[a - 1]
            df = (fs_nat[b] - prev_f) ** L
            prev_p = 1 if a == 0 else ps[a - 1]
            cand = (prev_p * df) // certs[L]
            if best is None or cand < best:
                best = cand
        assert best is not None and best > 0
        ps.append(best)
    return ps


def check_pool_vor2d_nat(fs_nat: List[int], ps_nat: List[int]) -> bool:
    """Exact Python mirror of `Voronoi2DPooling.checkPoolVor2DNat`."""
    m = len(fs_nat)
    if m == 0 or m > 16 or len(ps_nat) != m:
        return False
    for j in range(m):
        prev_f = 0 if j == 0 else fs_nat[j - 1]
        if fs_nat[j] <= prev_f or ps_nat[j] == 0:
            return False
    for b in range(m):
        for a in range(b + 1):
            L = b - a + 1
            prev_f = 0 if a == 0 else fs_nat[a - 1]
            df = (fs_nat[b] - prev_f) ** L
            prev_p = 1 if a == 0 else ps_nat[a - 1]
            if ps_nat[b] * VOR2D_CERT16[L] > prev_p * df:
                return False
    return True


def optimize_vor2d_pool(
    fs: List[Fraction],
    fs_nat_orig: Optional[List[int]] = None,
    certs: List[int] = VOR2D_CERT16,
) -> Tuple[List[int], List[int]]:
    """Choose sound strictly-increasing `fs_nat ≤ floor(fs * 10^8)` maximizing `ps_nat[-1]`."""
    m = len(fs)
    fs_cap = [int(f * HKZ3_SCALE) for f in fs]
    fs_f = [float(f) for f in fs]

    candidates: List[List[int]] = []
    if fs_nat_orig is not None:
        candidates.append(list(fs_nat_orig))
    candidates.append(list(fs_cap))
    for rho in (1.0, 0.98, 0.95, 0.90, 0.85, 0.793):
        g = pav_geom(fs_f, rho)
        candidates.append(
            [min(max(1, int(math.floor(g[j] * HKZ3_SCALE))), fs_cap[j]) for j in range(m)]
        )

    best_fs: Optional[List[int]] = None
    best_ps: Optional[List[int]] = None
    for cand in candidates:
        fn = list(cand)
        ok = True
        for j in range(m - 2, -1, -1):
            if fn[j] >= fn[j + 1]:
                if fn[j + 1] <= 1:
                    ok = False
                    break
                fn[j] = fn[j + 1] - 1
        if not ok or fn[0] <= 0:
            continue
        if any(Fraction(fn[j], HKZ3_SCALE) > fs[j] for j in range(m)):
            continue
        ps = dp_from_fs_nat(fn, certs)
        if best_ps is None or ps[-1] > best_ps[-1]:
            best_fs = fn
            best_ps = ps

    assert best_fs is not None and best_ps is not None
    if certs is VOR2D_CERT16:
        assert check_pool_vor2d_nat(best_fs, best_ps)
    return best_fs, best_ps


def check_rat_log_cert(
    n: int, ratio: Fraction, b_prime: Fraction, m_c: int, t_c: int, r_c: Fraction
) -> bool:
    """Exact mirror of `Staged.checkRatLogCert`."""
    if ratio <= 0 or r_c < 0 or Fraction(m_c, 1) + r_c > 2 * b_prime:
        return False
    # Exact rational Taylor sum
    s = Fraction(0, 1)
    term = Fraction(1, 1)
    for i in range(t_c):
        if i > 0:
            term = term * r_c / i
        s += term
    return (ratio**n) < (E_LOWER**m_c) * s


def build_rat_log_cert(
    n: int, ratio: Fraction, b_scen: Fraction
) -> Tuple[Fraction, Tuple[int, int, Fraction]]:
    """Build tight small-denominator `B' ≤ b_scen` and exact `RatLogCert` `(m, t, r)`."""
    exact_b = (n / 2.0) * math.log(float(ratio))
    assert exact_b < float(b_scen), f"exact_b={exact_b:.6f} >= b_scen={float(b_scen):.6f}"

    # Try progressively tighter slacks with small denominators
    t_c = 18
    for slack, max_den in (
        (0.004, 120),
        (0.002, 240),
        (0.001, 400),
        (0.0005, 800),
        (0.0002, 2000),
        (0.00005, 10000),
    ):
        target = min(exact_b + slack, float(b_scen))
        if target <= exact_b + 1e-6:
            continue
        # Rational approximation strictly in (exact_b + 1e-5, float(b_scen)]
        cand_b = Fraction(target).limit_denominator(max_den)
        if cand_b > b_scen or float(cand_b) <= exact_b + 1e-5:
            # Bump slightly using ceiling on max_den
            num = math.ceil((exact_b + min(slack, (float(b_scen) - exact_b) * 0.8)) * max_den)
            cand_b = Fraction(num, max_den)
        if cand_b > b_scen:
            cand_b = b_scen
        if float(cand_b) <= exact_b + 1e-6:
            continue
        two_b = 2 * cand_b
        m_c = int(two_b)
        r_c = two_b - m_c
        if check_rat_log_cert(n, ratio, cand_b, m_c, t_c, r_c):
            return cand_b, (m_c, t_c, r_c)

    # Fallback: use b_scen directly
    two_b = 2 * b_scen
    m_c = int(two_b)
    r_c = two_b - m_c
    assert check_rat_log_cert(n, ratio, b_scen, m_c, t_c, r_c), (
        f"Failed RatLogCert at b_scen={b_scen}, exact_b={exact_b}"
    )
    return b_scen, (m_c, t_c, r_c)


def check_prime_cert(
    D: int, B: Fraction, primes: List[int], m: int, k: int, c: int, d: int, N: int
) -> bool:
    """Exact mirror of `LinearMetricW.checkPrimeCert`."""
    if not (D > 0 and d > 0 and N > 0):
        return False
    if any(primes[i] >= primes[i + 1] for i in range(len(primes) - 1)):
        return False
    if any(not is_prime(p) or D % p == 0 for p in primes):
        return False
    prod = D
    for p in primes:
        prod *= p
    if prod != N:
        return False
    if B + Fraction(k * c, d) > m:
        return False
    lhs = (E_UPPER_NUM**m) * (d**k)
    rhs = N * (E_UPPER_DEN**m) * ((c + d) ** k)
    return lhs < rhs


def build_prime_cert(D: int, B: Fraction, primes: List[int]) -> Tuple[int, int, int, int, int]:
    """Find small `(m, k, c, d, N)` passing `LinearMetricW.checkPrimeCert`."""
    N = D
    for p in primes:
        N *= p
    m = math.ceil(float(B))
    gap = Fraction(m, 1) - B  # >= 0
    # Need k * c / d <= gap and (E_UPPER)^m / (1 + c/d)^k < N
    for d in (100, 200, 500, 1000, 2000, 10000):
        for k in (1, 2, 4, 8, 16, 32, 64):
            c = int(gap * d // k)
            if c >= 0 and check_prime_cert(D, B, primes, m, k, c, d, N):
                return (m, k, c, d, N)
    # Try m + 1 if gap was tiny
    m += 1
    gap = Fraction(m, 1) - B
    for d in (100, 1000, 10000):
        for k in (1, 2, 4, 8, 16, 32):
            c = int(gap * d // k)
            if c >= 0 and check_prime_cert(D, B, primes, m, k, c, d, N):
                return (m, k, c, d, N)
    raise RuntimeError(f"Could not find prime cert for B={float(B):.6f}, ln(N)={math.log(N):.6f}")


def consecutive_primes_above(D: int, B: float, p_min: int) -> List[int]:
    acc = math.log(D)
    out: List[int] = []
    p = max(2, p_min)
    while acc <= B + 0.005:
        if is_prime(p) and D % p != 0:
            out.append(p)
            acc += math.log(p)
        p += 1
    return out


def parse_stage2_blocks(
    path: Path, def_prefix: str
) -> List[Tuple[int, List[Tuple[int, int, int, Fraction, List[Fraction], List[int], List[int]]]]]:
    """Parse `def <def_prefix><idx> : List CellRowHkz3 := [...]` blocks from a Lean file."""
    txt = path.read_text()
    pat = re.compile(
        rf"def {re.escape(def_prefix)}(\d+)\s*:\s*List CellRowHkz3\s*:=\s*\[(.*?)\n\]",
        re.S,
    )
    out = []
    for m in pat.finditer(txt):
        idx = int(m.group(1))
        rows = []
        for rm in re.finditer(
            r"⟨(\d+),\s*(\d+),\s*(\d+),\s*(\([^\]]+?),\s*\[([^\]]+)\],\s*\[([^\]]+)\],\s*\[([^\]]+)\],\s*([^,]+),\s*⟨",
            m.group(2),
        ):
            r = int(rm.group(1))
            mm = int(rm.group(2))
            dc = int(rm.group(3))
            X = parse_q_expr(rm.group(4))
            Fs = [parse_q_expr(x) for x in rm.group(5).split(",")]
            FsNat = [int(x.strip()) for x in rm.group(6).split(",")]
            PsNat = [int(x.strip()) for x in rm.group(7).split(",")]
            rows.append((r, mm, dc, X, Fs, FsNat, PsNat))
        out.append((idx, rows))
    out.sort(key=lambda t: t[0])
    return out


def parse_w_intervals(path: Path, table_name: str, cell_prefix: str) -> List[Tuple[Fraction, Fraction]]:
    txt = path.read_text()
    tm = re.search(
        rf"def {re.escape(table_name)}\s*:\s*List WIntervalCellsLinHkz3\s*:=\s*\[(.*?)\]",
        txt,
        re.S,
    )
    assert tm is not None, f"Could not find {table_name} in {path}"
    ivs: List[Tuple[Fraction, Fraction]] = []
    for line in tm.group(1).splitlines():
        m = re.search(rf"⟨([^,]+),\s*([^,]+),\s*{re.escape(cell_prefix)}\d+⟩", line)
        if m:
            ivs.append((parse_q_expr(m.group(1)), parse_q_expr(m.group(2))))
    return ivs


def emit_chunked_ok_theorems(
    out: List[str],
    def_name: str,
    checker: str,
    count: int,
    chunk: int = 11,
) -> None:
    """Emit binary-split `decide +kernel` proofs matching `StagedCellsWSqrt19Deg2.lean`."""
    def rec(expr: str, suffix: str, n_rows: int) -> str:
        thm = f"{def_name}_ok{suffix}"
        if n_rows <= chunk:
            out.append(f"theorem {thm} :")
            out.append(f"    ({expr}).all ({checker}) = true := by")
            out.append("  decide +kernel")
            out.append("")
            return thm
        half = (n_rows + 1) // 2
        t1 = rec(f"({expr}).take {half}", f"{suffix}_p1", half)
        t2 = rec(f"({expr}).drop {half}", f"{suffix}_p2", n_rows - half)
        out.append(f"theorem {thm} :")
        out.append(f"    ({expr}).all ({checker}) = true :=")
        out.append(f"  LinearMetricW.list_all_of_split {half} ({expr}) ({checker}) {t1} {t2}")
        out.append("")
        return thm

    rec(def_name, "", count)


def emit_k19_vor2d(out_path: Path) -> Dict[str, object]:
    """Emit `LonelyRunner/Sieve/StagedCellsWVor2D19.lean` and return summary metrics."""
    t0 = time.time()
    n = 18
    D = base_lcm(n)
    assert D == 232792560

    blocks = parse_stage2_blocks(WSQRT19_DEG2_LEAN, "cells_18_G_deg2_baseLcm_i")
    ivs = parse_w_intervals(
        WSQRT19_DEG2_LEAN, "tables_18_G_deg2_baseLcm", "cells_18_G_deg2_baseLcm_i"
    )
    assert len(blocks) == len(ivs) == 20, f"Expected 20 intervals, got {len(blocks)}/{len(ivs)}"

    # Pass 1: solve every cell with optimal 2D-Voronoi pooling to find exact max B
    solved_blocks = []
    max_b_hkz3 = 0.0
    max_b_vor2d = 0.0
    total_rows = 0
    for idx, rows in blocks:
        srows = []
        for r, mm, dc, X, Fs, FsNat_orig, PsNat_orig in rows:
            total_rows += 1
            p_hkz3 = Fraction(PsNat_orig[-1], HKZ3_SCALE**mm)
            b_hkz3 = (n / 2.0) * math.log(float(X / (4 * n * n * p_hkz3)))
            if b_hkz3 > max_b_hkz3:
                max_b_hkz3 = b_hkz3

            fs_nat, ps_nat = optimize_vor2d_pool(Fs, FsNat_orig, VOR2D_CERT16)
            p_vor = Fraction(ps_nat[-1], HKZ3_SCALE**mm)
            ratio = X / (4 * n * n * p_vor)
            b_vor = (n / 2.0) * math.log(float(ratio))
            if b_vor > max_b_vor2d:
                max_b_vor2d = b_vor
            srows.append((r, mm, dc, X, Fs, fs_nat, ps_nat, ratio, b_vor))
        solved_blocks.append((idx, srows))

    # Choose tight clean rational B_scen and B_target (matching ~0.032 cushion of StagedCellsWSqrt19Deg2)
    b_scen_num = math.ceil((max_b_vor2d + 0.008) * 100)
    b_scen = Fraction(b_scen_num, 100)  # 578.68
    b_target = b_scen + Fraction(3, 100)  # 578.71 (still 0.256 nats below [23..607]!)

    # Prime variants at B_target
    prime_specs = [
        ("p_gt_19", consecutive_primes_above(D, float(b_target), 20)),
        ("p_ge_211", consecutive_primes_above(D, float(b_target), 211)),
        ("p_ge_331", consecutive_primes_above(D, float(b_target), 331)),
    ]
    prime_certs = []
    for pname, plist in prime_specs:
        pcert = build_prime_cert(D, b_target, plist)
        prime_certs.append((pname, plist, pcert))

    # Pass 2: build RatLogCerts & verify every row
    verified_blocks = []
    for idx, srows in solved_blocks:
        vrows = []
        for r, mm, dc, X, Fs, fs_nat, ps_nat, ratio, _ in srows:
            b_prime, cert = build_rat_log_cert(n, ratio, b_scen)
            assert b_prime <= b_scen
            assert check_pool_vor2d_nat(fs_nat, ps_nat)
            assert all(Fraction(fs_nat[j], HKZ3_SCALE) <= Fs[j] for j in range(mm))
            assert check_rat_log_cert(n, ratio, b_prime, cert[0], cert[1], cert[2])
            vrows.append((r, mm, dc, X, Fs, fs_nat, ps_nat, b_prime, cert))
        verified_blocks.append((idx, vrows))

    # Emit Lean source
    out: List[str] = []
    out.append("module")
    out.append("")
    out.append("public import Mathlib")
    out.append("public import LonelyRunner.Sieve.SqrtMetricW")
    out.append("public import LonelyRunner.Sieve.Voronoi2DPooling")
    out.append("public import LonelyRunner.Sieve.StagedCellsWSqrt19")
    out.append("public import LonelyRunner.Sieve.GenumCapsDeg2High")
    out.append("")
    out.append("@[expose] public section")
    out.append("")
    out.append("/-!")
    out.append(
        "# Pure-Kernel Stacked `Mix(.70, .50)` + `HKZ-3 (γ₃³ = 2)` + `2D-Voronoi` + `GenumCapsDeg2High` Certificates (`k = 19`, `n = 18`)"
    )
    out.append("")
    out.append("Generated deterministically by `scripts/emit_voronoi2d.py`.")
    out.append(
        "Reuses all `sqrtGridOk_18_*`, `rppWSqrt_18_*`, and `schurSqrt_18_G_SetII_baseLcm_*` lemmas"
    )
    out.append(
        "from `StagedCellsWSqrt19.lean` and `GenumCapsDeg2High.genumCaps18_deg2`, stacking the exact"
    )
    out.append(
        "2D-Block Voronoi lattice rounding DP (`Voronoi2DPooling.checkCellRowVor2D`, exact `L^L` for"
    )
    out.append(
        "`1 ≤ L ≤ 8` + `HKZ-3` for `9 ≤ L ≤ 16`) with the optimal `ρ = 1` PAV lower envelope:"
    )
    out.append(
        f"Track `G` (`baseLcm`, `D = {D}`): `B_scen = {float(b_scen):.4f}` (`max B_exact = {max_b_vor2d:.4f}`,"
    )
    out.append(
        f"down `-{max_b_hkz3 - max_b_vor2d:.4f}` nats from `HKZ-3` `578.9292`), `B_target = {float(b_target):.4f}`"
    )
    out.append(
        f"(`20` `W`-intervals, `{total_rows}` cells), completely eliminating top prime `p = 613`"
    )
    out.append(
        f"(consecutive `{len(prime_specs[0][1])}` primes `[23..{prime_specs[0][1][-1]}]`, `ln N = {math.log(prime_certs[0][2][4]):.4f}`)."
    )
    out.append("")
    out.append(
        "Purely kernel-checked (`decide +kernel`), zero `sorry`, zero `native_decide`,"
    )
    out.append("strictly `[propext, Classical.choice, Quot.sound]`.")
    out.append("-/")
    out.append("")
    out.append("namespace LonelyRunner.StagedCellsWVor2D19")
    out.append("")
    out.append("open scoped BigOperators Matrix")
    out.append("open LonelyRunner.Staged")
    out.append("open LonelyRunner.PddWaste")
    out.append("open LonelyRunner.LinearMetricW")
    out.append("open LonelyRunner.Hkz3Pooling")
    out.append("open LonelyRunner.GenumCapsExtra")
    out.append("open LonelyRunner.SqrtMetricW")
    out.append("open LonelyRunner.Voronoi2DPooling")
    out.append("open LonelyRunner.GenumCapsDeg2High")
    out.append("open LonelyRunner.StagedCellsWSqrt19")
    out.append("")
    out.append("set_option exponentiation.threshold 8192")
    out.append("")
    out.append("/-! ## §1  Exact Cap Table Audits (`GenumCapsDeg2High`) -/")
    out.append("")
    out.append("theorem capAudit_18_vor2d_r5_a7 : GenumCaps.cellMaxg? genumCaps18_deg2 5 7 = some 0 := rfl")
    out.append("theorem capAudit_18_vor2d_r5_a8 : GenumCaps.cellMaxg? genumCaps18_deg2 5 8 = some 645 := rfl")
    out.append("theorem capAudit_18_vor2d_r6_a8 : GenumCaps.cellMaxg? genumCaps18_deg2 6 8 = some 8499 := rfl")
    out.append("theorem capAudit_18_vor2d_r6_a9 : GenumCaps.cellMaxg? genumCaps18_deg2 6 9 = some 17999 := rfl")
    out.append("theorem capAudit_18_vor2d_r6_a10 : GenumCaps.cellMaxg? genumCaps18_deg2 6 10 = some 28149 := rfl")
    out.append("theorem capAudit_18_vor2d_r6_a11 : GenumCaps.cellMaxg? genumCaps18_deg2 6 11 = some 36249 := rfl")
    out.append("theorem capAudit_18_vor2d_r6_a12 : GenumCaps.cellMaxg? genumCaps18_deg2 6 12 = some 36249 := rfl")
    out.append("")
    out.append(
        f"/-! ## §2  Track `G` (`genumCaps18_deg2` + `2D-Voronoi`) / Divisor `baseLcm` (`B_scen = {float(b_scen):.4f}`, `B_target = {float(b_target):.4f}`) -/"
    )
    out.append("")
    out.append("section Track_18_G_vor2d_baseLcm")
    out.append("")
    out.append(f"def B_scen_18_G_vor2d_baseLcm : ℚ := {fmt_q(b_scen)}")
    out.append(f"def B_target_18_G_vor2d_baseLcm : ℚ := {fmt_q(b_target)}")
    out.append(
        "theorem B_scen_le_target_18_G_vor2d_baseLcm : B_scen_18_G_vor2d_baseLcm ≤ B_target_18_G_vor2d_baseLcm := by decide +kernel"
    )
    out.append("")
    out.append(
        "def facs_18_G_vor2d_baseLcm : List (ℕ × ℕ) := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]"
    )
    out.append(
        f"theorem facs_18_G_vor2d_baseLcm_ok : PddWaste.checkDvdFacs {D} facs_18_G_vor2d_baseLcm = true := by decide +kernel"
    )
    out.append("")

    for pname, plist, (pm, pk, pc, pd, pN) in prime_certs:
        p_str = ", ".join(str(p) for p in plist)
        out.append(f"def primes_18_G_vor2d_baseLcm_{pname} : List ℕ := [{p_str}]")
        out.append(f"def modulus_18_G_vor2d_baseLcm_{pname} : ℕ := {pN}")
        out.append(
            f"theorem primes_18_G_vor2d_baseLcm_{pname}_primeCert_ok : "
            f"checkPrimeCert {D} B_target_18_G_vor2d_baseLcm primes_18_G_vor2d_baseLcm_{pname} "
            f"{pm} {pk} {pc} {pd} modulus_18_G_vor2d_baseLcm_{pname} = true := by"
        )
        out.append("  decide +kernel")
        out.append("")

    checker = "checkCellRowVor2D 18 B_scen_18_G_vor2d_baseLcm"
    for idx, vrows in verified_blocks:
        def_name = f"cells_18_G_vor2d_baseLcm_i{idx}"
        out.append(f"def {def_name} : List CellRowHkz3 := [")
        for ri, (r, mm, dc, X, Fs, fs_nat, ps_nat, b_prime, (cm, ct, cr)) in enumerate(vrows):
            fs_s = ", ".join(fmt_q(q) for q in Fs)
            fn_s = ", ".join(str(x) for x in fs_nat)
            pn_s = ", ".join(str(x) for x in ps_nat)
            comma = "," if ri + 1 < len(vrows) else ""
            out.append(
                f"  ⟨{r}, {mm}, {dc}, {fmt_q(X)}, [{fs_s}], [{fn_s}], [{pn_s}], {fmt_q(b_prime)}, ⟨{cm}, {ct}, {fmt_q(cr)}⟩⟩{comma}"
            )
        out.append("]")
        out.append("")
        emit_chunked_ok_theorems(out, def_name, checker, len(vrows), chunk=11)

    out.append("def tables_18_G_vor2d_baseLcm : List WIntervalCellsLinHkz3 := [")
    for idx, (wl, wh) in enumerate(ivs):
        comma = "," if idx + 1 < len(ivs) else ""
        out.append(f"  ⟨{fmt_q(wl)}, {fmt_q(wh)}, cells_18_G_vor2d_baseLcm_i{idx}⟩{comma}")
    out.append("]")
    out.append("")
    out.append("theorem tables_18_G_vor2d_baseLcm_cover :")
    out.append(
        "    checkWCoverLin 18 (tables_18_G_vor2d_baseLcm.map fun t => (t.lo, t.hi)) = true := by"
    )
    out.append("  decide +kernel")
    out.append("")
    out.append("theorem tables_18_G_vor2d_baseLcm_all_ok :")
    out.append(f"    ∀ t ∈ tables_18_G_vor2d_baseLcm, t.rows.all ({checker}) = true := by")
    out.append("  intro t ht")
    out.append(
        "  simp only [tables_18_G_vor2d_baseLcm, List.mem_cons, List.not_mem_nil, or_false] at ht"
    )
    rfls = " | ".join(["rfl"] * len(ivs))
    out.append(f"  rcases ht with {rfls}")
    for idx in range(len(ivs)):
        out.append(f"  · exact cells_18_G_vor2d_baseLcm_i{idx}_ok")
    out.append("")

    for pname, plist, (pm, pk, pc, pd, _pN) in prime_certs:
        out.append(
            f"/-- End-to-end `LonelyRunnerPosInt 18` stacked `Mix(.70, .50)` + `HKZ-3 (γ₃³ = 2)` + `2D-Voronoi` + `genumCaps18_deg2`"
        )
        out.append(
            f"endpoint for `G_vor2d/baseLcm/{pname}` (`D = {D}`, `B_scen = {float(b_scen):.4f}`, `B_target = {float(b_target):.4f}`,"
        )
        out.append(f"`{len(plist)}` primes in `[{plist[0]}..{plist[-1]}]`). -/")
        out.append(f"theorem lonelyRunnerPosInt_WSqrtVor2D_18_G_deg2_baseLcm_{pname}")
        out.append("    (_hgen : GenumCaps.HasRelationCellCaps 18 genumCaps18_deg2)")
        out.append(
            f"    (hD : ∀ v : Fin 18 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → {D} ∣ speedProd v)"
        )
        out.append(
            f"    (hq : ∀ v : Fin 18 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → ∀ q ∈ primes_18_G_vor2d_baseLcm_{pname}.toFinset, q ∣ speedProd v)"
        )
        out.append("    (S₂ : WIntervalCellsLinHkz3 → ℕ)")
        out.append(
            "    (F₂_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : { c : CellRowHkz3 // c ∈ t.rows }, Fin c.1.m → ℚ)"
        )
        out.append("    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)")
        out.append(
            "    (hcell₂ : ∀ t ∈ tables_18_G_vor2d_baseLcm, ∀ v : Fin 18 → ℕ, ∀ k₀ : Fin 18, (∀ i, v i ≤ v k₀) →"
        )
        out.append(
            "      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →"
        )
        out.append(
            "      (t.lo : ℝ) ≤ totalWSqrt (fun i => (v i : ℝ) / (v k₀ : ℝ)) →"
        )
        out.append(
            "      totalWSqrt (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →"
        )
        out.append(
            f"      (∀ q ∈ primes_18_G_vor2d_baseLcm_{pname}.toFinset, q ∣ speedProd v) →"
        )
        out.append(
            "      ∃ (c : { c : CellRowHkz3 // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),"
        )
        out.append("        SectionBoundHoldsVor2D v c.1.r c.1.m c.1.X tSum ∧")
        out.append("        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧")
        out.append(
            "        (∀ s < S₂ t, (B_target_18_G_vor2d_baseLcm : ℝ) ≤ Real.log (speedProd v : ℝ) →"
        )
        out.append("          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →")
        out.append("          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :")
        out.append("    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) := by")
        out.append(
            f"  exact lonelyRunnerPosInt_of_wsqrt_vor2d_tables (by omega) tables_18_G_vor2d_baseLcm "
            f"B_target_18_G_vor2d_baseLcm B_scen_18_G_vor2d_baseLcm {D} B_target_18_G_vor2d_baseLcm "
            f"primes_18_G_vor2d_baseLcm_{pname} {pm} {pk} {pc} {pd} modulus_18_G_vor2d_baseLcm_{pname} "
            f"primes_18_G_vor2d_baseLcm_{pname}_primeCert_ok le_rfl B_scen_le_target_18_G_vor2d_baseLcm "
            f"tables_18_G_vor2d_baseLcm_cover tables_18_G_vor2d_baseLcm_all_ok hD hq S₂ F₂_stage hF₂_end hcell₂"
        )
        out.append("")

    out.append("end Track_18_G_vor2d_baseLcm")
    out.append("")
    out.append("end LonelyRunner.StagedCellsWVor2D19")
    out.append("")

    lean_src = "\n".join(out)
    out_path.write_text(lean_src)
    elapsed = time.time() - t0
    return {
        "out_path": str(out_path),
        "bytes": len(lean_src),
        "lines": len(out),
        "rows": total_rows,
        "max_b_hkz3": max_b_hkz3,
        "max_b_vor2d": max_b_vor2d,
        "b_scen": b_scen,
        "b_target": b_target,
        "prime_certs": prime_certs,
        "elapsed": elapsed,
    }


def run_audit() -> None:
    """Audit Track G savings (`k ≥ 13`, especially `k = 19, 20, 21`)."""
    targets = [
        ("k=13 WSqrt13", "LonelyRunner/Sieve/StagedCellsWSqrt13.lean", 12, "cells_12_G_baseLcm_i"),
        ("k=14 WSqrt14", "LonelyRunner/Sieve/StagedCellsWSqrt14.lean", 13, "cells_13_G_baseLcm_i"),
        ("k=15 WSqrt15", "LonelyRunner/Sieve/StagedCellsWSqrt15.lean", 14, "cells_14_G_baseLcm_i"),
        ("k=16 WSqrt16", "LonelyRunner/Sieve/StagedCellsWSqrt16.lean", 15, "cells_15_G_baseLcm_i"),
        ("k=17 WSqrt17", "LonelyRunner/Sieve/StagedCellsWSqrt17.lean", 16, "cells_16_G_baseLcm_i"),
        ("k=18 Deg2", "LonelyRunner/Sieve/StagedCellsWSqrt18Deg2.lean", 17, "cells_17_G_deg2_baseLcm_i"),
        ("k=19 SetII", "LonelyRunner/Sieve/StagedCellsWSqrt19.lean", 18, "cells_18_G_SetII_baseLcm_i"),
        ("k=19 Deg2", "LonelyRunner/Sieve/StagedCellsWSqrt19Deg2.lean", 18, "cells_18_G_deg2_baseLcm_i"),
        ("k=20 WSqrt20", "LonelyRunner/Sieve/StagedCellsWSqrt20.lean", 19, "cells_19_G_baseLcm_i"),
        ("k=21 Deg2", "LonelyRunner/Sieve/StagedCellsWSqrt21Deg2.lean", 20, "cells_20_G_deg2_baseLcm_i"),
    ]
    print(
        f"{'Scenario':14s} | {'Rows':>4s} | {'HKZ-3':>9s} | {'Vor2D(same)':>11s} | "
        f"{'Vor2D(PAV1)':>11s} | {'Delta':>8s} | {'Gap vs ρ=1':>10s}"
    )
    print("-" * 82)
    for label, rel, n, prefix in targets:
        p = REPO_ROOT / rel
        if not p.exists():
            continue
        blocks = parse_stage2_blocks(p, prefix)
        if not blocks:
            continue
        m_hkz3 = m_same = m_vor = m_ideal = 0.0
        nrows = 0
        for _, rows in blocks:
            for r, mm, dc, X, Fs, FsNat_orig, PsNat_orig in rows:
                nrows += 1
                b0 = (n / 2.0) * math.log(
                    float(X / (4 * n * n * Fraction(PsNat_orig[-1], HKZ3_SCALE**mm)))
                )
                p1 = dp_from_fs_nat(FsNat_orig, VOR2D_CERT16)[-1]
                b1 = (n / 2.0) * math.log(
                    float(X / (4 * n * n * Fraction(p1, HKZ3_SCALE**mm)))
                )
                _, ps_v = optimize_vor2d_pool(Fs, FsNat_orig, VOR2D_CERT16)
                bv = (n / 2.0) * math.log(
                    float(X / (4 * n * n * Fraction(ps_v[-1], HKZ3_SCALE**mm)))
                )
                _, ps_id = optimize_vor2d_pool(Fs, FsNat_orig, IDEAL_CERT16)
                bi = (n / 2.0) * math.log(
                    float(X / (4 * n * n * Fraction(ps_id[-1], HKZ3_SCALE**mm)))
                )
                m_hkz3 = max(m_hkz3, b0)
                m_same = max(m_same, b1)
                m_vor = max(m_vor, bv)
                m_ideal = max(m_ideal, bi)
        print(
            f"{label:14s} | {nrows:4d} | {m_hkz3:9.4f} | {m_same:11.4f} | "
            f"{m_vor:11.4f} | {m_vor - m_hkz3:+8.4f} | {m_vor - m_ideal:10.6f}"
        )


def main() -> None:
    ap = argparse.ArgumentParser(description="Emit StagedCellsWVor2D19.lean and audit Track G savings")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="Output Lean path for k=19")
    ap.add_argument("--audit", action="store_true", help="Run Track G audit across k=13..21")
    ap.add_argument("--no-emit", action="store_true", help="Skip emitting StagedCellsWVor2D19.lean")
    args = ap.parse_args()

    if not args.no_emit:
        res = emit_k19_vor2d(args.out)
        print(
            f"[emit_voronoi2d] Wrote {res['out_path']} ({res['bytes']:,} bytes, {res['lines']} lines, "
            f"{res['rows']} rows) in {res['elapsed']:.2f}s"
        )
        print(
            f"  HKZ-3 max B_exact = {res['max_b_hkz3']:.6f} -> Vor2D max B_exact = {res['max_b_vor2d']:.6f} "
            f"(delta {res['max_b_vor2d'] - res['max_b_hkz3']:+.6f} nats)"
        )
        print(
            f"  B_scen = {float(res['b_scen']):.4f} ({res['b_scen']}), "
            f"B_target = {float(res['b_target']):.4f} ({res['b_target']})"
        )
        for pname, plist, (pm, pk, pc, pd, pN) in res["prime_certs"]:
            print(
                f"  {pname:10s}: {len(plist)} primes [{plist[0]}..{plist[-1]}], "
                f"ln(N)={math.log(pN):.4f}, margin={math.log(pN) - float(res['b_target']):+.4f}, "
                f"cert=({pm},{pk},{pc},{pd})"
            )

    if args.audit:
        print()
        run_audit()


if __name__ == "__main__":
    main()
