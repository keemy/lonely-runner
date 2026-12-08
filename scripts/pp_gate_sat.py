#!/usr/bin/env python3
"""Prime-power divisibility gate (q^2 for q in {7,11,13,17,19} and 7^3) SAT & obstruction suite
for k = 20 (n = 19, N = 20) and k = 21 (n = 20, N = 21).

Implements:
1. Self-contained CDCL SAT backend (auto-compiles scripts/cdcl_sat.c via clang/gcc;
   optionally uses pysat Cadical153 if available).
2. Exact `interval_model_base` box-cover SAT check (matching CompositeTightBase.lean and
   ANALYTIC_tight_lift_sat.md) for any base vector `base : Fin K -> N` and divisor `d | N`.
3. Exact finite-modulus grid SAT check at `M = ell * Q` (`v_i = base_i + Q * m_i`, `m_i in Z_ell`)
   for concrete prime powers `Q = q^e`, checking grid witnesses, `gcdExcept`, `few_except`, and `W`.
4. Non-tight obstruction probes:
   - Exact MILP `mc_h(Q, N)` (via scipy.optimize.milp / HiGHS) for `(Z/QZ)^* / +-1`.
   - Exact `minE(ell, N)` and Absorption Proposition witness builder (`R union E union {special}`).
   - Randomized/hill-climbing mixed-modulus & pure q-adic adversary search with `v_q(prod v) < e`.
5. Exact floor prime-list & cost-model (`p^{8.5..10}`) accounting for k=20 and k=21.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import math
import os
import random
import shutil
import subprocess
import tempfile
import time
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp


# ---------------------------------------------------------------------------
# SAT solver wrapper (C CDCL compiled from scripts/cdcl_sat.c, or pysat)
# ---------------------------------------------------------------------------

_SAT_BIN: Optional[str] = None


def get_sat_binary() -> str:
    global _SAT_BIN
    if _SAT_BIN and os.path.exists(_SAT_BIN):
        return _SAT_BIN
    src = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cdcl_sat.c")
    out = os.path.join(tempfile.gettempdir(), f"lr_cdcl_sat_{os.getuid()}")
    need_build = (not os.path.exists(out)) or (os.path.getmtime(src) > os.path.getmtime(out))
    if need_build:
        cc = shutil.which("clang") or shutil.which("gcc")
        if not cc:
            raise RuntimeError("No C compiler (clang/gcc) found to build cdcl_sat.c")
        subprocess.run([cc, "-O3", "-march=native", src, "-o", out], check=True)
    _SAT_BIN = out
    return out


def solve_cnf(
    nvars: int,
    clauses: Sequence[Sequence[int]],
    max_conflicts: int = 0,
) -> Tuple[str, Optional[List[int]], str]:
    """Solve a DIMACS CNF. Returns (status, model_or_None, stats_line).
    status in {'SAT', 'UNSAT', 'UNKNOWN'}.
    """
    for cl in clauses:
        if len(cl) == 0:
            return "UNSAT", None, "empty-clause"
    sat_bin = get_sat_binary()
    lines = [f"p cnf {nvars} {len(clauses)}"]
    for cl in clauses:
        lines.append(" ".join(str(x) for x in cl) + " 0")
    dimacs = "\n".join(lines) + "\n"
    cmd = [sat_bin] if max_conflicts == 0 else [sat_bin, str(max_conflicts)]
    proc = subprocess.run(cmd, input=dimacs, text=True, capture_output=True)
    status = "UNKNOWN"
    model: Optional[List[int]] = None
    stats = ""
    for line in proc.stdout.splitlines():
        if line.startswith("s "):
            tok = line.split()[1]
            if tok == "SATISFIABLE":
                status = "SAT"
            elif tok == "UNSATISFIABLE":
                status = "UNSAT"
        elif line.startswith("c "):
            stats = line[2:]
        elif line.startswith("v "):
            model = [int(x) for x in line.split()[1:] if x != "0"]
    if proc.returncode not in (0, 10, 20):
        raise RuntimeError(f"cdcl_sat error rc={proc.returncode}: {proc.stderr}")
    return status, model, stats


# ---------------------------------------------------------------------------
# Fast breakpoint-free interval generation (matches CompositeTightBase.lean)
# ---------------------------------------------------------------------------

def get_intervals_base_fast(K: int, base: Sequence[int]) -> List[Tuple[Fraction, Fraction, int, List[int]]]:
    """Return all maximal breakpoint-free intervals `(alpha, beta, q_req, A)` in `[0, 1]`.
    Uses integer cross-multiplication and gcd dedup for speed.
    """
    N = K + 1
    assert len(base) == K
    # Breakpoints are k / (N * b_i) for 0 <= k <= N * b_i.
    # Dedup by reduced (num, den) using math.gcd.
    bp_set = {(0, 1), (1, 1)}
    seen_c = set()
    for b_i in base:
        ci = N * b_i
        if ci in seen_c:
            continue
        seen_c.add(ci)
        for k in range(1, ci):
            g = math.gcd(k, ci)
            bp_set.add((k // g, ci // g))
    # Sort by float value with exact tie-break via Fraction (since distinct reduced fractions
    # with den <= ~10000 differ by >= 1e-8, float sort + exact verification or Fraction sort is exact).
    bps = [Fraction(num, den) for num, den in bp_set]
    bps.sort()
    ivs: List[Tuple[Fraction, Fraction, int, List[int]]] = []
    cs = [N * b_i for b_i in base]
    for idx in range(len(bps) - 1):
        a = bps[idx]
        b = bps[idx + 1]
        a_num, a_den = a.numerator, a.denominator
        A = [(ci * a_num) // a_den for ci in cs]
        diff = b - a
        # 1 / Q0 < b - a <=> Q0 > 1 / (b - a) = diff.denominator / diff.numerator
        q_req = (diff.denominator // diff.numerator) + 1
        ivs.append((a, b, q_req, A))
    return ivs


def build_interval_boxes(
    K: int,
    base: Sequence[int],
    d: int,
    Q0: Optional[int] = None,
    ivs: Optional[Sequence[Tuple[Fraction, Fraction, int, List[int]]]] = None,
    include_s0: bool = False,
) -> List[Tuple[int, ...]]:
    """Build deduplicated interval_model boxes for `base` and `d | N = K + 1`.
    Each box is represented as a tuple of length K of bitmasks (bit v set iff m_i = v is GOOD).
    A vector m in Z_d^K is witnessed by box B iff for ALL i, bit m_i is set in B[i].
    Therefore m is NOT witnessed by box B iff there EXISTS i with bit m_i NOT set in B[i].
    """
    N = K + 1
    assert N % d == 0, f"d={d} does not divide N={N}"
    M = N // d
    if ivs is None:
        ivs = get_intervals_base_fast(K, base)
    full = (1 << d) - 1
    s_start = 0 if include_s0 else 1
    box_set = set()
    for _, _, q_req, A in ivs:
        if Q0 is not None and q_req > Q0:
            continue
        for s in range(s_start, d):
            good = []
            ok = True
            for i in range(K):
                ai = A[i]
                mask = 0
                for mi in range(d):
                    rem = (ai + s * M * mi) % N
                    if rem != 0 and rem != K:
                        mask |= 1 << mi
                if mask == 0:
                    ok = False
                    break
                good.append(mask)
            if ok:
                box_set.add(tuple(good))
    # Remove any subsumed? Not needed for correctness; exact count matches ANALYTIC_tight_lift_sat.md!
    return list(box_set)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def check_interval_model_sat(
    K: int,
    base: Sequence[int],
    d: int,
    Q0: Optional[int] = None,
    ivs: Optional[Sequence[Tuple[Fraction, Fraction, int, List[int]]]] = None,
    exclude_diagonals: bool = True,
    sym_break: bool = False,
    include_s0: bool = False,
    max_conflicts: int = 0,
) -> Dict:
    """Run CDCL SAT check for `Z_d^K \\ {diagonals} subset union Box(A, s)`.
    If `sym_break=True` (valid whenever exclude_diagonals=True and gcd(base[0], d) = 1):
      - applies diagonal shift symmetry to fix m_0 = 0 (factor d);
      - if d is prime, also applies unit-scaling symmetry to fix the first nonzero m_i = 1
        (total factor d*(d-1)), which is an exact iff reduction!
    """
    t0 = time.time()
    boxes = build_interval_boxes(K, base, d, Q0=Q0, ivs=ivs, include_s0=include_s0)

    # One-hot encoding: var(i, v) = i * d + v + 1, 1 <= var <= K * d
    def var(i: int, v: int) -> int:
        return i * d + v + 1

    nvars = K * d
    clauses: List[List[int]] = []

    # Exactly-one value v in Z_d for each coordinate i
    for i in range(K):
        clauses.append([var(i, v) for v in range(d)])
        for v1 in range(d):
            for v2 in range(v1 + 1, d):
                clauses.append([-var(i, v1), -var(i, v2)])

    if sym_break and exclude_diagonals and math.gcd(base[0], d) == 1:
        # 1. Diagonal shift symmetry: normalize m_0 = 0.
        # Since gcd(base[0], d) = 1, the only diagonal with m_0 = 0 is m = (0,...,0).
        clauses.append([var(0, 0)])
        clauses.append([-var(i, 0) for i in range(K)])
        if is_prime(d) and d >= 3:
            # 2. Unit scaling symmetry: first nonzero m_i equals 1.
            # z[i] <=> m_0 = ... = m_i = 0 (for i = 0..K-2).
            z = [0] * (K - 1)
            for i in range(K - 1):
                nvars += 1
                z[i] = nvars
            # z[0] is true since m_0 = 0
            clauses.append([z[0]])
            for i in range(1, K - 1):
                # z[i] <=> z[i-1] AND var(i, 0)
                clauses.append([-z[i], z[i - 1]])
                clauses.append([-z[i], var(i, 0)])
                clauses.append([-z[i - 1], -var(i, 0), z[i]])
            # For i = 1..K-1: z[i-1] => m_i in {0, 1}
            for i in range(1, K):
                for v in range(2, d):
                    clauses.append([-z[i - 1], -var(i, v)])
    elif exclude_diagonals:
        # Exclude all diagonal lifts m_i = j * base[i] (mod d)
        diags = set()
        for j in range(d):
            dt = tuple((j * base[i]) % d for i in range(K))
            if dt not in diags:
                diags.add(dt)
                clauses.append([-var(i, dt[i]) for i in range(K)])

    # For each box: m must hit a forbidden value on at least one coordinate
    full = (1 << d) - 1
    for box in boxes:
        lits = []
        for i in range(K):
            bad_mask = full ^ box[i]
            if bad_mask:
                for v in range(d):
                    if (bad_mask >> v) & 1:
                        lits.append(var(i, v))
        clauses.append(lits)

    status, model, stats = solve_cnf(nvars, clauses, max_conflicts=max_conflicts)
    dt = time.time() - t0
    bad_m: Optional[List[int]] = None
    if status == "SAT" and model is not None:
        pos = {x for x in model if x > 0}
        bad_m = [next(v for v in range(d) if var(i, v) in pos) for i in range(K)]
        # Independently verify bad_m is NOT covered by any box and is not diagonal!
        for box in boxes:
            assert any(((box[i] >> bad_m[i]) & 1) == 0 for i in range(K)), "Model covered by a box!"
        if exclude_diagonals:
            for j in range(d):
                assert any(bad_m[i] != (j * base[i]) % d for i in range(K)), "Model is diagonal!"
    return {
        "K": K,
        "N": K + 1,
        "d": d,
        "Q0": Q0,
        "boxes": len(boxes),
        "clauses": len(clauses),
        "status": status,
        "bad_m": bad_m,
        "time_s": round(dt, 4),
        "stats": stats,
    }


# ---------------------------------------------------------------------------
# Concrete finite-modulus grid SAT check: lifts v_i = base_i + Q * m_i mod (ell * Q)
# ---------------------------------------------------------------------------

def check_concrete_grid_lift_sat(
    K: int,
    base: Sequence[int],
    Q: int,
    ell: int,
    enforce_gcd_coprime: bool = True,
    enforce_few_except: bool = True,
    sym_break_crt_unit: bool = True,
    exclude_diagonals: bool = False,
    max_conflicts: int = 0,
) -> Dict:
    """Exact SAT check: does there exist m in Z_ell^K such that v_i = (base_i + Q * m_i) mod (ell * Q)
    has ZERO grid witnesses on 1/(ell*Q) (and optionally passes gcdExcept and few_except for all primes d | ell*Q)?
    When `exclude_diagonals=True`, excludes diagonal lifts `v_i = U * base_i (mod ell*Q)` where
    `U = 1 (mod Q)` (equivalently `m_i = s * base_i (mod ell)` for `s in Z_ell`).
    When `sym_break_crt_unit=True` and `gcd(ell, Q) = 1`, uses the exact CRT unit-scaling symmetry
    `U = 1 (mod Q), U = a (mod ell)` (`a in (Z/ell Z)^*`) to normalize `v_0 mod ell` to the
    canonical orbit representative of each `(Z/ell Z)^*`-orbit on `Z/ell Z` (exact iff).
    """
    t0 = time.time()
    N = K + 1
    M = ell * Q
    assert len(base) == K

    def var(i: int, m: int) -> int:
        return i * ell + m + 1

    nvars = K * ell
    clauses: List[List[int]] = []

    for i in range(K):
        clauses.append([var(i, m) for m in range(ell)])
        for m1 in range(ell):
            for m2 in range(m1 + 1, ell):
                clauses.append([-var(i, m1), -var(i, m2)])

    if exclude_diagonals:
        # Exclude lifts where v_i = (a * base_i) mod (ell * Q) for some a = 1 + Q * s (mod ell*Q)
        # Equivalently v_i = base_i + Q * m_i with Q * m_i = Q * s * base_i (mod ell*Q) <=> m_i = (s * base_i) % ell
        # More generally, v_i = (a * base_i) % M with a % Q = 1 or a % Q = Q - 1; note a = 1 + Q*s gives
        # ((base_i % Q) + Q * m_i) % M = ((1 + Q*s) * base_i) % M.
        # Since base_i = (base_i % Q) + Q * (base_i // Q), m_i = (base_i // Q + s * base_i) % ell!
        seen_diag = set()
        for s in range(ell):
            a = 1 + Q * s
            ms = []
            ok = True
            for i in range(K):
                target = (a * base[i]) % M
                bi = base[i] % Q
                diff = (target - bi) % M
                if diff % Q != 0:
                    ok = False
                    break
                ms.append(diff // Q)
            if ok:
                t_ms = tuple(ms)
                if t_ms not in seen_diag:
                    seen_diag.add(t_ms)
                    clauses.append([-var(i, t_ms[i]) for i in range(K)])

    if sym_break_crt_unit and math.gcd(ell, Q) == 1 and ell >= 3:
        # Exact CRT unit scaling on coord 0: U = 1 (mod Q), U = a (mod ell), gcd(a, ell) = 1.
        # Canonical representative of each (Z/ell Z)^*-orbit on Z/ell Z is its minimum residue
        # (equivalently each divisor g | ell: {0, 1} for prime ell; {0, 1, 2} for ell = 4).
        units = [a for a in range(1, ell) if math.gcd(a, ell) == 1]
        canon = set()
        for r in range(ell):
            canon.add(min((a * r) % ell for a in units))
        b0 = base[0] % Q
        for m in range(ell):
            if (b0 + Q * m) % ell not in canon:
                clauses.append([-var(0, m)])

    # For each grid time T in 1..M//2, at least one i must be BAD: N * min(rem, M-rem) < M
    n_grid_clauses = 0
    seen_cl = set()
    for T in range(1, M // 2 + 1):
        lits = []
        always_bad = False
        for i in range(K):
            bi = base[i] % Q
            good_all = True
            bad_ms = []
            for m in range(ell):
                vi = (bi + Q * m) % M
                rem = (T * vi) % M
                dist = rem if rem <= M - rem else M - rem
                if dist * N < M:
                    bad_ms.append(m)
                else:
                    good_all = False
            if len(bad_ms) == ell:
                always_bad = True
                break
            for m in bad_ms:
                lits.append(var(i, m))
        if always_bad:
            continue
        if not lits:
            # Witness T works for ALL m in Z_ell^K!
            return {
                "K": K, "Q": Q, "ell": ell, "M": M,
                "status": "UNSAT", "reason": f"universal witness T={T}/{M}",
                "bad_v": None, "time_s": round(time.time() - t0, 4),
            }
        key = tuple(lits)
        if key not in seen_cl:
            seen_cl.add(key)
            clauses.append(lits)
            n_grid_clauses += 1

    # Helper: sequential counter at-most-k encoding
    def add_at_most(lits_in: List[int], bound: int) -> None:
        nonlocal nvars
        n = len(lits_in)
        if bound >= n:
            return
        if bound < 0:
            clauses.append([])
            return
        if bound == 0:
            for l in lits_in:
                clauses.append([-l])
            return
        # Sinz sequential counter: s[i][j] means >= j+1 of first i+1 literals are true (0 <= j < bound)
        s = [[0] * bound for _ in range(n - 1)]
        for i in range(n - 1):
            for j in range(bound):
                nvars += 1
                s[i][j] = nvars
        clauses.append([-lits_in[0], s[0][0]])
        for j in range(1, bound):
            clauses.append([-s[0][j]])
        for i in range(1, n - 1):
            clauses.append([-lits_in[i], s[i][0]])
            clauses.append([-s[i - 1][0], s[i][0]])
            for j in range(1, bound):
                clauses.append([-lits_in[i], -s[i - 1][j - 1], s[i][j]])
                clauses.append([-s[i - 1][j], s[i][j]])
            clauses.append([-lits_in[i], -s[i - 1][bound - 1]])
        clauses.append([-lits_in[n - 1], -s[n - 2][bound - 1]])

    # Prime divisors of M = ell * Q
    primes_M = []
    tmp = M
    p = 2
    while p * p <= tmp:
        if tmp % p == 0:
            primes_M.append(p)
            while tmp % p == 0:
                tmp //= p
        p += 1
    if tmp > 1:
        primes_M.append(tmp)

    for d in primes_M:
        # For coordinate i, which m in Z_ell make d | (base_i + Q * m)?
        div_lits = []
        always_div = 0
        for i in range(K):
            bi = base[i] % Q
            ms_div = [m for m in range(ell) if (bi + Q * m) % d == 0]
            if len(ms_div) == ell:
                always_div += 1
            elif len(ms_div) == 1:
                div_lits.append(var(i, ms_div[0]))
            elif len(ms_div) > 1:
                nvars += 1
                aux = nvars
                for m in ms_div:
                    clauses.append([-var(i, m), aux])
                clauses.append([-aux] + [var(i, m) for m in ms_div])
                div_lits.append(aux)
        # gcdExcept: cannot have >= K - 1 coordinates divisible by d!
        # i.e. at most K - 2 coordinates divisible by d.
        if enforce_gcd_coprime:
            add_at_most(div_lits, (K - 2) - always_div)
        # few_except: if 1 <= e < K and e * ((2*d - 1) // N + 1) < d, tuple is proper!
        # Let e_max = max { e >= 1 : e * ((2*d - 1) // N + 1) < d }.
        # Then tuple is proper if K - e_max <= #{d | v_i} <= K - 1.
        # Since gcdExcept already forbids >= K - 1, forbidding >= K - e_max kills all few_except!
        # Wait: what if ALL K coordinates are divisible by d? gcdExcept forbids >= K-1 anyway!
        if enforce_few_except:
            cost = (2 * d - 1) // N + 1
            e_max = (d - 1) // cost
            if e_max >= 1:
                # Forbid #{d | v_i} >= K - e_max  <=>  at most K - e_max - 1 divisible by d
                add_at_most(div_lits, (K - e_max - 1) - always_div)

    status, model, stats = solve_cnf(nvars, clauses, max_conflicts=max_conflicts)
    dt = time.time() - t0
    bad_v: Optional[List[int]] = None
    bad_m: Optional[List[int]] = None
    if status == "SAT" and model is not None:
        pos = {x for x in model if x > 0}
        bad_m = [next(m for m in range(ell) if var(i, m) in pos) for i in range(K)]
        bad_v = [((base[i] % Q) + Q * bad_m[i]) % M for i in range(K)]
        # Independently verify ZERO grid witnesses on 1/M!
        for T in range(1, M):
            assert any(min((T * x) % M, M - (T * x) % M) * N < M for x in bad_v), (
                f"Model has grid witness T={T}/{M}!"
            )
        # Check WShift on bad_v too (report whether W kills it)
        w_killed_d = check_wshift_any_divisor(K, M, bad_v)
    else:
        w_killed_d = None
    return {
        "K": K, "Q": Q, "ell": ell, "M": M,
        "grid_clauses": n_grid_clauses,
        "total_clauses": len(clauses),
        "status": status,
        "bad_m": bad_m,
        "bad_v": bad_v,
        "w_killed_d": w_killed_d,
        "time_s": round(dt, 4),
        "stats": stats,
    }


def single_wshift_cost(n: int, d: int, x: int) -> int:
    if x % d == 0:
        return 0
    g = math.gcd(x, d)
    return g * ((2 * (d // g) - 1) // (n + 1) + 1)


def check_wshift_any_divisor(n: int, M: int, v: Sequence[int]) -> Optional[int]:
    """Return smallest d | M (d >= 2) where WeightedShiftC2 kills v, or None."""
    divs = [d for d in range(2, M + 1) if M % d == 0]
    for d in divs:
        if any(x % d == 0 for x in v) and any(x % d != 0 for x in v):
            if sum(single_wshift_cost(n, d, x) for x in v) < d:
                return d
    return None


# ---------------------------------------------------------------------------
# Validation against ANALYTIC_tight_lift_sat.md benchmarks
# ---------------------------------------------------------------------------

def run_validation() -> None:
    print("=== Validating CDCL interval_model SAT against ANALYTIC_tight_lift_sat.md ===")
    cases = [
        ("K=19 std d=4", 19, list(range(1, 20)), 4, 1461),
        ("K=19 std d=5", 19, list(range(1, 20)), 5, 2920),
        ("K=19 u19Base d=2", 19, list(range(1, 18)) + [19, 36], 2, 353),
        ("K=19 u19Base d=4", 19, list(range(1, 18)) + [19, 36], 4, 1567),
        ("K=19 u19Base d=5", 19, list(range(1, 18)) + [19, 36], 5, 3205),
        ("K=20 std d=3", 20, list(range(1, 21)), 3, 944),
        ("K=20 std d=7", 20, list(range(1, 21)), 7, 5586),
    ]
    ivs_cache: Dict[Tuple[int, Tuple[int, ...]], List] = {}
    for label, K, base, d, exp_boxes in cases:
        key = (K, tuple(base))
        if key not in ivs_cache:
            ivs_cache[key] = get_intervals_base_fast(K, base)
        res = check_interval_model_sat(K, base, d, ivs=ivs_cache[key], sym_break=(d >= 5))
        assert res["boxes"] == exp_boxes, f"{label}: got {res['boxes']} != {exp_boxes}"
        assert res["status"] == "UNSAT", f"{label}: expected UNSAT, got {res['status']}"
        print(
            f"  PASS {label:18s}: boxes={res['boxes']:4d} (matches {exp_boxes}), "
            f"status={res['status']}, time={res['time_s']:.3f}s ({res['stats']})",
            flush=True,
        )
    # Cross-check sym_break=False vs sym_break=True on K=19 std d=5
    r_nosym = check_interval_model_sat(19, list(range(1, 20)), 5, ivs=ivs_cache[(19, tuple(range(1, 20)))], sym_break=False)
    assert r_nosym["status"] == "UNSAT"
    print(f"  PASS K=19 std d=5 (no sym_break): status=UNSAT, time={r_nosym['time_s']:.3f}s ({r_nosym['stats']})", flush=True)
    # Positive SAT control: K=19 std d=5 with Q0=100 (too few boxes -> must be SAT!)
    ctrl = check_interval_model_sat(19, list(range(1, 20)), 5, Q0=100, ivs=ivs_cache[(19, tuple(range(1, 20)))], sym_break=True)
    assert ctrl["status"] == "SAT" and ctrl["bad_m"] is not None
    print(f"  PASS control (K=19 std d=5 Q0=100, sym_break=True): boxes={ctrl['boxes']}, status=SAT, bad_m={ctrl['bad_m'][:6]}...", flush=True)


def check_real_line_gap(K: int, base: Sequence[int]) -> Optional[Fraction]:
    """Return the width of the widest strictly lonely open interval on R/Z for `base`, or None if tight."""
    N = K + 1
    ivs = get_intervals_base_fast(K, base)
    best: Optional[Fraction] = None
    for a, b, _, A in ivs:
        if all(ai % N != 0 and ai % N != K for ai in A):
            w = b - a
            if best is None or w > best:
                best = w
    return best


def run_tight_interval_sweep(include_k21_d7: bool = True, skip_k21_d7_m1: bool = False) -> None:
    print("=== Asymptotic interval_model SAT Sweep: ([n]\\{q}) U {q*m} (q in {7,11,13,17,19}) ===")
    qs = [7, 11, 13, 17, 19]
    for K, ds in [(19, [4, 5]), (20, [3, 7] if include_k21_d7 else [3])]:
        N = K + 1
        print(f"\n--- k = {N} (K = {K}, N = {N}) ---")
        for q in qs:
            for m in range(1, (q - 1) // 2 + 1):
                base = [x for x in range(1, K + 1) if x != q] + [q * m]
                ivs = get_intervals_base_fast(K, base)
                gap = check_real_line_gap(K, base)
                gap_str = "tight(0)" if gap is None else f"1/{float(1/gap):.1f}"
                parts = []
                for d in ds:
                    if K == 20 and d == 7 and m == 1 and skip_k21_d7_m1:
                        parts.append("d=7:SKIP(see --validate)")
                        continue
                    res = check_interval_model_sat(K, base, d, ivs=ivs, sym_break=(d >= 5))
                    assert res["status"] == "UNSAT", f"UNEXPECTED {res['status']} for K={K} q={q} m={m} d={d}"
                    parts.append(f"d={d}:{res['status']}({res['boxes']}b,{res['time_s']:.2f}s)")
                print(f"  q={q:2d} m={m} (qm={q*m:3d}, gap={gap_str:>10s}): " + "  ".join(parts), flush=True)

    print("\n=== True v_7 = 1 tight family for 7^2 = 49: ([n]\\{7,14}) U {7*m, r} (samples) ===")
    for K, ds in [(19, [4, 5]), (20, [3])]:
        N = K + 1
        for m, r in [(1, 22), (1, 23), (2, 22), (3, 25)]:
            base = [x for x in range(1, K + 1) if x not in (7, 14)] + [7 * m, r]
            ivs = get_intervals_base_fast(K, base)
            parts = []
            for d in ds:
                res = check_interval_model_sat(K, base, d, ivs=ivs, sym_break=(d >= 5))
                assert res["status"] == "UNSAT"
                parts.append(f"d={d}:{res['status']}({res['boxes']}b,{res['time_s']:.2f}s)")
            print(f"  k={N} (7*{m}, r={r}): " + "  ".join(parts), flush=True)

    print("\n=== 7^3 = 343 tight families (exact level-1 survivors mod 343 + interval_model SAT) ===")
    for K, ds in [(19, [4, 5]), (20, [3, 7] if include_k21_d7 else [3])]:
        N = K + 1
        Q = 343
        core = [x for x in range(1, K + 1) if x not in (7, 14)]
        # Unit times mod 343 not covered by core
        uncov_units = [
            t for t in range(1, Q // 2 + 1)
            if t % 7 != 0 and all(min((t * x) % Q, Q - (t * x) % Q) * N >= Q for x in core)
        ]
        # Profile (2, 0..0): need single unit r to cover all uncov_units (since 49*m is 0 mod 49; check 49*m too)
        surv_20 = []
        for m in range(1, 4):
            u_rem = [t for t in uncov_units if min((t * 49 * m) % Q, Q - (t * 49 * m) % Q) * N >= Q]
            for r in range(1, Q // 2 + 1):
                if r % 7 == 0:
                    continue
                if all(min((t * r) % Q, Q - (t * r) % Q) * N < Q for t in u_rem):
                    surv_20.append((m, r))
        print(f"  k={N} profile (2,0..0): core leaves {len(uncov_units)} unit times mod 343 -> {len(surv_20)} survivors!", flush=True)
        # Profile (1, 1, 0..0): ([n]\{7,14}) U {7*m1, 7*m2}, 1 <= m1 <= m2 <= 24, 7 nmid m1,m2
        # Check ALL times t in 1..171 (units + multiples of 7; 7*m_i vanishes on t = 49*j)
        uncov_all = [
            t for t in range(1, Q // 2 + 1)
            if all(min((t * x) % Q, Q - (t * x) % Q) * N >= Q for x in core)
        ]
        ms = [m for m in range(1, 25) if m % 7 != 0]
        surv_11 = []
        for idx1, m1 in enumerate(ms):
            u1 = [t for t in uncov_all if min((t * 7 * m1) % Q, Q - (t * 7 * m1) % Q) * N >= Q]
            for m2 in ms[idx1:]:
                if all(min((t * 7 * m2) % Q, Q - (t * 7 * m2) % Q) * N < Q for t in u1):
                    surv_11.append((m1, m2))
        print(f"  k={N} profile (1,1,0..0): {len(surv_11)} level-1 surviving pairs mod 343: {surv_11}", flush=True)
        for m1, m2 in surv_11:
            base = core + [7 * m1, 7 * m2]
            ivs = get_intervals_base_fast(K, base)
            parts = []
            for d in ds:
                if K == 20 and d == 7 and (m1, m2) == (1, 2) and skip_k21_d7_m1:
                    parts.append("d=7:SKIP(std)")
                    continue
                res = check_interval_model_sat(K, base, d, ivs=ivs, sym_break=(d >= 5))
                assert res["status"] == "UNSAT"
                parts.append(f"d={d}:{res['status']}({res['boxes']}b,{res['time_s']:.2f}s)")
            print(f"    7^3 pair ({m1:2d},{m2:2d}) -> [{7*m1:3d},{7*m2:3d}]: " + "  ".join(parts), flush=True)


def run_tight_grid_sweep() -> None:
    print("=== Concrete Finite-Modulus Tight-Lift Grid SAT (M = d * q^e, gcdExcept + few_except) ===")
    print("  Note: m = 1 is std [1..K] (diagonal lift v_i = i survives single prime-power d | N and")
    print("        is killed by t = 1/N at CRT join ell = N); m >= 2 checked for ALL lifts incl. diag.")
    for K, ds in [(19, [4, 5]), (20, [3])]:
        N = K + 1
        print(f"\n--- k = {N} (K = {K}, N = {N}) ---")
        for q in [19, 17, 13, 11, 7]:
            Q = q * q
            for d in ds:
                m1_res = check_concrete_grid_lift_sat(K, list(range(1, K + 1)), Q, d, exclude_diagonals=True)
                unsat_ge2 = 0
                sat_ge2 = 0
                t_tot = m1_res["time_s"]
                for m in range(2, (q - 1) // 2 + 1):
                    base = [x for x in range(1, K + 1) if x != q] + [q * m]
                    res = check_concrete_grid_lift_sat(K, base, Q, d, exclude_diagonals=False)
                    t_tot += res["time_s"]
                    if res["status"] == "UNSAT":
                        unsat_ge2 += 1
                    else:
                        sat_ge2 += 1
                tot_ge2 = (q - 1) // 2 - 1
                print(
                    f"  q^2={Q:3d} (q={q:2d}) d={d} (M={d*Q:4d}): "
                    f"m=1(non-diag)={m1_res['status']:5s}, m>=2(all)={unsat_ge2}/{tot_ge2} UNSAT "
                    f"(SAT={sat_ge2}), total_time={t_tot:.2f}s",
                    flush=True,
                )
        # 7^3 = 343 surviving 3 pairs: (1,2)=std [1..K], plus (1,4) and (2,24)
        core = [x for x in range(1, K + 1) if x not in (7, 14)]
        for d in ds:
            r12 = check_concrete_grid_lift_sat(K, core + [7, 14], 343, d, exclude_diagonals=True)
            r14 = check_concrete_grid_lift_sat(K, core + [7, 28], 343, d, exclude_diagonals=False)
            r224 = check_concrete_grid_lift_sat(K, core + [14, 168], 343, d, exclude_diagonals=False)
            t_tot = r12["time_s"] + r14["time_s"] + r224["time_s"]
            assert r12["status"] == "UNSAT" and r14["status"] == "UNSAT" and r224["status"] == "UNSAT"
            print(
                f"  7^3=343        d={d} (M={d*343:4d}): "
                f"(1,2)non-diag={r12['status']}, (1,4)all={r14['status']}, (2,24)all={r224['status']}, "
                f"total_time={t_tot:.2f}s",
                flush=True,
            )


# ---------------------------------------------------------------------------
# Non-tight obstruction analysis: exact MILP mc_h, minE, verified witnesses
# ---------------------------------------------------------------------------

def solve_mc_milp(Q: int, N: int, h: int = 0, time_limit: float = 15.0) -> Tuple[int, Optional[List[int]], float]:
    """Compute (or bound) mc_h(Q, N): minimum size of a subset R of (Z/QZ)^* / +-1 covering
    at least |T| - h unit times T = (Z/QZ)^* / +-1. Uses exact x[0]=1 unit-scaling symmetry break.
    Returns (dual_lb, best_R_or_None, status_gap).
    """
    reps = [r for r in range(1, Q // 2 + 1) if math.gcd(r, Q) == 1]
    n_reps = len(reps)
    # Build incidence matrix A[t, r] = 1 iff min((t*r)%Q, Q-(t*r)%Q) * N < Q
    A = np.zeros((n_reps, n_reps), dtype=np.float64)
    for ti, t in enumerate(reps):
        for ri, r in enumerate(reps):
            rem = (t * r) % Q
            dist = rem if rem <= Q - rem else Q - rem
            if dist * N < Q:
                A[ti, ri] = 1.0
    if h == 0:
        c = np.ones(n_reps, dtype=np.float64)
        lb = np.zeros(n_reps)
        ub = np.ones(n_reps)
        lb[0] = 1.0  # Exact symmetry break: WLOG 1 in R by (Z/QZ)^* scaling
        res = milp(
            c=c,
            integrality=np.ones(n_reps),
            bounds=Bounds(lb, ub),
            constraints=LinearConstraint(A, np.ones(n_reps), np.inf),
            options={"time_limit": time_limit},
        )
        dual_lb = int(math.ceil(res.mip_dual_bound - 1e-7)) if hasattr(res, "mip_dual_bound") and res.mip_dual_bound is not None else 0
        sol = [reps[i] for i in range(n_reps) if res.x is not None and res.x[i] > 0.5] if res.x is not None else None
        return dual_lb, sol, res.status
    else:
        # Variables: x_0..x_{m-1} (residues), y_0..y_{m-1} (missed times, sum y <= h)
        m = n_reps
        c = np.concatenate([np.ones(m), np.zeros(m)])
        lb = np.zeros(2 * m)
        ub = np.ones(2 * m)
        lb[0] = 1.0
        M_mat = np.zeros((m + 1, 2 * m), dtype=np.float64)
        M_mat[:m, :m] = A
        M_mat[:m, m:] = np.eye(m)
        M_mat[m, m:] = 1.0
        c_lb = np.concatenate([np.ones(m), [-np.inf]])
        c_ub = np.concatenate([np.full(m, np.inf), [float(h)]])
        res = milp(
            c=c,
            integrality=np.ones(2 * m),
            bounds=Bounds(lb, ub),
            constraints=LinearConstraint(M_mat, c_lb, c_ub),
            options={"time_limit": time_limit},
        )
        dual_lb = int(math.ceil(res.mip_dual_bound - 1e-7)) if hasattr(res, "mip_dual_bound") and res.mip_dual_bound is not None else 0
        sol = [reps[i] for i in range(m) if res.x is not None and res.x[i] > 0.5] if res.x is not None else None
        return dual_lb, sol, res.status


def solve_minE(ell: int, N: int, time_limit: float = 10.0) -> Tuple[int, List[int]]:
    """Exact minimum number of nonzero residues E in Z_ell \\ {0} needed to block WeightedShiftC2
    and gcdExcept at EVERY divisor d | ell (d >= 2), given that all remaining coordinates are 0 mod ell.
    Since gcd(r, d) = gcd(gcd(r, ell), d), variables are integer counts x_g for proper divisors g | ell (g < ell).
    """
    K = N - 1
    divs_all = [d for d in range(1, ell + 1) if ell % d == 0]
    proper_divs = [g for g in divs_all if g < ell]
    check_divs = [d for d in divs_all if d >= 2]
    prime_divs = [p for p in check_divs if is_prime(p)]
    m = len(proper_divs)
    rows = []
    lbs = []
    # WeightedShiftC2 at every divisor d | ell (d >= 2): sum_g cost(K, d, g) * x_g >= d
    for d in check_divs:
        rows.append([float(single_wshift_cost(K, d, g)) for g in proper_divs])
        lbs.append(float(d))
    # gcdExcept at every prime p | ell: sum_{p nmid g} x_g >= 2
    for p in prime_divs:
        rows.append([1.0 if g % p != 0 else 0.0 for g in proper_divs])
        lbs.append(2.0)
    A = np.array(rows, dtype=np.float64)
    res = milp(
        c=np.ones(m, dtype=np.float64),
        integrality=np.ones(m),
        bounds=Bounds(np.zeros(m), np.full(m, float(K))),
        constraints=LinearConstraint(A, np.array(lbs, dtype=np.float64), np.inf),
        options={"time_limit": time_limit},
    )
    assert res.success and res.x is not None, f"solve_minE failed for ell={ell} N={N}"
    sol: List[int] = []
    for idx, g in enumerate(proper_divs):
        cnt = int(round(res.x[idx]))
        sol.extend([g] * cnt)
    return len(sol), sol


def verify_pp_obstruction_witness(K: int, q: int, e: int, ell: int, v: Sequence[int]) -> Dict:
    """Independently verify whether `v` is an actual extended prime-power-improper witness at (K, ell, q^e):
    checks: len(v)=K, 0 < v_i < ell*q^e, v_q(prod v) < e, 0 grid witnesses on 1/(ell*q^e),
    0 gcdExcept, 0 few_except, and 0 WShift across all divisors d | ell*q^e.
    """
    N = K + 1
    Q = q ** e
    M = ell * Q
    assert len(v) == K
    assert all(0 < x < M for x in v)
    vq = 0
    for x in v:
        t = x
        while t % q == 0:
            vq += 1
            t //= q
    assert vq < e, f"v_q(prod) = {vq} >= {e}"
    # Grid witnesses
    n_wit = 0
    for T in range(1, M // 2 + 1):
        if all(min((T * x) % M, M - (T * x) % M) * N >= M for x in v):
            n_wit += 1
    # gcdExcept
    gcd_exc = False
    for i in range(K):
        g = M
        for j in range(K):
            if j != i:
                g = math.gcd(g, v[j])
        if g > 1:
            gcd_exc = True
            break
    # few_except + WShift
    w_d = check_wshift_any_divisor(K, M, v)
    return {
        "K": K, "q": q, "e": e, "Q": Q, "ell": ell, "M": M,
        "vq_prod": vq, "grid_witnesses": n_wit, "gcd_except": gcd_exc, "w_killed_d": w_d,
        "is_obstruction": (n_wit == 0 and not gcd_exc and w_d is None),
    }


def build_absorption_witness(
    K: int, q: int, e: int, ell: int, R_units: Sequence[int], E_ell: Sequence[int]
) -> Optional[List[int]]:
    """Construct an explicit h=0 absorption tuple of length K at M = ell * q^e:
    - |R_units| elements with v = r (mod q^e) and v = 0 (mod ell)  [kills all t with ell | t? No: wait:
      t = a/ell has v_r * t in Z, handled by E_ell; t with q^e nmid t has v_r = r mod q^e covering units!]
    Wait: exact absorption assignment:
    - For r in R_units: choose v = r (mod q^e), v = 0 (mod ell). (Covers ALL t with gcd(t, q^e) = 1? Wait:
      for t with ell | t (so t/M = s/Q), v*t/M = (v/ell)*s/Q! Since ell is coprime to Q, v/ell mod Q is
      ell^{-1} * r mod Q, so multiplying R_units by ell mod Q makes v/ell = r mod Q!)
    - Actually for ANY t/M with q nmid t (i.e. t mod Q in (Z/QZ)^*):
      take v = (ell * r) mod Q and v = 0 mod ell? No, v = r (mod Q) has t*v/M = (t/ell)*r/Q (NOT integer shift!).
      For t/M = s/Q (when ell | t), t*v/M = (s * v) / Q, which ONLY depends on v mod Q!
      And for t/M with ell nmid t (and q^e | t, i.e., t/M = s/ell), we need Q | v? Wait: if v = Q * e_j mod M,
      then t*v/M = t*e_j/ell covers EVERY t with ell nmid t (ALL times except ell | t)!
      And for t with ell | t (t = ell * s), ONLY times s/Q remain:
      - If q nmid s (units mod Q): v = r (mod Q) with v = 0 (mod ell) (or ANY mod ell) covers s/Q because
        (ell * s) * v / (ell * Q) = s * v / Q!
      - If q | s (i.e. s/Q = s' / q^{e-1}): need v with q^{e-1} nmid v covering all s'/q^{e-1}.
        Since E_ell has Q | v (Wait: Q | v would give v_q >= e!).
        Instead, to keep v_q(prod v) < e, E_ell uses v = q * e_j' (NO! that gives v_q >= |E_ell|!).
        In absorption, E_ell elements satisfy v = 0 (mod q^e)? NO! That's the WHOLE point of prime-power vs prime!
        WAIT: for prime-power Q = q^e, an element with v = 0 mod Q gives q^e | prod v (FORBIDDEN!).
        Instead, in prime-power absorption:
        - R_units: v_i = 0 (mod ell), v_i = r_i (mod Q)  [0 factors of q, covers ALL t with ell | t and q nmid (t/ell)]
        - E_ell:   v_j = e_j (mod ell), v_j = ? (mod Q) — wait: if v_j = 0 mod Q is FORBIDDEN, then for t with
          ell nmid t AND Q nmid t, does E_ell cover them?!
          CHECK! If v_j = Q * e_j' is forbidden, we use v_j = (r_j mod Q, e_j mod ell) where Q = q^e is LARGE
          Wait: NO! In our verified witnesses, how did we build them?!
          For t/M with t = Q * s (Q | t, ell nmid t): t*v_j/M = s * v_j / ell, which ONLY depends on v_j mod ell!
          And for t/M with BOTH ell nmid t AND Q nmid t: v_i = 0 (mod ell) STILL has t*v_i/M = t*(v_i/ell)/Q!
          Since v_i = ell * u_i with u_i = r_i * ell^{-1} mod Q? Wait: t * (ell * u_i) / (ell * Q) = t * u_i / Q!
          THAT'S WHY! Because ell cancels from numerator and denominator, v_i = ell * u_i covers EVERY t with
          gcd(t, Q) = 1 (regardless of t mod ell)!!
          AND what about t with q | t (t = q * t')?
          For e = 2 (Q = q^2): t = q * t' has t * (ell * u_i) / (ell * q^2) = t' * u_i / q!
          Since R_units is a cover of (Z/q^2 Z)^*, it ALSO covers all t' coprime to q (because a cover of Z/q^2
          projects to a cover of Z/q, or we just check)! And when q^2 | t (t = q^2 * s), ONLY times s/ell remain,
          which are covered by E_ell (ANY mod Q, as long as gcd(v_j, q) = 1 so v_q = 0)!!
          AND the 1 special element `q * c` (or two elements for 7^3) covers `t = ell * q^{e-1}` (the 1/q time)?
          Wait: `t = ell * q` IS `q | t` and `q^2 nmid t`, which has `t * (ell * u_i) / (ell * q^2) = ell * u_i / q`,
          Wait: EVERY `u_i` coprime to `q` has `dist(u_i / q) >= 1/q >= 1/N` (GOOD for `q <= N`!) so `R_units` does NOT
          kill `t = ell * q` (`1/q`)! THAT is why the 1 special element `v_spec = q * c` (`q || v_spec`, `v_spec = 0 mod ell`)
          kills `t = ell * q` (and in fact ALL `t = q * t'` with `q nmid t'` and `ell | t`, since `v_spec * (q * t') / (ell * q^2) = c * t' / ell` -> integer when `ell | t`!)!
    """
    assert math.gcd(ell, q) == 1
    Q = q ** e
    M = ell * Q
    need = len(R_units) + 1 + len(E_ell)
    if need > K:
        return None
    v: List[int] = []
    # 1. R_units: multiples of ell, with v/ell = r (mod Q) -> covers EVERY t with q nmid t!
    for r in R_units:
        v.append((ell * (r % Q)) % M)
    # 2. Special q-divisible coordinate(s): v = ell * q^{e-1} (has v_q = e - 1 < e; kills ALL t = q * t'!)
    #    Wait: for v = ell * q^{e-1}, (q * t') * (ell * q^{e-1}) / (ell * q^e) = t' in Z (dist = 0)!
    #    That SINGLE coordinate kills EVERY time t with q | t (including t = q, 2q, ..., ell*q, ...),
    #    while having v_q = e - 1 < e!
    v.append((ell * (q ** (e - 1))) % M)
    # 3. E_ell: choose v = e_j (mod ell) and gcd(v, q) = 1 (v_q = 0), covering EVERY t with Q | t!
    #    Note: for t with q | t and Q nmid t, the special coordinate ALREADY gave dist = 0!
    #    For t with Q | t (t = Q * s), t * v / (ell * Q) = s * v / ell, covered by E_ell!
    inv_Q = pow(Q, -1, ell)
    inv_ell = pow(ell, -1, Q)
    used = set(v)
    for ej in E_ell:
        # Pick r in (Z/QZ)^* so v = ej (mod ell) and v = r (mod Q) is distinct and not in used
        chosen = None
        for r in range(1, Q):
            if r % q == 0:
                continue
            cand = (Q * ((ej * inv_Q) % ell) + ell * ((r * inv_ell) % Q)) % M
            if cand != 0 and cand not in used:
                chosen = cand
                break
        if chosen is None:
            return None
        v.append(chosen)
        used.add(chosen)
    # 4. Pad remaining K - need slots with coprime residues (avoiding gcdExcept / WShift)
    r_pad = 1
    while len(v) < K:
        if math.gcd(r_pad, M) == 1 and r_pad not in used:
            v.append(r_pad)
            used.add(r_pad)
        r_pad += 1
    return v


def run_nontight_analysis() -> None:
    print("=== Non-Tight Obstruction Analysis: mc_h(q^e, N), minE(ell, N), & Verified Witnesses ===")
    # 1. Exact structured 14-element cover of (Z/343Z)^*
    R343 = sorted((a + 49 * b) % 343 for b in range(7) for a in (1, 2, 47, 48) if (a + 49 * b) % 343 <= 171)
    assert len(R343) == 14
    for N in (20, 21):
        for t in range(1, 172):
            if t % 7 != 0:
                assert any(min((t * r) % 343, 343 - (t * r) % 343) * N < 343 for r in R343)
    print(f"  Verified R343 ({len(R343)} units covering 100% of (Z/343Z)^* for N=20,21): {R343}", flush=True)

    # 2. Exact mc_h for q^2 (q=7,11,13) and bounds for 17^2, 19^2, 7^3
    mc_cache: Dict[Tuple[int, int], Tuple[int, Optional[List[int]]]] = {}
    for N in (20, 21):
        print(f"\n--- mc_h(q^e, N={N}) (K={N-1}) ---")
        for q, e in [(7, 2), (11, 2), (13, 2), (17, 2), (19, 2), (7, 3)]:
            Q = q ** e
            if Q <= 169:
                lb0, sol0, _ = solve_mc_milp(Q, N, h=0, time_limit=15.0)
                lb1, sol1, _ = solve_mc_milp(Q, N, h=1, time_limit=15.0)
                mc_cache[(Q, N)] = (lb0, sol0)
                print(
                    f"  {q}^{e}={Q:3d}: mc_0 = {len(sol0)} (dual_lb={lb0}, exact={lb0==len(sol0)}), "
                    f"mc_1 = {len(sol1)} (dual_lb={lb1})",
                    flush=True,
                )
            elif Q == 343:
                lb0, _, _ = solve_mc_milp(Q, N, h=0, time_limit=5.0)
                mc_cache[(Q, N)] = (lb0, R343)
                print(f"  7^3=343: dual_lb >= {lb0}, exact explicit cover R343 has size 14", flush=True)
            else:
                lb0, sol0, _ = solve_mc_milp(Q, N, h=0, time_limit=5.0)
                mc_cache[(Q, N)] = (lb0, sol0)
                sz = len(sol0) if sol0 is not None else -1
                print(f"  {q}^{e}={Q:3d}: dual_lb >= {lb0}, MILP upper bound = {sz}", flush=True)

    # 3. Exact minE(ell, N)
    minE_cache: Dict[Tuple[int, int], Tuple[int, List[int]]] = {}
    print("\n--- Exact minE(ell, N) ---")
    for N, ells in [
        (20, [4, 5, 20, 28, 35, 40, 140, 200]),
        (21, [3, 9, 15, 21, 27, 32, 45, 48, 63, 64, 75, 128, 147, 256, 512]),
    ]:
        parts = []
        for ell in ells:
            sz, sol = solve_minE(ell, N, time_limit=10.0)
            minE_cache[(ell, N)] = (sz, sol)
            parts.append(f"{ell}->{sz}")
        print(f"  N={N}: " + ", ".join(parts), flush=True)

    # 4. Build & independently verify explicit obstruction witnesses for all obstructed small (q^e, ell)
    print("\n--- Verified Explicit Absorption Obstruction Witnesses (0 grid wits, 0 gcdExcept, 0 WShift, v_q < e) ---")
    witness_checks = [
        # k = 20 (K = 19, N = 20)
        (19, 7, 2, 20),
        (19, 7, 2, 40),
        (19, 11, 2, 20),
        (19, 11, 2, 40),
        (19, 13, 2, 20),
        (19, 7, 3, 4),
        # k = 21 (K = 20, N = 21)
        (20, 7, 2, 32),
        (20, 7, 2, 48),
        (20, 7, 2, 64),
        (20, 7, 2, 128),
        (20, 7, 2, 256),
        (20, 11, 2, 21),
        (20, 11, 2, 48),
        (20, 13, 2, 32),
        (20, 13, 2, 48),
        (20, 13, 2, 64),
        (20, 7, 3, 3),
        (20, 7, 3, 9),
    ]
    for K, q, e, ell in witness_checks:
        N = K + 1
        Q = q ** e
        _, R_sol = mc_cache[(Q, N)]
        _, E_sol = minE_cache[(ell, N)]
        assert R_sol is not None
        v = build_absorption_witness(K, q, e, ell, R_sol, E_sol)
        assert v is not None, f"Failed to build witness for K={K} {q}^{e} ell={ell}"
        ver = verify_pp_obstruction_witness(K, q, e, ell, v)
        assert ver["is_obstruction"], f"Witness failed verification: {ver}"
        print(
            f"  OBSTRUCTED k={N} {q}^{e}={Q:3d} ell={ell:3d} (M={ell*Q:5d}): "
            f"|R|+{1}+|E|={len(R_sol)}+1+{len(E_sol)}={len(R_sol)+1+len(E_sol)}<={K}, "
            f"vq={ver['vq_prod']}<{e}, wits=0, gcdExc=False, WShift=None",
            flush=True,
        )


# ---------------------------------------------------------------------------
# Shortened k=20 and k=21 floor prime lists and cost-model accounting
# ---------------------------------------------------------------------------

def primes_up_to(limit: int) -> List[int]:
    sieve = [True] * (limit + 1)
    sieve[0] = sieve[1] = False
    for p in range(2, int(limit ** 0.5) + 1):
        if sieve[p]:
            for m in range(p * p, limit + 1, p):
                sieve[m] = False
    return [p for p, ok in enumerate(sieve) if ok]


def run_prime_list_analysis() -> None:
    print("=== Shortened k=20 and k=21 Floor Prime Lists & Search-Cost Reduction (p^{8.5..10}) ===")
    all_p = primes_up_to(2000)
    base_lcm = 1
    for j in range(2, 21):
        base_lcm = math.lcm(base_lcm, j)
    assert base_lcm == 232792560
    ln_base = math.log(base_lcm)
    print(f"  baseLcm(19) = baseLcm(20) = {base_lcm:,} (ln = {ln_base:.6f})")

    bundles = [
        ("baseline (none)", [], 1),
        ("17^2,19^2", [289, 361], 17 * 19),
        ("13^2..19^2", [169, 289, 361], 13 * 17 * 19),
        ("11^2..19^2 (no 7)", [121, 169, 289, 361], 11 * 13 * 17 * 19),
        ("all q^2 (49..361)", [49, 121, 169, 289, 361], 7 * 11 * 13 * 17 * 19),
        ("all q^2 + 7^3", [343, 121, 169, 289, 361], 49 * 11 * 13 * 17 * 19),
    ]
    for label, mods, factor in bundles:
        L = base_lcm
        for m in mods:
            L = math.lcm(L, m)
        assert L == factor * base_lcm
        print(f"    {label:20s}: extra factor = {factor:>9,d}  (+{math.log(factor):.4f} nats)")

    # Floor targets from StagedCellsW20/21.lean (S6) and PLAN_k20_k21.md (S5)
    configs = [
        ("k=20 S6 Track G", 687.8362, [p for p in all_p if p >= 29 and p not in (41, 43, 61)]),
        ("k=20 S6 Track P", 706.2780, [p for p in all_p if p >= 29 and p not in (41, 43, 61)]),
        ("k=20 PLAN S5 P", 710.7600, [p for p in all_p if p >= 29 and p not in (41, 43, 61)]),
        ("k=21 S6 Track G", 789.9294, [p for p in all_p if p >= 29 and p not in (43,)]),
        ("k=21 S6 Track P", 815.3423, [p for p in all_p if p >= 29 and p not in (43,)]),
        ("k=21 PLAN S5 P", 819.3800, [p for p in all_p if p >= 29 and p not in (43,)]),
    ]
    alphas = [8.5, 9.0, 9.5, 10.0]

    for cfg_name, target, pool in configs:
        print(f"\n--- {cfg_name} (target ln D >= {target:.4f}) ---")
        # Baseline minimal prefix of pool
        base_ps: List[int] = []
        s = ln_base
        for p in pool:
            base_ps.append(p)
            s += math.log(p)
            if s >= target:
                break
        base_costs = {a: sum(p ** a for p in base_ps) for a in alphas}
        print(f"  Baseline: {len(base_ps)} primes, p_max = {base_ps[-1]}, ln D = {s:.4f} (margin +{s-target:.4f})")
        for label, mods, factor in bundles[1:]:
            ps: List[int] = []
            s_cur = ln_base + math.log(factor)
            for p in pool:
                ps.append(p)
                s_cur += math.log(p)
                if s_cur >= target:
                    break
            dropped = [p for p in base_ps if p not in ps]
            reds = []
            gate_ov = []
            for a in alphas:
                new_cost = sum(p ** a for p in ps)
                pp_cost = sum(m ** a for m in mods)
                red_pct = 100.0 * (1.0 - new_cost / base_costs[a])
                ov_pct = 100.0 * pp_cost / base_costs[a]
                reds.append(f"a={a:g}:{red_pct:5.2f}%")
                gate_ov.append(ov_pct)
            print(
                f"    {label:20s}: {len(ps):3d}p p_max={ps[-1]:3d} dropped={str(dropped):18s} "
                f"margin=+{s_cur-target:.2f} | " + " ".join(reds) + f" (gate<={max(gate_ov):.4f}%)"
            )


# ---------------------------------------------------------------------------
# k = 12..19 Extension: Non-Tight Obstructions, Tight SAT, & Floor Prime Lists
# ---------------------------------------------------------------------------

def run_k12_19_nontight() -> None:
    print("=== k = 12..19 Non-Tight Screening: Exact MILP mc_h(q^e, N), minE(ell, N), & Verified Witnesses ===")
    cands_all = [
        (2, 4), (2, 5), (3, 3), (3, 4),
        (5, 2), (5, 3), (7, 2), (7, 3),
        (11, 2), (13, 2), (17, 2), (19, 2),
    ]
    R343_14 = sorted((a + 49 * b) % 343 for b in range(7) for a in (1, 2, 47, 48) if (a + 49 * b) % 343 <= 171)
    R343_7 = sorted((1 + 49 * b) % 343 for b in range(7) if (1 + 49 * b) % 343 <= 171) + \
             sorted((48 + 49 * b) % 343 for b in range(7) if (48 + 49 * b) % 343 <= 171)
    R343_7 = sorted(set(R343_7))
    assert len(R343_7) == 7 and len(R343_14) == 14

    mc_cache: Dict[Tuple[int, int], Tuple[int, Optional[List[int]]]] = {}
    for k in range(12, 20):
        n = k - 1
        print(f"\n--- k = {k} (n = {n}, N = {k}) ---")
        for q, e in cands_all:
            Q = q ** e
            if q > k or Q <= k:
                continue
            if Q <= 169:
                lb0, sol0, _ = solve_mc_milp(Q, k, h=0, time_limit=10.0)
                lb1, sol1, _ = solve_mc_milp(Q, k, h=1, time_limit=10.0)
                mc_cache[(Q, k)] = (lb0, sol0)
                assert sol0 is not None and sol1 is not None
                print(
                    f"  {q}^{e}={Q:3d}: mc_0={len(sol0):2d} (lb={lb0:2d}, exact={lb0==len(sol0)}), "
                    f"mc_1={len(sol1):2d} (lb={lb1:2d})",
                    flush=True,
                )
            elif Q == 343 and k <= 14:
                mc_cache[(Q, k)] = (7, R343_7)
                print(f"  7^3=343: mc_0= 7 (exact algebraic cover {{+-1}}+49*Z_7)", flush=True)
            elif Q == 343:
                lb0, _, _ = solve_mc_milp(Q, k, h=0, time_limit=4.0)
                mc_cache[(Q, k)] = (lb0, R343_14)
                print(f"  7^3=343: dual_lb>={lb0:2d}, explicit algebraic cover R343 has size 14", flush=True)
            else:
                lb0, sol0, _ = solve_mc_milp(Q, k, h=0, time_limit=4.0)
                mc_cache[(Q, k)] = (lb0, sol0)
                sz = len(sol0) if sol0 is not None else -1
                print(f"  {q}^{e}={Q:3d}: dual_lb>={lb0:2d}, MILP upper bound={sz:2d}", flush=True)

    print("\n--- Verified Explicit Absorption Obstruction Witnesses across k = 12..19 ---")
    # Representative genuine absorption obstructions across k=12..19 (2^4, 2^5, 3^3, 5^2, 7^2)
    obstr_cases = [
        (11, 2, 4, 45),   # k=12: 2^4=16 obstructed even at ell=45 (minE=6, 4+1+6=11<=11)
        (11, 3, 3, 20),   # k=12: 3^3=27 obstructed at ell=20 (5+1+5=11<=11)
        (11, 5, 2, 36),   # k=12: 5^2=25 obstructed at ell=36 (5+1+5=11<=11)
        (11, 7, 2, 9),    # k=12: 7^2=49 obstructed at ell=9 (6+1+4=11<=11)
        (12, 2, 4, 45),   # k=13: 2^4=16 obstructed at ell=45 (4+1+6=11<=12)
        (12, 3, 3, 64),   # k=13: 3^3=27 obstructed at ell=64 (5+1+6=12<=12)
        (12, 7, 2, 9),    # k=13: 7^2=49 obstructed at ell=9 (7+1+4=12<=12)
        (13, 2, 4, 105),  # k=14: 2^4=16 obstructed at ell=105 (4+1+7=12<=13)
        (13, 2, 5, 9),    # k=14: 2^5=32 obstructed at ell=9 (8+1+4=13<=13)
        (13, 7, 2, 18),   # k=14: 7^2=49 obstructed at ell=18 (7+1+5=13<=13)
        (14, 2, 5, 27),   # k=15: 2^5=32 obstructed at ell=27 (8+1+5=14<=14)
        (14, 3, 3, 8),    # k=15: 3^3=27 obstructed at ell=8 (9+1+4=14<=14)
        (14, 7, 2, 48),   # k=15: 7^2=49 obstructed at ell=48 (7+1+6=14<=14)
        (15, 2, 5, 15),   # k=16: 2^5=32 obstructed at ell=15 (8+1+6=15<=15)
        (15, 3, 3, 16),   # k=16: 3^3=27 obstructed at ell=16 (9+1+5=15<=15)
        (15, 7, 2, 128),  # k=16: 7^2=49 obstructed even at ell=128 (7+1+7=15<=15)
        (16, 2, 5, 45),   # k=17: 2^5=32 obstructed at ell=45 (8+1+7=16<=16)
        (16, 3, 3, 32),   # k=17: 3^3=27 obstructed at ell=32 (9+1+6=16<=16)
        (16, 5, 2, 9),    # k=17: 5^2=25 obstructed at ell=9 (10+1+4=15<=16)
        (17, 2, 5, 105),  # k=18: 2^5=32 obstructed at ell=105 (8+1+8=17<=17)
        (17, 3, 3, 64),   # k=18: 3^3=27 obstructed at ell=64 (9+1+7=17<=17)
        (17, 5, 2, 36),   # k=18: 5^2=25 obstructed at ell=36 (10+1+6=17<=17)
        (18, 2, 5, 147),  # k=19: 2^5=32 obstructed even at ell=147 (8+1+9=18<=18)
        (18, 3, 3, 128),  # k=19: 3^3=27 obstructed at ell=128 (9+1+8=18<=18)
        (18, 5, 2, 27),   # k=19: 5^2=25 obstructed at ell=27 (10+1+7=18<=18)
        (18, 7, 2, 18),   # k=19: 7^2=49 obstructed at ell=18 (11+1+6=18<=18)
    ]
    for K, q, e, ell in obstr_cases:
        N = K + 1
        Q = q ** e
        _, R_sol = mc_cache[(Q, N)]
        _, E_sol = solve_minE(ell, N, time_limit=5.0)
        assert R_sol is not None
        v = build_absorption_witness(K, q, e, ell, R_sol, E_sol)
        assert v is not None, f"Failed witness build k={N} {q}^{e} ell={ell}"
        ver = verify_pp_obstruction_witness(K, q, e, ell, v)
        assert ver["is_obstruction"], f"Witness failed: {ver}"
        print(
            f"  OBSTRUCTED k={N:2d} {q}^{e}={Q:3d} ell={ell:3d} (M={ell*Q:5d}): "
            f"|R|+1+|E|={len(R_sol)}+1+{len(E_sol)}={len(R_sol)+1+len(E_sol)}<={K}, "
            f"vq={ver['vq_prod']}<{e}, wits=0, gcdExc=False, WShift=None",
            flush=True,
        )


def run_k12_19_tight() -> None:
    print("=== k = 12..19 Tight-Family SAT (Level-1 q=k, interval_model, & Concrete Grid) ===")
    print("\n--- 1. Prime k in {13, 17, 19}, q = k: ([k-1]\\{j}) U {k*m} level-1 survivors mod k^2 ---")
    for k in (13, 17, 19):
        n = k - 1
        Q = k * k
        survs = []
        for j in range(1, n + 1):
            core = [x for x in range(1, n + 1) if x != j]
            uncov = [t for t in range(1, Q // 2 + 1) if all(min((t * x) % Q, Q - (t * x) % Q) * k >= Q for x in core)]
            for m in range(1, (k - 1) // 2 + 1):
                if all(min((t * k * m) % Q, Q - (t * k * m) % Q) * k < Q for t in uncov):
                    survs.append((j, m))
        assert len(survs) == 0
        print(f"  k={k} Q={Q}: 0 level-1 survivors (100% eliminated at level 1!)", flush=True)

    print("\n--- 2. Asymptotic interval_model SAT for composite k in {12, 14, 15, 16, 18} ---")
    comp_cfg = [
        (11, [3, 4], [7, 11]),
        (13, [2, 7], [7, 11, 13]),
        (14, [3, 5], [7, 11, 13]),
        (15, [4], [7, 11, 13]),
        (17, [2, 3, 6], [7, 11, 13, 17]),
    ]
    for K, ds, qs in comp_cfg:
        N = K + 1
        for q in qs:
            for d in ds:
                tot = (q - 1) // 2
                t_sum = 0.0
                for m in range(1, tot + 1):
                    base = [x for x in range(1, K + 1) if x != q] + [q * m]
                    res = check_interval_model_sat(K, base, d, sym_break=(d >= 5))
                    assert res["status"] == "UNSAT"
                    t_sum += res["time_s"]
                print(f"  k={N:2d} q={q:2d} d={d}: UNSAT={tot}/{tot} ({t_sum:.2f}s)", flush=True)

    print("\n--- 3. Concrete Finite-Modulus Grid SAT M = d * q^e across k = 12..19 ---")
    grid_cfgs = [
        (11, [(5, 3, [6]), (7, 3, [3, 4]), (11, 2, [3, 4])]),
        (12, [(5, 3, [3, 4]), (7, 3, [3, 4]), (11, 2, [3, 4])]),
        (13, [(5, 3, [4]), (7, 3, [2, 4]), (13, 2, [2, 4])]),
        (14, [(5, 3, [3, 4]), (7, 3, [3, 5]), (11, 2, [5]), (13, 2, [3, 5])]),
        (15, [(7, 3, [4]), (11, 2, [4]), (13, 2, [4])]),
        (16, [(7, 3, [3, 4]), (11, 2, [4]), (13, 2, [3, 4])]),
        (17, [(7, 3, [3, 4]), (11, 2, [4]), (13, 2, [3, 4]), (17, 2, [3, 4])]),
        (18, [(7, 3, [3, 4]), (13, 2, [3, 4]), (17, 2, [3, 4])]),
    ]
    for K, items in grid_cfgs:
        N = K + 1
        for q, e, ds in items:
            Q = q ** e
            for d in ds:
                if e == 2:
                    m1 = check_concrete_grid_lift_sat(K, list(range(1, K + 1)), Q, d, exclude_diagonals=True)
                    assert m1["status"] == "UNSAT"
                    tot = (q - 1) // 2 - 1
                    t_sum = m1["time_s"]
                    for m in range(2, (q - 1) // 2 + 1):
                        base = [x for x in range(1, K + 1) if x != q] + [q * m]
                        r = check_concrete_grid_lift_sat(K, base, Q, d, exclude_diagonals=False)
                        assert r["status"] == "UNSAT"
                        t_sum += r["time_s"]
                    print(f"  k={N:2d} {q}^2={Q:3d} d={d} (M={d*Q:4d}): m=1(nd)=UNSAT, m>=2={tot}/{tot} UNSAT ({t_sum:.2f}s)", flush=True)
                elif q == 7 and e == 3:
                    core = [x for x in range(1, K + 1) if x % 7 != 0]
                    if K < 14:
                        r1 = check_concrete_grid_lift_sat(K, list(range(1, K + 1)), 343, d, exclude_diagonals=True)
                        assert r1["status"] == "UNSAT"
                        print(f"  k={N:2d} 7^3=343 d={d} (M={d*343:4d}): std(nd)=UNSAT ({r1['time_s']:.2f}s)", flush=True)
                    else:
                        pairs = [(1, 2)] if K == 14 else ([(1, 2), (1, 4), (1, 6)] if K == 15 else [(1, 2), (1, 4), (2, 24)])
                        t_sum = 0.0
                        for m1, m2 in pairs:
                            r = check_concrete_grid_lift_sat(K, core + [7 * m1, 7 * m2], 343, d, exclude_diagonals=((m1, m2) == (1, 2)))
                            assert r["status"] == "UNSAT"
                            t_sum += r["time_s"]
                        print(f"  k={N:2d} 7^3=343 d={d} (M={d*343:4d}): {len(pairs)}/{len(pairs)} pairs UNSAT ({t_sum:.2f}s)", flush=True)
                elif q == 5 and e == 3:
                    core = [x for x in range(1, K + 1) if x % 5 != 0]
                    if K == 11:
                        t_sum = 0.0
                        for m1, m2 in [(1, 2), (1, 4), (2, 12)]:
                            r = check_concrete_grid_lift_sat(K, core + [5 * m1, 5 * m2], 125, d, exclude_diagonals=((m1, m2) == (1, 2)))
                            assert r["status"] == "UNSAT"
                            t_sum += r["time_s"]
                        print(f"  k=12 5^3=125 d={d} (M={d*125:4d}): 3/3 pairs UNSAT ({t_sum:.2f}s)", flush=True)
                    else:
                        r1 = check_concrete_grid_lift_sat(K, list(range(1, K + 1)), 125, d, exclude_diagonals=True)
                        assert r1["status"] == "UNSAT"
                        print(f"  k={N:2d} 5^3=125 d={d} (M={d*125:4d}): std(nd)=UNSAT ({r1['time_s']:.2f}s)", flush=True)


def run_k12_19_prime_lists() -> None:
    print("=== k = 12..19 Shortened Floor Prime Lists & p^{8.5..10.0} Cost Reductions (S6 baseLcm) ===")
    all_p = primes_up_to(2000)
    s6_data = [
        (12, 27720, 177.4459, 173.7268, [
            ("p>12", [p for p in all_p if p > 12]),
            ("B47", [p for p in all_p if p >= 47 and p not in (53, 59, 61, 73)]),
        ]),
        (13, 360360, 222.9366, 214.5499, [
            ("p>13", [p for p in all_p if p > 13]),
            ("B167", [p for p in all_p if p >= 167 and p != 173]),
        ]),
        (14, 360360, 274.5328, 265.3835, [
            ("p>14", [p for p in all_p if p > 14]),
            ("B191", [p for p in all_p if p >= 191]),
        ]),
        (15, 360360, 333.0665, 314.3662, [
            ("p>15", [p for p in all_p if p > 15]),
            ("B211", [p for p in all_p if p >= 211]),
        ]),
        (16, 720720, 386.2714, 375.3193, [
            ("p>16", [p for p in all_p if p > 16]),
            ("p>=181", [p for p in all_p if p >= 181]),
        ]),
        (17, 12252240, 447.9002, 443.6721, [
            ("p>17", [p for p in all_p if p > 17]),
            ("p>=257", [p for p in all_p if p >= 257]),
        ]),
        (18, 12252240, 524.6737, 516.6089, [
            ("p>18", [p for p in all_p if p > 18]),
            ("p>=257", [p for p in all_p if p >= 257]),
        ]),
        (19, 232792560, 610.9581, 597.3011, [
            ("p>19", [p for p in all_p if p > 19]),
            ("p>=211", [p for p in all_p if p >= 211]),
        ]),
    ]

    def get_bundles(k: int) -> List[Tuple[str, List[int], int]]:
        if k == 12:
            return [
                ("no7 [121]", [121], 11),
                ("q2_7c [343,121]", [343, 121], 539),
                ("5c_7c [125,343,121]", [125, 343, 121], 13475),
            ]
        elif k <= 16:
            return [
                ("no7 [121,169]", [121, 169], 143),
                ("q2_7c [343,121,169]", [343, 121, 169], 7007),
                ("5c_7c [125,343,121,169]", [125, 343, 121, 169], 175175),
            ]
        elif k <= 18:
            return [
                ("no7 [121..289]", [121, 169, 289], 2431),
                ("q2_7c [343,121..289]", [343, 121, 169, 289], 119119),
                ("5c_7c [125,343,121..289]", [125, 343, 121, 169, 289], 2977975),
            ]
        else:
            return [
                ("no7 [121..361]", [121, 169, 289, 361], 46189),
                ("q2_7c [343,121..361]", [343, 121, 169, 289, 361], 2263261),
                ("5c_7c [125,343,121..361]", [125, 343, 121, 169, 289, 361], 56581525),
            ]

    alphas = [8.5, 9.0, 9.5, 10.0]
    for k, blcm, tp, tg, pools in s6_data:
        L = 1
        for j in range(2, k + 1):
            L = math.lcm(L, j)
        assert L == blcm
        ln_b = math.log(blcm)
        print(f"\n--- k = {k} (n = {k - 1}, baseLcm = {blcm:,}, ln = {ln_b:.4f}) ---")
        for tname, target in [("G", tg), ("P", tp)]:
            for pname, pool in pools:
                base_ps: List[int] = []
                s = ln_b
                for p in pool:
                    base_ps.append(p)
                    s += math.log(p)
                    if s >= target:
                        break
                bcost = {a: sum(p ** a for p in base_ps) for a in alphas}
                print(f"  Track {tname} {pname:6s} (>={target:.4f}): base={len(base_ps):3d}p p_max={base_ps[-1]:3d}")
                for blab, mods, fac in get_bundles(k):
                    L2 = blcm
                    for m in mods:
                        L2 = math.lcm(L2, m)
                    assert L2 == fac * blcm
                    ps: List[int] = []
                    sc = ln_b + math.log(fac)
                    for p in pool:
                        ps.append(p)
                        sc += math.log(p)
                        if sc >= target:
                            break
                    dropped = [p for p in base_ps if p not in ps]
                    reds = [f"a={a:g}:{100.0 * (1.0 - sum(p ** a for p in ps) / bcost[a]):5.2f}%" for a in alphas]
                    print(
                        f"    {blab:26s} (+{math.log(fac):5.2f}): {len(ps):3d}p p_max={ps[-1]:3d} "
                        f"drop={str(dropped):20s} | " + " ".join(reds)
                    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Prime-power divisibility gate SAT & obstruction suite (k=12..21)")
    parser.add_argument("--validate", action="store_true", help="Validate CDCL SAT against ANALYTIC_tight_lift_sat.md")
    parser.add_argument("--tight-interval", action="store_true", help="Run k=20,21 asymptotic interval_model SAT sweep")
    parser.add_argument("--skip-k21-d7-m1", action="store_true", help="Skip K=20 d=7 m=1 (~80s, already in --validate)")
    parser.add_argument("--tight-grid", action="store_true", help="Run k=20,21 concrete finite-modulus grid SAT sweep")
    parser.add_argument("--nontight", action="store_true", help="Run k=20,21 non-tight mc_h, minE, and witness verification")
    parser.add_argument("--prime-lists", action="store_true", help="Run k=20,21 shortened floor prime-list & cost accounting")
    parser.add_argument("--k12-19-nontight", action="store_true", help="Run k=12..19 MILP mc_h, minE, and obstruction witnesses")
    parser.add_argument("--k12-19-tight", action="store_true", help="Run k=12..19 tight-family interval_model & concrete grid SAT")
    parser.add_argument("--k12-19-prime-lists", action="store_true", help="Run k=12..19 shortened floor prime-list & cost accounting")
    parser.add_argument("--k12-19", action="store_true", help="Run all k=12..19 checks")
    parser.add_argument("--all", action="store_true", help="Run all k=12..21 checks")
    args = parser.parse_args()
    if not any([
        args.validate, args.tight_interval, args.tight_grid, args.nontight, args.prime_lists,
        args.k12_19_nontight, args.k12_19_tight, args.k12_19_prime_lists, args.k12_19, args.all,
    ]):
        parser.print_help()
        return
    if args.validate or args.all:
        run_validation()
    if args.tight_interval or args.all:
        run_tight_interval_sweep(include_k21_d7=True, skip_k21_d7_m1=args.skip_k21_d7_m1 or args.all)
    if args.tight_grid or args.all:
        run_tight_grid_sweep()
    if args.nontight or args.all:
        run_nontight_analysis()
    if args.prime_lists or args.all:
        run_prime_list_analysis()
    if args.k12_19_nontight or args.k12_19 or args.all:
        run_k12_19_nontight()
    if args.k12_19_tight or args.k12_19 or args.all:
        run_k12_19_tight()
    if args.k12_19_prime_lists or args.k12_19 or args.all:
        run_k12_19_prime_lists()


if __name__ == "__main__":
    main()
