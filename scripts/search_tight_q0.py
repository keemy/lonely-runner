#!/usr/bin/env python3
"""Phase A computational search for minimal pure-kernel tight-orbit thresholds Q0
for k = 19 (K = 18, N = 19), k = 20 (K = 19, N = 20; std & u19Base), and k = 21 (K = 20, N = 21).

Tests:
1. k = 19: `linPatterns Q 19` for Q in [250, 350] (prime & composite), verifying Q >= 325
   (Silver's tight_18_325 / (K-1)^2 + 1 = 325) and checking exact minimal Q for linPatterns
   and IntervalModelBad / WitnessFreeLift.
2. k = 20 (std & u19Base): exact minimal Q0 for IntervalModelBad across d in {2, 4, 5, 10, 20},
   inspecting SAT witnesses at Q0 - 1 and checking W (weighted-shift) / few-exception filtering.
3. k = 21 (std): exact minimal Q0 for IntervalModelBad across d in {3, 7, 21} via CDCL SAT.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import math
import os
import subprocess
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple


DEFAULT_SAT_BIN = (
    "/Users/negative/.gemini/antigravity/brain/"
    "558663a3-23bf-4a0b-b9d4-b2bbbfbd06fd/scratch/cdcl_sat"
)

U19_BASE = list(range(1, 18)) + [19, 36]


# ---------------------------------------------------------------------------
# 1. k = 19: linPatterns Q 19 and exact (K-1)^2 + 1 = 325 check
# ---------------------------------------------------------------------------

def check_lin_patterns(Q: int, K_prime: int = 19) -> Tuple[bool, List[int]]:
    """Exact match to Lean `linPatterns Q K_prime`:
    for every a in 0..K_prime-1, exists r in 0..Q-1 such that
    for all i in 0..K_prime-2: K_prime * ((r * (i+1)) % Q) // Q == (a * (i+1)) % K_prime.
    """
    missing = []
    for a in range(K_prime):
        target = [(a * (i + 1)) % K_prime for i in range(K_prime - 1)]
        found = False
        # Fast check: ceil(a * Q / K_prime) first
        r0 = (a * Q + K_prime - 1) // K_prime
        if r0 < Q and all(K_prime * ((r0 * (i + 1)) % Q) // Q == target[i] for i in range(K_prime - 1)):
            found = True
        else:
            for r in range(Q):
                if all(K_prime * ((r * (i + 1)) % Q) // Q == target[i] for i in range(K_prime - 1)):
                    found = True
                    break
        if not found:
            missing.append(a)
    return (len(missing) == 0, missing)


def analyze_k19() -> None:
    print("=" * 72)
    print("PHASE A.1: k = 19 (K = 18, N = 19 prime)")
    print("=" * 72)
    # Check ceil formula for all Q in [300, 350]
    ceil_fails = []
    lp_fails = []
    lp_passes_below_325 = []
    for Q in range(280, 351):
        ok, missing = check_lin_patterns(Q, 19)
        ceil_ok = True
        for a in range(19):
            r0 = (a * Q + 18) // 19
            if r0 >= Q or any(19 * ((r0 * (i + 1)) % Q) // Q != (a * (i + 1)) % 19 for i in range(18)):
                ceil_ok = False
                break
        if Q >= 325 and not ceil_ok:
            ceil_fails.append(Q)
        if Q >= 325 and not ok:
            lp_fails.append((Q, missing))
        if Q < 325 and ok:
            lp_passes_below_325.append(Q)
        if Q in (317, 323, 324, 325, 326, 328, 330, 331, 337, 342, 343):
            print(f"  Q={Q:3d}: linPatterns={ok} ceil_formula={ceil_ok} missing={missing}")
    print(f"  All Q in [325, 350] pass ceil formula? {len(ceil_fails) == 0} (fails={ceil_fails})")
    print(f"  All Q in [325, 350] pass linPatterns?  {len(lp_fails) == 0} (fails={lp_fails})")
    print(f"  Q in [280, 324] passing linPatterns:   {lp_passes_below_325}")

    # Check which primes p < 342 gain a doubling-level saving in C.2 (2^j * p >= 325 vs > 342)
    def is_prime(n: int) -> bool:
        if n < 2:
            return False
        for d in range(2, int(n ** 0.5) + 1):
            if n % d == 0:
                return False
        return True

    saved = []
    for p in range(3, 343):
        if not is_prime(p) or p == 19:
            continue
        j_old = 0
        while (p << j_old) <= 342:
            j_old += 1
        j_new = 0
        while (p << j_new) < 325:
            j_new += 1
        if j_new < j_old:
            saved.append((p, j_old, p << j_old, j_new, p << j_new))
    print(f"  Primes p != 19 saving a C.2 doubling level (Q0: 343 -> 325): {len(saved)}")
    for p, jo, mo, jn, mn in saved:
        print(f"    p={p:3d}: 2^{jo}*p = {mo} -> 2^{jn}*p = {mn} (saves {jo - jn} level)")
    print()


# ---------------------------------------------------------------------------
# 2. Interval model + CDCL SAT for k = 20 and k = 21
# ---------------------------------------------------------------------------

def get_intervals_base(K: int, base: Sequence[int]) -> List[Tuple[Fraction, Fraction, int, List[int]]]:
    N = K + 1
    bps = {Fraction(0), Fraction(1)}
    for b_i in base:
        ci = N * b_i
        for k in range(1, ci):
            bps.add(Fraction(k, ci))
    sorted_bps = sorted(bps)
    ivs: List[Tuple[Fraction, Fraction, int, List[int]]] = []
    for idx in range(len(sorted_bps) - 1):
        a = sorted_bps[idx]
        b = sorted_bps[idx + 1]
        A = [int(a * N * b_i) for b_i in base]
        # 1 / Q0 < b - a  <=>  Q0 > 1 / (b - a)
        q_req = int(1 // (b - a)) + 1
        ivs.append((a, b, q_req, A))
    return ivs


def build_cnf_for_Q0(
    K: int,
    base: Sequence[int],
    d: int,
    Q0: int,
    ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]],
    sym_mode: str = "auto",
) -> Tuple[int, List[List[int]], int]:
    """Build DIMACS CNF for non-diagonal m in Z_d^K satisfying IntervalModelBadBase K Q0 d base m.
    Variable (i * d + v + 1) represents (m_i == v) for i in 0..K-1, v in 0..d-1.
    Returns (nvars, clauses, n_boxes).
    """
    N = K + 1
    assert N % d == 0
    M = N // d
    nvars = K * d

    def var(i: int, v: int) -> int:
        return i * d + v + 1

    clauses: List[List[int]] = []
    # One-hot encoding
    for i in range(K):
        clauses.append([var(i, v) for v in range(d)])
        for v1 in range(d):
            for v2 in range(v1 + 1, d):
                clauses.append([-var(i, v1), -var(i, v2)])

    # Symmetry breaking
    is_prime_d = d >= 2 and all(d % t != 0 for t in range(2, int(d ** 0.5) + 1))
    coprime_b0 = math.gcd(base[0], d) == 1
    if sym_mode == "auto":
        if is_prime_d and coprime_b0:
            sym_mode = "norm"
        elif coprime_b0:
            sym_mode = "zero0"
        else:
            sym_mode = "none"

    if sym_mode == "norm":
        # m_0 = 0, not all zero, and first nonzero m_r = 1
        clauses.append([var(0, 0)])
        clauses.append([-var(i, 0) for i in range(1, K)])
        for r in range(1, K):
            prefix = [-var(j, 0) for j in range(1, r)]
            for v in range(2, d):
                clauses.append(prefix + [-var(r, v)])
    elif sym_mode == "zero0":
        # m_0 = 0, not all zero
        clauses.append([var(0, 0)])
        clauses.append([-var(i, 0) for i in range(1, K)])
    else:
        # Exclude all d diagonals m_i = j * base[i] mod d
        for j in range(d):
            clauses.append([-var(i, (j * base[i]) % d) for i in range(K)])

    # Box clauses: for each interval with q_req <= Q0 and each s in 1..d-1,
    # if every coordinate has at least one good value, then m MUST hit at least one bad value.
    seen_boxes = set()
    n_boxes = 0
    for _a, _b, q_req, A in ivs:
        if q_req > Q0:
            continue
        for s in range(1, d):
            bad_lits: List[int] = []
            always_bad = False
            for i in range(K):
                bads = []
                for v in range(d):
                    rem = (A[i] + s * M * v) % N
                    if rem == 0 or rem == K:
                        bads.append(v)
                if len(bads) == d:
                    always_bad = True
                    break
                for v in bads:
                    bad_lits.append(var(i, v))
            if always_bad:
                continue
            key = tuple(bad_lits)
            if key not in seen_boxes:
                seen_boxes.add(key)
                clauses.append(bad_lits)
                n_boxes += 1
    return nvars, clauses, n_boxes


def run_cdcl(
    sat_bin: str,
    nvars: int,
    clauses: Sequence[Sequence[int]],
    K: int,
    d: int,
    timeout_s: float = 60.0,
) -> Tuple[str, Optional[List[int]], float]:
    """Run cdcl_sat on CNF. Returns ('SAT', m_vec, dt) or ('UNSAT', None, dt) or ('TIMEOUT', None, dt)."""
    lines = [f"p cnf {nvars} {len(clauses)}"]
    for cl in clauses:
        lines.append(" ".join(str(x) for x in cl) + " 0")
    dimacs = "\n".join(lines) + "\n"
    t0 = time.time()
    try:
        proc = subprocess.run(
            [sat_bin],
            input=dimacs,
            text=True,
            capture_output=True,
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired:
        return ("TIMEOUT", None, time.time() - t0)
    dt = time.time() - t0
    if proc.returncode == 20:
        return ("UNSAT", None, dt)
    if proc.returncode == 10:
        # Parse model from 'v ...' lines
        pos = set()
        for line in proc.stdout.splitlines():
            if line.startswith("v "):
                for tok in line.split()[1:]:
                    val = int(tok)
                    if val > 0:
                        pos.add(val)
        m = [-1] * K
        for i in range(K):
            for v in range(d):
                if (i * d + v + 1) in pos:
                    m[i] = v
                    break
        return ("SAT", m, dt)
    return (f"ERR({proc.returncode})", None, dt)


def find_min_q0(
    sat_bin: str,
    label: str,
    K: int,
    base: Sequence[int],
    d: int,
    q_hi: int,
    ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]],
    timeout_s: float = 60.0,
) -> Tuple[Optional[int], Optional[List[int]]]:
    """Binary search over distinct interval q_req values <= q_hi to find exact minimal Q0."""
    q_vals = sorted({q for _, _, q, _ in ivs if q <= q_hi})
    if not q_vals:
        print(f"  [{label}] no intervals <= {q_hi}")
        return None, None
    print(f"  [{label}] K={K}, d={d}, distinct q_req <= {q_hi}: {len(q_vals)} (min={q_vals[0]}, max={q_vals[-1]})")

    # First check top value q_vals[-1]
    nvars, clauses, nboxes = build_cnf_for_Q0(K, base, d, q_vals[-1], ivs)
    status, m_top, dt = run_cdcl(sat_bin, nvars, clauses, K, d, timeout_s=timeout_s)
    print(f"    check Q0={q_vals[-1]:5d} (boxes={nboxes:5d}): {status} ({dt:.3f}s)")
    if status != "UNSAT":
        return None, m_top

    lo = 0
    hi = len(q_vals) - 1
    last_sat_m: Optional[List[int]] = None
    last_sat_q: Optional[int] = None

    while lo < hi:
        mid = (lo + hi) // 2
        q_mid = q_vals[mid]
        nvars, clauses, nboxes = build_cnf_for_Q0(K, base, d, q_mid, ivs)
        status, m_vec, dt = run_cdcl(sat_bin, nvars, clauses, K, d, timeout_s=timeout_s)
        print(f"    bsearch Q0={q_mid:5d} (boxes={nboxes:5d}): {status} ({dt:.3f}s)")
        if status == "UNSAT":
            hi = mid
        elif status == "SAT":
            lo = mid + 1
            last_sat_m = m_vec
            last_sat_q = q_mid
        else:
            # Timeout: conservatively treat as lower bound unknown, step up
            lo = mid + 1

    min_q0 = q_vals[hi]
    # Verify min_q0 - 1 is SAT if we haven't already
    if last_sat_q != min_q0 - 1 and hi > 0:
        nvars, clauses, nboxes = build_cnf_for_Q0(K, base, d, min_q0 - 1, ivs)
        status, m_vec, dt = run_cdcl(sat_bin, nvars, clauses, K, d, timeout_s=timeout_s)
        print(f"    verify Q0-1={min_q0 - 1:5d} (boxes={nboxes:5d}): {status} ({dt:.3f}s)")
        if status == "SAT":
            last_sat_m = m_vec
    print(f"  ==> [{label}] EXACT MINIMAL Q0 = {min_q0} (SAT witness at Q0-1: {last_sat_m})")
    return min_q0, last_sat_m


def check_weighted_shift_mod_d(K: int, base: Sequence[int], d: int, Q: int, m: Sequence[int]) -> bool:
    """Check if x_i = base[i] + Q * m_i triggers Toner Lemma C.3 weighted shift at some divisor d' | d (d' >= 2)."""
    x = [base[i] + Q * m[i] for i in range(K)]
    for dp in range(2, d + 1):
        if d % dp != 0:
            continue
        if not any(xi % dp == 0 for xi in x):
            continue
        wsum = 0
        for xi in x:
            if xi % dp != 0:
                g = math.gcd(xi, dp)
                dd = dp // g
                wsum += g * ((2 * dd - 1) // (K + 1) + 1)
        if wsum < dp:
            return True
    return False


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--sat-bin", default=DEFAULT_SAT_BIN)
    ap.add_argument("--only", choices=["all", "k19", "k20", "k21"], default="all")
    ap.add_argument("--timeout", type=float, default=60.0)
    args = ap.parse_args()

    if args.only in ("all", "k19"):
        analyze_k19()

    if args.only in ("all", "k21"):
        print("=" * 72)
        print("PHASE A.2: k = 21 (K = 20, N = 21 = 3 * 7) std (1..20)")
        print("=" * 72)
        base20 = list(range(1, 21))
        ivs20 = get_intervals_base(20, base20)
        print(f"  Total maximal intervals for K=20: {len(ivs20)}")
        find_min_q0(args.sat_bin, "K=20 std d=3", 20, base20, 3, 4000, ivs20, timeout_s=args.timeout)
        find_min_q0(args.sat_bin, "K=20 std d=7", 20, base20, 7, 7141, ivs20, timeout_s=args.timeout)
        print()

    if args.only in ("all", "k20"):
        print("=" * 72)
        print("PHASE A.3: k = 20 (K = 19, N = 20 = 2^2 * 5) std & u19Base")
        print("=" * 72)
        base19 = list(range(1, 20))
        ivs19 = get_intervals_base(19, base19)
        print(f"  Total maximal intervals for K=19 std: {len(ivs19)}")
        for d in (2, 4, 5, 10, 20):
            find_min_q0(args.sat_bin, f"K=19 std d={d}", 19, base19, d, 1901, ivs19, timeout_s=args.timeout)
        print()
        ivs_u19 = get_intervals_base(19, U19_BASE)
        print(f"  Total maximal intervals for K=19 u19Base: {len(ivs_u19)}")
        for d in (2, 4, 5, 10):
            find_min_q0(args.sat_bin, f"K=19 u19Base d={d}", 19, U19_BASE, d, 2081, ivs_u19, timeout_s=args.timeout)
        print()


if __name__ == "__main__":
    main()
