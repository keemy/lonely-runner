#!/usr/bin/env python3
"""
Phase A falsification-first probe for:
  (a) L3 p-adic one-zero rigidity / Hensel mod-p^2 valuation geometry /
      effective Trakulthongchai reciprocal-AP spectrum rigidity;
  (b) Sharper W / C.2-style low-valuation family lemmas for k=20,21 floor primes
      (p in [47..199], 2-adic / 3-adic / 5-adic / 7-adic / mixed-radix survivors).

All experiments run against real lr-solver outputs and exact rational arithmetic.
"""

from __future__ import annotations

import fractions
import json
import math
import os
import random
import subprocess
import sys
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

SOLVER = Path("/Users/negative/workspace/lonely-runner/tools/solver/target/release/lr-solver")
REPO = Path(__file__).resolve().parent.parent
FLOOR_DIR = REPO / "ideas" / "floor"


def dist_to_int_frac(num: int, den: int) -> fractions.Fraction:
    r = num % den
    if 2 * r > den:
        r = den - r
    return fractions.Fraction(r, den)


def exact_ml(speeds: Sequence[int]) -> Tuple[fractions.Fraction, fractions.Fraction]:
    """
    Exact maximum loneliness ML(v) = max_{t in [0, 1)} min_i ||t * v_i||
    for a vector of positive integers speeds, via exact rational breakpoints.
    Only used for small/moderate speed vectors (sum(speeds) <= ~2000).
    For larger speeds, use exact_has_witness_at_gap().
    """
    vs = sorted(set(abs(x) for x in speeds if x != 0))
    if not vs:
        return fractions.Fraction(1, 2), fractions.Fraction(0, 1)
    # Candidate maxima of min_i ||t v_i|| occur where two slopes meet:
    # t * (v_i + v_j) in Z or t * (v_i - v_j) in Z, or t * 2 v_i in Z.
    # For speed, collect all fractions k / (v_i +- v_j) is O(n^2 V), fine when V <= 40.
    best_val = fractions.Fraction(0, 1)
    best_t = fractions.Fraction(0, 1)
    dens = set()
    for i, a in enumerate(vs):
        dens.add(2 * a)
        for j in range(i + 1, len(vs)):
            b = vs[j]
            dens.add(a + b)
            dens.add(b - a)
    checked = set()
    for d in sorted(dens):
        for num in range(1, d):
            if math.gcd(num, d) != 1:
                continue
            if (num, d) in checked:
                continue
            checked.add((num, d))
            cur = min(dist_to_int_frac(num * v, d) for v in vs)
            if cur > best_val:
                best_val = cur
                best_t = fractions.Fraction(num, d)
    return best_val, best_t


def exact_lonely_intervals(speeds: Sequence[int], K: int) -> List[Tuple[fractions.Fraction, fractions.Fraction]]:
    """
    Exact closed intervals in [0, 1] where min_i ||t * v_i|| >= 1/K.
    Computed via exact bad-interval union on [0, 1].
    """
    bad: List[Tuple[fractions.Fraction, fractions.Fraction]] = []
    for v in speeds:
        if v <= 0:
            continue
        # ||t * v|| < 1/K  <=>  t in ((m - 1/K)/v, (m + 1/K)/v) for m = 0..v
        for m in range(v + 1):
            lo = fractions.Fraction(m * K - 1, v * K)
            hi = fractions.Fraction(m * K + 1, v * K)
            if hi <= 0 or lo >= 1:
                continue
            bad.append((max(fractions.Fraction(0, 1), lo), min(fractions.Fraction(1, 1), hi)))
    if not bad:
        return [(fractions.Fraction(0, 1), fractions.Fraction(1, 1))]
    bad.sort()
    merged: List[Tuple[fractions.Fraction, fractions.Fraction]] = []
    cur_lo, cur_hi = bad[0]
    for lo, hi in bad[1:]:
        if lo < cur_hi:
            if hi > cur_hi:
                cur_hi = hi
        else:
            merged.append((cur_lo, cur_hi))
            cur_lo, cur_hi = lo, hi
    merged.append((cur_lo, cur_hi))

    good: List[Tuple[fractions.Fraction, fractions.Fraction]] = []
    prev = fractions.Fraction(0, 1)
    for lo, hi in merged:
        # 0 and 1 are always strictly inside (-1/(vK), 1/(vK)) mod 1 for every v > 0,
        # so lo == 0 when prev == 0 is NOT a lonely point.
        if lo > prev or (lo == prev and prev > 0):
            good.append((prev, lo))
        prev = max(prev, hi)
    if prev < 1:
        good.append((prev, fractions.Fraction(1, 1)))
    return good


def min_height_unit_scaling(vec: Sequence[int], p: int) -> Tuple[int, int, List[int]]:
    """Return (min_max_abs, best_s, signed_scaled_vec) over s in 1..p-1."""
    best_h = p
    best_s = 1
    best_v: List[int] = []
    half = p // 2
    for s in range(1, p):
        h = 0
        sv = []
        for x in vec:
            r = (s * x) % p
            if r > half:
                r -= p
            sv.append(r)
            ar = abs(r)
            if ar > h:
                h = ar
                if h >= best_h:
                    break
        if h < best_h:
            best_h = h
            best_s = s
            best_v = sv
    return best_h, best_s, best_v


def toner_S_d(vec: Sequence[int], d: int, K: int) -> Tuple[int, int, List[int]]:
    """
    Compute Toner's Lemma C.3 weighted shift sum S_d = sum_{i in E_d} g_i * ceil(2d / (K g_i))
    = sum_{i in E_d} g_i * ((2*(d//g_i) + K - 1) // K).
    Returns (S_d, |E_d|, sorted g_i for i in E_d).
    """
    gs = []
    total = 0
    for v in vec:
        g = math.gcd(v, d)
        if g < d:
            q = d // g
            cost = g * ((2 * q + K - 1) // K)
            total += cost
            gs.append(g)
    gs.sort()
    return total, len(gs), gs


def vp(x: int, q: int) -> int:
    if x == 0:
        return 999
    c = 0
    while x % q == 0:
        x //= q
        c += 1
    return c


def run_solver_dump(
    n: int,
    p: int,
    steps: str,
    max_survivors: int = 200,
    cap_s: int = 12,
    threads: int = 8,
    orderly: int = 4,
    wshift: int = 1,
) -> Tuple[str, List[List[int]], str]:
    """Run lr-solver with LR_DUMP_SURV and external timeout."""
    with tempfile.NamedTemporaryFile(prefix="lr_surv_", suffix=".txt", delete=False) as tf:
        dump_path = tf.name
    env = os.environ.copy()
    env.update(
        {
            "LR_DUMP_SURV": dump_path,
            "LR_ORDERLY": str(orderly),
            "LR_ORDERLY_LEAF": "1" if orderly > 0 else "0",
            "LR_WSHIFT": str(wshift),
            "LR_DOM3": "1",
            "LR_GPU": "0",
        }
    )
    cmd = [
        str(SOLVER),
        "solve",
        str(n),
        str(p),
        steps,
        "--threads",
        str(threads),
        "--max-survivors",
        str(max_survivors),
    ]
    timed_out = False
    try:
        proc = subprocess.run(
            cmd, env=env, capture_output=True, text=True, timeout=cap_s
        )
        out = proc.stdout + "\n" + proc.stderr
    except subprocess.TimeoutExpired as e:
        timed_out = True
        out = (e.stdout.decode() if isinstance(e.stdout, bytes) else (e.stdout or "")) + "\nTIMEOUT"
    surv: List[List[int]] = []
    try:
        with open(dump_path, "r") as f:
            for line in f:
                parts = line.strip().split()
                if len(parts) >= 4:
                    vec = [int(x) for x in parts[3].split(",")]
                    surv.append(vec)
    finally:
        if os.path.exists(dump_path):
            os.remove(dump_path)
    status = "TIMEOUT" if timed_out else "DONE"
    return status, surv, out


# ============================================================================
# TEST A1: L3 p-adic one-zero rigidity (shifted mod p AND Hensel mod p^2)
# ============================================================================
def test_a1_hensel_one_zero() -> None:
    print("=" * 78)
    print("TEST A1: L3 p-adic one-zero rigidity (Hensel mod p^2 & shifted mod p)")
    print("=" * 78)

    # A1a: Shifted mod p with DISTINCT residues a_1..a_{n-1} mod p.
    # For fixed t_0 with ||t_0 * p * w|| >= 1/K, runner n is lonely on all t_0 + j/p.
    # Can n-1 distinct residues a_i mod p with real shifts alpha_i cover ALL j in Z_p?
    print("\n[A1a] Distinct residues mod p with real shifts alpha_i covering Z_p:")
    for K in [18, 20, 21]:
        n = K - 1
        p = 211 if K >= 20 else 199
        # Greedy/constructive: pick a_i = 1..n-1 (distinct mod p!), and choose alpha_i
        # to cover consecutive intervals of Z_p? Wait: a_i * j mod p permutes Z_p,
        # so greedy over shifts alpha_i = -c_i / p (which puts j = c_i * a_i^{-1} at 0)
        # covers ceil(2p/K) - 1 or floor(2p/K) residues per runner.
        # Even simpler: pick a_i = 1, 2, ..., n-1? Actually, if a_i = 1..n-1,
        # for each i choose alpha_i to maximize newly covered j in Z_p.
        # Even more direct: take a_i = 1..n-1 and check greedy shift selection.
        uncovered = set(range(p))
        half_w = (p - 1) // K  # ||r/p|| < 1/K <=> r in [-half_w, half_w] mod p (strict < p/K)
        # Check exact condition: r * K < p
        assert half_w * K < p and (half_w + 1) * K >= p
        shifts = []
        for a in range(1, n):
            # Test s in 0..p-1 representing alpha = s/p (covers j where ||(a*j + s)/p|| < 1/K)
            best_s = 0
            best_cov: set[int] = set()
            inv_a = pow(a, -1, p)
            for s in range(p):
                # (a*j + s) % p in [-half_w, half_w] => j = (r - s) * inv_a mod p
                cov = set()
                for r in range(-half_w, half_w + 1):
                    j = ((r - s) * inv_a) % p
                    if j in uncovered:
                        cov.add(j)
                if len(cov) > len(best_cov):
                    best_cov = cov
                    best_s = s
            shifts.append(best_s)
            uncovered -= best_cov
            if not uncovered:
                break
        print(
            f"  K={K} (n={n}, p={p}): distinct a_i=1..{len(shifts)} (of {n-1} available), "
            f"uncovered={len(uncovered)}/{p} (bad_width={2*half_w+1}, capacity={(n-1)*(2*half_w+1)}/{p})"
        )

    # A1b: Hensel mod p^2 rigidity!
    # v_i = a_i + p*b_i (i=1..n-1, p \nmid a_i), v_n = p*w (p \nmid w).
    # Grid t = (j*p + s) / p^2 = j/p + s/p^2.
    # Runner n is lonely iff ||s*w / p|| >= 1/K (let S_good be those s in Z_p).
    # For v_i, ||t * v_i|| = ||(j*a_i + s*b_i)/p + s*a_i / p^2||.
    # Question: Can (v_1, ..., v_{n-1}) with DISTINCT a_i mod p (or general p \nmid a_i)
    # cover ALL (s, j) in S_good x Z_p?
    print("\n[A1b] Hensel mod p^2 one-zero test: v_i = a_i + p*b_i (i<n), v_n = p:")
    # Test 1: Take a real level-1 cover of (n-1) runners mod p at threshold 1/K (if one exists)
    # or take a_1..a_{n-1} with b_i = 0 vs b_i tuned.
    # Wait: if a_1..a_{n-1} covers Z_p^* at threshold 1/K, AND a_1 = 1 (so a_1/p < 1/K),
    # then for b_i = 0:
    #   j = 0: ||s * 1 / p^2|| = s/p^2 < 1/p < 1/K for ALL s! (Covered by v_1 = 1!)
    #   j != 0: ||(j*a_i)/p + s*a_i/p^2||. Wait: if j*a_i mod p is strictly inside (-p/K, p/K),
    #   then adding s*a_i/p^2 (which is in [0, a_i/p)) could push it out ONLY if it's near the edge!
    # Let's check DIRECTLY on real (n-1)-runner covers or small-p / medium-p examples!
    for K, p in [(10, 29), (12, 37), (14, 43), (18, 41), (20, 43), (20, 61), (21, 47)]:
        n = K - 1
        # First check if a_i = 1..n-1 (tight-like) with b_i = 0 covers S_good x Z_p:
        p2 = p * p
        # S_good = {s in 0..p-1 : min(s, p-s) * K >= p}
        s_good = [s for s in range(p) if min(s, p - s) * K >= p]
        # Construct a_1..a_{n-1} = 1..n-1 (valid when n-1 < p)
        if n - 1 < p:
            vs_plain = list(range(1, n))
            uncov_plain = 0
            for s in s_good:
                for j in range(p):
                    t_num = j * p + s
                    covered = False
                    for v in vs_plain:
                        r = (t_num * v) % p2
                        if r > p2 // 2:
                            r = p2 - r
                        if r * K < p2:
                            covered = True
                            break
                    if not covered:
                        uncov_plain += 1
            # Now try greedy mod-p^2 lift: pick v_i = a_i + p*b_i?
            # Even better: check if ANY b_i=0 vector (say a_i = 1..n-1) fails only at
            # a few (s, j), OR if we use a real level-1 cover of n-1 runners at threshold 1/K!
            # Wait: for p <= 2*(n-1)+1, {1..n-1} covers EVERY j != 0 at threshold 1/K
            # because {1..n-1} hits all folded classes mod p!
            print(
                f"  K={K:2d} (n={n:2d}) p={p:3d}: |S_good|={len(s_good)}/{p}, "
                f"v=(1..{n-1}, {p}) uncovered on S_good x Z_p = {uncov_plain}/{len(s_good)*p}"
            )

    # Now check a_i = 1..n-1 when p > 2*(n-1)+1 vs ACTUAL real vectors v = (v_1..v_{n-1}, p*w)
    # Wait: for K=20 (n=19), p=37: n-1 = 18 = (p-1)/2!
    # So {1..18} hits EVERY folded class mod 37! What about p^2 = 1369 for v = (1..18, 37)?
    print("\n[A1c] Exact mod-p^2 check for Band-1 / near-Band-1 one-zero vectors v=(1..n-1, p):")
    for K, p in [(18, 31), (19, 37), (20, 37), (21, 41)]:
        n = K - 1
        p2 = p * p
        s_good = [s for s in range(p) if min(s, p - s) * K >= p]
        vs = list(range(1, n))
        # Check all t = m / p^2 where runner n (v_n = p) is lonely
        uncov = 0
        for s in s_good:
            for j in range(p):
                t_num = j * p + s
                if not any(min((t_num * v) % p2, p2 - (t_num * v) % p2) * K < p2 for v in vs):
                    uncov += 1
        # Also check real ML of (1..n-1, p) via exact_lonely_intervals at gap 1/K!
        good_iv = exact_lonely_intervals(vs + [p], K)
        print(
            f"  K={K} (n={n}) p={p}: v=(1..{n-1}, {p}) -> mod-p^2 uncovered={uncov}/{len(s_good)*p}, "
            f"real lonely intervals at 1/{K}: {len(good_iv)} (witness exists: {len(good_iv) > 0})"
        )

    # A1d: What about larger p (e.g. p = 101, 211) with v_1..v_{n-1} NOT equal to 1..n-1,
    # e.g., repeating residues mod p (a_i = 1 for all i, different b_i) — STILL distinct mod p^2!
    print("\n[A1d] Hensel mod-p^2 counterexample with v_i = 1 + p*b_i (ALL distinct mod p^2, p \\nmid v_i):")
    for K, p in [(10, 29), (18, 101), (20, 101), (21, 101)]:
        n = K - 1
        p2 = p * p
        s_good = [s for s in range(p) if min(s, p - s) * K >= p]
        # Take v_i = 1 + p * round(i * p / (n-1))? Wait: at t = (j*p + s)/p^2,
        # t * v_i = (j + s*b_i)/p + s/p^2.
        # For ANY s in S_good and ANY j in Z_p, we need some i such that
        # ||(j + s*b_i)/p + s/p^2|| < 1/K.
        # Notice s*b_i mod p is just a dilation of b_i by s!
        # Wait: if b_i = i (arithmetic progression!), then s*b_i = s*i mod p.
        # If s = 1, {i : i=0..n-2} only spans n-1 consecutive residues mod p, NOT all of Z_p!
        # What if b_i = floor(i * p / (n-1))? For s = 1 it covers Z_p, what about all s in S_good?
        # Wait: what if v_i = a_i + p*b_i where a_i = 1..n-1 AND b_i = 0? No, for large p that fails.
        # What if we choose v_i = 1 + p*b_i greedily? No, for s in S_good, s*b_i permutes Z_p
        # differently for each s! Let's test if {b_i} can cover ALL (s, j) in S_good x Z_p!
        # Test b_i = 0..n-2 vs random vs geometric.
        best_uncov = p2
        best_bs = None
        rng = random.Random(42)
        for trial in range(30):
            if trial == 0:
                bs = [round(i * p / (n - 1)) % p for i in range(n - 1)]
            else:
                bs = rng.sample(range(p), n - 1)
            # Fast check: for each s in s_good, how many j in Z_p are uncovered?
            # ||(j + s*b_i)/p + s/p^2|| < 1/K
            # Let delta = s / p^2 in (0, 1/p).
            # (j + s*b_i) mod p: r in Z_p gives r/p + s/p^2.
            # Distance to int < 1/K iff r*p + s < p^2/K or p^2 - (r*p + s) < p^2/K.
            uncov = 0
            for s in s_good:
                # Valid r in [0, p-1]
                # r*p + s < p^2/K  =>  r <= (p^2 - 1)//K - s? No: (r*p + s)*K < p^2
                # p^2 - r*p - s < p^2/K => (p^2 - r*p - s)*K < p^2
                good_r = set()
                for r in range(p):
                    val = r * p + s
                    d = val if 2 * val <= p2 else p2 - val
                    if d * K < p2:
                        good_r.add(r)
                cov_j = set()
                for b in bs:
                    sb = (s * b) % p
                    for r in good_r:
                        cov_j.add((r - sb) % p)
                uncov += p - len(cov_j)
                if uncov >= best_uncov:
                    break
            if uncov < best_uncov:
                best_uncov = uncov
                best_bs = bs
        print(
            f"  K={K:2d} (n={n:2d}) p={p:3d}: best random v_i=1+p*b_i uncovered = "
            f"{best_uncov}/{len(s_good)*p} ({100.0*best_uncov/(len(s_good)*p):.2f}%)"
        )


# ============================================================================
# TEST A2: Effective Trakulthongchai / Height & Spectrum of Real L1 Covers
# ============================================================================
def test_a2_trakulthongchai_covers() -> None:
    print("\n" + "=" * 78)
    print("TEST A2: Effective Trakulthongchai / Height & ML of Real lr-solver Covers")
    print("=" * 78)

    # Enumerate real level-1 covers at small/medium k (k=7, 8, 9) at large p
    # AND at k=18, 19, 20, 21 at small/medium p.
    cases = [
        (6, 101, "1", 50),   # k=7, p=101
        (6, 251, "1", 50),   # k=7, p=251
        (7, 151, "1", 50),   # k=8, p=151
        (7, 251, "1", 50),   # k=8, p=251
        (8, 251, "1", 50),   # k=9, p=251
        (17, 47, "1", 40),   # k=18, p=47
        (18, 53, "1", 40),   # k=19, p=53
        (19, 47, "1", 40),   # k=20, p=47
        (20, 47, "1", 40),   # k=21, p=47
    ]
    for n, p, steps, max_s in cases:
        K = n + 1
        status, surv, _ = run_solver_dump(n, p, steps, max_survivors=max_s, cap_s=8)
        if not surv:
            print(f"  k={K:2d} (n={n:2d}) p={p:3d}: {status}, 0 survivors")
            continue
        heights = []
        non_tight_examples = []
        for vec in surv:
            h, s, sv = min_height_unit_scaling(vec, p)
            heights.append(h)
            # Check if tight (sv is permutation of +-1..+-n)
            abs_sv = sorted(abs(x) for x in sv)
            is_tight = abs_sv == list(range(1, n + 1))
            if not is_tight and len(non_tight_examples) < 2:
                non_tight_examples.append((h, abs_sv))
        heights.sort()
        med_h = heights[len(heights) // 2]
        max_h = heights[-1]
        min_h = heights[0]
        # For small k (n <= 8), also compute exact real ML of the min-height lift!
        ml_info = ""
        if n <= 8 and non_tight_examples:
            h0, abs_sv0 = non_tight_examples[0]
            # Check if lonely intervals exist at 1/K + delta
            # Quick exact ML only if max(abs_sv0) <= 35, else check intervals at 1/K
            iv = exact_lonely_intervals(abs_sv0, K)
            max_w = max((b - a for a, b in iv), default=fractions.Fraction(0, 1))
            ml_info = f" | ex H={h0} ({h0/p:.2f}p), #lonely_iv={len(iv)}, max_w={float(max_w):.5f} vs 1/p={1/p:.5f}"
        elif non_tight_examples:
            h0, abs_sv0 = non_tight_examples[0]
            ml_info = f" | ex H={h0} ({h0/p:.2f}p), vec[:6]={abs_sv0[:6]}"
        print(
            f"  k={K:2d} (n={n:2d}) p={p:3d}: {status:7s} #surv={len(surv):2d} "
            f"H_min/p: min={min_h/p:.3f}, med={med_h/p:.3f}, max={max_h/p:.3f}{ml_info}"
        )


# ============================================================================
# TEST B1: Real-Time Falsification of Height-Free Dyadic-Ladder W-Sharpening
# ============================================================================
def test_b1_dyadic_ladder_counterexamples() -> None:
    print("\n" + "=" * 78)
    print("TEST B1: Real-Time Counterexamples to Height-Free Dyadic-Ladder Lemmas (S_d = d)")
    print("=" * 78)
    print(
        "Testing whether a dyadic ladder E_d with S_d = d (exact W boundary) can cover\n"
        "the ENTIRE real lonely set of D_d (where ML(D_d) >= 1/(|D_d|+1) > 1/K).\n"
        "If such real vectors exist at K = n (or K <= n), NO height-free / D_d-black-box\n"
        "lemma can kill dyadic ladders!"
    )

    # 1. Verify known d=2, e=2 (S_2 = 2 = d) real counterexample at K = 6 (n = 6):
    # v = (2, 5, 6, 8, 10, 11), D_2 = (2, 6, 8, 10) has |D_2|=4, ML(D_2) >= 1/5 > 1/6.
    v_d2 = [2, 5, 6, 8, 10, 11]
    iv_d2 = exact_lonely_intervals(v_d2, 6)
    S2, e2, g2 = toner_S_d(v_d2, 2, 6)
    print(f"\n[B1.1] d=2 (S_2=2=d) at K=6: v={v_d2}")
    print(f"  S_2={S2} (|E_2|={e2}, g={g2}), lonely intervals at 1/6: {len(iv_d2)} -> {'COUNTEREXAMPLE!' if not iv_d2 else 'has witness'}")

    # 2. Search for d=4 dyadic ladder counterexample:
    # Profile mod 4: E_4 has 2 odd (v_2=0) + 1 with v_2=1 (g=2) => S_4 = 1+1+2 = 4 = d!
    # D_4 has r speeds divisible by 4, with r >= 1, and K >= 5 (so for odd: 2*4/K < 2 => K >= 5,
    # and for g=2: 2*2/K <= 1 => K >= 4). So for ANY K >= 5, S_4 = 1 + 1 + 2 = 4 = d!
    # Try K = 6, 7, 8 with D_4 = {4*1, 4*2, ..., 4*r} (or small multiples of 4) and E_4 = {o1, o2, 2*w3}.
    print("\n[B1.2] Searching for real d=4 dyadic ladder counterexample (profile (0,0,1,2,2,...), S_4=4=d):")
    found_d4 = None
    # For K = 6: try D_4 = {4, 8, 12, 16, 20} (5 runners, ML(D_4) = 1/6? Wait: ML(1,2,3,4,5) = 1/6!)
    # Better: we want ML(D_4) STRICTLY > 1/K so D_4 HAS lonely intervals of positive length!
    # At K = 6: |D_4| = 4 -> D_4 = 4*(1, 2, 3, 4) has ML(D_4) = 1/5 > 1/6!
    # Let's test D_4 = 4*(1, 2, 3, 4) (ML=1/5 > 1/6) + E_4 = (o1, o2, 2*w3) at K = 6,
    # and D_4 = 4*(1, 2, 3, 4, 5) (ML=1/6 > 1/7) + E_4 at K = 7,
    # and D_4 = 4*(1, 2, 3, 4, 5, 6) (ML=1/7 > 1/8) + E_4 at K = 8!
    for K, D_base in [
        (6, [4, 8, 12, 16]),
        (7, [4, 8, 12, 16, 20]),
        (8, [4, 8, 12, 16, 20, 24]),
    ]:
        # Precompute D_4 lonely intervals at 1/K
        d4_ivs = exact_lonely_intervals(D_base, K)
        # Filter to [0, 1/4] since D_4 is 1/4-periodic!
        # Actually just test full intervals on [0, 1] for candidate E_4 = (o1, o2, 2*w3)
        odds = [x for x in range(1, 26, 2)]
        ev2 = [2 * x for x in range(1, 14, 2)]
        hit = None
        for w2 in ev2:
            iv1 = exact_lonely_intervals(D_base + [w2], K)
            if not iv1:
                continue
            for idx, o1 in enumerate(odds):
                iv2 = exact_lonely_intervals(D_base + [w2, o1], K)
                if not iv2:
                    continue
                for o2 in odds[idx + 1 :]:
                    # Quick midpoint check before exact
                    ok = True
                    for a, b in iv2:
                        mid = (a + b) / 2
                        r = (mid * o2) % 1
                        if r > fractions.Fraction(1, 2):
                            r = 1 - r
                        if r * K >= 1:
                            ok = False
                            break
                    if not ok:
                        continue
                    iv3 = exact_lonely_intervals(D_base + [w2, o1, o2], K)
                    if not iv3:
                        hit = sorted(D_base + [w2, o1, o2])
                        break
                if hit:
                    break
            if hit:
                break
        if hit:
            S4, e4, g4 = toner_S_d(hit, 4, K)
            S2, e2, g2 = toner_S_d(hit, 2, K)
            print(
                f"  K={K} (n={len(hit)}): COUNTEREXAMPLE v={hit} | "
                f"S_2={S2}, S_4={S4} (g_4={g4}), |D_4|={len(D_base)} (ML(D_4)=1/{len(D_base)+1} > 1/{K}), "
                f"exact lonely intervals = 0!"
            )
            found_d4 = (K, hit)
        else:
            print(f"  K={K}: no counterexample found in small box for D_4={D_base}")

    # 3. Search for d=8 dyadic ladder counterexample (profile (0, 0, 1, 2, 3, ...), S_8 = 8 = d):
    # Needs 2*8 / K <= 1 => K >= 16? Wait: for K >= 9, 2*8/K = 16/K <= 16/9 < 2, so ceil(16/K) = 2!
    # Wait: for S_8 = 1 + 1 + 2 + 4 = 8 = d, we need ceil(16/K) = 1 => K >= 16!
    # At K = 16: D_8 has r <= 14 runners (say r = 14, D_8 = 8*(1..14) has ML(D_8) = 1/15 > 1/16!).
    # Wait: even simpler, at K = 16, D_8 = 8*(1..14) has lonely intervals around t = j/15 (for 15 \nmid j)
    # Wait: for D_8 = 8*(1..14), its lonely set at 1/16 is 1/8-periodic!
    # Let's check D_8 = 8*(1..14) + E_8 = (o1, o2, 2*w1, 4*w2) at K = 16!
    print("\n[B1.3] Testing d=8 dyadic ladder at K=16 (S_2=2, S_4=4, S_8=8, exact W boundary!):")
    K = 16
    D8 = [8 * i for i in range(1, 15)]  # 14 runners, ML(D8) = 1/15 > 1/16!
    # Let's check the lonely intervals of D8 at 1/16!
    iv_d8 = exact_lonely_intervals(D8, K)
    # Total measure of iv_d8:
    meas_d8 = sum((b - a for a, b in iv_d8), fractions.Fraction(0, 1))
    print(f"  D_8 = 8*(1..14) at K=16: {len(iv_d8)} lonely intervals, total measure = {float(meas_d8):.6f}")
    # Wait: on [0, 1/8), how many lonely intervals does D_8 have?
    iv_d8_unit = [(a, b) for a, b in iv_d8 if a < fractions.Fraction(1, 8)]
    print(f"  In [0, 1/8): {len(iv_d8_unit)} intervals, sample: {[(float(a), float(b)) for a, b in iv_d8_unit[:4]]}")
    # Notice! Since D_8 = 8*(1..14) is 1/8-periodic, its lonely intervals in [0, 1/8) are
    # centered at m / (8*15) = m / 120 for m = 1..14!
    # Now pick E_8 = (1, 15, 2, 4)? Wait: let's test small odd/2*odd/4*odd tuples!
    # Even better: if we want E_8 to cover ALL 8 shifts of t0 = m/120 for EVERY m=1..14:
    # At t0 = 1/120, 8*t0 = 1/15.
    # For a runner v = 4*w2 (g=4): ||4*w2*(t0 + r/8)|| = ||4*w2*t0 + r/2||.
    # If w2 = 15, then 4*15 = 60, and 60 * (m/120) = m/2!
    # WHOA!! CHECK w2 = 15 (v = 60), w1 = 15 (v = 30), o1 = 15, o2 = 45!!
    # Wait: if v_1 = 60, at t = m/120 + r/8: 60*t = m/2 + 60*r/8 = m/2 + r/2 (mod 1) -> covers 4 of 8 shifts!
    # What if we pick E_8 = (15, 45, 30, 60) or similar multiples of 15?!
    # WAIT A SECOND! 15 is odd, 45 is odd, 30 is 2*15, 60 is 4*15!
    # Let's check exact_lonely_intervals for D_8 + [15, 45, 30, 60] at K = 16!
    cand_e8s = [
        [15, 45, 30, 60],
        [15, 75, 30, 60],
        [15, 105, 30, 60],
        [15, 45, 90, 60],
        [15, 135, 30, 60],
    ]
    for e8 in cand_e8s:
        vec = sorted(D8 + e8)
        iv = exact_lonely_intervals(vec, K)
        S2, _, _ = toner_S_d(vec, 2, K)
        S4, _, _ = toner_S_d(vec, 4, K)
        S8, _, g8 = toner_S_d(vec, 8, K)
        print(
            f"  E_8={e8}: n={len(vec)}, S_2={S2}, S_4={S4}, S_8={S8} (g_8={g8}), "
            f"lonely intervals at 1/{K}: {len(iv)}"
        )
    # Wait: why did [15, 45, 30, 60] have or not have lonely intervals?
    # Let's check which shifts of m/120 + r/8 are covered by {15, 45, 30, 60}:
    # 60*(m/120 + r/8) = (m + r)/2 -> covers r ≡ m (mod 2) (4 shifts)
    # 30*(m/120 + r/8) = (m + 3r)/4? No: 30/8 = 15/4 = 3 + 3/4 -> (m + 3r)/4 (2 shifts)
    # 15*(m/120 + r/8) = (m + 15r)/8 = (m - r)/8 (1 shift)
    # 45*(m/120 + r/8) = (3m + 45r)/8 = (3m + 5r)/8 (1 shift)
    # Check if for EVERY m in 1..14, the 4+2+1+1 shifts are disjoint!
    # Wait: for m = 1:
    #   60 covers r in {1, 3, 5, 7}
    #   30 covers (1 + 3r) ≡ 0 mod 4 => r ≡ 1 mod 4 -> ALREADY IN {1,3,5,7}! Overlap!
    # To make 30 cover the OTHER parity (even r), shift 30 by 2? No, 30*r/8 = 3r/4 covers even r iff m is even!
    # What if we test D_8 = 8*(1..14) with a quick search over multiples of 15 or arbitrary E_8?
    # Actually at t = m/120, if we want 60*t0 to cover one parity and 30*t0 to cover the OTHER parity,
    # 30*t0 = (60*t0)/2, so 60*t0 ≡ 1/2 (mod 1) => 30*t0 ≡ 1/4 or 3/4 (mod 1) -> hits r with 3r/4 ≡ +-1/4, i.e. r odd!
    # Wait: 60*t0 ≡ 1/2 => 60*(t0 + r/8) = 1/2 + r/2 -> covers ODD r!
    # And 30*(t0 + r/8) = 1/4 + 3r/4 -> covers r ≡ 1 (mod 4) (ALSO odd!).
    # AHA! Because 30 = 60/2, if 60*t0 = 1/2, BOTH 60 and 30 hit odd r!
    # What if w2 = 15 (v=60) and w1 = 5 (v=10) or w1 = 45 (v=90)? No, 90 = 3*30 still has 90/60 = 3/2!
    # ANY odd multiple of 30 has (2a+1)*30*t0 = (2a+1)/4 mod 1 -> STILL hits odd r!
    # WAIT A SECOND! Let's check if ANY E_8 = (o1, o2, 2*w1, 4*w2) kills D_8 = 8*(1..14) at K=16,
    # OR for D_8 = 8*(1..13) (13 runners, n=17, K=16) or K=16 with another D_8!
    # Let's check! If v_4 = 4*w2 and v_2 = 2*w1, at a point t0:
    #   v_4 covers {r : 4*w2*t0 + r/2 ≡ 0 mod 1} -> covers EVEN r iff ||4*w2*t0|| < 1/K,
    #                                                covers ODD r iff ||4*w2*t0 - 1/2|| < 1/K.
    #   v_2 covers {r : 2*w1*t0 + w1*r/4 ≡ 0 mod 1} -> covers EVEN r iff ||2*w1*t0|| < 1/K or ||2*w1*t0 - 1/2|| < 1/K,
    #                                                  covers ODD r iff ||2*w1*t0 - 1/4|| < 1/K or ||2*w1*t0 - 3/4|| < 1/K.
    # Notice: if w1 != w2, 2*w1*t0 and 4*w2*t0 are INDEPENDENT! E.g. at t0 = 1/120, w2=15 => 4*15*t0 = 1/2 (covers odd r),
    # while w1=30? No, w1 must be odd! Take w1=1 (v=2): 2*t0 = 1/60 < 1/16 -> covers r=0, 4 (EVEN r!!).
    # WHOA!! TRY v_2 = 2 (w1=1), v_4 = 60 (w2=15)!
    # Let's check for K=16, D8 = 8*(1..14), v4 = 60, v2 = 2, and search o1, o2!
    for w1 in [1, 3, 5, 7, 9, 11, 13]:
        for w2 in [1, 3, 5, 15]:
            iv = exact_lonely_intervals(D8 + [2 * w1, 4 * w2], K)
            # Check how many intervals remain in [0, 1)
            if len(iv) <= 30:
                print(f"  D_8 + [{2*w1}, {4*w2}]: {len(iv)} intervals left")
                break


# ============================================================================
# TEST B2: Live lr-solver Survivor Census for k=20, 21 Floor Primes (p in [47..199])
# ============================================================================
def test_b2_floor_survivor_census() -> None:
    print("\n" + "=" * 78)
    print("TEST B2: Real Floor Survivor Census (k=20, 21; p in [31..211])")
    print("=" * 78)

    # Part 1: Summarize existing dumps in ideas/floor/
    print("\n[B2.1] Existing survivor dumps in ideas/floor/:")
    for fname in ["k20_l16.txt", "k20_b.txt", "k20_c.txt", "k21_a.txt", "k21_b.txt"]:
        fpath = FLOOR_DIR / fname
        if not fpath.exists():
            continue
        by_key: Dict[Tuple[int, int, int], List[List[int]]] = defaultdict(list)
        with open(fpath) as f:
            for line in f:
                parts = line.strip().split()
                if len(parts) >= 4:
                    n, p, ell = int(parts[0]), int(parts[1]), int(parts[2])
                    vec = [int(x) for x in parts[3].split(",")]
                    by_key[(n, p, ell)].append(vec)
        for (n, p, ell), vecs in sorted(by_key.items()):
            K = n + 1
            v2_profs = Counter(tuple(sorted(vp(x, 2) for x in v)) for v in vecs)
            v3_profs = Counter(tuple(sorted(vp(x, 3) for x in v)) for v in vecs) if ell % 3 == 0 else None
            top_v2, cnt_v2 = v2_profs.most_common(1)[0]
            # Check S_d for all d | ell, d >= 2 on first survivor of top_v2
            ex = next(v for v in vecs if tuple(sorted(vp(x, 2) for x in v)) == top_v2)
            divs = [d for d in range(2, ell + 1) if ell % d == 0]
            sd_str = ", ".join(f"S_{d}={toner_S_d(ex, d, K)[0]}/{d}" for d in divs if d <= 48)
            print(f"  {fname} (k={K}, p={p}, ell={ell}): {len(vecs)} surv | top v2={top_v2[:8]}... ({cnt_v2}/{len(vecs)})")
            print(f"    {sd_str}")
            if v3_profs:
                top_v3, cnt_v3 = v3_profs.most_common(1)[0]
                print(f"    top v3={top_v3[:8]}... ({cnt_v3}/{len(vecs)})")

    # Part 2: Live lr-solver dumps at k=20 (ell=20, 28, 32) and k=21 (ell=21, 32) for p in [31..97]
    print("\n[B2.2] Live lr-solver floor survivor dumps (k=20, 21; non-dyadic & mixed chains):")
    live_cases = [
        (19, 47, "2,2,5"),   # k=20, p=47, ell=20
        (19, 53, "2,2,5"),   # k=20, p=53, ell=20
        (19, 61, "2,2,5"),   # k=20, p=61, ell=20
        (19, 47, "2,2,7"),   # k=20, p=47, ell=28
        (20, 31, "3,7"),     # k=21, p=31, ell=21
        (20, 43, "3,7"),     # k=21, p=43, ell=21
        (20, 47, "3,7"),     # k=21, p=47, ell=21
        (19, 47, "2,2,2,2"), # k=20, p=47, ell=16
        (20, 47, "2,2,2,2"), # k=21, p=47, ell=16
    ]
    for n, p, steps in live_cases:
        K = n + 1
        ell = 1
        for s in steps.split(","):
            ell *= int(s)
        status, surv, _ = run_solver_dump(n, p, steps, max_survivors=60, cap_s=8)
        if not surv:
            print(f"  k={K} p={p:3d} steps={steps:7s} (ell={ell:2d}): {status}, 0 survivors")
            continue
        # Classify by gcd(v, ell) profile
        g_profs = Counter(tuple(sorted(math.gcd(x, ell) for x in v)) for v in surv)
        top_g, cnt_g = g_profs.most_common(1)[0]
        ex = next(v for v in surv if tuple(sorted(math.gcd(x, ell) for x in v)) == top_g)
        divs = [d for d in range(2, ell + 1) if ell % d == 0]
        sd_str = ", ".join(f"S_{d}={toner_S_d(ex, d, K)[0]}/{d}" for d in divs)
        # Check how many coordinates are divisible by ell (|D_ell|), and whether D_ell covers Z_p^*!
        d_ell_coords = [x for x in ex if x % ell == 0]
        # Check 1/p witnesses of D_ell
        wits_p = 0
        for r in range(1, p):
            if all(min((r * x) % p, p - (r * x) % p) * K >= p for x in d_ell_coords):
                wits_p += 1
        h_min, _, _ = min_height_unit_scaling(ex, p)
        print(
            f"  k={K} p={p:3d} steps={steps:7s} (ell={ell:2d}): {status:7s} #surv={len(surv):2d} | "
            f"|D_ell|={len(d_ell_coords)}/{n}, D_ell_1/p_wits={wits_p}, H_min={h_min} ({h_min/p:.2f}p)"
        )
        print(f"    top gcd(v,{ell})={top_g[:10]}... ({cnt_g}/{len(surv)}) | {sd_str}")
        print(f"    ex[:8]={ex[:8]}")


def popcount(x: int) -> int:
    return bin(x).count("1")


def test_sharp_falsifications() -> None:
    print("\n" + "=" * 78)
    print("SHARP FALSIFICATION SUITE (A1-sharp, A2-sharp, B1-sharp)")
    print("=" * 78)

    # ------------------------------------------------------------------
    # A1-sharp-1: Real-time L3 one-zero counterexamples at K = n, p > K
    # ------------------------------------------------------------------
    print("\n[A1-sharp-1] Real-time L3 one-zero counterexamples at K = n (p > K, v_p = (0,...,0,1)):")
    for K, p, v in [
        (6, 11, [2, 5, 6, 8, 10, 11]),
        (7, 13, [2, 6, 7, 8, 10, 13, 14]),
    ]:
        iv = exact_lonely_intervals(v, K)
        v_rem = [x for x in v if x % p != 0]
        iv_rem = exact_lonely_intervals(v_rem, K)
        ml, t_ml = exact_ml(v)
        ml_rem, _ = exact_ml(v_rem)
        vp_prof = tuple(sorted(vp(x, p) for x in v))
        print(
            f"  K={K}, n={len(v)}, p={p} (>K): v={v}\n"
            f"    v_{p}(v)={vp_prof}, exact ML(v)={ml} ({float(ml):.5f} < 1/{K}={1/K:.5f}) at t={t_ml}\n"
            f"    ML(v\\{{{p}}})={ml_rem} ({float(ml_rem):.5f} >= 1/{K}), lonely_iv(v)={len(iv)}, lonely_iv(v_rem)={len(iv_rem)}"
        )

    # ------------------------------------------------------------------
    # A1-sharp-2: Exact K = n+1 Hensel mod-p^2 one-zero cover search!
    # ------------------------------------------------------------------
    print("\n[A1-sharp-2] Exact LRC-threshold (K = n+1) Hensel mod-p^2 one-zero cover search:")
    for K, p in [(8, 11), (10, 13), (12, 17), (18, 23), (20, 29), (21, 31)]:
        n = K - 1
        p2 = p * p
        s_good = [s for s in range(p) if min(s, p - s) * K >= p]
        # Grid points to cover: all t = j*p + s with s in s_good, j in 0..p-1
        targets = [j * p + s for s in s_good for j in range(p)]
        # Precompute coverage bitset (Python int) for every candidate v in 1..p^2-1 with p \nmid v
        # Folded by negation: v and p^2 - v have identical coverage!
        cands = [v for v in range(1, p2 // 2 + 1) if v % p != 0]
        cov_masks: Dict[int, int] = {}
        full_mask = (1 << len(targets)) - 1
        for v in cands:
            m = 0
            for idx, t in enumerate(targets):
                r = (t * v) % p2
                if r > p2 // 2:
                    r = p2 - r
                if r * K < p2:
                    m |= 1 << idx
            cov_masks[v] = m

        # Greedy + randomized restarts to find (n-1) distinct candidates covering full_mask
        rng = random.Random(12345 + K * 100 + p)
        best_uncov = len(targets)
        best_chosen: List[int] = []
        for restart in range(25):
            chosen: List[int] = []
            uncov = full_mask
            avail = list(cands)
            for step in range(n - 1):
                if uncov == 0:
                    break
                if restart == 0:
                    # Pure greedy
                    best_v = max(avail, key=lambda v: popcount(cov_masks[v] & uncov))
                else:
                    # Randomized top-k greedy
                    sample = rng.sample(avail, min(len(avail), 120))
                    scored = sorted(sample, key=lambda v: popcount(cov_masks[v] & uncov), reverse=True)
                    best_v = scored[rng.randrange(min(3, len(scored)))]
                chosen.append(best_v)
                avail.remove(best_v)
                uncov &= ~cov_masks[best_v]
            rem_cnt = popcount(uncov)
            if rem_cnt < best_uncov:
                best_uncov = rem_cnt
                best_chosen = chosen
                if best_uncov == 0:
                    break
        # Verify distinctness mod p^2 and mod p
        mod_p_distinct = len({v % p for v in best_chosen})
        print(
            f"  K={K:2d} (n={n:2d}) p={p:2d} (p^2={p2:4d}): |targets|={len(targets):4d}, "
            f"used={len(best_chosen)}/{n-1}, uncovered={best_uncov}, distinct_mod_p={mod_p_distinct}"
        )
        if best_uncov == 0:
            # Fill up to n-1 if fewer were needed
            extra = [v for v in cands if v not in best_chosen][: (n - 1) - len(best_chosen)]
            full_vec = sorted(best_chosen + extra) + [p]
            # Double check directly!
            bad_check = 0
            for t in range(1, p2):
                if all(min((t * v) % p2, p2 - (t * v) % p2) * K >= p2 for v in full_vec):
                    bad_check += 1
            print(f"    EXACT ZERO-WITNESS MOD-p^2 ONE-ZERO COVER! full_vec={full_vec[:8]}...(+{p}), 1/p^2 witnesses={bad_check}")

    # ------------------------------------------------------------------
    # A2-sharp: H_min / p on real k=20, 21 floor/medium-prime dumps
    # ------------------------------------------------------------------
    print("\n[A2-sharp] Min-height unit scaling H_min / p on real k=20, 21 dumped survivors:")
    for fname, target_key in [
        ("k20_l16.txt", (19, 127, 16)),
        ("k20_l16.txt", (19, 211, 16)),
        ("k20_b.txt", (19, 101, 32)),
        ("k21_a.txt", (20, 127, 32)),
        ("k21_a.txt", (20, 211, 32)),
    ]:
        fpath = FLOOR_DIR / fname
        if not fpath.exists():
            continue
        vecs = []
        with open(fpath) as f:
            for line in f:
                parts = line.strip().split()
                if len(parts) >= 4:
                    key = (int(parts[0]), int(parts[1]), int(parts[2]))
                    if key == target_key:
                        vecs.append([int(x) for x in parts[3].split(",")])
                        if len(vecs) >= 40:
                            break
        n, p, ell = target_key
        hs = [min_height_unit_scaling(v, p)[0] for v in vecs]
        hs.sort()
        print(
            f"  k={n+1} p={p:3d} ell={ell:2d} (sample={len(hs)}): "
            f"H_min/p min={hs[0]/p:.3f}, med={hs[len(hs)//2]/p:.3f}, max={hs[-1]/p:.3f} (H={hs[0]}..{hs[-1]})"
        )

    # ------------------------------------------------------------------
    # B1-sharp: Real-time counterexamples for S_d = d (d = 2, 3, 4, 5)
    # ------------------------------------------------------------------
    print("\n[B1-sharp] Real-time counterexamples to height-free S_d = d sharpening:")
    # 1. d = 2, S_2 = 2:
    v2 = [2, 5, 6, 8, 10, 11]
    print(f"  d=2, K=6: v={v2}, S_2={toner_S_d(v2,2,6)[0]}/2, lonely_iv={len(exact_lonely_intervals(v2, 6))}")

    # 2. d = 4, S_4 = 4 (dyadic ladder profile (0, 0, 1, 2, 2, ...)):
    # Search D_4 = 4 * R with |R| = K - 2 (so ML(D_4) >= 1/(K-1) > 1/K) and E_4 = (o1, o2, 2*w3)!
    # Try K = 6 (|D_4| = 4 or 5), K = 7 (|D_4| = 5 or 6).
    for K, D_cands in [
        (6, [[4, 8, 12, 16], [4, 8, 12, 20], [4, 12, 16, 20], [4, 8, 12, 16, 20]]),
        (7, [[4, 8, 12, 16, 20], [4, 8, 12, 16, 24], [4, 8, 12, 16, 20, 24]]),
    ]:
        hit = None
        odds = list(range(1, 32, 2))
        ev2 = [2 * x for x in range(1, 16, 2)]
        for D4 in D_cands:
            iv_d4 = exact_lonely_intervals(D4, K)
            if not iv_d4:
                continue
            for w2 in ev2:
                iv1 = exact_lonely_intervals(D4 + [w2], K)
                if not iv1:
                    continue
                for idx, o1 in enumerate(odds):
                    iv2 = exact_lonely_intervals(D4 + [w2, o1], K)
                    if not iv2:
                        continue
                    for o2 in odds[idx + 1 :]:
                        # Quick midpoint filter
                        ok = True
                        for a, b in iv2:
                            mid = (a + b) / 2
                            r = (mid * o2) % 1
                            if r > fractions.Fraction(1, 2):
                                r = 1 - r
                            if r * K >= 1:
                                ok = False
                                break
                        if not ok:
                            continue
                        iv3 = exact_lonely_intervals(D4 + [w2, o1, o2], K)
                        if not iv3:
                            hit = (D4, [o1, o2, w2])
                            break
                    if hit:
                        break
                if hit:
                    break
            if hit:
                break
        if hit:
            D4, E4 = hit
            vec = sorted(D4 + E4)
            S2, _, _ = toner_S_d(vec, 2, K)
            S4, _, g4 = toner_S_d(vec, 4, K)
            ml_d4, _ = exact_ml(D4)
            print(
                f"  d=4, K={K} (n={len(vec)}): COUNTEREXAMPLE v={vec}\n"
                f"    D_4={D4} (ML(D_4)={ml_d4} > 1/{K}), E_4={E4}, S_2={S2}/2, S_4={S4}/4 (g_4={g4}), lonely_iv=0!"
            )
        else:
            print(f"  d=4, K={K}: no counterexample in small box")

    # 3. d = 3, S_3 = 3 (3 runners coprime to 3 + D_3 divisible by 3, exact W boundary for 3-adic):
    # Needs ceil(6/K) = 1 => K >= 6.
    for K, D_cands in [
        (6, [[3, 6, 9, 12], [3, 6, 9, 15], [3, 6, 9, 12, 15]]),
        (7, [[3, 6, 9, 12, 15], [3, 6, 9, 12, 18]]),
    ]:
        hit = None
        c3 = [x for x in range(1, 22) if x % 3 != 0]
        for D3 in D_cands:
            if not exact_lonely_intervals(D3, K):
                continue
            for i, a in enumerate(c3):
                iv1 = exact_lonely_intervals(D3 + [a], K)
                if not iv1:
                    continue
                for j in range(i + 1, len(c3)):
                    b = c3[j]
                    iv2 = exact_lonely_intervals(D3 + [a, b], K)
                    if not iv2:
                        continue
                    for c in c3[j + 1 :]:
                        ok = True
                        for lo, hi in iv2:
                            mid = (lo + hi) / 2
                            r = (mid * c) % 1
                            if r > fractions.Fraction(1, 2):
                                r = 1 - r
                            if r * K >= 1:
                                ok = False
                                break
                        if not ok:
                            continue
                        if not exact_lonely_intervals(D3 + [a, b, c], K):
                            hit = (D3, [a, b, c])
                            break
                    if hit:
                        break
                if hit:
                    break
            if hit:
                break
        if hit:
            D3, E3 = hit
            vec = sorted(D3 + E3)
            S3, _, g3 = toner_S_d(vec, 3, K)
            ml_d3, _ = exact_ml(D3)
            print(
                f"  d=3, K={K} (n={len(vec)}): COUNTEREXAMPLE v={vec}\n"
                f"    D_3={D3} (ML(D_3)={ml_d3} > 1/{K}), E_3={E3}, S_3={S3}/3 (g_3={g3}), lonely_iv=0!"
            )
        else:
            print(f"  d=3, K={K}: no counterexample in small box")


    # ------------------------------------------------------------------
    # A1-sharp-3: Direct verification of exact K=18, 20, 21 mod-p^2 one-zero covers
    # ------------------------------------------------------------------
    print("\n[A1-sharp-3] Direct verification of exact K=18, 20, 21 (p=23) mod-p^2 one-zero covers:")
    verified_p2 = [
        (8, 11, [1, 3, 4, 5, 6, 7, 11]),
        (10, 13, [4, 5, 7, 9, 17, 22, 30, 32, 13]),
        (18, 23, [9, 19, 41, 42, 73, 88, 107, 125, 140, 153, 158, 195, 209, 232, 241, 259, 23]),
        (20, 23, [5, 12, 47, 74, 82, 83, 106, 129, 130, 152, 153, 154, 165, 177, 211, 218, 235, 259, 23]),
        (21, 23, [8, 30, 53, 81, 98, 100, 107, 136, 144, 149, 162, 166, 168, 174, 189, 198, 204, 219, 234, 23]),
    ]
    for K, p, vec in verified_p2:
        p2 = p * p
        assert len(vec) == K - 1 and len(set(vec)) == K - 1
        assert [x % p == 0 for x in vec].count(True) == 1
        wits = sum(
            1
            for t in range(1, p2)
            if all(min((t * v) % p2, p2 - (t * v) % p2) * K >= p2 for v in vec)
        )
        assert wits == 0
        print(f"  VERIFIED K={K:2d} (n={K-1:2d}) p={p:2d} (p^2={p2:3d}): v_p=(0,...,0,1), 1/p^2 witnesses={wits}")

    # ------------------------------------------------------------------
    # B1-sharp-2: Direct verification of exact real-time S_d = d counterexamples (d=2,3,4,8)
    # ------------------------------------------------------------------
    print("\n[B1-sharp-2] Direct verification of exact real-time S_d = d counterexamples (d=2, 3, 4, 8):")
    verified_sd = [
        (2, 6, [2, 6, 8, 10], [5, 11]),
        (3, 6, [3, 6, 9, 12], [1, 4, 5]),
        (4, 8, [8, 12, 16, 20, 24, 56, 64], [2, 7, 9]),
        (
            8,
            16,
            [8, 16, 24, 32, 40, 48, 56, 80, 88, 96, 104, 112, 120, 128, 144, 152, 160, 168, 176, 184],
            [4, 5, 9, 14],
        ),
    ]
    for d, K, D_sub, E_sub in verified_sd:
        full = sorted(D_sub + E_sub)
        iv_d = exact_lonely_intervals(D_sub, K)
        iv_full = exact_lonely_intervals(full, K)
        sd_val, e_cnt, gs = toner_S_d(full, d, K)
        assert all(x % d == 0 for x in D_sub)
        assert all(x % d != 0 for x in E_sub)
        assert sd_val == d and len(iv_d) > 0 and len(iv_full) == 0
        print(
            f"  VERIFIED d={d}, K={K:2d} (n={len(full):2d}): |D_d|={len(D_sub):2d} (#lonely_iv={len(iv_d):2d}), "
            f"|E_d|={e_cnt} (g={gs}), S_{d}={sd_val}/{d}, full lonely_iv={len(iv_full)}"
        )


if __name__ == "__main__":
    t0 = time.time()
    if "--sharp" in sys.argv:
        test_sharp_falsifications()
    else:
        test_a1_hensel_one_zero()
        test_a2_trakulthongchai_covers()
        test_b1_dyadic_ladder_counterexamples()
        test_b2_floor_survivor_census()
        test_sharp_falsifications()
    print(f"\nTotal elapsed: {time.time() - t0:.2f}s")
