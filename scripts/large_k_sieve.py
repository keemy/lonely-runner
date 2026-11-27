#!/usr/bin/env python3
"""Large-k residue / lift accounting, driven by scripts/core_cover.c.

Reads a τ table (stdin or --tau-file) produced by `/tmp/core_cover tau`,
compares log L against the ellipsoid log B for k=7..19, and reports
which predicate (empty-at-ell=1 / strict / branch-2 / core-cover /
few-exception / split-bound) could actually close the gap.

Run:
  cc -O3 -o /tmp/core_cover scripts/core_cover.c
  /tmp/core_cover tau 6 18 220 > /tmp/tau.txt
  python3 scripts/large_k_sieve.py --tau-file /tmp/tau.txt
"""
from __future__ import annotations

import argparse
import math
import re
from collections import defaultdict
from fractions import Fraction
from math import gcd


def flagB(n: int, r: int) -> Fraction:
    if r == 0:
        return Fraction(0)
    return (Fraction(2 * r) / (Fraction(n + 1) * Fraction(n + 1 - r))) ** 2


def flagC(n: int, r: int) -> Fraction:
    return flagB(n, r + 1) - flagB(n, r)


def flagK(n: int) -> Fraction:
    p = Fraction(1)
    for r in range(n - 1):
        p *= flagC(n, r)
    return p


def lcm(a: int, b: int) -> int:
    return a * b // gcd(a, b)


def lcm_range(lo: int, hi: int) -> int:
    x = 1
    for i in range(lo, hi + 1):
        x = lcm(x, i)
    return x


def logB_from_H0(n: int, H0: float) -> float:
    return -0.5 * n * (math.log(float(H0)) + math.log(float(flagK(n))))


# Certified in ProductBound / ProductBoundExt.
CERT_H0 = {
    6: 101,
    7: 157,
    8: 228,
    9: 316,
    10: 416,
    11: 530,
    12: 659,
    13: 802,
}


def est_H0(n: int) -> float:
    """Quadratic fit to certified H0(6..13): ~7.13 n² − 35.3 n + 56."""
    return 7.13 * n * n - 35.3 * n + 56.0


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


def factor_steps(k: int, overshoot_prime: bool = True) -> list[int]:
    ell = k * 8 if (overshoot_prime and is_prime(k)) else k
    out = []
    x = ell
    while x % 2 == 0:
        out.append(2)
        x //= 2
    d = 3
    while d * d <= x:
        while x % d == 0:
            out.append(d)
            x //= d
        d += 2
    if x > 1:
        out.append(x)
    return out


def emax(n: int, d: int) -> int:
    add = (2 * d - 1) // (n + 1) + 1
    if add <= 0:
        return 0
    e = min(n - 1, (d - 1) // add)
    while e >= 1 and not (e * add < d):
        e -= 1
    return max(0, e)


LINE_RE = re.compile(
    r"n=(?P<n>\d+) p=(?P<p>\d+) .* tau=(?P<tau>\d+) capped=(?P<capped>\d+) "
    r".* bucket=(?P<bucket>\S+)"
)


def load_tau(path: str) -> dict[int, list[tuple]]:
    by_n: dict[int, list[tuple]] = defaultdict(list)
    with open(path) as f:
        for line in f:
            m = LINE_RE.search(line)
            if not m:
                continue
            n = int(m["n"])
            p = int(m["p"])
            tau = int(m["tau"])
            capped = int(m["capped"])
            bucket = m["bucket"]
            by_n[n].append((p, tau, capped, bucket))
    return by_n


def greedy_product(mass: float, primes: list[int]) -> tuple[list[int], float]:
    acc = 0.0
    chosen = []
    for p in primes:
        chosen.append(p)
        acc += math.log(p)
        if acc >= mass - 1e-12:
            break
    return chosen, acc


def section_emax():
    print("=" * 72)
    print("Few-exception budget  e < d(n+1)/(2d+n)")
    print("e=1 is gcdExcept. e≥2 is new. At large n, emax(p)→(n+1)/2.")
    print("=" * 72)
    print(f"  {'n':>3} {'k':>3} {'emax(2)':>8} {'emax(3)':>8} {'emax(5)':>8} "
          f"{'emax(p=n+4)':>12} {'~(n+1)/2':>10}")
    for n in range(6, 19):
        dtyp = n + 4 if is_prime(n + 4) else n + 2
        while not is_prime(dtyp):
            dtyp += 1
        print(f"  {n:3d} {n+1:3d} {emax(n,2):8d} {emax(n,3):8d} {emax(n,5):8d} "
              f"{emax(n, dtyp):12d} {(n+1)/2:10.1f}")
    print()
    print("  d=2: emax stays 1 for every n (cannot unlock extra 2-adic valuation).")
    print("  d=3: emax=1 until n≥8, then 2. d=p (the sieve prime) always allows")
    print("  ~k/2 exceptions — but only after some coordinates are 0 mod p, which")
    print("  never happens at ell=1. Few-exception is a LIFT prune, not a level-1 gate.")


def section_lifts():
    print()
    print("=" * 72)
    print("Recommended ell factorization (overshoot k·8 when k is prime)")
    print("=" * 72)
    print(f"  {'k':>3} {'n':>3} {'k prime?':>9} {'ell':>6} {'steps':<22} {'Q at p=50'}")
    for k in range(7, 20):
        n = k - 1
        st = factor_steps(k)
        ell = 1
        for s in st:
            ell *= s
        print(f"  {k:3d} {n:3d} {str(is_prime(k)):9s} {ell:6d} {str(st):<22} {ell*50:9d}")
    print()
    print("  k=11,13,17 have no smooth default ell=k. Overshoot is the lift,")
    print("  not a new predicate. CRT then splits the 2-power from the odd prime.")


def section_mass(by_n: dict[int, list[tuple]] | None):
    print()
    print("=" * 72)
    print("log B vs log L under each predicate (nats)")
    print("=" * 72)
    print("  empty1 : τ > n, I empty already at ell=1 (p | P for free)")
    print("  strict : τ = n, current CoverChecker pipeline")
    print("  br2    : τ = n-1, Branch-2 + lift")
    print("  core   : τ ≤ n-2, min-cover + slack")
    print("  split  : do not force p|P; subtract ½ log p from log B per such p")
    print()
    header = (f"  {'k':>3} {'n':>3} {'H0':>6} {'logB':>8} {'lcm':>8} {'need':>8} "
              f"{'#e1':>4} {'#st':>4} {'#b2':>4} {'#co':>4} "
              f"{'L_st':>8} {'L_b2':>8} {'L_all':>8} {'spl':>7}")
    print(header)
    for n in range(6, 19):
        k = n + 1
        if n in CERT_H0:
            H0 = float(CERT_H0[n])
            hsrc = ""
        else:
            H0 = est_H0(n)
            hsrc = "~"
        logB = logB_from_H0(n, H0)
        L0 = lcm_range(2, n + 1)
        need = logB - math.log(L0)
        rows = by_n.get(n, []) if by_n else []
        def big(p):
            return p > n + 1
        e1 = [p for p, tau, c, b in rows if b == "empty1" and big(p)]
        st = [p for p, tau, c, b in rows if b == "strict" and big(p)]
        b2 = [p for p, tau, c, b in rows if b == "branch2" and big(p)]
        co = [p for p, tau, c, b in rows if b == "core" and big(p)]
        # capped: greedy τ ≤ n so still a candidate if the lift empties
        cap = [p for p, tau, c, b in rows if b == "capped" and big(p) and tau <= n]
        def mass(ps):
            return sum(math.log(p) for p in ps)
        m_st = mass(st)
        m_b2 = mass(st) + mass(b2)
        m_all = m_b2 + mass(co) + mass(e1) + mass(cap)
        ncap = len(cap)
        # split-bound: core+branch2 primes as independent index-p constraints
        split_gain = 0.5 * (mass(b2) + mass(co))
        def mark(m):
            if not rows:
                return "  n/a "
            return f"{m:7.1f}{'*' if m + 1e-9 >= need else ' '}"
        print(f"  {k:3d} {n:3d} {hsrc}{H0:5.0f} {logB:8.2f} {math.log(L0):8.2f} "
              f"{need:8.2f} {len(e1):4d} {len(st):4d} {len(b2):4d} {len(co):4d} "
              f"{mark(m_st)} {mark(m_b2)} {mark(m_all)} {split_gain:7.1f}")
    print()
    print("  * = that prime pool’s log-product already meets the ellipsoid deficit")
    print("      (optimistic: every listed p actually empties after the lift).")
    print("  H0 with ~ is the quadratic extrapolation, not a Lean certificate.")
    if by_n:
        print()
        print("  First / last prime per bucket (p > n+1):")
        for n in sorted(by_n):
            rows = by_n[n]
            def rng(name):
                ps = [p for p, tau, c, b in rows if b == name and p > n + 1]
                if not ps:
                    return "—"
                return f"{ps[0]}..{ps[-1]} ({len(ps)})"
            print(f"    n={n:2d} k={n+1:<2d}  empty1 {rng('empty1'):<22} "
                  f"strict {rng('strict'):<22} "
                  f"br2 {rng('branch2'):<22} core {rng('core')}")


def section_m1_band():
    print()
    print("=" * 72)
    print("m = 1 band: n+2 ≤ p ≤ 2n+1  ⇒  each class covers one folded time,")
    print("τ = (p−1)/2.  I(n,1,p) nonempty iff τ ≤ n, i.e. always in this band.")
    print("p = 2n+1 prime is the unique m=1 strict-level-1 prime (k=9: p=17).")
    print("=" * 72)
    print(f"  {'n':>3} {'k':>3} {'band':>18} {'#primes':>8} {'2n+1':>6} {'strict-m1?'}")
    for n in range(6, 19):
        lo, hi = n + 2, 2 * n + 1
        ps = [x for x in range(lo, hi + 1) if is_prime(x)]
        sgem = 2 * n + 1
        print(f"  {n:3d} {n+1:3d} {lo:4d}..{hi:<4d} {len(ps):8d} {sgem:6d} "
              f"{'YES p='+str(sgem) if is_prime(sgem) else 'no'}")


def section_read(by_n: dict[int, list[tuple]]):
    print()
    print("=" * 72)
    print("Per-n covering-number snapshot (from C)")
    print("=" * 72)
    for n in sorted(by_n):
        rows = by_n[n]
        capped = sum(1 for _p, _t, c, _b in rows if c)
        counts = defaultdict(int)
        taus = defaultdict(list)
        for p, tau, c, b in rows:
            if p <= n + 1:
                continue
            counts[b] += 1
            taus[b].append(tau)
        print(f"  n={n} k={n+1}  scanned {len(rows)} primes  capped={capped}")
        for b in ("empty1", "strict", "branch2", "core"):
            ps = [p for p, tau, c, bb in rows if bb == b and p > n + 1]
            if not ps:
                continue
            ts = [tau for p, tau, c, bb in rows if bb == b and p > n + 1]
            print(f"      {b:<8} {len(ps):3d}  τ={min(ts)}..{max(ts)}  "
                  f"p={ps[0]}..{ps[-1]}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tau-file", type=str, default="")
    args = ap.parse_args()
    by_n = load_tau(args.tau_file) if args.tau_file else {}
    section_emax()
    section_lifts()
    section_m1_band()
    section_mass(by_n)
    if by_n:
        section_read(by_n)


if __name__ == "__main__":
    main()
