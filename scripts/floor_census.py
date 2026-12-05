#!/usr/bin/env python3
"""Floor census analyzer (Floor-k20-21).

Reads survivor dumps written by `LR_DUMP_SURV=<file> lr-solver solve ...` (lines "n p ell v0,...")
and prints structural statistics per (n, p, ell):
  * 2-adic / q-adic valuation profile of the coordinates (q | ell)
  * |E_d| = #coords not divisible by d, for every divisor d of ell (d > 1)
  * Toner W (Lemma C.3) slack:  S_d = sum_{i in E_d} g_i * ceil(2d / (K g_i)),  W fires iff 2 <= |E_d| and S_d < d
  * min-height unit scaling mod p (is the mod-p reduction a small-height vector?)

Usage: python3 scripts/floor_census.py ideas/floor/k20_l16.txt [--max 200]
"""
from __future__ import annotations

import argparse
import math
from collections import Counter, defaultdict


def divisors(m: int) -> list[int]:
    return [d for d in range(2, m + 1) if m % d == 0]


def w_slack(v: list[int], d: int, K: int) -> tuple[int, int]:
    E = [x for x in v if x % d != 0]
    S = 0
    for x in E:
        g = math.gcd(x, d)
        S += g * (-(-2 * d // (K * g)))  # g * ceil(2d/(K g))
    return len(E), S


def min_height(v: list[int], p: int) -> int:
    r = [x % p for x in v]
    best = p
    for s in range(1, p):
        h = 0
        for x in r:
            y = (s * x) % p
            y = min(y, p - y)
            if y > h:
                h = y
                if h >= best:
                    break
        best = min(best, h)
    return best


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("file")
    ap.add_argument("--max", type=int, default=300, help="max survivors analysed per (n,p,ell)")
    ap.add_argument("--height", action="store_true", help="also compute min-height scaling (slow)")
    a = ap.parse_args()
    groups: dict[tuple[int, int, int], list[list[int]]] = defaultdict(list)
    for line in open(a.file):
        parts = line.split()
        if len(parts) != 4:
            continue
        n, p, ell = int(parts[0]), int(parts[1]), int(parts[2])
        groups[(n, p, ell)].append([int(x) for x in parts[3].split(",")])
    for (n, p, ell), vs in sorted(groups.items()):
        K = n + 1
        vs = vs[: a.max]
        print(f"=== n={n} (k={n+1}) p={p} ell={ell}: {len(vs)} survivors analysed")
        for d in divisors(ell):
            ecount = Counter()
            fires = 0
            slack = []
            for v in vs:
                e, S = w_slack(v, d, K)
                ecount[e] += 1
                if e >= 2 and S < d:
                    fires += 1
                if e >= 2:
                    slack.append(S - d)
            print(f"  d={d:4d}: |E_d| histogram {dict(sorted(ecount.items()))}; W would fire on {fires}; "
                  f"min (S_d - d) = {min(slack) if slack else None}")
        # valuation profile w.r.t. 2 and the other primes of ell
        for q in [q for q in (2, 3, 5, 7) if ell % q == 0]:
            prof = Counter()
            for v in vs:
                vals = sorted(min(_val(x, q), _val(ell, q)) for x in v)
                prof[tuple(vals)] += 1
            top = prof.most_common(5)
            print(f"  {q}-adic valuation profiles (capped at v_{q}(ell)), top: {top}")
        if a.height:
            hs = Counter(min_height(v, p) for v in vs[:50])
            print(f"  min-height scaling mod p (first 50): {sorted(hs.items())[:15]}")


def _val(x: int, q: int) -> int:
    if x == 0:
        return 99
    c = 0
    while x % q == 0:
        x //= q
        c += 1
    return c


if __name__ == "__main__":
    main()
