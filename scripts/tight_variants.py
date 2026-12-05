#!/usr/bin/env python3
"""Find tight-instance variants of (1..n): replace a few speeds k by 2k (or other small multiples) and test
whether max loneliness stays exactly 1/(n+1). Exact test: ML is attained at breakpoints t = (a ± b/(n+1))/u_i…;
we use the exact method: for each i and integer m, candidate times where runner i is exactly at distance
1/(n+1), i.e. t = (m ± 1/(n+1))/u_i in [0,1); ML > 1/(n+1) iff some open interval of lonely times exists,
which then contains such an endpoint's neighbourhood. We check midpoints between consecutive sorted
candidate endpoints (exact rational arithmetic).
"""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction as F


def strictly_lonely_exists(u: list[int], K: int) -> bool:
    d = F(1, K)
    pts = {F(0), F(1)}
    for x in u:
        for m in range(0, x + 1):
            for s in (m - d, m + d):
                t = s / x
                if 0 <= t <= 1:
                    pts.add(t)
    pts = sorted(pts)
    for a, b in zip(pts, pts[1:]):
        t = (a + b) / 2
        if all(min((t * x) % 1, 1 - (t * x) % 1) > d for x in u):
            return True
    return False


def main() -> None:
    n = int(sys.argv[1])
    maxr = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    K = n + 1
    base = list(range(1, n + 1))
    found = []
    for r in range(1, maxr + 1):
        for S in itertools.combinations(base, r):
            for mult in (2, 3):
                u = [x * mult if x in S else x for x in base]
                if len(set(u)) < n:
                    continue
                if not strictly_lonely_exists(u, K):
                    found.append((mult, S))
                    print(f"TIGHT n={n} mult={mult} replaced={S} u={sorted(u)}", flush=True)
    print(f"done n={n}: {len(found)} tight variants with <= {maxr} replacements")


if __name__ == "__main__":
    main()
