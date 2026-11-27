#!/usr/bin/env python3
"""Lift-chain prototype: find ell=1 covers, then lift along steps."""
from __future__ import annotations
from itertools import combinations_with_replacement, product
import math
import time
import sys


def cover_mask(n, q, x):
    m = 0
    for t in range(q):
        r = (t * x) % q
        d = r if r < q - r else q - r
        if not (q <= (n + 1) * d):
            m |= 1 << t
    return m


def gcd_coprime(vals, mod):
    k = len(vals)
    gs = [0] * k
    for i, v in enumerate(vals):
        for j in range(k):
            if j != i:
                gs[j] = math.gcd(gs[j], v)
    return all(math.gcd(g, mod) == 1 for g in gs)


def is_improper(n, ell, p, v, mask_cache=None):
    q = ell * p
    if any(x % p == 0 or x >= q for x in v):
        return False
    if not gcd_coprime(v, q):
        return False
    ALL = (1 << q) - 1
    covered = 0
    for x in v:
        if mask_cache is not None:
            covered |= mask_cache[x]
        else:
            covered |= cover_mask(n, q, x)
        if covered == ALL:
            return True
    return covered == ALL


def seeds_ell1(n, p):
    q = p
    B = [x for x in range(q) if x % p != 0]
    covers = [cover_mask(n, q, x) for x in B]
    ALL = (1 << q) - 1
    out = []
    for tup in combinations_with_replacement(range(len(B)), n):
        covered = 0
        for i in tup:
            covered |= covers[i]
        if covered == ALL:
            vals = [B[i] for i in tup]
            if gcd_coprime(vals, q):
                out.append(vals)
    return out


def lift_once(n, ell, p, c, seeds):
    q = ell * p
    nq = c * ell * p
    masks = [0] * nq
    for x in range(nq):
        if x % p != 0:
            masks[x] = cover_mask(n, nq, x)
    nxt = []
    for v in seeds:
        for a in product(range(c), repeat=n):
            u = [v[i] + a[i] * q for i in range(n)]
            if is_improper(n, c * ell, p, u, masks):
                nxt.append(u)
    return nxt


def chain(n, p, steps):
    t0 = time.perf_counter()
    seeds = seeds_ell1(n, p)
    t1 = time.perf_counter()
    print("  ell=1 seeds=%d (%.3fs)" % (len(seeds), t1 - t0), flush=True)
    ell = 1
    for c in steps:
        t = time.perf_counter()
        seeds = lift_once(n, ell, p, c, seeds)
        ell *= c
        print("  ell=%d after x%d: %d (%.3fs)" % (ell, c, len(seeds), time.perf_counter() - t), flush=True)
        if not seeds:
            break
    print("  total %.3fs empty=%s" % (time.perf_counter() - t0, not seeds), flush=True)
    return not seeds


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    p = int(sys.argv[2]) if len(sys.argv) > 2 else 41
    steps = [int(x) for x in sys.argv[3].split(",")] if len(sys.argv) > 3 else [2, 2, 2, 7]
    print("n=%d p=%d steps=%s" % (n, p, steps), flush=True)
    chain(n, p, steps)
