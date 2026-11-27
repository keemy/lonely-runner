#!/usr/bin/env python3
"""Prototype covering search for I(n, ell, p). Times a bitset DFS."""
from __future__ import annotations
import math
import time


def cover_mask(n: int, q: int, x: int) -> int:
    m = 0
    for t in range(q):
        r = (t * x) % q
        d = r if r < q - r else q - r
        if not (q <= (n + 1) * d):
            m |= 1 << t
    return m


def good_mask(n: int, q: int, x: int) -> int:
    m = 0
    for t in range(q):
        r = (t * x) % q
        d = r if r < q - r else q - r
        if q <= (n + 1) * d:
            m |= 1 << t
    return m


def popcount(x: int) -> int:
    return bin(x).count("1")


def gcd_coprime(vals: list[int], mod: int) -> bool:
    k = len(vals)
    for i in range(k):
        g = 0
        for j, v in enumerate(vals):
            if j != i:
                g = math.gcd(g, v)
        if math.gcd(g, mod) != 1:
            return False
    return True


def search(n: int, ell: int, p: int) -> tuple[int, float]:
    q = ell * p
    B = [x for x in range(q) if x % p != 0]
    covers = [cover_mask(n, q, x) for x in B]
    goods = [good_mask(n, q, x) for x in B]
    ALL = (1 << q) - 1
    max_new = max(popcount(c) for c in covers) if covers else 0
    found = 0
    t0 = time.perf_counter()

    def dfs(start: int, depth: int, covered: int, acc: list[int]) -> None:
        nonlocal found
        unc = q - popcount(covered)
        if unc == 0:
            if depth == n:
                if gcd_coprime(acc, q):
                    found += 1
            elif depth < n:
                # already covered: remaining coords still need gcd-coprime completions
                for i in range(start, len(B)):
                    acc.append(B[i])
                    dfs(i, depth + 1, covered, acc)
                    acc.pop()
            return
        left = n - depth
        if left == 0:
            return
        if unc > left * max_new:
            return
        for i in range(start, len(B)):
            acc.append(B[i])
            dfs(i, depth + 1, covered | covers[i], acc)
            acc.pop()

    dfs(0, 0, 0, [])
    return found, time.perf_counter() - t0


def search_unrestricted(n: int, ell: int, p: int, limit: int | None = None) -> tuple[int, int, float]:
    """Unsorted tuples, prune on empty remaining-good intersection.

    Returns (improper_count, nodes, seconds).
    """
    q = ell * p
    B = [x for x in range(q) if x % p != 0]
    goods = [good_mask(n, q, x) for x in B]
    ALL = (1 << q) - 1
    found = 0
    nodes = 0
    t0 = time.perf_counter()

    def dfs(depth: int, ginter: int, acc: list[int]) -> None:
        nonlocal found, nodes
        nodes += 1
        if limit is not None and nodes > limit:
            return
        if depth == n:
            if ginter == 0 and gcd_coprime(acc, q):
                found += 1
            return
        for i, x in enumerate(B):
            ng = ginter & goods[i] if depth else goods[i]
            acc.append(x)
            dfs(depth + 1, ng, acc)
            acc.pop()

    dfs(0, ALL, [])
    return found, nodes, time.perf_counter() - t0


if __name__ == "__main__":
    cases = [
        (3, 1, 7),
        (6, 1, 41),
        (6, 1, 73),
        (7, 1, 47),
        (7, 1, 71),
    ]
    for n, ell, p in cases:
        found, dt = search(n, ell, p)
        print(f"n={n} ell={ell} p={p}: improper_sorted={found} time={dt:.3f}s")
