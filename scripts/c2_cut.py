#!/usr/bin/env python3
"""C2: extra elementary witnesses on top of Q+C1.

C1: un < u2 / (n - 2 u2).  The Q+C1 shape-factor minimizer is two-scale
(1, t, …, t, t/(n-2t)), and that point sits where (1-δ)/t is nearly an
integer, so the obvious cluster time τ = (1-δ)/v2 fails for the fastest
runner.  C2 tries the next elementary times and a stricter cap
un < u2 / (n - u2).

flagK / log B copy ProductBound.lean (flagB squared).
"""

from __future__ import annotations

import math
from fractions import Fraction
from math import gcd

import numpy as np


def flagB(n, r):
    if r == 0:
        return 0.0
    return (2.0 * r / ((n + 1.0) * (n + 1.0 - r))) ** 2


def flagC(n, r):
    return flagB(n, r + 1) - flagB(n, r)


def flagK(n):
    p = 1.0
    for r in range(n - 1):
        p *= flagC(n, r)
    return p


def logB_H0(n, H0):
    return -0.5 * n * (math.log(float(H0)) + math.log(flagK(n)))


CERT_H0 = {6: 101, 7: 157, 8: 228, 9: 316, 10: 416, 11: 530, 12: 659, 13: 802}


def lcm(a, b):
    return a * b // gcd(a, b)


def lcm_range(lo, hi):
    x = 1
    for i in range(lo, hi + 1):
        x = lcm(x, i)
    return x


def shapeQ(x):
    return 1 + 2 * x - x * x


def shape_factor(u):
    n = len(u)
    pq = pu = 1.0
    sW = 0.0
    for x in u:
        q = shapeQ(x)
        pq *= q
        pu *= x
        sW += (x * x) / q
    return pq * sW / (pu ** (2.0 / n))


def c1_cap(n, u2):
    den = n - 2.0 * u2
    if den <= 1e-12:
        return 0.0
    return min(u2 / den, 1.0 / (n - 2.0), u2)


def c2_cap(n, u2):
    den = n - u2
    if den <= 1e-12:
        return 0.0
    return min(u2 / den, c1_cap(n, u2))


def dist_to_int(x):
    return abs(x - round(x))


def lonely_at(u, tau, delta):
    for x in u:
        if dist_to_int(x * tau) < delta - 1e-14:
            return False
    return True


def two_scale(n, t, capfn=c1_cap):
    return np.array([1.0] + [t] * (n - 2) + [capfn(n, t)], dtype=float)


def clean_times(n, u2, un):
    """Finite Lean-friendly explicit times in units of 1/v1."""
    delta = 1.0 / (n + 1.0)
    alpha = (1.0 - delta) / u2
    k = int(round(alpha))
    times = {
        "mid_right": alpha,
        "k_minus_delta": k - delta,
        "k_plus_delta": k + delta,
        "km1_plus_delta": (k - 1) + delta,
        "kp1_minus_delta": (k + 1) - delta,
        "slow_left": delta / un,
        "half": 0.5,
    }
    return times, delta, alpha, k


def killed_by_clean(u):
    n = len(u)
    u2, un = float(u[1]), float(u[-1])
    if un <= 1e-15:
        return True, "degenerate"
    times, delta, _, _ = clean_times(n, u2, un)
    for name, tau in times.items():
        if tau <= 1e-15:
            continue
        if lonely_at(u, tau, delta):
            return True, name
    return False, None


def primes_upto(N):
    s = [True] * (N + 1)
    s[0] = s[1] = False
    for i in range(2, int(N ** 0.5) + 1):
        if s[i]:
            for j in range(i * i, N + 1, i):
                s[j] = False
    return [i for i, v in enumerate(s) if v]


PRIMES = primes_upto(8000)
FLOOR = {6: 41, 7: 47, 8: 53, 9: 53, 10: 53, 11: 53, 12: 79, 13: 83}


def greedy(need, floor):
    acc = 0.0
    ch = []
    for p in PRIMES:
        if p < floor:
            continue
        ch.append(p)
        acc += math.log(p)
        if acc >= need - 1e-12:
            break
    return ch


def min_shape(n, capfn, spread=False, grid=200):
    best = 1e18
    best_u = None
    nmid = n - 3
    for i2 in range(8, grid + 1):
        u2 = i2 / float(grid)
        ymax = capfn(n, u2)
        if ymax <= 1e-8:
            continue
        mids_choices = [u2]
        if spread:
            mids_choices = [
                u2,
                0.85 * u2 + 0.15 * ymax,
                0.6 * u2 + 0.4 * ymax,
                0.35 * u2 + 0.65 * ymax,
            ]
        for um in mids_choices:
            if um + 1e-12 < ymax or um - 1e-12 > u2:
                continue
            for f in (0.25, 0.5, 0.75, 0.9, 0.97, 1.0):
                un = max(1e-5, ymax * f)
                u = np.array([1.0, u2] + [um] * nmid + [un], dtype=float)
                val = shape_factor(u)
                if val < best:
                    best = val
                    best_u = u
    return best, best_u


def pair_ratio(n, u2, un, K, p2):
    """The 1-var pair contribution after substituting un(u2).

    Matches the role of hpair: larger inf ⇒ larger Cp ⇒ larger H0.
    Uses (∏q)^{1} (un un u2 u2)^{2K/n wait} — we just compare
    shapeQ(u2)^{nK-p2} * shapeQ(un)^{nK} / (u2^{4K-2p2} * un^{2K})
    which is what AM-GM wants lower-bounded.
    """
    if un <= 1e-15 or u2 <= 1e-15:
        return 0.0
    M = n * K
    q2 = shapeQ(u2)
    qn = shapeQ(un)
    return (q2 ** (M - p2) * qn ** M) / (u2 ** (4 * K - 2 * p2) * un ** (2 * K))


# (K, p2) from Lean certificates
LEAN_KP = {
    6: (3, 3),
    7: (5, 4),
    8: (5, 4),
    9: (5, 3),
    10: (6, 4),
    11: (6, 3),
    12: (7, 4),
    13: (7, 3),
}


def inf_pair(n, capfn, grid=400):
    K, p2 = LEAN_KP[n]
    best = 1e300
    at = None
    for i in range(8, grid):
        u2 = i / float(grid)
        un = capfn(n, u2)
        if un <= 1e-8:
            continue
        val = pair_ratio(n, u2, un, K, p2)
        if val < best:
            best = val
            at = (u2, un)
    return best, at, K, p2


def check_uniform_c2(n, grid=400):
    """Does un ≥ c2_cap imply a clean witness, on two-scale and mild spread?"""
    fails = []
    n_ok = 0
    for i2 in range(8, grid + 1):
        u2 = i2 / float(grid)
        cap = c2_cap(n, u2)
        c1 = c1_cap(n, u2)
        if cap <= 1e-8:
            continue
        # two-scale at and above C2 cap, still ≤ C1
        for un in (cap, 0.5 * cap + 0.5 * c1, c1):
            if un < cap - 1e-15:
                continue
            u = np.array([1.0, u2] + [u2] * (n - 3) + [un], dtype=float)
            dead, how = killed_by_clean(u)
            if dead:
                n_ok += 1
            else:
                fails.append(("two-scale", u2, un, u))
        # spread: second-slow at 0.6 u2 + 0.4 cap
        um = 0.6 * u2 + 0.4 * cap
        u = np.array([1.0, u2] + [um] * (n - 3) + [c1], dtype=float)
        dead, how = killed_by_clean(u)
        if dead:
            n_ok += 1
        else:
            fails.append(("spread", u2, c1, u))
    return n_ok, fails


def min_surviving(n, capfn, grid=120):
    """Min S among capfn-feasible two-scale shapes that survive clean times."""
    best = 1e18
    best_u = None
    n_surv = 0
    n_tot = 0
    for i2 in range(8, grid + 1):
        u2 = i2 / float(grid)
        ymax = capfn(n, u2)
        if ymax <= 1e-8:
            continue
        for f in np.linspace(0.2, 1.0, 9):
            un = max(1e-5, ymax * f)
            u = np.array([1.0, u2] + [u2] * (n - 3) + [un], dtype=float)
            n_tot += 1
            dead, _ = killed_by_clean(u)
            if dead:
                continue
            n_surv += 1
            val = shape_factor(u)
            if val < best:
                best = val
                best_u = u
    return best, best_u, n_surv, n_tot


def report(n):
    H0 = CERT_H0[n]
    lb = logB_H0(n, H0)
    L0 = math.log(lcm_range(2, n + 1))
    need = lb - L0
    g0 = greedy(need, FLOOR[n])
    print("=" * 72)
    print(f"n={n} k={n+1}  H0={H0}  logB={lb:.2f}  need={need:.2f}  "
          f"#p={len(g0)} pmax={g0[-1]}")

    S1, u1 = min_shape(n, c1_cap)
    S2, u2s = min_shape(n, c2_cap)
    print(f"  C1 min S={S1:.4f}  u2={u1[1]:.4f} un={u1[-1]:.5f}  capC1={c1_cap(n,u1[1]):.5f}")
    print(f"  C2 min S={S2:.4f}  u2={u2s[1]:.4f} un={u2s[-1]:.5f}  capC2={c2_cap(n,u2s[1]):.5f}")
    dead, how = killed_by_clean(u1)
    print(f"  C1 minimizer killed by clean time? {dead} ({how})")

    # two-scale ray C1
    n_kill = n_live = 0
    killers = {}
    for i in range(20, 400):
        t = i / 400.0
        u = two_scale(n, t, c1_cap)
        if u[-1] <= 1e-8:
            continue
        dead, how = killed_by_clean(u)
        if dead:
            n_kill += 1
            killers[how] = killers.get(how, 0) + 1
        else:
            n_live += 1
    print(f"  two-scale C1 ray: killed {n_kill} live {n_live}  by {killers}")

    n_ok, fails = check_uniform_c2(n)
    print(f"  uniform un≥c2_cap ⇒ clean witness: ok={n_ok} fails={len(fails)}")
    if fails[:3]:
        for tag, u2, un, u in fails[:3]:
            print(f"    FAIL {tag} u2={u2:.4f} un={un:.5f} u={np.round(u,4)}")

    p1, at1, K, p2 = inf_pair(n, c1_cap)
    p2v, at2, _, _ = inf_pair(n, c2_cap)
    ratio = p2v / p1
    # H0 scales as Cp^{1/(nK)} times other stuff; Cp scales with inf pair.
    # H0_new / H0_old ≈ ratio^{1/(nK)}
    boost = ratio ** (1.0 / (n * K))
    H0n = H0 * boost
    lbn = logB_H0(n, H0n)
    gn = greedy(lbn - L0, FLOOR[n])
    print(f"  pair inf C1={p1:.4e} at u2={at1[0]:.4f}")
    print(f"  pair inf C2={p2v:.4e} at u2={at2[0]:.4f}  ratio={ratio:.4f}")
    print(f"  H0 proxy {H0} → {H0n:.1f}  (×{boost:.4f})  "
          f"logB {lb:.2f} → {lbn:.2f} (Δ {lb-lbn:+.2f} nats)  "
          f"#p {len(g0)}→{len(gn)} pmax {g0[-1]}→{gn[-1]}")

    Sv, uv, ns, nt = min_surviving(n, c1_cap)
    print(f"  C1 two-scale surviving clean times: {ns}/{nt}  "
          f"minS={Sv if Sv<1e17 else 'empty'}"
          + (f" u2={uv[1]:.4f} un={uv[-1]:.5f}" if uv is not None else ""))


def main():
    print("C2 uniform cap un < u2/(n-u2) vs C1 un < u2/(n-2u2)\n")
    for n in (6, 7, 8, 9, 10, 11, 12, 13):
        report(n)
    print("\ndone")


if __name__ == "__main__":
    main()
