#!/usr/bin/env python3
"""Spike D-norm theorem: what is proved, what is empirical, nats if true.

The Euclidean flag uses |e+cv|_∞ ≤ ||e||₂ ≤ (1/2)√Σ t_j.
A D-norm splice is |e+cv|_∞ = D(e) ≤ ρ (1/2)√Σ t_j on the Babai box,
which scales prefix B_r by 1/ρ².

This file:
  1. Exact residual identity on the spike (the Lean lemma).
  2. max_i ||P_r e_i|| — proveable, but → 1 at high rank.
  3. LLL D-norm ρ on unscaled spike, Q-scaled spike, and C1-boundary.
  4. Random ONBs in v^⊥: is ρ ≤ 3/4 basis-independent?
  5. Nats / p_max if a uniform r≥2 bound held.
  6. Shape-factor headroom: spike-only K-gain vs a neighborhood.
"""
from __future__ import annotations

import itertools
import math
from math import gcd
import numpy as np


def delta(n, s):
    return 0.0 if s == 0 else s / ((n + 1.0) * (n + 1.0 - s))


def flagK(n):
    p = 1.0
    for r in range(n - 1):
        p *= 4 * (delta(n, r + 1) ** 2 - delta(n, r) ** 2)
    return p


def logB_H0(n, H0):
    return -0.5 * n * (math.log(H0) + math.log(flagK(n)))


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


def c1_ymax(n, u2):
    den = n - 2 * u2
    if den <= 1e-9:
        return 0.0
    return min(u2 / den, 1.0 / (n - 2.0), u2)


def min_shape_c1(n, return_u=False):
    best = 1e18
    best_u = None
    for i2 in range(8, 241):
        u2 = i2 / 240.0
        ymax = c1_ymax(n, u2)
        if ymax <= 1e-6:
            continue
        nmid = n - 3
        for f in (0.2, 0.5, 0.8, 0.9, 0.95, 1.0):
            un = max(1e-4, ymax * f)
            u = np.array([1.0, u2] + [u2] * nmid + [un], dtype=float)
            val = shape_factor(u)
            if val < best:
                best = val
                best_u = u
    if return_u:
        return best, best_u
    return best


def primes_upto(N):
    s = [True] * (N + 1)
    s[0] = s[1] = False
    for i in range(2, int(N ** 0.5) + 1):
        if s[i]:
            for j in range(i * i, N + 1, i):
                s[j] = False
    return [i for i, v in enumerate(s) if v]


PRIMES = primes_upto(8000)
FLOOR = {6: 41, 7: 47, 8: 53, 12: 79, 13: 83, 14: 83, 15: 89, 16: 97}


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


def gram_schmidt(B):
    n, d = B.shape
    Gs = np.zeros_like(B)
    t = np.zeros(d)
    for j in range(d):
        v = B[:, j].copy()
        for k in range(j):
            if t[k] > 1e-18:
                v = v - (np.dot(B[:, j], Gs[:, k]) / t[k]) * Gs[:, k]
        Gs[:, j] = v
        t[j] = np.dot(v, v)
    return Gs, t


def lll_reduce(B, delta=0.75, max_swaps=10000):
    B = np.array(B, dtype=float, copy=True)
    n, d = B.shape
    swaps = 0
    while True:
        Gs, t = gram_schmidt(B)
        for i in range(1, d):
            for j in range(i - 1, -1, -1):
                if t[j] < 1e-18:
                    continue
                mu = np.dot(B[:, i], Gs[:, j]) / t[j]
                q = round(mu)
                if q != 0:
                    B[:, i] = B[:, i] - q * B[:, j]
        Gs, t = gram_schmidt(B)
        swapped = False
        for i in range(d - 1):
            if t[i] < 1e-18:
                continue
            mu = np.dot(B[:, i + 1], Gs[:, i]) / t[i]
            if t[i + 1] < (delta - mu * mu) * t[i]:
                B[:, [i, i + 1]] = B[:, [i + 1, i]]
                swapped = True
                swaps += 1
                break
        if not swapped:
            return B
        if swaps > max_swaps:
            return B


def d_norm(e, v):
    """Exact min_c max_i |e_i + c v_i|: convex piecewise-linear, min at
    a coordinate zero or a two-coordinate sign crossing."""
    n = len(v)
    cs = [0.0]
    for i in range(n):
        if abs(v[i]) > 1e-15:
            cs.append(-e[i] / v[i])
    for i, j in itertools.combinations(range(n), 2):
        for s in (1.0, -1.0):
            den = v[i] - s * v[j]
            if abs(den) > 1e-15:
                cs.append((s * e[j] - e[i]) / den)
    return min(np.max(np.abs(e + c * v)) for c in cs)


def nats_from_rho_freeze(n, rho, freeze=2):
    d = n - 1
    Beu = [4 * delta(n, r + 1) ** 2 for r in range(d)]
    beta = []
    for r in range(d):
        if r < freeze:
            beta.append(Beu[r])
        else:
            beta.append(Beu[r] / (rho * rho))
    m = 0.0
    Bh = []
    for b in beta:
        m = max(m, b)
        Bh.append(m)
    ceu = [Beu[0]] + [Beu[i] - Beu[i - 1] for i in range(1, d)]
    cnew = [Bh[0]] + [Bh[i] - Bh[i - 1] for i in range(1, d)]
    if min(cnew) <= 0:
        return None
    peu = 1.0
    for x in ceu:
        peu *= x
    pnew = 1.0
    for x in cnew:
        pnew *= x
    return 0.5 * n * math.log(pnew / peu)


def projected_basis(v):
    n = len(v)
    N = np.dot(v, v)
    cols = []
    for i in range(n - 1):
        e = np.zeros(n)
        e[i] = 1.0
        cols.append(e - (v[i] / N) * v)
    return np.stack(cols, axis=1)


def prefix_d_rhos(v, rmax=8, corner_cap=12, q=None):
    """LLL then ρ_r = D(unscaled)/((1/2)√Σ t) on first r+1 GS vectors.

    If q is given, work in Q^{-1/2} coordinates (the ProductBound lattice):
    eS lives in scaled space; D is evaluated on evec_i = √q_i eS_i vs original v.
    """
    n = len(v)
    if q is None:
        B = projected_basis(v)
        unscale = np.ones(n)
        v_d = v
    else:
        # ProductBound lattice: columns π_{vS^⊥}(s · e_i), residual unscaled by √q.
        s = 1.0 / np.sqrt(q)
        vS = s * v
        N = np.dot(vS, vS)
        cols = []
        for i in range(n - 1):
            z = np.zeros(n)
            z[i] = s[i]
            cols.append(z - (np.dot(z, vS) / N) * vS)
        B = np.stack(cols, axis=1)
        unscale = np.sqrt(q)
        v_d = v
    B = lll_reduce(B)
    Gs, t = gram_schmidt(B)
    d = B.shape[1]
    out = []
    for r in range(0, min(rmax, d - 1) + 1):
        rr = r + 1
        eucl = 0.5 * math.sqrt(np.sum(t[:rr]))
        worst = 0.0
        if rr <= corner_cap:
            corners = itertools.product([-0.5, 0.5], repeat=rr)
        else:
            rng = np.random.default_rng(r + 17)
            corners = (rng.choice([-0.5, 0.5], size=rr) for _ in range(4096))
        for th in corners:
            eS = Gs[:, :rr] @ np.asarray(th, dtype=float)
            e_un = unscale * eS
            worst = max(worst, d_norm(e_un, v_d))
        rho = worst / eucl if eucl > 0 else float("nan")
        out.append((r, rho, worst, eucl, float(t[r])))
    return out, t


def q_allikvere(u):
    return 1.0 + 2.0 * u - u * u


def random_onb_rho(v, dim=3, trials=80, seed=0):
    """Worst D/((1/2)√Σ||g||²) over random ONBs of a dim-plane in v^⊥."""
    rng = np.random.default_rng(seed)
    n = len(v)
    N = np.dot(v, v)
    worst_rho = 0.0
    rhos = []
    for _ in range(trials):
        A = rng.normal(size=(n, dim))
        # project columns to v^⊥
        for j in range(dim):
            A[:, j] = A[:, j] - (np.dot(A[:, j], v) / N) * v
        # QR → ONB
        Q, _ = np.linalg.qr(A)
        Gs = Q[:, :dim]
        t = np.array([np.dot(Gs[:, j], Gs[:, j]) for j in range(dim)])
        eucl = 0.5 * math.sqrt(np.sum(t))
        worst = 0.0
        for th in itertools.product([-0.5, 0.5], repeat=dim):
            e = Gs @ np.asarray(th, dtype=float)
            worst = max(worst, d_norm(e, v))
        rho = worst / eucl
        rhos.append(rho)
        worst_rho = max(worst_rho, rho)
    return worst_rho, float(np.median(rhos)), float(np.mean(rhos))


def harmonic_rho_bound(n, t_slow, R):
    """Triangle bound: ||e'||_∞ ≤ H_R/2 on A_{n-2} simple-root GS, D ≤ H_R/2 + t/2."""
    N = 1.0 + (n - 1) * t_slow * t_slow
    t0 = (n - 1) * t_slow * t_slow / N
    H = sum(1.0 / k for k in range(1, R + 1))
    tsum = t0 + R + H
    return (H + t_slow) / math.sqrt(tsum)


def headroom_scan(n, samples=400, seed=1):
    """min S on C1 vs min S among 'spread' C1 shapes (slow-std/mean > 0.2)."""
    rng = np.random.default_rng(seed)
    best_all = 1e18
    best_spread = 1e18
    n_spread = 0
    for _ in range(samples):
        # ordered 1 ≥ u2 ≥ ... ≥ un > 0, then C1-cap un
        raw = rng.random(n - 1)
        raw.sort()
        u2to = raw[::-1]  # descending
        u2 = 0.15 + 0.7 * u2to[0]
        mids = 0.05 + u2 * u2to[1:]
        un_cap = c1_ymax(n, u2)
        if un_cap <= 1e-6:
            continue
        un = min(mids[-1], un_cap)
        u = np.array([1.0, u2, *mids[:-1], un])
        # reorder mids descending already
        S = shape_factor(u)
        best_all = min(best_all, S)
        slows = u[1:]
        rel = float(np.std(slows) / (np.mean(slows) + 1e-15))
        if rel > 0.2:
            n_spread += 1
            best_spread = min(best_spread, S)
    return best_all, best_spread, n_spread


def print_prime_row(k, logB, logB2, nats):
    n = k - 1
    L = math.log(lcm_range(2, n + 1))
    ch = greedy(logB - L, FLOOR[n])
    ch2 = greedy(max(logB2 - L, 0.01), FLOOR[n])
    d1 = (logB - L) - sum(math.log(p) for p in ch[:-1])
    print(f"  {k:3d} {logB:8.2f} {logB2:8.2f} {nats:7.2f} {len(ch):7d} {ch[-1]:6d} "
          f"{len(ch2):7d} {ch2[-1]:6d} {d1:10.2f}")


def main():
    ns = [6, 8, 12, 14, 16]

    print("=" * 72)
    print("0. Spike residual identity (Lean): e = a π(e0) + e', e'0=0")
    print("   ⇒ e_i - t e_0 = e'_i - a t, so D ≤ max_i |e'_i - a t|")
    print("=" * 72)
    for n in ns:
        t = 1.1 / n
        v = np.array([1.0] + [t] * (n - 1))
        N = np.dot(v, v)
        g0 = np.zeros(n)
        g0[0] = 1.0 - 1.0 / N
        g0[1:] = -t / N
        rng = np.random.default_rng(n)
        a = rng.normal()
        ep = np.zeros(n)
        ep[1:] = rng.normal(size=n - 1)
        ep[1:] -= ep[1:].mean()  # sum-slow = 0 ⇒ in H0
        e = a * g0 + ep
        lhs = e[1:] - t * e[0]
        rhs = ep[1:] - a * t
        print(f"  n={n}  max|lhs-rhs|={np.max(np.abs(lhs - rhs)):.2e}  "
              f"||g0||²={np.dot(g0, g0):.4f} vs (n-1)t²/N={(n-1)*t*t/N:.4f}")

    print("\n" + "=" * 72)
    print("1. LLL D-norm ρ on unscaled spike  (empirical theorem target)")
    print("=" * 72)
    spike_rhos = {}
    for n in ns:
        t = 1.1 / n
        v = np.array([1.0] + [t] * (n - 1))
        prefs, _ = prefix_d_rhos(v, rmax=min(8, n - 2))
        spike_rhos[n] = prefs
        print(f"\n  n={n} t={t:.4f}")
        print(f"    {'r':>3} {'ρ':>7} {'D':>8} {'eucl':>8}")
        for r, rho, D, eu, tr in prefs:
            print(f"    {r:3d} {rho:7.3f} {D:8.4f} {eu:8.4f}")

    print("\n" + "=" * 72)
    print("2. Same ρ on the Q-scaled lattice used by weighted_flag_bound")
    print("   and on the C1-minimizing shape (not the exact equal-slow spike)")
    print("=" * 72)
    for n in ns:
        S, u = min_shape_c1(n, return_u=True)
        v_c1 = u.copy()
        q = q_allikvere(u)
        t = 1.1 / n
        v_sp = np.array([1.0] + [t] * (n - 1))
        q_sp = q_allikvere(v_sp)
        print(f"\n  n={n}  C1 min S={S:.4f}  u_slow={np.round(u[1:4], 4)} ... un={u[-1]:.4f}")
        for label, v, qq in [
            ("spike Q-scaled", v_sp, q_sp),
            ("C1 Q-scaled", v_c1, q),
            ("C1 unscaled", v_c1, None),
        ]:
            prefs, _ = prefix_d_rhos(v, rmax=min(6, n - 2), q=qq)
            rh = ", ".join(f"{p[1]:.3f}" for p in prefs)
            print(f"    {label:<16} ρ[r=0..]={rh}")

    print("\n" + "=" * 72)
    print("3. Random ONB in v^⊥, rank 3 and 4: is ρ≤3/4 basis-independent?")
    print("=" * 72)
    for n in [6, 8, 12]:
        t = 1.1 / n
        v = np.array([1.0] + [t] * (n - 1))
        for dim in (3, 4):
            if dim >= n:
                continue
            w, med, mean = random_onb_rho(v, dim=dim, trials=60, seed=n + dim)
            print(f"  n={n} rank={dim}  worst ρ={w:.3f}  median={med:.3f}  mean={mean:.3f}")

    print("\n" + "=" * 72)
    print("4. Proveable triangle bound on A_{n-2} simple-root flag")
    print("   ρ ≤ (H_R + t) / √(t0 + R + H_R)   (too loose to splice)")
    print("=" * 72)
    print(f"  {'n':>3} {'R=2':>8} {'R=3':>8} {'R=5':>8} {'R=n-2':>8}")
    for n in ns:
        t = 1.1 / n
        row = [harmonic_rho_bound(n, t, R) for R in (2, 3, 5, n - 2)]
        print(f"  {n:3d} " + " ".join(f"{x:8.3f}" for x in row))

    print("\n" + "=" * 72)
    print("5. Nats if r=0,1 stay Euclidean and r≥2 uses a uniform ρ")
    print("=" * 72)
    rhos = [
        ("measured ~0.70 (LLL D-norm)", 0.70),
        ("3/4 = 0.75", 0.75),
        ("√(2/3)≈0.816", math.sqrt(2 / 3)),
        ("√(3/4)≈0.866", math.sqrt(0.75)),
        ("0.90", 0.90),
        ("0.95", 0.95),
    ]
    print(f"  {'ρ source':<32} " + " ".join(f"{'k='+str(n+1):>8}" for n in ns))
    nats_tbl = {}
    for freeze, tag in ((2, "freeze r<2"), (3, "freeze r<3 (C1)")):
        print(f"\n  [{tag}]")
        for name, rho in rhos:
            row = []
            for n in ns:
                nats = nats_from_rho_freeze(n, rho, freeze=freeze)
                row.append(nats)
                nats_tbl[(name, freeze, n)] = nats
            print(f"  {name:<32} " + " ".join(f"{x:8.2f}" if x else "     n/a" for x in row))

    print("\n" + "=" * 72)
    print("6. If that were a theorem: new log B and greedy p_max vs Q+C1")
    print("=" * 72)
    Sc = {n: min_shape_c1(n) for n in ns}
    header = (f"  {'k':>3} {'Q+C1':>8} {'new':>8} {'saved':>7} {'#p old':>7} {'pmax':>6} "
              f"{'#p new':>7} {'pmax':>6} {'drop1 old':>10}")
    for freeze, tag in ((2, "freeze r<2, spike LLL"), (3, "freeze r<3, C1-safe")):
        for name, _rho in rhos[:4]:
            print(f"\n  --- {tag}: {name} ---")
            print(header)
            for n in ns:
                nats = nats_tbl[(name, freeze, n)]
                if nats is None:
                    continue
                logB = logB_H0(n, Sc[n])
                print_prime_row(n + 1, logB, logB - nats, nats)

    print("\n" + "=" * 72)
    print("7. Shape-factor headroom: spike-only K-gain is eaten by nearby shapes")
    print("   nats of headroom ≈ (n/2) log(S_spread / S_C1)")
    print("=" * 72)
    for n in ns:
        S, u = min_shape_c1(n, return_u=True)
        Sa, Sp, nsp = headroom_scan(n)
        # also S of equal-slow unconstrained
        t = 1.1 / n
        u_eq = np.array([1.0] + [t] * (n - 1))
        Seq = shape_factor(u_eq)
        head_spread = 0.5 * n * math.log(Sp / S) if Sp < 1e17 else float("nan")
        print(f"  n={n}  S_C1={S:.4f}  S_eq-slow={Seq:.4f}  S_spread>0.2={Sp:.4f}  "
              f"headroom≈{head_spread:.2f} nats ({nsp} spread samples)")

    print("\n" + "=" * 72)
    print("8. 4/3 flagC ratio after freeze-2 boost (must hold to reuse prod lemma)")
    print("=" * 72)
    for n in ns:
        for rho in (0.70, 0.75, 0.816, 0.866):
            d = n - 1
            Beu = [4 * delta(n, r + 1) ** 2 for r in range(d)]
            B = [Beu[r] if r < 2 else Beu[r] / (rho * rho) for r in range(d)]
            m = 0.0
            Bh = []
            for b in B:
                m = max(m, b)
                Bh.append(m)
            c = [Bh[0]] + [Bh[i] - Bh[i - 1] for i in range(1, d)]
            ok = min(c) > 0
            ratio_ok = all(c[j + 1] + 1e-15 >= (4 / 3) * c[j] for j in range(d - 1))
            min_ratio = min(c[j + 1] / c[j] for j in range(d - 1) if c[j] > 0)
            print(f"  n={n} ρ={rho:.3f}  c>0={ok}  4/3={ratio_ok}  min c_{{j+1}}/c_j={min_ratio:.3f}")


if __name__ == "__main__":
    main()
