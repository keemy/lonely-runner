#!/usr/bin/env python3
"""Can ρ ≤ 3/4 be proved on LLL prefixes of A_m (the spike complement)?

ProductBound's 'KZ' is Lovász t_{j+1} ≥ (3/4) t_j plus a shortest-first vector.
On the spike, that vector is π(e0); the rest is LLL of A_{n-2}.

The simple-root chain is NOT size-reduced (|μ32|=2/3). After LLL the
harmonic pile-up should drop. This file:

  1. LLL-reduces A_m and measures Babai ℓ∞/ℓ2 and spike D-norm ρ.
  2. Enumerates rank-3 root configurations (A3 path, star, A2+A1, A1³).
  3. Mixes in g0 = π(e0) as the first vector (the actual prefix r≥3).
  4. Searches for a counterexample to ρ ≤ 3/4 (and to 0.80, 0.82, …).
"""
from __future__ import annotations

import itertools
import math
import numpy as np


def gram_schmidt(B):
    n, d = B.shape
    Gs = np.zeros_like(B)
    t = np.zeros(d)
    mu = np.zeros((d, d))
    for j in range(d):
        v = B[:, j].copy()
        for k in range(j):
            if t[k] > 1e-18:
                mu[j, k] = np.dot(B[:, j], Gs[:, k]) / t[k]
                v = v - mu[j, k] * Gs[:, k]
        Gs[:, j] = v
        t[j] = np.dot(v, v)
    return Gs, t, mu


def lll_reduce(B, delta=0.75, max_swaps=20000):
    B = np.array(B, dtype=float, copy=True)
    n, d = B.shape
    swaps = 0
    while True:
        Gs, t, mu = gram_schmidt(B)
        for i in range(1, d):
            for j in range(i - 1, -1, -1):
                if t[j] < 1e-18:
                    continue
                q = round(mu[i, j])
                if q != 0:
                    B[:, i] = B[:, i] - q * B[:, j]
                    Gs, t, mu = gram_schmidt(B)
        swapped = False
        Gs, t, mu = gram_schmidt(B)
        for i in range(d - 1):
            if t[i] < 1e-18:
                continue
            if t[i + 1] < (delta - mu[i + 1, i] ** 2) * t[i]:
                B[:, [i, i + 1]] = B[:, [i + 1, i]]
                swapped = True
                swaps += 1
                break
        if not swapped:
            return B, t, mu
        if swaps > max_swaps:
            return B, t, mu


def d_norm(e, v):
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
    return min(float(np.max(np.abs(e + c * v))) for c in cs)


def babai_rho(Gs, t, v=None, r=None):
    """max D (or ℓ∞ if v is None) / ((1/2)√Σ t) on corners of prefix r+1."""
    d = Gs.shape[1]
    if r is None:
        r = d - 1
    rr = r + 1
    eucl = 0.5 * math.sqrt(float(np.sum(t[:rr])))
    worst_d = 0.0
    worst_inf = 0.0
    n_amb = Gs.shape[0]
    for th in itertools.product([-0.5, 0.5], repeat=rr):
        e = Gs[:, :rr] @ np.asarray(th, dtype=float)
        worst_inf = max(worst_inf, float(np.max(np.abs(e))))
        if v is None:
            worst_d = worst_inf
        else:
            worst_d = max(worst_d, d_norm(e, v))
    return {
        "rho_D": worst_d / eucl if eucl else float("nan"),
        "rho_inf": worst_inf / eucl if eucl else float("nan"),
        "D": worst_d,
        "linf": worst_inf,
        "eucl": eucl,
        "t": t[:rr].copy(),
    }


def A_star_basis(m):
    """Star basis of A_m in ℝ^{m+1}: w_i = e_i - e_m, i=0..m-1. Rank m."""
    amb = m + 1
    cols = []
    for i in range(m):
        w = np.zeros(amb)
        w[i] = 1.0
        w[m] = -1.0
        cols.append(w)
    return np.stack(cols, axis=1)


def A_path_basis(m):
    """Simple roots of A_m: e_i - e_{i+1}, i=0..m-1."""
    amb = m + 1
    cols = []
    for i in range(m):
        w = np.zeros(amb)
        w[i] = 1.0
        w[i + 1] = -1.0
        cols.append(w)
    return np.stack(cols, axis=1)


def embed_in_spike(B_slow, n, t_slow):
    """Place an A_{n-2} basis in H0 ⊂ ℝ^n (fast coord 0), prepend π(e0)."""
    v = np.zeros(n)
    v[0] = 1.0
    v[1:] = t_slow
    N = np.dot(v, v)
    g0 = np.zeros(n)
    g0[0] = 1.0 - 1.0 / N
    g0[1:] = -t_slow / N
    # B_slow is (n-1) x (n-2) in slow coordinates
    nslow, rA = B_slow.shape
    assert nslow == n - 1
    cols = [g0]
    for j in range(rA):
        w = np.zeros(n)
        w[1:] = B_slow[:, j]
        cols.append(w)
    B = np.stack(cols, axis=1)
    return v, B


def config_rank3():
    """Four isometry types of 3 roots in A_m (m≥3), in ℝ^4 (A3 ambient)."""
    e = np.eye(4)
    path = np.stack([e[0] - e[1], e[1] - e[2], e[2] - e[3]], axis=1)
    star = np.stack([e[0] - e[1], e[0] - e[2], e[0] - e[3]], axis=1)
    a2a1 = np.stack([e[0] - e[1], e[1] - e[2], e[0] - e[3]], axis=1)  # wait last should be disjoint
    # A2+A1: (e0-e1, e1-e2) and (e2-e3) share a vertex — that's a path.
    # True A2+A1: (e0-e1, e1-e2) and (e3-e4) need ℝ^5.
    e5 = np.eye(5)
    a2a1 = np.stack([e5[0] - e5[1], e5[1] - e5[2], e5[3] - e5[4]], axis=1)
    a1_3 = np.stack([e5[0] - e5[1], e5[2] - e5[3], np.zeros(5)], axis=1)
    # A1^3 needs 6 coords
    e6 = np.eye(6)
    a1_3 = np.stack([e6[0] - e6[1], e6[2] - e6[3], e6[4] - e6[5]], axis=1)
    return {
        "A3 path": path,
        "A3 star": star,
        "A2+A1": a2a1,
        "A1^3": a1_3,
    }


def pad_to_n_slow(B, n_slow):
    """Pad ambient of B (rows) to n_slow with zeros."""
    amb, d = B.shape
    if amb == n_slow:
        return B
    out = np.zeros((n_slow, d))
    out[:amb, :] = B
    return out


def lovasz_ok(t, mu, delta=0.75):
    d = len(t)
    for i in range(d - 1):
        if t[i + 1] + 1e-12 < (delta - mu[i + 1, i] ** 2) * t[i]:
            return False
    for i in range(d):
        for j in range(i):
            if abs(mu[i, j]) > 0.5 + 1e-9:
                return False
    return True


def main():
    print("=" * 72)
    print("A. Simple-root chain vs LLL of A_m: ℓ∞/ℓ2 on Babai prefixes")
    print("=" * 72)
    for m in (3, 4, 6, 10, 14):
        for name, raw in [("path", A_path_basis(m)), ("star", A_star_basis(m))]:
            B, t, mu = lll_reduce(raw)
            Gs, t2, mu2 = gram_schmidt(B)
            print(f"\n  A_{m} {name}  Lovász/size-red={lovasz_ok(t2, mu2)}  "
                  f"t={np.round(t2, 3)}")
            print(f"    {'r':>3} {'ρ_∞':>7} {'ℓ∞':>7} {'eucl':>7}")
            for r in range(min(m, 6)):
                info = babai_rho(Gs, t2, v=None, r=r)
                print(f"    {r:3d} {info['rho_inf']:7.3f} {info['linf']:7.3f} {info['eucl']:7.3f}")

    print("\n" + "=" * 72)
    print("B. Rank-3 root types AFTER LLL: is ρ_∞ ≤ 3/4?")
    print("=" * 72)
    for name, B0 in config_rank3().items():
        B, t, mu = lll_reduce(B0)
        Gs, t2, mu2 = gram_schmidt(B)
        info = babai_rho(Gs, t2, v=None)
        print(f"  {name:<10} Lovász={lovasz_ok(t2, mu2)} t={np.round(t2, 3)}  "
              f"ρ_∞={info['rho_inf']:.4f}  ℓ∞={info['linf']:.4f} eucl={info['eucl']:.4f}  "
              f"|μ|max={np.max(np.abs(np.tril(mu2,-1))):.3f}")

    print("\n" + "=" * 72)
    print("C. g0 ⊕ LLL(A_{n-2}) on the spike: D-norm ρ for prefixes r≥3")
    print("   (this is the C1-safe theorem target if C1 ≈ spike)")
    print("=" * 72)
    worst = {}
    for n in (6, 8, 12, 14, 16):
        t_slow = 1.1 / n
        for Akind, ctor in [("path", A_path_basis), ("star", A_star_basis)]:
            Bslow, _, _ = lll_reduce(ctor(n - 2))
            v, B = embed_in_spike(Bslow, n, t_slow)
            # already LLL on A; g0 is shorter so the stacked basis may need LLL again
            B, t, mu = lll_reduce(B)
            Gs, t2, mu2 = gram_schmidt(B)
            print(f"\n  n={n} t={t_slow:.4f} A={Akind}  Lovász={lovasz_ok(t2, mu2)}  "
                  f"t[:5]={np.round(t2[:5], 3)}")
            print(f"    {'r':>3} {'ρ_D':>7} {'ρ_∞':>7}  {'3/4?':>5}")
            for r in range(min(n - 1, 8)):
                info = babai_rho(Gs, t2, v=v, r=r)
                ok = info["rho_D"] <= 0.75 + 1e-9
                key = (n, Akind, r)
                worst[key] = info["rho_D"]
                mark = "OK" if ok else "NO"
                if r >= 3 or info["rho_D"] > 0.75:
                    print(f"    {r:3d} {info['rho_D']:7.3f} {info['rho_inf']:7.3f}  {mark:>5}")

    print("\n" + "=" * 72)
    print("D. Worst ρ_D at r≥3 over the scan  (need this ≤ 3/4)")
    print("=" * 72)
    for rmin in (2, 3):
        xs = [rho for (n, k, r), rho in worst.items() if r >= rmin]
        print(f"  r≥{rmin}: max ρ_D={max(xs):.4f}  min={min(xs):.4f}")

    print("\n" + "=" * 72)
    print("E. Random LLL of π(ℤ^n) for a C1 integer-like v  (perturb last slow)")
    print("=" * 72)
    rng = np.random.default_rng(0)
    hits = []
    for n in (6, 8, 12, 14):
        # C1-ish real v
        u2 = 1.1 / n
        un = u2 / (n - 2 * u2)
        v = np.array([1.0, u2] + [u2] * (n - 3) + [un])
        # projected integer generators
        N = np.dot(v, v)
        cols = []
        for i in range(n - 1):
            e = np.zeros(n)
            e[i] = 1.0
            cols.append(e - (v[i] / N) * v)
        B0 = np.stack(cols, axis=1)
        B, t, mu = lll_reduce(B0)
        Gs, t2, mu2 = gram_schmidt(B)
        print(f"\n  n={n} C1 v_slow={np.round(v[1:], 4)}")
        for r in range(min(n - 1, 7)):
            info = babai_rho(Gs, t2, v=v, r=r)
            hits.append((n, r, info["rho_D"]))
            if r >= 2:
                mark = "OK" if info["rho_D"] <= 0.75 + 1e-9 else "NO"
                print(f"    r={r} ρ_D={info['rho_D']:.4f} ρ_∞={info['rho_inf']:.4f} {mark}")

    print("\n" + "=" * 72)
    print("F. Stress: random ONB is not the question; random LLL of A_m embeddings")
    print("   (isometrically embed A3 into A_m in random coordinate sets)")
    print("=" * 72)
    e = np.eye(12)
    types_fail = []
    for trial in range(40):
        idx = rng.permutation(12)[:6]
        # random 3 pairwise diffs among 6 coords
        pairs = [(0, 1), (1, 2), (2, 3)]
        cols = []
        # shuffle a path on random coords
        c = rng.permutation(12)[:4]
        B0 = np.stack([e[c[0]] - e[c[1]], e[c[1]] - e[c[2]], e[c[2]] - e[c[3]]], axis=1)
        B, t, mu = lll_reduce(B0)
        Gs, t2, mu2 = gram_schmidt(B)
        if not lovasz_ok(t2, mu2):
            continue
        info = babai_rho(Gs, t2, v=None)
        if info["rho_inf"] > 0.75 + 1e-9:
            types_fail.append(info["rho_inf"])
    print(f"  40 random A3-path embeddings: n_fail ρ_∞>3/4 = {len(types_fail)}"
          f"  max={max(types_fail) if types_fail else 'none'}")

    # also star embeddings
    types_fail = []
    for trial in range(40):
        c = rng.permutation(12)[:4]
        B0 = np.stack([e[c[0]] - e[c[1]], e[c[0]] - e[c[2]], e[c[0]] - e[c[3]]], axis=1)
        B, t, mu = lll_reduce(B0)
        Gs, t2, mu2 = gram_schmidt(B)
        info = babai_rho(Gs, t2, v=None)
        if info["rho_inf"] > 0.75 + 1e-9:
            types_fail.append(info["rho_inf"])
    print(f"  40 random A3-star embeddings: n_fail ρ_∞>3/4 = {len(types_fail)}"
          f"  max={max(types_fail) if types_fail else 'none'}")


if __name__ == "__main__":
    main()
