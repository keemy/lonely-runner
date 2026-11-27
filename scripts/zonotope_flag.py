#!/usr/bin/env python3
"""Spike-case cube flag vs Euclidean Babai.

The Euclidean flag bounds the residual by ||e||_2. On the Allikvere spike
v = (1, t, ..., t), the body D is nearly a cube in the slow coordinates, so
the inequality that actually feeds the gap is

    δ < min_c ||e + c v||_∞   ≈   ||e_slow||_∞.

This file:
  1. Computes the aligned-cube product (every prefix uses max t_j > 4δ²)
     vs Euclidean ∏ 4(δ_{r+1}² - δ_r²). That is the nats IF the KZ frame
     is axis-aligned in the cube.
  2. Builds the actual projected lattice of ℤ^n onto v^⊥ for the spike,
     GS-orthogonalizes, and measures max_{|θ_j|≤1/2} D-norm / Euclidean
     residual. If this ratio is ≪ 1, the cube-flag is real on the spike.
  3. Checks 2D sign-guided reverse rounding vs nearest-plane.

Run: python3 scripts/zonotope_flag.py
"""
from __future__ import annotations

import math
import itertools
import numpy as np


def delta(n, s):
    if s == 0:
        return 0.0
    return s / ((n + 1.0) * (n + 1.0 - s))


def aligned_cube_nats(n):
    """t_r = 4 δ_{r+1}² vs Euclidean t_r = 4(δ_{r+1}² - δ_r²)."""
    d = n - 1
    logG = 0.0
    for r in range(d):
        d1 = delta(n, r)
        d2 = delta(n, r + 1)
        t_eu = 4.0 * (d2 * d2 - d1 * d1) if r > 0 else 4.0 * d2 * d2
        t_cu = 4.0 * d2 * d2
        logG += math.log(t_cu / t_eu)
    return 0.5 * n * logG, math.exp(logG)


def d_norm(e, v):
    """min_c max_i |e_i + c v_i|. 1-dimensional convex piecewise-linear."""
    # Candidate breakpoints: e_i + c v_i = ± (e_j + c v_j) or 0
    # Sample c on the interval that can help: c ~ -e_i/v_i
    cs = [-e[i] / v[i] for i in range(len(v)) if abs(v[i]) > 1e-15]
    # also midpoints
    grid = list(cs)
    for a, b in itertools.combinations(cs, 2):
        grid.append(0.5 * (a + b))
    grid.append(0.0)
    best = min(np.max(np.abs(e + c * v)) for c in grid)
    # refine around best c
    c0 = min(grid, key=lambda c: np.max(np.abs(e + c * v)))
    for dc in np.linspace(-1.0, 1.0, 21):
        # scale dc by typical |e|
        step = (np.max(np.abs(e)) + 1e-9) * dc * 0.1
        c = c0 + step
        best = min(best, np.max(np.abs(e + c * v)))
    return best


def gram_schmidt(B):
    """Columns of B are basis vectors. Return GS vectors as columns and t_j = ||gs||^2."""
    d = B.shape[1]
    Gs = np.zeros_like(B)
    t = np.zeros(d)
    for j in range(d):
        v = B[:, j].copy()
        for k in range(j):
            nsq = t[k]
            if nsq > 1e-18:
                v = v - (np.dot(B[:, j], Gs[:, k]) / nsq) * Gs[:, k]
        Gs[:, j] = v
        t[j] = np.dot(v, v)
    return Gs, t


def spike_projected_basis(n, t_slow):
    """Generators of proj_{v^⊥}(ℤ^n) as an (n) x (n-1) matrix in ℝ^n.

    Drop the last generator (linear dependence). Columns are proj(e_0),...,proj(e_{n-2}).
    """
    v = np.array([1.0] + [t_slow] * (n - 1), dtype=float)
    nv = np.dot(v, v)
    cols = []
    for i in range(n - 1):
        e = np.zeros(n)
        e[i] = 1.0
        cols.append(e - (v[i] / nv) * v)
    B = np.stack(cols, axis=1)
    return v, B


def max_residual_ratio(n, t_slow, corner_cap=14):
    """max_{θ ∈ {±1/2}^d} D-norm(GS θ) / (0.5 √(Σ t_j)), and vs ||e||_2."""
    v, B = spike_projected_basis(n, t_slow)
    Gs, t = gram_schmidt(B)
    d = B.shape[1]
    eucl_bound = 0.5 * math.sqrt(np.sum(t))
    # corners of the Babai box
    if d <= corner_cap:
        signs = itertools.product([-0.5, 0.5], repeat=d)
        n_corners = 2 ** d
    else:
        rng = np.random.default_rng(0)
        signs = [rng.choice([-0.5, 0.5], size=d) for _ in range(1 << corner_cap)]
        n_corners = 1 << corner_cap
    worst_d = 0.0
    worst_l2 = 0.0
    worst_sinf = 0.0
    for th in signs:
        th = np.asarray(th, dtype=float)
        e = Gs @ th
        dn = d_norm(e, v)
        l2 = float(np.linalg.norm(e))
        sinf = float(np.max(np.abs(e[1:])))  # slow coords
        worst_d = max(worst_d, dn)
        worst_l2 = max(worst_l2, l2)
        worst_sinf = max(worst_sinf, sinf)
    return {
        "t_slow": t_slow,
        "eucl_bound": eucl_bound,
        "worst_D": worst_d,
        "worst_l2": worst_l2,
        "worst_slow_linf": worst_sinf,
        "D_over_eucl": worst_d / eucl_bound if eucl_bound else float("nan"),
        "D_over_l2": worst_d / worst_l2 if worst_l2 else float("nan"),
        "slow_over_eucl": worst_sinf / eucl_bound if eucl_bound else float("nan"),
        "gs_t_sum": float(np.sum(t)),
        "n_corners": n_corners,
        "gs_t": t,
    }


def t0_allikvere(n):
    """Unconstrained H-minimizer is near equal slows. C1 pushes t0 up a bit.
    Use the numerical equal-middle minimizer: u2 ≈ argmin. A decent proxy is 0.22 (n=6)
    down to ~0.08 (n=14). Fit from earlier: unconstrained u2 ~ 1.1/n * something.
    We'll just scan t in a range.
    """
    return 1.1 / n


def sign_guided_2d(v, w, x):
    """Nearest last-plane, then the other integer on the first to min ℓ_∞."""
    # Solve x = a v + b w
    M = np.column_stack([v, w])
    try:
        coef = np.linalg.solve(M, x)
    except np.linalg.LinAlgError:
        return np.inf
    a, b = coef
    k2 = round(b)
    theta2 = b - k2
    # two choices for k1
    k1n = math.floor(a)
    best = np.inf
    for k1 in (k1n, k1n + 1):
        r = x - k1 * v - k2 * w
        best = min(best, np.max(np.abs(r)))
    # also try both k2 neighbors
    for k2b in (k2 - 1, k2, k2 + 1):
        for k1 in (k1n - 1, k1n, k1n + 1, k1n + 2):
            r = x - k1 * v - k2b * w
            best = min(best, np.max(np.abs(r)))
    return best


def nearest_plane_2d(v, w, x):
    M = np.column_stack([v, w])
    # GS
    g1 = v
    t1 = np.dot(g1, g1)
    g2 = w - (np.dot(w, g1) / t1) * g1
    # nearest plane last: project x onto g2
    # x = a1 v + a2 w; Babai on GS
    # residual after rounding both GS coeffs independently
    # Use integer coords of the original basis via solving then rounding last first
    try:
        coef = np.linalg.solve(M, x)
    except np.linalg.LinAlgError:
        return np.inf
    a, b = coef
    k2 = round(b)
    # update a after subtracting k2 w
    y = x - k2 * w
    # round v-coefficient of y
    # y ≈ a' v + 0*w, a' = (y · v_perp)
    k1 = round(np.linalg.solve(M, y)[0])
    r = x - k1 * v - k2 * w
    return float(np.max(np.abs(r)))


def lll_reduce(B, delta=0.75, max_swaps=10000):
    """LLL on columns of B (ambient ℝ^n). Size-reduce + Lovász swaps."""
    B = np.array(B, dtype=float, copy=True)
    n, d = B.shape
    swaps = 0
    while True:
        Gs, t = gram_schmidt(B)
        # size reduction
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
            # Lovász: t_{i+1} ≥ (δ - μ²) t_i
            if t[i + 1] < (delta - mu * mu) * t[i]:
                B[:, [i, i + 1]] = B[:, [i + 1, i]]
                swapped = True
                swaps += 1
                break
        if not swapped:
            return B
        if swaps > max_swaps:
            return B


def prefix_ratios(n, t_slow, rmax=None):
    """After LLL, ρ_r = max D-norm / (½√Σt) on the first r+1 GS vectors."""
    v, B = spike_projected_basis(n, t_slow)
    B = lll_reduce(B)
    Gs, t = gram_schmidt(B)
    d = B.shape[1]
    if rmax is None:
        rmax = d - 1
    out = []
    for r in range(0, min(rmax, d - 1) + 1):
        rr = r + 1  # number of GS vectors
        eucl = 0.5 * math.sqrt(np.sum(t[:rr]))
        worst = 0.0
        if rr <= 12:
            corners = itertools.product([-0.5, 0.5], repeat=rr)
        else:
            rng = np.random.default_rng(r + 7)
            corners = (rng.choice([-0.5, 0.5], size=rr) for _ in range(4096))
        for th in corners:
            th = np.asarray(th, dtype=float)
            e = Gs[:, :rr] @ th
            worst = max(worst, d_norm(e, v))
        rho = worst / eucl if eucl > 0 else float("nan")
        out.append((r, rho, worst, eucl, float(t[r])))
    return out, t


def nats_from_rhos(n, rhos):
    """Scale each prefix B_{r+1} by 1/ρ_r² and recompute ∏ c_r vs Euclidean flagK."""
    d = n - 1
    B_eu = [4.0 * delta(n, r + 1) ** 2 for r in range(d)]
    B_new = []
    for r in range(d):
        rho = rhos[r] if r < len(rhos) else rhos[-1]
        rho = max(rho, 1e-6)
        B_new.append(B_eu[r] / (rho * rho))
    # monotone prefixes
    m = 0.0
    Bh = []
    for b in B_new:
        m = max(m, b)
        Bh.append(m)
    c_eu = [B_eu[0]] + [B_eu[i] - B_eu[i - 1] for i in range(1, d)]
    c_new = [Bh[0]] + [Bh[i] - Bh[i - 1] for i in range(1, d)]
    if min(c_new) <= 0 or min(c_eu) <= 0:
        return None
    logG = sum(math.log(a / b) for a, b in zip(c_new, c_eu))
    return 0.5 * n * logG


def main():
    print("=" * 72)
    print("A. Aligned cube-flag vs Euclidean (IF KZ is cube-aligned)")
    print("=" * 72)
    print(f"  {'n':>3} {'k':>3} {'∏ ratio':>10} {'nats':>8}")
    for n in [6, 7, 8, 12, 13, 14, 15, 16]:
        nats, G = aligned_cube_nats(n)
        print(f"  {n:3d} {n+1:3d} {G:10.3e} {nats:8.2f}")

    print("\n" + "=" * 72)
    print("B. Spike lattice AFTER LLL: prefix ρ_r = D-norm / Euclidean Babai")
    print("=" * 72)
    for n in [6, 8, 10, 12]:
        t_slow = 1.1 / n
        prefs, tgs = prefix_ratios(n, t_slow)
        rhos = [p[1] for p in prefs]
        nats = nats_from_rhos(n, rhos)
        print(f"\n  n={n} t={t_slow:.4f}  LLL GS t[:4]={np.round(tgs[:4], 4)}  "
              f"spike-flag nats≈{nats}")
        print(f"    {'r':>3} {'ρ':>7} {'D':>8} {'eucl':>8} {'t_r':>8}")
        for r, rho, D, eu, tr in prefs:
            print(f"    {r:3d} {rho:7.3f} {D:8.4f} {eu:8.4f} {tr:8.4f}")

    print("\n" + "=" * 72)
    print("C. 2D reverse rounding vs nearest-plane on random bases")
    print("=" * 72)
    rng = np.random.default_rng(1)
    wins = 0
    n_trials = 400
    ratios = []
    for _ in range(n_trials):
        v = rng.normal(size=2)
        w = rng.normal(size=2)
        x = rng.normal(size=2)
        sg = sign_guided_2d(v, w, x)
        np_ = nearest_plane_2d(v, w, x)
        if sg <= np_ + 1e-12:
            wins += 1
        if np_ > 1e-15:
            ratios.append(sg / np_)
    print(f"  sign-guided ≤ nearest-plane on {wins}/{n_trials} random (x, basis)")
    print(f"  residual ratio sg/np: mean={np.mean(ratios):.3f}  min={np.min(ratios):.3f}  "
          f"p10={np.percentile(ratios,10):.3f}")

    print("\n" + "=" * 72)
    print("D. 2D: det / (2 λ1,∞ μ_∞) should be ≥ 1 (rectangle = 1)")
    print("=" * 72)
    # reuse a few random Minkowski-reduced-ish bases
    def lam1(B, R=6):
        m = np.inf
        for i in range(-R, R + 1):
            for j in range(-R, R + 1):
                if i == 0 and j == 0:
                    continue
                vec = i * B[:, 0] + j * B[:, 1]
                m = min(m, np.max(np.abs(vec)))
        return m

    def mu_est(B, grid=24):
        worst = 0.0
        for s in range(grid + 1):
            for t in range(grid + 1):
                x = (s / grid) * B[:, 0] + (t / grid) * B[:, 1]
                best = np.inf
                for i in range(-3, 4):
                    for j in range(-3, 4):
                        vec = x - i * B[:, 0] - j * B[:, 1]
                        best = min(best, np.max(np.abs(vec)))
                worst = max(worst, best)
        return worst

    vals = []
    for _ in range(80):
        B = rng.normal(size=(2, 2))
        if abs(np.linalg.det(B)) < 0.05:
            continue
        l1 = lam1(B)
        mu = mu_est(B)
        det = abs(np.linalg.det(B))
        vals.append(det / (2.0 * l1 * mu + 1e-18))
    print(f"  det/(2 λ μ) min={min(vals):.3f}  p10={np.percentile(vals,10):.3f}  "
          f"median={np.median(vals):.3f}  (rectangle = 1; <1 would kill the lemma)")


if __name__ == "__main__":
    main()
