#!/usr/bin/env python3
"""Closed-form ρ bound on the explicit LLL GS flag of the spike lattice.

GS after π(e0): g_j on remaining slown is the star
  g_j[j] = (m-1)/m,  g_j[i>j] = -1/m,  m = n-j,  ||g_j||² = (m-1)/m.

max |e'| = (1/2) α(r),  α = 1 - 1/(n-r) + H_{n-1} - H_{n-r}.
D ≤ |e'| + t/2.  eucl = (1/2) √(t0 + r - (H_{n-1}-H_{n-r-1})).
"""
from __future__ import annotations
import math


def H(k: int) -> float:
    if k <= 0:
        return 0.0
    return sum(1.0 / i for i in range(1, k + 1))


def t0_of(n, t):
    N = 1.0 + (n - 1) * t * t
    return (n - 1) * t * t / N


def bound_rho(n, r, t):
    """Upper bound using D ≤ |e'| + t/2 on the worst A-star corner."""
    m = n - r
    alpha = 1.0 - 1.0 / m + H(n - 1) - H(m)
    emax = 0.5 * alpha
    D = emax + 0.5 * t
    t0 = t0_of(n, t)
    tsumA = r - (H(n - 1) - H(m - 1))
    eucl = 0.5 * math.sqrt(t0 + tsumA)
    return D / eucl, emax, D, eucl, alpha, tsumA, t0


def main():
    print("Closed-form triangle bound vs 3/4 on explicit spike LLL flag")
    print(f"{'n':>3} {'r':>3} {'t':>7} {'ρ_△':>7} {'emax':>7} {'eucl':>7} {'3/4?':>6}")
    worst = []
    for n in (6, 8, 12, 13, 14, 15, 16, 20):
        t = 1.1 / n
        for r in range(2, n - 1):
            rho, emax, D, eucl, alpha, tsumA, t0 = bound_rho(n, r, t)
            ok = rho <= 0.75 + 1e-12
            worst.append((rho, n, r, t))
            if r <= 6 or (not ok):
                print(f"{n:3d} {r:3d} {t:7.4f} {rho:7.4f} {emax:7.4f} {eucl:7.4f} "
                      f"{'OK' if ok else 'NO':>6}")
        print()
    w = max(worst)
    print(f"worst triangle bound: ρ={w[0]:.4f} at n={w[1]} r={w[2]}")

    print("\nC1-ish t = u2 from ~0.07 to 0.28, n=12, r≥3")
    n = 12
    for t in (0.05, 0.08, 0.10, 0.12, 0.15, 0.20, 0.25):
        for r in (3, 4, 5):
            rho, *_ = bound_rho(n, r, t)
            print(f"  t={t:.2f} r={r} ρ_△={rho:.4f} {'OK' if rho<=0.75 else 'NO'}")

    print("\nProveable uniform: max_r H-form without t (t=0, t0=0) — the A-star ℓ∞/ℓ2")
    print(f"{'n':>3} {'r':>3} {'ρ0':>7}")
    worst0 = 0
    for n in range(6, 21):
        for r in range(3, n - 1):
            rho, *_ = bound_rho(n, r, t=0.0)
            worst0 = max(worst0, rho)
            if n in (6, 12, 16) and r <= 5:
                print(f"{n:3d} {r:3d} {rho:7.4f}")
    print(f"worst t=0 r≥3: {worst0:.4f}")

    # Can we prove α/√(r - (H_{n-1}-H_{n-r-1})) ≤ 3/2  so ρ≤3/4 at t=0?
    # ρ = α / √(tsumA)  since D=α/2, eucl=(1/2)√tsumA, t0=0
    print("\nWant α / √tsumA ≤ 3/4 * 2?  ρ = α/√tsumA, want ≤ 0.75")
    print("  i.e. α ≤ 0.75 √tsumA")


if __name__ == "__main__":
    main()
