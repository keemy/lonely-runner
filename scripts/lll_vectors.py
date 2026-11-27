#!/usr/bin/env python3
"""What are the actual LLL vectors of π(ℤ^n) on the spike?"""
import numpy as np
import sys
sys.path.insert(0, "/Users/negative/workspace/lonely-runner/scripts")
from prove_rho import lll_reduce, gram_schmidt, babai_rho, d_norm
from zonotope_flag import spike_projected_basis


def main():
    for n in (6, 8, 12):
        t = 1.1 / n
        v, B0 = spike_projected_basis(n, t)
        print("=" * 72)
        print(f"n={n} t={t:.4f}  N={np.dot(v,v):.4f}")
        print("raw generators π(e_i):")
        np.set_printoptions(precision=3, suppress=True, linewidth=120)
        print(B0.T)
        B, tgs, mu = lll_reduce(B0)
        print("\nLLL basis (rows):")
        print(B.T)
        print("GS t", np.round(tgs, 4))
        print("|μ|", np.round(np.abs(np.tril(mu, -1)), 3))
        # integer combinations? solve B0 X = B
        # B = B0 @ U
        try:
            U = np.linalg.lstsq(B0, B, rcond=None)[0]
            print("U (B = B0 U), rounded:\n", np.round(U, 2))
        except Exception as e:
            print("U fail", e)
        Gs, t2, mu2 = gram_schmidt(B)
        print("\nGS vectors (rows):")
        print(Gs.T)
        for r in range(min(5, n - 1)):
            info = babai_rho(Gs, t2, v=v, r=r)
            print(f"  r={r} ρ_D={info['rho_D']:.4f} ρ_∞={info['rho_inf']:.4f}")


if __name__ == "__main__":
    main()
