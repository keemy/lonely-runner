#!/usr/bin/env python3
"""
Phase A falsification-first quantitative & mathematical probe for:
  Height-coupled real-variable L3 (v = (v_1, ..., v_{n-1}, p*w) with p > n+1,
  p nmid v_1..v_{n-1}*w, ML(v_1..v_{n-1}) >= 1/n, strict gap 1/(n(n+1)),
  and lonely-interval width / measure / sum(v_i) / H_0 / W-slice couplings)
  in the k = 18..21 regime (n = 17..20, p ~ 500..1000, prod v_i < exp(B)).

All interval-width and measure computations use exact rational arithmetic
(fractions.Fraction).
"""

from __future__ import annotations

import fractions
import math
import random
import re
from pathlib import Path
from typing import List, Sequence, Tuple

REPO = Path(__file__).resolve().parent.parent


def dist_to_int_frac(num: int, den: int) -> fractions.Fraction:
    r = num % den
    if 2 * r > den:
        r = den - r
    return fractions.Fraction(r, den)


def exact_ml(speeds: Sequence[int]) -> fractions.Fraction:
    """Exact maximum loneliness ML(v) = max_{t in [0,1)} min_i ||t * v_i||."""
    vs = sorted(set(abs(x) for x in speeds if x != 0))
    if not vs:
        return fractions.Fraction(1, 2)
    best = fractions.Fraction(0, 1)
    dens = set()
    for i, a in enumerate(vs):
        dens.add(2 * a)
        for j in range(i + 1, len(vs)):
            b = vs[j]
            dens.add(a + b)
            dens.add(b - a)
    for d in sorted(dens):
        for num in range(1, d):
            if math.gcd(num, d) != 1:
                continue
            cur = min(dist_to_int_frac(num * v, d) for v in vs)
            if cur > best:
                best = cur
    return best


def exact_lonely_intervals(
    speeds: Sequence[int], K: int
) -> List[Tuple[fractions.Fraction, fractions.Fraction]]:
    """
    Exact closed intervals in [0, 1] where min_i ||t * v_i|| >= 1/K.
    Computed via exact bad-interval union on [0, 1].
    """
    bad: List[Tuple[fractions.Fraction, fractions.Fraction]] = []
    for v in speeds:
        if v <= 0:
            continue
        for m in range(v + 1):
            lo = fractions.Fraction(m * K - 1, v * K)
            hi = fractions.Fraction(m * K + 1, v * K)
            if hi <= 0 or lo >= 1:
                continue
            bad.append(
                (max(fractions.Fraction(0, 1), lo), min(fractions.Fraction(1, 1), hi))
            )
    if not bad:
        return [(fractions.Fraction(0, 1), fractions.Fraction(1, 1))]
    bad.sort()
    merged: List[Tuple[fractions.Fraction, fractions.Fraction]] = []
    cur_lo, cur_hi = bad[0]
    for lo, hi in bad[1:]:
        if lo < cur_hi:
            if hi > cur_hi:
                cur_hi = hi
        else:
            merged.append((cur_lo, cur_hi))
            cur_lo, cur_hi = lo, hi
    merged.append((cur_lo, cur_hi))

    good: List[Tuple[fractions.Fraction, fractions.Fraction]] = []
    prev = fractions.Fraction(0, 1)
    for lo, hi in merged:
        if lo > prev or (lo == prev and prev > 0):
            good.append((prev, lo))
        prev = max(prev, hi)
    if prev < 1:
        good.append((prev, fractions.Fraction(1, 1)))
    return good


def interval_stats(
    ivs: Sequence[Tuple[fractions.Fraction, fractions.Fraction]]
) -> Tuple[int, fractions.Fraction, fractions.Fraction]:
    """Return (count, max_width, total_measure)."""
    if not ivs:
        z = fractions.Fraction(0, 1)
        return 0, z, z
    widths = [hi - lo for lo, hi in ivs]
    return len(ivs), max(widths), sum(widths, fractions.Fraction(0, 1))


def speed_weight(x: float) -> float:
    return 1.0 + 2.0 * x - x * x


def w_contrib(x: float) -> float:
    return (x * x) / speed_weight(x)


def section_1_tight_width_and_measure() -> None:
    print("=" * 78)
    print("SECTION 1: Exact w_max(v'; n+1) & mu(L(v'; n+1)) on Tight & Near-Tight Vectors")
    print("=" * 78)
    print(
        f"{'n':>3} {'K':>3} {'#iv':>4} {'w_max':>14} {'naive':>14} {'w/naive':>8} "
        f"{'2/(Kv_max)':>14} {'w/(2/Kv)':>9} {'mu(L)':>10} {'2/K':>10} {'mu/sum_v':>12}"
    )
    for n in [4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18]:
        K = n + 1
        v_prime = list(range(1, n))
        vmax = n - 1
        sum_v = sum(v_prime)
        ivs = exact_lonely_intervals(v_prime, K)
        cnt, wmax, mu = interval_stats(ivs)
        naive = fractions.Fraction(2, n * K * vmax)
        bad_vmax = fractions.Fraction(2, K * vmax)
        mu_over_sum = mu / sum_v
        # Verify exact formula w_max = 1 / ((n-1)(n+1)) for tight vector (1..n-1)
        exact_formula = fractions.Fraction(1, (n - 1) * (n + 1))
        assert wmax == exact_formula, f"Unexpected wmax at n={n}: {wmax} != {exact_formula}"
        print(
            f"{n:>3} {K:>3} {cnt:>4} {float(wmax):>14.6e} {float(naive):>14.6e} "
            f"{float(wmax / naive):>8.3f} {float(bad_vmax):>14.6e} "
            f"{float(wmax / bad_vmax):>9.4f} {float(mu):>10.6f} {2.0/K:>10.6f} "
            f"{float(mu_over_sum):>12.4e}"
        )

    print("\n--- Tight-vector exact interior swallowing by v_n = n at K = n+1 ---")
    for n in [4, 5, 6, 7, 8, 10, 12, 15]:
        K = n + 1
        v_prime = list(range(1, n))
        v_full = list(range(1, n + 1))
        ivs_full = exact_lonely_intervals(v_full, K)
        cnt, wmax, mu = interval_stats(ivs_full)
        phi_K = sum(1 for j in range(1, K) if math.gcd(j, K) == 1)
        assert cnt == phi_K and wmax == 0 and mu == 0, f"Unexpected full tight at n={n}: {ivs_full}"
        pts = [str(lo) for lo, _ in ivs_full[:6]]
        more = f" ... ({cnt} pts = phi({K}))" if cnt > 6 else f" ({cnt} pts = phi({K}))"
        print(f"  n={n:>2}, K={K:>2}: L(1..n; 1/{K}) = {pts}{more} (w_max=0, mu=0, interior 100% swallowed)")


def section_2_adversarial_width_and_counterexamples() -> None:
    print("\n" + "=" * 78)
    print("SECTION 2: Adversarial Min-Width Search & Real-Time Counterexamples")
    print("=" * 78)

    # 2A: Search for (n-1)-vectors v' with smallest ratio w_max(v'; n+1) / (2/(n(n+1) v_max'))
    print("--- 2A: Adversarial v' minimizing rho = w_max(v'; n+1) / [2/(n(n+1) v_max')] ---")
    rng = random.Random(20261209)
    for n in [5, 6, 7, 8]:
        K = n + 1
        best_rho = 1e9
        best_v: List[int] = []
        best_stats = None
        # Test structured candidates + random samples
        candidates: List[List[int]] = []
        # Scaled & shifted tight-like / no-small-speed candidates
        for a in range(1, 5):
            for b in range(a + 1, 20):
                if b - a + 1 == n - 1:
                    candidates.append(list(range(a, b + 1)))
        # Random subsets of [2..25] or [2..35]
        hi_lim = 22 if n <= 6 else 30
        for _ in range(1200):
            cand = sorted(rng.sample(range(2, hi_lim), n - 1))
            candidates.append(cand)
        # Also include subsets containing 1 with large gaps
        for _ in range(400):
            cand = sorted([1] + rng.sample(range(3, hi_lim + 6), n - 2))
            candidates.append(cand)

        for cand in candidates:
            vmax = cand[-1]
            ivs = exact_lonely_intervals(cand, K)
            cnt, wmax, mu = interval_stats(ivs)
            if cnt == 0:
                continue
            naive = fractions.Fraction(2, n * K * vmax)
            rho = float(wmax / naive)
            if rho < best_rho:
                best_rho = rho
                best_v = cand
                best_stats = (cnt, wmax, mu, naive)
        assert best_stats is not None
        cnt, wmax, mu, naive = best_stats
        # Also compute directional bound: 1/(n(n+1)) * (1/v_{n-1} + 1/v_{n-2})
        v1, v2 = best_v[-1], best_v[-2]
        dir_bound = fractions.Fraction(1, n * K) * (
            fractions.Fraction(1, v1) + fractions.Fraction(1, v2)
        )
        print(
            f"  n={n} (K={K}): v'={best_v}, #iv={cnt}, w_max={wmax} ({float(wmax):.5f}), "
            f"naive={naive} ({float(naive):.5f}), rho={best_rho:.3f}, "
            f"w_max/dir={float(wmax/dir_bound):.3f}, mu={float(mu):.5f} (2/K={2/K:.5f})"
        )

    # 2B: Real-time K = n counterexamples with v_n = p*w (p > K, p nmid v_1..v_{n-1}*w)
    # showing simultaneous multi-interval coverage & large v_n / v_max' ratios
    print("\n--- 2B: Exact Real-Time K = n Counterexamples (0 lonely times on R/Z) ---")
    known_ce = [
        (6, 11, [2, 5, 6, 8, 10, 11]),
        (7, 13, [2, 6, 7, 8, 10, 13, 14]),
    ]
    # Also search for K = 6, 7 counterexamples with v_n = p*w > v_max' maximizing v_n / v_max'
    # Take v' = [1, 2, 3, 4, 5] (K=6, n=6): L(1..5; 1/6) has 2 intervals at 1/6, 5/6? No, 1/6 has width 0!
    # Take v' with ML(v') > 1/K (so L(v'; 1/K) has positive measure & multiple intervals)
    # and v_n = p * w with p > K covering ALL intervals of L(v'; 1/K).
    for K, p, vec in known_ce:
        vp = [x for x in vec if x % p != 0]
        vn_list = [x for x in vec if x % p == 0]
        assert len(vn_list) == 1
        vn = vn_list[0]
        ml_vp = exact_ml(vp)
        assert ml_vp >= fractions.Fraction(1, K - 1), f"ML({vp})={ml_vp} < 1/{K-1}"
        ivs_vp = exact_lonely_intervals(vp, K)
        cnt_vp, wmax_vp, mu_vp = interval_stats(ivs_vp)
        ivs_all = exact_lonely_intervals(vec, K)
        assert len(ivs_all) == 0, f"Expected 0 lonely intervals for {vec} at K={K}"
        vmax_p = max(vp)
        bad_vn = fractions.Fraction(2, K * vn)
        print(
            f"  K={K}, p={p}, v={vec}: ML(v')={ml_vp}>=1/{K-1}, v_n={vn}, v_max'={vmax_p}, "
            f"ratio={vn/vmax_p:.3f}, L(v';1/{K}): {cnt_vp} ivs, w_max={wmax_vp} ({float(wmax_vp):.5f}), "
            f"mu={mu_vp} ({float(mu_vp):.5f}), 2/(K*v_n)={bad_vn} ({float(bad_vn):.5f}), L(v;1/{K})=EMPTY"
        )

    # Search for K=6, 7 with ML(v') >= 1/(K-1) (exact strict-gap hypothesis!) and v_n = p*w > v_max'
    print("\n--- 2C: Max ratio v_n / v_max' with ML(v') >= 1/(K-1), v_n = p*w (p > K), L(v;1/K)=EMPTY ---")
    for K, p_list in [(6, [7, 11, 13, 17, 19]), (7, [11, 13, 17, 19])]:
        best_ratio = 0.0
        best_ex = None
        for _ in range(3000):
            vp = sorted(rng.sample(range(1, 18), K - 1))
            vmax_p = vp[-1]
            # Fast pre-check: must have lonely point at 1/(K-1)
            if not exact_lonely_intervals(vp, K - 1):
                continue
            ivs_vp = exact_lonely_intervals(vp, K)
            if not ivs_vp:
                continue
            cnt_vp, wmax_vp, mu_vp = interval_stats(ivs_vp)
            if mu_vp <= 0:
                continue
            max_vn = int(fractions.Fraction(2, K) / wmax_vp) + 1
            for p in p_list:
                if any(x % p == 0 for x in vp):
                    continue
                for w in range(1, max_vn // p + 1):
                    if w % p == 0:
                        continue
                    vn = p * w
                    if vn <= vmax_p or vn in vp:
                        continue
                    if vn / vmax_p <= best_ratio:
                        continue
                    if not exact_lonely_intervals(vp + [vn], K):
                        ml_vp = exact_ml(vp)
                        assert ml_vp >= fractions.Fraction(1, K - 1)
                        best_ratio = vn / vmax_p
                        best_ex = (p, w, vn, vp, ml_vp, cnt_vp, wmax_vp, mu_vp)
        if best_ex is not None:
            p, w, vn, vp, ml_vp, cnt_vp, wmax_vp, mu_vp = best_ex
            print(
                f"  K={K}: p={p}, w={w}, v_n={vn}, v'={vp}, ML(v')={ml_vp}>=1/{K-1}, "
                f"ratio v_n/v_max'={best_ratio:.3f}, L(v';1/{K}) has {cnt_vp} ivs "
                f"(w_max={wmax_vp}={float(wmax_vp):.5f}, mu={mu_vp}={float(mu_vp):.5f}), L(v;1/{K})=EMPTY"
            )
        else:
            print(f"  K={K}: no random hit with v_n > v_max'")


def section_3_k18_k21_regime_inequalities() -> None:
    print("\n" + "=" * 78)
    print("SECTION 3: Exact Quantitative Regime Inequalities at k = 18..21 (M=2048, Q=256)")
    print("=" * 78)

    # Exact Wave 1 (M=2048, Q=256) baseLcm bounds from BOUNDS.md / RESULTS_wbounds_M1024.md
    regimes = [
        # (k, n, B_P, B_G, P_max_G_floor, P_max_G_q2_7c, baseLcm)
        (18, 17, 522.7510, 512.3971, 571, 719, 12252240),
        (19, 18, 607.7126, 592.8470, 643, 797, 232792560),
        (20, 19, 706.0742, 680.9709, 739, 919, 232792560),
        (21, 20, 815.2810, 780.7272, 839, 983, 232792560),
    ]

    print(
        f"{'k':>3} {'n':>3} {'B_G':>8} {'B_G/n':>7} {'ln(P_fl)':>8} {'ln(P_q2)':>8} "
        f"{'gap_nats':>9} {'v_geo / P_q2':>13} {'ln_vmax_L3':>11} {'ln_vmax_lac':>12}"
    )
    for k, n, B_P, B_G, P_fl, P_q2, baseLcm in regimes:
        ln_geo = B_G / n
        ln_P_fl = math.log(P_fl)
        ln_P_q2 = math.log(P_q2)
        gap_nats = ln_geo - ln_P_q2
        ratio_geo_P = math.exp(gap_nats)

        # Max-speed ceiling under prod v_i < exp(B_G):
        # 1) With ONLY v_n < n * v_{n-1}: worst case v_1=1..v_{n-2}=n-2, v_{n-1}=v_n/n
        #    => v_n^2 / n * (n-2)! < exp(B_G)
        ln_fact_nm2 = math.lgamma(n - 1)
        ln_vmax_L3 = 0.5 * (B_G + math.log(n) - ln_fact_nm2)

        # 2) With full multi-runner lacunary tail:
        #    For m = 1..M_max where M_max = (n-1)//2 (so 2m < n+1):
        #    v_{n-m+1} < C_m * v_{n-m}, where C_1 = n (direct) and C_m = (n-m+1)*(n+1)/(n+1-2m) for m >= 2.
        #    Worst case: v_1=1..v_{n-M_max-1}, and top M_max+1 speeds satisfy v_{n-m} >= v_n / prod_{j=1}^m C_j.
        #    Product of top (M_max+1) speeds >= v_n^{M_max+1} / prod_{m=1}^{M_max} prod_{j=1}^m C_j
        M_max = (n - 1) // 2
        Cs = [float(n)] + [
            (n - m + 1) * (n + 1) / (n + 1 - 2 * m) for m in range(2, M_max + 1)
        ]
        # sum_{m=1}^{M_max} sum_{j=1}^m ln C_j = sum_{j=1}^{M_max} (M_max - j + 1) * ln C_j
        ln_C_penalty = sum((M_max - j) * math.log(Cs[j]) for j in range(M_max))
        ln_fact_low = math.lgamma(n - M_max)  # (n - M_max - 1)!
        ln_vmax_lac = (B_G + ln_C_penalty - ln_fact_low) / (M_max + 1)

        print(
            f"{k:>3} {n:>3} {B_G:>8.2f} {ln_geo:>7.2f} {ln_P_fl:>8.2f} {ln_P_q2:>8.2f} "
            f"{gap_nats:>9.2f} {ratio_geo_P:>13.2e} {ln_vmax_L3:>11.2f} {ln_vmax_lac:>12.2f}"
        )

    print("\n--- Multi-prime p | v_max exclusion check (balanced-speed adversary) ---")
    for k, n, B_P, B_G, P_fl, P_q2, baseLcm in regimes:
        # Balanced adversary: all n speeds in [V, 2V] with prod v_i ~ exp(B_G)
        # D ~ exp(B_G) distributed evenly across n coordinates => R_i ~ exp(B_G / n)
        # v_n / v_{n-1} <= 2 << n (and even << 2/(1-2/K))
        ln_D_per_coord = B_G / n
        print(
            f"  k={k} (n={n}): balanced D^(1/n) = exp({ln_D_per_coord:.2f}) = {math.exp(ln_D_per_coord):.2e}; "
            f"L3 needs v_n >= {n}*v_{{n-1}} (ratio >= {n}), whereas balanced adversary has v_n/v_{{n-1}} ~ 1.00 "
            f"and w = v_n/p ~ {math.exp(ln_D_per_coord)/P_q2:.2e} at p={P_q2}."
        )


def section_4_w_slice_coupling_audit() -> None:
    print("\n" + "=" * 78)
    print("SECTION 4: Exact W-Slice Coupling Audit (totalW(u) vs BudgetTablesW17..20)")
    print("=" * 78)
    print(
        f"{'k':>3} {'n':>3} {'W_L3(1/n)':>11} {'W_lac(tail)':>12} {'W_hyp(1/2)':>11} "
        f"{'1st W_hi':>10} {'Peak W_hi range':>18} {'Slices killed':>14}"
    )
    for n in [17, 18, 19, 20]:
        k = n + 1
        # Exact totalW lower bound from v_n < n * v_{n-1} => u_1 > 1/n
        W_L3 = 0.5 + w_contrib(1.0 / n)

        # Full multi-runner lacunary tail lower bound on totalW(u)
        M_max = (n - 1) // 2
        Cs = [float(n)] + [
            (n - m + 1) * (n + 1) / (n + 1 - 2 * m) for m in range(2, M_max + 1)
        ]
        W_lac = 0.5
        u_cur = 1.0
        for c in Cs:
            u_cur /= c
            W_lac += w_contrib(u_cur)

        # Even hypothetical v_n < 2 * v_{n-1} => u_1 > 1/2
        W_hyp = 0.5 + w_contrib(0.5)

        # Read actual W_hi slices from LonelyRunner/Sieve/BudgetTablesW{n}.lean
        p = REPO / "LonelyRunner" / "Sieve" / f"BudgetTablesW{n}.lean"
        txt = p.read_text()
        w_his_str = re.findall(r"W_hi\s*=\s*([0-9]+(?:/[0-9]+)?)", txt)
        w_his = [float(fractions.Fraction(s)) for s in w_his_str]
        first_whi = min(w_his) if w_his else float("nan")
        # Fine-step (1/16) slices indicate the peak/binding W region
        w_sorted = sorted(set(w_his))
        fine = [
            w_sorted[i]
            for i in range(1, len(w_sorted))
            if abs((w_sorted[i] - w_sorted[i - 1]) - 1 / 16) < 1e-9
        ]
        peak_str = f"[{min(fine):.3f}, {max(fine):.3f}]" if fine else "n/a"
        killed = sum(1 for w in w_sorted if w <= W_lac)
        print(
            f"{k:>3} {n:>3} {W_L3:>11.6f} {W_lac:>12.6f} {W_hyp:>11.6f} "
            f"{first_whi:>10.4f} {peak_str:>18} {killed:>6}/{len(w_sorted):<7}"
        )


def main() -> None:
    section_1_tight_width_and_measure()
    section_2_adversarial_width_and_counterexamples()
    section_3_k18_k21_regime_inequalities()
    section_4_w_slice_coupling_audit()
    print("\n" + "=" * 78)
    print("VERDICT: NO-GO (0 nats reduction at k=18..21; 0 top primes eliminated)")
    print("=" * 78)


if __name__ == "__main__":
    main()
