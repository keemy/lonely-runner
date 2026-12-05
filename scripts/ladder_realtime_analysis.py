#!/usr/bin/env python3
"""Continuous real-time analysis of |D_16_wits| = 0 dyadic ladder survivors.

Reads floor survivor dumps from `ideas/floor/*.txt` (focusing on k=20 p=127
and k=21 p=211) and analyzes the continuous real-time interval structure on R/Z
off the 1/p modular grid:

1. D_16 continuous lonely intervals R_D16 = { r in [0, 1) : ||r * w_i|| >= 1/K }
   for w_i = (v_i % 16p)//16, v_i//16, and min(v_i, q - v_i)//16:
   interval counts, total measure, max/min width vs 1/p, simplest rational in
   R_D16, and 1/(c*p) grid hit counts.
2. CRT shift coverage t = (s + r)/16 (s in Z_16) and full-vector real-time
   witnesses across all distinct |D_16_wits| = 0 survivors (midpoint sweep) and
   exact full-vector interval intersections (sample): fraction with genuine
   real-time witnesses, total witness measure, and minimal rational denominator
   min_Q.
3. Lift-constraint experiments:
   - Unlifted D_16 + lifted E_16 (v_2=3 runner u_4 = v_4 + m*q): max R_D16
     midpoint coverage over m in [0, 1999].
   - Actual lifted survivors (x2 / x5+W) where D_16 also lifts: verifying
     R_D16(u) and full-vector real-time witnesses on R/Z.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import math
import time
from typing import Dict, Iterable, List, Sequence, Tuple

import ladder_analysis as la

Interval = Tuple[int, int, int, int]  # (a_num, a_den, b_num, b_den) with den > 0

DEFAULT_FILES = [
    "ideas/floor/k20_l16.txt",
    "ideas/floor/k20_b.txt",
    "ideas/floor/k20_c.txt",
    "ideas/floor/k21_a.txt",
    "ideas/floor/k21_b.txt",
]

PRIMARY_KEYS = [
    (19, 127, 16),
    (19, 127, 32),
    (19, 127, 48),
    (20, 211, 16),
    (20, 211, 32),
]


def _max_frac(n1: int, d1: int, n2: int, d2: int) -> Tuple[int, int]:
    return (n1, d1) if n1 * d2 >= n2 * d1 else (n2, d2)


def _min_frac(n1: int, d1: int, n2: int, d2: int) -> Tuple[int, int]:
    return (n1, d1) if n1 * d2 <= n2 * d1 else (n2, d2)


def good_intervals_for_speed(w: int, K: int, intervals: Sequence[Interval]) -> List[Interval]:
    """Intersect `intervals` with { r in [0, 1] : ||r * w|| >= 1/K } exactly."""
    out: List[Interval] = []
    Kw = K * w
    for an, ad, bn, bd in intervals:
        # ((k+1)*K - 1) / Kw >= an / ad  <=>  k >= ceil((an*Kw - (K-1)*ad) / (K*ad))
        x_min = an * Kw - (K - 1) * ad
        y_min = K * ad
        k_min = (x_min + y_min - 1) // y_min
        if k_min < 0:
            k_min = 0
        # (k*K + 1) / Kw <= bn / bd  <=>  k <= floor((bn*Kw - bd) / (K*bd))
        k_max = (bn * Kw - bd) // (K * bd)
        if k_max > w - 1:
            k_max = w - 1
        for k in range(k_min, k_max + 1):
            nan, nad = _max_frac(an, ad, k * K + 1, Kw)
            nbn, nbd = _min_frac(bn, bd, (k + 1) * K - 1, Kw)
            if nan * nbd <= nbn * nad:
                out.append((nan, nad, nbn, nbd))
    return out


def lonely_intervals(
    speeds: Iterable[int],
    K: int,
    init: Sequence[Interval] | None = None,
) -> List[Interval]:
    """Exact breakpoint-free closed intervals in [0, 1] where ||t * w|| >= 1/K."""
    ivs: List[Interval] = [(0, 1, 1, 1)] if init is None else list(init)
    for w in sorted(set(speeds)):
        if w <= 0:
            continue
        ivs = good_intervals_for_speed(w, K, ivs)
        if not ivs:
            return []
    return ivs


def simplest_rational_in(iv: Interval) -> Fraction:
    """Return the rational with smallest positive denominator in closed interval `iv`."""
    an, ad, bn, bd = iv
    a = Fraction(an, ad)
    b = Fraction(bn, bd)
    if a == b:
        return a
    c1 = math.ceil(a)
    if c1 <= b:
        return Fraction(c1)
    p0, q0 = 0, 1
    p1, q1 = 1, 0
    x, y = a, b
    while True:
        fx = math.floor(x)
        fy = math.floor(y)
        if fx != fy:
            if x == fx:
                return Fraction(p1 * fx + p0, q1 * fx + q0)
            return Fraction(p1 * (fx + 1) + p0, q1 * (fx + 1) + q0)
        p2 = p1 * fx + p0
        q2 = q1 * fx + q0
        p0, q0 = p1, q1
        p1, q1 = p2, q2
        rx = x - fx
        ry = y - fy
        if rx == 0:
            return a
        x, y = Fraction(1, ry), Fraction(1, rx)


def iv_width(iv: Interval) -> float:
    an, ad, bn, bd = iv
    return (bn * ad - an * bd) / (ad * bd)


def iv_midpoint_int(iv: Interval) -> Tuple[int, int]:
    """Exact midpoint (num, den) of `iv` without Fraction gcd overhead."""
    an, ad, bn, bd = iv
    return an * bd + bn * ad, 2 * ad * bd


def gap_real_int(K: int, num: int, den: int, v: int) -> bool:
    rem = (num * v) % den
    d = rem if rem <= den - rem else den - rem
    return K * d >= den


def has_d16_grid_witness(v: Sequence[int], n: int, p: int) -> bool:
    d16 = [x for x in v if x % 16 == 0]
    return any(all(la.gap_holds(n, a, p, x) for x in d16) for a in range(p))


def grid_hits_in_intervals(ivs: Sequence[Interval], q_grid: int) -> int:
    hits = 0
    for an, ad, bn, bd in ivs:
        # ceil(an*q_grid / ad) .. floor(bn*q_grid / bd)
        k_min = (an * q_grid + ad - 1) // ad
        k_max = (bn * q_grid) // bd
        if k_min <= k_max:
            hits += k_max - k_min + 1
    return hits


def analyze_d16_projection(
    label: str,
    d16_multisets: Dict[Tuple[int, ...], int],
    n: int,
    p: int,
) -> Dict[Tuple[int, ...], List[Interval]]:
    K = n + 1
    cache: Dict[Tuple[int, ...], List[Interval]] = {}
    has_iv_vecs = 0
    tot_vecs = sum(d16_multisets.values())
    iv_counts: List[int] = []
    tot_meas: List[float] = []
    max_ws: List[float] = []
    min_ws: List[float] = []
    simp_denoms: List[int] = []
    cp_summary: Dict[int, List[int]] = {c: [] for c in (1, 2, 3, 4, 5, 6)}

    for D, mult in d16_multisets.items():
        ivs = lonely_intervals(D, K)
        cache[D] = ivs
        if ivs:
            has_iv_vecs += mult
            iv_counts.append(len(ivs))
            ws = [iv_width(iv) for iv in ivs]
            tot_meas.append(sum(ws))
            max_ws.append(max(ws))
            min_ws.append(min(ws))
            simp = min((simplest_rational_in(iv) for iv in ivs), key=lambda r: (r.denominator, r.numerator))
            simp_denoms.append(simp.denominator)
            for c in (1, 2, 3, 4, 5, 6):
                cp_summary[c].append(grid_hits_in_intervals(ivs, c * p))

    cp_str = ", ".join(
        f"{c}p:{min(v)}..{max(v)}" if min(v) != max(v) else f"{c}p:{min(v)}"
        for c, v in cp_summary.items()
    )
    print(
        f"  [{label}] uniq_D16={len(d16_multisets)}, has_R_D16={has_iv_vecs}/{tot_vecs} "
        f"({100.0 * has_iv_vecs / tot_vecs:.1f}%)"
    )
    if iv_counts:
        print(
            f"    #ivs={min(iv_counts)}..{max(iv_counts)} (T_D16={16*min(iv_counts)}..{16*max(iv_counts)}), "
            f"measure={min(tot_meas):.4f}..{max(tot_meas):.4f}, "
            f"max_w={min(max_ws):.6f}..{max(max_ws):.6f} (1/p={1/p:.6f}), "
            f"min_w={min(min_ws):.2e}"
        )
        print(f"    simplest_r denom={min(simp_denoms)}..{max(simp_denoms)}, grid_hits=[{cp_str}]")
    return cache


def shift_to_unit(r_ivs: Sequence[Interval]) -> List[Interval]:
    """Lift R_D16 subset [0, 1] to T_D16 = U_{s=0}^{15} (s + R_D16)/16 subset [0, 1]."""
    out: List[Interval] = []
    for s in range(16):
        for an, ad, bn, bd in r_ivs:
            out.append((s * ad + an, 16 * ad, s * bd + bn, 16 * bd))
    return out


def analyze_crt_midpoints(
    vecs: Sequence[Sequence[int]],
    d16_cache: Dict[Tuple[int, ...], List[Interval]],
    n: int,
    q: int | None,
    mode: str,
) -> None:
    """Evaluate E_16 CRT coverage at all R_D16 interval midpoints across `vecs`."""
    K = n + 1
    vec_has_uncov = 0
    min_cov_hist: Counter[int] = Counter()
    max_cov_hist: Counter[int] = Counter()
    tot_mids = 0
    uncov_mids = 0

    mid_cache: Dict[Tuple[int, ...], List[Tuple[int, int]]] = {
        D: [iv_midpoint_int(iv) for iv in ivs] for D, ivs in d16_cache.items()
    }

    for v in vecs:
        if mode == "full":
            vv = v
        elif mode == "mod16p":
            assert q is not None
            vv = [x % q for x in v]
        elif mode == "signed":
            assert q is not None
            vv = [min(x, q - x) for x in v]
        else:
            raise ValueError(mode)

        D = tuple(sorted(x // 16 for x in vv if x % 16 == 0))
        E = [x for x in vv if x % 16 != 0]
        mids = mid_cache[D]
        if not mids:
            continue
        best_min_cov = 17
        best_max_cov = -1
        for r_num, r_den in mids:
            den16 = 16 * r_den
            cov = 0
            for s in range(16):
                t_num = s * r_den + r_num
                if any(not gap_real_int(K, t_num, den16, x) for x in E):
                    cov += 1
            if cov < best_min_cov:
                best_min_cov = cov
            if cov > best_max_cov:
                best_max_cov = cov
            tot_mids += 1
            if cov < 16:
                uncov_mids += 1
        if best_min_cov < 16:
            vec_has_uncov += 1
        min_cov_hist[best_min_cov] += 1
        max_cov_hist[best_max_cov] += 1

    print(
        f"  CRT midpoints [{mode}] (N={len(vecs)}): has_uncov_s={vec_has_uncov}/{len(vecs)} "
        f"({100.0 * vec_has_uncov / len(vecs):.1f}%), "
        f"mids_with_witness={uncov_mids}/{tot_mids} ({100.0 * uncov_mids / tot_mids:.2f}%)"
    )
    print(
        f"    min_covered_s={dict(sorted(min_cov_hist.items()))}, "
        f"max_covered_s={dict(sorted(max_cov_hist.items()))}"
    )


def analyze_full_intervals(
    vecs: Sequence[Sequence[int]],
    d16_cache: Dict[Tuple[int, ...], List[Interval]],
    n: int,
    sample_size: int,
) -> None:
    """Exact full-vector lonely intervals T_full(v) and minimal witness denominator min_Q."""
    K = n + 1
    sample = vecs[:sample_size]
    t_cache = {D: shift_to_unit(ivs) for D, ivs in d16_cache.items()}
    has_full = 0
    counts: List[int] = []
    measures: List[float] = []
    max_ws: List[float] = []
    min_qs: List[int] = []
    sample_wit: Tuple[Fraction, List[int]] | None = None

    for v in sample:
        D = tuple(sorted(x // 16 for x in v if x % 16 == 0))
        E = [x for x in v if x % 16 != 0]
        full_ivs = lonely_intervals(E, K, init=t_cache[D])
        if full_ivs:
            has_full += 1
            counts.append(len(full_ivs))
            ws = [iv_width(iv) for iv in full_ivs]
            measures.append(sum(ws))
            max_ws.append(max(ws))
            best_r = min(
                (simplest_rational_in(iv) for iv in full_ivs),
                key=lambda r: (r.denominator, r.numerator),
            )
            min_qs.append(best_r.denominator)
            if sample_wit is None:
                # Verify witness directly against every coordinate
                assert all(
                    gap_real_int(K, best_r.numerator, best_r.denominator, x) for x in v
                )
                sample_wit = (best_r, list(v))

    if counts:
        med_q = sorted(min_qs)[len(min_qs) // 2]
        print(
            f"  Exact full-v intervals (sample={len(sample)}): has_witness={has_full}/{len(sample)}, "
            f"#ivs={min(counts)}..{max(counts)}, meas={min(measures):.4f}..{max(measures):.4f}, "
            f"max_w={min(max_ws):.6f}..{max(max_ws):.6f}"
        )
        ex_str = f", ex t*={sample_wit[0]}" if sample_wit else ""
        print(f"    min_Q={min(min_qs)}..{max(min_qs)} (median={med_q}){ex_str}")


def analyze_lift_constraints(
    vecs: Sequence[Sequence[int]],
    d16_cache: Dict[Tuple[int, ...], List[Interval]],
    n: int,
    p: int,
    ell: int,
) -> None:
    """Test both (i) E_16 lift coverage on fixed R_D16(v), and (ii) x2/x5 lifted survivors."""
    K = n + 1
    q = ell * p
    v0 = list(vecs[0])
    D0 = tuple(sorted(x // 16 for x in v0 if x % 16 == 0))
    ivs0 = d16_cache[D0]
    mids0 = [iv_midpoint_int(iv) for iv in ivs0]
    e_g8 = [x for x in v0 if la.val2(x) == 3]
    if e_g8:
        x4 = e_g8[0]
        best_hits = 0
        best_m = 0
        for m in range(2000):
            w = (x4 + m * q) // 8
            hits = 0
            for r_num, r_den in mids0:
                rem = (r_num * w) % r_den
                d = rem if rem <= r_den - rem else r_den - rem
                if K * d < 2 * r_den:
                    hits += 1
            if hits > best_hits:
                best_hits = hits
                best_m = m
        print(
            f"  Fixed-D16 / E16-lift (g=8 x4={x4}, m=0..1999): max ||r*(u4/8)||<2/K "
            f"on R_D16 midpoints = {best_hits}/{len(mids0)} ({100.0 * best_hits / len(mids0):.1f}%) at m={best_m}"
        )

    # Also construct actual x2 lifted survivors (both D16 and E16 lifted) and test R_D16(u) & full u
    lifted_u: List[List[int]] = []
    for v in vecs[:20]:
        res, _ = la.check_x2_lift(v, n, p, ell, node_limit=3000)
        if isinstance(res, tuple):
            # Pick a surviving branch choice: bit 0 -> +0, bit 1 -> +q
            u = [v[i] + (q if (res[i] & 1) == 0 else 0) for i in range(n)]
            if not any(all(la.gap_holds(n, T, 2 * q, x) for x in u) for T in range(1, 2 * q)):
                lifted_u.append(u)
                if len(lifted_u) >= 5:
                    break
    if lifted_u:
        d16_ok = 0
        full_ok = 0
        qs: List[int] = []
        meas_d: List[float] = []
        meas_f: List[float] = []
        for u in lifted_u:
            Du = [x // 16 for x in u if x % 16 == 0]
            Eu = [x for x in u if x % 16 != 0]
            rivs = lonely_intervals(Du, K)
            if rivs:
                d16_ok += 1
                meas_d.append(sum(iv_width(iv) for iv in rivs))
                fivs = lonely_intervals(Eu, K, init=shift_to_unit(rivs))
                if fivs:
                    full_ok += 1
                    meas_f.append(sum(iv_width(iv) for iv in fivs))
                    best_r = min(
                        (simplest_rational_in(iv) for iv in fivs),
                        key=lambda r: (r.denominator, r.numerator),
                    )
                    qs.append(best_r.denominator)
        print(
            f"  Actual x2-lifted survivors (tested {len(lifted_u)}): "
            f"R_D16!=0: {d16_ok}/{len(lifted_u)} (meas={min(meas_d):.4f}..{max(meas_d):.4f}), "
            f"full_wit: {full_ok}/{len(lifted_u)} (meas={min(meas_f):.4f}..{max(meas_f):.4f}, min_Q={min(qs)}..{max(qs)})"
        )


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--files", nargs="*", default=DEFAULT_FILES)
    ap.add_argument("--sample", type=int, default=50, help="sample size for exact full-vector intervals")
    ap.add_argument("--all-groups", action="store_true", help="include non-primary groups too")
    args = ap.parse_args()

    t_start = time.time()
    groups = la.load_dumps(args.files)

    keys = sorted(groups.keys()) if args.all_groups else [k for k in PRIMARY_KEYS if k in groups]
    for key in keys:
        n, p, ell = key
        vs = groups[key]
        lads = [v for v in vs if la.is_ladder(v)]
        lads_zero = [v for v in lads if not has_d16_grid_witness(v, n, p)]

        # Deduplicate full vectors (preserving order)
        seen_full = set()
        uniq_full: List[List[int]] = []
        for v in lads_zero:
            tv = tuple(sorted(v))
            if tv not in seen_full:
                seen_full.add(tv)
                uniq_full.append(v)

        # Deduplicate mod-16p projections
        q16 = 16 * p
        seen_16 = set()
        uniq_16: List[List[int]] = []
        for v in lads_zero:
            t16 = tuple(sorted(x % q16 for x in v))
            if t16 not in seen_16:
                seen_16.add(t16)
                uniq_16.append([x % q16 for x in v])

        print(
            f"\n=== k={n+1} (n={n}), p={p}, ell={ell}: total={len(vs)}, ladders={len(lads)}, "
            f"|D16_wits|=0: {len(lads_zero)} (uniq_full={len(uniq_full)}, uniq_mod16p={len(uniq_16)}) ==="
        )
        if not uniq_full:
            continue

        d16_full_hist = Counter(tuple(sorted(x // 16 for x in v if x % 16 == 0)) for v in uniq_full)
        d16_16p_hist = Counter(tuple(sorted(x // 16 for x in v if x % 16 == 0)) for v in uniq_16)
        d16_sig_hist = Counter(
            tuple(sorted(min(x, ell * p - x) // 16 for x in v if x % 16 == 0)) for v in uniq_full
        )

        cache_full = analyze_d16_projection("full v//16", d16_full_hist, n, p)
        cache_16p = analyze_d16_projection("mod-16p v//16", d16_16p_hist, n, p)
        cache_sig = analyze_d16_projection("signed min(v,q-v)//16", d16_sig_hist, n, p)

        analyze_crt_midpoints(uniq_full, cache_full, n, None, "full")
        analyze_crt_midpoints(uniq_16, cache_16p, n, q16, "mod16p")
        analyze_crt_midpoints(uniq_full, cache_sig, n, ell * p, "signed")
        analyze_full_intervals(uniq_full, cache_full, n, args.sample)
        analyze_lift_constraints(uniq_full, cache_full, n, p, ell)

    print(f"\nDone in {time.time() - t_start:.2f}s.")


if __name__ == "__main__":
    main()
