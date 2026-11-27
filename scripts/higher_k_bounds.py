#!/usr/bin/env python3
"""Work out leftover Block C ideas for k=9+ (not k=7/8).

What this file computes:
  1. Exact Lean log-B / D-threshold arithmetic at H0 = 101, 157, 228.
  2. 2D ℓ_∞ reverse-rounding vs Euclidean GS on the actual flag (δ_s).
     Includes a numerical min-det search over Minkowski-reduced 2D bases.
  3. Giri–Kravitz spectral splice at q=2: 1/n → 2/(2n-1), with KZ merge.
  4. Optimistic strict-level-1 prime lists, including the k=9 target from
     Lean H0=228, and how many tail primes each idea would drop.
  5. Why a 2D det bound cannot be pasted into flagB as a prefix-sum tweak
     (t_j are Euclidean GS lengths).

Run:  python3 scripts/higher_k_bounds.py
"""
from __future__ import annotations

import math
from fractions import Fraction
from math import gcd


# ---------------------------------------------------------------------------
# Flag constants (exact copies of ProductBound.lean)
# ---------------------------------------------------------------------------

def flagB(n: int, r: int) -> Fraction:
    if r == 0:
        return Fraction(0)
    return (Fraction(2 * r) / (Fraction(n + 1) * Fraction(n + 1 - r))) ** 2


def flagC(n: int, r: int) -> Fraction:
    return flagB(n, r + 1) - flagB(n, r)


def flagK(n: int) -> Fraction:
    p = Fraction(1)
    for r in range(n - 1):
        p *= flagC(n, r)
    return p


def lcm(a: int, b: int) -> int:
    return a * b // gcd(a, b)


def lcm_range(lo: int, hi: int) -> int:
    x = 1
    for i in range(lo, hi + 1):
        x = lcm(x, i)
    return x


def logB_from_H0(n: int, H0) -> float:
    """Upper bound on log(∏ v_i) from (∏ v)^2 (H0 flagK)^n < 1."""
    return -0.5 * n * (math.log(float(H0)) + math.log(float(flagK(n))))


def primes_upto(limit: int) -> list[int]:
    s = [True] * (limit + 1)
    s[0] = s[1] = False
    for i in range(2, int(limit ** 0.5) + 1):
        if s[i]:
            for j in range(i * i, limit + 1, i):
                s[j] = False
    return [i for i, v in enumerate(s) if v]


PRIMES = primes_upto(5000)


def greedy_primes(mass_needed: float, floor: int, skip: set[int] | None = None) -> list[int]:
    acc = 0.0
    chosen = []
    skip = skip or set()
    for p in PRIMES:
        if p < floor or p in skip:
            continue
        chosen.append(p)
        acc += math.log(p)
        if acc >= mass_needed - 1e-12:
            break
    return chosen


def delta(n: int, s: int) -> Fraction:
    """δ_s = s / ((n+1)(n+1-s)) so that B_s = (2 δ_s)^2."""
    return Fraction(s) / (Fraction(n + 1) * Fraction(n + 1 - s))


# ---------------------------------------------------------------------------
# KZ product-min (blocks of 3/4-tight GS lengths meeting prefix B)
# ---------------------------------------------------------------------------

def kz_block_prod(L: int, t0: float, kz: float = 0.75) -> float:
    return (t0 ** L) * (kz ** (L * (L - 1) / 2.0))


def compositions(d: int):
    def rec(rest):
        if rest == 0:
            yield ()
            return
        for first in range(1, rest + 1):
            for tail in rec(rest - first):
                yield (first,) + tail
    yield from rec(d)


def prod_t_min_blocks(n: int, B: list[float], kz: float = 0.75) -> float | None:
    d = n - 1
    Bhat = []
    m = 0.0
    for b in B:
        m = max(m, b)
        Bhat.append(m)
    best = None
    if d <= 12:
        parts_list = list(compositions(d))
    else:
        parts_list = [tuple(1 for _ in range(d)), (d,)]
        for L in range(2, min(8, d) + 1):
            if L < d:
                parts_list.append((L,) + tuple(1 for _ in range(d - L)))
                parts_list.append(tuple(1 for _ in range(d - L)) + (L,))
            if 2 * L <= d:
                parts_list.append((L, d - L))
        parts_list = list(dict.fromkeys(parts_list))
    for parts in parts_list:
        ok = True
        prod = 1.0
        pref = 0.0
        idx = 0
        for L in parts:
            r_end = idx + L - 1
            extra = Bhat[r_end] - pref
            if extra <= 1e-18:
                ok = False
                break
            t0 = extra * (1.0 - kz) / (1.0 - kz ** L)
            if t0 <= 0:
                ok = False
                break
            prod *= kz_block_prod(L, t0, kz)
            pref += extra
            idx += L
            running = pref - extra
            t = t0
            for j in range(L):
                running += t
                if running < Bhat[idx - L + j] - 1e-10:
                    ok = False
                    break
                t *= kz
            if not ok:
                break
        if ok and idx == d:
            if best is None or prod < best:
                best = prod
    cs = [Bhat[0]] + [Bhat[i] - Bhat[i - 1] for i in range(1, d)]
    if all(c > 1e-18 for c in cs):
        p = 1.0
        for c in cs:
            p *= c
        if best is None or p < best:
            best = p
    return best


def nats_from_B(n: int, Bnew: list[float], prod_std: float) -> float | None:
    p = prod_t_min_blocks(n, Bnew)
    if p is None or prod_std is None or p <= 0 or prod_std <= 0:
        return None
    return 0.5 * n * math.log(p / prod_std)


# ---------------------------------------------------------------------------
# 2D ℓ_∞ covering radius / min det
# ---------------------------------------------------------------------------

def lambda1_inf(b1, b2, R: int = 8) -> float:
    m = float("inf")
    for i in range(-R, R + 1):
        for j in range(-R, R + 1):
            if i == 0 and j == 0:
                continue
            x = i * b1[0] + j * b2[0]
            y = i * b1[1] + j * b2[1]
            m = min(m, max(abs(x), abs(y)))
    return m


def mu_inf(b1, b2, grid: int = 48, R: int = 4) -> float:
    """Lower-bound covering radius by sampling the fundamental parallelogram."""
    worst = 0.0
    for s in range(grid + 1):
        for t in range(grid + 1):
            a = s / grid
            b = t / grid
            px = a * b1[0] + b * b2[0]
            py = a * b1[1] + b * b2[1]
            best = float("inf")
            for i in range(-R, R + 1):
                for j in range(-R, R + 1):
                    x = px - i * b1[0] - j * b2[0]
                    y = py - i * b1[1] - j * b2[1]
                    best = min(best, max(abs(x), abs(y)))
            if best > worst:
                worst = best
    return worst


def min_det_search(rho: float, samples: int = 40) -> tuple[float, tuple]:
    """Min det among reduced bases with λ₁,∞ ≥ 1, μ_∞ ≥ rho.

    Scale: λ₁=1, compare det to rectangle 1 * 2*rho = 2 rho
    (rectangle: vectors (1,0), (0, 2ρ), λ₁=1, μ=ρ, det=2ρ).
    Target claim: det ≥ 4 δ1 δ2 with λ₁≥2δ1, μ≥δ2, i.e. after scaling
    λ₁=1 we want det ≥ 2 ρ  with ρ=δ2/λ₁ = δ2/(2δ1)*λ₁ wait.

    If λ₁ ≥ 2δ1 and μ ≥ δ2, scale by 1/λ₁:
      λ₁'=1, μ' ≥ δ2/λ₁ ≤ δ2/(2δ1) wait μ' = μ/λ₁ ≥ δ2/λ₁ ≥? δ2/(something).

    Worst case λ₁ = 2δ1, μ = δ2, ρ = μ/λ₁ = δ2/(2δ1).
    Rectangle det = λ₁ * 2μ = 2 λ₁ μ = 4 δ1 δ2. Scaled det' = det/λ₁² = 2μ/λ₁ = 2ρ.
    Claim: min det' ≥ 2ρ.
    """
    best = float("inf")
    best_b = None
    # axis-aligned rectangle
    b1, b2 = (1.0, 0.0), (0.0, 2.0 * rho)
    d = abs(b1[0] * b2[1] - b1[1] * b2[0])
    best, best_b = d, (b1, b2, "rect")
    # 45° diamond scaled so λ₁=1
    # vectors (a,a), (a,-a): λ₁,∞=a, det=2a², μ_∞=a (approx)
    # need a ≥ 1 for λ₁, and μ=a ≥ rho so a ≥ max(1, rho); det=2a²
    a = max(1.0, rho)
    d45 = 2.0 * a * a
    if d45 < best:
        best, best_b = d45, ((a, a), (a, -a), "45deg")
    # shear family: (1, 0), (s, h) with |s|≤0.5 (Minkowski), h>0, λ₁=1
    for i in range(samples + 1):
        for j in range(1, samples + 1):
            s = (i / samples - 0.5)  # [-0.5, 0.5]
            h = (j / samples) * (3.0 * rho + 0.5)
            if h <= 1e-9:
                continue
            bb1 = (1.0, 0.0)
            bb2 = (s, h)
            lam = lambda1_inf(bb1, bb2, R=6)
            if lam < 1.0 - 1e-6:
                # rescale to λ₁=1
                sc = 1.0 / lam
                bb1 = (bb1[0] * sc, bb1[1] * sc)
                bb2 = (bb2[0] * sc, bb2[1] * sc)
            mu = mu_inf(bb1, bb2, grid=28, R=3)
            if mu + 1e-4 < rho:
                continue
            det = abs(bb1[0] * bb2[1] - bb1[1] * bb2[0])
            if det < best:
                best, best_b = det, (bb1, bb2, f"shear s={s:.2f} h={h:.2f} μ={mu:.3f}")
    # rotated rectangles
    for k in range(0, 12):
        th = k * math.pi / 24.0
        c, sn = math.cos(th), math.sin(th)
        w, h = 1.0, 2.0 * rho
        bb1 = (w * c, w * sn)
        bb2 = (-h * sn, h * c)
        lam = lambda1_inf(bb1, bb2, R=6)
        if lam < 1e-9:
            continue
        sc = 1.0 / lam
        bb1 = (bb1[0] * sc, bb1[1] * sc)
        bb2 = (bb2[0] * sc, bb2[1] * sc)
        mu = mu_inf(bb1, bb2, grid=28, R=3)
        if mu + 1e-4 < rho:
            continue
        det = abs(bb1[0] * bb2[1] - bb1[1] * bb2[0])
        if det < best:
            best, best_b = det, (bb1, bb2, f"rot {th:.2f} μ={mu:.3f}")
    return best, best_b


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

LEAN_H0 = {6: 101, 7: 157, 8: 228}
FLOOR = {6: 41, 7: 47, 8: 53, 10: 71, 12: 79, 14: 83, 15: 89}


def section_lean_thresholds():
    print("=" * 72)
    print("1. Lean certificates vs dropping the last prime")
    print("=" * 72)
    lists = {
        6: [41, 47, 53, 59, 61, 67, 71, 73],
        7: [47, 71, 79, 97, 101, 103, 107, 127, 131, 137, 139, 149],
    }
    for n, H0 in LEAN_H0.items():
        L = lcm_range(2, n + 1)
        K = flagK(n)
        logB = logB_from_H0(n, H0)
        print(f"\n  n={n} k={n+1}  H0={H0}  lcm(2..{n+1})={L}  "
              f"flagK={float(K):.4e}")
        print(f"    log B = {logB:.4f} nats")
        # threshold: need log D ≥ log B, i.e. D^2 (H0 K)^n ≥ 1
        thresh = (float(H0) * float(K)) ** n
        print(f"    need D ≥ (H0 flagK)^{{-n/2}} = {math.exp(logB):.6e}")
        if n in lists:
            D = L
            for p in lists[n]:
                D *= p
            slack = math.log(D) - logB
            print(f"    actual D log={math.log(D):.4f}  slack={slack:.4f} nats")
            Ddrop = D // lists[n][-1]
            defct = logB - math.log(Ddrop)
            H0_need = H0 * math.exp(2.0 / n * defct)
            print(f"    drop p={lists[n][-1]}: deficit={defct:.3f} nats  "
                  f"need H0 {H0}→{H0_need:.0f}")
        else:
            need = logB - math.log(L)
            ch = greedy_primes(need, FLOOR[n])
            print(f"    optimistic primes ≥{FLOOR[n]}: {len(ch)}  "
                  f"{ch[0]}…{ch[-1]}")
            print(f"    list = {ch}")


def section_2d_linf():
    print("\n" + "=" * 72)
    print("2. 2D ℓ_∞ vs Euclidean on the actual flag")
    print("=" * 72)
    print("""
  Euclidean 2D vertex (KZ allows t1=4δ1², t2=4(δ2²-δ1²)):
      det_E = 4 δ1 √(δ2² - δ1²)
  Axis-aligned ℓ_∞ rectangle (λ1,∞=2δ1, μ_∞=δ2):
      det_L = 4 δ1 δ2
  Ratio det_L/det_E = δ2 / √(δ2²-δ1²) = 1/√(1-ρ²),  ρ=δ1/δ2.

  IMPORTANT: t_j in Lean are Euclidean GS lengths. A 2D ℓ_∞ det bound is
  a statement about a different geometry. You cannot replace c0,c1 in
  flagC and keep weighted_flag_bound's Babai step. The first-block number
  below is the gain IF a 2D ℓ_∞ covering lemma supplies t1 t2 ≥ (4 δ1 δ2)²
  in Euclidean area (i.e. if D∩V2 is no larger than a square — the
  conservative section).
""")
    print(f"  {'n':>3} {'ρ=δ1/δ2':>10} {'det ratio':>10} {'Δ log(t1 t2)':>14} "
          f"{'nats (n/2)':>11} {'first-block nats':>16}")
    for n in [6, 7, 8, 10, 14, 15]:
        d1 = delta(n, 1)
        d2 = delta(n, 2)
        rho = d1 / d2
        ratio = d2 / (d2 ** 2 - d1 ** 2).sqrt() if False else float(d2) / math.sqrt(
            float(d2 * d2 - d1 * d1)
        )
        # log(t1 t2) gain = log(δ2² / (δ2²-δ1²)) = log(1/(1-ρ²))
        log_prod = math.log(1.0 / (1.0 - float(rho) ** 2))
        # If only t1 t2 grows and the rest of ∏ t_j is unchanged:
        nats = 0.5 * n * log_prod
        print(f"  {n:3d} {float(rho):10.4f} {ratio:10.4f} {log_prod:14.4f} "
              f"{nats:11.3f} {nats:16.3f}")

    print("\n  Per-prefix consecutive pair (abusive: treating (δ_s, δ_{s+1}) as a 2D slice).")
    print("  This is a CEILING for '2D at every flag step', not a theorem.")
    print(f"  {'n':>3} {'s':>3} {'δs+1/δs':>10} {'det ratio':>10}")
    for n in [8, 14]:
        tot_log = 0.0
        for s in range(1, n - 1):
            ds = delta(n, s)
            dt = delta(n, s + 1)
            rat = float(dt / ds)
            ratio = float(dt) / math.sqrt(float(dt * dt - ds * ds))
            tot_log += math.log(ratio)
            if s <= 4 or s >= n - 4:
                print(f"  {n:3d} {s:3d} {rat:10.4f} {ratio:10.4f}")
        print(f"  n={n}  sum_s log(det ratio)={tot_log:.3f}  "
              f"(double-counts t's; /2 ≈ {tot_log/2:.3f} as a crude coupling discount)")
        print(f"  n={n}  (n/2)*sum_log would be {0.5*n*tot_log:.2f} nats — FAKE, do not use")
        print(f"  n={n}  (n/2)*(sum_log / (n-2)) average-one-pair = "
              f"{0.5*n*(tot_log/(n-2)):.3f} nats")

    print("\n  Numerical min det' (λ₁,∞=1, μ_∞≥ρ) vs rectangle claim det'≥2ρ:")
    for n in [6, 8, 14]:
        d1 = float(delta(n, 1))
        d2 = float(delta(n, 2))
        # at equality λ1=2δ1, ρ_scaled = μ/λ1 = δ2/(2δ1)
        rho = d2 / (2.0 * d1)
        rect = 2.0 * rho
        best, info = min_det_search(rho, samples=24)
        print(f"  n={n}  ρ=μ/λ1={rho:.4f}  rect 2ρ={rect:.4f}  "
              f"search min={best:.4f}  ratio min/rect={best/rect:.4f}  {info[2]}")


def section_spectral():
    print("\n" + "=" * 72)
    print("3. Giri–Kravitz splice at q=2 (r=0 prefix only)")
    print("=" * 72)
    print("""
  Lean Lemma 3.3 at qdim=2 uses PosInt(n-1) ⇒ gap ≥ 1/n.
  δ1 = 1/n - 1/(n+1) = 1/(n(n+1)),  B1 = (2δ1)^2.

  If the 2-plane is not a tight example, next spectral value for (n-1)
  moving runners is (conjecturally / for small m) 2/(2(n-1)+1) = 2/(2n-1).
  δ1' = 2/(2n-1) - 1/(n+1),  B1' = (2δ1')^2.

  Raising B1 shrinks c1=B2-B1. If c1/c0 < 4/3 the product-min lemma merges
  the first KZ block; nats below use the block minimizer, not the naive
  product of c's.
""")
    print(f"  {'n':>3} {'δ1×':>7} {'B1×':>7} {'c1/c0 old':>10} {'c1/c0 new':>10} "
          f"{'naive nats':>11} {'KZ-merge nats':>14}")
    for n in [6, 7, 8, 10, 14, 15]:
        Bstd = [float(flagB(n, r)) for r in range(1, n)]
        prod_std = prod_t_min_blocks(n, Bstd)
        d1 = 1.0 / (n * (n + 1))
        d1p = 2.0 / (2 * n - 1) - 1.0 / (n + 1)
        scale = (d1p / d1) ** 2
        c0 = Bstd[0]
        c1 = Bstd[1] - Bstd[0]
        c0n = Bstd[0] * scale
        c1n = Bstd[1] - c0n
        naive = 0.5 * n * math.log((c0n * c1n) / (c0 * c1)) if c1n > 0 else None
        Bnew = Bstd[:]
        Bnew[0] = Bstd[0] * scale
        merged = nats_from_B(n, Bnew, prod_std)
        old_ratio = c1 / c0
        new_ratio = c1n / c0n if c0n else float("nan")
        print(f"  {n:3d} {d1p/d1:7.3f} {scale:7.3f} {old_ratio:10.3f} {new_ratio:10.3f} "
              f"{(naive if naive is not None else float('nan')):11.3f} "
              f"{(merged if merged is not None else float('nan')):14.3f}")
        # conservative 1.5× on δ1 (previous agent)
        Bcons = Bstd[:]
        Bcons[0] = Bstd[0] * 2.25
        ncons = nats_from_B(n, Bcons, prod_std)
        print(f"       conservative δ1×1.5 (B1×2.25): {ncons:.3f} nats  "
              f"{'MERGES' if new_ratio < 4/3 else '4/3 still holds'}")


def section_k9_list():
    print("\n" + "=" * 72)
    print("4. k=9 (n=8) target list from Lean H0=228")
    print("=" * 72)
    n, H0 = 8, 228
    L = lcm_range(2, 9)
    logB = logB_from_H0(n, H0)
    need = logB - math.log(L)
    print(f"  lcm(2..9)={L}")
    print(f"  log B = {logB:.4f}   mass needed from primes = {need:.4f}")
    for floor in (53, 59, 61, 67, 71):
        ch = greedy_primes(need, floor)
        print(f"  floor {floor}: {len(ch):2d} primes, pmax={ch[-1]}, "
              f"list={ch}")
    ch = greedy_primes(need, 53)
    print("\n  Tail cost: nats to drop last 1/3/5 of the floor-53 list")
    for ndrop in (1, 3, 5):
        mass = sum(math.log(p) for p in ch[:-ndrop])
        defct = need - mass
        H0_need = H0 * math.exp(2.0 / n * defct)
        print(f"    drop {ndrop} (lose p≥{ch[-ndrop]}): {defct:.3f} nats  "
              f"H0 {H0}→{H0_need:.0f}")
    # spectral / 2D first-block vs that deficit
    Bstd = [float(flagB(n, r)) for r in range(1, n)]
    prod_std = prod_t_min_blocks(n, Bstd)
    d1 = 1.0 / (n * (n + 1))
    d1p = 2.0 / (2 * n - 1) - 1.0 / (n + 1)
    Bsp = Bstd[:]
    Bsp[0] = Bstd[0] * (d1p / d1) ** 2
    nsp = nats_from_B(n, Bsp, prod_std)
    rho = float(delta(n, 1) / delta(n, 2))
    n2d = 0.5 * n * math.log(1.0 / (1.0 - rho ** 2))
    print(f"\n  first-block 2D ℓ_∞ (if spliced): {n2d:.3f} nats")
    print(f"  q=2 spectral 1/n→2/(2n-1) KZ-merged: {nsp:.3f} nats")
    print(f"  last-prime deficit on floor-53 list: "
          f"{need - sum(math.log(p) for p in ch[:-1]):.3f} nats")
    print("  → 2D first-block might drop the last optimistic prime; "
          "spectral-alone is larger but needs a tight-tuple classification.")


def section_why_not_flagB():
    print("\n" + "=" * 72)
    print("5. Why this does not go into ProductBound.lean as a constant tweak")
    print("=" * 72)
    print("""
  weighted_flag_bound Step 5 (ProductBound.lean ~3320–3539):
    Babai nearest-plane ⇒ |θj|≤1/2 ⇒ ||e||₂² ≤ (1/4) Σ_{j≤r} t_j
    CS inclusion E⊆D ⇒ some coordinate of the unscaled error is < δ_{r+1}
    unless Σ_{j≤r} t_j > 4 δ_{r+1}² = flagB(r+1).

  A 2D ℓ_∞ lemma would replace THAT rounding, for the r=0,1 block only,
  by: the residual after sign-guided rounding has ||e||_∞ small enough
  that the 2D covolume √(t0 t1) is ≥ 4 δ1 δ2 (model square section).

  Lean work:
    (i)  prove sign-guided rounding in ℝ²: for lin-indep v,w and any x
         there exist k,ℓ ∈ ℤ with ||x-kv-ℓw||_∞ ≤ |det(v,w)| / (2 λ₁,∞)
         or a close variant (this is the 2D theorem; ℓ_∞ is NOT rotation
         invariant, so you cannot rotate to GS coordinates).
    (ii) identify D ∩ V2 with a planar convex body of area ≤ 4ε²
         (true for coordinate 2-planes; false for generic 2-planes —
         hexagonal sections of the cube are larger, which WEAKENS the
         covolume lower bound; the square is the conservative case).
    (iii) splice a product constraint t0 t1 ≥ (4 δ1 δ2)² into
         prod_gt_of_strict_prefix_and_ratio, which currently only sees
         prefix sums. New product-min lemma, first two indices special.

  Spectral splice is closer to Lean:
    exists_separated_on_rational_subspace at q=2 uses
    hprev m ≤ n-1 ⇒ gap 1/n. Case-split: if V contains a tight 2D
    lattice (standard (1..n-1) or pairwise collision), keep 1/n;
    else use 2/(2n-1). Need Giri–Kravitz for m=n-1 and a classification
    of tight 2-planes in ℚ^n. Then only flagB at r=1 changes, AND the
    4/3 hypothesis on (c0,c1) may fail so you need the block argument
    already sitting in Allikvere (Lean currently uses the special case
    that holds through n=25).
""")


def section_engineering():
    print("\n" + "=" * 72)
    print("6. k=9 engineering (the actual bottleneck)")
    print("=" * 72)
    print("""
  n=8, optimistic ~19 primes to ~139, ell a multiple of 9.
  |B(1,p)| = p-1 ≈ 50–140. Naive (p-1)^8 is dead.
  chainSearch fibers for [3,3]: 3^8 = 6561 lifts per ell=1 seed.
  Terminal 9-kill is 9^8 ≈ 43M per surviving orbit — doable in C,
  not in Lean native_decide.

  Certificate shape (check in Lean, search outside):
    * bitset cover of ℤ/q  (q = ell*p ≤ 9*139 = 1251, ~20 × u64)
    * death-level of a unit-orbit representative
    * or a B&B trace for the composite 9-kill of a persistent orbit
  Soundness: certificate valid ⇒ I(8, 9, p)=∅ ⇒ PrimeGate.

  Mixed ell: small p may close at ell=3; p ≳ 100 need ell=9.
  Polynomial method does NOT apply (k+1=9 composite). That's n=10,12,16.
""")
    n = 8
    for p in [53, 71, 101, 139]:
        for ell in (1, 3, 9):
            q = ell * p
            print(f"  p={p:3d} ell={ell}: |B|={ell*(p-1):4d}  q={q:4d}  "
                  f"naive |B|^8 = {ell*(p-1):d}^8 ~ 10^{8*math.log10(ell*(p-1)):.1f}")


def main():
    section_lean_thresholds()
    section_2d_linf()
    section_spectral()
    section_k9_list()
    section_why_not_flagB()
    section_engineering()


if __name__ == "__main__":
    main()
