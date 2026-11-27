#!/usr/bin/env python3
"""Q-scaled residuals on the C1 two-scale neighbourhood.

The unscaled star theorem is for v = (1,t,...,t). ProductBound uses
Q = diag(1+2u-u²) and C1 forces the last speed ε < t/(n-2t), so the
shape that sets H0 is two-scale: (1, t, ..., t, ε).

This file:
  1. Exact Q-scaled residual identity on the equal-slow spike (√q cancels).
  2. Q-scaled LLL ρ on the C1 two-scale spike (the real minimizer).
  3. Closed-form triangle bound on an explicit two-scale flag.
  4. Uniform ρ on a C1 neighbourhood of the min-S shape (mids + last).
  5. Case-split nats: K_ρ near min-S, Euclidean on the rest.
  6. 4/3 after freeze, with block-merge.

Do not claim H0 moved. Numbers only.
"""
from __future__ import annotations

import itertools
import math
import sys

import numpy as np

sys.path.insert(0, "/Users/negative/workspace/lonely-runner/scripts")
from zonotope_prove import (  # noqa: E402
    c1_ymax,
    d_norm,
    flagK,
    gram_schmidt,
    lll_reduce,
    logB_H0,
    min_shape_c1,
    nats_from_rho_freeze,
    prefix_d_rhos,
    q_allikvere,
    shape_factor,
)


def projected_q_basis(v, q):
    s = 1.0 / np.sqrt(q)
    vS = s * v
    N = np.dot(vS, vS)
    cols = []
    for i in range(len(v) - 1):
        z = np.zeros(len(v))
        z[i] = s[i]
        cols.append(z - (np.dot(z, vS) / N) * vS)
    return np.stack(cols, axis=1), vS, s


def unscale_d(eS, v, q):
    return d_norm(np.sqrt(q) * eS, v)


def two_scale(n, t, eps):
    u = np.array([1.0] + [t] * (n - 2) + [eps], dtype=float)
    return u


def c1_eps(n, t):
    return c1_ymax(n, t)


def spike_q_identity_check(n, t, trials=40, seed=0):
    """On equal-slow spike, Q-scaled D with c = -√q0 eS_0 equals unscaled |e'-a t|."""
    v = np.array([1.0] + [t] * (n - 1))
    q = q_allikvere(v)
    B, vS, s = projected_q_basis(v, q)
    rng = np.random.default_rng(seed)
    errs = []
    for _ in range(trials):
        coeff = rng.normal(size=B.shape[1])
        eS = B @ coeff
        # kill fast in original coordinates
        e_un = np.sqrt(q) * eS
        c = -e_un[0]  # v0 = 1
        Dshift = float(np.max(np.abs(e_un + c * v)))
        # residual identity target: max_i |e_un_i - t e_un_0| on slows
        Dslow = float(np.max(np.abs(e_un[1:] - t * e_un[0])))
        errs.append(abs(Dshift - Dslow))
    return max(errs)


def project_s_ei(i, s, vS):
    n = len(s)
    z = np.zeros(n)
    z[i] = s[i]
    N = float(np.dot(vS, vS))
    return z - (np.dot(z, vS) / N) * vS


def explicit_two_scale_flag(v, q):
    """g0 = π(s0 e0); then mid A-star (scaled); then leftover extra-slow.

    Mid star lives in coordinates 1..n-2 (equal t). Extra-slow is coord n-1.
    """
    n = len(v)
    s = 1.0 / np.sqrt(q)
    vS = s * v
    cols = [project_s_ei(0, s, vS)]
    nmid = n - 2
    for j in range(1, nmid):
        m = nmid - (j - 1)
        g = np.zeros(n)
        g[j] = (m - 1) / m
        for i in range(j + 1, n - 1):
            g[i] = -1.0 / m
        g = s[j] * g
        cols.append(g)
    cols.append(project_s_ei(n - 1, s, vS))
    return np.stack(cols, axis=1)


def cluster_star_flag(v, q, gamma=0.8):
    """A-star on slows with u_i ≥ γ u2; postpone C1 outliers.

    Equal-speed A-star vectors (peak (m-1)/m, tails -1/m) scaled by 1/√q
    are already in vS^⊥. Nearby speeds are projected onto vS^⊥.
    Using A-roots (e_i - e_last) instead piles up harmonics and ρ ~ 0.86.
    """
    n = len(v)
    s = 1.0 / np.sqrt(q)
    vS = s * v
    Nv = float(np.dot(vS, vS))
    u2 = max(float(v[i]) for i in range(1, n))
    cluster = [i for i in range(1, n) if v[i] >= gamma * u2 - 1e-15]
    outliers = [i for i in range(1, n) if i not in cluster]
    cols = [project_s_ei(0, s, vS)]
    for j in range(max(len(cluster) - 1, 0)):
        m = len(cluster) - j
        g = np.zeros(n)
        g[cluster[j]] = (m - 1) / m
        for k in range(j + 1, len(cluster)):
            g[cluster[k]] = -1.0 / m
        g = s[cluster[j]] * g
        g = g - (np.dot(g, vS) / Nv) * vS
        cols.append(g)
    for i in outliers:
        cols.append(project_s_ei(i, s, vS))
    B = np.stack(cols, axis=1)
    rank = np.linalg.matrix_rank(B, tol=1e-10)
    if rank < B.shape[1]:
        Qr, _ = np.linalg.qr(B)
        norms = np.sqrt((Qr ** 2).sum(axis=0))
        keep = np.where(norms > 1e-8)[0]
        B = B[:, keep]
    return B, cluster, outliers


def two_scale_outlier_identity(v, q, a=0.5):
    """g0-only: Q-scaled D on delayed coordinates equals |a| u_i (should be u_i/2)."""
    s = 1.0 / np.sqrt(q)
    vS = s * v
    g0 = project_s_ei(0, s, vS)
    eS = a * g0
    e_un = np.sqrt(q) * eS
    c = -e_un[0]
    resid = np.abs(e_un + c * v)
    return resid, np.abs(a) * v


def prefix_rho_on_B(B, v, q, rmax=6, corner_cap=12):
    Gs, t = gram_schmidt(B)
    d = B.shape[1]
    out = []
    for r in range(0, min(rmax, d - 1) + 1):
        rr = r + 1
        eucl = 0.5 * math.sqrt(float(np.sum(t[:rr])))
        worst = 0.0
        if rr <= corner_cap:
            corners = itertools.product([-0.5, 0.5], repeat=rr)
        else:
            rng = np.random.default_rng(r + 17)
            corners = (rng.choice([-0.5, 0.5], size=rr) for _ in range(4096))
        for th in corners:
            eS = Gs[:, :rr] @ np.asarray(th, dtype=float)
            worst = max(worst, unscale_d(eS, v, q))
        rho = worst / eucl if eucl > 0 else float("nan")
        out.append((r, rho, worst, eucl, float(t[r])))
    return out, t


def triangle_two_scale(n, t, eps, r):
    """Triangle D ≤ √q_t (α_mid/2) + t/2, plus extra-slow √q_ε |...|.

    Mid star α as if the extra-slow were absent: ambient mids = n-1
    (fast dropped, extra-slow dropped) so n_star = n-1, rank r mids.
    This is a heuristic upper bound, checked against LLL below.
    """
    # equal-slow star on n-1 coordinates (fast + mids, ignore extra-slow in α)
    # actually mids only: nmid = n-2, star rank r among mids, α = 1-1/(nmid-r)+H_{nmid-1}-H_{nmid-r}
    nmid = n - 2
    if r < 1 or r >= nmid:
        return None

    def H(k):
        return 0.0 if k <= 0 else sum(1.0 / i for i in range(1, k + 1))

    alpha = 1.0 - 1.0 / (nmid - r) + H(nmid - 1) - H(nmid - r)
    q_t = 1.0 + 2.0 * t - t * t
    q_e = 1.0 + 2.0 * eps - eps * eps
    q0 = 2.0
    # After Q-cancellation on equal mids, D_mid ≤ (α + t)/2  (same as unscaled!)
    Dmid = 0.5 * (alpha + t)
    # extra-slow: worst |√q_ε eS_last - √2 ε eS_0|
    # |eS_0| ≤ (1/2)||g0||, |eS_last| ≤ (1/2) Σ remaining... too loose.
    # Bound extra-slow by CS: |√q_ε eS_last| ≤ √q_ε ||eS|| ≤ √q_ε * eucl * 2, plus √2 ε |eS_0|
    # Skip: return mid-only triangle as if extra-slow were free.
    t0 = (n - 1) * t * t / (1.0 + (n - 1) * t * t)  # unscaled-style, not Q
    tsum = r - (H(nmid - 1) - H(nmid - r - 1))
    eucl = 0.5 * math.sqrt(t0 + tsum)
    rho_mid = Dmid / eucl if eucl else float("nan")
    return {
        "alpha": alpha,
        "Dmid": Dmid,
        "rho_mid_only": rho_mid,
        "q_t": q_t,
        "q_e": q_e,
        "q0": q0,
    }


def nats_merged_43(n, rho, freeze):
    """flagK_ρ / flagK_eucl in nats, merging consecutive c's until 4/3 holds."""
    d = n - 1
    Beu = [4 * (s / ((n + 1.0) * (n + 1.0 - s))) ** 2 for s in range(1, d + 1)]
    beta = []
    mrun = 0.0
    for r in range(d):
        b = Beu[r] if r < freeze else Beu[r] / (rho * rho)
        mrun = max(mrun, b)
        beta.append(mrun)
    c = [beta[0]] + [beta[i] - beta[i - 1] for i in range(1, d)]
    if min(c) <= 1e-18:
        return None
    # merge while some consecutive ratio < 4/3
    c = list(c)
    changed = True
    while changed and len(c) >= 2:
        changed = False
        for j in range(len(c) - 1):
            if c[j] <= 1e-18:
                continue
            if c[j + 1] + 1e-15 < (4.0 / 3.0) * c[j]:
                c[j] = c[j] + c[j + 1]
                del c[j + 1]
                changed = True
                break
    ceu = [Beu[0]] + [Beu[i] - Beu[i - 1] for i in range(1, d)]
    peu = 1.0
    for x in ceu:
        peu *= x
    # after merge, product of fewer terms: pad by distributing? NO.
    # Merging replaces t_j, t_{j+1} by a single t = t_j+t_{j+1}, and the
    # product lower bound loses a factor. Remaining GS lengths still exist;
    # the honest lower bound is ∏ c_merged  *  (we lost dimensions).
    # That is TOO pessimistic (product of d-m terms vs d terms).
    # Better: after merge, fill lost slots with the Lovász-minimum split
    # of the merged mass: split x into k parts with ratio ≥ 4/3 maximizing
    # product. For a first cut, report both naive-unmerged nats and
    # merged-product nats using (len(c) terms only) — the latter is a
    # lower bound on the K ratio only after multiplying by a crude
    # t_min^{d-len(c)}.
    pnew = 1.0
    for x in c:
        pnew *= x
    lost = d - len(c)
    # crude: each lost factor ≥ (3/4)^{something} too messy. Report
    # unmerged nats and merge-count.
    nats_unmerged = 0.5 * n * math.log(pnew / peu) if lost == 0 else None
    nats_raw = 0.5 * n * math.log((pnew * (min(c) ** lost)) / peu) if min(c) > 0 else None
    return {
        "nats_unmerged": nats_unmerged,
        "nats_pad_minc": nats_raw,
        "lost": lost,
        "nblocks": len(c),
        "min_ratio": min(c[j + 1] / c[j] for j in range(len(c) - 1)) if len(c) > 1 else float("inf"),
        "cmin": min(c),
    }


def case_split_nats(n, Smin, Sfail, rho, freeze):
    nats_rho = nats_from_rho_freeze(n, rho, freeze)
    if nats_rho is None:
        return None
    Kratio = math.exp(2.0 * nats_rho / n)
    ratio_S = Sfail / Smin
    effective = min(Kratio, ratio_S)
    nats = 0.5 * n * math.log(effective)
    bottleneck = "rho" if Kratio <= ratio_S else "euclidean_fail"
    return {
        "nats": nats,
        "nats_rho_if_uniform": nats_rho,
        "Kratio": Kratio,
        "Sfail/Smin": ratio_S,
        "bottleneck": bottleneck,
    }


def scan_neighbourhood(n, samples=800, seed=0, rmax=5):
    """Random C1 shapes; record (S, ρ_r) for r=3,4,5 Q-scaled LLL."""
    rng = np.random.default_rng(seed)
    Smin, u_star = min_shape_c1(n, return_u=True)
    rows = []
    # include the minimizer and equal-slow-C1 and mid-dip
    specials = []
    specials.append(("minS", u_star.copy()))
    t = u_star[1]
    eps = u_star[-1]
    specials.append(("twoscale", two_scale(n, t, eps)))
    u_dip = u_star.copy()
    u_dip[n // 2] = 0.5 * t
    # keep ordered 1 ≥ u2 ≥ ... loosely; C1 cap
    u_dip[-1] = min(u_dip[-1], c1_eps(n, u_dip[1]))
    specials.append(("middip0.5", u_dip))
    u_eq = two_scale(n, t, c1_eps(n, t))
    specials.append(("eqslowC1", u_eq))
    spike = np.array([1.0] + [1.1 / n] * (n - 1))
    specials.append(("spike11", spike))

    def one(u, tag):
        q = q_allikvere(u)
        prefs, _ = prefix_d_rhos(u, rmax=min(rmax, n - 3), q=q, corner_cap=12)
        rh = {p[0]: p[1] for p in prefs}
        return {
            "tag": tag,
            "S": shape_factor(u),
            "u2": float(u[1]),
            "un": float(u[-1]),
            "rho": rh,
        }

    for tag, u in specials:
        rows.append(one(u, tag))

    for _ in range(samples):
        u2 = 0.06 + 0.22 * rng.random()
        cap = c1_eps(n, u2)
        if cap <= 1e-6:
            continue
        un = cap * (0.3 + 0.7 * rng.random())
        mids = []
        for _m in range(n - 3):
            # log-uniform between un and u2
            lo, hi = min(un, u2), max(un, u2)
            mids.append(lo * (hi / lo) ** rng.random() if lo > 1e-12 else hi)
        mids.sort(reverse=True)
        u = np.array([1.0, u2, *mids, un])
        # optional one extra dip
        if rng.random() < 0.25 and n > 5:
            j = 2 + rng.integers(0, n - 4)
            u[j] = un + (u[j] - un) * rng.uniform(0.2, 0.8)
        rows.append(one(u, "rand"))
    return Smin, rows


def minS_failing(rows, r, thresh, Smin):
    fails = [row for row in rows if row["rho"].get(r, 0) > thresh + 1e-9]
    if not fails:
        return None, None
    best = min(fails, key=lambda z: z["S"])
    return best, (best["S"] / Smin)


def main():
    ns = [12, 13, 14, 15, 16]
    print("=" * 72)
    print("0. Q-scaled spike identity: D(c=-e0) vs max |e_i - t e0|")
    print("=" * 72)
    for n in ns:
        t = 1.1 / n
        err = spike_q_identity_check(n, t)
        print(f"  n={n} max|Dshift-Dslow|={err:.2e}")

    print("\n" + "=" * 72)
    print("1. Q-scaled LLL ρ: exact spike vs C1 two-scale vs C1 min-S")
    print("=" * 72)
    for n in ns:
        S, u = min_shape_c1(n, return_u=True)
        t = float(u[1])
        eps = float(u[-1])
        v_sp = np.array([1.0] + [1.1 / n] * (n - 1))
        v_ts = two_scale(n, t, eps)
        print(f"\n  n={n} S_min={S:.3f} t={t:.4f} eps={eps:.4f} C1cap={c1_eps(n,t):.4f}")
        for label, v in [
            ("spike Q", v_sp),
            ("twoscale Q", v_ts),
            ("minS Q", u),
        ]:
            q = q_allikvere(v)
            prefs, _ = prefix_d_rhos(v, rmax=min(6, n - 3), q=q)
            rh = ", ".join(f"r{p[0]}={p[1]:.3f}" for p in prefs)
            print(f"    {label:<12} {rh}")

    print("\n" + "=" * 72)
    print("2. Explicit two-scale flag vs LLL (n=12 min-S)")
    print("=" * 72)
    n = 12
    S, u = min_shape_c1(n, return_u=True)
    q = q_allikvere(u)
    Bexp = explicit_two_scale_flag(u, q)
    prefs_e, t_e = prefix_rho_on_B(Bexp, u, q, rmax=6)
    Blll, vS, s = projected_q_basis(u, q)
    Blll = lll_reduce(Blll)
    prefs_l, t_l = prefix_rho_on_B(Blll, u, q, rmax=6)
    print("  explicit two-scale GS t", np.round(t_e, 4))
    print("  LLL GS t            ", np.round(t_l, 4))
    print("  r   ρ_explicit  ρ_LLL")
    for pe, pl in zip(prefs_e, prefs_l):
        print(f"  {pe[0]:2d}  {pe[1]:9.3f}  {pl[1]:7.3f}")

    print("\n" + "=" * 72)
    print("3. Mid-only triangle ρ (ignore extra-slow) at C1 min t")
    print("=" * 72)
    for n in ns:
        S, u = min_shape_c1(n, return_u=True)
        t = float(u[1])
        eps = float(u[-1])
        print(f"  n={n} t={t:.4f}")
        for r in (3, 4, 5):
            info = triangle_two_scale(n, t, eps, r)
            if info:
                print(f"    r={r} ρ_mid△={info['rho_mid_only']:.3f} α={info['alpha']:.3f}")

    print("\n" + "=" * 72)
    print("4. Neighbourhood scan n=12 (specials + random C1)")
    print("=" * 72)
    Smin, rows = scan_neighbourhood(12, samples=600, seed=1, rmax=5)
    print(f"  Smin={Smin:.3f}  samples={len(rows)}")
    print("  specials:")
    for row in rows:
        if row["tag"] == "rand":
            continue
        rh = ", ".join(f"r{k}={row['rho'][k]:.3f}" for k in sorted(row["rho"]))
        print(f"    {row['tag']:<12} S={row['S']:.1f} u2={row['u2']:.4f} un={row['un']:.4f}  {rh}")

    print("\n  uniform ρ on {S ≤ λ Smin}: worst ρ_r")
    for lam in (1.0, 1.05, 1.1, 1.25, 1.5, 2.0, 4.0, 1e9):
        sub = [row for row in rows if row["S"] <= lam * Smin + 1e-6]
        if not sub:
            continue
        w3 = max(row["rho"].get(3, 0) for row in sub)
        w4 = max(row["rho"].get(4, 0) for row in sub)
        w5 = max(row["rho"].get(5, 0) for row in sub)
        print(f"    λ={lam:<6} N={len(sub):4d}  worst ρ3={w3:.3f} ρ4={w4:.3f} ρ5={w5:.3f}")

    print("\n  min S among ρ_r > thresh")
    print(f"    {'r':>3} {'thr':>6} {'Sfail':>8} {'S/Smin':>8} {'tag':<12} {'ρ':>6}")
    fail_tbl = {}
    for r in (3, 4, 5):
        for thr in (0.75, 0.80, 0.85, 0.90, 0.95):
            best, ratio = minS_failing(rows, r, thr, Smin)
            if best is None:
                print(f"    {r:3d} {thr:6.2f}   none (all ≤ thr)")
                fail_tbl[(r, thr)] = None
            else:
                print(
                    f"    {r:3d} {thr:6.2f} {best['S']:8.1f} {ratio:8.3f} "
                    f"{best['tag']:<12} {best['rho'][r]:6.3f}"
                )
                fail_tbl[(r, thr)] = best["S"]

    print("\n" + "=" * 72)
    print("5. Case-split nats n=12 (unmerged 4/3 — optimistic)")
    print("=" * 72)
    print(
        f"  {'freeze':>6} {'ρ':>5} {'r':>3} {'thr':>5} {'nats_ρ':>8} "
        f"{'case':>8} {'bottleneck':<16} {'Sfail/S':>8}"
    )
    for freeze, r in ((3, 3), (4, 4), (5, 5)):
        for thr in (0.75, 0.80, 0.85, 0.90):
            Sfail = fail_tbl.get((r, thr))
            if Sfail is None:
                # all shapes in scan satisfy ρ ≤ thr at this r
                cs = case_split_nats(n, Smin, 1e18, thr, freeze)
            else:
                cs = case_split_nats(n, Smin, Sfail, thr, freeze)
            if cs is None:
                print(f"  {freeze:6d} {thr:5.2f} {r:3d}  c≤0")
                continue
            print(
                f"  {freeze:6d} {thr:5.2f} {r:3d} {thr:5.2f} {cs['nats_rho_if_uniform']:8.2f} "
                f"{cs['nats']:8.2f} {cs['bottleneck']:<16} {cs['Sfail/Smin']:8.3f}"
            )

    print("\n" + "=" * 72)
    print("6. 4/3 merge at n=12")
    print("=" * 72)
    for freeze in (2, 3, 4, 5):
        for rho in (0.75, 0.80, 0.85, 0.90):
            info = nats_merged_43(12, rho, freeze)
            nun = info["nats_unmerged"]
            print(
                f"  freeze={freeze} ρ={rho:.2f}  lost={info['lost']} "
                f"blocks={info['nblocks']} min_ratio={info['min_ratio']:.3f} "
                f"nats_unmerged={nun} nats_pad={info['nats_pad_minc']:.2f}"
            )

    print("\n" + "=" * 72)
    print("7. Current certified log B (unchanged)")
    print("=" * 72)
    H0 = {12: 659, 13: 802}
    for n, h in H0.items():
        print(f"  k={n+1} H0={h} logB={logB_H0(n,h):.2f}  flagK={flagK(n):.4e}")

    print("\n" + "=" * 72)
    print("8. Delayed-outlier identity: |e_un + c v|_i = |a| u_i on g0-only")
    print("=" * 72)
    for n in (12, 16):
        S, u = min_shape_c1(n, return_u=True)
        q = q_allikvere(u)
        resid, pred = two_scale_outlier_identity(u, q, a=0.5)
        print(f"  n={n} max|resid-pred|={np.max(np.abs(resid - pred)):.2e}  "
              f"resid_last={resid[-1]:.4f}  eps/2={0.5*u[-1]:.4f}")

    print("\n" + "=" * 72)
    print("9. Cluster-star flag (delay u_i < γ u2) vs LLL on n=12 specials")
    print("=" * 72)
    n = 12
    Smin, u_star = min_shape_c1(n, return_u=True)
    specials = {
        "minS": u_star.copy(),
        "middip0.5": u_star.copy(),
        "middip0.7": u_star.copy(),
        "twodip": u_star.copy(),
        "spike11": np.array([1.0] + [1.1 / n] * (n - 1)),
    }
    specials["middip0.5"][n // 2] = 0.5 * u_star[1]
    specials["middip0.7"][n // 2] = 0.7 * u_star[1]
    specials["twodip"][3] = 0.6 * u_star[1]
    specials["twodip"][8] = 0.5 * u_star[1]
    for tag, u in specials.items():
        q = q_allikvere(u)
        Blll = lll_reduce(projected_q_basis(u, q)[0])
        pl, _ = prefix_rho_on_B(Blll, u, q, rmax=5)
        print(f"\n  {tag} S={shape_factor(u):.1f}")
        for gamma in (0.5, 0.7, 0.8, 0.9, 0.99):
            B, cl, outl = cluster_star_flag(u, q, gamma=gamma)
            pe, _ = prefix_rho_on_B(B, u, q, rmax=5)
            rh = ", ".join(f"r{p[0]}={p[1]:.3f}" for p in pe)
            print(f"    γ={gamma:.2f} |cl|={len(cl):2d} |out|={len(outl):2d}  {rh}")
        rhl = ", ".join(f"r{p[0]}={p[1]:.3f}" for p in pl)
        print(f"    LLL                         {rhl}")

    print("\n" + "=" * 72)
    print("10. Cluster-star γ=0.8 neighbourhood: worst ρ on {S ≤ λ Smin}")
    print("=" * 72)
    rng = np.random.default_rng(2)
    rows_cs = []

    def pack(u, tag):
        q = q_allikvere(u)
        B, cl, outl = cluster_star_flag(u, q, gamma=0.8)
        prefs, _ = prefix_rho_on_B(B, u, q, rmax=5)
        return {
            "tag": tag,
            "S": shape_factor(u),
            "rho": {p[0]: p[1] for p in prefs},
            "ncl": len(cl),
        }

    rows_cs.append(pack(u_star, "minS"))
    ud = u_star.copy()
    ud[n // 2] = 0.5 * u_star[1]
    rows_cs.append(pack(ud, "middip0.5"))
    for _ in range(400):
        u2 = 0.07 + 0.18 * rng.random()
        cap = c1_eps(n, u2)
        if cap <= 1e-6:
            continue
        un = cap * (0.4 + 0.6 * rng.random())
        mids = []
        for _m in range(n - 3):
            lo, hi = min(un, u2), max(un, u2)
            mids.append(lo * (hi / lo) ** rng.random() if lo > 1e-12 else hi)
        mids.sort(reverse=True)
        u = np.array([1.0, u2, *mids, un])
        if rng.random() < 0.3 and n > 5:
            j = 2 + int(rng.integers(0, n - 4))
            u[j] = un + (u[j] - un) * rng.uniform(0.2, 0.9)
        rows_cs.append(pack(u, "rand"))

    print(f"  samples={len(rows_cs)}")
    for lam in (1.0, 1.05, 1.1, 1.25, 1.5, 2.0, 4.0, 1e9):
        sub = [row for row in rows_cs if row["S"] <= lam * Smin + 1e-6]
        if not sub:
            continue
        w3 = max(row["rho"].get(3, 0) for row in sub)
        w4 = max(row["rho"].get(4, 0) for row in sub)
        w5 = max(row["rho"].get(5, 0) for row in sub)
        print(f"    λ={lam:<6} N={len(sub):4d}  worst ρ3={w3:.3f} ρ4={w4:.3f} ρ5={w5:.3f}")

    print("\n  min S among cluster-star ρ_r > thresh")
    fail_cs = {}
    for r in (3, 4, 5):
        for thr in (0.75, 0.80, 0.85, 0.90):
            best, ratio = minS_failing(rows_cs, r, thr, Smin)
            if best is None:
                print(f"    r={r} thr={thr:.2f}  none")
                fail_cs[(r, thr)] = None
            else:
                print(
                    f"    r={r} thr={thr:.2f}  Sfail={best['S']:.1f} "
                    f"ratio={ratio:.3f} {best['tag']} ρ={best['rho'][r]:.3f} ncl={best['ncl']}"
                )
                fail_cs[(r, thr)] = best["S"]

    print("\n  case-split nats with cluster-star (n=12, freeze=r)")
    for freeze, r in ((3, 3), (4, 4)):
        for thr in (0.75, 0.80, 0.85):
            Sfail = fail_cs.get((r, thr))
            if Sfail is None:
                cs = case_split_nats(n, Smin, 1e18, thr, freeze)
            else:
                cs = case_split_nats(n, Smin, Sfail, thr, freeze)
            if cs is None:
                continue
            m43 = nats_merged_43(n, thr, freeze)
            print(
                f"    freeze={freeze} ρ={thr:.2f}  case_nats={cs['nats']:.2f} "
                f"unif_nats={cs['nats_rho_if_uniform']:.2f} {cs['bottleneck']} "
                f"4/3_lost={m43['lost']} unmerged={m43['nats_unmerged']}"
            )


if __name__ == "__main__":
    main()
