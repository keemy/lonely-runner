#!/usr/bin/env python3
"""Kannan covering vs coordinate obstruction for freeze-6 Helly.

Two questions:
  1. Do Q-scaled LLL Babai leftovers of n=12 speed vectors ever fail
     Helly at ρ=4/5 with a concentrated (twoC > 0.16 E) pair?
  2. If so, does Kannan on last-two / Fourier-support / first-two
     produce a residual with Helly ≤ 0.4 √E?

Also sweeps a compact 2D size-reduced Lovász model (no ambient lattice)
to see whether covering can fail even in the abstract 2-plane.
"""
from __future__ import annotations

import itertools
import math
import sys

import numpy as np

sys.path.insert(0, "/Users/negative/workspace/lonely-runner/scripts")
from zonotope_prove import (  # noqa: E402
    gram_schmidt,
    lll_reduce,
    q_allikvere,
)


RHO = 4 / 5
CAP = RHO * 0.5  # 0.4


def helly_ratio(e, v):
    """max_ij |vi ej - vj ei| / ((vi+vj) √E_placeholder) — returns max |P|/(vi+vj)."""
    n = len(v)
    worst = 0.0
    pair = (0, 1)
    for i, j in itertools.combinations(range(n), 2):
        P = abs(v[i] * e[j] - v[j] * e[i])
        s = v[i] + v[j]
        if s <= 0:
            continue
        r = P / s
        if r > worst:
            worst = r
            pair = (i, j)
    return worst, pair


def twoC(e):
    n = len(e)
    best = 0.0
    pair = (0, 1)
    for i, j in itertools.combinations(range(n), 2):
        s = e[i] ** 2 + e[j] ** 2
        if s > best:
            best = s
            pair = (i, j)
    return best, pair


def sparsity(e, i, j):
    off = sum(e[k] ** 2 for k in range(len(e)) if k not in (i, j))
    tot = float(np.dot(e, e))
    return off / tot if tot > 1e-18 else 0.0


def projected_q_basis(v, q):
    s = 1.0 / np.sqrt(q)
    vS = s * v
    N = float(np.dot(vS, vS))
    cols = []
    for i in range(len(v) - 1):
        z = np.zeros(len(v))
        z[i] = s[i]
        cols.append(z - (np.dot(z, vS) / N) * vS)
    return np.stack(cols, axis=1), vS, s


def size_reduce_pair(B, p, q):
    """Size-reduce column q against column p. Returns copy."""
    B = np.array(B, dtype=float, copy=True)
    Gs, t = gram_schmidt(B)
    if t[p] < 1e-18:
        return B
    mu = float(np.dot(B[:, q], Gs[:, p]) / t[p])
    B[:, q] = B[:, q] - round(mu) * B[:, p]
    return B


def kannan_shift(B, Gs, t, mu, theta, p, q, d0, d1):
    """Residual GS coeffs after subtracting d0 b_p + d1 b_q.

    b_p = g_p + sum_{k<p} mu_{p k} g_k
    b_q = g_q + sum_{k<q} mu_{q k} g_k
    """
    th = np.array(theta, dtype=float, copy=True)
    # subtract d0 * b_p
    th[p] -= d0
    for k in range(p):
        th[k] -= d0 * mu[p, k]
    # subtract d1 * b_q
    th[q] -= d1
    for k in range(q):
        th[k] -= d1 * mu[q, k]
    return th


def gs_mu(B, Gs, t):
    d = B.shape[1]
    mu = np.zeros((d, d))
    for i in range(d):
        for j in range(i):
            if t[j] > 1e-18:
                mu[i, j] = float(np.dot(B[:, i], Gs[:, j]) / t[j])
    return mu


def eval_residual(Gs, th, unscale, v):
    eS = Gs @ th
    e_un = unscale * eS
    H, pair = helly_ratio(e_un, v)
    S = float(np.dot(eS, eS))
    tc, tp = twoC(eS)
    return H, pair, S, tc, tp, eS, e_un


def scan_vector(v, tag, max_s=11, rng=None, interior=False):
    v = np.asarray(v, dtype=float)
    n = len(v)
    u = v / np.max(v)
    q = q_allikvere(u)
    B0, vS, s = projected_q_basis(v, q)
    B = lll_reduce(B0)
    Gs, t = gram_schmidt(B)
    mu = gs_mu(B, Gs, t)
    unscale = np.sqrt(q)
    d = B.shape[1]
    rows = []
    for s_len in range(7, min(max_s, d) + 1):
        E = float(np.sum(t[:s_len]))
        if E < 1e-18:
            continue
        cap = CAP * math.sqrt(E)
        rr = s_len
        # corners: all if small, else random
        rng = rng or np.random.default_rng(0)
        if rr <= 8:
            corners = list(itertools.product([-0.5, 0.5], repeat=rr))
        else:
            corners = [tuple(rng.choice([-0.5, 0.5], size=rr)) for _ in range(256)]
            corners.append(tuple([0.5] * rr))
        if interior:
            for _ in range(64):
                corners.append(tuple(rng.uniform(-0.5, 0.5, size=rr)))
        for th0 in corners:
            theta = np.zeros(d)
            theta[:rr] = th0
            H, pair, S, tc, tp, eS, e_un = eval_residual(
                Gs[:, :d], theta, unscale, v
            )
            if H <= cap + 1e-12:
                continue
            # Helly fail at this Babai leftover
            i, j = pair
            sp = sparsity(eS, i, j)
            def plane_min(pp, qq, dmax=1):
                hmin = H
                for d0, d1 in itertools.product(range(-dmax, dmax + 1), repeat=2):
                    th2 = kannan_shift(B, Gs, t, mu, theta, pp, qq, d0, d1)
                    H2, *_ = eval_residual(Gs, th2, unscale, v)
                    hmin = min(hmin, H2)
                return hmin

            last2 = plane_min(rr - 2, rr - 1)
            first2 = plane_min(0, 1)
            # explicit 1D step along b0 / b_last for the current worst pair
            i, j = pair
            def wedge_un(e):
                return v[i] * e[j] - v[j] * e[i]

            e_un0 = unscale * (Gs @ theta)
            A = wedge_un(e_un0)
            u0 = wedge_un(unscale * B[:, 0])
            ul = wedge_un(unscale * B[:, rr - 1])
            capW = cap * (v[i] + v[j])

            def helly_after(d0, d1, pp, qq):
                th2 = kannan_shift(B, Gs, t, mu, theta, pp, qq, d0, d1)
                H2, *_ = eval_residual(Gs, th2, unscale, v)
                return H2 / cap

            step0 = helly_after(0, 0, 0, 1)
            if abs(A) > capW + 1e-15 and abs(u0) > 1e-15:
                d0 = int(np.sign(A) * np.sign(u0))
                step0 = min(step0, helly_after(d0, 0, 0, 1))
            stepl = helly_after(0, 0, rr - 2, rr - 1)
            if abs(A) > capW + 1e-15 and abs(ul) > 1e-15:
                dl = int(np.sign(A) * np.sign(ul))
                stepl = min(stepl, helly_after(0, dl, rr - 2, rr - 1))
            mag = np.abs(theta[:rr]) * np.sqrt(np.maximum(t[:rr], 0))
            order = np.argsort(mag)[::-1]
            pF, qF = int(order[0]), int(order[1])
            if pF > qF:
                pF, qF = qF, pF
            hF = plane_min(pF, qF)
            hcons = min(last2, first2)
            for k in range(1, rr - 1):
                hcons = min(hcons, plane_min(k, k + 1))
            hany = hcons
            if min(last2, first2) > cap:
                for a, b in itertools.combinations(range(rr), 2):
                    hany = min(hany, plane_min(a, b))
            rows.append(
                {
                    "tag": tag,
                    "s": s_len,
                    "H/cap": H / cap,
                    "S/E": S / E,
                    "twoC/E": tc / E,
                    "off": sp,
                    "pair": pair,
                    "t_last/E": t[rr - 1] / E,
                    "last2": last2 / cap,
                    "first2": first2 / cap,
                    "step0": step0,
                    "stepl": stepl,
                    "fourier": hF / cap,
                    "consec": hcons / cap,
                    "any2": hany / cap,
                }
            )
    return rows, t


def c1_two_scale(n, t, eps):
    return np.array([1.0] + [t] * (n - 2) + [eps], dtype=float)


def random_speeds(n, rng, vmax=40):
    vals = rng.choice(np.arange(1, vmax + 1), size=n, replace=False)
    vals = np.sort(vals)[::-1]
    return vals.astype(float)


def sweep_real(n=12, samples=40, vmax=40, seed=1, interior=False):
    rng = np.random.default_rng(seed)
    all_rows = []
    for t in (0.06, 0.08, 0.10, 0.12, 0.15, 0.20, 0.25, 0.35, 0.50, 0.70):
        for eps in (0.3 * t, 0.6 * t, t, min(t, 0.02)):
            if eps <= 0:
                continue
            v = c1_two_scale(n, t, eps)
            rows, _ = scan_vector(
                v, f"c1 t={t:.2f} e={eps:.3f}", rng=rng, interior=interior
            )
            all_rows.extend(rows)
    for i in range(samples):
        v = random_speeds(n, rng, vmax=vmax)
        rows, _ = scan_vector(v, f"rand{i}", rng=rng, interior=interior)
        all_rows.extend(rows)
    v = np.arange(1, n + 1, dtype=float)
    rows, _ = scan_vector(v, "1..n", rng=rng, interior=interior)
    all_rows.extend(rows)
    # highly unbalanced
    v = np.array([100.0] + [1.0] * (n - 1))
    rows, _ = scan_vector(v, "spike100", rng=rng, interior=interior)
    all_rows.extend(rows)
    v = np.array([50.0, 49.0] + list(range(1, n - 1)), dtype=float)
    rows, _ = scan_vector(v, "near2", rng=rng, interior=interior)
    all_rows.extend(rows)
    return all_rows


def abstract_2d_cover(grid=21, trials=200, seed=0):
    """Size-reduced 2D Lovász plane in v^⊥. Leftover = Babai corner of 2D.
    Not necessarily 2-sparse. Reports worst Helly after Kannan-2.
    """
    rng = np.random.default_rng(seed)
    n = 12
    worst_babai = 0.0
    worst_kan = 0.0
    fail_kan = 0
    fail_bab = 0
    ntot = 0
    for _ in range(trials):
        v = rng.uniform(0.05, 1.0, size=n)
        v.sort()
        v = v[::-1]
        # random 2D ONB of v^⊥
        A = rng.normal(size=(n, 2))
        A = A - np.outer(v, A.T @ v) / np.dot(v, v)
        Q, _ = np.linalg.qr(A)
        g0, g1 = Q[:, 0], Q[:, 1]
        t0 = rng.uniform(0.05, 0.8)
        mu = rng.uniform(-0.5, 0.5)
        # Lovász: t1 >= (0.75 - mu^2) t0
        t1min = (0.75 - mu * mu) * t0
        t1 = rng.uniform(t1min, t1min + 0.5)
        E = t0 + t1
        g0s = math.sqrt(t0) * g0
        g1s = math.sqrt(t1) * g1
        b0 = g0s
        b1 = g1s + mu * g0s
        cap = CAP * math.sqrt(E)
        for s0, s1 in itertools.product([-0.5, 0.5], repeat=2):
            ntot += 1
            e = s0 * g0s + s1 * g1s
            H, _ = helly_ratio(e, v)
            worst_babai = max(worst_babai, H / cap)
            if H > cap + 1e-12:
                fail_bab += 1
            hmin = H
            for d0, d1 in itertools.product([-1, 0, 1], repeat=2):
                e2 = e - d0 * b0 - d1 * b1
                H2, _ = helly_ratio(e2, v)
                hmin = min(hmin, H2)
            worst_kan = max(worst_kan, hmin / cap)
            if hmin > cap + 1e-12:
                fail_kan += 1
    return {
        "ntot": ntot,
        "fail_babai": fail_bab,
        "fail_kannan": fail_kan,
        "worst_babai_over": worst_babai,
        "worst_kannan_over": worst_kan,
    }


def abstract_2d_sparse(trials=400, seed=2):
    """Force leftover ∥ pairBeta in a 2-plane spanned by two GS vectors
    that realize a rotated ONB of (pairBeta, w_off). Then Kannan-2.
    """
    rng = np.random.default_rng(seed)
    n = 12
    stats = {
        "n": 0,
        "helly_fail": 0,
        "kan_fail": 0,
        "worst_bab": 0.0,
        "worst_kan": 0.0,
        "S_over": 0.0,
    }
    for _ in range(trials):
        v = rng.uniform(0.05, 1.0, size=n)
        v.sort()
        v = v[::-1]
        i, j = 0, 1
        # pairBeta in v coordinates? Helly uses unscaled v, leftover e unscaled.
        # Work unscaled: pairBeta = (-v_j, v_i, 0..) already ⊥? pairBeta·v = 0 yes.
        beta = np.zeros(n)
        beta[i] = -v[j]
        beta[j] = v[i]
        beta = beta / np.linalg.norm(beta)
        # w off-support, ⊥ v and ⊥ beta (auto if off-support ⊥ v_off)
        w = np.zeros(n)
        w[2:] = rng.normal(size=n - 2)
        # make ⊥ v
        # w·v = w_off · v_off
        vo = v[2:]
        if np.dot(vo, vo) > 1e-18:
            w[2:] = w[2:] - (np.dot(w[2:], vo) / np.dot(vo, vo)) * vo
        nw = np.linalg.norm(w)
        if nw < 1e-12:
            continue
        w = w / nw
        # ONB of plane
        phi = rng.uniform(0, 2 * math.pi)
        u0 = math.cos(phi) * beta + math.sin(phi) * w
        u1 = -math.sin(phi) * beta + math.cos(phi) * w
        t0 = rng.uniform(0.05, 0.7)
        mu = rng.uniform(-0.5, 0.5)
        t1min = (0.75 - mu * mu) * t0
        t1 = rng.uniform(t1min, max(t1min, 0.64) * rng.uniform(0.8, 1.4))
        E = t0 + t1
        if t1 > (16 / 25) * E:
            # htr_big analogue: skip, energy already wins
            continue
        g0 = math.sqrt(t0) * u0
        g1 = math.sqrt(t1) * u1
        b0 = g0
        b1 = g1 + mu * g0
        cap = CAP * math.sqrt(E)
        # leftover on pairBeta with |θ|≤1/2: e = λ beta, S=λ²,
        # e = θ0 g0 + θ1 g1 ⇒ θ0 √t0 = λ cosφ, θ1 √t1 = λ sinφ
        # need |θ|≤1/2 so |λ| ≤ min(0.5 √t0 / |cos|, 0.5 √t1 / |sin|)
        cph, sph = math.cos(phi), math.sin(phi)
        lim = 1e9
        if abs(cph) > 1e-9:
            lim = min(lim, 0.5 * math.sqrt(t0) / abs(cph))
        if abs(sph) > 1e-9:
            lim = min(lim, 0.5 * math.sqrt(t1) / abs(sph))
        if not math.isfinite(lim) or lim < 1e-15:
            continue
        for sign in (1.0, -1.0):
            lam = sign * lim  # Babai-tight
            e = lam * beta
            S = lam * lam
            if S <= 0.16 * E + 1e-14:
                continue
            H, _ = helly_ratio(e, v)
            stats["n"] += 1
            stats["worst_bab"] = max(stats["worst_bab"], H / cap)
            stats["S_over"] = max(stats["S_over"], S / E)
            if H > cap + 1e-12:
                stats["helly_fail"] += 1
            hmin = H
            for d0, d1 in itertools.product([-1, 0, 1], repeat=2):
                e2 = e - d0 * b0 - d1 * b1
                H2, _ = helly_ratio(e2, v)
                hmin = min(hmin, H2)
            stats["worst_kan"] = max(stats["worst_kan"], hmin / cap)
            if hmin > cap + 1e-12:
                stats["kan_fail"] += 1
    return stats


def sweep_gaussian_lattice(n=12, trials=40, seed=3):
    """LLL of a Gaussian basis of v^⊥ (no Q-scaled integer structure)."""
    rng = np.random.default_rng(seed)
    rows = []
    for i in range(trials):
        v = rng.uniform(0.2, 1.0, size=n)
        v.sort()
        v = v[::-1]
        A = rng.normal(size=(n, n - 1))
        A = A - np.outer(v, A.T @ v) / np.dot(v, v)
        B = lll_reduce(A)
        # reuse scan guts by faking q=1
        q = np.ones(n)

        def scan_B():
            Gs, t = gram_schmidt(B)
            mu = gs_mu(B, Gs, t)
            unscale = np.ones(n)
            d = B.shape[1]
            out = []
            for s_len in range(7, min(11, d) + 1):
                E = float(np.sum(t[:s_len]))
                cap = CAP * math.sqrt(E)
                rr = s_len
                corners = list(itertools.product([-0.5, 0.5], repeat=min(rr, 7)))
                if rr > 7:
                    extra = [tuple(rng.choice([-0.5, 0.5], size=rr)) for _ in range(32)]
                    corners = [c + (0.5,) * (rr - 7) for c in corners[:16]] + extra
                for th0 in corners:
                    theta = np.zeros(d)
                    theta[: len(th0)] = th0[:rr] if len(th0) >= rr else list(th0) + [0] * (rr - len(th0))
                    theta = theta[:d]
                    if len(th0) < rr:
                        theta[: len(th0)] = th0
                    H, pair, S, tc, tp, eS, e_un = eval_residual(Gs, theta, unscale, v)
                    if H <= cap + 1e-12:
                        continue

                    def plane_min(pp, qq):
                        hmin = H
                        for d0, d1 in itertools.product([-1, 0, 1], repeat=2):
                            th2 = kannan_shift(B, Gs, t, mu, theta, pp, qq, d0, d1)
                            H2, *_ = eval_residual(Gs, th2, unscale, v)
                            hmin = min(hmin, H2)
                        return hmin

                    last2 = plane_min(rr - 2, rr - 1) / cap
                    first2 = plane_min(0, 1) / cap
                    out.append(
                        {
                            "tag": f"gaus{i}",
                            "s": s_len,
                            "H/cap": H / cap,
                            "S/E": S / E,
                            "twoC/E": tc / E,
                            "off": sparsity(eS, *pair),
                            "pair": pair,
                            "t_last/E": t[rr - 1] / E,
                            "last2": last2,
                            "first2": first2,
                            "fourier": min(last2, first2),
                            "consec": min(last2, first2),
                            "any2": min(last2, first2),
                        }
                    )
            return out

        rows.extend(scan_B())
    return rows


def main():
    print("=== abstract 2D random plane (not forced 2-sparse) ===")
    r = abstract_2d_cover(trials=300)
    print(r)

    print("\n=== abstract 2-sparse leftover in rotated ONB plane ===")
    r2 = abstract_2d_sparse(trials=800)
    print(r2)

    print("\n=== real Q-scaled LLL n=12 (more samples, interior θ) ===")
    rows = sweep_real(n=12, samples=80, vmax=80, seed=2, interior=True)
    print(f"Helly-failing Babai leftovers: {len(rows)}")
    if not rows:
        print("NONE — coordinate obstruction empirically holds on this sample")
        return
    rows.sort(key=lambda x: -x["H/cap"])
    print(
        f"{'tag':<22} {'s':>2} {'H/c':>6} {'S/E':>6} {'2C/E':>6} {'off':>6} "
        f"{'last2':>6} {'fst2':>6} {'four':>6} {'tL/E':>6}"
    )
    for x in rows[:40]:
        print(
            f"{x['tag']:<22} {x['s']:2d} {x['H/cap']:6.3f} {x['S/E']:6.3f} "
            f"{x['twoC/E']:6.3f} {x['off']:6.3f} {x['last2']:6.3f} "
            f"{x['first2']:6.3f} {x['fourier']:6.3f} {x['t_last/E']:6.3f}"
        )
    still3 = [x for x in rows if min(x["last2"], x["first2"], x["fourier"]) > 1 + 1e-9]
    still2 = [x for x in rows if min(x["last2"], x["first2"]) > 1 + 1e-9]
    stillL = [x for x in rows if x["last2"] > 1 + 1e-9]
    stillF = [x for x in rows if x["first2"] > 1 + 1e-9]
    stillC = [x for x in rows if x["consec"] > 1 + 1e-9]
    stillA = [x for x in rows if x["any2"] > 1 + 1e-9]
    print(f"fail after last2: {len(stillL)}/{len(rows)}")
    print(f"fail after first2: {len(stillF)}/{len(rows)}")
    print(f"fail after last2 AND first2: {len(still2)}/{len(rows)}")
    print(f"fail after last2 AND first2 AND fourier: {len(still3)}/{len(rows)}")
    print(f"fail after every consecutive pair: {len(stillC)}/{len(rows)}")
    print(f"fail after every 2-index Kannan: {len(stillA)}/{len(rows)}")
    print(f"worst consec/cap={max(x['consec'] for x in rows):.4f}  "
          f"worst any2/cap={max(x['any2'] for x in rows):.4f}")
    print(f"worst first2/cap={max(x['first2'] for x in rows):.4f}  "
          f"worst last2/cap={max(x['last2'] for x in rows):.4f}")
    nstep0 = sum(1 for x in rows if x.get("step0", 9) > 1)
    nstepl = sum(1 for x in rows if x.get("stepl", 9) > 1)
    nstep = sum(1 for x in rows if min(x.get("step0", 9), x.get("stepl", 9)) > 1)
    print(
        f"explicit 1D step b0 fail {nstep0}/{len(rows)}  "
        f"b_last fail {nstepl}/{len(rows)}  both {nstep}/{len(rows)}"
    )
    if rows:
        print(
            f"  worst step0={max(x.get('step0', 0) for x in rows):.4f}  "
            f"worst stepl={max(x.get('stepl', 0) for x in rows):.4f}  "
            f"worst min={max(min(x.get('step0', 9), x.get('stepl', 9)) for x in rows):.4f}"
        )
    if still2:
        print("worst last2+first2 survivors:")
        still2.sort(key=lambda x: -min(x["last2"], x["first2"]))
        for x in still2[:15]:
            print(
                f"  {x['tag']} s={x['s']} last2={x['last2']:.3f} "
                f"first2={x['first2']:.3f} four={x['fourier']:.3f} off={x['off']:.3f}"
            )
    first_fail = [x for x in rows if x["first2"] > 1 + 1e-9]
    print("first2 failures (last2 should save):")
    for x in first_fail:
        print(
            f"  {x['tag']} s={x['s']} H={x['H/cap']:.3f} last2={x['last2']:.3f} "
            f"first2={x['first2']:.3f} off={x['off']:.3f} twoC={x['twoC/E']:.3f}"
        )
    # C1-only
    c1 = [x for x in rows if x["tag"].startswith("c1")]
    print(f"\nC1 Helly-failing corners: {len(c1)}")
    if c1:
        print(
            f"  C1 worst H/cap={max(x['H/cap'] for x in c1):.3f} "
            f"worst last2={max(x['last2'] for x in c1):.3f} "
            f"worst first2={max(x['first2'] for x in c1):.3f}"
        )

    print("\n=== Q-scaled KZ without size reduction (inflate μ) ===")
    rng = np.random.default_rng(4)
    bad = 0
    tot = 0
    worst = 0.0
    for i in range(20):
        v = random_speeds(12, rng, vmax=50)
        q = q_allikvere(v / np.max(v))
        B0, _, _ = projected_q_basis(v, q)
        B = lll_reduce(B0)
        # destroy size reduction on first two and last two
        B[:, 1] = B[:, 1] + 3 * B[:, 0]
        if B.shape[1] >= 7:
            B[:, 6] = B[:, 6] + 3 * B[:, 5]
        Gs, t = gram_schmidt(B)
        mu = gs_mu(B, Gs, t)
        unscale = np.sqrt(q)
        d = B.shape[1]
        for s_len in range(7, min(11, d) + 1):
            E = float(np.sum(t[:s_len]))
            cap = CAP * math.sqrt(E)
            rr = s_len
            for th0 in itertools.product([-0.5, 0.5], repeat=min(rr, 6)):
                theta = np.zeros(d)
                theta[: len(th0)] = th0
                if rr > len(th0):
                    theta[len(th0) : rr] = 0.5
                H, pair, S, tc, tp, eS, e_un = eval_residual(Gs, theta, unscale, v)
                if H <= cap:
                    continue
                tot += 1

                def pmin(pp, qq):
                    hmin = H
                    for d0, d1 in itertools.product([-1, 0, 1], repeat=2):
                        th2 = kannan_shift(B, Gs, t, mu, theta, pp, qq, d0, d1)
                        H2, *_ = eval_residual(Gs, th2, unscale, v)
                        hmin = min(hmin, H2)
                    return hmin / cap

                m = min(pmin(0, 1), pmin(rr - 2, rr - 1))
                worst = max(worst, m)
                if m > 1 + 1e-9:
                    bad += 1
    print(f"inflated-μ Helly-failing corners {tot}, still fail first2|last2 {bad}, worst min={worst:.4f}")

    print("\n=== Gaussian v^⊥ LLL (no integer Q-structure) ===")
    grows = sweep_gaussian_lattice(trials=30)
    print(f"Helly-failing: {len(grows)}")
    if grows:
        n1 = sum(1 for x in grows if x["first2"] > 1)
        n2 = sum(1 for x in grows if x["last2"] > 1)
        n12 = sum(1 for x in grows if min(x["first2"], x["last2"]) > 1)
        print(
            f"  fail first2 {n1}/{len(grows)}  last2 {n2}/{len(grows)}  "
            f"both {n12}/{len(grows)}"
        )
        print(
            f"  worst first2={max(x['first2'] for x in grows):.4f}  "
            f"worst last2={max(x['last2'] for x in grows):.4f}  "
            f"worst min={max(min(x['first2'], x['last2']) for x in grows):.4f}"
        )


if __name__ == "__main__":
    main()
