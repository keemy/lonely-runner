#!/usr/bin/env python3
"""probe_breakthrough_code.py -- falsification probes for ideas/BREAKTHROUGH_RESEARCH_CODE.md

Lightweight (single-thread, numpy/scipy only) probes of the level-1 cover problem
used by tools/solver (CoverTables in tools/solver/src/math.rs):

  time t in 1..half, speed v in 1..half, half = (p-1)/2,
  v covers t  <=>  !gap_holds(n, t, p, v)  <=>  (n+1) * dist(t*v mod p, p) < p.

Subcommands
  logcheck  --n N --p P           verify that every cover mask is a cyclic translate of ONE set L
                                  in discrete-log coordinates (X_p = (Z/p)^*/{+-1} ~ Z_m), and print
                                  the memory footprint of the per-prime GPU tables vs the 1-row form.
  sample    --n N --p P --rem R   Knuth random descent (acc[0]=1 like cover_dfs, MRV time branching,
                                  sibling forbids, capacity bound) down to rem = R; keep the nodes that
                                  survive the exact LP bound (scipy/HiGHS) -- these are the nodes any
                                  LP-strength solver must expand -- and measure on them:
                                    * U / alive-candidate geometry, per-candidate wgain cost model
                                      (full-width NW words vs U-compressed words),
                                    * earlier-sibling set dominance rate (swap-closure lever),
                                    * dilation stabilizer of the partial set (O6+/dynamic-stabilizer lever),
                                    * overlap with dilates of the tight orbit {1..n} (tight-neighbourhood lever),
                                    * optional exact integer optimum via scipy.milp (integrality gap).
  all                             run the default instance battery used in the report.

All output is printed as compact text + one JSON line per instance (prefix "JSON ").
Keep it light: no threads, no GPU.  py_compile clean on Python 3.9.
"""

from __future__ import annotations

import argparse
import json
import math
import random
import sys
import time
from typing import Dict, List, Optional, Tuple

import numpy as np

try:
    from scipy.optimize import linprog, milp, LinearConstraint, Bounds
    HAVE_SCIPY = True
except Exception:  # pragma: no cover
    HAVE_SCIPY = False


# ----------------------------------------------------------------------------------------------
# Instance tables
# ----------------------------------------------------------------------------------------------

def dist_mod(x: int, q: int) -> int:
    r = x % q
    return min(r, q - r)


def gap_holds(n: int, t: int, q: int, v: int) -> bool:
    return (n + 1) * dist_mod(t * v, q) >= q


class Inst:
    """Dense boolean cover matrix M[v, t-1] (v = 0 row unused)."""

    def __init__(self, n: int, p: int):
        assert p % 2 == 1 and p >= 3
        self.n, self.p = n, p
        self.half = (p - 1) // 2
        h = self.half
        t = np.arange(1, h + 1, dtype=np.int64)
        v = np.arange(0, h + 1, dtype=np.int64)
        prod = (v[:, None] * t[None, :]) % p
        d = np.minimum(prod, p - prod)
        M = ((n + 1) * d < p)
        M[0, :] = False
        self.M = M  # (h+1) x h bool
        self.Mi = M.astype(np.float64)
        self.nw32 = (h + 31) // 32
        self.L_size = int(M[1].sum())

    # discrete log --------------------------------------------------------------------------
    def primitive_root(self) -> int:
        p = self.p
        phi = p - 1
        fac = []
        x = phi
        d = 2
        while d * d <= x:
            if x % d == 0:
                fac.append(d)
                while x % d == 0:
                    x //= d
            d += 1
        if x > 1:
            fac.append(x)
        for g in range(2, p):
            if all(pow(g, phi // f, p) != 1 for f in fac):
                return g
        raise ValueError("no primitive root")

    def log_table(self) -> Tuple[int, Dict[int, int]]:
        """log of x in X_p = units/{+-1} (fold x to 1..half), values mod m = half."""
        p, h = self.p, self.half
        g = self.primitive_root()
        lg: Dict[int, int] = {}
        x = 1
        for k in range(p - 1):
            f = x if x <= h else p - x
            if f not in lg:
                lg[f] = k % h
            x = (x * g) % p
        return g, lg


def popcount_rows(B: np.ndarray) -> np.ndarray:
    return B.sum(axis=-1)


# ----------------------------------------------------------------------------------------------
# logcheck
# ----------------------------------------------------------------------------------------------

def cmd_logcheck(n: int, p: int, quiet: bool = False) -> dict:
    I = Inst(n, p)
    h = I.half
    g, lg = I.log_table()
    # L = log of times covered by speed 1 (= log B)
    L = sorted(lg[t] for t in range(1, h + 1) if I.M[1, t - 1])
    Lset = set(L)
    ok = True
    for v in range(1, h + 1):
        lv = lg[v]
        covered = {lg[t] for t in range(1, h + 1) if I.M[v, t - 1]}
        expect = {(x - lv) % h for x in Lset}
        if covered != expect:
            ok = False
            break
    # Hankel check in log coordinates: Mlog[i][j] = M[exp i][exp j] == Lbit[(i + j) mod m], and the
    # transposed 4-bit nibble table (CoverTables.mask_nibs, speeds in log order) equals H[4*nib + i]
    # for the single 2m-entry window table H[x] = sum_j Lbit[(x + j) mod m] << j.
    ex = {k: v for v, k in lg.items()}  # log -> folded value
    Lbit = np.zeros(h, dtype=bool)
    Lbit[L] = True
    idx = np.array([ex[i] for i in range(h)])
    Mlog = I.M[idx][:, idx - 1]
    ii, jj = np.meshgrid(np.arange(h), np.arange(h), indexing="ij")
    hankel_ok = bool((Mlog == Lbit[(ii + jj) % h]).all())
    H = np.zeros(2 * h + 8, dtype=np.int64)
    for x in range(2 * h + 8):
        H[x] = sum(int(Lbit[(x + j) % h]) << j for j in range(4))
    n_nibs = (h + 3) // 4
    nib_ok = True
    for nb in range(n_nibs):
        for i in range(h):
            bits = 0
            for j in range(4):
                tj = 4 * nb + j
                if tj < h and Mlog[i, tj]:
                    bits |= 1 << j
            # bits beyond m are masked by U in pattab; compare on valid bits only
            valid = (1 << max(0, min(4, h - 4 * nb))) - 1
            if (H[4 * nb + i] & valid) != bits:
                nib_ok = False
                break
        if not nib_ok:
            break
    ok = ok and hankel_ok
    # per-prime GPU table footprints (cuda/cover_dfs.cu masks_soa + coverer_bits_soa, MAX_H padded)
    max_h = {4: 128, 5: 160, 7: 224, 8: 256, 10: 320, 12: 384, 14: 448, 16: 512, 20: 640}
    nwk = min(k for k in max_h if max_h[k] >= h)
    masks_soa = nwk * max_h[nwk] * 4
    cov_soa = ((h + 1 + 31) // 32) * max_h[nwk] * 4
    mask_nibs = ((h + 3) // 4) * (((h + 1) + 15) & ~15)
    one_row = 2 * ((h + 31) // 32) * 4  # L doubled (wrap-free funnel shifts) as u32 words
    coverers_soa = len(L) * max_h[nwk] * 2
    res = dict(n=n, p=p, half=h, g=g, L_size=len(L), translate_structure=ok, hankel=hankel_ok,
               hankel_nibbles=nib_ok, nw_kernel=nwk, coverers_soa_bytes=coverers_soa,
               hankel_nib_table_bytes=2 * h + 8,
               masks_soa_bytes=masks_soa, coverer_bits_soa_bytes=cov_soa, mask_nibs_bytes=mask_nibs,
               log_L_doubled_bytes=one_row,
               table_shrink=round((masks_soa + cov_soa + coverers_soa) / (one_row + len(L) * 2), 1))
    if not quiet:
        print(f"[logcheck] n={n} p={p} half={h} g={g} |L|={len(L)} translate+hankel={ok} "
              f"hankel_nibbles={nib_ok} nw={nwk} GPU tables: masks_soa={masks_soa}B "
              f"coverer_bits_soa={cov_soa}B coverers_soa={coverers_soa}B (sum {masks_soa + cov_soa + coverers_soa}B) "
              f"-> log form: L-row {one_row}B + L-list {len(L) * 2}B ({res['table_shrink']}x smaller); "
              f"CPU mask_nibs={mask_nibs}B -> Hankel nibble row {2 * h + 8}B")
    return res


# ----------------------------------------------------------------------------------------------
# LP / IP
# ----------------------------------------------------------------------------------------------

def lp_value(A: np.ndarray) -> float:
    """A: |U| x |V| 0/1 incidence (rows = uncovered times, cols = allowed speeds). min sum x."""
    nu, nv = A.shape
    if nu == 0:
        return 0.0
    if nv == 0:
        return math.inf
    if (A.sum(axis=1) == 0).any():
        return math.inf
    r = linprog(c=np.ones(nv), A_ub=-A.astype(float), b_ub=-np.ones(nu), bounds=(0, 1), method="highs")
    if r.status != 0:
        return math.inf
    return float(r.fun)


def ip_value(A: np.ndarray, time_limit: float) -> Tuple[Optional[float], bool]:
    nu, nv = A.shape
    if nu == 0:
        return 0.0, True
    if (A.sum(axis=1) == 0).any():
        return math.inf, True
    cons = LinearConstraint(A.astype(float), lb=np.ones(nu), ub=np.full(nu, np.inf))
    r = milp(c=np.ones(nv), constraints=[cons], integrality=np.ones(nv), bounds=Bounds(0, 1),
             options={"time_limit": time_limit, "disp": False})
    if r.x is None:
        return None, False
    opt = (r.status == 0)
    # lower bound from the MIP dual bound if not optimal
    if not opt:
        lb = getattr(r, "mip_dual_bound", None)
        return (float(lb) if lb is not None else None), False
    return float(round(r.fun)), True


# ----------------------------------------------------------------------------------------------
# Sampler
# ----------------------------------------------------------------------------------------------

def fold(x: int, p: int) -> int:
    x %= p
    return x if x <= (p - 1) // 2 else p - x


def stabilizer_size(P: List[int], p: int) -> int:
    S = set(fold(s, p) for s in P)
    cands = set()
    s0 = P[0]
    inv0 = pow(s0, p - 2, p)
    for s in P:
        cands.add(fold(s * inv0, p))
    cnt = 0
    for a in cands:
        if all(fold(a * s, p) in S for s in S):
            cnt += 1
    return cnt  # includes a = 1


def tight_overlap(P: List[int], p: int, N: int) -> int:
    """max_a |{s in P : fold(a^{-1} s) <= N}| (overlap with a dilate of the tight orbit {1..N})."""
    h = (p - 1) // 2
    best = 0
    Ps = [s % p for s in P]
    for a in range(1, h + 1):
        ia = pow(a, p - 2, p)
        c = 0
        for s in Ps:
            if fold(s * ia, p) <= N:
                c += 1
        if c > best:
            best = c
    return best


def descend(I: Inst, rem_target: int, rng: random.Random):
    """One Knuth descent. Returns (status, node dict | None, weight, dead_rem)."""
    n, h = I.n, I.half
    M = I.M
    covered = M[1].copy()
    allowed = np.ones(h + 1, dtype=bool)
    allowed[0] = False
    allowed[1] = False  # used
    acc = [1]
    weight = 1.0
    while True:
        rem = n - len(acc)
        U = ~covered
        nu = int(U.sum())
        if nu == 0:
            return "cover_early", None, weight, rem
        if rem == 0:
            return "dead_rem0", None, weight, rem
        Msub = M[:, U]  # (h+1) x nu
        gains = Msub.sum(axis=1) * allowed
        # capacity bound: sum of top-rem gains must reach |U|
        top = np.sort(gains)[::-1][:rem]
        if int(top.sum()) < nu:
            return "cap", None, weight, rem
        deg = (Msub & allowed[:, None]).sum(axis=0)
        if int(deg.min()) == 0:
            return "deg0", None, weight, rem
        if rem == rem_target:
            node = dict(acc=list(acc), U=U.copy(), allowed=allowed.copy(), rem=rem, nu=nu)
            return "target", node, weight, rem
        j = int(np.argmin(deg))  # MRV (ties -> smallest t, like the solver)
        t_idx = np.nonzero(U)[0][j]
        C = np.nonzero(M[:, t_idx] & allowed)[0]
        # branch order proxy: descending gain (solver's LR_BRANCH orders by weighted gain)
        C = C[np.argsort(-gains[C], kind="stable")]
        i = rng.randrange(len(C))
        weight *= len(C)
        for c in C[:i]:
            allowed[c] = False
        c = int(C[i])
        allowed[c] = False
        acc.append(c)
        covered = covered | M[c]


def dual_bound_prune(I: Inst, U: np.ndarray, allowed: np.ndarray, rem: int, rounds: int = 6) -> Tuple[bool, float]:
    """Cheap wgain-style Lagrangian bound (valid for ANY y >= 0): prune iff sum(y) > top_rem(load(y)).
    y is refined by y_t <- y_t / max_{c covers t} load_c (the sbdd4 / LR_WGAIN iterative-weight idea).
    Returns (pruned, best ratio sum(y)/top_rem)."""
    A = I.Mi[allowed][:, U]  # |V| x |U|
    nu = A.shape[1]
    if nu == 0:
        return False, 0.0
    if A.shape[0] == 0:
        return True, math.inf
    y = np.ones(nu)
    best = 0.0
    np.seterr(all="ignore")
    for _ in range(rounds + 1):
        g = A @ y
        top = np.sort(g)[::-1][:rem].sum()
        ratio = y.sum() / top if top > 0 else math.inf
        best = max(best, ratio)
        if ratio > 1.0 + 1e-12:
            return True, best
        ml = (A * g[:, None]).max(axis=0)
        if (ml <= 0).any():
            return True, math.inf
        y = y / ml
    return False, best


def children(I: Inst, U: np.ndarray, allowed: np.ndarray):
    """MRV branching element + ordered candidate list (descending gain)."""
    M = I.M
    Msub = M[:, U]
    gains = Msub.sum(axis=1) * allowed
    deg = (Msub & allowed[:, None]).sum(axis=0)
    j = int(np.argmin(deg))
    t_idx = np.nonzero(U)[0][j]
    C = np.nonzero(M[:, t_idx] & allowed)[0]
    C = C[np.argsort(-gains[C], kind="stable")]
    return C


def descend_bounded(I: Inst, rem_stop: int, rng: random.Random, rounds: int):
    """Random descent with the cheap dual bound at every level; returns node at rem_stop or None."""
    n, h = I.n, I.half
    M = I.M
    covered = M[1].copy()
    allowed = np.ones(h + 1, dtype=bool)
    allowed[0] = False
    allowed[1] = False
    acc = [1]
    weight = 1.0
    while True:
        rem = n - len(acc)
        U = ~covered
        if not U.any() or rem == 0:
            return None, weight
        pr, _ = dual_bound_prune(I, U, allowed, rem, rounds)
        if pr:
            return None, weight
        if rem == rem_stop:
            return dict(acc=list(acc), covered=covered.copy(), allowed=allowed.copy()), weight
        C = children(I, U, allowed)
        if len(C) == 0:
            return None, weight
        i = rng.randrange(len(C))
        weight *= len(C)
        for c in C[:i]:
            allowed[c] = False
        c = int(C[i])
        allowed[c] = False
        acc.append(c)
        covered = covered | M[c]


def subtree_collect(I: Inst, root: dict, rem_target: int, rounds: int, node_cap: int):
    """Full DFS of the subtree under `root` with the cheap bound. Records per-rem visited / expanded
    counts and returns the list of EXPANDED (bound-surviving) nodes at rem_target."""
    n = I.n
    M = I.M
    hist_vis: Dict[int, int] = {}
    hist_exp: Dict[int, int] = {}
    out: List[dict] = []
    budget = [node_cap]

    def rec(acc, covered, allowed):
        if budget[0] <= 0:
            return
        budget[0] -= 1
        rem = n - len(acc)
        U = ~covered
        hist_vis[rem] = hist_vis.get(rem, 0) + 1
        if not U.any():
            hist_exp[rem] = hist_exp.get(rem, 0) + 1
            return  # (early) cover
        if rem == 0:
            return
        pr, _ = dual_bound_prune(I, U, allowed, rem, rounds)
        if pr:
            return
        hist_exp[rem] = hist_exp.get(rem, 0) + 1
        if rem == rem_target:
            out.append(dict(acc=list(acc), U=U.copy(), allowed=allowed.copy(), rem=rem, nu=int(U.sum())))
        if rem <= 1:
            return
        C = children(I, U, allowed)
        al = allowed.copy()
        for c in C:
            al[c] = False
            rec(acc + [int(c)], covered | M[c], al.copy())

    rec(root["acc"], root["covered"], root["allowed"])
    return out, hist_vis, hist_exp


def node_metrics(I: Inst, node: dict, ip_time: float) -> dict:
    M = I.M
    U = node["U"]
    allowed = node["allowed"]
    rem = node["rem"]
    nu = node["nu"]
    Asub = M[:, U] & allowed[:, None]
    gains = Asub.sum(axis=1)
    alive = np.nonzero(gains > 0)[0]
    A = Asub[alive].T  # nu x |alive|
    z = lp_value(A)
    out = dict(rem=rem, nu=nu, alive=int(len(alive)), z_lp=z)
    out["lp_pruned"] = bool(z > rem + 1e-7)
    # --- wgain per-candidate cost model (cuda/cover_dfs.cu: per alive v, per nonzero U word: 1 mask load,
    #     then one smem weight load per set bit of mask&U) ---
    h = I.half
    words = np.zeros(I.nw32, dtype=bool)
    Uidx = np.nonzero(U)[0]
    words[Uidx // 32] = True
    nz_words = int(words.sum())
    comp_words = (nu + 31) // 32
    mean_a = float(gains[alive].mean())
    out.update(nw32=I.nw32, nz_words=nz_words, comp_words=comp_words, mean_A=mean_a,
               cost_full=nz_words + mean_a, cost_comp=comp_words + mean_a,
               cost_sparse_list=mean_a)
    # --- MRV candidates & earlier-sibling dominance ---
    deg = Asub.sum(axis=0)
    j = int(np.argmin(deg))
    t_idx = Uidx[j]
    C = np.nonzero(M[:, t_idx] & allowed)[0]
    C = C[np.argsort(-gains[C], kind="stable")]
    out["branch"] = int(len(C))
    sets = [Asub[c] for c in C]
    dom_sib = 0
    for i in range(1, len(C)):
        si = sets[i]
        for jj in range(i):
            if not (si & ~sets[jj]).any():
                dom_sib += 1
                break
    out["dom_sib"] = dom_sib
    # global dominance among alive candidates (any other alive dominates; ties broken by index)
    AA = Asub[alive]
    dom_any = 0
    sizes = AA.sum(axis=1)
    order = np.argsort(-sizes, kind="stable")
    for ii, a in enumerate(order):
        row = AA[a]
        # candidates with size >= this
        bigger = order[:ii]
        if len(bigger) == 0:
            continue
        sub = AA[bigger]
        if (~(row[None, :] & ~sub).any(axis=1)).any():
            dom_any += 1
    out["dom_any_frac"] = dom_any / max(1, len(alive))
    # --- symmetry / tightness ---
    acc = node["acc"]
    out["stab"] = stabilizer_size(acc, I.p)
    out["tight_ov_n"] = tight_overlap(acc, I.p, I.n)
    out["depth"] = len(acc)
    # --- integrality ---
    if ip_time > 0 and HAVE_SCIPY and not out["lp_pruned"]:
        ipv, opt = ip_value(A, ip_time)
        out["ip"] = ipv
        out["ip_opt"] = opt
    return out


def summarize(rows: List[dict], key: str) -> Optional[Tuple[float, float, float]]:
    vals = [r[key] for r in rows if key in r and r[key] is not None and not (isinstance(r[key], float) and math.isinf(r[key]))]
    if not vals:
        return None
    vals = sorted(vals)
    return (vals[0], vals[len(vals) // 2], vals[-1])


def cmd_sample(n: int, p: int, rem: int, want: int, max_desc: int, seed: int, ip_time: float,
               tmax: float, rounds: int = 6, lift: int = 2, node_cap: int = 4000, want_lps: bool = False) -> dict:
    """Descend (cheap bound at every level) to rem+lift, DFS that subtree with the cheap bound, and
    LP-filter the expanded rem-level nodes. Also accumulates the per-rem visited/expanded histogram."""
    I = Inst(n, p)
    rng = random.Random(seed)
    t0 = time.time()
    surv: List[dict] = []
    lp_pruned = 0
    reached = 0
    desc = 0
    roots = 0
    HV: Dict[int, int] = {}
    HE: Dict[int, int] = {}
    allrows: List[dict] = []
    def done() -> bool:
        return (len(surv) if want_lps else len(allrows)) >= want or time.time() - t0 >= tmax

    while not done() and desc < max_desc:
        desc += 1
        root, w = descend_bounded(I, rem + lift, rng, rounds)
        if root is None:
            continue
        roots += 1
        nodes, hv, he = subtree_collect(I, root, rem, rounds, node_cap)
        for k_, v_ in hv.items():
            HV[k_] = HV.get(k_, 0) + v_
        for k_, v_ in he.items():
            HE[k_] = HE.get(k_, 0) + v_
        rng.shuffle(nodes)
        for node in nodes[:4]:  # at most 4 per subtree (decorrelate)
            reached += 1
            m = node_metrics(I, node, ip_time)
            allrows.append(m)
            if m["lp_pruned"]:
                lp_pruned += 1
            else:
                surv.append(m)
            if done():
                break
    el = time.time() - t0
    res = dict(n=n, p=p, k=n + 1, half=I.half, L=I.L_size, rem=rem, descents=desc, roots=roots,
               reached=reached, lp_pruned=lp_pruned, lp_survivors=len(surv),
               hist_visited={k_: HV[k_] for k_ in sorted(HV)}, hist_expanded={k_: HE[k_] for k_ in sorted(HE)},
               secs=round(el, 1))
    def block(rows: List[dict], pre: str) -> dict:
        if not rows:
            return {}
        def mean(k):
            v = [r[k] for r in rows if k in r and r[k] is not None and not (isinstance(r[k], float) and math.isinf(r[k]))]
            return float(np.mean(v)) if v else None
        d = dict(
            nu=summarize(rows, "nu"), alive=summarize(rows, "alive"), z_lp=summarize(rows, "z_lp"),
            nw32=rows[0]["nw32"], nz_words=mean("nz_words"), comp_words=mean("comp_words"),
            mean_A=mean("mean_A"),
            wgain_cost_ratio_comp=mean("cost_full") / mean("cost_comp"),
            wgain_cost_ratio_list=mean("cost_full") / mean("cost_sparse_list"),
            branch=mean("branch"),
            dom_sib_frac=float(np.sum([r["dom_sib"] for r in rows]) / max(1, np.sum([r["branch"] for r in rows]))),
            dom_any_frac=mean("dom_any_frac"),
            stab_nontrivial=int(sum(1 for r in rows if r["stab"] > 1)),
            tight_ov=summarize(rows, "tight_ov_n"), depth=rows[0]["depth"],
        )
        ips = [r for r in rows if r.get("ip") is not None]
        if ips:
            d["ip_opt_frac"] = sum(1 for r in ips if r.get("ip_opt")) / len(ips)
            d["ip_minus_rem"] = summarize([dict(x=(r["ip"] - rem)) for r in ips], "x")
            d["ip_minus_lp"] = summarize([dict(x=(r["ip"] - r["z_lp"])) for r in ips], "x")
            d["ip_gt_rem_frac"] = sum(1 for r in ips if r["ip"] > rem + 1e-9) / len(ips)
        return {pre + k: v for k, v in d.items()}
    res.update(block(allrows, "all_"))
    res.update(block(surv, "lps_"))
    return res


def fmt(res: dict) -> str:
    base = ["nu", "alive", "z_lp", "nw32", "nz_words", "comp_words", "mean_A", "wgain_cost_ratio_comp",
            "wgain_cost_ratio_list", "branch", "dom_sib_frac", "dom_any_frac", "stab_nontrivial", "tight_ov",
            "ip_opt_frac", "ip_minus_rem", "ip_minus_lp", "ip_gt_rem_frac"]
    keys = ["k", "p", "rem", "descents", "roots", "hist_visited", "hist_expanded", "reached", "lp_pruned",
            "lp_survivors"] + ["all_" + b for b in base] + ["lps_" + b for b in base] + ["secs"]
    parts = []
    for k in keys:
        if k in res:
            v = res[k]
            if isinstance(v, float):
                v = round(v, 3)
            elif isinstance(v, tuple):
                v = tuple(round(x, 3) if isinstance(x, float) else x for x in v)
            parts.append(f"{k}={v}")
    return " ".join(parts)


DEFAULT_BATTERY = [
    # (n, p, rem): k = n + 1 ; frontier levels from DEPTH_HIST (lr-solver WG4 CPU) and BENCH_stacked
    (17, 661, 7),
    (18, 313, 5), (18, 661, 7), (18, 661, 8),
    (19, 887, 8), (19, 887, 9),
    (20, 1049, 9), (20, 1049, 10),
]


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd")
    a = sub.add_parser("logcheck")
    a.add_argument("--n", type=int, required=True)
    a.add_argument("--p", type=int, required=True)
    b = sub.add_parser("sample")
    b.add_argument("--n", type=int, required=True)
    b.add_argument("--p", type=int, required=True)
    b.add_argument("--rem", type=int, required=True)
    b.add_argument("--nodes", type=int, default=40)
    b.add_argument("--max-descents", type=int, default=20000)
    b.add_argument("--seed", type=int, default=1)
    b.add_argument("--ip-time", type=float, default=0.0, help="per-node scipy.milp time limit (0 = skip)")
    b.add_argument("--tmax", type=float, default=240.0)
    b.add_argument("--want-lps", action="store_true", help="count only LP-surviving nodes toward --nodes")
    c = sub.add_parser("all")
    c.add_argument("--nodes", type=int, default=30)
    c.add_argument("--ip-time", type=float, default=0.0)
    c.add_argument("--tmax", type=float, default=180.0)
    args = ap.parse_args(argv)
    if args.cmd == "logcheck":
        r = cmd_logcheck(args.n, args.p)
        print("JSON " + json.dumps(r))
    elif args.cmd == "sample":
        r = cmd_sample(args.n, args.p, args.rem, args.nodes, args.max_descents, args.seed, args.ip_time, args.tmax,
                       want_lps=args.want_lps)
        print("[sample] " + fmt(r))
        print("JSON " + json.dumps(r, default=str))
    elif args.cmd == "all":
        for (n, p) in sorted(set((x[0], x[1]) for x in DEFAULT_BATTERY)) + [(19, 937), (20, 983)]:
            r = cmd_logcheck(n, p)
            print("JSON " + json.dumps(r))
        for (n, p, rem) in DEFAULT_BATTERY:
            r = cmd_sample(n, p, rem, args.nodes, 50000, 1, args.ip_time, args.tmax)
            print("[sample] " + fmt(r))
            print("JSON " + json.dumps(r, default=str))
            sys.stdout.flush()
    else:
        ap.print_help()
    return 0


if __name__ == "__main__":
    sys.exit(main())
