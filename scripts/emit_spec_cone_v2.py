#!/usr/bin/env python3
"""
emit_spec_cone_v2.py — Deterministic Pure-N Certificate Generator & Auditor
for Zero-Enumeration Spectral-Cone v2 (`V3`) in `RelationCapsSpecConeV2.lean`.

Python 3.9+ clean. Generates and audits 100%-sound pure-integer certificates for:
  - Exact 2-multiplier AM-GM duals over certified `lam_2` partitions
  - Exact closed-form signature-orbit invariants (`N, c_g, q_g, m_off, dp_max`)
  - Exact Unified Block-Bessel Projection (`K = 1, 2, 3`, `r = 1, 2`) via `P_r^2 = P_r`
  - Coupled `P_1 <= P_2` adaptive sub-box enclosures
  - Polynomial-only Joint Rank-1 Pairwise Exclusivity & independent-set covers
  - Kernel-verified `scCapConeV2_{17..20}` tables (`k = 18..21`, all 44 tightened cells)
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import emit_spec_cone_caps as esc  # noqa: E402
import probe_speccone_v2 as p2  # noqa: E402


# ==============================================================================
# 1. Exact Pure-N Primitives (1-to-1 Mirror of RelationCapsSpecConeV2.lean)
# ==============================================================================

SCALE = 1000  # Rational grid scale for lam_2, q1, q2, P_g, t01


def group_runs(sw: Sequence[int]) -> List[Tuple[int, int]]:
    """Group nondecreasing `sw` into runs `(s_g, n_g)`."""
    runs: List[Tuple[int, int]] = []
    for x in sw:
        if runs and runs[-1][0] == x:
            runs[-1] = (x, runs[-1][1] + 1)
        else:
            runs.append((x, 1))
    return runs


def orbit_card_group(m: Sequence[int]) -> int:
    """Exact cardinality of signed-permutation orbit of descending tuple `m`."""
    n = len(m)
    rem = n
    ans = 1
    i = 0
    while i < n:
        v = m[i]
        j = i
        while j < n and m[j] == v:
            j += 1
        mult = j - i
        ans *= math.comb(rem, mult)
        if v > 0:
            ans <<= mult
        rem -= mult
        i = j
    return ans


def enum_group_tuples(
    s_g: int, n_g: int, L: int, rem: int, w: int, T: int, p: int, max_c: int
) -> List[Tuple[List[int], int, int, int, int, int, bool]]:
    """Enumerate all descending nonnegative tuples `m` of length `n_g` fitting in the L-box.
    Returns list of `(m, sum_a, sum_a2, sum_a4, supp_cnt, used_rem, all_unit)`."""
    out: List[Tuple[List[int], int, int, int, int, int, bool]] = []

    def dfs(
        pos: int,
        cap_c: int,
        r_left: int,
        cur: List[int],
        sa: int,
        sa2: int,
        sa4: int,
        sk: int,
        au: bool,
    ) -> None:
        if pos == n_g:
            out.append((list(cur), sa, sa2, sa4, sk, rem - r_left, au))
            return
        # Option 0: all remaining positions are 0 (since descending!)
        out.append((cur + [0] * (n_g - pos), sa, sa2, sa4, sk, rem - r_left, au))
        c = 1
        while c <= cap_c:
            term = L * s_g * c * c
            if term > r_left or c * c * T * s_g > w * p:
                break
            cur.append(c)
            dfs(
                pos + 1,
                c,
                r_left - term,
                cur,
                sa + c,
                sa2 + c * c,
                sa4 + c * c * c * c,
                sk + 1,
                au and (c == 1),
            )
            cur.pop()
            c += 1

    dfs(0, max_c, rem, [], 0, 0, 0, 0, True)
    return out


def compute_m_off(runs: Sequence[Tuple[int, int]], sig: Sequence[Sequence[int]], ss: int) -> int:
    """Exact closed-form upper bound on `|y(c1) . y(c2)|` for `c1 != +-c2` in `B_sig`."""
    d_min = ss
    for (s_g, _), m_g in zip(runs, sig):
        # Smallest nonzero element in m_g
        nz = [v for v in m_g if v > 0]
        if nz:
            a_min = nz[-1]
            cand = 2 * s_g * a_min * a_min
            if cand < d_min:
                d_min = cand
        # Smallest gap between distinct consecutive elements in descending m_g
        for k in range(len(m_g) - 1):
            if m_g[k] > m_g[k + 1]:
                diff = m_g[k] - m_g[k + 1]
                cand = s_g * diff * diff
                if cand < d_min:
                    d_min = cand
    return ss - d_min


def enum_sigs(runs: Sequence[Tuple[int, int]], L: int, w: int, T: int, p: int) -> Tuple[int, List[dict]]:
    """Pure-N enumeration of all surviving odd-parity signatures for `runs`."""
    K = len(runs)
    rem0 = 1000 * w
    c1 = 0
    sigs: List[dict] = []

    def rec(
        g: int,
        r_left: int,
        cur_sig: List[List[int]],
        cur_c: List[int],
        cur_q: List[int],
        cur_N: int,
        sa: int,
        ss: int,
        sk: int,
        au: bool,
    ) -> None:
        nonlocal c1
        if g == K:
            if sa % 2 == 0:
                return
            if sk == 1:
                c1 += cur_N
                return
            if not esc.fischer_support_ok(sk, w, ss, T, p):
                return
            m_off = compute_m_off(runs, cur_sig, ss)
            uc = sum(runs[idx][1] for idx in range(K) if cur_c[idx] > 0)
            smb = max((runs[idx][0] for idx in range(K) if cur_c[idx] > 0), default=0)
            sigs.append(
                {
                    "sig": [list(x) for x in cur_sig],
                    "N": cur_N,
                    "ss": ss,
                    "sk": sk,
                    "allUnit": au,
                    "cGrp": list(cur_c),
                    "qGrp": list(cur_q),
                    "mOff": m_off,
                    "uc": uc,
                    "smb": smb,
                }
            )
            return
        s_g, n_g = runs[g]
        tuples = enum_group_tuples(s_g, n_g, L, r_left, w, T, p, r_left)
        for m_g, g_sa, g_sa2, g_sa4, g_sk, used_rem, g_au in tuples:
            cg = s_g * g_sa2
            qg = s_g * s_g * g_sa4
            ng_card = orbit_card_group(m_g)
            cur_sig.append(m_g)
            cur_c.append(cg)
            cur_q.append(qg)
            rec(
                g + 1,
                r_left - used_rem,
                cur_sig,
                cur_c,
                cur_q,
                cur_N * ng_card,
                sa + g_sa,
                ss + cg,
                sk + g_sk,
                au and g_au,
            )
            cur_sig.pop()
            cur_c.pop()
            cur_q.pop()

    rec(0, rem0, [], [], [], 1, 0, 0, 0, True)
    return c1, sigs


# --- Exact Pure-N AM-GM Dual Verifiers ---


def check_infeas_low(j: int, T: int, p: int, hi: int, nu_num: int, nu_den: int) -> bool:
    if j < 2 or hi == 0 or nu_den == 0 or nu_num == 0:
        return False
    lhs = ((1000 * j * nu_den + 2 * nu_num * hi) ** j) * p
    rhs = ((1000 * j) ** j) * ((nu_den + nu_num) ** 2) * (nu_den ** (j - 2)) * T
    return lhs < rhs


def check_infeas_high(j: int, T: int, p: int, lo: int, nu_num: int, nu_den: int) -> bool:
    if j < 2 or lo == 0:
        return False
    if 1000 * j <= (j - 1) * lo:
        return True
    if nu_den == 0 or nu_num >= nu_den:
        return False
    if nu_num * (j - 1) * lo >= 1000 * j * nu_den:
        return False
    lhs = ((1000 * j * nu_den - nu_num * (j - 1) * lo) ** j) * p
    rhs = ((1000 * j) ** j) * ((nu_den - nu_num) ** (j - 1)) * nu_den * T
    return lhs < rhs


def check_q1_dual(
    j: int,
    ss: int,
    w: int,
    T: int,
    p: int,
    lo: int,
    q1: int,
    use_half: bool,
    m_num: int,
    n_num: int,
    mult_den: int,
) -> bool:
    if j < 3 or w == 0 or mult_den == 0 or q1 == 0 or q1 >= 1000 * ss:
        return False
    W = 1000 * w
    if use_half:
        if 2 * q1 > 1000 * ss:
            return False
        a1 = 500 * ss
        a2 = 500 * ss
    else:
        a1 = q1
        a2 = 1000 * ss - q1
    dw = mult_den * W
    if n_num * W >= dw + m_num * a2:
        return False
    if n_num * lo >= 1000 * j * mult_den + 1000 * m_num:
        return False
    s_num = 1000 * j * mult_den + 1000 * m_num - n_num * lo
    lhs = (s_num ** j) * (dw * dw) * p
    rhs = ((1000 * j * mult_den) ** j) * (dw + m_num * a1) * (dw + m_num * a2 - n_num * W) * T
    return lhs < rhs


def check_q2_dual(
    j: int,
    ss: int,
    w: int,
    T: int,
    p: int,
    hi: int,
    q2: int,
    mode: int,
    m_num: int,
    n_num: int,
    mult_den: int,
) -> bool:
    if j < 4 or w == 0 or hi == 0 or mult_den == 0 or q2 == 0 or q2 >= 1000 * ss:
        return False
    W6 = 6000 * w
    S6 = 6000 * ss
    q2_6 = 6 * q2
    if mode == 0:
        c1, c2, c3 = q2_6, 0, S6 - q2_6
    elif mode == 1:
        half = (S6 - q2_6) // 2
        c1, c2, c3 = q2_6, half, half
    elif mode == 2:
        third = 2000 * ss
        if q2_6 > third:
            return False
        c1, c2, c3 = third, third, third
    else:
        return False
    dw = mult_den * W6
    s_num = 1000 * j * mult_den + 1000 * m_num + n_num * hi
    lhs = (s_num ** j) * (dw ** 3) * p
    rhs = (
        ((1000 * j * mult_den) ** j)
        * (dw + m_num * c1)
        * (dw + m_num * c2 + n_num * W6)
        * (dw + m_num * c3)
        * T
    )
    return lhs < rhs


# --- Exact Pure-N Block-Bessel & Bucket Cap Evaluators ---


def quad_max_scaled(a: int, b: int, m: int) -> int:
    """Exact pure-N upper bound on `1000 * max_{p in [a/1000, b/1000]} (p - p^2 / m)`
    for `m >= 1` (`0 <= a <= b <= 1000 * m`)."""
    if m <= 0:
        return 0
    peak = 500 * m
    if b <= peak:
        return b - (b * b) // (1000 * m)
    if a >= peak:
        return a - (a * a) // (1000 * m)
    return 250 * m


def t01_max_k2_scaled(a2: int, b2: int, n0: int, n1: int) -> int:
    """Pure-N sound upper bound on `1000 * t_01` for `P_{2,0} in [a2/1000, b2/1000]`."""
    m0 = min(2, n0)
    m1 = min(2, n1)
    q0 = quad_max_scaled(a2, b2, m0)
    q1 = quad_max_scaled(2000 - b2, 2000 - a2, m1)
    return min(q0, q1)


def is_even_cap_valid_bb(N: int, q_num: int, mu_num: int, mu_den: int, v_num: int, v_den: int, m_half: int) -> bool:
    """Check `2 * (m_half + 1) * ((q - mu)^2 + v) > N * v` in pure N!
    Here `q = q_num / 1000`, `mu = mu_num / mu_den`, `v = v_num / v_den`.
    Requires `q > mu` (i.e. `q_num * mu_den > 1000 * mu_num`)."""
    if q_num * mu_den <= 1000 * mu_num:
        return False
    # diff = q - mu = (q_num * mu_den - 1000 * mu_num) / (1000 * mu_den)
    d_num = q_num * mu_den - 1000 * mu_num
    d_den = 1000 * mu_den
    # (q - mu)^2 + v = (d_num^2 * v_den + v_num * d_den^2) / (d_den^2 * v_den)
    # 2*(m_half+1) * (d_num^2 * v_den + v_num * d_den^2) > N * v_num * d_den^2
    lhs = 2 * (m_half + 1) * (d_num * d_num * v_den + v_num * d_den * d_den)
    rhs = N * v_num * d_den * d_den
    return lhs > rhs


def bb_cap_from_mu_v(N: int, q_num: int, mu_num: int, mu_den: int, v_num: int, v_den: int) -> int:
    """Compute sharpest even cap `2 * m` certified by `is_even_cap_valid_bb`."""
    if q_num * mu_den <= 1000 * mu_num:
        return N
    if v_num == 0:
        return 0
    d_num = q_num * mu_den - 1000 * mu_num
    d_den = 1000 * mu_den
    denom = 2 * (d_num * d_num * v_den + v_num * d_den * d_den)
    num = N * v_num * d_den * d_den
    # Need 2*(m+1)*(...) > num <=> (m+1)*denom > num <=> m >= num // denom
    m_half = num // denom
    return min(N, 2 * m_half)


def markov_cap(N: int, q_num: int, mu_num: int, mu_den: int) -> int:
    """Markov / Diagonal Trace cap: `|S| * q <= N * mu` (and `|S|` is even!)."""
    if q_num == 0:
        return N
    # 2 * (m + 1) * (q_num / 1000) > N * (mu_num / mu_den)
    # <=> (m + 1) * (2 * q_num * mu_den) > 1000 * N * mu_num
    m_half = (1000 * N * mu_num) // (2 * q_num * mu_den)
    return min(N, 2 * m_half)


def het_cs_cap(N: int, ss: int, m_off: int, q1: int) -> int:
    """Universal Heterogeneous Cauchy-Schwarz cap: `m * (q1 - m_off) <= ss - m_off`."""
    if q1 <= 1000 * m_off:
        return N
    if q1 > 1000 * ss:
        return 0
    # m <= floor(1000*(ss - m_off) / (q1 - 1000*m_off))
    m_half = (1000 * (ss - m_off)) // (q1 - 1000 * m_off)
    return min(N, 2 * m_half)


def wt3_table_cap(sig_info: dict, q1: int) -> int:
    """Reuse kernel-verified `RelationCapsSpecCone.coneWt3Cap` for unit `|S|=3` buckets."""
    if sig_info["sk"] != 3 or not sig_info["allUnit"] or q1 == 0:
        return sig_info["N"]
    uc = sig_info["uc"]
    smb = sig_info["smb"]
    if uc not in esc.CONE_WT3_TABLE or smb == 0:
        return sig_info["N"]
    # coneWt3Cap uc q1 (1000 * smb): checks q100 * (1000 * smb) <= q1 * 100
    for q100, cap in esc.CONE_WT3_TABLE[uc]:
        if q100 * 10 * smb <= q1:
            return min(sig_info["N"], cap)
    return sig_info["N"]


def exist_zero_k2(c0: int, c1: int, hi0: int, hi1: int, q_num: int) -> bool:
    """Pure-N check: `(sqrt(c0*min(1, hi0/1000)) + sqrt(c1*min(1, hi1/1000)))^2 < q_num / 1000`.
    Let A = c0 * min(1000, hi0), B = c1 * min(1000, hi1).
    (sqrt(A) + sqrt(B))^2 < q_num <=> A + B < q_num and 4*A*B < (q_num - A - B)^2."""
    A = c0 * min(1000, hi0)
    B = c1 * min(1000, hi1)
    if A + B >= q_num:
        return False
    diff = q_num - A - B
    return 4 * A * B < diff * diff


def exist_zero_k2_exact_r(c0: int, c1: int, lo: int, hi: int, r: int, q_num: int) -> bool:
    """Exact pure-N check for `K=2`, `p in [lo/1000, hi/1000]`:
    checks `(sqrt(c0*min(1,p)) + sqrt(c1*min(1,r-p)))^2 < q_num / 1000` for ALL `p in [lo/1000, hi/1000]`!
    Note: for `r = 1`: concave on `[0, 1]` with max at `c0/(c0+c1)` (value `c0+c1`).
      If `lo/1000 <= c0/(c0+c1) <= hi/1000`, max is `c0+c1`; else max is at `lo` or `hi`!
    For `r = 2`: increasing on `[0, 1]` and decreasing on `[1, 2]`, so max is at `clamp(1000, lo, hi)`!"""
    if r == 1:
        pts = [lo, hi]
        # Peak is at p* = c0/(c0+c1)
        if c0 + c1 > 0:
            if lo * (c0 + c1) <= 1000 * c0 <= hi * (c0 + c1):
                return 1000 * (c0 + c1) < q_num
        return all(exist_zero_k2(c0, c1, p, 1000 - p, q_num) for p in pts)
    else:
        p_star = min(max(1000, lo), hi)
        return exist_zero_k2(c0, c1, p_star, 2000 - p_star, q_num)


def exist_zero_k3(c0: int, c1: int, c2: int, hi0: int, hi1: int, hi2: int, q_num: int) -> bool:
    """Pure-N check for `K=3`: using `u_g = isqrt(1000 * c_g * min(1000, hi_g)) + 1` (or exact sqrt if square)."""
    def ceil_isqrt(x: int) -> int:
        if x == 0:
            return 0
        r = math.isqrt(x)
        return r if r * r == x else r + 1

    u0 = ceil_isqrt(1000 * c0 * min(1000, hi0))
    u1 = ceil_isqrt(1000 * c1 * min(1000, hi1))
    u2 = ceil_isqrt(1000 * c2 * min(1000, hi2))
    s = u0 + u1 + u2
    return s * s < 1000 * q_num


def lgg_num_den(n_g: int, c_g: int, q_g: int) -> Tuple[int, int]:
    """Exact rational `lam_gg_full(g) / N` = `max(2*(c_g^2 - q_g), n_g*q_g - c_g^2) / (n_g*(n_g-1))`."""
    if n_g <= 1:
        return 0, 1
    a = 2 * (c_g * c_g - q_g)
    b = n_g * q_g - c_g * c_g
    return max(a, b), n_g * (n_g - 1)


def k3_edge_lp_dual_int(s0: int, s1: int, s2: int, w01: int, w02: int, w12: int) -> int:
    """Exact pure-N upper bound on `2 * (w01*t01 + w02*t02 + w12*t12)` subject to
    `t01+t02 <= s0, t01+t12 <= s1, t02+t12 <= s2, t_ij >= 0`, for nonnegative integers `w01, w02, w12`.
    Evaluates the 7 exact dual vertices `(2*y0, 2*y1, 2*y2)` with `2*y_i + 2*y_j >= 2*w_{ij}`!
    Returns `min (2*y0*s0 + 2*y1*s1 + 2*y2*s2)` (exact 2x optimum!)."""
    w01 = max(0, w01)
    w02 = max(0, w02)
    w12 = max(0, w12)
    cands: List[Tuple[int, int, int]] = [
        (2 * w02, 2 * max(w12, w01 - w02), 0),
        (2 * max(w02, w01 - w12), 2 * w12, 0),
        (2 * w01, 0, 2 * max(w12, w02 - w01)),
        (2 * max(w01, w02 - w12), 0, 2 * w12),
        (0, 2 * w01, 2 * max(w02, w12 - w01)),
        (0, 2 * max(w01, w12 - w02), 2 * w02),
    ]
    if w01 + w02 >= w12 and w01 + w12 >= w02 and w02 + w12 >= w01:
        cands.append((w01 + w02 - w12, w01 + w12 - w02, w02 + w12 - w01))
    return min(y0 * s0 + y1 * s1 + y2 * s2 for y0, y1, y2 in cands)


def global_sf_cap(runs: Sequence[Tuple[int, int]], b: dict, r: int, q_num: int) -> int:
    """Exact pure-N Global Centered Spectral-Frobenius cap (works for ANY K >= 1, r in {1, 2}):
    `k * ((q - r*ss/j)^2 + C_r*l_perp - C_r*excess) <= N * C_r * l_perp`
    where `C_r = r*(j - r)/j`, `excess = sum(c_g^2/n_g) - ss^2/j >= 0`,
    and `l_perp = max(max_g l_gg(g), max_{g<h} 2*c_g*c_h/(n_g*n_h))`."""
    N = b["N"]
    if N == 0 or q_num == 0:
        return N
    j = sum(ng for _, ng in runs)
    if j <= r:
        return N
    ss = b["ss"]
    if q_num > 1000 * ss:
        return 0
    if q_num * j <= 1000 * r * ss:
        return N
    K = len(runs)
    D_u = 1
    for _, ng in runs:
        D_u *= ng * max(1, ng - 1)
    lp_num = 0
    for g in range(K):
        ln, ld = lgg_num_den(runs[g][1], b["cGrp"][g], b["qGrp"][g])
        v = ln * (D_u // ld)
        if v > lp_num:
            lp_num = v
    for g in range(K):
        ng = runs[g][1]
        cg = b["cGrp"][g]
        for h in range(g + 1, K):
            nh = runs[h][1]
            ch = b["cGrp"][h]
            v = 2 * cg * ch * (D_u // (ng * nh))
            if v > lp_num:
                lp_num = v
    exc_pos = j * sum(b["cGrp"][g] * b["cGrp"][g] * (D_u // runs[g][1]) for g in range(K))
    exc_neg = ss * ss * D_u
    exc_num = max(0, exc_pos - exc_neg)
    d_num = q_num * j - 1000 * r * ss
    c_num = r * (j - r)
    term_lhs = d_num * d_num * D_u + 1000000 * c_num * j * lp_num
    term_sub = 1000000 * c_num * exc_num
    if term_lhs <= term_sub:
        return N
    denom = 2 * (term_lhs - term_sub)
    num = N * 1000000 * c_num * j * lp_num
    m_half = num // denom
    return min(N, 2 * m_half)


def bucket_cap_exact_global(runs: Sequence[Tuple[int, int]], b: dict, q1: int, q2: int) -> int:
    """Exact pure-N cap without sub-box conditioning (works for any K >= 1, including K >= 4)."""
    N = b["N"]
    if N == 0:
        return 0
    ss = b["ss"]
    cap = N
    # Exact top-1 and top-2 of c_g / n_g (repeated n_g times) using common denominator prod(n_g)
    d_prod = 1
    for _, ng in runs:
        d_prod *= ng
    d_vals: List[int] = []
    for (_, ng), cg in zip(runs, b["cGrp"]):
        v = cg * (d_prod // ng)
        d_vals.extend([v] * ng)
    d_vals.sort(reverse=True)
    if q1 > 0:
        if q1 > 1000 * ss:
            return 0
        cap = min(cap, het_cs_cap(N, ss, b["mOff"], q1))
        cap = min(cap, wt3_table_cap(b, q1))
        cap = min(cap, markov_cap(N, q1, d_vals[0], d_prod))
        cap = min(cap, global_sf_cap(runs, b, 1, q1))
    if q2 > 0 and len(d_vals) >= 2:
        if q2 > 1000 * ss:
            return 0
        cap = min(cap, markov_cap(N, q2, d_vals[0] + d_vals[1], d_prod))
        cap = min(cap, global_sf_cap(runs, b, 2, q2))
    return cap


def bucket_cap_exact_k1(runs: Sequence[Tuple[int, int]], b: dict, q1: int, q2: int) -> int:
    """Exact pure-N cap for `K = 1` bucket (no sub-box needed!)."""
    N = b["N"]
    if N == 0:
        return 0
    n0 = runs[0][1]
    c0 = b["cGrp"][0]
    q0 = b["qGrp"][0]
    ss = b["ss"]
    cap = N
    l_num, l_den = lgg_num_den(n0, c0, q0)
    if q1 > 0:
        if q1 > 1000 * ss:
            return 0
        cap = min(cap, het_cs_cap(N, ss, b["mOff"], q1))
        cap = min(cap, wt3_table_cap(b, q1))
        # mu_1 = c0 / n0, v_1 = ((n0 - 1) / n0) * l_gg
        cap = min(cap, markov_cap(N, q1, c0, n0))
        cap = min(cap, bb_cap_from_mu_v(N, q1, c0, n0, (n0 - 1) * l_num, n0 * l_den))
    if q2 > 0 and n0 >= 3:
        if q2 > 1000 * ss:
            return 0
        # mu_2 = 2 * c0 / n0, v_2 = (2 * (n0 - 2) / n0) * l_gg
        cap = min(cap, markov_cap(N, q2, 2 * c0, n0))
        cap = min(cap, bb_cap_from_mu_v(N, q2, 2 * c0, n0, 2 * (n0 - 2) * l_num, n0 * l_den))
    return cap


def bucket_cap_exact_k2(
    runs: Sequence[Tuple[int, int]],
    b: dict,
    q1: int,
    q2: int,
    a1: int,
    b1: int,
    a2: int,
    b2: int,
    u: int,
    v: int,
) -> int:
    """Exact pure-N cap for `K = 2` bucket on sub-box `P1_0 in [a1,b1]/1000`, `P2_0 in [a2,b2]/1000`, `t01 in [u,v]/1000`."""
    N = b["N"]
    if N == 0:
        return 0
    n0, n1 = runs[0][1], runs[1][1]
    c0, c1 = b["cGrp"][0], b["cGrp"][1]
    qg0, qg1 = b["qGrp"][0], b["qGrp"][1]
    ss = b["ss"]
    cap = N
    # Common denominator D_l for l_gg[0], l_gg[1], and 4*e_off(0,1):
    # Note: e_off_full(0,1)/N = c0*c1/(n0*n1), and in V_full/N the t01 coeff is:
    #   4 * (c0*c1/(n0*n1)) - l_gg[0] - l_gg[1]
    # Use common denominator D = n0 * n1 * max(1, n0 - 1) * max(1, n1 - 1)
    m0 = max(1, n0 - 1)
    m1 = max(1, n1 - 1)
    D = n0 * n1 * m0 * m1
    l0_num, l0_den = lgg_num_den(n0, c0, qg0)
    l1_num, l1_den = lgg_num_den(n1, c1, qg1)
    L0 = l0_num * (D // l0_den)
    L1 = l1_num * (D // l1_den)
    E01_4 = 4 * c0 * c1 * m0 * m1  # = 4 * (c0*c1/(n0*n1)) * D

    if q1 > 0:
        if q1 > 1000 * ss or exist_zero_k2_exact_r(c0, c1, a1, b1, 1, q1):
            return 0
        cap = min(cap, het_cs_cap(N, ss, b["mOff"], q1))
        cap = min(cap, wt3_table_cap(b, q1))
        cap = min(cap, global_sf_cap(runs, b, 1, q1))
        # mu_1(p) = (c0*n1*p + c1*n0*(1000-p)) / (1000*n0*n1)
        mu1_num = max(c0 * n1 * a1 + c1 * n0 * (1000 - a1), c0 * n1 * b1 + c1 * n0 * (1000 - b1))
        mu1_den = 1000 * n0 * n1
        cap = min(cap, markov_cap(N, q1, mu1_num, mu1_den))
        # Rank-1 variance upper bound (using t01 = p*(1-p) <= quad_max_scaled(a1, b1, 1) / 1000,
        # and P_g - P_g^2/n_g - t01 = P_g^2*(1 - 1/n_g) <= b_g^2*(1 - 1/n_g) for r = 1):
        # Wait: exact for r=1! Since t01 = p(1-p), t00 = p^2, t11 = (1-p)^2!
        # So v_1(p) = E01_4/D * p(1-p) + L0/D * p^2*(n0-1)/n0 + L1/D * (1-p)^2*(n1-1)/n1!
        # On [a1, b1]/1000:
        #   p(1-p) <= p_mid*(1000 - p_mid) / 1000^2 where p_mid = clamp(500, a1, b1)
        #   p^2 <= b1^2 / 1000^2, (1-p)^2 <= (1000 - a1)^2 / 1000^2!
        p_mid = min(max(500, a1), b1)
        t01_1 = p_mid * (1000 - p_mid)
        # v1_num / (1000^2 * D * n0 * n1)
        v1_num = (
            E01_4 * t01_1 * n0 * n1
            + L0 * b1 * b1 * (n0 - 1) * n1
            + L1 * (1000 - a1) * (1000 - a1) * n0 * (n1 - 1)
        )
        v1_den = 1000 * 1000 * D * n0 * n1
        cap = min(cap, bb_cap_from_mu_v(N, q1, mu1_num, mu1_den, v1_num, v1_den))

    if q2 > 0:
        if q2 > 1000 * ss or exist_zero_k2_exact_r(c0, c1, a2, b2, 2, q2):
            return 0
        cap = min(cap, global_sf_cap(runs, b, 2, q2))
        mu2_num = max(c0 * n1 * a2 + c1 * n0 * (2000 - a2), c0 * n1 * b2 + c1 * n0 * (2000 - b2))
        mu2_den = 1000 * n0 * n1
        cap = min(cap, markov_cap(N, q2, mu2_num, mu2_den))
        # Rank-2 variance upper bound on P2_0 in [a2, b2]/1000, t01 in [u, v]/1000:
        # v_2 = ((E01_4 - L0 - L1) * t01 + L0 * (P2_0 - P2_0^2/n0) + L1 * (P2_1 - P2_1^2/n1)) / D
        # Multiply by 1000 * D:
        g0_max = quad_max_scaled(a2, b2, n0)  # >= 1000 * (P2_0 - P2_0^2/n0)
        g1_max = quad_max_scaled(2000 - b2, 2000 - a2, n1)
        slope = E01_4 - L0 - L1
        t_term = slope * v if slope >= 0 else slope * u
        v2_num = max(0, t_term + L0 * g0_max + L1 * g1_max)
        v2_den = 1000 * D
        cap = min(cap, bb_cap_from_mu_v(N, q2, mu2_num, mu2_den, v2_num, v2_den))

    return cap


def simplex_mean_max_k3(
    c0: int, c1: int, c2: int, n0: int, n1: int, n2: int, a0: int, b0: int, a1: int, b1: int, a2: int, b2: int, r: int
) -> Tuple[int, int]:
    """Exact pure-N upper bound on `mu = (c0/n0)*P0 + (c1/n1)*P1 + (c2/n2)*P2`
    over `P_g in [a_g, b_g]/1000` and `P0 + P1 + P2 = r`."""
    den = 1000 * n0 * n1 * n2
    ws = [c0 * n1 * n2, c1 * n0 * n2, c2 * n0 * n1]
    los = [a0, a1, a2]
    his = [b0, b1, b2]
    order = sorted(range(3), key=lambda i: -ws[i])
    rem = 1000 * r - (a0 + a1 + a2)
    acc = ws[0] * a0 + ws[1] * a1 + ws[2] * a2
    if rem > 0:
        for i in order:
            add = min(rem, his[i] - los[i])
            acc += ws[i] * add
            rem -= add
    return acc, den


def bucket_cap_exact_k3(
    runs: Sequence[Tuple[int, int]],
    b: dict,
    q1: int,
    q2: int,
    a0: int,
    b0: int,
    a1: int,
    b1: int,
    a2: int,
    b2: int,
) -> int:
    """Exact pure-N cap for `K = 3` bucket on sub-box `P_{2,g} in [a_g, b_g]/1000`
    (with implied `P_{1,g} in [max(0, a_g-1000), min(1000, b_g)]/1000`)."""
    N = b["N"]
    if N == 0:
        return 0
    n0, n1, n2 = runs[0][1], runs[1][1], runs[2][1]
    c0, c1, c2 = b["cGrp"][0], b["cGrp"][1], b["cGrp"][2]
    qg0, qg1, qg2 = b["qGrp"][0], b["qGrp"][1], b["qGrp"][2]
    ss = b["ss"]
    cap = N

    m0, m1, m2 = max(1, n0 - 1), max(1, n1 - 1), max(1, n2 - 1)
    D = n0 * n1 * n2 * m0 * m1 * m2
    l0_num, l0_den = lgg_num_den(n0, c0, qg0)
    l1_num, l1_den = lgg_num_den(n1, c1, qg1)
    l2_num, l2_den = lgg_num_den(n2, c2, qg2)
    L0 = l0_num * (D // l0_den)
    L1 = l1_num * (D // l1_den)
    L2 = l2_num * (D // l2_den)
    E01_4 = 4 * c0 * c1 * n2 * m0 * m1 * m2
    E02_4 = 4 * c0 * c2 * n1 * m0 * m1 * m2
    E12_4 = 4 * c1 * c2 * n0 * m0 * m1 * m2

    # Implied Rank-1 box
    p1_a0, p1_b0 = max(0, a0 - 1000), min(1000, b0)
    p1_a1, p1_b1 = max(0, a1 - 1000), min(1000, b1)
    p1_a2, p1_b2 = max(0, a2 - 1000), min(1000, b2)

    if q1 > 0:
        if q1 > 1000 * ss or exist_zero_k3(c0, c1, c2, p1_b0, p1_b1, p1_b2, q1):
            return 0
        cap = min(cap, het_cs_cap(N, ss, b["mOff"], q1))
        cap = min(cap, wt3_table_cap(b, q1))
        cap = min(cap, global_sf_cap(runs, b, 1, q1))
        mu1_num, mu1_den = simplex_mean_max_k3(
            c0, c1, c2, n0, n1, n2, p1_a0, p1_b0, p1_a1, p1_b1, p1_a2, p1_b2, 1
        )
        cap = min(cap, markov_cap(N, q1, mu1_num, mu1_den))
        # Rank-1 variance upper bound: t_{gh} = P_g * P_h <= b_g * b_h / 1000^2
        # and P_g^2 * (1 - 1/n_g) <= b_g^2 * (n_g - 1) / (n_g * 1000^2)
        Nprod = n0 * n1 * n2
        v1_num = (
            E01_4 * p1_b0 * p1_b1 * Nprod
            + E02_4 * p1_b0 * p1_b2 * Nprod
            + E12_4 * p1_b1 * p1_b2 * Nprod
            + L0 * p1_b0 * p1_b0 * (n0 - 1) * n1 * n2
            + L1 * p1_b1 * p1_b1 * n0 * (n1 - 1) * n2
            + L2 * p1_b2 * p1_b2 * n0 * n1 * (n2 - 1)
        )
        v1_den = 1000 * 1000 * D * Nprod
        cap = min(cap, bb_cap_from_mu_v(N, q1, mu1_num, mu1_den, v1_num, v1_den))

    if q2 > 0:
        if q2 > 1000 * ss or exist_zero_k3(c0, c1, c2, b0, b1, b2, q2):
            return 0
        cap = min(cap, global_sf_cap(runs, b, 2, q2))
        mu2_num, mu2_den = simplex_mean_max_k3(c0, c1, c2, n0, n1, n2, a0, b0, a1, b1, a2, b2, 2)
        cap = min(cap, markov_cap(N, q2, mu2_num, mu2_den))
        s0 = quad_max_scaled(a0, b0, min(2, n0))
        s1 = quad_max_scaled(a1, b1, min(2, n1))
        s2 = quad_max_scaled(a2, b2, min(2, n2))
        w01 = max(0, E01_4 - L0 - L1)
        w02 = max(0, E02_4 - L0 - L2)
        w12 = max(0, E12_4 - L1 - L2)
        edge2 = k3_edge_lp_dual_int(s0, s1, s2, w01, w02, w12)  # = 2 * edge_max * 1000 * D
        g0 = quad_max_scaled(a0, b0, n0)
        g1 = quad_max_scaled(a1, b1, n1)
        g2 = quad_max_scaled(a2, b2, n2)
        v2_num = edge2 + 2 * (L0 * g0 + L1 * g1 + L2 * g2)
        v2_den = 2 * 1000 * D
        cap = min(cap, bb_cap_from_mu_v(N, q2, mu2_num, mu2_den, v2_num, v2_den))

    return cap


# --- Exact Pure-N Polynomial Rank-1 Pairwise Exclusivity ---


def dp_max_buckets(runs: Sequence[Tuple[int, int]], b1: dict, b2: dict) -> int:
    """Exact max `|y(c1) . y(c2)|` across `B1 x B2` by Rearrangement Inequality."""
    tot = 0
    for (s_g, _), m1, m2 in zip(runs, b1["sig"], b2["sig"]):
        tot += s_g * sum(x * y for x, y in zip(m1, m2))
    return tot


def r1_buckets_incompatible(
    runs: Sequence[Tuple[int, int]], b1: dict, q1_a: int, b2: dict, q1_b: int
) -> bool:
    """Exact pure-N polynomial certificate that NO unit vector `u_1` can satisfy
    `(u_1 . y1)^2 >= q1_a/1000` and `(u_1 . y2)^2 >= q1_b/1000` for any `y1 in B1, y2 in B2`.
    Condition (scaled by 1000):
      dp = dp_max_buckets(runs, b1, b2)
      q1_a * q1_b > (1000 * dp)^2
      L = q1_a * ss2 + q1_b * ss1 + 1000 * dp^2 - 1000 * ss1 * ss2 > 0
      4 * dp^2 * q1_a * q1_b < L^2 (after scaling: L_1000 = q1_a*ss2 + q1_b*ss1 + 1000*dp^2 - 1000*ss1*ss2,
      since L_real = L_1000 / 1000 and 4*dp^2*(q1_a/1000)*(q1_b/1000) = 4*dp^2*q1_a*q1_b / 1000^2!)."""
    if q1_a == 0 or q1_b == 0:
        return False
    ss1 = b1["ss"]
    ss2 = b2["ss"]
    if q1_a > 1000 * ss1 or q1_b > 1000 * ss2:
        return True
    dp = dp_max_buckets(runs, b1, b2)
    if q1_a * q1_b <= 1000000 * dp * dp:
        return False
    lhs_pos = q1_a * ss2 + q1_b * ss1 + 1000 * dp * dp
    rhs_pos = 1000 * ss1 * ss2
    if lhs_pos <= rhs_pos:
        return False
    L = lhs_pos - rhs_pos
    return 4 * dp * dp * q1_a * q1_b < L * L


def check_leaf_cap(
    runs: Sequence[Tuple[int, int]],
    c1: int,
    sigs: Sequence[dict],
    caps: Sequence[int],
    q1_map: Dict[int, int],
    r1_groups: Sequence[Sequence[int]],
    target_cap: int,
) -> bool:
    """Verify `c1 + sum_with_r1_groups <= target_cap` in pure N."""
    nb = len(sigs)
    if not r1_groups:
        return c1 + sum(caps) <= target_cap
    used = [False] * nb
    grouped_cap = 0
    for grp in r1_groups:
        if not grp:
            continue
        # Verify all indices valid, distinct, cap <= 2, and pairwise R1-incompatible!
        for pos_i, idx_i in enumerate(grp):
            if idx_i >= nb or used[idx_i] or caps[idx_i] > 2:
                return False
            used[idx_i] = True
            qi = q1_map.get(sigs[idx_i]["ss"], 0)
            for pos_j in range(pos_i + 1, len(grp)):
                idx_j = grp[pos_j]
                if idx_j >= nb or idx_j == idx_i:
                    return False
                qj = q1_map.get(sigs[idx_j]["ss"], 0)
                if not r1_buckets_incompatible(runs, sigs[idx_i], qi, sigs[idx_j], qj):
                    return False
        grouped_cap += 2
    rem_cap = sum(caps[i] for i in range(nb) if not used[i])
    return c1 + grouped_cap + rem_cap <= target_cap


def check_v3_cert(sw: Sequence[int], L: int, w: int, T: int, p: int, target_cap: int, cert: dict) -> bool:
    """Complete pure-N verifier of a V3 certificate (1-to-1 mirror of Lean kernel checker)."""
    runs = group_runs(sw)
    j = len(sw)
    if j < 4:
        return False
    K = len(runs)
    c1, sigs = enum_sigs(runs, L, w, T, p)
    if c1 > target_cap:
        return False
    if not sigs:
        return True
    slices = cert["slices"]
    if not slices:
        return False
    # Check covering of [0, inf): first lo == 0, next.lo <= prev.hi, last hi == 0 (inf)
    if slices[0]["lo"] != 0:
        return False
    for idx in range(len(slices) - 1):
        if slices[idx]["hi"] == 0 or slices[idx + 1]["lo"] > slices[idx]["hi"]:
            return False
    if slices[-1]["hi"] != 0:
        return False

    for sl in slices:
        kind = sl["kind"]
        lo, hi = sl["lo"], sl["hi"]
        if kind == "infeasLow":
            if not check_infeas_low(j, T, p, hi, sl["nuNum"], sl["nuDen"]):
                return False
            continue
        if kind == "infeasHigh":
            if not check_infeas_high(j, T, p, lo, sl["nuNum"], sl["nuDen"]):
                return False
            continue
        if kind != "active":
            return False
        q1_map: Dict[int, int] = {}
        for qc in sl["q1Certs"]:
            if not check_q1_dual(
                j, qc["ss"], w, T, p, lo, qc["q1"], qc["useHalf"], qc["mNum"], qc["nNum"], qc["multDen"]
            ):
                return False
            q1_map[qc["ss"]] = qc["q1"]
        q2_map: Dict[int, int] = {}
        for qc in sl["q2Certs"]:
            if not check_q2_dual(
                j, qc["ss"], w, T, p, hi, qc["q2"], qc["mode"], qc["mNum"], qc["nNum"], qc["multDen"]
            ):
                return False
            q2_map[qc["ss"]] = qc["q2"]

        box = sl["box"]
        bkind = box["kind"]
        if bkind == "global":
            caps = [bucket_cap_exact_global(runs, b, q1_map.get(b["ss"], 0), q2_map.get(b["ss"], 0)) for b in sigs]
            if not check_leaf_cap(runs, c1, sigs, caps, q1_map, box["r1Groups"], target_cap):
                return False
        elif bkind == "k1":
            if K != 1:
                return False
            caps = [bucket_cap_exact_k1(runs, b, q1_map.get(b["ss"], 0), q2_map.get(b["ss"], 0)) for b in sigs]
            if not check_leaf_cap(runs, c1, sigs, caps, q1_map, box["r1Groups"], target_cap):
                return False
        elif bkind == "k2":
            if K != 2:
                return False
            n0, n1 = runs[0][1], runs[1][1]
            p1_lo = max(0, 1000 - 1000 * n1)
            p1_hi = min(1000, 1000 * n0)
            p2_lo_g = max(0, 2000 - 1000 * n1)
            p2_hi_g = min(2000, 1000 * n0)
            p1_boxes = box["p1Boxes"]
            if not p1_boxes or p1_boxes[0]["a1"] > p1_lo or p1_boxes[-1]["b1"] < p1_hi:
                return False
            for i1, b1 in enumerate(p1_boxes):
                a1, b1_hi = b1["a1"], b1["b1"]
                if a1 > b1_hi:
                    return False
                if i1 > 0 and a1 > p1_boxes[i1 - 1]["b1"]:
                    return False
                lo2 = max(p2_lo_g, a1)
                hi2 = min(p2_hi_g, b1_hi + 1000)
                if lo2 > hi2:
                    continue
                p2_boxes = b1["p2Boxes"]
                if not p2_boxes or p2_boxes[0]["a2"] > lo2 or p2_boxes[-1]["b2"] < hi2:
                    return False
                for i2, b2 in enumerate(p2_boxes):
                    a2, b2_hi = b2["a2"], b2["b2"]
                    if a2 > b2_hi:
                        return False
                    if i2 > 0 and a2 > p2_boxes[i2 - 1]["b2"]:
                        return False
                    tm = t01_max_k2_scaled(a2, b2_hi, n0, n1)
                    t_boxes = b2["tBoxes"]
                    if not t_boxes or t_boxes[0]["u"] > 0 or t_boxes[-1]["v"] < tm:
                        return False
                    for it, bt in enumerate(t_boxes):
                        u, v = bt["u"], bt["v"]
                        if u > v:
                            return False
                        if it > 0 and u > t_boxes[it - 1]["v"]:
                            return False
                        caps = [
                            bucket_cap_exact_k2(
                                runs, b, q1_map.get(b["ss"], 0), q2_map.get(b["ss"], 0), a1, b1_hi, a2, b2_hi, u, v
                            )
                            for b in sigs
                        ]
                        if not check_leaf_cap(runs, c1, sigs, caps, q1_map, bt["r1Groups"], target_cap):
                            return False
        elif bkind == "k3":
            if K != 3:
                return False
            n0, n1, n2 = runs[0][1], runs[1][1], runs[2][1]
            p0_hi_g = min(2000, 1000 * n0)
            p1_hi_g = min(2000, 1000 * n1)
            p2_hi_g = min(2000, 1000 * n2)
            p0_boxes = box["p0Boxes"]
            if not p0_boxes or p0_boxes[0]["a0"] > 0 or p0_boxes[-1]["b0"] < p0_hi_g:
                return False
            for i0, b0 in enumerate(p0_boxes):
                a0, b0_hi = b0["a0"], b0["b0"]
                if a0 > b0_hi:
                    return False
                if i0 > 0 and a0 > p0_boxes[i0 - 1]["b0"]:
                    return False
                lo1 = max(0, 2000 - b0_hi - p2_hi_g)
                hi1 = min(p1_hi_g, 2000 - a0)
                if lo1 > hi1:
                    continue
                p1_boxes = b0["p1Boxes"]
                if not p1_boxes or p1_boxes[0]["a1"] > lo1 or p1_boxes[-1]["b1"] < hi1:
                    return False
                for i1, b1 in enumerate(p1_boxes):
                    a1, b1_hi = b1["a1"], b1["b1"]
                    if a1 > b1_hi:
                        return False
                    if i1 > 0 and a1 > p1_boxes[i1 - 1]["b1"]:
                        return False
                    a2 = max(0, 2000 - b0_hi - b1_hi)
                    b2 = min(p2_hi_g, 2000 - a0 - a1)
                    if a2 > b2:
                        continue
                    caps = [
                        bucket_cap_exact_k3(
                            runs, b, q1_map.get(b["ss"], 0), q2_map.get(b["ss"], 0), a0, b0_hi, a1, b1_hi, a2, b2
                        )
                        for b in sigs
                    ]
                    if not check_leaf_cap(runs, c1, sigs, caps, q1_map, b1["r1Groups"], target_cap):
                        return False
        else:
            return False
    return True


# ==============================================================================
# 2. Rational Certificate Synthesizer (Adaptive Slices + Adaptive Sub-Boxes)
# ==============================================================================


def float_to_rat_scaled(x: float, max_den: int = 10000) -> Tuple[int, int]:
    if x <= 0.0:
        return 0, 1
    fr = Fraction(x).limit_denominator(max_den)
    return fr.numerator, fr.denominator


def find_infeas_low(j: int, T: int, p: int, hi: int) -> Optional[Tuple[int, int]]:
    if j <= 2 or hi == 0 or hi >= 1000:
        return None
    l2_hi = hi / 1000.0
    nu = (1.0 - l2_hi) / (l2_hi * (1.0 - 2.0 / j))
    if nu <= 0.0:
        return None
    for den in (100, 1000, 10000):
        num = max(1, int(round(nu * den)))
        if check_infeas_low(j, T, p, hi, num, den):
            return num, den
    return None


def find_infeas_high(j: int, T: int, p: int, lo: int) -> Optional[Tuple[int, int]]:
    if j <= 2 or lo <= 1000:
        return None
    if 1000 * j <= (j - 1) * lo:
        return 0, 1
    l2_lo = lo / 1000.0
    nu = j * (l2_lo - 1.0) / l2_lo
    if not (0.0 < nu < 1.0):
        return None
    for den in (100, 1000, 10000):
        num = max(1, min(den - 1, int(round(nu * den))))
        if check_infeas_high(j, T, p, lo, num, den):
            return num, den
    return None


def find_q1_dual_witness(j: int, ss: int, w: int, T: int, p: int, lo: int, q1: int) -> Optional[dict]:
    """Find exact integer `(useHalf, mNum, nNum, multDen)` passing `check_q1_dual`."""
    if j < 3 or ss <= w or q1 <= 0 or q1 >= 1000 * ss:
        return None
    D0 = T / float(p)
    S = ss / float(w)
    q = (q1 / 1000.0) / float(w)
    l2_lo = lo / 1000.0
    cands: List[Tuple[bool, float, float]] = [(False, q, S - q)]
    if 2 * q1 <= 1000 * ss:
        cands.append((True, 0.5 * S, 0.5 * S))

    for use_half, a1, a2 in cands:
        # Try nu = 0 first
        A = (j - 2) * a1 * a2
        B = (j - 1) * S - 2 * j * a1 * a2
        C = j * (S - 1.0)
        if A > 0:
            mu0 = max(0.0, (-B + math.sqrt(max(0.0, B * B + 4.0 * A * C))) / (2.0 * A))
            for den in (100, 1000, 10000):
                m_num = max(0, int(round(mu0 * den)))
                if check_q1_dual(j, ss, w, T, p, lo, q1, use_half, m_num, 0, den):
                    return {
                        "ss": ss, "q1": q1, "useHalf": use_half,
                        "mNum": m_num, "nNum": 0, "multDen": den,
                    }
        if lo == 0:
            continue

        def eval_mu(mu: float) -> Tuple[float, float]:
            nu = (l2_lo * (1.0 + mu * a2) - 1.0 - mu / j) / (l2_lo * (1.0 - 1.0 / j))
            if nu < 0.0:
                nu = 0.0
            w2 = 1.0 + mu * a2 - nu
            s_tot = j + mu - nu * l2_lo
            if w2 <= 1e-12 or s_tot <= 1e-12:
                return -1e30, nu
            val = math.log(1.0 + mu * a1) + math.log(w2) - j * math.log(s_tot / j) + math.log(D0)
            return val, nu

        best_v, best_mu, best_nu = -1e30, 0.0, 0.0
        v0, n0 = eval_mu(0.0)
        if v0 > best_v:
            best_v, best_mu, best_nu = v0, 0.0, n0
        best_t = -5.0
        for idx in range(16):
            t = -5.0 + 1.0 * idx
            mu = math.exp(t)
            v, nu = eval_mu(mu)
            if v > best_v:
                best_v, best_mu, best_nu, best_t = v, mu, nu, t
        lo_t, hi_t = best_t - 1.0, best_t + 1.0
        for _ in range(18):
            m1 = lo_t + (hi_t - lo_t) / 3.0
            m2 = hi_t - (hi_t - lo_t) / 3.0
            v1, n1 = eval_mu(math.exp(m1))
            v2, n2 = eval_mu(math.exp(m2))
            if v1 > best_v:
                best_v, best_mu, best_nu = v1, math.exp(m1), n1
            if v2 > best_v:
                best_v, best_mu, best_nu = v2, math.exp(m2), n2
            if v1 < v2:
                lo_t = m1
            else:
                hi_t = m2
        if best_v > 0.0:
            for den in (100, 1000, 10000, 100000):
                m_num = max(0, int(round(best_mu * den)))
                n_num = max(0, int(round(best_nu * den)))
                if check_q1_dual(j, ss, w, T, p, lo, q1, use_half, m_num, n_num, den):
                    return {
                        "ss": ss, "q1": q1, "useHalf": use_half,
                        "mNum": m_num, "nNum": n_num, "multDen": den,
                    }
    return None


def find_best_q1_cert(j: int, ss: int, w: int, T: int, p: int, lo: int) -> Optional[dict]:
    if j < 3 or ss <= w:
        return None
    w0 = find_q1_dual_witness(j, ss, w, T, p, lo, 1)
    if w0 is None:
        return None
    lo_q, hi_q = 1, 1000 * ss - 1
    best = w0
    while lo_q < hi_q:
        mid = (lo_q + hi_q + 1) // 2
        wm = find_q1_dual_witness(j, ss, w, T, p, lo, mid)
        if wm is not None:
            best = wm
            lo_q = mid
        else:
            hi_q = mid - 1
    return best


def find_q2_dual_witness(j: int, ss: int, w: int, T: int, p: int, hi: int, q2: int) -> Optional[dict]:
    if j < 4 or ss <= w or hi == 0 or q2 <= 0 or q2 >= 1000 * ss:
        return None
    D0 = T / float(p)
    S = ss / float(w)
    q = (q2 / 1000.0) / float(w)
    l2_hi = hi / 1000.0
    cands: List[Tuple[int, float, float, float]] = [(0, q, 0.0, S - q)]
    if 3 * q2 >= 1000 * ss:
        cands.append((1, q, 0.5 * (S - q), 0.5 * (S - q)))
    else:
        cands.append((2, S / 3.0, S / 3.0, S / 3.0))

    for mode, c1, c2, c3 in cands:
        def eval_mu(mu: float) -> Tuple[float, float]:
            if l2_hi < 1.49:
                nu = (1.0 + mu / j - l2_hi * (1.0 + mu * c2)) / (l2_hi * (1.0 - 1.0 / j))
                if nu < 0.0:
                    nu = 0.0
            else:
                nu = 0.0
            s_tot = j + mu + nu * l2_hi
            val = (
                math.log(1.0 + mu * c1)
                + math.log(1.0 + mu * c2 + nu)
                + math.log(1.0 + mu * c3)
                - j * math.log(s_tot / j)
                + math.log(D0)
            )
            return val, nu

        best_v, best_mu, best_nu = -1e30, 0.0, 0.0
        v0, n0 = eval_mu(0.0)
        if v0 > best_v:
            best_v, best_mu, best_nu = v0, 0.0, n0
        best_t = -5.0
        for idx in range(16):
            t = -5.0 + 1.0 * idx
            mu = math.exp(t)
            v, nu = eval_mu(mu)
            if v > best_v:
                best_v, best_mu, best_nu, best_t = v, mu, nu, t
        lo_t, hi_t = best_t - 1.0, best_t + 1.0
        for _ in range(18):
            m1 = lo_t + (hi_t - lo_t) / 3.0
            m2 = hi_t - (hi_t - lo_t) / 3.0
            v1, n1 = eval_mu(math.exp(m1))
            v2, n2 = eval_mu(math.exp(m2))
            if v1 > best_v:
                best_v, best_mu, best_nu = v1, math.exp(m1), n1
            if v2 > best_v:
                best_v, best_mu, best_nu = v2, math.exp(m2), n2
            if v1 < v2:
                lo_t = m1
            else:
                hi_t = m2
        if best_v > 0.0:
            for den in (100, 1000, 10000, 100000):
                m_num = max(0, int(round(best_mu * den)))
                n_num = max(0, int(round(best_nu * den)))
                if check_q2_dual(j, ss, w, T, p, hi, q2, mode, m_num, n_num, den):
                    return {
                        "ss": ss, "q2": q2, "mode": mode,
                        "mNum": m_num, "nNum": n_num, "multDen": den,
                    }
    return None


def find_best_q2_cert(j: int, ss: int, w: int, T: int, p: int, hi: int) -> Optional[dict]:
    if j < 4 or ss <= w or hi == 0:
        return None
    w0 = find_q2_dual_witness(j, ss, w, T, p, hi, 1)
    if w0 is None:
        return None
    lo_q, hi_q = 1, 1000 * ss - 1
    best = w0
    while lo_q < hi_q:
        mid = (lo_q + hi_q + 1) // 2
        wm = find_q2_dual_witness(j, ss, w, T, p, hi, mid)
        if wm is not None:
            best = wm
            lo_q = mid
        else:
            hi_q = mid - 1
    return best


def find_r1_groups(
    runs: Sequence[Tuple[int, int]],
    c1: int,
    sigs: Sequence[dict],
    caps: Sequence[int],
    q1_map: Dict[int, int],
    target_cap: int,
) -> Optional[List[List[int]]]:
    """If `c1 + sum(caps) <= target_cap`, return `[]`.
    Else find an independent-set partition (coloring of compat graph) of cap==2 buckets achieving `<= target_cap`."""
    if c1 + sum(caps) <= target_cap:
        return []
    unit_idxs = [i for i in range(len(sigs)) if caps[i] == 2 and q1_map.get(sigs[i]["ss"], 0) > 0]
    other = c1 + sum(caps[i] for i in range(len(sigs)) if i not in unit_idxs)
    if len(unit_idxs) < 2 or other >= target_cap:
        return None
    max_colors = (target_cap - other) // 2
    if max_colors <= 0:
        return None
    # Build incompatibility matrix on unit_idxs
    m = len(unit_idxs)
    incompat = [[False] * m for _ in range(m)]
    for a in range(m):
        ia = unit_idxs[a]
        qa = q1_map.get(sigs[ia]["ss"], 0)
        for b in range(a + 1, m):
            ib = unit_idxs[b]
            qb = q1_map.get(sigs[ib]["ss"], 0)
            if r1_buckets_incompatible(runs, sigs[ia], qa, sigs[ib], qb):
                incompat[a][b] = True
                incompat[b][a] = True
    # Exact backtracking to partition into <= max_colors mutually-incompatible groups
    groups: List[List[int]] = []

    def bt(pos: int) -> bool:
        if pos == m:
            return True
        # Try placing pos into existing group
        for g in groups:
            if all(incompat[pos][x] for x in g):
                g.append(pos)
                if bt(pos + 1):
                    return True
                g.pop()
        if len(groups) < max_colors:
            groups.append([pos])
            if bt(pos + 1):
                return True
            groups.pop()
        return False

    if not bt(0):
        return None
    # Keep only groups of size >= 2 (size-1 groups don't save anything and waste cert space)
    return [[unit_idxs[x] for x in g] for g in groups if len(g) >= 2]


def synthesize_box_k2(
    runs: Sequence[Tuple[int, int]],
    c1: int,
    sigs: Sequence[dict],
    q1_map: Dict[int, int],
    q2_map: Dict[int, int],
    target_cap: int,
) -> Optional[dict]:
    """Synthesize a compact adaptive K=2 box partition certifying `<= target_cap`."""
    n0, n1 = runs[0][1], runs[1][1]
    p1_lo = max(0, 1000 - 1000 * n1)
    p1_hi = min(1000, 1000 * n0)
    p2_lo_g = max(0, 2000 - 1000 * n1)
    p2_hi_g = min(2000, 1000 * n0)
    has_q1 = any(q1_map.get(b["ss"], 0) > 0 for b in sigs)

    def solve_t(a1: int, b1: int, a2: int, b2: int, u: int, v: int, depth: int) -> Optional[List[dict]]:
        caps = [
            bucket_cap_exact_k2(runs, b, q1_map.get(b["ss"], 0), q2_map.get(b["ss"], 0), a1, b1, a2, b2, u, v)
            for b in sigs
        ]
        grps = find_r1_groups(runs, c1, sigs, caps, q1_map, target_cap)
        if grps is not None:
            return [{"u": u, "v": v, "r1Groups": grps}]
        if depth <= 0 or v - u <= 10:
            return None
        mid = (u + v) // 2
        L_part = solve_t(a1, b1, a2, b2, u, mid, depth - 1)
        if L_part is None:
            return None
        R_part = solve_t(a1, b1, a2, b2, mid, v, depth - 1)
        if R_part is None:
            return None
        return L_part + R_part

    def solve_p2(a1: int, b1: int, a2: int, b2: int, depth: int) -> Optional[List[dict]]:
        tm = t01_max_k2_scaled(a2, b2, n0, n1)
        t_part = solve_t(a1, b1, a2, b2, 0, tm, 2)
        if t_part is not None:
            return [{"a2": a2, "b2": b2, "tBoxes": t_part}]
        if depth <= 0 or b2 - a2 <= 20:
            return None
        # If n0 == 1 and a2 < 667 < b2, split at 667 (intersection of p-p^2 and (2-p)-(2-p)^2/2)!
        if n0 == 1 and a2 < 667 < b2:
            mid = 667
        elif a2 < 1000 < b2:
            mid = 1000
        else:
            mid = (a2 + b2) // 2
        L_part = solve_p2(a1, b1, a2, mid, depth - 1)
        if L_part is None:
            return None
        R_part = solve_p2(a1, b1, mid, b2, depth - 1)
        if R_part is None:
            return None
        return L_part + R_part

    def solve_p1(a1: int, b1: int, depth: int) -> Optional[List[dict]]:
        lo2 = max(p2_lo_g, a1)
        hi2 = min(p2_hi_g, b1 + 1000)
        if lo2 > hi2:
            return [{"a1": a1, "b1": b1, "p2Boxes": []}]
        p2_part = solve_p2(a1, b1, lo2, hi2, 5)
        if p2_part is not None:
            return [{"a1": a1, "b1": b1, "p2Boxes": p2_part}]
        if not has_q1 or depth <= 0 or b1 - a1 <= 25:
            return None
        mid = (a1 + b1) // 2
        L_part = solve_p1(a1, mid, depth - 1)
        if L_part is None:
            return None
        R_part = solve_p1(mid, b1, depth - 1)
        if R_part is None:
            return None
        return L_part + R_part

    p1_boxes = solve_p1(p1_lo, p1_hi, 4)
    if p1_boxes is None:
        return None
    return {"kind": "k2", "p1Boxes": p1_boxes}


def synthesize_box_k3(
    runs: Sequence[Tuple[int, int]],
    c1: int,
    sigs: Sequence[dict],
    q1_map: Dict[int, int],
    q2_map: Dict[int, int],
    target_cap: int,
) -> Optional[dict]:
    """Synthesize a compact adaptive K=3 box partition certifying `<= target_cap`."""
    n0, n1, n2 = runs[0][1], runs[1][1], runs[2][1]
    p0_hi_g = min(2000, 1000 * n0)
    p1_hi_g = min(2000, 1000 * n1)
    p2_hi_g = min(2000, 1000 * n2)

    def solve_p1(a0: int, b0: int, a1: int, b1: int, depth: int) -> Optional[List[dict]]:
        a2 = max(0, 2000 - b0 - b1)
        b2 = min(p2_hi_g, 2000 - a0 - a1)
        if a2 > b2:
            return [{"a1": a1, "b1": b1, "r1Groups": []}]
        caps = [
            bucket_cap_exact_k3(runs, b, q1_map.get(b["ss"], 0), q2_map.get(b["ss"], 0), a0, b0, a1, b1, a2, b2)
            for b in sigs
        ]
        grps = find_r1_groups(runs, c1, sigs, caps, q1_map, target_cap)
        if grps is not None:
            return [{"a1": a1, "b1": b1, "r1Groups": grps}]
        if depth <= 0 or b1 - a1 <= 40:
            return None
        mid = (a1 + b1) // 2
        L_part = solve_p1(a0, b0, a1, mid, depth - 1)
        if L_part is None:
            return None
        R_part = solve_p1(a0, b0, mid, b1, depth - 1)
        if R_part is None:
            return None
        return L_part + R_part

    def solve_p0(a0: int, b0: int, depth: int) -> Optional[List[dict]]:
        lo1 = max(0, 2000 - b0 - p2_hi_g)
        hi1 = min(p1_hi_g, 2000 - a0)
        if lo1 > hi1:
            return [{"a0": a0, "b0": b0, "p1Boxes": []}]
        p1_part = solve_p1(a0, b0, lo1, hi1, 5)
        if p1_part is not None:
            return [{"a0": a0, "b0": b0, "p1Boxes": p1_part}]
        if depth <= 0 or b0 - a0 <= 40:
            return None
        mid = (a0 + b0) // 2
        L_part = solve_p0(a0, mid, depth - 1)
        if L_part is None:
            return None
        R_part = solve_p0(mid, b0, depth - 1)
        if R_part is None:
            return None
        return L_part + R_part

    p0_boxes = solve_p0(0, p0_hi_g, 5)
    if p0_boxes is None:
        return None
    return {"kind": "k3", "p0Boxes": p0_boxes}


def synthesize_slice(
    runs: Sequence[Tuple[int, int]],
    j: int,
    w: int,
    T: int,
    p: int,
    c1: int,
    sigs: Sequence[dict],
    lo: int,
    hi: int,
    target_cap: int,
) -> Optional[dict]:
    """Try to certify the single `lam_2` interval `[lo/1000, hi/1000]` (with `hi=0` meaning `inf`)."""
    # 1. Check infeasibility first!
    if hi > 0:
        inf_lo = find_infeas_low(j, T, p, hi)
        if inf_lo is not None:
            return {"kind": "infeasLow", "lo": lo, "hi": hi, "nuNum": inf_lo[0], "nuDen": inf_lo[1]}
    if lo > 1000:
        inf_hi = find_infeas_high(j, T, p, lo)
        if inf_hi is not None:
            return {"kind": "infeasHigh", "lo": lo, "hi": hi, "nuNum": inf_hi[0], "nuDen": inf_hi[1]}

    ss_vals = sorted(set(b["ss"] for b in sigs))
    q1_certs: List[dict] = []
    q1_map: Dict[int, int] = {}
    for ss in ss_vals:
        qc = find_best_q1_cert(j, ss, w, T, p, lo)
        if qc is not None:
            q1_certs.append(qc)
            q1_map[ss] = qc["q1"]
    q2_certs: List[dict] = []
    q2_map: Dict[int, int] = {}
    if hi > 0:
        for ss in ss_vals:
            qc = find_best_q2_cert(j, ss, w, T, p, hi)
            if qc is not None:
                q2_certs.append(qc)
                q2_map[ss] = qc["q2"]

    K = len(runs)
    if K == 1:
        caps = [bucket_cap_exact_k1(runs, b, q1_map.get(b["ss"], 0), q2_map.get(b["ss"], 0)) for b in sigs]
        grps = find_r1_groups(runs, c1, sigs, caps, q1_map, target_cap)
        if grps is None:
            return None
        box = {"kind": "k1", "r1Groups": grps}
    elif K == 2:
        box = synthesize_box_k2(runs, c1, sigs, q1_map, q2_map, target_cap)
        if box is None:
            return None
    elif K == 3:
        box = synthesize_box_k3(runs, c1, sigs, q1_map, q2_map, target_cap)
        if box is None:
            return None
    else:
        caps = [bucket_cap_exact_global(runs, b, q1_map.get(b["ss"], 0), q2_map.get(b["ss"], 0)) for b in sigs]
        grps = find_r1_groups(runs, c1, sigs, caps, q1_map, target_cap)
        if grps is None:
            return None
        box = {"kind": "global", "r1Groups": grps}
    return {"kind": "active", "lo": lo, "hi": hi, "q1Certs": q1_certs, "q2Certs": q2_certs, "box": box}


def synthesize_v3_cert(sw: Sequence[int], L: int, w: int, T: int, p: int, target_cap: int) -> Optional[dict]:
    """Synthesize a minimal adaptive `lam_2` partition + box certificate certifying `count <= target_cap`."""
    runs = group_runs(sw)
    j = len(sw)
    c1, sigs = enum_sigs(runs, L, w, T, p)
    if c1 > target_cap:
        return None
    if not sigs:
        return {"slices": [{"kind": "active", "lo": 0, "hi": 0, "q1Certs": [], "q2Certs": [], "box": {"kind": f"k{len(runs)}", "r1Groups": []}}]}

    # First try single global Rank-1 slice [0, inf) (works for all V1 profiles!)
    sl_all = synthesize_slice(runs, j, w, T, p, c1, sigs, 0, 0, target_cap)
    if sl_all is not None:
        cert = {"slices": [sl_all]}
        assert check_v3_cert(sw, L, w, T, p, target_cap, cert)
        return cert

    # Otherwise adaptively bisect [0, 1500] + tail [1500, inf) (note: for j>=4, lam2 >= 1500/1000 is ALWAYS infeasible since (j-1)*1.5 >= 4.5 > 4 or AM-GM kills it!)
    # Find tightest upper infeasible cutoff `hi_cut` in {1500, 1200, 1100, 1050, 1000}
    tail_lo = 1500
    for cand in (1000, 1050, 1100, 1200, 1300, 1400, 1500):
        sl_tail = synthesize_slice(runs, j, w, T, p, c1, sigs, cand, 0, target_cap)
        if sl_tail is not None:
            tail_lo = cand
            tail_slice = sl_tail
            break
    else:
        return None

    # Find highest lower infeasible cutoff `lo_cut`
    lo_start = 0
    head_slices: List[dict] = []
    lo_b, hi_b = 0, tail_lo
    while lo_b < hi_b:
        mid = (lo_b + hi_b + 1) // 2
        if find_infeas_low(j, T, p, mid) is not None:
            lo_b = mid
        else:
            hi_b = mid - 1
    if lo_b > 0:
        inf_lo = find_infeas_low(j, T, p, lo_b)
        assert inf_lo is not None
        head_slices.append({"kind": "infeasLow", "lo": 0, "hi": lo_b, "nuNum": inf_lo[0], "nuDen": inf_lo[1]})
        lo_start = lo_b

    def solve_interval(a: int, b: int, depth: int) -> Optional[List[dict]]:
        sl = synthesize_slice(runs, j, w, T, p, c1, sigs, a, b, target_cap)
        if sl is not None:
            return [sl]
        if depth <= 0 or b - a <= 2:
            return None
        mid = (a + b) // 2
        L_sl = solve_interval(a, mid, depth - 1)
        if L_sl is None:
            return None
        R_sl = solve_interval(mid, b, depth - 1)
        if R_sl is None:
            return None
        return L_sl + R_sl

    mid_slices = solve_interval(lo_start, tail_lo, 8)
    if mid_slices is None:
        return None
    cert = {"slices": head_slices + mid_slices + [tail_slice]}
    assert check_v3_cert(sw, L, w, T, p, target_cap, cert), "Internal self-check failed!"
    return cert


# ==============================================================================
# 3. Full 44-Cell Target Suite & Cell Certificate Builder
# ==============================================================================

TARGETS_K18_21: Dict[int, List[Tuple[int, int, int]]] = {
    17: [
        (6, 8, 12374), (6, 9, 21722), (6, 10, 26874), (6, 11, 26874), (6, 12, 28769), (6, 13, 33167),
        (7, 9, 195497), (7, 10, 301274), (7, 11, 339857),
        (8, 10, 2711458), (8, 11, 3762808),
    ],
    18: [
        (6, 8, 11800), (6, 9, 19294), (6, 10, 21533), (6, 11, 24489), (6, 12, 24489), (6, 13, 27136),
        (7, 9, 167316), (7, 10, 274480), (7, 11, 302583),
        (8, 10, 2470313), (8, 11, 3328411),
    ],
    19: [
        (6, 8, 11365), (6, 9, 18101), (6, 10, 20090), (6, 11, 20443), (6, 12, 22869), (6, 13, 27027),
        (7, 9, 162901), (7, 10, 252717), (7, 11, 280967),
        (8, 10, 2343132), (8, 11, 3186636),
    ],
    20: [
        (6, 8, 9261), (6, 9, 16465), (6, 10, 19142), (6, 11, 20123), (6, 12, 20123), (6, 13, 22113),
        (7, 9, 133948), (7, 10, 240151), (7, 11, 270906),
        (8, 10, 2161357), (8, 11, 3019395),
    ],
}


def abel_weight_coeff(n_odd: int, dn: int, dd: int, w: int) -> int:
    if w < n_odd:
        return (3 * dn + (3 * w - 2) * dd) * (1 << (n_odd - w - 2))
    return dn + w * dd


def build_cell_certs(n: int, r: int, a: int, T: int) -> Tuple[bool, List[dict]]:
    """Build and audit minimal V3 certificates for every profile surviving V0 in `(n, r, a, T)`."""
    dn, dd = esc.RIESZ_DELTA[n]
    n_odd = a if a % 2 == 1 else a - 1
    rhs = dn * (1 << n_odd)
    ws_odd = list(range(3, n_odd + 1, 2))
    out_certs: List[dict] = []

    for p, s in p2.gen_profiles(r, a):
        if p <= T:
            continue
        cu = p2.cum_k_bounds_core(a, s)
        if p2.abel_sum(n_odd, dn, dd, cu) <= rhs or p2.check_seq_rr(n, a, s, T):
            continue
        if 4 * T < p:
            return False, []
        ls = [0] + [esc.eig_l_int(j, p, T) for j in range(1, r + 1)]
        md0: List[int] = []
        for idx, w in enumerate(ws_odd):
            jw = sum(1 for x in s if x <= w)
            md0.append(
                0 if jw == 0 else (cu[idx] if ls[jw] == 0 else min(cu[idx], esc.count_odd_spec_cone(s[:jw], ls[jw], w, T, p)))
            )
        cur_sum = p2.abel_sum(n_odd, dn, dd, md0)
        if cur_sum <= rhs:
            continue

        # Compute V3 reductions and pick minimal set of (w, target_cap) pairs!
        # Start with the exact slack needed: `excess = cur_sum - rhs`!
        excess = cur_sum - rhs
        cands: List[Tuple[int, int, int, int, int]] = []  # (idx, w, jw, v3_cap, gain)
        for idx, w in enumerate(ws_odd):
            jw = sum(1 for x in s if x <= w)
            if jw == 0 or ls[jw] == 0:
                continue
            v3 = min(cu[idx], p2.count_odd_mode(s[:jw], ls[jw], w, T, p, "V3", cap_limit=cu[idx]))
            if v3 < md0[idx]:
                coeff = abel_weight_coeff(n_odd, dn, dd, w)
                cands.append((idx, w, jw, v3, (md0[idx] - v3) * coeff))
        # Sort by gain descending so we use the fewest weights `w` possible!
        cands.sort(key=lambda x: -x[4])
        chosen_w: List[dict] = []
        rem_excess = excess
        for idx, w, jw, v3_cap, gain in cands:
            coeff = abel_weight_coeff(n_odd, dn, dd, w)
            # We only need to drop md0[idx] by `ceil(rem_excess / coeff)` (or down to v3_cap)!
            need_drop = (rem_excess + coeff - 1) // coeff
            target_cap = max(v3_cap, md0[idx] - need_drop)
            # Round target_cap up slightly if even? Actually target_cap is already >= v3_cap!
            # Wait: check if target_cap works directly; if not, try exact v3_cap!
            cert = synthesize_v3_cert(s[:jw], ls[jw], w, T, p, target_cap)
            if cert is None and target_cap > v3_cap:
                cert = synthesize_v3_cert(s[:jw], ls[jw], w, T, p, v3_cap)
                target_cap = v3_cap
            if cert is None:
                # Could not certify even at v3_cap — try slightly higher? No, probe got v3_cap.
                print(f"  [WARN] Could not synthesize cert for n={n} ({r},{a}) T={T} s={s} w={w} target={target_cap} v3={v3_cap}")
                continue
            actual_drop = md0[idx] - target_cap
            chosen_w.append({"w": w, "cap": target_cap, "cert": cert})
            rem_excess -= actual_drop * coeff
            if rem_excess <= 0:
                break
        if rem_excess > 0:
            return False, []
        out_certs.append({"s": list(s), "wCerts": chosen_w})
    return True, out_certs


def format_q1_cert(qc: dict) -> str:
    uh = "true" if qc["useHalf"] else "false"
    return f"⟨{qc['ss']}, {qc['q1']}, {uh}, {qc['mNum']}, {qc['nNum']}, {qc['multDen']}⟩"


def format_q2_cert(qc: dict) -> str:
    return f"⟨{qc['ss']}, {qc['q2']}, {qc['mode']}, {qc['mNum']}, {qc['nNum']}, {qc['multDen']}⟩"


def format_r1_groups(grps: Sequence[Sequence[int]]) -> str:
    if not grps:
        return "[]"
    return "[" + ", ".join("[" + ", ".join(str(x) for x in g) + "]" for g in grps) + "]"


def format_box_cert(box: dict) -> str:
    bk = box["kind"]
    if bk == "global":
        return f".global {format_r1_groups(box['r1Groups'])}"
    if bk == "k1":
        return f".k1 {format_r1_groups(box['r1Groups'])}"
    if bk == "k2":
        p1_strs: List[str] = []
        for b1 in box["p1Boxes"]:
            p2_strs: List[str] = []
            for b2 in b1["p2Boxes"]:
                t_strs = [f"({bt['u']}, {bt['v']}, {format_r1_groups(bt['r1Groups'])})" for bt in b2["tBoxes"]]
                p2_strs.append(f"({b2['a2']}, {b2['b2']}, [{', '.join(t_strs)}])")
            p1_strs.append(f"({b1['a1']}, {b1['b1']}, [{', '.join(p2_strs)}])")
        return f".k2 [{', '.join(p1_strs)}]"
    if bk == "k3":
        p0_strs: List[str] = []
        for b0 in box["p0Boxes"]:
            p1_strs = [f"({b1['a1']}, {b1['b1']}, {format_r1_groups(b1['r1Groups'])})" for b1 in b0["p1Boxes"]]
            p0_strs.append(f"({b0['a0']}, {b0['b0']}, [{', '.join(p1_strs)}])")
        return f".k3 [{', '.join(p0_strs)}]"
    raise ValueError(f"Unknown box kind {bk}")


def format_slice_cert(sl: dict) -> str:
    k = sl["kind"]
    if k == "infeasLow":
        return f".infeasLow {sl['lo']} {sl['hi']} {sl['nuNum']} {sl['nuDen']}"
    if k == "infeasHigh":
        return f".infeasHigh {sl['lo']} {sl['hi']} {sl['nuNum']} {sl['nuDen']}"
    if k == "active":
        q1s = "[" + ", ".join(format_q1_cert(q) for q in sl["q1Certs"]) + "]"
        q2s = "[" + ", ".join(format_q2_cert(q) for q in sl["q2Certs"]) + "]"
        return f".active {sl['lo']} {sl['hi']} {q1s} {q2s} ({format_box_cert(sl['box'])})"
    raise ValueError(f"Unknown slice kind {k}")


def format_cell_certs_lean(n: int, r: int, a: int, certs: Sequence[dict]) -> str:
    lines = [f"def certsV2_{n}_{r}_{a} : ProfileV3Certs := ["]
    for idx, pc in enumerate(certs):
        s_str = "[" + ", ".join(str(x) for x in pc["s"]) + "]"
        wc_strs: List[str] = []
        for wc in pc["wCerts"]:
            sl_str = "[" + ", ".join(format_slice_cert(sl) for sl in wc["cert"]["slices"]) + "]"
            wc_strs.append(f"({wc['w']}, {wc['cap']}, {sl_str})")
        comma = "," if idx + 1 < len(certs) else ""
        lines.append(f"  ({s_str}, [{', '.join(wc_strs)}]){comma}")
    lines.append("]")
    return "\n".join(lines)


def emit_lean_tables_and_certs(all_data: Dict[str, dict]) -> str:
    """Render Lean 4 certificate definitions, `scCapConeV2_{17..20}` tables, and `decide +kernel` proofs."""
    lean_cone = esc.parse_lean_sccap(
        str(REPO_ROOT / "LonelyRunner" / "Sieve" / "RelationCapsSpecCone.lean"),
        "scCapCone",
        [17, 18, 19, 20],
    )
    out: List[str] = []
    # 1. Emit scCapConeV2_{17..20} tables (overriding scCapCone{17..20} on all tightened cells)
    for n in (17, 18, 19, 20):
        dn, dd = esc.RIESZ_DELTA[n]
        out.append(f"/-- Kernel-verified Spectral-Cone v2 (`V3`) Gram-determinant caps (`n = {n}`, `k = {n + 1}`, `r = 4..11`, `a = r+1..{n}`),")
        out.append(f"computed at `rieszDelta {n} >= {dn}/{dd}`. -/")
        out.append(f"def scCapConeV2_{n} (r a : ℕ) : ℕ :=")
        out.append("  match r with")
        for r in range(4, 12):
            pairs: List[str] = []
            for a in range(r + 1, n + 1):
                key = f"{n}_{r}_{a}"
                val = all_data[key]["T"] if key in all_data else lean_cone[n][(r, a)]
                pairs.append(f"({a}, {val})")
            out.append(f"  | {r} => lookupCap a [{', '.join(pairs)}]")
        out.append("  | _ => 0")
        out.append("")

    # 2. Emit per-cell certificate tables and `decide +kernel` theorems
    for n in (17, 18, 19, 20):
        dn, dd = esc.RIESZ_DELTA[n]
        out.append(f"/-! ### Kernel Verification of Tightened `V3` Cells for `n = {n}` (`k = {n + 1}`) -/")
        out.append("")
        for r, a, _ in TARGETS_K18_21[n]:
            key = f"{n}_{r}_{a}"
            d = all_data[key]
            out.append(format_cell_certs_lean(n, r, a, d["certs"]))
            out.append(
                f"theorem scCapConeV2_{n}_{r}_{a}_ok : "
                f"checkProfileSCConeV2Ultra {r} {a} (scCapConeV2_{n} {r} {a}) {dn} {dd} certsV2_{n}_{r}_{a} = true := by "
                f"decide +kernel"
            )
            out.append("")
    return "\n".join(out)


def main() -> None:
    ap = argparse.ArgumentParser(description="Emit & audit pure-N V3 certificates for RelationCapsSpecConeV2.lean")
    ap.add_argument("--audit", action="store_true", help="Synthesize and audit all 44 k=18..21 cells")
    ap.add_argument("--out-json", type=Path, default=None, help="Save certified data to JSON")
    ap.add_argument("--out-lean-snippet", type=Path, default=None, help="Write Lean 4 tables + certs snippet to path")
    args = ap.parse_args()

    if not args.audit:
        args.audit = True

    t0 = time.time()
    all_data: Dict[str, dict] = {}
    tot_profs = 0
    tot_wcerts = 0
    tot_slices = 0
    tot_leaves = 0
    failed = 0

    def count_leaves(box: dict) -> int:
        if box["kind"] in ("k1", "global"):
            return 1
        if box["kind"] == "k2":
            return sum(len(b2["tBoxes"]) for b1 in box["p1Boxes"] for b2 in b1["p2Boxes"])
        if box["kind"] == "k3":
            return sum(len(b0["p1Boxes"]) for b0 in box["p0Boxes"])
        return 0

    for n in (17, 18, 19, 20):
        for r, a, T in TARGETS_K18_21[n]:
            ok, certs = build_cell_certs(n, r, a, T)
            if not ok:
                # Try T + 1, T + 2, ... up to finding exact certified T
                orig_T = T
                while not ok and T < orig_T + 200:
                    T += 1
                    ok, certs = build_cell_certs(n, r, a, T)
                print(f"[RELAX] n={n} ({r},{a:2d}): {orig_T} -> {T} (ok={ok})")
            if not ok:
                failed += 1
                print(f"[FAIL] n={n} ({r},{a:2d}) T={T}")
                continue
            nw = sum(len(c["wCerts"]) for c in certs)
            nsl = sum(len(wc["cert"]["slices"]) for c in certs for wc in c["wCerts"])
            nlv = sum(
                count_leaves(sl["box"])
                for c in certs
                for wc in c["wCerts"]
                for sl in wc["cert"]["slices"]
                if sl["kind"] == "active"
            )
            tot_profs += len(certs)
            tot_wcerts += nw
            tot_slices += nsl
            tot_leaves += nlv
            all_data[f"{n}_{r}_{a}"] = {"n": n, "r": r, "a": a, "T": T, "certs": certs}
            print(
                f"[PASS] n={n} ({r},{a:2d}) T={T:>9d}: profs={len(certs):2d}, wCerts={nw:2d}, slices={nsl:3d}, leaves={nlv:4d}",
                flush=True,
            )

    print(
        f"\nSUMMARY: {44 - failed}/44 cells CERTIFIED | profs={tot_profs}, wCerts={tot_wcerts}, "
        f"slices={tot_slices}, leaves={tot_leaves} | elapsed={time.time() - t0:.1f}s"
    )
    if args.out_json is not None:
        args.out_json.write_text(json.dumps(all_data))
        print(f"Wrote {args.out_json}")
    if args.out_lean_snippet is not None:
        snippet = emit_lean_tables_and_certs(all_data)
        args.out_lean_snippet.write_text(snippet)
        print(f"Wrote {args.out_lean_snippet} ({len(snippet)} bytes, {snippet.count(chr(10)) + 1} lines)")
    if failed > 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
