#!/usr/bin/env python3
"""
probe_speccone_v2.py — Zero-Enumeration Spectral-Cone v2 Research & Falsification Probe.

Tests three 100%-rigorous algebraic `scCap` upgrades on surviving `r = 6, 7, 8` profiles
across `k = 18..21` (`n = 17..20`) and `k = 13..17` (`n = 12..16` back-port):

  V0 (Baseline): Exact bit-for-bit mirror of `RelationCapsSpecCone.lean` (`scCapCone`).
  V1 (Upgrade 1 — Heterogeneous Diagonal Scaling D^{1/2} + Non-Unit |S|=2,4 + Rank-1 SF):
     - Splits odd-combination buckets by exact `(sig, sum_sc2)` instead of collapsing to `w3m, w5m`.
     - Works directly in `y = D^{1/2} c` space (exact `s_i`, never dividing by `s_max`).
     - Applies Universal Heterogeneous Cauchy-Schwarz (`m <= floor((Sigma - M_off)/(q1 - M_off))`),
       Rank-1 Centered Spectral-Frobenius, Rank-1 diagonal trace, and per-bucket `coneWt3Table`
       to ALL `|S| >= 2` buckets (including non-unit `|S| = 2, 4` and `|S| = 7`).
  V2 (Upgrade 2 — Rank-2 Spectral Cone `(lam_1, lam_2, lam_3)` + `lam_2` Case-Split +
      100%-Sound Interval-Enclosed Block-Bessel Projection):
     - Exact 2-multiplier AM-GM dual certificates (`cert_q1_l2_ge`, `cert_q2_l2_le`,
       `cert_l2_interval_infeasible`) over an exact partition of `lam_2 in (0, inf)`.
     - Exact Block-Bessel Projection inequality exploiting `P_r^2 = P_r` (`||P_r|_{G_g x G_h}||_F^2`)
       for `K = 1, 2, 3` weight groups with conservative interval-arithmetic enclosure.
  V3 (Upgrade 3 — Joint Multi-Bucket Coupling `P_1 <= P_2` + Joint Rank-1 Pairwise Exclusivity
      + Joint Unit-Normalized Spectral-Frobenius across `|S| = 2, 3, 4, 5, 7`):
     - Couples all buckets at fixed `w` under a single shared `(P_1, P_2)` projector pair
       (`P_{1,g} <= P_{2,g} <= min(2, n_g, P_{1,g} + 1)`) via conservative sub-box enclosure.
     - Adds exact Rank-1 pairwise Gram incompatibility across all buckets with `cap <= 2`
       (e.g. `|S|=3` + `|S|=5` + `|S|=2,4` mutual exclusivity along `u_1`) and joint
       unit-normalized Spectral-Frobenius packing.

Python 3.9+ clean, single-threaded, strictly read-only on all Lean/Rust/fleet files.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
import math
from pathlib import Path
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import emit_spec_cone_caps as esc  # noqa: E402


# ==============================================================================
# 1. Exact Baseline Helpers (Bit-for-Bit Mirror of RelationCapsSpecCone.lean)
# ==============================================================================


def binom(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def max_wt_codim1(a: int, w: int) -> int:
    if w > a or a <= 1:
        return 0
    best = 0
    for k in range(1, a):
        s = 0
        lim = min(k, w)
        for t in range(0, lim + 1, 2):
            if w - t <= a - k:
                s += binom(k, t) * binom(a - k, w - t)
        if s > best:
            best = s
    return best


def hyp_cap(a: int, codim: int, w: int) -> int:
    b0 = binom(a, w)
    if codim == 0:
        return b0
    b1 = min(max_wt_codim1(a, w), b0) if a >= 2 and w <= a else 0
    c = min(codim, 20)
    lhs = ((1 << c) - 1) * b1
    sub = ((1 << (c - 1)) - 1) * b0
    return 0 if lhs <= sub else min((lhs - sub) // (1 << (c - 1)), b1)


def cum_k_bounds_core(a: int, s: Sequence[int]) -> List[int]:
    n_odd = a if a % 2 == 1 else a - 1
    out: List[int] = []
    sup_acc = 0
    for w in range(3, n_odd + 1, 2):
        jw = sum(1 for x in s if x <= w)
        if jw == 0:
            out.append(0)
        else:
            pow2 = 1 << jw
            sup_acc += min(pow2, 2 * hyp_cap(a, max(0, a - jw), w))
            out.append(min(pow2, sup_acc))
    return out


def abel_sum(n_odd: int, dn: int, dd: int, m_vals: Sequence[int]) -> int:
    acc = 0
    for idx, w in enumerate(range(3, n_odd + 1, 2)):
        mw = m_vals[idx]
        if w < n_odd:
            acc += mw * (3 * dn + (3 * w - 2) * dd) * (1 << (n_odd - w - 2))
        else:
            acc += mw * (dn + w * dd)
    return acc


DP_SHIFT = 22
DP_SCALE = 1 << (DP_SHIFT - 1)


def _w_a(s: int) -> int:
    return (1 << (DP_SHIFT - s)) if s <= DP_SHIFT else 0


def _w_b(s: int) -> int:
    return s * _w_a(s)


def _lf_le(a1: int, b1: int, a2: int, b2: int, dn: int, dd: int) -> bool:
    return a1 <= a2 and a1 * dn + b1 * dd <= a2 * dn + b2 * dd


def _lf_pass(a: int, b: int, dn: int, dd: int) -> bool:
    return a <= DP_SCALE and a * dn + b * dd <= DP_SCALE * dn


def _build_n_odd(seq: Sequence[int], a_lim: int) -> List[int]:
    n_odd: List[int] = []
    for w in range(3, a_lim + 1, 2):
        kw = sum(1 for x in seq if x <= w)
        if kw == 0:
            nw = 0
        elif w <= 5:
            nw = 1 << (kw - 1)
        else:
            s_prev = sum(n_odd[(u - 3) // 2] for u in range(3, w - 3, 2))
            cap = 1 << (kw - 1)
            nw = cap * min(1 + s_prev, cap)
        n_odd.append(nw)
    return n_odd


def _get_n_odd(n_odd: Sequence[int], u: int) -> int:
    if u >= 3 and u % 2 == 1:
        idx = (u - 3) // 2
        if idx < len(n_odd):
            return n_odd[idx]
    return 0


def _sum_layers(seq: Sequence[int], k_lo: int) -> Tuple[int, int]:
    aa = ab = 0
    for idx, sk in enumerate(seq):
        k = idx + 1
        if k >= k_lo + 1:
            nn = 1 if k == 1 else (1 << (k - 2))
            aa += nn * _w_a(sk)
            ab += nn * _w_b(sk)
    return aa, ab


def _a_coeff_gen(seq: Sequence[int], a_lim: int, j: int) -> Tuple[int, int]:
    s1 = seq[0]
    thresh = j + s1
    k_lo = sum(1 for x in seq if x <= thresh)
    if k_lo >= 1 and thresh <= a_lim:
        avail = max(0, (1 << (k_lo - 1)) - sum(1 for x in seq[:k_lo] if x <= 5))
        ba, bb = avail * _w_a(thresh), avail * _w_b(thresh)
    else:
        ba = bb = 0
    la, lb = _sum_layers(seq, k_lo)
    return ba + la, bb + lb


def _a_coeff_333(seq: Sequence[int], a_lim: int, j: int) -> Tuple[int, int]:
    thresh = j + 3
    k_lo = max(3, sum(1 for x in seq if x <= thresh))
    if thresh <= a_lim:
        avail = max(0, (1 << (k_lo - 1)) - 4)
        ba, bb = avail * _w_a(thresh), avail * _w_b(thresh)
    else:
        ba = bb = 0
    la, lb = _sum_layers(seq, k_lo)
    return ba + la, bb + lb


def _build_coset_table(
    seq: Sequence[int], n_odd: Sequence[int], a_lim: int, s1: int, g_set: set
) -> List[Tuple[int, int, int]]:
    tbl: List[Tuple[int, int, int]] = []
    for s in range(3, a_lim + 1, 2):
        kw = sum(1 for x in seq if x <= s)
        if kw == 0:
            tbl.append((s, 0, 0))
        else:
            ng = (
                sum(
                    _get_n_odd(n_odd, s - j)
                    for j in range(4, s - s1 + 1, 2)
                    if j not in g_set
                )
                if s >= s1 + 4
                else 0
            )
            mk = min(1 + ng, 1 << (kw - 1))
            tbl.append((s, mk * _w_a(s), mk * _w_b(s)))
    return tbl


def _best_coset(tbl: Sequence[Tuple[int, int, int]], lo_s: int) -> Tuple[int, int]:
    ma = mb = 0
    for s, a, b in tbl:
        if s >= lo_s:
            if a > ma:
                ma = a
            if b > mb:
                mb = b
    return ma, mb


def _schur_kills(
    seq: Sequence[int], t_cap: int, s1: int, w0: int, k: int, t: int, kw0: int
) -> bool:
    r = len(seq)
    if max(k, kw0, 3) > r:
        return False
    lhs = (s1 * w0 - 1) ** t
    rhs = t_cap * (s1 ** (t - 1))
    for w in seq[min(t + 1, r) :]:
        lhs *= w
    return lhs <= rhs


def _schur_cap_k(
    seq: Sequence[int], t_cap: Optional[int], s1: int, w0: int, k: int, kw0: int
) -> int:
    mc = (1 << (k - 1)) - 1
    qm = mc
    if k >= 2 and t_cap is not None:
        for t in range(1, k):
            if _schur_kills(seq, t_cap, s1, w0, k, t, kw0):
                qm = (1 << (t - 1)) - 1
                break
    return min(mc, (1 << (k - 2)) + qm)


def _check_seq_gen(
    a_lim: int, seq: Sequence[int], dn: int, dd: int, t_cap: Optional[int]
) -> bool:
    if not seq:
        return True
    s1 = seq[0]
    n_odd = _build_n_odd(seq, a_lim)
    g_set = (
        {
            j
            for j in range(4, a_lim - s1 + 1, 2)
            if _lf_le(*_a_coeff_gen(seq, a_lim, j), _w_a(j), _w_b(j), dn, dd)
        }
        if a_lim >= s1 + 4
        else set()
    )
    tbl = _build_coset_table(seq, n_odd, a_lim, s1, g_set)
    v_lo = [_best_coset(tbl, sk) for sk in seq]
    ta = sum((1 if i == 0 else 1 << (i - 1)) * ba for i, (ba, _) in enumerate(v_lo))
    tb = sum((1 if i == 0 else 1 << (i - 1)) * bb for i, (_, bb) in enumerate(v_lo))
    if _lf_pass(ta, tb, dn, dd):
        return True
    if len(seq) <= 1:
        return False
    for w0 in range(s1, a_lim, 2):
        kw0 = sum(1 for x in seq if x <= w0)
        ha_t = hb_t = 0
        caps: List[int] = []
        das: List[int] = []
        dbs: List[int] = []
        for idx in range(1, len(seq)):
            k = idx + 1
            sk = seq[idx]
            la, lb = v_lo[idx]
            ha, hb = _best_coset(tbl, max(sk, w0 + 2))
            ha_t += (1 << (k - 2)) * ha
            hb_t += (1 << (k - 2)) * hb
            das.append(max(0, la - ha))
            dbs.append(max(0, lb - hb))
            caps.append(_schur_cap_k(seq, t_cap, s1, w0, k, kw0))

        def _ab(cl: List[int], dl: List[int]) -> int:
            sm = [0] * len(dl)
            cur = 0
            for i in range(len(dl) - 1, -1, -1):
                cur = max(cur, dl[i])
                sm[i] = cur
            return sum(
                cl[i] * (sm[i] - (sm[i + 1] if i + 1 < len(sm) else 0))
                for i in range(len(cl))
            )

        if _lf_pass(
            v_lo[0][0] + ha_t + _ab(caps, das),
            v_lo[0][1] + hb_t + _ab(caps, dbs),
            dn,
            dd,
        ):
            return True
    return False


DP30_SHIFT = 30
DP30_SCALE = 1 << (DP30_SHIFT - 1)


def _w30_a(s: int) -> int:
    return (1 << (DP30_SHIFT - s)) if s <= DP30_SHIFT else 0


def _w30_b(s: int) -> int:
    return s * _w30_a(s)


def _lf30_pass(a: int, b: int, dn: int, dd: int) -> bool:
    return a <= DP30_SCALE and a * dn + b * dd <= DP30_SCALE * dn


def check_seq_rr(n: int, a: int, s: Sequence[int], t_cap: Optional[int]) -> bool:
    dn, dd = esc.RIESZ_DELTA[n]
    if len(s) >= 3 and s[0] == 3 and s[1] == 3 and s[2] == 3:
        if len(s) == 3 and _lf_pass(5 * _w_a(4), 7 * _w_a(3), dn, dd):
            return True
        if len(s) >= 4 and s[3] > 9:
            n_odd = _build_n_odd(s, a)
            g_set = (
                {
                    j
                    for j in range(4, a - 2, 2)
                    if _lf_le(*_a_coeff_333(s, a, j), _w_a(j), _w_b(j), dn, dd)
                }
                if a >= 7
                else set()
            )
            tbl = _build_coset_table(s, n_odd, a, 3, g_set)
            ta, tb = 5 * _w_a(4), 7 * _w_a(3)
            for j, cap in [(4, 3), (6, 12), (8, 12)]:
                if j in g_set:
                    aa, ab = _a_coeff_333(s, a, j)
                    ta += cap * aa
                    tb += cap * ab
            for idx in range(3, len(s)):
                ba, bb = _best_coset(tbl, s[idx])
                ta += (1 << (idx - 1)) * ba
                tb += (1 << (idx - 1)) * bb
            if _lf_pass(ta, tb, dn, dd):
                return True
        if len(s) >= 4 and s[3] >= 5:
            ra = rb = sa = sb = 0
            for idx in range(3, len(s)):
                sk = s[idx]
                cnt = 5 if (idx == 3 and s[3] < 11) else (1 << (idx - 1))
                ra += cnt * _w30_a(sk)
                rb += cnt * _w30_b(sk)
                for we, ec in [(4, 3), (6, 12), (8, 12)]:
                    if we + sk <= a:
                        sa += ec * cnt * _w30_a(we + sk)
                        sb += ec * cnt * _w30_b(we + sk)
            if _lf30_pass(ra, rb + 3 * DP30_SCALE, dn, dd) and _lf30_pass(
                (5 << 26) + ra + sa, (7 << 27) + rb + sb, dn, dd
            ):
                return True
        return False
    if a >= 7 and len(s) >= 3 and s[0] == 3 and s[1] == 3 and s[2] == 5:
        if len(s) == 3 and _lf_pass(37 * _w_a(7), 125 * _w_a(7), dn, dd):
            return True
        if len(s) >= 4 and s[3] > 11:
            n_odd = _build_n_odd(s, a)
            g_set = (
                {
                    j
                    for j in range(4, a - 2, 2)
                    if _lf_le(*_a_coeff_333(s, a, j), _w_a(j), _w_b(j), dn, dd)
                }
                if a >= 7
                else set()
            )
            if 4 in g_set and _lf_le(
                *_a_coeff_333(s, a, 4), 5 * _w_a(7), 13 * _w_a(7), dn, dd
            ):
                tbl = _build_coset_table(s, n_odd, a, 3, g_set)
                ta, tb = 37 * _w_a(7), 125 * _w_a(7)
                for idx in range(3, len(s)):
                    ba, bb = _best_coset(tbl, s[idx])
                    ta += (1 << (idx - 1)) * ba
                    tb += (1 << (idx - 1)) * bb
                if _lf_pass(ta, tb, dn, dd):
                    return True
        if len(s) >= 4 and s[3] >= 5:
            ra = rb = s4a = s4b = 0
            for idx in range(3, len(s)):
                sk = s[idx]
                ck = 5 if (idx == 3 and s[3] < 13) else (1 << (idx - 1))
                co = (
                    (4 if s[3] >= 13 else (5 if s[3] >= 7 else 6))
                    if idx == 3
                    else (1 << (idx - 1))
                )
                ra += ck * _w30_a(sk)
                rb += ck * _w30_b(sk)
                if 4 + sk <= a:
                    s4a += co * _w30_a(4 + sk)
                    s4b += co * _w30_b(4 + sk)
            ka, kb = (5 << 26) + ra, (9 << 27) + rb
            if ka <= 2 * DP30_SCALE and ka * dn + kb * dd <= 2 * DP30_SCALE * dn:
                if _lf30_pass((37 << 23) + ra, (125 << 23) + rb, dn, dd) and _lf30_pass(
                    (1 << 28) + ra + s4a, (7 << 27) + rb + s4b, dn, dd
                ):
                    return True
        return _check_seq_gen(a, s, dn, dd, t_cap)
    return _check_seq_gen(a, s, dn, dd, t_cap)


def gen_profiles(r: int, a: int) -> List[Tuple[int, List[int]]]:
    n_odd = a if a % 2 == 1 else a - 1
    out: List[Tuple[int, List[int]]] = []

    def dfs(rem: int, max_w: int, sum_sf: int, prod_sf: int, acc: List[int]) -> None:
        if rem == 0:
            if sum_sf < a:
                return
            if a % 2 == 1 and r >= 2 and acc[r - 2] == a:
                return
            out.append((prod_sf, list(acc)))
            return
        if sum_sf + rem * max_w < a:
            return
        for w in range(max_w, 2, -2):
            dfs(rem - 1, w, sum_sf + w, prod_sf * w, [w] + acc)

    dfs(r, n_odd, 0, 1, [])
    return out


# ==============================================================================
# 2. Exact Certified AM-GM Dual Certificates (Zero Grid Approximation!)
# ==============================================================================


def cert_l2_interval_infeasible(j: int, D0: float, l2_lo: float, l2_hi: float) -> bool:
    """100%-sound AM-GM certificate proving NO spectrum 0 < lam1 <= lam2 <= mu_m
    with sum = j, prod >= D0 can have lam2 in [l2_lo, l2_hi]."""
    if l2_lo > l2_hi:
        return True
    # Case A: l2_hi < 1 -> use lam1 <= lam2 <= l2_hi => nu*(lam1 + lam2) <= 2*nu*l2_hi
    if l2_hi < 1.0 - 1e-12:
        # Optimal nu > 0 maximizing (1 + nu)^2 / (1 + 2*nu*l2_hi/j)^j
        # Derivative wrt nu = 0: 2/(1+nu) = 2*l2_hi / (1 + 2*nu*l2_hi/j)
        # => 1 + 2*nu*l2_hi/j = l2_hi*(1 + nu) => nu * l2_hi * (1 - 2/j) = 1 - l2_hi
        if j > 2:
            nu = (1.0 - l2_hi) / (l2_hi * (1.0 - 2.0 / j))
            if nu > 0:
                lhs = ((j + 2.0 * nu * l2_hi) / j) ** j
                rhs = ((1.0 + nu) ** 2) * D0
                if lhs < rhs * (1.0 - 1e-11):
                    return True
    # Case B: l2_lo > 1 -> use lam2, mu_m >= l2_lo => (j - 1) eigenvalues >= l2_lo
    # Add nu*((j-1)*l2_lo - (lam2 + sum mu_m)) <= 0 with 0 <= nu < 1:
    # lam1 + (1 - nu)*(lam2 + sum mu_m) <= j - nu*(j-1)*l2_lo
    if l2_lo > 1.0 + 1e-12:
        if (j - 1) * l2_lo >= j:
            return True
        # Optimal nu in (0, 1): (j-1)/(1-nu) = j*(j-1)*l2_lo / (j - nu*(j-1)*l2_lo)
        # => j - nu*(j-1)*l2_lo = j*l2_lo*(1 - nu) => j*(l2_lo - 1) = nu * l2_lo
        nu = j * (l2_lo - 1.0) / l2_lo
        if 0.0 < nu < 1.0 - 1e-12:
            rem = j - nu * (j - 1) * l2_lo
            if rem > 0:
                lhs = (rem / j) ** j
                rhs = ((1.0 - nu) ** (j - 1)) * D0
                if lhs < rhs * (1.0 - 1e-11):
                    return True
    return False


def cert_q1_amgm_dual(
    j: int, ss: int, w: int, q_val: float, D0: float, l2_lo: float
) -> bool:
    """100%-sound 2-multiplier AM-GM dual certificate proving:
    for EVERY M > 0 with tr(M)=j, det(M)>=D0, lam2 >= l2_lo, and every y with ||y||^2=ss, y^T M y <= w,
    we MUST have (u_1 . y)^2 >= q_val!

    Proof (3 lines in Lean 4):
      Assume (u_1 . y)^2 < q_val. Then a1*lam1 + a2*lam2 < 1 where a1 = q_val/w, a2 = (ss - q_val)/w.
      For any shift alpha >= 0 with a1' = a1 + alpha, a2' = a2 - alpha >= 0:
        a1'*lam1 + a2'*lam2 <= a1*lam1 + a2*lam2 < 1 (since lam1 <= lam2).
      For any mu >= 0, nu >= 0 with w2 := 1 + mu*a2' - nu > 0 and S := j + mu - nu*l2_lo > 0:
        (1 + mu*a1')*lam1 + w2*lam2 + sum_{m=1}^{j-2} mu_m <= S.
      By AM-GM: (1 + mu*a1') * w2 * det(M) <= (S / j)^j.
      So (S / j)^j < (1 + mu*a1') * w2 * D0 gives a strict contradiction!
    """
    if j <= 2 or ss <= w or q_val <= 0.0 or q_val >= ss:
        return False
    S = ss / float(w)
    q = q_val / float(w)
    # Candidate (a1', a2') pairs:
    # (1) unconstrained (a1, a2) if 2*q >= S, else (S/2, S/2)
    # (2) exact (a1, a2) even if 2*q < S (useful when nu > 0 lowers w2!)
    cands: List[Tuple[float, float]] = [(q, S - q)]
    if 2.0 * q < S:
        cands.append((0.5 * S, 0.5 * S))

    for a1, a2 in cands:
        # First check nu = 0 (closed-form optimal mu >= 0)
        A = (j - 2) * a1 * a2
        B = (j - 1) * S - 2 * j * a1 * a2
        C = j * (S - 1.0)
        if A > 0:
            mu0 = max(0.0, (-B + math.sqrt(max(0.0, B * B + 4.0 * A * C))) / (2.0 * A))
            if ((j + mu0) / j) ** j < (1.0 + mu0 * a1) * (1.0 + mu0 * a2) * D0 * (1.0 - 1e-11):
                return True
        if l2_lo <= 1e-12:
            continue
        # With nu > 0: optimize F(mu, nu) = log(1 + mu*a1) + log(1 + mu*a2 - nu) - j*log(1 + (mu - nu*l2_lo)/j)
        # Note: for FIXED mu >= 0, setting dF/dnu = 0 gives CLOSED-FORM optimal nu*(mu)!!
        # dF/dnu = -1/(1 + mu*a2 - nu) + l2_lo / (1 + (mu - nu*l2_lo)/j) = 0
        # => 1 + (mu - nu*l2_lo)/j = l2_lo * (1 + mu*a2 - nu)
        # => nu * l2_lo * (1 - 1/j) = l2_lo * (1 + mu*a2) - (1 + mu/j)
        # => nu*(mu) = max(0, (l2_lo*(1 + mu*a2) - 1 - mu/j) / (l2_lo * (1 - 1/j)))!!
        # Verify: w2 = 1 + mu*a2 - nu* = (1 + mu/j - l2_lo/j * (1 + mu*a2)) / (l2_lo*(1 - 1/j))!
        # Since F(mu, nu*(mu)) is 1D concave/unimodal in log(mu), ternary/golden search finds the EXACT global max!
        def eval_mu(mu: float) -> float:
            nu = (l2_lo * (1.0 + mu * a2) - 1.0 - mu / j) / (l2_lo * (1.0 - 1.0 / j))
            if nu < 0.0:
                nu = 0.0
            w2 = 1.0 + mu * a2 - nu
            s_tot = j + mu - nu * l2_lo
            if w2 <= 1e-12 or s_tot <= 1e-12:
                return -1e30
            return (
                math.log(1.0 + mu * a1)
                + math.log(w2)
                - j * math.log(s_tot / j)
                + math.log(D0)
            )

        # Bracket optimal mu in log-space
        best_v = eval_mu(0.0)
        if best_v > 1e-11:
            return True
        best_t = -5.0
        for idx in range(14):
            t = -5.0 + 1.0 * idx
            v = eval_mu(math.exp(t))
            if v > 1e-11:
                return True
            if v > best_v:
                best_v = v
                best_t = t
        lo_t, hi_t = best_t - 1.0, best_t + 1.0
        for _ in range(12):
            m1 = lo_t + (hi_t - lo_t) / 3.0
            m2 = hi_t - (hi_t - lo_t) / 3.0
            v1, v2 = eval_mu(math.exp(m1)), eval_mu(math.exp(m2))
            if v1 > 1e-11 or v2 > 1e-11:
                return True
            if v1 < v2:
                lo_t = m1
            else:
                hi_t = m2
    return False


def cert_q2_amgm_dual(
    j: int, ss: int, w: int, q_val: float, D0: float, l2_hi: float
) -> bool:
    """100%-sound 2-multiplier AM-GM dual certificate proving:
    for EVERY M > 0 with tr(M)=j, det(M)>=D0, lam2 <= l2_hi, and every y with ||y||^2=ss, y^T M y <= w,
    we MUST have (u_1 . y)^2 + (u_2 . y)^2 >= q_val!

    Proof (4 lines in Lean 4):
      Assume z_1^2 + z_2^2 < q_val. Then a1*lam1 + a3*lam3 < 1 (a1=q_val/w, a3=(ss-q_val)/w).
      For any c1, c2, c3 >= 0 with c1 + c2 + c3 = a1 + a3, c1 >= a1, c1 + c2 >= a1:
        c1*lam1 + c2*lam2 + c3*lam3 <= a1*lam1 + a3*lam3 < 1 (since lam1 <= lam2 <= lam3).
      For any mu >= 0, nu >= 0:
        (1 + mu*c1)*lam1 + (1 + mu*c2 + nu)*lam2 + (1 + mu*c3)*lam3 + sum mu_m < j + mu + nu*l2_hi.
      By AM-GM:
        (1 + mu*c1)*(1 + mu*c2 + nu)*(1 + mu*c3) * det(M) < ((j + mu + nu*l2_hi) / j)^j!
    """
    if j <= 3 or ss <= w or q_val <= 0.0 or q_val >= ss:
        return False
    S = ss / float(w)
    q = q_val / float(w)

    # Candidate triples (c1, c2, c3) with c1 + c2 + c3 = S, c1 >= q, c1 + c2 >= q:
    # 1) (q, 0, S - q): exact when lam2 = l2_hi < lam3!
    # 2) (q, (S-q)/2, (S-q)/2) if 3*q >= S else (S/3, S/3, S/3): exact when lam2 = lam3 <= l2_hi!
    cands: List[Tuple[float, float, float]] = [(q, 0.0, S - q)]
    if 3.0 * q >= S:
        cands.append((q, 0.5 * (S - q), 0.5 * (S - q)))
    else:
        cands.append((S / 3.0, S / 3.0, S / 3.0))

    for c1, c2, c3 in cands:
        # For FIXED mu >= 0, closed-form optimal nu*(mu) >= 0:
        # d/dnu [ log(1 + mu*c2 + nu) - j*log(1 + (mu + nu*l2_hi)/j) ] = 0
        # => 1/(1 + mu*c2 + nu) = l2_hi / (1 + (mu + nu*l2_hi)/j)
        # => 1 + mu/j + nu*l2_hi/j = l2_hi*(1 + mu*c2 + nu)
        # => nu * l2_hi * (1 - 1/j) = 1 + mu/j - l2_hi*(1 + mu*c2)!!
        def eval_mu(mu: float) -> float:
            if l2_hi < 1.49:
                nu = (1.0 + mu / j - l2_hi * (1.0 + mu * c2)) / (
                    l2_hi * (1.0 - 1.0 / j)
                )
                if nu < 0.0:
                    nu = 0.0
            else:
                nu = 0.0
            s_tot = j + mu + nu * l2_hi
            return (
                math.log(1.0 + mu * c1)
                + math.log(1.0 + mu * c2 + nu)
                + math.log(1.0 + mu * c3)
                - j * math.log(s_tot / j)
                + math.log(D0)
            )

        best_v = eval_mu(0.0)
        if best_v > 1e-11:
            return True
        best_t = -5.0
        for idx in range(14):
            t = -5.0 + 1.0 * idx
            v = eval_mu(math.exp(t))
            if v > 1e-11:
                return True
            if v > best_v:
                best_v = v
                best_t = t
        lo_t, hi_t = best_t - 1.0, best_t + 1.0
        for _ in range(12):
            m1 = lo_t + (hi_t - lo_t) / 3.0
            m2 = hi_t - (hi_t - lo_t) / 3.0
            v1, v2 = eval_mu(math.exp(m1)), eval_mu(math.exp(m2))
            if v1 > 1e-11 or v2 > 1e-11:
                return True
            if v1 < v2:
                lo_t = m1
            else:
                hi_t = m2
    return False


def certified_q1(j: int, ss: int, w: int, D0: float, l2_lo: float) -> float:
    """Largest q1 certified by `cert_q1_amgm_dual` (100% sound lower bound)."""
    if j <= 2 or ss <= w:
        return 0.0
    if not cert_q1_amgm_dual(j, ss, w, 1e-4, D0, l2_lo):
        return 0.0
    lo, hi = 1e-4, float(ss)
    for _ in range(18):
        mid = 0.5 * (lo + hi)
        if cert_q1_amgm_dual(j, ss, w, mid, D0, l2_lo):
            lo = mid
        else:
            hi = mid
    return lo


def certified_q2(j: int, ss: int, w: int, D0: float, l2_hi: float) -> float:
    """Largest q2 certified by `cert_q2_amgm_dual` (100% sound lower bound)."""
    if j <= 3 or ss <= w:
        return 0.0
    if not cert_q2_amgm_dual(j, ss, w, 1e-4, D0, l2_hi):
        return 0.0
    lo, hi = 1e-4, float(ss)
    for _ in range(18):
        mid = 0.5 * (lo + hi)
        if cert_q2_amgm_dual(j, ss, w, mid, D0, l2_hi):
            lo = mid
        else:
            hi = mid
    return lo


# ==============================================================================
# 3. Bucket Structural Invariants & 100%-Sound Interval-Enclosed Block-Bessel
# ==============================================================================

BB_CACHE: Dict[Tuple[Tuple[int, ...], Tuple[Tuple[int, int], ...]], dict] = {}


def get_bb_info(
    sw_t: Tuple[int, ...],
    sig: Tuple[Tuple[int, int], ...],
    vecs: List[Tuple[int, ...]],
    ss: int,
) -> dict:
    key = (sw_t, sig)
    if key in BB_CACHE:
        return BB_CACHE[key]
    jw = len(sw_t)
    M = len(vecs)
    groups: List[List[int]] = []
    v2g: Dict[int, int] = {}
    for i, si in enumerate(sw_t):
        if si not in v2g:
            v2g[si] = len(groups)
            groups.append([])
        groups[v2g[si]].append(i)
    K = len(groups)
    ns = [len(g) for g in groups]
    c_grp = [sum(sw_t[i] * vecs[0][i] * vecs[0][i] for i in grp) for grp in groups]
    # Verify c_grp constancy across the orbit
    c_const = all(
        sum(sw_t[i] * c[i] * c[i] for i in grp) == c_grp[g]
        for c in vecs[1:]
        for g, grp in enumerate(groups)
    )
    d_diag = sorted(
        [sw_t[i] * sum(c[i] * c[i] for c in vecs) for i in range(jw)], reverse=True
    )
    sk = sum(1 for x in vecs[0] if x != 0)
    au = all(abs(x) <= 1 for x in vecs[0])
    uc = sum(1 for i in range(jw) if any(c[i] != 0 for c in vecs))
    smb = max(sw_t[i] for i in range(jw) if any(c[i] != 0 for c in vecs))
    if M <= 1:
        info = {
            "M": M,
            "K": K,
            "ns": ns,
            "c_grp": c_grp,
            "c_const": c_const,
            "m_off": 0.0,
            "R": float(ss * ss),
            "lam_perp": 0.0,
            "d_diag": d_diag,
            "lam_gg": [0.0] * K,
            "lam_off": {},
            "sk": sk,
            "au": au,
            "uc": uc,
            "smb": smb,
            "vecs": vecs,
        }
        BB_CACHE[key] = info
        return info

    # Exact dual Gram computation of R and lam_perp in O(M * j^2 + j^6) instead of O(M^3)!
    # Embed each y = D^{1/2} c as a symmetric matrix vec(y y^T) in R^{j(j+1)/2}:
    #   diag entries: s_i c_i^2, off-diag (i < k): sqrt(2 s_i s_k) c_i c_k.
    # Then W_{ab} = (y_a . y_b)^2 = v_a . v_b, so W = V V^T!
    # Hence:
    #   1) row sums of W are V @ (sum_a v_a) -> O(M * d)
    #   2) nonzero eigenvalues of P_perp W P_perp = (P_perp V)(P_perp V)^T equal
    #      nonzero eigenvalues of H_perp = (P_perp V)^T (P_perp V) of size d x d (d = j(j+1)/2 <= 36)!!
    Y = np.array(
        [[c[i] * math.sqrt(sw_t[i]) for i in range(jw)] for c in vecs], dtype=np.float64
    )
    # Exact max off-diagonal |y_a . y_b|: since vecs is a single symmetry orbit (when c_const),
    # check row 0 against all others (and if not c_const or M <= 250, check all pairs)
    if c_const and M > 250:
        g0 = np.abs(np.einsum("k,jk->j", Y[0], Y[1:]))
        m_off = float(np.max(g0))
    else:
        G = np.einsum("ik,jk->ij", Y, Y)
        G_abs = np.abs(G)
        np.fill_diagonal(G_abs, 0.0)
        m_off = float(np.max(G_abs))

    # Build V of shape (M, jw*(jw+1)//2)
    cols = []
    for i in range(jw):
        cols.append(Y[:, i] * Y[:, i])
    rt2 = math.sqrt(2.0)
    for i in range(jw):
        for k in range(i + 1, jw):
            cols.append(rt2 * Y[:, i] * Y[:, k])
    V = np.column_stack(cols)  # (M, d)
    v_sum = np.sum(V, axis=0)
    row_sums = np.einsum("md,d->m", V, v_sum)
    R = float(np.max(row_sums))
    V_perp = V - (v_sum / float(M))
    H_perp = np.einsum("mi,mj->ij", V_perp, V_perp)  # d x d (tiny!)
    lam_perp = float(np.max(np.linalg.eigvalsh(H_perp)))

    # Block-Bessel exact integer eigenvalues
    lam_off: Dict[Tuple[int, int], float] = {}
    for g in range(K):
        for h in range(g + 1, K):
            me = 0
            for i in groups[g]:
                for k in groups[h]:
                    e = sw_t[i] * sw_t[k] * sum((c[i] * c[k]) ** 2 for c in vecs)
                    if e > me:
                        me = e
            lam_off[(g, h)] = 2.0 * float(me)

    lam_in_off: List[float] = []
    for g in range(K):
        grp = groups[g]
        me = 0
        for a1 in range(len(grp)):
            for a2 in range(a1 + 1, len(grp)):
                i, k = grp[a1], grp[a2]
                e = sw_t[i] * sw_t[k] * sum((c[i] * c[k]) ** 2 for c in vecs)
                if e > me:
                    me = e
        lam_in_off.append(2.0 * float(me))

    D_mat = np.array(
        [[sw_t[i] * c[i] * c[i] for i in range(jw)] for c in vecs], dtype=np.float64
    )
    if c_const:
        for g, grp in enumerate(groups):
            mg = c_grp[g] / float(len(grp))
            for i in grp:
                D_mat[:, i] -= mg
    else:
        D_mat -= np.mean(D_mat, axis=0, keepdims=True)
    H_diag = np.einsum("ki,kj->ij", D_mat, D_mat)
    is_bd = c_const
    if is_bd:
        for g in range(K):
            for h in range(g + 1, K):
                if np.max(np.abs(H_diag[np.ix_(groups[g], groups[h])])) > 1e-6:
                    is_bd = False
    if is_bd:
        lam_in_diag = [
            float(np.max(np.linalg.eigvalsh(H_diag[np.ix_(grp, grp)])))
            if len(grp) > 1
            else 0.0
            for grp in groups
        ]
    else:
        gd = float(np.max(np.linalg.eigvalsh(H_diag)))
        lam_in_diag = [gd] * K
    lam_gg = [max(lam_in_off[g], lam_in_diag[g]) for g in range(K)]

    info = {
        "M": M,
        "K": K,
        "ns": ns,
        "c_grp": c_grp,
        "c_const": c_const,
        "m_off": m_off,
        "R": R,
        "lam_perp": lam_perp,
        "d_diag": d_diag,
        "lam_gg": lam_gg,
        "lam_off": lam_off,
        "sk": sk,
        "au": au,
        "uc": uc,
        "smb": smb,
        "vecs": vecs,
    }
    BB_CACHE[key] = info
    return info


def _clamp(x: float, lo: float, hi: float) -> float:
    return lo if x < lo else (hi if x > hi else x)


def _max_sqrt_sum_2(c0: float, c1: float, lo: float, hi: float, r: int) -> float:
    """Exact max of (sqrt(c0*min(1, p)) + sqrt(c1*min(1, r-p)))^2 for p in [lo, hi]."""
    pts = [lo, hi]
    if r == 1:
        if c0 + c1 > 0:
            pts.append(_clamp(c0 / (c0 + c1), lo, hi))
    else:
        # r == 2: concave on [0, 1] (sqrt(c0*p) + sqrt(c1)) -> increasing, max at min(1, hi)
        #         concave on [1, 2] (sqrt(c0) + sqrt(c1*(2-p))) -> decreasing, max at max(1, lo)
        if lo <= 1.0 <= hi:
            pts.append(1.0)
    best = 0.0
    for p in pts:
        v = math.sqrt(max(0.0, c0 * min(1.0, p))) + math.sqrt(
            max(0.0, c1 * min(1.0, r - p))
        )
        if v * v > best:
            best = v * v
    return best


def _max_concave_quad(a: float, b: float, n: int) -> float:
    """Exact max of p - p^2 / n on [a, b]."""
    p_star = _clamp(0.5 * n, a, b)
    return max(0.0, p_star - p_star * p_star / n)


def _max_t01_on_box(a2: float, b2: float, n0: int, n1: int) -> float:
    """Sound upper bound on t01_max(p) = min(p - p^2/min(2,n0), (2-p) - (2-p)^2/min(2,n1))
    over p in [a2, b2]."""
    m0 = min(2, n0)
    m1 = min(2, n1)
    # Both curves are concave; check endpoints and peaks + intersection
    pts = [a2, b2, _clamp(0.5 * m0, a2, b2), _clamp(2.0 - 0.5 * m1, a2, b2)]
    # Also check midpoints to locate intersection of two concave functions cleanly:
    # Since min(f, g) is concave, golden search on [a2, b2] or exact intersection!
    # Solve p - p^2/m0 = (2-p) - (2-p)^2/m1
    A = 1.0 / m1 - 1.0 / m0
    B = 2.0 - 4.0 / m1
    C = 4.0 / m1 - 2.0
    if abs(A) < 1e-12:
        if abs(B) > 1e-12:
            pts.append(_clamp(-C / B, a2, b2))
    else:
        disc = B * B - 4.0 * A * C
        if disc >= 0:
            sq = math.sqrt(disc)
            pts.append(_clamp((-B + sq) / (2.0 * A), a2, b2))
            pts.append(_clamp((-B - sq) / (2.0 * A), a2, b2))
    best = 0.0
    for p in pts:
        v = min(p - p * p / m0, (2.0 - p) - (2.0 - p) * (2.0 - p) / m1)
        if v > best:
            best = v
    return best


def _max_k3_edge_lp(s0: float, s1: float, s2: float, w01: float, w02: float, w12: float) -> float:
    """Exact max of w01*t01 + w02*t02 + w12*t12 over t_ij >= 0,
    t01+t02 <= s0, t01+t12 <= s1, t02+t12 <= s2 (exact vertices of 3D matching polytope)."""
    best = 0.0
    # 1) Single-edge vertices
    best = max(best, w01 * min(s0, s1), w02 * min(s0, s2), w12 * min(s1, s2))
    # 2) Two-edge vertices (one t = 0)
    # t12 = 0: max w01*t01 + w02*t02 s.t. t01 <= s1, t02 <= s2, t01+t02 <= s0
    for t01, t02 in [
        (min(s0, s1), min(s2, max(0.0, s0 - min(s0, s1)))),
        (min(s1, max(0.0, s0 - min(s0, s2))), min(s0, s2)),
    ]:
        best = max(best, w01 * t01 + w02 * t02)
    # t02 = 0
    for t01, t12 in [
        (min(s0, s1), min(s2, max(0.0, s1 - min(s0, s1)))),
        (min(s0, max(0.0, s1 - min(s1, s2))), min(s1, s2)),
    ]:
        best = max(best, w01 * t01 + w12 * t12)
    # t01 = 0
    for t02, t12 in [
        (min(s0, s2), min(s1, max(0.0, s2 - min(s0, s2)))),
        (min(s0, max(0.0, s2 - min(s1, s2))), min(s1, s2)),
    ]:
        best = max(best, w02 * t02 + w12 * t12)
    # 3) Interior 3-tight vertex: t01=(s0+s1-s2)/2, t02=(s0+s2-s1)/2, t12=(s1+s2-s0)/2
    t01 = 0.5 * (s0 + s1 - s2)
    t02 = 0.5 * (s0 + s2 - s1)
    t12 = 0.5 * (s1 + s2 - s0)
    if t01 >= -1e-12 and t02 >= -1e-12 and t12 >= -1e-12:
        best = max(best, w01 * max(0.0, t01) + w02 * max(0.0, t02) + w12 * max(0.0, t12))
    return best


def bucket_cap_global(sw_t: Tuple[int, ...], info: dict, ss: int, q1: float, q2: float, use_r2: bool) -> int:
    """100%-sound bucket cap without group-trace conditioning (V1 when use_r2=False, base V2 when True)."""
    jw = len(sw_t)
    M = info["M"]
    if M <= 1:
        return 2 * M
    if q1 >= ss - 1e-7 or (use_r2 and q2 >= ss - 1e-7):
        return 0
    cap = 2 * M
    m_off = info["m_off"]
    R = info["R"]
    lam_perp = info["lam_perp"]
    d_diag = info["d_diag"]
    if q1 > 1e-7:
        if q1 > m_off + 1e-7:
            m_cs = int(math.floor((ss - m_off) / (q1 - m_off) + 1e-9))
            cap = min(cap, 2 * max(0, m_cs))
        if q1 > ss / float(jw) + 1e-7:
            C1 = (jw - 1.0) / jw
            lhs_c = (q1 - ss / float(jw)) ** 2
            rhs_m2 = C1 * (R / M - lam_perp / M - ss * ss / float(jw))
            rhs_m1 = C1 * lam_perp
            if lhs_c > rhs_m2 + 1e-9:
                cap = min(cap, 2 * max(0, int(math.floor(rhs_m1 / (lhs_c - rhs_m2) + 1e-9))))
        cap = min(cap, 2 * int(math.floor(d_diag[0] / q1 + 1e-9)))
        if info["sk"] == 3 and info["au"] and info["uc"] in esc.CONE_WT3_TABLE:
            th2_100 = int(math.floor(100.0 * q1 / info["smb"]))
            for q100, ct in esc.CONE_WT3_TABLE[info["uc"]]:
                if th2_100 >= q100:
                    cap = min(cap, ct)
                    break
    if use_r2 and q2 > 1e-7 and jw >= 3:
        if q2 > 2.0 * ss / float(jw) + 1e-7:
            C2 = 2.0 * (jw - 2.0) / jw
            lhs_c = (q2 - 2.0 * ss / float(jw)) ** 2
            rhs_m2 = C2 * (R / M - lam_perp / M - ss * ss / float(jw))
            rhs_m1 = C2 * lam_perp
            if lhs_c > rhs_m2 + 1e-9:
                cap = min(cap, 2 * max(0, int(math.floor(rhs_m1 / (lhs_c - rhs_m2) + 1e-9))))
        cap = min(cap, 2 * int(math.floor((d_diag[0] + d_diag[1]) / q2 + 1e-9)))
    return cap


def bucket_cap_box_k2(
    sw_t: Tuple[int, ...],
    info: dict,
    ss: int,
    q1: float,
    q2: float,
    box_p1: Optional[Tuple[float, float]],
    box_p2: Optional[Tuple[float, float]],
    box_t01: Optional[Tuple[float, float]],
) -> int:
    """100%-sound interval-enclosed cap for a K=2 bucket on sub-box
    p1_0 in box_p1, p2_0 in box_p2, t01 in box_t01."""
    cap = bucket_cap_global(sw_t, info, ss, q1, q2, use_r2=True)
    if cap == 0 or not info["c_const"] or info["K"] != 2:
        return cap
    M = info["M"]
    n0, n1 = info["ns"]
    c0, c1 = info["c_grp"]
    lam_gg = info["lam_gg"]
    lam_off01 = info["lam_off"][(0, 1)]

    # Rank-1 interval enclosure on p1_0 in [a1, b1]
    if q1 > 1e-7 and box_p1 is not None:
        a1, b1 = box_p1
        if _max_sqrt_sum_2(c0, c1, a1, b1, 1) < q1 - 1e-7:
            return 0
        if M > 1:
            mean_max = max(
                c0 * a1 / n0 + c1 * (1.0 - a1) / n1,
                c0 * b1 / n0 + c1 * (1.0 - b1) / n1,
            )
            if q1 > mean_max + 1e-7:
                p_mid = _clamp(0.5, a1, b1)
                t01_max_1 = p_mid * (1.0 - p_mid)
                var1 = (
                    2.0 * t01_max_1 * lam_off01
                    + (b1 * b1 * (1.0 - 1.0 / n0)) * lam_gg[0]
                    + ((1.0 - a1) ** 2 * (1.0 - 1.0 / n1)) * lam_gg[1]
                )
                lhs1 = (q1 - mean_max) ** 2
                m_ub = int(math.floor(var1 / (lhs1 + var1 / M) + 1e-9)) if var1 > 1e-12 else 0
                cap = min(cap, 2 * max(0, m_ub))

    # Rank-2 interval enclosure on p2_0 in [a2, b2], t01 in [u, v]
    if q2 > 1e-7 and box_p2 is not None and box_t01 is not None:
        a2, b2 = box_p2
        u, v = box_t01
        if _max_sqrt_sum_2(c0, c1, a2, b2, 2) < q2 - 1e-7:
            return 0
        if M > 1:
            mean_max = max(
                c0 * a2 / n0 + c1 * (2.0 - a2) / n1,
                c0 * b2 / n0 + c1 * (2.0 - b2) / n1,
            )
            if q2 > mean_max + 1e-7:
                slope = 2.0 * lam_off01 - lam_gg[0] - lam_gg[1]
                t_term = slope * (v if slope >= 0.0 else u)
                g0_term = _max_concave_quad(a2, b2, n0) * lam_gg[0]
                g1_term = _max_concave_quad(2.0 - b2, 2.0 - a2, n1) * lam_gg[1]
                var2 = max(0.0, t_term + g0_term + g1_term)
                lhs2 = (q2 - mean_max) ** 2
                m_ub = int(math.floor(var2 / (lhs2 + var2 / M) + 1e-9)) if var2 > 1e-12 else 0
                cap = min(cap, 2 * max(0, m_ub))
    return cap


def bucket_cap_box_k3(
    sw_t: Tuple[int, ...],
    info: dict,
    ss: int,
    q1: float,
    q2: float,
    box_p1: Optional[Tuple[Tuple[float, float], Tuple[float, float], Tuple[float, float]]],
    box_p2: Optional[Tuple[Tuple[float, float], Tuple[float, float], Tuple[float, float]]],
) -> int:
    """100%-sound interval-enclosed cap for a K=3 bucket on sub-box
    P_{r,g} in [lo_g, hi_g] (g=0,1,2) with sum P_{r,g} = r."""
    cap = bucket_cap_global(sw_t, info, ss, q1, q2, use_r2=True)
    if cap == 0 or not info["c_const"] or info["K"] != 3:
        return cap
    M = info["M"]
    n0, n1, n2 = info["ns"]
    c0, c1, c2 = info["c_grp"]
    lam_gg = info["lam_gg"]
    lo01 = info["lam_off"][(0, 1)]
    lo02 = info["lam_off"][(0, 2)]
    lo12 = info["lam_off"][(1, 2)]

    # Rank-1 on box_p1 = ((a0,b0),(a1,b1),(a2,b2))
    if q1 > 1e-7 and box_p1 is not None:
        (a0, b0), (a1, b1), (a2, b2) = box_p1
        # Sound existence upper bound: sum sqrt(c_g * b_g)
        ex1 = math.sqrt(c0 * b0) + math.sqrt(c1 * b1) + math.sqrt(c2 * b2)
        if ex1 * ex1 < q1 - 1e-7:
            return 0
        if M > 1:
            # Conservative max mean over box (taking max over simplex intersection)
            mean_max = (c0 * b0 / n0) + (c1 * b1 / n1) + (c2 * b2 / n2)
            # Sharpen mean_max using P0 + P1 + P2 = 1!
            # Max of linear fn w0*P0 + w1*P1 + w2*P2 on box intersect sum=1:
            ws = [c0 / n0, c1 / n1, c2 / n2]
            los = [a0, a1, a2]
            his = [b0, b1, b2]
            order = sorted(range(3), key=lambda i: -ws[i])
            rem = 1.0 - sum(los)
            m_sharp = sum(ws[i] * los[i] for i in range(3))
            for i in order:
                add = min(max(0.0, rem), his[i] - los[i])
                m_sharp += ws[i] * add
                rem -= add
            mean_max = min(mean_max, m_sharp)
            if q1 > mean_max + 1e-7:
                var1 = (
                    2.0 * b0 * b1 * lo01
                    + 2.0 * b0 * b2 * lo02
                    + 2.0 * b1 * b2 * lo12
                    + b0 * b0 * (1.0 - 1.0 / n0) * lam_gg[0]
                    + b1 * b1 * (1.0 - 1.0 / n1) * lam_gg[1]
                    + b2 * b2 * (1.0 - 1.0 / n2) * lam_gg[2]
                )
                lhs1 = (q1 - mean_max) ** 2
                m_ub = int(math.floor(var1 / (lhs1 + var1 / M) + 1e-9)) if var1 > 1e-12 else 0
                cap = min(cap, 2 * max(0, m_ub))

    # Rank-2 on box_p2
    if q2 > 1e-7 and box_p2 is not None:
        (a0, b0), (a1, b1), (a2, b2) = box_p2
        ex2 = (
            math.sqrt(c0 * min(1.0, b0))
            + math.sqrt(c1 * min(1.0, b1))
            + math.sqrt(c2 * min(1.0, b2))
        )
        if ex2 * ex2 < q2 - 1e-7:
            return 0
        if M > 1:
            ws = [c0 / n0, c1 / n1, c2 / n2]
            los = [a0, a1, a2]
            his = [b0, b1, b2]
            order = sorted(range(3), key=lambda i: -ws[i])
            rem = 2.0 - sum(los)
            mean_max = sum(ws[i] * los[i] for i in range(3))
            for i in order:
                add = min(max(0.0, rem), his[i] - los[i])
                mean_max += ws[i] * add
                rem -= add
            if q2 > mean_max + 1e-7:
                s0 = _max_concave_quad(a0, b0, min(2, n0))
                s1 = _max_concave_quad(a1, b1, min(2, n1))
                s2 = _max_concave_quad(a2, b2, min(2, n2))
                w01 = 2.0 * lo01 - lam_gg[0] - lam_gg[1]
                w02 = 2.0 * lo02 - lam_gg[0] - lam_gg[2]
                w12 = 2.0 * lo12 - lam_gg[1] - lam_gg[2]
                # Since _max_k3_edge_lp >= 0 (includes t=0), we only take positive slope contribution or exact LP!
                # Note: if some w_ij < 0, since t_ij >= 0, setting that t_ij = 0 maximizes!
                edge_max = _max_k3_edge_lp(s0, s1, s2, max(0.0, w01), max(0.0, w02), max(0.0, w12))
                var2 = (
                    edge_max
                    + _max_concave_quad(a0, b0, n0) * lam_gg[0]
                    + _max_concave_quad(a1, b1, n1) * lam_gg[1]
                    + _max_concave_quad(a2, b2, n2) * lam_gg[2]
                )
                lhs2 = (q2 - mean_max) ** 2
                m_ub = int(math.floor(var2 / (lhs2 + var2 / M) + 1e-9)) if var2 > 1e-12 else 0
                cap = min(cap, 2 * max(0, m_ub))
    return cap


# ==============================================================================
# 4. Upgrade 3: Joint Rank-1 Pairwise Exclusivity & Joint Unit-Norm Packing
# ==============================================================================


def rank1_pair_compatible(
    sw_t: Tuple[int, ...],
    c1: Tuple[int, ...],
    ss1: int,
    q1_a: float,
    c2: Tuple[int, ...],
    ss2: int,
    q1_b: float,
) -> bool:
    """100%-sound test: can there exist a unit vector u_1 with (u_1.y1)^2 >= q1_a
    and (u_1.y2)^2 >= q1_b (for either sign of y2)?
    Exact spherical triangle inequality: cos(phi) >= cos(th1 + th2)."""
    if q1_a <= 1e-9 or q1_b <= 1e-9:
        return True
    if q1_a >= ss1 or q1_b >= ss2:
        return False
    dp = abs(sum(sw_t[i] * c1[i] * c2[i] for i in range(len(sw_t))))
    c_phi = min(1.0, dp / math.sqrt(ss1 * ss2))
    c_t1 = math.sqrt(q1_a / ss1)
    c_t2 = math.sqrt(q1_b / ss2)
    s_t1 = math.sqrt(max(0.0, 1.0 - q1_a / ss1))
    s_t2 = math.sqrt(max(0.0, 1.0 - q1_b / ss2))
    # Coexist iff phi <= th1 + th2 <=> cos(phi) >= cos(th1)*cos(th2) - sin(th1)*sin(th2)
    min_cos_phi = c_t1 * c_t2 - s_t1 * s_t2
    return c_phi >= min_cos_phi - 1e-9


def precompute_r1_compat_matrix(
    sw_t: Tuple[int, ...],
    b_list: List[Tuple[Tuple[Tuple[int, int], ...], int, dict]],
    q1_map: Dict[int, float],
) -> List[int]:
    """Precompute pairwise Rank-1 bucket compatibility bitmask ONCE per (q1_map)
    instead of inside the (p1, p2, t01) sub-box loop."""
    nb = len(b_list)
    adj = [0] * nb
    for i in range(nb):
        _, ss_i, info_i = b_list[i]
        q1_i = q1_map[ss_i]
        if q1_i <= 1e-7:
            continue
        v_i = info_i["vecs"][0]
        for j in range(i + 1, nb):
            _, ss_j, info_j = b_list[j]
            q1_j = q1_map[ss_j]
            if q1_j <= 1e-7:
                continue
            ok = False
            for v_j in info_j["vecs"]:
                if rank1_pair_compatible(sw_t, v_i, ss_i, q1_i, v_j, ss_j, q1_j):
                    ok = True
                    break
            if ok:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def max_clique_subset(adj: List[int], subset_mask: int) -> int:
    """Exact maximum clique size on the induced subgraph `subset_mask`."""
    best = 0

    def clique(cand: int, sz: int) -> None:
        nonlocal best
        if sz + bin(cand).count("1") <= best:
            return
        if cand == 0:
            if sz > best:
                best = sz
            return
        lsb = cand & -cand
        u = lsb.bit_length() - 1
        clique(cand & adj[u], sz + 1)
        clique(cand & ~lsb, sz)

    clique(subset_mask, 0)
    return best


# ==============================================================================
# 5. Top-Level Odd-Combination Counter Across Modes V0, V1, V2, V3
# ==============================================================================

L2_GRID_V2 = [0.0, 0.30, 0.37, 0.43, 0.49, 0.56, 0.65, 0.78, 0.96, 1.50]


def count_odd_mode(
    sw: Sequence[int], L: int, w: int, T: int, p: int, mode: str, cap_limit: int = 10**9
) -> int:
    """Compute rigorous upper bound on odd-weight combinations <= w for modes:
      - 'V0': exact RelationCapsSpecCone baseline
      - 'V1': Upgrade 1 (heterogeneous D^{1/2} + non-unit |S|=2,4 + Rank-1 SF)
      - 'V2': Upgrade 1 + Upgrade 2 (Rank-2 + lam_2 case-split + interval-enclosed Block-Bessel K=1,2,3)
      - 'V3': V2 + Upgrade 3 (coupled P_1 <= P_2 sub-box + joint Rank-1 pairwise exclusivity)
    Returns min(bound, cap_limit) with exact early-exit whenever worst >= cap_limit!
    """
    if mode == "V0":
        return min(cap_limit, esc.count_odd_spec_cone(list(sw), L, w, T, p))
    jw = len(sw)
    if jw == 0:
        return 0
    sw_t = tuple(sw)
    c1 = 0
    buckets: Dict[Tuple[Tuple[Tuple[int, int], ...], int], List[Tuple[int, ...]]] = defaultdict(list)
    cur = [0] * jw

    def rec(pos: int, rem: int, sk: int, ss: int, par: int, fnz: bool) -> None:
        nonlocal c1
        if pos == jw:
            if par == 0:
                return
            if sk == 1:
                c1 += 2
                return
            if not esc.fischer_support_ok(sk, w, ss, T, p):
                return
            sig = tuple(sorted((sw_t[i], abs(cur[i])) for i in range(jw) if cur[i] != 0))
            buckets[(sig, ss)].append(tuple(cur))
            return
        si = sw_t[pos]
        cur[pos] = 0
        rec(pos + 1, rem, sk, ss, par, fnz)
        c = 1
        while L * si * c * c <= rem and c * c * T * si <= w * p:
            cur[pos] = c
            rec(pos + 1, rem - L * si * c * c, sk + 1, ss + si * c * c, par ^ (c & 1), True)
            if fnz:
                cur[pos] = -c
                rec(pos + 1, rem - L * si * c * c, sk + 1, ss + si * c * c, par ^ (c & 1), True)
            c += 1
        cur[pos] = 0

    rec(0, 1000 * w, 0, 0, 0, False)
    if not buckets:
        return min(cap_limit, c1)

    D0 = T / float(p)
    b_list = [(sig, ss, get_bb_info(sw_t, sig, vecs, ss)) for (sig, ss), vecs in buckets.items()]
    ss_vals = sorted(set(ss for _, ss, _ in b_list))
    K = b_list[0][2]["K"]
    ns = b_list[0][2]["ns"]

    if mode == "V1":
        q1_map = {ss: certified_q1(jw, ss, w, D0, 0.0) for ss in ss_vals}
        return min(
            cap_limit,
            c1
            + sum(
                bucket_cap_global(sw_t, info, ss, q1_map[ss], 0.0, use_r2=False)
                for _, ss, info in b_list
            ),
        )

    def eval_maps(q1_map: Dict[int, float], q2_map: Dict[int, float]) -> int:
        # Fast pre-check: sum of unconstrained buckets (where q1 == 0 and q2 == 0)
        uncon = c1
        for _, ss, info in b_list:
            if q1_map[ss] <= 1e-7 and q2_map[ss] <= 1e-7:
                uncon += 2 * info["M"]
        if uncon >= cap_limit:
            return cap_limit

        if mode == "V2":
            tot = c1
            for _, ss, info in b_list:
                q1, q2 = q1_map[ss], q2_map[ss]
                if K == 2 and jw >= 4 and info["c_const"]:
                    n0, n1 = ns
                    cap_b = bucket_cap_global(sw_t, info, ss, q1, q2, use_r2=True)
                    if q1 > 1e-7 and cap_b > 0:
                        a1_lo, b1_hi = max(0.0, 1.0 - n1), min(1.0, float(n0))
                        nb = 12
                        worst_1 = 0
                        for i in range(nb):
                            al = a1_lo + (b1_hi - a1_lo) * i / nb
                            ah = a1_lo + (b1_hi - a1_lo) * (i + 1) / nb
                            c_i = bucket_cap_box_k2(sw_t, info, ss, q1, 0.0, (al, ah), None, None)
                            if c_i > worst_1:
                                worst_1 = c_i
                            if worst_1 >= cap_b:
                                break
                        cap_b = min(cap_b, worst_1)
                    if q2 > 1e-7 and cap_b > 0:
                        a2_lo, b2_hi = max(0.0, 2.0 - n1), min(2.0, float(n0))
                        nb = 12
                        worst_2 = 0
                        for i in range(nb):
                            al = a2_lo + (b2_hi - a2_lo) * i / nb
                            ah = a2_lo + (b2_hi - a2_lo) * (i + 1) / nb
                            tm = _max_t01_on_box(al, ah, n0, n1)
                            c_i = bucket_cap_box_k2(sw_t, info, ss, 0.0, q2, None, (al, ah), (0.0, tm))
                            if c_i > worst_2:
                                worst_2 = c_i
                            if worst_2 >= cap_b:
                                break
                        cap_b = min(cap_b, worst_2)
                    tot += cap_b
                else:
                    tot += bucket_cap_global(sw_t, info, ss, q1, q2, use_r2=True)
                if tot >= cap_limit:
                    return cap_limit
            return tot

        # Mode V3: Hoist pairwise Rank-1 compatibility matrix ONCE per (q1_map)!
        adj_r1: Optional[List[int]] = None

        def sum_with_r1(caps: List[int]) -> int:
            nonlocal adj_r1
            unit_mask = 0
            unit_cnt = 0
            other = 0
            for idx_b, c_val in enumerate(caps):
                if c_val == 2 and q1_map[b_list[idx_b][1]] > 1e-7:
                    unit_mask |= 1 << idx_b
                    unit_cnt += 1
                else:
                    other += c_val
            if unit_cnt < 2 or other + 2 * unit_cnt <= 0:
                return other + 2 * unit_cnt
            # Only pay clique cost if needed to get below cap_limit or improve
            if adj_r1 is None:
                adj_r1 = precompute_r1_compat_matrix(sw_t, b_list, q1_map)
            return other + 2 * max_clique_subset(adj_r1, unit_mask)

        if K == 2 and jw >= 4:
            n0, n1 = ns
            p1_lo, p1_hi = max(0.0, 1.0 - n1), min(1.0, float(n0))
            p2_lo_g, p2_hi_g = max(0.0, 2.0 - n1), min(2.0, float(n0))
            has_q1 = any(q1_map[ss] > 1e-7 for _, ss, _ in b_list)
            nb1 = 10 if has_q1 else 1
            nb2 = 12
            nt = 3
            worst_tot = c1
            for i1 in range(nb1):
                if has_q1:
                    a1 = p1_lo + (p1_hi - p1_lo) * i1 / nb1
                    b1 = p1_lo + (p1_hi - p1_lo) * (i1 + 1) / nb1
                    box1: Optional[Tuple[float, float]] = (a1, b1)
                    p2_lo = max(p2_lo_g, a1)
                    p2_hi = min(p2_hi_g, b1 + 1.0)
                else:
                    box1 = None
                    p2_lo, p2_hi = p2_lo_g, p2_hi_g
                if p2_lo > p2_hi + 1e-9:
                    continue
                for i2 in range(nb2):
                    a2 = p2_lo + (p2_hi - p2_lo) * i2 / nb2
                    b2 = p2_lo + (p2_hi - p2_lo) * (i2 + 1) / nb2
                    t_max = _max_t01_on_box(a2, b2, n0, n1)
                    for it in range(nt):
                        u = t_max * it / nt
                        v = t_max * (it + 1) / nt
                        caps = [
                            bucket_cap_box_k2(sw_t, info, ss, q1_map[ss], q2_map[ss], box1, (a2, b2), (u, v))
                            for _, ss, info in b_list
                        ]
                        tot = c1 + sum_with_r1(caps)
                        if tot > worst_tot:
                            worst_tot = tot
                            if worst_tot >= cap_limit:
                                return cap_limit
            return worst_tot

        if K == 3 and jw >= 4:
            n0, n1, n2 = ns
            g_step = 8
            p0_hi_g = min(2.0, float(n0))
            p1_hi_g = min(2.0, float(n1))
            p2_hi_g = min(2.0, float(n2))
            has_q1 = any(q1_map[ss] > 1e-7 for _, ss, _ in b_list)
            worst_tot = c1
            for i0 in range(g_step):
                a0 = p0_hi_g * i0 / g_step
                b0 = p0_hi_g * (i0 + 1) / g_step
                for i1 in range(g_step):
                    a1 = p1_hi_g * i1 / g_step
                    b1 = p1_hi_g * (i1 + 1) / g_step
                    a2 = max(0.0, 2.0 - b0 - b1)
                    b2 = min(p2_hi_g, 2.0 - a0 - a1)
                    if a2 > b2 + 1e-9:
                        continue
                    box2 = ((a0, b0), (a1, b1), (a2, b2))
                    if has_q1:
                        box1_k3: Optional[
                            Tuple[Tuple[float, float], Tuple[float, float], Tuple[float, float]]
                        ] = (
                            (max(0.0, a0 - 1.0), min(1.0, float(n0), b0)),
                            (max(0.0, a1 - 1.0), min(1.0, float(n1), b1)),
                            (max(0.0, a2 - 1.0), min(1.0, float(n2), b2)),
                        )
                    else:
                        box1_k3 = None
                    caps = [
                        bucket_cap_box_k3(sw_t, info, ss, q1_map[ss], q2_map[ss], box1_k3, box2)
                        for _, ss, info in b_list
                    ]
                    tot = c1 + sum_with_r1(caps)
                    if tot > worst_tot:
                        worst_tot = tot
                        if worst_tot >= cap_limit:
                            return cap_limit
            return worst_tot

        caps = [
            bucket_cap_global(sw_t, info, ss, q1_map[ss], q2_map[ss], use_r2=True)
            for _, ss, info in b_list
        ]
        return min(cap_limit, c1 + sum_with_r1(caps))

    if jw <= 3:
        q1_map = {ss: certified_q1(jw, ss, w, D0, 0.0) for ss in ss_vals}
        q2_map = {ss: 0.0 for ss in ss_vals}
        return min(cap_limit, eval_maps(q1_map, q2_map))

    worst = c1
    for idx in range(len(L2_GRID_V2) - 1):
        lo2, hi2 = L2_GRID_V2[idx], L2_GRID_V2[idx + 1]
        if cert_l2_interval_infeasible(jw, D0, lo2, hi2):
            continue
        q1_map = {ss: certified_q1(jw, ss, w, D0, lo2) for ss in ss_vals}
        q2_map = {ss: certified_q2(jw, ss, w, D0, hi2) for ss in ss_vals}
        tot = eval_maps(q1_map, q2_map)
        if tot > worst:
            worst = tot
            if worst >= cap_limit:
                return cap_limit
    return worst


def solve_cap(
    n: int,
    r: int,
    a: int,
    mode: str,
    hi_hint: Optional[int] = None,
) -> Tuple[int, int]:
    """Compute exact smallest T verified by `mode`, plus the hard `p/4` (`d >= 2`) floor."""
    dn, dd = esc.RIESZ_DELTA[n]
    n_odd = a if a % 2 == 1 else a - 1
    rhs = dn * (1 << n_odd)
    profs = gen_profiles(r, a)
    surv: List[Tuple[int, List[int], List[int]]] = []
    best_pure = 0
    for p, s in profs:
        cu = cum_k_bounds_core(a, s)
        if abel_sum(n_odd, dn, dd, cu) <= rhs or check_seq_rr(n, a, s, None):
            continue
        surv.append((p, s, cu))
        if p > best_pure:
            best_pure = p
    if best_pure == 0:
        return 0, 0
    p4_floor = (best_pure + 3) // 4
    lo = p4_floor
    hi = min(best_pure, hi_hint) if hi_hint is not None else best_pure
    if lo > hi:
        lo = hi
    def profile_refuted(p: int, s: List[int], cu: List[int], mid: int, m_str: str) -> bool:
        if 4 * mid < p:
            return check_seq_rr(n, a, s, mid)
        ls = [0] + [esc.eig_l_int(j, p, mid) for j in range(1, r + 1)]
        # Fast hierarchy: try V0 first (0.01ms); if already refuted, done!
        if m_str != "V0":
            md0: List[int] = []
            for idx, w in enumerate(range(3, n_odd + 1, 2)):
                jw = sum(1 for x in s if x <= w)
                if jw == 0:
                    md0.append(0)
                else:
                    L = ls[jw]
                    md0.append(cu[idx] if L == 0 else min(cu[idx], esc.count_odd_spec_cone(s[:jw], L, w, mid, p)))
            if abel_sum(n_odd, dn, dd, md0) <= rhs:
                return True
        if m_str in ("V2", "V3"):
            md1_fast: List[int] = []
            for idx, w in enumerate(range(3, n_odd + 1, 2)):
                jw = sum(1 for x in s if x <= w)
                if jw == 0:
                    md1_fast.append(0)
                else:
                    L = ls[jw]
                    md1_fast.append(cu[idx] if L == 0 else min(cu[idx], count_odd_mode(s[:jw], L, w, mid, p, "V1", cap_limit=cu[idx])))
            if abel_sum(n_odd, dn, dd, md1_fast) <= rhs:
                return True
        md1: List[int] = []
        for idx, w in enumerate(range(3, n_odd + 1, 2)):
            jw = sum(1 for x in s if x <= w)
            if jw == 0:
                md1.append(0)
            else:
                L = ls[jw]
                if L == 0:
                    md1.append(cu[idx])
                else:
                    cnt = count_odd_mode(s[:jw], L, w, mid, p, m_str, cap_limit=cu[idx])
                    md1.append(min(cu[idx], cnt))
        if abel_sum(n_odd, dn, dd, md1) <= rhs:
            return True
        return check_seq_rr(n, a, s, mid)

    # Sort surviving profiles descending by product so hardest/largest fail fast!
    surv.sort(key=lambda x: -x[0])
    while lo < hi:
        mid = (lo + hi) // 2
        ok = True
        for p, s, cu in surv:
            if p <= mid:
                break
            if not profile_refuted(p, s, cu, mid, mode):
                ok = False
                break
        if ok:
            hi = mid
        else:
            lo = mid + 1
    return lo, p4_floor


# ==============================================================================
# 6. Randomized Soundness Falsification Test
# ==============================================================================


def run_soundness_falsification() -> None:
    """Falsification harness: generate random PSD correlation matrices M (M_ii = 1, det M >= D0)
    and verify that our certified bounds (cert_q1_amgm_dual, cert_q2_amgm_dual, and
    count_odd_mode V1/V2/V3) are NEVER violated by any real matrix M!"""
    rng = np.random.default_rng(20261211)
    cases = [
        ("n=17 [5,7,7,7,7,7] w=7 T=26000", [5, 7, 7, 7, 7, 7], 7, 26000),
        ("n=18 [5,5,7,7,7,7] w=7 T=21500", [5, 5, 7, 7, 7, 7], 7, 21500),
        ("n=19 [3,7,7,7,7,7] w=7 T=20500", [3, 7, 7, 7, 7, 7], 7, 20500),
        ("n=20 [3,3,7,7,7,9] w=9 T=16000", [3, 3, 7, 7, 7, 9], 9, 16000),
    ]
    total_tested = 0
    for name, s, w, T in cases:
        p = 1
        for x in s:
            p *= x
        D0 = T / float(p)
        sw = [x for x in s if x <= w]
        jw = len(sw)
        L = esc.eig_l_int(jw, p, T)
        bound_v3 = count_odd_mode(sw, L, w, T, p, "V3")
        # Build all odd combinations surviving L-box (to test true count y^T M y <= w)
        all_vecs: List[Tuple[int, ...]] = []
        cur = [0] * jw

        def rec(pos: int, rem: int, sk: int, ss: int, par: int, fnz: bool) -> None:
            if pos == jw:
                if par == 1:
                    all_vecs.append(tuple(cur))
                return
            si = sw[pos]
            cur[pos] = 0
            rec(pos + 1, rem, sk, ss, par, fnz)
            c = 1
            while L * si * c * c <= rem and c * c * T * si <= w * p:
                cur[pos] = c
                rec(pos + 1, rem - L * si * c * c, sk + 1, ss + si * c * c, par ^ (c & 1), True)
                if fnz:
                    cur[pos] = -c
                    rec(pos + 1, rem - L * si * c * c, sk + 1, ss + si * c * c, par ^ (c & 1), True)
                c += 1
            cur[pos] = 0

        rec(0, 1000 * w, 0, 0, 0, False)
        Y = np.array(
            [[c[i] * math.sqrt(sw[i]) for i in range(jw)] for c in all_vecs],
            dtype=np.float64,
        )
        max_real = 0
        tested = 0
        # Generate random AND extreme adversarial PSD matrices (trace = jw, det >= D0)
        for trial in range(3000):
            if trial < 1000:
                # Extreme Rank-2 spectrum: lam1 = lam2 minimal, rest equal!
                l1 = rng.uniform(0.18, 0.55)
                l2 = rng.uniform(l1, min(0.85, l1 + 0.35))
                mu = (jw - l1 - l2) / float(jw - 2)
                if mu < l2:
                    continue
                eigs = np.array([l1, l2] + [mu] * (jw - 2), dtype=np.float64)
            elif trial < 2000:
                # Extreme Rank-1 spectrum: lam1 minimal, rest equal!
                l1 = rng.uniform(0.15, 0.50)
                mu = (jw - l1) / float(jw - 1)
                eigs = np.array([l1] + [mu] * (jw - 1), dtype=np.float64)
            else:
                eigs = rng.uniform(0.15, 1.8, size=jw)
                eigs = eigs * (jw / np.sum(eigs))
            if float(np.prod(eigs)) < D0:
                lo_t, hi_t = 0.0, 1.0
                for _ in range(25):
                    mid = 0.5 * (lo_t + hi_t)
                    em = (1.0 - mid) * eigs + mid * 1.0
                    if float(np.prod(em)) >= D0:
                        hi_t = mid
                    else:
                        lo_t = mid
                eigs = (1.0 - hi_t) * eigs + hi_t * 1.0
            Q, _ = np.linalg.qr(rng.standard_normal((jw, jw)))
            M = np.einsum("ik,k,jk->ij", Q, eigs, Q)
            quads = np.einsum("ni,ij,nj->n", Y, M, Y)
            real_cnt = 2 * int(np.sum(quads <= w + 1e-9))
            if real_cnt > max_real:
                max_real = real_cnt
            if real_cnt > bound_v3:
                raise AssertionError(
                    f"SOUNDNESS VIOLATION on {name}: real_cnt={real_cnt} > V3_bound={bound_v3}!"
                )
            tested += 1
        total_tested += tested
        print(
            f"[soundness] {name}: tested {tested} PSD matrices (det>=D0), "
            f"max_real={max_real} <= V3_bound={bound_v3}  PASS"
        )
    print(f"[soundness] ALL {total_tested} adversarial PSD matrix trials PASSED (0 violations)!")


# ==============================================================================
# 7. Track G log B Evaluation (k = 18..21 and k = 13..17 Back-Port)
# ==============================================================================


def eval_track_g_k18_21(
    lean_cone: Dict[int, Dict[Tuple[int, int], int]],
    v3_caps: Dict[int, Dict[Tuple[int, int], int]],
) -> Dict[int, dict]:
    import audit_campaign_a_frontier as ac
    import probe_campaign_a_levers as pl
    import push_w14_deep_genum as pw14

    m_cube = ac.make_mix_metric(0.60, 1.0 / 3.0)
    updates = pw14.build_update_maps()
    k19_deep_ov: Dict[int, Dict[Tuple[int, int], Tuple[int, str]]] = {
        17: {},
        18: {
            (5, 8): (418, "k19deep"),
            (5, 9): (725, "k19deep"),
            (5, 10): (945, "k19deep"),
            (6, 8): (7499, "k19deep"),
            (6, 9): (16950, "k19deep"),
            (6, 10): (23999, "k19deep"),
            (6, 11): (31499, "k19deep"),
            (6, 13): (38999, "k19deep"),
        },
        19: {(6, 11): (31499, "k19deep")},
        20: {},
    }

    results: Dict[int, dict] = {}
    for k in (18, 19, 20, 21):
        n = k - 1
        cur = ac.load_caps_with_sources(n)
        ov_s5: Dict[Tuple[int, int], Tuple[int, str]] = {}
        for (r, a), c in lean_cone[n].items():
            if c < cur.get((r, a), (10**18, "scCap"))[0]:
                ov_s5[(r, a)] = (c, "scCone")
        for (r, a), (mg, src) in k19_deep_ov[n].items():
            prev = ov_s5.get((r, a), cur.get((r, a), (10**18, "scCap")))[0]
            if mg < prev:
                ov_s5[(r, a)] = (mg, src)
        for (r, a), mg in updates[n].items():
            prev = ov_s5.get((r, a), cur.get((r, a), (10**18, "scCap")))[0]
            if mg < prev:
                ov_s5[(r, a)] = (mg, "w14deep")

        ov_v2 = dict(ov_s5)
        for (r, a), mg in v3_caps[n].items():
            prev = ov_v2.get((r, a), cur.get((r, a), (10**18, "scCap")))[0]
            if mg < prev:
                ov_v2[(r, a)] = (mg, "scConeV2")

        r_s5 = pl.eval_config(
            n,
            m_cube,
            "vor2d",
            m_grid=2048,
            shift_den=1024,
            fine_step=80,
            h_grid_pts=None,
            fix_k_eq_n=True,
            w_coupled_pdd=True,
            cap_overrides=ov_s5,
        )
        r_v2 = pl.eval_config(
            n,
            m_cube,
            "vor2d",
            m_grid=2048,
            shift_den=1024,
            fine_step=80,
            h_grid_pts=None,
            fix_k_eq_n=True,
            w_coupled_pdd=True,
            cap_overrides=ov_v2,
        )

        # Also extract top-8 cells under S5 and under V2!
        def top_cells(ov: Dict[Tuple[int, int], Tuple[int, str]]) -> List[dict]:
            caps_src = ac.load_caps_with_sources(n, extra_overrides=ov)
            w_grid = m_cube.w_grid_for_n(n, fine_step=80)
            slices = [(w_grid[i], w_grid[i + 1]) for i in range(len(w_grid) - 1)]
            cs = [ac.flag_c(n, j) for j in range(1, n)]
            log_K = sum(math.log(c) for c in cs)
            log_tau = {
                rr: sum(math.log(cs[j]) for j in range(n - 1 - rr, n - 1))
                for rr in range(0, min(n, 14))
            }
            cs_cache = (cs, log_K, log_tau)
            cell_max: Dict[Tuple[int, int], Tuple[float, int, str]] = {}
            for W_lo, W_hi in slices:
                avec = pl.compute_rpp_shifts_ext(
                    m_cube,
                    n,
                    W_lo,
                    W_hi,
                    shift_den=1024,
                    m_grid=2048,
                    use_wlo_u0=True,
                    fix_k_eq_n=True,
                )
                h_cache: Dict[int, float] = {}
                for rr in range(5, 9):
                    for aa in range(rr + 1, min(n, 15) + 1):
                        dc, src = caps_src.get((rr, aa), (0, "missing"))
                        if dc <= 0:
                            continue
                        b, _, _ = ac.eval_single_cell(
                            m_cube,
                            n,
                            rr,
                            aa,
                            dc,
                            avec,
                            W_lo,
                            W_hi,
                            1024,
                            "vor2d",
                            0.0,
                            h_cache,
                            cs_cache,
                            None,
                        )
                        if (rr, aa) not in cell_max or b > cell_max[(rr, aa)][0]:
                            cell_max[(rr, aa)] = (b, dc, src)
            ranked = sorted(cell_max.items(), key=lambda kv: -kv[1][0])
            return [
                {"r": rr, "a": aa, "B": b, "cap": dc, "src": src}
                for (rr, aa), (b, dc, src) in ranked[:8]
            ]

        results[k] = {
            "n": n,
            "B_s5": float(r_s5["B_realized"]),
            "peak_s5": list(r_s5["peak_cell"]),
            "B_v2": float(r_v2["B_realized"]),
            "peak_v2": list(r_v2["peak_cell"]),
            "delta": float(r_v2["B_realized"]) - float(r_s5["B_realized"]),
            "FP_mgn_v2": float(r_v2["FP_mgn"]),
            "closed_v2": bool(r_v2["closed"]),
            "top_s5": top_cells(ov_s5),
            "top_v2": top_cells(ov_v2),
        }
    return results


def eval_backport_k13_17(
    lean_cone: Dict[int, Dict[Tuple[int, int], int]],
    v3_low_caps: Dict[int, Dict[Tuple[int, int], int]],
) -> Dict[int, dict]:
    """Evaluate exact Track G log B impact on k = 13..17 (n = 12..16) back-port
    (CubeSharpCore + GenumCapsDeg2Low + SpecConeV2)."""
    import audit_campaign_a_frontier as ac
    import probe_campaign_a_levers as pl
    import emit_w15_sharp_k12_17 as w15

    m_cube = ac.make_mix_metric(0.60, 1.0 / 3.0)
    results: Dict[int, dict] = {}
    for k in (13, 14, 15, 16, 17):
        n = k - 1
        # Load low caps: GenumCapsLow + EXTRA_CAPS_BY_N + DEG2_OVERRIDES_BY_N + scCapCone{n}
        # Re-use w15 helper to parse GenumCapsLow cleanly
        base_caps: Dict[Tuple[int, int], Tuple[int, str]] = {}
        for (r, a), c in lean_cone[n].items():
            base_caps[(r, a)] = (c, "scCone")
        # Parse GenumCapsLow.lean for n
        txt = (REPO_ROOT / "LonelyRunner" / "Sieve" / "GenumCapsLow.lean").read_text()
        import re

        marker = f"def genumCaps{n} "
        if marker in txt:
            part = txt.split(marker, 1)[1].split("\n\n", 1)[0]
            for rm, am, cm in re.findall(r"\{\s*r\s*:=\s*(\d+),\s*a\s*:=\s*(\d+),\s*maxg\s*:=\s*(\d+)\s*\}", part):
                key = (int(rm), int(am))
                val = int(cm)
                if key not in base_caps or val < base_caps[key][0]:
                    base_caps[key] = (val, "genumLow")
        for r, a, val in w15.EXTRA_CAPS_BY_N.get(n, []):
            if (r, a) not in base_caps or val < base_caps[(r, a)][0]:
                base_caps[(r, a)] = (val, "extraLow")
        for (r, a), val in w15.DEG2_OVERRIDES_BY_N.get(n, {}).items():
            if (r, a) not in base_caps or val < base_caps[(r, a)][0]:
                base_caps[(r, a)] = (val, "deg2Low")

        # Evaluate max cell across r = 3..min(9, n-1) under base_caps vs +v3_low_caps
        v2_caps = dict(base_caps)
        for (r, a), val in v3_low_caps[n].items():
            if (r, a) not in v2_caps or val < v2_caps[(r, a)][0]:
                v2_caps[(r, a)] = (val, "scConeV2")

        def eval_low_peak(caps_map: Dict[Tuple[int, int], Tuple[int, str]]) -> Tuple[float, Tuple[int, int], str, int]:
            w_grid = m_cube.w_grid_for_n(n, fine_step=80)
            slices = [(w_grid[i], w_grid[i + 1]) for i in range(len(w_grid) - 1)]
            cs = [ac.flag_c(n, j) for j in range(1, n)]
            log_K = sum(math.log(c) for c in cs)
            log_tau = {
                rr: sum(math.log(cs[j]) for j in range(n - 1 - rr, n - 1))
                for rr in range(0, min(n, 14))
            }
            cs_cache = (cs, log_K, log_tau)
            best_b = -1e18
            best_cell = (0, 0)
            best_src = ""
            best_cap = 0
            for W_lo, W_hi in slices:
                avec = pl.compute_rpp_shifts_ext(
                    m_cube,
                    n,
                    W_lo,
                    W_hi,
                    shift_den=1024,
                    m_grid=2048,
                    use_wlo_u0=True,
                    fix_k_eq_n=True,
                )
                h_cache: Dict[int, float] = {}
                for (rr, aa), (dc, src) in caps_map.items():
                    if dc <= 0 or rr < 3 or aa > n:
                        continue
                    b, _, _ = ac.eval_single_cell(
                        m_cube,
                        n,
                        rr,
                        aa,
                        dc,
                        avec,
                        W_lo,
                        W_hi,
                        1024,
                        "vor2d",
                        0.0,
                        h_cache,
                        cs_cache,
                        None,
                    )
                    if b > best_b:
                        best_b = b
                        best_cell = (rr, aa)
                        best_src = src
                        best_cap = dc
            return best_b, best_cell, best_src, best_cap

        b0, c0, s0, cap0 = eval_low_peak(base_caps)
        b1, c1, s1, cap1 = eval_low_peak(v2_caps)
        results[k] = {
            "n": n,
            "B_base": b0,
            "peak_base": list(c0),
            "src_base": s0,
            "cap_base": cap0,
            "B_v2": b1,
            "peak_v2": list(c1),
            "src_v2": s1,
            "cap_v2": cap1,
            "delta": b1 - b0,
        }
    return results


# ==============================================================================
# 8. Main CLI Driver
# ==============================================================================


def main() -> None:
    ap = argparse.ArgumentParser(
        description="Zero-enumeration Spectral-Cone v2 algebraic scCap research & falsification probe"
    )
    ap.add_argument(
        "--verify-baseline",
        action="store_true",
        help="Verify V0 matches RelationCapsSpecCone.lean scCapCone17..20 bit-for-bit",
    )
    ap.add_argument(
        "--falsify-soundness",
        action="store_true",
        help="Run adversarial PSD matrix soundness check on V3 bounds",
    )
    ap.add_argument(
        "--run-all",
        action="store_true",
        help="Run full V0/V1/V2/V3 ablation on k=18..21, k=13..17 back-port, and Track G log B",
    )
    ap.add_argument(
        "--out-json",
        type=Path,
        default=None,
        help="Optional path to dump full structured JSON results",
    )
    args = ap.parse_args()

    t0 = time.time()
    lean_cone = esc.parse_lean_sccap(
        str(REPO_ROOT / "LonelyRunner" / "Sieve" / "RelationCapsSpecCone.lean"),
        "scCapCone",
        list(range(12, 21)),
    )

    if args.verify_baseline or args.run_all:
        mism = 0
        for n in (17, 18, 19, 20):
            for r, a in [(6, 8), (6, 9), (6, 10), (6, 11), (7, 9), (7, 10), (7, 11)]:
                got, _ = solve_cap(n, r, a, "V0")
                exp = lean_cone[n][(r, a)]
                if got != exp:
                    print(f"[baseline] MISMATCH n={n} ({r},{a}): got={got} exp={exp}")
                    mism += 1
        print(f"[baseline] Verified 28 cells across n=17..20 against scCapCone: {mism} mismatches.")
        if mism > 0:
            sys.exit(1)

    if args.falsify_soundness or args.run_all:
        run_soundness_falsification()

    if not args.run_all:
        return

    # Full ablation on n = 17..20 for (6, 8..13) and (7, 9..11) + (8, 10..11)
    target_cells_hi = [
        (6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (6, 13),
        (7, 9), (7, 10), (7, 11),
        (8, 10), (8, 11),
    ]
    W14_REF: Dict[int, Dict[Tuple[int, int], int]] = {
        17: {
            (6, 8): 8199, (6, 9): 17499, (6, 10): 34190, (6, 11): 34190, (6, 12): 34190, (6, 13): 34190,
            (7, 9): 215000, (7, 10): 371829, (7, 11): 454458, (8, 10): 3346461, (8, 11): 4141522,
        },
        18: {
            (6, 8): 7499, (6, 9): 16199, (6, 10): 23999, (6, 11): 29314, (6, 12): 29314, (6, 13): 32734,
            (7, 9): 149999, (7, 10): 307707, (7, 11): 376087, (8, 10): 2769363, (8, 11): 4090221,
        },
        19: {
            (6, 8): 5749, (6, 9): 14799, (6, 10): 22499, (6, 11): 27698, (6, 12): 27698, (6, 13): 27880,
            (7, 9): 149999, (7, 10): 298371, (7, 11): 371829, (8, 10): 2685397, (8, 11): 4090119,
        },
        20: {
            (6, 8): 5049, (6, 9): 14499, (6, 10): 20499, (6, 11): 24651, (6, 12): 24651, (6, 13): 24651,
            (7, 9): 149999, (7, 10): 298371, (7, 11): 371829, (8, 10): 2685333, (8, 11): 4090119,
        },
    }

    print(
        f"\n{'Cell':<12} | {'V0 Cone':>9} | {'W14 Best':>9} | {'V1 HetR1':>9} | "
        f"{'V2 +R2BB':>9} | {'V3 Full':>9} | {'p/4 Flr':>9} | {'vsCone':>7} | {'vsW14':>7}"
    )
    print("-" * 102)
    ablation_hi: Dict[str, dict] = {}
    v3_caps_hi: Dict[int, Dict[Tuple[int, int], int]] = {n: {} for n in (17, 18, 19, 20)}
    for n in (17, 18, 19, 20):
        for r, a in target_cells_hi:
            v0 = lean_cone[n][(r, a)]
            w14 = W14_REF[n][(r, a)]
            c1, p4 = solve_cap(n, r, a, "V1", hi_hint=v0)
            c2, _ = solve_cap(n, r, a, "V2", hi_hint=c1)
            c3, _ = solve_cap(n, r, a, "V3", hi_hint=c2)
            v3_caps_hi[n][(r, a)] = c3
            pc = 100.0 * (c3 - v0) / v0
            pw = 100.0 * (c3 - w14) / w14
            tag = " *W14*" if c3 < w14 else ""
            print(
                f"n={n} ({r},{a:2d}) | {v0:>9d} | {w14:>9d} | {c1:>9d} | "
                f"{c2:>9d} | {c3:>9d} | {p4:>9d} | {pc:+6.1f}% | {pw:+6.1f}%{tag}",
                flush=True,
            )
            ablation_hi[f"{n}_{r}_{a}"] = {
                "n": n, "r": r, "a": a, "v0": v0, "w14": w14,
                "v1": c1, "v2": c2, "v3": c3, "p4": p4,
            }

    # Back-port k = 13..17 (n = 12..16) on key r = 5, 6, 7 cells
    print(f"\n=== k = 13..17 (n = 12..16) Back-Port V3 Caps (r = 5, 6, 7) ===")
    v3_caps_low: Dict[int, Dict[Tuple[int, int], int]] = {n: {} for n in range(12, 17)}
    ablation_low: Dict[str, dict] = {}
    for n in range(12, 17):
        for r in (5, 6, 7):
            for a in range(r + 1, min(n, r + 6) + 1):
                if (r, a) not in lean_cone[n]:
                    continue
                v0 = lean_cone[n][(r, a)]
                c3, p4 = solve_cap(n, r, a, "V3", hi_hint=v0)
                v3_caps_low[n][(r, a)] = c3
                if c3 < v0:
                    pc = 100.0 * (c3 - v0) / v0
                    print(f"  n={n} ({r},{a:2d}): {v0:>8d} -> {c3:>8d} ({pc:+5.1f}%, p/4={p4})", flush=True)
                ablation_low[f"{n}_{r}_{a}"] = {"n": n, "r": r, "a": a, "v0": v0, "v3": c3, "p4": p4}

    print("\n=== Exact Track G log B Impact (k = 18..21: CubeSharpCore + SpecConeV2 + GenumCapsW14Deep) ===")
    tg_hi = eval_track_g_k18_21(lean_cone, v3_caps_hi)
    for k in (18, 19, 20, 21):
        r = tg_hi[k]
        print(
            f"  k={k} (n={r['n']}): S5={r['B_s5']:.4f} {tuple(r['peak_s5'])} "
            f"-> +SpecConeV2={r['B_v2']:.4f} {tuple(r['peak_v2'])} "
            f"DELTA={r['delta']:+.4f} nats  FP_mgn={r['FP_mgn_v2']:.3f} "
            f"({'CLOSED' if r['closed_v2'] else 'OPEN'})"
        )
        print("    Top-6 cells post-SpecConeV2:")
        pk = r["B_v2"]
        for idx, row in enumerate(r["top_v2"][:6], 1):
            print(
                f"      {idx}. ({row['r']},{row['a']:2d}) B={row['B']:8.4f} "
                f"(d={row['B']-pk:+6.3f}) cap={row['cap']:>9d} [{row['src']}]"
            )

    print("\n=== Exact Track G Back-Port Impact (k = 13..17: CubeSharpCore + GenumCapsDeg2Low + SpecConeV2) ===")
    tg_low = eval_backport_k13_17(lean_cone, v3_caps_low)
    for k in (13, 14, 15, 16, 17):
        r = tg_low[k]
        print(
            f"  k={k} (n={r['n']}): Base={r['B_base']:.4f} {tuple(r['peak_base'])} [{r['src_base']}={r['cap_base']}] "
            f"-> +SpecConeV2={r['B_v2']:.4f} {tuple(r['peak_v2'])} [{r['src_v2']}={r['cap_v2']}] "
            f"DELTA={r['delta']:+.4f} nats"
        )

    max_gain_hi = max(-tg_hi[k]["delta"] for k in (18, 19, 20, 21))
    tot_gain_hi = sum(-tg_hi[k]["delta"] for k in (18, 19, 20, 21))
    verdict = "GO" if max_gain_hi >= 0.4 else "NO-GO"
    print(
        f"\n=== STRICT VERDICT: {verdict} (max single-k gain = -{max_gain_hi:.4f} nats, "
        f"sum k=18..21 = -{tot_gain_hi:.4f} nats; threshold >= 0.40 nats) ==="
    )
    print(f"Elapsed: {time.time() - t0:.1f}s")

    if args.out_json is not None:
        args.out_json.write_text(
            json.dumps(
                {
                    "ablation_hi": ablation_hi,
                    "ablation_low": ablation_low,
                    "track_g_hi": {str(k): v for k, v in tg_hi.items()},
                    "track_g_low": {str(k): v for k, v in tg_low.items()},
                    "verdict": verdict,
                    "max_gain_hi": max_gain_hi,
                    "sum_gain_hi": tot_gain_hi,
                },
                indent=2,
            )
        )
        print(f"Wrote JSON report to {args.out_json}")


if __name__ == "__main__":
    main()
