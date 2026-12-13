#!/usr/bin/env python3
"""Wave N1b (`n1b-caps-speccone-v5`): Pure-Kernel `SpecConeV5` & Stacked `L4 + V5` Evaluation (`k = 18..21`).

Zero `.lean` edits, zero `lake build`, zero edits to existing repo files, zero fleet/SSH access.
Directly imports Wave N1 analytic `L4` primitives from `scripts/probe_n1_analytic_nats.py` and
Wave N1 `SpecConeV4` baselines from `scripts/probe_n1_caps_nats.py`.

Modules:
  1. Pure-kernel `SpecConeV5` algebraic certifiers:
     - `dedup_exact_mk_ok`: exact `(S_K, M_K)` per-weight `w_e in {4, 6, 8}` dedup inequality
     - `normSq_six_sum_odd_ternary_imp_E6`: 3-line support bound forcing `w in E_6`
     - `orth3_overlap2_sum_ternary_imp_E`: exact `z(v)` 3-way split on orthogonal `O_3` overlap-2 pairs
     - `orth3_pm1_overlap_nonternary`: forbids all 4 unit coset-7 vectors under double overlap-2
     - `e4_sum_o5_ternary_imp_E6`: forces `h_1 + h_3 in E_6` or `h_2 + h_3 in E_6` on `E_4 + O_5`
     - `orth4_at_least_four_disjoint_pairs` + overlap-propagated `D_0` on `[3, 3, 3, 3]`
     - `exactGram5_surplus`: 6x-symmetry-broken Schur-complement `5x5` minor `G_5` on surviving
       `[3,3,5,7,7,a]`, `[3,3,7,7,7,a]`, `[3,3,5,5,7,a]`, `[3,5,5,7,7,a]` profiles
  2. Mandatory adversarial soundness audit (`--verify-soundness`, `>= 2,500` structured positive-injective
     speed vectors, `0` violations).
  3. Read-only `tools/genum/src/enum_search.rs` `u < a` cliff & `CandTable` bucket-size analysis (`--xray`).
  4. Exact full-`W` stacked evaluation WITH Wave N1 `L4` (`T0..T6`), 1-round composable delta Stage-2
     closure (`bPrior = 483.30 / 560.78 / 644.60 / 738.10 -> B_new`), `r = 7, 8` and `R > r_hi`
     overflow headroom audit, and exact Track `G` consecutive prime drops.

Python 3.9+ clean, `--workers <= 4` capped.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import itertools
import json
import math
from pathlib import Path
import random
import sys
import time
from typing import Any, Dict, FrozenSet, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import emit_spec_cone_caps as esc  # noqa: E402
import gen_sc_scp_caps as gsc  # noqa: E402
import probe_n1_analytic_nats as pna  # noqa: E402
import probe_n1_caps_nats as p1  # noqa: E402
import probe_sound_w17_bounds as ps  # noqa: E402
import probe_speccone_v2 as p2  # noqa: E402


# ==============================================================================
# 1. Pure-Kernel SpecConeV5 Algebraic Certifiers (`G_3`, `G_4`, `G_4 [3^4]`, `G_5`)
# ==============================================================================


def abel_m_int(n_odd: int, m_vals: Sequence[int]) -> int:
    """Exact integer `M_K * 2^n_odd` where `M_K = sum_{x in K} 2^{-w(x)}` via Abel summation."""
    acc = 0
    for idx, w in enumerate(range(3, n_odd + 1, 2)):
        mw = m_vals[idx]
        if w < n_odd:
            acc += mw * 3 * (1 << (n_odd - w - 2))
        else:
            acc += mw
    return acc


def dedup_exact_mk_ok(
    ab_int: int,
    mk_int: int,
    n_odd: int,
    dn: int,
    dd: int,
    e_counts: Dict[int, int],
    d0_int: int,
    se_agg_int: int = 0,
) -> bool:
    """100%-sound exact `(S_K, M_K)` per-weight `E`-exclusion check (`dedup_exact_mk_sound`).

    Because `sum_{x in K} (delta + w_e + w(x))/2^w(x) = S_K + w_e * M_K` identically:
      1. If `M_K <= 2` and `S_K + 4 * M_K <= 2 * (delta + 4)`, every unknown `e in Epos` (`w_e >= 4`)
         has non-positive net contribution `2^{-w_e}(S_K + w_e*M_K - 2*(delta + w_e)) <= 0`.
      2. Each known `e in E_{0,pos}` of weight `w_e in {4, 6, 8}` contributes its sharper exact
         per-weight negative credit `2^{-w_e}(S_K + w_e*M_K - 2*(delta + w_e))` minus `D_0(e)`.
      3. Optionally, an aggregate lower bound `S_E >= se_agg` (such as `T3`) uses the exact
         universal worst-case factor `1 - (S_K + 4 * M_K) / (2 * (delta + 4))`.
    """
    scale_2 = 1 << n_odd
    if mk_int > 2 * scale_2:
        return False
    net4 = ab_int + 4 * dd * mk_int - 2 * (dn + 4 * dd) * scale_2
    if net4 > 0:
        return False
    lhs_256 = (ab_int - d0_int) * 256
    for we, cnt in e_counts.items():
        if cnt <= 0:
            continue
        net_w = ab_int + we * dd * mk_int - 2 * (dn + we * dd) * scale_2
        lhs_256 += cnt * net_w * (256 >> we)
    if lhs_256 <= dn * scale_2 * 256:
        return True
    if se_agg_int > 0:
        den = 2 * (dn + 4 * dd) * scale_2
        if (ab_int - d0_int) * den + net4 * se_agg_int <= dn * scale_2 * den:
            return True
    return False


def _canon_vec(v: Tuple[int, ...]) -> Tuple[int, ...]:
    for c in v:
        if c > 0:
            return v
        if c < 0:
            return tuple(-t for t in v)
    return v


def _det_bareiss(M: Sequence[Sequence[int]]) -> int:
    k = len(M)
    A = [list(row) for row in M]
    sign = 1
    prev = 1
    for i in range(k):
        if A[i][i] == 0:
            for r in range(i + 1, k):
                if A[r][i] != 0:
                    A[i], A[r] = A[r], A[i]
                    sign = -sign
                    break
            else:
                return 0
        piv = A[i][i]
        for r in range(i + 1, k):
            for c in range(i + 1, k):
                A[r][c] = (A[r][c] * piv - A[r][i] * A[i][c]) // prev
        prev = piv
    return sign * A[k - 1][k - 1]


def _adjugate_sym4(G4: Sequence[Sequence[int]]) -> Tuple[int, List[List[int]]]:
    def minor3(rs: int, cs: int) -> int:
        sub = [[G4[i][j] for j in range(4) if j != cs] for i in range(4) if i != rs]
        return (
            sub[0][0] * (sub[1][1] * sub[2][2] - sub[1][2] * sub[2][1])
            - sub[0][1] * (sub[1][0] * sub[2][2] - sub[1][2] * sub[2][0])
            + sub[0][2] * (sub[1][0] * sub[2][1] - sub[1][1] * sub[2][0])
        )

    adj = [[0] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(i, 4):
            val = minor3(i, j) * (-1 if (i + j) % 2 else 1)
            adj[i][j] = adj[j][i] = val
    det4 = sum(G4[0][j] * adj[0][j] for j in range(4))
    return det4, adj


def check_gram3_v5(n: int, a: int, s: Sequence[int], T: int, p: int) -> bool:
    """Upgraded 3x3 Gram checker with `dedup_exact_mk_ok`, `orth3_pm1_overlap_nonternary`,
    and `orth3_overlap2_sum_ternary_imp_E`."""
    if 4 * T < p or len(s) < 3 or s[2] > 7:
        return False
    d0, d1, d2 = s[0], s[1], s[2]
    p_tail = 1
    for x in s[3:]:
        p_tail *= x
    det_min = (T + p_tail - 1) // p_tail
    if det_min > d0 * d1 * d2:
        return True
    dn, dd = esc.RIESZ_DELTA[n]
    n_odd = a if a % 2 == 1 else a - 1
    cu = p2.cum_k_bounds_core(a, s)
    w_list = list(range(3, n_odd + 1, 2))
    jw_list = [sum(1 for x in s if x <= w) for w in w_list]
    if 3 not in jw_list:
        return False
    w_eval_idxs = [idx for idx, (w, jw) in enumerate(zip(w_list, jw_list)) if 1 <= jw <= 3 and w <= 11]
    if not any(jw_list[idx] == 3 for idx in w_eval_idxs):
        return False
    w_eval_max = w_list[w_eval_idxs[-1]]
    ls = [0] + [esc.eig_l_int(j, p, T) for j in range(1, len(s) + 1)]
    base_A = [
        0 if jw == 0 else (min(cu[idx], esc.count_odd_spec_cone(s[:jw], ls[jw], w, T, p)) if jw != 3 and ls[jw] > 0 else cu[idx])
        for idx, (w, jw) in enumerate(zip(w_list, jw_list))
    ]
    diag = (d0, d1, d2)
    safe_idx = [i for i in range(3) if diag[i] <= 5 or diag.count(diag[i]) == 1]
    d0_e4 = [((dn + (4 + diag[i]) * dd) << (n_odd - diag[i] - 3)) if (i in safe_idx and n_odd >= diag[i] + 3) else 0 for i in range(3)]
    d0_e6 = [((dn + (6 + diag[i]) * dd) << (n_odd - diag[i] - 5)) if (i in safe_idx and n_odd >= diag[i] + 5) else 0 for i in range(3)]
    e4_unit = (dn + 4 * dd) * (1 << (n_odd - 3))
    bnds = [[min(diag[i], (diag[i] + diag[j]) // 2 - 2) if i < j else 0 for j in range(3)] for i in range(3)]
    has_333 = d0 == 3 and d1 == 3 and d2 == 3

    for g01 in range(0, bnds[0][1] + 1):
        c22 = d0 * d1 - g01 * g01
        if c22 <= 0 or c22 * d2 < det_min:
            continue
        for g02 in range(0, bnds[0][2] + 1):
            c11 = d0 * d2 - g02 * g02
            if c11 <= 0 or c11 * d1 < det_min:
                continue
            for g12 in range(-bnds[1][2], bnds[1][2] + 1):
                if g01 == 0 and g12 < 0:
                    continue
                c00 = d1 * d2 - g12 * g12
                if c00 <= 0 or c00 * d0 < det_min:
                    continue
                det = p1.cof3(d0, d1, d2, g01, g02, g12)
                if det < det_min:
                    continue
                G = [[d0, g01, g02], [g01, d1, g12], [g02, g12, d2]]
                b0 = math.isqrt((w_eval_max * c00) // det)
                b1 = math.isqrt((w_eval_max * c11) // det)
                b2 = math.isqrt((w_eval_max * c22) // det)
                odd_by_msk: Dict[int, List[Tuple[int, Tuple[int, int, int]]]] = {1: [], 2: [], 4: [], 7: []}
                e4_vecs: List[Tuple[int, int, int]] = []
                bad = False
                for x0 in range(-b0, b0 + 1):
                    for x1 in range(-b1, b1 + 1):
                        for x2 in range(-b2, b2 + 1):
                            if x0 < 0 or (x0 == 0 and (x1 < 0 or (x1 == 0 and x2 <= 0))):
                                continue
                            q = d0 * x0 * x0 + d1 * x1 * x1 + d2 * x2 * x2 + 2 * (g01 * x0 * x1 + g02 * x0 * x2 + g12 * x1 * x2)
                            if q <= 2:
                                bad = True
                                break
                            if q == 4:
                                e4_vecs.append((x0, x1, x2))
                                continue
                            if ((x0 + x1 + x2) & 1) == 0 or q > w_eval_max:
                                continue
                            if q == 3 and ((x2 != 0 and d2 > 3) or (x2 == 0 and x1 != 0 and d1 > 3) or d0 > 3):
                                bad = True
                                break
                            msk = (x0 & 1) | ((x1 & 1) << 1) | ((x2 & 1) << 2)
                            odd_by_msk[msk].append((q, (x0, x1, x2)))
                        if bad:
                            break
                    if bad:
                        break
                if bad:
                    continue

                def d0_for(ev: Tuple[int, int, int], tbl: Sequence[int]) -> int:
                    return sum(tbl[ii] for ii in range(3) if tbl[ii] and (G[ii][0] * ev[0] + G[ii][1] * ev[1] + G[ii][2] * ev[2]) != 0)

                m4 = len(e4_vecs)
                d0_4 = sum(d0_for(ev, d0_e4) for ev in e4_vecs)

                def eval_st(fvecs: FrozenSet[Tuple[int, int, int]], e4x: int, e6s: FrozenSet[Tuple[int, int, int]]) -> bool:
                    cm = [999] * 8
                    cm_sub = {1: [999] * 8, 2: [999] * 8}
                    for k, vl in odd_by_msk.items():
                        for q, v in vl:
                            if v in fvecs:
                                continue
                            if q < cm[k]:
                                cm[k] = q
                            if v[2] == 0:
                                if q < cm_sub[2][k]:
                                    cm_sub[2][k] = q
                                if v[1] == 0 and q < cm_sub[1][k]:
                                    cm_sub[1][k] = q
                    mA = list(base_A)
                    for idx in w_eval_idxs:
                        w = w_list[idx]
                        jw = jw_list[idx]
                        allowed = [k for k in (1, 2, 4, 7) if k < (1 << jw)]
                        csrc = cm_sub[jw] if jw < 3 else cm
                        mA[idx] = min(mA[idx], 2 * sum(1 for k in allowed if csrc[k] <= w))
                    ab = p2.abel_sum(n_odd, dn, dd, mA)
                    mk = abel_m_int(n_odd, mA)
                    se_agg = ((3 * dn + 10 * dd) * (1 << (n_odd - 3)) if cm[7] <= 3 else e4_unit) if has_333 else 0
                    d0_t = d0_4 + sum(d0_for(ev, d0_e6) for ev in e6s)
                    return dedup_exact_mk_ok(ab, mk, n_odd, dn, dd, {4: max(m4, e4x), 6: len(e6s)}, d0_t, se_agg)

                if has_333 and g01 == 0 and g02 == 0 and g12 == 0:
                    if eval_st(frozenset(), 0, frozenset([(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1)])):
                        continue
                if eval_st(frozenset(), 0, frozenset()):
                    continue
                if has_333 and ((g01 == 0) + (g02 == 0) + (g12 == 0) == 2) and ((abs(g01) == 1) + (abs(g02) == 1) + (abs(g12) == 1) == 1):
                    op = [(i, j) for i in range(3) for j in range(i + 1, 3) if G[i][j] == 0]

                    def pe6(ai: int, bi: int) -> FrozenSet[Tuple[int, int, int]]:
                        v1 = [0, 0, 0]
                        v1[ai] = 1
                        v1[bi] = 1
                        v2 = [0, 0, 0]
                        v2[ai] = 1
                        v2[bi] = -1
                        return frozenset([_canon_vec(tuple(v1)), _canon_vec(tuple(v2))])  # type: ignore

                    f7 = frozenset(v for _, v in odd_by_msk[7] if abs(v[0]) == 1 and abs(v[1]) == 1 and abs(v[2]) == 1)
                    if eval_st(frozenset(), 0, pe6(*op[0])) and eval_st(frozenset(), 0, pe6(*op[1])) and eval_st(f7, 0, frozenset()):
                        continue
                if d0 == 3 and d1 == 3 and g01 == 0 and d2 == 5:
                    if eval_st(frozenset(), 0, frozenset([(1, 1, 0), (1, -1, 0)])):
                        b_rules: List[Tuple[Tuple[int, int, int], bool, bool, FrozenSet[Tuple[int, int, int]]]] = []
                        f_imp = set()
                        for s1 in (1, -1):
                            for s2 in (1, -1):
                                cv = _canon_vec((1, s1, s2))
                                if not any(v == cv for _, v in odd_by_msk[7]):
                                    continue
                                w0 = 8 + 2 * s2 * g02
                                w1 = 8 + 2 * s1 * s2 * g12
                                c1, c2, c3 = (w0 == 4), (w1 == 4), (w0 <= 6 and w1 <= 6)
                                if not (c1 or c2 or c3):
                                    f_imp.add(cv)
                                else:
                                    b_rules.append((cv, c1 or c2, c3, frozenset([_canon_vec((1, 0, s2)), _canon_vec((0, s1, s2))])))  # type: ignore

                        def sb(ri: int, fv: FrozenSet[Tuple[int, int, int]], e4x: int, e6s: FrozenSet[Tuple[int, int, int]]) -> bool:
                            if eval_st(fv, e4x, e6s):
                                return True
                            if ri >= len(b_rules):
                                return False
                            cv, he4, he6, ep = b_rules[ri]
                            if not sb(ri + 1, fv | {cv}, e4x, e6s):
                                return False
                            if he4 and not sb(ri + 1, fv, max(e4x, 1), e6s):
                                return False
                            if he6 and not sb(ri + 1, fv, e4x, e6s | ep):
                                return False
                            return True

                        if sb(0, frozenset(f_imp), 0, frozenset()):
                            continue
                return False
    return True


def check_gram4_3333_v5(n: int, a: int, s: Sequence[int], T: int, p: int) -> bool:
    """Specialized 4x4 Gram checker for `[3, 3, 3, 3, ...]` using `orth3_at_least_two_disjoint_pairs`,
    `orth3_pm1_overlap_nonternary`, and overlap-propagated `D_0` exclusions."""
    if 4 * T < p or len(s) < 4 or list(s[:4]) != [3, 3, 3, 3]:
        return False
    p_tail = 1
    for x in s[4:]:
        p_tail *= x
    det_min = (T + p_tail - 1) // p_tail
    if det_min > 81:
        return True
    dn, dd = esc.RIESZ_DELTA[n]
    n_odd = a if a % 2 == 1 else a - 1
    cu = p2.cum_k_bounds_core(a, s)
    w_list = list(range(3, n_odd + 1, 2))
    jw_list = [sum(1 for x in s if x <= w) for w in w_list]
    if 4 not in jw_list:
        return False
    w_eval_idxs = [idx for idx, (w, jw) in enumerate(zip(w_list, jw_list)) if 1 <= jw <= 4 and w <= 9]
    if not any(jw_list[idx] == 4 for idx in w_eval_idxs):
        return False
    w_eval_max = w_list[w_eval_idxs[-1]]
    ls = [0] + [esc.eig_l_int(j, p, T) for j in range(1, len(s) + 1)]
    base_A = [
        0 if jw == 0 else (min(cu[idx], esc.count_odd_spec_cone(s[:jw], ls[jw], w, T, p)) if jw != 4 and ls[jw] > 0 else cu[idx])
        for idx, (w, jw) in enumerate(zip(w_list, jw_list))
    ]
    d0_e4 = ((dn + 7 * dd) << (n_odd - 6)) if n_odd >= 6 else 0
    d0_e6 = ((dn + 9 * dd) << (n_odd - 8)) if n_odd >= 8 else 0
    e4_unit = (dn + 4 * dd) * (1 << (n_odd - 3))

    for g01 in (0, 1):
        for g02 in (0, 1):
            for g12 in (-1, 0, 1):
                if g01 == 0 and g12 < 0:
                    continue
                c33 = p1.cof3(3, 3, 3, g01, g02, g12)
                if c33 <= 0 or c33 * 3 < det_min:
                    continue
                for g03 in (0, 1):
                    if g03 < g02:
                        continue
                    for g13 in (-1, 0, 1):
                        c22 = p1.cof3(3, 3, 3, g01, g03, g13)
                        if c22 <= 0 or c22 * 3 < det_min:
                            continue
                        for g23 in (-1, 0, 1):
                            c11 = p1.cof3(3, 3, 3, g02, g03, g23)
                            if c11 <= 0 or c11 * 3 < det_min:
                                continue
                            c00 = p1.cof3(3, 3, 3, g12, g13, g23)
                            if c00 <= 0 or c00 * 3 < det_min:
                                continue
                            c01 = g01 * (9 - g23 * g23) - g12 * (3 * g02 - g23 * g03) + g13 * (g02 * g23 - 3 * g03)
                            c02 = g01 * (3 * g12 - g23 * g13) - 3 * (3 * g02 - g23 * g03) + g13 * (g02 * g13 - g12 * g03)
                            c03 = g01 * (g12 * g23 - 3 * g13) - 3 * (g02 * g23 - 3 * g03) + g12 * (g02 * g13 - g12 * g03)
                            det = 3 * c00 - g01 * c01 + g02 * c02 - g03 * c03
                            if det < det_min:
                                continue
                            G = [[3, g01, g02, g03], [g01, 3, g12, g13], [g02, g12, 3, g23], [g03, g13, g23, 3]]
                            b0 = math.isqrt((w_eval_max * c00) // det)
                            b1 = math.isqrt((w_eval_max * c11) // det)
                            b2 = math.isqrt((w_eval_max * c22) // det)
                            b3 = math.isqrt((w_eval_max * c33) // det)
                            odd_by_msk: Dict[int, List[Tuple[int, Tuple[int, int, int, int]]]] = {k: [] for k in (1, 2, 4, 8, 7, 11, 13, 14)}
                            e4_vecs: List[Tuple[int, int, int, int]] = []
                            bad = False
                            for x0 in range(-b0, b0 + 1):
                                for x1 in range(-b1, b1 + 1):
                                    for x2 in range(-b2, b2 + 1):
                                        for x3 in range(-b3, b3 + 1):
                                            if x0 < 0 or (x0 == 0 and (x1 < 0 or (x1 == 0 and (x2 < 0 or (x2 == 0 and x3 <= 0))))):
                                                continue
                                            q = 3 * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3) + 2 * (
                                                g01 * x0 * x1 + g02 * x0 * x2 + g03 * x0 * x3 + g12 * x1 * x2 + g13 * x1 * x3 + g23 * x2 * x3
                                            )
                                            if q <= 2:
                                                bad = True
                                                break
                                            if q == 4:
                                                e4_vecs.append((x0, x1, x2, x3))
                                                continue
                                            if ((x0 + x1 + x2 + x3) & 1) == 0 or q > w_eval_max:
                                                continue
                                            msk = (x0 & 1) | ((x1 & 1) << 1) | ((x2 & 1) << 2) | ((x3 & 1) << 3)
                                            odd_by_msk[msk].append((q, (x0, x1, x2, x3)))
                                        if bad:
                                            break
                                    if bad:
                                        break
                                if bad:
                                    break
                            if bad:
                                continue
                            m4 = len(e4_vecs)
                            d0_e4_tot = sum(
                                sum(1 for ii in range(4) if (G[ii][0] * ev[0] + G[ii][1] * ev[1] + G[ii][2] * ev[2] + G[ii][3] * ev[3]) != 0) * d0_e4
                                for ev in e4_vecs
                            )
                            orth_edges = [(i, j) for i in range(4) for j in range(i + 1, 4) if G[i][j] == 0]
                            all_ok = True
                            for assign in range(1 << len(orth_edges)):
                                ov_set = {orth_edges[b] for b in range(len(orth_edges)) if (assign >> b) & 1}
                                disj_set = {orth_edges[b] for b in range(len(orth_edges)) if not ((assign >> b) & 1)}
                                impossible = False
                                forbid_vecs = set()
                                for a0, b0_t, c0 in itertools.combinations(range(4), 3):
                                    es = [(a0, b0_t), (a0, c0), (b0_t, c0)]
                                    zs = [e for e in es if G[e[0]][e[1]] == 0]
                                    if len(zs) == 3:
                                        if sum(1 for e in zs if e in ov_set) >= 2:
                                            impossible = True
                                            break
                                    elif len(zs) == 2 and all(e in ov_set for e in zs):
                                        msk_t = (1 << a0) | (1 << b0_t) | (1 << c0)
                                        for _, vec in odd_by_msk[msk_t]:
                                            if all(abs(vec[t]) == (1 if t in (a0, b0_t, c0) else 0) for t in range(4)):
                                                forbid_vecs.add(vec)
                                if impossible:
                                    continue
                                d0_e6_tot = 0
                                for (i, j) in disj_set:
                                    hits_k = 0
                                    for k_i in range(4):
                                        if k_i in (i, j):
                                            hits_k += 1
                                        elif (
                                            (G[i][k_i] != 0)
                                            or ((min(i, k_i), max(i, k_i)) in ov_set)
                                            or (G[j][k_i] != 0)
                                            or ((min(j, k_i), max(j, k_i)) in ov_set)
                                        ):
                                            hits_k += 1
                                    d0_e6_tot += 2 * hits_k * d0_e6
                                n_e6 = 2 * len(disj_set)
                                cm = [999] * 16
                                for k_m, vl in odd_by_msk.items():
                                    for q, vec in vl:
                                        if vec not in forbid_vecs and q < cm[k_m]:
                                            cm[k_m] = q
                                mA = list(base_A)
                                for idx in w_eval_idxs:
                                    w = w_list[idx]
                                    jw = jw_list[idx]
                                    allowed = [k_m for k_m in (1, 2, 4, 8, 7, 11, 13, 14) if k_m < (1 << jw)]
                                    mA[idx] = min(mA[idx], 2 * sum(1 for k_m in allowed if cm[k_m] <= w))
                                ab = p2.abel_sum(n_odd, dn, dd, mA)
                                mk = abel_m_int(n_odd, mA)
                                o3_cnt = 2 * sum(1 for k_m in (1, 2, 4, 8, 7, 11, 13, 14) if cm[k_m] <= 3)
                                se_agg = (3 * dn + 10 * dd) * (1 << (n_odd - 3)) if o3_cnt >= 8 else e4_unit
                                if not dedup_exact_mk_ok(ab, mk, n_odd, dn, dd, {4: m4, 6: n_e6}, d0_e4_tot + d0_e6_tot, se_agg):
                                    all_ok = False
                                    break
                            if not all_ok:
                                return False
    return True


def check_gram4_v5(n: int, a: int, s: Sequence[int], T: int, p: int) -> bool:
    """Full `SpecConeV5` 4x4 Gram certifier (`dedup_exact_mk_ok` + `normSq6_imp_E6` + `e4_sum_o5_imp_E6`
    + `orth3_pm1_overlap_nonternary` + `orth3_overlap2_sum_ternary_imp_E` + `O_5` coset `D_0`)."""
    if 4 * T < p or len(s) < 4 or s[2] > 7 or s[3] > 7:
        return False
    d0, d1, d2, d3 = s[0], s[1], s[2], s[3]
    if d0 * d1 * d2 * d3 > 1225:
        return False
    p_tail = 1
    for x in s[4:]:
        p_tail *= x
    det_min = (T + p_tail - 1) // p_tail
    if det_min > d0 * d1 * d2 * d3:
        return True
    dn, dd = esc.RIESZ_DELTA[n]
    n_odd = a if a % 2 == 1 else a - 1
    cu = p2.cum_k_bounds_core(a, s)
    w_list = list(range(3, n_odd + 1, 2))
    jw_list = [sum(1 for x in s if x <= w) for w in w_list]
    if 4 not in jw_list:
        return False
    w_eval_idxs = [idx for idx, (w, jw) in enumerate(zip(w_list, jw_list)) if 1 <= jw <= 4 and w <= 9]
    if not any(jw_list[idx] == 4 for idx in w_eval_idxs):
        return False
    w_eval_max = w_list[w_eval_idxs[-1]]
    ls = [0] + [esc.eig_l_int(j, p, T) for j in range(1, len(s) + 1)]
    base_A = [
        0 if jw == 0 else (min(cu[idx], esc.count_odd_spec_cone(s[:jw], ls[jw], w, T, p)) if jw != 4 and ls[jw] > 0 else cu[idx])
        for idx, (w, jw) in enumerate(zip(w_list, jw_list))
    ]
    diag = (d0, d1, d2, d3)
    safe_idx = [i for i in range(4) if diag[i] <= 5 or diag.count(diag[i]) == 1]
    d0_e4 = [((dn + (4 + diag[i]) * dd) << (n_odd - diag[i] - 3)) if (i in safe_idx and n_odd >= diag[i] + 3) else 0 for i in range(4)]
    d0_e4_w5 = ((dn + 9 * dd) << (n_odd - 8)) if n_odd >= 8 else 0
    d0_e6 = [((dn + (6 + diag[i]) * dd) << (n_odd - diag[i] - 5)) if (i in safe_idx and n_odd >= diag[i] + 5) else 0 for i in range(4)]
    e4_unit = (dn + 4 * dd) * (1 << (n_odd - 3))
    bnds = [[min(diag[i], (diag[i] + diag[j]) // 2 - 2) if i < j else 0 for j in range(4)] for i in range(4)]
    has_33 = d0 == 3 and d1 == 3
    has_333 = has_33 and d2 == 3

    for g01 in range(0, bnds[0][1] + 1):
        if d0 * d1 - g01 * g01 <= 0:
            continue
        for g02 in range(0, bnds[0][2] + 1):
            for g12 in range(-bnds[1][2], bnds[1][2] + 1):
                if g01 == 0 and g12 < 0:
                    continue
                c33 = p1.cof3(d0, d1, d2, g01, g02, g12)
                if c33 <= 0 or c33 * d3 < det_min:
                    continue
                for g03 in range(0, bnds[0][3] + 1):
                    if d2 == d3 and g03 < g02:
                        continue
                    for g13 in range(-bnds[1][3], bnds[1][3] + 1):
                        c22 = p1.cof3(d0, d1, d3, g01, g03, g13)
                        if c22 <= 0 or c22 * d2 < det_min:
                            continue
                        for g23 in range(-bnds[2][3], bnds[2][3] + 1):
                            c11 = p1.cof3(d0, d2, d3, g02, g03, g23)
                            if c11 <= 0 or c11 * d1 < det_min:
                                continue
                            c00 = p1.cof3(d1, d2, d3, g12, g13, g23)
                            if c00 <= 0 or c00 * d0 < det_min:
                                continue
                            c01 = g01 * (d2 * d3 - g23 * g23) - g12 * (g02 * d3 - g23 * g03) + g13 * (g02 * g23 - d2 * g03)
                            c02 = g01 * (g12 * d3 - g23 * g13) - d1 * (g02 * d3 - g23 * g03) + g13 * (g02 * g13 - g12 * g03)
                            c03 = g01 * (g12 * g23 - d2 * g13) - d1 * (g02 * g23 - d2 * g03) + g12 * (g02 * g13 - g12 * g03)
                            det = d0 * c00 - g01 * c01 + g02 * c02 - g03 * c03
                            if det < det_min:
                                continue
                            G = [[d0, g01, g02, g03], [g01, d1, g12, g13], [g02, g12, d2, g23], [g03, g13, g23, d3]]
                            b0 = math.isqrt((w_eval_max * c00) // det)
                            b1 = math.isqrt((w_eval_max * c11) // det)
                            b2 = math.isqrt((w_eval_max * c22) // det)
                            b3 = math.isqrt((w_eval_max * c33) // det)
                            odd_by_msk: Dict[int, List[Tuple[int, Tuple[int, int, int, int]]]] = {k: [] for k in (1, 2, 4, 8, 7, 11, 13, 14)}
                            e4_vecs: List[Tuple[int, int, int, int]] = []
                            e6_vecs: List[Tuple[int, int, int, int]] = []
                            bad = False
                            for x0 in range(-b0, b0 + 1):
                                for x1 in range(-b1, b1 + 1):
                                    for x2 in range(-b2, b2 + 1):
                                        for x3 in range(-b3, b3 + 1):
                                            if x0 < 0 or (x0 == 0 and (x1 < 0 or (x1 == 0 and (x2 < 0 or (x2 == 0 and x3 <= 0))))):
                                                continue
                                            q = (
                                                d0 * x0 * x0 + d1 * x1 * x1 + d2 * x2 * x2 + d3 * x3 * x3
                                                + 2 * (g01 * x0 * x1 + g02 * x0 * x2 + g03 * x0 * x3 + g12 * x1 * x2 + g13 * x1 * x3 + g23 * x2 * x3)
                                            )
                                            if q <= 2:
                                                bad = True
                                                break
                                            par = (x0 + x1 + x2 + x3) & 1
                                            if q == 4:
                                                e4_vecs.append((x0, x1, x2, x3))
                                                continue
                                            if par == 0:
                                                if q == 6:
                                                    e6_vecs.append((x0, x1, x2, x3))
                                                continue
                                            if q > w_eval_max:
                                                continue
                                            if q == 3 and (
                                                (x3 != 0 and d3 > 3)
                                                or (x3 == 0 and x2 != 0 and d2 > 3)
                                                or (x3 == 0 and x2 == 0 and x1 != 0 and d1 > 3)
                                                or d0 > 3
                                            ):
                                                bad = True
                                                break
                                            msk = (x0 & 1) | ((x1 & 1) << 1) | ((x2 & 1) << 2) | ((x3 & 1) << 3)
                                            odd_by_msk[msk].append((q, (x0, x1, x2, x3)))
                                        if bad:
                                            break
                                    if bad:
                                        break
                                if bad:
                                    break
                            if bad:
                                continue

                            def d0_for_e(vec: Tuple[int, int, int, int], d0_tbl: Sequence[int]) -> int:
                                s_d0 = 0
                                for ii in range(4):
                                    if d0_tbl[ii] and (G[ii][0] * vec[0] + G[ii][1] * vec[1] + G[ii][2] * vec[2] + G[ii][3] * vec[3]) != 0:
                                        s_d0 += d0_tbl[ii]
                                return s_d0

                            m4 = len(e4_vecs)
                            d0_e4_tot = sum(d0_for_e(ev, d0_e4) for ev in e4_vecs)
                            e4_o5_rules: List[Any] = []
                            for i_p in range(3):
                                for j_p in range(i_p + 1, 3):
                                    if diag[i_p] == 3 and diag[j_p] == 3 and abs(G[i_p][j_p]) == 1:
                                        sj = -G[i_p][j_p]
                                        for k_o in range(4):
                                            if k_o in (i_p, j_p) or diag[k_o] != 5:
                                                continue
                                            for sk in (1, -1):
                                                xv = [0, 0, 0, 0]
                                                xv[i_p] = 1
                                                xv[j_p] = sj
                                                xv[k_o] = sk
                                                cv = _canon_vec(tuple(xv))
                                                msk = (cv[0] & 1) | ((cv[1] & 1) << 1) | ((cv[2] & 1) << 2) | ((cv[3] & 1) << 3)
                                                if not any(vec == cv for _, vec in odd_by_msk.get(msk, [])):
                                                    continue
                                                w1 = 8 + 2 * sk * G[i_p][k_o]
                                                w2 = 8 + 2 * sj * sk * G[j_p][k_o]
                                                e1v = [0, 0, 0, 0]
                                                e1v[i_p] = 1
                                                e1v[k_o] = sk
                                                e2v = [0, 0, 0, 0]
                                                e2v[j_p] = sj
                                                e2v[k_o] = sk
                                                e4_o5_rules.append((cv, (w1, _canon_vec(tuple(e1v))), (w2, _canon_vec(tuple(e2v)))))

                            def eval_state(forbid_vecs: FrozenSet[Any], e4_extra: int, e6_set: FrozenSet[Any], d0_extra: int) -> bool:
                                cm = [999] * 16
                                cm_sub = {1: [999] * 16, 2: [999] * 16, 3: [999] * 16}
                                for k_m, vlist in odd_by_msk.items():
                                    for q, vec in vlist:
                                        if vec in forbid_vecs:
                                            continue
                                        if q < cm[k_m]:
                                            cm[k_m] = q
                                        if vec[3] == 0:
                                            if q < cm_sub[3][k_m]:
                                                cm_sub[3][k_m] = q
                                            if vec[2] == 0:
                                                if q < cm_sub[2][k_m]:
                                                    cm_sub[2][k_m] = q
                                                if vec[1] == 0 and q < cm_sub[1][k_m]:
                                                    cm_sub[1][k_m] = q
                                mA = list(base_A)
                                for idx in w_eval_idxs:
                                    w = w_list[idx]
                                    jw = jw_list[idx]
                                    allowed = [k_m for k_m in (1, 2, 4, 8, 7, 11, 13, 14) if k_m < (1 << jw)]
                                    csrc = cm_sub[jw] if jw < 4 else cm
                                    mA[idx] = min(mA[idx], 2 * sum(1 for k_m in allowed if csrc[k_m] <= w))
                                ab = p2.abel_sum(n_odd, dn, dd, mA)
                                mk = abel_m_int(n_odd, mA)
                                m4_eff = max(m4, e4_extra)
                                se_agg = 0
                                if has_333:
                                    o3_cnt = 2 * sum(1 for k_m in (1, 2, 4, 7) if cm_sub[3][k_m] <= 3)
                                    se_agg = (3 * dn + 10 * dd) * (1 << (n_odd - 3)) if o3_cnt >= 8 else e4_unit
                                d0_tot = d0_e4_tot + d0_extra + sum(d0_for_e(ev, d0_e6) for ev in e6_set)
                                if dedup_exact_mk_ok(ab, mk, n_odd, dn, dd, {4: m4_eff, 6: len(e6_set)}, d0_tot, se_agg):
                                    return True
                                if e4_vecs:
                                    for msk_u in (7, 11, 13, 14):
                                        q5s = [vec for q, vec in odd_by_msk[msk_u] if q == 5 and vec not in forbid_vecs]
                                        if len(q5s) == 1 and cm[msk_u] == 5:
                                            ux = q5s[0]
                                            hits = sum(1 for ex in e4_vecs if sum(ex[i] * G[i][j] * ux[j] for i in range(4) for j in range(4)) != 0)
                                            if hits > 0:
                                                if dedup_exact_mk_ok(ab, mk, n_odd, dn, dd, {4: m4_eff, 6: len(e6_set)}, d0_tot + hits * d0_e4_w5, se_agg):
                                                    if eval_state(forbid_vecs | {ux}, e4_extra, e6_set, d0_extra):
                                                        return True
                                return False

                            if has_333 and g01 == 0 and g02 == 0 and g12 == 0:
                                cm0 = [999] * 16
                                cm0_sub = {1: [999] * 16, 2: [999] * 16, 3: [999] * 16}
                                for k_m, vl in odd_by_msk.items():
                                    for q, vec in vl:
                                        if q < cm0[k_m]:
                                            cm0[k_m] = q
                                        if vec[3] == 0:
                                            if q < cm0_sub[3][k_m]:
                                                cm0_sub[3][k_m] = q
                                            if vec[2] == 0:
                                                if q < cm0_sub[2][k_m]:
                                                    cm0_sub[2][k_m] = q
                                                if vec[1] == 0 and q < cm0_sub[1][k_m]:
                                                    cm0_sub[1][k_m] = q
                                mA0 = list(base_A)
                                for idx in w_eval_idxs:
                                    w = w_list[idx]
                                    jw = jw_list[idx]
                                    allowed = [k_m for k_m in (1, 2, 4, 8, 7, 11, 13, 14) if k_m < (1 << jw)]
                                    csrc = cm0_sub[jw] if jw < 4 else cm0
                                    mA0[idx] = min(mA0[idx], 2 * sum(1 for k_m in allowed if csrc[k_m] <= w))
                                if dedup_exact_mk_ok(p2.abel_sum(n_odd, dn, dd, mA0), abel_m_int(n_odd, mA0), n_odd, dn, dd, {4: m4, 6: 4}, d0_e4_tot + 8 * d0_e6[0]):
                                    continue

                            if eval_state(frozenset(), 0, frozenset(), 0):
                                continue

                            e6_forbids: List[Tuple[Any, FrozenSet[Any]]] = []
                            for ev in e6_vecs:
                                fset = set()
                                for i in range(4):
                                    for sgn in (1, -1):
                                        cand = list(ev)
                                        cand[i] += sgn
                                        cv = _canon_vec(tuple(cand))
                                        msk = (cv[0] & 1) | ((cv[1] & 1) << 1) | ((cv[2] & 1) << 2) | ((cv[3] & 1) << 3)
                                        if msk in odd_by_msk:
                                            for q, vec in odd_by_msk[msk]:
                                                if vec == cv and q > diag[i] + 2:
                                                    fset.add(vec)
                                if fset:
                                    e6_forbids.append((ev, frozenset(fset)))

                            def solve_all_splits(fvecs: FrozenSet[Any], e4_x: int, e6_s: FrozenSet[Any], depth_e6: int = 3, use_e4o5: bool = True) -> bool:
                                if eval_state(fvecs, e4_x, e6_s, 0):
                                    return True
                                if use_e4o5:
                                    for cv, (w1, e1v), (w2, e2v) in e4_o5_rules:
                                        if cv in fvecs:
                                            continue
                                        if (w1 == 6 and e1v in e6_s) or (w2 == 6 and e2v in e6_s):
                                            continue
                                        if w1 == 6 or w2 == 6:
                                            if not solve_all_splits(fvecs | {cv}, e4_x, e6_s, depth_e6, False):
                                                continue
                                            ok1 = (
                                                solve_all_splits(fvecs, e4_x, e6_s | {e1v}, depth_e6, False)
                                                if w1 == 6
                                                else (solve_all_splits(fvecs, max(e4_x, 1), e6_s, depth_e6, False) if w1 == 4 else False)
                                            )
                                            if not ok1:
                                                continue
                                            ok2 = (
                                                solve_all_splits(fvecs, e4_x, e6_s | {e2v}, depth_e6, False)
                                                if w2 == 6
                                                else (solve_all_splits(fvecs, max(e4_x, 1), e6_s, depth_e6, False) if w2 == 4 else False)
                                            )
                                            if ok2:
                                                return True

                                def tree(idx_e: int, fv: FrozenSet[Any], e4v: int, e6v: FrozenSet[Any], dp: int) -> bool:
                                    if eval_state(fv, e4v, e6v, 0):
                                        return True
                                    if dp <= 0 or idx_e >= len(e6_forbids):
                                        return False
                                    ev, fset = e6_forbids[idx_e]
                                    if ev in e6v or fset.issubset(fv):
                                        return tree(idx_e + 1, fv, e4v, e6v, dp)
                                    return tree(idx_e + 1, fv, e4v, e6v | {ev}, dp - 1) and tree(idx_e + 1, fv | fset, e4v, e6v, dp - 1)

                                return tree(0, fvecs, e4_x, e6_s, depth_e6)

                            if solve_all_splits(frozenset(), 0, frozenset(), depth_e6=4):
                                continue

                            orth_pairs = [(i, j) for i in range(3) for j in range(i + 1, 3) if diag[i] == 3 and diag[j] == 3 and G[i][j] == 0]
                            killed = False
                            if has_333:
                                z_cnt = (g01 == 0) + (g02 == 0) + (g12 == 0)
                                pm1_cnt = (abs(g01) == 1) + (abs(g02) == 1) + (abs(g12) == 1)
                                if z_cnt == 2 and pm1_cnt == 1:
                                    (u1, v1), (u2, v2) = orth_pairs

                                    def pair_e6(a_i: int, b_i: int) -> FrozenSet[Any]:
                                        p1v = [0, 0, 0, 0]
                                        p1v[a_i] = 1
                                        p1v[b_i] = 1
                                        p2v = [0, 0, 0, 0]
                                        p2v[a_i] = 1
                                        p2v[b_i] = -1
                                        return frozenset([_canon_vec(tuple(p1v)), _canon_vec(tuple(p2v))])

                                    f_c7 = frozenset(vec for _, vec in odd_by_msk[7] if vec[3] == 0 and abs(vec[0]) == 1 and abs(vec[1]) == 1 and abs(vec[2]) == 1)
                                    if (
                                        solve_all_splits(frozenset(), 0, pair_e6(u1, v1), 3)
                                        and solve_all_splits(frozenset(), 0, pair_e6(u2, v2), 3)
                                        and solve_all_splits(f_c7, 0, frozenset(), 3)
                                    ):
                                        killed = True
                            if killed:
                                continue

                            for (i_p, j_p) in orth_pairs:
                                p1v = [0, 0, 0, 0]
                                p1v[i_p] = 1
                                p1v[j_p] = 1
                                p2v = [0, 0, 0, 0]
                                p2v[i_p] = 1
                                p2v[j_p] = -1
                                e6_A = frozenset([_canon_vec(tuple(p1v)), _canon_vec(tuple(p2v))])
                                if not solve_all_splits(frozenset(), 0, e6_A, 3):
                                    continue
                                b_rules: List[Any] = []
                                f_impos = set()
                                for k_o in range(4):
                                    if k_o in (i_p, j_p) or diag[k_o] != 5:
                                        continue
                                    for s1 in (1, -1):
                                        for s2 in (1, -1):
                                            xv = [0, 0, 0, 0]
                                            xv[i_p] = 1
                                            xv[j_p] = s1
                                            xv[k_o] = s2
                                            cv = _canon_vec(tuple(xv))
                                            msk = (cv[0] & 1) | ((cv[1] & 1) << 1) | ((cv[2] & 1) << 2) | ((cv[3] & 1) << 3)
                                            if not any(vec == cv for _, vec in odd_by_msk.get(msk, [])):
                                                continue
                                            w_e0 = 8 + 2 * s2 * G[i_p][k_o]
                                            w_e1 = 8 + 2 * s1 * s2 * G[j_p][k_o]
                                            can_c1 = w_e0 == 4
                                            can_c2 = w_e1 == 4
                                            can_c3 = w_e0 <= 6 and w_e1 <= 6
                                            if not (can_c1 or can_c2 or can_c3):
                                                f_impos.add(cv)
                                            else:
                                                e0v = [0, 0, 0, 0]
                                                e0v[i_p] = 1
                                                e0v[k_o] = s2
                                                e1v = [0, 0, 0, 0]
                                                e1v[j_p] = s1
                                                e1v[k_o] = s2
                                                b_rules.append((cv, can_c1 or can_c2, can_c3, frozenset([_canon_vec(tuple(e0v)), _canon_vec(tuple(e1v))])))

                                def solve_b(r_idx: int, fv: FrozenSet[Any], e4_x: int, e6_s: FrozenSet[Any]) -> bool:
                                    if solve_all_splits(fv, e4_x, e6_s, 3):
                                        return True
                                    if r_idx >= len(b_rules):
                                        return False
                                    cv, has_e4, has_e6_pair, e6_pair = b_rules[r_idx]
                                    if not solve_b(r_idx + 1, fv | {cv}, e4_x, e6_s):
                                        return False
                                    if has_e4 and not solve_b(r_idx + 1, fv, max(e4_x, 1), e6_s):
                                        return False
                                    if has_e6_pair and not solve_b(r_idx + 1, fv, e4_x, e6_s | e6_pair):
                                        return False
                                    return True

                                if solve_b(0, frozenset(f_impos), 0, frozenset()):
                                    killed = True
                                    break
                            if killed:
                                continue
                            return False
    return True


def check_gram5_sym_v5(n: int, a: int, s: Sequence[int], T: int, p: int, max_nodes: int = 250000) -> Tuple[bool, int]:
    """6x-symmetry-broken Schur-complement `5x5` Gram minor `G_5` certifier (`exactGram5_surplus`)."""
    if 4 * T < p or len(s) < 5:
        return False, 0
    s5 = (s[0], s[1], s[2], s[3], s[4])
    if s5 not in ((3, 3, 5, 7, 7), (3, 3, 7, 7, 7), (3, 3, 5, 5, 7), (3, 3, 3, 5, 7), (3, 5, 5, 7, 7)):
        return False, 0
    d0, d1, d2, d3, d4 = s5
    prod5 = d0 * d1 * d2 * d3 * d4
    p_tail = 1
    for x in s[5:]:
        p_tail *= x
    det_min = (T + p_tail - 1) // p_tail
    if det_min > prod5:
        return True, 0
    if s5 == (3, 5, 5, 7, 7) and det_min * 100 < prod5 * 54:
        return False, 0
    if det_min * 100 < prod5 * 42:
        return False, 0
    dn, dd = esc.RIESZ_DELTA[n]
    n_odd = a if a % 2 == 1 else a - 1
    cu = p2.cum_k_bounds_core(a, s)
    w_list = list(range(3, n_odd + 1, 2))
    jw_list = [sum(1 for x in s if x <= w) for w in w_list]
    if 5 not in jw_list:
        return False, 0
    w_eval_idxs = [idx for idx, (w, jw) in enumerate(zip(w_list, jw_list)) if 1 <= jw <= 5 and w <= 7]
    if not any(jw_list[idx] == 5 for idx in w_eval_idxs):
        return False, 0
    w_eval_max = w_list[w_eval_idxs[-1]]
    ls = [0] + [esc.eig_l_int(j, p, T) for j in range(1, len(s) + 1)]
    base_A = [
        0 if jw == 0 else (min(cu[idx], esc.count_odd_spec_cone(s[:jw], ls[jw], w, T, p)) if jw != 5 and ls[jw] > 0 else cu[idx])
        for idx, (w, jw) in enumerate(zip(w_list, jw_list))
    ]
    diag = s5
    safe_idx = [i for i in range(5) if diag[i] <= 5 or diag.count(diag[i]) == 1]
    d0_e4 = [((dn + (4 + diag[i]) * dd) << (n_odd - diag[i] - 3)) if (i in safe_idx and n_odd >= diag[i] + 3) else 0 for i in range(5)]
    d0_e6 = [((dn + (6 + diag[i]) * dd) << (n_odd - diag[i] - 5)) if (i in safe_idx and n_odd >= diag[i] + 5) else 0 for i in range(5)]
    bnds = [[min(diag[i], (diag[i] + diag[j]) // 2 - 2) if i < j else 0 for j in range(5)] for i in range(5)]
    odd_masks_5 = [m for m in range(1, 32) if bin(m).count("1") % 2 == 1]
    det4_min = (det_min + d4 - 1) // d4
    sym23 = d2 == d3
    sym34 = d3 == d4
    g5_checked = 0

    for g01 in range(0, bnds[0][1] + 1):
        if (d0 * d1 - g01 * g01) * d2 * d3 * d4 < det_min:
            continue
        for g02 in range(0, bnds[0][2] + 1):
            for g12 in range(-bnds[1][2], bnds[1][2] + 1):
                if g01 == 0 and g12 < 0:
                    continue
                c33 = p1.cof3(d0, d1, d2, g01, g02, g12)
                if c33 <= 0 or c33 * d3 * d4 < det_min:
                    continue
                for g03 in range(g02 if sym23 else 0, bnds[0][3] + 1):
                    g13_lo = g12 if (sym23 and g03 == g02) else -bnds[1][3]
                    for g13 in range(g13_lo, bnds[1][3] + 1):
                        c22 = p1.cof3(d0, d1, d3, g01, g03, g13)
                        if c22 <= 0 or c22 * d2 * d4 < det_min:
                            continue
                        for g23 in range(-bnds[2][3], bnds[2][3] + 1):
                            G4 = [[d0, g01, g02, g03], [g01, d1, g12, g13], [g02, g12, d2, g23], [g03, g13, g23, d3]]
                            det4, adj4 = _adjugate_sym4(G4)
                            if det4 < det4_min:
                                continue
                            if adj4[0][0] <= 0 or adj4[1][1] <= 0 or adj4[2][2] <= 0 or adj4[3][3] <= 0:
                                continue
                            q_lim = d4 * det4 - det_min
                            a00, a01, a02, a03 = adj4[0]
                            a11, a12, a13 = adj4[1][1], adj4[1][2], adj4[1][3]
                            a22, a23 = adj4[2][2], adj4[2][3]
                            a33 = adj4[3][3]
                            for g04 in range(g03 if sym34 else 0, bnds[0][4] + 1):
                                if d0 * d4 - g04 * g04 <= 0:
                                    continue
                                g14_lo = g13 if (sym34 and g04 == g03) else -bnds[1][4]
                                for g14 in range(g14_lo, bnds[1][4] + 1):
                                    if p1.cof3(d0, d1, d4, g01, g04, g14) * d2 * d3 < det_min:
                                        continue
                                    for g24 in range(-bnds[2][4], bnds[2][4] + 1):
                                        if p1.cof3(d0, d2, d4, g02, g04, g24) * d1 * d3 < det_min:
                                            continue
                                        if p1.cof3(d1, d2, d4, g12, g14, g24) * d0 * d3 < det_min:
                                            continue
                                        C_q = a00 * g04 * g04 + a11 * g14 * g14 + a22 * g24 * g24 + 2 * (a01 * g04 * g14 + a02 * g04 * g24 + a12 * g14 * g24)
                                        B_q = a03 * g04 + a13 * g14 + a23 * g24
                                        disc = B_q * B_q - a33 * (C_q - q_lim)
                                        if disc < 0:
                                            continue
                                        sq = math.isqrt(disc)
                                        x_lo = max(-bnds[3][4], math.ceil((-B_q - sq) / a33))
                                        x_hi = min(bnds[3][4], math.floor((-B_q + sq) / a33))
                                        for g34 in range(x_lo, x_hi + 1):
                                            det5 = d4 * det4 - (a33 * g34 * g34 + 2 * B_q * g34 + C_q)
                                            if det5 < det_min:
                                                continue
                                            g5_checked += 1
                                            if g5_checked > max_nodes:
                                                return False, g5_checked
                                            G5 = [
                                                [d0, g01, g02, g03, g04],
                                                [g01, d1, g12, g13, g14],
                                                [g02, g12, d2, g23, g24],
                                                [g03, g13, g23, d3, g34],
                                                [g04, g14, g24, g34, d4],
                                            ]
                                            cofs = [0, 0, 0, 0, det4]
                                            ok_pd = True
                                            for k_i in range(4):
                                                ck = _det_bareiss([[G5[i][j] for j in range(5) if j != k_i] for i in range(5) if i != k_i])
                                                if ck <= 0 or ck * diag[k_i] < det_min:
                                                    ok_pd = False
                                                    break
                                                cofs[k_i] = ck
                                            if not ok_pd:
                                                continue
                                            b0, b1, b2, b3, b4 = [math.isqrt((w_eval_max * cofs[k_i]) // det5) for k_i in range(5)]
                                            cm = [999] * 32
                                            cm[1], cm[2], cm[4], cm[8], cm[16] = d0, d1, d2, d3, d4
                                            cm_sub = {1: [999] * 32, 2: [999] * 32, 3: [999] * 32, 4: [999] * 32}
                                            for jw_k in range(1, 5):
                                                for ii in range(jw_k):
                                                    cm_sub[jw_k][1 << ii] = diag[ii]
                                            m4 = 0
                                            d0_sum = 0
                                            bad = False
                                            for x0 in range(0, b0 + 1):
                                                for x1 in range(0 if x0 == 0 else -b1, b1 + 1):
                                                    for x2 in range(0 if (x0 == 0 and x1 == 0) else -b2, b2 + 1):
                                                        for x3 in range(0 if (x0 == 0 and x1 == 0 and x2 == 0) else -b3, b3 + 1):
                                                            for x4 in range(1 if (x0 == 0 and x1 == 0 and x2 == 0 and x3 == 0) else -b4, b4 + 1):
                                                                q = (
                                                                    d0 * x0 * x0 + d1 * x1 * x1 + d2 * x2 * x2 + d3 * x3 * x3 + d4 * x4 * x4
                                                                    + 2 * (
                                                                        g01 * x0 * x1 + g02 * x0 * x2 + g03 * x0 * x3 + g04 * x0 * x4
                                                                        + g12 * x1 * x2 + g13 * x1 * x3 + g14 * x1 * x4
                                                                        + g23 * x2 * x3 + g24 * x2 * x4 + g34 * x3 * x4
                                                                    )
                                                                )
                                                                if q <= 2:
                                                                    bad = True
                                                                    break
                                                                if q == 4:
                                                                    m4 += 1
                                                                    for ii in range(5):
                                                                        if d0_e4[ii] and (G5[ii][0] * x0 + G5[ii][1] * x1 + G5[ii][2] * x2 + G5[ii][3] * x3 + G5[ii][4] * x4) != 0:
                                                                            d0_sum += d0_e4[ii]
                                                                    continue
                                                                if q > w_eval_max or ((x0 + x1 + x2 + x3 + x4) & 1) == 0:
                                                                    continue
                                                                if q == 3 and (
                                                                    (x4 != 0 and d4 > 3)
                                                                    or (x4 == 0 and x3 != 0 and d3 > 3)
                                                                    or (x4 == 0 and x3 == 0 and x2 != 0 and d2 > 3)
                                                                    or (x4 == 0 and x3 == 0 and x2 == 0 and x1 != 0 and d1 > 3)
                                                                    or d0 > 3
                                                                ):
                                                                    bad = True
                                                                    break
                                                                msk = (x0 & 1) | ((x1 & 1) << 1) | ((x2 & 1) << 2) | ((x3 & 1) << 3) | ((x4 & 1) << 4)
                                                                if q < cm[msk]:
                                                                    cm[msk] = q
                                                                if x4 == 0:
                                                                    if q < cm_sub[4][msk]:
                                                                        cm_sub[4][msk] = q
                                                                    if x3 == 0:
                                                                        if q < cm_sub[3][msk]:
                                                                            cm_sub[3][msk] = q
                                                                        if x2 == 0:
                                                                            if q < cm_sub[2][msk]:
                                                                                cm_sub[2][msk] = q
                                                                            if x1 == 0 and q < cm_sub[1][msk]:
                                                                                cm_sub[1][msk] = q
                                                            if bad:
                                                                break
                                                        if bad:
                                                            break
                                                    if bad:
                                                        break
                                                if bad:
                                                    break
                                            if bad:
                                                continue
                                            mA = list(base_A)
                                            for idx in w_eval_idxs:
                                                w = w_list[idx]
                                                jw = jw_list[idx]
                                                allowed = [k_m for k_m in odd_masks_5 if k_m < (1 << jw)]
                                                csrc = cm_sub[jw] if jw < 5 else cm
                                                mA[idx] = min(mA[idx], 2 * sum(1 for k_m in allowed if csrc[k_m] <= w))
                                            abA = p2.abel_sum(n_odd, dn, dd, mA)
                                            mkA = abel_m_int(n_odd, mA)
                                            if dedup_exact_mk_ok(abA, mkA, n_odd, dn, dd, {4: m4}, d0_sum):
                                                continue
                                            if d0 == 3 and d1 == 3 and g01 == 0:
                                                ok_A = dedup_exact_mk_ok(abA, mkA, n_odd, dn, dd, {4: m4, 6: 2}, d0_sum + 4 * d0_e6[0])
                                                ok_B1 = dedup_exact_mk_ok(abA, mkA, n_odd, dn, dd, {4: max(m4, 1)}, d0_sum)
                                                if ok_A and ok_B1 and cm[7] > 5:
                                                    continue
                                            return False, g5_checked
    return True, g5_checked


def _solve_cell_v5_worker(args: Tuple[int, int, int, int]) -> Tuple[int, int, int, int, int, int, int, int, List[Tuple[int, List[int]]]]:
    n, r, a, v4 = args
    dn, dd = esc.RIESZ_DELTA[n]
    n_odd = a if a % 2 == 1 else a - 1
    rhs = dn * (1 << n_odd)
    profs = p2.gen_profiles(r, a)
    surv = []
    best_p = 0
    for p, s in profs:
        cu = p2.cum_k_bounds_core(a, s)
        if p2.abel_sum(n_odd, dn, dd, cu) <= rhs or p2.check_seq_rr(n, a, s, None) or p1.check_333_branch_b(n, a, s, 0, p):
            continue
        surv.append((p, s, cu))
        if p > best_p:
            best_p = p
    if best_p == 0:
        return (n, r, a, v4, 0, 0, 0, 0, [])
    p4 = (best_p + 3) // 4
    lo = min(p4, v4)
    hi = v4
    surv.sort(key=lambda x: -x[0])
    max_g5_nodes = 0
    g5_profs_used = set()

    def refuted(p: int, s: Sequence[int], cu: Sequence[int], mid: int, record: bool = False) -> bool:
        nonlocal max_g5_nodes
        if p1.check_333_branch_b(n, a, s, mid, p):
            return True
        if 4 * mid < p:
            return p2.check_seq_rr(n, a, s, mid)
        ls = [0] + [esc.eig_l_int(j, p, mid) for j in range(1, r + 1)]
        md0 = [
            0 if (jw := sum(1 for x in s if x <= w)) == 0 else (cu[idx] if ls[jw] == 0 else min(cu[idx], esc.count_odd_spec_cone(s[:jw], ls[jw], w, mid, p)))
            for idx, w in enumerate(range(3, n_odd + 1, 2))
        ]
        if p2.abel_sum(n_odd, dn, dd, md0) <= rhs:
            return True
        if check_gram3_v5(n, a, s, mid, p):
            return True
        if check_gram4_3333_v5(n, a, s, mid, p):
            return True
        if check_gram4_v5(n, a, s, mid, p):
            return True
        md = [
            0 if (jw := sum(1 for x in s if x <= w)) == 0 else (cu[idx] if ls[jw] == 0 else min(cu[idx], p2.count_odd_mode(s[:jw], ls[jw], w, mid, p, "V3", cap_limit=cu[idx])))
            for idx, w in enumerate(range(3, n_odd + 1, 2))
        ]
        if p2.abel_sum(n_odd, dn, dd, md) <= rhs:
            return True
        ok5, gn = check_gram5_sym_v5(n, a, s, mid, p)
        if gn > max_g5_nodes:
            max_g5_nodes = gn
        if ok5:
            if record:
                g5_profs_used.add(tuple(s))
            return True
        return p2.check_seq_rr(n, a, s, mid)

    while lo < hi:
        mid = (lo + hi) // 2
        ok = True
        for p, s, cu in surv:
            if p <= mid:
                break
            if not refuted(p, s, cu, mid):
                ok = False
                break
        if ok:
            hi = mid
        else:
            lo = mid + 1
    max_g5_at_lo = 0
    g5_profs_used.clear()
    for p, s, cu in surv:
        if p <= lo:
            break
        max_g5_nodes = 0
        refuted(p, s, cu, lo, record=True)
        if max_g5_nodes > max_g5_at_lo:
            max_g5_at_lo = max_g5_nodes
    bns: List[Tuple[int, List[int]]] = []
    if lo > 0:
        for p, s, cu in surv:
            if p <= lo - 1:
                break
            if not refuted(p, s, cu, lo - 1):
                bns.append((p, list(s)))
                if len(bns) >= 3:
                    break
    return (n, r, a, v4, lo, p4, max_g5_at_lo, len(g5_profs_used), bns)


# Verified precomputed SpecConeV5 caps (reproducible via `--recompute-v5`)
PRECOMPUTED_V5_CAPS: Dict[Tuple[int, int, int], int] = {
    # Inherit all V4 improvements first, then override with V5 improvements:
    **p1.PRECOMPUTED_V4_CAPS,
    # n = 17 (k = 18)
    (17, 6, 14): 26874, (17, 6, 15): 29761, (17, 6, 16): 33076, (17, 6, 17): 37486,
    (17, 7, 15): 440779, (17, 7, 16): 496126, (17, 7, 17): 562276,
    # n = 18 (k = 19)
    (18, 6, 13): 21533, (18, 6, 14): 21533, (18, 6, 15): 24352,
    (18, 6, 16): 24352, (18, 6, 17): 27599, (18, 6, 18): 31213,
    (18, 7, 15): 335020, (18, 7, 16): 365271, (18, 7, 17): 413973, (18, 7, 18): 530605,
    # n = 19 (k = 20)
    (19, 6, 13): 20090, (19, 6, 14): 20090, (19, 6, 15): 20090, (19, 6, 16): 20090,
    (19, 6, 17): 22492, (19, 6, 18): 22492, (19, 6, 19): 25138,
    (19, 7, 15): 303708, (19, 7, 16): 315901, (19, 7, 17): 344202, (19, 7, 18): 382348, (19, 7, 19): 427330,
    # n = 20 (k = 21)
    (20, 6, 13): 19142, (20, 6, 14): 19142, (20, 6, 15): 19142, (20, 6, 16): 19142,
    (20, 6, 17): 20778, (20, 6, 18): 20778, (20, 6, 19): 23223, (20, 6, 20): 23223,
    (20, 7, 15): 287117, (20, 7, 16): 287117, (20, 7, 17): 325399,
    (20, 7, 18): 353224, (20, 7, 19): 394779, (20, 7, 20): 441224,
}

# Realistic <$1.50 Sailbox 8v CPU burst targets (`r = 5` on k=18, 19 + `(6, 11)` on k=19)
SAILBOX_BUDGET_CAPS: Dict[Tuple[int, int, int], int] = {
    # k = 18 (n = 17): ~$0.66-$1.05 on Sailbox 8v (r = 5, a = 9..15)
    (17, 5, 9): 864, (17, 5, 10): 1034, (17, 5, 11): 1199, (17, 5, 12): 1249,
    (17, 5, 13): 1399, (17, 5, 14): 1499, (17, 5, 15): 1639,
    # k = 19 (n = 18): ~$0.42-$0.78 on Sailbox 8v (r = 5, a = 11..14 + (6, 11) fast path!)
    (18, 5, 11): 899, (18, 5, 12): 999, (18, 5, 13): 1049, (18, 5, 14): 1099,
    (18, 6, 11): 19199,
    # k = 20, 21: (6, 11) already 18,622 / 17,136 via SpecConeV4 (and 19,199 via W16HighR6);
    # optional $0.35-$0.60 Sailbox (6, 11) peel to 16,999 (n=19) / 15,999 (n=20) if binding:
    (19, 6, 11): 16999,
    (20, 6, 11): 15999,
}


# ==============================================================================
# 2. Mandatory Adversarial Soundness Audit (`--verify-soundness`)
# ==============================================================================


def run_v5_soundness_audit(trials: int = 2600, seed: int = 20261216) -> Dict[str, Any]:
    """Adversarial soundness verification of ALL SpecConeV5 theorems across >=2,500 positive injective speed vectors."""
    rng = random.Random(seed)
    tested = 0
    viols = {
        "dedup_exact_mk": 0,
        "normSq6_imp_E6": 0,
        "orth3_ov2_imp_E": 0,
        "orth3_pm1_nontern": 0,
        "e4_sum_o5_imp_E6": 0,
        "orth4_4disj_ovD0": 0,
        "o5_unique_supp": 0,
    }
    hits = {k: 0 for k in viols}

    for trial in range(trials):
        a = rng.choice([6, 7, 8, 9])
        if trial % 2 == 0:
            base = rng.sample(range(1, 14), 4)
            s_set = set(base)
            for _ in range(25):
                if len(s_set) >= a:
                    break
                x, y = rng.sample(list(s_set), 2)
                cand = x + y if rng.random() < 0.7 else abs(x - y)
                if cand > 0:
                    s_set.add(cand)
            if len(s_set) < a:
                continue
            v = sorted(list(s_set))[:a]
        else:
            v = sorted(rng.sample(range(1, 24 if a <= 7 else 36), a))
        m1 = a // 2
        m2 = a - m1
        left: Dict[int, List[Tuple[int, ...]]] = {}
        for t in itertools.product((-1, 0, 1), repeat=m1):
            left.setdefault(sum(x * y for x, y in zip(t, v[:m1])), []).append(t)
        O_vecs: List[Tuple[int, Tuple[int, ...]]] = []
        E_vecs: List[Tuple[int, Tuple[int, ...]]] = []
        for t2 in itertools.product((-1, 0, 1), repeat=m2):
            d2 = sum(x * y for x, y in zip(t2, v[m1:]))
            for t1 in left.get(-d2, ()):
                vec = t1 + t2
                w = sum(abs(x) for x in vec)
                if w == 0:
                    continue
                if w % 2 == 1:
                    O_vecs.append((w, vec))
                else:
                    E_vecs.append((w, vec))
        if not O_vecs:
            continue
        tested += 1

        by_supp: Dict[Tuple[int, ...], List[Tuple[int, Tuple[int, ...]]]] = {}
        for w, vec in O_vecs:
            sup = tuple(i for i, c in enumerate(vec) if c != 0)
            by_supp.setdefault(sup, []).append((w, vec))
        for sup, lst in by_supp.items():
            if len(sup) <= 5:
                hits["o5_unique_supp"] += 1
                if len(lst) > 2:
                    viols["o5_unique_supp"] += 1

        K: List[Tuple[int, Tuple[int, ...]]] = []
        for lst in by_supp.values():
            w0, x0 = lst[0]
            K.append((w0, x0))
            K.append((w0, tuple(-c for c in x0)))

        E_pos_by_w: Dict[int, List[Tuple[int, ...]]] = {4: [], 6: [], 8: []}
        seen_e = set()
        for w, e in E_vecs:
            if w in E_pos_by_w:
                key = min(e, tuple(-c for c in e))
                if key not in seen_e:
                    seen_e.add(key)
                    E_pos_by_w[w].append(key)

        k_supps_5 = [(lst[0][0], lst[0][1]) for sup, lst in by_supp.items() if len(sup) <= 5][:6]

        # 1. Exact (S_K, M_K) per-weight E-exclusion inequality
        for n in (17, 20):
            dn, dd = esc.RIESZ_DELTA[n]
            delta = dn / dd
            S_O = sum((delta + w) / (2 ** w) for w, _ in O_vecs)
            S_E = sum((delta + w) / (2 ** w) for w, _ in E_vecs)
            S_K = sum((delta + w) / (2 ** w) for w, _ in K)
            M_K = sum(1.0 / (2 ** w) for w, _ in K)
            if M_K <= 2.0 and S_K + 4.0 * M_K <= 2.0 * (delta + 4.0):
                hits["dedup_exact_mk"] += 1
                rhs = S_K
                for we in (4, 6, 8):
                    for e in E_pos_by_w[we]:
                        d0_e = sum((delta + we + wi) / (2 ** wi) for wi, hi in k_supps_5 if sum(a1 * b1 for a1, b1 in zip(e, hi)) != 0) * 2.0
                        rhs += (1.0 / (2 ** we)) * (S_K + we * M_K - 2.0 * (delta + we) - d0_e)
                if S_O - S_E > rhs + 1e-11:
                    viols["dedup_exact_mk"] += 1

        o3_pos = [lst[0][1] for sup, lst in by_supp.items() if len(sup) == 3][:12]
        o5_pos = [lst[0][1] for sup, lst in by_supp.items() if len(sup) == 5][:12]

        # 2. normSq_six_sum_odd_ternary_imp_E6
        odd_pool = [(3, x) for x in o3_pos[:6]] + [(5, x) for x in o5_pos[:6]]
        for idx1 in range(len(odd_pool)):
            for idx2 in range(idx1 + 1, len(odd_pool)):
                _, u1 = odd_pool[idx1]
                _, u2 = odd_pool[idx2]
                for sgn in (1, -1):
                    wvec = tuple(a1 + sgn * b1 for a1, b1 in zip(u1, u2))
                    if sum(c * c for c in wvec) != 6:
                        continue
                    w_tern = all(abs(c) <= 1 for c in wvec)
                    for wk, hk in odd_pool:
                        for sk in (1, -1):
                            x = tuple(hk[t] + sk * wvec[t] for t in range(a))
                            if all(abs(c) <= 1 for c in x) and sum(c * c for c in x) > wk + 2:
                                hits["normSq6_imp_E6"] += 1
                                if not w_tern:
                                    viols["normSq6_imp_E6"] += 1

        # 3 & 4. orth3_pm1_overlap_nonternary & orth3_overlap2_sum_ternary_imp_E
        for h0, h1 in itertools.combinations(o3_pos, 2):
            dot01 = sum(x * y for x, y in zip(h0, h1))
            if dot01 == 0:
                s0 = {i for i, c in enumerate(h0) if c}
                s1 = {i for i, c in enumerate(h1) if c}
                if len(s0 & s1) != 2:
                    continue
                for h2 in o3_pos:
                    if h2 == h0 or h2 == h1:
                        continue
                    if sum(x * y for x, y in zip(h0, h2)) == 0 and abs(sum(x * y for x, y in zip(h1, h2))) == 1:
                        s2 = {i for i, c in enumerate(h2) if c}
                        if len(s0 & s2) == 2:
                            hits["orth3_pm1_nontern"] += 1
                            for s1_s, s2_s in [(1, 1), (1, -1), (-1, 1), (-1, -1)]:
                                x = tuple(h0[t] + s1_s * h1[t] + s2_s * h2[t] for t in range(a))
                                if all(abs(c) <= 1 for c in x):
                                    viols["orth3_pm1_nontern"] += 1
                for y in o5_pos:
                    for s1_s in (1, -1):
                        for s2_s in (1, -1):
                            x = tuple(h0[t] + s1_s * h1[t] + s2_s * y[t] for t in range(a))
                            if all(abs(c) <= 1 for c in x):
                                hits["orth3_ov2_imp_E"] += 1
                                e0 = tuple(h0[t] + s2_s * y[t] for t in range(a))
                                e1 = tuple(s1_s * h1[t] + s2_s * y[t] for t in range(a))
                                ok = (
                                    (all(abs(c) <= 1 for c in e0) and sum(abs(c) for c in e0) <= 4)
                                    or (all(abs(c) <= 1 for c in e1) and sum(abs(c) for c in e1) <= 4)
                                    or (
                                        all(abs(c) <= 1 for c in e0)
                                        and all(abs(c) <= 1 for c in e1)
                                        and sum(abs(c) for c in e0) <= 6
                                        and sum(abs(c) for c in e1) <= 6
                                    )
                                )
                                if not ok:
                                    viols["orth3_ov2_imp_E"] += 1
            elif abs(dot01) == 1:
                # 5. e4_sum_o5_ternary_imp_E6
                h1s = h1 if dot01 == -1 else tuple(-x for x in h1)
                for h3 in o5_pos[:8]:
                    for s3 in (1, -1):
                        x = tuple(h0[i] + h1s[i] + s3 * h3[i] for i in range(a))
                        if all(abs(c) <= 1 for c in x):
                            hits["e4_sum_o5_imp_E6"] += 1
                            e1 = tuple(h0[i] + s3 * h3[i] for i in range(a))
                            e2 = tuple(h1s[i] + s3 * h3[i] for i in range(a))
                            if not (all(abs(c) <= 1 for c in e1) or all(abs(c) <= 1 for c in e2)):
                                viols["e4_sum_o5_imp_E6"] += 1

        # 6. orth4_at_least_four_disjoint_pairs + overlap-propagated D_0
        if len(o3_pos) >= 4:
            for quad in itertools.combinations(o3_pos[:8], 4):
                if all(sum(x * y for x, y in zip(quad[i], quad[j])) == 0 for i in range(4) for j in range(i + 1, 4)):
                    hits["orth4_4disj_ovD0"] += 1
                    sups = [{t for t, c in enumerate(q) if c} for q in quad]
                    disj_pairs = [(i, j) for i in range(4) for j in range(i + 1, 4) if sups[i].isdisjoint(sups[j])]
                    if len(disj_pairs) < 4:
                        viols["orth4_4disj_ovD0"] += 1
                    ov_pairs = {(i, j) for i in range(4) for j in range(i + 1, 4) if not sups[i].isdisjoint(sups[j])}
                    for (i, j) in disj_pairs:
                        s_e = sups[i] | sups[j]
                        for k_i in range(4):
                            pred_ov = (k_i in (i, j)) or ((min(i, k_i), max(i, k_i)) in ov_pairs) or ((min(j, k_i), max(j, k_i)) in ov_pairs)
                            if pred_ov and s_e.isdisjoint(sups[k_i]):
                                viols["orth4_4disj_ovD0"] += 1
                    break

    return {
        "tested_vectors": tested,
        "hits": hits,
        "violations": viols,
        "total_violations": sum(viols.values()),
    }


# ==============================================================================
# 3. Read-Only `enum_search.rs` `u < a` Cliff Quantitative Analysis (`--xray`)
# ==============================================================================


def analyze_genum_cliff() -> List[Dict[str, Any]]:
    """Quantify `CandTable` bucket sizes & branching cliff in `tools/genum/src/enum_search.rs`."""
    def bucket_size(ell: int, u: int, w: int, k_new: int) -> int:
        k_old = w - k_new
        if k_old == 0:
            return 1
        if k_old > u:
            return 0
        if ell == 1:
            return (k_old // 2) + 1
        return math.comb(u, k_old) * (1 << (k_old - 1))

    cases = [
        ("fast_a11", 11, [3, 3, 5, 7, 7, 9]),
        ("cliff_a13", 13, [3, 7, 7, 7, 7, 7]),
        ("postV5_a15", 15, [3, 7, 7, 7, 7, 7]),
        ("postV5_a17", 17, [5, 5, 5, 5, 5, 17]),
        ("postV5_a18_n19", 18, [3, 3, 5, 5, 9, 17]),
        ("postV5_a20", 20, [5, 5, 5, 5, 5, 19]),
        ("preV5_a20_3335", 20, [3, 3, 3, 5, 19, 19]),
    ]
    rows = []
    for label, a, prof in cases:
        r = len(prof)
        max_b = 0
        sum_b = 0
        ell_max = 0
        for ell in range(1, r):
            w = prof[ell]
            min_u = prof[0]
            max_u = min(a, sum(prof[:ell]))
            rem_sum = sum(prof[ell + 1 :])
            for u in range(min_u, max_u + 1):
                for kn in range(max(0, (a - u) - rem_sum), min(w, a - u) + 1):
                    sz = bucket_size(ell, u, w, kn)
                    sum_b += sz
                    if sz > max_b:
                        max_b = sz
                        ell_max = ell
        rows.append({
            "label": label,
            "a": a,
            "profile": prof,
            "max_bucket": max_b,
            "max_bucket_ell": ell_max,
            "sum_buckets": sum_b,
            "est_candtable_mb": round(sum_b * 36.0 / (1024.0 * 1024.0), 1),
        })
    return rows


# ==============================================================================
# 4. Exact Full-W Stacked Evaluation WITH Wave N1 `L4` & 1-Round Delta Stage-2
# ==============================================================================


def build_cap_cells(
    n: int,
    r_hi: int,
    sc_hi_map: Dict[Tuple[int, int], int],
    cap_override: Optional[Dict[Tuple[int, int, int], int]] = None,
    sailbox_override: Optional[Dict[Tuple[int, int, int], int]] = None,
    use_odd_gram_fallback: bool = True,
) -> Tuple[List[int], List[Tuple[int, int, int, bool, str]]]:
    """Build exact `(r, a_supp, d_cell, is_overflow, tag)` cell list for given cap tier."""
    ranks, cells_base = pna.build_w17sound_cells(n, r_hi, use_odd_gram=use_odd_gram_fallback)
    out: List[Tuple[int, int, int, bool, str]] = []
    for (r, a, d, is_ov) in cells_base:
        tag = "overflow" if is_ov else ("oddGram" if (r >= 12 and use_odd_gram_fallback) else ("oddHad" if r >= 12 else "W17"))
        if not is_ov:
            if (r, a) in sc_hi_map and sc_hi_map[(r, a)] < d:
                d = sc_hi_map[(r, a)]
                tag = "scCapHi"
            if cap_override and (n, r, a) in cap_override and cap_override[(n, r, a)] < d:
                d = cap_override[(n, r, a)]
                tag = "SpecConeV5" if cap_override is PRECOMPUTED_V5_CAPS else "SpecConeV4"
            if sailbox_override and (n, r, a) in sailbox_override and sailbox_override[(n, r, a)] < d:
                d = sailbox_override[(n, r, a)]
                tag = "Sailbox"
        out.append((r, a, d, is_ov, tag))
    return ranks, out


def _stacked_slice_worker(args: Tuple[Any, ...]) -> Dict[str, Any]:
    (k_run, w_lo, w_hi, r_hi_use, sc_hi_n) = args
    n = k_run - 1
    ranks, cells_t0 = build_cap_cells(n, r_hi_use, {}, None, None, use_odd_gram_fallback=False)
    _, cells_t1 = build_cap_cells(n, r_hi_use, sc_hi_n, p1.PRECOMPUTED_V4_CAPS, None, use_odd_gram_fallback=True)
    _, cells_t2 = build_cap_cells(n, r_hi_use, sc_hi_n, PRECOMPUTED_V5_CAPS, None, use_odd_gram_fallback=True)
    _, cells_t3 = build_cap_cells(n, r_hi_use, {}, None, None, use_odd_gram_fallback=True)
    _, cells_t6 = build_cap_cells(n, r_hi_use, sc_hi_n, PRECOMPUTED_V5_CAPS, SAILBOX_BUDGET_CAPS, use_odd_gram_fallback=True)

    max_j = n - 1 - min(ranks)
    hw = ps.compute_hw_by_r(n, ranks, w_lo, w_hi)
    rpp_base = ps.compute_rpp_per_s(n, max_j, w_lo, w_hi, use_tang=True)
    smax_vals = sorted({n - a for (r, a, d, _, _) in cells_t2})

    # Baseline F_base map
    f_base_map: Dict[int, List[float]] = {
        sm: [4.0 * min(rpp_base[j][s] for s in range(min(j - 1, sm) + 1)) ** 2 for j in range(1, max_j + 1)]
        for sm in smax_vals
    }
    # k = 20 W17Sound targeted TC2 on [0.85, 1.60] for exact T0/T1/T2 parity
    use_vor_w17 = k_run != 18
    f_w17_map = dict(f_base_map)
    fl_k20: Dict[int, float] = {}
    if k_run == 20 and 0.85 - 1e-6 <= w_lo and w_hi <= 1.60 + 1e-6:
        cells_t0_4 = [(r, a, d, ov) for (r, a, d, ov, _) in cells_t0]
        fl_k20 = pna.compute_optimal_tail_cuts(n, ranks, cells_t0_4, w_lo, w_hi, rpp_base, 644.50, True)
        if fl_k20:
            f_w17_map = {
                sm: pna.solve_rpp_f_vector_n1(n, max_j, sm, w_lo, w_hi, True, False, False, fl_k20, rpp_base)
                for sm in smax_vals
            }

    def eval_tier(
        cells_u: Sequence[Tuple[int, int, int, bool, str]],
        f_map: Dict[int, List[float]],
        use_vor: bool,
        fl_tc: Optional[Dict[int, float]] = None,
    ) -> Tuple[float, Tuple[int, int, int, int, bool, str], Dict[int, float]]:
        best_b = -1e9
        best_meta = (0, 0, 0, 0, False, "")
        by_rank: Dict[int, float] = {}
        for (r, a, d, ov, tag) in cells_u:
            m = n - 1 - r
            if m <= 0:
                continue
            sm = n - a
            bv = 0.5 * n * (math.log(d) - math.log(hw[r]) - ps.eval_pooling_log_plast(f_map[sm][:m], use_vor))
            rk_key = 99 if ov else r
            if rk_key not in by_rank or bv > by_rank[rk_key]:
                by_rank[rk_key] = bv
            if bv > best_b:
                best_b = bv
                best_meta = (r, a, sm, d, ov, tag)
        if fl_tc:
            for s_t, w_cut in fl_tc.items():
                w_hi_eff = min(w_hi, 0.5 * s_t + w_cut)
                if w_hi_eff < w_lo:
                    continue
                hw_tc = ps.compute_tail_cut2_hw_by_r(n, ranks, s_t, w_lo, w_hi_eff, w_cut)
                for (r, a, d, ov, tag) in cells_u:
                    m = n - 1 - r
                    if m <= 0:
                        continue
                    sm = n - a
                    b_tc = 0.5 * n * (math.log(d) - math.log(hw_tc[r]) - ps.eval_pooling_log_plast(f_base_map[sm][:m], use_vor))
                    rk_key = 99 if ov else r
                    if rk_key not in by_rank or b_tc > by_rank[rk_key]:
                        by_rank[rk_key] = b_tc
                    if b_tc > best_b:
                        best_b = b_tc
                        best_meta = (r, a, sm, d, ov, tag + "+tc")
        return best_b, best_meta, by_rank

    t0_res = eval_tier(cells_t0, f_w17_map, use_vor_w17, fl_k20 if fl_k20 else None)
    t1_res = eval_tier(cells_t1, f_w17_map, use_vor_w17, fl_k20 if fl_k20 else None)
    t2_res = eval_tier(cells_t2, f_w17_map, use_vor_w17, fl_k20 if fl_k20 else None)

    # Wave N1 `L4` (N1-A Rank-2 Flat + N1-B Anisotropic D_alpha + N1-C Telescoping TailCut2, Vor2D!)
    # Compute uncut L3 first, then optimal telescoping TC2 calibrated for combined L4+V5!
    f_l3_base = {sm: pna.solve_rpp_f_vector_n1(n, max_j, sm, w_lo, w_hi, True, True, True, None, rpp_base) for sm in range(0, 5)}
    f_l3_map: Dict[int, List[float]] = {
        sm: (
            f_l3_base[sm]
            if sm <= 4
            else [
                min(f_l3_base[4][j - 1], min(4.0 * rpp_base[j][s] ** 2 for s in range(5, min(j - 1, sm) + 1)) if min(j - 1, sm) >= 5 else 1e30)
                for j in range(1, max_j + 1)
            ]
        )
        for sm in smax_vals
    }
    # For T3 (L4 solo), use Wave N1's exact tc_tgt; for T4/T5/T6 (stacked), compute tail cuts with T5 cells & tighter target!
    tc_tgt_solo = {18: 477.5, 19: 555.0, 20: 638.5, 21: 731.0}[k_run]
    cells_t3_4 = [(r, a, d, ov) for (r, a, d, ov, _) in cells_t3]
    b_l3_t3, _, _ = eval_tier(cells_t3, f_l3_map, True)
    fl_t3 = pna.compute_optimal_tail_cuts(n, ranks, cells_t3_4, w_lo, w_hi, rpp_base, tc_tgt_solo, True) if b_l3_t3 > tc_tgt_solo else {}
    if fl_t3:
        f_l4_t3_b = {sm: pna.solve_rpp_f_vector_n1(n, max_j, sm, w_lo, w_hi, True, True, True, fl_t3, rpp_base) for sm in range(0, 5)}
        f_l4_t3 = {
            sm: (
                f_l4_t3_b[sm]
                if sm <= 4
                else [
                    min(f_l4_t3_b[4][j - 1], min(4.0 * rpp_base[j][s] ** 2 for s in range(5, min(j - 1, sm) + 1)) if min(j - 1, sm) >= 5 else 1e30)
                    for j in range(1, max_j + 1)
                ]
            )
            for sm in smax_vals
        }
    else:
        f_l4_t3 = f_l3_map
    t3_res = eval_tier(cells_t3, f_l4_t3, True, fl_t3 if fl_t3 else None)

    # Stacked L4 with SpecConeV5 cells (tighter TC2 target since V5 drops r=6 by another -3..-10 nats!)
    tc_tgt_v5 = {18: 474.0, 19: 550.0, 20: 629.5, 21: 721.5}[k_run]
    cells_t2_4 = [(r, a, d, ov) for (r, a, d, ov, _) in cells_t2]
    b_l3_t5, _, _ = eval_tier(cells_t2, f_l3_map, True)
    fl_t5 = pna.compute_optimal_tail_cuts(n, ranks, cells_t2_4, w_lo, w_hi, rpp_base, tc_tgt_v5, True) if b_l3_t5 > tc_tgt_v5 else {}
    if fl_t5:
        f_l4_t5_b = {sm: pna.solve_rpp_f_vector_n1(n, max_j, sm, w_lo, w_hi, True, True, True, fl_t5, rpp_base) for sm in range(0, 5)}
        f_l4_t5 = {
            sm: (
                f_l4_t5_b[sm]
                if sm <= 4
                else [
                    min(f_l4_t5_b[4][j - 1], min(4.0 * rpp_base[j][s] ** 2 for s in range(5, min(j - 1, sm) + 1)) if min(j - 1, sm) >= 5 else 1e30)
                    for j in range(1, max_j + 1)
                ]
            )
            for sm in smax_vals
        }
    else:
        f_l4_t5 = f_l3_map

    t4_res = eval_tier(cells_t1, f_l4_t5, True, fl_t5 if fl_t5 else None)
    t5_res = eval_tier(cells_t2, f_l4_t5, True, fl_t5 if fl_t5 else None)
    t6_res = eval_tier(cells_t6, f_l4_t5, True, fl_t5 if fl_t5 else None)

    return {
        "w_lo": w_lo,
        "w_hi": w_hi,
        "T0": t0_res,
        "T1": t1_res,
        "T2": t2_res,
        "T3": t3_res,
        "T4": t4_res,
        "T5": t5_res,
        "T6": t6_res,
        "hw": hw,
        "f_l4_t5": f_l4_t5,
        "fl_t5": fl_t5,
    }


def run_stacked_l4_evaluation(ks: Sequence[int], workers: int, rhi_bump_18_19: bool = False) -> Dict[str, Any]:
    """Run exact full-W stacked evaluation (T0..T6) + 1-round delta Stage-2 closure + Track G primes."""
    w_cap = max(1, min(4, workers))
    sc_hi_all: Dict[int, Dict[Tuple[int, int], int]] = {}
    for n in (17, 18, 19, 20):
        sc_hi_all[n] = {}
        for r in (12, 13):
            for a in range(r + 1, n + 1):
                val = gsc.find_scp_cap(n, r, a)
                sc_hi_all[n][(r, a)] = val[0] if isinstance(val, tuple) else val

    results: Dict[str, Any] = {}
    for k_run in ks:
        t0 = time.time()
        n = k_run - 1
        r_hi = (pna.W17_RHI[k_run] + 1) if (rhi_bump_18_19 and k_run in (18, 19)) else pna.W17_RHI[k_run]
        ws = pna.build_covering_w_grid(n)
        tasks = [(k_run, w_lo, w_hi, r_hi, sc_hi_all[n]) for (w_lo, w_hi) in ws]
        if w_cap > 1:
            with ProcessPoolExecutor(max_workers=w_cap) as ex:
                sres = list(ex.map(_stacked_slice_worker, tasks))
        else:
            sres = [_stacked_slice_worker(t) for t in tasks]

        def agg_tier(tkey: str) -> Dict[str, Any]:
            best = max(sres, key=lambda x: x[tkey][0])
            b_val, meta, _ = best[tkey]
            # Per-rank global peaks across all W
            rk_peaks: Dict[int, float] = {}
            for sr in sres:
                for rk, rv in sr[tkey][2].items():
                    if rk not in rk_peaks or rv > rk_peaks[rk]:
                        rk_peaks[rk] = rv
            return {
                "B": round(b_val, 3),
                "W": [best["w_lo"], best["w_hi"]],
                "top_cell": {"r": meta[0], "a": meta[1], "sMax": meta[2], "d": meta[3], "ov": meta[4], "tag": meta[5]},
                "rank_peaks": {str(rk): round(rv, 2) for rk, rv in sorted(rk_peaks.items())},
            }

        tiers = {tk: agg_tier(tk) for tk in ("T0", "T1", "T2", "T3", "T4", "T5", "T6")}
        b_prior = pna.W17_SOUND_TARGET[k_run]
        b_t2_cert = math.ceil((tiers["T2"]["B"] + 0.05) * 100.0) / 100.0
        b_t5_cert = math.ceil((tiers["T5"]["B"] + 0.05) * 100.0) / 100.0
        b_t6_cert = math.ceil((tiers["T6"]["B"] + 0.05) * 100.0) / 100.0

        # 1-Round Composable Delta Stage-2 Closure Audit for T5 (`L4 + r=12,13 scCap + SpecConeV5`) and T6 (`+ Sailbox`)!
        _, cells_t5_full = build_cap_cells(n, r_hi, sc_hi_all[n], PRECOMPUTED_V5_CAPS, None, use_odd_gram_fallback=True)
        _, cells_t6_full = build_cap_cells(n, r_hi, sc_hi_all[n], PRECOMPUTED_V5_CAPS, SAILBOX_BUDGET_CAPS, use_odd_gram_fallback=True)
        cells_t5_4 = [(r, a, d, ov) for (r, a, d, ov, _) in cells_t5_full]
        cells_t6_4 = [(r, a, d, ov) for (r, a, d, ov, _) in cells_t6_full]

        def audit_s2(cells_4: Sequence[Tuple[int, int, int, bool]], b_tgt: float) -> Dict[str, Any]:
            tot_fails = 0
            worst_fp = -1e9
            tot_splits = 0
            for sr in sres:
                s2 = pna.eval_stage2_for_slice_bprior(n, cells_4, sr["hw"], sr["f_l4_t5"], sr["w_lo"], sr["w_hi"], b_prior, b_tgt, use_vor2d=True)
                tot_fails += s2["n_fails"]
                if s2["worst_fp"] > worst_fp:
                    worst_fp = s2["worst_fp"]
                tot_splits += s2["est_splits"]
                if sr["fl_t5"]:
                    tot_splits += int(0.35 * s2["est_splits"] * len(sr["fl_t5"]))
            return {
                "bPrior": b_prior,
                "B_new": b_tgt,
                "n_fails": tot_fails,
                "worst_fp": round(worst_fp, 3),
                "total_splits_fullgrid": tot_splits,
                "closed": tot_fails == 0,
            }

        s2_t5 = audit_s2(cells_t5_4, b_t5_cert)
        s2_t6 = audit_s2(cells_t6_4, b_t6_cert)

        # Top-8 binding individual cells under T5 across all W
        cell_peaks_t5: Dict[Tuple[int, int, bool], Tuple[float, int, str, List[float]]] = {}
        for sr in sres:
            hw = sr["hw"]
            f_map = sr["f_l4_t5"]
            for (r, a, d, ov, tag) in cells_t5_full:
                m = n - 1 - r
                if m <= 0:
                    continue
                sm = n - a
                bv = 0.5 * n * (math.log(d) - math.log(hw[r]) - ps.eval_pooling_log_plast(f_map[sm][:m], True))
                key = (r, a, ov)
                if key not in cell_peaks_t5 or bv > cell_peaks_t5[key][0]:
                    cell_peaks_t5[key] = (bv, d, tag, [sr["w_lo"], sr["w_hi"]])
        top8_t5 = sorted(
            [(v[0], k[0], k[1], k[2], v[1], v[2], v[3]) for k, v in cell_peaks_t5.items()],
            reverse=True,
        )[:8]

        # Track G consecutive prime drops across all 3 endpoints per k
        primes_out = {}
        for ep_name, p_min in p1.PRIMES_MIN_ENDPOINTS[n]:
            c0, pm0, m0 = p1.consec_primes_for_b(n, b_prior, p_min)
            c2, pm2, m2 = p1.consec_primes_for_b(n, b_t2_cert, p_min)
            c5, pm5, m5 = p1.consec_primes_for_b(n, b_t5_cert, p_min)
            c6, pm6, m6 = p1.consec_primes_for_b(n, b_t6_cert, p_min)
            primes_out[ep_name] = {
                "p_min": p_min,
                "W17": [c0, pm0, round(m0, 2)],
                "T2_V5solo": [c2, pm2, round(m2, 2), c2 - c0],
                "T5_L4_V5": [c5, pm5, round(m5, 2), c5 - c0],
                "T6_L4_V5_Sailbox": [c6, pm6, round(m6, 2), c6 - c0],
            }

        results[f"k{k_run}"] = {
            "k": k_run,
            "n": n,
            "r_hi": r_hi,
            "W17_cert": b_prior,
            "tiers": tiers,
            "B_cert": {"T2_V5solo": b_t2_cert, "T5_L4_V5": b_t5_cert, "T6_L4_V5_Sailbox": b_t6_cert},
            "deltas_vs_W17": {
                "T1_V4solo": round(tiers["T1"]["B"] - tiers["T0"]["B"], 2),
                "T2_V5solo": round(tiers["T2"]["B"] - tiers["T0"]["B"], 2),
                "T3_L4solo": round(tiers["T3"]["B"] - b_prior, 2),
                "T4_L4_V4": round(tiers["T4"]["B"] - b_prior, 2),
                "T5_L4_V5": round(b_t5_cert - b_prior, 2),
                "T6_L4_V5_Sailbox": round(b_t6_cert - b_prior, 2),
            },
            "stage2_T5": s2_t5,
            "stage2_T6": s2_t6,
            "top8_T5": top8_t5,
            "primes": primes_out,
            "elapsed_s": round(time.time() - t0, 1),
        }
        print(
            f"[k={k_run} r_hi={r_hi}] W17={b_prior:.2f} (T0={tiers['T0']['B']:.2f}) | "
            f"V4solo={tiers['T1']['B']:.2f} | V5solo={tiers['T2']['B']:.2f} ({tiers['T2']['B']-tiers['T0']['B']:+.2f}n) | "
            f"L4={tiers['T3']['B']:.2f} | L4+V4={tiers['T4']['B']:.2f} | "
            f"L4+V5={tiers['T5']['B']:.2f} (cert {b_t5_cert:.2f}, {b_t5_cert-b_prior:+.2f}n, S2_fails={s2_t5['n_fails']}) | "
            f"L4+V5+SB={tiers['T6']['B']:.2f} (cert {b_t6_cert:.2f}, {b_t6_cert-b_prior:+.2f}n, S2_fails={s2_t6['n_fails']}) "
            f"({time.time()-t0:.1f}s)",
            flush=True,
        )
    return results


# ==============================================================================
# 5. Main CLI
# ==============================================================================


def main() -> None:
    ap = argparse.ArgumentParser(description="Wave N1b Pure-Kernel SpecConeV5 & Stacked L4+V5 Probe (k = 18..21)")
    ap.add_argument("--workers", type=int, default=4, help="Max worker processes (capped at 4)")
    ap.add_argument("--verify-soundness", action="store_true", help="Run mandatory >=2,500-vector adversarial soundness audit")
    ap.add_argument("--xray", action="store_true", help="Print enum_search.rs u<a CandTable cliff analysis")
    ap.add_argument("--recompute-v5", action="store_true", help="Live recompute SpecConeV5 caps (r=6,7, n=17..20)")
    ap.add_argument("--stacked-l4", action="store_true", help="Run exact full-W stacked L4+V5 evaluation + 1-round delta Stage-2")
    ap.add_argument("--rhi-bump", action="store_true", help="Test r_hi: 12->13 on k=18, 19 alongside stacked L4+V5")
    ap.add_argument("--ks", type=str, default="18,19,20,21", help="Comma-separated runner counts k")
    ap.add_argument("--json-out", type=str, default="", help="Optional JSON output path")
    args = ap.parse_args()

    workers = max(1, min(4, args.workers))
    ks = [int(x.strip()) for x in args.ks.split(",") if x.strip()]
    run_all = not (args.verify_soundness or args.xray or args.recompute_v5 or args.stacked_l4)
    summary: Dict[str, Any] = {}

    if args.verify_soundness or run_all:
        sa = run_v5_soundness_audit(trials=2600)
        summary["soundness"] = sa
        print(f"[SOUNDNESS] Tested {sa['tested_vectors']} structured positive-injective speed vectors -> {sa['total_violations']} violations")
        for k_nm, h_cnt in sa["hits"].items():
            print(f"  {k_nm:20s}: hits={h_cnt:7d}, violations={sa['violations'][k_nm]}")
        if sa["total_violations"] > 0:
            raise SystemExit(1)

    if args.xray or run_all:
        cliff = analyze_genum_cliff()
        summary["genum_cliff"] = cliff
        print("\n[READ-ONLY enum_search.rs u < a CLIFF ANALYSIS]")
        for row in cliff:
            print(
                f"  {row['label']:16s} a={row['a']:2d} {str(row['profile']):24s}: "
                f"max_bucket={row['max_bucket']:10,d} (ell={row['max_bucket_ell']}), "
                f"sum_buckets={row['sum_buckets']:10,d} (~{row['est_candtable_mb']:5.1f} MB)"
            )

    if args.recompute_v5:
        print(f"\n[SpecConeV5] Live recomputing r=6,7 high-a caps with {workers} workers...")
        jobs = []
        for n in (17, 18, 19, 20):
            sc3 = ps._parse_sc_cap_cone(ps.SIEVE_DIR / "RelationCapsSpecConeV3.lean", f"scCapConeV3_{n}")
            gm = ps._load_genum_w15_r6(n) if n in (17, 18) else ps._load_genum_w16_high(n)
            for r, a_list in [(6, list(range(13, n + 1))), (7, list(range(15, n + 1)))]:
                for a in a_list:
                    v4 = p1.PRECOMPUTED_V4_CAPS.get((n, r, a), min(sc3.get((r, a), 10 ** 12), gm.get((r, a), 10 ** 12)))
                    jobs.append((n, r, a, v4))
        recomp = {}
        with ProcessPoolExecutor(max_workers=workers) as ex:
            for f in as_completed([ex.submit(_solve_cell_v5_worker, j) for j in jobs]):
                n, r, a, v4, v5, p4, gn, ng5, bns = f.result()
                recomp[f"{n},{r},{a}"] = {"v4": v4, "v5": v5, "p4": p4, "g5_nodes": gn, "g5_profs": ng5, "bns": bns}
                print(f"  n={n} ({r},{a:2d}): V4={v4:7d} -> V5={v5:7d} (g5={gn:6d}/{ng5}p) bns={bns[:1]}", flush=True)
        summary["recompute_v5"] = recomp

    if args.stacked_l4 or run_all:
        print("\n[EXACT STACKED FULL-W EVALUATION: W17Sound vs V4 vs V5 vs L4 vs L4+V5 vs L4+V5+Sailbox]")
        st_res = run_stacked_l4_evaluation(ks, workers=workers, rhi_bump_18_19=args.rhi_bump)
        summary["stacked_l4"] = st_res
        if args.rhi_bump:
            print("\n(Included r_hi: 12 -> 13 bump on k = 18, 19)")
        for k_run in ks:
            kr = st_res[f"k{k_run}"]
            print(f"\n  --- k = {k_run} (n = {k_run - 1}, r_hi = {kr['r_hi']}) Top-8 T5 (L4+V5) Cells & Rank Headroom ---")
            for rk_i, (bv, r, a, ov, d, tag, w_iv) in enumerate(kr["top8_T5"], 1):
                print(f"    #{rk_i} ({r:2d},{a:2d}) {'OV ' if ov else '   '}[{tag:10s}]: {bv:7.3f} (gap {bv - kr['tiers']['T5']['B']:+6.2f}) d={d:,} W={w_iv}")
            print(f"    Rank peaks (T5): {kr['tiers']['T5']['rank_peaks']}")
            print(f"    Rank peaks (T6): {kr['tiers']['T6']['rank_peaks']}")
            print(f"    Stage-2 T5 (bPrior={kr['stage2_T5']['bPrior']:.2f} -> {kr['stage2_T5']['B_new']:.2f}): fails={kr['stage2_T5']['n_fails']}, FP={kr['stage2_T5']['worst_fp']}, CLOSED={kr['stage2_T5']['closed']}")
            print(f"    Stage-2 T6 (bPrior={kr['stage2_T6']['bPrior']:.2f} -> {kr['stage2_T6']['B_new']:.2f}): fails={kr['stage2_T6']['n_fails']}, FP={kr['stage2_T6']['worst_fp']}, CLOSED={kr['stage2_T6']['closed']}")
            for ep, pv in kr["primes"].items():
                print(
                    f"    Prime {ep:8s} (p>={pv['p_min']:3d}): W17={pv['W17'][0]}p({pv['W17'][1]}) | "
                    f"V5solo={pv['T2_V5solo'][0]}p({pv['T2_V5solo'][1]}, {pv['T2_V5solo'][3]:+d}p) | "
                    f"L4+V5={pv['T5_L4_V5'][0]}p({pv['T5_L4_V5'][1]}, {pv['T5_L4_V5'][3]:+d}p) | "
                    f"L4+V5+SB={pv['T6_L4_V5_Sailbox'][0]}p({pv['T6_L4_V5_Sailbox'][1]}, {pv['T6_L4_V5_Sailbox'][3]:+d}p)"
                )

    if args.json_out:
        Path(args.json_out).write_text(json.dumps(summary, indent=2))
        print(f"\nSaved JSON -> {args.json_out}")


if __name__ == "__main__":
    main()
