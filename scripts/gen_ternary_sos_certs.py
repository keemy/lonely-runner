#!/usr/bin/env python3
"""
Exact Rational Ternary-SOS Riesz-Positivstellensatz Certificate Generator for FastGenum.

Generates compact integer-stream encoded `TernaryRieszSOSCert` strings for surviving
orbits of `genumCaps16..20` (and provable `genumCaps15` orbits), using:
  1. Unimodular LLL / 2D-Gauss reduction of `ker_basis` (preserves row-space & orbit match).
  2. Exact half-zonotope monomial basis B (so B - B covers {+- K h} with minimal |B|).
  3. Joint Douglas-Rachford SDP with exact Cholesky Schur-complement affine projection
     onto frequency-matching equations + strict interior PSD projection.
  4. Exact Fraction rounding of (f_h, g_h) (inward-rounded to preserve exact wo inequalities),
     eigenvector integer quantization of P_i, F, G, S_i, and exact 2-monomial diagonal-dominance
     residual fixup guaranteeing bit-exact `polyEq = true`.
  5. Exact Python mirror verifier of `FastGenum.checkTernaryRieszSOSCert` before saving.
"""
import argparse, json, math, os, sys, time
from fractions import Fraction
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np
np.seterr(all='ignore')
from scipy.linalg import cho_factor, cho_solve, eigh
from scipy.optimize import linprog

ROOT_DIR = Path(__file__).resolve().parent.parent
CAPS_LOW_JSON = ROOT_DIR / 'tools' / 'genum' / 'genum_caps_k16_k17.json'
CAPS_HIGH_JSON = ROOT_DIR / 'tools' / 'genum' / 'genum_caps_k18_k21.json'


def gauss_reduce_2d(K):
    v0 = K[0].astype(np.int64).copy()
    v1 = K[1].astype(np.int64).copy()
    while True:
        if int(np.dot(v1, v1)) < int(np.dot(v0, v0)):
            v0, v1 = v1, v0
        d00 = int(np.dot(v0, v0))
        if d00 == 0:
            break
        q = int(round(float(np.dot(v0, v1)) / float(d00)))
        if q == 0:
            break
        v1 = v1 - q * v0
    # Canonicalize sign of first nonzero entry
    for v in (v0, v1):
        for x in v:
            if x != 0:
                if x < 0:
                    v[:] = -v
                break
    return np.vstack([v0, v1])


def lll_reduce(K):
    K = np.array(K, dtype=np.int64)
    d = len(K)
    if d == 1:
        g = math.gcd(*[int(x) for x in K[0]])
        v = K[0] // max(g, 1)
        for x in v:
            if x != 0:
                if x < 0:
                    v = -v
                break
        return v[None, :]
    if d == 2:
        return gauss_reduce_2d(K)
    B = K.copy()
    def gs(M):
        Mf = M.astype(float)
        n = len(Mf)
        Q = np.zeros_like(Mf)
        mu = np.eye(n)
        for i in range(n):
            v = Mf[i].copy()
            for j in range(i):
                mu[i, j] = np.dot(Mf[i], Q[j]) / np.dot(Q[j], Q[j])
                v -= mu[i, j] * Q[j]
            Q[i] = v
        return Q, mu
    k = 1
    while k < d:
        Q, mu = gs(B)
        for j in range(k - 1, -1, -1):
            if abs(mu[k, j]) > 0.5:
                B[k] -= int(round(mu[k, j])) * B[j]
                Q, mu = gs(B)
        if np.dot(Q[k], Q[k]) >= (0.75 - mu[k, k - 1] ** 2) * np.dot(Q[k - 1], Q[k - 1]):
            k += 1
        else:
            B[[k, k - 1]] = B[[k - 1, k]]
            k = max(k - 1, 1)
    for i in range(d):
        for x in B[i]:
            if x != 0:
                if x < 0:
                    B[i] = -B[i]
                break
    return B


def find_full_rank_witness(K):
    """Find kPivots, integer kAInv, kDet > 0 with kAInv * K[:, kPivots] = kDet * I."""
    d, a = K.shape
    from itertools import combinations
    for cols in combinations(range(a), d):
        sub = K[:, list(cols)].astype(np.int64)
        # Exact integer determinant & adjugate via Bareiss / small formula (d <= 3)
        if d == 1:
            det = int(sub[0, 0])
            adj = [[1]]
        elif d == 2:
            det = int(sub[0, 0] * sub[1, 1] - sub[0, 1] * sub[1, 0])
            adj = [[int(sub[1, 1]), int(-sub[0, 1])],
                   [int(-sub[1, 0]), int(sub[0, 0])]]
        elif d == 3:
            s = sub
            c00 = int(s[1,1]*s[2,2] - s[1,2]*s[2,1])
            c01 = int(-(s[1,0]*s[2,2] - s[1,2]*s[2,0]))
            c02 = int(s[1,0]*s[2,1] - s[1,1]*s[2,0])
            c10 = int(-(s[0,1]*s[2,2] - s[0,2]*s[2,1]))
            c11 = int(s[0,0]*s[2,2] - s[0,2]*s[2,0])
            c12 = int(-(s[0,0]*s[2,1] - s[0,1]*s[2,0]))
            c20 = int(s[0,1]*s[1,2] - s[0,2]*s[1,1])
            c21 = int(-(s[0,0]*s[1,2] - s[0,2]*s[1,0]))
            c22 = int(s[0,0]*s[1,1] - s[0,1]*s[1,0])
            det = int(s[0,0]*c00 + s[0,1]*c01 + s[0,2]*c02)
            adj = [[c00, c10, c20], [c01, c11, c21], [c02, c12, c22]]
        else:
            raise ValueError(f"Unsupported dKer={d}")
        if det != 0:
            if det < 0:
                det = -det
                adj = [[-x for x in row] for row in adj]
            # Verify exact identity
            for i in range(d):
                for j in range(d):
                    tot = sum(adj[i][k] * int(sub[k, j]) for k in range(d))
                    assert tot == (det if i == j else 0)
            return list(cols), adj, det
    raise RuntimeError("ker is rank deficient!")


def exact_params(n):
    """Exact rational (xHi, yCut, tVal) passing all guards in checkTernaryRieszSOSCert."""
    x_num = math.ceil(2 * 3141593 / (n + 1))
    xHi = Fraction(x_num, 1000000)
    assert xHi > 0 and xHi <= Fraction(3141592, 1000000)
    assert xHi * (n + 1) >= Fraction(2 * 3141593, 1000000)
    tay = Fraction(1) - xHi**2 / 2 + xHi**4 / 24 - xHi**6 / 720
    # Slightly below tay with compact denominator 10000
    y_num = math.floor(tay * 10000)
    yCut = Fraction(y_num, 10000)
    if yCut >= 1:
        yCut = Fraction(9999, 10000)
    assert yCut < 1 and yCut <= tay
    tVal = (Fraction(1) + yCut) / (Fraction(1) - yCut)
    return xHi, yCut, tVal


def enum_canon_ternary(a):
    out = []
    def rec(idx, cur, first_nz):
        if idx == a:
            out.append(tuple(cur)); return
        cur.append(0); rec(idx + 1, cur, first_nz); cur.pop()
        cur.append(1); rec(idx + 1, cur, True); cur.pop()
        if first_nz:
            cur.append(-1); rec(idx + 1, cur, True); cur.pop()
    rec(0, [], False)
    return sorted(out)


def build_monomial_basis(K, H_used, d_ker, extra_pad=0):
    """
    Build a compact integer monomial basis B such that:
      - Every frequency +- K h (h in H_used) is representable as m1 - m2 (m1, m2 in B).
      - Every strip i has a nonempty B_P[i] = {m in B : m + k_i in B}.
    Uses the exact shifted half-zonotope points {floor(v/2), ceil(v/2)} for v in (+- K H_used) U (+- K e_i)!
    """
    a = K.shape[1]
    pts = set()
    KH = H_used @ K.T
    vecs = [v for v in KH]
    for i in range(a):
        vecs.append(K[:, i])
    for v in vecs:
        p1 = tuple(int(math.floor(x / 2.0)) for x in v)
        p2 = tuple(int(math.ceil(x / 2.0)) for x in v)
        n1 = tuple(int(math.floor(-x / 2.0)) for x in v)
        n2 = tuple(int(math.ceil(-x / 2.0)) for x in v)
        pts.add(p1); pts.add(p2); pts.add(n1); pts.add(n2)
    pts.add((0,) * d_ker)
    if extra_pad > 0:
        for _ in range(extra_pad):
            new_pts = set(pts)
            for p in pts:
                for ax in range(d_ker):
                    q1 = list(p); q1[ax] += 1; new_pts.add(tuple(q1))
                    q2 = list(p); q2[ax] -= 1; new_pts.add(tuple(q2))
            pts = new_pts
    return sorted(pts)


def lp_select_compact_subsets(n, a, K, yCut, tVal, Ha, wt, KH, in_span, mult):
    """
    Find compact LP-feasible frequency subsets of H_dedup using L_inf radius boxes!
    For dKer <= 2 with full |B| <= 65, returns [dedup] immediately (fastest & largest margin).
    For larger |B| or dKer == 3, finds the smallest L_inf radius box R that is LP-feasible!
    """
    d_ker = K.shape[0]
    m_out = n - a
    T = float(tVal)
    yC = float(yCut)
    max_e = m_out if m_out % 2 == 0 else m_out - 1
    max_o = m_out if m_out % 2 == 1 else m_out - 1

    # Deduplicate by (canon_freq, wt%2, wt==0)
    seen = {}
    dedup = []
    for i in range(len(Ha)):
        kh = tuple(int(x) for x in KH[i])
        nkh = tuple(-x for x in kh)
        cf = kh if kh <= nkh else nkh
        key = (cf, int(wt[i]) % 2, int(wt[i]) == 0)
        if key not in seen:
            seen[key] = i
            dedup.append(i)
    dedup = np.array(dedup, dtype=np.int64)

    full_B = build_monomial_basis(K, Ha[dedup], d_ker, extra_pad=0)
    # Fast path: for dKer <= 2 with compact full_B, full dedup has largest margin and converges fast!
    if d_ker <= 2 and len(full_B) <= 130:
        return [dedup]

    # Grid U for fast LP feasibility check over L_inf radius boxes
    if d_ker == 1:
        U = np.linspace(0, 0.5, 160)[:, None]
    elif d_ker == 2:
        g1 = np.linspace(0, 0.5, 20); g2 = np.linspace(-0.5, 0.5, 36, endpoint=False)
        U = np.stack(np.meshgrid(g1, g2, indexing='ij'), axis=-1).reshape(-1, 2)
    else:
        g1 = np.linspace(0, 0.5, 8); g2 = np.linspace(-0.5, 0.5, 14, endpoint=False)
        U = np.stack(np.meshgrid(g1, g2, g2, indexing='ij'), axis=-1).reshape(-1, 3)
    cosK = np.cos(2 * np.pi * (U @ K))
    mask = np.max(cosK, axis=1) >= yC
    NU = len(U)

    def lp_feasible(sub):
        M = len(sub)
        w_s = wt[sub]; kh_s = KH[sub]; isp_s = in_span[sub]; m_s = mult[sub]
        rows_A = []; rhs_b = []
        for i in range(M):
            if w_s[i] % 2 == 0:
                w_min = 2 if (w_s[i] == 0 or isp_s[i]) else 0
                for wo in set([w_min, max_e]):
                    if wo <= m_out:
                        row = np.zeros(2 * M)
                        row[i] = (m_out - 2 * wo) / T - 1.0
                        row[M + i] = 1.0
                        rows_A.append(row); rhs_b.append(0.0)
            elif m_out >= 1:
                for wo in set([1, max_o]):
                    if wo <= m_out:
                        row = np.zeros(2 * M)
                        row[i] = 1.0 - (m_out - 2 * wo) / T
                        row[M + i] = -1.0
                        rows_A.append(row); rhs_b.append(0.0)
        C = np.cos(2 * np.pi * (U @ kh_s.T)) * m_s[None, :]
        A_blks = [np.array(rows_A)]; b_blks = [np.array(rhs_b)]
        bF = np.zeros((NU, 2 * M)); bF[:, :M] = -C; A_blks.append(bF); b_blks.append(np.zeros(NU))
        bG = np.zeros((NU, 2 * M)); bG[:, M:] = -C; A_blks.append(bG); b_blks.append(np.zeros(NU))
        Cm = C[mask]
        bD = np.zeros((len(Cm), 2 * M)); bD[:, :M] = Cm; bD[:, M:] = -Cm
        A_blks.append(bD); b_blks.append(np.zeros(len(Cm)))
        c_main = np.zeros(2 * M)
        for i in range(M):
            if isp_s[i]:
                c_main[i] = m_s[i] * (m_out / T - 1.0)
                c_main[M + i] = m_s[i]
        res = linprog(c_main, A_ub=np.vstack(A_blks), b_ub=np.concatenate(b_blks),
                      bounds=[(-1, 1)] * (2 * M), method='highs')
        return bool(res.success and res.fun < -1e-3)

    linf_vals = np.max(np.abs(KH[dedup]), axis=1)
    max_R = int(np.max(linf_vals)) if len(linf_vals) else 0
    cands = []
    seen_len = set()
    for R in range(2, max_R + 1):
        sub = dedup[(in_span[dedup]) | (linf_vals <= R)]
        if len(sub) in seen_len:
            continue
        seen_len.add(len(sub))
        B_sub = build_monomial_basis(K, Ha[sub], d_ker, extra_pad=0)
        if len(B_sub) >= len(full_B):
            break
        B_set = set(B_sub)
        if not all(any(tuple(m[d] + int(K[d, i]) for d in range(d_ker)) in B_set for m in B_sub) for i in range(a)):
            continue
        if lp_feasible(sub):
            cands.append(sub)
            # Also try R+1 if |B| <= 160 in case R is tight for degree-1 SOS
            if len(cands) >= 2:
                break
    if not cands:
        cands.append(dedup)
    return cands


def solve_dr_sdp(n, r, a, K, xHi, yCut, tVal, B, H_keep, wt_keep, KH_keep, in_span_keep, mult_keep,
                 eps_psd=2e-4, eps_lin=1e-4, max_iter=3500, rho_scale=1.0, seed_fg=None):
    """
    Joint Douglas-Rachford SDP over:
      - f_h, g_h (h = 0..M-1)
      - Real symmetric PSD matrices Q_F, Q_G (|B| x |B|),
      - Real symmetric PSD matrices Q_{S_i} (|B| x |B|), Q_{P_i} (|B_{P_i}| x |B_{P_i}|) for i = 0..a-1.
    Uses exact prefactored Cholesky projection onto the linear frequency-matching subspace!
    """
    d_ker = K.shape[0]
    m_out = n - a
    T = float(tVal)
    yC = float(yCut)
    max_e = m_out if m_out % 2 == 0 else m_out - 1
    max_o = m_out if m_out % 2 == 1 else m_out - 1
    M = len(H_keep)
    nB = len(B)
    B_idx = {m: idx for idx, m in enumerate(B)}

    # Strip bases B_{P_i} = {m in B : m + k_i in B}
    # If K[:, i] has opposite sign, note cos(-k_i u) = cos(k_i u), so B_{P_i} with +k_i or -k_i is same up to shift!
    B_P = []
    for i in range(a):
        ki = tuple(int(K[d, i]) for d in range(d_ker))
        bp = [m for m in B if tuple(m[d] + ki[d] for d in range(d_ker)) in B_idx]
        if len(bp) == 0:
            return None
        B_P.append(bp)

    # Enumerate ALL canonical nonzero + zero frequencies in B - B (mod sign, keeping canon >= -canon)
    freq_set = set()
    for p in range(nB):
        mp = B[p]
        for q in range(nB):
            mq = B[q]
            diff = tuple(mp[d] - mq[d] for d in range(d_ker))
            ndiff = tuple(-x for x in diff)
            cf = diff if diff <= ndiff else ndiff
            freq_set.add(cf)
    # Also ensure every KH_keep[h] is in freq_set
    for i in range(M):
        kh = tuple(int(x) for x in KH_keep[i])
        nkh = tuple(-x for x in kh)
        cf = kh if kh <= nkh else nkh
        if cf not in freq_set:
            return None  # Basis B doesn't cover all H_keep!
    freqs = sorted(freq_set)
    nF = len(freqs)
    f_idx = {fr: idx for idx, fr in enumerate(freqs)}
    zero_fr = (0,) * d_ker
    assert zero_fr in f_idx

    # Helper: map real symmetric matrix Q (size m x m) -> canonical frequency coefficients
    # For real symmetric Q: coeff(0) = sum_{p=q} Q_{pp}; for cf != 0:
    # sum_{m_p - m_q = cf} Q_{pq} = sum_{m_p - m_q = -cf} Q_{pq} (by symmetry!).
    # So total coefficient of e^{2pi i cf u} is sum_{m_p - m_q = cf} Q_{pq}.
    # In canonical freq coordinates (representing coeff of e^{2pi i cf u} for each cf in freqs):
    # Note: for each (p, q) pair with p <= q:
    #   if p == q: contributes 1 to zero_fr
    #   if p < q: diff = m_p - m_q != 0, cf = min(diff, -diff) -> pair (p,q) and (q,p) contribute
    #             1 to cf (and 1 to -cf), i.e., Q_{pq} contributes 1 to coeff(cf)!
    #Wait: check that!
    #   sum_{p, q} Q_{pq} e^{i(m_p - m_q) u} = sum_p Q_{pp} + sum_{p < q} Q_{pq} (e^{i(m_p-m_q)u} + e^{-i(m_p-m_q)u}).
    # So the coefficient of e^{i cf u} (for cf != 0) is EXACTLY sum_{p < q : min(m_p-m_q, m_q-m_p) == cf} Q_{pq}!
    # And for cf == 0: sum_{p} Q_{pp}!
    # Let's pack each symmetric matrix Q (m x m) into its upper-triangular vector u of length m*(m+1)//2
    # with Frobenius-preserving inner product weights: diagonal entries weight 1, off-diagonal weight sqrt(2)!
    # Wait: even simpler! Store FULL symmetric entries or scale off-diag by sqrt(2) so Euclidean norm == Frobenius norm!

    # Build sparse frequency-extraction structures for B and each B_P[i]!
    # For a symmetric matrix Q on basis B (stored as full flattened nB*nB, symmetric):
    #   c_Q[idx] = sum_{(p,q) in map_B[idx]} Q[p, q], where for cf == 0 it's {(p, p)} and
    #   for cf != 0 it's {(p, q) : m_p - m_q == cf} (note: if Q is symmetric, sum_{m_p-m_q=cf} Q_{pq}
    #   has exact count cnt_B[idx], and adjoint distributes equally over BOTH (p,q) with m_p-m_q=cf
    #   AND (q,p) with m_q-m_p=cf, with weight 1/2 each, so symmetry is preserved!).
    # WAIT: Check exact Euclidean projection onto {x : A x = 0} in the FULL Frobenius inner product!
    # Let's define each matrix variable Q as an n x n symmetric matrix with inner product <Q, R> = tr(Q R).
    # For a linear functional L(Q) = sum_{m_p - m_q = cf} Q_{pq}:
    #   Its symmetric gradient G_{cf} has (G_{cf})_{pq} = 1 if (m_p - m_q == 0 and cf == 0),
    #   and for cf != 0: (G_{cf})_{pq} = 1/2 if (m_p - m_q == cf or m_q - m_p == cf), else 0!
    #   CHECK: <G_{cf}, Q> = (1/2) sum_{m_p - m_q = cf} Q_{pq} + (1/2) sum_{m_q - m_p = cf} Q_{pq} = sum_{m_p - m_q = cf} Q_{pq} = L(Q)!
    #   AND notice: for DISTINCT cf1 != cf2 in freqs, the supports of G_{cf1} and G_{cf2} are COMPLETELY DISJOINT!
    #   AND <G_{cf}, G_{cf}> =
    #       nB                  if cf == 0
    #       (1/2) * cnt(cf)     if cf != 0   (where cnt(cf) = #{(p,q) : m_p - m_q == cf})!
    # WHOA!! Because the G_{cf} are MUTUALLY ORTHOGONAL across all cf in freqs,
    # A_B * A_B^T is DIAGONAL with entries w_B[cf] = nB (cf=0) or 0.5*cnt(cf) (cf!=0)!!

    # Now compute the exact linear map for (cos(k_i u) - yCut) * P_i(u):
    # Let c_P(tau) = <G^P_{tau}, Q_{P_i}> be the freq-tau coeff of P_i(u) (tau in P-freqs).
    # Wait: for any frequency omega in freqs (representing e^{2pi i omega u}):
    #   coeff of e^{2pi i omega u} in (cos(k_i u) - yCut) * P_i(u) is:
    #     0.5 * coeff_{P_i}(omega - k_i) + 0.5 * coeff_{P_i}(omega + k_i) - yC * coeff_{P_i}(omega)
    #   where coeff_{P_i}(tau) = coeff_{P_i}(-tau) = coeff_{P_i}(canon(tau))!
    # Let's check omega = 0!
    #   0.5 * coeff_{P_i}(-k_i) + 0.5 * coeff_{P_i}(+k_i) - yC * coeff_{P_i}(0)
    #   = coeff_{P_i}(canon(k_i)) - yC * coeff_{P_i}(0)! EXACT!
    # Let's check omega != 0!
    #   0.5 * coeff_{P_i}(canon(omega - k_i)) + 0.5 * coeff_{P_i}(canon(omega + k_i)) - yC * coeff_{P_i}(omega)!
    #   (If omega - k_i == 0, coeff_{P_i}(0) is just the constant term of P_i! Still 0.5 * coeff_{P_i}(0)!)
    #   Wait: check e^{i 0 u} * (e^{i k_i u} + e^{-i k_i u}) / 2 = 0.5 e^{i k_i u} + 0.5 e^{-i k_i u}:
    #   at omega = canon(k_i) != 0, omega - k_i (or omega + k_i) is 0, so coeff is 0.5 * coeff_{P_i}(0)! EXACT!!

    # Build sparse index arrays for B:
    pair_cf_B = np.empty((nB, nB), dtype=np.int32)
    cnt_B = np.zeros(nF, dtype=np.float64)
    for p in range(nB):
        mp = B[p]
        for q in range(nB):
            mq = B[q]
            diff = tuple(mp[d] - mq[d] for d in range(d_ker))
            ndiff = tuple(-x for x in diff)
            cf = diff if diff <= ndiff else ndiff
            idx = f_idx[cf]
            pair_cf_B[p, q] = idx
            cnt_B[idx] += 1.0
    # Note: for cf == 0, cnt_B[idx] = nB (since p == q); for cf != 0, BOTH (p,q) and (q,p) hit idx,
    # so cnt_B[idx] = 2 * #{p < q : ...}!
    # Therefore:
    #   L_B(Q)[idx] = sum_{(p,q): pair_cf_B[p,q]==idx} Q[p,q] * (1.0 if cf==0 else 0.5)
    #   and gradient G_idx has value (1.0 if cf==0 else 0.5) on {(p,q): pair_cf_B[p,q]==idx}
    #   so ||G_idx||_F^2 = cnt_B[idx] * (1.0 if cf==0 else 0.25) =: diag_B[idx]!
    is_zero_fr = np.array([fr == zero_fr for fr in freqs], dtype=bool)
    scale_B = np.where(is_zero_fr, 1.0, 0.5)
    diag_B = np.where(is_zero_fr, cnt_B, 0.25 * cnt_B)  # strictly > 0 for all idx in 0..nF-1!
    assert np.all(diag_B > 0)
    flat_cf_B = pair_cf_B.ravel()

    # Build sparse structures for each strip P_i:
    P_info = []
    for i in range(a):
        bp = B_P[i]
        mP = len(bp)
        ki = tuple(int(K[d, i]) for d in range(d_ker))
        pair_cf_P = np.empty((mP, mP), dtype=np.int32)
        cnt_P = np.zeros(nF, dtype=np.float64)
        for p in range(mP):
            mp = bp[p]
            for q in range(mP):
                mq = bp[q]
                diff = tuple(mp[d] - mq[d] for d in range(d_ker))
                ndiff = tuple(-x for x in diff)
                cf = diff if diff <= ndiff else ndiff
                idx = f_idx[cf]
                pair_cf_P[p, q] = idx
                cnt_P[idx] += 1.0
        diag_P = np.where(is_zero_fr, cnt_P, 0.25 * cnt_P)  # >= 0 (0 if tau not in B_P - B_P)
        # Linear operator M_i : R^{nF} -> R^{nF} mapping c_P -> coeff of (cos(k_i u) - yC) * P_i(u)
        M_i = np.zeros((nF, nF), dtype=np.float64)
        for o_idx, om in enumerate(freqs):
            # -yC * c_P[o_idx]
            if diag_P[o_idx] > 0:
                M_i[o_idx, o_idx] -= yC
            for sgn in (-1, 1):
                sh = tuple(om[d] + sgn * ki[d] for d in range(d_ker))
                nsh = tuple(-x for x in sh)
                cfs = sh if sh <= nsh else nsh
                t_idx = f_idx.get(cfs, -1)
                if t_idx >= 0 and diag_P[t_idx] > 0:
                    M_i[o_idx, t_idx] += 0.5
        P_info.append((mP, pair_cf_P.ravel(), diag_P, M_i))

    # Build linear operator E : R^M -> R^{nF} mapping f_h -> coeff of e^{2pi i cf u} in F(u)!
    # Check F(u) in checkTernaryRieszSOSCert:
    #   if wt[h] == 0: adds (kh, f_h)  (note kh == 0!) -> coeff(0) += f_h
    #   if wt[h] > 0:  adds (kh, f_h) and (-kh, f_h):
    #     - if kh == 0 (inSpan!): adds 2 * f_h to coeff(0)!
    #     - if kh != 0: adds f_h to coeff(cf) (and f_h to -cf)!
    E = np.zeros((nF, M), dtype=np.float64)
    for h_i in range(M):
        kh = tuple(int(x) for x in KH_keep[h_i])
        nkh = tuple(-x for x in kh)
        cf = kh if kh <= nkh else nkh
        idx = f_idx[cf]
        if cf == zero_fr:
            E[idx, h_i] += 1.0 if wt_keep[h_i] == 0 else 2.0
        else:
            E[idx, h_i] += 1.0

    # Assemble the EXACT Gram matrix A A^T in RESCALED variables:
    #   g_tilde = g / T, QG_tilde = QG / T, QS_tilde = QS / T, QP_tilde = QP / T!
    # This eliminates T^2 (~2000) conditioning completely!
    # Constraints:
    #   (F)   E f - L_B(Q_F) = 0
    #   (G)   E g_t - L_B(Q_Gt) = 0
    #   (D_i) E g_t - E f - L_B(Q_St_i) - M_i L_{P_i}(Q_Pt_i) = 0
    EEt = E @ E.T
    N_eq = (a + 2) * nF
    AAT = np.zeros((N_eq, N_eq), dtype=np.float64)
    AAT[0:nF, 0:nF] = EEt + np.diag(diag_B)
    AAT[nF:2*nF, nF:2*nF] = EEt + np.diag(diag_B)
    for i in range(a):
        s_i = (2 + i) * nF
        e_i = s_i + nF
        AAT[0:nF, s_i:e_i] = -EEt
        AAT[s_i:e_i, 0:nF] = -EEt
        AAT[nF:2*nF, s_i:e_i] = EEt
        AAT[s_i:e_i, nF:2*nF] = EEt
        _, _, diag_P, M_i = P_info[i]
        MP = M_i * diag_P[None, :]
        AAT[s_i:e_i, s_i:e_i] = 2.0 * EEt + np.diag(diag_B) + MP @ M_i.T
        for j in range(i + 1, a):
            s_j = (2 + j) * nF
            e_j = s_j + nF
            AAT[s_i:e_i, s_j:e_j] = 2.0 * EEt
            AAT[s_j:e_j, s_i:e_i] = 2.0 * EEt

    cho_AAT = cho_factor(AAT, lower=True, check_finite=False)

    # Fast L_B(Q) and L_B^T(y) using np.bincount!
    def L_B(Q):
        return np.bincount(flat_cf_B, weights=Q.ravel(), minlength=nF) * scale_B

    def L_B_adj(y):
        return (y * scale_B)[pair_cf_B]

    def L_P(i, Q):
        _, flat_cf_P, _, _ = P_info[i]
        return np.bincount(flat_cf_P, weights=Q.ravel(), minlength=nF) * scale_B

    def L_P_adj(i, y):
        mP, flat_cf_P, _, _ = P_info[i]
        return (y * scale_B)[flat_cf_P].reshape(mP, mP)

    def proj_affine(f, g, QF, QG, QS, QP):
        Ef = E @ f
        Eg = E @ g
        Ed = Eg - Ef
        r_vec = np.empty(N_eq, dtype=np.float64)
        r_vec[0:nF] = Ef - L_B(QF)
        r_vec[nF:2*nF] = Eg - L_B(QG)
        for i in range(a):
            _, _, _, M_i = P_info[i]
            r_vec[(2 + i)*nF:(3 + i)*nF] = Ed - L_B(QS[i]) - M_i @ L_P(i, QP[i])
        lam = cho_solve(cho_AAT, r_vec, check_finite=False)
        lamF = lam[0:nF]
        lamG = lam[nF:2*nF]
        lamD_sum = np.zeros(nF, dtype=np.float64)
        QS_out = []
        QP_out = []
        for i in range(a):
            lamDi = lam[(2 + i)*nF:(3 + i)*nF]
            lamD_sum += lamDi
            _, _, _, M_i = P_info[i]
            QS_out.append(QS[i] + L_B_adj(lamDi))
            QP_out.append(QP[i] + L_P_adj(i, M_i.T @ lamDi))
        f_out = f - E.T @ (lamF - lamD_sum)
        g_out = g - E.T @ (lamG + lamD_sum)
        QF_out = QF + L_B_adj(lamF)
        QG_out = QG + L_B_adj(lamG)
        return f_out, g_out, QF_out, QG_out, QS_out, QP_out

    # Rescaled per-h linear inequality constraints on (f_h, g_tilde_h):
    #   mainObj / T = sum mult * ((m_out/T - 1) f + g_tilde) <= -1.0!
    c_f = np.zeros(M, dtype=np.float64)
    c_g = np.zeros(M, dtype=np.float64)
    for i in range(M):
        if in_span_keep[i]:
            c_f[i] = mult_keep[i] * (m_out / T - 1.0)
            c_g[i] = mult_keep[i]
    c_norm2 = float(np.dot(c_f, c_f) + np.dot(c_g, c_g))

    h_cons = []
    for i in range(M):
        cons = []
        if wt_keep[i] % 2 == 0:
            w_min = 2 if (wt_keep[i] == 0 or in_span_keep[i]) else 0
            for wo in sorted(set([w_min, max_e])):
                if wo <= m_out:
                    cons.append(((m_out - 2.0 * wo) / T - 1.0, 1.0))
        elif m_out >= 1:
            for wo in sorted(set([1, max_o])):
                if wo <= m_out:
                    cons.append((1.0 - (m_out - 2.0 * wo) / T, -1.0))
        h_cons.append(cons)

    def proj_fg_cone(f_in, g_in):
        f = f_in.copy()
        g = g_in.copy()
        pf = np.zeros(M); pg = np.zeros(M)
        qf = np.zeros(M); qg = np.zeros(M)
        for _ in range(10):
            # Project onto per-h half-spaces (exact 2-constraint projection in 2D)
            tf = f + pf; tg = g + pg
            for i in range(M):
                cons = h_cons[i]
                if not cons:
                    continue
                x0, y0 = tf[i], tg[i]
                if len(cons) == 1:
                    a1, b1 = cons[0]
                    v1 = a1 * x0 + b1 * y0 + eps_lin
                    if v1 > 0:
                        d1 = a1 * a1 + b1 * b1
                        x0 -= (v1 / d1) * a1
                        y0 -= (v1 / d1) * b1
                else:
                    a1, b1 = cons[0]; a2, b2 = cons[1]
                    v1 = a1 * x0 + b1 * y0 + eps_lin
                    v2 = a2 * x0 + b2 * y0 + eps_lin
                    if v1 > 0 or v2 > 0:
                        # Try projecting onto line 1, line 2, or intersection
                        d1 = a1 * a1 + b1 * b1
                        d2 = a2 * a2 + b2 * b2
                        best = None
                        x1 = x0 - (v1 / d1) * a1; y1 = y0 - (v1 / d1) * b1
                        if a2 * x1 + b2 * y1 <= -eps_lin + 1e-12:
                            best = ((x1 - x0)**2 + (y1 - y0)**2, x1, y1)
                        x2 = x0 - (v2 / d2) * a2; y2 = y0 - (v2 / d2) * b2
                        if a1 * x2 + b1 * y2 <= -eps_lin + 1e-12:
                            dist2 = (x2 - x0)**2 + (y2 - y0)**2
                            if best is None or dist2 < best[0]:
                                best = (dist2, x2, y2)
                        det = a1 * b2 - a2 * b1
                        if abs(det) > 1e-12:
                            # a1 x + b1 y = -eps_lin, a2 x + b2 y = -eps_lin
                            xi = (-eps_lin * b2 + eps_lin * b1) / det
                            yi = (a1 * (-eps_lin) - a2 * (-eps_lin)) / det
                            disti = (xi - x0)**2 + (yi - y0)**2
                            if best is None or disti < best[0]:
                                best = (disti, xi, yi)
                        if best is not None:
                            x0, y0 = best[1], best[2]
                tf[i], tg[i] = x0, y0
            pf = f + pf - tf; pg = g + pg - tg
            f, g = tf, tg
            # Project onto mainObj <= -1.0
            tf = f + qf; tg = g + qg
            val = float(np.dot(c_f, tf) + np.dot(c_g, tg))
            if val > -1.0:
                step = (val + 1.0) / c_norm2
                tf -= step * c_f
                tg -= step * c_g
            qf = f + qf - tf; qg = g + qg - tg
            f, g = tf, tg
        return f, g

    def proj_psd(Q, eps):
        vals, vecs = eigh(Q, check_finite=False)
        vals = np.maximum(vals, eps)
        return (vecs * vals) @ vecs.T

    def proj_cone(f, g, QF, QG, QS, QP):
        f2, g2 = proj_fg_cone(f, g)
        QF2 = proj_psd(QF, eps_psd)
        QG2 = proj_psd(QG, eps_psd)
        QS2 = [proj_psd(q, eps_psd) for q in QS]
        QP2 = [proj_psd(q, 0.0) for q in QP]
        return f2, g2, QF2, QG2, QS2, QP2

    # Initialize
    if seed_fg is not None:
        z_f, z_g = seed_fg[0].copy(), seed_fg[1].copy()
    else:
        z_f = np.zeros(M, dtype=np.float64)
        z_g = np.zeros(M, dtype=np.float64)
    z_QF = np.eye(nB) * (eps_psd * 10)
    z_QG = np.eye(nB) * (eps_psd * 10)
    z_QS = [np.eye(nB) * (eps_psd * 10) for _ in range(a)]
    z_QP = [np.zeros((len(B_P[i]), len(B_P[i]))) for i in range(a)]

    # Run Douglas-Rachford: x = P_cone(z), y = P_affine(2x - z), z <- z + alpha * (y - x)
    alpha = 1.4
    for it in range(1, max_iter + 1):
        xf, xg, xQF, xQG, xQS, xQP = proj_cone(z_f, z_g, z_QF, z_QG, z_QS, z_QP)
        yf, yg, yQF, yQG, yQS, yQP = proj_affine(
            2*xf - z_f, 2*xg - z_g, 2*xQF - z_QF, 2*xQG - z_QG,
            [2*xQS[i] - z_QS[i] for i in range(a)],
            [2*xQP[i] - z_QP[i] for i in range(a)])
        if it % 25 == 0 or it == max_iter:
            Ef = E @ xf; Eg = E @ xg; Ed = Eg - Ef
            res_F = np.max(np.abs(Ef - L_B(xQF)))
            res_G = np.max(np.abs(Eg - L_B(xQG)))
            res_D = max(float(np.max(np.abs(Ed - L_B(xQS[i]) - P_info[i][3] @ L_P(i, xQP[i])))) for i in range(a))
            max_res = max(res_F, res_G, res_D)
            if max_res < eps_psd * 0.2:
                return (xf, xg * T, xQF, xQG * T, [q * T for q in xQS], [q * T for q in xQP], B, B_P, it, max_res)
        z_f += alpha * (yf - xf)
        z_g += alpha * (yg - xg)
        z_QF += alpha * (yQF - xQF)
        z_QG += alpha * (yQG - xQG)
        for i in range(a):
            z_QS[i] += alpha * (yQS[i] - xQS[i])
            z_QP[i] += alpha * (yQP[i] - xQP[i])

    Ef = E @ xf; Eg = E @ xg; Ed = Eg - Ef
    res_F = np.max(np.abs(Ef - L_B(xQF)))
    res_G = np.max(np.abs(Eg - L_B(xQG)))
    res_D = max(float(np.max(np.abs(Ed - L_B(xQS[i]) - P_info[i][3] @ L_P(i, xQP[i])))) for i in range(a))
    max_res = max(res_F, res_G, res_D)
    if max_res < eps_psd * 0.5:
        return (xf, xg * T, xQF, xQG * T, [q * T for q in xQS], [q * T for q in xQP], B, B_P, max_iter, max_res)
    return None


def expand_sos_exact(sos_terms):
    """Fast exact Fraction polynomial dict {freq_tuple: Fraction} via integer inner accumulation."""
    poly = {}
    for w, pairs in sos_terms:
        if w == 0 or not pairs:
            continue
        d = len(pairs[0][0])
        int_acc = {}
        n = len(pairs)
        if d == 1:
            for i in range(n):
                m0, ci = pairs[i][0][0], pairs[i][1]
                for j in range(n):
                    fr = (m0 - pairs[j][0][0],)
                    int_acc[fr] = int_acc.get(fr, 0) + ci * pairs[j][1]
        elif d == 2:
            for i in range(n):
                (m0, m1), ci = pairs[i][0], pairs[i][1]
                for j in range(n):
                    (n0, n1), cj = pairs[j][0], pairs[j][1]
                    fr = (m0 - n0, m1 - n1)
                    int_acc[fr] = int_acc.get(fr, 0) + ci * cj
        else:
            for i in range(n):
                mi, ci = pairs[i]
                for j in range(n):
                    mj, cj = pairs[j]
                    fr = tuple(mi[k] - mj[k] for k in range(d))
                    int_acc[fr] = int_acc.get(fr, 0) + ci * cj
        for fr, s in int_acc.items():
            if s != 0:
                poly[fr] = poly.get(fr, Fraction(0)) + w * s
    return {k: v for k, v in poly.items() if v != 0}


def mul_cos_sub_ycut_exact(ki, yCut, poly):
    out = {}
    half = Fraction(1, 2)
    negY = -yCut
    for fr, c in poly.items():
        fp = tuple(fr[d] + ki[d] for d in range(len(fr)))
        fm = tuple(fr[d] - ki[d] for d in range(len(fr)))
        out[fp] = out.get(fp, Fraction(0)) + c * half
        out[fm] = out.get(fm, Fraction(0)) + c * half
        out[fr] = out.get(fr, Fraction(0)) + c * negY
    return {k: v for k, v in out.items() if v != 0}


def quantize_psd_to_sos(Q, B, S_int=10000, D_w=100000, drop_tol=1e-9, shrink=0.0):
    """
    Quantize real symmetric PSD Q to compact exact SOSTermQ list [(Fraction, [(m, int), ...])].
    Prefers pivoted/lower-triangular Cholesky `Q - shrink*I = L L^T` when PD (2x fewer entries
    and 3x faster Lean `expandSOSTerms`!), falling back to `eigh` for rank-deficient matrices.
    """
    m = len(B)
    S2 = S_int * S_int
    if shrink > 0.0:
        Q_use = Q - shrink * np.eye(m)
    else:
        Q_use = Q
    # Try Cholesky first if Q_use is strictly PD (much sparser triangular columns!)
    try:
        L = np.linalg.cholesky(Q_use)
        sos = []
        for k in range(m):
            v = L[k:, k]
            mx = float(np.max(np.abs(v)))
            if mx * mx <= drop_tol:
                continue
            v_norm = v / mx
            c_int = [int(round(float(x) * S_int)) for x in v_norm]
            pairs = [(B[k + j], c_int[j]) for j in range(len(v)) if c_int[j] != 0]
            if not pairs:
                continue
            w_scaled = mx * mx
            w_num = int(round(w_scaled * D_w))
            if w_num <= 0:
                continue
            sos.append((Fraction(w_num, D_w * S2), pairs))
        return sos
    except np.linalg.LinAlgError:
        pass
    vals, vecs = eigh(Q)
    sos = []
    for k in range(len(vals)):
        lam = float(vals[k]) - shrink
        if lam <= drop_tol:
            continue
        v = vecs[:, k]
        mx = float(np.max(np.abs(v)))
        if mx < 1e-12:
            continue
        v_norm = v / mx
        c_int = [int(round(float(x) * S_int)) for x in v_norm]
        pairs = [(B[j], c_int[j]) for j in range(len(B)) if c_int[j] != 0]
        if not pairs:
            continue
        w_scaled = lam * mx * mx
        w_num = int(round(w_scaled * D_w))
        if w_num <= 0:
            continue
        sos.append((Fraction(w_num, D_w * S2), pairs))
    return sos


def compress_psd_low_rank(Q, B, d_ker, target_ranks, slack_frac=0.65, n_iter=35):
    """
    Fast Stage-2 rank-k alternating-projection compressor on {Q_low >= 0, rank <= k}
    holding back `slack_frac * lam_min * I` as exact diagonal-dominance margin!
    Returns a low-rank PSD matrix Q_low (whose frequencies match Q - s*I closely) or None.
    """
    m = len(B)
    if m <= 3:
        return None
    vals0 = np.linalg.eigvalsh(Q)
    lam_min = float(vals0[0])
    # Build diagonal Gram frequency projector L_B on B
    zero_fr = (0,) * d_ker
    f_idx = {}
    freqs = []
    pair_cf = np.empty((m, m), dtype=np.int32)
    for p in range(m):
        mp = B[p]
        for q in range(m):
            mq = B[q]
            diff = tuple(mp[d] - mq[d] for d in range(d_ker))
            ndiff = tuple(-x for x in diff)
            cf = diff if diff <= ndiff else ndiff
            idx = f_idx.get(cf)
            if idx is None:
                idx = len(freqs); f_idx[cf] = idx; freqs.append(cf)
            pair_cf[p, q] = idx
    nF = len(freqs)
    flat_cf = pair_cf.ravel()
    cnt = np.bincount(flat_cf, minlength=nF).astype(np.float64)
    is_z = np.array([fr == zero_fr for fr in freqs], dtype=bool)
    scale = np.where(is_z, 1.0, 0.5)
    diag = np.where(is_z, cnt, 0.25 * cnt)
    def L_op(M):
        return np.bincount(flat_cf, weights=M.ravel(), minlength=nF) * scale
    def L_adj(y):
        return (y * scale)[pair_cf]

    s = max(0.0, slack_frac * lam_min)
    Q0 = Q - s * np.eye(m)
    target = L_op(Q0)
    z0_idx = f_idx[zero_fr]
    # Budget for 2 * sum_{fr != 0} |err_fr| must stay strictly below s * m * 0.75 (or < 1e-5 if s==0)
    budget = s * m * 0.75 if s > 0 else 1e-5

    for rk in target_ranks:
        if rk >= m - 2:
            continue
        Z = Q0.copy()
        best_Z = None
        for it in range(n_iter):
            # Project onto rank <= rk, PSD
            vals, vecs = eigh(Z, check_finite=False)
            if rk < m:
                vals[:m - rk] = 0.0
            vals = np.maximum(vals, 0.0)
            Z_psd = (vecs * vals) @ vecs.T
            diff_f = target - L_op(Z_psd)
            l1_off = 2.0 * float(np.sum(np.abs(diff_f[~is_z])))
            d0_rem = s * m + float(diff_f[z0_idx])
            if s > 0 and l1_off < d0_rem * 0.80 and d0_rem > 0:
                best_Z = Z_psd
                break
            if s == 0 and float(np.max(np.abs(diff_f))) < 1e-5:
                best_Z = Z_psd
                break
            # Project onto {L_op(M) = target}
            Z = Z_psd + L_adj(diff_f / diag)
        if best_Z is not None:
            return best_Z
    return None


def fixup_exact_sos(target_poly, Q_approx, B, d_ker, S_int=10000, D_w=100000):
    """
    Quantize Q_approx (dropping floor eigenvalues `<= lam_min`) to integer-eigenvector SOS,
    then add exact 2-monomial diagonal-dominance fixup matching `target_poly` BIT-EXACTLY!
    """
    m = len(B)
    vals = np.linalg.eigvalsh(Q_approx)
    lam_min = float(vals[0])

    cands = []
    # Fast low-rank compression only when cheap (d_ker == 1 or m <= 45)
    if d_ker == 1 and m > 4:
        Q_lr = compress_psd_low_rank(Q_approx, B, d_ker, [2, 4], slack_frac=0.65, n_iter=20)
        if Q_lr is not None:
            cands.append((Q_lr, 0.0, 1e-8))
    elif m <= 45:
        Q_lr = compress_psd_low_rank(Q_approx, B, d_ker, [6, 12], slack_frac=0.65, n_iter=15)
        if Q_lr is not None:
            cands.append((Q_lr, 0.0, 1e-8))
    # Try Cholesky with 0.85 * lam_min first (guaranteed PD, triangular -> 2x smaller!),
    # then eigh-based shrink fallback if needed!
    for shrink_fac, dtol in [(0.92, 1e-6), (0.85, 1e-8), (1.00, 1e-8), (0.50, 1e-10)]:
        cands.append((Q_approx, max(0.0, shrink_fac * lam_min), dtol))

    for Q_use, shrink, dtol in cands:
        sos = quantize_psd_to_sos(Q_use, B, S_int=S_int, D_w=D_w, drop_tol=dtol, shrink=shrink)
        cur = expand_sos_exact(sos)
        all_fr = set(target_poly.keys()) | set(cur.keys())
        delta = {}
        for fr in all_fr:
            dval = target_poly.get(fr, Fraction(0)) - cur.get(fr, Fraction(0))
            if dval != 0:
                delta[fr] = dval
        zero_fr = (0,) * d_ker
        need = {fr for fr in delta if fr != zero_fr and fr > tuple(-x for x in fr)}
        d0 = delta.get(zero_fr, Fraction(0))
        l1_need = sum(2 * abs(delta[fr]) for fr in need)
        if d0 < l1_need:
            continue
        rep_pair = {}
        if need:
            for p in range(m):
                mp = B[p]
                for q in range(m):
                    diff = tuple(mp[d] - B[q][d] for d in range(d_ker))
                    if diff in need and diff not in rep_pair:
                        rep_pair[diff] = (mp, B[q])
                        if len(rep_pair) == len(need):
                            break
                if len(rep_pair) == len(need):
                    break
        ok = True
        for fr in sorted(need):
            dv = delta[fr]
            nfr = tuple(-x for x in fr)
            if delta.get(nfr, Fraction(0)) != dv or fr not in rep_pair:
                ok = False
                break
            m1, m2 = rep_pair[fr]
            if dv > 0:
                sos.append((dv, [(m1, 1), (m2, 1)]))
                d0 -= 2 * dv
            else:
                sos.append((-dv, [(m1, 1), (m2, -1)]))
                d0 -= 2 * (-dv)
        if not ok or d0 < 0:
            continue
        if d0 > 0:
            sos.append((d0, [(zero_fr, 1)]))
        return sos
    return None


def round_and_encode(n, r, a, K, xHi, yCut, tVal, sol, H_keep, wt_keep, KH_keep, in_span_keep,
                     D_fg=5000, S_int=800, D_w=200000):
    """Convert DR solution to a bit-exact verified encoded integer-stream TernaryRieszSOSCert!"""
    xf, xg, xQF, xQG, xQS, xQP, B, B_P, _, _ = sol
    d_ker = K.shape[0]
    m_out = n - a
    max_e = m_out if m_out % 2 == 0 else m_out - 1
    max_o = m_out if m_out % 2 == 1 else m_out - 1
    M = len(H_keep)
    mOutSubT = Fraction(m_out) - tVal

    # Step 1: Round (f_h, g_h) inward to guarantee exact wo inequalities!
    fg_tern = []
    main_obj = Fraction(0)
    f_poly = {}
    g_poly = {}
    d_poly = {}
    for i in range(M):
        h_tup = tuple(int(x) for x in H_keep[i])
        wt = int(wt_keep[i])
        kh = tuple(int(x) for x in KH_keep[i])
        in_sp = bool(in_span_keep[i])
        fh = Fraction(int(round(float(xf[i]) * D_fg)), D_fg)
        # Compute exact valid bound for g_h given fh:
        gh_raw = Fraction(int(round(float(xg[i]) * D_fg)), D_fg)
        if wt % 2 == 0:
            w_min = 2 if (wt == 0 or in_sp) else 0
            ub = None
            for wo in set([w_min, max_e]):
                if wo <= m_out:
                    cand = -((mOutSubT - 2 * wo) * fh)
                    ub = cand if ub is None else min(ub, cand)
            if ub is not None and gh_raw > ub:
                # Floor to D_fg grid <= ub
                gh = Fraction(math.floor(ub * D_fg), D_fg)
            else:
                gh = gh_raw
        else:
            if m_out >= 1:
                lb = None
                for wo in set([1, max_o]):
                    if wo <= m_out:
                        cand = -((mOutSubT - 2 * wo) * fh)
                        lb = cand if lb is None else max(lb, cand)
                if lb is not None and gh_raw < lb:
                    gh = Fraction(math.ceil(lb * D_fg), D_fg)
                else:
                    gh = gh_raw
            else:
                gh = gh_raw
        if fh == 0 and gh == 0:
            continue
        fg_tern.append((h_tup, fh, gh))
        mult = Fraction(1) if wt == 0 else Fraction(2)
        if in_sp:
            main_obj += mult * (gh + mOutSubT * fh)
        dh = gh - tVal * fh
        if wt == 0:
            f_poly[kh] = f_poly.get(kh, Fraction(0)) + fh
            g_poly[kh] = g_poly.get(kh, Fraction(0)) + gh
            d_poly[kh] = d_poly.get(kh, Fraction(0)) + dh
        else:
            nkh = tuple(-x for x in kh)
            f_poly[kh] = f_poly.get(kh, Fraction(0)) + fh
            f_poly[nkh] = f_poly.get(nkh, Fraction(0)) + fh
            g_poly[kh] = g_poly.get(kh, Fraction(0)) + gh
            g_poly[nkh] = g_poly.get(nkh, Fraction(0)) + gh
            d_poly[kh] = d_poly.get(kh, Fraction(0)) + dh
            d_poly[nkh] = d_poly.get(nkh, Fraction(0)) + dh

    f_poly = {k: v for k, v in f_poly.items() if v != 0}
    g_poly = {k: v for k, v in g_poly.items() if v != 0}
    d_poly = {k: v for k, v in d_poly.items() if v != 0}
    if main_obj >= 0:
        return None
    # Sort fg_tern strictly ascending by h_tup (exact match to vecLtI!)
    fg_tern.sort(key=lambda x: x[0])

    # Step 2: Exact SOS for F and G!
    sosF = fixup_exact_sos(f_poly, xQF, B, d_ker, S_int=S_int, D_w=D_w)
    if sosF is None:
        return None
    sosG = fixup_exact_sos(g_poly, xQG, B, d_ker, S_int=S_int, D_w=D_w)
    if sosG is None:
        return None

    # Step 3: Exact SOS for each strip i = 0..a-1!
    strips = []
    for i in range(a):
        ki = tuple(int(K[d, i]) for d in range(d_ker))
        pTerms = quantize_psd_to_sos(xQP[i], B_P[i], S_int=S_int, D_w=D_w, drop_tol=1e-7, shrink=0.0)
        p_poly = expand_sos_exact(pTerms)
        cp_poly = mul_cos_sub_ycut_exact(ki, yCut, p_poly)
        s_target = {}
        for fr in set(d_poly.keys()) | set(cp_poly.keys()):
            val = d_poly.get(fr, Fraction(0)) - cp_poly.get(fr, Fraction(0))
            if val != 0:
                s_target[fr] = val
        sTerms = fixup_exact_sos(s_target, xQS[i], B, d_ker, S_int=S_int, D_w=D_w)
        if sTerms is None:
            return None
        strips.append((sTerms, pTerms))

    # Step 4: Full-rank witness & exact integer-stream encoding matching FastGenum.decodeSOSCert!
    kPivots, kAInv, kDet = find_full_rank_witness(K)
    toks = [d_ker, a]
    for d in range(d_ker):
        for c in range(a):
            toks.append(int(K[d, c]))
    toks.extend(kPivots)
    for d in range(d_ker):
        toks.extend(kAInv[d])
    toks.append(kDet)
    for q in (xHi, yCut, tVal):
        toks.extend([q.numerator, q.denominator])
    toks.append(len(fg_tern))
    for h_tup, fh, gh in fg_tern:
        toks.extend(h_tup)
        toks.extend([fh.numerator, fh.denominator, gh.numerator, gh.denominator])
    def emit_sos(sos):
        toks.append(len(sos))
        for w, pairs in sos:
            toks.extend([w.numerator, w.denominator, len(pairs)])
            for m, c in pairs:
                toks.extend(m)
                toks.append(c)
    emit_sos(sosF)
    emit_sos(sosG)
    for sT, pT in strips:
        emit_sos(sT)
        emit_sos(pT)
    enc = " ".join(str(x) for x in toks)
    ker_list = [list(int(x) for x in row) for row in K]
    if not verify_encoded_sos_cert(n, r, a, ker_list, enc):
        return None
    return enc, ker_list


def verify_encoded_sos_cert(n, r, a, expected_ker, raw):
    """Exact Python mirror verifier of `FastGenum.checkEncodedSOSCert` / `checkTernaryRieszSOSCert`."""
    if n < 2 or r >= a or a > n:
        return False
    d_ker = a - r
    try:
        arr = [int(tok) for tok in raw.split()]
    except ValueError:
        return False
    n_len = len(arr)
    pos = 0
    if pos + 2 > n_len:
        return False
    d_tok, a_tok = arr[pos], arr[pos + 1]
    pos += 2
    if d_tok != d_ker or a_tok != a:
        return False
    if pos + d_ker * a + d_ker + d_ker * d_ker + 7 > n_len:
        return False
    ker = []
    for _ in range(d_ker):
        ker.append(arr[pos:pos + a])
        pos += a
    if expected_ker is not None and ker != expected_ker:
        return False
    k_pivots = arr[pos:pos + d_ker]
    pos += d_ker
    if any(p < 0 or p >= a for p in k_pivots):
        return False
    k_ainv = []
    for _ in range(d_ker):
        k_ainv.append(arr[pos:pos + d_ker])
        pos += d_ker
    k_det = arr[pos]
    pos += 1
    if k_det <= 0:
        return False
    for i in range(d_ker):
        for j in range(d_ker):
            pj = k_pivots[j]
            s = sum(k_ainv[i][k] * ker[k][pj] for k in range(d_ker))
            if s != (k_det if i == j else 0):
                return False

    def read_rat(p):
        num, den = arr[p], arr[p + 1]
        if den <= 0:
            return None
        return Fraction(num, den)

    x_hi = read_rat(pos); pos += 2
    y_cut = read_rat(pos); pos += 2
    t_val = read_rat(pos); pos += 2
    if x_hi is None or y_cut is None or t_val is None:
        return False
    if not (0 < x_hi <= Fraction(3141592, 1000000)):
        return False
    if x_hi * (n + 1) < Fraction(2 * 3141593, 1000000):
        return False
    tay = Fraction(1) - x_hi ** 2 / 2 + x_hi ** 4 / 24 - x_hi ** 6 / 720
    if not (y_cut < 1 and y_cut <= tay):
        return False
    if t_val * (1 - y_cut) != (1 + y_cut):
        return False

    if pos >= n_len:
        return False
    n_fg = arr[pos]; pos += 1
    if n_fg < 0 or pos + n_fg * (a + 4) > n_len:
        return False

    m_out = n - a
    max_e = m_out if m_out % 2 == 0 else m_out - 1
    max_o = m_out if m_out % 2 == 1 else m_out - 1
    m_out_sub_t = Fraction(m_out) - t_val
    prev_h = None
    main_obj = Fraction(0)
    f_proj, g_proj, d_proj = {}, {}, {}
    for _ in range(n_fg):
        h = tuple(arr[pos:pos + a]); pos += a
        fh = read_rat(pos); pos += 2
        gh = read_rat(pos); pos += 2
        if fh is None or gh is None:
            return False
        if prev_h is not None and not (prev_h < h):
            return False
        prev_h = h
        wt = 0
        first_nz = 0
        for x in h:
            if x not in (-1, 0, 1):
                return False
            if x != 0:
                wt += 1
                if first_nz == 0:
                    first_nz = x
        if wt > 0 and first_nz != 1:
            return False
        kh = tuple(sum(ker[d][c] * h[c] for c in range(a)) for d in range(d_ker))
        in_span = all(v == 0 for v in kh)
        mult = Fraction(1) if wt == 0 else Fraction(2)
        if in_span:
            main_obj += mult * (gh + m_out_sub_t * fh)
        if wt % 2 == 0:
            w_min = 2 if (wt == 0 or in_span) else 0
            for wo in (w_min, max_e):
                if wo <= m_out and (gh + (m_out_sub_t - 2 * wo) * fh) > 0:
                    return False
        elif m_out >= 1:
            for wo in (1, max_o):
                if wo <= m_out and (gh + (m_out_sub_t - 2 * wo) * fh) < 0:
                    return False
        dh = gh - t_val * fh
        if wt == 0:
            f_proj[kh] = f_proj.get(kh, Fraction(0)) + fh
            g_proj[kh] = g_proj.get(kh, Fraction(0)) + gh
            d_proj[kh] = d_proj.get(kh, Fraction(0)) + dh
        else:
            nkh = tuple(-v for v in kh)
            for fr in (kh, nkh):
                f_proj[fr] = f_proj.get(fr, Fraction(0)) + fh
                g_proj[fr] = g_proj.get(fr, Fraction(0)) + gh
                d_proj[fr] = d_proj.get(fr, Fraction(0)) + dh
    if main_obj >= 0:
        return False
    f_proj = {k: v for k, v in f_proj.items() if v != 0}
    g_proj = {k: v for k, v in g_proj.items() if v != 0}
    d_proj = {k: v for k, v in d_proj.items() if v != 0}

    def read_sos(p):
        if p >= n_len:
            return None
        n_terms = arr[p]; p += 1
        if n_terms < 0:
            return None
        sos = []
        for _ in range(n_terms):
            if p + 3 > n_len:
                return None
            w = read_rat(p)
            if w is None or w < 0:
                return None
            n_pairs = arr[p + 2]
            p += 3
            if n_pairs < 0 or p + n_pairs * (d_ker + 1) > n_len:
                return None
            pairs = []
            for _ in range(n_pairs):
                m = tuple(arr[p:p + d_ker])
                c = arr[p + d_ker]
                p += d_ker + 1
                pairs.append((m, c))
            sos.append((w, pairs))
        return sos, p

    r_f = read_sos(pos)
    if r_f is None:
        return False
    sos_f, pos = r_f
    r_g = read_sos(pos)
    if r_g is None:
        return False
    sos_g, pos = r_g
    if expand_sos_exact(sos_f) != f_proj or expand_sos_exact(sos_g) != g_proj:
        return False
    for i in range(a):
        r_s = read_sos(pos)
        if r_s is None:
            return False
        s_t, pos = r_s
        r_p = read_sos(pos)
        if r_p is None:
            return False
        p_t, pos = r_p
        ki = tuple(ker[d][i] for d in range(d_ker))
        s_poly = expand_sos_exact(s_t)
        cp_poly = mul_cos_sub_ycut_exact(ki, y_cut, expand_sos_exact(p_t))
        comb = dict(s_poly)
        for fr, val in cp_poly.items():
            nv = comb.get(fr, Fraction(0)) + val
            if nv == 0:
                comb.pop(fr, None)
            else:
                comb[fr] = nv
        if comb != d_proj:
            return False
    return True


def solve_orbit(args):
    """End-to-end solver for one unique orbit (n, r, a, gsat, ker_raw)."""
    idx, n, r, a, gsat, ker_raw = args
    hard_mode = os.environ.get('HARD_MODE', '0') == '1'
    t0 = time.time()
    K = lll_reduce(ker_raw)
    d_ker = K.shape[0]
    xHi, yCut, tVal = exact_params(n)
    H_list = enum_canon_ternary(a)
    Ha = np.array(H_list, dtype=np.int64)
    wt = np.sum(np.abs(Ha), axis=1)
    KH = Ha @ K.T
    in_span = np.all(KH == 0, axis=1)
    mult = np.where(wt == 0, 1.0, 2.0)

    cand_keeps = lp_select_compact_subsets(n, a, K, yCut, tVal, Ha, wt, KH, in_span, mult)

    if hard_mode:
        max_B = 240
        if d_ker <= 2:
            configs = [
                (0, 1e-4, 2e-5, 2500),
                (0, 1e-5, 2e-6, 6000),
                (1, 5e-5, 1e-5, 5000),
                (1, 1e-5, 2e-6, 8000),
                (2, 2e-5, 5e-6, 5000),
            ]
        else:
            configs = [
                (0, 2e-5, 5e-6, 6000),
                (0, 5e-6, 1e-6, 10000),
                (1, 1e-5, 2e-6, 5000),
            ]
    else:
        max_B = 180
        configs = [
            (0, 5e-4, 1e-4, 800),
            (0, 1e-4, 2e-5, 2000),
            (1, 2e-4, 5e-5, 2000),
            (0, 2e-5, 5e-6, 4000),
            (1, 2e-5, 5e-6, 4500),
        ]
    round_ladder = [
        (5000, 1000, 20000),
        (20000, 4000, 100000),
        (20000, 10000, 100000),
        (200000, 50000, 1000000),
        (2000000, 200000, 10000000),
        (20000000, 1000000, 100000000),
    ]
    for keep in cand_keeps:
        H_k = Ha[keep]; wt_k = wt[keep]; KH_k = KH[keep]; isp_k = in_span[keep]; m_k = mult[keep]
        for pad, eps_psd, eps_lin, max_it in configs:
            if d_ker == 3 and pad > 0 and not hard_mode:
                continue
            B = build_monomial_basis(K, H_k, d_ker, extra_pad=pad)
            if len(B) > max_B:
                continue
            sol = solve_dr_sdp(n, r, a, K, xHi, yCut, tVal, B, H_k, wt_k, KH_k, isp_k, m_k,
                               eps_psd=eps_psd, eps_lin=eps_lin, max_iter=max_it)
            if sol is None:
                continue
            for d_fg, s_int, d_w in round_ladder:
                res = round_and_encode(n, r, a, K, xHi, yCut, tVal, sol, H_k, wt_k, KH_k, isp_k,
                                       D_fg=d_fg, S_int=s_int, D_w=d_w)
                if res is not None:
                    enc, ker_lll = res
                    dt = time.time() - t0
                    return (idx, True, n, r, a, gsat, ker_raw, ker_lll, enc, len(B), sol[8], dt)
    return (idx, False, n, r, a, gsat, ker_raw, [list(int(x) for x in row) for row in K], "", 0, 0, time.time() - t0)


def collect_orbits(include_n15=False, extra_orbits_path=None):
    j1 = json.loads(CAPS_LOW_JSON.read_text())
    j2 = json.loads(CAPS_HIGH_JSON.read_text())
    orbs = {}
    keys_j1 = ['n16', 'n15'] if include_n15 else ['n16']
    for jdata, keys in [(j2, ['n20', 'n19', 'n18_SetI', 'n18_SetII', 'n17']), (j1, keys_j1)]:
        for key in keys:
            sec = jdata[key]; n = sec['n']
            for c in sec['cells']:
                r, a = c['r'], c['a']; maxg = c.get('maxg', 0)
                for o in c.get('surviving_orbits', []):
                    if o['g_sat'] <= maxg:
                        continue
                    # Skip known degree-1 Ternary-SOS infeasible orbits from tools/genum thmk_cert_n_eq_a
                    if (n, r, a, o['g_sat']) in (
                        (15, 4, 6, 48), (15, 4, 6, 55), (15, 4, 6, 133),
                        (15, 5, 6, 419), (16, 4, 6, 48), (17, 5, 7, 104),
                    ):
                        continue
                    k = (n, r, a, tuple(tuple(row) for row in o['ker_basis']))
                    orbs[k] = o['g_sat']
    if extra_orbits_path is not None:
        ep = Path(extra_orbits_path)
        if not ep.exists():
            raise FileNotFoundError(f"Extra orbits JSON not found: {ep}")
        extra = json.loads(ep.read_text())
        extra_tags = ['n18_SetII_5_8', 'n16_4_5', 'n16_5_7']
        if include_n15:
            extra_tags += ['n15_4_5', 'n15_4_7', 'n15_6_8']
        for tag in extra_tags:
            if tag not in extra:
                continue
            sec = extra[tag]; n, r, a = sec['n'], sec['r'], sec['a']
            for o in sec['orbits']:
                k = (n, r, a, tuple(tuple(row) for row in o['ker_basis']))
                orbs[k] = o['g_sat']
    jobs = []
    for idx, ((n, r, a, ker_t), gsat) in enumerate(sorted(orbs.items())):
        jobs.append((idx, n, r, a, gsat, [list(row) for row in ker_t]))
    return jobs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--include-n15', action='store_true', help='Also include n=15 orbits from ledger.')
    parser.add_argument('--skip-dker3', action='store_true', help='Skip dKer >= 3 orbits.')
    parser.add_argument('--extra-orbits', type=Path, default=None,
                        help='Optional JSON cache produced by audit_genum_orbits.py --extra --extra-cache.')
    parser.add_argument('--test', action='store_true', help='Run fast smoke test on n=20 orbits (plus extra if provided).')
    parser.add_argument('--mopup', type=Path, default=None, help='Retry remaining orbits not in given certs JSON.')
    parser.add_argument('--hard', action='store_true', help='Enable HARD_MODE (larger |B| and iteration budgets).')
    parser.add_argument('--out', type=Path, default=None, help='Output JSON path (optional; skipped if omitted in --test).')
    parser.add_argument('--workers', type=int, default=int(os.environ.get('WORKERS', str(min(14, os.cpu_count() or 4)))))
    args = parser.parse_args()

    if args.hard or args.mopup is not None:
        os.environ['HARD_MODE'] = '1'

    if args.extra_orbits is not None and not args.extra_orbits.exists():
        print(f"ERROR: extra orbits file not found: {args.extra_orbits}", file=sys.stderr)
        return 1

    t_all = time.time()
    all_jobs = collect_orbits(include_n15=args.include_n15, extra_orbits_path=args.extra_orbits)

    if args.test:
        test_jobs = [j for j in all_jobs if j[1] == 20 or (j[1] == 18 and j[2] == 5 and j[3] == 8)]
        hard_n16 = [j for j in all_jobs if j[1] == 16 and j[2] == 5 and j[3] == 7 and j[4] in (918, 783, 963)]
        test_jobs += hard_n16[:3]
        print(f"Testing {len(test_jobs)} orbits...", flush=True)
        saved_test = []
        ok_cnt = 0
        with ProcessPoolExecutor(max_workers=min(args.workers, max(1, len(test_jobs)))) as ex:
            futs = [ex.submit(solve_orbit, j) for j in test_jobs]
            for fut in as_completed(futs):
                idx, ok, n, r, a, gsat, ker_raw, ker_lll, enc, nB, iters, dt = fut.result()
                print(f"  n={n} ({r},{a}) g={gsat:4d} ok={ok} |B|={nB:3d} it={iters:4d} len={len(enc):6d}B time={dt:.2f}s", flush=True)
                if ok:
                    ok_cnt += 1
                    saved_test.append({'n': n, 'r': r, 'a': a, 'g_sat': gsat, 'ker_lll': ker_lll, 'cert': enc})
        if args.out is not None:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_text(json.dumps(saved_test))
            print(f"Wrote {args.out}")
        print(f"Total test: {ok_cnt}/{len(test_jobs)} ok, elapsed: {time.time() - t_all:.2f}s")
        return 0 if ok_cnt == len(test_jobs) else 1

    if args.mopup is not None:
        if not args.mopup.exists():
            print(f"ERROR: mopup input file not found: {args.mopup}", file=sys.stderr)
            return 1
        done = json.loads(args.mopup.read_text())
        done_keys = {(x['n'], x['r'], x['a'], tuple(tuple(r) for r in x['ker_raw'])) for x in done}
        jobs = [j for j in all_jobs if (j[1], j[2], j[3], tuple(tuple(r) for r in j[5])) not in done_keys]
    else:
        jobs = all_jobs

    if args.skip_dker3:
        jobs = [j for j in jobs if len(j[5]) <= 2]

    print(f"Generating exact Ternary-SOS certs for {len(jobs)} unique orbits...", flush=True)
    ok_cnt = 0
    fail_list = []
    out_records = []
    with ProcessPoolExecutor(max_workers=min(args.workers, max(1, len(jobs)))) as ex:
        futs = [ex.submit(solve_orbit, j) for j in jobs]
        for fut in as_completed(futs):
            idx, ok, n, r, a, gsat, ker_raw, ker_lll, enc, nB, iters, dt = fut.result()
            if ok:
                ok_cnt += 1
                out_records.append({
                    'n': n, 'r': r, 'a': a, 'g_sat': gsat,
                    'ker_raw': ker_raw, 'ker_lll': ker_lll, 'cert': enc
                })
            else:
                fail_list.append((n, r, a, gsat))
                print(f"  FAIL n={n} ({r},{a}) g={gsat} dt={dt:.2f}s", flush=True)
            if (ok_cnt + len(fail_list)) % 25 == 0 or (ok_cnt + len(fail_list)) == len(jobs):
                print(f"  Progress: {ok_cnt}/{ok_cnt + len(fail_list)} ok (fails={len(fail_list)}) elapsed={time.time()-t_all:.1f}s", flush=True)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(out_records))
        print(f"Wrote {args.out}")
    total_bytes = sum(len(x['cert']) for x in out_records)
    print(f"DONE: {ok_cnt}/{len(jobs)} succeeded, {len(fail_list)} failed, total cert bytes={total_bytes/1e6:.2f} MB, elapsed={time.time()-t_all:.1f}s", flush=True)
    if fail_list:
        print("Failed orbits:", fail_list, flush=True)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
