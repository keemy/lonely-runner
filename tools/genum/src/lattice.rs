//! Exact integer lattice operations: Bareiss determinant, ternary span enumeration,
//! greedy/weight-1-2 checks, exact Riesz odd-minus-even check, unimodular saturation,
//! canonical row-HNF key, and signed-permutation orbit canonicalization.

use crate::riesz::riesz_delta_thresh;

/// Fast stack-allocated Gram determinant for `r <= 12`, `a <= 24` using native `i64`.
#[inline]
pub fn gram_det_fast(rows: &[[i8; 24]], r: usize, a: usize) -> i128 {
    let mut g = [[0i64; 12]; 12];
    for i in 0..r {
        for j in i..r {
            let mut s = 0i64;
            for c in 0..a {
                s += (rows[i][c] as i64) * (rows[j][c] as i64);
            }
            g[i][j] = s;
            g[j][i] = s;
        }
    }
    let mut sign = 1i64;
    let mut prev = 1i64;
    for k in 0..r {
        if g[k][k] == 0 {
            let mut swap_r = None;
            for rr in (k + 1)..r {
                if g[rr][k] != 0 {
                    swap_r = Some(rr);
                    break;
                }
            }
            match swap_r {
                Some(rr) => {
                    g.swap(k, rr);
                    sign = -sign;
                }
                None => return 0,
            }
        }
        let piv = g[k][k];
        for i in (k + 1)..r {
            let gik = g[i][k];
            for j in (k + 1)..r {
                g[i][j] = (g[i][j] * piv - gik * g[k][j]) / prev;
            }
        }
        prev = piv;
    }
    (sign * g[r - 1][r - 1]) as i128
}

/// Fast zero-allocation, zero-division-inner-loop ternary span check for `r <= 12`, `a <= 24`.
/// Checks full rank, no wt 1/2, greediness at all levels, and exact Riesz odd-minus-even if `n_opt.is_some()`.
pub fn check_ternary_span_fast(
    rows: &[[i8; 24]],
    row_weights: &[usize],
    r: usize,
    a: usize,
    n_opt: Option<usize>,
) -> bool {
    // 1. Find r pivot columns via Bareiss elimination on native i64
    let mut ge = [[0i64; 24]; 12];
    for i in 0..r {
        for c in 0..a {
            ge[i][c] = rows[i][c] as i64;
        }
    }
    let mut piv_cols = [0usize; 12];
    let mut is_piv = [false; 24];
    let mut npiv = 0usize;
    let mut row_idx = 0usize;
    let mut ge_prev = 1i64;
    for col in 0..a {
        if row_idx == r {
            break;
        }
        let mut piv = None;
        for rr in row_idx..r {
            if ge[rr][col] != 0 {
                piv = Some(rr);
                break;
            }
        }
        let Some(p) = piv else { continue };
        ge.swap(row_idx, p);
        piv_cols[npiv] = col;
        is_piv[col] = true;
        npiv += 1;
        let pv = ge[row_idx][col];
        if ge_prev == 1 {
            for rr in (row_idx + 1)..r {
                let f = ge[rr][col];
                if f != 0 {
                    for c in (col + 1)..a {
                        ge[rr][c] = ge[rr][c] * pv - f * ge[row_idx][c];
                    }
                }
            }
        } else {
            for rr in (row_idx + 1)..r {
                let f = ge[rr][col];
                for c in (col + 1)..a {
                    ge[rr][c] = (ge[rr][c] * pv - f * ge[row_idx][c]) / ge_prev;
                }
            }
        }
        ge_prev = pv;
        row_idx += 1;
    }
    if npiv < r {
        return false;
    }

    let mut non_piv = [0usize; 24];
    let mut n_nonpiv = 0usize;
    for c in 0..a {
        if !is_piv[c] {
            non_piv[n_nonpiv] = c;
            n_nonpiv += 1;
        }
    }

    // 2. Bareiss fraction-free Gauss-Jordan on [H_I | I_r] to get D and adj(H_I)
    let mut hi = [[0i64; 12]; 12];
    let mut inv = [[0i64; 12]; 12];
    for i in 0..r {
        for j in 0..r {
            hi[i][j] = rows[i][piv_cols[j]] as i64;
        }
        inv[i][i] = 1;
    }
    let mut prev = 1i64;
    for k in 0..r {
        if hi[k][k] == 0 {
            let mut swap_r = None;
            for rr in (k + 1)..r {
                if hi[rr][k] != 0 {
                    swap_r = Some(rr);
                    break;
                }
            }
            let Some(rr) = swap_r else { return false };
            hi.swap(k, rr);
            inv.swap(k, rr);
        }
        let piv = hi[k][k];
        if prev == 1 {
            for i in 0..r {
                if i == k {
                    continue;
                }
                let mik = hi[i][k];
                if mik == 0 {
                    if piv != 1 {
                        for j in (k + 1)..r {
                            hi[i][j] *= piv;
                        }
                        for j in 0..r {
                            inv[i][j] *= piv;
                        }
                    }
                } else {
                    for j in (k + 1)..r {
                        hi[i][j] = hi[i][j] * piv - mik * hi[k][j];
                    }
                    for j in 0..r {
                        inv[i][j] = inv[i][j] * piv - mik * inv[k][j];
                    }
                }
            }
        } else {
            for i in 0..r {
                if i == k {
                    continue;
                }
                let mik = hi[i][k];
                for j in (k + 1)..r {
                    hi[i][j] = (hi[i][j] * piv - mik * hi[k][j]) / prev;
                }
                for j in 0..r {
                    inv[i][j] = (inv[i][j] * piv - mik * inv[k][j]) / prev;
                }
            }
        }
        prev = piv;
    }
    if prev == 0 {
        return false;
    }
    let d_abs = prev.abs();
    if prev < 0 {
        for i in 0..r {
            for j in 0..r {
                inv[i][j] = -inv[i][j];
            }
        }
    }

    // 3. Precompute adj_h[i][j_idx] = sum_k inv[i][k] * rows[k][non_piv[j_idx]]
    let mut adj_h = [[0i64; 24]; 12];
    for i in 0..r {
        for j_idx in 0..n_nonpiv {
            let col = non_piv[j_idx];
            let mut s = 0i64;
            for k in 0..r {
                s += inv[i][k] * (rows[k][col] as i64);
            }
            adj_h[i][j_idx] = s;
        }
    }

    let riesz_params = n_opt.map(|n| riesz_delta_thresh(n).expect("unsupported n"));
    let mut riesz_lhs: i128 = 0;

    // 4. Enumerate nonzero x_I in {-1, 0, 1}^r (first nonzero = +1) with incremental non-piv accumulators
    let mut xi = [0i8; 12];
    let mut acc = [0i64; 24];
    fn enum_xi_fast(
        pos: usize,
        first_nz: bool,
        wt_xi: usize,
        r: usize,
        n_nonpiv: usize,
        xi: &mut [i8; 12],
        acc: &mut [i64; 24],
        row_weights: &[usize],
        d_abs: i64,
        inv: &[[i64; 12]; 12],
        adj_h: &[[i64; 24]; 12],
        riesz_params: Option<(i128, i128)>,
        riesz_lhs: &mut i128,
        a: usize,
    ) -> bool {
        if pos == r {
            if !first_nz {
                return true;
            }
            let mut wt = wt_xi;
            for j_idx in 0..n_nonpiv {
                let num = acc[j_idx];
                if num == 0 {
                } else if num == d_abs || num == -d_abs {
                    wt += 1;
                } else {
                    return true;
                }
            }
            if wt <= 2 {
                return false;
            }
            if wt % 2 == 1 {
                let mut max_row = 0usize;
                for k in (0..r).rev() {
                    let mut c_k = 0i64;
                    for i in 0..r {
                        if xi[i] != 0 {
                            c_k += (xi[i] as i64) * inv[i][k];
                        }
                    }
                    if c_k != 0 {
                        max_row = k;
                        break;
                    }
                }
                if wt < row_weights[max_row] {
                    return false;
                }
            }
            if let Some((d_num, d_den)) = riesz_params {
                let wi = wt as i128;
                let shift = (a as i128 - wi) as u32;
                let term = 2 * (d_num + wi * d_den) * (1i128 << shift);
                if wt % 2 == 1 {
                    *riesz_lhs += term;
                } else {
                    *riesz_lhs -= term;
                }
            }
            return true;
        }
        // v = 0 branch
        xi[pos] = 0;
        if !enum_xi_fast(
            pos + 1,
            first_nz,
            wt_xi,
            r,
            n_nonpiv,
            xi,
            acc,
            row_weights,
            d_abs,
            inv,
            adj_h,
            riesz_params,
            riesz_lhs,
            a,
        ) {
            return false;
        }
        // v = +1 branch
        xi[pos] = 1;
        for j in 0..n_nonpiv {
            acc[j] += adj_h[pos][j];
        }
        let ok_pos = enum_xi_fast(
            pos + 1,
            true,
            wt_xi + 1,
            r,
            n_nonpiv,
            xi,
            acc,
            row_weights,
            d_abs,
            inv,
            adj_h,
            riesz_params,
            riesz_lhs,
            a,
        );
        if !ok_pos {
            return false;
        }
        if first_nz {
            // v = -1 branch (acc currently has +adj_h[pos], so subtract 2*adj_h[pos])
            xi[pos] = -1;
            for j in 0..n_nonpiv {
                acc[j] -= 2 * adj_h[pos][j];
            }
            let ok_neg = enum_xi_fast(
                pos + 1,
                true,
                wt_xi + 1,
                r,
                n_nonpiv,
                xi,
                acc,
                row_weights,
                d_abs,
                inv,
                adj_h,
                riesz_params,
                riesz_lhs,
                a,
            );
            for j in 0..n_nonpiv {
                acc[j] += adj_h[pos][j];
            }
            return ok_neg;
        } else {
            for j in 0..n_nonpiv {
                acc[j] -= adj_h[pos][j];
            }
        }
        true
    }

    if !enum_xi_fast(
        0,
        false,
        0,
        r,
        n_nonpiv,
        &mut xi,
        &mut acc,
        row_weights,
        d_abs,
        &inv,
        &adj_h,
        riesz_params,
        &mut riesz_lhs,
        a,
    ) {
        return false;
    }

    if let Some((d_num, _)) = riesz_params {
        let rhs = d_num * (1i128 << (a as u32));
        if riesz_lhs <= rhs {
            return false;
        }
    }
    true
}

/// Exact Bareiss integer-preserving determinant of an `m x m` matrix over `i128`.
pub fn bareiss_det(mat: &[Vec<i128>]) -> i128 {
    let m = mat.len();
    if m == 0 {
        return 1;
    }
    let mut a: Vec<Vec<i128>> = mat.to_vec();
    let mut sign = 1i128;
    let mut prev = 1i128;
    for k in 0..m {
        if a[k][k] == 0 {
            let mut swap_r = None;
            for r in (k + 1)..m {
                if a[r][k] != 0 {
                    swap_r = Some(r);
                    break;
                }
            }
            match swap_r {
                Some(r) => {
                    a.swap(k, r);
                    sign = -sign;
                }
                None => return 0,
            }
        }
        let piv = a[k][k];
        for i in (k + 1)..m {
            for j in (k + 1)..m {
                a[i][j] = (a[i][j] * piv - a[i][k] * a[k][j]) / prev;
            }
        }
        prev = piv;
    }
    sign * a[m - 1][m - 1]
}

/// Exact Gram determinant `det(H * H^T)` for `r x a` matrix `H` with `i8` entries.
pub fn gram_det_i8(rows: &[Vec<i8>], a: usize) -> i128 {
    let r = rows.len();
    let mut g = vec![vec![0i128; r]; r];
    for i in 0..r {
        for j in i..r {
            let mut s = 0i128;
            for c in 0..a {
                s += (rows[i][c] as i128) * (rows[j][c] as i128);
            }
            g[i][j] = s;
            g[j][i] = s;
        }
    }
    bareiss_det(&g)
}

/// Compute `r` pivot columns `I`, `D_I = |det(H_I)|`, and `A_I = adj(H_I)` (signed so `A_I * H_I = D_I * I_r`
/// or `H_I * A_I = D_I * I_r`). Returns `None` if rank `< r`.
pub fn pivot_adjugate(rows: &[Vec<i8>], a: usize) -> Option<(Vec<usize>, i128, Vec<Vec<i128>>)> {
    let r = rows.len();
    // Gaussian elimination over i128 to pick r pivot columns
    let mut m: Vec<Vec<i128>> = rows
        .iter()
        .map(|row| row[..a].iter().map(|&x| x as i128).collect())
        .collect();
    let mut piv_cols = Vec::with_capacity(r);
    let mut row_idx = 0;
    for col in 0..a {
        if row_idx == r {
            break;
        }
        let mut piv = None;
        for rr in row_idx..r {
            if m[rr][col] != 0 {
                piv = Some(rr);
                break;
            }
        }
        let Some(p) = piv else { continue };
        m.swap(row_idx, p);
        piv_cols.push(col);
        let pv = m[row_idx][col];
        for rr in (row_idx + 1)..r {
            if m[rr][col] != 0 {
                let f = m[rr][col];
                for c in col..a {
                    m[rr][c] = m[rr][c] * pv - f * m[row_idx][c];
                }
            }
        }
        row_idx += 1;
    }
    if piv_cols.len() < r {
        return None;
    }
    // Extract H_I (r x r) and compute D_I = det(H_I) and A_I = adj(H_I)
    let mut hi = vec![vec![0i128; r]; r];
    for i in 0..r {
        for j in 0..r {
            hi[i][j] = rows[i][piv_cols[j]] as i128;
        }
    }
    let det_hi = bareiss_det(&hi);
    if det_hi == 0 {
        return None;
    }
    // Compute adj(H_I) such that adj(H_I) * H_I = det_hi * I
    // Specifically, (adj)_{j, i} = (-1)^{i+j} * det(H_I without row i, col j).
    // Wait: we want row-vector x_I * A_I = D_I * c where c * H_I = x_I,
    // so c = x_I * H_I^{-1} = x_I * adj(H_I) / det_hi!
    let mut adj = vec![vec![0i128; r]; r];
    let sign_det = if det_hi < 0 { -1i128 } else { 1i128 };
    let d_abs = det_hi.abs();
    let mut sub = vec![vec![0i128; r - 1]; r - 1];
    for i in 0..r {
        for j in 0..r {
            let mut sr = 0;
            for rr in 0..r {
                if rr == i {
                    continue;
                }
                let mut sc = 0;
                for cc in 0..r {
                    if cc == j {
                        continue;
                    }
                    sub[sr][sc] = hi[rr][cc];
                    sc += 1;
                }
                sr += 1;
            }
            let cof = bareiss_det(&sub);
            let sgn = if (i + j) % 2 == 0 { 1i128 } else { -1i128 };
            adj[j][i] = sign_det * sgn * cof;
        }
    }
    Some((piv_cols, d_abs, adj))
}

/// Summary of `span_Q(rows) ∩ {-1, 0, 1}^a` check.
pub struct TernaryCheck {
    pub odd_vecs: Vec<Vec<i8>>,
    pub even_vecs: Vec<Vec<i8>>,
}

/// Enumerate all canonical (first nonzero > 0) nonzero vectors in `span_Q(rows) ∩ {-1, 0, 1}^a`,
/// rejecting immediately if:
/// - any vector has weight 1 or 2 (not distinct positive speeds), or
/// - any odd vector violates greediness (`||x||_1 < w_{max_active_row}`).
/// If `check_riesz` is true, also checks the exact Riesz odd-minus-even inequality for `n`.
pub fn check_ternary_span(
    rows: &[Vec<i8>],
    row_weights: &[usize],
    a: usize,
    n_opt: Option<usize>,
) -> Option<TernaryCheck> {
    let r = rows.len();
    let (piv_cols, d_abs, adj) = pivot_adjugate(rows, a)?;
    let mut non_piv = Vec::with_capacity(a - r);
    for c in 0..a {
        if !piv_cols.contains(&c) {
            non_piv.push(c);
        }
    }
    // Precompute adj_H[i][j] = sum_k adj[i][k] * rows[k][j] for non-pivot j
    let mut adj_h = vec![vec![0i128; non_piv.len()]; r];
    for i in 0..r {
        for (nj_idx, &j) in non_piv.iter().enumerate() {
            let mut s = 0i128;
            for k in 0..r {
                s += adj[i][k] * (rows[k][j] as i128);
            }
            adj_h[i][nj_idx] = s;
        }
    }

    let mut odd_vecs = Vec::new();
    let mut even_vecs = Vec::new();

    // Iterate over all nonzero x_I in {-1, 0, 1}^r up to sign (first nonzero entry of x_I is +1)
    let mut xi = vec![0i8; r];
    fn enum_xi(
        pos: usize,
        first_nz: bool,
        r: usize,
        xi: &mut [i8],
        rows: &[Vec<i8>],
        row_weights: &[usize],
        a: usize,
        piv_cols: &[usize],
        non_piv: &[usize],
        d_abs: i128,
        adj: &[Vec<i128>],
        adj_h: &[Vec<i128>],
        odd_vecs: &mut Vec<Vec<i8>>,
        even_vecs: &mut Vec<Vec<i8>>,
    ) -> bool {
        if pos == r {
            if !first_nz {
                return true;
            }
            // Check non-pivot coordinates
            let mut wt = 0usize;
            for &x in xi.iter() {
                wt += x.unsigned_abs() as usize;
            }
            let mut np_vals = Vec::with_capacity(non_piv.len());
            for j_idx in 0..non_piv.len() {
                let mut num = 0i128;
                for i in 0..r {
                    if xi[i] != 0 {
                        num += (xi[i] as i128) * adj_h[i][j_idx];
                    }
                }
                if num % d_abs != 0 {
                    return true; // not integer, skip
                }
                let q = num / d_abs;
                if q.abs() > 1 {
                    return true; // not ternary, skip
                }
                let qi = q as i8;
                wt += qi.unsigned_abs() as usize;
                np_vals.push(qi);
            }
            // Reject weight 1 or 2 immediately!
            if wt <= 2 {
                return false;
            }
            // Check max nonzero row coefficient for greediness
            if wt % 2 == 1 {
                let mut max_row = 0usize;
                for k in (0..r).rev() {
                    let mut c_k = 0i128;
                    for i in 0..r {
                        if xi[i] != 0 {
                            c_k += (xi[i] as i128) * adj[i][k];
                        }
                    }
                    if c_k != 0 {
                        max_row = k;
                        break;
                    }
                }
                if wt < row_weights[max_row] {
                    return false; // violates greediness!
                }
            }
            // Reconstruct full vector in canonical orientation (first nonzero +1)
            let mut full = vec![0i8; a];
            for (i, &c) in piv_cols.iter().enumerate() {
                full[c] = xi[i];
            }
            for (j_idx, &c) in non_piv.iter().enumerate() {
                full[c] = np_vals[j_idx];
            }
            for &val in &full {
                if val != 0 {
                    if val < 0 {
                        for x in &mut full {
                            *x = -*x;
                        }
                    }
                    break;
                }
            }
            if wt % 2 == 1 {
                odd_vecs.push(full);
            } else {
                even_vecs.push(full);
            }
            return true;
        }
        let choices: &[i8] = if !first_nz { &[0, 1] } else { &[0, 1, -1] };
        for &v in choices {
            xi[pos] = v;
            let nxt_nz = first_nz || (v != 0);
            if !enum_xi(
                pos + 1,
                nxt_nz,
                r,
                xi,
                rows,
                row_weights,
                a,
                piv_cols,
                non_piv,
                d_abs,
                adj,
                adj_h,
                odd_vecs,
                even_vecs,
            ) {
                return false;
            }
        }
        true
    }

    if !enum_xi(
        0,
        false,
        r,
        &mut xi,
        rows,
        row_weights,
        a,
        &piv_cols,
        &non_piv,
        d_abs,
        &adj,
        &adj_h,
        &mut odd_vecs,
        &mut even_vecs,
    ) {
        return None;
    }

    if let Some(n) = n_opt {
        let (d_num, d_den) = riesz_delta_thresh(n).expect("unsupported n");
        // Exact integer Riesz odd-minus-even check:
        // sum_{x in O} (d_num + w * d_den) * 2^{a - w} - sum_{y in E} (d_num + w * d_den) * 2^{a - w} > d_num * 2^a
        // Note odd_vecs / even_vecs store canonical (+/-) pairs, so multiply each by 2!
        let mut lhs: i128 = 0;
        for v in &odd_vecs {
            let w: i128 = v.iter().map(|&x| x.abs() as i128).sum();
            let shift = (a as i128 - w) as u32;
            lhs += 2 * (d_num + w * d_den) * (1i128 << shift);
        }
        for v in &even_vecs {
            let w: i128 = v.iter().map(|&x| x.abs() as i128).sum();
            let shift = (a as i128 - w) as u32;
            lhs -= 2 * (d_num + w * d_den) * (1i128 << shift);
        }
        let rhs = d_num * (1i128 << (a as u32));
        if lhs <= rhs {
            return None;
        }
    }

    Some(TernaryCheck {
        odd_vecs,
        even_vecs,
    })
}

/// Saturated lattice decomposition of `H` (`r x a` of rank `r`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SaturatedLattice {
    pub r: usize,
    pub a: usize,
    pub index_d: i128,
    pub g_sat: i128,
    /// Canonical row-HNF of the saturated `r x a` basis `B_sat`
    pub hnf_rows: Vec<Vec<i128>>,
    /// Primitive integer basis of `ker(H) ∩ Z^a` (`(a - r) x a`)
    pub ker_basis: Vec<Vec<i128>>,
}

/// Compute canonical row-HNF of an `r x a` integer matrix of rank `r`.
pub fn row_hnf(mat: &[Vec<i128>], a: usize) -> Vec<Vec<i128>> {
    let r = mat.len();
    let mut m: Vec<Vec<i128>> = mat.to_vec();
    let mut row = 0;
    for col in 0..a {
        if row == r {
            break;
        }
        loop {
            let mut best_r = None;
            let mut best_val = i128::MAX;
            for rr in row..r {
                let v = m[rr][col].abs();
                if v > 0 && v < best_val {
                    best_val = v;
                    best_r = Some(rr);
                }
            }
            let Some(br) = best_r else { break };
            m.swap(row, br);
            if m[row][col] < 0 {
                for c in col..a {
                    m[row][c] = -m[row][c];
                }
            }
            let piv = m[row][col];
            let mut changed = false;
            for rr in (row + 1)..r {
                if m[rr][col] != 0 {
                    let q = m[rr][col].div_euclid(piv);
                    if q != 0 {
                        for c in col..a {
                            m[rr][c] -= q * m[row][c];
                        }
                        changed = true;
                    }
                    if m[rr][col] != 0 {
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        if m[row][col] != 0 {
            let piv = m[row][col];
            for rr in 0..row {
                if m[rr][col] != 0 {
                    let q = m[rr][col].div_euclid(piv);
                    for c in col..a {
                        m[rr][c] -= q * m[row][c];
                    }
                }
            }
            row += 1;
        }
    }
    m
}

/// Saturate `H` (`r x a` of rank `r`) via exact unimodular column-HNF.
pub fn saturate_basis(rows: &[Vec<i8>], a: usize) -> SaturatedLattice {
    let r = rows.len();
    let mut m: Vec<Vec<i128>> = rows
        .iter()
        .map(|row| row[..a].iter().map(|&x| x as i128).collect())
        .collect();
    let mut u = vec![vec![0i128; a]; a];
    let mut uinv = vec![vec![0i128; a]; a];
    for i in 0..a {
        u[i][i] = 1;
        uinv[i][i] = 1;
    }

    for i in 0..r {
        loop {
            let mut best_j = None;
            let mut best_v = i128::MAX;
            for j in i..a {
                let v = m[i][j].abs();
                if v > 0 && v < best_v {
                    best_v = v;
                    best_j = Some(j);
                }
            }
            let bj = best_j.expect("matrix does not have full rank r");
            if bj != i {
                for rr in 0..r {
                    m[rr].swap(i, bj);
                }
                for rr in 0..a {
                    u[rr].swap(i, bj);
                }
                uinv.swap(i, bj);
            }
            if m[i][i] < 0 {
                for rr in 0..r {
                    m[rr][i] = -m[rr][i];
                }
                for rr in 0..a {
                    u[rr][i] = -u[rr][i];
                }
                for cc in 0..a {
                    uinv[i][cc] = -uinv[i][cc];
                }
            }
            let piv = m[i][i];
            let mut all_zero = true;
            for j in (i + 1)..a {
                if m[i][j] != 0 {
                    // Use exact nearest-integer quotient (guaranteed |rem| <= piv/2 < |m[i][j]|)
                    let x = m[i][j];
                    let q = if x >= 0 {
                        (x + piv / 2) / piv
                    } else {
                        -((-x + piv / 2) / piv)
                    };
                    let q = if q == 0 {
                        x.div_euclid(piv)
                    } else {
                        q
                    };
                    let q = if q == 0 {
                        if x > 0 { 1 } else { -1 }
                    } else {
                        q
                    };
                    for rr in 0..r {
                        m[rr][j] -= q * m[rr][i];
                    }
                    for rr in 0..a {
                        u[rr][j] -= q * u[rr][i];
                    }
                    for cc in 0..a {
                        uinv[i][cc] += q * uinv[j][cc];
                    }
                    if m[i][j] != 0 {
                        all_zero = false;
                    }
                }
            }
            if all_zero {
                break;
            }
        }
    }

    let mut d = 1i128;
    for i in 0..r {
        d *= m[i][i];
    }

    let b_sat: Vec<Vec<i128>> = uinv[0..r].to_vec();
    let hnf_rows = row_hnf(&b_sat, a);

    // Kernel basis is columns r..a of U
    let d_ker = a - r;
    let mut ker_basis = vec![vec![0i128; a]; d_ker];
    for k in 0..d_ker {
        for c in 0..a {
            ker_basis[k][c] = u[c][r + k];
        }
    }
    // Size-reduce / Gauss-reduce kernel basis for clean coordinates
    ker_basis = gauss_reduce_kernel(ker_basis, a);

    let mut k_gram = vec![vec![0i128; d_ker]; d_ker];
    for i in 0..d_ker {
        for j in i..d_ker {
            let s: i128 = (0..a).map(|c| ker_basis[i][c] * ker_basis[j][c]).sum();
            k_gram[i][j] = s;
            k_gram[j][i] = s;
        }
    }
    let g_sat = bareiss_det(&k_gram);
    let g_from_h = gram_det_i8(rows, a) / (d * d);
    debug_assert_eq!(g_sat, g_from_h);

    SaturatedLattice {
        r,
        a,
        index_d: d,
        g_sat,
        hnf_rows,
        ker_basis,
    }
}

/// Simple integer LLL/Lagrange-style size reduction for small `d_ker x a` kernel basis.
fn gauss_reduce_kernel(mut k: Vec<Vec<i128>>, a: usize) -> Vec<Vec<i128>> {
    let m = k.len();
    if m == 0 {
        return k;
    }
    // First orient each row so first nonzero is positive
    for row in &mut k {
        for &v in row.iter() {
            if v != 0 {
                if v < 0 {
                    for x in row.iter_mut() {
                        *x = -*x;
                    }
                }
                break;
            }
        }
    }
    if m == 1 {
        return k;
    }
    loop {
        let mut changed = false;
        k.sort_by_key(|row| row.iter().map(|&x| x * x).sum::<i128>());
        for i in 0..m {
            for j in (i + 1)..m {
                let ni: i128 = k[i].iter().map(|&x| x * x).sum();
                if ni == 0 {
                    continue;
                }
                let dot: i128 = (0..a).map(|c| k[i][c] * k[j][c]).sum();
                if 2 * dot.abs() > ni {
                    let q0 = dot / ni;
                    let mut best_q = 0i128;
                    let mut best_delta = 0i128;
                    for q in [q0 - 1, q0, q0 + 1] {
                        if q != 0 {
                            let delta = q * q * ni - 2 * q * dot;
                            if delta < best_delta {
                                best_delta = delta;
                                best_q = q;
                            }
                        }
                    }
                    if best_q != 0 && best_delta < 0 {
                        for c in 0..a {
                            k[j][c] -= best_q * k[i][c];
                        }
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    for row in &mut k {
        for &v in row.iter() {
            if v != 0 {
                if v < 0 {
                    for x in row.iter_mut() {
                        *x = -*x;
                    }
                }
                break;
            }
        }
    }
    k
}

/// Signed-permutation orbit signature for grouping lattices at small `a` (e.g. `a <= 8`).
/// Computes canonical form under all signed coordinate permutations if `a <= 7`,
/// or invariant spectrum `(g_sat, sorted |odd_weights|, sorted coord degree multiset)`.
pub fn orbit_signature(lat: &SaturatedLattice, odd_vecs: &[Vec<i8>]) -> Vec<i128> {
    if lat.a <= 7 {
        // Canonicalize the kernel Gram/basis? Even simpler:
        // Canonicalize the set of odd-ternary vectors up to sign and coordinate signed-permutation?
        // Actually, for a <= 7, there are at most 7! = 5040 permutations;
        // Wait: even faster: canonicalize sorted absolute column inner products / sorted |ker|?
        // No! Two lattices are in the same signed-perm orbit iff there is a signed perm P
        // mapping one's HNF / kernel to the other's!
        // For a <= 7, for each of the a! column permutations (at most 5040),
        // we can canonicalize column signs by making the column-wise first nonzero entry of `ker` (or row-HNF) positive?
        // Even cleaner: compute row_hnf(H * P_sigma) ONLY for permutations that preserve column norms of ker_basis?
        // Actually, for `k` orthogonal vectors in ker_basis, wait: `ker_basis` isn't unique, `row_hnf(B_sat)` IS unique for a fixed signed permutation!
        // Wait: for fixed column permutation pi, what signs epsilon_c?
        // Wait: there are 2^a signs = 128 for a=7, and 5040*128 = 645k is too slow if done naively,
        // EXCEPT if we normalize signs using the FIRST row of `row_hnf` or just compute invariants first:
        // Wait: let's check if (g_sat, sorted |col_i|^2 of projection matrix P_ker = K^T (K K^T)^{-1} K,
        // and sorted |P_ker_{i,j}|!) uniquely determines the orbit!
        // Let's check: P = B_sat^T (B_sat B_sat^T)^{-1} B_sat = I - K^T (K K^T)^{-1} K is the UNIQUE orthogonal projector onto span(H)!
        // It is BASIS-INDEPENDENT! Under signed permutation of coordinates, P_{i,j} -> s_i s_j P_{pi(i), pi(j)}!
        // Wait: even better, for small `a <= 7` we can hash the sorted multiset of `(weight, sorted_abs_entries)`? No, P_{i,i} and |P_{i,j}|!
        // Wait: let's compute the exact canonical signed-perm key using the projector `g_sat * P` (which is an INTEGER `a x a` matrix!)
        // Check: `g_sat * (K^T (K K^T)^{-1} K)` IS AN INTEGER MATRIX (since `g_sat = det(K K^T)` and `g_sat * (K K^T)^{-1} = adj(K K^T)` is integer!!)!
        // And under a signed permutation `(pi, s)`: `Q' = D_s P_pi Q P_pi^T D_s`.
        // For `a <= 7`, we can pick `pi` that sorts diagonal `Q_{ii}` (usually very few ties!) and only branch over ties + signs!
        return canonical_projector_key(lat);
    }
    let mut sig = vec![lat.g_sat, odd_vecs.len() as i128];
    let mut wts: Vec<i128> = odd_vecs
        .iter()
        .map(|v| v.iter().map(|&x| x.abs() as i128).sum())
        .collect();
    wts.sort();
    sig.extend(wts);
    sig
}

/// Exact basis-independent canonical signed-permutation key of the integer matrix
/// `Q = g_sat * K^T (K K^T)^{-1} K` (Wait: `Q` uniquely determines `ker(Q) = span(H)` and `im(Q) = ker(H)`!).
/// Wait: two saturated lattices `L1, L2` are signed-permutation equivalent IFF their orthogonal projectors `Q1, Q2` are!
fn canonical_projector_key(lat: &SaturatedLattice) -> Vec<i128> {
    let a = lat.a;
    let d_ker = lat.ker_basis.len();
    let mut k_gram = vec![vec![0i128; d_ker]; d_ker];
    for i in 0..d_ker {
        for j in i..d_ker {
            let s: i128 = (0..a)
                .map(|c| lat.ker_basis[i][c] * lat.ker_basis[j][c])
                .sum();
            k_gram[i][j] = s;
            k_gram[j][i] = s;
        }
    }
    // Compute adj(k_gram)
    let mut adj = vec![vec![0i128; d_ker]; d_ker];
    if d_ker == 1 {
        adj[0][0] = 1;
    } else {
        let mut sub = vec![vec![0i128; d_ker - 1]; d_ker - 1];
        for i in 0..d_ker {
            for j in 0..d_ker {
                let mut sr = 0;
                for rr in 0..d_ker {
                    if rr == i {
                        continue;
                    }
                    let mut sc = 0;
                    for cc in 0..d_ker {
                        if cc == j {
                            continue;
                        }
                        sub[sr][sc] = k_gram[rr][cc];
                        sc += 1;
                    }
                    sr += 1;
                }
                let sgn = if (i + j) % 2 == 0 { 1i128 } else { -1i128 };
                adj[j][i] = sgn * bareiss_det(&sub);
            }
        }
    }
    let mut q_mat = vec![vec![0i128; a]; a];
    for i in 0..a {
        for j in i..a {
            let mut s = 0i128;
            for u in 0..d_ker {
                for v in 0..d_ker {
                    s += lat.ker_basis[u][i] * adj[u][v] * lat.ker_basis[v][j];
                }
            }
            q_mat[i][j] = s;
            q_mat[j][i] = s;
        }
    }

    // Backtracking over column permutations grouped by (Q[i][i], sorted |Q[i][*]|)
    let mut col_inv: Vec<(i128, Vec<i128>, usize)> = (0..a)
        .map(|i| {
            let mut row_abs: Vec<i128> = q_mat[i].iter().map(|&x| x.abs()).collect();
            row_abs.sort();
            (q_mat[i][i], row_abs, i)
        })
        .collect();
    col_inv.sort();

    // Group indices with identical invariants
    let mut groups: Vec<Vec<usize>> = Vec::new();
    for item in col_inv {
        if let Some(last) = groups.last_mut() {
            let rep = last[0];
            let mut r1: Vec<i128> = q_mat[rep].iter().map(|&x| x.abs()).collect();
            r1.sort();
            if q_mat[rep][rep] == item.0 && r1 == item.1 {
                last.push(item.2);
                continue;
            }
        }
        groups.push(vec![item.2]);
    }

    let mut best: Option<Vec<i128>> = None;
    let mut perm = Vec::with_capacity(a);
    let mut signs = vec![1i128; a];

    fn search_groups(
        g_idx: usize,
        groups: &[Vec<usize>],
        perm: &mut Vec<usize>,
        signs: &mut [i128],
        q_mat: &[Vec<i128>],
        a: usize,
        g_sat: i128,
        best: &mut Option<Vec<i128>>,
    ) {
        if g_idx == groups.len() {
            // Canonicalize signs by flipping each coord k > 0 to make first nonzero Q'[j][k] (j < k) positive;
            // if tied or all zero, branch (very rare since Q is connected/generic!)
            fn search_signs(
                k: usize,
                perm: &[usize],
                signs: &mut [i128],
                q_mat: &[Vec<i128>],
                a: usize,
                g_sat: i128,
                best: &mut Option<Vec<i128>>,
            ) {
                if k == a {
                    let mut cand = Vec::with_capacity(1 + a * (a + 1) / 2);
                    cand.push(g_sat);
                    for i in 0..a {
                        for j in i..a {
                            cand.push(signs[i] * signs[j] * q_mat[perm[i]][perm[j]]);
                        }
                    }
                    if best.as_ref().map_or(true, |b| cand < *b) {
                        *best = Some(cand);
                    }
                    return;
                }
                // Check if any j < k has nonzero Q[perm[j]][perm[k]]
                let mut forced_s = None;
                for j in 0..k {
                    let v = signs[j] * q_mat[perm[j]][perm[k]];
                    if v != 0 {
                        // In lexicographically smallest upper-triangle representation, want v * signs[k] < 0!
                        forced_s = Some(if v > 0 { -1 } else { 1 });
                        break;
                    }
                }
                if let Some(s) = forced_s {
                    signs[k] = s;
                    search_signs(k + 1, perm, signs, q_mat, a, g_sat, best);
                } else {
                    signs[k] = -1;
                    search_signs(k + 1, perm, signs, q_mat, a, g_sat, best);
                    signs[k] = 1;
                    search_signs(k + 1, perm, signs, q_mat, a, g_sat, best);
                }
            }
            signs[0] = 1;
            search_signs(1, perm, signs, q_mat, a, g_sat, best);
            return;
        }
        let grp = &groups[g_idx];
        fn permute_grp(
            pos: usize,
            grp: &mut Vec<usize>,
            g_idx: usize,
            groups: &[Vec<usize>],
            perm: &mut Vec<usize>,
            signs: &mut [i128],
            q_mat: &[Vec<i128>],
            a: usize,
            g_sat: i128,
            best: &mut Option<Vec<i128>>,
        ) {
            if pos == grp.len() {
                let saved = perm.len();
                perm.extend_from_slice(grp);
                search_groups(g_idx + 1, groups, perm, signs, q_mat, a, g_sat, best);
                perm.truncate(saved);
                return;
            }
            for i in pos..grp.len() {
                grp.swap(pos, i);
                permute_grp(pos + 1, grp, g_idx, groups, perm, signs, q_mat, a, g_sat, best);
                grp.swap(pos, i);
            }
        }
        let mut grp_mut = grp.clone();
        permute_grp(0, &mut grp_mut, g_idx, groups, perm, signs, q_mat, a, g_sat, best);
    }

    search_groups(0, &groups, &mut perm, &mut signs, &q_mat, a, lat.g_sat, &mut best);
    best.unwrap()
}
