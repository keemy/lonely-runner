//! Exact rational Theorem K certificate generator and self-verifier,
//! matching `LonelyRunner.RelationCaps.checkThmKCert` (for `a = n`) and
//! `LonelyRunner.RelationCaps.checkThmKMOutCert` (for general `mOut = n - a >= 0`) bit-for-bit.

pub use crate::thmk_mout::{
    encode_sos_cert_str, find_thmk_mout_cert, ThmKMOutCert,
};
#[cfg(test)]
pub use crate::thmk_mout::verify_thm_k_mout_cert;

use std::collections::{BTreeMap, HashMap};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ratio {
    pub num: i128,
    pub den: i128,
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.max(1)
}

impl Ratio {
    pub const ZERO: Ratio = Ratio { num: 0, den: 1 };
    pub const ONE: Ratio = Ratio { num: 1, den: 1 };

    pub fn new(num: i128, den: i128) -> Self {
        assert!(den != 0, "division by zero in Ratio");
        if num == 0 {
            return Self::ZERO;
        }
        let (n, d) = if den < 0 { (-num, -den) } else { (num, den) };
        let g = gcd_i128(n, d);
        Ratio {
            num: n / g,
            den: d / g,
        }
    }

    pub fn from_i128(n: i128) -> Self {
        Ratio { num: n, den: 1 }
    }

    pub fn to_f64(self) -> f64 {
        self.num as f64 / self.den as f64
    }

    pub fn add(self, rhs: Self) -> Self {
        let g = gcd_i128(self.den, rhs.den);
        let d1 = self.den / g;
        let d2 = rhs.den / g;
        Self::new(self.num * d2 + rhs.num * d1, d1 * rhs.den)
    }

    pub fn sub(self, rhs: Self) -> Self {
        self.add(Ratio {
            num: -rhs.num,
            den: rhs.den,
        })
    }

    pub fn mul(self, rhs: Self) -> Self {
        if self.num == 0 || rhs.num == 0 {
            return Self::ZERO;
        }
        let g1 = gcd_i128(self.num, rhs.den);
        let g2 = gcd_i128(rhs.num, self.den);
        Self::new(
            (self.num / g1) * (rhs.num / g2),
            (self.den / g2) * (rhs.den / g1),
        )
    }

    pub fn div(self, rhs: Self) -> Self {
        assert!(rhs.num != 0, "div by zero");
        self.mul(Ratio::new(rhs.den, rhs.num))
    }

    pub fn pow(self, mut e: usize) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        while e > 0 {
            if e & 1 == 1 {
                acc = acc.mul(base);
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(base);
            }
        }
        acc
    }

    pub fn cmp(self, rhs: Self) -> std::cmp::Ordering {
        assert!(
            self.den > 0 && rhs.den > 0,
            "Ratio denominator must be positive"
        );
        if let (Some(lhs), Some(rhs)) = (
            self.num.checked_mul(rhs.den),
            rhs.num.checked_mul(self.den),
        ) {
            return lhs.cmp(&rhs);
        }
        let (mut a, mut b, mut c, mut d) = (self.num, self.den, rhs.num, rhs.den);
        let mut flip = false;
        loop {
            let sign = a.div_euclid(b).cmp(&c.div_euclid(d));
            if sign != std::cmp::Ordering::Equal {
                return if flip { sign.reverse() } else { sign };
            }
            let (i, j) = (a.rem_euclid(b), c.rem_euclid(d));
            if i == 0 || j == 0 {
                return if flip { j.cmp(&i) } else { i.cmp(&j) };
            }
            (a, b, c, d) = (b, i, d, j);
            flip = !flip;
        }
    }

    pub fn le(self, rhs: Self) -> bool {
        self.cmp(rhs) != std::cmp::Ordering::Greater
    }

    pub fn lt(self, rhs: Self) -> bool {
        self.cmp(rhs) == std::cmp::Ordering::Less
    }
}

#[derive(Clone, Debug)]
pub struct ThmKCert {
    pub pivots: Vec<usize>,
    pub a_inv: Vec<Vec<Ratio>>,
    pub w_terms: Vec<(Vec<i64>, Ratio)>,
    pub x_hi: Ratio,
    pub y_cut: Ratio,
    pub beta: Vec<Ratio>,
    pub b_cos: Vec<Ratio>,
}

fn poly_add_q(a: &[Ratio], b: &[Ratio]) -> Vec<Ratio> {
    let n = a.len().max(b.len());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let x = a.get(i).copied().unwrap_or(Ratio::ZERO);
        let y = b.get(i).copied().unwrap_or(Ratio::ZERO);
        out.push(x.add(y));
    }
    out
}

fn poly_scale_q(c: Ratio, p: &[Ratio]) -> Vec<Ratio> {
    p.iter().map(|&x| c.mul(x)).collect()
}

fn poly_mul_q(a: &[Ratio], b: &[Ratio]) -> Vec<Ratio> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![Ratio::ZERO; a.len() + b.len() - 1];
    for (i, &x) in a.iter().enumerate() {
        for (j, &y) in b.iter().enumerate() {
            out[i + j] = out[i + j].add(x.mul(y));
        }
    }
    out
}

fn poly_pow_q(p: &[Ratio], e: usize) -> Vec<Ratio> {
    let mut acc = vec![Ratio::ONE];
    let mut base = p.to_vec();
    let mut k = e;
    while k > 0 {
        if k & 1 == 1 {
            acc = poly_mul_q(&acc, &base);
        }
        k >>= 1;
        if k > 0 {
            base = poly_mul_q(&base, &base);
        }
    }
    acc
}

fn poly_trim_q(p: &[Ratio]) -> Vec<Ratio> {
    let mut out = p.to_vec();
    while out.last().map_or(false, |&x| x == Ratio::ZERO) {
        out.pop();
    }
    out
}

fn comb_i128(n: usize, k: usize) -> i128 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut acc = 1i128;
    for i in 0..k {
        acc = acc * ((n - i) as i128) / ((i + 1) as i128);
    }
    acc
}

fn bernstein_to_poly_q(beta: &[Ratio], y_cut: Ratio) -> Vec<Ratio> {
    let d_deg = beta.len() - 1;
    let d = Ratio::ONE.sub(y_cut);
    let d_inv = Ratio::ONE.div(d);
    let u_poly = [y_cut.mul(Ratio::from_i128(-1)).mul(d_inv), d_inv];
    let v_poly = [d_inv, d_inv.mul(Ratio::from_i128(-1))];
    let mut acc = Vec::new();
    for (k, &bk_raw) in beta.iter().enumerate() {
        let bk = bk_raw.mul(Ratio::from_i128(comb_i128(d_deg, k)));
        let term = poly_mul_q(&poly_pow_q(&u_poly, k), &poly_pow_q(&v_poly, d_deg - k));
        acc = poly_add_q(&acc, &poly_scale_q(bk, &term));
    }
    acc
}

fn cheb_polys_q(max_m: usize) -> Vec<Vec<Ratio>> {
    let mut chebs = vec![vec![Ratio::ONE]];
    if max_m >= 1 {
        chebs.push(vec![Ratio::ZERO, Ratio::ONE]);
    }
    for m in 2..=max_m {
        let mut p1 = vec![Ratio::ZERO];
        p1.extend(poly_scale_q(Ratio::from_i128(2), &chebs[m - 1]));
        let p0 = poly_scale_q(Ratio::from_i128(-1), &chebs[m - 2]);
        chebs.push(poly_add_q(&p1, &p0));
    }
    chebs
}

fn cos_sum_to_poly_q(b_cos: &[Ratio]) -> Vec<Ratio> {
    if b_cos.is_empty() {
        return Vec::new();
    }
    let chebs = cheb_polys_q(b_cos.len() - 1);
    let mut acc = Vec::new();
    for (m, &bm) in b_cos.iter().enumerate() {
        acc = poly_add_q(&acc, &poly_scale_q(bm, &chebs[m]));
    }
    acc
}

/// Build universal positive bump `B(x) = Q(cos(2π x))^2` for parameter `n` (`deg(Q) = d_deg`).
pub fn build_bump_for_n(n: usize, d_deg: usize) -> (Ratio, Ratio, Vec<Ratio>, Vec<Ratio>) {
    // Choose compact x_hi >= 2 * 3141593 / (1000000 * (n + 1)) with small denominator (<= 1000)
    let pi_lo = Ratio::new(3141592, 1000000);
    let pi_hi = Ratio::new(3141593, 1000000);
    let target_x = Ratio::from_i128(2)
        .mul(pi_hi)
        .div(Ratio::from_i128((n + 1) as i128));
    let mut best_x = Ratio::new(
        (2 * 3141593i128 + (n as i128) * 1000 - 1) / (1000 * (n as i128 + 1)) + 1,
        1000,
    );
    'xsearch: for den in 1..=100i128 {
        let k = (target_x.num * den + target_x.den - 1) / target_x.den;
        let cand = Ratio::new(k, den);
        if target_x.le(cand) && cand.le(pi_lo) && (cand.sub(target_x)).le(Ratio::new(1, 500)) {
            best_x = cand;
            break 'xsearch;
        }
    }
    let x_hi = best_x;
    assert!(x_hi.le(pi_lo));
    assert!(Ratio::from_i128(2)
        .mul(pi_hi)
        .le(x_hi.mul(Ratio::from_i128((n + 1) as i128))));

    // t_val = 1 - x^2/2 + x^4/24 - x^6/720
    let x2 = x_hi.mul(x_hi);
    let x4 = x2.mul(x2);
    let x6 = x4.mul(x2);
    let t_val = Ratio::ONE
        .sub(x2.mul(Ratio::new(1, 2)))
        .add(x4.mul(Ratio::new(1, 24)))
        .sub(x6.mul(Ratio::new(1, 720)));
    // Choose y_cut <= t_val with tiny denominator (<= 20) and <= 0.025 below t_val
    let mut y_cut = Ratio::new((t_val.num * 100) / t_val.den, 100);
    'ysearch: for den in 1..=20i128 {
        let k = (t_val.num * den) / t_val.den;
        let cand = Ratio::new(k, den);
        if cand.le(t_val) && cand.lt(Ratio::ONE) && (t_val.sub(cand)).le(Ratio::new(1, 40)) {
            y_cut = cand;
            break 'ysearch;
        }
    }
    assert!(y_cut.le(t_val) && y_cut.lt(Ratio::ONE));

    let chebs_q = cheb_polys_q(d_deg);
    let mut a_q = vec![vec![Ratio::ZERO; d_deg + 1]; d_deg + 1];
    for m in 0..=d_deg {
        let mut pt = vec![Ratio::ZERO; d_deg + 1];
        for (pdeg, &cp) in chebs_q[m].iter().enumerate() {
            for j in 0..=pdeg {
                let term = cp
                    .mul(Ratio::from_i128(comb_i128(pdeg, j)))
                    .mul(y_cut.pow(pdeg - j))
                    .mul(Ratio::ONE.sub(y_cut).pow(j));
                pt[j] = pt[j].add(term);
            }
        }
        for k in 0..=d_deg {
            let mut sum = Ratio::ZERO;
            for j in 0..=k {
                sum = sum.add(pt[j].mul(Ratio::new(comb_i128(k, j), comb_i128(d_deg, j))));
            }
            a_q[k][m] = sum;
        }
    }

    // Solve weighted dual QP to keep b0 small and B small on [1/6, 1/2]
    let dim = d_deg + 1;
    let mut m_mat = vec![vec![0.0f64; dim]; dim];
    m_mat[0][0] = 1.0;
    for m in 1..dim {
        m_mat[m][m] = 0.5;
    }
    let weight_far = 16.0;
    let x_start = (1.0 / (n as f64 + 1.0)) + 0.015;
    for t_idx in 0..24 {
        let x = x_start + (0.5 - x_start) * (t_idx as f64) / 23.0;
        let v: Vec<f64> = (0..dim)
            .map(|m| (2.0 * std::f64::consts::PI * (m as f64) * x).cos())
            .collect();
        for i in 0..dim {
            for j in 0..dim {
                m_mat[i][j] += (weight_far / 24.0) * v[i] * v[j];
            }
        }
    }

    // Invert m_mat in f64
    let mut m_inv = vec![vec![0.0f64; dim]; dim];
    for i in 0..dim {
        m_inv[i][i] = 1.0;
    }
    for k in 0..dim {
        let piv = m_mat[k][k];
        for j in 0..dim {
            m_mat[k][j] /= piv;
            m_inv[k][j] /= piv;
        }
        for i in 0..dim {
            if i != k {
                let f = m_mat[i][k];
                for j in 0..dim {
                    m_mat[i][j] -= f * m_mat[k][j];
                    m_inv[i][j] -= f * m_inv[k][j];
                }
            }
        }
    }

    let mut a_f = vec![vec![0.0f64; dim]; dim];
    for i in 0..dim {
        for m in 0..dim {
            a_f[i][m] = a_q[i][m].to_f64();
        }
    }
    let mut h_dual = vec![vec![0.0f64; dim]; dim];
    for i in 0..dim {
        for j in 0..dim {
            let mut s = 0.0;
            for m in 0..dim {
                for l in 0..dim {
                    s += a_f[i][m] * m_inv[m][l] * a_f[j][l];
                }
            }
            h_dual[i][j] = s;
        }
    }
    let mut lam = vec![0.0f64; dim];
    for _ in 0..4000 {
        for i in 0..dim {
            let mut s = 0.0;
            for j in 0..dim {
                if j != i {
                    s += h_dual[i][j] * lam[j];
                }
            }
            lam[i] = ((1.0 - s) / h_dual[i][i]).max(0.0);
        }
    }
    let mut c_f = vec![0.0f64; dim];
    for m in 0..dim {
        let mut s = 0.0;
        for l in 0..dim {
            let mut al = 0.0;
            for i in 0..dim {
                al += a_f[i][l] * lam[i];
            }
            s += m_inv[m][l] * al;
        }
        c_f[m] = s;
    }

    // Round cosine coeffs to exact 1/64 rationals
    let mut c_q: Vec<Ratio> = c_f
        .iter()
        .map(|&x| Ratio::new((x * 64.0).round() as i128, 64))
        .collect();
    let mut beta_q = vec![Ratio::ZERO; dim];
    for k in 0..dim {
        let mut s = Ratio::ZERO;
        for m in 0..dim {
            s = s.add(a_q[k][m].mul(c_q[m]));
        }
        beta_q[k] = s;
    }
    let min_b = beta_q
        .iter()
        .copied()
        .min_by(|x, y| {
            if x.lt(*y) {
                std::cmp::Ordering::Less
            } else if *x == *y {
                std::cmp::Ordering::Equal
            } else {
                std::cmp::Ordering::Greater
            }
        })
        .unwrap();
    if min_b.lt(Ratio::ONE) {
        let shift = Ratio::ONE.sub(min_b);
        c_q[0] = c_q[0].add(shift);
        for b in &mut beta_q {
            *b = b.add(shift);
        }
    }
    // Exact bCos = Q(cos)^2
    let mut b_cos = vec![Ratio::ZERO; 2 * d_deg + 1];
    let half = Ratio::new(1, 2);
    for i in 0..dim {
        for j in 0..dim {
            let w = c_q[i].mul(c_q[j]).mul(half);
            b_cos[i + j] = b_cos[i + j].add(w);
            b_cos[i.abs_diff(j)] = b_cos[i.abs_diff(j)].add(w);
        }
    }
    (x_hi, y_cut, beta_q, b_cos)
}

/// Compute `(pivots, a_inv)` over `ℚ` for full-rank `r x n` matrix `H`.
pub fn compute_pivot_inv(h: &[Vec<i8>], n: usize) -> (Vec<usize>, Vec<Vec<Ratio>>) {
    let r = h.len();
    let mut m: Vec<Vec<Ratio>> = h
        .iter()
        .map(|row| row[..n].iter().map(|&x| Ratio::from_i128(x as i128)).collect())
        .collect();
    let mut pivots = Vec::with_capacity(r);
    let mut r_idx = 0;
    for col in 0..n {
        if r_idx == r {
            break;
        }
        let mut piv_r = None;
        for rr in r_idx..r {
            if m[rr][col] != Ratio::ZERO {
                piv_r = Some(rr);
                break;
            }
        }
        let Some(pr) = piv_r else { continue };
        m.swap(r_idx, pr);
        pivots.push(col);
        let pv = m[r_idx][col];
        for c in col..n {
            m[r_idx][c] = m[r_idx][c].div(pv);
        }
        for rr in (r_idx + 1)..r {
            let f = m[rr][col];
            if f != Ratio::ZERO {
                for c in col..n {
                    let sub = f.mul(m[r_idx][c]);
                    m[rr][c] = m[rr][c].sub(sub);
                }
            }
        }
        r_idx += 1;
    }
    assert_eq!(pivots.len(), r, "H is not full rank");

    // Invert H[:, pivots] via Gauss-Jordan
    let mut mat = vec![vec![Ratio::ZERO; r]; r];
    let mut inv = vec![vec![Ratio::ZERO; r]; r];
    for i in 0..r {
        for j in 0..r {
            mat[i][j] = Ratio::from_i128(h[i][pivots[j]] as i128);
        }
        inv[i][i] = Ratio::ONE;
    }
    for k in 0..r {
        let mut pr = None;
        for rr in k..r {
            if mat[rr][k] != Ratio::ZERO {
                pr = Some(rr);
                break;
            }
        }
        let pr = pr.unwrap();
        mat.swap(k, pr);
        inv.swap(k, pr);
        let pv = mat[k][k];
        for c in 0..r {
            mat[k][c] = mat[k][c].div(pv);
            inv[k][c] = inv[k][c].div(pv);
        }
        for rr in 0..r {
            if rr != k && mat[rr][k] != Ratio::ZERO {
                let f = mat[rr][k];
                for c in 0..r {
                    let ms = f.mul(mat[k][c]);
                    let is = f.mul(inv[k][c]);
                    mat[rr][c] = mat[rr][c].sub(ms);
                    inv[rr][c] = inv[rr][c].sub(is);
                }
            }
        }
    }
    (pivots, inv)
}

pub fn in_span_pivot_q(h: &[Vec<i8>], pivots: &[usize], a_inv: &[Vec<Ratio>], z: &[i64]) -> bool {
    let r = h.len();
    let n = z.len();
    let mut c_vec = vec![Ratio::ZERO; r];
    for k in 0..r {
        let mut s = Ratio::ZERO;
        for j in 0..r {
            let zpj = Ratio::from_i128(z[pivots[j]] as i128);
            s = s.add(zpj.mul(a_inv[j][k]));
        }
        c_vec[k] = s;
    }
    for t in 0..n {
        let mut rhs = Ratio::ZERO;
        for k in 0..r {
            rhs = rhs.add(c_vec[k].mul(Ratio::from_i128(h[k][t] as i128)));
        }
        if Ratio::from_i128(z[t] as i128) != rhs {
            return false;
        }
    }
    true
}

/// Exact replica of `RelationCaps.checkThmKCert n r H cert`.
pub fn verify_thm_k_cert(n: usize, h: &[Vec<i8>], cert: &ThmKCert) -> Result<Ratio, String> {
    let r = h.len();
    if n < 2 {
        return Err("n < 2".into());
    }
    if cert.beta.is_empty() {
        return Err("empty beta".into());
    }
    if cert.beta.iter().any(|&c| c.lt(Ratio::ONE)) {
        return Err("beta < 1".into());
    }
    if !cert.y_cut.lt(Ratio::ONE) {
        return Err("yCut >= 1".into());
    }
    if !Ratio::ZERO.lt(cert.x_hi) || !cert.x_hi.le(Ratio::new(3141592, 1000000)) {
        return Err("xHi range".into());
    }
    let lhs_pi = Ratio::from_i128(2).mul(Ratio::new(3141593, 1000000));
    if !lhs_pi.le(cert.x_hi.mul(Ratio::from_i128((n + 1) as i128))) {
        return Err("xHi*(n+1) too small".into());
    }
    let x2 = cert.x_hi.mul(cert.x_hi);
    let x4 = x2.mul(x2);
    let x6 = x4.mul(x2);
    let tay = Ratio::ONE
        .sub(x2.mul(Ratio::new(1, 2)))
        .add(x4.mul(Ratio::new(1, 24)))
        .sub(x6.mul(Ratio::new(1, 720)));
    if !cert.y_cut.le(tay) {
        return Err("yCut > taylor6".into());
    }
    let q_poly = bernstein_to_poly_q(&cert.beta, cert.y_cut);
    let q_sq = poly_trim_q(&poly_mul_q(&q_poly, &q_poly));
    let cos_p = poly_trim_q(&cos_sum_to_poly_q(&cert.b_cos));
    if q_sq != cos_p {
        return Err("qPoly^2 != cosSumToPolyQ(bCos)".into());
    }
    if cert.pivots.len() != r || cert.a_inv.len() != r {
        return Err("pivot dims".into());
    }
    for i in 0..r {
        for j in 0..r {
            let mut s = Ratio::ZERO;
            for k in 0..r {
                s = s.add(cert.a_inv[i][k].mul(Ratio::from_i128(h[k][cert.pivots[j]] as i128)));
            }
            let target = if i == j { Ratio::ONE } else { Ratio::ZERO };
            if s != target {
                return Err("aInv * H_piv != I".into());
            }
        }
    }
    for (z, _) in &cert.w_terms {
        if z.len() != n {
            return Err("wTerms len != n".into());
        }
    }

    // Compute exact evalThmKAvg with merged frequency map for speed (mathematically identical!)
    let mut sq_map: BTreeMap<Vec<i64>, Ratio> = BTreeMap::new();
    let half = Ratio::new(1, 2);
    for (za, ca) in &cert.w_terms {
        for (zb, cb) in &cert.w_terms {
            let w = ca.mul(*cb).mul(half);
            let add_v: Vec<i64> = (0..n).map(|t| za[t] + zb[t]).collect();
            let sub_v: Vec<i64> = (0..n).map(|t| za[t] - zb[t]).collect();
            sq_map
                .entry(add_v)
                .and_modify(|v| *v = v.add(w))
                .or_insert(w);
            sq_map
                .entry(sub_v)
                .and_modify(|v| *v = v.add(w))
                .or_insert(w);
        }
    }
    let mut avg = Ratio::ZERO;
    for (z, cz) in &sq_map {
        if *cz == Ratio::ZERO {
            continue;
        }
        if in_span_pivot_q(h, &cert.pivots, &cert.a_inv, z) {
            avg = avg.add(*cz);
        }
        for j in 0..n {
            for (m, &bm) in cert.b_cos.iter().enumerate() {
                if bm == Ratio::ZERO {
                    continue;
                }
                let w = cz.mul(bm).mul(half).mul(Ratio::from_i128(-1));
                let mut z_p = z.clone();
                z_p[j] += m as i64;
                if in_span_pivot_q(h, &cert.pivots, &cert.a_inv, &z_p) {
                    avg = avg.add(w);
                }
                let mut z_m = z.clone();
                z_m[j] -= m as i64;
                if in_span_pivot_q(h, &cert.pivots, &cert.a_inv, &z_m) {
                    avg = avg.add(w);
                }
            }
        }
    }
    if Ratio::ZERO.lt(avg) {
        Ok(avg)
    } else {
        Err(format!("evalThmKAvg = {} <= 0", avg.to_f64()))
    }
}

/// Compute an integer right-inverse `R` (`a x d_ker`) of primitive `ker_basis` (`d_ker x a`),
/// so `ker_basis * R = I_{d_ker}` (used to map any dual frequency `m in Z^{d_ker}` to `z = R * m in Z^a`).
fn kernel_right_inverse(ker: &[Vec<i128>], a: usize) -> Vec<Vec<i64>> {
    let d_ker = ker.len();
    let mut m: Vec<Vec<i128>> = ker.to_vec();
    let mut u = vec![vec![0i128; a]; a];
    for i in 0..a {
        u[i][i] = 1;
    }
    for i in 0..d_ker {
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
            let bj = best_j.expect("ker_basis not full rank");
            if bj != i {
                for rr in 0..d_ker {
                    m[rr].swap(i, bj);
                }
                for rr in 0..a {
                    u[rr].swap(i, bj);
                }
            }
            if m[i][i] < 0 {
                for rr in 0..d_ker {
                    m[rr][i] = -m[rr][i];
                }
                for rr in 0..a {
                    u[rr][i] = -u[rr][i];
                }
            }
            let piv = m[i][i];
            let mut all_zero = true;
            for j in (i + 1)..a {
                if m[i][j] != 0 {
                    let q = m[i][j].div_euclid(piv);
                    let q = if q == 0 {
                        if m[i][j] > 0 { 1 } else { -1 }
                    } else {
                        q
                    };
                    for rr in 0..d_ker {
                        m[rr][j] -= q * m[rr][i];
                    }
                    for rr in 0..a {
                        u[rr][j] -= q * u[rr][i];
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
        // Eliminate m[i][j] for j < i using m[i][i] (already 1 for primitive ker)
        let piv = m[i][i];
        assert_eq!(piv, 1, "kernel basis is not primitive!");
        for j in 0..i {
            let q = m[i][j];
            if q != 0 {
                for rr in 0..d_ker {
                    m[rr][j] -= q * m[rr][i];
                }
                for rr in 0..a {
                    u[rr][j] -= q * u[rr][i];
                }
            }
        }
    }
    let mut r_mat = vec![vec![0i64; d_ker]; a];
    for row in 0..a {
        for col in 0..d_ker {
            r_mat[row][col] = u[row][col] as i64;
        }
    }
    r_mat
}

/// Find a compact verified `ThmKCert` for `H` (`r x a`) at `n = a`.
pub fn find_thmk_cert(
    h: &[Vec<i8>],
    ker_basis: &[Vec<i128>],
    a: usize,
) -> Result<(ThmKCert, Ratio), String> {
    let deg_choices: &[usize] = if a <= 6 { &[12, 16] } else { &[8, 12] };
    for &d_deg in deg_choices {
        if let Ok(res) = find_thmk_cert_with_deg(h, ker_basis, a, d_deg) {
            return Ok(res);
        }
    }
    Err("Failed to find Theorem K witness".into())
}

fn find_thmk_cert_with_deg(
    h: &[Vec<i8>],
    ker_basis: &[Vec<i128>],
    a: usize,
    d_deg: usize,
) -> Result<(ThmKCert, Ratio), String> {
    let (x_hi, y_cut, beta, b_cos) = build_bump_for_n(a, d_deg);
    let (pivots, a_inv) = compute_pivot_inv(h, a);
    let d_ker = ker_basis.len();
    assert_eq!(d_ker, a - h.len());

    let b_cos_f: Vec<f64> = b_cos.iter().map(|q| q.to_f64()).collect();
    let eval_b = |x: f64| -> f64 {
        let mut s = 0.0;
        for (m, &bm) in b_cos_f.iter().enumerate() {
            s += bm * (2.0 * std::f64::consts::PI * (m as f64) * x).cos();
        }
        s
    };

    // 1. Grid search u* on [0, 1)^d_ker maximizing 1 - sum_j B(theta_j(u))
    let mut best_u = vec![0.0f64; d_ker];
    let mut best_val = -1e9f64;
    if d_ker == 1 {
        let n_grid = 2000;
        for i in 0..n_grid {
            let u0 = (i as f64) / (n_grid as f64);
            let mut sum_b = 0.0;
            for c in 0..a {
                sum_b += eval_b(u0 * (ker_basis[0][c] as f64));
            }
            if 1.0 - sum_b > best_val {
                best_val = 1.0 - sum_b;
                best_u[0] = u0;
            }
        }
    } else if d_ker == 2 {
        let n_grid = 200;
        for i in 0..n_grid {
            let u0 = (i as f64) / (n_grid as f64);
            for j in 0..n_grid {
                let u1 = (j as f64) / (n_grid as f64);
                let mut sum_b = 0.0;
                for c in 0..a {
                    let th = u0 * (ker_basis[0][c] as f64) + u1 * (ker_basis[1][c] as f64);
                    sum_b += eval_b(th);
                }
                if 1.0 - sum_b > best_val {
                    best_val = 1.0 - sum_b;
                    best_u[0] = u0;
                    best_u[1] = u1;
                }
            }
        }
    } else if d_ker == 3 {
        let n_grid = 28;
        for i in 0..n_grid {
            let u0 = (i as f64) / (n_grid as f64);
            for j in 0..n_grid {
                let u1 = (j as f64) / (n_grid as f64);
                for l in 0..n_grid {
                    let u2 = (l as f64) / (n_grid as f64);
                    let mut sum_b = 0.0;
                    for c in 0..a {
                        let th = u0 * (ker_basis[0][c] as f64)
                            + u1 * (ker_basis[1][c] as f64)
                            + u2 * (ker_basis[2][c] as f64);
                        sum_b += eval_b(th);
                    }
                    if 1.0 - sum_b > best_val {
                        best_val = 1.0 - sum_b;
                        best_u[0] = u0;
                        best_u[1] = u1;
                        best_u[2] = u2;
                    }
                }
            }
        }
    } else {
        return Err(format!("ThmK d_ker={} unsupported", d_ker));
    }

    // 2. Build surjective dual frequency map K * R = I_{d_ker} -> z in Z^a for every m in Z^{d_ker}
    let r_inv = kernel_right_inverse(ker_basis, a);
    let mut cand_freqs: Vec<(Vec<i64>, Vec<i64>)> = Vec::new();
    if d_ker == 1 {
        for m in 0..=128i64 {
            let z: Vec<i64> = (0..a).map(|c| r_inv[c][0] * m).collect();
            cand_freqs.push((vec![m], z));
        }
    } else if d_ker == 2 {
        for m0 in 0..=18i64 {
            let m1_lo = if m0 == 0 { 0 } else { -18 };
            for m1 in m1_lo..=18i64 {
                let z: Vec<i64> = (0..a).map(|c| r_inv[c][0] * m0 + r_inv[c][1] * m1).collect();
                cand_freqs.push((vec![m0, m1], z));
            }
        }
        cand_freqs.sort_by_key(|(kz, _)| (kz[0] * kz[0] + kz[1] * kz[1], kz[0], kz[1]));
    } else if d_ker == 3 {
        for m0 in 0..=4i64 {
            let m1_lo = if m0 == 0 { 0 } else { -4 };
            for m1 in m1_lo..=4i64 {
                let m2_lo = if m0 == 0 && m1 == 0 { 0 } else { -4 };
                for m2 in m2_lo..=4i64 {
                    let z: Vec<i64> = (0..a)
                        .map(|c| r_inv[c][0] * m0 + r_inv[c][1] * m1 + r_inv[c][2] * m2)
                        .collect();
                    cand_freqs.push((vec![m0, m1, m2], z));
                }
            }
        }
        cand_freqs.sort_by_key(|(kz, _)| {
            (kz[0] * kz[0] + kz[1] * kz[1] + kz[2] * kz[2], kz[0], kz[1], kz[2])
        });
    } else {
        return Err(format!("ThmK d_ker={} unsupported", d_ker));
    }

    // Precompute dual coordinate frequency table F_c[m_coord] = (m * K[:, c]) -> b_cos[m]
    // Notice 1 - sum_c sum_m b_m cos(2pi m K[:, c] . u) = sum_{freq} coeff[freq] cos(2pi freq . u)
    let mut kernel_fourier: HashMap<Vec<i64>, f64> = HashMap::new();
    let zero_k = vec![0i64; d_ker];
    kernel_fourier.insert(zero_k.clone(), 1.0 - (a as f64) * b_cos_f[0]);
    for c in 0..a {
        for (m, &bm) in b_cos_f.iter().enumerate().skip(1) {
            if bm.abs() < 1e-14 {
                continue;
            }
            let f_pos: Vec<i64> = (0..d_ker)
                .map(|d| (m as i64) * (ker_basis[d][c] as i64))
                .collect();
            let f_neg: Vec<i64> = f_pos.iter().map(|&x| -x).collect();
            *kernel_fourier.entry(f_pos).or_insert(0.0) -= 0.5 * bm;
            *kernel_fourier.entry(f_neg).or_insert(0.0) -= 0.5 * bm;
        }
    }

    let mut term_sizes: Vec<usize> = if d_ker == 1 {
        vec![8, 16, 24, 36, 48, 64, 96, 129]
    } else if d_ker == 2 {
        vec![16, 32, 48, 72, 100, 140, 200, 280, 420, 620]
    } else {
        vec![24, 48, 80, 130, 200, 300]
    };
    term_sizes.retain(|&s| s <= cand_freqs.len());
    if term_sizes.is_empty() {
        term_sizes.push(cand_freqs.len());
    }

    for max_terms in term_sizes {
        let m_cands: Vec<(Vec<i64>, Vec<i64>)> = cand_freqs.iter().take(max_terms).cloned().collect();
        let m_len = m_cands.len();
        // Exact analytical quadratic form q_mat[i][j]:
        // cos(A) cos(B) = 1/2 (cos(A+B) + cos(A-B)), integrated against sum_f kf[f] cos(F . u):
        // contributes 1/4 * kf[f] whenever ±(k_i ± k_j) == f (specifically 1/2 * kf[f] if sum over +/- f).
        // More simply: for each (i, j), let p1 = k_i + k_j, p2 = k_i - k_j:
        // integral of cos(p . u) * (sum_f kf[f] exp(2pi i f . u)) = 0.5 * (kf[p] + kf[-p]) = kf[p] (since kf is even)!
        let mut q_mat = vec![vec![0.0f64; m_len]; m_len];
        for i in 0..m_len {
            let ki = &m_cands[i].0;
            for j in i..m_len {
                let kj = &m_cands[j].0;
                let p1: Vec<i64> = (0..d_ker).map(|d| ki[d] + kj[d]).collect();
                let p2: Vec<i64> = (0..d_ker).map(|d| ki[d] - kj[d]).collect();
                let v1 = kernel_fourier.get(&p1).copied().unwrap_or(0.0);
                let v2 = kernel_fourier.get(&p2).copied().unwrap_or(0.0);
                let val = 0.5 * (v1 + v2);
                q_mat[i][j] = val;
                q_mat[j][i] = val;
            }
        }

        let mut max_row_sum = 1.0f64;
        for i in 0..m_len {
            let rs: f64 = q_mat[i].iter().map(|x| x.abs()).sum();
            if rs > max_row_sum {
                max_row_sum = rs;
            }
        }
        // Find top eigenvector of q_mat via 30-step full-reorthogonalized Lanczos
        let mut vec_c: Vec<f64> = m_cands
            .iter()
            .map(|(kz, _)| {
                let dot: f64 = kz.iter().zip(best_u.iter()).map(|(&k, &u)| (k as f64) * u).sum();
                (2.0 * std::f64::consts::PI * dot).cos()
            })
            .collect();
        let nrm: f64 = vec_c.iter().map(|x| x * x).sum::<f64>().sqrt().max(1e-9);
        for x in &mut vec_c {
            *x /= nrm;
        }
        let k_lanc = 32.min(m_len);
        let mut basis: Vec<Vec<f64>> = Vec::with_capacity(k_lanc + 1);
        basis.push(vec_c.clone());
        let mut alpha = vec![0.0f64; k_lanc];
        let mut beta_l = vec![0.0f64; k_lanc];
        let mut k_actual = 0usize;
        for k in 0..k_lanc {
            let mut w = vec![0.0f64; m_len];
            for i in 0..m_len {
                let mut s = 0.0;
                for j in 0..m_len {
                    s += q_mat[i][j] * basis[k][j];
                }
                w[i] = s;
            }
            let a_k: f64 = w.iter().zip(basis[k].iter()).map(|(a, b)| a * b).sum();
            alpha[k] = a_k;
            for j in 0..=k {
                let proj: f64 = w.iter().zip(basis[j].iter()).map(|(a, b)| a * b).sum();
                for i in 0..m_len {
                    w[i] -= proj * basis[j][i];
                }
            }
            let bn: f64 = w.iter().map(|x| x * x).sum::<f64>().sqrt();
            k_actual = k + 1;
            if bn < 1e-11 || k + 1 == k_lanc {
                break;
            }
            beta_l[k] = bn;
            for x in &mut w {
                *x /= bn;
            }
            basis.push(w);
        }
        // Solve top eigenvector of tiny k_actual x k_actual tridiagonal matrix via power iteration
        let mut t_mat = vec![vec![0.0f64; k_actual]; k_actual];
        let mut t_row_max = 1.0f64;
        for k in 0..k_actual {
            t_mat[k][k] = alpha[k];
            if k + 1 < k_actual {
                t_mat[k][k + 1] = beta_l[k];
                t_mat[k + 1][k] = beta_l[k];
            }
        }
        for k in 0..k_actual {
            let rs: f64 = t_mat[k].iter().map(|x| x.abs()).sum();
            if rs > t_row_max {
                t_row_max = rs;
            }
        }
        let mut y = vec![0.0f64; k_actual];
        y[0] = 1.0;
        let t_shift = t_row_max + 1.0;
        for _ in 0..4000 {
            let mut ny = vec![0.0f64; k_actual];
            for i in 0..k_actual {
                let mut s = t_shift * y[i];
                for j in 0..k_actual {
                    s += t_mat[i][j] * y[j];
                }
                ny[i] = s;
            }
            let yn: f64 = ny.iter().map(|x| x * x).sum::<f64>().sqrt().max(1e-12);
            for x in &mut ny {
                *x /= yn;
            }
            y = ny;
        }
        vec_c = vec![0.0f64; m_len];
        for k in 0..k_actual {
            for i in 0..m_len {
                vec_c[i] += y[k] * basis[k][i];
            }
        }
        let _ = max_row_sum;

        let mut ray = 0.0;
        for i in 0..m_len {
            for j in 0..m_len {
                ray += vec_c[i] * q_mat[i][j] * vec_c[j];
            }
        }
        if ray <= 1e-4 {
            continue;
        }

        // Try compact truncated sparse approximations first (top 12, 18, 28, or all)
        let mut order: Vec<usize> = (0..m_len).collect();
        order.sort_by(|&a_i, &b_i| vec_c[b_i].abs().partial_cmp(&vec_c[a_i].abs()).unwrap());

        for &keep_k in &[10usize, 16, 24, 36, 56, 80, m_len] {
            if keep_k > m_len {
                continue;
            }
            for &scale in &[16.0f64, 32.0, 64.0] {
                let mut w_terms = Vec::new();
                for &idx in order.iter().take(keep_k) {
                    let ci = (vec_c[idx] * scale).round() as i128;
                    if ci != 0 {
                        w_terms.push((m_cands[idx].1.clone(), Ratio::from_i128(ci)));
                    }
                }
                if w_terms.is_empty() {
                    continue;
                }
                // Check quick f64 quadratic form first before exact Ratio check
                let mut f_sum = 0.0f64;
                let mut idx_map = Vec::new();
                for &idx in order.iter().take(keep_k) {
                    let ci = (vec_c[idx] * scale).round() as i128;
                    if ci != 0 {
                        idx_map.push((idx, ci as f64));
                    }
                }
                for &(ia, ca) in &idx_map {
                    for &(ib, cb) in &idx_map {
                        f_sum += ca * cb * q_mat[ia][ib];
                    }
                }
                if f_sum <= 1e-4 {
                    continue;
                }
                let cert = ThmKCert {
                    pivots: pivots.clone(),
                    a_inv: a_inv.clone(),
                    w_terms,
                    x_hi,
                    y_cut,
                    beta: beta.clone(),
                    b_cos: b_cos.clone(),
                };
                if let Ok(avg) = verify_thm_k_cert(a, h, &cert) {
                    return Ok((cert, avg));
                }
            }
        }
    }
    Err(format!("Failed to find Theorem K witness (best_grid={:.4})", best_val))
}

#[cfg(test)]
mod tests {
    use super::Ratio;
    use std::cmp::Ordering;

    #[test]
    fn ratio_cmp_captured_overflow_pair() {
        let den = 29_268_000_000_000_000_000i128;
        let a = Ratio::new(11_308_313_265_766_391_983, den);
        let b = Ratio::new(1_449_329_289_071_853_059, den);
        assert!(
            a.num.checked_mul(b.den).is_none(),
            "captured pair must exercise overflow fallback"
        );

        // Captured order: a > b
        assert_eq!(a.cmp(b), Ordering::Greater);
        assert!(!a.lt(b));
        assert!(!a.le(b));

        // Reversed order: b < a
        assert_eq!(b.cmp(a), Ordering::Less);
        assert!(b.lt(a));
        assert!(b.le(a));

        // Equality (both reduced and unreduced equivalent)
        assert_eq!(a.cmp(a), Ordering::Equal);
        assert!(!a.lt(a));
        assert!(a.le(a));
        assert_eq!(b.cmp(b), Ordering::Equal);
        assert!(!b.lt(b));
        assert!(b.le(b));
        let a_scaled = Ratio {
            num: a.num * 3,
            den: a.den * 3,
        };
        assert_eq!(a.cmp(a_scaled), Ordering::Equal);
        assert!(!a.lt(a_scaled));
        assert!(a.le(a_scaled));

        // Negative overflow pair: -a < -b
        let neg_a = Ratio { num: -a.num, den: a.den };
        let neg_b = Ratio { num: -b.num, den: b.den };
        assert_eq!(neg_a.cmp(neg_b), Ordering::Less);
        assert!(neg_a.lt(neg_b));
        assert!(neg_a.le(neg_b));
        assert_eq!(neg_b.cmp(neg_a), Ordering::Greater);
        assert!(!neg_b.lt(neg_a));
        assert!(!neg_b.le(neg_a));
        assert_eq!(neg_a.cmp(neg_a), Ordering::Equal);
        assert!(neg_a.le(neg_a));
        assert!(!neg_a.lt(neg_a));
    }

    #[test]
    #[should_panic(expected = "Ratio denominator must be positive")]
    fn ratio_cmp_rejects_nonpositive_den() {
        let bad = Ratio { num: 1, den: -2 };
        let ok = Ratio::ONE;
        let _ = bad.lt(ok);
    }
}
