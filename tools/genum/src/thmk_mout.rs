//! Exact rational `mOut = n - a >= 0` Ternary-Riesz SOS certificate generator and self-verifier,
//! matching `LonelyRunner.RelationCaps.checkThmKMOutCert` and
//! `LonelyRunner.FastGenum.checkTernaryRieszSOSCert` bit-for-bit.
//!
//! Pure Rust (zero external dependencies):
//! - LLL / 2D-Gauss reduction of `ker_basis`,
//! - Exact half-zonotope monomial basis `B` and strip bases `B_P[i]`,
//! - Joint Douglas-Rachford SDP with Cholesky Schur-complement affine projection and
//!   Householder-QL symmetric eigendecomposition for PSD projection,
//! - Inward rational rounding of `(f_h, g_h)`, Cholesky/eigen SOS quantization, and
//!   2-monomial diagonal-dominance exact residual fixup,
//! - Exact rational self-verification (`verify_thm_k_mout_cert`) before returning `Ok`.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::thmk::Ratio;

#[derive(Clone, Debug)]
pub struct SosTerm {
    pub weight: Ratio,
    pub pairs: Vec<(Vec<i64>, i64)>,
}

#[derive(Clone, Debug)]
pub struct ThmKMOutCert {
    pub ker: Vec<Vec<i64>>,
    pub k_pivots: Vec<usize>,
    pub k_ainv: Vec<Vec<i64>>,
    pub k_det: i64,
    pub x_hi: Ratio,
    pub y_cut: Ratio,
    pub t_val: Ratio,
    pub fg_tern: Vec<(Vec<i8>, Ratio, Ratio)>,
    pub sos_f: Vec<SosTerm>,
    pub sos_g: Vec<SosTerm>,
    pub strips: Vec<(Vec<SosTerm>, Vec<SosTerm>)>,
}

/// Overflow-safe rational helpers on `Ratio`.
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

fn ratio_checked_new(num: i128, den: i128) -> Option<Ratio> {
    if den == 0 {
        return None;
    }
    if num == 0 {
        return Some(Ratio::ZERO);
    }
    let (n, d) = if den < 0 {
        (num.checked_neg()?, den.checked_neg()?)
    } else {
        (num, den)
    };
    let g = gcd_i128(n, d);
    Some(Ratio { num: n / g, den: d / g })
}

fn ratio_checked_add(a: Ratio, b: Ratio) -> Option<Ratio> {
    if a.num == 0 {
        return Some(b);
    }
    if b.num == 0 {
        return Some(a);
    }
    let g = gcd_i128(a.den, b.den);
    let d1 = a.den / g;
    let d2 = b.den / g;
    let num = a.num.checked_mul(d2)?.checked_add(b.num.checked_mul(d1)?)?;
    let den = d1.checked_mul(b.den)?;
    ratio_checked_new(num, den)
}

fn ratio_checked_sub(a: Ratio, b: Ratio) -> Option<Ratio> {
    ratio_checked_add(a, Ratio { num: b.num.checked_neg()?, den: b.den })
}

fn ratio_checked_mul(a: Ratio, b: Ratio) -> Option<Ratio> {
    if a.num == 0 || b.num == 0 {
        return Some(Ratio::ZERO);
    }
    let g1 = gcd_i128(a.num, b.den);
    let g2 = gcd_i128(b.num, a.den);
    let num = (a.num / g1).checked_mul(b.num / g2)?;
    let den = (a.den / g2).checked_mul(b.den / g1)?;
    ratio_checked_new(num, den)
}

fn ratio_abs(a: Ratio) -> Ratio {
    Ratio { num: a.num.abs(), den: a.den }
}

fn ratio_neg(a: Ratio) -> Ratio {
    Ratio { num: -a.num, den: a.den }
}

fn ratio_gt(a: Ratio, b: Ratio) -> bool {
    b.lt(a)
}

fn floor_ratio_mul_int(q: Ratio, scale: i128) -> Option<i128> {
    let num = q.num.checked_mul(scale)?;
    Some(num.div_euclid(q.den))
}

fn ceil_ratio_mul_int(q: Ratio, scale: i128) -> Option<i128> {
    let neg_num = q.num.checked_neg()?.checked_mul(scale)?;
    Some(-neg_num.div_euclid(q.den))
}

/// Exact `(x_hi, y_cut, t_val)` matching `RelationCaps.checkThmKMOutCert`
/// and `FastGenum.checkTernaryRieszSOSCert`.
pub fn exact_params_mout(n: usize) -> (Ratio, Ratio, Ratio) {
    let n1 = (n + 1) as i128;
    let x_num = (2 * 3_141_593i128 + n1 - 1) / n1;
    let x_hi = Ratio::new(x_num, 1_000_000);
    let x2 = x_hi.mul(x_hi);
    let x4 = x2.mul(x2);
    let x6 = x4.mul(x2);
    let tay = Ratio::ONE
        .sub(x2.mul(Ratio::new(1, 2)))
        .add(x4.mul(Ratio::new(1, 24)))
        .sub(x6.mul(Ratio::new(1, 720)));
    let mut y_num = (tay.num * 10_000).div_euclid(tay.den);
    if y_num >= 10_000 {
        y_num = 9_999;
    }
    let y_cut = Ratio::new(y_num, 10_000);
    let t_val = Ratio::ONE.add(y_cut).div(Ratio::ONE.sub(y_cut));
    (x_hi, y_cut, t_val)
}

/// Expand SOS terms `sum_k w_k * |sum_j c_{kj} exp(2pi i m_{kj} . u)|^2` into exact rational map.
fn expand_sos_exact(
    d_ker: usize,
    sos: &[SosTerm],
) -> Result<BTreeMap<Vec<i64>, Ratio>, String> {
    let mut poly: BTreeMap<Vec<i64>, Ratio> = BTreeMap::new();
    for term in sos {
        if term.weight.lt(Ratio::ZERO) {
            return Err("negative SOS weight".into());
        }
        if term.weight == Ratio::ZERO || term.pairs.is_empty() {
            continue;
        }
        for (m, _) in &term.pairs {
            if m.len() != d_ker {
                return Err("SOS monomial dim mismatch".into());
            }
        }
        let mut int_acc: HashMap<Vec<i64>, i128> = HashMap::new();
        for (mi, ci) in &term.pairs {
            for (mj, cj) in &term.pairs {
                let prod = (*ci as i128)
                    .checked_mul(*cj as i128)
                    .ok_or("i128 overflow in SOS coeff product")?;
                if prod == 0 {
                    continue;
                }
                let fr: Vec<i64> = (0..d_ker).map(|d| mi[d] - mj[d]).collect();
                let entry = int_acc.entry(fr).or_insert(0);
                *entry = entry.checked_add(prod).ok_or("i128 overflow in SOS sum")?;
            }
        }
        for (fr, s) in int_acc {
            if s != 0 {
                let contrib = ratio_checked_mul(term.weight, Ratio::from_i128(s))
                    .ok_or("Ratio overflow in SOS expand")?;
                let cur = poly.get(&fr).copied().unwrap_or(Ratio::ZERO);
                let nxt = ratio_checked_add(cur, contrib).ok_or("Ratio overflow in SOS add")?;
                if nxt == Ratio::ZERO {
                    poly.remove(&fr);
                } else {
                    poly.insert(fr, nxt);
                }
            }
        }
    }
    Ok(poly)
}

fn mul_cos_sub_ycut_exact(
    ki: &[i64],
    y_cut: Ratio,
    poly: &BTreeMap<Vec<i64>, Ratio>,
) -> Result<BTreeMap<Vec<i64>, Ratio>, String> {
    let d_ker = ki.len();
    let half = Ratio::new(1, 2);
    let neg_y = ratio_neg(y_cut);
    let mut out: BTreeMap<Vec<i64>, Ratio> = BTreeMap::new();
    for (fr, &c) in poly {
        let ch = ratio_checked_mul(c, half).ok_or("Ratio overflow in strip mul")?;
        let cy = ratio_checked_mul(c, neg_y).ok_or("Ratio overflow in strip ycut")?;
        let fp: Vec<i64> = (0..d_ker).map(|d| fr[d] + ki[d]).collect();
        let fm: Vec<i64> = (0..d_ker).map(|d| fr[d] - ki[d]).collect();
        for (k, v) in [(fp, ch), (fm, ch), (fr.clone(), cy)] {
            let cur = out.get(&k).copied().unwrap_or(Ratio::ZERO);
            let nxt = ratio_checked_add(cur, v).ok_or("Ratio overflow in strip add")?;
            if nxt == Ratio::ZERO {
                out.remove(&k);
            } else {
                out.insert(k, nxt);
            }
        }
    }
    Ok(out)
}

/// Exact rational bit-for-bit verifier matching `RelationCaps.checkThmKMOutCert`
/// and `FastGenum.checkTernaryRieszSOSCert`.
pub fn verify_thm_k_mout_cert(
    n: usize,
    r: usize,
    a: usize,
    cert: &ThmKMOutCert,
) -> Result<Ratio, String> {
    if n < 2 || r >= a || a > n {
        return Err("invalid (n, r, a)".into());
    }
    let d_ker = a - r;
    if cert.ker.len() != d_ker || cert.ker.iter().any(|row| row.len() != a) {
        return Err("ker dims mismatch".into());
    }
    if cert.k_pivots.len() != d_ker || cert.k_pivots.iter().any(|&p| p >= a) {
        return Err("k_pivots invalid".into());
    }
    if cert.k_ainv.len() != d_ker || cert.k_ainv.iter().any(|row| row.len() != d_ker) {
        return Err("k_ainv dims mismatch".into());
    }
    if cert.k_det <= 0 {
        return Err("k_det <= 0".into());
    }
    for i in 0..d_ker {
        for j in 0..d_ker {
            let pj = cert.k_pivots[j];
            let mut s: i128 = 0;
            for k in 0..d_ker {
                s += (cert.k_ainv[i][k] as i128) * (cert.ker[k][pj] as i128);
            }
            let target = if i == j { cert.k_det as i128 } else { 0 };
            if s != target {
                return Err("k_ainv * ker[:, k_pivots] != k_det * I".into());
            }
        }
    }
    if !Ratio::ZERO.lt(cert.x_hi) || !cert.x_hi.le(Ratio::new(3_141_592, 1_000_000)) {
        return Err("x_hi out of range".into());
    }
    let lhs_pi = Ratio::new(2 * 3_141_593, 1_000_000);
    if !lhs_pi.le(cert.x_hi.mul(Ratio::from_i128((n + 1) as i128))) {
        return Err("x_hi * (n + 1) too small".into());
    }
    let x2 = cert.x_hi.mul(cert.x_hi);
    let x4 = x2.mul(x2);
    let x6 = x4.mul(x2);
    let tay = Ratio::ONE
        .sub(x2.mul(Ratio::new(1, 2)))
        .add(x4.mul(Ratio::new(1, 24)))
        .sub(x6.mul(Ratio::new(1, 720)));
    if !cert.y_cut.lt(Ratio::ONE) || !cert.y_cut.le(tay) {
        return Err("y_cut invalid".into());
    }
    if cert.t_val.mul(Ratio::ONE.sub(cert.y_cut)) != Ratio::ONE.add(cert.y_cut) {
        return Err("t_val * (1 - y_cut) != 1 + y_cut".into());
    }

    let m_out = n - a;
    let max_e = if m_out % 2 == 0 { m_out } else { m_out.saturating_sub(1) };
    let max_o = if m_out % 2 == 1 { m_out } else { m_out.saturating_sub(1) };
    let m_out_sub_t = ratio_checked_sub(Ratio::from_i128(m_out as i128), cert.t_val)
        .ok_or("Ratio overflow m_out - t_val")?;

    let mut prev_h: Option<&[i8]> = None;
    let mut main_obj = Ratio::ZERO;
    let mut f_proj: BTreeMap<Vec<i64>, Ratio> = BTreeMap::new();
    let mut g_proj: BTreeMap<Vec<i64>, Ratio> = BTreeMap::new();
    let mut d_proj: BTreeMap<Vec<i64>, Ratio> = BTreeMap::new();

    for (h, fh, gh) in &cert.fg_tern {
        if h.len() != a {
            return Err("fg_tern h len != a".into());
        }
        if let Some(ph) = prev_h {
            if !(ph < h.as_slice()) {
                return Err("fg_tern not strictly sorted".into());
            }
        }
        prev_h = Some(h.as_slice());

        let mut wt = 0usize;
        let mut first_nz = 0i8;
        for &x in h {
            if x != -1 && x != 0 && x != 1 {
                return Err("non-ternary h entry".into());
            }
            if x != 0 {
                wt += 1;
                if first_nz == 0 {
                    first_nz = x;
                }
            }
        }
        if wt > 0 && first_nz != 1 {
            return Err("non-canonical h (first nonzero != +1)".into());
        }

        let kh: Vec<i64> = (0..d_ker)
            .map(|d| (0..a).map(|c| cert.ker[d][c] * (h[c] as i64)).sum())
            .collect();
        let in_span = kh.iter().all(|&v| v == 0);
        let mult = if wt == 0 { Ratio::ONE } else { Ratio::from_i128(2) };
        if in_span {
            let term = ratio_checked_add(*gh, ratio_checked_mul(m_out_sub_t, *fh).ok_or("ovf")?)
                .ok_or("ovf")?;
            let mc = ratio_checked_mul(mult, term).ok_or("ovf")?;
            main_obj = ratio_checked_add(main_obj, mc).ok_or("ovf")?;
        }
        if wt % 2 == 0 {
            let w_min = if wt == 0 || in_span { 2 } else { 0 };
            for wo in [w_min, max_e] {
                if wo <= m_out {
                    let coeff = ratio_checked_sub(m_out_sub_t, Ratio::from_i128((2 * wo) as i128))
                        .ok_or("ovf")?;
                    let val = ratio_checked_add(*gh, ratio_checked_mul(coeff, *fh).ok_or("ovf")?)
                        .ok_or("ovf")?;
                    if ratio_gt(val, Ratio::ZERO) {
                        return Err("even wo inequality violated".into());
                    }
                }
            }
        } else if m_out >= 1 {
            for wo in [1usize, max_o] {
                if wo <= m_out {
                    let coeff = ratio_checked_sub(m_out_sub_t, Ratio::from_i128((2 * wo) as i128))
                        .ok_or("ovf")?;
                    let val = ratio_checked_add(*gh, ratio_checked_mul(coeff, *fh).ok_or("ovf")?)
                        .ok_or("ovf")?;
                    if val.lt(Ratio::ZERO) {
                        return Err("odd wo inequality violated".into());
                    }
                }
            }
        }

        let dh = ratio_checked_sub(*gh, ratio_checked_mul(cert.t_val, *fh).ok_or("ovf")?)
            .ok_or("ovf")?;
        let add_fr = |map: &mut BTreeMap<Vec<i64>, Ratio>, fr: Vec<i64>, v: Ratio| -> Result<(), String> {
            let cur = map.get(&fr).copied().unwrap_or(Ratio::ZERO);
            let nxt = ratio_checked_add(cur, v).ok_or("ovf")?;
            if nxt == Ratio::ZERO {
                map.remove(&fr);
            } else {
                map.insert(fr, nxt);
            }
            Ok(())
        };
        if wt == 0 {
            add_fr(&mut f_proj, kh.clone(), *fh)?;
            add_fr(&mut g_proj, kh.clone(), *gh)?;
            add_fr(&mut d_proj, kh, dh)?;
        } else {
            let nkh: Vec<i64> = kh.iter().map(|&v| -v).collect();
            add_fr(&mut f_proj, kh.clone(), *fh)?;
            add_fr(&mut f_proj, nkh.clone(), *fh)?;
            add_fr(&mut g_proj, kh.clone(), *gh)?;
            add_fr(&mut g_proj, nkh.clone(), *gh)?;
            add_fr(&mut d_proj, kh, dh)?;
            add_fr(&mut d_proj, nkh, dh)?;
        }
    }

    if !main_obj.lt(Ratio::ZERO) {
        return Err(format!("main_obj = {} >= 0", main_obj.to_f64()));
    }

    let exp_f = expand_sos_exact(d_ker, &cert.sos_f)?;
    if exp_f != f_proj {
        return Err("sos_f != f_proj".into());
    }
    let exp_g = expand_sos_exact(d_ker, &cert.sos_g)?;
    if exp_g != g_proj {
        return Err("sos_g != g_proj".into());
    }
    if cert.strips.len() != a {
        return Err("strips.len() != a".into());
    }
    for i in 0..a {
        let ki: Vec<i64> = (0..d_ker).map(|d| cert.ker[d][i]).collect();
        let (s_terms, p_terms) = &cert.strips[i];
        let mut comb = expand_sos_exact(d_ker, s_terms)?;
        let p_poly = expand_sos_exact(d_ker, p_terms)?;
        let cp_poly = mul_cos_sub_ycut_exact(&ki, cert.y_cut, &p_poly)?;
        for (fr, v) in cp_poly {
            let cur = comb.get(&fr).copied().unwrap_or(Ratio::ZERO);
            let nxt = ratio_checked_add(cur, v).ok_or("ovf")?;
            if nxt == Ratio::ZERO {
                comb.remove(&fr);
            } else {
                comb.insert(fr, nxt);
            }
        }
        if comb != d_proj {
            return Err(format!("strip {} polynomial mismatch", i));
        }
    }
    Ok(main_obj)
}

/// Encode `ThmKMOutCert` into the exact integer-stream format of `FastGenum.decodeSOSCert`.
#[allow(dead_code)]
pub fn encode_sos_cert_str(cert: &ThmKMOutCert) -> String {
    let d_ker = cert.ker.len();
    let a = if d_ker > 0 { cert.ker[0].len() } else { 0 };
    let mut toks: Vec<String> = Vec::new();
    toks.push(d_ker.to_string());
    toks.push(a.to_string());
    for row in &cert.ker {
        for &v in row {
            toks.push(v.to_string());
        }
    }
    for &p in &cert.k_pivots {
        toks.push(p.to_string());
    }
    for row in &cert.k_ainv {
        for &v in row {
            toks.push(v.to_string());
        }
    }
    toks.push(cert.k_det.to_string());
    for q in [cert.x_hi, cert.y_cut, cert.t_val] {
        toks.push(q.num.to_string());
        toks.push(q.den.to_string());
    }
    toks.push(cert.fg_tern.len().to_string());
    for (h, fh, gh) in &cert.fg_tern {
        for &x in h {
            toks.push(x.to_string());
        }
        toks.push(fh.num.to_string());
        toks.push(fh.den.to_string());
        toks.push(gh.num.to_string());
        toks.push(gh.den.to_string());
    }
    let emit_sos = |toks: &mut Vec<String>, sos: &[SosTerm]| {
        toks.push(sos.len().to_string());
        for term in sos {
            toks.push(term.weight.num.to_string());
            toks.push(term.weight.den.to_string());
            toks.push(term.pairs.len().to_string());
            for (m, c) in &term.pairs {
                for &x in m {
                    toks.push(x.to_string());
                }
                toks.push(c.to_string());
            }
        }
    };
    emit_sos(&mut toks, &cert.sos_f);
    emit_sos(&mut toks, &cert.sos_g);
    for (s_t, p_t) in &cert.strips {
        emit_sos(&mut toks, s_t);
        emit_sos(&mut toks, p_t);
    }
    toks.join(" ")
}

// ---------------------------------------------------------------------------
// Linear algebra helpers (pure Rust f64: LLL, Cholesky, Householder-QL eigh)
// ---------------------------------------------------------------------------

fn canon_sign_i64(v: &mut [i64]) {
    for &x in v.iter() {
        if x != 0 {
            if x < 0 {
                for y in v.iter_mut() {
                    *y = -*y;
                }
            }
            break;
        }
    }
}

fn lll_reduce(ker_raw: &[Vec<i128>]) -> Vec<Vec<i64>> {
    let d = ker_raw.len();
    let a = ker_raw[0].len();
    if d == 1 {
        let mut g = 0i128;
        for &x in &ker_raw[0] {
            g = if g == 0 { x.abs() } else { gcd_i128(g, x.abs()) };
        }
        let g = g.max(1);
        let mut v: Vec<i64> = ker_raw[0].iter().map(|&x| (x / g) as i64).collect();
        canon_sign_i64(&mut v);
        return vec![v];
    }
    if d == 2 {
        let mut v0: Vec<i64> = ker_raw[0].iter().map(|&x| x as i64).collect();
        let mut v1: Vec<i64> = ker_raw[1].iter().map(|&x| x as i64).collect();
        for _ in 0..200 {
            let n0: i128 = v0.iter().map(|&x| (x as i128) * (x as i128)).sum();
            let n1: i128 = v1.iter().map(|&x| (x as i128) * (x as i128)).sum();
            if n1 < n0 {
                std::mem::swap(&mut v0, &mut v1);
            }
            let d00: i128 = v0.iter().map(|&x| (x as i128) * (x as i128)).sum();
            let cur_n1: i128 = v1.iter().map(|&x| (x as i128) * (x as i128)).sum();
            if d00 == 0 {
                break;
            }
            let d01: i128 = v0
                .iter()
                .zip(v1.iter())
                .map(|(&x, &y)| (x as i128) * (y as i128))
                .sum();
            let q = ((d01 as f64) / (d00 as f64)).round() as i64;
            if q == 0 {
                break;
            }
            let cand: Vec<i64> = (0..a).map(|c| v1[c] - q * v0[c]).collect();
            let cand_n: i128 = cand.iter().map(|&x| (x as i128) * (x as i128)).sum();
            if cand_n >= cur_n1 {
                break;
            }
            v1 = cand;
        }
        canon_sign_i64(&mut v0);
        canon_sign_i64(&mut v1);
        return vec![v0, v1];
    }

    let mut b: Vec<Vec<i64>> = ker_raw
        .iter()
        .map(|row| row.iter().map(|&x| x as i64).collect())
        .collect();
    let gs = |mat: &[Vec<i64>]| -> (Vec<Vec<f64>>, Vec<Vec<f64>>) {
        let mut q = vec![vec![0.0f64; a]; d];
        let mut mu = vec![vec![0.0f64; d]; d];
        for i in 0..d {
            mu[i][i] = 1.0;
            let mut v: Vec<f64> = mat[i].iter().map(|&x| x as f64).collect();
            for j in 0..i {
                let dot_qj: f64 = q[j].iter().map(|x| x * x).sum();
                let dot_mj: f64 = mat[i]
                    .iter()
                    .zip(q[j].iter())
                    .map(|(&m, &qj)| (m as f64) * qj)
                    .sum();
                mu[i][j] = if dot_qj > 1e-18 { dot_mj / dot_qj } else { 0.0 };
                for c in 0..a {
                    v[c] -= mu[i][j] * q[j][c];
                }
            }
            q[i] = v;
        }
        (q, mu)
    };
    let mut k = 1usize;
    while k < d {
        let (mut q, mut mu) = gs(&b);
        for j in (0..k).rev() {
            if mu[k][j].abs() > 0.5 {
                let r_int = mu[k][j].round() as i64;
                for c in 0..a {
                    b[k][c] -= r_int * b[j][c];
                }
                let res = gs(&b);
                q = res.0;
                mu = res.1;
            }
        }
        let n_k: f64 = q[k].iter().map(|x| x * x).sum();
        let n_prev: f64 = q[k - 1].iter().map(|x| x * x).sum();
        if n_k >= (0.75 - mu[k][k - 1] * mu[k][k - 1]) * n_prev {
            k += 1;
        } else {
            b.swap(k, k - 1);
            k = (k - 1).max(1);
        }
    }
    for row in &mut b {
        canon_sign_i64(row);
    }
    b
}

fn find_full_rank_witness(k_mat: &[Vec<i64>]) -> Result<(Vec<usize>, Vec<Vec<i64>>, i64), String> {
    let d = k_mat.len();
    let a = k_mat[0].len();
    if d == 1 {
        for c in 0..a {
            let v = k_mat[0][c];
            if v != 0 {
                if v > 0 {
                    return Ok((vec![c], vec![vec![1]], v));
                } else {
                    return Ok((vec![c], vec![vec![-1]], -v));
                }
            }
        }
    } else if d == 2 {
        for c0 in 0..a {
            for c1 in (c0 + 1)..a {
                let s00 = k_mat[0][c0] as i128;
                let s01 = k_mat[0][c1] as i128;
                let s10 = k_mat[1][c0] as i128;
                let s11 = k_mat[1][c1] as i128;
                let det = s00 * s11 - s01 * s10;
                if det != 0 {
                    let sgn = if det < 0 { -1 } else { 1 };
                    let adj = vec![
                        vec![(sgn * s11) as i64, (sgn * (-s01)) as i64],
                        vec![(sgn * (-s10)) as i64, (sgn * s00) as i64],
                    ];
                    return Ok((vec![c0, c1], adj, (sgn * det) as i64));
                }
            }
        }
    } else if d == 3 {
        for c0 in 0..a {
            for c1 in (c0 + 1)..a {
                for c2 in (c1 + 1)..a {
                    let s = |r: usize, c: usize| k_mat[r][c] as i128;
                    let cols = [c0, c1, c2];
                    let m = |r: usize, j: usize| s(r, cols[j]);
                    let k00 = m(1, 1) * m(2, 2) - m(1, 2) * m(2, 1);
                    let k01 = -(m(1, 0) * m(2, 2) - m(1, 2) * m(2, 0));
                    let k02 = m(1, 0) * m(2, 1) - m(1, 1) * m(2, 0);
                    let k10 = -(m(0, 1) * m(2, 2) - m(0, 2) * m(2, 1));
                    let k11 = m(0, 0) * m(2, 2) - m(0, 2) * m(2, 0);
                    let k12 = -(m(0, 0) * m(2, 1) - m(0, 1) * m(2, 0));
                    let k20 = m(0, 1) * m(1, 2) - m(0, 2) * m(1, 1);
                    let k21 = -(m(0, 0) * m(1, 2) - m(0, 2) * m(1, 0));
                    let k22 = m(0, 0) * m(1, 1) - m(0, 1) * m(1, 0);
                    let det = m(0, 0) * k00 + m(0, 1) * k01 + m(0, 2) * k02;
                    if det != 0 {
                        let sgn = if det < 0 { -1 } else { 1 };
                        let adj = vec![
                            vec![(sgn * k00) as i64, (sgn * k10) as i64, (sgn * k20) as i64],
                            vec![(sgn * k01) as i64, (sgn * k11) as i64, (sgn * k21) as i64],
                            vec![(sgn * k02) as i64, (sgn * k12) as i64, (sgn * k22) as i64],
                        ];
                        return Ok((vec![c0, c1, c2], adj, (sgn * det) as i64));
                    }
                }
            }
        }
    }
    Err(format!("find_full_rank_witness failed for d_ker={}", d))
}

fn cholesky_lower(a: &[f64], n: usize) -> Option<Vec<f64>> {
    let mut l = vec![0.0f64; n * n];
    for i in 0..n {
        for j in 0..=i {
            let mut sum = a[i * n + j];
            let li = &l[i * n..i * n + j];
            let lj = &l[j * n..j * n + j];
            for k in 0..j {
                sum -= li[k] * lj[k];
            }
            if i == j {
                if sum <= 1e-14 || !sum.is_finite() {
                    return None;
                }
                l[i * n + j] = sum.sqrt();
            } else {
                l[i * n + j] = sum / l[j * n + j];
            }
        }
    }
    Some(l)
}

fn cholesky_solve(l: &[f64], n: usize, b: &[f64]) -> Vec<f64> {
    let mut y = vec![0.0f64; n];
    for i in 0..n {
        let mut s = b[i];
        let li = &l[i * n..i * n + i];
        for k in 0..i {
            s -= li[k] * y[k];
        }
        y[i] = s / l[i * n + i];
    }
    let mut x = vec![0.0f64; n];
    for i in (0..n).rev() {
        let mut s = y[i];
        for k in (i + 1)..n {
            s -= l[k * n + i] * x[k];
        }
        x[i] = s / l[i * n + i];
    }
    x
}

/// Symmetric eigendecomposition (`a = V diag(d) V^T`) using Householder tridiagonalization
/// (`tred2`) + implicit QL with Wilkinson shifts (`tql2`). Returns `(evals, evecs_col_major)`
/// where `evecs[i * n + k]` is the `i`-th component of eigenvector `k`.
fn eigh_symmetric(a_in: &[f64], n: usize) -> (Vec<f64>, Vec<f64>) {
    if n == 0 {
        return (Vec::new(), Vec::new());
    }
    if n == 1 {
        return (vec![a_in[0]], vec![1.0]);
    }
    let mut z = vec![0.0f64; n * n];
    for i in 0..n {
        for j in 0..n {
            z[i * n + j] = 0.5 * (a_in[i * n + j] + a_in[j * n + i]);
        }
    }
    let mut d = vec![0.0f64; n];
    let mut e = vec![0.0f64; n];

    // tred2: Householder reduction to tridiagonal form
    for i in (1..n).rev() {
        let l = i - 1;
        let mut h = 0.0f64;
        let mut scale = 0.0f64;
        if l > 0 {
            for k in 0..=l {
                scale += z[i * n + k].abs();
            }
            if scale == 0.0 {
                e[i] = z[i * n + l];
            } else {
                for k in 0..=l {
                    z[i * n + k] /= scale;
                    h += z[i * n + k] * z[i * n + k];
                }
                let f = z[i * n + l];
                let g = if f >= 0.0 { -h.sqrt() } else { h.sqrt() };
                e[i] = scale * g;
                h -= f * g;
                z[i * n + l] = f - g;
                let mut f_acc = 0.0f64;
                for j in 0..=l {
                    z[j * n + i] = z[i * n + j] / h;
                    let mut g_acc = 0.0f64;
                    for k in 0..=j {
                        g_acc += z[j * n + k] * z[i * n + k];
                    }
                    for k in (j + 1)..=l {
                        g_acc += z[k * n + j] * z[i * n + k];
                    }
                    e[j] = g_acc / h;
                    f_acc += e[j] * z[i * n + j];
                }
                let hh = f_acc / (h + h);
                for j in 0..=l {
                    let f_j = z[i * n + j];
                    let g_j = e[j] - hh * f_j;
                    e[j] = g_j;
                    for k in 0..=j {
                        z[j * n + k] -= f_j * e[k] + g_j * z[i * n + k];
                    }
                }
            }
        } else {
            e[i] = z[i * n + l];
        }
        d[i] = h;
    }
    d[0] = 0.0;
    e[0] = 0.0;
    for i in 0..n {
        if d[i] != 0.0 {
            for j in 0..i {
                let mut g = 0.0f64;
                for k in 0..i {
                    g += z[i * n + k] * z[k * n + j];
                }
                for k in 0..i {
                    z[k * n + j] -= g * z[k * n + i];
                }
            }
        }
        d[i] = z[i * n + i];
        z[i * n + i] = 1.0;
        for j in 0..i {
            z[j * n + i] = 0.0;
            z[i * n + j] = 0.0;
        }
    }

    // tql2: QL algorithm with implicit shifts
    for i in 1..n {
        e[i - 1] = e[i];
    }
    e[n - 1] = 0.0;

    for l in 0..n {
        let mut iter = 0usize;
        loop {
            let mut m = l;
            while m + 1 < n {
                let dd = d[m].abs() + d[m + 1].abs();
                if e[m].abs() <= 1e-15 * dd {
                    break;
                }
                m += 1;
            }
            if m == l {
                break;
            }
            iter += 1;
            if iter > 60 {
                break;
            }
            let mut g = (d[l + 1] - d[l]) / (2.0 * e[l]);
            let mut r = g.hypot(1.0);
            g = d[m] - d[l] + e[l] / (g + r.copysign(g));
            let mut s = 1.0f64;
            let mut c = 1.0f64;
            let mut p = 0.0f64;
            let mut broke = false;
            for i in (l..m).rev() {
                let f = s * e[i];
                let b = c * e[i];
                r = f.hypot(g);
                e[i + 1] = r;
                if r == 0.0 {
                    d[i + 1] -= p;
                    e[m] = 0.0;
                    broke = true;
                    break;
                }
                s = f / r;
                c = g / r;
                g = d[i + 1] - p;
                r = (d[i] - g) * s + 2.0 * c * b;
                p = s * r;
                d[i + 1] = g + p;
                g = c * r - b;
                for k in 0..n {
                    let f_k = z[k * n + i + 1];
                    z[k * n + i + 1] = s * z[k * n + i] + c * f_k;
                    z[k * n + i] = c * z[k * n + i] - s * f_k;
                }
            }
            if !broke {
                d[l] -= p;
                e[l] = g;
                e[m] = 0.0;
            }
        }
    }

    (d, z)
}

fn proj_psd(a: &[f64], n: usize, eps: f64) -> Vec<f64> {
    let (evals, z) = eigh_symmetric(a, n);
    let mut out = vec![0.0f64; n * n];
    for k in 0..n {
        let lam = evals[k].max(eps);
        if lam == 0.0 {
            continue;
        }
        for i in 0..n {
            let v_ik = z[i * n + k] * lam;
            for j in i..n {
                out[i * n + j] += v_ik * z[j * n + k];
            }
        }
    }
    for i in 0..n {
        for j in 0..i {
            out[i * n + j] = out[j * n + i];
        }
    }
    out
}

fn enum_canon_ternary(a: usize) -> Vec<Vec<i8>> {
    let mut out = Vec::new();
    fn rec(idx: usize, a: usize, cur: &mut Vec<i8>, first_nz: bool, out: &mut Vec<Vec<i8>>) {
        if idx == a {
            out.push(cur.clone());
            return;
        }
        cur.push(0);
        rec(idx + 1, a, cur, first_nz, out);
        cur.pop();
        cur.push(1);
        rec(idx + 1, a, cur, true, out);
        cur.pop();
        if first_nz {
            cur.push(-1);
            rec(idx + 1, a, cur, true, out);
            cur.pop();
        }
    }
    rec(0, a, &mut Vec::with_capacity(a), false, &mut out);
    out.sort();
    out
}

fn canon_freq(v: &[i64]) -> Vec<i64> {
    let neg: Vec<i64> = v.iter().map(|&x| -x).collect();
    if v <= neg.as_slice() {
        v.to_vec()
    } else {
        neg
    }
}

fn build_monomial_basis(
    k_mat: &[Vec<i64>],
    kh_used: &[Vec<i64>],
    d_ker: usize,
    extra_pad: usize,
) -> Vec<Vec<i64>> {
    let a = k_mat[0].len();
    let mut pts: BTreeSet<Vec<i64>> = BTreeSet::new();
    let mut add_vec = |v: &[i64]| {
        let p1: Vec<i64> = v.iter().map(|&x| x.div_euclid(2)).collect();
        let p2: Vec<i64> = v.iter().map(|&x| (x + 1).div_euclid(2)).collect();
        let n1: Vec<i64> = v.iter().map(|&x| (-x).div_euclid(2)).collect();
        let n2: Vec<i64> = v.iter().map(|&x| (-x + 1).div_euclid(2)).collect();
        pts.insert(p1);
        pts.insert(p2);
        pts.insert(n1);
        pts.insert(n2);
    };
    for v in kh_used {
        add_vec(v);
    }
    for c in 0..a {
        let col: Vec<i64> = (0..d_ker).map(|d| k_mat[d][c]).collect();
        add_vec(&col);
    }
    pts.insert(vec![0i64; d_ker]);
    for _ in 0..extra_pad {
        let prev: Vec<Vec<i64>> = pts.iter().cloned().collect();
        for p in prev {
            for ax in 0..d_ker {
                let mut q1 = p.clone();
                q1[ax] += 1;
                pts.insert(q1);
                let mut q2 = p.clone();
                q2[ax] -= 1;
                pts.insert(q2);
            }
        }
    }
    pts.into_iter().collect()
}

struct DrSolution {
    xf: Vec<f64>,
    xg: Vec<f64>,
    x_qf: Vec<f64>,
    x_qg: Vec<f64>,
    x_qs: Vec<Vec<f64>>,
    x_qp: Vec<Vec<f64>>,
    b_basis: Vec<Vec<i64>>,
    b_p: Vec<Vec<Vec<i64>>>,
}

#[allow(clippy::too_many_arguments)]
fn solve_dr_sdp(
    n: usize,
    a: usize,
    k_mat: &[Vec<i64>],
    y_cut: Ratio,
    t_val: Ratio,
    b_basis: &[Vec<i64>],
    wt_keep: &[usize],
    kh_keep: &[Vec<i64>],
    in_span_keep: &[bool],
    mult_keep: &[f64],
    eps_psd: f64,
    eps_lin: f64,
    max_iter: usize,
) -> Option<DrSolution> {
    let d_ker = k_mat.len();
    let m_out = n - a;
    let t_f = t_val.to_f64();
    let y_c = y_cut.to_f64();
    let max_e = if m_out % 2 == 0 { m_out } else { m_out.saturating_sub(1) };
    let max_o = if m_out % 2 == 1 { m_out } else { m_out.saturating_sub(1) };
    let m_cnt = wt_keep.len();
    let n_b = b_basis.len();
    let b_idx: HashMap<&Vec<i64>, usize> = b_basis.iter().enumerate().map(|(i, m)| (m, i)).collect();

    let mut b_p: Vec<Vec<Vec<i64>>> = Vec::with_capacity(a);
    for i in 0..a {
        let ki: Vec<i64> = (0..d_ker).map(|d| k_mat[d][i]).collect();
        let bp: Vec<Vec<i64>> = b_basis
            .iter()
            .filter(|m| {
                let sh: Vec<i64> = (0..d_ker).map(|d| m[d] + ki[d]).collect();
                b_idx.contains_key(&sh)
            })
            .cloned()
            .collect();
        if bp.is_empty() {
            return None;
        }
        b_p.push(bp);
    }

    let mut freq_set: BTreeSet<Vec<i64>> = BTreeSet::new();
    for p in 0..n_b {
        for q in 0..n_b {
            let diff: Vec<i64> = (0..d_ker).map(|d| b_basis[p][d] - b_basis[q][d]).collect();
            freq_set.insert(canon_freq(&diff));
        }
    }
    for kh in kh_keep {
        if !freq_set.contains(&canon_freq(kh)) {
            return None;
        }
    }
    let freqs: Vec<Vec<i64>> = freq_set.into_iter().collect();
    let n_f = freqs.len();
    let f_idx: HashMap<&Vec<i64>, usize> = freqs.iter().enumerate().map(|(i, f)| (f, i)).collect();
    let zero_fr = vec![0i64; d_ker];
    let z_idx = *f_idx.get(&zero_fr)?;

    let mut pair_cf_b = vec![0usize; n_b * n_b];
    let mut cnt_b = vec![0.0f64; n_f];
    for p in 0..n_b {
        for q in 0..n_b {
            let diff: Vec<i64> = (0..d_ker).map(|d| b_basis[p][d] - b_basis[q][d]).collect();
            let idx = f_idx[&canon_freq(&diff)];
            pair_cf_b[p * n_b + q] = idx;
            cnt_b[idx] += 1.0;
        }
    }
    let scale_b: Vec<f64> = (0..n_f).map(|i| if i == z_idx { 1.0 } else { 0.5 }).collect();
    let diag_b: Vec<f64> = (0..n_f)
        .map(|i| if i == z_idx { cnt_b[i] } else { 0.25 * cnt_b[i] })
        .collect();

    struct StripMeta {
        m_p: usize,
        pair_cf_p: Vec<usize>,
        diag_p: Vec<f64>,
        /// Sparse rows of `M_i`: `(col_idx, coeff)` per row `o_idx`
        m_rows: Vec<Vec<(usize, f64)>>,
        /// Sparse rows of `M_i^T`: `(row_idx, coeff)` per col `t_idx`
        mt_rows: Vec<Vec<(usize, f64)>>,
    }

    let mut p_info: Vec<StripMeta> = Vec::with_capacity(a);
    for i in 0..a {
        let bp = &b_p[i];
        let m_p = bp.len();
        let ki: Vec<i64> = (0..d_ker).map(|d| k_mat[d][i]).collect();
        let mut pair_cf_p = vec![0usize; m_p * m_p];
        let mut cnt_p = vec![0.0f64; n_f];
        for p in 0..m_p {
            for q in 0..m_p {
                let diff: Vec<i64> = (0..d_ker).map(|d| bp[p][d] - bp[q][d]).collect();
                let idx = f_idx[&canon_freq(&diff)];
                pair_cf_p[p * m_p + q] = idx;
                cnt_p[idx] += 1.0;
            }
        }
        let diag_p: Vec<f64> = (0..n_f)
            .map(|idx| if idx == z_idx { cnt_p[idx] } else { 0.25 * cnt_p[idx] })
            .collect();
        let mut m_rows = vec![Vec::new(); n_f];
        let mut mt_rows = vec![Vec::new(); n_f];
        for (o_idx, om) in freqs.iter().enumerate() {
            let mut row_map: BTreeMap<usize, f64> = BTreeMap::new();
            if diag_p[o_idx] > 0.0 {
                *row_map.entry(o_idx).or_insert(0.0) -= y_c;
            }
            for sgn in [-1i64, 1i64] {
                let sh: Vec<i64> = (0..d_ker).map(|d| om[d] + sgn * ki[d]).collect();
                let cfs = canon_freq(&sh);
                if let Some(&t_idx) = f_idx.get(&cfs) {
                    if diag_p[t_idx] > 0.0 {
                        *row_map.entry(t_idx).or_insert(0.0) += 0.5;
                    }
                }
            }
            for (t_idx, val) in row_map {
                if val.abs() > 1e-15 {
                    m_rows[o_idx].push((t_idx, val));
                    mt_rows[t_idx].push((o_idx, val));
                }
            }
        }
        p_info.push(StripMeta {
            m_p,
            pair_cf_p,
            diag_p,
            m_rows,
            mt_rows,
        });
    }

    // Sparse operator E: R^m_cnt -> R^n_f
    let mut e_col: Vec<(usize, f64)> = Vec::with_capacity(m_cnt);
    let mut eet = vec![0.0f64; n_f * n_f];
    for h_i in 0..m_cnt {
        let cf = canon_freq(&kh_keep[h_i]);
        let idx = f_idx[&cf];
        let w = if idx == z_idx {
            if wt_keep[h_i] == 0 { 1.0 } else { 2.0 }
        } else {
            1.0
        };
        e_col.push((idx, w));
        eet[idx * n_f + idx] += w * w;
    }

    // Assemble AAT of size (a + 2) * n_f
    let n_eq = (a + 2) * n_f;
    if n_eq > 1800 {
        return None;
    }
    let mut aat = vec![0.0f64; n_eq * n_eq];
    // (0, 0) and (1, 1)
    for r0 in 0..n_f {
        let v = eet[r0 * n_f + r0] + diag_b[r0];
        aat[r0 * n_eq + r0] = v;
        aat[(n_f + r0) * n_eq + (n_f + r0)] = v;
    }
    for i in 0..a {
        let s_i = (2 + i) * n_f;
        for r0 in 0..n_f {
            let e_val = eet[r0 * n_f + r0];
            aat[r0 * n_eq + (s_i + r0)] = -e_val;
            aat[(s_i + r0) * n_eq + r0] = -e_val;
            aat[(n_f + r0) * n_eq + (s_i + r0)] = e_val;
            aat[(s_i + r0) * n_eq + (n_f + r0)] = e_val;
            aat[(s_i + r0) * n_eq + (s_i + r0)] += 2.0 * e_val + diag_b[r0];
        }
        // Add M_i * diag(diag_p) * M_i^T to block (s_i, s_i)
        let sm = &p_info[i];
        for r1 in 0..n_f {
            if sm.m_rows[r1].is_empty() {
                continue;
            }
            for r2 in r1..n_f {
                if sm.m_rows[r2].is_empty() {
                    continue;
                }
                let mut dot = 0.0f64;
                for &(t1, v1) in &sm.m_rows[r1] {
                    for &(t2, v2) in &sm.m_rows[r2] {
                        if t1 == t2 {
                            dot += v1 * sm.diag_p[t1] * v2;
                        }
                    }
                }
                if dot != 0.0 {
                    aat[(s_i + r1) * n_eq + (s_i + r2)] += dot;
                    if r1 != r2 {
                        aat[(s_i + r2) * n_eq + (s_i + r1)] += dot;
                    }
                }
            }
        }
        for j in (i + 1)..a {
            let s_j = (2 + j) * n_f;
            for r0 in 0..n_f {
                let e_val = 2.0 * eet[r0 * n_f + r0];
                aat[(s_i + r0) * n_eq + (s_j + r0)] = e_val;
                aat[(s_j + r0) * n_eq + (s_i + r0)] = e_val;
            }
        }
    }

    let cho_l = cholesky_lower(&aat, n_eq)?;

    let apply_e = |v: &[f64]| -> Vec<f64> {
        let mut out = vec![0.0f64; n_f];
        for (h_i, &(idx, w)) in e_col.iter().enumerate() {
            out[idx] += w * v[h_i];
        }
        out
    };
    let l_b = |q: &[f64]| -> Vec<f64> {
        let mut out = vec![0.0f64; n_f];
        for (&idx, &val) in pair_cf_b.iter().zip(q.iter()) {
            out[idx] += val;
        }
        for i in 0..n_f {
            out[i] *= scale_b[i];
        }
        out
    };
    let l_b_add_adj = |q: &mut [f64], y: &[f64]| {
        for (slot, &idx) in q.iter_mut().zip(pair_cf_b.iter()) {
            *slot += y[idx] * scale_b[idx];
        }
    };
    let l_p = |i: usize, q: &[f64]| -> Vec<f64> {
        let mut out = vec![0.0f64; n_f];
        for (&idx, &val) in p_info[i].pair_cf_p.iter().zip(q.iter()) {
            out[idx] += val;
        }
        for k in 0..n_f {
            out[k] *= scale_b[k];
        }
        out
    };
    let l_p_add_adj = |i: usize, q: &mut [f64], y: &[f64]| {
        for (slot, &idx) in q.iter_mut().zip(p_info[i].pair_cf_p.iter()) {
            *slot += y[idx] * scale_b[idx];
        }
    };

    // Rescaled linear cone constraints on (f, g_tilde)
    let mut c_f = vec![0.0f64; m_cnt];
    let mut c_g = vec![0.0f64; m_cnt];
    let mut c_norm2 = 0.0f64;
    for i in 0..m_cnt {
        if in_span_keep[i] {
            c_f[i] = mult_keep[i] * ((m_out as f64) / t_f - 1.0);
            c_g[i] = mult_keep[i];
            c_norm2 += c_f[i] * c_f[i] + c_g[i] * c_g[i];
        }
    }
    if c_norm2 < 1e-14 {
        return None;
    }

    let mut h_cons: Vec<Vec<(f64, f64)>> = Vec::with_capacity(m_cnt);
    for i in 0..m_cnt {
        let mut cons = Vec::new();
        if wt_keep[i] % 2 == 0 {
            let w_min = if wt_keep[i] == 0 || in_span_keep[i] { 2 } else { 0 };
            let mut wos = vec![w_min];
            if max_e != w_min {
                wos.push(max_e);
            }
            for wo in wos {
                if wo <= m_out {
                    cons.push((((m_out as f64) - 2.0 * (wo as f64)) / t_f - 1.0, 1.0));
                }
            }
        } else if m_out >= 1 {
            let mut wos = vec![1usize];
            if max_o != 1 {
                wos.push(max_o);
            }
            for wo in wos {
                if wo <= m_out {
                    cons.push((1.0 - ((m_out as f64) - 2.0 * (wo as f64)) / t_f, -1.0));
                }
            }
        }
        h_cons.push(cons);
    }

    let proj_fg_cone = |f_in: &[f64], g_in: &[f64]| -> (Vec<f64>, Vec<f64>) {
        let mut f = f_in.to_vec();
        let mut g = g_in.to_vec();
        let mut pf = vec![0.0f64; m_cnt];
        let mut pg = vec![0.0f64; m_cnt];
        let mut qf = vec![0.0f64; m_cnt];
        let mut qg = vec![0.0f64; m_cnt];
        for _ in 0..10 {
            let mut tf: Vec<f64> = f.iter().zip(pf.iter()).map(|(a, b)| a + b).collect();
            let mut tg: Vec<f64> = g.iter().zip(pg.iter()).map(|(a, b)| a + b).collect();
            for i in 0..m_cnt {
                let cons = &h_cons[i];
                if cons.is_empty() {
                    continue;
                }
                let (mut x0, mut y0) = (tf[i], tg[i]);
                if cons.len() == 1 {
                    let (a1, b1) = cons[0];
                    let v1 = a1 * x0 + b1 * y0 + eps_lin;
                    if v1 > 0.0 {
                        let d1 = a1 * a1 + b1 * b1;
                        x0 -= (v1 / d1) * a1;
                        y0 -= (v1 / d1) * b1;
                    }
                } else {
                    let (a1, b1) = cons[0];
                    let (a2, b2) = cons[1];
                    let v1 = a1 * x0 + b1 * y0 + eps_lin;
                    let v2 = a2 * x0 + b2 * y0 + eps_lin;
                    if v1 > 0.0 || v2 > 0.0 {
                        let d1 = a1 * a1 + b1 * b1;
                        let d2 = a2 * a2 + b2 * b2;
                        let mut best: Option<(f64, f64, f64)> = None;
                        let x1 = x0 - (v1 / d1) * a1;
                        let y1 = y0 - (v1 / d1) * b1;
                        if a2 * x1 + b2 * y1 <= -eps_lin + 1e-12 {
                            best = Some(((x1 - x0).powi(2) + (y1 - y0).powi(2), x1, y1));
                        }
                        let x2 = x0 - (v2 / d2) * a2;
                        let y2 = y0 - (v2 / d2) * b2;
                        if a1 * x2 + b1 * y2 <= -eps_lin + 1e-12 {
                            let dist2 = (x2 - x0).powi(2) + (y2 - y0).powi(2);
                            if best.map_or(true, |b| dist2 < b.0) {
                                best = Some((dist2, x2, y2));
                            }
                        }
                        let det = a1 * b2 - a2 * b1;
                        if det.abs() > 1e-12 {
                            let xi = (-eps_lin * b2 + eps_lin * b1) / det;
                            let yi = (a1 * (-eps_lin) - a2 * (-eps_lin)) / det;
                            let disti = (xi - x0).powi(2) + (yi - y0).powi(2);
                            if best.map_or(true, |b| disti < b.0) {
                                best = Some((disti, xi, yi));
                            }
                        }
                        if let Some((_, bx, by)) = best {
                            x0 = bx;
                            y0 = by;
                        }
                    }
                }
                tf[i] = x0;
                tg[i] = y0;
            }
            for i in 0..m_cnt {
                pf[i] = f[i] + pf[i] - tf[i];
                pg[i] = g[i] + pg[i] - tg[i];
            }
            f = tf;
            g = tg;

            let mut tf2: Vec<f64> = f.iter().zip(qf.iter()).map(|(a, b)| a + b).collect();
            let mut tg2: Vec<f64> = g.iter().zip(qg.iter()).map(|(a, b)| a + b).collect();
            let val: f64 = c_f
                .iter()
                .zip(tf2.iter())
                .map(|(a, b)| a * b)
                .sum::<f64>()
                + c_g
                    .iter()
                    .zip(tg2.iter())
                    .map(|(a, b)| a * b)
                    .sum::<f64>();
            if val > -1.0 {
                let step = (val + 1.0) / c_norm2;
                for i in 0..m_cnt {
                    tf2[i] -= step * c_f[i];
                    tg2[i] -= step * c_g[i];
                }
            }
            for i in 0..m_cnt {
                qf[i] = f[i] + qf[i] - tf2[i];
                qg[i] = g[i] + qg[i] - tg2[i];
            }
            f = tf2;
            g = tg2;
        }
        (f, g)
    };

    let proj_affine = |f: &[f64],
                       g: &[f64],
                       qf: &[f64],
                       qg: &[f64],
                       qs: &[Vec<f64>],
                       qp: &[Vec<f64>]|
     -> (Vec<f64>, Vec<f64>, Vec<f64>, Vec<f64>, Vec<Vec<f64>>, Vec<Vec<f64>>) {
        let ef = apply_e(f);
        let eg = apply_e(g);
        let lqf = l_b(qf);
        let lqg = l_b(qg);
        let mut r_vec = vec![0.0f64; n_eq];
        for k in 0..n_f {
            r_vec[k] = ef[k] - lqf[k];
            r_vec[n_f + k] = eg[k] - lqg[k];
        }
        for i in 0..a {
            let lqs = l_b(&qs[i]);
            let lqp = l_p(i, &qp[i]);
            let sm = &p_info[i];
            let base = (2 + i) * n_f;
            for k in 0..n_f {
                let mut ml = 0.0f64;
                for &(t_idx, val) in &sm.m_rows[k] {
                    ml += val * lqp[t_idx];
                }
                r_vec[base + k] = (eg[k] - ef[k]) - lqs[k] - ml;
            }
        }
        let lam = cholesky_solve(&cho_l, n_eq, &r_vec);
        let lam_f = &lam[0..n_f];
        let lam_g = &lam[n_f..2 * n_f];
        let mut lam_d_sum = vec![0.0f64; n_f];
        let mut qs_out = Vec::with_capacity(a);
        let mut qp_out = Vec::with_capacity(a);
        for i in 0..a {
            let lam_di = &lam[(2 + i) * n_f..(3 + i) * n_f];
            for k in 0..n_f {
                lam_d_sum[k] += lam_di[k];
            }
            let mut qsi = qs[i].clone();
            l_b_add_adj(&mut qsi, lam_di);
            qs_out.push(qsi);

            let sm = &p_info[i];
            let mut mt_lam = vec![0.0f64; n_f];
            for t_idx in 0..n_f {
                let mut s = 0.0f64;
                for &(o_idx, val) in &sm.mt_rows[t_idx] {
                    s += val * lam_di[o_idx];
                }
                mt_lam[t_idx] = s;
            }
            let mut qpi = qp[i].clone();
            l_p_add_adj(i, &mut qpi, &mt_lam);
            qp_out.push(qpi);
        }
        let mut f_out = f.to_vec();
        let mut g_out = g.to_vec();
        for (h_i, &(idx, w)) in e_col.iter().enumerate() {
            f_out[h_i] -= w * (lam_f[idx] - lam_d_sum[idx]);
            g_out[h_i] -= w * (lam_g[idx] + lam_d_sum[idx]);
        }
        let mut qf_out = qf.to_vec();
        l_b_add_adj(&mut qf_out, lam_f);
        let mut qg_out = qg.to_vec();
        l_b_add_adj(&mut qg_out, lam_g);
        (f_out, g_out, qf_out, qg_out, qs_out, qp_out)
    };

    let mut z_f = vec![0.0f64; m_cnt];
    let mut z_g = vec![0.0f64; m_cnt];
    let mut eye_b = vec![0.0f64; n_b * n_b];
    for i in 0..n_b {
        eye_b[i * n_b + i] = eps_psd * 10.0;
    }
    let mut z_qf = eye_b.clone();
    let mut z_qg = eye_b.clone();
    let mut z_qs: Vec<Vec<f64>> = (0..a).map(|_| eye_b.clone()).collect();
    let mut z_qp: Vec<Vec<f64>> = (0..a)
        .map(|i| vec![0.0f64; p_info[i].m_p * p_info[i].m_p])
        .collect();

    let alpha = 1.4f64;
    let mut last_x: Option<(Vec<f64>, Vec<f64>, Vec<f64>, Vec<f64>, Vec<Vec<f64>>, Vec<Vec<f64>>)> = None;

    for it in 1..=max_iter {
        let (xf, xg) = proj_fg_cone(&z_f, &z_g);
        let x_qf = proj_psd(&z_qf, n_b, eps_psd);
        let x_qg = proj_psd(&z_qg, n_b, eps_psd);
        let x_qs: Vec<Vec<f64>> = (0..a).map(|i| proj_psd(&z_qs[i], n_b, eps_psd)).collect();
        let x_qp: Vec<Vec<f64>> = (0..a)
            .map(|i| proj_psd(&z_qp[i], p_info[i].m_p, 0.0))
            .collect();

        if it % 25 == 0 || it == max_iter {
            let ef = apply_e(&xf);
            let eg = apply_e(&xg);
            let lqf = l_b(&x_qf);
            let lqg = l_b(&x_qg);
            let mut max_res = 0.0f64;
            for k in 0..n_f {
                max_res = max_res.max((ef[k] - lqf[k]).abs());
                max_res = max_res.max((eg[k] - lqg[k]).abs());
            }
            for i in 0..a {
                let lqs = l_b(&x_qs[i]);
                let lqp = l_p(i, &x_qp[i]);
                let sm = &p_info[i];
                for k in 0..n_f {
                    let mut ml = 0.0f64;
                    for &(t_idx, val) in &sm.m_rows[k] {
                        ml += val * lqp[t_idx];
                    }
                    max_res = max_res.max(((eg[k] - ef[k]) - lqs[k] - ml).abs());
                }
            }
            let thresh = if it == max_iter { eps_psd * 0.5 } else { eps_psd * 0.2 };
            if max_res < thresh {
                return Some(DrSolution {
                    xf,
                    xg: xg.iter().map(|&v| v * t_f).collect(),
                    x_qf,
                    x_qg: x_qg.iter().map(|&v| v * t_f).collect(),
                    x_qs: x_qs
                        .iter()
                        .map(|q| q.iter().map(|&v| v * t_f).collect())
                        .collect(),
                    x_qp: x_qp
                        .iter()
                        .map(|q| q.iter().map(|&v| v * t_f).collect())
                        .collect(),
                    b_basis: b_basis.to_vec(),
                    b_p,
                });
            }
            // Fast infeasibility exit only when residual is clearly stalled at a large value.
            if (it == 500 && max_res > 0.5) || (it == 1200 && max_res > 0.25) {
                return None;
            }
        }

        let r_f: Vec<f64> = xf.iter().zip(z_f.iter()).map(|(x, z)| 2.0 * x - z).collect();
        let r_g: Vec<f64> = xg.iter().zip(z_g.iter()).map(|(x, z)| 2.0 * x - z).collect();
        let r_qf: Vec<f64> = x_qf.iter().zip(z_qf.iter()).map(|(x, z)| 2.0 * x - z).collect();
        let r_qg: Vec<f64> = x_qg.iter().zip(z_qg.iter()).map(|(x, z)| 2.0 * x - z).collect();
        let r_qs: Vec<Vec<f64>> = (0..a)
            .map(|i| x_qs[i].iter().zip(z_qs[i].iter()).map(|(x, z)| 2.0 * x - z).collect())
            .collect();
        let r_qp: Vec<Vec<f64>> = (0..a)
            .map(|i| x_qp[i].iter().zip(z_qp[i].iter()).map(|(x, z)| 2.0 * x - z).collect())
            .collect();

        let (yf, yg, y_qf, y_qg, y_qs, y_qp) = proj_affine(&r_f, &r_g, &r_qf, &r_qg, &r_qs, &r_qp);
        for i in 0..m_cnt {
            z_f[i] += alpha * (yf[i] - xf[i]);
            z_g[i] += alpha * (yg[i] - xg[i]);
        }
        for i in 0..n_b * n_b {
            z_qf[i] += alpha * (y_qf[i] - x_qf[i]);
            z_qg[i] += alpha * (y_qg[i] - x_qg[i]);
        }
        for i in 0..a {
            for k in 0..n_b * n_b {
                z_qs[i][k] += alpha * (y_qs[i][k] - x_qs[i][k]);
            }
            for k in 0..z_qp[i].len() {
                z_qp[i][k] += alpha * (y_qp[i][k] - x_qp[i][k]);
            }
        }
        last_x = Some((xf, xg, x_qf, x_qg, x_qs, x_qp));
    }
    let _ = last_x;
    None
}

fn quantize_psd_to_sos(
    q: &[f64],
    b: &[Vec<i64>],
    s_int: i128,
    d_w: i128,
    drop_tol: f64,
    shrink: f64,
) -> Vec<SosTerm> {
    let m = b.len();
    let s2 = s_int * s_int;
    let mut q_use = q.to_vec();
    if shrink > 0.0 {
        for i in 0..m {
            q_use[i * m + i] -= shrink;
        }
    }
    if let Some(l) = cholesky_lower(&q_use, m) {
        let mut sos = Vec::new();
        for k in 0..m {
            let mut mx = 0.0f64;
            for j in k..m {
                mx = mx.max(l[j * m + k].abs());
            }
            if mx * mx <= drop_tol {
                continue;
            }
            let mut pairs = Vec::new();
            for j in k..m {
                let c_int = ((l[j * m + k] / mx) * (s_int as f64)).round() as i64;
                if c_int != 0 {
                    pairs.push((b[j].clone(), c_int));
                }
            }
            if pairs.is_empty() {
                continue;
            }
            let w_num = (mx * mx * (d_w as f64)).round() as i128;
            if w_num <= 0 {
                continue;
            }
            if let Some(w) = ratio_checked_new(w_num, d_w * s2) {
                sos.push(SosTerm { weight: w, pairs });
            }
        }
        return sos;
    }

    let (evals, z) = eigh_symmetric(q, m);
    let mut sos = Vec::new();
    for k in 0..m {
        let lam = evals[k] - shrink;
        if lam <= drop_tol {
            continue;
        }
        let mut mx = 0.0f64;
        for j in 0..m {
            mx = mx.max(z[j * m + k].abs());
        }
        if mx < 1e-12 {
            continue;
        }
        let mut pairs = Vec::new();
        for j in 0..m {
            let c_int = ((z[j * m + k] / mx) * (s_int as f64)).round() as i64;
            if c_int != 0 {
                pairs.push((b[j].clone(), c_int));
            }
        }
        if pairs.is_empty() {
            continue;
        }
        let w_num = (lam * mx * mx * (d_w as f64)).round() as i128;
        if w_num <= 0 {
            continue;
        }
        if let Some(w) = ratio_checked_new(w_num, d_w * s2) {
            sos.push(SosTerm { weight: w, pairs });
        }
    }
    sos
}

fn fixup_exact_sos(
    target_poly: &BTreeMap<Vec<i64>, Ratio>,
    q_approx: &[f64],
    b: &[Vec<i64>],
    d_ker: usize,
    s_int: i128,
    d_w: i128,
) -> Option<Vec<SosTerm>> {
    let m = b.len();
    let (evals, _) = eigh_symmetric(q_approx, m);
    let lam_min = evals.iter().copied().fold(f64::INFINITY, f64::min);
    let zero_fr = vec![0i64; d_ker];

    for &(shrink_fac, dtol) in &[(0.92, 1e-6), (0.85, 1e-8), (1.0, 1e-8), (0.50, 1e-10)] {
        let shrink = (shrink_fac * lam_min).max(0.0);
        let mut sos = quantize_psd_to_sos(q_approx, b, s_int, d_w, dtol, shrink);
        let Ok(cur) = expand_sos_exact(d_ker, &sos) else { continue };
        let mut delta: BTreeMap<Vec<i64>, Ratio> = BTreeMap::new();
        let mut all_fr: BTreeSet<&Vec<i64>> = BTreeSet::new();
        for k in target_poly.keys() {
            all_fr.insert(k);
        }
        for k in cur.keys() {
            all_fr.insert(k);
        }
        let mut ovf = false;
        for fr in all_fr {
            let tv = target_poly.get(fr).copied().unwrap_or(Ratio::ZERO);
            let cv = cur.get(fr).copied().unwrap_or(Ratio::ZERO);
            if let Some(dv) = ratio_checked_sub(tv, cv) {
                if dv != Ratio::ZERO {
                    delta.insert(fr.clone(), dv);
                }
            } else {
                ovf = true;
                break;
            }
        }
        if ovf {
            continue;
        }
        let need: Vec<Vec<i64>> = delta
            .keys()
            .filter(|fr| {
                if **fr == zero_fr {
                    return false;
                }
                let nfr: Vec<i64> = fr.iter().map(|&x| -x).collect();
                *fr > &nfr
            })
            .cloned()
            .collect();
        let mut d0 = delta.get(&zero_fr).copied().unwrap_or(Ratio::ZERO);
        let mut l1_need = Ratio::ZERO;
        let mut ok_sum = true;
        for fr in &need {
            let dv2 = ratio_checked_mul(Ratio::from_i128(2), ratio_abs(delta[fr]));
            if let Some(v) = dv2.and_then(|x| ratio_checked_add(l1_need, x)) {
                l1_need = v;
            } else {
                ok_sum = false;
                break;
            }
        }
        if !ok_sum || d0.lt(l1_need) {
            continue;
        }
        let need_set: BTreeSet<&Vec<i64>> = need.iter().collect();
        let mut rep_pair: HashMap<Vec<i64>, (Vec<i64>, Vec<i64>)> = HashMap::new();
        if !need.is_empty() {
            'outer: for p in 0..m {
                for q in 0..m {
                    let diff: Vec<i64> = (0..d_ker).map(|d| b[p][d] - b[q][d]).collect();
                    if need_set.contains(&diff) && !rep_pair.contains_key(&diff) {
                        rep_pair.insert(diff, (b[p].clone(), b[q].clone()));
                        if rep_pair.len() == need.len() {
                            break 'outer;
                        }
                    }
                }
            }
        }
        let mut ok = true;
        for fr in &need {
            let dv = delta[fr];
            let nfr: Vec<i64> = fr.iter().map(|&x| -x).collect();
            if delta.get(&nfr).copied().unwrap_or(Ratio::ZERO) != dv {
                ok = false;
                break;
            }
            let Some((m1, m2)) = rep_pair.get(fr) else {
                ok = false;
                break;
            };
            if ratio_gt(dv, Ratio::ZERO) {
                sos.push(SosTerm {
                    weight: dv,
                    pairs: vec![(m1.clone(), 1), (m2.clone(), 1)],
                });
                let Some(sub) = ratio_checked_mul(Ratio::from_i128(2), dv)
                    .and_then(|x| ratio_checked_sub(d0, x))
                else {
                    ok = false;
                    break;
                };
                d0 = sub;
            } else {
                let adv = ratio_neg(dv);
                sos.push(SosTerm {
                    weight: adv,
                    pairs: vec![(m1.clone(), 1), (m2.clone(), -1)],
                });
                let Some(sub) = ratio_checked_mul(Ratio::from_i128(2), adv)
                    .and_then(|x| ratio_checked_sub(d0, x))
                else {
                    ok = false;
                    break;
                };
                d0 = sub;
            }
        }
        if !ok || d0.lt(Ratio::ZERO) {
            continue;
        }
        if ratio_gt(d0, Ratio::ZERO) {
            sos.push(SosTerm {
                weight: d0,
                pairs: vec![(zero_fr.clone(), 1)],
            });
        }
        return Some(sos);
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn round_and_build_cert(
    n: usize,
    r: usize,
    a: usize,
    k_mat: &[Vec<i64>],
    x_hi: Ratio,
    y_cut: Ratio,
    t_val: Ratio,
    sol: &DrSolution,
    h_keep: &[Vec<i8>],
    wt_keep: &[usize],
    kh_keep: &[Vec<i64>],
    in_span_keep: &[bool],
    d_fg: i128,
    s_int: i128,
    d_w: i128,
) -> Option<(ThmKMOutCert, Ratio)> {
    let d_ker = k_mat.len();
    let m_out = n - a;
    let max_e = if m_out % 2 == 0 { m_out } else { m_out.saturating_sub(1) };
    let max_o = if m_out % 2 == 1 { m_out } else { m_out.saturating_sub(1) };
    let m_out_sub_t = ratio_checked_sub(Ratio::from_i128(m_out as i128), t_val)?;

    let mut fg_tern: Vec<(Vec<i8>, Ratio, Ratio)> = Vec::new();
    let mut main_obj = Ratio::ZERO;
    let mut f_poly: BTreeMap<Vec<i64>, Ratio> = BTreeMap::new();
    let mut g_poly: BTreeMap<Vec<i64>, Ratio> = BTreeMap::new();
    let mut d_poly: BTreeMap<Vec<i64>, Ratio> = BTreeMap::new();

    for i in 0..h_keep.len() {
        let wt = wt_keep[i];
        let kh = &kh_keep[i];
        let in_sp = in_span_keep[i];
        let fh = ratio_checked_new((sol.xf[i] * (d_fg as f64)).round() as i128, d_fg)?;
        let gh_raw = ratio_checked_new((sol.xg[i] * (d_fg as f64)).round() as i128, d_fg)?;
        let gh = if wt % 2 == 0 {
            let w_min = if wt == 0 || in_sp { 2 } else { 0 };
            let mut ub: Option<Ratio> = None;
            for wo in [w_min, max_e] {
                if wo <= m_out {
                    let c = ratio_checked_sub(m_out_sub_t, Ratio::from_i128((2 * wo) as i128))?;
                    let cand = ratio_neg(ratio_checked_mul(c, fh)?);
                    ub = Some(match ub {
                        None => cand,
                        Some(prev) => if cand.lt(prev) { cand } else { prev },
                    });
                }
            }
            if let Some(u) = ub {
                if ratio_gt(gh_raw, u) {
                    ratio_checked_new(floor_ratio_mul_int(u, d_fg)?, d_fg)?
                } else {
                    gh_raw
                }
            } else {
                gh_raw
            }
        } else if m_out >= 1 {
            let mut lb: Option<Ratio> = None;
            for wo in [1usize, max_o] {
                if wo <= m_out {
                    let c = ratio_checked_sub(m_out_sub_t, Ratio::from_i128((2 * wo) as i128))?;
                    let cand = ratio_neg(ratio_checked_mul(c, fh)?);
                    lb = Some(match lb {
                        None => cand,
                        Some(prev) => if prev.lt(cand) { cand } else { prev },
                    });
                }
            }
            if let Some(l) = lb {
                if gh_raw.lt(l) {
                    ratio_checked_new(ceil_ratio_mul_int(l, d_fg)?, d_fg)?
                } else {
                    gh_raw
                }
            } else {
                gh_raw
            }
        } else {
            gh_raw
        };

        if fh == Ratio::ZERO && gh == Ratio::ZERO {
            continue;
        }
        fg_tern.push((h_keep[i].clone(), fh, gh));
        let mult = if wt == 0 { Ratio::ONE } else { Ratio::from_i128(2) };
        if in_sp {
            let term = ratio_checked_add(gh, ratio_checked_mul(m_out_sub_t, fh)?)?;
            main_obj = ratio_checked_add(main_obj, ratio_checked_mul(mult, term)?)?;
        }
        let dh = ratio_checked_sub(gh, ratio_checked_mul(t_val, fh)?)?;
        let add_fr = |map: &mut BTreeMap<Vec<i64>, Ratio>, fr: Vec<i64>, v: Ratio| -> Option<()> {
            let cur = map.get(&fr).copied().unwrap_or(Ratio::ZERO);
            let nxt = ratio_checked_add(cur, v)?;
            if nxt == Ratio::ZERO {
                map.remove(&fr);
            } else {
                map.insert(fr, nxt);
            }
            Some(())
        };
        if wt == 0 {
            add_fr(&mut f_poly, kh.clone(), fh)?;
            add_fr(&mut g_poly, kh.clone(), gh)?;
            add_fr(&mut d_poly, kh.clone(), dh)?;
        } else {
            let nkh: Vec<i64> = kh.iter().map(|&v| -v).collect();
            add_fr(&mut f_poly, kh.clone(), fh)?;
            add_fr(&mut f_poly, nkh.clone(), fh)?;
            add_fr(&mut g_poly, kh.clone(), gh)?;
            add_fr(&mut g_poly, nkh.clone(), gh)?;
            add_fr(&mut d_poly, kh.clone(), dh)?;
            add_fr(&mut d_poly, nkh, dh)?;
        }
    }

    if !main_obj.lt(Ratio::ZERO) {
        return None;
    }
    fg_tern.sort_by(|x, y| x.0.cmp(&y.0));

    let sos_f = fixup_exact_sos(&f_poly, &sol.x_qf, &sol.b_basis, d_ker, s_int, d_w)?;
    let sos_g = fixup_exact_sos(&g_poly, &sol.x_qg, &sol.b_basis, d_ker, s_int, d_w)?;

    let mut strips = Vec::with_capacity(a);
    for i in 0..a {
        let ki: Vec<i64> = (0..d_ker).map(|d| k_mat[d][i]).collect();
        let p_terms = quantize_psd_to_sos(&sol.x_qp[i], &sol.b_p[i], s_int, d_w, 1e-7, 0.0);
        let p_poly = expand_sos_exact(d_ker, &p_terms).ok()?;
        let cp_poly = mul_cos_sub_ycut_exact(&ki, y_cut, &p_poly).ok()?;
        let mut s_target: BTreeMap<Vec<i64>, Ratio> = BTreeMap::new();
        let mut all_fr: BTreeSet<&Vec<i64>> = BTreeSet::new();
        for k in d_poly.keys() {
            all_fr.insert(k);
        }
        for k in cp_poly.keys() {
            all_fr.insert(k);
        }
        for fr in all_fr {
            let dv = d_poly.get(fr).copied().unwrap_or(Ratio::ZERO);
            let cv = cp_poly.get(fr).copied().unwrap_or(Ratio::ZERO);
            let val = ratio_checked_sub(dv, cv)?;
            if val != Ratio::ZERO {
                s_target.insert(fr.clone(), val);
            }
        }
        let s_terms = fixup_exact_sos(&s_target, &sol.x_qs[i], &sol.b_basis, d_ker, s_int, d_w)?;
        strips.push((s_terms, p_terms));
    }

    let (k_pivots, k_ainv, k_det) = find_full_rank_witness(k_mat).ok()?;
    let cert = ThmKMOutCert {
        ker: k_mat.to_vec(),
        k_pivots,
        k_ainv,
        k_det,
        x_hi,
        y_cut,
        t_val,
        fg_tern,
        sos_f,
        sos_g,
        strips,
    };
    let verified_obj = verify_thm_k_mout_cert(n, r, a, &cert).ok()?;
    Some((cert, verified_obj))
}

/// Find a sound, exact-rational-verified `ThmKMOutCert` for `(n, r, a)` with `mOut = n - a >= 0`.
pub fn find_thmk_mout_cert(
    n: usize,
    r: usize,
    a: usize,
    ker_raw: &[Vec<i128>],
) -> Result<(ThmKMOutCert, Ratio), String> {
    if n < 2 || r >= a || a > n {
        return Err("invalid (n, r, a)".into());
    }
    let d_ker = a - r;
    if d_ker == 0 || d_ker > 3 || ker_raw.len() != d_ker {
        return Err(format!("unsupported d_ker={}", d_ker));
    }

    let k_mat = lll_reduce(ker_raw);
    let (x_hi, y_cut, t_val) = exact_params_mout(n);
    let h_all = enum_canon_ternary(a);

    // Deduplicate by (canon_freq(K h), wt % 2, wt == 0)
    let mut seen: HashMap<(Vec<i64>, usize, bool), usize> = HashMap::new();
    let mut dedup_h: Vec<Vec<i8>> = Vec::new();
    let mut dedup_wt: Vec<usize> = Vec::new();
    let mut dedup_kh: Vec<Vec<i64>> = Vec::new();
    let mut dedup_in_span: Vec<bool> = Vec::new();
    let mut dedup_mult: Vec<f64> = Vec::new();
    for h in h_all {
        let wt: usize = h.iter().map(|&x| x.unsigned_abs() as usize).sum();
        let kh: Vec<i64> = (0..d_ker)
            .map(|d| (0..a).map(|c| k_mat[d][c] * (h[c] as i64)).sum())
            .collect();
        let cf = canon_freq(&kh);
        let key = (cf, wt % 2, wt == 0);
        if !seen.contains_key(&key) {
            seen.insert(key, dedup_h.len());
            let in_sp = kh.iter().all(|&v| v == 0);
            dedup_h.push(h);
            dedup_wt.push(wt);
            dedup_kh.push(kh);
            dedup_in_span.push(in_sp);
            dedup_mult.push(if wt == 0 { 1.0 } else { 2.0 });
        }
    }

    // Build candidate subsets: for d_ker <= 2 use full dedup when |B| <= 120 (else L_inf boxes);
    // for d_ker == 3 use up to 2 compact L_inf boxes (|B| <= 70).
    let full_b = build_monomial_basis(&k_mat, &dedup_kh, d_ker, 0);
    let mut cand_indices: Vec<Vec<usize>> = Vec::new();
    if d_ker <= 2 && full_b.len() <= 120 {
        cand_indices.push((0..dedup_h.len()).collect());
    } else {
        let max_b = if d_ker <= 2 { 110 } else { 70 };
        let max_cands = if d_ker <= 2 { 4 } else { 2 };
        let max_r = dedup_kh
            .iter()
            .flat_map(|v| v.iter().map(|x| x.abs()))
            .max()
            .unwrap_or(0);
        let mut seen_lens = BTreeSet::new();
        for rad in 2..=max_r {
            let sub: Vec<usize> = (0..dedup_h.len())
                .filter(|&i| {
                    dedup_in_span[i] || dedup_kh[i].iter().all(|&x| x.abs() <= rad)
                })
                .collect();
            if seen_lens.insert(sub.len()) {
                let kh_sub: Vec<Vec<i64>> = sub.iter().map(|&i| dedup_kh[i].clone()).collect();
                let b_sub = build_monomial_basis(&k_mat, &kh_sub, d_ker, 0);
                if b_sub.len() <= max_b {
                    cand_indices.push(sub);
                    if cand_indices.len() >= max_cands {
                        break;
                    }
                } else {
                    break;
                }
            }
        }
        if full_b.len() <= max_b && seen_lens.insert(dedup_h.len()) {
            cand_indices.push((0..dedup_h.len()).collect());
        }
    }
    if cand_indices.is_empty() {
        return Err(format!("basis too large (|B|={})", full_b.len()));
    }

    let configs: &[(usize, f64, f64, usize)] = if d_ker <= 2 {
        &[
            (0, 5e-4, 1e-4, 800),
            (0, 1e-4, 2e-5, 2000),
            (1, 2e-4, 5e-5, 1600),
            (0, 2e-5, 5e-6, 4500),
        ]
    } else {
        &[(0, 5e-4, 1e-4, 800), (0, 1e-4, 2e-5, 1600)]
    };
    let round_ladder: &[(i128, i128, i128)] = &[
        (5_000, 1_000, 20_000),
        (20_000, 4_000, 100_000),
        (200_000, 50_000, 1_000_000),
    ];

    for sub in &cand_indices {
        let h_k: Vec<Vec<i8>> = sub.iter().map(|&i| dedup_h[i].clone()).collect();
        let wt_k: Vec<usize> = sub.iter().map(|&i| dedup_wt[i]).collect();
        let kh_k: Vec<Vec<i64>> = sub.iter().map(|&i| dedup_kh[i].clone()).collect();
        let isp_k: Vec<bool> = sub.iter().map(|&i| dedup_in_span[i]).collect();
        let m_k: Vec<f64> = sub.iter().map(|&i| dedup_mult[i]).collect();

        for &(pad, eps_psd, eps_lin, max_it) in configs {
            if d_ker == 3 && pad > 0 {
                continue;
            }
            let b_basis = build_monomial_basis(&k_mat, &kh_k, d_ker, pad);
            if b_basis.len() > if pad > 0 { 65 } else { 120 } {
                continue;
            }
            if let Some(sol) = solve_dr_sdp(
                n,
                a,
                &k_mat,
                y_cut,
                t_val,
                &b_basis,
                &wt_k,
                &kh_k,
                &isp_k,
                &m_k,
                eps_psd,
                eps_lin,
                max_it,
            ) {
                for &(d_fg, s_int, d_w) in round_ladder {
                    if let Some(res) = round_and_build_cert(
                        n, r, a, &k_mat, x_hi, y_cut, t_val, &sol, &h_k, &wt_k, &kh_k, &isp_k,
                        d_fg, s_int, d_w,
                    ) {
                        return Ok(res);
                    }
                }
            }
        }
    }

    Err(format!("No sound mOut={} Ternary-SOS cert found", n - a))
}
