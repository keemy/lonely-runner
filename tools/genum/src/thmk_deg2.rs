//! Woodbury-accelerated Block-Schur & Degree-2 Krawchouk (`P_0, P_1, P_2`) `mOut = n - a >= 0`
//! Ternary-Riesz SOS certificate generator and exact rational self-verifier.
//!
//! Key mathematical & algorithmic improvements over `thmk_mout.rs`:
//! 1. **Parity-collision free-frequency collapse (`K h_e = K h_o`):**
//!    Whenever a frequency `cf` has both an even-weight ternary preimage `h_e` and an odd-weight
//!    ternary preimage `h_o` (`ker * h_e = ker * h_o`), any `(h, beta) . v = 0` relation is
//!    forbidden by `hodd` for *both* even and odd `w_o`, leaving `(f_cf, g_cf)` unconstrained
//!    (and similarly for `cf = 0` whenever `span(H)` contains an odd-weight ternary vector).
//!    This cuts SDP variables nearly in half and makes the linear-cone projection exact in `O(M)`
//!    with zero Dykstra iterations.
//! 2. **Woodbury Block-Schur affine projection:**
//!    Instead of a monolithic `(a + 2) * n_f` Cholesky factorization (which exceeded `n_eq = 1800`
//!    on `(17, 5, 7)` top orbits), eliminates `(lam_F, lam_G)` diagonally and solves the coupled
//!    strip multipliers via `a` independent `n_f x n_f` Choleskys plus one `M x M` Schur Cholesky,
//!    yielding ~90x faster factorization and allowing full half-zonotope bases (`|B| > 120`).
//! 3. **Dual exact certificate emission:**
//!    Emits both:
//!    - standard `ThmKMOutCert` (bit-for-bit verified by `thmk_mout::verify_thm_k_mout_cert` and
//!      matching `RelationCapsCore.checkThmKMOutCert`), and
//!    - generalized degree-2 / collapsed `ThmKMOutDeg2Cert` (supporting `P_0, P_1, P_2` Krawchouk
//!      terms and explicit `(h_e, h_o)` free-frequency pairs, matching
//!      `LonelyRunner/Sieve/RelationCapsDeg2.lean` bit-for-bit).

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::thmk::Ratio;
use crate::thmk_mout::{verify_thm_k_mout_cert, SosTerm, ThmKMOutCert};

/// Overflow-safe exact `(x_hi, y_cut, t_val)` using denominator `10_000` for `x_hi`
/// (avoiding `i128` overflow in `x_hi^6 * 10_000` that occurs for `den = 500_000` at `n = 17`),
/// while still satisfying all inequalities of both `RelationCapsCore.checkThmKMOutCert` and
/// `RelationCapsDeg2.checkThmKMOutDeg2Cert`.
pub fn exact_params_deg2(n: usize) -> (Ratio, Ratio, Ratio) {
    let n1 = (n + 1) as i128;
    // Need 2 * 3_141_593 / 1_000_000 <= (x_num / 10_000) * (n + 1)
    // <=> 2 * 3_141_593 <= x_num * 100 * (n + 1)
    let rhs_unit = 100 * n1;
    let x_num = (2 * 3_141_593i128 + rhs_unit - 1) / rhs_unit;
    let x_hi = Ratio::new(x_num, 10_000);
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

/// Generalized degree-2 (`P_0, P_1, P_2`) + free-frequency collapsed `mOut >= 0` certificate,
/// matching `LonelyRunner.RelationCapsDeg2.ThmKMOutDeg2Cert` bit-for-bit.
#[derive(Clone, Debug)]
pub struct ThmKMOutDeg2Cert {
    pub ker: Vec<Vec<i64>>,
    pub k_pivots: Vec<usize>,
    pub k_ainv: Vec<Vec<i64>>,
    pub k_det: i64,
    pub x_hi: Ratio,
    pub y_cut: Ratio,
    pub t_val: Ratio,
    /// Free-frequency pairs `(h_e, h_o, f, g, a2)` with `wt(h_e)` even, `wt(h_o)` odd,
    /// `ker * h_e == ker * h_o` (`a2 = 0` for degree-1).
    pub free_pairs: Vec<(Vec<i8>, Vec<i8>, Ratio, Ratio, Ratio)>,
    /// Single-parity ternary entries `(h, f, g, a2)` checked against Krawchouk `P_0, P_1, P_2`.
    pub fg_tern: Vec<(Vec<i8>, Ratio, Ratio, Ratio)>,
    pub sos_f: Vec<SosTerm>,
    pub sos_g: Vec<SosTerm>,
    pub sos_a2: Vec<SosTerm>,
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
    Some(Ratio {
        num: n / g,
        den: d / g,
    })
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
    ratio_checked_add(
        a,
        Ratio {
            num: b.num.checked_neg()?,
            den: b.den,
        },
    )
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
    Ratio {
        num: a.num.abs(),
        den: a.den,
    }
}

fn ratio_neg(a: Ratio) -> Ratio {
    Ratio {
        num: -a.num,
        den: a.den,
    }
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

/// Krawchouk polynomial `K_2(w; m) = ((m - 2w)^2 - m) / 2 = C(m, 2) - 2*m*w + 2*w^2`.
pub fn krawchouk2(w: usize, m: usize) -> i128 {
    let wi = w as i128;
    let mi = m as i128;
    (mi * (mi - 1)) / 2 - 2 * mi * wi + 2 * wi * wi
}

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

fn check_ternary_vec(h: &[i8], a: usize) -> Result<usize, String> {
    if h.len() != a {
        return Err("ternary h len != a".into());
    }
    let mut wt = 0usize;
    for &x in h {
        if x != -1 && x != 0 && x != 1 {
            return Err("non-ternary entry".into());
        }
        wt += x.unsigned_abs() as usize;
    }
    Ok(wt)
}

/// Exact rational self-verifier for `ThmKMOutDeg2Cert`, matching
/// `LonelyRunner.RelationCapsDeg2.checkThmKMOutDeg2Cert` bit-for-bit.
pub fn verify_deg2_cert(
    n: usize,
    r: usize,
    a: usize,
    cert: &ThmKMOutDeg2Cert,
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
    let m_out_sub_t = ratio_checked_sub(Ratio::from_i128(m_out as i128), cert.t_val)
        .ok_or("Ratio overflow m_out - t_val")?;
    let k2_0 = Ratio::from_i128(krawchouk2(0, m_out));

    let mut main_obj = Ratio::ZERO;
    let mut f_proj: BTreeMap<Vec<i64>, Ratio> = BTreeMap::new();
    let mut g_proj: BTreeMap<Vec<i64>, Ratio> = BTreeMap::new();
    let mut a2_proj: BTreeMap<Vec<i64>, Ratio> = BTreeMap::new();
    let mut d_proj: BTreeMap<Vec<i64>, Ratio> = BTreeMap::new();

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

    // 1. Free pairs (h_e, h_o, f, g, a2)
    for (he, ho, fh, gh, a2h) in &cert.free_pairs {
        let wte = check_ternary_vec(he, a)?;
        let wto = check_ternary_vec(ho, a)?;
        if wte % 2 != 0 || wto % 2 != 1 {
            return Err("free_pair parity mismatch".into());
        }
        let khe: Vec<i64> = (0..d_ker)
            .map(|d| (0..a).map(|c| cert.ker[d][c] * (he[c] as i64)).sum())
            .collect();
        let kho: Vec<i64> = (0..d_ker)
            .map(|d| (0..a).map(|c| cert.ker[d][c] * (ho[c] as i64)).sum())
            .collect();
        if khe != kho {
            return Err("free_pair ker*he != ker*ho".into());
        }
        let in_span = khe.iter().all(|&v| v == 0);
        let mult = if wte == 0 { Ratio::ONE } else { Ratio::from_i128(2) };
        if in_span {
            let t1 = ratio_checked_add(*gh, ratio_checked_mul(m_out_sub_t, *fh).ok_or("ovf")?)
                .ok_or("ovf")?;
            let t2 = ratio_checked_add(t1, ratio_checked_mul(k2_0, *a2h).ok_or("ovf")?)
                .ok_or("ovf")?;
            let mc = ratio_checked_mul(mult, t2).ok_or("ovf")?;
            main_obj = ratio_checked_add(main_obj, mc).ok_or("ovf")?;
        }
        let dh = ratio_checked_sub(*gh, ratio_checked_mul(cert.t_val, *fh).ok_or("ovf")?)
            .ok_or("ovf")?;
        if wte == 0 {
            add_fr(&mut f_proj, khe.clone(), *fh)?;
            add_fr(&mut g_proj, khe.clone(), *gh)?;
            add_fr(&mut a2_proj, khe.clone(), *a2h)?;
            add_fr(&mut d_proj, khe, dh)?;
        } else {
            let nkh: Vec<i64> = khe.iter().map(|&v| -v).collect();
            add_fr(&mut f_proj, khe.clone(), *fh)?;
            add_fr(&mut f_proj, nkh.clone(), *fh)?;
            add_fr(&mut g_proj, khe.clone(), *gh)?;
            add_fr(&mut g_proj, nkh.clone(), *gh)?;
            add_fr(&mut a2_proj, khe.clone(), *a2h)?;
            add_fr(&mut a2_proj, nkh.clone(), *a2h)?;
            add_fr(&mut d_proj, khe, dh)?;
            add_fr(&mut d_proj, nkh, dh)?;
        }
    }

    // 2. Single-parity entries (h, f, g, a2)
    for (h, fh, gh, a2h) in &cert.fg_tern {
        let wt = check_ternary_vec(h, a)?;
        let kh: Vec<i64> = (0..d_ker)
            .map(|d| (0..a).map(|c| cert.ker[d][c] * (h[c] as i64)).sum())
            .collect();
        let in_span = kh.iter().all(|&v| v == 0);
        let mult = if wt == 0 { Ratio::ONE } else { Ratio::from_i128(2) };
        if in_span {
            let t1 = ratio_checked_add(*gh, ratio_checked_mul(m_out_sub_t, *fh).ok_or("ovf")?)
                .ok_or("ovf")?;
            let t2 = ratio_checked_add(t1, ratio_checked_mul(k2_0, *a2h).ok_or("ovf")?)
                .ok_or("ovf")?;
            let mc = ratio_checked_mul(mult, t2).ok_or("ovf")?;
            main_obj = ratio_checked_add(main_obj, mc).ok_or("ovf")?;
        }
        if wt % 2 == 0 {
            let w_min = if wt == 0 || in_span { 2 } else { 0 };
            let mut wo = w_min;
            while wo <= m_out {
                let c1 = ratio_checked_sub(m_out_sub_t, Ratio::from_i128((2 * wo) as i128))
                    .ok_or("ovf")?;
                let c2 = Ratio::from_i128(krawchouk2(wo, m_out));
                let v1 = ratio_checked_add(*gh, ratio_checked_mul(c1, *fh).ok_or("ovf")?)
                    .ok_or("ovf")?;
                let val = ratio_checked_add(v1, ratio_checked_mul(c2, *a2h).ok_or("ovf")?)
                    .ok_or("ovf")?;
                if ratio_gt(val, Ratio::ZERO) {
                    return Err(format!("even wo={} inequality violated", wo));
                }
                wo += 2;
            }
        } else {
            let mut wo = 1usize;
            while wo <= m_out {
                let c1 = ratio_checked_sub(m_out_sub_t, Ratio::from_i128((2 * wo) as i128))
                    .ok_or("ovf")?;
                let c2 = Ratio::from_i128(krawchouk2(wo, m_out));
                let v1 = ratio_checked_add(*gh, ratio_checked_mul(c1, *fh).ok_or("ovf")?)
                    .ok_or("ovf")?;
                let val = ratio_checked_add(v1, ratio_checked_mul(c2, *a2h).ok_or("ovf")?)
                    .ok_or("ovf")?;
                if val.lt(Ratio::ZERO) {
                    return Err(format!("odd wo={} inequality violated", wo));
                }
                wo += 2;
            }
        }
        let dh = ratio_checked_sub(*gh, ratio_checked_mul(cert.t_val, *fh).ok_or("ovf")?)
            .ok_or("ovf")?;
        if wt == 0 {
            add_fr(&mut f_proj, kh.clone(), *fh)?;
            add_fr(&mut g_proj, kh.clone(), *gh)?;
            add_fr(&mut a2_proj, kh.clone(), *a2h)?;
            add_fr(&mut d_proj, kh, dh)?;
        } else {
            let nkh: Vec<i64> = kh.iter().map(|&v| -v).collect();
            add_fr(&mut f_proj, kh.clone(), *fh)?;
            add_fr(&mut f_proj, nkh.clone(), *fh)?;
            add_fr(&mut g_proj, kh.clone(), *gh)?;
            add_fr(&mut g_proj, nkh.clone(), *gh)?;
            add_fr(&mut a2_proj, kh.clone(), *a2h)?;
            add_fr(&mut a2_proj, nkh.clone(), *a2h)?;
            add_fr(&mut d_proj, kh, dh)?;
            add_fr(&mut d_proj, nkh, dh)?;
        }
    }

    if !main_obj.lt(Ratio::ZERO) {
        return Err(format!("main_obj = {} >= 0", main_obj.to_f64()));
    }

    if expand_sos_exact(d_ker, &cert.sos_f)? != f_proj {
        return Err("sos_f != f_proj".into());
    }
    if expand_sos_exact(d_ker, &cert.sos_g)? != g_proj {
        return Err("sos_g != g_proj".into());
    }
    if expand_sos_exact(d_ker, &cert.sos_a2)? != a2_proj {
        return Err("sos_a2 != a2_proj".into());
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
            add_fr(&mut comb, fr, v)?;
        }
        if comb != d_proj {
            return Err(format!("strip {} polynomial mismatch", i));
        }
    }
    Ok(main_obj)
}

// ---------------------------------------------------------------------------
// Linear algebra helpers (pure Rust f64: 2D/3D LLL, Cholesky, Householder-QL)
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
    let mut steps = 0usize;
    while k < d && steps < 500 {
        steps += 1;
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
                return if v > 0 {
                    Ok((vec![c], vec![vec![1]], v))
                } else {
                    Ok((vec![c], vec![vec![-1]], -v))
                };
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
                    let cols = [c0, c1, c2];
                    let m = |r: usize, j: usize| k_mat[r][cols[j]] as i128;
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

/// Symmetry involution `m <-> shift - m` on a monomial basis, splitting a centrosymmetric
/// `N x N` Gram matrix into two orthogonal blocks of sizes `~N/2` for a ~4x speedup in `proj_psd`.
struct SymInvolution {
    n: usize,
    fixed: Vec<usize>,
    pairs: Vec<(usize, usize)>,
}

impl SymInvolution {
    fn from_basis(basis: &[Vec<i64>], shift: &[i64]) -> Option<Self> {
        let n = basis.len();
        let d = shift.len();
        let idx_map: HashMap<&Vec<i64>, usize> = basis.iter().enumerate().map(|(i, m)| (m, i)).collect();
        let mut fixed = Vec::new();
        let mut pairs = Vec::new();
        for (i, m) in basis.iter().enumerate() {
            let partner: Vec<i64> = (0..d).map(|k| shift[k] - m[k]).collect();
            let &j = idx_map.get(&partner)?;
            if i == j {
                fixed.push(i);
            } else if i < j {
                pairs.push((i, j));
            }
        }
        Some(Self { n, fixed, pairs })
    }

    fn proj_psd(&self, a: &[f64], eps: f64) -> Vec<f64> {
        let n = self.n;
        let nf = self.fixed.len();
        let np = self.pairs.len();
        let n_plus = nf + np;
        let n_minus = np;
        let s2 = std::f64::consts::SQRT_2;

        // First symmetrize A_sym = (A + J A J) / 2 implicitly while forming A_+ and A_-
        let mut a_plus = vec![0.0f64; n_plus * n_plus];
        for r in 0..nf {
            let ir = self.fixed[r];
            for c in r..nf {
                let ic = self.fixed[c];
                let v = 0.5 * (a[ir * n + ic] + a[ic * n + ir]);
                a_plus[r * n_plus + c] = v;
                a_plus[c * n_plus + r] = v;
            }
            for p in 0..np {
                let (i1, i2) = self.pairs[p];
                let v = 0.25
                    * (a[ir * n + i1] + a[i1 * n + ir] + a[ir * n + i2] + a[i2 * n + ir])
                    * s2;
                a_plus[r * n_plus + (nf + p)] = v;
                a_plus[(nf + p) * n_plus + r] = v;
            }
        }
        let mut a_minus = vec![0.0f64; n_minus * n_minus];
        for p in 0..np {
            let (i1, i2) = self.pairs[p];
            for q in p..np {
                let (j1, j2) = self.pairs[q];
                let a11 = 0.25 * (a[i1 * n + j1] + a[j1 * n + i1] + a[i2 * n + j2] + a[j2 * n + i2]);
                let a12 = 0.25 * (a[i1 * n + j2] + a[j2 * n + i1] + a[i2 * n + j1] + a[j1 * n + i2]);
                let vp = a11 + a12;
                let vm = a11 - a12;
                a_plus[(nf + p) * n_plus + (nf + q)] = vp;
                a_plus[(nf + q) * n_plus + (nf + p)] = vp;
                a_minus[p * n_minus + q] = vm;
                a_minus[q * n_minus + p] = vm;
            }
        }

        let p_plus = proj_psd(&a_plus, n_plus, eps);
        let p_minus = if n_minus > 0 {
            proj_psd(&a_minus, n_minus, eps)
        } else {
            Vec::new()
        };

        let inv_s2 = 0.5 * s2;
        let mut out = vec![0.0f64; n * n];
        for r in 0..nf {
            let ir = self.fixed[r];
            for c in r..nf {
                let ic = self.fixed[c];
                let v = p_plus[r * n_plus + c];
                out[ir * n + ic] = v;
                out[ic * n + ir] = v;
            }
            for p in 0..np {
                let (i1, i2) = self.pairs[p];
                let v = p_plus[r * n_plus + (nf + p)] * inv_s2;
                out[ir * n + i1] = v;
                out[i1 * n + ir] = v;
                out[ir * n + i2] = v;
                out[i2 * n + ir] = v;
            }
        }
        for p in 0..np {
            let (i1, i2) = self.pairs[p];
            for q in p..np {
                let (j1, j2) = self.pairs[q];
                let vp = p_plus[(nf + p) * n_plus + (nf + q)];
                let vm = p_minus[p * n_minus + q];
                let x11 = 0.5 * (vp + vm);
                let x12 = 0.5 * (vp - vm);
                out[i1 * n + j1] = x11;
                out[j1 * n + i1] = x11;
                out[i2 * n + j2] = x11;
                out[j2 * n + i2] = x11;
                out[i1 * n + j2] = x12;
                out[j2 * n + i1] = x12;
                out[i2 * n + j1] = x12;
                out[j1 * n + i2] = x12;
            }
        }
        out
    }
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

/// Align `h` (possibly negating it) so that `ker * h == target_cf`.
fn align_h_to_cf(k_mat: &[Vec<i64>], h: &[i8], target_cf: &[i64]) -> Vec<i8> {
    let d_ker = k_mat.len();
    let a = h.len();
    let kh: Vec<i64> = (0..d_ker)
        .map(|d| (0..a).map(|c| k_mat[d][c] * (h[c] as i64)).sum())
        .collect();
    if kh == target_cf {
        h.to_vec()
    } else {
        h.iter().map(|&x| -x).collect()
    }
}

fn build_monomial_basis(
    k_mat: &[Vec<i64>],
    cfs: &[Vec<i64>],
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
    for v in cfs {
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum FreqClass {
    FreeZero,
    FreeNonzero,
    OnlyEven,
    OnlyOdd,
    Forbidden,
}

struct CollapsedFreqInfo {
    cf: Vec<i64>,
    class: FreqClass,
    h_even: Option<Vec<i8>>,
    h_odd: Option<Vec<i8>>,
}

struct WoodburyDrSol {
    f_act: Vec<f64>,
    g_act: Vec<f64>,
    x_qf: Vec<f64>,
    x_qg: Vec<f64>,
    x_qs: Vec<Vec<f64>>,
    x_qp: Vec<Vec<f64>>,
    b_basis: Vec<Vec<i64>>,
    b_p: Vec<Vec<Vec<i64>>>,
}

#[allow(clippy::too_many_arguments)]
fn solve_woodbury_dr_sdp(
    n: usize,
    a: usize,
    k_mat: &[Vec<i64>],
    y_cut: Ratio,
    t_val: Ratio,
    b_basis: &[Vec<i64>],
    act_info: &[CollapsedFreqInfo],
    target_main: f64,
    eps_psd: f64,
    eps_lin: f64,
    max_iter: usize,
) -> Option<WoodburyDrSol> {
    let d_ker = k_mat.len();
    let m_out = n - a;
    let t_f = t_val.to_f64();
    let y_c = y_cut.to_f64();
    let max_e = if m_out % 2 == 0 {
        m_out
    } else {
        m_out.saturating_sub(1)
    };
    let max_o = if m_out % 2 == 1 {
        m_out
    } else {
        m_out.saturating_sub(1)
    };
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
    for info in act_info {
        if !freq_set.contains(&info.cf) {
            return None;
        }
    }
    let freqs: Vec<Vec<i64>> = freq_set.into_iter().collect();
    let n_f = freqs.len();
    let f_idx: HashMap<&Vec<i64>, usize> = freqs.iter().enumerate().map(|(i, f)| (f, i)).collect();
    let zero_fr = vec![0i64; d_ker];
    let z_idx = *f_idx.get(&zero_fr)?;

    // Map active frequencies into `freqs`
    let m_act = act_info.len();
    let mut act_to_f: Vec<usize> = Vec::with_capacity(m_act);
    let mut f_to_act: Vec<Option<usize>> = vec![None; n_f];
    let mut z_act: Option<usize> = None;
    for (ai, info) in act_info.iter().enumerate() {
        let fi = f_idx[&info.cf];
        act_to_f.push(fi);
        f_to_act[fi] = Some(ai);
        if fi == z_idx {
            z_act = Some(ai);
        }
    }
    let z_act = z_act?;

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
        .map(|i| {
            if i == z_idx {
                cnt_b[i]
            } else {
                0.25 * cnt_b[i]
            }
        })
        .collect();

    struct StripWoodbury {
        m_p: usize,
        pair_cf_p: Vec<usize>,
        m_rows: Vec<Vec<(usize, f64)>>,
        mt_rows: Vec<Vec<(usize, f64)>>,
        cho_s: Vec<f64>,
        /// `u_act[ai * n_f + k]` = `(S_i^{-1})_{k, act_to_f[ai]}`
        u_act: Vec<f64>,
    }

    let mut strips_meta: Vec<StripWoodbury> = Vec::with_capacity(a);
    let mut sum_sinv_act = vec![0.0f64; m_act * m_act];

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
            .map(|idx| {
                if idx == z_idx {
                    cnt_p[idx]
                } else {
                    0.25 * cnt_p[idx]
                }
            })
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

        // Assemble S_i = diag(diag_b) + M_i * diag(diag_p) * M_i^T (n_f x n_f SPD)
        let mut s_mat = vec![0.0f64; n_f * n_f];
        for k in 0..n_f {
            s_mat[k * n_f + k] = diag_b[k];
        }
        for t_idx in 0..n_f {
            let dp = diag_p[t_idx];
            if dp == 0.0 || mt_rows[t_idx].is_empty() {
                continue;
            }
            let col = &mt_rows[t_idx];
            for &(r1, v1) in col {
                let v1d = v1 * dp;
                for &(r2, v2) in col {
                    s_mat[r1 * n_f + r2] += v1d * v2;
                }
            }
        }
        let cho_s = cholesky_lower(&s_mat, n_f)?;

        // Precompute U_i = S_i^{-1}[:, act_to_f] (m_act columns of length n_f)
        let mut u_act = vec![0.0f64; m_act * n_f];
        let mut unit = vec![0.0f64; n_f];
        for ai in 0..m_act {
            let fi = act_to_f[ai];
            unit[fi] = 1.0;
            let col = cholesky_solve(&cho_s, n_f, &unit);
            unit[fi] = 0.0;
            u_act[ai * n_f..(ai + 1) * n_f].copy_from_slice(&col);
            for aj in 0..m_act {
                sum_sinv_act[aj * m_act + ai] += col[act_to_f[aj]];
            }
        }

        strips_meta.push(StripWoodbury {
            m_p,
            pair_cf_p,
            m_rows,
            mt_rows,
            cho_s,
            u_act,
        });
    }

    // Build Schur complement W = diag(1 / c_act) + sum_i (S_i^{-1})_{act, act}
    // where c_k = 2 * b_k / (1 + b_k) for active frequencies (e_k = 1).
    let mut c_act = vec![0.0f64; m_act];
    for ai in 0..m_act {
        let b_k = diag_b[act_to_f[ai]];
        let c_k = (2.0 * b_k) / (1.0 + b_k);
        c_act[ai] = c_k;
        sum_sinv_act[ai * m_act + ai] += 1.0 / c_k;
    }
    let cho_w = cholesky_lower(&sum_sinv_act, m_act)?;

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
        for (&idx, &val) in strips_meta[i].pair_cf_p.iter().zip(q.iter()) {
            out[idx] += val;
        }
        for k in 0..n_f {
            out[k] *= scale_b[k];
        }
        out
    };
    let l_p_add_adj = |i: usize, q: &mut [f64], y: &[f64]| {
        for (slot, &idx) in q.iter_mut().zip(strips_meta[i].pair_cf_p.iter()) {
            *slot += y[idx] * scale_b[idx];
        }
    };

    // Exact linear-cone constraints per active frequency (in rescaled g_tilde = g / t_f)
    let c_f0 = (m_out as f64) / t_f - 1.0;
    let cap_g0 = -c_f0;
    if cap_g0 <= 1e-9 {
        return None;
    }
    let g_max = cap_g0 * (1.0 - target_main);

    let mut h_cons: Vec<Vec<(f64, f64)>> = Vec::with_capacity(m_act);
    for info in act_info {
        let mut cons = Vec::new();
        match info.class {
            FreqClass::FreeZero | FreqClass::FreeNonzero | FreqClass::Forbidden => {}
            FreqClass::OnlyEven => {
                let mut wos = vec![0usize];
                if max_e != 0 {
                    wos.push(max_e);
                }
                for wo in wos {
                    if wo <= m_out {
                        cons.push((((m_out as f64) - 2.0 * (wo as f64)) / t_f - 1.0, 1.0));
                    }
                }
            }
            FreqClass::OnlyOdd => {
                if m_out >= 1 {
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
            }
        }
        h_cons.push(cons);
    }

    let proj_fg_cone = |f_in: &[f64], g_in: &[f64]| -> (Vec<f64>, Vec<f64>) {
        let mut f = f_in.to_vec();
        let mut g = g_in.to_vec();
        // Homogeneous normalization: pin f[z_act] = 1.0 and cap g[z_act] <= g_max
        // so that c_f0 * f[z_act] + g[z_act] <= -cap_g0 * target_main < 0 without f0 drifting.
        f[z_act] = 1.0;
        if g[z_act] > g_max {
            g[z_act] = g_max;
        }
        // Independent exact 2-halfspace projection for OnlyEven / OnlyOdd frequencies
        for ai in 0..m_act {
            let cons = &h_cons[ai];
            if cons.is_empty() {
                continue;
            }
            let (mut x0, mut y0) = (f[ai], g[ai]);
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
            f[ai] = x0;
            g[ai] = y0;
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
        let mut ef = vec![0.0f64; n_f];
        let mut eg = vec![0.0f64; n_f];
        for ai in 0..m_act {
            let fi = act_to_f[ai];
            ef[fi] = f[ai];
            eg[fi] = g[ai];
        }
        let lqf = l_b(qf);
        let lqg = l_b(qg);
        let mut r_f = vec![0.0f64; n_f];
        let mut r_g = vec![0.0f64; n_f];
        let mut shift_fg = vec![0.0f64; n_f];
        for k in 0..n_f {
            r_f[k] = ef[k] - lqf[k];
            r_g[k] = eg[k] - lqg[k];
            if f_to_act[k].is_some() {
                shift_fg[k] = (r_g[k] - r_f[k]) / (1.0 + diag_b[k]);
            }
        }

        let mut v_all: Vec<Vec<f64>> = Vec::with_capacity(a);
        let mut v_sum_act = vec![0.0f64; m_act];
        for i in 0..a {
            let lqs = l_b(&qs[i]);
            let lqp = l_p(i, &qp[i]);
            let sm = &strips_meta[i];
            let mut rhs_i = vec![0.0f64; n_f];
            for k in 0..n_f {
                let mut ml = 0.0f64;
                for &(t_idx, val) in &sm.m_rows[k] {
                    ml += val * lqp[t_idx];
                }
                rhs_i[k] = (eg[k] - ef[k]) - lqs[k] - ml - shift_fg[k];
            }
            let vi = cholesky_solve(&sm.cho_s, n_f, &rhs_i);
            for ai in 0..m_act {
                v_sum_act[ai] += vi[act_to_f[ai]];
            }
            v_all.push(vi);
        }

        // Solve W * w_act = v_sum_act
        let w_act = cholesky_solve(&cho_w, m_act, &v_sum_act);
        let mut sigma_act = vec![0.0f64; m_act];
        for ai in 0..m_act {
            sigma_act[ai] = w_act[ai] / c_act[ai];
        }

        let mut lam_f = vec![0.0f64; n_f];
        let mut lam_g = vec![0.0f64; n_f];
        for k in 0..n_f {
            if let Some(ai) = f_to_act[k] {
                let denom = 1.0 + diag_b[k];
                lam_f[k] = (r_f[k] + sigma_act[ai]) / denom;
                lam_g[k] = (r_g[k] - sigma_act[ai]) / denom;
            } else {
                lam_f[k] = r_f[k] / diag_b[k];
                lam_g[k] = r_g[k] / diag_b[k];
            }
        }

        let mut qs_out = Vec::with_capacity(a);
        let mut qp_out = Vec::with_capacity(a);
        for i in 0..a {
            let sm = &strips_meta[i];
            let mut lam_i = v_all[i].clone();
            // lam_i -= U_i * w_act
            for ai in 0..m_act {
                let wa = w_act[ai];
                if wa == 0.0 {
                    continue;
                }
                let col = &sm.u_act[ai * n_f..(ai + 1) * n_f];
                for k in 0..n_f {
                    lam_i[k] -= wa * col[k];
                }
            }
            let mut qsi = qs[i].clone();
            l_b_add_adj(&mut qsi, &lam_i);
            qs_out.push(qsi);

            let mut mt_lam = vec![0.0f64; n_f];
            for t_idx in 0..n_f {
                let mut s = 0.0f64;
                for &(o_idx, val) in &sm.mt_rows[t_idx] {
                    s += val * lam_i[o_idx];
                }
                mt_lam[t_idx] = s;
            }
            let mut qpi = qp[i].clone();
            l_p_add_adj(i, &mut qpi, &mt_lam);
            qp_out.push(qpi);
        }

        let mut f_out = f.to_vec();
        let mut g_out = g.to_vec();
        for ai in 0..m_act {
            let fi = act_to_f[ai];
            f_out[ai] -= lam_f[fi] - sigma_act[ai];
            g_out[ai] -= lam_g[fi] + sigma_act[ai];
        }
        let mut qf_out = qf.to_vec();
        l_b_add_adj(&mut qf_out, &lam_f);
        let mut qg_out = qg.to_vec();
        l_b_add_adj(&mut qg_out, &lam_g);
        (f_out, g_out, qf_out, qg_out, qs_out, qp_out)
    };

    let mut z_f = vec![0.0f64; m_act];
    let mut z_g = vec![0.0f64; m_act];
    z_f[z_act] = 1.0;
    z_g[z_act] = g_max.max(0.0);
    let mut z_qf = vec![0.0f64; n_b * n_b];
    let mut z_qg = vec![0.0f64; n_b * n_b];
    let mut eye_s = vec![0.0f64; n_b * n_b];
    for i in 0..n_b {
        z_qf[i * n_b + i] = (1.0 / (n_b as f64)).max(eps_psd * 10.0);
        z_qg[i * n_b + i] = (z_g[z_act] / (n_b as f64)).max(eps_psd * 10.0);
        eye_s[i * n_b + i] = eps_psd * 10.0;
    }
    let mut z_qs: Vec<Vec<f64>> = (0..a).map(|_| eye_s.clone()).collect();
    let mut z_qp: Vec<Vec<f64>> = (0..a)
        .map(|i| vec![0.0f64; strips_meta[i].m_p * strips_meta[i].m_p])
        .collect();

    let zero_shift = vec![0i64; d_ker];
    let sym_b = SymInvolution::from_basis(b_basis, &zero_shift);
    let sym_p: Vec<Option<SymInvolution>> = (0..a)
        .map(|i| {
            let neg_ki: Vec<i64> = (0..d_ker).map(|d| -k_mat[d][i]).collect();
            SymInvolution::from_basis(&b_p[i], &neg_ki)
        })
        .collect();

    let proj_b = |m: &[f64], eps: f64| -> Vec<f64> {
        if let Some(ref s) = sym_b {
            s.proj_psd(m, eps)
        } else {
            proj_psd(m, n_b, eps)
        }
    };
    let proj_p = |i: usize, m: &[f64], eps: f64| -> Vec<f64> {
        if let Some(ref s) = sym_p[i] {
            s.proj_psd(m, eps)
        } else {
            proj_psd(m, strips_meta[i].m_p, eps)
        }
    };

    let alpha = 1.65f64;

    for it in 1..=max_iter {
        let (xf, xg) = proj_fg_cone(&z_f, &z_g);
        let x_qf = proj_b(&z_qf, eps_psd);
        let x_qg = proj_b(&z_qg, eps_psd);
        let x_qs: Vec<Vec<f64>> = (0..a).map(|i| proj_b(&z_qs[i], eps_psd)).collect();
        let x_qp: Vec<Vec<f64>> = (0..a)
            .map(|i| proj_p(i, &z_qp[i], 0.0))
            .collect();

        if it % 20 == 0 || it == max_iter {
            let mut ef = vec![0.0f64; n_f];
            let mut eg = vec![0.0f64; n_f];
            for ai in 0..m_act {
                ef[act_to_f[ai]] = xf[ai];
                eg[act_to_f[ai]] = xg[ai];
            }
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
                let sm = &strips_meta[i];
                for k in 0..n_f {
                    let mut ml = 0.0f64;
                    for &(t_idx, val) in &sm.m_rows[k] {
                        ml += val * lqp[t_idx];
                    }
                    max_res = max_res.max(((eg[k] - ef[k]) - lqs[k] - ml).abs());
                }
            }
            let thresh = if it == max_iter {
                eps_psd * 0.35
            } else {
                eps_psd * 0.08
            };
            if max_res < thresh {
                // Rescale so f0 ~ 1..20 (well-conditioned for rational rounding)
                let scale = if xf[z_act] > 1e-9 {
                    (2.0 / xf[z_act]).clamp(0.1, 100.0)
                } else {
                    1.0
                };
                return Some(WoodburyDrSol {
                    f_act: xf.iter().map(|&v| v * scale).collect(),
                    g_act: xg.iter().map(|&v| v * t_f * scale).collect(),
                    x_qf: x_qf.iter().map(|&v| v * scale).collect(),
                    x_qg: x_qg.iter().map(|&v| v * t_f * scale).collect(),
                    x_qs: x_qs
                        .iter()
                        .map(|q| q.iter().map(|&v| v * t_f * scale).collect())
                        .collect(),
                    x_qp: x_qp
                        .iter()
                        .map(|q| q.iter().map(|&v| v * t_f * scale).collect())
                        .collect(),
                    b_basis: b_basis.to_vec(),
                    b_p,
                });
            }
        }

        let r_f: Vec<f64> = xf.iter().zip(z_f.iter()).map(|(x, z)| 2.0 * x - z).collect();
        let r_g: Vec<f64> = xg.iter().zip(z_g.iter()).map(|(x, z)| 2.0 * x - z).collect();
        let r_qf: Vec<f64> = x_qf
            .iter()
            .zip(z_qf.iter())
            .map(|(x, z)| 2.0 * x - z)
            .collect();
        let r_qg: Vec<f64> = x_qg
            .iter()
            .zip(z_qg.iter())
            .map(|(x, z)| 2.0 * x - z)
            .collect();
        let r_qs: Vec<Vec<f64>> = (0..a)
            .map(|i| {
                x_qs[i]
                    .iter()
                    .zip(z_qs[i].iter())
                    .map(|(x, z)| 2.0 * x - z)
                    .collect()
            })
            .collect();
        let r_qp: Vec<Vec<f64>> = (0..a)
            .map(|i| {
                x_qp[i]
                    .iter()
                    .zip(z_qp[i].iter())
                    .map(|(x, z)| 2.0 * x - z)
                    .collect()
            })
            .collect();

        let (yf, yg, y_qf, y_qg, y_qs, y_qp) =
            proj_affine(&r_f, &r_g, &r_qf, &r_qg, &r_qs, &r_qp);
        for i in 0..m_act {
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
    }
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

    for &(shrink_fac, dtol) in &[
        (0.90, 1e-5),
        (0.85, 1e-6),
        (0.95, 1e-7),
        (0.98, 1e-10),
        (0.995, 1e-12),
        (0.50, 1e-9),
    ] {
        let shrink = (shrink_fac * lam_min).max(0.0);
        let mut sos = quantize_psd_to_sos(q_approx, b, s_int, d_w, dtol, shrink);
        let Ok(cur) = expand_sos_exact(d_ker, &sos) else {
            continue;
        };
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

/// Convert a verified degree-1 `ThmKMOutDeg2Cert` (with `a2 == 0`) into a standard `ThmKMOutCert`
/// by explicitly splitting each free pair `(h_e, h_o, f, g, 0)` into valid single-parity `fg_tern`
/// entries.
pub fn deg2_to_standard_mout_cert(
    n: usize,
    r: usize,
    a: usize,
    cert: &ThmKMOutDeg2Cert,
) -> Option<(ThmKMOutCert, Ratio)> {
    if !cert.sos_a2.is_empty() {
        return None;
    }
    let m_out = n - a;
    let m_out_sub_t = ratio_checked_sub(Ratio::from_i128(m_out as i128), cert.t_val)?;
    let max_e = if m_out % 2 == 0 {
        m_out
    } else {
        m_out.saturating_sub(1)
    };
    let mut fg_map: BTreeMap<Vec<i8>, (Ratio, Ratio)> = BTreeMap::new();
    let canon_h = |h: &[i8]| -> Vec<i8> {
        for &x in h {
            if x != 0 {
                return if x < 0 {
                    h.iter().map(|&y| -y).collect()
                } else {
                    h.to_vec()
                };
            }
        }
        h.to_vec()
    };
    let add_entry = |map: &mut BTreeMap<Vec<i8>, (Ratio, Ratio)>,
                     h: Vec<i8>,
                     f: Ratio,
                     g: Ratio|
     -> Option<()> {
        let ch = canon_h(&h);
        let cur = map.get(&ch).copied().unwrap_or((Ratio::ZERO, Ratio::ZERO));
        let nf = ratio_checked_add(cur.0, f)?;
        let ng = ratio_checked_add(cur.1, g)?;
        map.insert(ch, (nf, ng));
        Some(())
    };

    for (he, ho, fh, gh, a2h) in &cert.free_pairs {
        if *a2h != Ratio::ZERO {
            return None;
        }
        let wte: usize = he.iter().map(|&x| x.unsigned_abs() as usize).sum();
        let w_min = if wte == 0 { 2 } else { 0 };
        // Need g_e + (m_out - t - 2*wo)*f <= 0 for wo in [w_min, max_e], and g_o >= 0
        // Set f_e = fh, f_o = 0; if wte == 0, g_e = gh - 2*g_o; else g_e = gh - g_o.
        let mut need = Ratio::ZERO;
        for wo in [w_min, max_e] {
            if wo <= m_out {
                let c = ratio_checked_sub(m_out_sub_t, Ratio::from_i128((2 * wo) as i128))?;
                let v = ratio_checked_add(*gh, ratio_checked_mul(c, *fh)?)?;
                if ratio_gt(v, need) {
                    need = v;
                }
            }
        }
        let g_o = if wte == 0 {
            // 2 * g_o >= need -> take ceil(need/2) or exact need/2
            ratio_checked_mul(need, Ratio::new(1, 2))?
        } else {
            need
        };
        let g_e = if wte == 0 {
            ratio_checked_sub(*gh, ratio_checked_mul(Ratio::from_i128(2), g_o)?)?
        } else {
            ratio_checked_sub(*gh, g_o)?
        };
        add_entry(&mut fg_map, he.clone(), *fh, g_e)?;
        if g_o != Ratio::ZERO {
            add_entry(&mut fg_map, ho.clone(), Ratio::ZERO, g_o)?;
        }
    }
    for (h, fh, gh, a2h) in &cert.fg_tern {
        if *a2h != Ratio::ZERO {
            return None;
        }
        add_entry(&mut fg_map, h.clone(), *fh, *gh)?;
    }

    let fg_tern: Vec<(Vec<i8>, Ratio, Ratio)> = fg_map
        .into_iter()
        .filter(|(_, (f, g))| *f != Ratio::ZERO || *g != Ratio::ZERO)
        .map(|(h, (f, g))| (h, f, g))
        .collect();

    let std_cert = ThmKMOutCert {
        ker: cert.ker.clone(),
        k_pivots: cert.k_pivots.clone(),
        k_ainv: cert.k_ainv.clone(),
        k_det: cert.k_det,
        x_hi: cert.x_hi,
        y_cut: cert.y_cut,
        t_val: cert.t_val,
        fg_tern,
        sos_f: cert.sos_f.clone(),
        sos_g: cert.sos_g.clone(),
        strips: cert.strips.clone(),
    };
    let obj = verify_thm_k_mout_cert(n, r, a, &std_cert).ok()?;
    Some((std_cert, obj))
}

#[allow(clippy::too_many_arguments)]
fn round_and_build_deg2_cert(
    n: usize,
    r: usize,
    a: usize,
    k_mat: &[Vec<i64>],
    x_hi: Ratio,
    y_cut: Ratio,
    t_val: Ratio,
    sol: &WoodburyDrSol,
    act_info: &[CollapsedFreqInfo],
    d_fg: i128,
    s_int: i128,
    d_w: i128,
) -> Option<(ThmKMOutDeg2Cert, Ratio)> {
    let d_ker = k_mat.len();
    let m_out = n - a;
    let max_e = if m_out % 2 == 0 {
        m_out
    } else {
        m_out.saturating_sub(1)
    };
    let max_o = if m_out % 2 == 1 {
        m_out
    } else {
        m_out.saturating_sub(1)
    };
    let m_out_sub_t = ratio_checked_sub(Ratio::from_i128(m_out as i128), t_val)?;

    let mut free_pairs: Vec<(Vec<i8>, Vec<i8>, Ratio, Ratio, Ratio)> = Vec::new();
    let mut fg_tern: Vec<(Vec<i8>, Ratio, Ratio, Ratio)> = Vec::new();
    let mut main_obj = Ratio::ZERO;
    let mut f_poly: BTreeMap<Vec<i64>, Ratio> = BTreeMap::new();
    let mut g_poly: BTreeMap<Vec<i64>, Ratio> = BTreeMap::new();
    let mut d_poly: BTreeMap<Vec<i64>, Ratio> = BTreeMap::new();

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

    for (ai, info) in act_info.iter().enumerate() {
        let fh = ratio_checked_new((sol.f_act[ai] * (d_fg as f64)).round() as i128, d_fg)?;
        let gh_raw = ratio_checked_new((sol.g_act[ai] * (d_fg as f64)).round() as i128, d_fg)?;
        let gh = match info.class {
            FreqClass::FreeZero | FreqClass::FreeNonzero => gh_raw,
            FreqClass::OnlyEven => {
                let mut ub: Option<Ratio> = None;
                for wo in [0usize, max_e] {
                    if wo <= m_out {
                        let c = ratio_checked_sub(m_out_sub_t, Ratio::from_i128((2 * wo) as i128))?;
                        let cand = ratio_neg(ratio_checked_mul(c, fh)?);
                        ub = Some(match ub {
                            None => cand,
                            Some(prev) => {
                                if cand.lt(prev) {
                                    cand
                                } else {
                                    prev
                                }
                            }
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
            }
            FreqClass::OnlyOdd => {
                if m_out >= 1 {
                    let mut lb: Option<Ratio> = None;
                    for wo in [1usize, max_o] {
                        if wo <= m_out {
                            let c =
                                ratio_checked_sub(m_out_sub_t, Ratio::from_i128((2 * wo) as i128))?;
                            let cand = ratio_neg(ratio_checked_mul(c, fh)?);
                            lb = Some(match lb {
                                None => cand,
                                Some(prev) => {
                                    if prev.lt(cand) {
                                        cand
                                    } else {
                                        prev
                                    }
                                }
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
                }
            }
            FreqClass::Forbidden => continue,
        };

        if fh == Ratio::ZERO && gh == Ratio::ZERO {
            continue;
        }
        let dh = ratio_checked_sub(gh, ratio_checked_mul(t_val, fh)?)?;
        match info.class {
            FreqClass::FreeZero => {
                let he = info.h_even.clone()?;
                let ho = info.h_odd.clone()?;
                free_pairs.push((he, ho, fh, gh, Ratio::ZERO));
                let term = ratio_checked_add(gh, ratio_checked_mul(m_out_sub_t, fh)?)?;
                main_obj = ratio_checked_add(main_obj, term)?;
                add_fr(&mut f_poly, info.cf.clone(), fh)?;
                add_fr(&mut g_poly, info.cf.clone(), gh)?;
                add_fr(&mut d_poly, info.cf.clone(), dh)?;
            }
            FreqClass::FreeNonzero => {
                let he = align_h_to_cf(k_mat, info.h_even.as_ref()?, &info.cf);
                let ho = align_h_to_cf(k_mat, info.h_odd.as_ref()?, &info.cf);
                free_pairs.push((he, ho, fh, gh, Ratio::ZERO));
                let ncf: Vec<i64> = info.cf.iter().map(|&v| -v).collect();
                add_fr(&mut f_poly, info.cf.clone(), fh)?;
                add_fr(&mut f_poly, ncf.clone(), fh)?;
                add_fr(&mut g_poly, info.cf.clone(), gh)?;
                add_fr(&mut g_poly, ncf.clone(), gh)?;
                add_fr(&mut d_poly, info.cf.clone(), dh)?;
                add_fr(&mut d_poly, ncf, dh)?;
            }
            FreqClass::OnlyEven => {
                let h = align_h_to_cf(k_mat, info.h_even.as_ref()?, &info.cf);
                fg_tern.push((h, fh, gh, Ratio::ZERO));
                let ncf: Vec<i64> = info.cf.iter().map(|&v| -v).collect();
                add_fr(&mut f_poly, info.cf.clone(), fh)?;
                add_fr(&mut f_poly, ncf.clone(), fh)?;
                add_fr(&mut g_poly, info.cf.clone(), gh)?;
                add_fr(&mut g_poly, ncf.clone(), gh)?;
                add_fr(&mut d_poly, info.cf.clone(), dh)?;
                add_fr(&mut d_poly, ncf, dh)?;
            }
            FreqClass::OnlyOdd => {
                let h = align_h_to_cf(k_mat, info.h_odd.as_ref()?, &info.cf);
                fg_tern.push((h, fh, gh, Ratio::ZERO));
                let ncf: Vec<i64> = info.cf.iter().map(|&v| -v).collect();
                add_fr(&mut f_poly, info.cf.clone(), fh)?;
                add_fr(&mut f_poly, ncf.clone(), fh)?;
                add_fr(&mut g_poly, info.cf.clone(), gh)?;
                add_fr(&mut g_poly, ncf.clone(), gh)?;
                add_fr(&mut d_poly, info.cf.clone(), dh)?;
                add_fr(&mut d_poly, ncf, dh)?;
            }
            FreqClass::Forbidden => {}
        }
    }

    if !main_obj.lt(Ratio::ZERO) {
        return None;
    }

    let sos_f = fixup_exact_sos(&f_poly, &sol.x_qf, &sol.b_basis, d_ker, s_int, d_w)?;
    let sos_g = fixup_exact_sos(&g_poly, &sol.x_qg, &sol.b_basis, d_ker, s_int, d_w)?;

    let mut strips = Vec::with_capacity(a);
    for i in 0..a {
        let ki: Vec<i64> = (0..d_ker).map(|d| k_mat[d][i]).collect();
        let p_terms = quantize_psd_to_sos(&sol.x_qp[i], &sol.b_p[i], s_int, d_w, 1e-10, 0.0);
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
    let cert = ThmKMOutDeg2Cert {
        ker: k_mat.to_vec(),
        k_pivots,
        k_ainv,
        k_det,
        x_hi,
        y_cut,
        t_val,
        free_pairs,
        fg_tern,
        sos_f,
        sos_g,
        sos_a2: Vec::new(),
        strips,
    };
    let verified_obj = verify_deg2_cert(n, r, a, &cert).ok()?;
    Some((cert, verified_obj))
}

/// Find a sound, exact-rational-verified `ThmKMOutDeg2Cert` (and compatible `ThmKMOutCert`)
/// using parity-collision collapse + Woodbury Block-Schur SDP.
pub fn find_thmk_deg2_cert(
    n: usize,
    r: usize,
    a: usize,
    ker_raw: &[Vec<i128>],
) -> Result<(ThmKMOutDeg2Cert, ThmKMOutCert, Ratio), String> {
    if n < 2 || r >= a || a > n {
        return Err("invalid (n, r, a)".into());
    }
    let d_ker = a - r;
    if d_ker == 0 || d_ker > 3 || ker_raw.len() != d_ker {
        return Err(format!("unsupported d_ker={}", d_ker));
    }

    let k_mat = lll_reduce(ker_raw);
    let (x_hi, y_cut, t_val) = exact_params_deg2(n);
    let h_all = enum_canon_ternary(a);

    // Group ternary h by canon_freq(K h) and parity
    let mut even_map: BTreeMap<Vec<i64>, Vec<i8>> = BTreeMap::new();
    let mut odd_map: BTreeMap<Vec<i64>, Vec<i8>> = BTreeMap::new();
    let zero_fr = vec![0i64; d_ker];
    even_map.insert(zero_fr.clone(), vec![0i8; a]);

    for h in h_all {
        let wt: usize = h.iter().map(|&x| x.unsigned_abs() as usize).sum();
        if wt == 0 {
            continue;
        }
        let kh: Vec<i64> = (0..d_ker)
            .map(|d| (0..a).map(|c| k_mat[d][c] * (h[c] as i64)).sum())
            .collect();
        let cf = canon_freq(&kh);
        if wt % 2 == 0 {
            even_map.entry(cf).or_insert(h);
        } else {
            odd_map.entry(cf).or_insert(h);
        }
    }

    if !odd_map.contains_key(&zero_fr) {
        return Err("no odd-weight ternary vector in span(H)".into());
    }

    let mut all_cfs: BTreeSet<Vec<i64>> = BTreeSet::new();
    for k in even_map.keys() {
        all_cfs.insert(k.clone());
    }
    for k in odd_map.keys() {
        all_cfs.insert(k.clone());
    }

    let mut act_info: Vec<CollapsedFreqInfo> = Vec::with_capacity(all_cfs.len());
    for cf in all_cfs {
        let he = even_map.get(&cf).cloned();
        let ho = odd_map.get(&cf).cloned();
        let class = if cf == zero_fr {
            FreqClass::FreeZero
        } else {
            match (&he, &ho) {
                (Some(_), Some(_)) => FreqClass::FreeNonzero,
                (Some(_), None) => FreqClass::OnlyEven,
                (None, Some(_)) => FreqClass::OnlyOdd,
                (None, None) => FreqClass::Forbidden,
            }
        };
        act_info.push(CollapsedFreqInfo {
            cf,
            class,
            h_even: he,
            h_odd: ho,
        });
    }

    let full_cfs: Vec<Vec<i64>> = act_info.iter().map(|x| x.cf.clone()).collect();
    let b_basis_0 = build_monomial_basis(&k_mat, &full_cfs, d_ker, 0);
    if b_basis_0.len() > 480 {
        return Err(format!("basis too large (|B|={})", b_basis_0.len()));
    }
    let b_basis_1 = if d_ker <= 2 {
        let b1 = build_monomial_basis(&k_mat, &full_cfs, d_ker, 1);
        if b1.len() <= 240 {
            Some(b1)
        } else {
            None
        }
    } else {
        None
    };

    let configs: &[(usize, f64, f64, f64, usize)] = &[
        (0, 0.15, 3e-4, 5e-5, 700),
        (0, 0.04, 8e-5, 1.5e-5, 1400),
        (0, 0.008, 1e-5, 2e-6, 2400),
        (1, 0.04, 8e-5, 1.5e-5, 1600),
        (1, 0.008, 1.5e-5, 2e-6, 3000),
        (1, 0.004, 5e-6, 1e-6, 3200),
    ];
    let round_ladder: &[(i128, i128, i128)] = &[
        (4_000, 500, 10_000),
        (12_000, 2_000, 50_000),
        (60_000, 12_000, 300_000),
        (250_000, 50_000, 1_500_000),
        (1_000_000, 200_000, 5_000_000),
        (4_000_000, 1_000_000, 20_000_000),
    ];

    for &(pad, target_main, eps_psd, eps_lin, max_it) in configs {
        let b_basis = if pad == 0 {
            &b_basis_0
        } else if let Some(ref b1) = b_basis_1 {
            b1
        } else {
            continue;
        };
        if let Some(sol) = solve_woodbury_dr_sdp(
            n,
            a,
            &k_mat,
            y_cut,
            t_val,
            b_basis,
            &act_info,
            target_main,
            eps_psd,
            eps_lin,
            max_it,
        ) {
            for &(d_fg, s_int, d_w) in round_ladder {
                if let Some((deg2_cert, obj)) = round_and_build_deg2_cert(
                    n, r, a, &k_mat, x_hi, y_cut, t_val, &sol, &act_info, d_fg, s_int, d_w,
                ) {
                    if let Some((std_cert, std_obj)) = deg2_to_standard_mout_cert(n, r, a, &deg2_cert)
                    {
                        debug_assert_eq!(obj, std_obj);
                        return Ok((deg2_cert, std_cert, obj));
                    }
                }
            }
        }
    }

    Err(format!(
        "No sound Woodbury/Deg2 mOut={} Ternary-SOS cert found (|B|={})",
        n - a,
        b_basis_0.len()
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_top4_orbits_17_5_7_refuted_and_cross_n_rejected() {
        let top4: &[(u64, &[&[i128]])] = &[
            (
                900,
                &[&[1, 1, -2, 0, -3, 0, -3], &[2, 0, -2, -2, -3, -3, 3]],
            ),
            (
                936,
                &[&[1, -1, 0, -2, -3, 3, 0], &[1, 1, -2, 0, -2, -2, -5]],
            ),
            (
                960,
                &[&[1, -1, 0, -2, -3, 0, 0], &[1, 1, -2, 0, 0, -3, -7]],
            ),
            (
                963,
                &[&[0, 0, 0, 0, 1, -1, -1], &[2, -5, 3, -7, 12, 3, 9]],
            ),
        ];

        for &(g, ker_slices) in top4 {
            let ker: Vec<Vec<i128>> = ker_slices.iter().map(|s| s.to_vec()).collect();
            let (deg2_cert, std_cert, obj) = find_thmk_deg2_cert(17, 5, 7, &ker)
                .unwrap_or_else(|e| panic!("(17,5,7) g={} failed: {}", g, e));
            assert!(obj.lt(Ratio::ZERO), "g={} main_obj >= 0", g);
            // Re-verify both certificates from scratch
            let v1 = verify_deg2_cert(17, 5, 7, &deg2_cert).expect("deg2 re-verify failed");
            let v2 = verify_thm_k_mout_cert(17, 5, 7, &std_cert).expect("std re-verify failed");
            assert_eq!(v1, obj);
            assert_eq!(v2, obj);
            // Cross-n soundness check: n=17 cert MUST fail at n=11
            assert!(
                verify_deg2_cert(11, 5, 7, &deg2_cert).is_err(),
                "n=17 deg2 cert must be rejected at n=11"
            );
            assert!(
                verify_thm_k_mout_cert(11, 5, 7, &std_cert).is_err(),
                "n=17 std cert must be rejected at n=11"
            );
        }
    }

    #[test]
    fn test_krawchouk2_values() {
        // K_2(w; 10) = ((10 - 2w)^2 - 10) / 2 = 45 - 20w + 2w^2
        assert_eq!(krawchouk2(0, 10), 45);
        assert_eq!(krawchouk2(1, 10), 27);
        assert_eq!(krawchouk2(2, 10), 13);
        assert_eq!(krawchouk2(5, 10), -5);
        assert_eq!(krawchouk2(10, 10), 45);
    }

    #[test]
    fn test_exact_params_deg2_n17_to_n24_no_overflow() {
        let lhs_pi = Ratio::new(2 * 3_141_593, 1_000_000);
        let pi_lo = Ratio::new(3_141_592, 1_000_000);
        for n in 17..=24 {
            let (x_hi, y_cut, t_val) = exact_params_deg2(n);
            assert!(Ratio::ZERO.lt(x_hi), "n={} x_hi <= 0", n);
            assert!(x_hi.le(pi_lo), "n={} x_hi > pi_lo", n);
            assert!(
                lhs_pi.le(x_hi.mul(Ratio::from_i128((n + 1) as i128))),
                "n={} x_hi * (n + 1) < 2*pi_hi",
                n
            );
            let x2 = x_hi.mul(x_hi);
            let x4 = x2.mul(x2);
            let x6 = x4.mul(x2);
            let tay = Ratio::ONE
                .sub(x2.mul(Ratio::new(1, 2)))
                .add(x4.mul(Ratio::new(1, 24)))
                .sub(x6.mul(Ratio::new(1, 720)));
            assert!(Ratio::ZERO.lt(y_cut) && y_cut.lt(Ratio::ONE), "n={} y_cut out of (0,1)", n);
            assert!(y_cut.le(tay), "n={} y_cut > tay(x_hi)", n);
            assert_eq!(
                t_val.mul(Ratio::ONE.sub(y_cut)),
                Ratio::ONE.add(y_cut),
                "n={} t_val identity failed",
                n
            );
            // Must never suffer i128 overflow to t_val = 1.0 (as happened in thmk_mout at n=17,18,20)
            assert!(
                t_val.to_f64() > 30.0,
                "n={} t_val too small (overflow?): {}",
                n,
                t_val.to_f64()
            );
        }
    }

    #[test]
    fn test_deg2_orbits_n18_n19_n20_and_cross_n_rejected() {
        let cases: &[(usize, usize, usize, u64, &[&[i128]])] = &[
            (
                18,
                5,
                7,
                602,
                &[&[1, 0, -1, -1, -3, -1, -3], &[0, 1, -1, 1, 1, 3, -4]],
            ),
            (
                19,
                5,
                7,
                542,
                &[&[1, 0, -1, -1, -3, 1, -1], &[1, -1, 0, -2, -2, -2, 5]],
            ),
            (
                20,
                5,
                7,
                531,
                &[&[0, 1, -1, 1, 3, 1, -1], &[1, 0, -1, -1, -1, -3, -5]],
            ),
        ];
        for &(n, r, a, g, ker_slices) in cases {
            let ker: Vec<Vec<i128>> = ker_slices.iter().map(|s| s.to_vec()).collect();
            let (deg2_cert, std_cert, obj) = find_thmk_deg2_cert(n, r, a, &ker)
                .unwrap_or_else(|e| panic!("({},{},{}) g={} failed: {}", n, r, a, g, e));
            assert!(obj.lt(Ratio::ZERO), "({},{},{}) g={} main_obj >= 0", n, r, a, g);
            let v1 = verify_deg2_cert(n, r, a, &deg2_cert).expect("deg2 re-verify failed");
            let v2 = verify_thm_k_mout_cert(n, r, a, &std_cert).expect("std re-verify failed");
            assert_eq!(v1, obj);
            assert_eq!(v2, obj);
            // Cross-n soundness: cert for n in {18,19,20} must fail at smaller n = 11 and n = 15
            assert!(
                verify_deg2_cert(11, r, a, &deg2_cert).is_err(),
                "n={} deg2 cert must be rejected at n=11",
                n
            );
            assert!(
                verify_thm_k_mout_cert(15, r, a, &std_cert).is_err(),
                "n={} std cert must be rejected at n=15",
                n
            );
        }
    }

    #[test]
    fn test_exact_params_deg2_n11_to_n16_no_overflow() {
        let lhs_pi = Ratio::new(2 * 3_141_593, 1_000_000);
        let pi_lo = Ratio::new(3_141_592, 1_000_000);
        for n in 11..=16 {
            let (x_hi, y_cut, t_val) = exact_params_deg2(n);
            assert!(Ratio::ZERO.lt(x_hi), "n={} x_hi <= 0", n);
            assert!(x_hi.le(pi_lo), "n={} x_hi > pi_lo", n);
            assert!(
                lhs_pi.le(x_hi.mul(Ratio::from_i128((n + 1) as i128))),
                "n={} x_hi * (n + 1) < 2*pi_hi",
                n
            );
            let x2 = x_hi.mul(x_hi);
            let x4 = x2.mul(x2);
            let x6 = x4.mul(x2);
            let tay = Ratio::ONE
                .sub(x2.mul(Ratio::new(1, 2)))
                .add(x4.mul(Ratio::new(1, 24)))
                .sub(x6.mul(Ratio::new(1, 720)));
            assert!(
                Ratio::ZERO.lt(y_cut) && y_cut.lt(Ratio::ONE),
                "n={} y_cut out of (0,1)",
                n
            );
            assert!(y_cut.le(tay), "n={} y_cut > tay(x_hi)", n);
            assert_eq!(
                t_val.mul(Ratio::ONE.sub(y_cut)),
                Ratio::ONE.add(y_cut),
                "n={} t_val identity failed",
                n
            );
            // Must never suffer i128 overflow to t_val = 1.0 (as happened in thmk_mout at n=11,12,13)
            assert!(
                t_val.to_f64() > 13.0,
                "n={} t_val too small (overflow?): {}",
                n,
                t_val.to_f64()
            );
        }
    }

    #[test]
    fn test_deg2_orbits_n11_to_n16_and_cross_n_rejected() {
        let cases: &[(usize, usize, usize, u64, usize, &[&[i128]])] = &[
            (
                11,
                3,
                6,
                75,
                9,
                &[&[0, 0, 0, 1, -1, 0], &[1, 0, -1, -1, 0, 0], &[1, -2, 1, 0, 0, -3]],
            ),
            (
                12,
                3,
                6,
                49,
                10,
                &[&[0, 0, 0, 1, -1, -1], &[1, 0, -1, -1, -1, -1], &[1, -1, 0, -1, 1, -1]],
            ),
            (
                13,
                3,
                5,
                39,
                10,
                &[&[0, 1, -1, 1, 1], &[1, 1, -2, 0, -2]],
            ),
            (
                14,
                3,
                6,
                45,
                11,
                &[&[0, 0, 0, 0, 1, -1], &[1, 0, -1, -1, 0, 0], &[0, 1, -1, 1, -1, -2]],
            ),
            (
                15,
                4,
                7,
                216,
                11,
                &[&[0, 0, 0, 0, 1, -1, -1], &[1, 0, -1, -1, -1, -2, 1], &[0, 1, -1, 1, -1, 1, -2]],
            ),
            (
                16,
                4,
                6,
                55,
                11,
                &[&[1, 0, -1, -1, 1, 1], &[1, 1, -2, 0, -1, -2]],
            ),
        ];
        for &(n, r, a, g, wrong_n, ker_slices) in cases {
            let ker: Vec<Vec<i128>> = ker_slices.iter().map(|s| s.to_vec()).collect();
            let (deg2_cert, std_cert, obj) = find_thmk_deg2_cert(n, r, a, &ker)
                .unwrap_or_else(|e| panic!("({},{},{}) g={} failed: {}", n, r, a, g, e));
            assert!(obj.lt(Ratio::ZERO), "({},{},{}) g={} main_obj >= 0", n, r, a, g);
            let v1 = verify_deg2_cert(n, r, a, &deg2_cert).expect("deg2 re-verify failed");
            let v2 = verify_thm_k_mout_cert(n, r, a, &std_cert).expect("std re-verify failed");
            assert_eq!(v1, obj);
            assert_eq!(v2, obj);
            // Cross-n soundness: cert for n must be rejected at smaller wrong_n
            assert!(
                verify_deg2_cert(wrong_n, r, a, &deg2_cert).is_err(),
                "n={} deg2 cert must be rejected at n={}",
                n,
                wrong_n
            );
            assert!(
                verify_thm_k_mout_cert(wrong_n, r, a, &std_cert).is_err(),
                "n={} std cert must be rejected at n={}",
                n,
                wrong_n
            );
        }
    }
}
