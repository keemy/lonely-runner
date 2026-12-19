//! Pure-Rust Question 3 probe:
//! Exact hierarchical `V1 -> G_3 -> G_4 -> G_5 (SpecConeV6) -> G_6 (SpecConeV7)` probe
//! across binding `r = 6, a = 10..15` cells for `k = 19, 20, 21`.
//! Calibrated against `SpecConeV6R6.lean`, reports exact achievable `T` floors,
//! surviving profiles/Gram matrices (showing whether `G_6` or `lr-genum` is needed),
//! exact nat gains, and Rust wall-clock timing.

use std::sync::Mutex;
use std::time::Instant;

#[inline]
fn bnd_of(di: i64, dj: i64) -> i64 {
    di.min(dj).min((di + dj) / 2 - 2)
}

#[inline]
fn isqrt(x: u128) -> u64 {
    if x == 0 {
        return 0;
    }
    let mut r = (x as f64).sqrt() as u128;
    while (r + 1) * (r + 1) <= x {
        r += 1;
    }
    while r * r > x {
        r -= 1;
    }
    r as u64
}

fn r6_eig_ok(j: usize, prod_all: u128, t: u128, l: u128) -> bool {
    if l > 1000 {
        return false;
    }
    if j <= 1 {
        return true;
    }
    let mut lhs = l;
    let base = 1000 * (j as u128) - l;
    for _ in 0..(j - 1) {
        lhs = match lhs.checked_mul(base) {
            Some(v) => v,
            None => return false,
        };
    }
    lhs = match lhs.checked_mul(prod_all) {
        Some(v) => v,
        None => return false,
    };
    let mut rhs = t;
    for _ in 0..j {
        rhs = match rhs.checked_mul(1000) {
            Some(v) => v,
            None => return true,
        };
    }
    let jm1 = (j - 1) as u128;
    for _ in 0..(j - 1) {
        rhs = match rhs.checked_mul(jm1) {
            Some(v) => v,
            None => return true,
        };
    }
    lhs <= rhs
}

fn r6_eig_l(j: usize, prod_all: u128, t: u128) -> u128 {
    if j <= 1 {
        return 1000;
    }
    let mut lo = 0u128;
    let mut hi = 1000u128;
    while lo < hi {
        let mid = (lo + hi + 1) / 2;
        if r6_eig_ok(j, prod_all, t, mid) {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    lo
}

fn count_odd_spec_cone_aux(s: &[usize], idx: usize, l: u128, rem: u128, par: usize) -> u128 {
    if idx == s.len() {
        return if par == 1 { 1 } else { 0 };
    }
    let w = s[idx] as u128;
    let step = l * w;
    if step == 0 {
        return 1 << 20;
    }
    let mut tot = count_odd_spec_cone_aux(s, idx + 1, l, rem, par);
    let mut c = 1u128;
    while c * c * step <= rem {
        tot += 2 * count_odd_spec_cone_aux(s, idx + 1, l, rem - c * c * step, par ^ ((c as usize) & 1));
        c += 1;
    }
    tot
}

fn count_odd_spec_cone(s_sub: &[usize], l: u128, w: usize) -> u128 {
    if l == 0 {
        return 1 << 20;
    }
    count_odd_spec_cone_aux(s_sub, 0, l, 1000u128 * (w as u128), 0)
}

fn cum_k_bound(s: &[usize], w: usize) -> u128 {
    let jw = s.iter().filter(|&&x| x <= w).count();
    if jw == 0 { 0 } else { 1u128 << jw }
}

fn abel_sum_int(n_odd: usize, dn: u128, dd: u128, m_vals: &[u128]) -> u128 {
    let mut acc = 0u128;
    let num_w = (n_odd - 1) / 2;
    for k in 0..num_w {
        let w = (3 + 2 * k) as u128;
        let m = m_vals[k];
        if k + 1 < num_w {
            let coef = (3 * dn + (3 * w - 2) * dd) << (n_odd - (w as usize) - 2);
            acc += m * coef;
        } else {
            let coef = dn + w * dd;
            acc += m * coef;
        }
    }
    acc
}

fn abel_m_int(n_odd: usize, m_vals: &[u128]) -> u128 {
    let mut acc = 0u128;
    let num_w = (n_odd - 1) / 2;
    for k in 0..num_w {
        let w = 3 + 2 * k;
        let m = m_vals[k];
        if k + 1 < num_w {
            acc += m * 3 * (1u128 << (n_odd - w - 2));
        } else {
            acc += m;
        }
    }
    acc
}

fn base_sc_m_vals(a: usize, s: &[usize], t: u128) -> Vec<u128> {
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let num_w = (n_odd - 1) / 2;
    let p: u128 = s.iter().map(|&x| x as u128).product();
    let mut out = vec![0u128; num_w];
    for k in 0..num_w {
        let w = 3 + 2 * k;
        let cu = cum_k_bound(s, w);
        let jw = s.iter().filter(|&&x| x <= w).count();
        if jw == 0 {
            out[k] = 0;
        } else {
            let l = r6_eig_l(jw, p, t);
            let sc = if l > 0 { count_odd_spec_cone(&s[..jw], l, w) } else { cu };
            out[k] = cu.min(sc);
        }
    }
    out
}

fn check_basic_v1(a: usize, s: &[usize], t: u128, dn: u128, dd: u128) -> bool {
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let rhs = dn << n_odd;
    let m_sc = base_sc_m_vals(a, s, t);
    abel_sum_int(n_odd, dn, dd, &m_sc) <= rhs
}

fn dedup_exact_mk_ok(
    ab_int: u128,
    mk_int: u128,
    n_odd: u32,
    d_num: u128,
    d_den: u128,
    m4: u128,
    m6: u128,
    d0_int: u128,
    se_agg: u128,
) -> bool {
    let scale2: i128 = 1i128 << n_odd;
    let mk_z = mk_int as i128;
    let ab_z = ab_int as i128;
    let dn_z = d_num as i128;
    let dd_z = d_den as i128;
    let d0_z = d0_int as i128;
    if mk_z > 2 * scale2 {
        return false;
    }
    let net4_lo = ab_z + 4 * dd_z * mk_z - 2 * (dn_z + 4 * dd_z) * scale2;
    if net4_lo > 0 {
        return false;
    }
    let net6_lo = ab_z + 6 * dd_z * mk_z - 2 * (dn_z + 6 * dd_z) * scale2;
    let lhs_lo_256 = (ab_z - d0_z) * 256 + (m4 as i128) * net4_lo * 16 + (m6 as i128) * net6_lo * 4;
    if lhs_lo_256 <= dn_z * scale2 * 256 {
        return true;
    }
    if se_agg > 0 {
        let den = 2 * (dn_z + 4 * dd_z) * scale2;
        if (ab_z - d0_z) * den + net4_lo * (se_agg as i128) <= dn_z * scale2 * den {
            return true;
        }
    }
    false
}

fn d0_unit(n_odd: u32, d_num: u128, d_den: u128, we: u32, d_i: u32) -> u128 {
    if n_odd >= d_i + we - 1 {
        (d_num + (we + d_i) as u128 * d_den) << (n_odd - d_i - (we - 1))
    } else {
        0
    }
}

#[inline]
fn det3(d0: i64, d1: i64, d2: i64, g01: i64, g02: i64, g12: i64) -> i64 {
    d0 * (d1 * d2 - g12 * g12) - g01 * (g01 * d2 - g12 * g02) + g02 * (g01 * g12 - d1 * g02)
}

#[inline]
fn adj_sym4(
    d0: i64, d1: i64, d2: i64, d3: i64,
    g01: i64, g02: i64, g03: i64, g12: i64, g13: i64, g23: i64,
) -> (i64, [[i64; 4]; 4]) {
    let a00 = det3(d1, d2, d3, g12, g13, g23);
    let a11 = det3(d0, d2, d3, g02, g03, g23);
    let a22 = det3(d0, d1, d3, g01, g03, g13);
    let a33 = det3(d0, d1, d2, g01, g02, g12);
    let a01 = -(g01 * (d2 * d3 - g23 * g23) - g12 * (g02 * d3 - g23 * g03) + g13 * (g02 * g23 - d2 * g03));
    let a02 = g01 * (g12 * d3 - g23 * g13) - d1 * (g02 * d3 - g23 * g03) + g13 * (g02 * g13 - g12 * g03);
    let a03 = -(g01 * (g12 * g23 - d2 * g13) - d1 * (g02 * g23 - d2 * g03) + g12 * (g02 * g13 - g12 * g03));
    let a12 = -(d0 * (g12 * d3 - g23 * g13) - g01 * (g02 * d3 - g23 * g03) + g03 * (g02 * g13 - g12 * g03));
    let a13 = d0 * (g12 * g23 - d2 * g13) - g01 * (g02 * g23 - d2 * g03) + g02 * (g02 * g13 - g12 * g03);
    let a23 = -(d0 * (d1 * g23 - g12 * g13) - g01 * (g01 * g23 - g12 * g03) + g02 * (g01 * g13 - d1 * g03));
    let det4 = d0 * a00 + g01 * a01 + g02 * a02 + g03 * a03;
    (det4, [[a00, a01, a02, a03], [a01, a11, a12, a13], [a02, a12, a22, a23], [a03, a13, a23, a33]])
}

#[inline]
fn det3_general(m: [[i64; 3]; 3]) -> i64 {
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}

#[inline]
fn det4_general(m: [[i64; 4]; 4]) -> i64 {
    let mut acc = 0i64;
    for c in 0..4 {
        let mut sub = [[0i64; 3]; 3];
        for r in 1..4 {
            let mut sc = 0;
            for j in 0..4 {
                if j == c { continue; }
                sub[r - 1][sc] = m[r][j];
                sc += 1;
            }
        }
        let sgn = if c % 2 == 0 { 1 } else { -1 };
        acc += sgn * m[0][c] * det3_general(sub);
    }
    acc
}

fn adj_sym5(g: [[i64; 5]; 5]) -> (i64, [[i64; 5]; 5]) {
    let mut adj = [[0i64; 5]; 5];
    for r in 0..5 {
        for c in r..5 {
            let mut sub = [[0i64; 4]; 4];
            let mut sr = 0;
            for i in 0..5 {
                if i == r { continue; }
                let mut sc = 0;
                for j in 0..5 {
                    if j == c { continue; }
                    sub[sr][sc] = g[i][j];
                    sc += 1;
                }
                sr += 1;
            }
            let d = det4_general(sub);
            let sgn = if (r + c) % 2 == 0 { 1 } else { -1 };
            adj[r][c] = sgn * d;
            adj[c][r] = sgn * d;
        }
    }
    let det5 = (0..5).map(|j| g[0][j] * adj[0][j]).sum();
    (det5, adj)
}

/// Exact `k`-dim (`k = 3, 4, 5, 6`) box check using full `base_m` (`SpecCone V1` caps for `jw > k`)
/// and exact odd-parity masks for all `w <= w_scan` with `jw(w) <= k`, plus `m4`, `m6`, `d0s`, `orth3`!
fn check_box_k(
    k: usize,
    a: usize,
    s: &[usize; 6],
    d_num: u128,
    d_den: u128,
    base_m: &[u128],
    g: &[[i64; 6]; 6],
    box_b: &[i64; 6],
    w_scan: i64,
) -> bool {
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let num_w = (n_odd - 1) / 2;
    let mut d = [0i64; 6];
    for i in 0..k { d[i] = s[i] as i64; }
    let mut e4u = [0u128; 6];
    for i in 0..k {
        let cnt = s[..k].iter().filter(|&&x| x == s[i]).count();
        if s[i] <= 5 || cnt == 1 {
            e4u[i] = d0_unit(n_odd as u32, d_num, d_den, 4, s[i] as u32);
        }
    }
    let mut m4 = 0u128;
    let mut m6 = 0u128;
    let mut d0s = 0u128;
    // Odd parity mask bitsets per weight index (for w = 3, 5, 7, 9, 11)
    let mut masks = [0u64; 5]; // idx 0->w=3, 1->w=5, 2->w=7, 3->w=9, 4->w=11
    let mut jw_for = [0usize; 5];
    for wi in 0..5 {
        let w = 3 + 2 * wi;
        jw_for[wi] = s.iter().filter(|&&x| x <= w).count();
    }

    // Recursive lex-positive box loop up to dimension k (fast, zero heap allocs)
    fn rec(
        idx: usize, k: usize, all_zero: bool,
        d: &[i64; 6], g: &[[i64; 6]; 6], box_b: &[i64; 6], e4u: &[u128; 6],
        w_scan: i64, jw_for: &[usize; 5],
        xv: &mut [i64; 6],
        m4: &mut u128, m6: &mut u128, d0s: &mut u128, masks: &mut [u64; 5],
    ) -> bool {
        if idx == k {
            let mut q = 0i64;
            let mut par = 0i64;
            let mut last_nz = 0usize;
            for i in 0..k {
                let xi = xv[i];
                if xi != 0 { last_nz = i; }
                par += xi.abs();
                q += d[i] * xi * xi;
                for j in (i + 1)..k {
                    q += 2 * g[i][j] * xi * xv[j];
                }
            }
            if q <= 2 { return true; }
            if (par & 1) == 0 {
                if q == 4 {
                    *m4 += 1;
                    for i in 0..k {
                        let hi: i64 = (0..k).map(|j| g[i][j] * xv[j]).sum();
                        if hi != 0 { *d0s += e4u[i]; }
                    }
                } else if q == 6 {
                    // Sound even weight-6 credit only when guaranteed ternary (e.g. sum of 2 disjoint w=3 or all |x|<=1 with norm 6)
                    // For general box6 check: q==6 with sum |x_i|==2 and d[i]+d[j]==6 (two orthogonal w=3!) is handled below via orth3;
                    // more generally, any vector with q == 6 and l2^2 == 6 is a genuine even lattice vector in E_6 ONLY if ternary!
                    // To stay 100% sound (zero false refutations!), only credit q==6 when it's a sum of 2 orthogonal w=3 vectors (`sum |x|=2, q=6`)
                    // OR we count `m6_orth3` conservatively below!
                    let _ = m6;
                }
                return false;
            }
            if q > w_scan { return false; }
            if q < d[last_nz] { return true; }
            let mut bit = 0u32;
            for i in 0..k {
                if (xv[i].abs() & 1) == 1 {
                    bit |= 1u32 << i;
                }
            }
            let mask_bit = 1u64 << bit;
            for wi in 0..5 {
                let w = (3 + 2 * wi) as i64;
                if q <= w && last_nz < jw_for[wi] {
                    masks[wi] |= mask_bit;
                }
            }
            return false;
        }
        let lo = if all_zero { if idx + 1 == k { 1 } else { 0 } } else { -box_b[idx] };
        for x in lo..=box_b[idx] {
            xv[idx] = x;
            if rec(idx + 1, k, all_zero && x == 0, d, g, box_b, e4u, w_scan, jw_for, xv, m4, m6, d0s, masks) {
                return true;
            }
        }
        xv[idx] = 0;
        false
    }

    let mut xv = [0i64; 6];
    if rec(0, k, true, &d, g, box_b, &e4u, w_scan, &jw_for, &mut xv, &mut m4, &mut m6, &mut d0s, &mut masks) {
        return true;
    }

    let mut m_cur = base_m.to_vec();
    for wi in 0..5 {
        let w = 3 + 2 * wi;
        if w > n_odd || (w as i64) > w_scan { continue; }
        if jw_for[wi] <= k {
            let cnt = 2 * (masks[wi].count_ones() as u128);
            m_cur[wi] = m_cur[wi].min(cnt);
        }
    }
    // orth3 m6=4 credit (proved pure-kernel in SpecConeV6R6.lean!)
    let mut m6_extra = 0u128;
    if k >= 3 && s[0] == 3 && s[1] == 3 && s[2] == 3 && g[0][1] == 0 && g[0][2] == 0 && g[1][2] == 0 {
        m6_extra = 4;
    }
    let se_agg = if k >= 3 && s[0] == 3 && s[1] == 3 && s[2] == 3 {
        let e4u_agg = (d_num + 4 * d_den) << (n_odd - 3);
        if m_cur[0] >= 8 { (3 * d_num + 10 * d_den) << (n_odd - 3) } else { e4u_agg }
    } else {
        0
    };
    let ab = abel_sum_int(n_odd, d_num, d_den, &m_cur);
    let mk = abel_m_int(n_odd, &m_cur);
    dedup_exact_mk_ok(ab, mk, n_odd as u32, d_num, d_den, m4, m6_extra, d0s, se_agg)
}

#[derive(Clone, Debug)]
struct ProfileOutcome {
    s: [usize; 6],
    stage: &'static str, // "G3", "G4", "G5", "G6", "SURV_G6", "CAP_G6"
    g4_surv: u64,
    g5_surv: u64,
    g6_nodes: u64,
    witness: Option<[[i64; 6]; 6]>,
}

/// Hierarchical `G_3 -> G_4 -> G_5 -> G_6` solver for a single 6-profile `s` at cap `T`.
fn check_profile_hierarchical(
    a: usize,
    s: [usize; 6],
    t_cap: u128,
    d_num: u128,
    d_den: u128,
    max_g6_nodes: u64,
) -> ProfileOutcome {
    let d: [i64; 6] = [s[0] as i64, s[1] as i64, s[2] as i64, s[3] as i64, s[4] as i64, s[5] as i64];
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let base_m = base_sc_m_vals(a, &s, t_cap);
    let det6_min = (t_cap + 1) as i64;
    let det5_min = (det6_min + d[5] - 1) / d[5];
    let det4_min = (det5_min + d[4] - 1) / d[4];
    let det3_min = (det4_min + d[3] - 1) / d[3];

    let (b01, b02, b12) = (bnd_of(d[0], d[1]), bnd_of(d[0], d[2]), bnd_of(d[1], d[2]));
    let (b03, b13, b23) = (bnd_of(d[0], d[3]), bnd_of(d[1], d[3]), bnd_of(d[2], d[3]));
    let (b04, b14, b24, b34) = (bnd_of(d[0], d[4]), bnd_of(d[1], d[4]), bnd_of(d[2], d[4]), bnd_of(d[3], d[4]));
    let (b05, b15, b25, b35, b45) = (
        bnd_of(d[0], d[5]), bnd_of(d[1], d[5]), bnd_of(d[2], d[5]), bnd_of(d[3], d[5]), bnd_of(d[4], d[5]),
    );
    let (sym23, sym34, sym45) = (d[2] == d[3], d[3] == d[4], d[4] == d[5]);

    // Check which max scan weight applies at each k (only when jw(w) <= k!)
    let w_scan_for = |k: usize| -> i64 {
        let mut best = 0i64;
        for w in [3usize, 5, 7, 9, 11] {
            if w <= n_odd && s.iter().filter(|&&x| x <= w).count() <= k {
                best = w as i64;
            }
        }
        best
    };
    let w3 = w_scan_for(3).min(9);
    let w4 = w_scan_for(4).min(9);
    let w5 = w_scan_for(5).min(9);
    let w6 = w_scan_for(6).min(9);

    let mut g3_surv = 0u64;
    let mut g4_surv = 0u64;
    let mut g5_surv = 0u64;
    let mut g6_nodes = 0u64;
    let mut g6_witness: Option<[[i64; 6]; 6]> = None;
    let mut g6_capped = false;

    'top: for g01 in 0..=b01 {
        let c22_3 = d[0]*d[1] - g01*g01;
        if c22_3 <= 0 || c22_3*d[2] < det3_min { continue; }
        for g02 in 0..=b02 {
            let c11_3 = d[0]*d[2] - g02*g02;
            if c11_3 <= 0 || c11_3*d[1] < det3_min { continue; }
            let g12_lo = if g01 == 0 { 0 } else { -b12 };
            for g12 in g12_lo..=b12 {
                let c00_3 = d[1]*d[2] - g12*g12;
                if c00_3 <= 0 || c00_3*d[0] < det3_min { continue; }
                let det3v = det3(d[0], d[1], d[2], g01, g02, g12);
                if det3v < det3_min { continue; }
                // Try G_3 pruning!
                if w3 >= d[2] {
                    let mut g = [[0i64; 6]; 6];
                    g[0][0] = d[0]; g[1][1] = d[1]; g[2][2] = d[2];
                    g[0][1] = g01; g[1][0] = g01;
                    g[0][2] = g02; g[2][0] = g02;
                    g[1][2] = g12; g[2][1] = g12;
                    let box3 = [
                        isqrt((w3 as u128 * c00_3 as u128) / det3v as u128) as i64,
                        isqrt((w3 as u128 * c11_3 as u128) / det3v as u128) as i64,
                        isqrt((w3 as u128 * c22_3 as u128) / det3v as u128) as i64,
                        0, 0, 0,
                    ];
                    if check_box_k(3, a, &s, d_num, d_den, &base_m, &g, &box3, w3) {
                        continue;
                    }
                }
                g3_surv += 1;
                // Extend to G_4
                for g03 in (if sym23 { g02 } else { 0 })..=b03 {
                    let g13_lo = if sym23 && g01 != 0 && g03 == g02 { g12 } else { -b13 };
                    for g13 in g13_lo..=b13 {
                        let c22 = det3(d[0], d[1], d[3], g01, g03, g13);
                        if c22 <= 0 || c22*d[2] < det4_min { continue; }
                        for g23 in -b23..=b23 {
                            let (det4, adj4) = adj_sym4(d[0], d[1], d[2], d[3], g01, g02, g03, g12, g13, g23);
                            if det4 < det4_min || adj4[0][0] <= 0 || adj4[1][1] <= 0 || adj4[2][2] <= 0 || adj4[3][3] <= 0 {
                                continue;
                            }
                            if adj4[0][0]*d[0] < det4_min || adj4[1][1]*d[1] < det4_min || adj4[2][2]*d[2] < det4_min {
                                continue;
                            }
                            // Try G_4 pruning!
                            if w4 >= d[3] {
                                let mut g = [[0i64; 6]; 6];
                                let r4 = [
                                    [d[0], g01, g02, g03],
                                    [g01, d[1], g12, g13],
                                    [g02, g12, d[2], g23],
                                    [g03, g13, g23, d[3]],
                                ];
                                for i in 0..4 { for j in 0..4 { g[i][j] = r4[i][j]; } }
                                let box4 = [
                                    isqrt((w4 as u128 * adj4[0][0] as u128) / det4 as u128) as i64,
                                    isqrt((w4 as u128 * adj4[1][1] as u128) / det4 as u128) as i64,
                                    isqrt((w4 as u128 * adj4[2][2] as u128) / det4 as u128) as i64,
                                    isqrt((w4 as u128 * adj4[3][3] as u128) / det4 as u128) as i64,
                                    0, 0,
                                ];
                                if check_box_k(4, a, &s, d_num, d_den, &base_m, &g, &box4, w4) {
                                    continue;
                                }
                            }
                            g4_surv += 1;
                            // Extend to G_5
                            let q_lim = d[4]*det4 - det5_min;
                            let (a00, a01, a02, a03) = (adj4[0][0], adj4[0][1], adj4[0][2], adj4[0][3]);
                            let (a11, a12, a13, a22, a23, a33) = (adj4[1][1], adj4[1][2], adj4[1][3], adj4[2][2], adj4[2][3], adj4[3][3]);
                            for g04 in (if sym34 { g03 } else { 0 })..=b04 {
                                if d[0]*d[4] - g04*g04 <= 0 { continue; }
                                let g14_lo = if sym34 && g01 != 0 && g04 == g03 { g13 } else { -b14 };
                                for g14 in g14_lo..=b14 {
                                    let c23 = det3(d[0], d[1], d[4], g01, g04, g14);
                                    if c23 <= 0 || c23*d[2]*d[3] < det5_min { continue; }
                                    for g24 in -b24..=b24 {
                                        let c13 = det3(d[0], d[2], d[4], g02, g04, g24);
                                        if c13 <= 0 || c13*d[1]*d[3] < det5_min { continue; }
                                        let c03 = det3(d[1], d[2], d[4], g12, g14, g24);
                                        if c03 <= 0 || c03*d[0]*d[3] < det5_min { continue; }
                                        let cq = a00*g04*g04 + a11*g14*g14 + a22*g24*g24 + 2*(a01*g04*g14 + a02*g04*g24 + a12*g14*g24);
                                        let bq = a03*g04 + a13*g14 + a23*g24;
                                        if bq*bq < a33*(cq - q_lim) { continue; }
                                        for g34 in -b34..=b34 {
                                            let det5 = d[4]*det4 - (a33*g34*g34 + 2*bq*g34 + cq);
                                            if det5 < det5_min { continue; }
                                            let cof0 = adj_sym4(d[1], d[2], d[3], d[4], g12, g13, g14, g23, g24, g34).0;
                                            if cof0 <= 0 || cof0*d[0] < det5_min { continue; }
                                            let cof1 = adj_sym4(d[0], d[2], d[3], d[4], g02, g03, g04, g23, g24, g34).0;
                                            if cof1 <= 0 || cof1*d[1] < det5_min { continue; }
                                            let cof2 = adj_sym4(d[0], d[1], d[3], d[4], g01, g03, g04, g13, g14, g34).0;
                                            if cof2 <= 0 || cof2*d[2] < det5_min { continue; }
                                            let cof3 = adj_sym4(d[0], d[1], d[2], d[4], g01, g02, g04, g12, g14, g24).0;
                                            if cof3 <= 0 || cof3*d[3] < det5_min { continue; }

                                            let g5 = [
                                                [d[0], g01, g02, g03, g04],
                                                [g01, d[1], g12, g13, g14],
                                                [g02, g12, d[2], g23, g24],
                                                [g03, g13, g23, d[3], g34],
                                                [g04, g14, g24, g34, d[4]],
                                            ];
                                            if w5 >= d[4] {
                                                let mut g = [[0i64; 6]; 6];
                                                for i in 0..5 { for j in 0..5 { g[i][j] = g5[i][j]; } }
                                                let box5 = [
                                                    isqrt((w5 as u128 * cof0 as u128) / det5 as u128) as i64,
                                                    isqrt((w5 as u128 * cof1 as u128) / det5 as u128) as i64,
                                                    isqrt((w5 as u128 * cof2 as u128) / det5 as u128) as i64,
                                                    isqrt((w5 as u128 * cof3 as u128) / det5 as u128) as i64,
                                                    isqrt((w5 as u128 * det4 as u128) / det5 as u128) as i64,
                                                    0,
                                                ];
                                                if check_box_k(5, a, &s, d_num, d_den, &base_m, &g, &box5, w5) {
                                                    continue;
                                                }
                                            }
                                            g5_surv += 1;
                                            // Extend to G_6!
                                            let (det5_c, adj5) = adj_sym5(g5);
                                            debug_assert_eq!(det5_c, det5);
                                            let q6_lim = (d[5] as i128)*(det5 as i128) - (det6_min as i128);
                                            if q6_lim < 0 { continue; }
                                            let g05_lo = if sym45 { g04 } else { 0 };
                                            for g05 in g05_lo..=b05 {
                                                for g15 in -b15..=b15 {
                                                    if det3(d[0], d[1], d[5], g01, g05, g15) <= 0 { continue; }
                                                    for g25 in -b25..=b25 {
                                                        if det3(d[0], d[2], d[5], g02, g05, g25) <= 0 { continue; }
                                                        if det3(d[1], d[2], d[5], g12, g15, g25) <= 0 { continue; }
                                                        for g35 in -b35..=b35 {
                                                            if det3(d[0], d[3], d[5], g03, g05, g35) <= 0 { continue; }
                                                            let v = [g05 as i128, g15 as i128, g25 as i128, g35 as i128];
                                                            let mut cq6 = 0i128;
                                                            let mut bq6 = 0i128;
                                                            for i in 0..4 {
                                                                bq6 += (adj5[i][4] as i128) * v[i];
                                                                cq6 += (adj5[i][i] as i128) * v[i] * v[i];
                                                                for j in (i+1)..4 {
                                                                    cq6 += 2 * (adj5[i][j] as i128) * v[i] * v[j];
                                                                }
                                                            }
                                                            let a44 = adj5[4][4] as i128;
                                                            if bq6*bq6 < a44*(cq6 - q6_lim) { continue; }
                                                            for g45 in -b45..=b45 {
                                                                let g45i = g45 as i128;
                                                                let det6 = (d[5] as i128)*(det5 as i128) - (a44*g45i*g45i + 2*bq6*g45i + cq6);
                                                                if det6 < det6_min as i128 { continue; }
                                                                g6_nodes += 1;
                                                                if g6_nodes > max_g6_nodes {
                                                                    g6_capped = true;
                                                                    break 'top;
                                                                }
                                                                let g6 = [
                                                                    [d[0], g01, g02, g03, g04, g05],
                                                                    [g01, d[1], g12, g13, g14, g15],
                                                                    [g02, g12, d[2], g23, g24, g25],
                                                                    [g03, g13, g23, d[3], g34, g35],
                                                                    [g04, g14, g24, g34, d[4], g45],
                                                                    [g05, g15, g25, g35, g45, d[5]],
                                                                ];
                                                                let mut box6 = [0i64; 6];
                                                                let mut pd_ok = true;
                                                                for k in 0..6 {
                                                                    let mut sub5 = [[0i64; 5]; 5];
                                                                    let mut sr = 0;
                                                                    for i in 0..6 {
                                                                        if i == k { continue; }
                                                                        let mut sc = 0;
                                                                        for j in 0..6 {
                                                                            if j == k { continue; }
                                                                            sub5[sr][sc] = g6[i][j];
                                                                            sc += 1;
                                                                        }
                                                                        sr += 1;
                                                                    }
                                                                    let c5 = adj_sym5(sub5).0;
                                                                    if c5 <= 0 || (c5 as i128)*(d[k] as i128) < det6_min as i128 {
                                                                        pd_ok = false;
                                                                        break;
                                                                    }
                                                                    box6[k] = isqrt(((w6 as u128) * (c5 as u128)) / (det6 as u128)) as i64;
                                                                }
                                                                if !pd_ok { continue; }
                                                                if !check_box_k(6, a, &s, d_num, d_den, &base_m, &g6, &box6, w6) {
                                                                    g6_witness = Some(g6);
                                                                    break 'top;
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    let stage = if g6_capped {
        "CAP_G6"
    } else if g6_witness.is_some() {
        "SURV_G6"
    } else if g3_surv == 0 {
        "G3"
    } else if g4_surv == 0 {
        "G4"
    } else if g5_surv == 0 {
        "G5"
    } else {
        "G6"
    };
    ProfileOutcome { s, stage, g4_surv, g5_surv, g6_nodes, witness: g6_witness }
}

fn gen_profiles_r6(a: usize, t: u128, dn: u128, dd: u128) -> Vec<[usize; 6]> {
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let mut out = Vec::new();
    fn dfs(
        a: usize, t: u128, dn: u128, dd: u128,
        rem: usize, max_w: usize, sum_sf: usize, prod_sf: u128,
        acc: &mut Vec<usize>, out: &mut Vec<[usize; 6]>,
    ) {
        if rem == 0 {
            if sum_sf < a || prod_sf <= t { return; }
            if a % 2 == 1 && acc[1] == a { return; }
            let mut s = [0usize; 6];
            for i in 0..6 { s[i] = acc[5 - i]; }
            if !check_basic_v1(a, &s, t, dn, dd) {
                out.push(s);
            }
            return;
        }
        let max_p = prod_sf.saturating_mul((max_w as u128).pow(rem as u32));
        if max_p <= t || sum_sf + rem * max_w < a { return; }
        let mut w = max_w;
        while w >= 3 {
            acc.push(w);
            dfs(a, t, dn, dd, rem - 1, w, sum_sf + w, prod_sf * (w as u128), acc, out);
            acc.pop();
            if w == 3 { break; }
            w -= 2;
        }
    }
    let mut acc = Vec::new();
    dfs(a, t, dn, dd, 6, n_odd, 0, 1, &mut acc, &mut out);
    out
}

fn scan_cell(label: &str, n: usize, a: usize, dn: u128, cur_cap: u64, targets: &[u64]) {
    let slope = 0.5 * (n as f64);
    println!("\n=== {} (n={}, a={}, cur_cap={}, slope={:.1} nats/ln) ===", label, n, a, cur_cap, slope);
    for &t in targets {
        let t0 = Instant::now();
        let surv_v1 = gen_profiles_r6(a, t as u128, dn, 1000);
        let outs = Mutex::new(Vec::new());
        let next_idx = std::sync::atomic::AtomicUsize::new(0);
        let n_w = 12usize.min(surv_v1.len()).max(1);
        std::thread::scope(|sc| {
            for _ in 0..n_w {
                sc.spawn(|| loop {
                    let i = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if i >= surv_v1.len() { break; }
                    let o = check_profile_hierarchical(a, surv_v1[i], t as u128, dn, 1000, 1_000_000);
                    outs.lock().unwrap().push(o);
                });
            }
        });
        let rv = outs.into_inner().unwrap();
        let c_g3 = rv.iter().filter(|o| o.stage == "G3").count();
        let c_g4 = rv.iter().filter(|o| o.stage == "G4").count();
        let c_g5 = rv.iter().filter(|o| o.stage == "G5").count();
        let c_g6 = rv.iter().filter(|o| o.stage == "G6").count();
        let surv: Vec<&ProfileOutcome> = rv.iter().filter(|o| o.stage == "SURV_G6" || o.stage == "CAP_G6").collect();
        let tot_g6: u64 = rv.iter().map(|o| o.g6_nodes).sum();
        let delta_nats = slope * ((t as f64) / (cur_cap as f64)).ln();
        let verdict = if surv.is_empty() {
            if c_g6 == 0 { "PASS(V6:G3-5)" } else { "PASS(V7:G6!)" }
        } else {
            "FAIL"
        };
        println!(
            "  T={:>6} ({:+.3} nats): {:<13} | V1={:>2} -> G3={:>2} G4={:>2} G5={:>2} G6={:>2} SURV={:>2} (g6_nodes={:>7}) dt={:.2}s",
            t, delta_nats, verdict, surv_v1.len(), c_g3, c_g4, c_g5, c_g6, surv.len(), tot_g6, t0.elapsed().as_secs_f64()
        );
        for o in surv.iter().take(5) {
            let p: u128 = o.s.iter().map(|&x| x as u128).product();
            println!("      {} {:?} prod={} (g4_s={}, g5_s={}, g6_n={})", o.stage, o.s, p, o.g4_surv, o.g5_surv, o.g6_nodes);
        }
    }
}

fn main() {
    // Calibration + binding cells across k = 19, 20, 21!
    // k=19 (n=18, dNum=8956)
    scan_cell("k=19 r=6 a=10", 18, 10, 8956, 15999, &[15999, 15000, 14000, 13000]);
    scan_cell("k=19 r=6 a=11", 18, 11, 8956, 18799, &[18799, 17500, 16500]);
    scan_cell("k=19 r=6 a=12 (cal 22200)", 18, 12, 8956, 22200, &[22200, 21000, 20000, 19000, 18000]);
    scan_cell("k=19 r=6 a=13 (cal 22500)", 18, 13, 8956, 22500, &[22500, 21000, 20000, 19000]);
    scan_cell("k=19 r=6 a=14", 18, 14, 8956, 22500, &[22500, 21000, 20000]);
    scan_cell("k=19 r=6 a=15", 18, 15, 8956, 22600, &[22600, 21000, 20000]);

    // k=20 (n=19, dNum=10431)
    scan_cell("k=20 r=6 a=10", 19, 10, 10431, 12699, &[12699, 12000, 11000]);
    scan_cell("k=20 r=6 a=11", 19, 11, 10431, 16299, &[16299, 15000, 14000]);
    scan_cell("k=20 r=6 a=12 (NOT in V6!)", 19, 12, 10431, 20208, &[20208, 19500, 18500, 17500, 16500]);
    scan_cell("k=20 r=6 a=13 (cal 20100)", 19, 13, 10431, 20100, &[20100, 19000, 18000, 17000]);

    // k=21 (n=20, dNum=12008)
    scan_cell("k=21 r=6 a=10", 20, 10, 12008, 12699, &[12699, 11500, 10500]);
    scan_cell("k=21 r=6 a=11", 20, 11, 12008, 14999, &[14999, 14000, 13000]);
    scan_cell("k=21 r=6 a=12 (NOT in V6!)", 20, 12, 12008, 17396, &[17396, 16500, 15500, 14500]);
    scan_cell("k=21 r=6 a=13 (cal 19200)", 20, 13, 12008, 19200, &[19200, 18000, 17000, 16000]);
}
