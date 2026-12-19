//! Exact pure-Rust SpecConeV6 (`G_3..G_5 + branchA`) vs SpecConeV7 (`+ G_6`) cap-floor probe
//! for:
//!   1. `k = 21 (n = 20)`: `r = 6, a = 20 (23105), a = 19 (21500), a = 18 (20800)`
//!   2. `k = 19 (n = 18)`: `r = 6, a = 10..14` & `r = 5, a = 8..10` (`329`)

use std::time::Instant;

const DNUM: [(usize, u128); 3] = [(18, 8956), (19, 10431), (20, 12008)];
const DDEN: u128 = 1000;

fn dnum_of(n: usize) -> u128 {
    DNUM.iter().find(|&&(nn, _)| nn == n).unwrap().1
}

fn isqrt(x: u128) -> u128 {
    if x == 0 { return 0; }
    let mut r = (x as f64).sqrt() as u128;
    while (r + 1).saturating_mul(r + 1) <= x { r += 1; }
    while r.saturating_mul(r) > x { r -= 1; }
    r
}

#[inline]
fn bnd_of(di: i64, dj: i64) -> i64 {
    di.min(dj).min((di + dj) / 2 - 2)
}

fn pow_u128(b: u128, e: usize) -> u128 {
    let mut r = 1u128;
    for _ in 0..e { r = r.saturating_mul(b); }
    r
}

fn eig_l_int(j: usize, p: u128, t_cap: u128) -> u128 {
    if j <= 1 { return 1000; }
    let mut lo = 0u128;
    let mut hi = 1000u128;
    let rhs = t_cap
        .checked_mul(pow_u128(1000, j))
        .and_then(|v| v.checked_mul(pow_u128((j - 1) as u128, j - 1)));
    let rhs = match rhs {
        Some(v) => v,
        None => return 0,
    };
    for _ in 0..11 {
        if lo < hi {
            let mid = (lo + hi + 1) / 2;
            let lhs = mid
                .checked_mul(pow_u128(1000 * (j as u128) - mid, j - 1))
                .and_then(|v| v.checked_mul(p));
            if let Some(lv) = lhs {
                if lv <= rhs { lo = mid; } else { hi = mid - 1; }
            } else {
                hi = mid - 1;
            }
        }
    }
    lo
}

fn fischer_support_ok(sk: usize, w: usize, ss: u128, t_cap: u128, p: u128) -> bool {
    if sk <= 1 { return true; }
    let w128 = w as u128;
    if w128 >= ss { return true; }
    let sk128 = sk as u128;
    let lhs = (w128 as f64) * ((sk128 * ss - w128) as f64).powi((sk - 1) as i32) * (p as f64);
    let rhs = (t_cap as f64) * ((sk128 - 1) as f64).powi((sk - 1) as i32) * (ss as f64).powi(sk as i32);
    lhs * (1.0 + 1e-12) >= rhs
}

fn cum_k_bounds_core(a: usize, s: &[usize]) -> Vec<u128> {
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let num_w = (n_odd - 1) / 2;
    let mut out = Vec::with_capacity(num_w);
    for k in 0..num_w {
        let w = 3 + 2 * k;
        let jw = s.iter().filter(|&&x| x <= w).count();
        out.push(if jw == 0 { 0 } else { 1u128 << jw });
    }
    out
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

fn dedup_exact_mk_ok(
    ab_int: u128, mk_int: u128, n_odd: u32, d_num: u128, d_den: u128,
    m4: u128, m6: u128, d0_int: u128, se_agg: u128,
) -> bool {
    let scale2: i128 = 1i128 << n_odd;
    let mk_z = mk_int as i128;
    let ab_z = ab_int as i128;
    let dn_z = d_num as i128;
    let dd_z = d_den as i128;
    let d0_z = d0_int as i128;
    if mk_z > 2 * scale2 { return false; }
    let net4_lo = ab_z + 4 * dd_z * mk_z - 2 * (dn_z + 4 * dd_z) * scale2;
    if net4_lo > 0 { return false; }
    let net6_lo = ab_z + 6 * dd_z * mk_z - 2 * (dn_z + 6 * dd_z) * scale2;
    let lhs_lo_256 = (ab_z - d0_z) * 256 + (m4 as i128) * net4_lo * 16 + (m6 as i128) * net6_lo * 4;
    if lhs_lo_256 <= dn_z * scale2 * 256 { return true; }
    if se_agg > 0 {
        let den = 2 * (dn_z + 4 * dd_z) * scale2;
        if (ab_z - d0_z) * den + net4_lo * (se_agg as i128) <= dn_z * scale2 * den { return true; }
    }
    false
}

fn d0_unit(n_odd: u32, d_num: u128, d_den: u128, we: u32, d_i: u32) -> u128 {
    if n_odd >= d_i + we - 1 {
        (d_num + (we + d_i) as u128 * d_den) << (n_odd - d_i - (we - 1))
    } else { 0 }
}

fn count_lbox_breakdown(sw: &[usize], l_int: u128, w: usize, t_cap: u128, p: u128) -> (u128, u128, u128, u128) {
    let jw = sw.len();
    if jw == 0 || l_int == 0 { return (0, 0, 0, 0); }
    let (mut c1, mut w3, mut w5, mut co) = (0, 0, 0, 0);
    fn rec(
        pos: usize, sw: &[usize], l_int: u128, rem: u128, w: usize, t_cap: u128, p: u128,
        sk: usize, ss: u128, par: usize, au: bool,
        c1: &mut u128, w3: &mut u128, w5: &mut u128, co: &mut u128,
    ) {
        if pos == sw.len() {
            if par == 0 { return; }
            if sk == 1 { *c1 += 1; return; }
            if !fischer_support_ok(sk, w, ss, t_cap, p) { return; }
            if sk == 3 && au { *w3 += 1; }
            else if sk == 5 && au { *w5 += 1; }
            else { *co += 1; }
            return;
        }
        let si = sw[pos] as u128;
        rec(pos + 1, sw, l_int, rem, w, t_cap, p, sk, ss, par, au, c1, w3, w5, co);
        let mut c = 1u128;
        while l_int * si * c * c <= rem && c * c * t_cap * si <= (w as u128) * p {
            let (b1, b3, b5, bo) = (*c1, *w3, *w5, *co);
            rec(
                pos + 1, sw, l_int, rem - l_int * si * c * c, w, t_cap, p,
                sk + 1, ss + si * c * c, par ^ ((c & 1) as usize), au && c == 1,
                c1, w3, w5, co,
            );
            *c1 += *c1 - b1; *w3 += *w3 - b3; *w5 += *w5 - b5; *co += *co - bo;
            c += 1;
        }
    }
    rec(0, sw, l_int, 1000 * (w as u128), w, t_cap, p, 0, 0, 0, true, &mut c1, &mut w3, &mut w5, &mut co);
    (c1, w3, w5, co)
}

fn base_m_vec(a: usize, s: &[usize], t_cap: u128) -> Vec<u128> {
    let p: u128 = s.iter().map(|&x| x as u128).product();
    let cu = cum_k_bounds_core(a, s);
    let mut m = Vec::with_capacity(cu.len());
    for (idx, &cval) in cu.iter().enumerate() {
        let w = 3 + 2 * idx;
        let jw = s.iter().filter(|&&x| x <= w).count();
        if jw == 0 { m.push(0); }
        else {
            let l_int = eig_l_int(jw, p, t_cap);
            if l_int == 0 { m.push(cval); }
            else {
                let (c1, w3, w5, co) = count_lbox_breakdown(&s[..jw], l_int, w, t_cap, p);
                m.push(cval.min(c1 + w3 + w5 + co));
            }
        }
    }
    m
}

fn det3(d0: i64, d1: i64, d2: i64, g01: i64, g02: i64, g12: i64) -> i64 {
    d0 * (d1 * d2 - g12 * g12) - g01 * (g01 * d2 - g12 * g02) + g02 * (g01 * g12 - d1 * g02)
}

fn adj_sym4(
    d0: i64, d1: i64, d2: i64, d3: i64,
    g01: i64, g02: i64, g03: i64, g12: i64, g13: i64, g23: i64,
) -> (i64, [[i64; 4]; 4]) {
    let m = [[d0, g01, g02, g03], [g01, d1, g12, g13], [g02, g12, d2, g23], [g03, g13, g23, d3]];
    let minor3 = |r: usize, c: usize| -> i64 {
        let (mut rs, mut cs, mut ri, mut ci) = ([0; 3], [0; 3], 0, 0);
        for i in 0..4 {
            if i != r { rs[ri] = i; ri += 1; }
            if i != c { cs[ci] = i; ci += 1; }
        }
        let a = m[rs[0]][cs[0]]; let b = m[rs[0]][cs[1]]; let cc = m[rs[0]][cs[2]];
        let d = m[rs[1]][cs[0]]; let e = m[rs[1]][cs[1]]; let f = m[rs[1]][cs[2]];
        let g = m[rs[2]][cs[0]]; let h = m[rs[2]][cs[1]]; let k = m[rs[2]][cs[2]];
        a * (e * k - f * h) - b * (d * k - f * g) + cc * (d * h - e * g)
    };
    let mut adj = [[0i64; 4]; 4];
    for r in 0..4 {
        for c in r..4 {
            let v = (if (r + c) % 2 == 0 { 1 } else { -1 }) * minor3(r, c);
            adj[r][c] = v; adj[c][r] = v;
        }
    }
    let det = m[0][0] * adj[0][0] + m[0][1] * adj[0][1] + m[0][2] * adj[0][2] + m[0][3] * adj[0][3];
    (det, adj)
}

fn check_box_k(
    k: usize, a: usize, s: &[usize], d_num: u128, d_den: u128,
    base_m: &[u128], g: &[[i64; 6]; 6], box_b: &[i64; 6], w_scan: i64,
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
    let mut jw_for = vec![0usize; num_w];
    for wi in 0..num_w {
        let w = 3 + 2 * wi;
        jw_for[wi] = s.iter().filter(|&&x| x <= w).count();
    }
    let mut masks = vec![0u64; num_w];
    let mut m4 = 0u128;
    let mut d0s = 0u128;

    fn rec(
        idx: usize, k: usize, all_zero: bool,
        d: &[i64; 6], g: &[[i64; 6]; 6], box_b: &[i64; 6],
        e4u: &[u128; 6], w_scan: i64, jw_for: &[usize],
        xv: &mut [i64; 6], m4: &mut u128, d0s: &mut u128, masks: &mut [u64],
    ) -> bool {
        if idx == k {
            if all_zero { return false; }
            let mut q = 0i64;
            let mut last_nz = 0usize;
            let mut par = 0i64;
            for i in 0..k {
                let xi = xv[i];
                if xi != 0 { last_nz = i; }
                par += xi.abs();
                q += d[i] * xi * xi;
                for j in (i + 1)..k { q += 2 * g[i][j] * xi * xv[j]; }
            }
            if q <= 2 { return true; }
            if (par & 1) == 0 {
                if q == 4 {
                    *m4 += 1;
                    for i in 0..k {
                        let hi: i64 = (0..k).map(|j| g[i][j] * xv[j]).sum();
                        if hi != 0 { *d0s += e4u[i]; }
                    }
                }
                return false;
            }
            if q > w_scan { return false; }
            if q < d[last_nz] { return true; }
            let mut bit = 0u32;
            for i in 0..k { if (xv[i].abs() & 1) == 1 { bit |= 1u32 << i; } }
            let mask_bit = 1u64 << bit;
            for wi in 0..jw_for.len() {
                let w = (3 + 2 * wi) as i64;
                if w > w_scan { break; }
                if q <= w && last_nz < jw_for[wi] { masks[wi] |= mask_bit; }
            }
            return false;
        }
        let lo = if all_zero { if idx + 1 == k { 1 } else { 0 } } else { -box_b[idx] };
        for x in lo..=box_b[idx] {
            xv[idx] = x;
            if rec(idx + 1, k, all_zero && x == 0, d, g, box_b, e4u, w_scan, jw_for, xv, m4, d0s, masks) {
                return true;
            }
        }
        xv[idx] = 0;
        false
    }

    let mut xv = [0i64; 6];
    if rec(0, k, true, &d, g, box_b, &e4u, w_scan, &jw_for, &mut xv, &mut m4, &mut d0s, &mut masks) {
        return true;
    }
    let mut m_cur = base_m.to_vec();
    for wi in 0..num_w {
        let w = 3 + 2 * wi;
        if (w as i64) > w_scan { break; }
        if jw_for[wi] <= k {
            let cnt = 2 * (masks[wi].count_ones() as u128);
            m_cur[wi] = m_cur[wi].min(cnt);
        }
    }
    let mut m6_extra = 0u128;
    if k >= 3 && s[0] == 3 && s[1] == 3 && s[2] == 3 && g[0][1] == 0 && g[0][2] == 0 && g[1][2] == 0 {
        m6_extra = 4;
    }
    let se_agg = if k >= 3 && s[0] == 3 && s[1] == 3 && s[2] == 3 {
        let e4u_agg = (d_num + 4 * d_den) << (n_odd - 3);
        if m_cur[0] >= 8 { (3 * d_num + 10 * d_den) << (n_odd - 3) } else { e4u_agg }
    } else { 0 };
    let ab = abel_sum_int(n_odd, d_num, d_den, &m_cur);
    let mk = abel_m_int(n_odd, &m_cur);
    dedup_exact_mk_ok(ab, mk, n_odd as u32, d_num, d_den, m4, m6_extra, d0s, se_agg)
}

/// Find maximum surviving `det(G_4)` on prefix `s[0..4]` for profile `s` under `SpecCone` Riesz check!
/// Notice that ANY surviving `G_4` on `s[0..4]` extends to a block-diagonal `6x6` Gram matrix
/// `G_4 ⊕ diag(s[4], s[5])` with `det(G_6) = det(G_4) * s[4] * s[5]`, which is a VALID integer
/// Gram matrix whenever `G_4 ⊕ diag(s[4], s[5])` passes the full `w_scan = n_odd` Riesz check!
fn find_max_surviving_g4_and_blockdiag_g6(n: usize, a: usize, s: [usize; 6], t_cap: u128) -> (i64, i64, Option<[[i64; 4]; 4]>) {
    let d_num = dnum_of(n);
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let base_m = base_m_vec(a, &s, t_cap);
    let d: [i64; 6] = [s[0] as i64, s[1] as i64, s[2] as i64, s[3] as i64, s[4] as i64, s[5] as i64];
    let (b01, b02, b12) = (bnd_of(d[0], d[1]), bnd_of(d[0], d[2]), bnd_of(d[1], d[2]));
    let (b03, b13, b23) = (bnd_of(d[0], d[3]), bnd_of(d[1], d[3]), bnd_of(d[2], d[3]));
    let w4 = {
        let mut best = 0i64;
        for w in (3..=n_odd).step_by(2) {
            if s.iter().filter(|&&x| x <= w).count() <= 4 { best = w as i64; }
        }
        best
    };
    let mut best_det4 = 0i64;
    let mut best_det6_bd = 0i64;
    let mut best_g4: Option<[[i64; 4]; 4]> = None;

    for g01 in 0..=b01 {
        if d[0]*d[1] - g01*g01 <= 0 { continue; }
        for g02 in 0..=b02 {
            if d[0]*d[2] - g02*g02 <= 0 { continue; }
            for g12 in (if g01 == 0 { 0 } else { -b12 })..=b12 {
                if det3(d[0], d[1], d[2], g01, g02, g12) <= 0 { continue; }
                for g03 in 0..=b03 {
                    for g13 in -b13..=b13 {
                        if det3(d[0], d[1], d[3], g01, g03, g13) <= 0 { continue; }
                        for g23 in -b23..=b23 {
                            let (det4, adj4) = adj_sym4(d[0], d[1], d[2], d[3], g01, g02, g03, g12, g13, g23);
                            if det4 <= 0 || adj4[0][0]<=0 || adj4[1][1]<=0 || adj4[2][2]<=0 || adj4[3][3]<=0 { continue; }
                            let r4 = [[d[0],g01,g02,g03],[g01,d[1],g12,g13],[g02,g12,d[2],g23],[g03,g13,g23,d[3]]];
                            let mut g = [[0i64; 6]; 6];
                            for i in 0..4 { for j in 0..4 { g[i][j] = r4[i][j]; } }
                            // Check G_4 up to w4 (all w < s[4])
                            let box4 = [
                                isqrt((w4 as u128 * adj4[0][0] as u128) / det4 as u128) as i64,
                                isqrt((w4 as u128 * adj4[1][1] as u128) / det4 as u128) as i64,
                                isqrt((w4 as u128 * adj4[2][2] as u128) / det4 as u128) as i64,
                                isqrt((w4 as u128 * adj4[3][3] as u128) / det4 as u128) as i64,
                                0, 0,
                            ];
                            if check_box_k(4, a, &s, d_num, DDEN, &base_m, &g, &box4, w4) { continue; }
                            if det4 > best_det4 {
                                best_det4 = det4;
                                best_g4 = Some(r4);
                            }
                            // Now test FULL block-diagonal G_6 = G_4 ⊕ diag(s[4], s[5]) up to w_scan = n_odd!
                            g[4][4] = d[4];
                            g[5][5] = d[5];
                            let w6 = n_odd as i64;
                            let box6 = [
                                isqrt((w6 as u128 * adj4[0][0] as u128) / det4 as u128) as i64,
                                isqrt((w6 as u128 * adj4[1][1] as u128) / det4 as u128) as i64,
                                isqrt((w6 as u128 * adj4[2][2] as u128) / det4 as u128) as i64,
                                isqrt((w6 as u128 * adj4[3][3] as u128) / det4 as u128) as i64,
                                isqrt((w6 as u128) / (d[4] as u128)) as i64,
                                isqrt((w6 as u128) / (d[5] as u128)) as i64,
                            ];
                            if !check_box_k(6, a, &s, d_num, DDEN, &base_m, &g, &box6, w6) {
                                let det6 = det4 * d[4] * d[5];
                                if det6 > best_det6_bd { best_det6_bd = det6; }
                            }
                        }
                    }
                }
            }
        }
    }
    (best_det4, best_det6_bd, best_g4)
}

fn gen_profiles(a: usize) -> Vec<[usize; 6]> {
    let mut out = Vec::new();
    let max_odd = if a % 2 == 1 { a } else { a - 1 };
    let odds: Vec<usize> = (3..=max_odd).step_by(2).collect();
    for (i0, &d0) in odds.iter().enumerate() {
        for (i1, &d1) in odds[i0..].iter().enumerate() {
            for (i2, &d2) in odds[i0+i1..].iter().enumerate() {
                for (i3, &d3) in odds[i0+i1+i2..].iter().enumerate() {
                    for (i4, &d4) in odds[i0+i1+i2+i3..].iter().enumerate() {
                        for &d5 in &odds[i0+i1+i2+i3+i4..] {
                            out.push([d0, d1, d2, d3, d4, d5]);
                        }
                    }
                }
            }
        }
    }
    out
}

fn main() {
    println!("=========================================================================");
    println!("WAVE N3-W5 PROBE 3: SpecConeV6 / V7 (G_6) Constructive Lower Bounds");
    println!("Testing k=21 r=6 a=20 (23105), a=19 (21500), a=18 (20800) & k=19 r=6 a=10..12");
    println!("=========================================================================\n");

    // 1. Check k=21 a=20, a=19, a=18: find ALL profiles surviving V1 at T_test and compute max surviving G_4 & block-diag G_6!
    for &(lbl, n, a, cur_cap, t_test) in &[
        ("k=21 a=20 (cur 23105)", 20usize, 20usize, 23105u128, 20000u128),
        ("k=21 a=19 (cur 21500)", 20, 19, 21500, 19000),
        ("k=21 a=18 (cur 20800)", 20, 18, 20800, 18500),
        ("k=19 a=12 (cur 22200)", 18, 12, 22200, 19500),
        ("k=19 a=10 (cur 15999)", 18, 10, 15999, 14500),
    ] {
        let d_num = dnum_of(n);
        let n_odd = if a % 2 == 1 { a } else { a - 1 };
        let rhs = d_num << n_odd;
        let profs = gen_profiles(a);
        let mut best_g4_fischer = 0i64;
        let mut best_bd_g6 = 0i64;
        let mut top_profs: Vec<(i64, i64, [usize; 6])> = Vec::new();
        for &s in &profs {
            let p: u128 = s.iter().map(|&x| x as u128).product();
            if p <= t_test { continue; }
            if a % 2 == 1 && s[4] == a { continue; }
            let cu = cum_k_bounds_core(a, &s);
            if abel_sum_int(n_odd, d_num, DDEN, &cu) <= rhs { continue; }
            let bm = base_m_vec(a, &s, t_test);
            if abel_sum_int(n_odd, d_num, DDEN, &bm) <= rhs { continue; }
            // Only inspect profiles where s[4] > 7 (the G_4 Fischer / G_6 regime) and s[3] <= 7 (fast G_4 scan)
            if s[4] > 7 && s[3] <= 7 {
                let (d4, d6_bd, _) = find_max_surviving_g4_and_blockdiag_g6(n, a, s, t_test);
                let fischer = d4 * (s[4] as i64) * (s[5] as i64);
                if fischer > best_g4_fischer { best_g4_fischer = fischer; }
                if d6_bd > best_bd_g6 { best_bd_g6 = d6_bd; }
                if fischer >= t_test as i64 || d6_bd >= t_test as i64 {
                    top_profs.push((d6_bd, fischer, s));
                }
            }
        }
        top_profs.sort_by(|x, y| y.0.cmp(&x.0).then(y.1.cmp(&x.1)));
        println!("=== {} (probe T={}) ===", lbl, t_test);
        println!("  Max G_4-Fischer det = {}, Max CONSTRUCTIVE block-diag G_6 det = {} (passes FULL w<={} Riesz!)",
            best_g4_fischer, best_bd_g6, n_odd);
        for &(d6, fisch, s) in top_profs.iter().take(6) {
            println!("    profile {:?}: block-diag G_6 det = {} (G_4 Fischer = {}, prod = {})",
                s, d6, fisch, s.iter().map(|&x| x as u128).product::<u128>());
        }
        println!();
    }
}
