#![allow(dead_code, unused_imports, unused_variables)]

//! Final Wave N3-W5 Winner Verification Probe:
//!  Part A: Complete ALL-PROFILES `SpecConeV7 (G_6)` floor scan for `k = 19 r = 6 a = 10, 11, 12`
//!          (and `k = 20, 21 r = 6 a = 10`), extending BOTH `s[4] > 7` AND `FAIL_G5` to `G_6 (w = 9)`!
//!  Part B: Full `k = 21` Boost winner matrix (`d = 23105, s_max = 0` & `d = 21500, s_max = 1`)
//!          testing `Q_cut + Prefix-prod`, `Coupled Q-Ladder` (C + J_cb joint Lagrange),
//!          `TRUE Antitone HKZ-5`, `TRUE Antitone HKZ-8`, and combinations on `10a, 11a, 10q4, 11q1, micro`
//!          at `dB = 0.5` and `dB = 0.25`!

use n3_w5_probe::bigint::BigRat;
use n3_w5_probe::caps::KConfig;
use n3_w5_probe::hw_rpp::{
    compute_best_hw_all_ranks, eval_pooling_log_plast_mode, stage0_fj_q,
    synthesize_calc_table_for_n, synthesize_rpp_level_tang_bounded, HKZ3_CERT_DEN16,
    HKZ3_CERT_NUM16, VOR2D_CERT16_N3,
};
use n3_w5_probe::qmath::{
    q_prod_cap_w_quartic_f, q_quartic_of_w_up_f64, t3w_boost_branch_a_sharp_f,
    t3w_boost_branch_b_range_f, t3w_boost_sharp_f,
};
use n3_w5_probe::types::PoolMode;
use std::sync::OnceLock;
use std::time::Instant;

fn r(n: i128, d: i128) -> BigRat {
    BigRat::from_i128(n, d)
}

// ============================================================================
// PART A: Complete ALL-PROFILES SpecConeV7 (G_6) Scanner (incl. FAIL_G5 -> G_6!)
// ============================================================================

const DNUM: [(usize, u128); 3] = [(18, 8956), (19, 10431), (20, 12008)];
const DDEN: u128 = 1000;

fn dnum_of(n: usize) -> u128 { DNUM.iter().find(|&&(nn, _)| nn == n).unwrap().1 }
fn isqrt(x: u128) -> u128 {
    if x == 0 { return 0; }
    let mut r = (x as f64).sqrt() as u128;
    while (r + 1).saturating_mul(r + 1) <= x { r += 1; }
    while r.saturating_mul(r) > x { r -= 1; }
    r
}
#[inline]
fn bnd_of(di: i64, dj: i64) -> i64 { di.min(dj).min((di + dj) / 2 - 2) }
fn pow_u128(b: u128, e: usize) -> u128 {
    let mut r = 1u128; for _ in 0..e { r = r.saturating_mul(b); } r
}
fn eig_l_int(j: usize, p: u128, t_cap: u128) -> u128 {
    if j <= 1 { return 1000; }
    let (mut lo, mut hi) = (0u128, 1000u128);
    let rhs = match t_cap.checked_mul(pow_u128(1000, j)).and_then(|v| v.checked_mul(pow_u128((j - 1) as u128, j - 1))) {
        Some(v) => v, None => return 0,
    };
    for _ in 0..11 {
        if lo < hi {
            let mid = (lo + hi + 1) / 2;
            if let Some(lv) = mid.checked_mul(pow_u128(1000 * (j as u128) - mid, j - 1)).and_then(|v| v.checked_mul(p)) {
                if lv <= rhs { lo = mid; } else { hi = mid - 1; }
            } else { hi = mid - 1; }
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
fn cum_k_bounds_core(a: usize, s: &[usize; 6]) -> Vec<u128> {
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    (0..(n_odd - 1) / 2).map(|k| {
        let w = 3 + 2 * k;
        let jw = s.iter().filter(|&&x| x <= w).count();
        if jw == 0 { 0 } else { 1u128 << jw }
    }).collect()
}
fn abel_sum_int(n_odd: usize, dn: u128, dd: u128, m_vals: &[u128]) -> u128 {
    let mut acc = 0u128;
    let num_w = (n_odd - 1) / 2;
    for k in 0..num_w {
        let w = (3 + 2 * k) as u128;
        if k + 1 < num_w { acc += m_vals[k] * ((3 * dn + (3 * w - 2) * dd) << (n_odd - (w as usize) - 2)); }
        else { acc += m_vals[k] * (dn + w * dd); }
    }
    acc
}
fn abel_m_int(n_odd: usize, m_vals: &[u128]) -> u128 {
    let mut acc = 0u128;
    let num_w = (n_odd - 1) / 2;
    for k in 0..num_w {
        let w = 3 + 2 * k;
        if k + 1 < num_w { acc += m_vals[k] * 3 * (1u128 << (n_odd - w - 2)); }
        else { acc += m_vals[k]; }
    }
    acc
}
fn count_lbox_total(sw: &[usize], l_int: u128, w: usize, t_cap: u128, p: u128) -> u128 {
    if sw.is_empty() || l_int == 0 { return 0; }
    let mut tot = 0u128;
    fn rec(pos: usize, sw: &[usize], l_int: u128, rem: u128, w: usize, t_cap: u128, p: u128, sk: usize, ss: u128, par: usize, tot: &mut u128) {
        if pos == sw.len() {
            if par == 0 { return; }
            if sk == 1 || fischer_support_ok(sk, w, ss, t_cap, p) { *tot += 1; }
            return;
        }
        let si = sw[pos] as u128;
        rec(pos + 1, sw, l_int, rem, w, t_cap, p, sk, ss, par, tot);
        let mut c = 1u128;
        while l_int * si * c * c <= rem && c * c * t_cap * si <= (w as u128) * p {
            let b = *tot;
            rec(pos + 1, sw, l_int, rem - l_int * si * c * c, w, t_cap, p, sk + 1, ss + si * c * c, par ^ ((c & 1) as usize), tot);
            *tot += *tot - b;
            c += 1;
        }
    }
    rec(0, sw, l_int, 1000 * (w as u128), w, t_cap, p, 0, 0, 0, &mut tot);
    tot
}
fn base_m_vec(a: usize, s: &[usize; 6], t_cap: u128) -> Vec<u128> {
    let p: u128 = s.iter().map(|&x| x as u128).product();
    let cu = cum_k_bounds_core(a, s);
    cu.iter().enumerate().map(|(idx, &cval)| {
        let w = 3 + 2 * idx;
        let jw = s.iter().filter(|&&x| x <= w).count();
        if jw == 0 { 0 } else {
            let l_int = eig_l_int(jw, p, t_cap);
            if l_int == 0 { cval } else { cval.min(count_lbox_total(&s[..jw], l_int, w, t_cap, p)) }
        }
    }).collect()
}
fn d0_unit(n_odd: u32, dn: u128, dd: u128, we: u32, di: u32) -> u128 {
    if n_odd >= di + we - 1 { (dn + (we + di) as u128 * dd) << (n_odd - di - (we - 1)) } else { 0 }
}
fn dedup_exact_mk_ok(ab: u128, mk: u128, n_odd: u32, dn: u128, dd: u128, m4: u128, m6: u128, d0: u128, se: u128) -> bool {
    let sc: i128 = 1i128 << n_odd;
    let (mkz, abz, dnz, ddz, d0z) = (mk as i128, ab as i128, dn as i128, dd as i128, d0 as i128);
    if mkz > 2 * sc { return false; }
    let net4 = abz + 4*ddz*mkz - 2*(dnz + 4*ddz)*sc;
    if net4 > 0 { return false; }
    let net6 = abz + 6*ddz*mkz - 2*(dnz + 6*ddz)*sc;
    if (abz - d0z)*256 + (m4 as i128)*net4*16 + (m6 as i128)*net6*4 <= dnz*sc*256 { return true; }
    if se > 0 {
        let den = 2*(dnz + 4*ddz)*sc;
        if (abz - d0z)*den + net4*(se as i128) <= dnz*sc*den { return true; }
    }
    false
}
fn det3(d0: i64, d1: i64, d2: i64, g01: i64, g02: i64, g12: i64) -> i64 {
    d0*(d1*d2 - g12*g12) - g01*(g01*d2 - g12*g02) + g02*(g01*g12 - d1*g02)
}
fn adj_sym4(d0: i64, d1: i64, d2: i64, d3: i64, g01: i64, g02: i64, g03: i64, g12: i64, g13: i64, g23: i64) -> (i64, [[i64; 4]; 4]) {
    let m = [[d0,g01,g02,g03],[g01,d1,g12,g13],[g02,g12,d2,g23],[g03,g13,g23,d3]];
    let minor3 = |r: usize, c: usize| -> i64 {
        let (mut rs, mut cs, mut ri, mut ci) = ([0;3],[0;3],0,0);
        for i in 0..4 { if i!=r { rs[ri]=i; ri+=1; } if i!=c { cs[ci]=i; ci+=1; } }
        let a=m[rs[0]][cs[0]]; let b=m[rs[0]][cs[1]]; let cc=m[rs[0]][cs[2]];
        let d=m[rs[1]][cs[0]]; let e=m[rs[1]][cs[1]]; let f=m[rs[1]][cs[2]];
        let g=m[rs[2]][cs[0]]; let h=m[rs[2]][cs[1]]; let k=m[rs[2]][cs[2]];
        a*(e*k-f*h) - b*(d*k-f*g) + cc*(d*h-e*g)
    };
    let mut adj = [[0i64;4];4];
    for r in 0..4 { for c in r..4 { let v = (if (r+c)%2==0 {1} else {-1})*minor3(r,c); adj[r][c]=v; adj[c][r]=v; } }
    (m[0][0]*adj[0][0] + m[0][1]*adj[0][1] + m[0][2]*adj[0][2] + m[0][3]*adj[0][3], adj)
}
fn adj_sym5(m: &[[i64;5];5]) -> (i128, [[i128;5];5]) {
    let minor4 = |r: usize, c: usize| -> i128 {
        let (mut rs, mut cs, mut ri, mut ci) = ([0;4],[0;4],0,0);
        for i in 0..5 { if i!=r { rs[ri]=i; ri+=1; } if i!=c { cs[ci]=i; ci+=1; } }
        let mut a = [[0i128;4];4];
        for i in 0..4 { for j in 0..4 { a[i][j] = m[rs[i]][cs[j]] as i128; } }
        let d3 = |r0:usize,r1:usize,r2:usize,c0:usize,c1:usize,c2:usize| -> i128 {
            a[r0][c0]*(a[r1][c1]*a[r2][c2]-a[r1][c2]*a[r2][c1])
            - a[r0][c1]*(a[r1][c0]*a[r2][c2]-a[r1][c2]*a[r2][c0])
            + a[r0][c2]*(a[r1][c0]*a[r2][c1]-a[r1][c1]*a[r2][c0])
        };
        a[0][0]*d3(1,2,3,1,2,3) - a[0][1]*d3(1,2,3,0,2,3) + a[0][2]*d3(1,2,3,0,1,3) - a[0][3]*d3(1,2,3,0,1,2)
    };
    let mut adj = [[0i128;5];5];
    for r in 0..5 { for c in r..5 { let v = (if (r+c)%2==0 {1i128} else {-1i128})*minor4(r,c); adj[r][c]=v; adj[c][r]=v; } }
    let mut det = 0i128;
    for j in 0..5 { det += (m[0][j] as i128)*adj[0][j]; }
    (det, adj)
}
fn check_box_k(k: usize, a: usize, s: &[usize; 6], dn: u128, dd: u128, base_m: &[u128], g: &[[i64; 6]; 6], box_b: &[i64; 6], w_scan: i64) -> bool {
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let mut d = [0i64; 6];
    for i in 0..k { d[i] = s[i] as i64; }
    let mut e4u = [0u128; 6];
    for i in 0..k {
        let cnt = s[..k].iter().filter(|&&x| x == s[i]).count();
        if s[i] <= 5 || cnt == 1 { e4u[i] = d0_unit(n_odd as u32, dn, dd, 4, s[i] as u32); }
    }
    let mut jw_for = [0usize; 5];
    for wi in 0..5 { jw_for[wi] = s.iter().filter(|&&x| x <= 3 + 2 * wi).count(); }
    let mut masks = [0u64; 5];
    let (mut m4, mut d0s) = (0u128, 0u128);
    fn rec(idx: usize, k: usize, az: bool, d: &[i64;6], g: &[[i64;6];6], box_b: &[i64;6], e4u: &[u128;6], ws: i64, jwf: &[usize;5], xv: &mut [i64;6], m4: &mut u128, d0s: &mut u128, masks: &mut [u64;5]) -> bool {
        if idx == k {
            if az { return false; }
            let (mut q, mut lnz, mut par) = (0i64, 0usize, 0i64);
            for i in 0..k {
                let xi = xv[i];
                if xi != 0 { lnz = i; }
                par += xi.abs();
                q += d[i]*xi*xi;
                for j in (i+1)..k { q += 2*g[i][j]*xi*xv[j]; }
            }
            if q <= 2 { return true; }
            if (par & 1) == 0 {
                if q == 4 {
                    *m4 += 1;
                    for i in 0..k { if (0..k).map(|j| g[i][j]*xv[j]).sum::<i64>() != 0 { *d0s += e4u[i]; } }
                }
                return false;
            }
            if q > ws { return false; }
            if q < d[lnz] { return true; }
            let mut bit = 0u32;
            for i in 0..k { if (xv[i].abs() & 1) == 1 { bit |= 1u32 << i; } }
            let mb = 1u64 << bit;
            for wi in 0..5 {
                let w = (3 + 2 * wi) as i64;
                if w <= ws && q <= w && lnz < jwf[wi] { masks[wi] |= mb; }
            }
            return false;
        }
        let lo = if az { if idx + 1 == k { 1 } else { 0 } } else { -box_b[idx] };
        for x in lo..=box_b[idx] {
            xv[idx] = x;
            if rec(idx+1, k, az && x == 0, d, g, box_b, e4u, ws, jwf, xv, m4, d0s, masks) { return true; }
        }
        xv[idx] = 0;
        false
    }
    let mut xv = [0i64; 6];
    if rec(0, k, true, &d, g, box_b, &e4u, w_scan, &jw_for, &mut xv, &mut m4, &mut d0s, &mut masks) { return true; }
    let mut m_cur = base_m.to_vec();
    for wi in 0..5 {
        let w = 3 + 2 * wi;
        if w > n_odd || (w as i64) > w_scan { continue; }
        if jw_for[wi] <= k { m_cur[wi] = m_cur[wi].min(2 * (masks[wi].count_ones() as u128)); }
    }
    let m6_extra = if k >= 3 && s[0] == 3 && s[1] == 3 && s[2] == 3 && g[0][1] == 0 && g[0][2] == 0 && g[1][2] == 0 { 4 } else { 0 };
    let se_agg = if k >= 3 && s[0] == 3 && s[1] == 3 && s[2] == 3 {
        if m_cur[0] >= 8 { (3 * dn + 10 * dd) << (n_odd - 3) } else { (dn + 4 * dd) << (n_odd - 3) }
    } else { 0 };
    let ab = abel_sum_int(n_odd, dn, dd, &m_cur);
    let mk = abel_m_int(n_odd, &m_cur);
    dedup_exact_mk_ok(ab, mk, n_odd as u32, dn, dd, m4, m6_extra, d0s, se_agg)
}

fn solve_full_v7(a: usize, s: [usize; 6], t_cap: u128, dn: u128, max_nodes: u64) -> (&'static str, u64, f64) {
    let t0 = Instant::now();
    let d: [i64; 6] = [s[0] as i64, s[1] as i64, s[2] as i64, s[3] as i64, s[4] as i64, s[5] as i64];
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let base_m = base_m_vec(a, &s, t_cap);
    let det6_min = (t_cap + 1) as i64;
    let det5_min = (det6_min + d[5] - 1) / d[5];
    let det4_min = (det5_min + d[4] - 1) / d[4];
    let det3_min = (det4_min + d[3] - 1) / d[3];
    let (b01,b02,b12) = (bnd_of(d[0],d[1]), bnd_of(d[0],d[2]), bnd_of(d[1],d[2]));
    let (b03,b13,b23) = (bnd_of(d[0],d[3]), bnd_of(d[1],d[3]), bnd_of(d[2],d[3]));
    let (b04,b14,b24,b34) = (bnd_of(d[0],d[4]), bnd_of(d[1],d[4]), bnd_of(d[2],d[4]), bnd_of(d[3],d[4]));
    let (b05,b15,b25,b35,b45) = (bnd_of(d[0],d[5]), bnd_of(d[1],d[5]), bnd_of(d[2],d[5]), bnd_of(d[3],d[5]), bnd_of(d[4],d[5]));
    let (sym01, sym12, sym23, sym34, sym45) = (d[0]==d[1], d[1]==d[2], d[2]==d[3], d[3]==d[4], d[4]==d[5]);
    let w_scan_for = |k: usize| -> i64 {
        let mut best = 0i64;
        for w in [3usize, 5, 7, 9, 11] {
            if w <= n_odd && s.iter().filter(|&&x| x <= w).count() <= k { best = w as i64; }
        }
        best
    };
    let (w3, w4, w5, w6) = (w_scan_for(3).min(9), w_scan_for(4).min(9), w_scan_for(5).min(9), w_scan_for(6).min(11));
    let mut nodes = 0u64;
    let (mut hit_g4, mut hit_g5, mut hit_g6) = (false, false, false);
    for g01 in 0..=b01 {
        let c22_3 = d[0]*d[1] - g01*g01;
        if c22_3 <= 0 || c22_3*d[2] < det3_min { continue; }
        for g02 in (if sym12 { g01 } else { 0 })..=b02 {
            let c11_3 = d[0]*d[2] - g02*g02;
            if c11_3 <= 0 || c11_3*d[1] < det3_min { continue; }
            for g12 in (if g01 == 0 { 0 } else { -b12 })..=b12 {
                if sym01 && g12.abs() > g02 { continue; }
                let c00_3 = d[1]*d[2] - g12*g12;
                if c00_3 <= 0 || c00_3*d[0] < det3_min { continue; }
                let det3v = det3(d[0], d[1], d[2], g01, g02, g12);
                if det3v < det3_min { continue; }
                if w3 >= d[2] {
                    let mut g = [[0i64;6];6];
                    g[0][0]=d[0]; g[1][1]=d[1]; g[2][2]=d[2];
                    g[0][1]=g01; g[1][0]=g01; g[0][2]=g02; g[2][0]=g02; g[1][2]=g12; g[2][1]=g12;
                    let box3 = [isqrt((w3 as u128*c00_3 as u128)/det3v as u128) as i64, isqrt((w3 as u128*c11_3 as u128)/det3v as u128) as i64, isqrt((w3 as u128*c22_3 as u128)/det3v as u128) as i64, 0,0,0];
                    if check_box_k(3, a, &s, dn, DDEN, &base_m, &g, &box3, w3) { continue; }
                }
                hit_g4 = true;
                for g03 in (if sym23 { g02 } else { 0 })..=b03 {
                    for g13 in -b13..=b13 {
                        if sym23 && g03 == g02 && g13 < g12 { continue; }
                        let c22 = det3(d[0], d[1], d[3], g01, g03, g13);
                        if c22 <= 0 || c22*d[2] < det4_min { continue; }
                        for g23 in -b23..=b23 {
                            let (det4, adj4) = adj_sym4(d[0],d[1],d[2],d[3],g01,g02,g03,g12,g13,g23);
                            if det4 < det4_min || adj4[0][0]<=0 || adj4[1][1]<=0 || adj4[2][2]<=0 || adj4[3][3]<=0 { continue; }
                            if adj4[0][0]*d[0]<det4_min || adj4[1][1]*d[1]<det4_min || adj4[2][2]*d[2]<det4_min { continue; }
                            if w4 >= d[3] {
                                let mut g = [[0i64;6];6];
                                let r4 = [[d[0],g01,g02,g03],[g01,d[1],g12,g13],[g02,g12,d[2],g23],[g03,g13,g23,d[3]]];
                                for i in 0..4 { for j in 0..4 { g[i][j]=r4[i][j]; } }
                                let box4 = [
                                    isqrt((w4 as u128*adj4[0][0] as u128)/det4 as u128) as i64,
                                    isqrt((w4 as u128*adj4[1][1] as u128)/det4 as u128) as i64,
                                    isqrt((w4 as u128*adj4[2][2] as u128)/det4 as u128) as i64,
                                    isqrt((w4 as u128*adj4[3][3] as u128)/det4 as u128) as i64, 0,0,
                                ];
                                if check_box_k(4, a, &s, dn, DDEN, &base_m, &g, &box4, w4) { continue; }
                            }
                            if s[5] <= 7 { return ("BRANCH_A", nodes, t0.elapsed().as_secs_f64()); }
                            hit_g5 = true;
                            let q_lim = d[4]*det4 - det5_min;
                            for g04 in (if sym34 { g03 } else { 0 })..=b04 {
                                if d[0]*d[4] - g04*g04 <= 0 { continue; }
                                for g14 in -b14..=b14 {
                                    if sym34 && g04 == g03 && g14 < g13 { continue; }
                                    let c23 = det3(d[0], d[1], d[4], g01, g04, g14);
                                    if c23 <= 0 || c23*d[2]*d[3] < det5_min { continue; }
                                    for g24 in -b24..=b24 {
                                        if sym34 && g04 == g03 && g14 == g13 && g24 < g23 { continue; }
                                        for g34 in -b34..=b34 {
                                            let v = [g04,g14,g24,g34];
                                            let mut q4 = 0i64;
                                            for i in 0..4 { q4 += adj4[i][i]*v[i]*v[i]; for j in (i+1)..4 { q4 += 2*adj4[i][j]*v[i]*v[j]; } }
                                            if q4 > q_lim { continue; }
                                            let m5 = [[d[0],g01,g02,g03,g04],[g01,d[1],g12,g13,g14],[g02,g12,d[2],g23,g24],[g03,g13,g23,d[3],g34],[g04,g14,g24,g34,d[4]]];
                                            let (det5, adj5) = adj_sym5(&m5);
                                            if det5 < (det5_min as i128) || adj5[0][0]<=0 || adj5[1][1]<=0 || adj5[2][2]<=0 || adj5[3][3]<=0 || adj5[4][4]<=0 { continue; }
                                            if w5 >= d[4] {
                                                let mut g = [[0i64;6];6];
                                                for i in 0..5 { for j in 0..5 { g[i][j]=m5[i][j]; } }
                                                let box5 = [
                                                    isqrt((w5 as u128*adj5[0][0] as u128)/det5 as u128) as i64,
                                                    isqrt((w5 as u128*adj5[1][1] as u128)/det5 as u128) as i64,
                                                    isqrt((w5 as u128*adj5[2][2] as u128)/det5 as u128) as i64,
                                                    isqrt((w5 as u128*adj5[3][3] as u128)/det5 as u128) as i64,
                                                    isqrt((w5 as u128*adj5[4][4] as u128)/det5 as u128) as i64, 0,
                                                ];
                                                if check_box_k(5, a, &s, dn, DDEN, &base_m, &g, &box5, w5) { continue; }
                                            }
                                            hit_g6 = true;
                                            let q6_lim = (d[5] as i128)*det5 - (det6_min as i128);
                                            for g05 in (if sym45 { g04 } else { 0 })..=b05 {
                                                for g15 in -b15..=b15 {
                                                    if sym45 && g05 == g04 && g15 < g14 { continue; }
                                                    for g25 in -b25..=b25 {
                                                        if sym45 && g05 == g04 && g15 == g14 && g25 < g24 { continue; }
                                                        for g35 in -b35..=b35 {
                                                            if sym45 && g05 == g04 && g15 == g14 && g25 == g24 && g35 < g34 { continue; }
                                                            for g45 in -b45..=b45 {
                                                                nodes += 1;
                                                                if nodes > max_nodes { return ("CAP_G6", nodes, t0.elapsed().as_secs_f64()); }
                                                                let u = [g05 as i128, g15 as i128, g25 as i128, g35 as i128, g45 as i128];
                                                                let mut q5 = 0i128;
                                                                for i in 0..5 { q5 += adj5[i][i]*u[i]*u[i]; for j in (i+1)..5 { q5 += 2*adj5[i][j]*u[i]*u[j]; } }
                                                                if q5 > q6_lim { continue; }
                                                                let det6 = (d[5] as i128)*det5 - q5;
                                                                if det6 < (det6_min as i128) { continue; }
                                                                let mut au = [0i128; 5];
                                                                for i in 0..5 { for j in 0..5 { au[i] += adj5[i][j]*u[j]; } }
                                                                let mut box6 = [0i64; 6];
                                                                let mut ok_pd = true;
                                                                for i in 0..5 {
                                                                    let adj6_ii = (adj5[i][i]*det6 + au[i]*au[i]) / det5;
                                                                    if adj6_ii <= 0 { ok_pd = false; break; }
                                                                    box6[i] = isqrt((w6 as u128*adj6_ii as u128)/det6 as u128) as i64;
                                                                }
                                                                if !ok_pd { continue; }
                                                                box6[5] = isqrt((w6 as u128*det5 as u128)/det6 as u128) as i64;
                                                                let mut g = [[0i64;6];6];
                                                                for i in 0..5 { for j in 0..5 { g[i][j]=m5[i][j]; } }
                                                                g[0][5]=g05; g[5][0]=g05; g[1][5]=g15; g[5][1]=g15;
                                                                g[2][5]=g25; g[5][2]=g25; g[3][5]=g35; g[5][3]=g35;
                                                                g[4][5]=g45; g[5][4]=g45; g[5][5]=d[5];
                                                                if !check_box_k(6, a, &s, dn, DDEN, &base_m, &g, &box6, w6) {
                                                                    return ("SURV_G6", nodes, t0.elapsed().as_secs_f64());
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
    let tag = if hit_g6 { "REFUTED_G6" } else if hit_g5 { "G5" } else if hit_g4 { "G4" } else { "G3" };
    (tag, nodes, t0.elapsed().as_secs_f64())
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

fn run_part_a() {
    println!("=========================================================================");
    println!("PART A: Complete ALL-PROFILES SpecConeV7 (G_6 incl. FAIL_G5 -> G_6) Scan");
    println!("=========================================================================\n");
    for &(lbl, n, a, cur, slope, ts) in &[
        ("k=19 r=6 a=10 (cur 15999)", 18usize, 10usize, 15999u128, 9.0_f64, &[15500u128, 15050, 14500][..]),
        ("k=19 r=6 a=11 (cur 18799)", 18, 11, 18799, 9.0, &[17500, 17000][..]),
        ("k=19 r=6 a=12 (cur 22200)", 18, 12, 22200, 9.0, &[21000, 20000][..]),
        ("k=20 r=6 a=10 (cur 12699)", 19, 10, 12699, 9.5, &[12650, 12000][..]),
        ("k=21 r=6 a=10 (cur 12699)", 20, 10, 12699, 10.0, &[12650, 12000][..]),
    ] {
        let dn = dnum_of(n);
        let n_odd = if a % 2 == 1 { a } else { a - 1 };
        let rhs = dn << n_odd;
        let profs = gen_profiles(a);
        println!("=== {} ===", lbl);
        for &t_cap in ts {
            let t0 = Instant::now();
            let dnat = slope * ((t_cap as f64) / (cur as f64)).ln();
            let (mut n_v1, mut n_g345, mut n_ba, mut n_g6_ok, mut n_4t) = (0, 0, 0, 0, 0);
            let mut bad = Vec::new();
            let mut g6_list = Vec::new();
            for &s in &profs {
                let p: u128 = s.iter().map(|&x| x as u128).product();
                if p <= t_cap { continue; }
                if a % 2 == 1 && s[4] == a { continue; }
                let cu = cum_k_bounds_core(a, &s);
                if abel_sum_int(n_odd, dn, DDEN, &cu) <= rhs { continue; }
                let bm = base_m_vec(a, &s, t_cap);
                if abel_sum_int(n_odd, dn, DDEN, &bm) <= rhs { continue; }
                n_v1 += 1;
                if 4 * t_cap < p { n_4t += 1; }
                let (st, nd, dt) = solve_full_v7(a, s, t_cap, dn, 150_000_000);
                match st {
                    "G3" | "G4" | "G5" => n_g345 += 1,
                    "BRANCH_A" => n_ba += 1,
                    "REFUTED_G6" => { n_g6_ok += 1; g6_list.push((s, nd, dt)); }
                    _ => bad.push((s, st, nd, dt)),
                }
            }
            println!("  T={:5} ({:+6.3} nats) | V1={:2} [G3..5={:2} bA={:2} G6_OK={:2} BAD={} (4T<p={})] | dt={:.2}s",
                t_cap, dnat, n_v1, n_g345, n_ba, n_g6_ok, bad.len(), n_4t, t0.elapsed().as_secs_f64());
            for (s, nd, dt) in &g6_list {
                println!("      G6_OK {:?} (nodes={:>9}, {:.2}s)", s, nd, dt);
            }
            for (s, st, nd, dt) in &bad {
                println!("      BAD   {:?} -> {} (nodes={:>9}, {:.2}s)", s, st, nd, dt);
            }
        }
        println!();
    }
}

// ============================================================================
// PART B: k = 21 Boost Winner Matrix (TRUE Antitone HKZ-5/8 + Q_cut + Prefix-prod + dB=0.25!)
// ============================================================================

fn pav_geom_rho(fs: &[f64], rho: f64) -> Vec<f64> {
    let m = fs.len();
    let mut blks: Vec<(usize, usize, f64)> = Vec::with_capacity(m);
    for (i, &fi) in fs.iter().enumerate() {
        let df = if i == 0 { fi } else { fi - fs[i - 1] };
        blks.push((i, i, df.max(1e-18)));
        while blks.len() >= 2 {
            let nb = blks.len();
            let (s1, e1, d1) = blks[nb - 2];
            let (s2, e2, d2) = blks[nb - 1];
            if d2 / ((e2 - s2 + 1) as f64) < rho * d1 / ((e1 - s1 + 1) as f64) {
                blks.pop(); blks.pop();
                blks.push((s1, e2, d1 + d2));
            } else { break; }
        }
    }
    let mut out = vec![0.0; m];
    let mut acc = 0.0;
    for (s, e, d) in blks {
        let step = d / ((e - s + 1) as f64);
        for i in s..=e { acc += step; out[i] = acc; }
    }
    out
}

fn eval_lp_with_log_c(fs_raw: &[f64], log_c: &[f64]) -> f64 {
    let m = fs_raw.len();
    let mut cands = vec![fs_raw.to_vec()];
    for &rho in &[1.0, 0.98, 0.95, 0.90, 0.85, 0.793] {
        let g = pav_geom_rho(fs_raw, rho);
        cands.push((0..m).map(|j| fs_raw[j].min(g[j])).collect());
    }
    let mut best_lp = -1e18_f64;
    let mut log_ps = vec![0.0_f64; m];
    for cand in &cands {
        let mut ok = true;
        for j in 0..m { if cand[j] <= (if j > 0 { cand[j - 1] } else { 0.0 }) + 1e-15 { ok = false; break; } }
        if !ok { continue; }
        for b in 0..m {
            let mut best_b = 1e18_f64;
            for a in 0..=b {
                let prev_f = if a > 0 { cand[a - 1] } else { 0.0 };
                let prev_lp = if a > 0 { log_ps[a - 1] } else { 0.0 };
                let l = b - a + 1;
                let val = prev_lp + (l as f64) * (cand[b] - prev_f).ln() - log_c[l];
                if val < best_b { best_b = val; }
            }
            log_ps[b] = best_b;
        }
        if log_ps[m - 1] > best_lp { best_lp = log_ps[m - 1]; }
    }
    best_lp
}

fn eval_min_mout_general(n: usize, mu: f64) -> (f64, f64) {
    let nf = n as f64;
    let t_in = if mu <= 0.0 || mu * 3.75 <= 8.0 { 1.0 } else {
        let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
        for _ in 0..50 {
            let mid = 0.5 * (lo + hi);
            let op = 1.0 + mid;
            if mu * mid.powi(8) * (8.0 + 7.0 * mid) / (op * op) <= 8.0 { lo = mid; } else { hi = mid; }
        }
        0.5 * (lo + hi)
    };
    let lmi = 8.0 * t_in.ln() - mu * t_in.powi(8) / (1.0 + t_in);
    let nm8 = (n - 8) as f64;
    let t_out = if nm8 + mu * 7.5 <= 8.0 { 1.0 } else {
        let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
        for _ in 0..50 {
            let mid = 0.5 * (lo + hi);
            if nm8 * mid + mu * mid.powi(8) * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0 { lo = mid; } else { hi = mid; }
        }
        0.5 * (lo + hi)
    };
    let lmo = 8.0 * t_out.ln() - nf * (1.0 + t_out).ln() - mu * t_out.powi(8) / (1.0 + t_out);
    (lmi, lmo)
}

fn eval_min_mout_qgamma(n: usize, mu: f64, gamma: f64) -> (f64, f64) {
    let nf = n as f64;
    let (mut lmi, mut lmo) = (-1e300_f64, -1e300_f64);
    for i in 1..=1200 {
        let t = (i as f64) / 1200.0;
        let w = t.powi(8) / (1.0 + t);
        let l1t = (1.0 + t).ln();
        let base = 8.0 * t.ln() - mu * w;
        let v1 = base + gamma * l1t;
        let v2 = base - (nf - gamma) * l1t;
        if v1 > lmi { lmi = v1; }
        if v2 > lmo { lmo = v2; }
    }
    (lmi, lmo)
}

fn get_qcut_table_n20() -> &'static Vec<(f64, f64, f64, f64, f64, f64)> {
    static TAB: OnceLock<Vec<(f64, f64, f64, f64, f64, f64)>> = OnceLock::new();
    TAB.get_or_init(|| {
        let mut out = Vec::new();
        for &gamma in &[1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 8.0, 10.0, 12.0, 15.0] {
            for &mu in &[0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 5.0, 6.0, 8.0, 10.0] {
                let (lmi0, lmo0) = eval_min_mout_general(20, mu);
                let (lmig, lmog) = eval_min_mout_qgamma(20, mu, gamma);
                out.push((gamma, mu, lmi0, lmo0, lmig, lmog));
            }
        }
        out
    })
}

fn get_e_vals_n20() -> &'static Vec<(f64, f64, f64)> {
    static EV: OnceLock<Vec<(f64, f64, f64)>> = OnceLock::new();
    EV.get_or_init(|| {
        let e_grid = [0.0, 0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0, 6.0, 8.0, 12.0, 16.0, 24.0];
        e_grid.iter().map(|&m| { let (a, b) = eval_min_mout_general(20, m); (m, a, b) }).collect()
    })
}

fn get_c_vals_n20() -> &'static Vec<(f64, f64, f64)> {
    static CV: OnceLock<Vec<(f64, f64, f64)>> = OnceLock::new();
    CV.get_or_init(|| {
        let mut out = vec![(0.0, eval_min_mout_general(20, 0.0).0, eval_min_mout_general(20, 0.0).1)];
        for p in -6..75 {
            let mu = 10.0_f64.powf((p as f64) * 0.25);
            let (a, b) = eval_min_mout_general(20, mu);
            out.push((mu, a, b));
        }
        out
    })
}

fn eval_coupled_fast_n20(k: usize, r_rank: usize, w_lo: f64, w_hi: f64, rho: f64, ll_cur: f64) -> f64 {
    let n = 20usize;
    let e = n - k;
    let nf = 20.0_f64;
    let lw_lo = w_lo.ln();
    let lw_hi = w_hi.ln();
    let n_log2 = nf * std::f64::consts::LN_2;
    let rc_lo = r_rank.saturating_sub(e);
    let rc_hi = r_rank.min(k);
    let e_vals = get_e_vals_n20();
    let c_vals = get_c_vals_n20();
    let mut best = f64::INFINITY;
    for &(mu_e, lmi_e, lmo_e) in e_vals {
        for &(mu_c, lmi_c, lmo_c) in c_vals {
            if mu_c < mu_e { continue; }
            let alpha_w = (mu_c - mu_e) * rho + mu_e;
            let end_log = (alpha_w * w_lo - 0.5 * mu_e - nf * lw_lo)
                .max(alpha_w * w_hi - 0.5 * mu_e - nf * lw_hi);
            let mut worst_rc = -1e300_f64;
            for r_c in rc_lo..=rc_hi {
                let r_e = r_rank - r_c;
                let pc = end_log + (r_c as f64) * lmi_c + ((k - r_c) as f64) * lmo_c;
                let bi = if r_e >= 1 { pc + ((r_e - 1) as f64) * lmi_e + ((e - r_e) as f64) * lmo_e } else { -1e300 };
                let bo = if r_e + 1 <= e { -n_log2 + pc + (r_e as f64) * lmi_e + ((e - 1 - r_e) as f64) * lmo_e } else { -1e300 };
                let v = bi.max(bo);
                if v > worst_rc { worst_rc = v; }
            }
            if worst_rc < best { best = worst_rc; }
        }
    }
    0.5 * (best + nf * ll_cur)
}

fn best_q_cut_n20(r_rank: usize, j: usize, w_lo: f64, w_hi: f64, ll_cur: f64, b_round: f64) -> f64 {
    let n = 20usize;
    let nf = 20.0_f64;
    let target_log = 2.0 * (b_round - 0.01) - nf * ll_cur;
    let lw_lo = w_lo.ln();
    let lw_hi = w_hi.ln();
    let ln2 = std::f64::consts::LN_2;
    let mut best_log_qcut = f64::INFINITY;
    for &(gamma, mu, lmi0, lmo0, lmig, lmog) in get_qcut_table_n20() {
        let end_log = (mu * (w_lo - 0.5) - nf * lw_lo).max(mu * (w_hi - 0.5) - nf * lw_hi);
        let mut worst = -1e300_f64;
        for r_cb in (r_rank + j).saturating_sub(n)..=r_rank.min(j) {
            let (n11, n10, n01, n00) = (r_cb, r_rank - r_cb, j - r_cb, n - r_rank - j + r_cb);
            for &(cnt, (c11, c10, c01, c00), k0_term) in &[
                (n11, (n11.saturating_sub(1), n10, n01, n00), gamma * ln2),
                (n10, (n11, n10.saturating_sub(1), n01, n00), 0.0),
                (n01, (n11, n10, n01.saturating_sub(1), n00), -(nf - gamma) * ln2),
                (n00, (n11, n10, n01, n00.saturating_sub(1)), -nf * ln2),
            ] {
                if cnt == 0 { continue; }
                let val = end_log + k0_term + (c11 as f64)*lmig + (c10 as f64)*lmi0 + (c01 as f64)*lmog + (c00 as f64)*lmo0;
                if val > worst { worst = val; }
            }
        }
        let lqc = (worst - target_log) / gamma;
        if lqc < best_log_qcut { best_log_qcut = lqc; }
    }
    best_log_qcut.exp()
}

fn log_prod_t_bound(j: usize, fv: f64, f_cur: &[f64], mode: PoolMode, use_prefix: bool) -> f64 {
    let eta_log = |len: usize| match mode {
        PoolMode::Hkz3 => 0.0,
        PoolMode::Vor2D => ((len / 2) as f64) * (27.0_f64 / 16.0).ln(),
    };
    let mut best = eta_log(j) + (j as f64) * (fv / (j as f64)).ln();
    if !use_prefix { return best; }
    for l in 1..j {
        let fl = f_cur[l - 1];
        if mode == PoolMode::Hkz3 {
            if fl >= fv { return -1e30; }
            if fl / (l as f64) > fv / (j as f64) {
                let cand = (l as f64)*(fl/(l as f64)).ln() + ((j-l) as f64)*((fv-fl)/((j-l) as f64)).ln();
                if cand < best { best = cand; }
            }
        } else {
            let c1 = if fl >= fv { -1e30 } else if fl/(l as f64) > fv/(j as f64) {
                eta_log(l) + (l as f64)*(fl/(l as f64)).ln() + eta_log(j-l) + ((j-l) as f64)*((fv-fl)/((j-l) as f64)).ln()
            } else { eta_log(l) + eta_log(j-l) + (j as f64)*(fv/(j as f64)).ln() };
            let c2 = if l == 1 { eta_log(j) + (j as f64)*(fv/(j as f64)).ln() } else {
                let flm1 = f_cur[l - 2];
                let (l1, l2) = (l - 1, j - l + 1);
                if flm1 >= fv { -1e30 } else if flm1/(l1 as f64) > fv/(j as f64) {
                    eta_log(l1) + (l1 as f64)*(flm1/(l1 as f64)).ln() + eta_log(l2) + (l2 as f64)*((fv-flm1)/(l2 as f64)).ln()
                } else { eta_log(l1) + eta_log(l2) + (j as f64)*(fv/(j as f64)).ln() }
            };
            let cand = c1.max(c2);
            if cand < best { best = cand; }
        }
    }
    best
}

/// Exact TRUE Antitone excess tables `ln(C_L) - L ln(L)` from `probe_hkz_true_consts` Section 6.1!
fn make_log_c_table(excess: &[f64; 17]) -> Vec<f64> {
    (0..=16).map(|l| if l <= 1 { 0.0 } else { (l as f64) * (l as f64).ln() + excess[l] }).collect()
}

#[allow(clippy::too_many_arguments)]
fn sim_boost_fast(
    mode: PoolMode,
    log_c_hkz: &[f64],
    use_qcut: bool,
    use_prefix: bool,
    s_max: usize,
    d_cell: u128,
    h_val: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    fcap_q: &[BigRat],
    b_prior_f: f64,
    b_round_f: f64,
    log_nq_eff: f64,
    subset_dmax: &[u64],
) -> f64 {
    let n = 20usize;
    let r_rank = 6usize;
    let m = 13usize;
    let log_d = (d_cell as f64).ln();
    let log_h = h_val.log_abs_f64();
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let fcap_f: Vec<f64> = fcap_q.iter().map(|v| v.to_f64()).collect();
    let mut f_cur: Vec<f64> = (1..=m).map(|j| fcap_f[j - 1].min(stage0_fj_q(n, j).to_f64())).collect();
    let eval_lp = |fs: &[f64]| -> f64 {
        if mode == PoolMode::Vor2D {
            eval_pooling_log_plast_mode(fs, true, true)
        } else {
            eval_lp_with_log_c(fs, log_c_hkz)
        }
    };
    let mut lp = eval_lp(&f_cur);
    let mut b_cur = 0.5 * 20.0 * (log_d - log_h - lp);
    let mut ll_cur = log_d - lp;
    let mut b_pdd = b_cur.min(b_prior_f);
    if b_cur <= b_round_f - 0.1 { return b_cur; }

    for _iter in 0..25 {
        let qcuts: Vec<f64> = (0..=m).map(|j| {
            let qs = q_prod_cap_w_quartic_f(256, w_hi_f, j);
            if use_qcut && j > 0 { qs.min(best_q_cut_n20(r_rank, j, w_lo_f, w_hi_f, ll_cur, b_round_f)) } else { qs }
        }).collect();
        let mut f_nxt = f_cur.clone();
        let mut moved = false;
        for j_idx in 0..m {
            let j = j_idx + 1;
            if f_cur[j_idx] >= fcap_f[j_idx] - 1e-12 { continue; }
            let k_max = if s_max < j { n - j - 1 } else { n - j };
            let log_q = qcuts[j].ln();
            let ok_all = |fv: f64| -> bool {
                for kk in 2..=k_max {
                    let gap_k = 1.0 / ((kk + 1) as f64) - 1.0 / 21.0;
                    if 0.5 * fv <= gap_k * gap_k + 1e-15 { continue; }
                    if t3w_boost_sharp_f(20, kk as i32, true, w_hi_f, w_hi_f, fv * 0.999, &[0.2, 0.5, 1.0, 2.0], &[0.05, 0.2, 1.0, 2.0]) { continue; }
                    let log_th2 = log_q + log_prod_t_bound(j, fv, &f_cur, mode, use_prefix);
                    let e = n - kk;
                    let try_d = |d_cap: u128| -> bool {
                        if d_cap == 0 { return true; }
                        let lr = 2.0 * (d_cap as f64).ln() + log_th2;
                        if lr >= -1e-4 { return false; }
                        let rho = lr.exp();
                        let x_max = rho * w_hi_f;
                        if (1.0 - rho) * w_lo_f > 0.5 * (e as f64) + 1e-9 { return true; }
                        if q_quartic_of_w_up_f64(256, x_max.min(0.5)) * (0.25 * fv) <= gap_k * gap_k - 1e-12 { return true; }
                        if t3w_boost_sharp_f(20, kk as i32, true, w_hi_f, x_max * 0.995, fv * 0.999, &[0.2, 0.5, 1.0, 2.0], &[0.05, 0.2, 1.0, 2.0]) { return true; }
                        let a_ok = x_max < 0.5 || t3w_boost_branch_a_sharp_f(20, kk as i32, true, w_hi_f, x_max * 0.995, fv * 0.999, &[0.2, 0.5, 1.0, 2.0]);
                        if !a_ok { return false; }
                        if t3w_boost_branch_b_range_f(20, kk as i32, true, w_hi_f, 0.0, x_max * 0.995, fv * 0.999, &[0.05, 0.2, 1.0, 2.0]) { return true; }
                        eval_coupled_fast_n20(kk, r_rank, w_lo_f, w_hi_f, rho, ll_cur) < b_round_f - 0.008
                    };
                    let mut closed = e < subset_dmax.len() && try_d(subset_dmax[e] as u128);
                    if !closed {
                        let g_p: u128 = if b_pdd <= log_nq_eff { 2 } else {
                            let ea = (b_pdd + 0.03 - log_nq_eff) / ((kk - 1) as f64);
                            if ea > 80.0 { u128::MAX } else { ((ea.exp().floor() as u128) + 1).max(2) }
                        };
                        if g_p < u128::MAX && try_d(g_p - 1) { closed = true; }
                    }
                    if !closed { return false; }
                }
                true
            };
            if ok_all(fcap_f[j_idx]) {
                f_nxt[j_idx] = fcap_f[j_idx];
                moved = true;
            } else {
                let (mut lo, mut hi) = (f_cur[j_idx], fcap_f[j_idx]);
                for _ in 0..12 {
                    let mid = 0.5 * (lo + hi);
                    if ok_all(mid) { lo = mid; } else { hi = mid; }
                }
                if lo > f_cur[j_idx] * 1.0001 { f_nxt[j_idx] = lo; moved = true; }
            }
        }
        if !moved { break; }
        f_cur = f_nxt;
        lp = eval_lp(&f_cur);
        let b_new = 0.5 * 20.0 * (log_d - log_h - lp);
        ll_cur = log_d - lp;
        b_pdd = b_new.min(b_prior_f);
        if b_new <= b_round_f - 0.1 { return b_new; }
        if b_cur - b_new < 1e-4 { b_cur = b_new; break; }
        b_cur = b_new;
    }
    b_cur
}

fn find_min_bt_fast(
    log_c_hkz: &[f64],
    use_qcut: bool,
    use_prefix: bool,
    s_max: usize,
    d_cell: u128,
    h_val: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    fcap_q: &[BigRat],
    subset_dmax: &[u64],
    step_b: f64,
) -> f64 {
    let closes_at = |b_tgt: f64| -> bool {
        let log_nq_eff = b_tgt - 0.05;
        let mut b_prior = 874.0_f64;
        let mut b_round = 874.0 - step_b;
        while b_round >= 867.999 {
            let bv = sim_boost_fast(PoolMode::Vor2D, log_c_hkz, use_qcut, use_prefix, s_max, d_cell, h_val, w_lo, w_hi, fcap_q, b_prior, b_round, log_nq_eff, subset_dmax);
            if bv > b_round - 0.1 + 1e-6 {
                let bh = sim_boost_fast(PoolMode::Hkz3, log_c_hkz, use_qcut, use_prefix, s_max, d_cell, h_val, w_lo, w_hi, fcap_q, b_prior, b_round, log_nq_eff, subset_dmax);
                if bh > b_round - 0.1 + 1e-6 { return false; }
            }
            b_prior = b_round;
            b_round -= step_b;
        }
        true
    };
    let (mut lo, mut hi) = (694.0_f64, 699.5_f64);
    for _ in 0..9 {
        let mid = 0.5 * (lo + hi);
        if closes_at(mid) { hi = mid; } else { lo = mid; }
    }
    hi
}

fn run_part_b() {
    println!("=========================================================================");
    println!("PART B: k = 21 Boost TRUE Antitone HKZ-5/6/8 + Q_cut + Prefix-prod Matrix");
    println!("=========================================================================\n");
    let cfg = KConfig::for_k(21).unwrap();
    let n = cfg.n;
    let calc = synthesize_calc_table_for_n(n);
    let get_hf = |wl: &BigRat, wh: &BigRat, sm: usize| -> (BigRat, Vec<BigRat>) {
        let hw = compute_best_hw_all_ranks(n, &[6], wl, wh, &calc, None);
        let four = BigRat::from_int(4);
        let fcap: Vec<BigRat> = (1..=13).map(|j| {
            let (rad, _) = synthesize_rpp_level_tang_bounded(n, j, (j-1).min(sm), 0, wl, wh, &BigRat::zero(), 10_000);
            four.mul(&rad.sq())
        }).collect();
        (hw[0].h_val.clone(), fcap)
    };

    // Exact TRUE Antitone excess tables from probe_hkz_true_consts Section 6.1:
    let ex_hkz3: [f64; 17] = [0.0, 0.0, 0.02062, 0.05961, 0.14345, 0.27533, 0.47380, 0.74659, 1.10724, 1.56481, 2.13001, 2.81152, 3.61810, 4.55744, 5.63679, 6.86266, 8.24105];
    let ex_hkz5: [f64; 17] = [0.0, 0.0, 0.02062, 0.05961, 0.13815, 0.24150, 0.40680, 0.63350, 0.93200, 1.30560, 1.77150, 2.33350, 2.99900, 3.77450, 4.66850, 5.68550, 6.83100];
    let ex_hkz6: [f64; 17] = [0.0, 0.0, 0.02062, 0.05961, 0.13815, 0.24150, 0.39100, 0.61060, 0.89880, 1.26450, 1.71000, 2.24960, 2.89300, 3.64300, 4.50600, 5.48750, 6.59450];
    let ex_hkz8: [f64; 17] = [0.0, 0.0, 0.02062, 0.05961, 0.13815, 0.24150, 0.39100, 0.58650, 0.84760, 1.19420, 1.62260, 2.13400, 2.73920, 3.44480, 4.25880, 5.18880, 6.23950];
    let lc3 = make_log_c_table(&ex_hkz3);
    let lc5 = make_log_c_table(&ex_hkz5);
    let lc6 = make_log_c_table(&ex_hkz6);
    let lc8 = make_log_c_table(&ex_hkz8);

    let slices = [
        ("10a [2.55,2.82]", r(255, 100), r(282, 100)),
        ("11a [3.10,3.45]", r(310, 100), r(345, 100)),
        ("10q4[2.96,3.10]", r(296, 100), r(310, 100)),
        ("11q1[3.10,3.27]", r(310, 100), r(327, 100)),
        ("mic [3.05,3.09]", r(305, 100), r(309, 100)),
    ];
    let hfs: Vec<(BigRat, Vec<BigRat>)> = slices.iter().map(|(_, wl, wh)| get_hf(wl, wh, 0)).collect();

    println!("  Cell: r=6, a=20, d=23105, s_max=0 (BaseLcm-PDD)");
    println!("  {:<36} | {:>7} {:>7} | {:>7} {:>7} | {:>7}", "Lever (dB=0.5 / dB=0.25)", "10a .5", "11a .5", "10q4.25", "11q1.25", "mic .25");
    for &(lbl, lc, uq, up) in &[
        ("0. Stock N3-W4 (HKZ-3)",               &lc3, false, false),
        ("1. Q_cut + PrefixProd (HKZ-3)",        &lc3, true,  true),
        ("2. TRUE HKZ-5 (g5^5=8) solo",          &lc5, false, false),
        ("3. TRUE HKZ-5 + Q_cut + PrefixProd",   &lc5, true,  true),
        ("4. TRUE HKZ-6 + Q_cut + PrefixProd",   &lc6, true,  true),
        ("5. TRUE HKZ-8 (g8^8=256) solo",        &lc8, false, false),
        ("6. TRUE HKZ-8 + Q_cut + PrefixProd",   &lc8, true,  true),
    ] {
        let m0 = find_min_bt_fast(lc, uq, up, 0, 23105, &hfs[0].0, &slices[0].1, &slices[0].2, &hfs[0].1, &cfg.subset_dmax, 0.5);
        let m1 = find_min_bt_fast(lc, uq, up, 0, 23105, &hfs[1].0, &slices[1].1, &slices[1].2, &hfs[1].1, &cfg.subset_dmax, 0.5);
        let m2 = find_min_bt_fast(lc, uq, up, 0, 23105, &hfs[2].0, &slices[2].1, &slices[2].2, &hfs[2].1, &cfg.subset_dmax, 0.25);
        let m3 = find_min_bt_fast(lc, uq, up, 0, 23105, &hfs[3].0, &slices[3].1, &slices[3].2, &hfs[3].1, &cfg.subset_dmax, 0.25);
        let m4 = find_min_bt_fast(lc, uq, up, 0, 23105, &hfs[4].0, &slices[4].1, &slices[4].2, &hfs[4].1, &cfg.subset_dmax, 0.25);
        println!("  {:<36} | {:>7.3} {:>7.3} | {:>7.3} {:>7.3} | {:>7.3}", lbl, m0, m1, m2, m3, m4);
    }

    // Also check r=6, a=19, d=21500, s_max=1 on 11q1 & 10q4!
    let (h11q1, f11q1_s1) = get_hf(&slices[3].1, &slices[3].2, 1);
    println!("\n  Second cell check: r=6, a=19, d=21500, s_max=1 on 11q1 [3.10,3.27] (dB=0.25):");
    for &(lbl, lc, uq, up) in &[
        ("0. Stock N3-W4 (HKZ-3)",             &lc3, false, false),
        ("1. Q_cut + PrefixProd (HKZ-3)",      &lc3, true,  true),
        ("3. TRUE HKZ-5 + Q_cut + PrefixProd", &lc5, true,  true),
        ("6. TRUE HKZ-8 + Q_cut + PrefixProd", &lc8, true,  true),
    ] {
        let m = find_min_bt_fast(lc, uq, up, 1, 21500, &h11q1, &slices[3].1, &slices[3].2, &f11q1_s1, &cfg.subset_dmax, 0.25);
        println!("    {:<36} -> min B_target = {:.3}", lbl, m);
    }
}

fn main() {
    if std::env::args().any(|a| a == "--deep-2profs") {
        println!("=== DEEP 2B-NODE G_6 CHECK ON REMAINING CAP_G6 PROFILES ===");
        for &(lbl, n, a, s, t_cap) in &[
            ("k19 a10 T=15500", 18usize, 10usize, [3, 3, 5, 7, 9, 9], 15500u128),
            ("k19 a10 T=15500", 18, 10, [3, 3, 5, 9, 9, 9], 15500),
            ("k19 a10 T=15050", 18, 10, [3, 3, 5, 7, 9, 9], 15050),
            ("k19 a10 T=15050", 18, 10, [3, 3, 5, 9, 9, 9], 15050),
            ("k19 a12 T=20000", 18, 12, [3, 3, 5, 7, 9, 9], 20000),
            ("k19 a12 T=20000", 18, 12, [3, 3, 5, 9, 9, 9], 20000),
            ("k21 a10 T=12650", 20, 10, [3, 3, 3, 9, 9, 9], 12650),
            ("k21 a10 T=12000", 20, 10, [3, 3, 3, 9, 9, 9], 12000),
        ] {
            let (st, nd, dt) = solve_full_v7(a, s, t_cap, dnum_of(n), 2_000_000_000);
            println!("  {:<16} {:?} -> {:<10} (nodes={:>11}, {:.2}s)", lbl, s, st, nd, dt);
        }
        return;
    }
    run_part_a();
    run_part_b();
}
