#![allow(dead_code, unused_imports, unused_variables)]

//! Deep pure-Rust probe for `k = 19` (`530.0` & `529.5`):
//!  (A) `H_W` exact continuous vs `CALC_NEG_BASES` slack on `reg[17]` (`r = 6`)
//!  (B) Sharper `Hkz` pooling (`HKZ-5`, `HKZ-6`, `HKZ-8`, ideal `L^L`) on `k = 19` binding cells
//!  (C) Exact `k = 19 r = 6 a = 10` `G_6 (w=9)` test on `[3,3,5,7,7,9]` & `[3,3,7,7,7,9]` (did V6 stop prematurely at G_5?)
//!  (D) Optional `--live-4way`: live `solve_region_worker` (`--mode n3-w4`) on `reg16b`, `reg17q1`, `reg18q1` @ `530.0`!

use n3_w5_probe::bigint::BigRat;
use n3_w5_probe::caps::{base_lcm_for_n, build_n2_caps, CapPreset, KConfig};
use n3_w5_probe::hw_rpp::{
    compute_best_hw_all_ranks_cached, eval_pooling_log_plast_mode, synthesize_calc_table_for_n,
    synthesize_rpp_n3_deep_hkz3_entry, RppSubCache, HKZ3_CERT_DEN16, HKZ3_CERT_NUM16,
};
use n3_w5_probe::solver::{compute_nq_floor, solve_region_worker, RoundContext, SynthOptions};
use n3_w5_probe::types::SynthMode;
use std::collections::HashMap;
use std::path::Path;
use std::time::Instant;

fn r(n: i128, d: i128) -> BigRat {
    BigRat::from_i128(n, d)
}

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
                blks.pop();
                blks.pop();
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

fn eval_hkz_geom_lp(fs_raw: &[f64], r_dec: f64) -> f64 {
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
        for j in 0..m {
            if cand[j] <= (if j > 0 { cand[j - 1] } else { 0.0 }) + 1e-15 { ok = false; break; }
        }
        if !ok { continue; }
        for b in 0..m {
            let mut best_b = 1e18_f64;
            for a in 0..=b {
                let prev_f = if a > 0 { cand[a - 1] } else { 0.0 };
                let prev_lp = if a > 0 { log_ps[a - 1] } else { 0.0 };
                let l = b - a + 1;
                let log_c = if r_dec >= 0.9999 {
                    (l as f64) * (l as f64).ln()
                } else {
                    let s = (1.0 - r_dec.powi(l as i32)) / (1.0 - r_dec);
                    let lg = (l as f64) * s.ln() - 0.5 * ((l * (l - 1)) as f64) * r_dec.ln();
                    lg.max((l as f64) * (l as f64).ln())
                };
                let val = prev_lp + (l as f64) * (cand[b] - prev_f).ln() - log_c;
                if val < best_b { best_b = val; }
            }
            log_ps[b] = best_b;
        }
        if log_ps[m - 1] > best_lp { best_lp = log_ps[m - 1]; }
    }
    best_lp
}

/// Exact continuous `H_W` upper bound (`inf_{mu >= 0} ...`) vs `compute_best_hw_all_ranks` (`CALC_NEG_BASES`).
/// Recall `B = (n/2) * (ln(d) - ln(H_W) - lp)` where `H_W = W^n / (prod_{in} u^8 * prod_{out} u^8 (1+u)^{-n})`.
fn exact_cont_log_hw(n: usize, r_rank: usize, w_lo: f64, w_hi: f64) -> f64 {
    let nf = n as f64;
    let eval_min_mout = |mu: f64| -> (f64, f64) {
        let t_in = if mu * 3.75 <= 8.0 { 1.0 } else {
            let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
            for _ in 0..60 {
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
            for _ in 0..60 {
                let mid = 0.5 * (lo + hi);
                if nm8 * mid + mu * mid.powi(8) * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0 { lo = mid; } else { hi = mid; }
            }
            0.5 * (lo + hi)
        };
        let lmo = 8.0 * t_out.ln() - nf * (1.0 + t_out).ln() - mu * t_out.powi(8) / (1.0 + t_out);
        (lmi, lmo)
    };
    let ln2 = std::f64::consts::LN_2;
    let mut best_log_pi = f64::INFINITY;
    for i in 0..=400 {
        let mu = (i as f64) * 0.05;
        let (lmi, lmo) = eval_min_mout(mu);
        let end_w = (mu * (w_lo - 0.5) - nf * w_lo.ln()).max(mu * (w_hi - 0.5) - nf * w_hi.ln());
        // k0 in J_r vs k0 notin J_r:
        let b_in = end_w + ((r_rank - 1) as f64) * lmi + ((n - r_rank) as f64) * lmo;
        let b_out = end_w - nf * ln2 + (r_rank as f64) * lmi + ((n - 1 - r_rank) as f64) * lmo;
        let v = b_in.max(b_out);
        if v < best_log_pi { best_log_pi = v; }
    }
    // H_W in n2synth satisfies `log_h = -best_log_pi / n`? Wait: B = 0.5*(best_log_pi + n*(log_d - lp))
    // so `log_h_equiv = -best_log_pi / n`!
    -best_log_pi / nf
}

// ---- Exact G_6 (w=9) check for k=19 a=10 `[3,3,5,7,7,9]` & `[3,3,7,7,7,9]` ----
fn isqrt(x: u128) -> u128 {
    if x == 0 { return 0; }
    let mut r = (x as f64).sqrt() as u128;
    while (r + 1).saturating_mul(r + 1) <= x { r += 1; }
    while r.saturating_mul(r) > x { r -= 1; }
    r
}
#[inline]
fn bnd_of(di: i64, dj: i64) -> i64 { di.min(dj).min((di + dj) / 2 - 2) }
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
    let det = m[0][0]*adj[0][0] + m[0][1]*adj[0][1] + m[0][2]*adj[0][2] + m[0][3]*adj[0][3];
    (det, adj)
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
fn abel_sum_int(n_odd: usize, dn: u128, dd: u128, m_vals: &[u128]) -> u128 {
    let mut acc = 0u128;
    let num_w = (n_odd - 1) / 2;
    for k in 0..num_w {
        let w = (3 + 2 * k) as u128;
        let m = m_vals[k];
        if k + 1 < num_w { acc += m * ((3 * dn + (3 * w - 2) * dd) << (n_odd - (w as usize) - 2)); }
        else { acc += m * (dn + w * dd); }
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
fn check_box_k(k: usize, a: usize, s: &[usize; 6], dn: u128, dd: u128, base_m: &[u128], g: &[[i64; 6]; 6], box_b: &[i64; 6], w_scan: i64) -> bool {
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let mut d = [0i64; 6];
    for i in 0..k { d[i] = s[i] as i64; }
    let mut e4u = [0u128; 6];
    for i in 0..k {
        let cnt = s[..k].iter().filter(|&&x| x == s[i]).count();
        if s[i] <= 5 || cnt == 1 { e4u[i] = d0_unit(n_odd as u32, dn, dd, 4, s[i] as u32); }
    }
    let mut jw_for = [0usize; 4];
    for wi in 0..4 { jw_for[wi] = s.iter().filter(|&&x| x <= 3 + 2 * wi).count(); }
    let mut masks = [0u64; 4];
    let (mut m4, mut d0s) = (0u128, 0u128);
    fn rec(idx: usize, k: usize, az: bool, d: &[i64;6], g: &[[i64;6];6], box_b: &[i64;6], e4u: &[u128;6], ws: i64, jwf: &[usize;4], xv: &mut [i64;6], m4: &mut u128, d0s: &mut u128, masks: &mut [u64;4]) -> bool {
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
            for wi in 0..4 {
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
    for wi in 0..4 {
        let w = 3 + 2 * wi;
        if w > n_odd || (w as i64) > w_scan { continue; }
        if jw_for[wi] <= k { m_cur[wi] = m_cur[wi].min(2 * (masks[wi].count_ones() as u128)); }
    }
    let ab = abel_sum_int(n_odd, dn, dd, &m_cur);
    let mk = abel_m_int(n_odd, &m_cur);
    dedup_exact_mk_ok(ab, mk, n_odd as u32, dn, dd, m4, 0, d0s, 0)
}

/// Test whether `G_6` at `w_scan = 9` refutes a `FAIL_G5` profile (like `[3,3,5,7,7,9]` on k=19 a=10)!
fn test_g6_on_fail_g5(a: usize, s: [usize; 6], t_cap: u128, dn: u128, max_nodes: u64) -> (&'static str, u64, f64) {
    let t0 = Instant::now();
    let d: [i64; 6] = [s[0] as i64, s[1] as i64, s[2] as i64, s[3] as i64, s[4] as i64, s[5] as i64];
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let num_w = (n_odd - 1) / 2;
    let base_m: Vec<u128> = (0..num_w).map(|k| {
        let w = 3 + 2 * k;
        let jw = s.iter().filter(|&&x| x <= w).count();
        if jw == 0 { 0 } else { 1u128 << jw }
    }).collect();
    let det6_min = (t_cap + 1) as i64;
    let det5_min = (det6_min + d[5] - 1) / d[5];
    let det4_min = (det5_min + d[4] - 1) / d[4];
    let det3_min = (det4_min + d[3] - 1) / d[3];
    let (b01,b02,b12) = (bnd_of(d[0],d[1]), bnd_of(d[0],d[2]), bnd_of(d[1],d[2]));
    let (b03,b13,b23) = (bnd_of(d[0],d[3]), bnd_of(d[1],d[3]), bnd_of(d[2],d[3]));
    let (b04,b14,b24,b34) = (bnd_of(d[0],d[4]), bnd_of(d[1],d[4]), bnd_of(d[2],d[4]), bnd_of(d[3],d[4]));
    let (b05,b15,b25,b35,b45) = (bnd_of(d[0],d[5]), bnd_of(d[1],d[5]), bnd_of(d[2],d[5]), bnd_of(d[3],d[5]), bnd_of(d[4],d[5]));
    let mut nodes = 0u64;
    for g01 in 0..=b01 {
        if d[0]*d[1] - g01*g01 <= 0 || (d[0]*d[1]-g01*g01)*d[2] < det3_min { continue; }
        for g02 in 0..=b02 {
            if d[0]*d[2] - g02*g02 <= 0 || (d[0]*d[2]-g02*g02)*d[1] < det3_min { continue; }
            for g12 in (if g01==0 {0} else {-b12})..=b12 {
                if s[0]==s[1] && g12.abs() > g02 { continue; }
                let det3v = det3(d[0],d[1],d[2],g01,g02,g12);
                if det3v < det3_min { continue; }
                for g03 in 0..=b03 {
                    for g13 in -b13..=b13 {
                        let c22 = det3(d[0],d[1],d[3],g01,g03,g13);
                        if c22 <= 0 || c22*d[2] < det4_min { continue; }
                        for g23 in -b23..=b23 {
                            let (det4, adj4) = adj_sym4(d[0],d[1],d[2],d[3],g01,g02,g03,g12,g13,g23);
                            if det4 < det4_min || adj4[0][0]<=0 || adj4[1][1]<=0 || adj4[2][2]<=0 || adj4[3][3]<=0 { continue; }
                            let q_lim = d[4]*det4 - det5_min;
                            for g04 in (if s[3]==s[4] {g03} else {0})..=b04 {
                                for g14 in -b14..=b14 {
                                    if s[3]==s[4] && g04==g03 && g14 < g13 { continue; }
                                    for g24 in -b24..=b24 {
                                        if s[3]==s[4] && g04==g03 && g14==g13 && g24 < g23 { continue; }
                                        for g34 in -b34..=b34 {
                                            let v = [g04,g14,g24,g34];
                                            let mut q4 = 0i64;
                                            for i in 0..4 { q4 += adj4[i][i]*v[i]*v[i]; for j in (i+1)..4 { q4 += 2*adj4[i][j]*v[i]*v[j]; } }
                                            if q4 > q_lim { continue; }
                                            let m5 = [[d[0],g01,g02,g03,g04],[g01,d[1],g12,g13,g14],[g02,g12,d[2],g23,g24],[g03,g13,g23,d[3],g34],[g04,g14,g24,g34,d[4]]];
                                            let (det5, adj5) = adj_sym5(&m5);
                                            if det5 < (det5_min as i128) || adj5[0][0]<=0 || adj5[1][1]<=0 || adj5[2][2]<=0 || adj5[3][3]<=0 || adj5[4][4]<=0 { continue; }
                                            let mut g = [[0i64;6];6];
                                            for i in 0..5 { for j in 0..5 { g[i][j] = m5[i][j]; } }
                                            let box5 = [
                                                isqrt((7u128*adj5[0][0] as u128)/det5 as u128) as i64,
                                                isqrt((7u128*adj5[1][1] as u128)/det5 as u128) as i64,
                                                isqrt((7u128*adj5[2][2] as u128)/det5 as u128) as i64,
                                                isqrt((7u128*adj5[3][3] as u128)/det5 as u128) as i64,
                                                isqrt((7u128*adj5[4][4] as u128)/det5 as u128) as i64, 0,
                                            ];
                                            if check_box_k(5, a, &s, dn, 1000, &base_m, &g, &box5, 7) { continue; }
                                            // Survived G_5! Now extend to G_6 at w_scan = 9!
                                            let q6_lim = (d[5] as i128)*det5 - (det6_min as i128);
                                            for g05 in 0..=b05 {
                                                for g15 in -b15..=b15 {
                                                    for g25 in -b25..=b25 {
                                                        for g35 in -b35..=b35 {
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
                                                                    box6[i] = isqrt((9u128*adj6_ii as u128)/det6 as u128) as i64;
                                                                }
                                                                if !ok_pd { continue; }
                                                                box6[5] = isqrt((9u128*det5 as u128)/det6 as u128) as i64;
                                                                g[0][5]=g05; g[5][0]=g05; g[1][5]=g15; g[5][1]=g15;
                                                                g[2][5]=g25; g[5][2]=g25; g[3][5]=g35; g[5][3]=g35;
                                                                g[4][5]=g45; g[5][4]=g45; g[5][5]=d[5];
                                                                if !check_box_k(6, a, &s, dn, 1000, &base_m, &g, &box6, 9) {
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
    ("REFUTED_G6", nodes, t0.elapsed().as_secs_f64())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.iter().any(|a| a == "--g6-k19-a10") {
        println!("--- DEEP G_6 (w=9, cap=500M) on k=19 a=10 FAIL_G5 profiles ---");
        for &(s, t_cap) in &[
            ([3,3,5,7,7,9], 15999u128),
            ([3,3,5,7,7,9], 15500),
            ([3,3,5,7,7,9], 15050),
            ([3,3,7,7,7,9], 15050),
            ([3,3,5,7,7,9], 14500),
        ] {
            let (st, nd, dt) = test_g6_on_fail_g5(10, s, t_cap, 8956, 500_000_000);
            println!("  k=19 a=10 {:?} T={:5} -> {:<10} (nodes={:>10}, {:.3}s)", s, t_cap, st, nd, dt);
        }
        return;
    }
    let live_4way = args.iter().any(|a| a == "--live-4way");
    let live_5295 = args.iter().any(|a| a == "--live-5295");
    let sieve_dir = Path::new("LonelyRunner/Sieve");
    let cfg = KConfig::for_k(19).unwrap();
    let preset = CapPreset::from_name("K19_V6").unwrap();
    let n = cfg.n;
    let (_cap_map, active_cells) = build_n2_caps(sieve_dir, n, cfg.r_hi, &preset.overrides).unwrap();
    let calc_table = synthesize_calc_table_for_n(n);
    let mut rpp_sc = RppSubCache::default();

    if live_5295 {
        println!("=========================================================================");
        println!("LIVE PRODUCTION CHECK: k = 19 SpecConeV7 (6,10=15050; 6,12=20000)");
        println!("=========================================================================");
        // Exact prime retirement check on D_{512,243} and D_0:
        let is_p = |x: u64| -> bool {
            if x < 2 { return false; }
            let mut d = 2;
            while d * d <= x { if x % d == 0 { return false; } d += 1; }
            true
        };
        let d0: u64 = base_lcm_for_n(n);
        let d512_243: u64 = d0 * 32 * 27;
        for (dlbl, dv) in &[("D_0", d0), ("D_{512,243}", d512_243)] {
            println!("  {} = {} (ln = {:.6}):", dlbl, dv, (*dv as f64).ln());
            for &p_min in &[23u64, 151, 211, 331] {
                let mut lp = (*dv as f64).ln();
                let mut cnt = 0usize;
                let mut out = Vec::new();
                for p in p_min..=900u64 {
                    if !is_p(p) { continue; }
                    lp += (p as f64).ln();
                    cnt += 1;
                    if (lp >= 529.0 && lp <= 531.5) || p == 659 || p == 661 {
                        out.push(format!("p<={} (cnt={}, ln={:.4})", p, cnt, lp));
                    }
                }
                println!("    p_min={:>3}: {}", p_min, out.join(" | "));
            }
        }
        // Also check prime product excluding small primes (like D_512_243 + primes >= 211 or >= 199):
        let mut overrides = preset.overrides.clone();
        overrides.push((6, 10, 15050));
        overrides.push((6, 12, 20000));
        let (_cm7, cells_v7) = build_n2_caps(sieve_dir, n, cfg.r_hi, &overrides).unwrap();
        let mut opts = SynthOptions::default();
        opts.mode = SynthMode::N3W4;
        opts.stage1_ge = cfg.default_stage1_ge.clone();

        // 1) k=19 @ 530.0 UNSPLIT (D_0) on reg[17] & reg[18]
        println!("\n--- (1) LIVE k = 19 @ 530.0 UNSPLIT (D_0, SpecConeV7 G6) ---");
        {
            let b_target = r(530, 1);
            let b_prior = r(5305, 10);
            let b_scen = r(52999, 100);
            let (nq_floor, _) = compute_nq_floor(cfg.d_base, &b_target).unwrap();
            let pdd_n_q = nq_floor.mul_u64(d0);
            let pdd_facs: Vec<(u64, u32)> = Vec::new();
            let pdd_losses = vec![0.0_f64; n + 1];
            let ctx = RoundContext {
                n, r_hi: cfg.r_hi, d_base: 1, active_cells: &cells_v7,
                b_prior: Some(&b_prior), b_scen: &b_scen, b_round: &b_target,
                n_q: &pdd_n_q, facs: &pdd_facs, subset_dmax: &cfg.subset_dmax,
                calc_table: &calc_table, pdd_losses: &pdd_losses, is_final: true, opts: &opts,
            };
            for (slbl, wl, wh) in &[
                ("reg[17] UNSPLIT [1.280,1.450]", r(1280, 1000), r(1450, 1000)),
                ("reg[18] UNSPLIT [1.450,1.750]", r(1450, 1000), r(1750, 1000)),
            ] {
                let t0 = Instant::now();
                match solve_region_worker(&ctx, wl, wh) {
                    Ok(_) => println!("  {} -> PASS in {:.1}s!", slbl, t0.elapsed().as_secs_f64()),
                    Err(e) => println!("  {} -> FAIL in {:.1}s: {}", slbl, t0.elapsed().as_secs_f64(), e),
                }
            }
        }

        // 2) k=19 @ 529.5 (D_0 and D_{512,243}) on reg[16..19]
        println!("\n--- (2) LIVE k = 19 @ 529.5 (D_0 & D_{{512,243}}, SpecConeV7 G6) ---");
        for &(dlbl, d_val) in &[("D_0", cfg.d_base), ("D_{512,243}", d512_243)] {
            let b_target = r(5295, 10);
            let b_prior = r(530, 1);
            let b_scen = r(52949, 100);
            let (nq_floor, _) = compute_nq_floor(d_val, &b_target).unwrap();
            let pdd_n_q = nq_floor.mul_u64(d0);
            let pdd_facs: Vec<(u64, u32)> = Vec::new();
            let pdd_losses = vec![0.0_f64; n + 1];
            let ctx = RoundContext {
                n, r_hi: cfg.r_hi, d_base: 1, active_cells: &cells_v7,
                b_prior: Some(&b_prior), b_scen: &b_scen, b_round: &b_target,
                n_q: &pdd_n_q, facs: &pdd_facs, subset_dmax: &cfg.subset_dmax,
                calc_table: &calc_table, pdd_losses: &pdd_losses, is_final: true, opts: &opts,
            };
            let regions: Vec<(&str, BigRat, BigRat)> = if dlbl == "D_0" {
                vec![
                    ("reg[16]  UNSPLIT [1.150,1.280]", r(1150, 1000), r(1280, 1000)),
                    ("reg[17a] 2-way   [1.280,1.365]", r(1280, 1000), r(1365, 1000)),
                    ("reg[17b] 2-way   [1.365,1.450]", r(1365, 1000), r(1450, 1000)),
                    ("reg[18a] 2-way   [1.450,1.600]", r(1450, 1000), r(1600, 1000)),
                    ("reg[18b] 2-way   [1.600,1.750]", r(1600, 1000), r(1750, 1000)),
                    ("reg[19]  UNSPLIT [1.750,2.300]", r(1750, 1000), r(2300, 1000)),
                ]
            } else {
                vec![
                    ("reg[17a] 2-way   [1.280,1.365]", r(1280, 1000), r(1365, 1000)),
                    ("reg[18a] 2-way   [1.450,1.600]", r(1450, 1000), r(1600, 1000)),
                ]
            };
            println!("  [{}]:", dlbl);
            for (slbl, wl, wh) in &regions {
                let t0 = Instant::now();
                match solve_region_worker(&ctx, wl, wh) {
                    Ok(_) => println!("    {} -> PASS in {:.1}s!", slbl, t0.elapsed().as_secs_f64()),
                    Err(e) => println!("    {} -> FAIL in {:.1}s: {}", slbl, t0.elapsed().as_secs_f64(), e),
                }
            }
        }
        return;
    }

    println!("=========================================================================");
    println!("WAVE N3-W5 PROBE 5: k = 19 Deep 529.5 Lever & 4-Way Split Diagnostic");
    println!("=========================================================================\n");

    if !live_4way {
        // (A) H_W slack check
        println!("--- (A) H_W Grid Slack (CALC_NEG_BASES vs Exact Continuous) on k=19 r=6 ---");
        for (lbl, wl, wh) in &[
            ("reg17  [1.280,1.450]", r(1280, 1000), r(1450, 1000)),
            ("reg17a [1.280,1.365]", r(1280, 1000), r(1365, 1000)),
            ("reg17q1[1.280,1.322]", r(1280, 1000), r(1322, 1000)),
            ("reg18a [1.450,1.600]", r(1450, 1000), r(1600, 1000)),
        ] {
            let hw = compute_best_hw_all_ranks_cached(n, &[6], wl, wh, &calc_table, None, &mut rpp_sc);
            let log_h_prod = hw[0].h_val.log_abs_f64();
            let log_h_cont = exact_cont_log_hw(n, 6, wl.to_f64(), wh.to_f64());
            let nat_gap = 0.5 * (n as f64) * (log_h_cont - log_h_prod);
            println!("  {:<22}: prod_lnH={:.6}, cont_lnH={:.6} -> max H_W slack = {:+.4} nats",
                lbl, log_h_prod, log_h_cont, -nat_gap);
        }

        // (B) Sharper HKZ pooling (HKZ-5, HKZ-6, HKZ-8, ideal L^L) on k=19 reg17a & reg18a
        println!("\n--- (B) Sharper HKZ-k Pooling Ceiling on k=19 Binding Cells (reg17a & reg18a) ---");
        let mut ge = cfg.default_stage1_ge.clone();
        ge.push((5, r(1, 100)));
        ge.push((6, r(1, 100)));
        for (slbl, wl, wh) in &[
            ("reg17a [1.280,1.365]", r(1280, 1000), r(1365, 1000)),
            ("reg17q1[1.280,1.322]", r(1280, 1000), r(1322, 1000)),
            ("reg18a [1.450,1.600]", r(1450, 1000), r(1600, 1000)),
        ] {
            let hw = compute_best_hw_all_ranks_cached(n, &[6], wl, wh, &calc_table, None, &mut rpp_sc);
            let log_h = hw[0].h_val.log_abs_f64();
            println!("  === {} ===", slbl);
            for &(aa, dd) in &[(10usize, 15999u128), (12, 22200), (11, 18799)] {
                let sm = n - aa;
                let m = n - 1 - 6;
                let mut prev = Vec::new();
                for j in 1..=m {
                    let pf: Vec<BigRat> = prev.iter().map(|x: &BigRat| x.floor_sig(4)).collect();
                    let (fj, _) = synthesize_rpp_n3_deep_hkz3_entry(n, j, sm, wl, wh, &ge, &pf, None, 10, &mut rpp_sc);
                    prev.push(fj);
                }
                let fs: Vec<f64> = prev.iter().map(|x| x.to_f64()).collect();
                let ld = (dd as f64).ln();
                let b_of = |lp: f64| 0.5 * (n as f64) * (ld - log_h - lp);
                let b_hkz3 = b_of(eval_pooling_log_plast_mode(&fs, false, true));
                let b_hkz5 = b_of(eval_hkz_geom_lp(&fs, 8.0_f64.powf(-0.1)));       // gamma_5^5 = 8 -> r = 0.81225
                let b_hkz6 = b_of(eval_hkz_geom_lp(&fs, (64.0_f64/3.0).powf(-1.0/15.0))); // gamma_6^6 = 64/3 -> r = 0.81548
                let b_hkz8 = b_of(eval_hkz_geom_lp(&fs, 256.0_f64.powf(-1.0/28.0))); // gamma_8^8 = 256 -> r = 0.82033
                let b_ll   = b_of(eval_hkz_geom_lp(&fs, 1.0));
                println!("    r=6 a={:<2} d={:<5}: HKZ3={:.3} | HKZ5={:.3}({:+.3}) | HKZ6={:.3}({:+.3}) | HKZ8={:.3}({:+.3}) | L^L={:.3}({:+.3})",
                    aa, dd, b_hkz3, b_hkz5, b_hkz5-b_hkz3, b_hkz6, b_hkz6-b_hkz3, b_hkz8, b_hkz8-b_hkz3, b_ll, b_ll-b_hkz3);
            }
        }

        // (C) Test G_6 (w=9) on k=19 a=10 FAIL_G5 profiles [3,3,5,7,7,9] and [3,3,7,7,7,9]!
        println!("\n--- (C) SpecConeV7 G_6 (w=9) Test on k=19 r=6 a=10 FAIL_G5 Blockers ---");
        for &(s, t_cap) in &[
            ([3,3,5,7,7,9], 15999u128),
            ([3,3,5,7,7,9], 15500),
            ([3,3,5,7,7,9], 15050),
            ([3,3,7,7,7,9], 15999),
            ([3,3,7,7,7,9], 15500),
            ([3,3,7,7,7,9], 15050),
            ([3,3,5,5,7,9], 15050),
        ] {
            let (st, nd, dt) = test_g6_on_fail_g5(10, s, t_cap, 8956, 30_000_000);
            println!("  k=19 a=10 {:?} T={:5} -> {:<10} (nodes={:>9}, {:.3}s)", s, t_cap, st, nd, dt);
        }
    } else {
        // (D) Live 4-way split test on k=19 @ 530.0 (D_0)
        println!("--- (D) LIVE 4-Way W-Split Production Check (--mode n3-w4, K19_V6, D_0) @ 530.0 ---");
        let b_target = r(530, 1);
        let b_prior = r(5305, 10);
        let b_scen = r(52999, 100);
        let (nq_floor, _) = compute_nq_floor(cfg.d_base, &b_target).unwrap();
        let d0_base = base_lcm_for_n(n);
        let pdd_n_q = nq_floor.mul_u64(d0_base);
        let pdd_facs: Vec<(u64, u32)> = Vec::new();
        let pdd_losses = vec![0.0_f64; n + 1];
        let mut opts = SynthOptions::default();
        opts.mode = SynthMode::N3W4;
        opts.stage1_ge = cfg.default_stage1_ge.clone();
        let ctx = RoundContext {
            n, r_hi: cfg.r_hi, d_base: 1, active_cells: &active_cells,
            b_prior: Some(&b_prior), b_scen: &b_scen, b_round: &b_target,
            n_q: &pdd_n_q, facs: &pdd_facs, subset_dmax: &cfg.subset_dmax,
            calc_table: &calc_table, pdd_losses: &pdd_losses, is_final: true, opts: &opts,
        };
        for (slbl, wl, wh) in &[
            ("reg16b  2-way [1.215,1.280]", r(1215, 1000), r(1280, 1000)),
            ("reg17q1 4-way [1.280,1.3225]", r(12800, 10000), r(13225, 10000)),
            ("reg18q1 4-way [1.450,1.525]", r(1450, 1000), r(1525, 1000)),
        ] {
            let t0 = Instant::now();
            let res = solve_region_worker(&ctx, wl, wh);
            let dt = t0.elapsed().as_secs_f64();
            match res {
                Ok(_) => println!("  {} -> PASS in {:.1}s!", slbl, dt),
                Err(e) => println!("  {} -> FAIL in {:.1}s: {}", slbl, dt, e),
            }
        }
    }
}
