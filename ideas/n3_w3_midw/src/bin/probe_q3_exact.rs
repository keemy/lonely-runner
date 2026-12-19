//! Exact `SpecConeV6` (`V1 + G_3 + G_4 + G_5 + branchA`) vs `SpecConeV7` (`+ symmetry-broken G_6`)
//! feasibility & Rust runtime probe for all binding `r = 6, a = 10..15` cells across `k = 19, 20, 21`.
//!
//! Zero Python! Pure Rust. Zero edits to `.lean` or `tools/n2synth/`.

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
    // Use f64 / u128-safe scaled check (exact via big-ish u128 or f64? Wait: j <= 6 -> 1000^6 = 1e18, 5^5 = 3125, T*1e18*3125 ~ 1e26 <= u128::MAX = 3.4e38!)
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
    // Same as `emit_spec_cone_caps.py`: (sk-1)^(sk-1) * w * p >= T * sk^sk? Wait:
    // Actually: det(G_S) >= T * prod_{i notin S} s_i => det(G_S) * p >= T * prod_S * p?
    // Wait: Fischer inequality for support S of size sk:
    //   det(G) <= det(G_S) * prod_{i notin S} s_i, and
    //   det(G_S) <= (w / sk) * ((ss - w) / (sk - 1))^(sk - 1)? Wait:
    //   For c with c^T G c <= w and ||c||_0 = sk:
    //   Hadamard + projection: det(G_S) <= w * (ss / sk)^(sk-1)? No, exact formula from emit_spec_cone_caps:
    //   c^T G c <= w and sum_{i in S} s_i c_i^2 = ss:
    //   Using AM-GM on eigenvalues of D^{-1/2} G_S D^{-1/2} (trace = sk, min eig <= w/ss):
    //   det(G_S)/prod_S <= (w/ss) * ((sk - w/ss)/(sk-1))^(sk-1)
    //   Multiplying by p: (w/ss) * ((sk*ss - w)/((sk-1)*ss))^(sk-1) * p >= T
    //   <=> w * (sk*ss - w)^(sk-1) * p >= T * (sk-1)^(sk-1) * ss^sk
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

/// Exact `count_odd_spec_cone` without wt3/wt5 cone pruning (raw L-box + Fischer count) AND with `w3`/`w5` breakdown.
fn count_lbox_breakdown(sw: &[usize], l_int: u128, w: usize, t_cap: u128, p: u128) -> (u128, u128, u128, u128) {
    let jw = sw.len();
    if jw == 0 || l_int == 0 { return (0, 0, 0, 0); }
    let mut c1 = 0u128;
    let mut w3 = 0u128;
    let mut w5 = 0u128;
    let mut co = 0u128;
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
            *c1 += *c1 - b1;
            *w3 += *w3 - b3;
            *w5 += *w5 - b5;
            *co += *co - bo;
            c += 1;
        }
    }
    rec(0, sw, l_int, 1000 * (w as u128), w, t_cap, p, 0, 0, 0, true, &mut c1, &mut w3, &mut w5, &mut co);
    (c1, w3, w5, co)
}

fn check_seq_rr(n: usize, a: usize, s: &[usize; 6], t_cap: u128) -> bool {
    let d_num = dnum_of(n);
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let rhs = d_num << n_odd;
    let p: u128 = s.iter().map(|&x| x as u128).product();
    let cu = cum_k_bounds_core(a, s);
    let mut m = Vec::with_capacity(cu.len());
    for (idx, &cval) in cu.iter().enumerate() {
        let w = 3 + 2 * idx;
        let jw = s.iter().filter(|&&x| x <= w).count();
        if jw == 0 {
            m.push(0);
        } else {
            let l_int = eig_l_int(jw, p, t_cap);
            if l_int == 0 {
                m.push(cval);
            } else {
                let (c1, w3, w5, co) = count_lbox_breakdown(&s[..jw], l_int, w, t_cap, p);
                m.push(cval.min(c1 + w3 + w5 + co));
            }
        }
    }
    abel_sum_int(n_odd, d_num, DDEN, &m) <= rhs
}

fn det3(d0: i64, d1: i64, d2: i64, g01: i64, g02: i64, g12: i64) -> i64 {
    d0 * (d1 * d2 - g12 * g12) - g01 * (g01 * d2 - g12 * g02) + g02 * (g01 * g12 - d1 * g02)
}

fn adj_sym4(
    d0: i64, d1: i64, d2: i64, d3: i64,
    g01: i64, g02: i64, g03: i64, g12: i64, g13: i64, g23: i64,
) -> (i64, [[i64; 4]; 4]) {
    let m = [
        [d0, g01, g02, g03],
        [g01, d1, g12, g13],
        [g02, g12, d2, g23],
        [g03, g13, g23, d3],
    ];
    let minor3 = |r: usize, c: usize| -> i64 {
        let mut rs = [0usize; 3];
        let mut cs = [0usize; 3];
        let mut ri = 0;
        let mut ci = 0;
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
            let sgn = if (r + c) % 2 == 0 { 1 } else { -1 };
            let v = sgn * minor3(r, c);
            adj[r][c] = v;
            adj[c][r] = v;
        }
    }
    let det = m[0][0] * adj[0][0] + m[0][1] * adj[0][1] + m[0][2] * adj[0][2] + m[0][3] * adj[0][3];
    (det, adj)
}

fn adj_sym5(m: &[[i64; 5]; 5]) -> (i128, [[i128; 5]; 5]) {
    let minor4 = |r: usize, c: usize| -> i128 {
        let mut rs = [0usize; 4];
        let mut cs = [0usize; 4];
        let mut ri = 0;
        let mut ci = 0;
        for i in 0..5 {
            if i != r { rs[ri] = i; ri += 1; }
            if i != c { cs[ci] = i; ci += 1; }
        }
        let mut a = [[0i128; 4]; 4];
        for i in 0..4 { for j in 0..4 { a[i][j] = m[rs[i]][cs[j]] as i128; } }
        let d3 = |r0: usize, r1: usize, r2: usize, c0: usize, c1: usize, c2: usize| -> i128 {
            a[r0][c0] * (a[r1][c1] * a[r2][c2] - a[r1][c2] * a[r2][c1])
                - a[r0][c1] * (a[r1][c0] * a[r2][c2] - a[r1][c2] * a[r2][c0])
                + a[r0][c2] * (a[r1][c0] * a[r2][c1] - a[r1][c1] * a[r2][c0])
        };
        a[0][0] * d3(1, 2, 3, 1, 2, 3)
            - a[0][1] * d3(1, 2, 3, 0, 2, 3)
            + a[0][2] * d3(1, 2, 3, 0, 1, 3)
            - a[0][3] * d3(1, 2, 3, 0, 1, 2)
    };
    let mut adj = [[0i128; 5]; 5];
    for r in 0..5 {
        for c in r..5 {
            let sgn = if (r + c) % 2 == 0 { 1i128 } else { -1i128 };
            let v = sgn * minor4(r, c);
            adj[r][c] = v;
            adj[c][r] = v;
        }
    }
    let mut det = 0i128;
    for j in 0..5 { det += (m[0][j] as i128) * adj[0][j]; }
    (det, adj)
}

fn check_box_k(
    k: usize, a: usize, s: &[usize; 6], d_num: u128, d_den: u128,
    base_m: &[u128], g: &[[i64; 6]; 6], box_b: &[i64; 6], w_scan: i64,
) -> bool {
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let mut d = [0i64; 6];
    for i in 0..k { d[i] = s[i] as i64; }
    let mut e4u = [0u128; 6];
    for i in 0..k {
        let cnt = s[..k].iter().filter(|&&x| x == s[i]).count();
        if s[i] <= 5 || cnt == 1 {
            e4u[i] = d0_unit(n_odd as u32, d_num, d_den, 4, s[i] as u32);
        }
    }
    let mut jw_for = [0usize; 5];
    for wi in 0..5 {
        let w = 3 + 2 * wi;
        jw_for[wi] = s.iter().filter(|&&x| x <= w).count();
    }
    let mut masks = [0u64; 5];
    let mut m4 = 0u128;
    let mut d0s = 0u128;

    fn rec(
        idx: usize, k: usize, all_zero: bool,
        d: &[i64; 6], g: &[[i64; 6]; 6], box_b: &[i64; 6],
        e4u: &[u128; 6], w_scan: i64, jw_for: &[usize; 5],
        xv: &mut [i64; 6], m4: &mut u128, d0s: &mut u128, masks: &mut [u64; 5],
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
                }
                return false;
            }
            if q > w_scan { return false; }
            if q < d[last_nz] { return true; }
            let mut bit = 0u32;
            for i in 0..k {
                if (xv[i].abs() & 1) == 1 { bit |= 1u32 << i; }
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
    for wi in 0..5 {
        let w = 3 + 2 * wi;
        if w > n_odd || (w as i64) > w_scan { continue; }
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

/// Symmetry-broken `G_6` solver for a `s[4] > 7` profile (i.e., the ONLY profiles that SpecConeV6 cannot cover via G_5 or w<=7 branchA!).
fn solve_g6_sym(
    a: usize, s: [usize; 6], t_cap: u128, d_num: u128, max_nodes: u64,
) -> (&'static str, u64, f64) {
    let t0 = Instant::now();
    let d: [i64; 6] = [s[0] as i64, s[1] as i64, s[2] as i64, s[3] as i64, s[4] as i64, s[5] as i64];
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let base_m = {
        let cu = cum_k_bounds_core(a, &s);
        let p: u128 = s.iter().map(|&x| x as u128).product();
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
    };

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
    let (sym01, sym12, sym23, sym34, sym45) = (
        d[0] == d[1], d[1] == d[2], d[2] == d[3], d[3] == d[4], d[4] == d[5],
    );

    let w_scan_for = |k: usize| -> i64 {
        let mut best = 0i64;
        for w in [3usize, 5, 7, 9, 11] {
            if w <= n_odd && s.iter().filter(|&&x| x <= w).count() <= k {
                best = w as i64;
            }
        }
        best
    };
    let (w3, w4, w5, w6) = (w_scan_for(3).min(9), w_scan_for(4).min(9), w_scan_for(5).min(9), w_scan_for(6).min(9));

    let mut nodes = 0u64;
    for g01 in 0..=b01 {
        let c22_3 = d[0]*d[1] - g01*g01;
        if c22_3 <= 0 || c22_3*d[2] < det3_min { continue; }
        let g02_lo = if sym12 { g01 } else { 0 };
        for g02 in g02_lo..=b02 {
            let c11_3 = d[0]*d[2] - g02*g02;
            if c11_3 <= 0 || c11_3*d[1] < det3_min { continue; }
            let g12_lo = if g01 == 0 { 0 } else if sym01 { g02.max(-b12) } else { -b12 };
            // Careful: if sym01, swapping 0 and 1 keeps g01, swaps g02 <-> g12 (up to sign flip of 2 if g02=0)
            // When g01 > 0, swapping 0<->1 keeps g01>0, flips g02 and g12; to keep g02>=0 we can enforce |g12|<=g02 or g12>=g02? Safer: only use g12 >= 0 when g01 == 0!
            let g12_lo = if g01 == 0 { 0 } else { -b12 };
            let _ = sym01;
            for g12 in g12_lo..=b12 {
                if sym01 && g12.abs() > g02 { continue; }
                let c00_3 = d[1]*d[2] - g12*g12;
                if c00_3 <= 0 || c00_3*d[0] < det3_min { continue; }
                let det3v = det3(d[0], d[1], d[2], g01, g02, g12);
                if det3v < det3_min { continue; }
                if w3 >= d[2] {
                    let mut g = [[0i64; 6]; 6];
                    g[0][0]=d[0]; g[1][1]=d[1]; g[2][2]=d[2];
                    g[0][1]=g01; g[1][0]=g01; g[0][2]=g02; g[2][0]=g02; g[1][2]=g12; g[2][1]=g12;
                    let box3 = [
                        isqrt((w3 as u128 * c00_3 as u128) / det3v as u128) as i64,
                        isqrt((w3 as u128 * c11_3 as u128) / det3v as u128) as i64,
                        isqrt((w3 as u128 * c22_3 as u128) / det3v as u128) as i64,
                        0, 0, 0,
                    ];
                    if check_box_k(3, a, &s, d_num, DDEN, &base_m, &g, &box3, w3) { continue; }
                }
                for g03 in (if sym23 { g02 } else { 0 })..=b03 {
                    for g13 in -b13..=b13 {
                        if sym23 && g03 == g02 && g13 < g12 { continue; }
                        let c22 = det3(d[0], d[1], d[3], g01, g03, g13);
                        if c22 <= 0 || c22*d[2] < det4_min { continue; }
                        for g23 in -b23..=b23 {
                            let (det4, adj4) = adj_sym4(d[0], d[1], d[2], d[3], g01, g02, g03, g12, g13, g23);
                            if det4 < det4_min || adj4[0][0]<=0 || adj4[1][1]<=0 || adj4[2][2]<=0 || adj4[3][3]<=0 { continue; }
                            if adj4[0][0]*d[0]<det4_min || adj4[1][1]*d[1]<det4_min || adj4[2][2]*d[2]<det4_min { continue; }
                            if w4 >= d[3] {
                                let mut g = [[0i64; 6]; 6];
                                let r4 = [[d[0],g01,g02,g03],[g01,d[1],g12,g13],[g02,g12,d[2],g23],[g03,g13,g23,d[3]]];
                                for i in 0..4 { for j in 0..4 { g[i][j]=r4[i][j]; } }
                                let box4 = [
                                    isqrt((w4 as u128 * adj4[0][0] as u128) / det4 as u128) as i64,
                                    isqrt((w4 as u128 * adj4[1][1] as u128) / det4 as u128) as i64,
                                    isqrt((w4 as u128 * adj4[2][2] as u128) / det4 as u128) as i64,
                                    isqrt((w4 as u128 * adj4[3][3] as u128) / det4 as u128) as i64,
                                    0, 0,
                                ];
                                if check_box_k(4, a, &s, d_num, DDEN, &base_m, &g, &box4, w4) { continue; }
                            }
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
                                            let v = [g04, g14, g24, g34];
                                            let mut q4 = 0i64;
                                            for i in 0..4 {
                                                q4 += adj4[i][i]*v[i]*v[i];
                                                for j in (i+1)..4 { q4 += 2*adj4[i][j]*v[i]*v[j]; }
                                            }
                                            if q4 > q_lim { continue; }
                                            let m5 = [
                                                [d[0],g01,g02,g03,g04],
                                                [g01,d[1],g12,g13,g14],
                                                [g02,g12,d[2],g23,g24],
                                                [g03,g13,g23,d[3],g34],
                                                [g04,g14,g24,g34,d[4]],
                                            ];
                                            let (det5, adj5) = adj_sym5(&m5);
                                            if det5 < (det5_min as i128) || adj5[0][0]<=0 || adj5[1][1]<=0 || adj5[2][2]<=0 || adj5[3][3]<=0 || adj5[4][4]<=0 { continue; }
                                            if w5 >= d[4] {
                                                let mut g = [[0i64; 6]; 6];
                                                for i in 0..5 { for j in 0..5 { g[i][j] = m5[i][j]; } }
                                                let box5 = [
                                                    isqrt((w5 as u128 * adj5[0][0] as u128) / det5 as u128) as i64,
                                                    isqrt((w5 as u128 * adj5[1][1] as u128) / det5 as u128) as i64,
                                                    isqrt((w5 as u128 * adj5[2][2] as u128) / det5 as u128) as i64,
                                                    isqrt((w5 as u128 * adj5[3][3] as u128) / det5 as u128) as i64,
                                                    isqrt((w5 as u128 * adj5[4][4] as u128) / det5 as u128) as i64,
                                                    0,
                                                ];
                                                if check_box_k(5, a, &s, d_num, DDEN, &base_m, &g, &box5, w5) { continue; }
                                            }
                                            // Extend to G_6!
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
                                                                if nodes > max_nodes {
                                                                    return ("CAP_G6", nodes, t0.elapsed().as_secs_f64());
                                                                }
                                                                let u = [g05 as i128, g15 as i128, g25 as i128, g35 as i128, g45 as i128];
                                                                let mut q5 = 0i128;
                                                                for i in 0..5 {
                                                                    q5 += adj5[i][i]*u[i]*u[i];
                                                                    for j in (i+1)..5 { q5 += 2*adj5[i][j]*u[i]*u[j]; }
                                                                }
                                                                if q5 > q6_lim { continue; }
                                                                let det6 = (d[5] as i128)*det5 - q5;
                                                                if det6 < (det6_min as i128) { continue; }
                                                                // Check diagonal 5x5 cofactors (adj6[i][i] = (det6*adj5[i][i] + ...) / det5)
                                                                // Actually compute exact adj6 diagonal via Sherman-Morrison:
                                                                // A^{-1} u = (1/det5) * adj5 * u => adj6[i][i] = (adj5[i][i]*det6 + (adj5*u)[i]^2) / det5
                                                                let mut au = [0i128; 5];
                                                                for i in 0..5 {
                                                                    for j in 0..5 { au[i] += adj5[i][j] * u[j]; }
                                                                }
                                                                let mut box6 = [0i64; 6];
                                                                let mut ok_pd = true;
                                                                for i in 0..5 {
                                                                    let adj6_ii = (adj5[i][i] * det6 + au[i] * au[i]) / det5;
                                                                    if adj6_ii <= 0 { ok_pd = false; break; }
                                                                    box6[i] = isqrt((w6 as u128 * adj6_ii as u128) / det6 as u128) as i64;
                                                                }
                                                                if !ok_pd { continue; }
                                                                box6[5] = isqrt((w6 as u128 * det5 as u128) / det6 as u128) as i64;
                                                                let mut g = [[0i64; 6]; 6];
                                                                for i in 0..5 { for j in 0..5 { g[i][j] = m5[i][j]; } }
                                                                g[0][5]=g05; g[5][0]=g05; g[1][5]=g15; g[5][1]=g15;
                                                                g[2][5]=g25; g[5][2]=g25; g[3][5]=g35; g[5][3]=g35;
                                                                g[4][5]=g45; g[5][4]=g45; g[5][5]=d[5];
                                                                if !check_box_k(6, a, &s, d_num, DDEN, &base_m, &g, &box6, w6) {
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

/// Check `branchA` needed `cap` at w = 5 or 7 (matching `synth_v6_r6.py:28-42`) for `s[5] <= 7` profiles.
fn branch_a_diag(n: usize, a: usize, s: &[usize; 6], t_cap: u128) -> (usize, u128, u128, u128, u128) {
    let d_num = dnum_of(n);
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let rhs = d_num << n_odd;
    let p: u128 = s.iter().map(|&x| x as u128).product();
    let cu = cum_k_bounds_core(a, s);
    let mut base_m = Vec::with_capacity(cu.len());
    for (idx, &cval) in cu.iter().enumerate() {
        let w = 3 + 2 * idx;
        let jw = s.iter().filter(|&&x| x <= w).count();
        if jw == 0 { base_m.push(0); }
        else {
            let l_int = eig_l_int(jw, p, t_cap);
            if l_int == 0 { base_m.push(cval); }
            else {
                let (c1, w3, w5, co) = count_lbox_breakdown(&s[..jw], l_int, w, t_cap, p);
                base_m.push(cval.min(c1 + w3 + w5 + co));
            }
        }
    }
    for &w in &[5usize, 7usize, 9usize] {
        if w > n_odd { continue; }
        let w_idx = (w - 3) / 2;
        let jw = s.iter().filter(|&&x| x <= w).count();
        if jw == 0 { continue; }
        let l_int = eig_l_int(jw, p, t_cap);
        if l_int == 0 { continue; }
        let mut lo = 0u128;
        let mut hi = base_m[w_idx];
        while lo < hi {
            let mid = (lo + hi + 1) / 2;
            let mut m2 = base_m.clone();
            m2[w_idx] = mid;
            if abel_sum_int(n_odd, d_num, DDEN, &m2) <= rhs { lo = mid; }
            else { hi = mid - 1; }
        }
        if lo > 0 {
            let (c1, w3, w5, co) = count_lbox_breakdown(&s[..jw], l_int, w, t_cap, p);
            return (w, l_int, lo, base_m[w_idx], c1 + w3 + w5 + co);
        }
    }
    (0, 0, 0, 0, 0)
}

fn check_g3_g4_g5_v6(a: usize, s: [usize; 6], t_cap: u128, d_num: u128) -> &'static str {
    let d: [i64; 6] = [s[0] as i64, s[1] as i64, s[2] as i64, s[3] as i64, s[4] as i64, s[5] as i64];
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let p: u128 = s.iter().map(|&x| x as u128).product();
    let cu = cum_k_bounds_core(a, &s);
    let mut base_m = Vec::with_capacity(cu.len());
    for (idx, &cval) in cu.iter().enumerate() {
        let w = 3 + 2 * idx;
        let jw = s.iter().filter(|&&x| x <= w).count();
        if jw == 0 { base_m.push(0); }
        else {
            let l_int = eig_l_int(jw, p, t_cap);
            if l_int == 0 { base_m.push(cval); }
            else {
                let (c1, w3, w5, co) = count_lbox_breakdown(&s[..jw], l_int, w, t_cap, p);
                base_m.push(cval.min(c1 + w3 + w5 + co));
            }
        }
    }
    let det6_min = (t_cap + 1) as i64;
    let det5_min = (det6_min + d[5] - 1) / d[5];
    let det4_min = (det5_min + d[4] - 1) / d[4];
    let det3_min = (det4_min + d[3] - 1) / d[3];
    let (b01, b02, b12) = (bnd_of(d[0], d[1]), bnd_of(d[0], d[2]), bnd_of(d[1], d[2]));
    let (b03, b13, b23) = (bnd_of(d[0], d[3]), bnd_of(d[1], d[3]), bnd_of(d[2], d[3]));
    let (b04, b14, b24, b34) = (bnd_of(d[0], d[4]), bnd_of(d[1], d[4]), bnd_of(d[2], d[4]), bnd_of(d[3], d[4]));
    let w_scan_for = |k: usize| -> i64 {
        let mut best = 0i64;
        for w in [3usize, 5, 7, 9, 11] {
            if w <= n_odd && s.iter().filter(|&&x| x <= w).count() <= k { best = w as i64; }
        }
        best
    };
    let (w3, w4, w5) = (w_scan_for(3).min(9), w_scan_for(4).min(9), w_scan_for(5).min(9));
    let mut g3_any = false;
    let mut g4_any = false;
    for g01 in 0..=b01 {
        let c22_3 = d[0]*d[1] - g01*g01;
        if c22_3 <= 0 || c22_3*d[2] < det3_min { continue; }
        for g02 in 0..=b02 {
            let c11_3 = d[0]*d[2] - g02*g02;
            if c11_3 <= 0 || c11_3*d[1] < det3_min { continue; }
            for g12 in (if g01 == 0 { 0 } else { -b12 })..=b12 {
                let c00_3 = d[1]*d[2] - g12*g12;
                if c00_3 <= 0 || c00_3*d[0] < det3_min { continue; }
                let det3v = det3(d[0], d[1], d[2], g01, g02, g12);
                if det3v < det3_min { continue; }
                if w3 >= d[2] {
                    let mut g = [[0i64; 6]; 6];
                    g[0][0]=d[0]; g[1][1]=d[1]; g[2][2]=d[2];
                    g[0][1]=g01; g[1][0]=g01; g[0][2]=g02; g[2][0]=g02; g[1][2]=g12; g[2][1]=g12;
                    let box3 = [
                        isqrt((w3 as u128 * c00_3 as u128) / det3v as u128) as i64,
                        isqrt((w3 as u128 * c11_3 as u128) / det3v as u128) as i64,
                        isqrt((w3 as u128 * c22_3 as u128) / det3v as u128) as i64,
                        0, 0, 0,
                    ];
                    if check_box_k(3, a, &s, d_num, DDEN, &base_m, &g, &box3, w3) { continue; }
                }
                g3_any = true;
                for g03 in 0..=b03 {
                    for g13 in -b13..=b13 {
                        let c22 = det3(d[0], d[1], d[3], g01, g03, g13);
                        if c22 <= 0 || c22*d[2] < det4_min { continue; }
                        for g23 in -b23..=b23 {
                            let (det4, adj4) = adj_sym4(d[0], d[1], d[2], d[3], g01, g02, g03, g12, g13, g23);
                            if det4 < det4_min || adj4[0][0]<=0 || adj4[1][1]<=0 || adj4[2][2]<=0 || adj4[3][3]<=0 { continue; }
                            if adj4[0][0]*d[0]<det4_min || adj4[1][1]*d[1]<det4_min || adj4[2][2]*d[2]<det4_min { continue; }
                            if w4 >= d[3] {
                                let mut g = [[0i64; 6]; 6];
                                let r4 = [[d[0],g01,g02,g03],[g01,d[1],g12,g13],[g02,g12,d[2],g23],[g03,g13,g23,d[3]]];
                                for i in 0..4 { for j in 0..4 { g[i][j]=r4[i][j]; } }
                                let box4 = [
                                    isqrt((w4 as u128 * adj4[0][0] as u128) / det4 as u128) as i64,
                                    isqrt((w4 as u128 * adj4[1][1] as u128) / det4 as u128) as i64,
                                    isqrt((w4 as u128 * adj4[2][2] as u128) / det4 as u128) as i64,
                                    isqrt((w4 as u128 * adj4[3][3] as u128) / det4 as u128) as i64,
                                    0, 0,
                                ];
                                if check_box_k(4, a, &s, d_num, DDEN, &base_m, &g, &box4, w4) { continue; }
                            }
                            g4_any = true;
                            if !(s[4] <= 7 && s[5] > 7) {
                                return if s[5] <= 7 { "BRANCH_A_W7" } else { "NEED_G6" };
                            }
                            let q_lim = d[4]*det4 - det5_min;
                            for g04 in 0..=b04 {
                                if d[0]*d[4] - g04*g04 <= 0 { continue; }
                                for g14 in -b14..=b14 {
                                    let c23 = det3(d[0], d[1], d[4], g01, g04, g14);
                                    if c23 <= 0 || c23*d[2]*d[3] < det5_min { continue; }
                                    for g24 in -b24..=b24 {
                                        for g34 in -b34..=b34 {
                                            let v = [g04, g14, g24, g34];
                                            let mut q4 = 0i64;
                                            for i in 0..4 {
                                                q4 += adj4[i][i]*v[i]*v[i];
                                                for j in (i+1)..4 { q4 += 2*adj4[i][j]*v[i]*v[j]; }
                                            }
                                            if q4 > q_lim { continue; }
                                            let m5 = [
                                                [d[0],g01,g02,g03,g04],
                                                [g01,d[1],g12,g13,g14],
                                                [g02,g12,d[2],g23,g24],
                                                [g03,g13,g23,d[3],g34],
                                                [g04,g14,g24,g34,d[4]],
                                            ];
                                            let (det5, adj5) = adj_sym5(&m5);
                                            if det5 < (det5_min as i128) || adj5[0][0]<=0 || adj5[1][1]<=0 || adj5[2][2]<=0 || adj5[3][3]<=0 || adj5[4][4]<=0 { continue; }
                                            let mut g = [[0i64; 6]; 6];
                                            for i in 0..5 { for j in 0..5 { g[i][j] = m5[i][j]; } }
                                            let box5 = [
                                                isqrt((w5 as u128 * adj5[0][0] as u128) / det5 as u128) as i64,
                                                isqrt((w5 as u128 * adj5[1][1] as u128) / det5 as u128) as i64,
                                                isqrt((w5 as u128 * adj5[2][2] as u128) / det5 as u128) as i64,
                                                isqrt((w5 as u128 * adj5[3][3] as u128) / det5 as u128) as i64,
                                                isqrt((w5 as u128 * adj5[4][4] as u128) / det5 as u128) as i64,
                                                0,
                                            ];
                                            if !check_box_k(5, a, &s, d_num, DDEN, &base_m, &g, &box5, w5) {
                                                return "FAIL_G5_V6";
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
    if !g3_any { "G3" } else if !g4_any { "G4" } else { "G5_V6" }
}

fn main() {
    let t_all = Instant::now();
    if std::env::args().any(|a| a == "--g6-deep") {
        let deep_cases: Vec<(&str, usize, usize, [usize; 6], u128)> = vec![
            ("k19 a12 T=22200", 18, 12, [3, 3, 5, 9, 9, 9], 22200),
            ("k19 a12 T=21000", 18, 12, [3, 3, 5, 9, 9, 9], 21000),
            ("k19 a12 T=21000", 18, 12, [3, 3, 5, 7, 9, 9], 21000),
            ("k19 a12 T=20000", 18, 12, [3, 3, 5, 9, 9, 9], 20000),
            ("k19 a12 T=20000", 18, 12, [3, 3, 5, 7, 9, 9], 20000),
            ("k19 a10 T=15999", 18, 10, [3, 3, 3, 9, 9, 9], 15999),
            ("k19 a10 T=15999", 18, 10, [3, 3, 5, 5, 9, 9], 15999),
            ("k19 a10 T=15999", 18, 10, [3, 3, 5, 7, 9, 9], 15999),
            ("k19 a10 T=15000", 18, 10, [3, 3, 3, 9, 9, 9], 15000),
            ("k20 a12 T=17000", 19, 12, [3, 3, 3, 9, 9, 9], 17000),
            ("k21 a12 T=16500", 20, 12, [3, 3, 3, 9, 9, 9], 16500),
            ("k21 a12 T=16000", 20, 12, [3, 3, 3, 9, 9, 9], 16000),
            ("k21 a12 T=15500", 20, 12, [3, 3, 3, 9, 9, 9], 15500),
            ("k21 a12 T=15000", 20, 12, [3, 3, 3, 9, 9, 9], 15000),
            ("k21 a11 T=14999", 20, 11, [3, 3, 3, 9, 9, 9], 14999),
            ("k21 a11 T=14500", 20, 11, [3, 3, 3, 9, 9, 9], 14500),
            ("k21 a11 T=14500", 20, 11, [3, 3, 5, 5, 9, 9], 14500),
            ("k21 a13 T=17000", 20, 13, [3, 3, 3, 9, 9, 9], 17000),
        ];
        println!("=== DEEP G_6 SYM CHECK (max_nodes = 150M) ===");
        for (lbl, n, a, s, t_cap) in deep_cases {
            let (st, nd, dt) = solve_g6_sym(a, s, t_cap, dnum_of(n), 150_000_000);
            println!("  {:<18} {:?} -> {:<10} (nodes={:>10}, {:.3}s)", lbl, s, st, nd, dt);
        }
        println!("Total dt={:.2}s", t_all.elapsed().as_secs_f64());
        return;
    }
    let cases: Vec<(&str, usize, usize, u128, f64, Vec<u128>)> = vec![
        ("k=19 a=10 (cur 15999)", 18, 10, 15999, 9.0, vec![15999, 15000, 14500, 14000, 13500, 13000]),
        ("k=19 a=11 (cur 18799)", 18, 11, 18799, 9.0, vec![18799, 17500, 17000, 16500]),
        ("k=19 a=12 (cur 22200)", 18, 12, 22200, 9.0, vec![22200, 21000, 20000, 19500, 19000]),
        ("k=19 a=13 (cur 22500)", 18, 13, 22500, 9.0, vec![22500, 21600, 21000]),
        ("k=20 a=10 (cur 12699)", 19, 10, 12699, 9.5, vec![12699, 12000, 11500, 11000]),
        ("k=20 a=11 (cur 16299)", 19, 11, 16299, 9.5, vec![16299, 15500, 15000, 14500, 14000]),
        ("k=20 a=12 (NOT in V6!, cur 20208)", 19, 12, 20208, 9.5, vec![20208, 19000, 18000, 17500, 17000, 16500]),
        ("k=20 a=13 (cur 20100)", 19, 13, 20100, 9.5, vec![20100, 19500, 19200, 19000]),
        ("k=21 a=10 (cur 12699)", 20, 10, 12699, 10.0, vec![12699, 12000, 11500, 11000]),
        ("k=21 a=11 (cur 14999)", 20, 11, 14999, 10.0, vec![14999, 14500, 14000, 13500]),
        ("k=21 a=12 (NOT in V6!, cur 17396)", 20, 12, 17396, 10.0, vec![17396, 16500, 16000, 15500, 15000, 14500]),
        ("k=21 a=13 (cur 19200)", 20, 13, 19200, 10.0, vec![19200, 18000, 17500, 17000, 16500]),
    ];

    for (label, n, a, cur_cap, slope, ts) in cases {
        let d_num = dnum_of(n);
        let n_odd = if a % 2 == 1 { a } else { a - 1 };
        let rhs = d_num << n_odd;
        let all_profs = gen_profiles(a);
        println!("\n=== {} (n={}, a={}, slope={:.1}) ===", label, n, a, slope);
        for t_cap in ts {
            let t0 = Instant::now();
            let dnat = slope * ((t_cap as f64) / (cur_cap as f64)).ln();
            let (mut n_v1, mut n_g3, mut n_g4, mut n_g5, mut n_4t) = (0, 0, 0, 0, 0);
            let mut branch_a_list = Vec::new();
            let mut need_g6_list = Vec::new();
            let mut fail_g5_list = Vec::new();
            for &s in &all_profs {
                let p: u128 = s.iter().map(|&x| x as u128).product();
                if p <= t_cap { continue; }
                if a % 2 == 1 && s[4] == a { continue; }
                let cu = cum_k_bounds_core(a, &s);
                if abel_sum_int(n_odd, d_num, DDEN, &cu) <= rhs || check_seq_rr(n, a, &s, t_cap) { continue; }
                n_v1 += 1;
                if 4 * t_cap < p {
                    n_4t += 1;
                    continue;
                }
                match check_g3_g4_g5_v6(a, s, t_cap, d_num) {
                    "G3" => n_g3 += 1,
                    "G4" => n_g4 += 1,
                    "G5_V6" => n_g5 += 1,
                    "BRANCH_A_W7" => branch_a_list.push(s),
                    "NEED_G6" => need_g6_list.push(s),
                    "FAIL_G5_V6" => fail_g5_list.push(s),
                    _ => unreachable!(),
                }
            }
            let mut g6_summary = Vec::new();
            for &s in &need_g6_list {
                let (st, nd, dt) = solve_g6_sym(a, s, t_cap, d_num, 3_000_000);
                g6_summary.push((s, st, nd, dt));
            }
            let v6_ok = n_4t == 0 && fail_g5_list.is_empty() && need_g6_list.is_empty();
            let v7_ok = n_4t == 0 && fail_g5_list.is_empty() && g6_summary.iter().all(|x| x.1 == "REFUTED_G6");
            println!(
                "  T={:5} ({:+6.3} nats) | V1={:2} [G3={:2} G4={:2} G5={:2} bA={:2} G6_need={:2} failG5={:2} 4T<p={}] | V6_cand={} V7_cand={} | dt={:.2}s",
                t_cap, dnat, n_v1, n_g3, n_g4, n_g5, branch_a_list.len(), need_g6_list.len(), fail_g5_list.len(), n_4t,
                if v6_ok { "YES" } else { "no " },
                if v7_ok { "YES" } else { "no " },
                t0.elapsed().as_secs_f64()
            );
            for s in &branch_a_list {
                let (w, l_int, cap, bm, raw) = branch_a_diag(n, a, s, t_cap);
                println!("      bA  {:?} w={} L={} need_cap={} (base_m={}, raw_lbox={})", s, w, l_int, cap, bm, raw);
            }
            for s in &fail_g5_list {
                println!("      FAIL_G5 {:?}", s);
            }
            for (s, st, nd, dt) in &g6_summary {
                let (w, l_int, cap, bm, raw) = branch_a_diag(n, a, s, t_cap);
                println!("      G6  {:?} -> {:<10} (nodes={:>7}, {:.2}s) | bA_w={} L={} cap={}/{}", s, st, nd, dt, w, l_int, cap, bm);
                let _ = raw;
            }
        }
    }
    println!("\nTotal dt={:.2}s", t_all.elapsed().as_secs_f64());
}
