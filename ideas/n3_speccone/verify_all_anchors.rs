// Fast Rust probe for r=7 G5Anchor optimal detMin + node counts for r=6 at target T.
// Compile: rustc -O ideas/n3_speccone/r7_g5_probe.rs -o ideas/n3_speccone/r7_g5_probe

fn bnd_of(di: i64, dj: i64) -> i64 {
    di.min(dj).min((di + dj) / 2 - 2)
}

fn isqrt(x: u128) -> u64 {
    if x == 0 { return 0; }
    let mut r = (x as f64).sqrt() as u128;
    while (r + 1) * (r + 1) <= x { r += 1; }
    while r * r > x { r -= 1; }
    r as u64
}

fn dedup_exact_mk_ok(
    ab_int: u128, mk_int: u128, n_odd: u32, d_num: u128, d_den: u128,
    m4: u128, m6: u128, d0_int: u128,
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
    if lhs_lo_256 > dn_z * scale2 * 256 { return false; }
    if mk_z > scale2 {
        let ab_hi = ab_z + 2 * mk_z;
        let dn_hi = dn_z + 2;
        let net4_hi = ab_hi + 4 * dd_z * mk_z - 2 * (dn_hi + 4 * dd_z) * scale2;
        let net6_hi = ab_hi + 6 * dd_z * mk_z - 2 * (dn_hi + 6 * dd_z) * scale2;
        let lhs_hi_256 = (ab_hi - d0_z) * 256 + (m4 as i128) * net4_hi * 16 + (m6 as i128) * net6_hi * 4;
        if lhs_hi_256 > dn_hi * scale2 * 256 { return false; }
    }
    true
}

fn d0_unit(n_odd: u32, d_num: u128, d_den: u128, we: u32, d_i: u32) -> u128 {
    if n_odd >= d_i + we - 1 {
        (d_num + (we + d_i) as u128 * d_den) << (n_odd - d_i - (we - 1))
    } else { 0 }
}

fn ab_mk_tail21_from_me(d_num: u128, d_den: u128, me: [u128; 7]) -> (u128, u128) {
    // me corresponds to w = 9, 11, 13, 15, 17, 19, 21
    let ab = me[0] * (3 * d_num + 25 * d_den) * (1 << 10)
        + me[1] * (3 * d_num + 31 * d_den) * (1 << 8)
        + me[2] * (3 * d_num + 37 * d_den) * (1 << 6)
        + me[3] * (3 * d_num + 43 * d_den) * (1 << 4)
        + me[4] * (3 * d_num + 49 * d_den) * (1 << 2)
        + me[5] * (3 * d_num + 55 * d_den)
        + me[6] * (d_num + 21 * d_den);
    let mk = me[0] * 3 * (1 << 10)
        + me[1] * 3 * (1 << 8)
        + me[2] * 3 * (1 << 6)
        + me[3] * 3 * (1 << 4)
        + me[4] * 3 * (1 << 2)
        + me[5] * 3
        + me[6];
    (ab, mk)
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
fn triple_min(di: i64, dj: i64, dk: i64, gij: i64, gik: i64, gjk: i64) -> i64 {
    let m1 = gij + gik + gjk;
    let m2 = gij - gik - gjk;
    let m3 = -gij + gik - gjk;
    let m4 = -gij - gik + gjk;
    di + dj + dk + 2 * m1.min(m2).min(m3).min(m4)
}

fn compute_max_c7(d_num: u128, d_den: u128, m3: u128, m5: u128, b7: u128, ab_tail: u128, mk_tail: u128) -> usize {
    let c_ab3 = (3 * d_num + 7 * d_den) << 16;
    let c_ab5 = (3 * d_num + 13 * d_den) << 14;
    let c_ab7 = (3 * d_num + 19 * d_den) << 12;
    let ab_base = ab_tail + m3 * c_ab3 + m5 * c_ab5;
    let mk_base = mk_tail + m3 * (3 << 16) + m5 * (3 << 14);
    let mut best = 0usize;
    for c in 1..=16usize {
        let m7 = b7.min((2 * c) as u128);
        if dedup_exact_mk_ok(ab_base + m7 * c_ab7, mk_base + m7 * (3 << 12), 21, d_num, d_den, 0, 0, 0) {
            best = c;
        } else { break; }
    }
    best
}

fn check_box5(
    d_num: u128, d_den: u128, d: [i64; 5], jw3: usize, jw5: usize,
    b3: u128, b5: u128, b7: u128, ab_tail: u128, mk_tail: u128,
    g: [[i64; 5]; 5], box_b: [i64; 5],
) -> bool {
    let mut e4u = [0u128; 5];
    for i in 0..5 {
        let cnt = d.iter().filter(|&&x| x == d[i]).count();
        if d[i] <= 5 || cnt == 1 { e4u[i] = d0_unit(21, d_num, d_den, 4, d[i] as u32); }
    }
    let (mut m4, mut d0s, mut mk3, mut mk5, mut mk7) = (0u128, 0u128, 0u32, 0u32, 0u32);
    for x0 in 0..=box_b[0] {
        let x1_lo = if x0 == 0 { 0 } else { -box_b[1] };
        for x1 in x1_lo..=box_b[1] {
            let x2_lo = if x0 == 0 && x1 == 0 { 0 } else { -box_b[2] };
            for x2 in x2_lo..=box_b[2] {
                let x3_lo = if x0 == 0 && x1 == 0 && x2 == 0 { 0 } else { -box_b[3] };
                for x3 in x3_lo..=box_b[3] {
                    let x4_lo = if x0 == 0 && x1 == 0 && x2 == 0 && x3 == 0 { 1 } else { -box_b[4] };
                    for x4 in x4_lo..=box_b[4] {
                        let q = d[0]*x0*x0 + d[1]*x1*x1 + d[2]*x2*x2 + d[3]*x3*x3 + d[4]*x4*x4
                            + 2*(g[0][1]*x0*x1 + g[0][2]*x0*x2 + g[0][3]*x0*x3 + g[0][4]*x0*x4
                               + g[1][2]*x1*x2 + g[1][3]*x1*x3 + g[1][4]*x1*x4
                               + g[2][3]*x2*x3 + g[2][4]*x2*x4 + g[3][4]*x3*x4);
                        if q <= 2 { return true; }
                        else if q == 4 {
                            let xv = [x0, x1, x2, x3, x4];
                            m4 += 1;
                            for i in 0..5 {
                                let hi: i64 = (0..5).map(|j| g[i][j] * xv[j]).sum();
                                if hi != 0 { d0s += e4u[i]; }
                            }
                        } else if q > 7 || (x0.abs() + x1.abs() + x2.abs() + x3.abs() + x4.abs()) % 2 == 0 {
                            continue;
                        } else if q == 3 && ((x4 != 0 && d[4] > 3) || (x4 == 0 && x3 != 0 && d[3] > 3)
                            || (x4 == 0 && x3 == 0 && x2 != 0 && d[2] > 3)
                            || (x4 == 0 && x3 == 0 && x2 == 0 && x1 != 0 && d[1] > 3) || d[0] > 3) {
                            return true;
                        } else {
                            let bit = 1u32 << ((x0.abs()%2) + 2*(x1.abs()%2) + 4*(x2.abs()%2) + 8*(x3.abs()%2) + 16*(x4.abs()%2));
                            let in3 = (jw3 >= 5 || x4 == 0) && (jw3 >= 4 || x3 == 0) && (jw3 >= 3 || x2 == 0) && (jw3 >= 2 || x1 == 0) && (jw3 >= 1 || x0 == 0);
                            let in5 = (jw5 >= 5 || x4 == 0) && (jw5 >= 4 || x3 == 0) && (jw5 >= 3 || x2 == 0) && (jw5 >= 2 || x1 == 0) && (jw5 >= 1 || x0 == 0);
                            if q <= 3 && in3 { mk3 |= bit; }
                            if q <= 5 && in5 { mk5 |= bit; }
                            mk7 |= bit;
                        }
                    }
                }
            }
        }
    }
    let m3 = b3.min(2 * mk3.count_ones() as u128);
    let m5 = b5.min(2 * mk5.count_ones() as u128);
    let m7 = b7.min(2 * mk7.count_ones() as u128);
    let ab_a = ab_tail + m3*((3*d_num + 7*d_den)<<16) + m5*((3*d_num + 13*d_den)<<14) + m7*((3*d_num + 19*d_den)<<12);
    let mk_a = mk_tail + m3*(3<<16) + m5*(3<<14) + m7*(3<<12);
    let m6_extra = if d[0]==3 && d[1]==3 && d[2]==3 && g[0][1]==0 && g[0][2]==0 && g[1][2]==0 { 4u128 } else { 0u128 };
    dedup_exact_mk_ok(ab_a, mk_a, 21, d_num, d_den, m4, m6_extra, d0s)
}

fn exact_gram5(
    d_num: u128, d_den: u128, d: [i64; 5], det_min: i64,
    b3: u128, b5: u128, b7: u128, ab_tail: u128, mk_tail: u128,
) -> (bool, u64) {
    let prod5 = d[0]*d[1]*d[2]*d[3]*d[4];
    if det_min > prod5 { return (true, 0); }
    let jw3 = d.iter().filter(|&&x| x <= 3).count();
    let jw5 = d.iter().filter(|&&x| x <= 5).count();
    let (b01, b02, b12) = (bnd_of(d[0], d[1]), bnd_of(d[0], d[2]), bnd_of(d[1], d[2]));
    let (b03, b13, b23) = (bnd_of(d[0], d[3]), bnd_of(d[1], d[3]), bnd_of(d[2], d[3]));
    let (b04, b14, b24, b34) = (bnd_of(d[0], d[4]), bnd_of(d[1], d[4]), bnd_of(d[2], d[4]), bnd_of(d[3], d[4]));
    let (sym23, sym34) = (d[2] == d[3], d[3] == d[4]);
    let det4_min = (det_min + d[4] - 1) / d[4];
    let mut nodes = 0u64;
    for g01 in 0..=b01 {
        if (d[0]*d[1] - g01*g01)*d[2]*d[3]*d[4] < det_min { continue; }
        for g02 in 0..=b02 {
            let g12_lo = if g01 == 0 { 0 } else { -b12 };
            for g12 in g12_lo..=b12 {
                let c33 = det3(d[0], d[1], d[2], g01, g02, g12);
                if c33 <= 0 || c33*d[3]*d[4] < det_min { continue; }
                for g03 in (if sym23 { g02 } else { 0 })..=b03 {
                    let g13_lo = if sym23 && g01 != 0 && g03 == g02 { g12 } else { -b13 };
                    for g13 in g13_lo..=b13 {
                        let c22 = det3(d[0], d[1], d[3], g01, g03, g13);
                        if c22 <= 0 || c22*d[2]*d[4] < det_min { continue; }
                        for g23 in -b23..=b23 {
                            let (det4, adj4) = adj_sym4(d[0], d[1], d[2], d[3], g01, g02, g03, g12, g13, g23);
                            if det4 < det4_min || adj4[0][0] <= 0 || adj4[1][1] <= 0 || adj4[2][2] <= 0 || adj4[3][3] <= 0 { continue; }
                            let t012 = triple_min(d[0], d[1], d[2], g01, g02, g12);
                            let t013 = triple_min(d[0], d[1], d[3], g01, g03, g13);
                            let t023 = triple_min(d[0], d[2], d[3], g02, g03, g23);
                            let t123 = triple_min(d[1], d[2], d[3], g12, g13, g23);
                            let c3u = jw3 + if jw3 >= 3 && t012 <= 3 { 1 } else { 0 };
                            let c5u = jw5 + if jw5 >= 3 && t012 <= 5 { 1 } else { 0 }
                                + if jw5 >= 4 { (if t013 <= 5 {1} else {0}) + (if t023 <= 5 {1} else {0}) + (if t123 <= 5 {1} else {0}) } else { 0 };
                            let max_c7 = if jw5 <= 4 { compute_max_c7(d_num, d_den, b3.min((2*c3u) as u128), b5.min((2*c5u) as u128), b7, ab_tail, mk_tail) } else { 0 };
                            let c7_4 = 5 + (if t012<=7{1}else{0}) + (if t013<=7{1}else{0}) + (if t023<=7{1}else{0}) + (if t123<=7{1}else{0});
                            let q_lim = d[4]*det4 - det_min;
                            let (a00, a01, a02, a03) = (adj4[0][0], adj4[0][1], adj4[0][2], adj4[0][3]);
                            let (a11, a12, a13, a22, a23, a33) = (adj4[1][1], adj4[1][2], adj4[1][3], adj4[2][2], adj4[2][3], adj4[3][3]);
                            for g04 in (if sym34 { g03 } else { 0 })..=b04 {
                                if d[0]*d[4] - g04*g04 <= 0 { continue; }
                                let g14_lo = if sym34 && g01 != 0 && g04 == g03 { g13 } else { -b14 };
                                for g14 in g14_lo..=b14 {
                                    let c23 = det3(d[0], d[1], d[4], g01, g04, g14);
                                    if c23 <= 0 || c23*d[2]*d[3] < det_min { continue; }
                                    let t014 = triple_min(d[0], d[1], d[4], g01, g04, g14);
                                    for g24 in -b24..=b24 {
                                        let c13 = det3(d[0], d[2], d[4], g02, g04, g24);
                                        if c13 <= 0 || c13*d[1]*d[3] < det_min { continue; }
                                        let c03 = det3(d[1], d[2], d[4], g12, g14, g24);
                                        if c03 <= 0 || c03*d[0]*d[3] < det_min { continue; }
                                        let cq = a00*g04*g04 + a11*g14*g14 + a22*g24*g24 + 2*(a01*g04*g14 + a02*g04*g24 + a12*g14*g24);
                                        let bq = a03*g04 + a13*g14 + a23*g24;
                                        if bq*bq < a33*(cq - q_lim) { continue; }
                                        let c7_pre = c7_4 + (if t014<=7{1}else{0}) + (if triple_min(d[0],d[2],d[4],g02,g04,g24)<=7{1}else{0}) + (if triple_min(d[1],d[2],d[4],g12,g14,g24)<=7{1}else{0});
                                        for g34 in -b34..=b34 {
                                            let det5 = d[4]*det4 - (a33*g34*g34 + 2*bq*g34 + cq);
                                            if det5 < det_min { continue; }
                                            nodes += 1;
                                            let c7 = c7_pre + (if triple_min(d[0],d[3],d[4],g03,g04,g34)<=7{1}else{0}) + (if triple_min(d[1],d[3],d[4],g13,g14,g34)<=7{1}else{0}) + (if triple_min(d[2],d[3],d[4],g23,g24,g34)<=7{1}else{0}) + 1;
                                            let det5_4 = 4*det5;
                                            if jw5 <= 4 && 7*d[4]*a00 < det5_4 && 7*d[4]*a11 < det5_4 && 7*d[4]*a22 < det5_4 && 7*d[4]*a33 < det5_4 && 7*det4 < det5_4 && c7 <= max_c7 { continue; }
                                            let cof0 = adj_sym4(d[1], d[2], d[3], d[4], g12, g13, g14, g23, g24, g34).0;
                                            if cof0 <= 0 || cof0*d[0] < det_min { continue; }
                                            let cof1 = adj_sym4(d[0], d[2], d[3], d[4], g02, g03, g04, g23, g24, g34).0;
                                            if cof1 <= 0 || cof1*d[1] < det_min { continue; }
                                            let cof2 = adj_sym4(d[0], d[1], d[3], d[4], g01, g03, g04, g13, g14, g34).0;
                                            if cof2 <= 0 || cof2*d[2] < det_min { continue; }
                                            let cof3 = adj_sym4(d[0], d[1], d[2], d[4], g01, g02, g04, g12, g14, g24).0;
                                            if cof3 <= 0 || cof3*d[3] < det_min { continue; }
                                            if jw5 <= 4 && 7*cof0 < det5_4 && 7*cof1 < det5_4 && 7*cof2 < det5_4 && 7*cof3 < det5_4 && 7*det4 < det5_4 && c7 <= max_c7 { continue; }
                                            let box_b = [
                                                isqrt((7*cof0 as u128)/det5 as u128) as i64,
                                                isqrt((7*cof1 as u128)/det5 as u128) as i64,
                                                isqrt((7*cof2 as u128)/det5 as u128) as i64,
                                                isqrt((7*cof3 as u128)/det5 as u128) as i64,
                                                isqrt((7*det4 as u128)/det5 as u128) as i64,
                                            ];
                                            let gm = [[d[0],g01,g02,g03,g04],[g01,d[1],g12,g13,g14],[g02,g12,d[2],g23,g24],[g03,g13,g23,d[3],g34],[g04,g14,g24,g34,d[4]]];
                                            if !check_box5(d_num, d_den, d, jw3, jw5, b3, b5, b7, ab_tail, mk_tail, gm, box_b) {
                                                return (false, nodes);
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
    (true, nodes)
}

fn main() {
    let (ok, nd) = exact_gram5(8956, 1000, [3, 3, 5, 7, 7], 1506, 4, 8, 32, 2533392384, 139264);
    if !ok { println!("FAIL R6 n=18 [3, 3, 5, 7, 7] dm=1506 ab=2533392384 mk=139264 (nodes={})", nd); } else { println!("PASS R6 n=18 [3, 3, 5, 7, 7] dm=1506 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(8956, 1000, [3, 3, 7, 7, 7], 1506, 4, 4, 32, 4707057664, 262144);
    if !ok { println!("FAIL R6 n=18 [3, 3, 7, 7, 7] dm=1506 ab=4707057664 mk=262144 (nodes={})", nd); } else { println!("PASS R6 n=18 [3, 3, 7, 7, 7] dm=1506 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(8956, 1000, [3, 5, 5, 5, 5], 1506, 2, 32, 32, 2533392384, 139264);
    if !ok { println!("FAIL R6 n=18 [3, 5, 5, 5, 5] dm=1506 ab=2533392384 mk=139264 (nodes={})", nd); } else { println!("PASS R6 n=18 [3, 5, 5, 5, 5] dm=1506 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(8956, 1000, [3, 5, 5, 5, 7], 1506, 2, 16, 32, 2402590720, 133120);
    if !ok { println!("FAIL R6 n=18 [3, 5, 5, 5, 7] dm=1506 ab=2402590720 mk=133120 (nodes={})", nd); } else { println!("PASS R6 n=18 [3, 5, 5, 5, 7] dm=1506 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(8956, 1000, [3, 5, 5, 7, 7], 2466, 2, 8, 32, 4707057664, 262144);
    if !ok { println!("FAIL R6 n=18 [3, 5, 5, 7, 7] dm=2466 ab=4707057664 mk=262144 (nodes={})", nd); } else { println!("PASS R6 n=18 [3, 5, 5, 7, 7] dm=2466 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(8956, 1000, [5, 5, 5, 5, 5], 1506, 0, 32, 32, 4707057664, 262144);
    if !ok { println!("FAIL R6 n=18 [5, 5, 5, 5, 5] dm=1506 ab=4707057664 mk=262144 (nodes={})", nd); } else { println!("PASS R6 n=18 [5, 5, 5, 5, 5] dm=1506 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [3, 3, 5, 5, 7], 1323, 4, 16, 32, 2598942720, 133120);
    if !ok { println!("FAIL R6 n=19 [3, 3, 5, 5, 7] dm=1323 ab=2598942720 mk=133120 (nodes={})", nd); } else { println!("PASS R6 n=19 [3, 3, 5, 5, 7] dm=1323 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [3, 3, 5, 7, 7], 1323, 4, 8, 32, 2738806784, 139264);
    if !ok { println!("FAIL R6 n=19 [3, 3, 5, 7, 7] dm=1323 ab=2738806784 mk=139264 (nodes={})", nd); } else { println!("PASS R6 n=19 [3, 3, 5, 7, 7] dm=1323 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [3, 3, 7, 7, 7], 1323, 4, 4, 32, 5093720064, 262144);
    if !ok { println!("FAIL R6 n=19 [3, 3, 7, 7, 7] dm=1323 ab=5093720064 mk=262144 (nodes={})", nd); } else { println!("PASS R6 n=19 [3, 3, 7, 7, 7] dm=1323 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [3, 5, 5, 5, 5], 1323, 2, 32, 32, 3249111040, 163840);
    if !ok { println!("FAIL R6 n=19 [3, 5, 5, 5, 5] dm=1323 ab=3249111040 mk=163840 (nodes={})", nd); } else { println!("PASS R6 n=19 [3, 5, 5, 5, 5] dm=1323 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [3, 5, 5, 7, 7], 2233, 2, 8, 32, 5093720064, 262144);
    if !ok { println!("FAIL R6 n=19 [3, 5, 5, 7, 7] dm=2233 ab=5093720064 mk=262144 (nodes={})", nd); } else { println!("PASS R6 n=19 [3, 5, 5, 7, 7] dm=2233 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [5, 5, 5, 5, 5], 1323, 0, 32, 32, 5093720064, 262144);
    if !ok { println!("FAIL R6 n=19 [5, 5, 5, 5, 5] dm=1323 ab=5093720064 mk=262144 (nodes={})", nd); } else { println!("PASS R6 n=19 [5, 5, 5, 5, 5] dm=1323 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [3, 3, 3, 7, 7], 1131, 8, 8, 32, 2757529600, 131200);
    if !ok { println!("FAIL R6 n=20 [3, 3, 3, 7, 7] dm=1131 ab=2757529600 mk=131200 (nodes={})", nd); } else { println!("PASS R6 n=20 [3, 3, 3, 7, 7] dm=1131 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [3, 3, 5, 5, 7], 1131, 4, 16, 32, 2808872960, 133120);
    if !ok { println!("FAIL R6 n=20 [3, 3, 5, 5, 7] dm=1131 ab=2808872960 mk=133120 (nodes={})", nd); } else { println!("PASS R6 n=20 [3, 3, 5, 5, 7] dm=1131 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [3, 3, 5, 7, 7], 1131, 4, 8, 32, 3507486720, 163840);
    if !ok { println!("FAIL R6 n=20 [3, 3, 5, 7, 7] dm=1131 ab=3507486720 mk=163840 (nodes={})", nd); } else { println!("PASS R6 n=20 [3, 3, 5, 7, 7] dm=1131 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [3, 3, 7, 7, 7], 1745, 4, 4, 32, 5507121152, 262144);
    if !ok { println!("FAIL R6 n=20 [3, 3, 7, 7, 7] dm=1745 ab=5507121152 mk=262144 (nodes={})", nd); } else { println!("PASS R6 n=20 [3, 3, 7, 7, 7] dm=1745 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [3, 5, 5, 5, 5], 1131, 2, 32, 32, 3507486720, 163840);
    if !ok { println!("FAIL R6 n=20 [3, 5, 5, 5, 5] dm=1131 ab=3507486720 mk=163840 (nodes={})", nd); } else { println!("PASS R6 n=20 [3, 5, 5, 5, 5] dm=1131 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [3, 5, 5, 5, 7], 1131, 2, 16, 32, 2757529600, 131200);
    if !ok { println!("FAIL R6 n=20 [3, 5, 5, 5, 7] dm=1131 ab=2757529600 mk=131200 (nodes={})", nd); } else { println!("PASS R6 n=20 [3, 5, 5, 5, 7] dm=1131 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [5, 5, 5, 5, 5], 1131, 0, 32, 32, 5507121152, 262144);
    if !ok { println!("FAIL R6 n=20 [5, 5, 5, 5, 5] dm=1131 ab=5507121152 mk=262144 (nodes={})", nd); } else { println!("PASS R6 n=20 [5, 5, 5, 5, 5] dm=1131 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(8956, 1000, [3, 3, 5, 7, 7], 1846, 4, 8, 32, 2631516160, 143360);
    if !ok { println!("FAIL R7 n=18 [3, 3, 5, 7, 7] dm=1846 ab=2631516160 mk=143360 (nodes={})", nd); } else { println!("PASS R7 n=18 [3, 3, 5, 7, 7] dm=1846 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(8956, 1000, [3, 3, 5, 7, 7], 1784, 4, 8, 32, 2429169664, 134144);
    if !ok { println!("FAIL R7 n=18 [3, 3, 5, 7, 7] dm=1784 ab=2429169664 mk=134144 (nodes={})", nd); } else { println!("PASS R7 n=18 [3, 3, 5, 7, 7] dm=1784 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(8956, 1000, [3, 3, 7, 7, 7], 2181, 4, 4, 32, 4315283456, 229376);
    if !ok { println!("FAIL R7 n=18 [3, 3, 7, 7, 7] dm=2181 ab=4315283456 mk=229376 (nodes={})", nd); } else { println!("PASS R7 n=18 [3, 3, 7, 7, 7] dm=2181 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(8956, 1000, [3, 3, 7, 7, 7], 1846, 4, 4, 32, 2893119488, 155648);
    if !ok { println!("FAIL R7 n=18 [3, 3, 7, 7, 7] dm=1846 ab=2893119488 mk=155648 (nodes={})", nd); } else { println!("PASS R7 n=18 [3, 3, 7, 7, 7] dm=1846 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(8956, 1000, [3, 3, 7, 7, 7], 1784, 4, 4, 32, 2500714496, 137216);
    if !ok { println!("FAIL R7 n=18 [3, 3, 7, 7, 7] dm=1784 ab=2500714496 mk=137216 (nodes={})", nd); } else { println!("PASS R7 n=18 [3, 3, 7, 7, 7] dm=1784 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(8956, 1000, [3, 3, 7, 7, 7], 1851, 4, 4, 32, 2393397248, 132608);
    if !ok { println!("FAIL R7 n=18 [3, 3, 7, 7, 7] dm=1851 ab=2393397248 mk=132608 (nodes={})", nd); } else { println!("PASS R7 n=18 [3, 3, 7, 7, 7] dm=1851 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(8956, 1000, [3, 5, 5, 5, 5], 1846, 2, 32, 32, 2631516160, 143360);
    if !ok { println!("FAIL R7 n=18 [3, 5, 5, 5, 5] dm=1846 ab=2631516160 mk=143360 (nodes={})", nd); } else { println!("PASS R7 n=18 [3, 5, 5, 5, 5] dm=1846 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(8956, 1000, [3, 5, 5, 5, 5], 1784, 2, 32, 32, 2500714496, 137216);
    if !ok { println!("FAIL R7 n=18 [3, 5, 5, 5, 5] dm=1784 ab=2500714496 mk=137216 (nodes={})", nd); } else { println!("PASS R7 n=18 [3, 5, 5, 5, 5] dm=1784 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(8956, 1000, [3, 5, 5, 5, 5], 1851, 2, 32, 32, 2393397248, 132608);
    if !ok { println!("FAIL R7 n=18 [3, 5, 5, 5, 5] dm=1851 ab=2393397248 mk=132608 (nodes={})", nd); } else { println!("PASS R7 n=18 [3, 5, 5, 5, 5] dm=1851 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(8956, 1000, [3, 5, 5, 7, 7], 2181, 2, 8, 32, 3367174144, 180224);
    if !ok { println!("FAIL R7 n=18 [3, 5, 5, 7, 7] dm=2181 ab=3367174144 mk=180224 (nodes={})", nd); } else { println!("PASS R7 n=18 [3, 5, 5, 7, 7] dm=2181 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(8956, 1000, [5, 5, 5, 5, 5], 2181, 0, 32, 32, 4315283456, 229376);
    if !ok { println!("FAIL R7 n=18 [5, 5, 5, 5, 5] dm=2181 ab=4315283456 mk=229376 (nodes={})", nd); } else { println!("PASS R7 n=18 [5, 5, 5, 5, 5] dm=2181 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(8956, 1000, [5, 5, 5, 5, 5], 1846, 0, 32, 32, 2893119488, 155648);
    if !ok { println!("FAIL R7 n=18 [5, 5, 5, 5, 5] dm=1846 ab=2893119488 mk=155648 (nodes={})", nd); } else { println!("PASS R7 n=18 [5, 5, 5, 5, 5] dm=1846 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(8956, 1000, [5, 5, 5, 5, 5], 1784, 0, 32, 32, 2500714496, 137216);
    if !ok { println!("FAIL R7 n=18 [5, 5, 5, 5, 5] dm=1784 ab=2500714496 mk=137216 (nodes={})", nd); } else { println!("PASS R7 n=18 [5, 5, 5, 5, 5] dm=1784 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(8956, 1000, [5, 5, 5, 5, 5], 1851, 0, 32, 32, 2393397248, 132608);
    if !ok { println!("FAIL R7 n=18 [5, 5, 5, 5, 5] dm=1851 ab=2393397248 mk=132608 (nodes={})", nd); } else { println!("PASS R7 n=18 [5, 5, 5, 5, 5] dm=1851 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [3, 3, 5, 5, 7], 1346, 4, 16, 32, 2588994048, 132608);
    if !ok { println!("FAIL R7 n=19 [3, 3, 5, 5, 7] dm=1346 ab=2588994048 mk=132608 (nodes={})", nd); } else { println!("PASS R7 n=19 [3, 3, 5, 5, 7] dm=1346 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [3, 3, 5, 7, 7], 1641, 4, 8, 32, 2842972160, 143360);
    if !ok { println!("FAIL R7 n=19 [3, 3, 5, 7, 7] dm=1641 ab=2842972160 mk=143360 (nodes={})", nd); } else { println!("PASS R7 n=19 [3, 3, 5, 7, 7] dm=1641 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [3, 3, 5, 7, 7], 1526, 4, 8, 32, 2703108096, 137216);
    if !ok { println!("FAIL R7 n=19 [3, 3, 5, 7, 7] dm=1526 ab=2703108096 mk=137216 (nodes={})", nd); } else { println!("PASS R7 n=19 [3, 3, 5, 7, 7] dm=1526 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [3, 3, 5, 7, 7], 1346, 4, 8, 32, 2588994048, 132608);
    if !ok { println!("FAIL R7 n=19 [3, 3, 5, 7, 7] dm=1346 ab=2588994048 mk=132608 (nodes={})", nd); } else { println!("PASS R7 n=19 [3, 3, 5, 7, 7] dm=1346 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [3, 3, 7, 7, 7], 1939, 4, 4, 32, 4653613056, 229376);
    if !ok { println!("FAIL R7 n=19 [3, 3, 7, 7, 7] dm=1939 ab=4653613056 mk=229376 (nodes={})", nd); } else { println!("PASS R7 n=19 [3, 3, 7, 7, 7] dm=1939 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [3, 3, 7, 7, 7], 1641, 4, 4, 32, 3122700288, 155648);
    if !ok { println!("FAIL R7 n=19 [3, 3, 7, 7, 7] dm=1641 ab=3122700288 mk=155648 (nodes={})", nd); } else { println!("PASS R7 n=19 [3, 3, 7, 7, 7] dm=1641 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [3, 3, 7, 7, 7], 1526, 4, 4, 32, 2703108096, 137216);
    if !ok { println!("FAIL R7 n=19 [3, 3, 7, 7, 7] dm=1526 ab=2703108096 mk=137216 (nodes={})", nd); } else { println!("PASS R7 n=19 [3, 3, 7, 7, 7] dm=1526 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [3, 3, 7, 7, 7], 1346, 4, 4, 32, 2588994048, 132608);
    if !ok { println!("FAIL R7 n=19 [3, 3, 7, 7, 7] dm=1346 ab=2588994048 mk=132608 (nodes={})", nd); } else { println!("PASS R7 n=19 [3, 3, 7, 7, 7] dm=1346 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [3, 5, 5, 5, 5], 1641, 2, 32, 32, 3122700288, 155648);
    if !ok { println!("FAIL R7 n=19 [3, 5, 5, 5, 5] dm=1641 ab=3122700288 mk=155648 (nodes={})", nd); } else { println!("PASS R7 n=19 [3, 5, 5, 5, 5] dm=1641 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [3, 5, 5, 5, 5], 1526, 2, 32, 32, 2703108096, 137216);
    if !ok { println!("FAIL R7 n=19 [3, 5, 5, 5, 5] dm=1526 ab=2703108096 mk=137216 (nodes={})", nd); } else { println!("PASS R7 n=19 [3, 5, 5, 5, 5] dm=1526 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [3, 5, 5, 5, 5], 1346, 2, 32, 32, 2588994048, 132608);
    if !ok { println!("FAIL R7 n=19 [3, 5, 5, 5, 5] dm=1346 ab=2588994048 mk=132608 (nodes={})", nd); } else { println!("PASS R7 n=19 [3, 5, 5, 5, 5] dm=1346 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [5, 5, 5, 5, 5], 1939, 0, 32, 32, 4653613056, 229376);
    if !ok { println!("FAIL R7 n=19 [5, 5, 5, 5, 5] dm=1939 ab=4653613056 mk=229376 (nodes={})", nd); } else { println!("PASS R7 n=19 [5, 5, 5, 5, 5] dm=1939 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [5, 5, 5, 5, 5], 1641, 0, 32, 32, 3122700288, 155648);
    if !ok { println!("FAIL R7 n=19 [5, 5, 5, 5, 5] dm=1641 ab=3122700288 mk=155648 (nodes={})", nd); } else { println!("PASS R7 n=19 [5, 5, 5, 5, 5] dm=1641 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [5, 5, 5, 5, 5], 1526, 0, 32, 32, 2703108096, 137216);
    if !ok { println!("FAIL R7 n=19 [5, 5, 5, 5, 5] dm=1526 ab=2703108096 mk=137216 (nodes={})", nd); } else { println!("PASS R7 n=19 [5, 5, 5, 5, 5] dm=1526 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(10431, 1000, [5, 5, 5, 5, 5], 1346, 0, 32, 32, 2588994048, 132608);
    if !ok { println!("FAIL R7 n=19 [5, 5, 5, 5, 5] dm=1346 ab=2588994048 mk=132608 (nodes={})", nd); } else { println!("PASS R7 n=19 [5, 5, 5, 5, 5] dm=1346 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [3, 3, 5, 5, 7], 1245, 4, 16, 32, 2798116864, 132608);
    if !ok { println!("FAIL R7 n=20 [3, 3, 5, 5, 7] dm=1245 ab=2798116864 mk=132608 (nodes={})", nd); } else { println!("PASS R7 n=20 [3, 3, 5, 5, 7] dm=1245 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [3, 3, 5, 5, 7], 1232, 4, 16, 32, 2765467648, 131456);
    if !ok { println!("FAIL R7 n=20 [3, 3, 5, 5, 7] dm=1232 ab=2765467648 mk=131456 (nodes={})", nd); } else { println!("PASS R7 n=20 [3, 3, 5, 5, 7] dm=1232 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [3, 3, 5, 7, 7], 1787, 4, 8, 32, 3618111488, 167936);
    if !ok { println!("FAIL R7 n=20 [3, 3, 5, 7, 7] dm=1787 ab=3618111488 mk=167936 (nodes={})", nd); } else { println!("PASS R7 n=20 [3, 3, 5, 7, 7] dm=1787 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [3, 3, 5, 7, 7], 1512, 4, 8, 32, 3368157184, 155648);
    if !ok { println!("FAIL R7 n=20 [3, 3, 5, 7, 7] dm=1512 ab=3368157184 mk=155648 (nodes={})", nd); } else { println!("PASS R7 n=20 [3, 3, 5, 7, 7] dm=1512 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [3, 3, 5, 7, 7], 1411, 4, 8, 32, 2919497728, 137216);
    if !ok { println!("FAIL R7 n=20 [3, 3, 5, 7, 7] dm=1411 ab=2919497728 mk=137216 (nodes={})", nd); } else { println!("PASS R7 n=20 [3, 3, 5, 7, 7] dm=1411 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [3, 3, 5, 7, 7], 1245, 4, 8, 32, 2798116864, 132608);
    if !ok { println!("FAIL R7 n=20 [3, 3, 5, 7, 7] dm=1245 ab=2798116864 mk=132608 (nodes={})", nd); } else { println!("PASS R7 n=20 [3, 3, 5, 7, 7] dm=1245 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [3, 3, 5, 7, 7], 1232, 4, 8, 32, 2765467648, 131456);
    if !ok { println!("FAIL R7 n=20 [3, 3, 5, 7, 7] dm=1232 ab=2765467648 mk=131456 (nodes={})", nd); } else { println!("PASS R7 n=20 [3, 3, 5, 7, 7] dm=1232 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [3, 3, 7, 7, 7], 1787, 4, 4, 32, 5015339008, 229376);
    if !ok { println!("FAIL R7 n=20 [3, 3, 7, 7, 7] dm=1787 ab=5015339008 mk=229376 (nodes={})", nd); } else { println!("PASS R7 n=20 [3, 3, 7, 7, 7] dm=1787 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [3, 5, 5, 5, 5], 1787, 2, 32, 32, 3618111488, 167936);
    if !ok { println!("FAIL R7 n=20 [3, 5, 5, 5, 5] dm=1787 ab=3618111488 mk=167936 (nodes={})", nd); } else { println!("PASS R7 n=20 [3, 5, 5, 5, 5] dm=1787 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [3, 5, 5, 5, 5], 1512, 2, 32, 32, 3368157184, 155648);
    if !ok { println!("FAIL R7 n=20 [3, 5, 5, 5, 5] dm=1512 ab=3368157184 mk=155648 (nodes={})", nd); } else { println!("PASS R7 n=20 [3, 5, 5, 5, 5] dm=1512 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [3, 5, 5, 5, 5], 1411, 2, 32, 32, 2919497728, 137216);
    if !ok { println!("FAIL R7 n=20 [3, 5, 5, 5, 5] dm=1411 ab=2919497728 mk=137216 (nodes={})", nd); } else { println!("PASS R7 n=20 [3, 5, 5, 5, 5] dm=1411 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [3, 5, 5, 5, 5], 1245, 2, 32, 32, 2798116864, 132608);
    if !ok { println!("FAIL R7 n=20 [3, 5, 5, 5, 5] dm=1245 ab=2798116864 mk=132608 (nodes={})", nd); } else { println!("PASS R7 n=20 [3, 5, 5, 5, 5] dm=1245 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [3, 5, 5, 5, 5], 1232, 2, 32, 32, 2765467648, 131456);
    if !ok { println!("FAIL R7 n=20 [3, 5, 5, 5, 5] dm=1232 ab=2765467648 mk=131456 (nodes={})", nd); } else { println!("PASS R7 n=20 [3, 5, 5, 5, 5] dm=1232 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [5, 5, 5, 5, 5], 1787, 0, 32, 32, 5015339008, 229376);
    if !ok { println!("FAIL R7 n=20 [5, 5, 5, 5, 5] dm=1787 ab=5015339008 mk=229376 (nodes={})", nd); } else { println!("PASS R7 n=20 [5, 5, 5, 5, 5] dm=1787 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [5, 5, 5, 5, 5], 1512, 0, 32, 32, 3368157184, 155648);
    if !ok { println!("FAIL R7 n=20 [5, 5, 5, 5, 5] dm=1512 ab=3368157184 mk=155648 (nodes={})", nd); } else { println!("PASS R7 n=20 [5, 5, 5, 5, 5] dm=1512 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [5, 5, 5, 5, 5], 1411, 0, 32, 32, 2919497728, 137216);
    if !ok { println!("FAIL R7 n=20 [5, 5, 5, 5, 5] dm=1411 ab=2919497728 mk=137216 (nodes={})", nd); } else { println!("PASS R7 n=20 [5, 5, 5, 5, 5] dm=1411 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [5, 5, 5, 5, 5], 1245, 0, 32, 32, 2798116864, 132608);
    if !ok { println!("FAIL R7 n=20 [5, 5, 5, 5, 5] dm=1245 ab=2798116864 mk=132608 (nodes={})", nd); } else { println!("PASS R7 n=20 [5, 5, 5, 5, 5] dm=1245 (nodes={})", nd); }
    let (ok, nd) = exact_gram5(12008, 1000, [5, 5, 5, 5, 5], 1232, 0, 32, 32, 2765467648, 131456);
    if !ok { println!("FAIL R7 n=20 [5, 5, 5, 5, 5] dm=1232 ab=2765467648 mk=131456 (nodes={})", nd); } else { println!("PASS R7 n=20 [5, 5, 5, 5, 5] dm=1232 (nodes={})", nd); }
}
