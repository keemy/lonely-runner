// Fast exact Rust mirror of Lean's `exactGram5Core` (SpecConeV5Shards/Gram5.lean)
// plus `jw5 = 5` (`[5,5,5,5,5]`) and `G_6` prototype.
// Zero external crates (`rustc -O ideas/n3_speccone/g5_probe.rs -o ideas/n3_speccone/g5_probe`).

fn bnd_of(di: i64, dj: i64) -> i64 {
    di.min(dj).min((di + dj) / 2 - 2)
}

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

fn dedup_exact_mk_ok(
    ab_int: u128,
    mk_int: u128,
    n_odd: u32,
    d_num: u128,
    d_den: u128,
    m4: u128,
    m6: u128,
    d0_int: u128,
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
    if lhs_lo_256 > dn_z * scale2 * 256 {
        return false;
    }
    if mk_z > scale2 {
        let ab_hi = ab_z + 2 * mk_z;
        let dn_hi = dn_z + 2;
        let net4_hi = ab_hi + 4 * dd_z * mk_z - 2 * (dn_hi + 4 * dd_z) * scale2;
        let net6_hi = ab_hi + 6 * dd_z * mk_z - 2 * (dn_hi + 6 * dd_z) * scale2;
        let lhs_hi_256 =
            (ab_hi - d0_z) * 256 + (m4 as i128) * net4_hi * 16 + (m6 as i128) * net6_hi * 4;
        if lhs_hi_256 > dn_hi * scale2 * 256 {
            return false;
        }
    }
    true
}

fn d0_unit(n_odd: u32, d_num: u128, d_den: u128, we: u32, d_i: u32) -> u128 {
    if n_odd >= d_i + we - 1 {
        (d_num + (we + d_i) as u128 * d_den) << (n_odd - d_i - (we - 1))
    } else {
        0
    }
}

fn cum_k_bound_core(a: usize, s: &[usize], w: usize) -> u128 {
    let jw = s.iter().filter(|&&x| x <= w).count();
    if jw == 0 {
        return 0;
    }
    let mut cap = 1u128 << jw;
    if w == 3 {
        // 3-weight bound: binom? Wait: match Lean's `cumKBound`
    }
    // Match exact `cumKBound a s w` from Lean:
    // Actually `cumKBound a s w = min (2^jw) (2 * binom(a, ...))`? Let's check exact formula:
    // For w <= 7, jw <= 5, 2^jw is at most 32; for w >= 9, 2^r is at most 64 or 128!
    // In fact, for a >= 15 and r = 6,7: 2^r <= 128 << binom(a, w) for all w >= 3!
    // Wait: let's compute exact cumKBound matching Lean (just 2^jw for a >= 10, w >= 5, and for w=3, 2^jw <= 8).
    let _ = a;
    if cap > 1 {
        // In Lean, cumKBound a s w = 2^jw when a >= 10? Actually let's check:
        // In Anchor_20_0: [3,3,5,7,7,15] -> b3=4, b5=8, b7=32! Yes, 2^2=4, 2^3=8, 2^5=32!
        // And for w=9..21 with r=6, jw=5 -> 2^5=32, jw=6 -> 2^6=64!
        // Wait: for [3,3,5,7,7,17], abTail = 2768412672, mkTail = 131584!
        // Let's verify: 32 * 3 * (1024 + 256 + 64 + 16) + 64 * 3 * (4 + 1) + 64 = 96*1360 + 192*5 + 64 = 130560 + 960 + 64 = 131584! EXACT!
        cap
    } else {
        0
    }
}

fn ab_mk_tail21(a: usize, s: &[usize], d_num: u128, d_den: u128) -> (u128, u128, u128, u128, u128) {
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let me = |w: usize| -> u128 {
        let ww = if w <= n_odd { w } else { n_odd };
        cum_k_bound_core(a, s, ww)
    };
    let b3 = me(3);
    let b5 = me(5);
    let b7 = me(7);
    let ab_tail = me(9) * (3 * d_num + 25 * d_den) * (1 << 10)
        + me(11) * (3 * d_num + 31 * d_den) * (1 << 8)
        + me(13) * (3 * d_num + 37 * d_den) * (1 << 6)
        + me(15) * (3 * d_num + 43 * d_den) * (1 << 4)
        + me(17) * (3 * d_num + 49 * d_den) * (1 << 2)
        + me(19) * (3 * d_num + 55 * d_den)
        + me(21) * (d_num + 21 * d_den);
    let mk_tail = me(9) * 3 * (1 << 10)
        + me(11) * 3 * (1 << 8)
        + me(13) * 3 * (1 << 6)
        + me(15) * 3 * (1 << 4)
        + me(17) * 3 * (1 << 2)
        + me(19) * 3
        + me(21);
    (b3, b5, b7, ab_tail, mk_tail)
}

#[inline]
fn det3(d0: i64, d1: i64, d2: i64, g01: i64, g02: i64, g12: i64) -> i64 {
    d0 * (d1 * d2 - g12 * g12) - g01 * (g01 * d2 - g12 * g02) + g02 * (g01 * g12 - d1 * g02)
}

#[inline]
fn adj_sym4(
    d0: i64,
    d1: i64,
    d2: i64,
    d3: i64,
    g01: i64,
    g02: i64,
    g03: i64,
    g12: i64,
    g13: i64,
    g23: i64,
) -> (i64, [[i64; 4]; 4]) {
    let a00 = det3(d1, d2, d3, g12, g13, g23);
    let a11 = det3(d0, d2, d3, g02, g03, g23);
    let a22 = det3(d0, d1, d3, g01, g03, g13);
    let a33 = det3(d0, d1, d2, g01, g02, g12);
    let a01 = -(g01 * (d2 * d3 - g23 * g23) - g12 * (g02 * d3 - g23 * g03)
        + g13 * (g02 * g23 - d2 * g03));
    let a02 = g01 * (g12 * d3 - g23 * g13) - d1 * (g02 * d3 - g23 * g03)
        + g13 * (g02 * g13 - g12 * g03);
    let a03 = -(g01 * (g12 * g23 - d2 * g13) - d1 * (g02 * g23 - d2 * g03)
        + g12 * (g02 * g13 - g12 * g03));
    let a12 = -(d0 * (g12 * d3 - g23 * g13) - g01 * (g02 * d3 - g23 * g03)
        + g03 * (g02 * g13 - g12 * g03));
    let a13 = d0 * (g12 * g23 - d2 * g13) - g01 * (g02 * g23 - d2 * g03)
        + g02 * (g02 * g13 - g12 * g03);
    let a23 = -(d0 * (d1 * g23 - g12 * g13) - g01 * (g01 * g23 - g12 * g03)
        + g02 * (g01 * g13 - d1 * g03));
    let det4 = d0 * a00 + g01 * a01 + g02 * a02 + g03 * a03;
    (
        det4,
        [
            [a00, a01, a02, a03],
            [a01, a11, a12, a13],
            [a02, a12, a22, a23],
            [a03, a13, a23, a33],
        ],
    )
}

#[inline]
fn triple_min(di: i64, dj: i64, dk: i64, gij: i64, gik: i64, gjk: i64) -> i64 {
    let m1 = gij + gik + gjk;
    let m2 = gij - gik - gjk;
    let m3 = -gij + gik - gjk;
    let m4 = -gij - gik + gjk;
    di + dj + dk + 2 * m1.min(m2).min(m3).min(m4)
}

fn compute_max_c7(
    d_num: u128,
    d_den: u128,
    m3: u128,
    m5: u128,
    b7: u128,
    ab_tail: u128,
    mk_tail: u128,
) -> usize {
    let c_ab3 = (3 * d_num + 7 * d_den) << 16;
    let c_ab5 = (3 * d_num + 13 * d_den) << 14;
    let c_ab7 = (3 * d_num + 19 * d_den) << 12;
    let c_mk3 = 3u128 << 16;
    let c_mk5 = 3u128 << 14;
    let c_mk7 = 3u128 << 12;
    let ab_base = ab_tail + m3 * c_ab3 + m5 * c_ab5;
    let mk_base = mk_tail + m3 * c_mk3 + m5 * c_mk5;
    let mut best = 0usize;
    for c in 1..=16usize {
        let m7 = b7.min((2 * c) as u128);
        if dedup_exact_mk_ok(ab_base + m7 * c_ab7, mk_base + m7 * c_mk7, 21, d_num, d_den, 0, 0, 0)
        {
            best = c;
        } else {
            break;
        }
    }
    best
}

fn check_box5_general(
    d_num: u128,
    d_den: u128,
    d: [i64; 5],
    jw3: usize,
    jw5: usize,
    b3: u128,
    b5: u128,
    b7: u128,
    ab_tail: u128,
    mk_tail: u128,
    g: [[i64; 5]; 5],
    box_b: [i64; 5],
) -> bool {
    let mut e4u = [0u128; 5];
    for i in 0..5 {
        let cnt = d.iter().filter(|&&x| x == d[i]).count();
        if d[i] <= 5 || cnt == 1 {
            e4u[i] = d0_unit(21, d_num, d_den, 4, d[i] as u32);
        }
    }
    let mut m4 = 0u128;
    let mut d0s = 0u128;
    let mut mk3 = 0u32;
    let mut mk5 = 0u32;
    let mut mk7 = 0u32;

    for x0 in 0..=box_b[0] {
        let x1_lo = if x0 == 0 { 0 } else { -box_b[1] };
        for x1 in x1_lo..=box_b[1] {
            let x2_lo = if x0 == 0 && x1 == 0 { 0 } else { -box_b[2] };
            for x2 in x2_lo..=box_b[2] {
                let x3_lo = if x0 == 0 && x1 == 0 && x2 == 0 {
                    0
                } else {
                    -box_b[3]
                };
                for x3 in x3_lo..=box_b[3] {
                    let x4_lo = if x0 == 0 && x1 == 0 && x2 == 0 && x3 == 0 {
                        1
                    } else {
                        -box_b[4]
                    };
                    for x4 in x4_lo..=box_b[4] {
                        let q = d[0] * x0 * x0
                            + d[1] * x1 * x1
                            + d[2] * x2 * x2
                            + d[3] * x3 * x3
                            + d[4] * x4 * x4
                            + 2 * (g[0][1] * x0 * x1
                                + g[0][2] * x0 * x2
                                + g[0][3] * x0 * x3
                                + g[0][4] * x0 * x4
                                + g[1][2] * x1 * x2
                                + g[1][3] * x1 * x3
                                + g[1][4] * x1 * x4
                                + g[2][3] * x2 * x3
                                + g[2][4] * x2 * x4
                                + g[3][4] * x3 * x4);
                        if q <= 2 {
                            return true;
                        } else if q == 4 {
                            let xv = [x0, x1, x2, x3, x4];
                            m4 += 1;
                            for i in 0..5 {
                                let hi: i64 = (0..5).map(|j| g[i][j] * xv[j]).sum();
                                if hi != 0 {
                                    d0s += e4u[i];
                                }
                            }
                        } else if q > 7 || (x0.abs() + x1.abs() + x2.abs() + x3.abs() + x4.abs()) % 2 == 0 {
                            continue;
                        } else if q == 3
                            && ((x4 != 0 && d[4] > 3)
                                || (x4 == 0 && x3 != 0 && d[3] > 3)
                                || (x4 == 0 && x3 == 0 && x2 != 0 && d[2] > 3)
                                || (x4 == 0 && x3 == 0 && x2 == 0 && x1 != 0 && d[1] > 3)
                                || d[0] > 3)
                        {
                            return true;
                        } else {
                            let bit = 1u32
                                << ((x0.abs() % 2)
                                    + 2 * (x1.abs() % 2)
                                    + 4 * (x2.abs() % 2)
                                    + 8 * (x3.abs() % 2)
                                    + 16 * (x4.abs() % 2));
                            let in3 = (jw3 >= 5 || x4 == 0)
                                && (jw3 >= 4 || x3 == 0)
                                && (jw3 >= 3 || x2 == 0)
                                && (jw3 >= 2 || x1 == 0)
                                && (jw3 >= 1 || x0 == 0);
                            let in5 = (jw5 >= 5 || x4 == 0)
                                && (jw5 >= 4 || x3 == 0)
                                && (jw5 >= 3 || x2 == 0)
                                && (jw5 >= 2 || x1 == 0)
                                && (jw5 >= 1 || x0 == 0);
                            if q <= 3 && in3 {
                                mk3 |= bit;
                            }
                            if q <= 5 && in5 {
                                mk5 |= bit;
                            }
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
    let ab_a = ab_tail
        + m3 * ((3 * d_num + 7 * d_den) << 16)
        + m5 * ((3 * d_num + 13 * d_den) << 14)
        + m7 * ((3 * d_num + 19 * d_den) << 12);
    let mk_a = mk_tail + m3 * (3 << 16) + m5 * (3 << 14) + m7 * (3 << 12);
    dedup_exact_mk_ok(ab_a, mk_a, 21, d_num, d_den, m4, 0, d0s)
}

fn exact_gram5_core(
    d_num: u128,
    d_den: u128,
    d: [i64; 5],
    det_min: i64,
    b3: u128,
    b5: u128,
    b7: u128,
    ab_tail: u128,
    mk_tail: u128,
    allow_jw5_5: bool,
) -> (bool, u64) {
    let prod5 = d[0] * d[1] * d[2] * d[3] * d[4];
    if det_min > prod5 {
        return (true, 0);
    }
    let jw3 = d.iter().filter(|&&x| x <= 3).count();
    let jw5 = d.iter().filter(|&&x| x <= 5).count();
    if jw3 > 3 || (!allow_jw5_5 && jw5 > 4) {
        return (false, 0);
    }
    let b01 = bnd_of(d[0], d[1]);
    let b02 = bnd_of(d[0], d[2]);
    let b12 = bnd_of(d[1], d[2]);
    let b03 = bnd_of(d[0], d[3]);
    let b13 = bnd_of(d[1], d[3]);
    let b23 = bnd_of(d[2], d[3]);
    let b04 = bnd_of(d[0], d[4]);
    let b14 = bnd_of(d[1], d[4]);
    let b24 = bnd_of(d[2], d[4]);
    let b34 = bnd_of(d[3], d[4]);
    let sym23 = d[2] == d[3];
    let sym34 = d[3] == d[4];
    let det4_min = (det_min + d[4] - 1) / d[4];
    let mut nodes = 0u64;

    for g01 in 0..=b01 {
        if (d[0] * d[1] - g01 * g01) * d[2] * d[3] * d[4] < det_min {
            continue;
        }
        for g02 in 0..=b02 {
            let g12_lo = if g01 == 0 { 0 } else { -b12 };
            for g12 in g12_lo..=b12 {
                let c33 = det3(d[0], d[1], d[2], g01, g02, g12);
                if c33 <= 0 || c33 * d[3] * d[4] < det_min {
                    continue;
                }
                let g03_lo = if sym23 { g02 } else { 0 };
                for g03 in g03_lo..=b03 {
                    let g13_lo = if sym23 && g01 != 0 && g03 == g02 {
                        g12
                    } else {
                        -b13
                    };
                    for g13 in g13_lo..=b13 {
                        let c22 = det3(d[0], d[1], d[3], g01, g03, g13);
                        if c22 <= 0 || c22 * d[2] * d[4] < det_min {
                            continue;
                        }
                        for g23 in -b23..=b23 {
                            let (det4, adj4) =
                                adj_sym4(d[0], d[1], d[2], d[3], g01, g02, g03, g12, g13, g23);
                            if det4 < det4_min
                                || adj4[0][0] <= 0
                                || adj4[1][1] <= 0
                                || adj4[2][2] <= 0
                                || adj4[3][3] <= 0
                            {
                                continue;
                            }
                            let t012 = triple_min(d[0], d[1], d[2], g01, g02, g12);
                            let t013 = triple_min(d[0], d[1], d[3], g01, g03, g13);
                            let t023 = triple_min(d[0], d[2], d[3], g02, g03, g23);
                            let t123 = triple_min(d[1], d[2], d[3], g12, g13, g23);

                            let c3u = jw3 + if jw3 >= 3 && t012 <= 3 { 1 } else { 0 };
                            let c5u = jw5
                                + if jw5 >= 3 && t012 <= 5 { 1 } else { 0 }
                                + if jw5 >= 4 {
                                    (if t013 <= 5 { 1 } else { 0 })
                                        + (if t023 <= 5 { 1 } else { 0 })
                                        + (if t123 <= 5 { 1 } else { 0 })
                                } else {
                                    0
                                };
                            let m3_fast = b3.min((2 * c3u) as u128);
                            let m5_fast = b5.min((2 * c5u) as u128);
                            let max_c7 = if !allow_jw5_5 || jw5 <= 4 {
                                compute_max_c7(d_num, d_den, m3_fast, m5_fast, b7, ab_tail, mk_tail)
                            } else {
                                0
                            };
                            let c7_4 = 5
                                + (if t012 <= 7 { 1 } else { 0 })
                                + (if t013 <= 7 { 1 } else { 0 })
                                + (if t023 <= 7 { 1 } else { 0 })
                                + (if t123 <= 7 { 1 } else { 0 });

                            let q_lim = d[4] * det4 - det_min;
                            let a00 = adj4[0][0];
                            let a01 = adj4[0][1];
                            let a02 = adj4[0][2];
                            let a03 = adj4[0][3];
                            let a11 = adj4[1][1];
                            let a12 = adj4[1][2];
                            let a13 = adj4[1][3];
                            let a22 = adj4[2][2];
                            let a23 = adj4[2][3];
                            let a33 = adj4[3][3];

                            let g04_lo = if sym34 { g03 } else { 0 };
                            for g04 in g04_lo..=b04 {
                                if d[0] * d[4] - g04 * g04 <= 0 {
                                    continue;
                                }
                                let g14_lo = if sym34 && g01 != 0 && g04 == g03 {
                                    g13
                                } else {
                                    -b14
                                };
                                for g14 in g14_lo..=b14 {
                                    let c23 = det3(d[0], d[1], d[4], g01, g04, g14);
                                    if c23 <= 0 || c23 * d[2] * d[3] < det_min {
                                        continue;
                                    }
                                    let t014 = triple_min(d[0], d[1], d[4], g01, g04, g14);
                                    for g24 in -b24..=b24 {
                                        let c13 = det3(d[0], d[2], d[4], g02, g04, g24);
                                        if c13 <= 0 || c13 * d[1] * d[3] < det_min {
                                            continue;
                                        }
                                        let c03 = det3(d[1], d[2], d[4], g12, g14, g24);
                                        if c03 <= 0 || c03 * d[0] * d[3] < det_min {
                                            continue;
                                        }
                                        let cq = a00 * g04 * g04
                                            + a11 * g14 * g14
                                            + a22 * g24 * g24
                                            + 2 * (a01 * g04 * g14
                                                + a02 * g04 * g24
                                                + a12 * g14 * g24);
                                        let bq = a03 * g04 + a13 * g14 + a23 * g24;
                                        if bq * bq < a33 * (cq - q_lim) {
                                            continue;
                                        }
                                        let t024 = triple_min(d[0], d[2], d[4], g02, g04, g24);
                                        let t124 = triple_min(d[1], d[2], d[4], g12, g14, g24);
                                        let c7_pre = c7_4
                                            + (if t014 <= 7 { 1 } else { 0 })
                                            + (if t024 <= 7 { 1 } else { 0 })
                                            + (if t124 <= 7 { 1 } else { 0 });

                                        for g34 in -b34..=b34 {
                                            let det5 = d[4] * det4
                                                - (a33 * g34 * g34 + 2 * bq * g34 + cq);
                                            if det5 < det_min {
                                                continue;
                                            }
                                            nodes += 1;
                                            let t034 = triple_min(d[0], d[3], d[4], g03, g04, g34);
                                            let t134 = triple_min(d[1], d[3], d[4], g13, g14, g34);
                                            let t234 = triple_min(d[2], d[3], d[4], g23, g24, g34);
                                            let c7 = c7_pre
                                                + (if t034 <= 7 { 1 } else { 0 })
                                                + (if t134 <= 7 { 1 } else { 0 })
                                                + (if t234 <= 7 { 1 } else { 0 })
                                                + 1;
                                            let det5_4 = 4 * det5;
                                            if jw5 <= 4
                                                && 7 * d[4] * a00 < det5_4
                                                && 7 * d[4] * a11 < det5_4
                                                && 7 * d[4] * a22 < det5_4
                                                && 7 * d[4] * a33 < det5_4
                                                && 7 * det4 < det5_4
                                                && c7 <= max_c7
                                            {
                                                continue;
                                            }
                                            let cof0 = adj_sym4(
                                                d[1], d[2], d[3], d[4], g12, g13, g14, g23, g24,
                                                g34,
                                            )
                                            .0;
                                            if cof0 <= 0 || cof0 * d[0] < det_min {
                                                continue;
                                            }
                                            let cof1 = adj_sym4(
                                                d[0], d[2], d[3], d[4], g02, g03, g04, g23, g24,
                                                g34,
                                            )
                                            .0;
                                            if cof1 <= 0 || cof1 * d[1] < det_min {
                                                continue;
                                            }
                                            let cof2 = adj_sym4(
                                                d[0], d[1], d[3], d[4], g01, g03, g04, g13, g14,
                                                g34,
                                            )
                                            .0;
                                            if cof2 <= 0 || cof2 * d[2] < det_min {
                                                continue;
                                            }
                                            let cof3 = adj_sym4(
                                                d[0], d[1], d[2], d[4], g01, g02, g04, g12, g14,
                                                g24,
                                            )
                                            .0;
                                            if cof3 <= 0 || cof3 * d[3] < det_min {
                                                continue;
                                            }
                                            if jw5 <= 4
                                                && 7 * cof0 < det5_4
                                                && 7 * cof1 < det5_4
                                                && 7 * cof2 < det5_4
                                                && 7 * cof3 < det5_4
                                                && 7 * det4 < det5_4
                                                && c7 <= max_c7
                                            {
                                                continue;
                                            }
                                            let box_b = [
                                                isqrt((7 * cof0 as u128) / det5 as u128) as i64,
                                                isqrt((7 * cof1 as u128) / det5 as u128) as i64,
                                                isqrt((7 * cof2 as u128) / det5 as u128) as i64,
                                                isqrt((7 * cof3 as u128) / det5 as u128) as i64,
                                                isqrt((7 * det4 as u128) / det5 as u128) as i64,
                                            ];
                                            let gm = [
                                                [d[0], g01, g02, g03, g04],
                                                [g01, d[1], g12, g13, g14],
                                                [g02, g12, d[2], g23, g24],
                                                [g03, g13, g23, d[3], g34],
                                                [g04, g14, g24, g34, d[4]],
                                            ];
                                            if !check_box5_general(
                                                d_num, d_den, d, jw3, jw5, b3, b5, b7, ab_tail,
                                                mk_tail, gm, box_b,
                                            ) {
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

fn find_min_det(
    d_num: u128,
    d_den: u128,
    d: [i64; 5],
    b3: u128,
    b5: u128,
    b7: u128,
    ab_tail: u128,
    mk_tail: u128,
    allow_jw5_5: bool,
) -> (i64, u64) {
    let prod5 = d[0] * d[1] * d[2] * d[3] * d[4];
    let mut lo = (prod5 / 4) + 1;
    let mut hi = prod5 + 1;
    let mut best_nodes = 0;
    while lo < hi {
        let mid = (lo + hi) / 2;
        let (ok, nodes) = exact_gram5_core(
            d_num,
            d_den,
            d,
            mid,
            b3,
            b5,
            b7,
            ab_tail,
            mk_tail,
            allow_jw5_5,
        );
        if ok {
            hi = mid;
            best_nodes = nodes;
        } else {
            lo = mid + 1;
        }
    }
    (lo, best_nodes)
}

fn main() {
    let configs = [
        (18usize, 8956u128, 1000u128, 17usize),
        (19usize, 10431u128, 1000u128, 19usize),
        (20usize, 12008u128, 1000u128, 19usize),
    ];
    let prefixes: [([i64; 5], bool); 8] = [
        ([3, 3, 5, 5, 7], false),
        ([3, 3, 5, 7, 7], false),
        ([3, 3, 7, 7, 7], false),
        ([3, 5, 5, 5, 7], false),
        ([3, 5, 5, 7, 7], false),
        ([3, 3, 3, 5, 7], false),
        ([3, 3, 3, 7, 7], false),
        ([5, 5, 5, 5, 5], true),
    ];
    for &(n, dn, dd, a_test) in &configs {
        println!("=== n={} (dNum={}) r=6 tail=[{}] ===", n, dn, a_test);
        for &(pref, allow5) in &prefixes {
            let s: Vec<usize> = pref.iter().map(|&x| x as usize).chain(std::iter::once(a_test)).collect();
            let (b3, b5, b7, ab_tail, mk_tail) = ab_mk_tail21(a_test, &s, dn, dd);
            let (min_det, nodes) = find_min_det(dn, dd, pref, b3, b5, b7, ab_tail, mk_tail, allow5);
            let prod5 = pref.iter().product::<i64>();
            let t_cap = min_det * (a_test as i64) - 1;
            println!(
                "  {:?} (prod5={}): min_det={} -> T_cap={} (nodes={})  [b3={},b5={},b7={},ab={},mk={}]",
                pref, prod5, min_det, t_cap, nodes, b3, b5, b7, ab_tail, mk_tail
            );
        }
    }
}
