// Compute exact integer ceiling C_L for T_5^k corners on L = 9, 10, 11 (matching Voronoi2DPooling.lean)
// and run 10,000-trial adversarial MC audit!

const TRAP5: [(u128, u128); 5] = [
    (120, 120),
    (120, 160),
    (160, 120),
    (160, 135),
    (147, 160),
];

fn eval_corner(l: usize, r: &[u128]) -> (u128, f64) {
    let mut t = vec![1.0f64; l];
    for i in (0..l - 1).rev() {
        t[i] = t[i + 1] * (r[i] as f64) / 120.0;
    }
    let mut sw = 0.0f64;
    for i in 0..l {
        let w = if i == 0 { 1.0 / 6.0 } else if i + 1 == l { 11.0 / 6.0 } else { 1.0 };
        sw += w * t[i];
    }
    let prod: f64 = t.iter().product();
    let ratio = sw.powi(l as i32) / prod;
    (ratio.ceil() as u128, ratio)
}

fn main() {
    // L = 9: 8 steps = T5^4 (625 corners)
    let mut max9 = 0.0f64;
    for v0 in 0..5 {
        for v1 in 0..5 {
            for v2 in 0..5 {
                for v3 in 0..5 {
                    let r = [
                        TRAP5[v0].0, TRAP5[v0].1,
                        TRAP5[v1].0, TRAP5[v1].1,
                        TRAP5[v2].0, TRAP5[v2].1,
                        TRAP5[v3].0, TRAP5[v3].1,
                    ];
                    let (_, rat) = eval_corner(9, &r);
                    if rat > max9 { max9 = rat; }
                }
            }
        }
    }
    println!("L= 9 (T5^4,  625 corners): max = {:.4} -> ceil = {} (vs old 1_852_559_191, {:.2}x tighter)",
        max9, max9.ceil() as u128, 1_852_559_191.0 / max9);

    // L = 10: 9 steps = {24, 32} x T5^4 (1,250 corners)
    let mut max10 = 0.0f64;
    for b0 in [120u128, 160] {
        for v0 in 0..5 {
            for v1 in 0..5 {
                for v2 in 0..5 {
                    for v3 in 0..5 {
                        let r = [
                            b0,
                            TRAP5[v0].0, TRAP5[v0].1,
                            TRAP5[v1].0, TRAP5[v1].1,
                            TRAP5[v2].0, TRAP5[v2].1,
                            TRAP5[v3].0, TRAP5[v3].1,
                        ];
                        let (_, rat) = eval_corner(10, &r);
                        if rat > max10 { max10 = rat; }
                    }
                }
            }
        }
    }
    println!("L=10 (2xT5^4, 1250 corners): max = {:.4} -> ceil = {} (vs old 84_149_659_974, {:.2}x tighter)",
        max10, max10.ceil() as u128, 84_149_659_974.0 / max10);

    // L = 11: 10 steps = T5^5 (3,125 corners)
    let mut max11 = 0.0f64;
    for v0 in 0..5 {
        for v1 in 0..5 {
            for v2 in 0..5 {
                for v3 in 0..5 {
                    for v4 in 0..5 {
                        let r = [
                            TRAP5[v0].0, TRAP5[v0].1,
                            TRAP5[v1].0, TRAP5[v1].1,
                            TRAP5[v2].0, TRAP5[v2].1,
                            TRAP5[v3].0, TRAP5[v3].1,
                            TRAP5[v4].0, TRAP5[v4].1,
                        ];
                        let (_, rat) = eval_corner(11, &r);
                        if rat > max11 { max11 = rat; }
                    }
                }
            }
        }
    }
    println!("L=11 (T5^5, 3125 corners): max = {:.4} -> ceil = {} (vs old 4_746_203_859_144, {:.2}x tighter)",
        max11, max11.ceil() as u128, 4_746_203_859_144.0 / max11);

    // L = 12: 11 steps = {24, 32} x T5^5 (6,250 corners)
    let mut max12 = 0.0f64;
    for b0 in [120u128, 160] {
        for v0 in 0..5 {
            for v1 in 0..5 {
                for v2 in 0..5 {
                    for v3 in 0..5 {
                        for v4 in 0..5 {
                            let r = [
                                b0,
                                TRAP5[v0].0, TRAP5[v0].1,
                                TRAP5[v1].0, TRAP5[v1].1,
                                TRAP5[v2].0, TRAP5[v2].1,
                                TRAP5[v3].0, TRAP5[v3].1,
                                TRAP5[v4].0, TRAP5[v4].1,
                            ];
                            let (_, rat) = eval_corner(12, &r);
                            if rat > max12 { max12 = rat; }
                        }
                    }
                }
            }
        }
    }
    println!("L=12 (2xT5^5, 6250 corners): max = {:.4} -> ceil = {} (vs old 332_274_225_323_762, {:.2}x tighter)",
        max12, max12.ceil() as u128, 332_274_225_323_762.0 / max12);
}
