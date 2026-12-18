// Test exact 3D covering radius 4 R^2 of 3D HKZ-3 reduced lattices vs 2D Voronoi (phi_2)
// A 3D HKZ-reduced basis has:
//   b0 = (s0, 0, 0)                      (s0 = sqrt(t0))
//   b1 = (mu10*s0, s1, 0)                (s1 = sqrt(t1), |mu10| <= 1/2, t0 <= t1 + mu10^2 * t0)
//   b2 = (mu20*s0, mu21*s1, s2)          (s2 = sqrt(t2), |mu21| <= 1/2, |mu20| <= 1/2, t1 <= t2 + mu21^2 * t1)
// and t0 <= ||b2 - k1*b1 - k0*b0||^2 for all k0, k1 in Z.
// We estimate 4 R^2 = 4 * max_{x in [0,1)^3} min_{k in Z^3} ||B (x - k)||^2 on a fine 3D grid.

fn phi2_ext(t0: f64, t1: f64) -> f64 {
    if t1 <= t0 {
        2.0 * t0 / (1.0 + (1.0 - t1 / t0).max(0.0).sqrt())
    } else {
        t0 + t1
    }
}

fn covering_4r2_3d(t0: f64, t1: f64, t2: f64, mu10: f64, mu21: f64, mu20: f64, grid: usize) -> f64 {
    let s0 = t0.sqrt();
    let s1 = t1.sqrt();
    let s2 = t2.sqrt();
    let b0 = [s0, 0.0, 0.0];
    let b1 = [mu10 * s0, s1, 0.0];
    let b2 = [mu20 * s0, mu21 * s1, s2];
    let mut max_d2 = 0.0f64;
    let inv = 1.0 / (grid as f64);
    for ix in 0..grid {
        let x0 = (ix as f64) * inv;
        for iy in 0..grid {
            let x1 = (iy as f64) * inv;
            for iz in 0..grid {
                let x2 = (iz as f64) * inv;
                let tx = x0 * b0[0] + x1 * b1[0] + x2 * b2[0];
                let ty = x0 * b0[1] + x1 * b1[1] + x2 * b2[1];
                let tz = x0 * b0[2] + x1 * b1[2] + x2 * b2[2];
                let mut best = 1e30f64;
                for k2 in -1..=2 {
                    let dz = tz - (k2 as f64) * b2[2];
                    let dz2 = dz * dz;
                    if dz2 >= best { continue; }
                    for k1 in -1..=2 {
                        let dy = ty - (k2 as f64) * b2[1] - (k1 as f64) * b1[1];
                        let dyz2 = dz2 + dy * dy;
                        if dyz2 >= best { continue; }
                        let rem_x = tx - (k2 as f64) * b2[0] - (k1 as f64) * b1[0];
                        let k0 = (rem_x / b0[0]).round();
                        let dx = rem_x - k0 * b0[0];
                        let d2 = dyz2 + dx * dx;
                        if d2 < best { best = d2; }
                    }
                }
                if best > max_d2 { max_d2 = best; }
            }
        }
    }
    4.0 * max_d2
}

fn is_hkz3(t0: f64, t1: f64, t2: f64, mu10: f64, mu21: f64, mu20: f64) -> bool {
    if mu10.abs() > 0.500001 || mu21.abs() > 0.500001 || mu20.abs() > 0.500001 { return false; }
    if t1 + mu10 * mu10 * t0 < t0 - 1e-9 { return false; }
    if t2 + mu21 * mu21 * t1 < t1 - 1e-9 { return false; }
    // Check shortest vector >= t0 for k2 = 1, 2
    for k2 in 1..=2 {
        for k1 in -2..=2 {
            let y = (k2 as f64) * mu21 - (k1 as f64);
            let x_raw = (k2 as f64) * mu20 - (k1 as f64) * mu10;
            let k0 = x_raw.round();
            let x = x_raw - k0;
            let n2 = x * x * t0 + y * y * t1 + ((k2 * k2) as f64) * t2;
            if n2 < t0 - 1e-9 { return false; }
        }
    }
    true
}

fn main() {
    let triples = [
        ("A3 (FCC) extremal (1, 3/4, 2/3)", 1.0, 0.75, 2.0/3.0),
        ("HKZ-3 geom (1, 2^-1/3, 2^-2/3)", 1.0, 2.0f64.powf(-1.0/3.0), 2.0f64.powf(-2.0/3.0)),
        ("A3* (BCC) (1, 8/9, 3/4)", 1.0, 8.0/9.0, 0.75),
        ("Mild decay (1, 0.85, 0.7225)", 1.0, 0.85, 0.7225),
        ("Mild decay (1, 0.90, 0.81)", 1.0, 0.90, 0.81),
        ("Equal (1, 1, 1)", 1.0, 1.0, 1.0),
    ];
    println!("{:<32} | {:>8} {:>8} {:>8} {:>8}", "Triple", "S_3", "dpVor2D", "worst3D", "3D/2D");
    for &(name, t0, t1, t2) in &triples {
        let s3 = t0 + t1 + t2;
        let dp2 = (phi2_ext(t0, t1) + t2).min(t0 + phi2_ext(t1, t2));
        let mut worst3 = 0.0f64;
        // Sweep mu10, mu21, mu20 over valid HKZ-3 range
        let steps = 10;
        let lb10 = (1.0 - t1 / t0).max(0.0).sqrt();
        let lb21 = (1.0 - t2 / t1).max(0.0).sqrt();
        for i10 in 0..=steps {
            let mu10 = lb10 + (0.5 - lb10) * (i10 as f64) / (steps as f64);
            for i21 in 0..=steps {
                let mu21 = lb21 + (0.5 - lb21) * (i21 as f64) / (steps as f64);
                for sgn in [-1.0, 1.0] {
                    let mu21s = sgn * mu21;
                    for i20 in 0..=steps {
                        let mu20 = -0.5 + (i20 as f64) / (steps as f64);
                        if is_hkz3(t0, t1, t2, mu10, mu21s, mu20) {
                            let c = covering_4r2_3d(t0, t1, t2, mu10, mu21s, mu20, 20);
                            if c > worst3 { worst3 = c; }
                        }
                    }
                }
            }
        }
        println!("{:<32} | {:>8.5} {:>8.5} {:>8.5} {:>8.5}", name, s3, dp2, worst3, worst3 / dp2);
    }
}
