// Check:
// 1. Is max_{t HKZ-3} (dpVor(t))^L / prod(t) == L^L for L = 9, 10, 11?
// 2. Compute exact tail constants for dpVor on HKZ-3:
//    dpVor(t_0..t_{L-1}) >= c_v1(L) * t_0
//    dpVor(t_0..t_{L-1}) >= c_v2(L) * phi2(t_0, t_1)

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self { Self(seed) }
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 / ((1u64 << 53) as f64)
    }
}

fn phi2_ext(t0: f64, t1: f64) -> f64 {
    if t1 <= t0 {
        2.0 * t0 / (1.0 + (1.0 - t1 / t0).max(0.0).sqrt())
    } else {
        t0 + t1
    }
}

fn dp_vor(t: &[f64]) -> f64 {
    let m = t.len();
    let mut dp = vec![0.0f64; m + 1];
    if m >= 1 { dp[1] = t[0]; }
    for k in 2..=m {
        let c1 = dp[k - 1] + t[k - 1];
        let c2 = dp[k - 2] + phi2_ext(t[k - 2], t[k - 1]);
        dp[k] = c1.min(c2);
    }
    dp[m]
}

fn is_hkz3_seq(t: &[f64]) -> bool {
    for i in 0..t.len() {
        if t[i] <= 0.0 { return false; }
        if i + 1 < t.len() && 3.0 * t[i] > 4.0 * t[i + 1] + 1e-12 { return false; }
        if i + 2 < t.len() && t[i] * t[i] > 2.0 * t[i + 1] * t[i + 2] + 1e-12 { return false; }
    }
    true
}

fn main() {
    let mut rng = Rng::new(123456789);
    println!("=== Adversarial Search: max (dpVor(t))^L / prod(t) over HKZ-3 (L = 8..16) ===");
    for l in 8..=16 {
        let ll = (l as f64).powi(l as i32);
        let mut best_ratio = 1.0f64; // ratio vs L^L
        let mut best_t = vec![1.0; l];
        // Random restarts + hill climbing in log-space
        for restart in 0..200 {
            let mut t = vec![1.0f64; l];
            if restart == 0 {
                // reversed hkz3Seq
                let mut z = vec![0.0f64; l];
                z[0] = 1.0; z[1] = 4.0 / 3.0;
                for k in 2..l { z[k] = (2.0 * z[k - 1] * z[k - 2]).sqrt(); }
                z.reverse();
                t = z;
            } else if restart == 1 {
                let r = 2.0f64.powf(-1.0 / 3.0);
                for i in 0..l { t[i] = r.powi(i as i32); }
            } else {
                for i in 1..l {
                    let mut lb = 0.75 * t[i - 1];
                    if i >= 2 { lb = lb.max(0.5 * t[i - 2] * t[i - 2] / t[i - 1]); }
                    t[i] = lb * (1.0 + 0.35 * rng.f64());
                }
            }
            let eval = |v: &[f64]| -> f64 {
                dp_vor(v).powi(l as i32) / v.iter().product::<f64>() / ll
            };
            let mut cur = eval(&t);
            let mut step = 0.08;
            for _ in 0..400 {
                let idx = (rng.next_u64() as usize) % l;
                let old = t[idx];
                let factor = (step * (2.0 * rng.f64() - 1.0)).exp();
                t[idx] = old * factor;
                if is_hkz3_seq(&t) {
                    let val = eval(&t);
                    if val > cur { cur = val; } else { t[idx] = old; }
                } else {
                    t[idx] = old;
                }
                step *= 0.995;
            }
            if cur > best_ratio {
                best_ratio = cur;
                best_t = t;
            }
        }
        println!("L={:>2}: max/L^L = {:.6} (C = {:.6e}) | t[0..4]/t[0] = {:.3},{:.3},{:.3},{:.3}",
            l, best_ratio, best_ratio * ll,
            best_t[0]/best_t[0], best_t[1]/best_t[0], best_t[2]/best_t[0], best_t[3]/best_t[0]);
    }
}
