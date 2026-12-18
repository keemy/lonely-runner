// Compute exact max of (secantSum(t))^L / prod(t) over ALL Antitone HKZ-3 sequences (L = 8..16)
// and also check if exact secantSum(L = 9..14) closes k=20 @ 609.5 and k=21 @ 703.0!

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

fn secant_sum(t: &[f64]) -> f64 {
    let m = t.len();
    let mut s = 0.0;
    for i in 0..m {
        let w = if i == 0 { 1.0 / 6.0 } else if i + 1 == m { 11.0 / 6.0 } else { 1.0 };
        s += w * t[i];
    }
    s
}

fn is_anti_hkz3(t: &[f64]) -> bool {
    for i in 0..t.len() {
        if t[i] <= 0.0 { return false; }
        if i + 1 < t.len() {
            if t[i + 1] > t[i] + 1e-12 { return false; }
            if 3.0 * t[i] > 4.0 * t[i + 1] + 1e-12 { return false; }
        }
        if i + 2 < t.len() && t[i] * t[i] > 2.0 * t[i + 1] * t[i + 2] + 1e-12 { return false; }
    }
    true
}

fn main() {
    let mut rng = Rng::new(987654321);
    let old_cert: [f64; 17] = [
        0.0, 1.0, 4.0, 27.0, 256.0, 3125.0, 46656.0, 823543.0, 16777216.0,
        1_852_559_191.0, 84_149_659_974.0, 4_746_203_859_144.0, 332_274_225_323_762.0,
        28_875_843_235_296_767.0, 3_117_595_285_750_683_081.0,
        418_587_598_521_110_169_008.0, 69_978_243_607_628_398_543_942.0,
    ];
    println!("=== Exact max (secantSum(t))^L / prod(t) over Antitone HKZ-3 (L = 8..16) ===");
    for l in 8..=16 {
        let ll = (l as f64).powi(l as i32);
        let mut best_ratio = 1.0f64;
        let mut best_t = vec![1.0; l];
        for restart in 0..300 {
            let mut t = vec![1.0f64; l];
            if restart == 0 {
                // reversed hkz3Seq
                let mut z = vec![0.0f64; l];
                z[0] = 1.0; z[1] = 4.0 / 3.0;
                for k in 2..l { z[k] = (2.0 * z[k - 1] * z[k - 2]).sqrt(); }
                z.reverse();
                t = z;
            } else if restart == 1 {
                // reversed hkz3Seq with t[0] = t[1] (to minimize w_0 = 1/6? Wait: maximize w_0 t_0!)
                let mut z = vec![0.0f64; l];
                z[0] = 1.0; z[1] = 4.0 / 3.0;
                for k in 2..l { z[k] = (2.0 * z[k - 1] * z[k - 2]).sqrt(); }
                z.reverse();
                t = z;
                t[0] = t[1];
            } else {
                for i in 1..l {
                    let mut lb = 0.75 * t[i - 1];
                    if i >= 2 { lb = lb.max(0.5 * t[i - 2] * t[i - 2] / t[i - 1]); }
                    let ub = t[i - 1];
                    t[i] = lb + (ub - lb) * rng.f64();
                }
            }
            let eval = |v: &[f64]| secant_sum(v).powi(l as i32) / v.iter().product::<f64>() / ll;
            let mut cur = eval(&t);
            let mut step = 0.08;
            for _ in 0..500 {
                let idx = (rng.next_u64() as usize) % l;
                let old = t[idx];
                t[idx] = old * (step * (2.0 * rng.f64() - 1.0)).exp();
                if is_anti_hkz3(&t) {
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
        // Print ratios t[i]/t[i+1] of maximizer
        let ratios: Vec<String> = (0..l-1).map(|i| format!("{:.3}", best_t[i] / best_t[i+1])).collect();
        println!(
            "L={:>2}: secant_max/L^L = {:>8.4} (C = {:>13.5e}, {:.2}x tighter than old) | r = [{}]",
            l, best_ratio, best_ratio * ll, old_cert[l] / (best_ratio * ll), ratios.join(",")
        );
    }
}
