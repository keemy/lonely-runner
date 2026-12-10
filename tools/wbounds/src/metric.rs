//! Speed-weight metric abstraction for Breakthrough #2 (`Allikvere`, `Mix70_100`, `Mix70_50`).
//!
//! - `Allikvere`: `q(u) = 1 + 2u - u^2`, `Q_max = 2`, `w_max = 1/2`.
//! - `Mix70_100`: `q(u) = 1 + (3/7)u`, `Q_max = 10/7`, `w_max = 7/10` (pure rational linear, zero `sqrt`).
//! - `Mix70_50`:  `q(u) = 1 + (3/7)sqrt(u)`, `Q_max = 10/7`, `w_max = 7/10`.

use crate::bigint::{BigRat, BigUint};
use crate::rpp_w::Q128;

#[derive(Clone, Copy, Eq, PartialEq, Hash, Debug)]
pub enum Metric {
    Allikvere,
    Mix70_100,
    Mix70_50,
}

impl Metric {
    pub fn parse(s: &str) -> Self {
        match s {
            "allikvere" | "default" => Metric::Allikvere,
            "mix70_100" | "lin" | "linear" => Metric::Mix70_100,
            "mix70_50" | "sqrt" => Metric::Mix70_50,
            other => panic!(
                "Unknown metric '{}' (expected allikvere | mix70_100 | mix70_50)",
                other
            ),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Metric::Allikvere => "allikvere",
            Metric::Mix70_100 => "mix70_100",
            Metric::Mix70_50 => "mix70_50",
        }
    }

    /// `Q_max = sup_{u in [0, 1]} q(u) = q(1)`.
    #[inline]
    pub fn q_max_q128(self) -> Q128 {
        match self {
            Metric::Allikvere => Q128::new(2, 1),
            Metric::Mix70_100 | Metric::Mix70_50 => Q128::new(10, 7),
        }
    }

    /// `w_max = w(1) = 1 / Q_max`.
    #[inline]
    pub fn w_max_q128(self) -> Q128 {
        match self {
            Metric::Allikvere => Q128::new(1, 2),
            Metric::Mix70_100 | Metric::Mix70_50 => Q128::new(7, 10),
        }
    }

    #[inline]
    pub fn q_max_big(self) -> BigRat {
        let q = self.q_max_q128();
        BigRat::from_i128(q.num, q.den)
    }

    #[inline]
    pub fn w_max_big(self) -> BigRat {
        let w = self.w_max_q128();
        BigRat::from_i128(w.num, w.den)
    }

    #[inline]
    pub fn q_max_f64(self) -> f64 {
        let q = self.q_max_q128();
        q.num as f64 / q.den as f64
    }

    #[inline]
    pub fn w_max_f64(self) -> f64 {
        let w = self.w_max_q128();
        w.num as f64 / w.den as f64
    }

    #[inline]
    pub fn q_f(self, u: f64) -> f64 {
        match self {
            Metric::Allikvere => 1.0 + 2.0 * u - u * u,
            Metric::Mix70_100 => 1.0 + (3.0 / 7.0) * u,
            Metric::Mix70_50 => 1.0 + (3.0 / 7.0) * u.sqrt(),
        }
    }

    #[inline]
    pub fn w_f(self, u: f64) -> f64 {
        (u * u) / self.q_f(u)
    }

    /// Exact rational interval `(q_lo, q_hi)` containing `q(x)` for `x in [0, 1]`.
    /// For `Allikvere` and `Mix70_100`, `q_lo == q_hi` is exact.
    /// For `Mix70_50`, uses integer square root bracketing at scale `10^9` so `q_lo <= q(x) <= q_hi` rigorously.
    pub fn q_rat_bounds(self, x: &BigRat) -> (BigRat, BigRat) {
        match self {
            Metric::Allikvere => {
                let q = BigRat::one()
                    .add(&x.mul(&BigRat::from_int(2)))
                    .sub(&x.mul(x));
                (q.clone(), q)
            }
            Metric::Mix70_100 => {
                let q = BigRat::one().add(&x.mul(&BigRat::from_i128(3, 7)));
                (q.clone(), q)
            }
            Metric::Mix70_50 => {
                let (s_lo, s_hi) = rat_sqrt_bracket(x, 1_000_000_000u64);
                let c = BigRat::from_i128(3, 7);
                let q_lo = BigRat::one().add(&c.mul(&s_lo));
                let q_hi = BigRat::one().add(&c.mul(&s_hi));
                (q_lo, q_hi)
            }
        }
    }

    /// Exact rational interval `(w_lo, w_hi)` containing `w(x) = x^2 / q(x)` for `x in [0, 1]`.
    pub fn w_rat_bounds(self, x: &BigRat) -> (BigRat, BigRat) {
        let x2 = x.mul(x);
        let (q_lo, q_hi) = self.q_rat_bounds(x);
        (x2.div(&q_hi), x2.div(&q_lo))
    }

    /// Exact rational upper bound `M_n >= sup_{u in (0, 1]} u^2 / q(u)^n`.
    pub fn sharp_m_bracket(self, n: usize) -> BigRat {
        match self {
            Metric::Allikvere => crate::staged_w::sharp_m_bracket(n),
            Metric::Mix70_100 => {
                // For q(u) = 1 + (3/7)u and n >= 7:
                // exact maximum at u* = 14 / (3*(n-2)) in (0, 1) is
                // M_n = 196 * (n-2)^(n-2) / (9 * n^n).
                // For n <= 6, max is at u = 1: M_n = (7/10)^n.
                let exact = if n >= 7 {
                    let num = BigUint::from_u64(196)
                        .mul(&BigUint::from_u64((n - 2) as u64).pow((n - 2) as u32));
                    let den = BigUint::from_u64(9)
                        .mul(&BigUint::from_u64(n as u64).pow(n as u32));
                    BigRat::from_big(false, num, den)
                } else {
                    BigRat::from_i128(7, 10).pow(n as u32)
                };
                // Pick a compact rational upper bound within 1e-6 of exact for fast Lean kernel checks.
                let hi = exact.mul(&BigRat::from_i128(1_000_001, 1_000_000));
                let cand = BigRat::simplest_in_interval(&exact, &hi);
                assert!(exact <= cand);
                cand
            }
            Metric::Mix70_50 => {
                // For q(u) = 1 + (3/7)sqrt(u), substitute t = sqrt(u) in (0, 1]:
                // u^2 / q(u)^n = t^4 / (1 + (3/7)t)^n.
                // Maximized at t* = 28 / (3*(n-4)) for n >= 14:
                // M_n = 28^4 * (n-4)^(n-4) / (81 * n^n).
                let exact = if n >= 14 {
                    let num = BigUint::from_u64(28u64.pow(4))
                        .mul(&BigUint::from_u64((n - 4) as u64).pow((n - 4) as u32));
                    let den = BigUint::from_u64(81)
                        .mul(&BigUint::from_u64(n as u64).pow(n as u32));
                    BigRat::from_big(false, num, den)
                } else {
                    BigRat::from_i128(7, 10).pow(n as u32)
                };
                let hi = exact.mul(&BigRat::from_i128(1_000_001, 1_000_000));
                let cand = BigRat::simplest_in_interval(&exact, &hi);
                assert!(exact <= cand);
                cand
            }
        }
    }

    /// Exact certified Jensen tangent line `u^2 >= alpha * w(u) - beta` on `[0, 1]`.
    /// Parameter `p` is `u0` for `Allikvere`/`Mix70_100`, and `t0 = sqrt(u0)` for `Mix70_50`.
    pub fn jensen_alpha_beta(self, p: &BigRat) -> Option<(BigRat, BigRat)> {
        if p.neg || *p > BigRat::one() {
            return None;
        }
        match self {
            Metric::Allikvere => {
                if BigRat::from_int(3).mul(&p.mul(p)) > BigRat::one() {
                    return None;
                }
                let (q0, _) = self.q_rat_bounds(p);
                let one_p = BigRat::one().add(p);
                let alpha = q0.mul(&q0).div(&one_p);
                let beta = p.pow(3).mul(&BigRat::one().sub(p)).div(&one_p);
                Some((alpha, beta))
            }
            Metric::Mix70_100 => {
                // Globally convex in w on [0, 1]:
                // alpha(u0) = 2 * (1 + (3/7)u0)^2 / (2 + (3/7)u0)
                // beta(u0)  = (3/7) * u0^3 / (2 + (3/7)u0)
                let c = BigRat::from_i128(3, 7);
                let cu = c.mul(p);
                let q0 = BigRat::one().add(&cu);
                let den = BigRat::from_int(2).add(&cu);
                let alpha = BigRat::from_int(2).mul(&q0.mul(&q0)).div(&den);
                let beta = c.mul(&p.pow(3)).div(&den);
                Some((alpha, beta))
            }
            Metric::Mix70_50 => {
                // Let t = sqrt(u) in [0, 1]: u^2 = t^4, w = t^4 / (1 + c t) is globally convex in w!
                // alpha(t0) = 4 * (1 + c t0)^2 / (4 + 3 c t0)
                // beta(t0)  = c * t0^5 / (4 + 3 c t0)
                let c = BigRat::from_i128(3, 7);
                let ct = c.mul(p);
                let q0 = BigRat::one().add(&ct);
                let den = BigRat::from_int(4).add(&BigRat::from_int(3).mul(&ct));
                let alpha = BigRat::from_int(4).mul(&q0.mul(&q0)).div(&den);
                let beta = c.mul(&p.pow(5)).div(&den);
                Some((alpha, beta))
            }
        }
    }

    /// Adaptive rational `W` grid on `[w_max, n * w_max]` for this metric.
    pub fn w_grid_for_n(self, n: usize, fine_w: bool) -> Vec<Q128> {
        match self {
            Metric::Allikvere => crate::rpp_w::w_grid_for_n_with(n, fine_w),
            Metric::Mix70_100 | Metric::Mix70_50 => {
                let w_min = Q128::new(7, 10);
                let cap = Q128::new(7 * n as i128, 10);
                let mut g: Vec<Q128> = Vec::new();
                // Coarse coverage across [7/10, 7n/10] plus fine 1/20 (or 1/40) around the peak [0.7, 3.0].
                g.push(w_min);
                // 1/10 steps from 0.7 to 3.0
                for num in 7..=30i128 {
                    let q = Q128::new(num, 10);
                    if q >= w_min && q <= cap {
                        g.push(q);
                    }
                }
                // 1/20 steps across [1.15, 2.55] (active peak region for k = 19..21)
                for num in 23..=51i128 {
                    let q = Q128::new(num, 20);
                    if q >= w_min && q <= cap {
                        g.push(q);
                    }
                }
                if fine_w {
                    for num in 40..=104i128 {
                        let q = Q128::new(num, 40);
                        if q >= w_min && q <= cap {
                            g.push(q);
                        }
                    }
                }
                for &(a, b) in &[
                    (7, 2),
                    (4, 1),
                    (9, 2),
                    (5, 1),
                    (6, 1),
                    (7, 1),
                    (9, 1),
                    (11, 1),
                ] {
                    let q = Q128::new(a, b);
                    if q >= w_min && q <= cap {
                        g.push(q);
                    }
                }
                g.push(cap);
                g.sort();
                g.dedup();
                g
            }
        }
    }
}

/// Exact integer square root `floor(sqrt(x))` for `BigUint`.
pub fn biguint_isqrt(n: &BigUint) -> BigUint {
    if n.is_zero() {
        return BigUint::zero();
    }
    let bits = n.bits();
    let mut x = BigUint::one().shl((bits + 1) / 2);
    loop {
        let q = n.div_rem(&x).0;
        let next = x.add(&q);
        let mut half = next;
        half.shr_assign(1);
        if half >= x {
            return x;
        }
        x = half;
    }
}

/// Rigorous rational bracket `(lo, hi)` with `lo^2 <= x <= hi^2` and `hi - lo <= 1/scale`.
pub fn rat_sqrt_bracket(x: &BigRat, scale: u64) -> (BigRat, BigRat) {
    assert!(!x.neg);
    if x.is_zero() {
        return (BigRat::zero(), BigRat::zero());
    }
    let s = BigUint::from_u64(scale);
    let s2 = s.mul(&s);
    // Floor of sqrt(x) * scale = floor(sqrt(x.num * scale^2 / x.den))
    let scaled_num = x.num.mul(&s2);
    let (q_floor, rem) = scaled_num.div_rem(&x.den);
    let r_lo = biguint_isqrt(&q_floor);
    let exact = rem.is_zero() && r_lo.mul(&r_lo) == q_floor;
    let r_hi = if exact {
        r_lo.clone()
    } else {
        let mut h = r_lo.clone();
        h.add_u64_assign(1);
        h
    };
    let lo = BigRat::from_big(false, r_lo, s.clone());
    let hi = BigRat::from_big(false, r_hi, s);
    debug_assert!(lo.mul(&lo) <= *x);
    debug_assert!(hi.mul(&hi) >= *x);
    (lo, hi)
}

/// Fast `u128` integer square root `floor(sqrt(n))`.
#[inline]
pub fn isqrt_u128(n: u128) -> u128 {
    if n == 0 {
        return 0;
    }
    let mut x = 1u128 << ((128 - n.leading_zeros() + 1) / 2);
    loop {
        let y = (x + n / x) >> 1;
        if y >= x {
            return x;
        }
        x = y;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_mix70_100_identities_and_m_bracket() {
        let m = Metric::Mix70_100;
        assert_eq!(m.q_max_q128(), Q128::new(10, 7));
        assert_eq!(m.w_max_q128(), Q128::new(7, 10));
        // Verify M_n >= u^2 / q(u)^n across fine grid for n = 18..20
        for &n in &[18usize, 19, 20] {
            let mn = m.sharp_m_bracket(n).to_f64();
            assert!(mn * m.q_max_f64() <= 1.0);
            for i in 1..=2000 {
                let u = (i as f64) / 2000.0;
                let v = (u * u) / m.q_f(u).powi(n as i32);
                assert!(v <= mn + 1e-12, "M_n violated at n={} u={}: {} > {}", n, u, v, mn);
            }
        }
        // Verify Jensen tangent u^2 >= alpha * w(u) - beta on [0, 1] for all u0 in [0, 1]
        for k0 in 0..=20 {
            let u0 = BigRat::from_i128(k0, 20);
            let (alpha, beta) = m.jensen_alpha_beta(&u0).unwrap();
            for ku in 0..=40 {
                let u = BigRat::from_i128(ku, 40);
                let (wu, _) = m.w_rat_bounds(&u);
                assert!(alpha.mul(&wu).sub(&beta) <= u.mul(&u));
            }
        }
    }

    #[test]
    fn test_mix70_50_identities_and_m_bracket() {
        let m = Metric::Mix70_50;
        for &n in &[18usize, 19, 20] {
            let mn = m.sharp_m_bracket(n).to_f64();
            assert!(mn * m.q_max_f64() <= 1.0);
            for i in 1..=2000 {
                let u = (i as f64) / 2000.0;
                let v = (u * u) / m.q_f(u).powi(n as i32);
                assert!(v <= mn + 1e-12, "M_n violated at n={} u={}: {} > {}", n, u, v, mn);
            }
        }
        for k0 in 0..=20 {
            let t0 = BigRat::from_i128(k0, 20);
            let (alpha, beta) = m.jensen_alpha_beta(&t0).unwrap();
            let af = alpha.to_f64();
            let bf = beta.to_f64();
            for ku in 0..=40 {
                let u = (ku as f64) / 40.0;
                assert!(af * m.w_f(u) - bf <= u * u + 1e-12);
            }
        }
    }
}
