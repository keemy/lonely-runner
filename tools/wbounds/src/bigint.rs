//! Arbitrary-precision unsigned integers and exact reduced rationals (`std` only).

use std::cmp::Ordering;
use std::fmt;

#[derive(Clone, Eq, PartialEq, Hash)]
pub struct BigUint {
    /// Little-endian base 2^64 limbs; normalized (no trailing zeros).
    pub limbs: Vec<u64>,
}

impl fmt::Debug for BigUint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_dec_string())
    }
}

impl fmt::Display for BigUint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_dec_string())
    }
}

impl Ord for BigUint {
    fn cmp(&self, other: &Self) -> Ordering {
        self.cmp_val(other)
    }
}

impl PartialOrd for BigUint {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl BigUint {
    #[inline]
    pub fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    #[inline]
    pub fn one() -> Self {
        Self { limbs: vec![1] }
    }

    #[inline]
    pub fn from_u64(v: u64) -> Self {
        if v == 0 {
            Self::zero()
        } else {
            Self { limbs: vec![v] }
        }
    }

    #[inline]
    pub fn from_u128(v: u128) -> Self {
        if v == 0 {
            Self::zero()
        } else if v <= u64::MAX as u128 {
            Self {
                limbs: vec![v as u64],
            }
        } else {
            Self {
                limbs: vec![v as u64, (v >> 64) as u64],
            }
        }
    }

    pub fn from_str_dec(s: &str) -> Result<Self, String> {
        let s = s.trim();
        if s.is_empty() {
            return Err("empty decimal string".to_string());
        }
        let bytes = s.as_bytes();
        let mut acc = Self::zero();
        let mut i = 0usize;
        while i < bytes.len() {
            let end = (i + 18).min(bytes.len());
            let mut chunk_val: u64 = 0;
            let mut chunk_pow: u64 = 1;
            for &b in &bytes[i..end] {
                if !b.is_ascii_digit() {
                    return Err(format!("invalid digit in '{}'", s));
                }
                chunk_val = chunk_val * 10 + (b - b'0') as u64;
                chunk_pow *= 10;
            }
            acc = acc.mul_u64(chunk_pow);
            acc.add_u64_assign(chunk_val);
            i = end;
        }
        Ok(acc)
    }

    #[inline]
    fn normalize(&mut self) {
        while matches!(self.limbs.last(), Some(&0)) {
            self.limbs.pop();
        }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    #[inline]
    pub fn is_one(&self) -> bool {
        self.limbs.len() == 1 && self.limbs[0] == 1
    }

    pub fn to_u64(&self) -> Option<u64> {
        match self.limbs.len() {
            0 => Some(0),
            1 => Some(self.limbs[0]),
            _ => None,
        }
    }

    pub fn to_u128(&self) -> Option<u128> {
        match self.limbs.len() {
            0 => Some(0),
            1 => Some(self.limbs[0] as u128),
            2 => Some((self.limbs[0] as u128) | ((self.limbs[1] as u128) << 64)),
            _ => None,
        }
    }

    pub fn trailing_zeros(&self) -> usize {
        for (i, &w) in self.limbs.iter().enumerate() {
            if w != 0 {
                return i * 64 + w.trailing_zeros() as usize;
            }
        }
        0
    }

    #[inline]
    pub fn bits(&self) -> usize {
        if self.limbs.is_empty() {
            0
        } else {
            let top = *self.limbs.last().unwrap();
            (self.limbs.len() - 1) * 64 + (64 - top.leading_zeros() as usize)
        }
    }

    pub fn cmp_val(&self, other: &Self) -> Ordering {
        if self.limbs.len() != other.limbs.len() {
            return self.limbs.len().cmp(&other.limbs.len());
        }
        for i in (0..self.limbs.len()).rev() {
            match self.limbs[i].cmp(&other.limbs[i]) {
                Ordering::Equal => continue,
                ord => return ord,
            }
        }
        Ordering::Equal
    }

    pub fn add(&self, other: &Self) -> Self {
        let n = self.limbs.len().max(other.limbs.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry: u128 = 0;
        for i in 0..n {
            let a = *self.limbs.get(i).unwrap_or(&0) as u128;
            let b = *other.limbs.get(i).unwrap_or(&0) as u128;
            let sum = a + b + carry;
            out.push(sum as u64);
            carry = sum >> 64;
        }
        if carry != 0 {
            out.push(carry as u64);
        }
        Self { limbs: out }
    }

    pub fn add_u64_assign(&mut self, v: u64) {
        if v == 0 {
            return;
        }
        let mut carry = v as u128;
        let mut i = 0;
        while carry != 0 && i < self.limbs.len() {
            let sum = self.limbs[i] as u128 + carry;
            self.limbs[i] = sum as u64;
            carry = sum >> 64;
            i += 1;
        }
        if carry != 0 {
            self.limbs.push(carry as u64);
        }
    }

    /// Returns `self - other`; panics if `self < other`.
    pub fn sub(&self, other: &Self) -> Self {
        let mut out = self.clone();
        out.sub_assign(other);
        out
    }

    pub fn sub_assign(&mut self, other: &Self) {
        assert!(self.cmp_val(other) != Ordering::Less, "BigUint underflow");
        let mut borrow: i128 = 0;
        for i in 0..self.limbs.len() {
            let a = self.limbs[i] as i128;
            let b = *other.limbs.get(i).unwrap_or(&0) as i128;
            let diff = a - b - borrow;
            if diff < 0 {
                self.limbs[i] = (diff + (1i128 << 64)) as u64;
                borrow = 1;
            } else {
                self.limbs[i] = diff as u64;
                borrow = 0;
            }
        }
        debug_assert_eq!(borrow, 0);
        self.normalize();
    }

    pub fn mul_u64(&self, m: u64) -> Self {
        if m == 0 || self.is_zero() {
            return Self::zero();
        }
        if m == 1 {
            return self.clone();
        }
        let m128 = m as u128;
        let mut out = Vec::with_capacity(self.limbs.len() + 1);
        let mut carry: u128 = 0;
        for &a in &self.limbs {
            let prod = (a as u128) * m128 + carry;
            out.push(prod as u64);
            carry = prod >> 64;
        }
        if carry != 0 {
            out.push(carry as u64);
        }
        Self { limbs: out }
    }

    pub fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        if self.limbs.len() == 1 {
            return other.mul_u64(self.limbs[0]);
        }
        if other.limbs.len() == 1 {
            return self.mul_u64(other.limbs[0]);
        }
        let mut out = vec![0u64; self.limbs.len() + other.limbs.len()];
        mul_slices(&self.limbs, &other.limbs, &mut out);
        let mut res = Self { limbs: out };
        res.normalize();
        res
    }

    #[allow(dead_code)]
    pub fn mul_schoolbook(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let mut out = vec![0u64; self.limbs.len() + other.limbs.len()];
        mul_schoolbook_slices(&self.limbs, &other.limbs, &mut out);
        let mut res = Self { limbs: out };
        res.normalize();
        res
    }

    #[allow(dead_code)]
    pub fn shl_words(&self, words: usize) -> Self {
        if self.is_zero() || words == 0 {
            return self.clone();
        }
        let mut out = vec![0u64; self.limbs.len() + words];
        out[words..].copy_from_slice(&self.limbs);
        Self { limbs: out }
    }

    pub fn pow(&self, mut exp: u32) -> Self {
        if exp == 0 {
            return Self::one();
        }
        if self.is_zero() {
            return Self::zero();
        }
        if self.is_one() || exp == 1 {
            return self.clone();
        }
        let mut base = self.clone();
        let mut acc = Self::one();
        while exp > 0 {
            if exp & 1 != 0 {
                acc = acc.mul(&base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base);
            }
        }
        acc
    }

    pub fn shl(&self, bits: usize) -> Self {
        if self.is_zero() || bits == 0 {
            return self.clone();
        }
        let w_shift = bits >> 6;
        let b_shift = bits & 63;
        let mut out = vec![0u64; self.limbs.len() + w_shift + 1];
        if b_shift == 0 {
            out[w_shift..w_shift + self.limbs.len()].copy_from_slice(&self.limbs);
        } else {
            let mut carry = 0u64;
            for (i, &w) in self.limbs.iter().enumerate() {
                out[i + w_shift] = (w << b_shift) | carry;
                carry = w >> (64 - b_shift);
            }
            out[self.limbs.len() + w_shift] = carry;
        }
        let mut res = Self { limbs: out };
        res.normalize();
        res
    }

    pub fn shr_assign(&mut self, bits: usize) {
        if self.is_zero() || bits == 0 {
            return;
        }
        let w_shift = bits >> 6;
        if w_shift >= self.limbs.len() {
            self.limbs.clear();
            return;
        }
        let b_shift = bits & 63;
        if b_shift == 0 {
            self.limbs.drain(0..w_shift);
        } else {
            let new_len = self.limbs.len() - w_shift;
            for i in 0..new_len {
                let lo = self.limbs[i + w_shift] >> b_shift;
                let hi = if i + w_shift + 1 < self.limbs.len() {
                    self.limbs[i + w_shift + 1] << (64 - b_shift)
                } else {
                    0
                };
                self.limbs[i] = lo | hi;
            }
            self.limbs.truncate(new_len);
        }
        self.normalize();
    }

    pub fn div_rem_u64(&self, d: u64) -> (Self, u64) {
        assert!(d != 0, "division by zero");
        if self.is_zero() {
            return (Self::zero(), 0);
        }
        let d128 = d as u128;
        let mut q = vec![0u64; self.limbs.len()];
        let mut rem: u128 = 0;
        for i in (0..self.limbs.len()).rev() {
            let cur = (rem << 64) | (self.limbs[i] as u128);
            q[i] = (cur / d128) as u64;
            rem = cur % d128;
        }
        let mut res = Self { limbs: q };
        res.normalize();
        (res, rem as u64)
    }

    pub fn div_rem(&self, d: &Self) -> (Self, Self) {
        assert!(!d.is_zero(), "division by zero");
        match self.cmp_val(d) {
            Ordering::Less => return (Self::zero(), self.clone()),
            Ordering::Equal => return (Self::one(), Self::zero()),
            Ordering::Greater => {}
        }
        if let Some(d64) = d.to_u64() {
            let (q, r) = self.div_rem_u64(d64);
            return (q, Self::from_u64(r));
        }
        let n_bits = self.bits();
        let d_bits = d.bits();
        let shift = n_bits - d_bits;
        let mut q = vec![0u64; (shift >> 6) + 1];
        let mut rem = self.clone();
        let mut denom = d.shl(shift);
        for k in (0..=shift).rev() {
            if rem.cmp_val(&denom) != Ordering::Less {
                rem.sub_assign(&denom);
                q[k >> 6] |= 1u64 << (k & 63);
            }
            if k > 0 {
                denom.shr_assign(1);
            }
        }
        let mut q_res = Self { limbs: q };
        q_res.normalize();
        (q_res, rem)
    }

    /// Exact binary Stein GCD without multi-limb division.
    pub fn gcd(&self, other: &Self) -> Self {
        if self.is_zero() {
            return other.clone();
        }
        if other.is_zero() {
            return self.clone();
        }
        if let (Some(a64), Some(b64)) = (self.to_u64(), other.to_u64()) {
            return Self::from_u64(gcd_u64(a64, b64));
        }
        let mut a = self.clone();
        let mut b = other.clone();
        let az = a.trailing_zeros();
        let bz = b.trailing_zeros();
        let common = az.min(bz);
        a.shr_assign(az);
        b.shr_assign(bz);
        loop {
            match a.cmp_val(&b) {
                Ordering::Equal => return a.shl(common),
                Ordering::Greater => {
                    a.sub_assign(&b);
                    let tz = a.trailing_zeros();
                    a.shr_assign(tz);
                }
                Ordering::Less => {
                    b.sub_assign(&a);
                    let tz = b.trailing_zeros();
                    b.shr_assign(tz);
                }
            }
        }
    }

    pub fn to_dec_string(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        const BASE: u64 = 10_000_000_000_000_000_000; // 10^19
        let mut tmp = self.clone();
        let mut chunks = Vec::new();
        while !tmp.is_zero() {
            let (q, r) = tmp.div_rem_u64(BASE);
            chunks.push(r);
            tmp = q;
        }
        let mut out = format!("{}", chunks.pop().unwrap());
        while let Some(c) = chunks.pop() {
            out.push_str(&format!("{:019}", c));
        }
        out
    }

    #[allow(dead_code)]
    pub fn dec_digits(&self) -> usize {
        if self.is_zero() {
            1
        } else {
            self.to_dec_string().len()
        }
    }

    /// Natural logarithm accurate to IEEE f64 precision without overflowing `f64::MAX`.
    pub fn log_f64(&self) -> f64 {
        if self.is_zero() {
            return f64::NEG_INFINITY;
        }
        let b = self.bits();
        if b <= 53 {
            return (self.limbs[0] as f64).ln();
        }
        let shift = b - 53;
        let mut top = self.clone();
        top.shr_assign(shift);
        let mant = top.to_u64().unwrap() as f64;
        mant.ln() + (shift as f64) * std::f64::consts::LN_2
    }

    #[allow(dead_code)]
    pub fn to_f64(&self) -> f64 {
        let mut acc = 0.0f64;
        let two64 = 18446744073709551616.0f64;
        for &w in self.limbs.iter().rev() {
            acc = acc * two64 + (w as f64);
        }
        acc
    }
}

#[inline]
pub fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

#[inline]
pub fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// Exact reduced signed rational `(-1)^neg * num / den` with `den >= 1` and `gcd(num, den) = 1`.
#[derive(Clone, Eq, PartialEq, Hash)]
pub struct BigRat {
    pub neg: bool,
    pub num: BigUint,
    pub den: BigUint,
}

impl fmt::Debug for BigRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.neg {
            write!(f, "-{}/{}", self.num, self.den)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl fmt::Display for BigRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self, f)
    }
}

impl Ord for BigRat {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.neg != other.neg {
            return if self.neg { Ordering::Less } else { Ordering::Greater };
        }
        if self.is_zero() && other.is_zero() {
            return Ordering::Equal;
        }
        let lhs = self.num.mul(&other.den);
        let rhs = other.num.mul(&self.den);
        let ord = lhs.cmp_val(&rhs);
        if self.neg { ord.reverse() } else { ord }
    }
}

impl PartialOrd for BigRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl BigRat {
    #[inline]
    pub fn zero() -> Self {
        Self {
            neg: false,
            num: BigUint::zero(),
            den: BigUint::one(),
        }
    }

    #[inline]
    pub fn one() -> Self {
        Self {
            neg: false,
            num: BigUint::one(),
            den: BigUint::one(),
        }
    }

    pub fn from_i128(n: i128, d: i128) -> Self {
        assert!(d != 0, "rational denominator zero");
        if n == 0 {
            return Self::zero();
        }
        let neg = (n < 0) ^ (d < 0);
        let nu = n.unsigned_abs();
        let du = d.unsigned_abs();
        let g = gcd_u128(nu, du);
        Self {
            neg,
            num: BigUint::from_u128(nu / g),
            den: BigUint::from_u128(du / g),
        }
    }

    #[inline]
    pub fn from_int(n: i128) -> Self {
        Self::from_i128(n, 1)
    }

    pub fn from_big(neg: bool, num: BigUint, den: BigUint) -> Self {
        assert!(!den.is_zero(), "rational denominator zero");
        if num.is_zero() {
            return Self::zero();
        }
        if den.is_one() {
            return Self { neg, num, den };
        }
        let g = num.gcd(&den);
        if g.is_one() {
            Self { neg, num, den }
        } else {
            let (q1, _) = num.div_rem(&g);
            let (q2, _) = den.div_rem(&g);
            Self {
                neg,
                num: q1,
                den: q2,
            }
        }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    #[inline]
    pub fn is_pos(&self) -> bool {
        !self.neg && !self.num.is_zero()
    }

    pub fn neg(&self) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            Self {
                neg: !self.neg,
                num: self.num.clone(),
                den: self.den.clone(),
            }
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        if self.is_zero() {
            return other.clone();
        }
        if other.is_zero() {
            return self.clone();
        }
        if self.den == other.den {
            let (neg, mag) = signed_add(self.neg, &self.num, other.neg, &other.num);
            return Self::from_big(neg, mag, self.den.clone());
        }
        let a = self.num.mul(&other.den);
        let b = other.num.mul(&self.den);
        let d = self.den.mul(&other.den);
        let (neg, mag) = signed_add(self.neg, &a, other.neg, &b);
        Self::from_big(neg, mag, d)
    }

    pub fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    pub fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let g1 = self.num.gcd(&other.den);
        let g2 = other.num.gcd(&self.den);
        let n1 = if g1.is_one() {
            self.num.clone()
        } else {
            self.num.div_rem(&g1).0
        };
        let d2 = if g1.is_one() {
            other.den.clone()
        } else {
            other.den.div_rem(&g1).0
        };
        let n2 = if g2.is_one() {
            other.num.clone()
        } else {
            other.num.div_rem(&g2).0
        };
        let d1 = if g2.is_one() {
            self.den.clone()
        } else {
            self.den.div_rem(&g2).0
        };
        Self {
            neg: self.neg ^ other.neg,
            num: n1.mul(&n2),
            den: d1.mul(&d2),
        }
    }

    pub fn recip(&self) -> Self {
        assert!(!self.is_zero(), "reciprocal of zero");
        Self {
            neg: self.neg,
            num: self.den.clone(),
            den: self.num.clone(),
        }
    }

    pub fn div(&self, other: &Self) -> Self {
        self.mul(&other.recip())
    }

    pub fn pow(&self, exp: u32) -> Self {
        if exp == 0 {
            return Self::one();
        }
        if self.is_zero() {
            return Self::zero();
        }
        Self {
            neg: self.neg && (exp & 1 == 1),
            num: self.num.pow(exp),
            den: self.den.pow(exp),
        }
    }

    #[allow(dead_code)]
    pub fn to_f64(&self) -> f64 {
        if self.is_zero() {
            return 0.0;
        }
        let val = self.log_abs_f64().exp();
        if self.neg { -val } else { val }
    }

    pub fn log_abs_f64(&self) -> f64 {
        assert!(!self.is_zero(), "log of zero");
        self.num.log_f64() - self.den.log_f64()
    }

    /// Signed integer floor `floor(self)` as `BigUint` (requires `self >= 0`).
    pub fn floor_nonneg(&self) -> BigUint {
        assert!(!self.neg, "floor_nonneg called on negative rational");
        if self.is_zero() {
            return BigUint::zero();
        }
        self.num.div_rem(&self.den).0
    }

    /// Exact Stern-Brocot continued-fraction simplest rational in `[lo, hi]` (`0 <= lo <= hi`).
    pub fn simplest_in_interval(lo: &Self, hi: &Self) -> Self {
        assert!(!lo.neg && lo <= hi, "invalid interval [{}, {}]", lo, hi);
        if lo == hi {
            return lo.clone();
        }
        let mut ops: Vec<BigUint> = Vec::new();
        let mut x = lo.clone();
        let mut y = hi.clone();
        let mut res = loop {
            let (ix, rx) = x.num.div_rem(&x.den);
            if rx.is_zero() {
                break Self::from_big(false, ix, BigUint::one());
            }
            let (iy, _) = y.num.div_rem(&y.den);
            if ix < iy {
                break Self::from_big(false, ix.add(&BigUint::one()), BigUint::one());
            }
            let ix_rat = Self::from_big(false, ix.clone(), BigUint::one());
            ops.push(ix);
            let nx = y.sub(&ix_rat).recip();
            let ny = x.sub(&ix_rat).recip();
            x = nx;
            y = ny;
        };
        for ix in ops.into_iter().rev() {
            let ix_rat = Self::from_big(false, ix, BigUint::one());
            res = ix_rat.add(&res.recip());
        }
        res
    }

    pub fn signed_num_string(&self) -> String {
        if self.is_zero() {
            "0".to_string()
        } else if self.neg {
            format!("-{}", self.num.to_dec_string())
        } else {
            self.num.to_dec_string()
        }
    }
}

fn signed_add(n1: bool, a: &BigUint, n2: bool, b: &BigUint) -> (bool, BigUint) {
    if n1 == n2 {
        let s = a.add(b);
        if s.is_zero() {
            (false, s)
        } else {
            (n1, s)
        }
    } else {
        match a.cmp_val(b) {
            Ordering::Equal => (false, BigUint::zero()),
            Ordering::Greater => (n1, a.sub(b)),
            Ordering::Less => (n2, b.sub(a)),
        }
    }
}

#[allow(dead_code)]
pub fn factorial_big(k: u32) -> BigUint {
    let mut acc = BigUint::one();
    for i in 2..=k {
        acc = acc.mul_u64(i as u64);
    }
    acc
}

#[allow(dead_code)]
pub fn e_lo() -> BigRat {
    BigRat::from_i128(2_718_281_828, 1_000_000_000)
}

#[allow(dead_code)]
pub fn e_hi() -> BigRat {
    BigRat::from_i128(13_591_409_143, 5_000_000_000)
}

fn trim_slice(s: &[u64]) -> &[u64] {
    let mut end = s.len();
    while end > 0 && s[end - 1] == 0 {
        end -= 1;
    }
    &s[..end]
}

fn add_slices_into(a: &[u64], b: &[u64], out: &mut Vec<u64>) {
    let n = a.len().max(b.len());
    out.clear();
    out.reserve(n + 1);
    let mut carry = 0u128;
    for i in 0..n {
        let av = *a.get(i).unwrap_or(&0) as u128;
        let bv = *b.get(i).unwrap_or(&0) as u128;
        let s = av + bv + carry;
        out.push(s as u64);
        carry = s >> 64;
    }
    if carry != 0 {
        out.push(carry as u64);
    }
}

fn sub_in_place(a: &mut [u64], b: &[u64]) {
    let mut borrow: i128 = 0;
    for i in 0..a.len() {
        let av = a[i] as i128;
        let bv = *b.get(i).unwrap_or(&0) as i128;
        let d = av - bv - borrow;
        if d < 0 {
            a[i] = (d + (1i128 << 64)) as u64;
            borrow = 1;
        } else {
            a[i] = d as u64;
            borrow = 0;
        }
    }
    debug_assert_eq!(borrow, 0);
}

fn add_at_offset(dst: &mut [u64], offset: usize, src: &[u64]) {
    let mut carry = 0u128;
    let mut i = 0;
    while i < src.len() || carry != 0 {
        let cur = dst[offset + i] as u128 + (*src.get(i).unwrap_or(&0) as u128) + carry;
        dst[offset + i] = cur as u64;
        carry = cur >> 64;
        i += 1;
    }
}

fn mul_schoolbook_slices(a: &[u64], b: &[u64], out: &mut [u64]) {
    for (i, &ai) in a.iter().enumerate() {
        let a128 = ai as u128;
        let mut carry: u128 = 0;
        for (j, &bj) in b.iter().enumerate() {
            let cur = out[i + j] as u128 + a128 * (bj as u128) + carry;
            out[i + j] = cur as u64;
            carry = cur >> 64;
        }
        if carry != 0 {
            out[i + b.len()] = (out[i + b.len()] as u128 + carry) as u64;
        }
    }
}

fn mul_slices(a: &[u64], b: &[u64], out: &mut [u64]) {
    let a = trim_slice(a);
    let b = trim_slice(b);
    if a.is_empty() || b.is_empty() {
        return;
    }
    if a.len().min(b.len()) < 32 {
        mul_schoolbook_slices(a, b, out);
        return;
    }
    let split = a.len().max(b.len()) / 2;
    let (a0, a1) = if a.len() > split { (&a[..split], &a[split..]) } else { (a, &[][..]) };
    let (b0, b1) = if b.len() > split { (&b[..split], &b[split..]) } else { (b, &[][..]) };

    let mut z0 = vec![0u64; a0.len() + b0.len()];
    mul_slices(a0, b0, &mut z0);
    let mut z2 = vec![0u64; a1.len() + b1.len()];
    mul_slices(a1, b1, &mut z2);

    let mut asum = Vec::new();
    let mut bsum = Vec::new();
    add_slices_into(a0, a1, &mut asum);
    add_slices_into(b0, b1, &mut bsum);
    let mut z1 = vec![0u64; asum.len() + bsum.len()];
    mul_slices(&asum, &bsum, &mut z1);
    sub_in_place(&mut z1, trim_slice(&z0));
    sub_in_place(&mut z1, trim_slice(&z2));

    add_at_offset(out, 0, trim_slice(&z0));
    add_at_offset(out, split, trim_slice(&z1));
    add_at_offset(out, 2 * split, trim_slice(&z2));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_biguint_arith() {
        let a = BigUint::from_str_dec("123456789012345678901234567890").unwrap();
        let b = BigUint::from_str_dec("98765432109876543210987654321").unwrap();
        let sum = a.add(&b);
        assert_eq!(sum.to_dec_string(), "222222221122222222112222222211");
        let diff = a.sub(&b);
        assert_eq!(diff.to_dec_string(), "24691356902469135690246913569");
        let prod = a.mul(&b);
        let (q, r) = prod.div_rem(&b);
        assert_eq!(q, a);
        assert!(r.is_zero());
        let a_plus = a.add(&BigUint::from_u64(17));
        let (q2, r2) = a_plus.div_rem(&b);
        assert_eq!(q2.mul(&b).add(&r2), a_plus);
        assert!(r2 < b);
        let g = BigUint::from_u64(2 * 3 * 5 * 7 * 11)
            .pow(12)
            .gcd(&BigUint::from_u64(3 * 5 * 13).pow(15));
        assert_eq!(g, BigUint::from_u64(3 * 5).pow(12));
    }

    #[test]
    fn test_bigrat_and_simplest() {
        let lo = BigRat::from_i128(314159, 100000);
        let hi = BigRat::from_i128(314160, 100000);
        let s = BigRat::simplest_in_interval(&lo, &hi);
        assert!(lo <= s && s <= hi);
        assert_eq!(s, BigRat::from_i128(355, 113));
        assert_eq!(
            factorial_big(22).to_dec_string(),
            "1124000727777607680000"
        );
    }

    #[test]
    fn test_karatsuba_matches_schoolbook() {
        for &len_a in &[31usize, 32, 47, 64, 129, 257] {
            for &len_b in &[31usize, 32, 65, 190] {
                let la: Vec<u64> = (0..len_a).map(|i| (i as u64).wrapping_mul(0x9e3779b97f4a7c15) ^ 0x12345).collect();
                let lb: Vec<u64> = (0..len_b).map(|i| (i as u64).wrapping_mul(0xbf58476d1ce4e5b9) ^ 0xfedc).collect();
                let a = BigUint { limbs: la };
                let b = BigUint { limbs: lb };
                assert_eq!(a.mul(&b), a.mul_schoolbook(&b));
            }
        }
    }
}
