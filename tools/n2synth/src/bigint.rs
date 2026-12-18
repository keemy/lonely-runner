//! Arbitrary-precision unsigned integers and exact reduced rationals (`std` only).
//!
//! Optimized with:
//! - 4-limb (256-bit) stack-inline storage to eliminate heap churn for small integers
//! - Fast binary Stein `gcd_u64` / `gcd_u128` (zero `u128` division)
//! - Knuth Algorithm D multi-limb `div_rem`
//! - Lehmer multi-limb `BigUint::gcd`
//! - Knuth rational addition & GCD-free `sq` / `simplest_in_interval`

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};

const INLINE_CAP: usize = 4;

#[derive(Clone)]
enum LimbBuf {
    Inline { len: u8, data: [u64; INLINE_CAP] },
    Heap(Vec<u64>),
}

impl LimbBuf {
    #[inline]
    fn empty() -> Self {
        LimbBuf::Inline {
            len: 0,
            data: [0; INLINE_CAP],
        }
    }

    #[inline]
    fn from_u64_nz(v: u64) -> Self {
        LimbBuf::Inline {
            len: 1,
            data: [v, 0, 0, 0],
        }
    }

    #[inline]
    fn from_u128_nz(v: u128) -> Self {
        let lo = v as u64;
        let hi = (v >> 64) as u64;
        if hi == 0 {
            LimbBuf::Inline {
                len: 1,
                data: [lo, 0, 0, 0],
            }
        } else {
            LimbBuf::Inline {
                len: 2,
                data: [lo, hi, 0, 0],
            }
        }
    }

    #[allow(dead_code)]
    #[inline]
    fn from_slice(s: &[u64]) -> Self {
        let s = trim_slice(s);
        if s.len() <= INLINE_CAP {
            let mut data = [0u64; INLINE_CAP];
            data[..s.len()].copy_from_slice(s);
            LimbBuf::Inline {
                len: s.len() as u8,
                data,
            }
        } else {
            LimbBuf::Heap(s.to_vec())
        }
    }

    #[inline]
    fn from_vec(mut v: Vec<u64>) -> Self {
        while matches!(v.last(), Some(&0)) {
            v.pop();
        }
        if v.len() <= INLINE_CAP {
            let mut data = [0u64; INLINE_CAP];
            data[..v.len()].copy_from_slice(&v);
            LimbBuf::Inline {
                len: v.len() as u8,
                data,
            }
        } else {
            LimbBuf::Heap(v)
        }
    }

    #[inline]
    fn as_slice(&self) -> &[u64] {
        match self {
            LimbBuf::Inline { len, data } => &data[..(*len as usize)],
            LimbBuf::Heap(v) => v.as_slice(),
        }
    }

    #[inline]
    fn as_mut_slice(&mut self) -> &mut [u64] {
        match self {
            LimbBuf::Inline { len, data } => &mut data[..(*len as usize)],
            LimbBuf::Heap(v) => v.as_mut_slice(),
        }
    }

    #[inline]
    fn len(&self) -> usize {
        match self {
            LimbBuf::Inline { len, .. } => *len as usize,
            LimbBuf::Heap(v) => v.len(),
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[allow(dead_code)]
    #[inline]
    fn clear(&mut self) {
        match self {
            LimbBuf::Inline { len, .. } => *len = 0,
            LimbBuf::Heap(v) => v.clear(),
        }
    }

    #[allow(dead_code)]
    #[inline]
    fn truncate(&mut self, new_len: usize) {
        match self {
            LimbBuf::Inline { len, .. } => {
                if new_len < (*len as usize) {
                    *len = new_len as u8;
                }
            }
            LimbBuf::Heap(v) => v.truncate(new_len),
        }
    }

    #[inline]
    fn push(&mut self, val: u64) {
        match self {
            LimbBuf::Inline { len, data } => {
                let l = *len as usize;
                if l < INLINE_CAP {
                    data[l] = val;
                    *len = (l + 1) as u8;
                } else {
                    let mut v = Vec::with_capacity(INLINE_CAP * 2);
                    v.extend_from_slice(&data[..l]);
                    v.push(val);
                    *self = LimbBuf::Heap(v);
                }
            }
            LimbBuf::Heap(v) => v.push(val),
        }
    }

    #[inline]
    fn normalize(&mut self) {
        match self {
            LimbBuf::Inline { len, data } => {
                while *len > 0 && data[(*len as usize) - 1] == 0 {
                    *len -= 1;
                }
            }
            LimbBuf::Heap(v) => {
                while matches!(v.last(), Some(&0)) {
                    v.pop();
                }
            }
        }
    }
}

#[derive(Clone)]
pub struct BigUint {
    /// Little-endian base 2^64 limbs; normalized (no trailing zeros).
    limbs: LimbBuf,
}

impl PartialEq for BigUint {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.limbs.as_slice() == other.limbs.as_slice()
    }
}

impl Eq for BigUint {}

impl Hash for BigUint {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.limbs.as_slice().hash(state);
    }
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
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.cmp_val(other)
    }
}

impl PartialOrd for BigUint {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl BigUint {
    #[inline]
    pub fn zero() -> Self {
        Self {
            limbs: LimbBuf::empty(),
        }
    }

    #[inline]
    pub fn one() -> Self {
        Self {
            limbs: LimbBuf::from_u64_nz(1),
        }
    }

    #[inline]
    pub fn from_u64(v: u64) -> Self {
        if v == 0 {
            Self::zero()
        } else {
            Self {
                limbs: LimbBuf::from_u64_nz(v),
            }
        }
    }

    #[inline]
    pub fn from_u128(v: u128) -> Self {
        if v == 0 {
            Self::zero()
        } else {
            Self {
                limbs: LimbBuf::from_u128_nz(v),
            }
        }
    }

    #[allow(dead_code)]
    #[inline]
    fn from_slice(s: &[u64]) -> Self {
        Self {
            limbs: LimbBuf::from_slice(s),
        }
    }

    #[inline]
    fn from_vec(v: Vec<u64>) -> Self {
        Self {
            limbs: LimbBuf::from_vec(v),
        }
    }

    #[inline]
    fn as_slice(&self) -> &[u64] {
        self.limbs.as_slice()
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
        self.limbs.normalize();
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    #[inline]
    pub fn is_one(&self) -> bool {
        let s = self.as_slice();
        s.len() == 1 && s[0] == 1
    }

    #[inline]
    pub fn to_u64(&self) -> Option<u64> {
        let s = self.as_slice();
        match s.len() {
            0 => Some(0),
            1 => Some(s[0]),
            _ => None,
        }
    }

    #[inline]
    pub fn to_u128(&self) -> Option<u128> {
        let s = self.as_slice();
        match s.len() {
            0 => Some(0),
            1 => Some(s[0] as u128),
            2 => Some((s[0] as u128) | ((s[1] as u128) << 64)),
            _ => None,
        }
    }

    #[allow(dead_code)]
    pub fn trailing_zeros(&self) -> usize {
        for (i, &w) in self.as_slice().iter().enumerate() {
            if w != 0 {
                return i * 64 + w.trailing_zeros() as usize;
            }
        }
        0
    }

    #[inline]
    pub fn bits(&self) -> usize {
        let s = self.as_slice();
        if s.is_empty() {
            0
        } else {
            let top = s[s.len() - 1];
            (s.len() - 1) * 64 + (64 - top.leading_zeros() as usize)
        }
    }

    #[inline]
    pub fn cmp_val(&self, other: &Self) -> Ordering {
        cmp_slices(self.as_slice(), other.as_slice())
    }

    pub fn add(&self, other: &Self) -> Self {
        let a = self.as_slice();
        let b = other.as_slice();
        let n = a.len().max(b.len());
        if n == 0 {
            return Self::zero();
        }
        if n + 1 <= INLINE_CAP {
            let mut data = [0u64; INLINE_CAP];
            let mut carry: u128 = 0;
            for i in 0..n {
                let av = *a.get(i).unwrap_or(&0) as u128;
                let bv = *b.get(i).unwrap_or(&0) as u128;
                let sum = av + bv + carry;
                data[i] = sum as u64;
                carry = sum >> 64;
            }
            let len = if carry != 0 {
                data[n] = carry as u64;
                n + 1
            } else {
                n
            };
            return Self {
                limbs: LimbBuf::Inline {
                    len: len as u8,
                    data,
                },
            };
        }
        let mut out = Vec::with_capacity(n + 1);
        let mut carry: u128 = 0;
        for i in 0..n {
            let av = *a.get(i).unwrap_or(&0) as u128;
            let bv = *b.get(i).unwrap_or(&0) as u128;
            let sum = av + bv + carry;
            out.push(sum as u64);
            carry = sum >> 64;
        }
        if carry != 0 {
            out.push(carry as u64);
        }
        Self::from_vec(out)
    }

    pub fn add_u64_assign(&mut self, v: u64) {
        if v == 0 {
            return;
        }
        let mut carry = v as u128;
        let sl = self.limbs.as_mut_slice();
        let mut i = 0;
        while carry != 0 && i < sl.len() {
            let sum = sl[i] as u128 + carry;
            sl[i] = sum as u64;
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
        let b = other.as_slice();
        let a = self.limbs.as_mut_slice();
        let mut borrow: u64 = 0;
        for i in 0..a.len() {
            let bv = *b.get(i).unwrap_or(&0);
            let (d1, b1) = a[i].overflowing_sub(bv);
            let (d2, b2) = d1.overflowing_sub(borrow);
            a[i] = d2;
            borrow = (b1 as u64) + (b2 as u64);
            if i >= b.len() && borrow == 0 {
                break;
            }
        }
        debug_assert_eq!(borrow, 0);
        self.normalize();
    }

    pub fn mul_u64(&self, m: u64) -> Self {
        let s = self.as_slice();
        if m == 0 || s.is_empty() {
            return Self::zero();
        }
        if m == 1 {
            return self.clone();
        }
        let m128 = m as u128;
        if s.len() + 1 <= INLINE_CAP {
            let mut data = [0u64; INLINE_CAP];
            let mut carry: u128 = 0;
            for (i, &a) in s.iter().enumerate() {
                let prod = (a as u128) * m128 + carry;
                data[i] = prod as u64;
                carry = prod >> 64;
            }
            let len = if carry != 0 {
                data[s.len()] = carry as u64;
                s.len() + 1
            } else {
                s.len()
            };
            return Self {
                limbs: LimbBuf::Inline {
                    len: len as u8,
                    data,
                },
            };
        }
        let mut out = Vec::with_capacity(s.len() + 1);
        let mut carry: u128 = 0;
        for &a in s {
            let prod = (a as u128) * m128 + carry;
            out.push(prod as u64);
            carry = prod >> 64;
        }
        if carry != 0 {
            out.push(carry as u64);
        }
        Self::from_vec(out)
    }

    pub fn mul(&self, other: &Self) -> Self {
        let a = self.as_slice();
        let b = other.as_slice();
        if a.is_empty() || b.is_empty() {
            return Self::zero();
        }
        if a.len() == 1 {
            return other.mul_u64(a[0]);
        }
        if b.len() == 1 {
            return self.mul_u64(b[0]);
        }
        let total = a.len() + b.len();
        if total <= INLINE_CAP {
            let mut data = [0u64; INLINE_CAP];
            mul_schoolbook_slices(a, b, &mut data[..total]);
            let mut len = total;
            while len > 0 && data[len - 1] == 0 {
                len -= 1;
            }
            return Self {
                limbs: LimbBuf::Inline {
                    len: len as u8,
                    data,
                },
            };
        }
        let mut out = vec![0u64; total];
        mul_slices(a, b, &mut out);
        Self::from_vec(out)
    }

    #[allow(dead_code)]
    pub fn mul_schoolbook(&self, other: &Self) -> Self {
        let a = self.as_slice();
        let b = other.as_slice();
        if a.is_empty() || b.is_empty() {
            return Self::zero();
        }
        let mut out = vec![0u64; a.len() + b.len()];
        mul_schoolbook_slices(a, b, &mut out);
        Self::from_vec(out)
    }

    #[allow(dead_code)]
    pub fn shl_words(&self, words: usize) -> Self {
        let s = self.as_slice();
        if s.is_empty() || words == 0 {
            return self.clone();
        }
        let total = s.len() + words;
        if total <= INLINE_CAP {
            let mut data = [0u64; INLINE_CAP];
            data[words..total].copy_from_slice(s);
            return Self {
                limbs: LimbBuf::Inline {
                    len: total as u8,
                    data,
                },
            };
        }
        let mut out = vec![0u64; total];
        out[words..].copy_from_slice(s);
        Self::from_vec(out)
    }

    pub fn sqr(&self) -> Self {
        let a = self.as_slice();
        if a.is_empty() {
            return Self::zero();
        }
        if a.len() == 1 {
            let v = (a[0] as u128) * (a[0] as u128);
            return Self::from_u128(v);
        }
        let total = a.len() * 2;
        if total <= INLINE_CAP {
            let mut data = [0u64; INLINE_CAP];
            sqr_schoolbook_slices(a, &mut data[..total]);
            let mut len = total;
            while len > 0 && data[len - 1] == 0 {
                len -= 1;
            }
            return Self {
                limbs: LimbBuf::Inline {
                    len: len as u8,
                    data,
                },
            };
        }
        let mut out = vec![0u64; total];
        if a.len() < 40 {
            sqr_schoolbook_slices(a, &mut out);
        } else {
            mul_slices(a, a, &mut out);
        }
        Self::from_vec(out)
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
                base = base.sqr();
            }
        }
        acc
    }

    #[allow(dead_code)]
    pub fn shl(&self, bits: usize) -> Self {
        let s = self.as_slice();
        if s.is_empty() || bits == 0 {
            return self.clone();
        }
        let w_shift = bits >> 6;
        let b_shift = bits & 63;
        let max_len = s.len() + w_shift + usize::from(b_shift != 0);
        if max_len <= INLINE_CAP {
            let mut data = [0u64; INLINE_CAP];
            if b_shift == 0 {
                data[w_shift..w_shift + s.len()].copy_from_slice(s);
            } else {
                let mut carry = 0u64;
                for (i, &w) in s.iter().enumerate() {
                    data[i + w_shift] = (w << b_shift) | carry;
                    carry = w >> (64 - b_shift);
                }
                data[s.len() + w_shift] = carry;
            }
            let mut len = max_len;
            while len > 0 && data[len - 1] == 0 {
                len -= 1;
            }
            return Self {
                limbs: LimbBuf::Inline {
                    len: len as u8,
                    data,
                },
            };
        }
        let mut out = vec![0u64; max_len];
        if b_shift == 0 {
            out[w_shift..w_shift + s.len()].copy_from_slice(s);
        } else {
            let mut carry = 0u64;
            for (i, &w) in s.iter().enumerate() {
                out[i + w_shift] = (w << b_shift) | carry;
                carry = w >> (64 - b_shift);
            }
            out[s.len() + w_shift] = carry;
        }
        Self::from_vec(out)
    }

    #[allow(dead_code)]
    pub fn shr_assign(&mut self, bits: usize) {
        if self.is_zero() || bits == 0 {
            return;
        }
        let w_shift = bits >> 6;
        let cur_len = self.limbs.len();
        if w_shift >= cur_len {
            self.limbs.clear();
            return;
        }
        let b_shift = bits & 63;
        let new_len = cur_len - w_shift;
        if b_shift == 0 {
            let sl = self.limbs.as_mut_slice();
            sl.copy_within(w_shift..cur_len, 0);
            self.limbs.truncate(new_len);
        } else {
            let sl = self.limbs.as_mut_slice();
            for i in 0..new_len {
                let lo = sl[i + w_shift] >> b_shift;
                let hi = if i + w_shift + 1 < cur_len {
                    sl[i + w_shift + 1] << (64 - b_shift)
                } else {
                    0
                };
                sl[i] = lo | hi;
            }
            self.limbs.truncate(new_len);
        }
        self.normalize();
    }

    pub fn div_rem_u64(&self, d: u64) -> (Self, u64) {
        assert!(d != 0, "division by zero");
        let s = self.as_slice();
        if s.is_empty() {
            return (Self::zero(), 0);
        }
        if s.len() == 1 {
            return (Self::from_u64(s[0] / d), s[0] % d);
        }
        if d == 1 {
            return (self.clone(), 0);
        }
        let d128 = d as u128;
        if s.len() <= INLINE_CAP {
            let mut data = [0u64; INLINE_CAP];
            let mut rem: u128 = 0;
            for i in (0..s.len()).rev() {
                if rem == 0 {
                    data[i] = s[i] / d;
                    rem = (s[i] % d) as u128;
                } else {
                    let cur = (rem << 64) | (s[i] as u128);
                    data[i] = (cur / d128) as u64;
                    rem = cur % d128;
                }
            }
            let mut len = s.len();
            while len > 0 && data[len - 1] == 0 {
                len -= 1;
            }
            return (
                Self {
                    limbs: LimbBuf::Inline {
                        len: len as u8,
                        data,
                    },
                },
                rem as u64,
            );
        }
        let mut q = vec![0u64; s.len()];
        let mut rem: u128 = 0;
        for i in (0..s.len()).rev() {
            if rem == 0 {
                q[i] = s[i] / d;
                rem = (s[i] % d) as u128;
            } else {
                let cur = (rem << 64) | (s[i] as u128);
                q[i] = (cur / d128) as u64;
                rem = cur % d128;
            }
        }
        (Self::from_vec(q), rem as u64)
    }

    /// Multi-limb division using Knuth Algorithm D (TAOCP Vol. 2, 4.3.1).
    pub fn div_rem(&self, d: &Self) -> (Self, Self) {
        assert!(!d.is_zero(), "division by zero");
        match self.cmp_val(d) {
            Ordering::Less => return (Self::zero(), self.clone()),
            Ordering::Equal => return (Self::one(), Self::zero()),
            Ordering::Greater => {}
        }
        let u = self.as_slice();
        let v = d.as_slice();
        if v.len() == 1 {
            let (q, r) = self.div_rem_u64(v[0]);
            return (q, Self::from_u64(r));
        }
        if u.len() == 2 {
            // Both u and v have 2 limbs -> exact u128 division
            let u128v = (u[0] as u128) | ((u[1] as u128) << 64);
            let v128v = (v[0] as u128) | ((v[1] as u128) << 64);
            return (
                Self::from_u128(u128v / v128v),
                Self::from_u128(u128v % v128v),
            );
        }
        knuth_div_rem(u, v)
    }

    /// Fast multi-limb GCD using Lehmer's algorithm (TAOCP Vol. 2, 4.5.2) with
    /// 64-bit / 128-bit binary Stein fast paths.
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
        if let (Some(a128), Some(b128)) = (self.to_u128(), other.to_u128()) {
            return Self::from_u128(gcd_u128(a128, b128));
        }

        let (mut a, mut b) = if self.cmp_val(other) != Ordering::Less {
            (self.clone(), other.clone())
        } else {
            (other.clone(), self.clone())
        };

        while !b.is_zero() {
            if let (Some(a128), Some(b128)) = (a.to_u128(), b.to_u128()) {
                return Self::from_u128(gcd_u128(a128, b128));
            }
            let a_bits = a.bits();
            let b_bits = b.bits();
            if a_bits - b_bits >= 32 {
                let (_, r) = a.div_rem(&b);
                a = b;
                b = r;
                continue;
            }
            // Extract top 62 bits aligned to a's MSB so 0 <= yh <= xh < 2^62.
            let shift = a_bits - 62;
            let mut u = extract_u64_shifted(a.as_slice(), shift) as i64;
            let mut v = extract_u64_shifted(b.as_slice(), shift) as i64;

            let (mut ca, mut cb, mut cc, mut cd): (i64, i64, i64, i64) = (1, 0, 0, 1);
            loop {
                let vc = v + cc;
                let vd = v + cd;
                if vc <= 0 || vd <= 0 {
                    break;
                }
                let q = (u + ca) / vc;
                let q2 = (u + cb) / vd;
                if q != q2 {
                    break;
                }
                let ta = ca - q * cc;
                ca = cc;
                cc = ta;
                let tb = cb - q * cd;
                cb = cd;
                cd = tb;
                let tu = u - q * v;
                u = v;
                v = tu;
            }

            if cb == 0 {
                let (_, r) = a.div_rem(&b);
                a = b;
                b = r;
            } else {
                // new_a = ca * a + cb * b, new_b = cc * a + cd * b (both guaranteed >= 0)
                let new_a = linear_comb_signed(&a, ca, &b, cb);
                let new_b = linear_comb_signed(&a, cc, &b, cd);
                a = new_a;
                b = new_b;
            }
        }
        a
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
        let s = self.as_slice();
        if s.is_empty() {
            return f64::NEG_INFINITY;
        }
        let b = self.bits();
        if b <= 53 {
            return (s[0] as f64).ln();
        }
        let shift = b - 53;
        let mant = extract_u64_shifted(s, shift) as f64;
        mant.ln() + (shift as f64) * std::f64::consts::LN_2
    }

    #[allow(dead_code)]
    pub fn to_f64(&self) -> f64 {
        let mut acc = 0.0f64;
        let two64 = 18446744073709551616.0f64;
        for &w in self.as_slice().iter().rev() {
            acc = acc * two64 + (w as f64);
        }
        acc
    }

    /// Direct base-2^64 -> base-64 (ASCII 48..=111) encoding for QCert1 wire format.
    pub fn encode_b64_into(&self, out: &mut Vec<u8>) {
        let s = self.as_slice();
        if s.is_empty() {
            out.push(b'0');
            return;
        }
        let b = self.bits();
        let n_digits = (b + 5) / 6;
        for d in (0..n_digits).rev() {
            let bit_pos = d * 6;
            let w_idx = bit_pos >> 6;
            let b_off = bit_pos & 63;
            let mut val = (s[w_idx] >> b_off) & 63;
            if b_off > 58 && w_idx + 1 < s.len() {
                val |= (s[w_idx + 1] << (64 - b_off)) & 63;
            }
            out.push((val as u8) + 48);
        }
    }

    pub fn sub_checked(&self, other: &Self) -> Option<Self> {
        if self.cmp_val(other) == Ordering::Less {
            None
        } else {
            Some(self.sub(other))
        }
    }
}

/// Extract `(val >> shift) as u64` from a little-endian slice without allocating.
#[inline]
fn extract_u64_shifted(s: &[u64], shift: usize) -> u64 {
    let w = shift >> 6;
    let b = shift & 63;
    if w >= s.len() {
        return 0;
    }
    if b == 0 {
        s[w]
    } else {
        let lo = s[w] >> b;
        let hi = if w + 1 < s.len() {
            s[w + 1] << (64 - b)
        } else {
            0
        };
        lo | hi
    }
}

/// Computes `c1 * a + c2 * b` where the result is known to be non-negative and `c1, c2` fit in `i64`.
#[inline]
fn linear_comb_signed(a: &BigUint, c1: i64, b: &BigUint, c2: i64) -> BigUint {
    if c1 >= 0 && c2 >= 0 {
        a.mul_u64(c1 as u64).add(&b.mul_u64(c2 as u64))
    } else if c1 >= 0 {
        let mut p1 = a.mul_u64(c1 as u64);
        let p2 = b.mul_u64(c2.unsigned_abs());
        p1.sub_assign(&p2);
        p1
    } else {
        let mut p2 = b.mul_u64(c2 as u64);
        let p1 = a.mul_u64(c1.unsigned_abs());
        p2.sub_assign(&p1);
        p2
    }
}

/// Knuth Algorithm D multi-limb division (`v.len() >= 2`, `u >= v`).
fn knuth_div_rem(u: &[u64], v: &[u64]) -> (BigUint, BigUint) {
    let n = v.len();
    let m = u.len() - n;
    let shift = v[n - 1].leading_zeros() as usize;

    // Normalize v -> vn (length n), u -> un (length m + n + 1)
    let mut vn = vec![0u64; n];
    let mut un = vec![0u64; m + n + 1];
    if shift == 0 {
        vn.copy_from_slice(v);
        un[..u.len()].copy_from_slice(u);
    } else {
        let rshift = 64 - shift;
        let mut carry = 0u64;
        for i in 0..n {
            vn[i] = (v[i] << shift) | carry;
            carry = v[i] >> rshift;
        }
        let mut ucarry = 0u64;
        for i in 0..u.len() {
            un[i] = (u[i] << shift) | ucarry;
            ucarry = u[i] >> rshift;
        }
        un[u.len()] = ucarry;
    }

    let vn1 = vn[n - 1] as u128;
    let vn2 = vn[n - 2] as u128;
    let mut q = vec![0u64; m + 1];

    for j in (0..=m).rev() {
        let u_hi = un[j + n];
        let u_mid = un[j + n - 1];
        let (mut qhat, mut rhat) = if u_hi == vn[n - 1] {
            (u64::MAX as u128, (u_hi as u128) + (u_mid as u128))
        } else {
            let num = ((u_hi as u128) << 64) | (u_mid as u128);
            (num / vn1, num % vn1)
        };

        let u_lo = un[j + n - 2] as u128;
        while rhat < (1u128 << 64) && qhat * vn2 > (rhat << 64) | u_lo {
            qhat -= 1;
            rhat += vn1;
        }

        // Multiply and subtract: un[j..=j+n] -= qhat * vn[0..n]
        let mut carry: u128 = 0;
        let mut borrow: u64 = 0;
        for i in 0..n {
            let p = qhat * (vn[i] as u128) + carry;
            let p_lo = p as u64;
            carry = p >> 64;
            let (d1, b1) = un[j + i].overflowing_sub(p_lo);
            let (d2, b2) = d1.overflowing_sub(borrow);
            un[j + i] = d2;
            borrow = (b1 as u64) + (b2 as u64);
        }
        let (d1, b1) = un[j + n].overflowing_sub(carry as u64);
        let (d2, b2) = d1.overflowing_sub(borrow);
        un[j + n] = d2;

        if b1 || b2 {
            // Step D6: add back (extremely rare, probability ~2^-63)
            qhat -= 1;
            let mut c: u128 = 0;
            for i in 0..n {
                let s = (un[j + i] as u128) + (vn[i] as u128) + c;
                un[j + i] = s as u64;
                c = s >> 64;
            }
            un[j + n] = un[j + n].wrapping_add(c as u64);
        }
        q[j] = qhat as u64;
    }

    // Unnormalize remainder: un[0..n] >> shift
    let mut rem = vec![0u64; n];
    if shift == 0 {
        rem.copy_from_slice(&un[..n]);
    } else {
        let lshift = 64 - shift;
        for i in 0..n {
            let lo = un[i] >> shift;
            let hi = if i + 1 < n { un[i + 1] << lshift } else { 0 };
            rem[i] = lo | hi;
        }
    }

    (BigUint::from_vec(q), BigUint::from_vec(rem))
}

#[inline]
fn cmp_slices(a: &[u64], b: &[u64]) -> Ordering {
    if a.len() != b.len() {
        return a.len().cmp(&b.len());
    }
    for i in (0..a.len()).rev() {
        match a[i].cmp(&b[i]) {
            Ordering::Equal => continue,
            ord => return ord,
        }
    }
    Ordering::Equal
}

/// Fast hardware Euclidean GCD for `u64`.
#[inline]
pub fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// Fast binary Stein GCD for `u128` with immediate `u64` fast path (zero `u128` divisions).
#[inline]
pub fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    if (a | b) <= u64::MAX as u128 {
        return gcd_u64(a as u64, b as u64) as u128;
    }
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 {
            return a << shift;
        }
        if (a | b) <= u64::MAX as u128 {
            return (gcd_u64(a as u64, b as u64) as u128) << shift;
        }
    }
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
            return if self.neg {
                Ordering::Less
            } else {
                Ordering::Greater
            };
        }
        if self.is_zero() {
            return if other.is_zero() {
                Ordering::Equal
            } else {
                Ordering::Less
            };
        }
        if other.is_zero() {
            return Ordering::Greater;
        }
        let ord = if self.den == other.den {
            self.num.cmp_val(&other.num)
        } else {
            let b1 = self.num.bits() + other.den.bits();
            let b2 = other.num.bits() + self.den.bits();
            if b1 >= b2 + 2 {
                Ordering::Greater
            } else if b2 >= b1 + 2 {
                Ordering::Less
            } else {
                let lhs = self.num.mul(&other.den);
                let rhs = other.num.mul(&self.den);
                lhs.cmp_val(&rhs)
            }
        };
        if self.neg { ord.reverse() } else { ord }
    }
}

impl PartialOrd for BigRat {
    #[inline]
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

    #[inline]
    pub fn half() -> Self {
        Self {
            neg: false,
            num: BigUint::one(),
            den: BigUint::from_u64(2),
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
        if du == 1 {
            return Self {
                neg,
                num: BigUint::from_u128(nu),
                den: BigUint::one(),
            };
        }
        let g = gcd_u128(nu, du);
        if g == 1 {
            Self {
                neg,
                num: BigUint::from_u128(nu),
                den: BigUint::from_u128(du),
            }
        } else if (nu | du) <= u64::MAX as u128 {
            let g64 = g as u64;
            Self {
                neg,
                num: BigUint::from_u64((nu as u64) / g64),
                den: BigUint::from_u64((du as u64) / g64),
            }
        } else {
            Self {
                neg,
                num: BigUint::from_u128(nu / g),
                den: BigUint::from_u128(du / g),
            }
        }
    }

    #[inline]
    pub fn from_int(n: i128) -> Self {
        if n == 0 {
            Self::zero()
        } else {
            Self {
                neg: n < 0,
                num: BigUint::from_u128(n.unsigned_abs()),
                den: BigUint::one(),
            }
        }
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

    #[inline]
    pub fn is_neg(&self) -> bool {
        self.neg && !self.num.is_zero()
    }

    #[inline]
    pub fn is_nonneg(&self) -> bool {
        !self.neg || self.num.is_zero()
    }

    #[allow(dead_code)]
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

    fn add_parts(&self, other_neg: bool, other_num: &BigUint, other_den: &BigUint) -> Self {
        if self.is_zero() {
            if other_num.is_zero() {
                return Self::zero();
            }
            return Self {
                neg: other_neg,
                num: other_num.clone(),
                den: other_den.clone(),
            };
        }
        if other_num.is_zero() {
            return self.clone();
        }
        if self.den == *other_den {
            let (neg, mag) = signed_add(self.neg, &self.num, other_neg, other_num);
            return Self::from_big(neg, mag, self.den.clone());
        }
        if self.den.is_one() {
            let a = self.num.mul(other_den);
            let (neg, mag) = signed_add(self.neg, &a, other_neg, other_num);
            if mag.is_zero() {
                return Self::zero();
            }
            return Self {
                neg,
                num: mag,
                den: other_den.clone(),
            };
        }
        if other_den.is_one() {
            let b = other_num.mul(&self.den);
            let (neg, mag) = signed_add(self.neg, &self.num, other_neg, &b);
            if mag.is_zero() {
                return Self::zero();
            }
            return Self {
                neg,
                num: mag,
                den: self.den.clone(),
            };
        }
        // Knuth rational addition (TAOCP 4.5.1):
        let g = self.den.gcd(other_den);
        if g.is_one() {
            let a = self.num.mul(other_den);
            let b = other_num.mul(&self.den);
            let (neg, mag) = signed_add(self.neg, &a, other_neg, &b);
            if mag.is_zero() {
                return Self::zero();
            }
            // Already reduced since gcd(den1, den2) == 1
            Self {
                neg,
                num: mag,
                den: self.den.mul(other_den),
            }
        } else {
            let (d1, _) = self.den.div_rem(&g);
            let (d2, _) = other_den.div_rem(&g);
            let a = self.num.mul(&d2);
            let b = other_num.mul(&d1);
            let (neg, mag) = signed_add(self.neg, &a, other_neg, &b);
            if mag.is_zero() {
                return Self::zero();
            }
            let g2 = mag.gcd(&g);
            if g2.is_one() {
                Self {
                    neg,
                    num: mag,
                    den: self.den.mul(&d2),
                }
            } else {
                let (num, _) = mag.div_rem(&g2);
                let (den_part, _) = self.den.div_rem(&g2);
                Self {
                    neg,
                    num,
                    den: den_part.mul(&d2),
                }
            }
        }
    }

    #[inline]
    pub fn add(&self, other: &Self) -> Self {
        self.add_parts(other.neg, &other.num, &other.den)
    }

    #[inline]
    pub fn sub(&self, other: &Self) -> Self {
        self.add_parts(!other.neg, &other.num, &other.den)
    }

    fn mul_parts(&self, other_neg: bool, other_num: &BigUint, other_den: &BigUint) -> Self {
        if self.is_zero() || other_num.is_zero() {
            return Self::zero();
        }
        let neg = self.neg ^ other_neg;
        if self.den.is_one() && other_den.is_one() {
            return Self {
                neg,
                num: self.num.mul(other_num),
                den: BigUint::one(),
            };
        }
        let g1 = if other_den.is_one() {
            BigUint::one()
        } else {
            self.num.gcd(other_den)
        };
        let g2 = if self.den.is_one() {
            BigUint::one()
        } else {
            other_num.gcd(&self.den)
        };
        let (n1, d2) = if g1.is_one() {
            (None, None)
        } else {
            (
                Some(self.num.div_rem(&g1).0),
                Some(other_den.div_rem(&g1).0),
            )
        };
        let (n2, d1) = if g2.is_one() {
            (None, None)
        } else {
            (
                Some(other_num.div_rem(&g2).0),
                Some(self.den.div_rem(&g2).0),
            )
        };
        let n1_ref = n1.as_ref().unwrap_or(&self.num);
        let n2_ref = n2.as_ref().unwrap_or(other_num);
        let d1_ref = d1.as_ref().unwrap_or(&self.den);
        let d2_ref = d2.as_ref().unwrap_or(other_den);
        Self {
            neg,
            num: n1_ref.mul(n2_ref),
            den: d1_ref.mul(d2_ref),
        }
    }

    #[inline]
    pub fn mul(&self, other: &Self) -> Self {
        self.mul_parts(other.neg, &other.num, &other.den)
    }

    #[inline]
    pub fn sq(&self) -> Self {
        if self.is_zero() {
            return Self::zero();
        }
        // self is reduced => gcd(num^2, den^2) = 1
        Self {
            neg: false,
            num: self.num.sqr(),
            den: self.den.sqr(),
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

    #[inline]
    pub fn div(&self, other: &Self) -> Self {
        assert!(!other.is_zero(), "division by zero");
        self.mul_parts(other.neg, &other.den, &other.num)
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
        if let (Some(n), Some(d)) = (self.num.to_u64(), self.den.to_u64()) {
            let val = (n as f64) / (d as f64);
            return if self.neg { -val } else { val };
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
        if self.den.is_one() {
            return self.num.clone();
        }
        self.num.div_rem(&self.den).0
    }

    /// Exact Stern-Brocot continued-fraction simplest rational in `[lo, hi]` (`0 <= lo <= hi`).
    /// Operates directly on `(BigUint, BigUint)` pairs with zero intermediate GCDs.
    pub fn simplest_in_interval(lo: &Self, hi: &Self) -> Self {
        assert!(!lo.neg && lo <= hi, "invalid interval [{}, {}]", lo, hi);
        if lo == hi {
            return lo.clone();
        }
        Self::simplest_in_interval_raw(&lo.num, &lo.den, &hi.num, &hi.den)
    }

    /// Exact Stern-Brocot simplest rational in `[lo_n/lo_d, hi_n/hi_d]` without requiring inputs to be reduced.
    pub fn simplest_in_interval_raw(
        lo_n: &BigUint,
        lo_d: &BigUint,
        hi_n: &BigUint,
        hi_d: &BigUint,
    ) -> Self {
        let mut ops: Vec<BigUint> = Vec::new();
        let mut xn = lo_n.clone();
        let mut xd = lo_d.clone();
        let mut yn = hi_n.clone();
        let mut yd = hi_d.clone();
        let (mut res_n, mut res_d) = loop {
            let (ix, rx) = xn.div_rem(&xd);
            if rx.is_zero() {
                break (ix, BigUint::one());
            }
            let (iy, ry) = yn.div_rem(&yd);
            if ix < iy {
                let mut res = ix;
                res.add_u64_assign(1);
                break (res, BigUint::one());
            }
            ops.push(ix);
            // nx = 1 / (y - ix) = yd / ry; ny = 1 / (x - ix) = xd / rx
            xn = yd;
            let old_xd = xd;
            xd = ry;
            yn = old_xd;
            yd = rx;
        };
        for ix in ops.into_iter().rev() {
            // res = ix + 1 / (res_n / res_d) = (ix * res_n + res_d) / res_n
            let next_n = ix.mul(&res_n).add(&res_d);
            res_d = res_n;
            res_n = next_n;
        }
        // Convergents of a continued fraction are always coprime!
        if res_n.is_zero() {
            Self::zero()
        } else {
            Self {
                neg: false,
                num: res_n,
                den: res_d,
            }
        }
    }

    #[allow(dead_code)]
    pub fn signed_num_string(&self) -> String {
        if self.is_zero() {
            "0".to_string()
        } else if self.neg {
            format!("-{}", self.num.to_dec_string())
        } else {
            self.num.to_dec_string()
        }
    }

    pub fn parse_str(s: &str) -> Result<Self, String> {
        let s = s.trim();
        if s.is_empty() {
            return Err("empty rational string".to_string());
        }
        let (neg, rest) = if let Some(r) = s.strip_prefix('-') {
            (true, r.trim())
        } else {
            (false, s)
        };
        if let Some((n_str, d_str)) = rest.split_once('/') {
            let num = BigUint::from_str_dec(n_str.trim())?;
            let den = BigUint::from_str_dec(d_str.trim())?;
            if den.is_zero() {
                return Err(format!("zero denominator in '{}'", s));
            }
            Ok(Self::from_big(neg, num, den))
        } else if let Some((int_str, frac_str)) = rest.split_once('.') {
            let frac_s = frac_str.trim();
            let int_s = int_str.trim();
            let combined = format!("{}{}", if int_s.is_empty() { "0" } else { int_s }, frac_s);
            let num = BigUint::from_str_dec(&combined)?;
            let den = BigUint::from_u64(10).pow(frac_s.len() as u32);
            Ok(Self::from_big(neg, num, den))
        } else {
            let num = BigUint::from_str_dec(rest)?;
            Ok(Self::from_big(neg, num, BigUint::one()))
        }
    }

    pub fn to_lean_str(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        if self.den.is_one() {
            if self.neg {
                format!("(-{} : ℚ)", self.num.to_dec_string())
            } else {
                self.num.to_dec_string()
            }
        } else if self.neg {
            format!(
                "(-{} / {})",
                self.num.to_dec_string(),
                self.den.to_dec_string()
            )
        } else {
            format!(
                "({} / {})",
                self.num.to_dec_string(),
                self.den.to_dec_string()
            )
        }
    }

    pub fn encode_qcert_into(&self, out: &mut Vec<u8>) {
        if self.neg && !self.num.is_zero() {
            out.push(b'-');
        }
        self.num.encode_b64_into(out);
        if !self.den.is_one() {
            out.push(b'/');
            self.den.encode_b64_into(out);
        }
        out.push(b' ');
    }

    pub fn floor_nonneg_i64(&self) -> i64 {
        self.floor_nonneg().to_u64().expect("floor fits u64") as i64
    }

    pub fn ceil_nonneg(&self) -> BigUint {
        assert!(!self.neg, "ceil_nonneg called on negative rational");
        if self.is_zero() {
            return BigUint::zero();
        }
        if self.den.is_one() {
            return self.num.clone();
        }
        let (q, r) = self.num.div_rem(&self.den);
        if r.is_zero() {
            q
        } else {
            let mut q2 = q;
            q2.add_u64_assign(1);
            q2
        }
    }

    pub fn floor_sig(&self, sig: usize) -> Self {
        if !self.is_pos() {
            return Self::zero();
        }
        let qf = self.to_f64();
        if qf <= 0.0 || !qf.is_finite() {
            return Self::zero();
        }
        let exp10 = (qf.log10().floor() as i32) - (sig as i32 - 1);
        if exp10 >= 0 {
            let step = BigUint::from_u64(10).pow(exp10 as u32);
            let denom = self.den.mul(&step);
            let (q, _) = self.num.div_rem(&denom);
            Self::from_big(false, q.mul(&step), BigUint::one())
        } else {
            let den = BigUint::from_u64(10).pow((-exp10) as u32);
            let (q, _) = self.num.mul(&den).div_rem(&self.den);
            Self::from_big(false, q, den)
        }
    }

    pub fn ceil_sig(&self, sig: usize) -> Self {
        if !self.is_pos() {
            return Self::zero();
        }
        let qf = self.to_f64();
        if qf <= 0.0 || !qf.is_finite() {
            let den = BigUint::from_u64(10).pow(sig.max(1) as u32);
            return Self::from_big(false, BigUint::one(), den);
        }
        let exp10 = (qf.log10().floor() as i32) - (sig as i32 - 1);
        if exp10 >= 0 {
            let step = BigUint::from_u64(10).pow(exp10 as u32);
            let denom = self.den.mul(&step);
            let (q, r) = self.num.div_rem(&denom);
            let mut q2 = q;
            if !r.is_zero() {
                q2.add_u64_assign(1);
            }
            Self::from_big(false, q2.mul(&step), BigUint::one())
        } else {
            let den = BigUint::from_u64(10).pow((-exp10) as u32);
            let (q, r) = self.num.mul(&den).div_rem(&self.den);
            let mut q2 = q;
            if !r.is_zero() {
                q2.add_u64_assign(1);
            }
            Self::from_big(false, q2, den)
        }
    }

    pub fn from_f64_floor(v: f64, den: i128) -> Self {
        let num = (v * (den as f64)).floor() as i128;
        Self::from_i128(num, den)
    }

    pub fn from_f64_ceil(v: f64, den: i128) -> Self {
        let num = (v * (den as f64)).ceil() as i128;
        Self::from_i128(num, den)
    }
}

fn signed_add(n1: bool, a: &BigUint, n2: bool, b: &BigUint) -> (bool, BigUint) {
    if n1 == n2 {
        let s = a.add(b);
        if s.is_zero() { (false, s) } else { (n1, s) }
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

#[inline]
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
    let mut borrow: u64 = 0;
    for i in 0..a.len() {
        let bv = *b.get(i).unwrap_or(&0);
        let (d1, b1) = a[i].overflowing_sub(bv);
        let (d2, b2) = d1.overflowing_sub(borrow);
        a[i] = d2;
        borrow = (b1 as u64) + (b2 as u64);
        if i >= b.len() && borrow == 0 {
            break;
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

fn sqr_schoolbook_slices(a: &[u64], out: &mut [u64]) {
    let n = a.len();
    // 1. Off-diagonal products: sum_{i < j} a[i] * a[j] * B^(i+j)
    for i in 0..n {
        let ai = a[i] as u128;
        if ai == 0 {
            continue;
        }
        let mut carry: u128 = 0;
        for j in (i + 1)..n {
            let cur = out[i + j] as u128 + ai * (a[j] as u128) + carry;
            out[i + j] = cur as u64;
            carry = cur >> 64;
        }
        if carry != 0 {
            let cur = out[i + n] as u128 + carry;
            out[i + n] = cur as u64;
            if cur >> 64 != 0 {
                let mut k = i + n + 1;
                let mut c = (cur >> 64) as u64;
                while c != 0 && k < out.len() {
                    let (s, ov) = out[k].overflowing_add(c);
                    out[k] = s;
                    c = ov as u64;
                    k += 1;
                }
            }
        }
    }
    // 2. Double the off-diagonal sum (shift left by 1 bit)
    let mut bit_carry = 0u64;
    for w in out.iter_mut() {
        let next_carry = *w >> 63;
        *w = (*w << 1) | bit_carry;
        bit_carry = next_carry;
    }
    // 3. Add diagonal squares a[i]^2 at 2*i
    let mut carry: u128 = 0;
    for i in 0..n {
        let sq = (a[i] as u128) * (a[i] as u128);
        let s0 = (out[2 * i] as u128) + (sq as u64 as u128) + carry;
        out[2 * i] = s0 as u64;
        let s1 = (out[2 * i + 1] as u128) + (sq >> 64) + (s0 >> 64);
        out[2 * i + 1] = s1 as u64;
        carry = s1 >> 64;
    }
    debug_assert_eq!(carry, 0);
}

fn mul_schoolbook_slices(a: &[u64], b: &[u64], out: &mut [u64]) {
    for (i, &ai) in a.iter().enumerate() {
        let a128 = ai as u128;
        if a128 == 0 {
            continue;
        }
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
    let (a0, a1) = if a.len() > split {
        (&a[..split], &a[split..])
    } else {
        (a, &[][..])
    };
    let (b0, b1) = if b.len() > split {
        (&b[..split], &b[split..])
    } else {
        (b, &[][..])
    };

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

    fn stein_gcd_ref(a_in: &BigUint, b_in: &BigUint) -> BigUint {
        if a_in.is_zero() {
            return b_in.clone();
        }
        if b_in.is_zero() {
            return a_in.clone();
        }
        let mut a = a_in.clone();
        let mut b = b_in.clone();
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

    fn lcg(state: &mut u64) -> u64 {
        *state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        *state
    }

    fn rand_big(state: &mut u64, limbs: usize) -> BigUint {
        let mut v = Vec::with_capacity(limbs);
        for _ in 0..limbs {
            v.push(lcg(state));
        }
        BigUint::from_vec(v)
    }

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
    fn test_knuth_div_rem_edge_cases() {
        // Classic Knuth Algorithm D add-back (Step D6) trigger:
        // u = [0, 0, 2^63 - 1, 2^63 - 1] (4 limbs), v = [2^64 - 1, 2^63] (2 limbs)
        let u_d6 = BigUint::from_vec(vec![0, 0, (1u64 << 63) - 1, (1u64 << 63) - 1]);
        let v_d6 = BigUint::from_vec(vec![u64::MAX, 1u64 << 63]);
        let (q, r) = u_d6.div_rem(&v_d6);
        assert_eq!(q.mul(&v_d6).add(&r), u_d6);
        assert!(r < v_d6);

        // u_hi == v_hi case (qhat = u64::MAX clamp)
        let u_eq = BigUint::from_vec(vec![u64::MAX, u64::MAX, 1u64 << 63]);
        let v_eq = BigUint::from_vec(vec![u64::MAX, 1u64 << 63]);
        let (q2, r2) = u_eq.div_rem(&v_eq);
        assert_eq!(q2.mul(&v_eq).add(&r2), u_eq);
        assert!(r2 < v_eq);

        // Exact powers of 2 and 2^64 boundaries across inline/heap boundary (1..=10 limbs)
        let mut st = 0x1234_5678_9abc_def0u64;
        for lu in 1..=12usize {
            for lv in 1..=lu {
                for _ in 0..25 {
                    let u = rand_big(&mut st, lu);
                    let mut v = rand_big(&mut st, lv);
                    if v.is_zero() {
                        v = BigUint::one();
                    }
                    let (q, r) = u.div_rem(&v);
                    assert_eq!(q.mul(&v).add(&r), u, "div_rem mismatch lu={lu} lv={lv}");
                    assert!(r < v, "remainder >= divisor lu={lu} lv={lv}");
                }
            }
        }
    }

    #[test]
    fn test_lehmer_gcd_matches_stein() {
        // u64 / u128 edge cases
        assert_eq!(gcd_u64(0, 42), 42);
        assert_eq!(gcd_u64(42, 0), 42);
        assert_eq!(gcd_u64(u64::MAX, u64::MAX), u64::MAX);
        assert_eq!(gcd_u128(u128::MAX, u128::MAX - 1), 1);
        assert_eq!(gcd_u128(1u128 << 100, 3u128 << 95), 1u128 << 95);

        let mut st = 0xfedc_ba98_7654_3210u64;
        for la in 1..=10usize {
            for lb in 1..=10usize {
                for _ in 0..15 {
                    let a = rand_big(&mut st, la);
                    let b = rand_big(&mut st, lb);
                    let g1 = a.gcd(&b);
                    let g2 = stein_gcd_ref(&a, &b);
                    assert_eq!(g1, g2, "gcd mismatch la={la} lb={lb}");

                    // Also test with large shared factor
                    let f = rand_big(&mut st, 3);
                    let af = a.mul(&f);
                    let bf = b.mul(&f);
                    assert_eq!(af.gcd(&bf), stein_gcd_ref(&af, &bf));
                }
            }
        }

        // Fibonacci-like worst-case Euclidean inputs (small quotients)
        let mut f0 = BigUint::one();
        let mut f1 = BigUint::from_u64(2);
        for _ in 0..400 {
            let f2 = f0.add(&f1);
            f0 = f1;
            f1 = f2;
        }
        assert_eq!(f1.gcd(&f0), BigUint::one());
        let scale = BigUint::from_u64(999_999_937).pow(4);
        assert_eq!(f1.mul(&scale).gcd(&f0.mul(&scale)), scale);
    }

    #[test]
    fn test_bigrat_and_simplest() {
        let lo = BigRat::from_i128(314159, 100000);
        let hi = BigRat::from_i128(314160, 100000);
        let s = BigRat::simplest_in_interval(&lo, &hi);
        assert!(lo <= s && s <= hi);
        assert_eq!(s, BigRat::from_i128(355, 113));
        assert_eq!(factorial_big(22).to_dec_string(), "1124000727777607680000");

        // Test Knuth BigRat add/sub/mul/div/sq/cmp across signs and shared denominators
        let r1 = BigRat::from_i128(7, 12);
        let r2 = BigRat::from_i128(-5, 18);
        assert_eq!(r1.add(&r2), BigRat::from_i128(11, 36));
        assert_eq!(r1.sub(&r2), BigRat::from_i128(31, 36));
        assert_eq!(r1.mul(&r2), BigRat::from_i128(-35, 216));
        assert_eq!(r1.div(&r2), BigRat::from_i128(-21, 10));
        assert_eq!(r2.sq(), BigRat::from_i128(25, 324));
        assert!(r2 < BigRat::zero());
        assert!(BigRat::zero() < r1);
        assert!(r1.add(&BigRat::from_int(3)) == BigRat::from_i128(43, 12));
        assert!(BigRat::from_int(3).add(&r1) == BigRat::from_i128(43, 12));

        // Large-limb BigRat add/sub/cmp
        let big_d = BigUint::from_u64(1_000_000_007).pow(6);
        let a = BigRat::from_big(false, BigUint::from_u64(12345).pow(5), big_d.mul_u64(6));
        let b = BigRat::from_big(false, BigUint::from_u64(54321).pow(5), big_d.mul_u64(10));
        let sum = a.add(&b);
        assert_eq!(sum.sub(&b), a);
        assert_eq!(sum.sub(&a), b);
        assert!(a < sum && b < sum);
    }

    #[test]
    fn test_karatsuba_matches_schoolbook() {
        for &len_a in &[31usize, 32, 47, 64, 129, 257] {
            for &len_b in &[31usize, 32, 65, 190] {
                let la: Vec<u64> = (0..len_a)
                    .map(|i| (i as u64).wrapping_mul(0x9e3779b97f4a7c15) ^ 0x12345)
                    .collect();
                let lb: Vec<u64> = (0..len_b)
                    .map(|i| (i as u64).wrapping_mul(0xbf58476d1ce4e5b9) ^ 0xfedc)
                    .collect();
                let a = BigUint::from_vec(la);
                let b = BigUint::from_vec(lb);
                assert_eq!(a.mul(&b), a.mul_schoolbook(&b));
            }
        }
    }

    #[test]
    fn test_sqr_matches_mul() {
        let mut st = 0xdead_beef_cafe_babeu64;
        for len in 0..=45usize {
            let a = rand_big(&mut st, len);
            assert_eq!(a.sqr(), a.mul(&a), "sqr mismatch len={len}");
        }
        // All-1s limb edge cases (maximum carry propagation)
        for len in [1usize, 2, 3, 4, 5, 16, 39, 40] {
            let a = BigUint::from_vec(vec![u64::MAX; len]);
            assert_eq!(a.sqr(), a.mul(&a), "all-ones sqr mismatch len={len}");
        }
    }
}
