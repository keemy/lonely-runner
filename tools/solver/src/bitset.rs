//! Fixed-width stack-allocated bitsets (`BitSet10`, 640 bits, covering primes up to `p ≤ 1281`).
//! Uses smaller `SmallBitSet<NW>` (`NW ∈ 1..=10`) internally via active word count `nw`,
//! keeping all hot cover-search bitmaps in ARM64/x86_64 registers with zero heap allocation.

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct BitSet {
    pub w: [u64; 10],
}

#[allow(dead_code)]
impl BitSet {
    pub const ZERO: Self = Self { w: [0; 10] };

    #[inline(always)]
    pub fn full(nbits: usize) -> Self {
        debug_assert!(nbits <= 640);
        let mut s = Self::ZERO;
        let full_words = nbits / 64;
        let rem = nbits % 64;
        for i in 0..full_words {
            s.w[i] = u64::MAX;
        }
        if rem > 0 {
            s.w[full_words] = (1u64 << rem) - 1;
        }
        s
    }

    #[inline(always)]
    pub fn set(&mut self, bit: usize) {
        self.w[bit >> 6] |= 1u64 << (bit & 63);
    }

    #[inline(always)]
    pub fn test(&self, bit: usize) -> bool {
        (self.w[bit >> 6] & (1u64 << (bit & 63))) != 0
    }

    #[inline(always)]
    pub fn is_zero(&self, nw: usize) -> bool {
        let mut acc = 0u64;
        for i in 0..nw {
            acc |= self.w[i];
        }
        acc == 0
    }

    #[inline(always)]
    pub fn or(&self, other: &Self, nw: usize) -> Self {
        let mut out = Self::ZERO;
        for i in 0..nw {
            out.w[i] = self.w[i] | other.w[i];
        }
        out
    }

    #[inline(always)]
    pub fn and_not(&self, other: &Self, nw: usize) -> Self {
        let mut out = Self::ZERO;
        for i in 0..nw {
            out.w[i] = self.w[i] & !other.w[i];
        }
        out
    }

    /// True iff `self` is a subset of `other` (i.e. `self & !other == 0`).
    #[inline(always)]
    pub fn is_subset_of(&self, other: &Self, nw: usize) -> bool {
        let mut diff = 0u64;
        for i in 0..nw {
            diff |= self.w[i] & !other.w[i];
        }
        diff == 0
    }

    /// Index of the lowest set bit, or `None` if zero.
    #[inline(always)]
    pub fn first_one(&self, nw: usize) -> Option<usize> {
        for i in 0..nw {
            if self.w[i] != 0 {
                return Some((i << 6) + self.w[i].trailing_zeros() as usize);
            }
        }
        None
    }

    /// Index of the lowest bit set in `self` and NOT set in `other`.
    #[inline(always)]
    pub fn first_diff(&self, other: &Self, nw: usize) -> Option<usize> {
        for i in 0..nw {
            let d = self.w[i] & !other.w[i];
            if d != 0 {
                return Some((i << 6) + d.trailing_zeros() as usize);
            }
        }
        None
    }

    /// Popcount of `self & !other`.
    #[inline(always)]
    pub fn count_and_not(&self, other: &Self, nw: usize) -> u32 {
        let mut c = 0u32;
        for i in 0..nw {
            c += (self.w[i] & !other.w[i]).count_ones();
        }
        c
    }

    /// Popcount of `self`.
    #[inline(always)]
    pub fn count_ones(&self, nw: usize) -> u32 {
        let mut c = 0u32;
        for i in 0..nw {
            c += self.w[i].count_ones();
        }
        c
    }
}

/// Compile-time fixed-width bitset (`NW` 64-bit words) so `cover_dfs_fast<NW>` keeps
/// `covered` / `forb` / `uncov` completely in registers and unrolls popcount loops.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SmallBitSet<const NW: usize> {
    pub w: [u64; NW],
}

#[allow(dead_code)]
#[cfg(target_arch = "aarch64")]
#[inline(always)]
unsafe fn neon_sum_popcount_pairs(acc: core::arch::aarch64::uint8x16_t) -> u32 {
    unsafe { core::arch::aarch64::vaddlvq_u8(acc) as u32 }
}

impl<const NW: usize> SmallBitSet<NW> {
    pub const ZERO: Self = Self { w: [0; NW] };

    #[inline(always)]
    pub fn from_bitset(b: &BitSet) -> Self {
        let mut w = [0u64; NW];
        let mut i = 0;
        while i < NW {
            w[i] = b.w[i];
            i += 1;
        }
        Self { w }
    }

    #[inline(always)]
    pub fn set(&mut self, bit: usize) {
        self.w[bit >> 6] |= 1u64 << (bit & 63);
    }

    #[inline(always)]
    pub fn test(&self, bit: usize) -> bool {
        (self.w[bit >> 6] & (1u64 << (bit & 63))) != 0
    }

    #[inline(always)]
    pub fn or_bitset(&self, other: &BitSet) -> Self {
        let mut w = [0u64; NW];
        let mut i = 0;
        while i < NW {
            w[i] = self.w[i] | other.w[i];
            i += 1;
        }
        Self { w }
    }

    #[inline(always)]
    pub fn and_bitset(&self, other: &BitSet) -> Self {
        let mut w = [0u64; NW];
        let mut i = 0;
        while i < NW {
            w[i] = self.w[i] & other.w[i];
            i += 1;
        }
        Self { w }
    }

    #[inline(always)]
    pub fn and_not_from_bitset(full: &BitSet, covered: &Self) -> Self {
        let mut w = [0u64; NW];
        let mut i = 0;
        while i < NW {
            w[i] = full.w[i] & !covered.w[i];
            i += 1;
        }
        Self { w }
    }

    #[inline(always)]
    pub fn is_subset_of_bitset(&self, other: &BitSet) -> bool {
        #[cfg(target_arch = "aarch64")]
        if NW >= 2 {
            use core::arch::aarch64::*;
            unsafe {
                let mut acc = vdupq_n_u64(0);
                let pairs = NW & !1;
                let mut i = 0;
                while i < pairs {
                    let a = vld1q_u64(self.w.as_ptr().add(i));
                    let b = vld1q_u64(other.w.as_ptr().add(i));
                    acc = vorrq_u64(acc, vbicq_u64(a, b));
                    i += 2;
                }
                let mut diff = vgetq_lane_u64::<0>(acc) | vgetq_lane_u64::<1>(acc);
                if (NW & 1) != 0 {
                    diff |= self.w[NW - 1] & !other.w[NW - 1];
                }
                return diff == 0;
            }
        }
        let mut diff = 0u64;
        let mut i = 0;
        while i < NW {
            diff |= self.w[i] & !other.w[i];
            i += 1;
        }
        diff == 0
    }

    #[inline(always)]
    pub fn is_eq_bitset(&self, other: &BitSet) -> bool {
        let mut diff = 0u64;
        let mut i = 0;
        while i < NW {
            diff |= self.w[i] ^ other.w[i];
            i += 1;
        }
        diff == 0
    }

    #[inline(always)]
    pub fn count_ones(&self) -> u32 {
        #[cfg(target_arch = "aarch64")]
        if NW >= 2 && NW <= 62 {
            use core::arch::aarch64::*;
            unsafe {
                let mut acc = vdupq_n_u8(0);
                let pairs = NW & !1;
                let mut i = 0;
                while i < pairs {
                    let v = vld1q_u64(self.w.as_ptr().add(i));
                    acc = vaddq_u8(acc, vcntq_u8(vreinterpretq_u8_u64(v)));
                    i += 2;
                }
                let mut c = neon_sum_popcount_pairs(acc);
                if (NW & 1) != 0 {
                    c += self.w[NW - 1].count_ones();
                }
                return c;
            }
        }
        let mut c = 0u32;
        let mut i = 0;
        while i < NW {
            c += self.w[i].count_ones();
            i += 1;
        }
        c
    }

    #[inline(always)]
    pub fn count_and_bitset(&self, other: &BitSet) -> u32 {
        #[cfg(target_arch = "aarch64")]
        if NW >= 2 && NW <= 62 {
            use core::arch::aarch64::*;
            unsafe {
                let mut acc = vdupq_n_u8(0);
                let pairs = NW & !1;
                let mut i = 0;
                while i < pairs {
                    let a = vld1q_u64(self.w.as_ptr().add(i));
                    let b = vld1q_u64(other.w.as_ptr().add(i));
                    let prod = vandq_u64(a, b);
                    acc = vaddq_u8(acc, vcntq_u8(vreinterpretq_u8_u64(prod)));
                    i += 2;
                }
                let mut c = neon_sum_popcount_pairs(acc);
                if (NW & 1) != 0 {
                    c += (self.w[NW - 1] & other.w[NW - 1]).count_ones();
                }
                return c;
            }
        }
        let mut c = 0u32;
        let mut i = 0;
        while i < NW {
            c += (self.w[i] & other.w[i]).count_ones();
            i += 1;
        }
        c
    }

    #[inline(always)]
    pub fn count_bitset_and_not(bits: &BitSet, forb: &Self) -> u32 {
        #[cfg(target_arch = "aarch64")]
        if NW >= 2 && NW <= 62 {
            use core::arch::aarch64::*;
            unsafe {
                let mut acc = vdupq_n_u8(0);
                let pairs = NW & !1;
                let mut i = 0;
                while i < pairs {
                    let a = vld1q_u64(bits.w.as_ptr().add(i));
                    let b = vld1q_u64(forb.w.as_ptr().add(i));
                    let diff = vbicq_u64(a, b);
                    acc = vaddq_u8(acc, vcntq_u8(vreinterpretq_u8_u64(diff)));
                    i += 2;
                }
                let mut c = neon_sum_popcount_pairs(acc);
                if (NW & 1) != 0 {
                    c += (bits.w[NW - 1] & !forb.w[NW - 1]).count_ones();
                }
                return c;
            }
        }
        let mut c = 0u32;
        let mut i = 0;
        while i < NW {
            c += (bits.w[i] & !forb.w[i]).count_ones();
            i += 1;
        }
        c
    }

    #[inline(always)]
    pub fn first_diff_from_bitset(full: &BitSet, covered: &Self) -> Option<usize> {
        let mut i = 0;
        while i < NW {
            let d = full.w[i] & !covered.w[i];
            if d != 0 {
                return Some((i << 6) + d.trailing_zeros() as usize);
            }
            i += 1;
        }
        None
    }

    #[inline(always)]
    pub fn is_zero(&self) -> bool {
        #[cfg(target_arch = "aarch64")]
        if NW >= 2 {
            use core::arch::aarch64::*;
            unsafe {
                let mut acc = vdupq_n_u64(0);
                let pairs = NW & !1;
                let mut i = 0;
                while i < pairs {
                    acc = vorrq_u64(acc, vld1q_u64(self.w.as_ptr().add(i)));
                    i += 2;
                }
                let mut any = vgetq_lane_u64::<0>(acc) | vgetq_lane_u64::<1>(acc);
                if (NW & 1) != 0 {
                    any |= self.w[NW - 1];
                }
                return any == 0;
            }
        }
        let mut acc = 0u64;
        let mut i = 0;
        while i < NW {
            acc |= self.w[i];
            i += 1;
        }
        acc == 0
    }

    #[inline(always)]
    pub fn or(&self, other: &Self) -> Self {
        let mut w = [0u64; NW];
        #[cfg(target_arch = "aarch64")]
        if NW >= 2 {
            use core::arch::aarch64::*;
            unsafe {
                let pairs = NW & !1;
                let mut i = 0;
                while i < pairs {
                    let a = vld1q_u64(self.w.as_ptr().add(i));
                    let b = vld1q_u64(other.w.as_ptr().add(i));
                    vst1q_u64(w.as_mut_ptr().add(i), vorrq_u64(a, b));
                    i += 2;
                }
                if (NW & 1) != 0 {
                    w[NW - 1] = self.w[NW - 1] | other.w[NW - 1];
                }
                return Self { w };
            }
        }
        let mut i = 0;
        while i < NW {
            w[i] = self.w[i] | other.w[i];
            i += 1;
        }
        Self { w }
    }

    #[inline(always)]
    pub fn and_not(&self, other: &Self) -> Self {
        let mut w = [0u64; NW];
        #[cfg(target_arch = "aarch64")]
        if NW >= 2 {
            use core::arch::aarch64::*;
            unsafe {
                let pairs = NW & !1;
                let mut i = 0;
                while i < pairs {
                    let a = vld1q_u64(self.w.as_ptr().add(i));
                    let b = vld1q_u64(other.w.as_ptr().add(i));
                    vst1q_u64(w.as_mut_ptr().add(i), vbicq_u64(a, b));
                    i += 2;
                }
                if (NW & 1) != 0 {
                    w[NW - 1] = self.w[NW - 1] & !other.w[NW - 1];
                }
                return Self { w };
            }
        }
        let mut i = 0;
        while i < NW {
            w[i] = self.w[i] & !other.w[i];
            i += 1;
        }
        Self { w }
    }

    #[inline(always)]
    pub fn and_not_bitset(&self, other: &BitSet) -> Self {
        let mut w = [0u64; NW];
        let mut i = 0;
        while i < NW {
            w[i] = self.w[i] & !other.w[i];
            i += 1;
        }
        Self { w }
    }

    #[inline(always)]
    pub fn count_and(&self, other: &Self) -> u32 {
        let mut c = 0u32;
        let mut i = 0;
        while i < NW {
            c += (self.w[i] & other.w[i]).count_ones();
            i += 1;
        }
        c
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn verify_small_nw<const NW: usize>() {
        let mut b1 = BitSet::ZERO;
        let mut b2 = BitSet::ZERO;
        for bit in 0..(NW * 64) {
            if (bit * 7 + 3) % 5 < 2 {
                b1.set(bit);
            }
            if (bit * 11 + 1) % 7 < 3 {
                b2.set(bit);
            }
        }
        let s1 = SmallBitSet::<NW>::from_bitset(&b1);
        let s2 = SmallBitSet::<NW>::from_bitset(&b2);

        let exp_ones: u32 = s1.w.iter().map(|w| w.count_ones()).sum();
        assert_eq!(s1.count_ones(), exp_ones);

        let exp_and: u32 = (0..NW).map(|i| (s1.w[i] & b2.w[i]).count_ones()).sum();
        assert_eq!(s1.count_and_bitset(&b2), exp_and);

        let exp_and_not: u32 = (0..NW).map(|i| (b1.w[i] & !s2.w[i]).count_ones()).sum();
        assert_eq!(SmallBitSet::<NW>::count_bitset_and_not(&b1, &s2), exp_and_not);

        let got_or = s1.or(&s2);
        for i in 0..NW {
            assert_eq!(got_or.w[i], s1.w[i] | s2.w[i]);
        }
        let got_an = s1.and_not(&s2);
        for i in 0..NW {
            assert_eq!(got_an.w[i], s1.w[i] & !s2.w[i]);
        }

        let exp_sub = (0..NW).all(|i| (s1.w[i] & !b2.w[i]) == 0);
        assert_eq!(s1.is_subset_of_bitset(&b2), exp_sub);
        assert!(s1.is_subset_of_bitset(&b1));

        assert!(SmallBitSet::<NW>::ZERO.is_zero());
        assert!(!s1.is_zero());
    }

    #[test]
    fn test_small_bitset_neon_parity() {
        verify_small_nw::<1>();
        verify_small_nw::<2>();
        verify_small_nw::<3>();
        verify_small_nw::<4>();
        verify_small_nw::<5>();
        verify_small_nw::<6>();
        verify_small_nw::<7>();
        verify_small_nw::<8>();
        verify_small_nw::<9>();
        verify_small_nw::<10>();
    }
}
