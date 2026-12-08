//! 256-bit AVX2 (+ BMI1/BMI2/POPCNT/LZCNT, `x86-64-v3`) kernels for `wgain.rs`.
//! Mirrors the ARM64 NEON fast paths in `wgain.rs` with 2× wider 256-bit YMM vectors
//! (`_mm256_shuffle_epi8` processes two 16-runner blocks simultaneously per instruction).

#![allow(clippy::too_many_arguments, unused_unsafe)]

use std::arch::x86_64::*;

use super::{
    BYTE_TO_U16_MASK, COMPRESS_U16X8_TBL, DeltaKind, NIB_TBL_0, NIB_TBL_1, NIB_TBL_2, NIB_TBL_3,
    POPCNT8, WGainScratch, WarmR0Result, compute_probe0_t0,
};
use crate::bitset::SmallBitSet;
use crate::math::{CoverTables, MAX_N};

const POW16: [u16; 16] = [
    1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768,
];
const LANE_LO: [u16; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
const LANE_HI: [u16; 8] = [8, 9, 10, 11, 12, 13, 14, 15];

// ---------------- Low-level AVX2 helpers ----------------

#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn load_pair_128(p0: *const u8, p1: *const u8) -> __m256i {
    unsafe {
        let lo = _mm_loadu_si128(p0 as *const __m128i);
        let hi = _mm_loadu_si128(p1 as *const __m128i);
        _mm256_inserti128_si256(_mm256_castsi128_si256(lo), hi, 1)
    }
}

#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn bcast_lut128(p: *const u8) -> __m256i {
    unsafe { _mm256_broadcastsi128_si256(_mm_loadu_si128(p as *const __m128i)) }
}

/// Zeroes the tail of `blk_max: [u16; 48]` past `n_blks` through the next 16-element
/// AVX2 vector boundary (capped at 48) without ever writing out of bounds.
#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn zero_bmax_tail_avx2(bmax_ptr: *mut u16, n_blks: usize) {
    unsafe {
        if n_blks <= 32 {
            _mm256_storeu_si256(bmax_ptr.add(n_blks) as *mut __m256i, _mm256_setzero_si256());
        } else if n_blks <= 40 {
            let z = _mm_setzero_si128();
            _mm_storeu_si128(bmax_ptr.add(n_blks) as *mut __m128i, z);
            _mm_storeu_si128(bmax_ptr.add(40) as *mut __m128i, z);
        } else {
            let mut i = n_blks;
            while i < 48 {
                *bmax_ptr.add(i) = 0;
                i += 1;
            }
        }
    }
}

/// Converts a 16-lane u16 comparison mask (each lane 0x0000 or 0xFFFF) into a 16-bit bitmask.
#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn movemask_u16x16(m: __m256i) -> u16 {
    unsafe {
        let lo = _mm256_castsi256_si128(m);
        let hi = _mm256_extracti128_si256::<1>(m);
        _mm_movemask_epi8(_mm_packs_epi16(lo, hi)) as u16
    }
}

/// Expands a 16-bit mask into 16 u16 lanes (0xFFFF where bit is set, 0x0000 where clear).
#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn expand_mask16(avail16: u16, v_pow16: __m256i) -> __m256i {
    unsafe {
        let am = _mm256_set1_epi16(avail16 as i16);
        _mm256_cmpeq_epi16(_mm256_and_si256(am, v_pow16), v_pow16)
    }
}

/// Horizontal unsigned u16 max of 16 lanes in a __m256i.
#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn hmax_epu16_256(v: __m256i) -> u16 {
    unsafe {
        let lo = _mm256_castsi256_si128(v);
        let hi = _mm256_extracti128_si256::<1>(v);
        let m8 = _mm_max_epu16(lo, hi);
        let all_ff = _mm_cmpeq_epi32(m8, m8);
        let inv = _mm_xor_si128(m8, all_ff);
        (_mm_extract_epi16::<0>(_mm_minpos_epu16(inv)) as u16) ^ 0xFFFF
    }
}

/// Horizontal unsigned u16 max of 8 lanes in a __m128i.
#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn hmax_epu16_128(v: __m128i) -> u16 {
    unsafe {
        let all_ff = _mm_cmpeq_epi32(v, v);
        let inv = _mm_xor_si128(v, all_ff);
        (_mm_extract_epi16::<0>(_mm_minpos_epu16(inv)) as u16) ^ 0xFFFF
    }
}

/// Horizontal unsigned u16 min of 16 lanes in a __m256i.
#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn hmin_epu16_256(v: __m256i) -> u16 {
    unsafe {
        let lo = _mm256_castsi256_si128(v);
        let hi = _mm256_extracti128_si256::<1>(v);
        let m8 = _mm_min_epu16(lo, hi);
        _mm_extract_epi16::<0>(_mm_minpos_epu16(m8)) as u16
    }
}

/// Horizontal unsigned u32 sum of 8 lanes in a __m256i -> u64.
#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn hsum_u32_256(v: __m256i) -> u64 {
    unsafe {
        let lo = _mm256_castsi256_si128(v);
        let hi = _mm256_extracti128_si256::<1>(v);
        let s4 = _mm_add_epi32(lo, hi);
        let mut tmp = [0u32; 4];
        _mm_storeu_si128(tmp.as_mut_ptr() as *mut __m128i, s4);
        (tmp[0] as u64) + (tmp[1] as u64) + (tmp[2] as u64) + (tmp[3] as u64)
    }
}

/// Unsigned u16 a >= b mask (0xFFFF / 0x0000 per lane).
#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn cmpge_epu16_256(a: __m256i, b: __m256i) -> __m256i {
    unsafe { _mm256_cmpeq_epi16(_mm256_max_epu16(a, b), a) }
}

/// Unsigned u16 a > b mask (0xFFFF / 0x0000 per lane).
#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn cmpgt_epu16_256(a: __m256i, b: __m256i) -> __m256i {
    unsafe {
        let sign = _mm256_set1_epi16(i16::MIN);
        _mm256_cmpgt_epi16(_mm256_xor_si256(a, sign), _mm256_xor_si256(b, sign))
    }
}

// ---------------- LUT builders ----------------

#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
pub(super) unsafe fn build_nib_lut_avx2(
    w0: u16,
    w1: u16,
    w2: u16,
    w3: u16,
    lo: &mut [u8; 16],
    hi: &mut [u8; 16],
) {
    unsafe {
        let w01 = w0.wrapping_add(w1);
        let base: [u16; 8] = [
            0,
            w0,
            w1,
            w01,
            w2,
            w0.wrapping_add(w2),
            w1.wrapping_add(w2),
            w01.wrapping_add(w2),
        ];
        let v_lo = _mm_loadu_si128(base.as_ptr() as *const __m128i);
        let v_hi = _mm_add_epi16(v_lo, _mm_set1_epi16(w3 as i16));
        let mask_ff = _mm_set1_epi16(0x00FF);
        let b_lo = _mm_packus_epi16(_mm_and_si128(v_lo, mask_ff), _mm_and_si128(v_hi, mask_ff));
        let b_hi = _mm_packus_epi16(_mm_srli_epi16::<8>(v_lo), _mm_srli_epi16::<8>(v_hi));
        _mm_storeu_si128(lo.as_mut_ptr() as *mut __m128i, b_lo);
        _mm_storeu_si128(hi.as_mut_ptr() as *mut __m128i, b_hi);
    }
}

#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
pub(super) unsafe fn build_nib_lut_u8_avx2(w0: u8, w1: u8, w2: u8, w3: u8, dst: &mut [u8; 16]) {
    unsafe {
        let w01 = w0.wrapping_add(w1);
        let base: [u8; 16] = [
            0,
            w0,
            w1,
            w01,
            w2,
            w0.wrapping_add(w2),
            w1.wrapping_add(w2),
            w01.wrapping_add(w2),
            0,
            w0,
            w1,
            w01,
            w2,
            w0.wrapping_add(w2),
            w1.wrapping_add(w2),
            w01.wrapping_add(w2),
        ];
        let v = _mm_loadu_si128(base.as_ptr() as *const __m128i);
        let add_hi = _mm_setr_epi8(
            0, 0, 0, 0, 0, 0, 0, 0,
            w3 as i8, w3 as i8, w3 as i8, w3 as i8,
            w3 as i8, w3 as i8, w3 as i8, w3 as i8,
        );
        _mm_storeu_si128(dst.as_mut_ptr() as *mut __m128i, _mm_add_epi8(v, add_hi));
    }
}

/// Builds two 16-byte 8-bit nibble LUTs simultaneously from 8 × u16/i16 values in `v8`
/// using 256-bit `_mm256_shuffle_epi8` (lane 0 = lut0, lane 1 = lut1).
#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
pub(super) unsafe fn build_luts_pair_8bit_avx2(
    v8: __m128i,
    t0: __m256i,
    t1: __m256i,
    t2: __m256i,
    t3: __m256i,
) -> (__m128i, __m128i) {
    unsafe {
        let mask_ff = _mm_set1_epi16(0x00FF);
        let b8 = _mm_packus_epi16(_mm_and_si128(v8, mask_ff), _mm_setzero_si128());
        let b_hi = _mm_srli_si128::<4>(b8);
        let b_both = _mm256_inserti128_si256(_mm256_castsi128_si256(b8), b_hi, 1);
        let s01 = _mm256_add_epi8(
            _mm256_shuffle_epi8(b_both, t0),
            _mm256_shuffle_epi8(b_both, t1),
        );
        let s23 = _mm256_add_epi8(
            _mm256_shuffle_epi8(b_both, t2),
            _mm256_shuffle_epi8(b_both, t3),
        );
        let luts = _mm256_add_epi8(s01, s23);
        (
            _mm256_castsi256_si128(luts),
            _mm256_extracti128_si256::<1>(luts),
        )
    }
}

/// Builds a 16-entry LUT from 4 u16 values packed in the low 64 bits of `v4`.
/// Returns `true` if sum > 255 (16-bit LUT stored into `lo` and `hi`), else `false` (only `lo`).
#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn build_nib_lut_from_lo4_avx2(v4: __m128i, lo: *mut u8, hi: *mut u8) -> bool {
    unsafe {
        let w0 = _mm_extract_epi16::<0>(v4) as u16;
        let w1 = _mm_extract_epi16::<1>(v4) as u16;
        let w2 = _mm_extract_epi16::<2>(v4) as u16;
        let w3 = _mm_extract_epi16::<3>(v4) as u16;
        let sum4 = (w0 as u32) + (w1 as u32) + (w2 as u32) + (w3 as u32);
        let w01 = w0.wrapping_add(w1);
        let base: [u16; 8] = [
            0,
            w0,
            w1,
            w01,
            w2,
            w0.wrapping_add(w2),
            w1.wrapping_add(w2),
            w01.wrapping_add(w2),
        ];
        let v_lo = _mm_loadu_si128(base.as_ptr() as *const __m128i);
        let v_hi = _mm_add_epi16(v_lo, _mm_set1_epi16(w3 as i16));
        let mask_ff = _mm_set1_epi16(0x00FF);
        let b_lo = _mm_packus_epi16(_mm_and_si128(v_lo, mask_ff), _mm_and_si128(v_hi, mask_ff));
        _mm_storeu_si128(lo as *mut __m128i, b_lo);
        if sum4 > 255 {
            let b_hi = _mm_packus_epi16(_mm_srli_epi16::<8>(v_lo), _mm_srli_epi16::<8>(v_hi));
            _mm_storeu_si128(hi as *mut __m128i, b_hi);
            true
        } else {
            false
        }
    }
}

#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn build_nib_lut_2way_lo4_avx2(
    v4: __m128i,
    lo_u8: *mut u8,
    lo_u16: *mut u8,
    hi_u16: *mut u8,
) -> bool {
    unsafe {
        let w0 = _mm_extract_epi16::<0>(v4) as u16;
        let w1 = _mm_extract_epi16::<1>(v4) as u16;
        let w2 = _mm_extract_epi16::<2>(v4) as u16;
        let w3 = _mm_extract_epi16::<3>(v4) as u16;
        let sum4 = (w0 as u32) + (w1 as u32) + (w2 as u32) + (w3 as u32);
        let w01 = w0.wrapping_add(w1);
        let base: [u16; 8] = [
            0,
            w0,
            w1,
            w01,
            w2,
            w0.wrapping_add(w2),
            w1.wrapping_add(w2),
            w01.wrapping_add(w2),
        ];
        let v_lo = _mm_loadu_si128(base.as_ptr() as *const __m128i);
        let v_hi = _mm_add_epi16(v_lo, _mm_set1_epi16(w3 as i16));
        let mask_ff = _mm_set1_epi16(0x00FF);
        let b_lo = _mm_packus_epi16(_mm_and_si128(v_lo, mask_ff), _mm_and_si128(v_hi, mask_ff));
        if sum4 <= 255 {
            _mm_storeu_si128(lo_u8 as *mut __m128i, b_lo);
            false
        } else {
            let b_hi = _mm_packus_epi16(_mm_srli_epi16::<8>(v_lo), _mm_srli_epi16::<8>(v_hi));
            _mm_storeu_si128(lo_u16 as *mut __m128i, b_lo);
            _mm_storeu_si128(hi_u16 as *mut __m128i, b_hi);
            true
        }
    }
}

#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
pub(super) unsafe fn build_delta_lut_2way_lo4_avx2(
    d4: __m128i,
    lo_d8: *mut u8,
    lo_d16: *mut u8,
    hi_d16: *mut u8,
) -> bool {
    unsafe {
        let d0 = _mm_extract_epi16::<0>(d4) as i16;
        let d1 = _mm_extract_epi16::<1>(d4) as i16;
        let d2 = _mm_extract_epi16::<2>(d4) as i16;
        let d3 = _mm_extract_epi16::<3>(d4) as i16;
        let abs_sum = (d0.unsigned_abs() as u32)
            + (d1.unsigned_abs() as u32)
            + (d2.unsigned_abs() as u32)
            + (d3.unsigned_abs() as u32);
        let d01 = d0.wrapping_add(d1);
        let base: [i16; 8] = [
            0,
            d0,
            d1,
            d01,
            d2,
            d0.wrapping_add(d2),
            d1.wrapping_add(d2),
            d01.wrapping_add(d2),
        ];
        let v_lo = _mm_loadu_si128(base.as_ptr() as *const __m128i);
        let v_hi = _mm_add_epi16(v_lo, _mm_set1_epi16(d3));
        let mask_ff = _mm_set1_epi16(0x00FF);
        let b_lo = _mm_packus_epi16(_mm_and_si128(v_lo, mask_ff), _mm_and_si128(v_hi, mask_ff));
        if abs_sum <= 127 {
            _mm_storeu_si128(lo_d8 as *mut __m128i, b_lo);
            false
        } else {
            let b_hi = _mm_packus_epi16(_mm_srli_epi16::<8>(v_lo), _mm_srli_epi16::<8>(v_hi));
            _mm_storeu_si128(lo_d16 as *mut __m128i, b_lo);
            _mm_storeu_si128(hi_d16 as *mut __m128i, b_hi);
            true
        }
    }
}

// ---------------- Pattern-table Gain Evaluators (256-bit AVX2) ----------------

#[cfg_attr(target_feature = "avx2", inline)]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
pub(super) unsafe fn eval_gains_pattab_avx2(
    mask_nibs: &[u8],
    n_v_pad: usize,
    active_nibs: &[u16],
    lut_lo: &[[u8; 16]],
    lut_hi: &[[u8; 16]],
    active_blks: &[u16],
    active_blk_masks: &[u16],
    gains_u16: &mut [u16; 656],
) {
    unsafe {
        let n_act = active_nibs.len();
        let mut row_offs = [0usize; 160];
        for a in 0..n_act {
            *row_offs.get_unchecked_mut(a) = (*active_nibs.get_unchecked(a) as usize) * n_v_pad;
        }
        let nb = active_blks.len();
        let mask_ptr = mask_nibs.as_ptr();
        let out_ptr = gains_u16.as_mut_ptr();
        let v_pow16 = _mm256_loadu_si256(POW16.as_ptr() as *const __m256i);

        let mut bi = 0usize;
        while bi + 3 < nb {
            let base0 = (*active_blks.get_unchecked(bi) as usize) << 4;
            let base1 = (*active_blks.get_unchecked(bi + 1) as usize) << 4;
            let base2 = (*active_blks.get_unchecked(bi + 2) as usize) << 4;
            let base3 = (*active_blks.get_unchecked(bi + 3) as usize) << 4;
            let mut acc01_lo = _mm256_setzero_si256();
            let mut acc01_hi = _mm256_setzero_si256();
            let mut acc23_lo = _mm256_setzero_si256();
            let mut acc23_hi = _mm256_setzero_si256();
            for a in 0..n_act {
                let tlo = bcast_lut128(lut_lo.get_unchecked(a).as_ptr());
                let thi = bcast_lut128(lut_hi.get_unchecked(a).as_ptr());
                let row = mask_ptr.add(*row_offs.get_unchecked(a));
                let idx01 = load_pair_128(row.add(base0), row.add(base1));
                let idx23 = load_pair_128(row.add(base2), row.add(base3));
                let lo01 = _mm256_shuffle_epi8(tlo, idx01);
                let hi01 = _mm256_shuffle_epi8(thi, idx01);
                let lo23 = _mm256_shuffle_epi8(tlo, idx23);
                let hi23 = _mm256_shuffle_epi8(thi, idx23);
                acc01_lo = _mm256_add_epi16(acc01_lo, _mm256_unpacklo_epi8(lo01, hi01));
                acc01_hi = _mm256_add_epi16(acc01_hi, _mm256_unpackhi_epi8(lo01, hi01));
                acc23_lo = _mm256_add_epi16(acc23_lo, _mm256_unpacklo_epi8(lo23, hi23));
                acc23_hi = _mm256_add_epi16(acc23_hi, _mm256_unpackhi_epi8(lo23, hi23));
            }
            let g0 = _mm256_and_si256(
                _mm256_permute2x128_si256::<0x20>(acc01_lo, acc01_hi),
                expand_mask16(*active_blk_masks.get_unchecked(bi), v_pow16),
            );
            let g1 = _mm256_and_si256(
                _mm256_permute2x128_si256::<0x31>(acc01_lo, acc01_hi),
                expand_mask16(*active_blk_masks.get_unchecked(bi + 1), v_pow16),
            );
            let g2 = _mm256_and_si256(
                _mm256_permute2x128_si256::<0x20>(acc23_lo, acc23_hi),
                expand_mask16(*active_blk_masks.get_unchecked(bi + 2), v_pow16),
            );
            let g3 = _mm256_and_si256(
                _mm256_permute2x128_si256::<0x31>(acc23_lo, acc23_hi),
                expand_mask16(*active_blk_masks.get_unchecked(bi + 3), v_pow16),
            );
            _mm256_storeu_si256(out_ptr.add(base0) as *mut __m256i, g0);
            _mm256_storeu_si256(out_ptr.add(base1) as *mut __m256i, g1);
            _mm256_storeu_si256(out_ptr.add(base2) as *mut __m256i, g2);
            _mm256_storeu_si256(out_ptr.add(base3) as *mut __m256i, g3);
            bi += 4;
        }
        while bi + 1 < nb {
            let base0 = (*active_blks.get_unchecked(bi) as usize) << 4;
            let base1 = (*active_blks.get_unchecked(bi + 1) as usize) << 4;
            let mut acc01_lo = _mm256_setzero_si256();
            let mut acc01_hi = _mm256_setzero_si256();
            for a in 0..n_act {
                let tlo = bcast_lut128(lut_lo.get_unchecked(a).as_ptr());
                let thi = bcast_lut128(lut_hi.get_unchecked(a).as_ptr());
                let row = mask_ptr.add(*row_offs.get_unchecked(a));
                let idx01 = load_pair_128(row.add(base0), row.add(base1));
                let lo01 = _mm256_shuffle_epi8(tlo, idx01);
                let hi01 = _mm256_shuffle_epi8(thi, idx01);
                acc01_lo = _mm256_add_epi16(acc01_lo, _mm256_unpacklo_epi8(lo01, hi01));
                acc01_hi = _mm256_add_epi16(acc01_hi, _mm256_unpackhi_epi8(lo01, hi01));
            }
            let g0 = _mm256_and_si256(
                _mm256_permute2x128_si256::<0x20>(acc01_lo, acc01_hi),
                expand_mask16(*active_blk_masks.get_unchecked(bi), v_pow16),
            );
            let g1 = _mm256_and_si256(
                _mm256_permute2x128_si256::<0x31>(acc01_lo, acc01_hi),
                expand_mask16(*active_blk_masks.get_unchecked(bi + 1), v_pow16),
            );
            _mm256_storeu_si256(out_ptr.add(base0) as *mut __m256i, g0);
            _mm256_storeu_si256(out_ptr.add(base1) as *mut __m256i, g1);
            bi += 2;
        }
        if bi < nb {
            let base0 = (*active_blks.get_unchecked(bi) as usize) << 4;
            let mut acc_lo = _mm_setzero_si128();
            let mut acc_hi = _mm_setzero_si128();
            for a in 0..n_act {
                let tlo = _mm_loadu_si128(lut_lo.get_unchecked(a).as_ptr() as *const __m128i);
                let thi = _mm_loadu_si128(lut_hi.get_unchecked(a).as_ptr() as *const __m128i);
                let row = mask_ptr.add(*row_offs.get_unchecked(a));
                let idx0 = _mm_loadu_si128(row.add(base0) as *const __m128i);
                let lo0 = _mm_shuffle_epi8(tlo, idx0);
                let hi0 = _mm_shuffle_epi8(thi, idx0);
                acc_lo = _mm_add_epi16(acc_lo, _mm_unpacklo_epi8(lo0, hi0));
                acc_hi = _mm_add_epi16(acc_hi, _mm_unpackhi_epi8(lo0, hi0));
            }
            let acc = _mm256_inserti128_si256(_mm256_castsi128_si256(acc_lo), acc_hi, 1);
            let g0 = _mm256_and_si256(
                acc,
                expand_mask16(*active_blk_masks.get_unchecked(bi), v_pow16),
            );
            _mm256_storeu_si256(out_ptr.add(base0) as *mut __m256i, g0);
        }
    }
}

#[cfg_attr(target_feature = "avx2", inline)]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
pub(super) unsafe fn eval_gains_pattab_u8_avx2(
    mask_nibs: &[u8],
    n_v_pad: usize,
    active_nibs: &[u16],
    lut_u8: &[[u8; 16]],
    active_blks: &[u16],
    active_blk_masks: &[u16],
    gains_u16: &mut [u16; 656],
) {
    unsafe {
        let n_act = active_nibs.len();
        let mut row_offs = [0usize; 160];
        for a in 0..n_act {
            *row_offs.get_unchecked_mut(a) = (*active_nibs.get_unchecked(a) as usize) * n_v_pad;
        }
        let nb = active_blks.len();
        let mask_ptr = mask_nibs.as_ptr();
        let out_ptr = gains_u16.as_mut_ptr();
        let v_pow16 = _mm256_loadu_si256(POW16.as_ptr() as *const __m256i);

        let mut bi = 0usize;
        while bi + 5 < nb {
            let base0 = (*active_blks.get_unchecked(bi) as usize) << 4;
            let base1 = (*active_blks.get_unchecked(bi + 1) as usize) << 4;
            let base2 = (*active_blks.get_unchecked(bi + 2) as usize) << 4;
            let base3 = (*active_blks.get_unchecked(bi + 3) as usize) << 4;
            let base4 = (*active_blks.get_unchecked(bi + 4) as usize) << 4;
            let base5 = (*active_blks.get_unchecked(bi + 5) as usize) << 4;
            let mut acc0 = _mm256_setzero_si256();
            let mut acc1 = _mm256_setzero_si256();
            let mut acc2 = _mm256_setzero_si256();
            let mut acc3 = _mm256_setzero_si256();
            let mut acc4 = _mm256_setzero_si256();
            let mut acc5 = _mm256_setzero_si256();
            for a in 0..n_act {
                let tlut = bcast_lut128(lut_u8.get_unchecked(a).as_ptr());
                let row = mask_ptr.add(*row_offs.get_unchecked(a));
                let g01 = _mm256_shuffle_epi8(tlut, load_pair_128(row.add(base0), row.add(base1)));
                let g23 = _mm256_shuffle_epi8(tlut, load_pair_128(row.add(base2), row.add(base3)));
                let g45 = _mm256_shuffle_epi8(tlut, load_pair_128(row.add(base4), row.add(base5)));
                acc0 = _mm256_add_epi16(acc0, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(g01)));
                acc1 = _mm256_add_epi16(acc1, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(g01)));
                acc2 = _mm256_add_epi16(acc2, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(g23)));
                acc3 = _mm256_add_epi16(acc3, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(g23)));
                acc4 = _mm256_add_epi16(acc4, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(g45)));
                acc5 = _mm256_add_epi16(acc5, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(g45)));
            }
            _mm256_storeu_si256(out_ptr.add(base0) as *mut __m256i, _mm256_and_si256(acc0, expand_mask16(*active_blk_masks.get_unchecked(bi), v_pow16)));
            _mm256_storeu_si256(out_ptr.add(base1) as *mut __m256i, _mm256_and_si256(acc1, expand_mask16(*active_blk_masks.get_unchecked(bi + 1), v_pow16)));
            _mm256_storeu_si256(out_ptr.add(base2) as *mut __m256i, _mm256_and_si256(acc2, expand_mask16(*active_blk_masks.get_unchecked(bi + 2), v_pow16)));
            _mm256_storeu_si256(out_ptr.add(base3) as *mut __m256i, _mm256_and_si256(acc3, expand_mask16(*active_blk_masks.get_unchecked(bi + 3), v_pow16)));
            _mm256_storeu_si256(out_ptr.add(base4) as *mut __m256i, _mm256_and_si256(acc4, expand_mask16(*active_blk_masks.get_unchecked(bi + 4), v_pow16)));
            _mm256_storeu_si256(out_ptr.add(base5) as *mut __m256i, _mm256_and_si256(acc5, expand_mask16(*active_blk_masks.get_unchecked(bi + 5), v_pow16)));
            bi += 6;
        }
        while bi + 1 < nb {
            let base0 = (*active_blks.get_unchecked(bi) as usize) << 4;
            let base1 = (*active_blks.get_unchecked(bi + 1) as usize) << 4;
            let mut acc0 = _mm256_setzero_si256();
            let mut acc1 = _mm256_setzero_si256();
            for a in 0..n_act {
                let tlut = bcast_lut128(lut_u8.get_unchecked(a).as_ptr());
                let row = mask_ptr.add(*row_offs.get_unchecked(a));
                let g01 = _mm256_shuffle_epi8(tlut, load_pair_128(row.add(base0), row.add(base1)));
                acc0 = _mm256_add_epi16(acc0, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(g01)));
                acc1 = _mm256_add_epi16(acc1, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(g01)));
            }
            _mm256_storeu_si256(out_ptr.add(base0) as *mut __m256i, _mm256_and_si256(acc0, expand_mask16(*active_blk_masks.get_unchecked(bi), v_pow16)));
            _mm256_storeu_si256(out_ptr.add(base1) as *mut __m256i, _mm256_and_si256(acc1, expand_mask16(*active_blk_masks.get_unchecked(bi + 1), v_pow16)));
            bi += 2;
        }
        if bi < nb {
            let base0 = (*active_blks.get_unchecked(bi) as usize) << 4;
            let mut acc0 = _mm256_setzero_si256();
            for a in 0..n_act {
                let tlut = _mm_loadu_si128(lut_u8.get_unchecked(a).as_ptr() as *const __m128i);
                let row = mask_ptr.add(*row_offs.get_unchecked(a));
                let g0 = _mm_shuffle_epi8(tlut, _mm_loadu_si128(row.add(base0) as *const __m128i));
                acc0 = _mm256_add_epi16(acc0, _mm256_cvtepu8_epi16(g0));
            }
            _mm256_storeu_si256(out_ptr.add(base0) as *mut __m256i, _mm256_and_si256(acc0, expand_mask16(*active_blk_masks.get_unchecked(bi), v_pow16)));
        }
    }
}

#[cfg_attr(target_feature = "avx2", inline(never))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
pub(super) unsafe fn eval_gains_pattab_split_avx2(
    mask_nibs: &[u8],
    scratch: &mut WGainScratch,
    n_u8: usize,
    n_u16: usize,
    n_blks: usize,
) {
    unsafe {
        let mask_ptr = mask_nibs.as_ptr();
        let u8_row_offs = scratch.u8_row_offs.as_ptr();
        let u8_lut_idx = scratch.u8_lut_idx.as_ptr();
        let u16_row_offs = scratch.u16_row_offs.as_ptr();
        let u16_lut_idx = scratch.u16_lut_idx.as_ptr();
        let lut_lo = scratch.lut_lo.as_ptr();
        let lut_hi = scratch.lut_hi.as_ptr();
        let active_blks = scratch.active_blks.as_ptr();
        let active_blk_masks = scratch.active_blk_masks.as_ptr();
        let out_ptr = scratch.gains_u16.as_mut_ptr();
        let bmax_ptr = scratch.blk_max.as_mut_ptr();
        let v_pow16 = _mm256_loadu_si256(POW16.as_ptr() as *const __m256i);

        macro_rules! store_and_bmax {
            ($bi_idx:expr, $base:expr, $acc:expr) => {{
                let g = _mm256_and_si256($acc, expand_mask16(*active_blk_masks.add($bi_idx), v_pow16));
                _mm256_storeu_si256(out_ptr.add($base) as *mut __m256i, g);
                *bmax_ptr.add($bi_idx) = hmax_epu16_256(g);
            }};
        }

        let mut bi = 0usize;
        while bi + 5 < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = (*active_blks.add(bi + 1) as usize) << 4;
            let base2 = (*active_blks.add(bi + 2) as usize) << 4;
            let base3 = (*active_blks.add(bi + 3) as usize) << 4;
            let base4 = (*active_blks.add(bi + 4) as usize) << 4;
            let base5 = (*active_blks.add(bi + 5) as usize) << 4;
            let mut acc0 = _mm256_setzero_si256();
            let mut acc1 = _mm256_setzero_si256();
            let mut acc2 = _mm256_setzero_si256();
            let mut acc3 = _mm256_setzero_si256();
            let mut acc4 = _mm256_setzero_si256();
            let mut acc5 = _mm256_setzero_si256();
            for i in 0..n_u8 {
                let tlut = bcast_lut128((*lut_lo.add(*u8_lut_idx.add(i) as usize)).as_ptr());
                let row = mask_ptr.add(*u8_row_offs.add(i));
                let g01 = _mm256_shuffle_epi8(tlut, load_pair_128(row.add(base0), row.add(base1)));
                let g23 = _mm256_shuffle_epi8(tlut, load_pair_128(row.add(base2), row.add(base3)));
                let g45 = _mm256_shuffle_epi8(tlut, load_pair_128(row.add(base4), row.add(base5)));
                acc0 = _mm256_add_epi16(acc0, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(g01)));
                acc1 = _mm256_add_epi16(acc1, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(g01)));
                acc2 = _mm256_add_epi16(acc2, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(g23)));
                acc3 = _mm256_add_epi16(acc3, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(g23)));
                acc4 = _mm256_add_epi16(acc4, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(g45)));
                acc5 = _mm256_add_epi16(acc5, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(g45)));
            }
            if n_u16 > 0 {
                let mut hi01_b = _mm256_setzero_si256();
                let mut hi23_b = _mm256_setzero_si256();
                let mut hi45_b = _mm256_setzero_si256();
                for i in 0..n_u16 {
                    let a = *u16_lut_idx.add(i) as usize;
                    let tlo = bcast_lut128((*lut_lo.add(a)).as_ptr());
                    let thi = bcast_lut128((*lut_hi.add(a)).as_ptr());
                    let row = mask_ptr.add(*u16_row_offs.add(i));
                    let idx01 = load_pair_128(row.add(base0), row.add(base1));
                    let idx23 = load_pair_128(row.add(base2), row.add(base3));
                    let idx45 = load_pair_128(row.add(base4), row.add(base5));
                    let lo01 = _mm256_shuffle_epi8(tlo, idx01);
                    let lo23 = _mm256_shuffle_epi8(tlo, idx23);
                    let lo45 = _mm256_shuffle_epi8(tlo, idx45);
                    acc0 = _mm256_add_epi16(acc0, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(lo01)));
                    acc1 = _mm256_add_epi16(acc1, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(lo01)));
                    acc2 = _mm256_add_epi16(acc2, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(lo23)));
                    acc3 = _mm256_add_epi16(acc3, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(lo23)));
                    acc4 = _mm256_add_epi16(acc4, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(lo45)));
                    acc5 = _mm256_add_epi16(acc5, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(lo45)));
                    hi01_b = _mm256_add_epi8(hi01_b, _mm256_shuffle_epi8(thi, idx01));
                    hi23_b = _mm256_add_epi8(hi23_b, _mm256_shuffle_epi8(thi, idx23));
                    hi45_b = _mm256_add_epi8(hi45_b, _mm256_shuffle_epi8(thi, idx45));
                }
                acc0 = _mm256_add_epi16(acc0, _mm256_slli_epi16::<8>(_mm256_cvtepu8_epi16(_mm256_castsi256_si128(hi01_b))));
                acc1 = _mm256_add_epi16(acc1, _mm256_slli_epi16::<8>(_mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(hi01_b))));
                acc2 = _mm256_add_epi16(acc2, _mm256_slli_epi16::<8>(_mm256_cvtepu8_epi16(_mm256_castsi256_si128(hi23_b))));
                acc3 = _mm256_add_epi16(acc3, _mm256_slli_epi16::<8>(_mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(hi23_b))));
                acc4 = _mm256_add_epi16(acc4, _mm256_slli_epi16::<8>(_mm256_cvtepu8_epi16(_mm256_castsi256_si128(hi45_b))));
                acc5 = _mm256_add_epi16(acc5, _mm256_slli_epi16::<8>(_mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(hi45_b))));
            }
            store_and_bmax!(bi, base0, acc0);
            store_and_bmax!(bi + 1, base1, acc1);
            store_and_bmax!(bi + 2, base2, acc2);
            store_and_bmax!(bi + 3, base3, acc3);
            store_and_bmax!(bi + 4, base4, acc4);
            store_and_bmax!(bi + 5, base5, acc5);
            bi += 6;
        }
        while bi + 1 < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = (*active_blks.add(bi + 1) as usize) << 4;
            let mut acc0 = _mm256_setzero_si256();
            let mut acc1 = _mm256_setzero_si256();
            for i in 0..n_u8 {
                let tlut = bcast_lut128((*lut_lo.add(*u8_lut_idx.add(i) as usize)).as_ptr());
                let row = mask_ptr.add(*u8_row_offs.add(i));
                let g01 = _mm256_shuffle_epi8(tlut, load_pair_128(row.add(base0), row.add(base1)));
                acc0 = _mm256_add_epi16(acc0, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(g01)));
                acc1 = _mm256_add_epi16(acc1, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(g01)));
            }
            if n_u16 > 0 {
                let mut hi01_b = _mm256_setzero_si256();
                for i in 0..n_u16 {
                    let a = *u16_lut_idx.add(i) as usize;
                    let tlo = bcast_lut128((*lut_lo.add(a)).as_ptr());
                    let thi = bcast_lut128((*lut_hi.add(a)).as_ptr());
                    let row = mask_ptr.add(*u16_row_offs.add(i));
                    let idx01 = load_pair_128(row.add(base0), row.add(base1));
                    let lo01 = _mm256_shuffle_epi8(tlo, idx01);
                    acc0 = _mm256_add_epi16(acc0, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(lo01)));
                    acc1 = _mm256_add_epi16(acc1, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(lo01)));
                    hi01_b = _mm256_add_epi8(hi01_b, _mm256_shuffle_epi8(thi, idx01));
                }
                acc0 = _mm256_add_epi16(acc0, _mm256_slli_epi16::<8>(_mm256_cvtepu8_epi16(_mm256_castsi256_si128(hi01_b))));
                acc1 = _mm256_add_epi16(acc1, _mm256_slli_epi16::<8>(_mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(hi01_b))));
            }
            store_and_bmax!(bi, base0, acc0);
            store_and_bmax!(bi + 1, base1, acc1);
            bi += 2;
        }
        if bi < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let mut acc0 = _mm256_setzero_si256();
            for i in 0..n_u8 {
                let tlut = _mm_loadu_si128((*lut_lo.add(*u8_lut_idx.add(i) as usize)).as_ptr() as *const __m128i);
                let row = mask_ptr.add(*u8_row_offs.add(i));
                let g0 = _mm_shuffle_epi8(tlut, _mm_loadu_si128(row.add(base0) as *const __m128i));
                acc0 = _mm256_add_epi16(acc0, _mm256_cvtepu8_epi16(g0));
            }
            if n_u16 > 0 {
                let mut hi0_b = _mm_setzero_si128();
                for i in 0..n_u16 {
                    let a = *u16_lut_idx.add(i) as usize;
                    let tlo = _mm_loadu_si128((*lut_lo.add(a)).as_ptr() as *const __m128i);
                    let thi = _mm_loadu_si128((*lut_hi.add(a)).as_ptr() as *const __m128i);
                    let row = mask_ptr.add(*u16_row_offs.add(i));
                    let idx0 = _mm_loadu_si128(row.add(base0) as *const __m128i);
                    let lo0 = _mm_shuffle_epi8(tlo, idx0);
                    acc0 = _mm256_add_epi16(acc0, _mm256_cvtepu8_epi16(lo0));
                    hi0_b = _mm_add_epi8(hi0_b, _mm_shuffle_epi8(thi, idx0));
                }
                acc0 = _mm256_add_epi16(acc0, _mm256_slli_epi16::<8>(_mm256_cvtepu8_epi16(hi0_b)));
            }
            store_and_bmax!(bi, base0, acc0);
        }
        zero_bmax_tail_avx2(bmax_ptr, n_blks);
    }
}

// ---------------- Delta Gain Evaluators (S31 / S63 / D8 / D16) ----------------

#[cfg_attr(target_feature = "avx2", inline(never))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn eval_gains_delta_s31_avx2(scratch: &mut WGainScratch, n_d8: usize, n_blks: usize) {
    unsafe {
        let d_addrs = scratch.d_row_addrs.as_ptr();
        let d_luts = scratch.d_luts.as_ptr();
        let active_blks = scratch.active_blks.as_ptr();
        let active_blk_masks = scratch.active_blk_masks.as_ptr();
        let out_ptr = scratch.gains_u16.as_mut_ptr();
        let bmax_ptr = scratch.blk_max.as_mut_ptr();
        let v_pow16 = _mm256_loadu_si256(POW16.as_ptr() as *const __m256i);

        macro_rules! store_and_bmax {
            ($bi_idx:expr, $base:expr, $acc:expr) => {{
                let g = _mm256_and_si256($acc, expand_mask16(*active_blk_masks.add($bi_idx), v_pow16));
                _mm256_storeu_si256(out_ptr.add($base) as *mut __m256i, g);
                *bmax_ptr.add($bi_idx) = hmax_epu16_256(g);
            }};
        }

        macro_rules! s31_pairs {
            ($(($b0:ident, $b1:ident, $a0:ident, $a1:ident)),+) => {{
                let mut i = 0usize;
                while i + 3 < n_d8 {
                    let t0 = bcast_lut128((*d_luts.add(i)).as_ptr());
                    let t1 = bcast_lut128((*d_luts.add(i + 1)).as_ptr());
                    let t2 = bcast_lut128((*d_luts.add(i + 2)).as_ptr());
                    let t3 = bcast_lut128((*d_luts.add(i + 3)).as_ptr());
                    let r0 = *d_addrs.add(i) as *const u8;
                    let r1 = *d_addrs.add(i + 1) as *const u8;
                    let r2 = *d_addrs.add(i + 2) as *const u8;
                    let r3 = *d_addrs.add(i + 3) as *const u8;
                    $(
                        let s01 = _mm256_add_epi8(
                            _mm256_shuffle_epi8(t0, load_pair_128(r0.add($b0), r0.add($b1))),
                            _mm256_shuffle_epi8(t1, load_pair_128(r1.add($b0), r1.add($b1))),
                        );
                        let s23 = _mm256_add_epi8(
                            _mm256_shuffle_epi8(t2, load_pair_128(r2.add($b0), r2.add($b1))),
                            _mm256_shuffle_epi8(t3, load_pair_128(r3.add($b0), r3.add($b1))),
                        );
                        let s = _mm256_add_epi8(s01, s23);
                        $a0 = _mm256_add_epi16($a0, _mm256_cvtepi8_epi16(_mm256_castsi256_si128(s)));
                        $a1 = _mm256_add_epi16($a1, _mm256_cvtepi8_epi16(_mm256_extracti128_si256::<1>(s)));
                    )+
                    i += 4;
                }
                if i + 1 < n_d8 {
                    let t0 = bcast_lut128((*d_luts.add(i)).as_ptr());
                    let t1 = bcast_lut128((*d_luts.add(i + 1)).as_ptr());
                    let r0 = *d_addrs.add(i) as *const u8;
                    let r1 = *d_addrs.add(i + 1) as *const u8;
                    $(
                        let s = _mm256_add_epi8(
                            _mm256_shuffle_epi8(t0, load_pair_128(r0.add($b0), r0.add($b1))),
                            _mm256_shuffle_epi8(t1, load_pair_128(r1.add($b0), r1.add($b1))),
                        );
                        $a0 = _mm256_add_epi16($a0, _mm256_cvtepi8_epi16(_mm256_castsi256_si128(s)));
                        $a1 = _mm256_add_epi16($a1, _mm256_cvtepi8_epi16(_mm256_extracti128_si256::<1>(s)));
                    )+
                    i += 2;
                }
                if i < n_d8 {
                    let t0 = bcast_lut128((*d_luts.add(i)).as_ptr());
                    let r0 = *d_addrs.add(i) as *const u8;
                    $(
                        let s = _mm256_shuffle_epi8(t0, load_pair_128(r0.add($b0), r0.add($b1)));
                        $a0 = _mm256_add_epi16($a0, _mm256_cvtepi8_epi16(_mm256_castsi256_si128(s)));
                        $a1 = _mm256_add_epi16($a1, _mm256_cvtepi8_epi16(_mm256_extracti128_si256::<1>(s)));
                    )+
                }
            }};
        }

        let mut bi = 0usize;
        while bi + 5 < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = (*active_blks.add(bi + 1) as usize) << 4;
            let base2 = (*active_blks.add(bi + 2) as usize) << 4;
            let base3 = (*active_blks.add(bi + 3) as usize) << 4;
            let base4 = (*active_blks.add(bi + 4) as usize) << 4;
            let base5 = (*active_blks.add(bi + 5) as usize) << 4;
            let mut acc0 = _mm256_loadu_si256(out_ptr.add(base0) as *const __m256i);
            let mut acc1 = _mm256_loadu_si256(out_ptr.add(base1) as *const __m256i);
            let mut acc2 = _mm256_loadu_si256(out_ptr.add(base2) as *const __m256i);
            let mut acc3 = _mm256_loadu_si256(out_ptr.add(base3) as *const __m256i);
            let mut acc4 = _mm256_loadu_si256(out_ptr.add(base4) as *const __m256i);
            let mut acc5 = _mm256_loadu_si256(out_ptr.add(base5) as *const __m256i);
            s31_pairs!((base0, base1, acc0, acc1), (base2, base3, acc2, acc3), (base4, base5, acc4, acc5));
            store_and_bmax!(bi, base0, acc0);
            store_and_bmax!(bi + 1, base1, acc1);
            store_and_bmax!(bi + 2, base2, acc2);
            store_and_bmax!(bi + 3, base3, acc3);
            store_and_bmax!(bi + 4, base4, acc4);
            store_and_bmax!(bi + 5, base5, acc5);
            bi += 6;
        }
        while bi < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let has1 = bi + 1 < n_blks;
            let base1 = if has1 { (*active_blks.add(bi + 1) as usize) << 4 } else { base0 };
            let mut acc0 = _mm256_loadu_si256(out_ptr.add(base0) as *const __m256i);
            let mut acc1 = _mm256_loadu_si256(out_ptr.add(base1) as *const __m256i);
            s31_pairs!((base0, base1, acc0, acc1));
            store_and_bmax!(bi, base0, acc0);
            if has1 {
                store_and_bmax!(bi + 1, base1, acc1);
            }
            bi += 2;
        }
        zero_bmax_tail_avx2(bmax_ptr, n_blks);
    }
}

#[cfg_attr(target_feature = "avx2", inline(never))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn eval_gains_delta_s63_avx2(scratch: &mut WGainScratch, n_d8: usize, n_blks: usize) {
    unsafe {
        let d_addrs = scratch.d_row_addrs.as_ptr();
        let d_luts = scratch.d_luts.as_ptr();
        let active_blks = scratch.active_blks.as_ptr();
        let active_blk_masks = scratch.active_blk_masks.as_ptr();
        let out_ptr = scratch.gains_u16.as_mut_ptr();
        let bmax_ptr = scratch.blk_max.as_mut_ptr();
        let v_pow16 = _mm256_loadu_si256(POW16.as_ptr() as *const __m256i);

        macro_rules! store_and_bmax {
            ($bi_idx:expr, $base:expr, $acc:expr) => {{
                let g = _mm256_and_si256($acc, expand_mask16(*active_blk_masks.add($bi_idx), v_pow16));
                _mm256_storeu_si256(out_ptr.add($base) as *mut __m256i, g);
                *bmax_ptr.add($bi_idx) = hmax_epu16_256(g);
            }};
        }

        macro_rules! s63_pairs {
            ($(($b0:ident, $b1:ident, $a0:ident, $a1:ident)),+) => {{
                let mut i = 0usize;
                while i + 1 < n_d8 {
                    let t0 = bcast_lut128((*d_luts.add(i)).as_ptr());
                    let t1 = bcast_lut128((*d_luts.add(i + 1)).as_ptr());
                    let r0 = *d_addrs.add(i) as *const u8;
                    let r1 = *d_addrs.add(i + 1) as *const u8;
                    $(
                        let s = _mm256_add_epi8(
                            _mm256_shuffle_epi8(t0, load_pair_128(r0.add($b0), r0.add($b1))),
                            _mm256_shuffle_epi8(t1, load_pair_128(r1.add($b0), r1.add($b1))),
                        );
                        $a0 = _mm256_add_epi16($a0, _mm256_cvtepi8_epi16(_mm256_castsi256_si128(s)));
                        $a1 = _mm256_add_epi16($a1, _mm256_cvtepi8_epi16(_mm256_extracti128_si256::<1>(s)));
                    )+
                    i += 2;
                }
                if i < n_d8 {
                    let t0 = bcast_lut128((*d_luts.add(i)).as_ptr());
                    let r0 = *d_addrs.add(i) as *const u8;
                    $(
                        let s = _mm256_shuffle_epi8(t0, load_pair_128(r0.add($b0), r0.add($b1)));
                        $a0 = _mm256_add_epi16($a0, _mm256_cvtepi8_epi16(_mm256_castsi256_si128(s)));
                        $a1 = _mm256_add_epi16($a1, _mm256_cvtepi8_epi16(_mm256_extracti128_si256::<1>(s)));
                    )+
                }
            }};
        }

        let mut bi = 0usize;
        while bi + 5 < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = (*active_blks.add(bi + 1) as usize) << 4;
            let base2 = (*active_blks.add(bi + 2) as usize) << 4;
            let base3 = (*active_blks.add(bi + 3) as usize) << 4;
            let base4 = (*active_blks.add(bi + 4) as usize) << 4;
            let base5 = (*active_blks.add(bi + 5) as usize) << 4;
            let mut acc0 = _mm256_loadu_si256(out_ptr.add(base0) as *const __m256i);
            let mut acc1 = _mm256_loadu_si256(out_ptr.add(base1) as *const __m256i);
            let mut acc2 = _mm256_loadu_si256(out_ptr.add(base2) as *const __m256i);
            let mut acc3 = _mm256_loadu_si256(out_ptr.add(base3) as *const __m256i);
            let mut acc4 = _mm256_loadu_si256(out_ptr.add(base4) as *const __m256i);
            let mut acc5 = _mm256_loadu_si256(out_ptr.add(base5) as *const __m256i);
            s63_pairs!((base0, base1, acc0, acc1), (base2, base3, acc2, acc3), (base4, base5, acc4, acc5));
            store_and_bmax!(bi, base0, acc0);
            store_and_bmax!(bi + 1, base1, acc1);
            store_and_bmax!(bi + 2, base2, acc2);
            store_and_bmax!(bi + 3, base3, acc3);
            store_and_bmax!(bi + 4, base4, acc4);
            store_and_bmax!(bi + 5, base5, acc5);
            bi += 6;
        }
        while bi < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let has1 = bi + 1 < n_blks;
            let base1 = if has1 { (*active_blks.add(bi + 1) as usize) << 4 } else { base0 };
            let mut acc0 = _mm256_loadu_si256(out_ptr.add(base0) as *const __m256i);
            let mut acc1 = _mm256_loadu_si256(out_ptr.add(base1) as *const __m256i);
            s63_pairs!((base0, base1, acc0, acc1));
            store_and_bmax!(bi, base0, acc0);
            if has1 {
                store_and_bmax!(bi + 1, base1, acc1);
            }
            bi += 2;
        }
        zero_bmax_tail_avx2(bmax_ptr, n_blks);
    }
}

#[cfg_attr(target_feature = "avx2", inline(never))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn eval_gains_delta_d8_avx2(scratch: &mut WGainScratch, n_d8: usize, n_blks: usize) {
    unsafe {
        let d_addrs = scratch.d_row_addrs.as_ptr();
        let d_luts = scratch.d_luts.as_ptr();
        let active_blks = scratch.active_blks.as_ptr();
        let active_blk_masks = scratch.active_blk_masks.as_ptr();
        let out_ptr = scratch.gains_u16.as_mut_ptr();
        let bmax_ptr = scratch.blk_max.as_mut_ptr();
        let v_pow16 = _mm256_loadu_si256(POW16.as_ptr() as *const __m256i);

        macro_rules! store_and_bmax {
            ($bi_idx:expr, $base:expr, $acc:expr) => {{
                let g = _mm256_and_si256($acc, expand_mask16(*active_blk_masks.add($bi_idx), v_pow16));
                _mm256_storeu_si256(out_ptr.add($base) as *mut __m256i, g);
                *bmax_ptr.add($bi_idx) = hmax_epu16_256(g);
            }};
        }

        let mut bi = 0usize;
        while bi + 5 < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = (*active_blks.add(bi + 1) as usize) << 4;
            let base2 = (*active_blks.add(bi + 2) as usize) << 4;
            let base3 = (*active_blks.add(bi + 3) as usize) << 4;
            let base4 = (*active_blks.add(bi + 4) as usize) << 4;
            let base5 = (*active_blks.add(bi + 5) as usize) << 4;
            let mut acc0 = _mm256_loadu_si256(out_ptr.add(base0) as *const __m256i);
            let mut acc1 = _mm256_loadu_si256(out_ptr.add(base1) as *const __m256i);
            let mut acc2 = _mm256_loadu_si256(out_ptr.add(base2) as *const __m256i);
            let mut acc3 = _mm256_loadu_si256(out_ptr.add(base3) as *const __m256i);
            let mut acc4 = _mm256_loadu_si256(out_ptr.add(base4) as *const __m256i);
            let mut acc5 = _mm256_loadu_si256(out_ptr.add(base5) as *const __m256i);
            for i in 0..n_d8 {
                let t = bcast_lut128((*d_luts.add(i)).as_ptr());
                let r = *d_addrs.add(i) as *const u8;
                let s01 = _mm256_shuffle_epi8(t, load_pair_128(r.add(base0), r.add(base1)));
                let s23 = _mm256_shuffle_epi8(t, load_pair_128(r.add(base2), r.add(base3)));
                let s45 = _mm256_shuffle_epi8(t, load_pair_128(r.add(base4), r.add(base5)));
                acc0 = _mm256_add_epi16(acc0, _mm256_cvtepi8_epi16(_mm256_castsi256_si128(s01)));
                acc1 = _mm256_add_epi16(acc1, _mm256_cvtepi8_epi16(_mm256_extracti128_si256::<1>(s01)));
                acc2 = _mm256_add_epi16(acc2, _mm256_cvtepi8_epi16(_mm256_castsi256_si128(s23)));
                acc3 = _mm256_add_epi16(acc3, _mm256_cvtepi8_epi16(_mm256_extracti128_si256::<1>(s23)));
                acc4 = _mm256_add_epi16(acc4, _mm256_cvtepi8_epi16(_mm256_castsi256_si128(s45)));
                acc5 = _mm256_add_epi16(acc5, _mm256_cvtepi8_epi16(_mm256_extracti128_si256::<1>(s45)));
            }
            store_and_bmax!(bi, base0, acc0);
            store_and_bmax!(bi + 1, base1, acc1);
            store_and_bmax!(bi + 2, base2, acc2);
            store_and_bmax!(bi + 3, base3, acc3);
            store_and_bmax!(bi + 4, base4, acc4);
            store_and_bmax!(bi + 5, base5, acc5);
            bi += 6;
        }
        while bi < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let has1 = bi + 1 < n_blks;
            let base1 = if has1 { (*active_blks.add(bi + 1) as usize) << 4 } else { base0 };
            let mut acc0 = _mm256_loadu_si256(out_ptr.add(base0) as *const __m256i);
            let mut acc1 = _mm256_loadu_si256(out_ptr.add(base1) as *const __m256i);
            for i in 0..n_d8 {
                let t = bcast_lut128((*d_luts.add(i)).as_ptr());
                let r = *d_addrs.add(i) as *const u8;
                let s01 = _mm256_shuffle_epi8(t, load_pair_128(r.add(base0), r.add(base1)));
                acc0 = _mm256_add_epi16(acc0, _mm256_cvtepi8_epi16(_mm256_castsi256_si128(s01)));
                acc1 = _mm256_add_epi16(acc1, _mm256_cvtepi8_epi16(_mm256_extracti128_si256::<1>(s01)));
            }
            store_and_bmax!(bi, base0, acc0);
            if has1 {
                store_and_bmax!(bi + 1, base1, acc1);
            }
            bi += 2;
        }
        zero_bmax_tail_avx2(bmax_ptr, n_blks);
    }
}

#[cfg_attr(target_feature = "avx2", inline(never))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn eval_gains_delta_d16_tail_avx2(scratch: &mut WGainScratch, n_d16: usize, n_blks: usize) {
    unsafe {
        let d16_addrs = scratch.d16_row_addrs.as_ptr();
        let d16_lo = scratch.d16_luts_lo.as_ptr();
        let d16_hi = scratch.d16_luts_hi.as_ptr();
        let active_blks = scratch.active_blks.as_ptr();
        let active_blk_masks = scratch.active_blk_masks.as_ptr();
        let out_ptr = scratch.gains_u16.as_mut_ptr();
        let bmax_ptr = scratch.blk_max.as_mut_ptr();
        let v_pow16 = _mm256_loadu_si256(POW16.as_ptr() as *const __m256i);

        macro_rules! store_and_bmax {
            ($bi_idx:expr, $base:expr, $acc:expr) => {{
                let g = _mm256_and_si256($acc, expand_mask16(*active_blk_masks.add($bi_idx), v_pow16));
                _mm256_storeu_si256(out_ptr.add($base) as *mut __m256i, g);
                *bmax_ptr.add($bi_idx) = hmax_epu16_256(g);
            }};
        }

        let mut bi = 0usize;
        while bi < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let has1 = bi + 1 < n_blks;
            let has2 = bi + 2 < n_blks;
            let has3 = bi + 3 < n_blks;
            let base1 = if has1 { (*active_blks.add(bi + 1) as usize) << 4 } else { base0 };
            let base2 = if has2 { (*active_blks.add(bi + 2) as usize) << 4 } else { base0 };
            let base3 = if has3 { (*active_blks.add(bi + 3) as usize) << 4 } else { base0 };
            let mut acc0 = _mm256_loadu_si256(out_ptr.add(base0) as *const __m256i);
            let mut acc1 = _mm256_loadu_si256(out_ptr.add(base1) as *const __m256i);
            let mut acc2 = _mm256_loadu_si256(out_ptr.add(base2) as *const __m256i);
            let mut acc3 = _mm256_loadu_si256(out_ptr.add(base3) as *const __m256i);
            let mut hi01_b = _mm256_setzero_si256();
            let mut hi23_b = _mm256_setzero_si256();
            for j in 0..n_d16 {
                let tlo = bcast_lut128((*d16_lo.add(j)).as_ptr());
                let thi = bcast_lut128((*d16_hi.add(j)).as_ptr());
                let row = *d16_addrs.add(j) as *const u8;
                let idx01 = load_pair_128(row.add(base0), row.add(base1));
                let idx23 = load_pair_128(row.add(base2), row.add(base3));
                let lo01 = _mm256_shuffle_epi8(tlo, idx01);
                let lo23 = _mm256_shuffle_epi8(tlo, idx23);
                acc0 = _mm256_add_epi16(acc0, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(lo01)));
                acc1 = _mm256_add_epi16(acc1, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(lo01)));
                acc2 = _mm256_add_epi16(acc2, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(lo23)));
                acc3 = _mm256_add_epi16(acc3, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(lo23)));
                hi01_b = _mm256_add_epi8(hi01_b, _mm256_shuffle_epi8(thi, idx01));
                hi23_b = _mm256_add_epi8(hi23_b, _mm256_shuffle_epi8(thi, idx23));
            }
            acc0 = _mm256_add_epi16(acc0, _mm256_slli_epi16::<8>(_mm256_cvtepu8_epi16(_mm256_castsi256_si128(hi01_b))));
            acc1 = _mm256_add_epi16(acc1, _mm256_slli_epi16::<8>(_mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(hi01_b))));
            acc2 = _mm256_add_epi16(acc2, _mm256_slli_epi16::<8>(_mm256_cvtepu8_epi16(_mm256_castsi256_si128(hi23_b))));
            acc3 = _mm256_add_epi16(acc3, _mm256_slli_epi16::<8>(_mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(hi23_b))));
            store_and_bmax!(bi, base0, acc0);
            if has1 { store_and_bmax!(bi + 1, base1, acc1); }
            if has2 { store_and_bmax!(bi + 2, base2, acc2); }
            if has3 { store_and_bmax!(bi + 3, base3, acc3); }
            bi += 4;
        }
        zero_bmax_tail_avx2(bmax_ptr, n_blks);
    }
}

#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
pub(super) unsafe fn eval_gains_pattab_delta_avx2(
    _mask_nibs: &[u8],
    scratch: &mut WGainScratch,
    kind: DeltaKind,
    n_d8: usize,
    n_d16: usize,
    n_blks: usize,
) {
    unsafe {
        if n_d8 > 0 || n_d16 == 0 {
            match kind {
                DeltaKind::S31 => eval_gains_delta_s31_avx2(scratch, n_d8, n_blks),
                DeltaKind::S63 => eval_gains_delta_s63_avx2(scratch, n_d8, n_blks),
                DeltaKind::D8 | DeltaKind::Mixed => eval_gains_delta_d8_avx2(scratch, n_d8, n_blks),
            }
        }
        if n_d16 > 0 {
            eval_gains_delta_d16_tail_avx2(scratch, n_d16, n_blks);
        }
    }
}

// ---------------- Subtractive Delta Gain Evaluators (U7 / U8 / D16) ----------------

#[cfg_attr(target_feature = "avx2", inline(never))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn eval_gains_sub_u7_avx2(
    scratch: &mut WGainScratch,
    n_d8: usize,
    n_blks: usize,
    parent_gains: &[u16],
) {
    unsafe {
        let d_addrs = scratch.d_row_addrs.as_ptr();
        let d_luts = scratch.d_luts.as_ptr();
        let active_blks = scratch.active_blks.as_ptr();
        let active_blk_masks = scratch.active_blk_masks.as_ptr();
        let par_ptr = parent_gains.as_ptr();
        let out_ptr = scratch.gains_u16.as_mut_ptr();
        let bmax_ptr = scratch.blk_max.as_mut_ptr();
        let v_pow16 = _mm256_loadu_si256(POW16.as_ptr() as *const __m256i);

        macro_rules! sub_sm {
            ($bi_idx:expr, $base:expr, $acc:expr) => {{
                let par = _mm256_loadu_si256(par_ptr.add($base) as *const __m256i);
                let g = _mm256_and_si256(
                    _mm256_sub_epi16(par, $acc),
                    expand_mask16(*active_blk_masks.add($bi_idx), v_pow16),
                );
                _mm256_storeu_si256(out_ptr.add($base) as *mut __m256i, g);
                *bmax_ptr.add($bi_idx) = hmax_epu16_256(g);
            }};
        }

        macro_rules! u7_pairs {
            ($(($b0:ident, $b1:ident, $a0:ident, $a1:ident)),+) => {{
                let mut i = 0usize;
                while i + 1 < n_d8 {
                    let t0 = bcast_lut128((*d_luts.add(i)).as_ptr());
                    let t1 = bcast_lut128((*d_luts.add(i + 1)).as_ptr());
                    let r0 = *d_addrs.add(i) as *const u8;
                    let r1 = *d_addrs.add(i + 1) as *const u8;
                    $(
                        let s = _mm256_add_epi8(
                            _mm256_shuffle_epi8(t0, load_pair_128(r0.add($b0), r0.add($b1))),
                            _mm256_shuffle_epi8(t1, load_pair_128(r1.add($b0), r1.add($b1))),
                        );
                        $a0 = _mm256_add_epi16($a0, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(s)));
                        $a1 = _mm256_add_epi16($a1, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(s)));
                    )+
                    i += 2;
                }
                if i < n_d8 {
                    let t0 = bcast_lut128((*d_luts.add(i)).as_ptr());
                    let r0 = *d_addrs.add(i) as *const u8;
                    $(
                        let s = _mm256_shuffle_epi8(t0, load_pair_128(r0.add($b0), r0.add($b1)));
                        $a0 = _mm256_add_epi16($a0, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(s)));
                        $a1 = _mm256_add_epi16($a1, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(s)));
                    )+
                }
            }};
        }

        let mut bi = 0usize;
        while bi + 5 < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = (*active_blks.add(bi + 1) as usize) << 4;
            let base2 = (*active_blks.add(bi + 2) as usize) << 4;
            let base3 = (*active_blks.add(bi + 3) as usize) << 4;
            let base4 = (*active_blks.add(bi + 4) as usize) << 4;
            let base5 = (*active_blks.add(bi + 5) as usize) << 4;
            let mut acc0 = _mm256_setzero_si256();
            let mut acc1 = _mm256_setzero_si256();
            let mut acc2 = _mm256_setzero_si256();
            let mut acc3 = _mm256_setzero_si256();
            let mut acc4 = _mm256_setzero_si256();
            let mut acc5 = _mm256_setzero_si256();
            u7_pairs!((base0, base1, acc0, acc1), (base2, base3, acc2, acc3), (base4, base5, acc4, acc5));
            sub_sm!(bi, base0, acc0);
            sub_sm!(bi + 1, base1, acc1);
            sub_sm!(bi + 2, base2, acc2);
            sub_sm!(bi + 3, base3, acc3);
            sub_sm!(bi + 4, base4, acc4);
            sub_sm!(bi + 5, base5, acc5);
            bi += 6;
        }
        while bi < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let has1 = bi + 1 < n_blks;
            let base1 = if has1 { (*active_blks.add(bi + 1) as usize) << 4 } else { base0 };
            let mut acc0 = _mm256_setzero_si256();
            let mut acc1 = _mm256_setzero_si256();
            u7_pairs!((base0, base1, acc0, acc1));
            sub_sm!(bi, base0, acc0);
            if has1 {
                sub_sm!(bi + 1, base1, acc1);
            }
            bi += 2;
        }
        zero_bmax_tail_avx2(bmax_ptr, n_blks);
    }
}

#[cfg_attr(target_feature = "avx2", inline(never))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn eval_gains_sub_u8_avx2(
    scratch: &mut WGainScratch,
    n_d8: usize,
    n_blks: usize,
    parent_gains: &[u16],
) {
    unsafe {
        let d_addrs = scratch.d_row_addrs.as_ptr();
        let d_luts = scratch.d_luts.as_ptr();
        let active_blks = scratch.active_blks.as_ptr();
        let active_blk_masks = scratch.active_blk_masks.as_ptr();
        let par_ptr = parent_gains.as_ptr();
        let out_ptr = scratch.gains_u16.as_mut_ptr();
        let bmax_ptr = scratch.blk_max.as_mut_ptr();
        let v_pow16 = _mm256_loadu_si256(POW16.as_ptr() as *const __m256i);

        macro_rules! sub_sm {
            ($bi_idx:expr, $base:expr, $acc:expr) => {{
                let par = _mm256_loadu_si256(par_ptr.add($base) as *const __m256i);
                let g = _mm256_and_si256(
                    _mm256_sub_epi16(par, $acc),
                    expand_mask16(*active_blk_masks.add($bi_idx), v_pow16),
                );
                _mm256_storeu_si256(out_ptr.add($base) as *mut __m256i, g);
                *bmax_ptr.add($bi_idx) = hmax_epu16_256(g);
            }};
        }

        let mut bi = 0usize;
        while bi + 5 < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = (*active_blks.add(bi + 1) as usize) << 4;
            let base2 = (*active_blks.add(bi + 2) as usize) << 4;
            let base3 = (*active_blks.add(bi + 3) as usize) << 4;
            let base4 = (*active_blks.add(bi + 4) as usize) << 4;
            let base5 = (*active_blks.add(bi + 5) as usize) << 4;
            let mut acc0 = _mm256_setzero_si256();
            let mut acc1 = _mm256_setzero_si256();
            let mut acc2 = _mm256_setzero_si256();
            let mut acc3 = _mm256_setzero_si256();
            let mut acc4 = _mm256_setzero_si256();
            let mut acc5 = _mm256_setzero_si256();
            for i in 0..n_d8 {
                let t = bcast_lut128((*d_luts.add(i)).as_ptr());
                let r = *d_addrs.add(i) as *const u8;
                let s01 = _mm256_shuffle_epi8(t, load_pair_128(r.add(base0), r.add(base1)));
                let s23 = _mm256_shuffle_epi8(t, load_pair_128(r.add(base2), r.add(base3)));
                let s45 = _mm256_shuffle_epi8(t, load_pair_128(r.add(base4), r.add(base5)));
                acc0 = _mm256_add_epi16(acc0, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(s01)));
                acc1 = _mm256_add_epi16(acc1, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(s01)));
                acc2 = _mm256_add_epi16(acc2, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(s23)));
                acc3 = _mm256_add_epi16(acc3, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(s23)));
                acc4 = _mm256_add_epi16(acc4, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(s45)));
                acc5 = _mm256_add_epi16(acc5, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(s45)));
            }
            sub_sm!(bi, base0, acc0);
            sub_sm!(bi + 1, base1, acc1);
            sub_sm!(bi + 2, base2, acc2);
            sub_sm!(bi + 3, base3, acc3);
            sub_sm!(bi + 4, base4, acc4);
            sub_sm!(bi + 5, base5, acc5);
            bi += 6;
        }
        while bi < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let has1 = bi + 1 < n_blks;
            let base1 = if has1 { (*active_blks.add(bi + 1) as usize) << 4 } else { base0 };
            let mut acc0 = _mm256_setzero_si256();
            let mut acc1 = _mm256_setzero_si256();
            for i in 0..n_d8 {
                let t = bcast_lut128((*d_luts.add(i)).as_ptr());
                let r = *d_addrs.add(i) as *const u8;
                let s01 = _mm256_shuffle_epi8(t, load_pair_128(r.add(base0), r.add(base1)));
                acc0 = _mm256_add_epi16(acc0, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(s01)));
                acc1 = _mm256_add_epi16(acc1, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(s01)));
            }
            sub_sm!(bi, base0, acc0);
            if has1 {
                sub_sm!(bi + 1, base1, acc1);
            }
            bi += 2;
        }
        zero_bmax_tail_avx2(bmax_ptr, n_blks);
    }
}

#[cfg_attr(target_feature = "avx2", inline(never))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn eval_gains_sub_d16_tail_avx2(
    scratch: &mut WGainScratch,
    n_d16: usize,
    n_blks: usize,
    parent_gains: &[u16],
    from_parent: bool,
) {
    unsafe {
        let d16_addrs = scratch.d16_row_addrs.as_ptr();
        let d16_lo = scratch.d16_luts_lo.as_ptr();
        let d16_hi = scratch.d16_luts_hi.as_ptr();
        let active_blks = scratch.active_blks.as_ptr();
        let active_blk_masks = scratch.active_blk_masks.as_ptr();
        let out_ptr = scratch.gains_u16.as_mut_ptr();
        let src_ptr = if from_parent { parent_gains.as_ptr() } else { out_ptr as *const u16 };
        let bmax_ptr = scratch.blk_max.as_mut_ptr();
        let v_pow16 = _mm256_loadu_si256(POW16.as_ptr() as *const __m256i);

        macro_rules! sub_sm {
            ($bi_idx:expr, $base:expr, $acc:expr) => {{
                let src = _mm256_loadu_si256(src_ptr.add($base) as *const __m256i);
                let g = _mm256_and_si256(
                    _mm256_sub_epi16(src, $acc),
                    expand_mask16(*active_blk_masks.add($bi_idx), v_pow16),
                );
                _mm256_storeu_si256(out_ptr.add($base) as *mut __m256i, g);
                *bmax_ptr.add($bi_idx) = hmax_epu16_256(g);
            }};
        }

        let mut bi = 0usize;
        while bi < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let has1 = bi + 1 < n_blks;
            let has2 = bi + 2 < n_blks;
            let has3 = bi + 3 < n_blks;
            let base1 = if has1 { (*active_blks.add(bi + 1) as usize) << 4 } else { base0 };
            let base2 = if has2 { (*active_blks.add(bi + 2) as usize) << 4 } else { base0 };
            let base3 = if has3 { (*active_blks.add(bi + 3) as usize) << 4 } else { base0 };
            let mut acc0 = _mm256_setzero_si256();
            let mut acc1 = _mm256_setzero_si256();
            let mut acc2 = _mm256_setzero_si256();
            let mut acc3 = _mm256_setzero_si256();
            let mut hi01_b = _mm256_setzero_si256();
            let mut hi23_b = _mm256_setzero_si256();
            for j in 0..n_d16 {
                let tlo = bcast_lut128((*d16_lo.add(j)).as_ptr());
                let thi = bcast_lut128((*d16_hi.add(j)).as_ptr());
                let row = *d16_addrs.add(j) as *const u8;
                let idx01 = load_pair_128(row.add(base0), row.add(base1));
                let idx23 = load_pair_128(row.add(base2), row.add(base3));
                let lo01 = _mm256_shuffle_epi8(tlo, idx01);
                let lo23 = _mm256_shuffle_epi8(tlo, idx23);
                acc0 = _mm256_add_epi16(acc0, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(lo01)));
                acc1 = _mm256_add_epi16(acc1, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(lo01)));
                acc2 = _mm256_add_epi16(acc2, _mm256_cvtepu8_epi16(_mm256_castsi256_si128(lo23)));
                acc3 = _mm256_add_epi16(acc3, _mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(lo23)));
                hi01_b = _mm256_add_epi8(hi01_b, _mm256_shuffle_epi8(thi, idx01));
                hi23_b = _mm256_add_epi8(hi23_b, _mm256_shuffle_epi8(thi, idx23));
            }
            acc0 = _mm256_add_epi16(acc0, _mm256_slli_epi16::<8>(_mm256_cvtepu8_epi16(_mm256_castsi256_si128(hi01_b))));
            acc1 = _mm256_add_epi16(acc1, _mm256_slli_epi16::<8>(_mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(hi01_b))));
            acc2 = _mm256_add_epi16(acc2, _mm256_slli_epi16::<8>(_mm256_cvtepu8_epi16(_mm256_castsi256_si128(hi23_b))));
            acc3 = _mm256_add_epi16(acc3, _mm256_slli_epi16::<8>(_mm256_cvtepu8_epi16(_mm256_extracti128_si256::<1>(hi23_b))));
            sub_sm!(bi, base0, acc0);
            if has1 { sub_sm!(bi + 1, base1, acc1); }
            if has2 { sub_sm!(bi + 2, base2, acc2); }
            if has3 { sub_sm!(bi + 3, base3, acc3); }
            bi += 4;
        }
        zero_bmax_tail_avx2(bmax_ptr, n_blks);
    }
}

#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
pub(super) unsafe fn eval_gains_pattab_sub_avx2(
    _mask_nibs: &[u8],
    scratch: &mut WGainScratch,
    is_u7: bool,
    n_d8: usize,
    n_d16: usize,
    n_blks: usize,
    parent_gains: &[u16],
) {
    unsafe {
        if n_d8 > 0 || n_d16 == 0 {
            if is_u7 {
                eval_gains_sub_u7_avx2(scratch, n_d8, n_blks, parent_gains);
            } else {
                eval_gains_sub_u8_avx2(scratch, n_d8, n_blks, parent_gains);
            }
            if n_d16 > 0 {
                eval_gains_sub_d16_tail_avx2(scratch, n_d16, n_blks, parent_gains, false);
            }
        } else {
            eval_gains_sub_d16_tail_avx2(scratch, n_d16, n_blks, parent_gains, true);
        }
    }
}

// ---------------- AVX2 Bitonic Sorting Networks (u32 descending & u16 descending) ----------------

#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn rev8_u32_256(v: __m256i) -> __m256i {
    unsafe {
        let idx = _mm256_setr_epi32(7, 6, 5, 4, 3, 2, 1, 0);
        _mm256_permutevar8x32_epi32(v, idx)
    }
}

#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn bitonic_merge8_u32_desc(mut v: __m256i) -> __m256i {
    unsafe {
        // Stage 4: compare [0..4] vs [4..8]
        let p4 = _mm256_permute2x128_si256::<0x01>(v, v);
        let hi4 = _mm256_max_epu32(v, p4);
        let lo4 = _mm256_min_epu32(v, p4);
        v = _mm256_permute2x128_si256::<0x30>(hi4, lo4);
        // Stage 2: within each 4-lane half, compare (0,2), (1,3)
        let p2 = _mm256_shuffle_epi32::<0x4E>(v);
        let hi2 = _mm256_max_epu32(v, p2);
        let lo2 = _mm256_min_epu32(v, p2);
        v = _mm256_blend_epi32::<0xCC>(hi2, lo2);
        // Stage 1: compare (0,1), (2,3), (4,5), (6,7)
        let p1 = _mm256_shuffle_epi32::<0xB1>(v);
        let hi1 = _mm256_max_epu32(v, p1);
        let lo1 = _mm256_min_epu32(v, p1);
        _mm256_blend_epi32::<0xAA>(hi1, lo1)
    }
}

#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn sort8_u32_desc_256(mut v: __m256i) -> __m256i {
    unsafe {
        // Stage 1 (size 2): alternating desc [0,1], asc [2,3], desc [4,5], asc [6,7]
        let p1 = _mm256_shuffle_epi32::<0xB1>(v);
        let mx1 = _mm256_max_epu32(v, p1);
        let mn1 = _mm256_min_epu32(v, p1);
        // lane 0=mx, 1=mn, 2=mn, 3=mx, 4=mx, 5=mn, 6=mn, 7=mx -> blend mask 0b0110_0110 = 0x66
        v = _mm256_blend_epi32::<0x66>(mx1, mn1);

        // Stage 2 (size 4): desc [0..4], asc [4..8]
        // step 2a: swap (0,2),(1,3),(4,6),(5,7)
        let p2 = _mm256_shuffle_epi32::<0x4E>(v);
        let mx2 = _mm256_max_epu32(v, p2);
        let mn2 = _mm256_min_epu32(v, p2);
        // lanes 0,1=mx, 2,3=mn, 4,5=mn, 6,7=mx -> blend mask 0b0011_1100 = 0x3C
        v = _mm256_blend_epi32::<0x3C>(mx2, mn2);
        // step 2b: swap (0,1),(2,3),(4,5),(6,7)
        let p2b = _mm256_shuffle_epi32::<0xB1>(v);
        let mx2b = _mm256_max_epu32(v, p2b);
        let mn2b = _mm256_min_epu32(v, p2b);
        // lanes 0=mx,1=mn,2=mx,3=mn, 4=mn,5=mx,6=mn,7=mx -> blend mask 0b0101_1010 = 0x5A
        v = _mm256_blend_epi32::<0x5A>(mx2b, mn2b);

        // Stage 3 (size 8): now [0..4] desc and [4..8] asc -> bitonic! Merge desc.
        bitonic_merge8_u32_desc(v)
    }
}

#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn sort16_u32_desc_256(a: __m256i, b: __m256i, top8_only: bool) -> (__m256i, __m256i) {
    unsafe {
        let sa = sort8_u32_desc_256(a);
        let sb = rev8_u32_256(sort8_u32_desc_256(b));
        let hi = _mm256_max_epu32(sa, sb);
        let r0 = bitonic_merge8_u32_desc(hi);
        if top8_only {
            (r0, _mm256_setzero_si256())
        } else {
            let lo = _mm256_min_epu32(sa, sb);
            (r0, bitonic_merge8_u32_desc(lo))
        }
    }
}

#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn top16_of_32_u32_desc_256(cand_ptr: *const u32, top8_only: bool) -> (__m256i, __m256i) {
    unsafe {
        let v0 = _mm256_loadu_si256(cand_ptr as *const __m256i);
        let v1 = _mm256_loadu_si256(cand_ptr.add(8) as *const __m256i);
        let v2 = _mm256_loadu_si256(cand_ptr.add(16) as *const __m256i);
        let v3 = _mm256_loadu_si256(cand_ptr.add(24) as *const __m256i);
        let (a0, a1) = sort16_u32_desc_256(v0, v1, false);
        let (b0, b1) = sort16_u32_desc_256(v2, v3, false);
        // Reverse [b0, b1] -> [rev(b1), rev(b0)], take pairwise max with [a0, a1]
        let m0 = _mm256_max_epu32(a0, rev8_u32_256(b1));
        let m1 = _mm256_max_epu32(a1, rev8_u32_256(b0));
        // Now [m0, m1] is bitonic of length 16; one compare-exchange across halves + merge
        let hi = _mm256_max_epu32(m0, m1);
        let r0 = bitonic_merge8_u32_desc(hi);
        if top8_only {
            (r0, _mm256_setzero_si256())
        } else {
            let lo = _mm256_min_epu32(m0, m1);
            (r0, bitonic_merge8_u32_desc(lo))
        }
    }
}

/// Top 16 u16 values (descending) from `bmax_ptr[0..n_blks]` (padded to multiple of 8 with zeros).
#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
pub(super) unsafe fn top16_bmax_avx2(bmax_ptr: *const u16, n_blks: usize) -> [u16; 16] {
    unsafe {
        if n_blks == 0 {
            return [0u16; 16];
        }
        // n_blks <= 40. Load and sort into top 16 via fast u32 bitonic (zero-extended)
        // which handles up to 40 blocks in <= 3 vector merges!
        let mut buf = [0u16; 48];
        let copy_n = n_blks.min(48);
        std::ptr::copy_nonoverlapping(bmax_ptr, buf.as_mut_ptr(), copy_n);
        let p = buf.as_ptr();
        let a0 = _mm256_cvtepu16_epi32(_mm_loadu_si128(p as *const __m128i));
        if n_blks <= 8 {
            let s0 = sort8_u32_desc_256(a0);
            let lo = _mm256_castsi256_si128(s0);
            let hi = _mm256_extracti128_si256::<1>(s0);
            let packed = _mm_packus_epi32(lo, hi);
            let mut out = [0u16; 16];
            _mm_storeu_si128(out.as_mut_ptr() as *mut __m128i, packed);
            return out;
        }
        let a1 = _mm256_cvtepu16_epi32(_mm_loadu_si128(p.add(8) as *const __m128i));
        let (mut t0, mut t1) = sort16_u32_desc_256(a0, a1, false);
        let mut off = 16usize;
        while off < n_blks {
            let c = sort8_u32_desc_256(_mm256_cvtepu16_epi32(_mm_loadu_si128(
                p.add(off) as *const __m128i,
            )));
            // Merge sorted 8-element `c` into sorted 16-element `[t0, t1]` keeping top 16:
            // Compare t1 (smallest 8 of top16) against rev(c) -> take max for new candidates
            let m = _mm256_max_epu32(t1, rev8_u32_256(c));
            let s_m = bitonic_merge8_u32_desc(m);
            // Merge [t0, rev(s_m)]
            let hi = _mm256_max_epu32(t0, rev8_u32_256(s_m));
            let lo = _mm256_min_epu32(t0, rev8_u32_256(s_m));
            t0 = bitonic_merge8_u32_desc(hi);
            t1 = bitonic_merge8_u32_desc(lo);
            off += 8;
        }
        let p0 = _mm_packus_epi32(_mm256_castsi256_si128(t0), _mm256_extracti128_si256::<1>(t0));
        let p1 = _mm_packus_epi32(_mm256_castsi256_si128(t1), _mm256_extracti128_si256::<1>(t1));
        let mut out = [0u16; 16];
        _mm_storeu_si128(out.as_mut_ptr() as *mut __m128i, p0);
        _mm_storeu_si128(out.as_mut_ptr().add(8) as *mut __m128i, p1);
        out
    }
}

// ---------------- Block-max Hit Mask & Probe Helpers ----------------

#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn blk_hit_mask_only_avx2(bmax_ptr: *const u16, n_blks: usize, t_val: u16) -> u64 {
    unsafe {
        let vt = _mm256_set1_epi16(t_val as i16);
        let mut hit = 0u64;
        let mut bi = 0usize;
        while bi < n_blks {
            let bm = _mm256_loadu_si256(bmax_ptr.add(bi) as *const __m256i);
            let m16 = movemask_u16x16(cmpge_epu16_256(bm, vt)) as u64;
            hit |= m16 << bi;
            bi += 16;
        }
        let valid_mask = if n_blks >= 64 { u64::MAX } else { (1u64 << n_blks) - 1 };
        hit & valid_mask
    }
}

#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn blk_hit_mask_and_skipped_max_avx2(
    bmax_ptr: *const u16,
    n_blks: usize,
    t_val: u16,
) -> (u64, u16) {
    unsafe {
        let vt = _mm256_set1_epi16(t_val as i16);
        let v_pow16 = _mm256_loadu_si256(POW16.as_ptr() as *const __m256i);
        let mut hit = 0u64;
        let mut v_skip_max = _mm256_setzero_si256();
        let mut bi = 0usize;
        while bi < n_blks {
            let mut bm = _mm256_loadu_si256(bmax_ptr.add(bi) as *const __m256i);
            if bi + 16 > n_blks {
                let tail_mask = ((1u32 << (n_blks - bi)) - 1) as u16;
                bm = _mm256_and_si256(bm, expand_mask16(tail_mask, v_pow16));
            }
            let ge = cmpge_epu16_256(bm, vt);
            let m16 = movemask_u16x16(ge) as u64;
            hit |= m16 << bi;
            let skipped = _mm256_andnot_si256(ge, bm);
            v_skip_max = _mm256_max_epu16(v_skip_max, skipped);
            bi += 16;
        }
        let valid_mask = if n_blks >= 64 { u64::MAX } else { (1u64 << n_blks) - 1 };
        (hit & valid_mask, hmax_epu16_256(v_skip_max))
    }
}

#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn probe_ge_bmax_avx2(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    blk_max: &[u16; 48],
    t_val: u16,
) -> (usize, u64, u16, u16, u64) {
    unsafe {
        let n_blks = active_blks.len();
        let (hit_mask, skip_max) = blk_hit_mask_and_skipped_max_avx2(blk_max.as_ptr(), n_blks, t_val);
        if hit_mask == 0 {
            return (0, 0, u16::MAX, skip_max, 0);
        }
        let vt = _mm256_set1_epi16(t_val as i16);
        let v_ffff = _mm256_set1_epi16(-1i16);
        let mut v_min_ge = v_ffff;
        let mut v_max_lt = _mm256_set1_epi16(skip_max as i16);
        let mut v_sum_u32 = _mm256_setzero_si256();
        let mut cnt = 0usize;
        let g_ptr = gains_u16.as_ptr();
        let mut hb = hit_mask;
        while hb != 0 {
            let bi = hb.trailing_zeros() as usize;
            hb &= hb - 1;
            let base = (*active_blks.get_unchecked(bi) as usize) << 4;
            let g = _mm256_loadu_si256(g_ptr.add(base) as *const __m256i);
            let ge = cmpge_epu16_256(g, vt);
            let m16 = movemask_u16x16(ge);
            cnt += m16.count_ones() as usize;
            let g_ge = _mm256_and_si256(g, ge);
            v_sum_u32 = _mm256_add_epi32(v_sum_u32, _mm256_cvtepu16_epi32(_mm256_castsi256_si128(g_ge)));
            v_sum_u32 = _mm256_add_epi32(v_sum_u32, _mm256_cvtepu16_epi32(_mm256_extracti128_si256::<1>(g_ge)));
            v_min_ge = _mm256_min_epu16(v_min_ge, _mm256_blendv_epi8(v_ffff, g, ge));
            v_max_lt = _mm256_max_epu16(v_max_lt, _mm256_andnot_si256(ge, g));
        }
        (
            cnt,
            hsum_u32_256(v_sum_u32),
            hmin_epu16_256(v_min_ge),
            hmax_epu16_256(v_max_lt),
            hit_mask,
        )
    }
}

#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn collect_ge_bmax_indices_avx2(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    mut hb: u64,
    t_val: u16,
    top_v: &mut [u16; MAX_N],
    limit: usize,
) -> usize {
    unsafe {
        let vt = _mm256_set1_epi16(t_val as i16);
        let g_ptr = gains_u16.as_ptr();
        let mut out = 0usize;
        while hb != 0 && out < limit {
            let bi = hb.trailing_zeros() as usize;
            hb &= hb - 1;
            let base = (*active_blks.get_unchecked(bi) as usize) << 4;
            let g = _mm256_loadu_si256(g_ptr.add(base) as *const __m256i);
            let mut m16 = movemask_u16x16(cmpge_epu16_256(g, vt));
            while m16 != 0 && out < limit {
                let lane = m16.trailing_zeros() as usize;
                m16 &= m16 - 1;
                *top_v.get_unchecked_mut(out) = (base + lane) as u16;
                out += 1;
            }
        }
        out
    }
}

#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn collect_eq_bmax_indices_avx2(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    mut hb: u64,
    eq_val: u16,
    top_v: &mut [u16; MAX_N],
    mut out: usize,
    limit: usize,
) -> usize {
    unsafe {
        let ve = _mm256_set1_epi16(eq_val as i16);
        let g_ptr = gains_u16.as_ptr();
        while hb != 0 && out < limit {
            let bi = hb.trailing_zeros() as usize;
            hb &= hb - 1;
            let base = (*active_blks.get_unchecked(bi) as usize) << 4;
            let g = _mm256_loadu_si256(g_ptr.add(base) as *const __m256i);
            let mut m16 = movemask_u16x16(_mm256_cmpeq_epi16(g, ve));
            while m16 != 0 && out < limit {
                let lane = m16.trailing_zeros() as usize;
                m16 &= m16 - 1;
                *top_v.get_unchecked_mut(out) = (base + lane) as u16;
                out += 1;
            }
        }
        out
    }
}

/// Compresses matching elements from a 16-runner block `(g0, g1)` into `cand_ptr[n..]` as `(g << 16) | v`.
#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn compress_block_packed_avx2(
    g0: __m128i,
    g1: __m128i,
    m16: u16,
    base: usize,
    lane_lo: __m128i,
    lane_hi: __m128i,
    cand_ptr: *mut u32,
    n: &mut usize,
) {
    unsafe {
        let lo8 = (m16 & 0xFF) as usize;
        let hi8 = (m16 >> 8) as usize;
        let v_base = _mm_set1_epi16(base as i16);
        if lo8 != 0 {
            let tbl0 = _mm_loadu_si128(COMPRESS_U16X8_TBL.0.get_unchecked(lo8).as_ptr() as *const __m128i);
            let cg0 = _mm_shuffle_epi8(g0, tbl0);
            let cv0 = _mm_shuffle_epi8(_mm_add_epi16(v_base, lane_lo), tbl0);
            _mm_storeu_si128(cand_ptr.add(*n) as *mut __m128i, _mm_unpacklo_epi16(cv0, cg0));
            _mm_storeu_si128(cand_ptr.add(*n + 4) as *mut __m128i, _mm_unpackhi_epi16(cv0, cg0));
            *n += *POPCNT8.get_unchecked(lo8) as usize;
        }
        if hi8 != 0 {
            let tbl1 = _mm_loadu_si128(COMPRESS_U16X8_TBL.0.get_unchecked(hi8).as_ptr() as *const __m128i);
            let cg1 = _mm_shuffle_epi8(g1, tbl1);
            let cv1 = _mm_shuffle_epi8(_mm_add_epi16(v_base, lane_hi), tbl1);
            _mm_storeu_si128(cand_ptr.add(*n) as *mut __m128i, _mm_unpacklo_epi16(cv1, cg1));
            _mm_storeu_si128(cand_ptr.add(*n + 4) as *mut __m128i, _mm_unpackhi_epi16(cv1, cg1));
            *n += *POPCNT8.get_unchecked(hi8) as usize;
        }
    }
}

#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn collect_and_finish_top_bmax_avx2(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    mut hb: u64,
    t_val: u16,
    rem: usize,
    prune_sum_w: u64,
    max_all: u16,
    need_top_v: bool,
    top_v: &mut [u16; MAX_N],
) -> (u64, u16, u16, u16) {
    unsafe {
        let vt = _mm256_set1_epi16(t_val as i16);
        let lane_lo = _mm_loadu_si128(LANE_LO.as_ptr() as *const __m128i);
        let lane_hi = _mm_loadu_si128(LANE_HI.as_ptr() as *const __m128i);
        let g_ptr = gains_u16.as_ptr();
        let mut cand = [0u32; 56];
        let cand_ptr = cand.as_mut_ptr();
        let mut n = 0usize;
        while hb != 0 {
            let bi = hb.trailing_zeros() as usize;
            hb &= hb - 1;
            let base = (*active_blks.get_unchecked(bi) as usize) << 4;
            let g = _mm256_loadu_si256(g_ptr.add(base) as *const __m256i);
            let m16 = movemask_u16x16(cmpge_epu16_256(g, vt));
            if m16 != 0 {
                compress_block_packed_avx2(
                    _mm256_castsi256_si128(g),
                    _mm256_extracti128_si256::<1>(g),
                    m16,
                    base,
                    lane_lo,
                    lane_hi,
                    cand_ptr,
                    &mut n,
                );
            }
        }
        debug_assert!(n > rem);
        if rem <= 15 && n <= 32 {
            let top8_only = rem <= 7;
            let mut out = [0u32; 16];
            let out_ptr = out.as_mut_ptr();
            if top8_only && n <= 8 {
                let r0 = sort8_u32_desc_256(_mm256_loadu_si256(cand_ptr as *const __m256i));
                _mm256_storeu_si256(out_ptr as *mut __m256i, r0);
            } else if n <= 16 {
                let (r0, r1) = sort16_u32_desc_256(
                    _mm256_loadu_si256(cand_ptr as *const __m256i),
                    _mm256_loadu_si256(cand_ptr.add(8) as *const __m256i),
                    top8_only,
                );
                _mm256_storeu_si256(out_ptr as *mut __m256i, r0);
                if !top8_only {
                    _mm256_storeu_si256(out_ptr.add(8) as *mut __m256i, r1);
                }
            } else {
                let (r0, r1) = top16_of_32_u32_desc_256(cand_ptr, top8_only);
                _mm256_storeu_si256(out_ptr as *mut __m256i, r0);
                if !top8_only {
                    _mm256_storeu_si256(out_ptr.add(8) as *mut __m256i, r1);
                }
            }
            let mut top_sum = 0u64;
            for r in 0..rem {
                top_sum += (*out_ptr.add(r) >> 16) as u64;
            }
            let kth = (*out_ptr.add(rem - 1) >> 16) as u16;
            let g_next = (*out_ptr.add(rem) >> 16) as u16;
            if need_top_v && top_sum >= prune_sum_w {
                for r in 0..rem {
                    *top_v.get_unchecked_mut(r) = (*out_ptr.add(r) & 0xFFFF) as u16;
                }
            }
            return (top_sum, kth, max_all, g_next);
        }
        cand[..n].sort_unstable_by(|a, b| b.cmp(a));
        let mut top_sum = 0u64;
        for r in 0..rem {
            top_sum += (*cand_ptr.add(r) >> 16) as u64;
        }
        let kth = (*cand_ptr.add(rem - 1) >> 16) as u16;
        let g_next = (*cand_ptr.add(rem) >> 16) as u16;
        if need_top_v && top_sum >= prune_sum_w {
            for r in 0..rem {
                *top_v.get_unchecked_mut(r) = (*cand_ptr.add(r) & 0xFFFF) as u16;
            }
        }
        (top_sum, kth, max_all, g_next)
    }
}

#[cfg_attr(target_feature = "avx2", inline(never))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
unsafe fn extract_top_rem_bmax_fallback_avx2(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    blk_max: &[u16; 48],
    rem: usize,
    prune_sum_w: u64,
    hint_kth: u16,
    max_all: u16,
    need_top_v: bool,
    top_v: &mut [u16; MAX_N],
) -> (u64, u16, u16, u16) {
    unsafe {
        let n_blks = active_blks.len();
        let bmax_ptr = blk_max.as_ptr();
        let cand_cap = if rem <= 15 { 32 } else { (rem + 12).min(28) };
        let t0 = compute_probe0_t0(rem, prune_sum_w, hint_kth).min(max_all).max(1);
        let (cnt_ge, sum_ge, min_ge, max_lt, hb0) = probe_ge_bmax_avx2(gains_u16, active_blks, blk_max, t0);

        let mut lo: u16;
        let mut hi: u16;
        let mut from_below = false;
        let mut jump_hint = 0u16;
        if cnt_ge == rem {
            if sum_ge < prune_sum_w || !need_top_v {
                return (sum_ge, min_ge, max_all, max_lt);
            }
            let written = collect_ge_bmax_indices_avx2(gains_u16, active_blks, hb0, t0, top_v, rem);
            debug_assert_eq!(written, rem);
            return (sum_ge, min_ge, max_all, max_lt);
        } else if cnt_ge > rem {
            let ub_hi = sum_ge.saturating_sub(((cnt_ge - rem) as u64) * (min_ge as u64));
            if ub_hi < prune_sum_w {
                return (ub_hi, min_ge, max_all, min_ge);
            }
            if cnt_ge <= cand_cap {
                return collect_and_finish_top_bmax_avx2(
                    gains_u16, active_blks, hb0, t0, rem, prune_sum_w, max_all, need_top_v, top_v,
                );
            }
            lo = min_ge.max(t0);
            hi = max_all;
            let mean = (sum_ge / (cnt_ge as u64)) as u16;
            if cnt_ge > (rem << 1) && max_all > mean {
                let span = (max_all - mean) as u64;
                jump_hint = max_all.saturating_sub(((span * (rem as u64)) / ((cnt_ge >> 1) as u64)) as u16);
            } else {
                jump_hint = mean;
            }
        } else {
            let ub = sum_ge + ((rem - cnt_ge) as u64) * (max_lt as u64);
            if ub < prune_sum_w {
                return (ub, max_lt, max_all, max_lt);
            }
            if max_lt == 0 {
                if need_top_v {
                    let written = if cnt_ge > 0 {
                        collect_ge_bmax_indices_avx2(gains_u16, active_blks, hb0, t0, top_v, cnt_ge)
                    } else {
                        0
                    };
                    top_v.get_unchecked_mut(written..rem).fill(0);
                }
                return (sum_ge, 0, max_all, 0);
            }
            lo = 1;
            hi = max_lt.min(t0.saturating_sub(1));
            from_below = true;
        }

        let mut iter = 0u32;
        while lo < hi {
            let mid = if iter == 0 {
                if jump_hint > lo && jump_hint <= hi {
                    jump_hint
                } else if from_below && hi - lo >= 2 {
                    hi.saturating_sub(((hi - lo) >> 4).max(1)).max(lo + 1)
                } else {
                    lo + ((hi - lo + 1) >> 1)
                }
            } else {
                lo + ((hi - lo + 1) >> 1)
            };
            iter += 1;
            let (c, s, mge, mlt, hb) = probe_ge_bmax_avx2(gains_u16, active_blks, blk_max, mid);
            if c == rem {
                if s < prune_sum_w || !need_top_v {
                    return (s, mge, max_all, mlt);
                }
                let written = collect_ge_bmax_indices_avx2(gains_u16, active_blks, hb, mid, top_v, rem);
                debug_assert_eq!(written, rem);
                return (s, mge, max_all, mlt);
            } else if c > rem {
                let ub_hi = s.saturating_sub(((c - rem) as u64) * (mge as u64));
                if ub_hi < prune_sum_w {
                    return (ub_hi, mge, max_all, mge);
                }
                if c <= cand_cap {
                    return collect_and_finish_top_bmax_avx2(
                        gains_u16, active_blks, hb, mid, rem, prune_sum_w, max_all, need_top_v, top_v,
                    );
                }
                lo = mge.max(mid);
            } else {
                let ub = s + ((rem - c) as u64) * (mlt as u64);
                if ub < prune_sum_w {
                    return (ub, mlt, max_all, mlt);
                }
                if mlt == 0 {
                    if need_top_v {
                        let written = if c > 0 {
                            collect_ge_bmax_indices_avx2(gains_u16, active_blks, hb, mid, top_v, c)
                        } else {
                            0
                        };
                        top_v.get_unchecked_mut(written..rem).fill(0);
                    }
                    return (s, 0, max_all, 0);
                }
                hi = mlt.min(mid.saturating_sub(1));
            }
        }

        if lo == 1 {
            let (c1, s1, _, _, hb1) = probe_ge_bmax_avx2(gains_u16, active_blks, blk_max, 1);
            if c1 < rem {
                if need_top_v {
                    let written = if c1 > 0 {
                        collect_ge_bmax_indices_avx2(gains_u16, active_blks, hb1, 1, top_v, c1)
                    } else {
                        0
                    };
                    top_v.get_unchecked_mut(written..rem).fill(0);
                }
                return (s1, 0, max_all, 0);
            }
        }

        let kth = lo;
        let (cnt_gt, sum_gt, hb_gt) = if kth == u16::MAX {
            (0usize, 0u64, 0u64)
        } else {
            let (cg, sg, _, _, hb) = probe_ge_bmax_avx2(gains_u16, active_blks, blk_max, kth + 1);
            (cg, sg, hb)
        };
        debug_assert!(cnt_gt < rem);
        let top_sum = sum_gt + ((rem - cnt_gt) as u64) * (kth as u64);
        if top_sum < prune_sum_w || !need_top_v {
            return (top_sum, kth, max_all, kth);
        }
        let written = if cnt_gt > 0 {
            collect_ge_bmax_indices_avx2(gains_u16, active_blks, hb_gt, kth + 1, top_v, cnt_gt)
        } else {
            0
        };
        let (hb_eq, _) = blk_hit_mask_and_skipped_max_avx2(bmax_ptr, n_blks, kth);
        collect_eq_bmax_indices_avx2(gains_u16, active_blks, hb_eq, kth, top_v, written, rem);
        (top_sum, kth, max_all, kth)
    }
}

#[cfg_attr(target_feature = "avx2", inline(never))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
pub(super) unsafe fn extract_top_rem_bmax_avx2(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    blk_max: &[u16; 48],
    rem: usize,
    prune_sum_w: u64,
    hint_kth: u16,
    need_top_v: bool,
    top_v: &mut [u16; MAX_N],
) -> (u64, u16, u16, u16) {
    debug_assert!((1..=MAX_N).contains(&rem));
    unsafe {
        let n_blks = active_blks.len();
        let bmax_ptr = blk_max.as_ptr();
        let top_bm = top16_bmax_avx2(bmax_ptr, n_blks);
        let max_all = *top_bm.get_unchecked(0);
        if max_all == 0 {
            if need_top_v {
                top_v.get_unchecked_mut(..rem).fill(0);
            }
            return (0, 0, 0, 0);
        }
        let max_ub = (max_all as u64) * (rem as u64);
        if max_ub < prune_sum_w {
            return (max_ub, max_all, max_all, max_all);
        }
        if rem == 1 {
            let (c_max, _, _, mlt_max, hb_max) = probe_ge_bmax_avx2(gains_u16, active_blks, blk_max, max_all);
            let gn = if c_max == 1 { mlt_max } else { max_all };
            if need_top_v {
                collect_eq_bmax_indices_avx2(gains_u16, active_blks, hb_max, max_all, top_v, 0, 1);
            }
            return (max_all as u64, max_all, max_all, gn);
        }

        if rem <= 15 && n_blks > rem {
            let b_rem = *top_bm.get_unchecked(rem);
            if b_rem >= 1 {
                let mut hb = blk_hit_mask_only_avx2(bmax_ptr, n_blks, b_rem);
                let vt = _mm256_set1_epi16(b_rem as i16);
                let lane_lo = _mm_loadu_si128(LANE_LO.as_ptr() as *const __m128i);
                let lane_hi = _mm_loadu_si128(LANE_HI.as_ptr() as *const __m128i);
                let g_ptr = gains_u16.as_ptr();
                let mut cand = [0u32; 56];
                let cand_ptr = cand.as_mut_ptr();
                let mut n = 0usize;
                let mut overflow = false;
                while hb != 0 {
                    let bi = hb.trailing_zeros() as usize;
                    hb &= hb - 1;
                    let base = (*active_blks.get_unchecked(bi) as usize) << 4;
                    let g = _mm256_loadu_si256(g_ptr.add(base) as *const __m256i);
                    let m16 = movemask_u16x16(cmpge_epu16_256(g, vt));
                    if m16 != 0 {
                        compress_block_packed_avx2(
                            _mm256_castsi256_si128(g),
                            _mm256_extracti128_si256::<1>(g),
                            m16,
                            base,
                            lane_lo,
                            lane_hi,
                            cand_ptr,
                            &mut n,
                        );
                        if n > 32 {
                            overflow = true;
                            break;
                        }
                    }
                }
                if !overflow {
                    let top8_only = rem <= 7;
                    let mut out = [0u32; 16];
                    let out_ptr = out.as_mut_ptr();
                    if top8_only && n <= 8 {
                        let r0 = sort8_u32_desc_256(_mm256_loadu_si256(cand_ptr as *const __m256i));
                        _mm256_storeu_si256(out_ptr as *mut __m256i, r0);
                    } else if n <= 16 {
                        let (r0, r1) = sort16_u32_desc_256(
                            _mm256_loadu_si256(cand_ptr as *const __m256i),
                            _mm256_loadu_si256(cand_ptr.add(8) as *const __m256i),
                            top8_only,
                        );
                        _mm256_storeu_si256(out_ptr as *mut __m256i, r0);
                        if !top8_only {
                            _mm256_storeu_si256(out_ptr.add(8) as *mut __m256i, r1);
                        }
                    } else {
                        let (r0, r1) = top16_of_32_u32_desc_256(cand_ptr, top8_only);
                        _mm256_storeu_si256(out_ptr as *mut __m256i, r0);
                        if !top8_only {
                            _mm256_storeu_si256(out_ptr.add(8) as *mut __m256i, r1);
                        }
                    }
                    let mut top_sum = 0u64;
                    for r in 0..rem {
                        top_sum += (*out_ptr.add(r) >> 16) as u64;
                    }
                    let kth = (*out_ptr.add(rem - 1) >> 16) as u16;
                    let g_next = (*out_ptr.add(rem) >> 16) as u16;
                    if need_top_v && top_sum >= prune_sum_w {
                        for r in 0..rem {
                            *top_v.get_unchecked_mut(r) = (*out_ptr.add(r) & 0xFFFF) as u16;
                        }
                    }
                    return (top_sum, kth, max_all, g_next);
                }
            }
        }

        extract_top_rem_bmax_fallback_avx2(
            gains_u16, active_blks, blk_max, rem, prune_sum_w, hint_kth, max_all, need_top_v, top_v,
        )
    }
}

#[cfg_attr(target_feature = "avx2", inline(never))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
pub(super) unsafe fn extract_sib_top_bmax_avx2(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    active_blk_masks: &[u16],
    blk_max: &[u16; 48],
    k_cap: usize,
    parent_kth: u16,
    out: &mut [(u16, u16); 64],
) -> usize {
    let n_blks = active_blks.len();
    if n_blks == 0 || k_cap == 0 {
        return 0;
    }
    unsafe {
        let g_ptr = gains_u16.as_ptr();
        let v_pow16 = _mm256_loadu_si256(POW16.as_ptr() as *const __m256i);

        if parent_kth > 1 {
            let t0 = parent_kth.saturating_sub(parent_kth >> 3).max(1);
            let mut hb = blk_hit_mask_only_avx2(blk_max.as_ptr(), n_blks, t0);
            if hb != 0 {
                let vt = _mm256_set1_epi16(t0 as i16);
                let lane_lo = _mm_loadu_si128(LANE_LO.as_ptr() as *const __m128i);
                let lane_hi = _mm_loadu_si128(LANE_HI.as_ptr() as *const __m128i);
                let mut cand = [0u32; 80];
                let cand_ptr = cand.as_mut_ptr();
                let mut n = 0usize;
                let mut overflow = false;
                while hb != 0 {
                    let bi = hb.trailing_zeros() as usize;
                    hb &= hb - 1;
                    let base = (*active_blks.get_unchecked(bi) as usize) << 4;
                    let g = _mm256_and_si256(
                        _mm256_loadu_si256(g_ptr.add(base) as *const __m256i),
                        expand_mask16(*active_blk_masks.get_unchecked(bi), v_pow16),
                    );
                    let m16 = movemask_u16x16(cmpge_epu16_256(g, vt));
                    if m16 != 0 {
                        compress_block_packed_avx2(
                            _mm256_castsi256_si128(g),
                            _mm256_extracti128_si256::<1>(g),
                            m16,
                            base,
                            lane_lo,
                            lane_hi,
                            cand_ptr,
                            &mut n,
                        );
                        if n > 64 {
                            overflow = true;
                            break;
                        }
                    }
                }
                if !overflow && n >= k_cap {
                    if n <= 16 {
                        let (r0, r1) = sort16_u32_desc_256(
                            _mm256_loadu_si256(cand_ptr as *const __m256i),
                            _mm256_loadu_si256(cand_ptr.add(8) as *const __m256i),
                            k_cap <= 8,
                        );
                        _mm256_storeu_si256(cand_ptr as *mut __m256i, r0);
                        if k_cap > 8 {
                            _mm256_storeu_si256(cand_ptr.add(8) as *mut __m256i, r1);
                        }
                    } else if n <= 32 && k_cap <= 16 {
                        let (r0, r1) = top16_of_32_u32_desc_256(cand_ptr, k_cap <= 8);
                        _mm256_storeu_si256(cand_ptr as *mut __m256i, r0);
                        if k_cap > 8 {
                            _mm256_storeu_si256(cand_ptr.add(8) as *mut __m256i, r1);
                        }
                    } else {
                        cand[..n].sort_unstable_by(|a, b| b.cmp(a));
                    }
                    for i in 0..k_cap {
                        let pk = *cand_ptr.add(i);
                        *out.get_unchecked_mut(i) = ((pk >> 16) as u16, (pk & 0xFFFF) as u16);
                    }
                    return k_cap;
                }
            }
        }

        let mut sib_k = 0usize;
        let mut kth_cap = 0u16;
        let mut vkth = _mm256_setzero_si256();
        for bi in 0..n_blks {
            if sib_k == k_cap && *blk_max.get_unchecked(bi) <= kth_cap {
                continue;
            }
            let base = (*active_blks.get_unchecked(bi) as usize) << 4;
            let amask_u16 = *active_blk_masks.get_unchecked(bi);
            if sib_k < k_cap {
                let mut m16 = amask_u16;
                while m16 != 0 {
                    let lane = m16.trailing_zeros() as usize;
                    m16 &= m16 - 1;
                    let v = base + lane;
                    let gv = *g_ptr.add(v);
                    if sib_k < k_cap {
                        let mut j = sib_k;
                        while j > 0 && out.get_unchecked(j - 1).0 < gv {
                            *out.get_unchecked_mut(j) = *out.get_unchecked(j - 1);
                            j -= 1;
                        }
                        *out.get_unchecked_mut(j) = (gv, v as u16);
                        sib_k += 1;
                        if sib_k == k_cap {
                            kth_cap = out.get_unchecked(k_cap - 1).0;
                            vkth = _mm256_set1_epi16(kth_cap as i16);
                        }
                    } else if gv > kth_cap {
                        let mut j = k_cap - 1;
                        while j > 0 && out.get_unchecked(j - 1).0 < gv {
                            *out.get_unchecked_mut(j) = *out.get_unchecked(j - 1);
                            j -= 1;
                        }
                        *out.get_unchecked_mut(j) = (gv, v as u16);
                        kth_cap = out.get_unchecked(k_cap - 1).0;
                        vkth = _mm256_set1_epi16(kth_cap as i16);
                    }
                }
            } else {
                let g = _mm256_and_si256(
                    _mm256_loadu_si256(g_ptr.add(base) as *const __m256i),
                    expand_mask16(amask_u16, v_pow16),
                );
                let mut hit = movemask_u16x16(cmpgt_epu16_256(g, vkth));
                while hit != 0 {
                    let lane = hit.trailing_zeros() as usize;
                    hit &= hit - 1;
                    let v = base + lane;
                    let gv = *g_ptr.add(v);
                    if gv > kth_cap {
                        let mut j = k_cap - 1;
                        while j > 0 && out.get_unchecked(j - 1).0 < gv {
                            *out.get_unchecked_mut(j) = *out.get_unchecked(j - 1);
                            j -= 1;
                        }
                        *out.get_unchecked_mut(j) = (gv, v as u16);
                        kth_cap = out.get_unchecked(k_cap - 1).0;
                    }
                }
                vkth = _mm256_set1_epi16(kth_cap as i16);
            }
        }
        sib_k
    }
}

#[cfg_attr(target_feature = "avx2", inline(always))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
pub(super) unsafe fn extract_top_rem_avx2(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    rem: usize,
    top_v: &mut [u16; MAX_N],
) -> (u64, u16, u16) {
    debug_assert!((1..=MAX_N).contains(&rem));
    unsafe {
        let mut top_pk = [0u32; MAX_N];
        let mut kth = 0u16;
        let mut vkth = _mm256_setzero_si256();
        let g_ptr = gains_u16.as_ptr();
        for &blk in active_blks {
            let base = (blk as usize) << 4;
            let g = _mm256_loadu_si256(g_ptr.add(base) as *const __m256i);
            let mut hit = movemask_u16x16(cmpgt_epu16_256(g, vkth));
            if hit != 0 {
                while hit != 0 {
                    let lane = hit.trailing_zeros() as usize;
                    hit &= hit - 1;
                    let v = base + lane;
                    let gv = *g_ptr.add(v);
                    if gv > kth {
                        let pk = ((gv as u32) << 10) | (v as u32);
                        let mut j = rem - 1;
                        while j > 0 && (*top_pk.get_unchecked(j - 1) >> 10) < (gv as u32) {
                            *top_pk.get_unchecked_mut(j) = *top_pk.get_unchecked(j - 1);
                            j -= 1;
                        }
                        *top_pk.get_unchecked_mut(j) = pk;
                        kth = (*top_pk.get_unchecked(rem - 1) >> 10) as u16;
                    }
                }
                vkth = _mm256_set1_epi16(kth as i16);
            }
        }
        let mut top_sum = 0u64;
        for r in 0..rem {
            let pk = *top_pk.get_unchecked(r);
            *top_v.get_unchecked_mut(r) = (pk & 0x3FF) as u16;
            top_sum += (pk >> 10) as u64;
        }
        (top_sum, kth, (*top_pk.get_unchecked(0) >> 10) as u16)
    }
}

// ---------------- Bound (E) Block Pruning (256-bit AVX2) ----------------

#[cfg_attr(target_feature = "avx2", inline(never))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2,popcnt"))]
pub(super) unsafe fn prune_e_blocks_avx2<const NW: usize>(
    gains_u16: &[u16; 656],
    active_blks: &mut [u16; 41],
    active_blk_masks: &mut [u16; 41],
    blk_max: &mut [u16; 48],
    n_blks: &mut usize,
    forb_w: &mut [u64; NW],
    sum_w: u64,
    top_rem_sum: u64,
    kth: u16,
) -> u32 {
    let ub_rem_m1 = top_rem_sum - (kth as u64);
    if sum_w <= ub_rem_m1 {
        return 0;
    }
    let del_thresh = (sum_w - ub_rem_m1) as u16;
    unsafe {
        let sign = _mm256_set1_epi16(i16::MIN);
        let vthresh_xor = _mm256_xor_si256(_mm256_set1_epi16(del_thresh as i16), sign);
        let g_ptr = gains_u16.as_ptr();
        let mut del_w = [0u64; NW];
        let mut write_bi = 0usize;
        let nb = *n_blks;
        let mut bi = 0usize;
        while bi + 1 < nb {
            let blk0 = *active_blks.get_unchecked(bi);
            let blk1 = *active_blks.get_unchecked(bi + 1);
            let avail0 = *active_blk_masks.get_unchecked(bi);
            let avail1 = *active_blk_masks.get_unchecked(bi + 1);
            let bm0 = *blk_max.get_unchecked(bi);
            let bm1 = *blk_max.get_unchecked(bi + 1);
            let base0 = (blk0 as usize) << 4;
            let base1 = (blk1 as usize) << 4;
            let g0 = _mm256_loadu_si256(g_ptr.add(base0) as *const __m256i);
            let g1 = _mm256_loadu_si256(g_ptr.add(base1) as *const __m256i);
            let lt0 = _mm256_cmpgt_epi16(vthresh_xor, _mm256_xor_si256(g0, sign));
            let lt1 = _mm256_cmpgt_epi16(vthresh_xor, _mm256_xor_si256(g1, sign));
            let del0 = movemask_u16x16(lt0) & avail0;
            let del1 = movemask_u16x16(lt1) & avail1;
            let wi0 = (blk0 as usize) >> 2;
            let s0 = (blk0 as usize) & 3;
            *del_w.get_unchecked_mut(wi0) |= (del0 as u64) << (s0 << 4);
            let wi1 = (blk1 as usize) >> 2;
            let s1 = (blk1 as usize) & 3;
            *del_w.get_unchecked_mut(wi1) |= (del1 as u64) << (s1 << 4);
            let rem0 = avail0 & !del0;
            *active_blks.get_unchecked_mut(write_bi) = blk0;
            *active_blk_masks.get_unchecked_mut(write_bi) = rem0;
            *blk_max.get_unchecked_mut(write_bi) = bm0;
            write_bi += (rem0 != 0) as usize;
            let rem1 = avail1 & !del1;
            *active_blks.get_unchecked_mut(write_bi) = blk1;
            *active_blk_masks.get_unchecked_mut(write_bi) = rem1;
            *blk_max.get_unchecked_mut(write_bi) = bm1;
            write_bi += (rem1 != 0) as usize;
            bi += 2;
        }
        if bi < nb {
            let blk = *active_blks.get_unchecked(bi);
            let avail16 = *active_blk_masks.get_unchecked(bi);
            let base = (blk as usize) << 4;
            let g = _mm256_loadu_si256(g_ptr.add(base) as *const __m256i);
            let lt = _mm256_cmpgt_epi16(vthresh_xor, _mm256_xor_si256(g, sign));
            let del16 = movemask_u16x16(lt) & avail16;
            let wi = (blk as usize) >> 2;
            let s = (blk as usize) & 3;
            *del_w.get_unchecked_mut(wi) |= (del16 as u64) << (s << 4);
            let rem16 = avail16 & !del16;
            *active_blks.get_unchecked_mut(write_bi) = blk;
            *active_blk_masks.get_unchecked_mut(write_bi) = rem16;
            *blk_max.get_unchecked_mut(write_bi) = *blk_max.get_unchecked(bi);
            write_bi += (rem16 != 0) as usize;
        }
        let mut round_del = 0u32;
        let mut wi = 0;
        while wi < NW {
            let dw = *del_w.get_unchecked(wi);
            if dw != 0 {
                *forb_w.get_unchecked_mut(wi) |= dw;
                round_del += dw.count_ones();
            }
            wi += 1;
        }
        zero_bmax_tail_avx2(blk_max.as_mut_ptr(), write_bi);
        *n_blks = write_bi;
        round_del
    }
}

// ---------------- Weight Init / Update / Rescale + LUT Maintenance (AVX2) ----------------

/// Builds delta LUTs for `wgain_delta_r0_pattab` on x86_64 AVX2.
/// Returns `(delta_sum_w, is_u7, n_d8, n_d16)`.
#[cfg_attr(target_feature = "avx2", inline(never))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
pub(super) unsafe fn build_delta_r0_luts_avx2<const NW: usize>(
    ct: &CoverTables,
    delta_uncov: &SmallBitSet<NW>,
    parent_w: &[u16],
    u8_guaranteed: bool,
    scratch: &mut WGainScratch,
) -> (u64, bool, usize, usize) {
    unsafe {
        let mut v_sum = _mm256_setzero_si256();
        let t0 = bcast_lut128(NIB_TBL_0.as_ptr());
        let t1 = bcast_lut128(NIB_TBL_1.as_ptr());
        let t2 = bcast_lut128(NIB_TBL_2.as_ptr());
        let t3 = bcast_lut128(NIB_TBL_3.as_ptr());
        let mut v_max_u8_nib = _mm_setzero_si128();
        let mut max_u8_scalar = 0u16;
        let d_addrs = scratch.d_row_addrs.as_mut_ptr();
        let d_luts = scratch.d_luts.as_mut_ptr();
        let d16_addrs = scratch.d16_row_addrs.as_mut_ptr();
        let d16_lo = scratch.d16_luts_lo.as_mut_ptr();
        let d16_hi = scratch.d16_luts_hi.as_mut_ptr();
        let mask_base = ct.mask_nibs.as_ptr() as usize;
        let n_v_pad = ct.n_v_pad;
        let mut n_d8 = 0usize;
        let mut n_d16 = 0usize;

        if u8_guaranteed {
            let mut nw_i = 0;
            while nw_i < NW {
                let mut uw = delta_uncov.w[nw_i];
                while uw != 0 {
                    let k = (uw.trailing_zeros() >> 3) as usize;
                    let ub = ((uw >> (k << 3)) & 0xFF) as usize;
                    uw &= !(0xFFu64 << (k << 3));
                    let t8 = (nw_i << 6) + (k << 3);
                    let um = _mm_loadu_si128(BYTE_TO_U16_MASK.get_unchecked(ub).as_ptr() as *const __m128i);
                    let vw = _mm_and_si128(_mm_loadu_si128(parent_w.as_ptr().add(t8) as *const __m128i), um);
                    v_sum = _mm256_add_epi32(v_sum, _mm256_cvtepu16_epi32(vw));
                    let p2 = _mm_hadd_epi16(vw, vw);
                    let p4 = _mm_hadd_epi16(p2, p2);
                    v_max_u8_nib = _mm_max_epu16(v_max_u8_nib, p4);
                    let (lut0, lut1) = build_luts_pair_8bit_avx2(vw, t0, t1, t2, t3);
                    let nb0 = (nw_i << 4) + (k << 1);
                    *d_addrs.add(n_d8) = mask_base + nb0 * n_v_pad;
                    _mm_storeu_si128((*d_luts.add(n_d8)).as_mut_ptr() as *mut __m128i, lut0);
                    n_d8 += ((ub & 0x0F) != 0) as usize;
                    *d_addrs.add(n_d8) = mask_base + (nb0 + 1) * n_v_pad;
                    _mm_storeu_si128((*d_luts.add(n_d8)).as_mut_ptr() as *mut __m128i, lut1);
                    n_d8 += ((ub & 0xF0) != 0) as usize;
                }
                nw_i += 1;
            }
        } else {
            let mut nw_i = 0;
            while nw_i < NW {
                let mut uw = delta_uncov.w[nw_i];
                while uw != 0 {
                    let k = (uw.trailing_zeros() >> 3) as usize;
                    let ub = ((uw >> (k << 3)) & 0xFF) as usize;
                    uw &= !(0xFFu64 << (k << 3));
                    let t8 = (nw_i << 6) + (k << 3);
                    let um = _mm_loadu_si128(BYTE_TO_U16_MASK.get_unchecked(ub).as_ptr() as *const __m128i);
                    let vw = _mm_and_si128(_mm_loadu_si128(parent_w.as_ptr().add(t8) as *const __m128i), um);
                    v_sum = _mm256_add_epi32(v_sum, _mm256_cvtepu16_epi32(vw));
                    let p2 = _mm_hadd_epi16(vw, vw);
                    let p4 = _mm_hadd_epi16(p2, p2);
                    let sum_pair = _mm_cvtsi128_si32(p4) as u32;
                    let nb0 = (nw_i << 4) + (k << 1);
                    if (sum_pair & 0xFF00_FF00) == 0 {
                        v_max_u8_nib = _mm_max_epu16(v_max_u8_nib, p4);
                        let (lut0, lut1) = build_luts_pair_8bit_avx2(vw, t0, t1, t2, t3);
                        *d_addrs.add(n_d8) = mask_base + nb0 * n_v_pad;
                        _mm_storeu_si128((*d_luts.add(n_d8)).as_mut_ptr() as *mut __m128i, lut0);
                        n_d8 += ((ub & 0x0F) != 0) as usize;
                        *d_addrs.add(n_d8) = mask_base + (nb0 + 1) * n_v_pad;
                        _mm_storeu_si128((*d_luts.add(n_d8)).as_mut_ptr() as *mut __m128i, lut1);
                        n_d8 += ((ub & 0xF0) != 0) as usize;
                    } else {
                        if (ub & 0x0F) != 0 {
                            let addr = mask_base + nb0 * n_v_pad;
                            if build_nib_lut_2way_lo4_avx2(
                                vw,
                                (*d_luts.add(n_d8)).as_mut_ptr(),
                                (*d16_lo.add(n_d16)).as_mut_ptr(),
                                (*d16_hi.add(n_d16)).as_mut_ptr(),
                            ) {
                                *d16_addrs.add(n_d16) = addr;
                                n_d16 += 1;
                            } else {
                                *d_addrs.add(n_d8) = addr;
                                n_d8 += 1;
                                max_u8_scalar = max_u8_scalar.max((sum_pair & 0xFFFF) as u16);
                            }
                        }
                        if (ub & 0xF0) != 0 {
                            let addr = mask_base + (nb0 + 1) * n_v_pad;
                            if build_nib_lut_2way_lo4_avx2(
                                _mm_srli_si128::<8>(vw),
                                (*d_luts.add(n_d8)).as_mut_ptr(),
                                (*d16_lo.add(n_d16)).as_mut_ptr(),
                                (*d16_hi.add(n_d16)).as_mut_ptr(),
                            ) {
                                *d16_addrs.add(n_d16) = addr;
                                n_d16 += 1;
                            } else {
                                *d_addrs.add(n_d8) = addr;
                                n_d8 += 1;
                                max_u8_scalar = max_u8_scalar.max((sum_pair >> 16) as u16);
                            }
                        }
                    }
                }
                nw_i += 1;
            }
        }
        let delta_sum_w = hsum_u32_256(v_sum);
        // Only lanes 0 and 1 of p4 hold the two nibble sums (duplicated in lanes 2..7 too)
        let is_u7 = hmax_epu16_128(v_max_u8_nib).max(max_u8_scalar) <= 127;
        (delta_sum_w, is_u7, n_d8, n_d16)
    }
}

/// Builds weights & LUTs for `wgain_warm_r0_pattab` on x86_64 AVX2.
/// Returns `None` if any active uncovered time has zero parent weight (`WarmR0Result::Uninit`).
#[cfg_attr(target_feature = "avx2", inline(never))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
pub(super) unsafe fn build_warm_r0_luts_avx2<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    parent_w: &[u16],
    w_cap_hard: u16,
    scratch: &mut WGainScratch,
) -> Option<(u64, u16, usize, usize, usize)> {
    unsafe {
        let v_cap = _mm_set1_epi16(w_cap_hard as i16);
        let z128 = _mm_setzero_si128();
        let mut v_sum = _mm256_setzero_si256();
        let mut v_max = z128;
        let w_ptr = scratch.w_u16.as_mut_ptr();
        let mut n_act = 0usize;
        let mut n_u8 = 0usize;
        let mut n_u16 = 0usize;
        let mut nw_i = 0;
        while nw_i < NW {
            let uw = uncov.w[nw_i];
            let base_t = nw_i << 6;
            if uw != 0 {
                for k in 0..8usize {
                    let t8 = base_t + (k << 3);
                    if t8 >= ct.half {
                        break;
                    }
                    let ub = ((uw >> (k << 3)) & 0xFF) as usize;
                    if ub == 0 {
                        _mm_storeu_si128(w_ptr.add(t8) as *mut __m128i, z128);
                        continue;
                    }
                    let um = _mm_loadu_si128(BYTE_TO_U16_MASK.get_unchecked(ub).as_ptr() as *const __m128i);
                    let vw_raw = _mm_and_si128(_mm_loadu_si128(parent_w.as_ptr().add(t8) as *const __m128i), um);
                    let any_zero_active = _mm_and_si128(_mm_cmpeq_epi16(vw_raw, z128), um);
                    if _mm_testz_si128(any_zero_active, any_zero_active) == 0 {
                        return None;
                    }
                    let vw = _mm_min_epu16(vw_raw, v_cap);
                    _mm_storeu_si128(w_ptr.add(t8) as *mut __m128i, vw);
                    v_sum = _mm256_add_epi32(v_sum, _mm256_cvtepu16_epi32(vw));
                    v_max = _mm_max_epu16(v_max, vw);
                    if (ub & 0x0F) != 0 {
                        let nb = (nw_i << 4) + (k << 1);
                        let roff = nb * ct.n_v_pad;
                        let is_u16 = build_nib_lut_from_lo4_avx2(
                            vw,
                            scratch.lut_lo.get_unchecked_mut(nb).as_mut_ptr(),
                            scratch.lut_hi.get_unchecked_mut(nb).as_mut_ptr(),
                        );
                        *scratch.active_nibs.get_unchecked_mut(n_act) = nb as u16;
                        *scratch.active_nib_masks.get_unchecked_mut(n_act) = (ub & 0x0F) as u8;
                        *scratch.active_row_offs.get_unchecked_mut(n_act) = roff;
                        *scratch.nib_is_u16.get_unchecked_mut(nb) = is_u16;
                        if is_u16 {
                            *scratch.u16_row_offs.get_unchecked_mut(n_u16) = roff;
                            *scratch.u16_lut_idx.get_unchecked_mut(n_u16) = nb as u8;
                            n_u16 += 1;
                        } else {
                            *scratch.u8_row_offs.get_unchecked_mut(n_u8) = roff;
                            *scratch.u8_lut_idx.get_unchecked_mut(n_u8) = nb as u8;
                            n_u8 += 1;
                        }
                        n_act += 1;
                    }
                    if (ub & 0xF0) != 0 {
                        let nb = (nw_i << 4) + (k << 1) + 1;
                        let roff = nb * ct.n_v_pad;
                        let is_u16 = build_nib_lut_from_lo4_avx2(
                            _mm_srli_si128::<8>(vw),
                            scratch.lut_lo.get_unchecked_mut(nb).as_mut_ptr(),
                            scratch.lut_hi.get_unchecked_mut(nb).as_mut_ptr(),
                        );
                        *scratch.active_nibs.get_unchecked_mut(n_act) = nb as u16;
                        *scratch.active_nib_masks.get_unchecked_mut(n_act) = (ub >> 4) as u8;
                        *scratch.active_row_offs.get_unchecked_mut(n_act) = roff;
                        *scratch.nib_is_u16.get_unchecked_mut(nb) = is_u16;
                        if is_u16 {
                            *scratch.u16_row_offs.get_unchecked_mut(n_u16) = roff;
                            *scratch.u16_lut_idx.get_unchecked_mut(n_u16) = nb as u8;
                            n_u16 += 1;
                        } else {
                            *scratch.u8_row_offs.get_unchecked_mut(n_u8) = roff;
                            *scratch.u8_lut_idx.get_unchecked_mut(n_u8) = nb as u8;
                            n_u8 += 1;
                        }
                        n_act += 1;
                    }
                }
            }
            nw_i += 1;
        }
        let _ = WarmR0Result::Uninit;
        Some((hsum_u32_256(v_sum), hmax_epu16_128(v_max), n_act, n_u8, n_u16))
    }
}

#[cfg_attr(target_feature = "avx2", inline(never))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
pub(super) unsafe fn init_weights_and_luts_avx2<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    warm_w: Option<&[u16]>,
    w0_cold: u16,
    w_cap_hard: u16,
    scratch: &mut WGainScratch,
) -> (u64, bool, usize, usize, u16) {
    let mut n_u8 = 0usize;
    let mut n_u16 = 0usize;
    let mut used_warm = false;
    let max_w: u16;
    unsafe {
        let v_w0 = _mm_set1_epi16(w0_cold as i16);
        let z128 = _mm_setzero_si128();
        let mut v_sum = _mm256_setzero_si256();
        let w_ptr = scratch.w_u16.as_mut_ptr();
        let lut_lo_ptr = scratch.lut_lo.as_mut_ptr();
        let lut_hi_ptr = scratch.lut_hi.as_mut_ptr();
        let u8_offs = scratch.u8_row_offs.as_mut_ptr();
        let u8_idx = scratch.u8_lut_idx.as_mut_ptr();
        let u16_offs = scratch.u16_row_offs.as_mut_ptr();
        let u16_idx = scratch.u16_lut_idx.as_mut_ptr();
        let n_v_pad = ct.n_v_pad;
        let half = ct.half;

        if let Some(ww) = warm_w {
            let ww_ptr = ww.as_ptr();
            let v_cap = _mm_set1_epi16(w_cap_hard as i16);
            let mut v_any_warm = z128;
            let mut v_max = z128;
            let mut nw_i = 0;
            while nw_i < NW {
                let uw = uncov.w[nw_i];
                let base_t = nw_i << 6;
                if uw == 0 {
                    for k in 0..8usize {
                        if base_t + (k << 3) + 8 <= 640 {
                            _mm_storeu_si128(w_ptr.add(base_t + (k << 3)) as *mut __m128i, z128);
                        }
                    }
                } else {
                    for k in 0..8usize {
                        let t8 = base_t + (k << 3);
                        if t8 >= half {
                            break;
                        }
                        let ub = ((uw >> (k << 3)) & 0xFF) as usize;
                        let vw = if ub == 0 {
                            z128
                        } else {
                            let um = _mm_loadu_si128(BYTE_TO_U16_MASK.get_unchecked(ub).as_ptr() as *const __m128i);
                            let vw_raw = _mm_and_si128(_mm_loadu_si128(ww_ptr.add(t8) as *const __m128i), um);
                            v_any_warm = _mm_or_si128(v_any_warm, vw_raw);
                            let is_z = _mm_cmpeq_epi16(vw_raw, z128);
                            let clamped = _mm_min_epu16(vw_raw, v_cap);
                            _mm_and_si128(_mm_blendv_epi8(clamped, v_w0, is_z), um)
                        };
                        _mm_storeu_si128(w_ptr.add(t8) as *mut __m128i, vw);
                        v_sum = _mm256_add_epi32(v_sum, _mm256_cvtepu16_epi32(vw));
                        v_max = _mm_max_epu16(v_max, vw);
                        if (ub & 0x0F) != 0 {
                            let nb = (nw_i << 4) + (k << 1);
                            let roff = nb * n_v_pad;
                            let is_u16 = build_nib_lut_from_lo4_avx2(
                                vw,
                                (*lut_lo_ptr.add(nb)).as_mut_ptr(),
                                (*lut_hi_ptr.add(nb)).as_mut_ptr(),
                            );
                            if is_u16 {
                                *u16_offs.add(n_u16) = roff;
                                *u16_idx.add(n_u16) = nb as u8;
                                n_u16 += 1;
                            } else {
                                *u8_offs.add(n_u8) = roff;
                                *u8_idx.add(n_u8) = nb as u8;
                                n_u8 += 1;
                            }
                        }
                        if (ub & 0xF0) != 0 {
                            let nb = (nw_i << 4) + (k << 1) + 1;
                            let roff = nb * n_v_pad;
                            let is_u16 = build_nib_lut_from_lo4_avx2(
                                _mm_srli_si128::<8>(vw),
                                (*lut_lo_ptr.add(nb)).as_mut_ptr(),
                                (*lut_hi_ptr.add(nb)).as_mut_ptr(),
                            );
                            if is_u16 {
                                *u16_offs.add(n_u16) = roff;
                                *u16_idx.add(n_u16) = nb as u8;
                                n_u16 += 1;
                            } else {
                                *u8_offs.add(n_u8) = roff;
                                *u8_idx.add(n_u8) = nb as u8;
                                n_u8 += 1;
                            }
                        }
                    }
                }
                nw_i += 1;
            }
            if _mm_testz_si128(v_any_warm, v_any_warm) == 0 {
                used_warm = true;
            }
            max_w = hmax_epu16_128(v_max);
        } else {
            max_w = w0_cold;
            let mut nw_i = 0;
            while nw_i < NW {
                let uw = uncov.w[nw_i];
                let base_t = nw_i << 6;
                if uw == 0 {
                    for k in 0..8usize {
                        if base_t + (k << 3) + 8 <= 640 {
                            _mm_storeu_si128(w_ptr.add(base_t + (k << 3)) as *mut __m128i, z128);
                        }
                    }
                } else {
                    for k in 0..8usize {
                        let t8 = base_t + (k << 3);
                        if t8 >= half {
                            break;
                        }
                        let ub = ((uw >> (k << 3)) & 0xFF) as usize;
                        let vw = if ub == 0 {
                            z128
                        } else {
                            let um = _mm_loadu_si128(BYTE_TO_U16_MASK.get_unchecked(ub).as_ptr() as *const __m128i);
                            _mm_and_si128(v_w0, um)
                        };
                        _mm_storeu_si128(w_ptr.add(t8) as *mut __m128i, vw);
                        v_sum = _mm256_add_epi32(v_sum, _mm256_cvtepu16_epi32(vw));
                        if (ub & 0x0F) != 0 {
                            let nb = (nw_i << 4) + (k << 1);
                            let roff = nb * n_v_pad;
                            let is_u16 = build_nib_lut_from_lo4_avx2(
                                vw,
                                (*lut_lo_ptr.add(nb)).as_mut_ptr(),
                                (*lut_hi_ptr.add(nb)).as_mut_ptr(),
                            );
                            if is_u16 {
                                *u16_offs.add(n_u16) = roff;
                                *u16_idx.add(n_u16) = nb as u8;
                                n_u16 += 1;
                            } else {
                                *u8_offs.add(n_u8) = roff;
                                *u8_idx.add(n_u8) = nb as u8;
                                n_u8 += 1;
                            }
                        }
                        if (ub & 0xF0) != 0 {
                            let nb = (nw_i << 4) + (k << 1) + 1;
                            let roff = nb * n_v_pad;
                            let is_u16 = build_nib_lut_from_lo4_avx2(
                                _mm_srli_si128::<8>(vw),
                                (*lut_lo_ptr.add(nb)).as_mut_ptr(),
                                (*lut_hi_ptr.add(nb)).as_mut_ptr(),
                            );
                            if is_u16 {
                                *u16_offs.add(n_u16) = roff;
                                *u16_idx.add(n_u16) = nb as u8;
                                n_u16 += 1;
                            } else {
                                *u8_offs.add(n_u8) = roff;
                                *u8_idx.add(n_u8) = nb as u8;
                                n_u8 += 1;
                            }
                        }
                    }
                }
                nw_i += 1;
            }
        }
        (hsum_u32_256(v_sum), used_warm, n_u8, n_u16, max_w)
    }
}

#[cfg_attr(target_feature = "avx2", inline(never))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
pub(super) unsafe fn update_weights_delta_from_warm_avx2<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    once: &[u64; NW],
    multi: &[u64; NW],
    ge3: &[u64; NW],
    ww: &[u16],
    last_sum_w: u64,
    sh: u32,
    w_cap_hard: u16,
    prev_max_w: u16,
    scratch: &mut WGainScratch,
) -> (u64, u16, DeltaKind, usize, usize) {
    let eff_prev_max = if prev_max_w > 0 { prev_max_w.min(w_cap_hard) } else { w_cap_hard };
    let d8_guaranteed = (eff_prev_max >> sh) <= 31;
    let mut n_d8 = 0usize;
    let mut n_d16 = 0usize;
    unsafe {
        let v_one = _mm_set1_epi16(1);
        let v_cap = _mm_set1_epi16(w_cap_hard as i16);
        let v_sh = _mm_cvtsi32_si128(sh as i32);
        let v_sh1 = _mm_cvtsi32_si128((sh + 1) as i32);
        let t0 = bcast_lut128(NIB_TBL_0.as_ptr());
        let t1 = bcast_lut128(NIB_TBL_1.as_ptr());
        let t2 = bcast_lut128(NIB_TBL_2.as_ptr());
        let t3 = bcast_lut128(NIB_TBL_3.as_ptr());
        let z128 = _mm_setzero_si128();
        let mut v_max = z128;
        let mut v_max_d8_nib = z128;
        let mut max_d8_scalar = 0u16;
        let mut v_old_sum = _mm256_setzero_si256();
        let mut v_new_sum = _mm256_setzero_si256();
        let w_ptr = scratch.w_u16.as_mut_ptr();
        let ww_ptr = ww.as_ptr();
        let d_addrs = scratch.d_row_addrs.as_mut_ptr();
        let d_luts = scratch.d_luts.as_mut_ptr();
        let mask_base = ct.mask_nibs.as_ptr() as usize;
        let n_v_pad = ct.n_v_pad;
        let half = ct.half;

        if d8_guaranteed {
            let mut nw_i = 0;
            while nw_i < NW {
                let uw = uncov.w[nw_i];
                let base_t = nw_i << 6;
                if uw == 0 {
                    for k in 0..8usize {
                        if base_t + (k << 3) + 8 <= 640 {
                            _mm_storeu_si128(w_ptr.add(base_t + (k << 3)) as *mut __m128i, z128);
                        }
                    }
                } else {
                    let zw = uw & !once[nw_i];
                    let mw_bits = uw & multi[nw_i];
                    let g3w = ge3[nw_i];
                    for k in 0..8usize {
                        let t8 = base_t + (k << 3);
                        if t8 >= half {
                            break;
                        }
                        let ub = ((uw >> (k << 3)) & 0xFF) as usize;
                        if ub == 0 {
                            _mm_storeu_si128(w_ptr.add(t8) as *mut __m128i, z128);
                            continue;
                        }
                        let um = _mm_loadu_si128(BYTE_TO_U16_MASK.get_unchecked(ub).as_ptr() as *const __m128i);
                        let vw_old = _mm_and_si128(_mm_loadu_si128(ww_ptr.add(t8) as *const __m128i), um);
                        let zb = ((zw >> (k << 3)) & 0xFF) as usize;
                        let mb = ((mw_bits >> (k << 3)) & 0xFF) as usize;
                        let ch = zb | mb;
                        if ch == 0 {
                            _mm_storeu_si128(w_ptr.add(t8) as *mut __m128i, vw_old);
                            v_max = _mm_max_epu16(v_max, vw_old);
                            continue;
                        }
                        let g3b = ((g3w >> (k << 3)) & 0xFF) as usize;
                        let zm = _mm_loadu_si128(BYTE_TO_U16_MASK.get_unchecked(zb).as_ptr() as *const __m128i);
                        let mm = _mm_loadu_si128(BYTE_TO_U16_MASK.get_unchecked(mb).as_ptr() as *const __m128i);
                        let g3m = _mm_loadu_si128(BYTE_TO_U16_MASK.get_unchecked(g3b).as_ptr() as *const __m128i);
                        let inc = _mm_max_epu16(_mm_srl_epi16(vw_old, v_sh), v_one);
                        let vw_z = _mm_min_epu16(_mm_add_epi16(vw_old, inc), v_cap);
                        let d1 = _mm_srl_epi16(vw_old, v_sh1);
                        let dec = _mm_add_epi16(d1, _mm_and_si128(d1, g3m));
                        let vw_m = _mm_max_epu16(_mm_subs_epu16(vw_old, dec), v_one);
                        let vw = _mm_blendv_epi8(_mm_blendv_epi8(vw_old, vw_m, mm), vw_z, zm);
                        _mm_storeu_si128(w_ptr.add(t8) as *mut __m128i, vw);
                        v_old_sum = _mm256_add_epi32(v_old_sum, _mm256_cvtepu16_epi32(vw_old));
                        v_new_sum = _mm256_add_epi32(v_new_sum, _mm256_cvtepu16_epi32(vw));
                        v_max = _mm_max_epu16(v_max, vw);
                        let vd = _mm_sub_epi16(vw, vw_old);
                        let abs_vd = _mm_abs_epi16(vd);
                        let p2 = _mm_hadd_epi16(abs_vd, abs_vd);
                        let p4 = _mm_hadd_epi16(p2, p2);
                        v_max_d8_nib = _mm_max_epu16(v_max_d8_nib, p4);
                        let (lut0, lut1) = build_luts_pair_8bit_avx2(vd, t0, t1, t2, t3);
                        let nb0 = (nw_i << 4) + (k << 1);
                        *d_addrs.add(n_d8) = mask_base + nb0 * n_v_pad;
                        _mm_storeu_si128((*d_luts.add(n_d8)).as_mut_ptr() as *mut __m128i, lut0);
                        n_d8 += ((ch & 0x0F) != 0) as usize;
                        *d_addrs.add(n_d8) = mask_base + (nb0 + 1) * n_v_pad;
                        _mm_storeu_si128((*d_luts.add(n_d8)).as_mut_ptr() as *mut __m128i, lut1);
                        n_d8 += ((ch & 0xF0) != 0) as usize;
                    }
                }
                nw_i += 1;
            }
        } else {
            let d16_addrs = scratch.d16_row_addrs.as_mut_ptr();
            let d16_lo = scratch.d16_luts_lo.as_mut_ptr();
            let d16_hi = scratch.d16_luts_hi.as_mut_ptr();
            let mut nw_i = 0;
            while nw_i < NW {
                let uw = uncov.w[nw_i];
                let base_t = nw_i << 6;
                if uw == 0 {
                    for k in 0..8usize {
                        if base_t + (k << 3) + 8 <= 640 {
                            _mm_storeu_si128(w_ptr.add(base_t + (k << 3)) as *mut __m128i, z128);
                        }
                    }
                } else {
                    let zw = uw & !once[nw_i];
                    let mw_bits = uw & multi[nw_i];
                    let g3w = ge3[nw_i];
                    for k in 0..8usize {
                        let t8 = base_t + (k << 3);
                        if t8 >= half {
                            break;
                        }
                        let ub = ((uw >> (k << 3)) & 0xFF) as usize;
                        if ub == 0 {
                            _mm_storeu_si128(w_ptr.add(t8) as *mut __m128i, z128);
                            continue;
                        }
                        let um = _mm_loadu_si128(BYTE_TO_U16_MASK.get_unchecked(ub).as_ptr() as *const __m128i);
                        let vw_old = _mm_and_si128(_mm_loadu_si128(ww_ptr.add(t8) as *const __m128i), um);
                        let zb = ((zw >> (k << 3)) & 0xFF) as usize;
                        let mb = ((mw_bits >> (k << 3)) & 0xFF) as usize;
                        let ch = zb | mb;
                        if ch == 0 {
                            _mm_storeu_si128(w_ptr.add(t8) as *mut __m128i, vw_old);
                            v_max = _mm_max_epu16(v_max, vw_old);
                            continue;
                        }
                        let g3b = ((g3w >> (k << 3)) & 0xFF) as usize;
                        let zm = _mm_loadu_si128(BYTE_TO_U16_MASK.get_unchecked(zb).as_ptr() as *const __m128i);
                        let mm = _mm_loadu_si128(BYTE_TO_U16_MASK.get_unchecked(mb).as_ptr() as *const __m128i);
                        let g3m = _mm_loadu_si128(BYTE_TO_U16_MASK.get_unchecked(g3b).as_ptr() as *const __m128i);
                        let inc = _mm_max_epu16(_mm_srl_epi16(vw_old, v_sh), v_one);
                        let vw_z = _mm_min_epu16(_mm_add_epi16(vw_old, inc), v_cap);
                        let d1 = _mm_srl_epi16(vw_old, v_sh1);
                        let dec = _mm_add_epi16(d1, _mm_and_si128(d1, g3m));
                        let vw_m = _mm_max_epu16(_mm_subs_epu16(vw_old, dec), v_one);
                        let vw = _mm_blendv_epi8(_mm_blendv_epi8(vw_old, vw_m, mm), vw_z, zm);
                        _mm_storeu_si128(w_ptr.add(t8) as *mut __m128i, vw);
                        v_old_sum = _mm256_add_epi32(v_old_sum, _mm256_cvtepu16_epi32(vw_old));
                        v_new_sum = _mm256_add_epi32(v_new_sum, _mm256_cvtepu16_epi32(vw));
                        v_max = _mm_max_epu16(v_max, vw);
                        let vd = _mm_sub_epi16(vw, vw_old);
                        let abs_vd = _mm_abs_epi16(vd);
                        let p2 = _mm_hadd_epi16(abs_vd, abs_vd);
                        let p4 = _mm_hadd_epi16(p2, p2);
                        let sum_pair = _mm_cvtsi128_si32(p4) as u32;
                        let nb0 = (nw_i << 4) + (k << 1);
                        if (sum_pair & 0xFF80_FF80) == 0 {
                            v_max_d8_nib = _mm_max_epu16(v_max_d8_nib, p4);
                            let (lut0, lut1) = build_luts_pair_8bit_avx2(vd, t0, t1, t2, t3);
                            *d_addrs.add(n_d8) = mask_base + nb0 * n_v_pad;
                            _mm_storeu_si128((*d_luts.add(n_d8)).as_mut_ptr() as *mut __m128i, lut0);
                            n_d8 += ((ch & 0x0F) != 0) as usize;
                            *d_addrs.add(n_d8) = mask_base + (nb0 + 1) * n_v_pad;
                            _mm_storeu_si128((*d_luts.add(n_d8)).as_mut_ptr() as *mut __m128i, lut1);
                            n_d8 += ((ch & 0xF0) != 0) as usize;
                        } else {
                            if (ch & 0x0F) != 0 {
                                let addr = mask_base + nb0 * n_v_pad;
                                if build_delta_lut_2way_lo4_avx2(
                                    vd,
                                    (*d_luts.add(n_d8)).as_mut_ptr(),
                                    (*d16_lo.add(n_d16)).as_mut_ptr(),
                                    (*d16_hi.add(n_d16)).as_mut_ptr(),
                                ) {
                                    *d16_addrs.add(n_d16) = addr;
                                    n_d16 += 1;
                                } else {
                                    *d_addrs.add(n_d8) = addr;
                                    n_d8 += 1;
                                    max_d8_scalar = max_d8_scalar.max((sum_pair & 0xFFFF) as u16);
                                }
                            }
                            if (ch & 0xF0) != 0 {
                                let addr = mask_base + (nb0 + 1) * n_v_pad;
                                if build_delta_lut_2way_lo4_avx2(
                                    _mm_srli_si128::<8>(vd),
                                    (*d_luts.add(n_d8)).as_mut_ptr(),
                                    (*d16_lo.add(n_d16)).as_mut_ptr(),
                                    (*d16_hi.add(n_d16)).as_mut_ptr(),
                                ) {
                                    *d16_addrs.add(n_d16) = addr;
                                    n_d16 += 1;
                                } else {
                                    *d_addrs.add(n_d8) = addr;
                                    n_d8 += 1;
                                    max_d8_scalar = max_d8_scalar.max((sum_pair >> 16) as u16);
                                }
                            }
                        }
                    }
                }
                nw_i += 1;
            }
        }
        let sum_w = (last_sum_w + hsum_u32_256(v_new_sum)).wrapping_sub(hsum_u32_256(v_old_sum));
        let max_w = hmax_epu16_128(v_max);
        let max_nib = hmax_epu16_128(v_max_d8_nib).max(max_d8_scalar);
        let kind = if max_nib <= 31 {
            DeltaKind::S31
        } else if max_nib <= 63 {
            DeltaKind::S63
        } else {
            DeltaKind::D8
        };
        (sum_w, max_w, kind, n_d8, n_d16)
    }
}

#[cfg_attr(target_feature = "avx2", inline(never))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
pub(super) unsafe fn update_weights_delta_inplace_avx2<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    once: &[u64; NW],
    multi: &[u64; NW],
    ge3: &[u64; NW],
    last_sum_w: u64,
    sh: u32,
    w_cap_hard: u16,
    prev_max_w: u16,
    scratch: &mut WGainScratch,
) -> (u64, u16, DeltaKind, usize, usize) {
    let eff_prev_max = if prev_max_w > 0 { prev_max_w.min(w_cap_hard) } else { w_cap_hard };
    let d8_guaranteed = (eff_prev_max >> sh) <= 31;
    let mut n_d8 = 0usize;
    let mut n_d16 = 0usize;
    unsafe {
        let v_one = _mm_set1_epi16(1);
        let v_cap = _mm_set1_epi16(w_cap_hard as i16);
        let v_sh = _mm_cvtsi32_si128(sh as i32);
        let v_sh1 = _mm_cvtsi32_si128((sh + 1) as i32);
        let t0 = bcast_lut128(NIB_TBL_0.as_ptr());
        let t1 = bcast_lut128(NIB_TBL_1.as_ptr());
        let t2 = bcast_lut128(NIB_TBL_2.as_ptr());
        let t3 = bcast_lut128(NIB_TBL_3.as_ptr());
        let z128 = _mm_setzero_si128();
        let mut v_max = z128;
        let mut v_max_d8_nib = z128;
        let mut max_d8_scalar = 0u16;
        let mut v_old_sum = _mm256_setzero_si256();
        let mut v_new_sum = _mm256_setzero_si256();
        let w_ptr = scratch.w_u16.as_mut_ptr();
        let d_addrs = scratch.d_row_addrs.as_mut_ptr();
        let d_luts = scratch.d_luts.as_mut_ptr();
        let mask_base = ct.mask_nibs.as_ptr() as usize;
        let n_v_pad = ct.n_v_pad;

        if d8_guaranteed {
            let mut nw_i = 0;
            while nw_i < NW {
                let uw = uncov.w[nw_i];
                if uw != 0 {
                    let zw = uw & !once[nw_i];
                    let mw_bits = uw & multi[nw_i];
                    let mut ch_w = zw | mw_bits;
                    if ch_w != 0 {
                        let g3w = ge3[nw_i];
                        let base_t = nw_i << 6;
                        while ch_w != 0 {
                            let k = (ch_w.trailing_zeros() >> 3) as usize;
                            let ch = ((ch_w >> (k << 3)) & 0xFF) as usize;
                            ch_w &= !(0xFFu64 << (k << 3));
                            let t8 = base_t + (k << 3);
                            let zb = ((zw >> (k << 3)) & 0xFF) as usize;
                            let mb = ((mw_bits >> (k << 3)) & 0xFF) as usize;
                            let g3b = ((g3w >> (k << 3)) & 0xFF) as usize;
                            let vw_old = _mm_loadu_si128(w_ptr.add(t8) as *const __m128i);
                            let zm = _mm_loadu_si128(BYTE_TO_U16_MASK.get_unchecked(zb).as_ptr() as *const __m128i);
                            let mm = _mm_loadu_si128(BYTE_TO_U16_MASK.get_unchecked(mb).as_ptr() as *const __m128i);
                            let g3m = _mm_loadu_si128(BYTE_TO_U16_MASK.get_unchecked(g3b).as_ptr() as *const __m128i);
                            let inc = _mm_max_epu16(_mm_srl_epi16(vw_old, v_sh), v_one);
                            let vw_z = _mm_min_epu16(_mm_add_epi16(vw_old, inc), v_cap);
                            let d1 = _mm_srl_epi16(vw_old, v_sh1);
                            let dec = _mm_add_epi16(d1, _mm_and_si128(d1, g3m));
                            let vw_m = _mm_max_epu16(_mm_subs_epu16(vw_old, dec), v_one);
                            let vw = _mm_blendv_epi8(_mm_blendv_epi8(vw_old, vw_m, mm), vw_z, zm);
                            _mm_storeu_si128(w_ptr.add(t8) as *mut __m128i, vw);
                            v_old_sum = _mm256_add_epi32(v_old_sum, _mm256_cvtepu16_epi32(vw_old));
                            v_new_sum = _mm256_add_epi32(v_new_sum, _mm256_cvtepu16_epi32(vw));
                            v_max = _mm_max_epu16(v_max, vw);
                            let vd = _mm_sub_epi16(vw, vw_old);
                            let abs_vd = _mm_abs_epi16(vd);
                            let p2 = _mm_hadd_epi16(abs_vd, abs_vd);
                            let p4 = _mm_hadd_epi16(p2, p2);
                            v_max_d8_nib = _mm_max_epu16(v_max_d8_nib, p4);
                            let (lut0, lut1) = build_luts_pair_8bit_avx2(vd, t0, t1, t2, t3);
                            let nb0 = (nw_i << 4) + (k << 1);
                            *d_addrs.add(n_d8) = mask_base + nb0 * n_v_pad;
                            _mm_storeu_si128((*d_luts.add(n_d8)).as_mut_ptr() as *mut __m128i, lut0);
                            n_d8 += ((ch & 0x0F) != 0) as usize;
                            *d_addrs.add(n_d8) = mask_base + (nb0 + 1) * n_v_pad;
                            _mm_storeu_si128((*d_luts.add(n_d8)).as_mut_ptr() as *mut __m128i, lut1);
                            n_d8 += ((ch & 0xF0) != 0) as usize;
                        }
                    }
                }
                nw_i += 1;
            }
        } else {
            let d16_addrs = scratch.d16_row_addrs.as_mut_ptr();
            let d16_lo = scratch.d16_luts_lo.as_mut_ptr();
            let d16_hi = scratch.d16_luts_hi.as_mut_ptr();
            let mut nw_i = 0;
            while nw_i < NW {
                let uw = uncov.w[nw_i];
                if uw != 0 {
                    let zw = uw & !once[nw_i];
                    let mw_bits = uw & multi[nw_i];
                    let mut ch_w = zw | mw_bits;
                    if ch_w != 0 {
                        let g3w = ge3[nw_i];
                        let base_t = nw_i << 6;
                        while ch_w != 0 {
                            let k = (ch_w.trailing_zeros() >> 3) as usize;
                            let ch = ((ch_w >> (k << 3)) & 0xFF) as usize;
                            ch_w &= !(0xFFu64 << (k << 3));
                            let t8 = base_t + (k << 3);
                            let zb = ((zw >> (k << 3)) & 0xFF) as usize;
                            let mb = ((mw_bits >> (k << 3)) & 0xFF) as usize;
                            let g3b = ((g3w >> (k << 3)) & 0xFF) as usize;
                            let vw_old = _mm_loadu_si128(w_ptr.add(t8) as *const __m128i);
                            let zm = _mm_loadu_si128(BYTE_TO_U16_MASK.get_unchecked(zb).as_ptr() as *const __m128i);
                            let mm = _mm_loadu_si128(BYTE_TO_U16_MASK.get_unchecked(mb).as_ptr() as *const __m128i);
                            let g3m = _mm_loadu_si128(BYTE_TO_U16_MASK.get_unchecked(g3b).as_ptr() as *const __m128i);
                            let inc = _mm_max_epu16(_mm_srl_epi16(vw_old, v_sh), v_one);
                            let vw_z = _mm_min_epu16(_mm_add_epi16(vw_old, inc), v_cap);
                            let d1 = _mm_srl_epi16(vw_old, v_sh1);
                            let dec = _mm_add_epi16(d1, _mm_and_si128(d1, g3m));
                            let vw_m = _mm_max_epu16(_mm_subs_epu16(vw_old, dec), v_one);
                            let vw = _mm_blendv_epi8(_mm_blendv_epi8(vw_old, vw_m, mm), vw_z, zm);
                            _mm_storeu_si128(w_ptr.add(t8) as *mut __m128i, vw);
                            v_old_sum = _mm256_add_epi32(v_old_sum, _mm256_cvtepu16_epi32(vw_old));
                            v_new_sum = _mm256_add_epi32(v_new_sum, _mm256_cvtepu16_epi32(vw));
                            v_max = _mm_max_epu16(v_max, vw);
                            let vd = _mm_sub_epi16(vw, vw_old);
                            let abs_vd = _mm_abs_epi16(vd);
                            let p2 = _mm_hadd_epi16(abs_vd, abs_vd);
                            let p4 = _mm_hadd_epi16(p2, p2);
                            let sum_pair = _mm_cvtsi128_si32(p4) as u32;
                            let nb0 = (nw_i << 4) + (k << 1);
                            if (sum_pair & 0xFF80_FF80) == 0 {
                                v_max_d8_nib = _mm_max_epu16(v_max_d8_nib, p4);
                                let (lut0, lut1) = build_luts_pair_8bit_avx2(vd, t0, t1, t2, t3);
                                *d_addrs.add(n_d8) = mask_base + nb0 * n_v_pad;
                                _mm_storeu_si128((*d_luts.add(n_d8)).as_mut_ptr() as *mut __m128i, lut0);
                                n_d8 += ((ch & 0x0F) != 0) as usize;
                                *d_addrs.add(n_d8) = mask_base + (nb0 + 1) * n_v_pad;
                                _mm_storeu_si128((*d_luts.add(n_d8)).as_mut_ptr() as *mut __m128i, lut1);
                                n_d8 += ((ch & 0xF0) != 0) as usize;
                            } else {
                                if (ch & 0x0F) != 0 {
                                    let addr = mask_base + nb0 * n_v_pad;
                                    if build_delta_lut_2way_lo4_avx2(
                                        vd,
                                        (*d_luts.add(n_d8)).as_mut_ptr(),
                                        (*d16_lo.add(n_d16)).as_mut_ptr(),
                                        (*d16_hi.add(n_d16)).as_mut_ptr(),
                                    ) {
                                        *d16_addrs.add(n_d16) = addr;
                                        n_d16 += 1;
                                    } else {
                                        *d_addrs.add(n_d8) = addr;
                                        n_d8 += 1;
                                        max_d8_scalar = max_d8_scalar.max((sum_pair & 0xFFFF) as u16);
                                    }
                                }
                                if (ch & 0xF0) != 0 {
                                    let addr = mask_base + (nb0 + 1) * n_v_pad;
                                    if build_delta_lut_2way_lo4_avx2(
                                        _mm_srli_si128::<8>(vd),
                                        (*d_luts.add(n_d8)).as_mut_ptr(),
                                        (*d16_lo.add(n_d16)).as_mut_ptr(),
                                        (*d16_hi.add(n_d16)).as_mut_ptr(),
                                    ) {
                                        *d16_addrs.add(n_d16) = addr;
                                        n_d16 += 1;
                                    } else {
                                        *d_addrs.add(n_d8) = addr;
                                        n_d8 += 1;
                                        max_d8_scalar = max_d8_scalar.max((sum_pair >> 16) as u16);
                                    }
                                }
                            }
                        }
                    }
                }
                nw_i += 1;
            }
        }
        let sum_w = (last_sum_w + hsum_u32_256(v_new_sum)).wrapping_sub(hsum_u32_256(v_old_sum));
        let max_w = hmax_epu16_128(v_max);
        let max_nib = hmax_epu16_128(v_max_d8_nib).max(max_d8_scalar);
        let kind = if max_nib <= 31 {
            DeltaKind::S31
        } else if max_nib <= 63 {
            DeltaKind::S63
        } else {
            DeltaKind::D8
        };
        (sum_w, max_w, kind, n_d8, n_d16)
    }
}

#[cfg_attr(target_feature = "avx2", inline(never))]
#[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
pub(super) unsafe fn rescale_weights_and_luts_avx2<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    scratch: &mut WGainScratch,
) -> (u64, usize, usize) {
    let mut n_u8 = 0usize;
    let mut n_u16 = 0usize;
    unsafe {
        let v_one = _mm_set1_epi16(1);
        let mut v_sum2 = _mm256_setzero_si256();
        let w_ptr = scratch.w_u16.as_mut_ptr();
        let lut_lo_ptr = scratch.lut_lo.as_mut_ptr();
        let lut_hi_ptr = scratch.lut_hi.as_mut_ptr();
        let u8_offs = scratch.u8_row_offs.as_mut_ptr();
        let u8_idx = scratch.u8_lut_idx.as_mut_ptr();
        let u16_offs = scratch.u16_row_offs.as_mut_ptr();
        let u16_idx = scratch.u16_lut_idx.as_mut_ptr();
        let n_v_pad = ct.n_v_pad;
        let mut nw2 = 0;
        while nw2 < NW {
            let uw = uncov.w[nw2];
            if uw != 0 {
                let base_t = nw2 << 6;
                for k in 0..8usize {
                    let ub = ((uw >> (k << 3)) & 0xFF) as usize;
                    if ub == 0 {
                        continue;
                    }
                    let t8 = base_t + (k << 3);
                    let um = _mm_loadu_si128(BYTE_TO_U16_MASK.get_unchecked(ub).as_ptr() as *const __m128i);
                    let vw = _mm_and_si128(
                        _mm_max_epu16(
                            _mm_srli_epi16::<1>(_mm_loadu_si128(w_ptr.add(t8) as *const __m128i)),
                            v_one,
                        ),
                        um,
                    );
                    _mm_storeu_si128(w_ptr.add(t8) as *mut __m128i, vw);
                    v_sum2 = _mm256_add_epi32(v_sum2, _mm256_cvtepu16_epi32(vw));
                    if (ub & 0x0F) != 0 {
                        let nb = (nw2 << 4) + (k << 1);
                        let roff = nb * n_v_pad;
                        let is_u16 = build_nib_lut_from_lo4_avx2(
                            vw,
                            (*lut_lo_ptr.add(nb)).as_mut_ptr(),
                            (*lut_hi_ptr.add(nb)).as_mut_ptr(),
                        );
                        if is_u16 {
                            *u16_offs.add(n_u16) = roff;
                            *u16_idx.add(n_u16) = nb as u8;
                            n_u16 += 1;
                        } else {
                            *u8_offs.add(n_u8) = roff;
                            *u8_idx.add(n_u8) = nb as u8;
                            n_u8 += 1;
                        }
                    }
                    if (ub & 0xF0) != 0 {
                        let nb = (nw2 << 4) + (k << 1) + 1;
                        let roff = nb * n_v_pad;
                        let is_u16 = build_nib_lut_from_lo4_avx2(
                            _mm_srli_si128::<8>(vw),
                            (*lut_lo_ptr.add(nb)).as_mut_ptr(),
                            (*lut_hi_ptr.add(nb)).as_mut_ptr(),
                        );
                        if is_u16 {
                            *u16_offs.add(n_u16) = roff;
                            *u16_idx.add(n_u16) = nb as u8;
                            n_u16 += 1;
                        } else {
                            *u8_offs.add(n_u8) = roff;
                            *u8_idx.add(n_u8) = nb as u8;
                            n_u8 += 1;
                        }
                    }
                }
            }
            nw2 += 1;
        }
        (hsum_u32_256(v_sum2), n_u8, n_u16)
    }
}

#[cfg(test)]
pub(super) mod test_helpers {
    use super::*;

    #[cfg_attr(target_feature = "avx2", inline(never))]
    #[cfg_attr(not(target_feature = "avx2"), target_feature(enable = "avx2"))]
    pub(crate) unsafe fn test_sort_networks_avx2() {
        let mut seed = 0x1234_5678_9ABC_DEF0u64;
        let mut next_u32 = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 32) as u32
        };
        unsafe {
            // Test sort8_u32_desc_256
            for _ in 0..200 {
                let mut arr = [0u32; 8];
                for x in &mut arr {
                    *x = next_u32();
                }
                let mut exp = arr;
                exp.sort_unstable_by(|a, b| b.cmp(a));
                let v = _mm256_loadu_si256(arr.as_ptr() as *const __m256i);
                let s = sort8_u32_desc_256(v);
                let mut got = [0u32; 8];
                _mm256_storeu_si256(got.as_mut_ptr() as *mut __m256i, s);
                assert_eq!(got, exp, "sort8_u32_desc_256 mismatch");
            }
            // Test sort16_u32_desc_256
            for _ in 0..200 {
                let mut arr = [0u32; 16];
                for x in &mut arr {
                    *x = next_u32();
                }
                let mut exp = arr;
                exp.sort_unstable_by(|a, b| b.cmp(a));
                let a = _mm256_loadu_si256(arr.as_ptr() as *const __m256i);
                let b = _mm256_loadu_si256(arr.as_ptr().add(8) as *const __m256i);
                let (r0, r1) = sort16_u32_desc_256(a, b, false);
                let mut got = [0u32; 16];
                _mm256_storeu_si256(got.as_mut_ptr() as *mut __m256i, r0);
                _mm256_storeu_si256(got.as_mut_ptr().add(8) as *mut __m256i, r1);
                assert_eq!(got, exp, "sort16_u32_desc_256 mismatch");
            }
            // Test top16_of_32_u32_desc_256
            for _ in 0..200 {
                let mut arr = [0u32; 32];
                for x in &mut arr {
                    *x = next_u32();
                }
                let mut exp = arr;
                exp.sort_unstable_by(|a, b| b.cmp(a));
                let (r0, r1) = top16_of_32_u32_desc_256(arr.as_ptr(), false);
                let mut got = [0u32; 16];
                _mm256_storeu_si256(got.as_mut_ptr() as *mut __m256i, r0);
                _mm256_storeu_si256(got.as_mut_ptr().add(8) as *mut __m256i, r1);
                assert_eq!(&got[..], &exp[..16], "top16_of_32_u32_desc_256 mismatch");
            }
            // Test top16_bmax_avx2 across all n_blks 0..=40
            for n_blks in 0..=40usize {
                let mut bmax = [0u16; 48];
                for i in 0..n_blks {
                    bmax[i] = (next_u32() & 0xFFFF) as u16;
                }
                let mut exp = vec![0u16; n_blks.max(16)];
                exp[..n_blks].copy_from_slice(&bmax[..n_blks]);
                exp.sort_unstable_by(|a, b| b.cmp(a));
                let got = top16_bmax_avx2(bmax.as_ptr(), n_blks);
                assert_eq!(&got[..], &exp[..16], "top16_bmax_avx2 mismatch n_blks={n_blks}");
            }
            // Test build_luts_pair_8bit_avx2
            let t0 = bcast_lut128(NIB_TBL_0.as_ptr());
            let t1 = bcast_lut128(NIB_TBL_1.as_ptr());
            let t2 = bcast_lut128(NIB_TBL_2.as_ptr());
            let t3 = bcast_lut128(NIB_TBL_3.as_ptr());
            for _ in 0..200 {
                let mut w = [0u16; 8];
                for x in &mut w {
                    *x = (next_u32() % 64) as u16;
                }
                let v8 = _mm_loadu_si128(w.as_ptr() as *const __m128i);
                let (l0, l1) = build_luts_pair_8bit_avx2(v8, t0, t1, t2, t3);
                let mut g0 = [0u8; 16];
                let mut g1 = [0u8; 16];
                _mm_storeu_si128(g0.as_mut_ptr() as *mut __m128i, l0);
                _mm_storeu_si128(g1.as_mut_ptr() as *mut __m128i, l1);
                for pat in 0..16usize {
                    let mut e0 = 0u8;
                    let mut e1 = 0u8;
                    for b in 0..4 {
                        if ((pat >> b) & 1) != 0 {
                            e0 = e0.wrapping_add(w[b] as u8);
                            e1 = e1.wrapping_add(w[b + 4] as u8);
                        }
                    }
                    assert_eq!(g0[pat], e0);
                    assert_eq!(g1[pat], e1);
                }
            }
        }
    }
}
