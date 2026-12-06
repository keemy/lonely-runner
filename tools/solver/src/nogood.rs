use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::RwLock;

use crate::bitset::SmallBitSet;
use crate::math::MAX_N;

const NUM_STRIPES: usize = 64;
const MAX_TABLE_ENTRIES: usize = 131_072;
const MAX_BUCKET_LEN: usize = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CanonKey {
    pub len: u8,
    pub elems: [u16; 8],
}

#[derive(Clone, Debug)]
pub struct NogoodEntry {
    pub min_rho: u16,
    pub rem: u8,
    pub canon_forb: Vec<u16>,
}

pub struct NogoodTable {
    stripes: Vec<RwLock<HashMap<CanonKey, Vec<NogoodEntry>>>>,
    count: AtomicUsize,
}

#[inline(always)]
fn fold_mod_u64(x: u64, p: u64) -> usize {
    let r = (x % p) as usize;
    let pu = p as usize;
    if r * 2 > pu { pu - r } else { r }
}

#[inline(always)]
fn key_stripe(key: &CanonKey) -> usize {
    let mut h = 0x9e37_79b9_7f4a_7c15u64 ^ (key.len as u64);
    let len = key.len as usize;
    for i in 0..len {
        h = h.wrapping_mul(0xbf58_476d_1ce4_e5b9) ^ (key.elems[i] as u64);
    }
    h ^= h >> 30;
    (h as usize) & (NUM_STRIPES - 1)
}

/// Computes the canonical `(Z/pZ)^×`-orbit key of `acc[0..depth]` (`2 <= depth <= 8`),
/// plus all `(g, inv_g)` pairs achieving that minimum key (where `canon(x) = fold_mod(g * x, p)`
/// and `inv_g = acc[i]`, satisfying `fold_mod(inv_g * canon(x), p) == fold_mod(x, p)`).
#[inline]
pub fn canon_orbit(
    acc: &[u32; MAX_N],
    depth: usize,
    p: u32,
    inv: &[u32],
) -> (CanonKey, [(u16, u16); 8], usize) {
    debug_assert!((2..=8).contains(&depth));
    let p64 = p as u64;
    let mut best_key = CanonKey {
        len: depth as u8,
        elems: [u16::MAX; 8],
    };
    let mut lams = [(0u16, 0u16); 8];
    let mut n_lam = 0usize;

    for i in 0..depth {
        let s_i = acc[i] as usize;
        let g = inv[s_i] as u64;
        let mut cur = [0u16; 8];
        for j in 0..depth {
            cur[j] = fold_mod_u64(g * (acc[j] as u64), p64) as u16;
        }
        cur[..depth].sort_unstable();
        let cand = CanonKey {
            len: depth as u8,
            elems: cur,
        };
        let cmp = cand.elems[..depth].cmp(&best_key.elems[..depth]);
        if cmp == std::cmp::Ordering::Less {
            best_key = cand;
            lams[0] = (g as u16, s_i as u16);
            n_lam = 1;
        } else if cmp == std::cmp::Ordering::Equal {
            let pair = (g as u16, s_i as u16);
            if !lams[..n_lam].contains(&pair) {
                lams[n_lam] = pair;
                n_lam += 1;
            }
        }
    }
    (best_key, lams, n_lam)
}

impl NogoodTable {
    pub fn new() -> Self {
        let mut stripes = Vec::with_capacity(NUM_STRIPES);
        for _ in 0..NUM_STRIPES {
            stripes.push(RwLock::new(HashMap::with_capacity(256)));
        }
        Self {
            stripes,
            count: AtomicUsize::new(0),
        }
    }

    #[inline]
    pub fn lookup<const NW: usize>(
        &self,
        key: &CanonKey,
        lams: &[(u16, u16)],
        cur_rem: usize,
        cur_rho: u16,
        forb: &SmallBitSet<NW>,
        forb_pop: u32,
        p: u32,
    ) -> bool {
        let stripe = key_stripe(key);
        let guard = self.stripes[stripe].read().unwrap();
        let Some(bucket) = guard.get(key) else {
            return false;
        };
        let p64 = p as u64;
        for entry in bucket {
            if (entry.rem as usize) < cur_rem
                || entry.min_rho > cur_rho
                || (entry.canon_forb.len() as u32) > forb_pop
            {
                continue;
            }
            for &(_, inv_g) in lams {
                let ig = inv_g as u64;
                if entry
                    .canon_forb
                    .iter()
                    .all(|&cf| forb.test(fold_mod_u64(ig * (cf as u64), p64)))
                {
                    return true;
                }
            }
        }
        false
    }

    #[inline]
    pub fn insert<const NW: usize>(
        &self,
        key: CanonKey,
        g0: u16,
        rem: usize,
        min_rho: u16,
        forb: &SmallBitSet<NW>,
        half: usize,
        p: u32,
    ) -> bool {
        if self.count.load(Ordering::Relaxed) >= MAX_TABLE_ENTRIES {
            return false;
        }
        let p64 = p as u64;
        let g = g0 as u64;
        let mut canon_forb = Vec::with_capacity(forb.count_ones() as usize);
        let mut w = 0usize;
        while w < NW {
            let mut bits = forb.w[w];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let f = (w << 6) + b;
                if f >= 1 && f <= half {
                    canon_forb.push(fold_mod_u64(g * (f as u64), p64) as u16);
                }
            }
            w += 1;
        }
        canon_forb.sort_unstable();
        canon_forb.dedup();

        let stripe = key_stripe(&key);
        let mut guard = self.stripes[stripe].write().unwrap();
        let bucket = guard.entry(key).or_default();
        if bucket.len() >= MAX_BUCKET_LEN {
            return false;
        }
        let rem_u8 = rem as u8;
        if bucket.iter().any(|e| {
            e.min_rho <= min_rho && e.rem >= rem_u8 && e.canon_forb == canon_forb
        }) {
            return false;
        }
        bucket.push(NogoodEntry {
            min_rho,
            rem: rem_u8,
            canon_forb,
        });
        self.count.fetch_add(1, Ordering::Relaxed);
        true
    }
}
