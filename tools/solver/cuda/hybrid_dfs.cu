// Purpose-built CUDA GPU kernel for Silver Theorem H (`lr_hybrid`) — Breakthrough B5.
// Exact CUDA mirror of `tools/solver/metal/hybrid_dfs.metal`:
// 1. `hybrid_cov2_dfs_nw{4,8}`: warp-cooperative inclusion-minimal cover DFS with
//    `(cov, cov2, cand)` bitsets in LogCDFS discrete-log Hankel coordinates (SMEM-cached
//    `<= 2 KB` window table + `exp_tbl`), warp-parallel O3/O4/O5 symmetry breaking & exact O5
//    leaf canonicalization, 32-lane batched leaf canonicalization + orbit-invariant 128-bit
//    `l1_hash` + fused `is_tight_mod_p`, popcount-based weighted-gain `(B)/(E)` pruning,
//    fast warp-parallel `rem == 1` / `rem == 2` leaf handlers, and lossless stack spilling.
// 2. `hybrid_census_lift_nw{4,8}`: warp-cooperative streaming `|C| = n` census-lift kernel
//    running warp-parallel `e = 1` SAT + `wshift`, `e = 2` zero-division Barrett SAT + `wshift`,
//    and `e = 3` / `e = 4` (`L = 16`) multi-pass zero-SMEM unit-prop + `wshift` filter.

#ifndef LR_HYBRID_DFS_CU_INCLUDED
#define LR_HYBRID_DFS_CU_INCLUDED

#include <cuda_runtime.h>
#include <stdint.h>

static constexpr uint32_t HYBRID_MAX_N         = 24u;
static constexpr uint32_t HYBRID_MAX_STACK     = 16u;
static constexpr uint32_t HYBRID_MAX_CL_E2_NW3 = 192u;
static constexpr uint32_t HYBRID_MAX_CL_E2_NW4 = 256u;
static constexpr uint32_t HYBRID_MAX_CL_E2_NW5 = 320u;
static constexpr uint32_t HYBRID_MAX_CL_E2_NW8 = 384u;
static constexpr uint32_t HYBRID_MAX_SAT_STK   = 26u;

static constexpr uint32_t CTRL_NEXT_ITEM      = 0u;
static constexpr uint32_t CTRL_CENSUS_CNT     = 1u;
static constexpr uint32_t CTRL_TREE_CNT       = 2u;
static constexpr uint32_t CTRL_OV_CNT         = 3u;
static constexpr uint32_t CTRL_FALLBACK_CNT   = 4u;
static constexpr uint32_t CTRL_TRUNCATED      = 5u;
static constexpr uint32_t CTRL_LIFT_NEXT      = 6u;
static constexpr uint32_t CTRL_LIFT_CLOSED    = 7u;
static constexpr uint32_t CTRL_LIFT_E1_KILLED = 8u;
static constexpr uint32_t CTRL_LIFT_E2_KILLED = 9u;
static constexpr uint32_t CTRL_LIFT_E3_KILLED = 10u;
static constexpr uint32_t CTRL_LIFT_E4_KILLED = 11u;

struct HybridGpuParams {
    uint32_t n;
    uint32_t p;
    uint32_t m;
    uint32_t nw;
    uint32_t l_len;
    uint32_t s0;
    uint32_t max_e;
    uint32_t q0;
    uint32_t strict_parity;
    uint32_t use_wgain;
    uint32_t num_rho;
    uint32_t max_l_stride;
    uint32_t max_cov_deg;
    uint32_t num_items;
    uint32_t step_budget;
    uint32_t max_census;
    uint32_t max_tree;
    uint32_t max_overflow;
    uint32_t max_fallback;
    uint32_t tail_mask;
    uint32_t last_w;
    uint32_t _pad0;
    uint32_t _pad1;
    uint32_t _pad2;
};

struct HybridWorkItem {
    uint32_t cov[8];
    uint32_t cov2[8];
    uint32_t cand[8];
    uint8_t  chosen_log[24];
    uint16_t rho;
    uint16_t sigma;
    uint16_t o5_id;
    uint16_t depth;
    uint16_t branch_t;
    uint16_t _pad;
};

struct HybridCensusItem {
    uint8_t c_log[24];
};

struct HybridLeaf {
    uint16_t vals[24];
    uint16_t len;
    uint16_t flags;
};

struct HybridSgStats {
    uint64_t cover_nodes;
    uint64_t l1_covers;
    uint64_t census_covers;
    uint64_t census_e1_fast_killed;
    uint64_t tree_covers;
    uint64_t l1_hash_lo;
    uint64_t l1_hash_hi;
    uint64_t size_hist[25];
};

// ============================================================================
// Warp primitives & exact 128-bit splitmix64 orbit-invariant hash
// ============================================================================

__device__ __forceinline__ uint32_t cu_ballot32(bool b) {
    return __ballot_sync(0xFFFFFFFFu, b ? 1 : 0);
}

__device__ __forceinline__ bool cu_warp_any(bool b) {
    return __any_sync(0xFFFFFFFFu, b ? 1 : 0) != 0;
}

__device__ __forceinline__ uint32_t cu_global_load_relaxed(const uint32_t *ptr) {
    uint32_t v;
    asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(ptr));
    return v;
}

__device__ __forceinline__ uint32_t cu_warp_or(uint32_t v) {
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 800)
    return __reduce_or_sync(0xFFFFFFFFu, v);
#else
    v |= __shfl_xor_sync(0xFFFFFFFFu, v, 16);
    v |= __shfl_xor_sync(0xFFFFFFFFu, v, 8);
    v |= __shfl_xor_sync(0xFFFFFFFFu, v, 4);
    v |= __shfl_xor_sync(0xFFFFFFFFu, v, 2);
    v |= __shfl_xor_sync(0xFFFFFFFFu, v, 1);
    return v;
#endif
}

__device__ __forceinline__ uint32_t cu_warp_and(uint32_t v) {
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 800)
    return __reduce_and_sync(0xFFFFFFFFu, v);
#else
    v &= __shfl_xor_sync(0xFFFFFFFFu, v, 16);
    v &= __shfl_xor_sync(0xFFFFFFFFu, v, 8);
    v &= __shfl_xor_sync(0xFFFFFFFFu, v, 4);
    v &= __shfl_xor_sync(0xFFFFFFFFu, v, 2);
    v &= __shfl_xor_sync(0xFFFFFFFFu, v, 1);
    return v;
#endif
}

__device__ __forceinline__ uint32_t cu_warp_sum(uint32_t v) {
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 800)
    return __reduce_add_sync(0xFFFFFFFFu, v);
#else
    v += __shfl_xor_sync(0xFFFFFFFFu, v, 16);
    v += __shfl_xor_sync(0xFFFFFFFFu, v, 8);
    v += __shfl_xor_sync(0xFFFFFFFFu, v, 4);
    v += __shfl_xor_sync(0xFFFFFFFFu, v, 2);
    v += __shfl_xor_sync(0xFFFFFFFFu, v, 1);
    return v;
#endif
}

__device__ __forceinline__ uint32_t cu_warp_min(uint32_t v) {
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 800)
    return __reduce_min_sync(0xFFFFFFFFu, v);
#else
    uint32_t o;
    o = __shfl_xor_sync(0xFFFFFFFFu, v, 16); if (o < v) v = o;
    o = __shfl_xor_sync(0xFFFFFFFFu, v, 8);  if (o < v) v = o;
    o = __shfl_xor_sync(0xFFFFFFFFu, v, 4);  if (o < v) v = o;
    o = __shfl_xor_sync(0xFFFFFFFFu, v, 2);  if (o < v) v = o;
    o = __shfl_xor_sync(0xFFFFFFFFu, v, 1);  if (o < v) v = o;
    return v;
#endif
}

__device__ __forceinline__ uint32_t cu_warp_max(uint32_t v) {
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 800)
    return __reduce_max_sync(0xFFFFFFFFu, v);
#else
    uint32_t o;
    o = __shfl_xor_sync(0xFFFFFFFFu, v, 16); if (o > v) v = o;
    o = __shfl_xor_sync(0xFFFFFFFFu, v, 8);  if (o > v) v = o;
    o = __shfl_xor_sync(0xFFFFFFFFu, v, 4);  if (o > v) v = o;
    o = __shfl_xor_sync(0xFFFFFFFFu, v, 2);  if (o > v) v = o;
    o = __shfl_xor_sync(0xFFFFFFFFu, v, 1);  if (o > v) v = o;
    return v;
#endif
}

__device__ __forceinline__ uint32_t cu_bcast0(uint32_t v) {
    return __shfl_sync(0xFFFFFFFFu, v, 0);
}

__device__ __forceinline__ uint32_t cu_ctz(uint32_t x) {
    return (x == 0u) ? 32u : (uint32_t)(__ffs((int)x) - 1);
}

__device__ __forceinline__ uint32_t cu_popc(uint32_t x) {
    return (uint32_t)__popc(x);
}

__device__ __forceinline__ uint32_t cu_mod_add_m(uint32_t a, uint32_t b, uint32_t m) {
    uint32_t s = a + b;
    return (s >= m) ? (s - m) : s;
}

__device__ __forceinline__ uint32_t cu_mod_sub_m(uint32_t a, uint32_t b, uint32_t m) {
    return (a >= b) ? (a - b) : (a + m - b);
}

__device__ __forceinline__ uint64_t cu_splitmix64_mix(uint64_t x) {
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

__device__ __forceinline__ void cu_l1_tuple_hash128(
    uint32_t p,
    const uint16_t *sorted_raw,
    uint32_t len,
    uint64_t &out_lo,
    uint64_t &out_hi
) {
    uint64_t h0 = 0x243f6a8885a308d3ULL ^ ((uint64_t)len << 32) ^ (uint64_t)p;
    uint64_t h1 = 0x13198a2e03707344ULL ^ ((uint64_t)p << 32) ^ (uint64_t)len;
    for (uint32_t i = 0u; i < len; i++) {
        uint64_t v = (uint64_t)sorted_raw[i];
        h0 = cu_splitmix64_mix(h0 ^ (v * 0x9e3779b97f4a7c15ULL));
        h1 = cu_splitmix64_mix(h1 ^ ((v * 0xd1b54a32d192ed03ULL) + 0x517cc1b727220a95ULL));
    }
    out_lo = cu_splitmix64_mix(h0 ^ 0xe7037ed1a0b428dbULL);
    out_hi = cu_splitmix64_mix(h1 ^ 0xa0761d6478bd642fULL);
}

__device__ __forceinline__ void cu_insertion_sort_u16(uint16_t *arr, uint32_t len) {
    for (uint32_t i = 1u; i < len; i++) {
        uint16_t key = arr[i];
        uint32_t j = i;
        while (j > 0u && arr[j - 1u] > key) {
            arr[j] = arr[j - 1u];
            j--;
        }
        arr[j] = key;
    }
}

__device__ __forceinline__ void cu_add_u128(
    uint64_t &acc_lo,
    uint64_t &acc_hi,
    uint64_t add_lo,
    uint64_t add_hi
) {
    uint64_t nlo = acc_lo + add_lo;
    uint64_t carry = (nlo < acc_lo) ? 1ULL : 0ULL;
    acc_lo = nlo;
    acc_hi = acc_hi + add_hi + carry;
}

template<uint32_t NW>
__device__ __forceinline__ uint32_t cu_hankel_word_tight(
    const uint32_t *sm_hankel,
    uint32_t idx,
    uint32_t w,
    uint32_t last_w,
    uint32_t tail_mask
) {
    if constexpr (NW >= 4u) {
        uint32_t v = sm_hankel[idx + (w << 5)];
        return (w == NW - 1u) ? (v & tail_mask) : v;
    } else {
        if (w > last_w) return 0u;
        uint32_t v = sm_hankel[idx + (w << 5)];
        return (w == last_w) ? (v & tail_mask) : v;
    }
}

template<uint32_t NW>
__device__ __forceinline__ uint32_t cu_word_mask_tight(
    uint32_t w,
    uint32_t last_w,
    uint32_t tail_mask
) {
    if constexpr (NW >= 4u) {
        return (w == NW - 1u) ? tail_mask : 0xFFFFFFFFu;
    } else {
        return (w < last_w) ? 0xFFFFFFFFu : ((w == last_w) ? tail_mask : 0u);
    }
}

// ============================================================================
// Exact O5 Leaf Canonicalization + Fused Lex-Min Hash & Tight-mod-p Check
// ============================================================================

__device__ inline bool cu_leaf_is_canonical_o5_log(
    const uint8_t *c_log,
    const uint16_t *sorted_raw,
    uint32_t len,
    uint32_t m,
    uint32_t num_rho,
    uint16_t o5_id,
    const uint16_t *sm_exp,
    const uint16_t *root_rank_log,
    const uint8_t *rank1_log,
    const uint8_t *rank2_log
) {
    if (len <= 1u || num_rho == 0u) return true;
    uint16_t rho = 0xFFFFu;
    for (uint32_t i = 0u; i < len; i++) {
        uint16_t r = root_rank_log[c_log[i]];
        if (r < rho) rho = r;
    }
    uint8_t st = 0xFFu;
    uint8_t tt = 0xFFu;
    const uint8_t *rk1 = nullptr;
    const uint8_t *rk2 = nullptr;
    if ((uint32_t)rho < num_rho) {
        rk1 = rank1_log + ((uint32_t)rho * m);
        for (uint32_t i = 0u; i < len; i++) {
            uint8_t r = rk1[c_log[i]];
            if (r < st) st = r;
        }
        if (st != 0xFFu && o5_id != 0xFFFFu) {
            rk2 = rank2_log + ((uint32_t)o5_id * m);
            for (uint32_t i = 0u; i < len; i++) {
                uint8_t r = rk2[c_log[i]];
                if (r < tt) tt = r;
            }
        }
    }

    uint8_t u_log[HYBRID_MAX_N];
    uint16_t u_raw[HYBRID_MAX_N];
    for (uint32_t si = 0u; si < len; si++) {
        uint32_t s = c_log[si];
        if (s == 0u) continue;
        uint16_t ru = 0xFFFFu;
        for (uint32_t i = 0u; i < len; i++) {
            uint32_t y = cu_mod_sub_m(c_log[i], s, m);
            u_log[i] = (uint8_t)y;
            uint16_t r = root_rank_log[y];
            if (r < rho) return false;
            if (r < ru) ru = r;
        }
        if (ru > rho) continue;
        if ((uint32_t)rho < num_rho) {
            uint8_t su = 0xFFu;
            for (uint32_t i = 0u; i < len; i++) {
                uint8_t r = rk1[u_log[i]];
                if (r < st) return false;
                if (r < su) su = r;
            }
            if (su > st) continue;
            if (st != 0xFFu && o5_id != 0xFFFFu) {
                uint8_t tu = 0xFFu;
                for (uint32_t i = 0u; i < len; i++) {
                    uint8_t r = rk2[u_log[i]];
                    if (r < tt) return false;
                    if (r < tu) tu = r;
                }
                if (tu > tt) continue;
            }
        }
        for (uint32_t i = 0u; i < len; i++) {
            u_raw[i] = sm_exp[u_log[i]];
        }
        cu_insertion_sort_u16(u_raw, len);
        for (uint32_t i = 0u; i < len; i++) {
            if (u_raw[i] < sorted_raw[i]) return false;
            if (u_raw[i] > sorted_raw[i]) break;
        }
    }
    return true;
}

__device__ inline bool cu_canon_lex_min_hash_and_tight_log(
    const uint8_t *c_log,
    uint32_t len,
    uint32_t p,
    uint32_t m,
    const uint16_t *sm_exp,
    uint64_t &out_lo,
    uint64_t &out_hi
) {
    if (len <= 1u) {
        uint16_t tmp[1];
        tmp[0] = (len == 1u) ? sm_exp[c_log[0]] : 0u;
        cu_l1_tuple_hash128(p, tmp, len, out_lo, out_hi);
        return (len == 1u);
    }
    uint16_t min_r = 0xFFFFu;
    uint32_t min_mask = 0u;
    for (uint32_t si = 0u; si < len; si++) {
        uint32_t sx = c_log[si];
        for (uint32_t yi = 0u; yi < len; yi++) {
            if (yi == si) continue;
            uint16_t r = sm_exp[cu_mod_sub_m(c_log[yi], sx, m)];
            if (r < min_r) {
                min_r = r;
                min_mask = (1u << si);
            } else if (r == min_r) {
                min_mask |= (1u << si);
            }
        }
    }
    uint16_t best[HYBRID_MAX_N];
    uint16_t tmp[HYBRID_MAX_N];
    for (uint32_t i = 0u; i < len; i++) best[i] = 0xFFFFu;
    while (min_mask != 0u) {
        uint32_t si = cu_ctz(min_mask);
        min_mask &= min_mask - 1u;
        uint32_t sx = c_log[si];
        for (uint32_t yi = 0u; yi < len; yi++) {
            tmp[yi] = sm_exp[cu_mod_sub_m(c_log[yi], sx, m)];
        }
        cu_insertion_sort_u16(tmp, len);
        bool less = false;
        for (uint32_t i = 0u; i < len; i++) {
            if (tmp[i] != best[i]) {
                less = (tmp[i] < best[i]);
                break;
            }
        }
        if (less) {
            for (uint32_t i = 0u; i < len; i++) best[i] = tmp[i];
        }
    }
    cu_l1_tuple_hash128(p, best, len, out_lo, out_hi);
    bool is_std = (best[len - 1u] == (uint16_t)len);
    bool is_u19 = (len == 19u && best[16] == 17u && best[17] == 19u && best[18] == 36u);
    return is_std || is_u19;
}

// ============================================================================
// O3 / O4 / O5 Cuts & Forbid Propagation
// ============================================================================

template<uint32_t NW>
__device__ __forceinline__ void cu_apply_o3_forb_log(
    uint32_t *cand,
    uint32_t xi,
    uint16_t rho,
    uint32_t m,
    const uint16_t *r_less_log
) {
    if (rho == 0xFFFFu || rho == 0u) return;
    for (uint32_t k = 0u; k < (uint32_t)rho; k++) {
        uint32_t rl = r_less_log[k];
        uint32_t p1 = cu_mod_add_m(xi, rl, m);
        uint32_t q1 = cu_mod_sub_m(xi, rl, m);
        cand[p1 >> 5] &= ~(1u << (p1 & 31u));
        cand[q1 >> 5] &= ~(1u << (q1 & 31u));
    }
}

template<uint32_t NW>
__device__ __forceinline__ void cu_apply_o3_forb_reg(
    uint32_t *cand,
    uint32_t xi,
    uint16_t rho,
    uint32_t m,
    const uint16_t *r_less_log
) {
    if (rho == 0xFFFFu || rho == 0u) return;
    for (uint32_t k = 0u; k < (uint32_t)rho; k++) {
        uint32_t rl = r_less_log[k];
        uint32_t p1 = cu_mod_add_m(xi, rl, m);
        uint32_t q1 = cu_mod_sub_m(xi, rl, m);
        uint32_t pw = p1 >> 5, pm = ~(1u << (p1 & 31u));
        uint32_t qw = q1 >> 5, qm = ~(1u << (q1 & 31u));
        #pragma unroll
        for (uint32_t w = 0u; w < NW; w++) {
            if (w == pw) cand[w] &= pm;
            if (w == qw) cand[w] &= qm;
        }
    }
}

template<uint32_t NW>
__device__ inline bool cu_o4_o5_cut_warp(
    const uint8_t *chosen,
    uint32_t depth,
    uint16_t rho,
    uint16_t sigma,
    uint16_t o5_id,
    uint32_t m,
    uint32_t num_rho,
    const uint8_t *rank1_log,
    const uint8_t *rank2_log,
    uint32_t *sg_pre,
    uint32_t lane
) {
    bool do_o4 = (depth >= 3u) && ((uint32_t)rho < num_rho) && (sigma != 0xFFFFu);
    bool do_o5 = (depth >= 4u) && (o5_id != 0xFFFFu);
    if (!do_o4 && !do_o5) return false;

    uint32_t v_pre = (lane < depth) ? (uint32_t)chosen[lane] : 0xFFFFu;
    uint32_t vw_pre = v_pre >> 5;
    uint32_t vb_pre = (lane < depth) ? (1u << (v_pre & 31u)) : 0u;
    #pragma unroll
    for (uint32_t w = 0u; w < NW; w++) {
        uint32_t pw = cu_warp_or((vw_pre == w) ? vb_pre : 0u);
        if (lane == 0u) sg_pre[w] = pw;
    }
    __syncwarp();

    uint32_t lo = depth - 1u;
    uint32_t new_v = chosen[lo];
    bool my_cut = false;

    if (lane < depth) {
        uint32_t s = chosen[lane];
        if (s != 0u) {
            uint32_t r_rho = chosen[1];
            uint32_t b1 = cu_mod_add_m(s, r_rho, m);
            bool hb1 = ((sg_pre[b1 >> 5] >> (b1 & 31u)) & 1u) != 0u;
            if (do_o4 && hb1) {
                const uint8_t *rk1 = rank1_log + ((uint32_t)rho * m);
                uint8_t sig8 = (uint8_t)sigma;
                bool bnew = (lane < lo) && (b1 == new_v);
                uint32_t a_lo = (lane >= lo || bnew) ? 0u : lo;
                for (uint32_t ai = a_lo; ai < depth; ai++) {
                    if (rk1[cu_mod_sub_m(chosen[ai], s, m)] < sig8) {
                        my_cut = true;
                        break;
                    }
                }
            }
            if (!my_cut && do_o5 && hb1) {
                const uint8_t *rk2 = rank2_log + ((uint32_t)o5_id * m);
                uint8_t tau = rk2[chosen[3]];
                if (tau != 0xFFu) {
                    uint32_t s_sig = chosen[2];
                    uint32_t b2 = cu_mod_add_m(s, s_sig, m);
                    if (((sg_pre[b2 >> 5] >> (b2 & 31u)) & 1u) != 0u) {
                        bool bnew = (lane < lo) && (b1 == new_v || b2 == new_v);
                        uint32_t a_lo = (lane >= lo || bnew) ? 0u : lo;
                        for (uint32_t ai = a_lo; ai < depth; ai++) {
                            if (rk2[cu_mod_sub_m(chosen[ai], s, m)] < tau) {
                                my_cut = true;
                                break;
                            }
                        }
                    }
                }
            }
        }
    }
    return cu_warp_any(my_cut);
}

template<uint32_t NW>
__device__ inline void cu_apply_o4_o5_forb_warp(
    const uint8_t *chosen,
    uint32_t depth,
    uint16_t rho,
    uint16_t sigma,
    uint16_t o5_id,
    uint32_t m,
    uint32_t num_rho,
    uint32_t max_l_stride,
    const uint8_t *rank1_log,
    const uint16_t *s_less_log,
    const uint8_t *rank2_log,
    const uint16_t *t_less_log,
    const uint32_t *sg_pre,
    uint32_t *sg_kill,
    uint32_t *cand,
    uint32_t lane
) {
    bool do_o4 = (depth >= 3u) && ((uint32_t)rho < num_rho) && (sigma > 0u) && (sigma != 0xFFFFu);
    bool do_o5 = (depth >= 4u) && (o5_id != 0xFFFFu);
    if (!do_o4 && !do_o5) return;

    if (lane < NW) sg_kill[lane] = 0u;
    __syncwarp();

    uint32_t lo = depth - 1u;
    uint32_t new_v = chosen[lo];
    uint32_t r_rho = chosen[1];

    if (do_o4 && lane < depth) {
        const uint8_t *rk1 = rank1_log + ((uint32_t)rho * m);
        const uint16_t *s_less = s_less_log + ((uint32_t)rho * max_l_stride);
        uint8_t sig8 = (uint8_t)sigma;
        uint32_t s = chosen[lane];
        if (s != 0u) {
            uint32_t b1 = cu_mod_add_m(s, r_rho, m);
            if (((sg_pre[b1 >> 5] >> (b1 & 31u)) & 1u) != 0u) {
                if (lane >= lo || b1 == new_v) {
                    for (uint32_t k = 0u; k < (uint32_t)sigma; k++) {
                        uint32_t fv = cu_mod_add_m(s, s_less[k], m);
                        atomicOr(&sg_kill[fv >> 5], 1u << (fv & 31u));
                    }
                }
            } else if (((cand[b1 >> 5] >> (b1 & 31u)) & 1u) != 0u) {
                if (lane >= lo) {
                    for (uint32_t ai = 0u; ai < depth; ai++) {
                        if (rk1[cu_mod_sub_m(chosen[ai], s, m)] < sig8) {
                            atomicOr(&sg_kill[b1 >> 5], 1u << (b1 & 31u));
                            break;
                        }
                    }
                } else if (rk1[cu_mod_sub_m(new_v, s, m)] < sig8) {
                    atomicOr(&sg_kill[b1 >> 5], 1u << (b1 & 31u));
                }
            }
        }
        uint32_t x = cu_mod_sub_m(chosen[lane], r_rho, m);
        if (x > 0u && ((cand[x >> 5] >> (x & 31u)) & 1u) != 0u) {
            if (lane == lo) {
                for (uint32_t ai = 0u; ai < depth; ai++) {
                    if (rk1[cu_mod_sub_m(chosen[ai], x, m)] < sig8) {
                        atomicOr(&sg_kill[x >> 5], 1u << (x & 31u));
                        break;
                    }
                }
            } else if (rk1[cu_mod_sub_m(new_v, x, m)] < sig8) {
                atomicOr(&sg_kill[x >> 5], 1u << (x & 31u));
            }
        }
    }

    if (do_o5 && lane < depth) {
        const uint8_t *rk2 = rank2_log + ((uint32_t)o5_id * m);
        uint8_t tau = rk2[chosen[3]];
        if (tau > 0u && tau != 0xFFu) {
            const uint16_t *t_less = t_less_log + ((uint32_t)o5_id * max_l_stride);
            uint32_t s_sig = chosen[2];
            uint32_t s = chosen[lane];
            if (s != 0u) {
                uint32_t b1 = cu_mod_add_m(s, r_rho, m);
                uint32_t b2 = cu_mod_add_m(s, s_sig, m);
                bool hb1 = ((sg_pre[b1 >> 5] >> (b1 & 31u)) & 1u) != 0u;
                bool hb2 = ((sg_pre[b2 >> 5] >> (b2 & 31u)) & 1u) != 0u;
                if (hb1 && hb2) {
                    if (lane >= lo || b1 == new_v || b2 == new_v) {
                        for (uint32_t k = 0u; k < (uint32_t)tau; k++) {
                            uint32_t fv = cu_mod_add_m(s, t_less[k], m);
                            atomicOr(&sg_kill[fv >> 5], 1u << (fv & 31u));
                        }
                    }
                } else if (hb1 && ((cand[b2 >> 5] >> (b2 & 31u)) & 1u) != 0u) {
                    if (lane >= lo || b1 == new_v) {
                        for (uint32_t ai = 0u; ai < depth; ai++) {
                            if (rk2[cu_mod_sub_m(chosen[ai], s, m)] < tau) {
                                atomicOr(&sg_kill[b2 >> 5], 1u << (b2 & 31u));
                                break;
                            }
                        }
                    } else if (rk2[cu_mod_sub_m(new_v, s, m)] < tau) {
                        atomicOr(&sg_kill[b2 >> 5], 1u << (b2 & 31u));
                    }
                } else if (hb2 && ((cand[b1 >> 5] >> (b1 & 31u)) & 1u) != 0u) {
                    if (lane >= lo || b2 == new_v) {
                        for (uint32_t ai = 0u; ai < depth; ai++) {
                            if (rk2[cu_mod_sub_m(chosen[ai], s, m)] < tau) {
                                atomicOr(&sg_kill[b1 >> 5], 1u << (b1 & 31u));
                                break;
                            }
                        }
                    } else if (rk2[cu_mod_sub_m(new_v, s, m)] < tau) {
                        atomicOr(&sg_kill[b1 >> 5], 1u << (b1 & 31u));
                    }
                }
            }
            uint32_t x = cu_mod_sub_m(chosen[lane], r_rho, m);
            if (x > 0u && ((cand[x >> 5] >> (x & 31u)) & 1u) != 0u) {
                uint32_t b2 = cu_mod_add_m(x, s_sig, m);
                if (((sg_pre[b2 >> 5] >> (b2 & 31u)) & 1u) != 0u) {
                    if (lane >= lo || b2 == new_v) {
                        for (uint32_t ai = 0u; ai < depth; ai++) {
                            if (rk2[cu_mod_sub_m(chosen[ai], x, m)] < tau) {
                                atomicOr(&sg_kill[x >> 5], 1u << (x & 31u));
                                break;
                            }
                        }
                    } else if (rk2[cu_mod_sub_m(new_v, x, m)] < tau) {
                        atomicOr(&sg_kill[x >> 5], 1u << (x & 31u));
                    }
                }
            }
        }
    }

    __syncwarp();
    if (lane < NW) cand[lane] &= ~sg_kill[lane];
}

// ============================================================================
// Leaf emission
// ============================================================================

struct HybridSmStats {
    uint64_t l1_hash_lo;
    uint64_t l1_hash_hi;
    uint32_t cover_nodes;
    uint32_t l1_covers;
    uint32_t census_covers;
    uint32_t tree_covers;
    uint32_t n_leaves;
};

struct HybridBlockEnv {
    HybridGpuParams P;
    const uint32_t *sm_hankel;
    const uint16_t *sm_exp;
    const uint16_t *r_less_log;
    const uint16_t *root_rank_log;
    const uint8_t  *rank1_log;
    const uint16_t *s_less_log;
    const uint8_t  *rank2_log;
    const uint16_t *t_less_log;
    uint32_t *ctrl;
    HybridCensusItem *census_buf;
    HybridLeaf *tree_buf;
    HybridLeaf *fallback_buf;
    HybridWorkItem *ov_buf;
    HybridSmStats *sm_st;
    uint32_t *sm_size_hist;
};

__device__ __noinline__ void cu_emit_leaf_lane(
    const HybridBlockEnv * __restrict__ env,
    const uint8_t *chosen_log,
    uint32_t base_d,
    uint32_t n_extra,
    uint32_t extra_x,
    uint32_t extra_y,
    uint16_t o5_id,
    HybridSmStats *sm_st,
    uint32_t *sg_size_hist_lt_n
) {
    uint8_t c_log[HYBRID_MAX_N];
    for (uint32_t i = 0u; i < base_d; i++) c_log[i] = chosen_log[i];
    if (n_extra >= 1u) c_log[base_d] = (uint8_t)extra_x;
    if (n_extra >= 2u) c_log[base_d + 1u] = (uint8_t)extra_y;
    uint32_t len = base_d + n_extra;

    const uint16_t *sm_exp = env->sm_exp;
    uint16_t sorted_raw[HYBRID_MAX_N];
    for (uint32_t i = 0u; i < len; i++) {
        sorted_raw[i] = sm_exp[c_log[i]];
    }
    cu_insertion_sort_u16(sorted_raw, len);
    if (!cu_leaf_is_canonical_o5_log(
            c_log, sorted_raw, len, env->P.m, env->P.num_rho, o5_id,
            sm_exp, env->root_rank_log, env->rank1_log, env->rank2_log)) {
        return;
    }

    atomicAdd(&sm_st->l1_covers, 1u);
    uint64_t hlo = 0ULL, hhi = 0ULL;
    bool may_tight = cu_canon_lex_min_hash_and_tight_log(c_log, len, env->P.p, env->P.m, sm_exp, hlo, hhi);
    unsigned long long old_lo = atomicAdd((unsigned long long *)&sm_st->l1_hash_lo, (unsigned long long)hlo);
    unsigned long long carry = ((old_lo + (unsigned long long)hlo) < old_lo) ? 1ULL : 0ULL;
    atomicAdd((unsigned long long *)&sm_st->l1_hash_hi, (unsigned long long)hhi + carry);
    if (len == env->P.n) {
        atomicAdd(&sm_st->n_leaves, 1u);
    } else {
        atomicAdd(&sg_size_hist_lt_n[len], 1u);
    }

    uint32_t *ctrl = env->ctrl;
    if (len > env->P.s0) {
        atomicAdd(&sm_st->census_covers, 1u);
        if (may_tight || env->P.max_e == 0u) {
            uint32_t idx = atomicAdd(&ctrl[CTRL_FALLBACK_CNT], 1u);
            if (idx < env->P.max_fallback) {
                HybridLeaf lf;
                for (uint32_t i = 0u; i < len; i++) lf.vals[i] = sorted_raw[i];
                for (uint32_t i = len; i < HYBRID_MAX_N; i++) lf.vals[i] = 0u;
                lf.len = (uint16_t)len;
                lf.flags = may_tight ? 1u : 0u;
                env->fallback_buf[idx] = lf;
            } else {
                atomicExch(&ctrl[CTRL_TRUNCATED], 1u);
            }
            return;
        }
        uint32_t idx = atomicAdd(&ctrl[CTRL_CENSUS_CNT], 1u);
        if (idx < env->P.max_census) {
            HybridCensusItem ci;
            for (uint32_t i = 0u; i < len; i++) ci.c_log[i] = c_log[i];
            for (uint32_t i = len; i < HYBRID_MAX_N; i++) ci.c_log[i] = 0u;
            env->census_buf[idx] = ci;
        } else {
            atomicExch(&ctrl[CTRL_TRUNCATED], 1u);
        }
    } else {
        atomicAdd(&sm_st->tree_covers, 1u);
        uint32_t idx = atomicAdd(&ctrl[CTRL_TREE_CNT], 1u);
        if (idx < env->P.max_tree) {
            HybridLeaf lf;
            for (uint32_t i = 0u; i < len; i++) lf.vals[i] = sorted_raw[i];
            for (uint32_t i = len; i < HYBRID_MAX_N; i++) lf.vals[i] = 0u;
            lf.len = (uint16_t)len;
            lf.flags = 0u;
            env->tree_buf[idx] = lf;
        } else {
            atomicExch(&ctrl[CTRL_TRUNCATED], 1u);
        }
    }
}

// ============================================================================
// Kernel 1: Warp-cooperative cov2 Minimal-Cover DFS
// ============================================================================

template<uint32_t NW>
struct HybridFrame {
    uint32_t cov[NW];
    uint32_t cov2[NW];
    uint32_t cand[NW];
    uint32_t sib_slack;
    union {
        struct {
            uint16_t sib_drop[12];
            uint8_t  sib_v[12];
        };
        uint8_t rem2_pend_x[32];
    };
    uint8_t  depth;
    uint8_t  branch_t;
    uint8_t  sib_len;
    uint8_t  sib_pos;
};

template<uint32_t NW>
struct HybridDfsScratch {
    HybridFrame<NW> stack[HYBRID_MAX_STACK];
    uint8_t  chosen_log[HYBRID_MAX_N];
    uint16_t rho;
    uint16_t sigma;
    uint16_t o5_id;
    uint16_t _pad;
    uint32_t multi_priv[HYBRID_MAX_N - 1u][NW];
    uint32_t uncov[NW];
    union {
        struct {
            uint32_t c_priv[HYBRID_MAX_N - 1u][NW];
            uint8_t  pend_y[32];
        } rem2;
        struct {
            uint32_t pre[NW];
            uint32_t kill[NW];
        } o45;
        uint16_t w_u16[NW * 32];
        uint32_t gain_hist[64];
    } u;
    uint8_t  warm_w[NW * 32];
};

__device__ __forceinline__ uint64_t cu_reduce_u64_warp(uint64_t val) {
    val += __shfl_down_sync(0xFFFFFFFFu, val, 16);
    val += __shfl_down_sync(0xFFFFFFFFu, val, 8);
    val += __shfl_down_sync(0xFFFFFFFFu, val, 4);
    val += __shfl_down_sync(0xFFFFFFFFu, val, 2);
    val += __shfl_down_sync(0xFFFFFFFFu, val, 1);
    return val;
}

template<uint32_t NW>
__device__ __noinline__ void cu_hybrid_spill_stack(
    const HybridBlockEnv * __restrict__ env,
    HybridDfsScratch<NW> &sg,
    int32_t sp,
    uint32_t lane
) {
    uint32_t *ctrl = env->ctrl;
    if (lane == 0u && cu_global_load_relaxed(&ctrl[CTRL_TRUNCATED]) == 0u) {
        const uint32_t *sm_hankel = env->sm_hankel;
        HybridWorkItem *ov_buf = env->ov_buf;
        uint32_t last_w = env->P.last_w;
        uint32_t tail_mask = env->P.tail_mask;
        uint32_t max_overflow = env->P.max_overflow;
        for (int32_t f = 0; f <= sp; f++) {
            uint16_t bt = (sg.stack[f].branch_t == 0xFFu) ? 0xFFFFu : (uint16_t)sg.stack[f].branch_t;
            if (bt != 0xFFFFu && sg.stack[f].sib_len > 0u && sg.stack[f].sib_pos >= sg.stack[f].sib_len) {
                continue;
            }
            bool has_work = (bt == 0xFFFFu);
            if (!has_work) {
                for (uint32_t w = 0u; w < NW; w++) {
                    uint32_t tc = cu_hankel_word_tight<NW>(sm_hankel, bt, w, last_w, tail_mask);
                    if ((tc & sg.stack[f].cand[w]) != 0u) { has_work = true; break; }
                }
            }
            if (!has_work) continue;
            uint32_t oidx = atomicAdd(&ctrl[CTRL_OV_CNT], 1u);
            if (oidx < max_overflow) {
                HybridWorkItem &dst = ov_buf[oidx];
                for (uint32_t w = 0u; w < NW; w++) {
                    dst.cov[w] = sg.stack[f].cov[w];
                    dst.cov2[w] = sg.stack[f].cov2[w];
                    dst.cand[w] = sg.stack[f].cand[w];
                }
                for (uint32_t w = NW; w < 8u; w++) {
                    dst.cov[w] = 0u; dst.cov2[w] = 0u; dst.cand[w] = 0u;
                }
                uint16_t d = sg.stack[f].depth;
                for (uint32_t i = 0u; i < d; i++) dst.chosen_log[i] = sg.chosen_log[i];
                for (uint32_t i = d; i < HYBRID_MAX_N; i++) dst.chosen_log[i] = 0u;
                dst.rho = sg.rho;
                dst.sigma = sg.sigma;
                dst.o5_id = sg.o5_id;
                dst.depth = d;
                dst.branch_t = bt;
                dst._pad = 0u;
            } else {
                atomicExch(&ctrl[CTRL_TRUNCATED], 1u);
                break;
            }
        }
    }
    __syncwarp();
}

template<uint32_t NW>
__device__ __noinline__ void cu_hybrid_rem1_warp(
    const HybridBlockEnv * __restrict__ env,
    const uint32_t * __restrict__ sm_hankel,
    uint32_t m,
    uint32_t last_w,
    uint32_t tail_mask,
    HybridDfsScratch<NW> &sg,
    const HybridFrame<NW> &fr,
    uint32_t d,
    uint32_t n_multi,
    uint32_t lane
) {
    uint32_t valid[NW];
    #pragma unroll
    for (uint32_t w = 0u; w < NW; w++) valid[w] = fr.cand[w];
    #pragma unroll 1
    for (uint32_t w = 0u; w < NW; w++) {
        uint32_t um = sg.uncov[w];
        if (um == 0u) continue;
        uint32_t ti = (w << 5) + lane;
        bool in_u = ((um >> lane) & 1u) != 0u;
        uint32_t any_v = 0u;
        #pragma unroll
        for (uint32_t ww = 0u; ww < NW; ww++) {
            uint32_t hw = in_u ? sm_hankel[ti + (ww << 5)] : 0xFFFFFFFFu;
            valid[ww] &= cu_warp_and(hw);
            any_v |= valid[ww];
        }
        if (any_v == 0u) return;
    }
    uint32_t any_v = 0u;
    #pragma unroll
    for (uint32_t w = 0u; w < NW; w++) any_v |= valid[w];
    if (any_v == 0u) return;

    uint32_t pend_cnt = 0u;
    #pragma unroll 1
    for (uint32_t w = 0u; w < NW; w++) {
        uint32_t xi = (w << 5) + lane;
        bool ok = false;
        if (xi < m && ((valid[w] >> lane) & 1u) != 0u) {
            ok = true;
            uint32_t ax[NW];
            #pragma unroll
            for (uint32_t ww = 0u; ww < NW; ww++) {
                ax[ww] = cu_hankel_word_tight<NW>(sm_hankel, xi, ww, last_w, tail_mask);
            }
            for (uint32_t k = 0u; k < n_multi; k++) {
                uint32_t rem_p = 0u;
                #pragma unroll
                for (uint32_t ww = 0u; ww < NW; ww++) {
                    rem_p |= sg.multi_priv[k][ww] & ~ax[ww];
                }
                if (rem_p == 0u) { ok = false; break; }
            }
        }
        uint32_t mm = cu_ballot32(ok);
        uint32_t cnt = cu_popc(mm);
        if (cnt > 0u) {
            if (pend_cnt + cnt > 32u) {
                if (lane < pend_cnt) {
                    cu_emit_leaf_lane(
                        env, sg.chosen_log, d, 1u, sg.u.rem2.pend_y[lane], 0u,
                        sg.o5_id, env->sm_st, env->sm_size_hist);
                }
                pend_cnt = 0u;
                __syncwarp();
            }
            if (ok) {
                uint32_t sl = pend_cnt + cu_popc(mm & ((1u << lane) - 1u));
                sg.u.rem2.pend_y[sl] = (uint8_t)xi;
            }
            pend_cnt += cnt;
            __syncwarp();
        }
    }
    if (pend_cnt > 0u && lane < pend_cnt) {
        cu_emit_leaf_lane(
            env, sg.chosen_log, d, 1u, sg.u.rem2.pend_y[lane], 0u,
            sg.o5_id, env->sm_st, env->sm_size_hist);
    }
}

template<uint32_t NW>
__device__ __noinline__ void cu_hybrid_rem2_warp(
    const HybridBlockEnv * __restrict__ env,
    const uint32_t * __restrict__ sm_hankel,
    const uint16_t * __restrict__ r_less_log,
    uint32_t m,
    uint32_t last_w,
    uint32_t tail_mask,
    HybridDfsScratch<NW> &sg,
    HybridFrame<NW> &fr,
    uint32_t d,
    uint32_t n_multi,
    uint32_t lane
) {

    uint32_t u_cnt = cu_warp_sum((lane < NW) ? cu_popc(sg.uncov[lane]) : 0u);
    if (u_cnt > (env->P.max_cov_deg << 1)) return;

    uint32_t best_pk = 0xFFFFFFFFu;
    for (uint32_t w = 0u; w < NW; w++) {
        uint32_t ti = (w << 5) + lane;
        if (ti < m && ((sg.uncov[w] >> lane) & 1u) != 0u) {
            uint32_t deg = 0u;
            for (uint32_t ww = 0u; ww < NW; ww++) {
                deg += cu_popc(sm_hankel[ti + (ww << 5)] & fr.cand[ww]);
            }
            uint32_t pk = (deg << 10) | ti;
            if (pk < best_pk) best_pk = pk;
        }
    }
    uint32_t g_pk = cu_warp_min(best_pk);
    uint32_t best_deg = g_pk >> 10;
    uint32_t best_t = g_pk & 1023u;
    if (best_deg == 0u) return;

    if (lane < NW) {
        fr.cov[lane] = sm_hankel[best_t + (lane << 5)] & fr.cand[lane];
    }
    __syncwarp();
    uint32_t pend_cnt = 0u;

    #pragma unroll 1
    for (uint32_t tw = 0u; tw < NW; tw++) {
        uint32_t tm = fr.cov[tw];
        while (tm != 0u) {
            uint32_t bit = cu_ctz(tm);
            tm &= tm - 1u;
            uint32_t xi = (tw << 5) + bit;
            if (lane == 0u) fr.cand[tw] &= ~(1u << bit);
            __syncwarp();

            uint32_t ax[NW];
            uint32_t u2_cnt = 0u;
            #pragma unroll
            for (uint32_t ww = 0u; ww < NW; ww++) {
                ax[ww] = sm_hankel[xi + (ww << 5)];
                u2_cnt += cu_popc(sg.uncov[ww] & ~ax[ww]);
            }
            if (u2_cnt > env->P.max_cov_deg) continue;

            uint32_t cp_loc[NW];
            uint32_t cp_cnt = 0u;
            uint32_t cp_single = 0xFFFFu;
            if (lane < n_multi) {
                for (uint32_t ww = 0u; ww < NW; ww++) {
                    uint32_t pw = sg.multi_priv[lane][ww] & ~ax[ww];
                    cp_loc[ww] = pw;
                    cp_cnt += cu_popc(pw);
                }
                if (cp_cnt == 1u) {
                    for (uint32_t ww = 0u; ww < NW; ww++) {
                        if (cp_loc[ww] != 0u) { cp_single = (ww << 5) + cu_ctz(cp_loc[ww]); break; }
                    }
                }
            } else if (lane == n_multi) {
                for (uint32_t ww = 0u; ww < NW; ww++) {
                    uint32_t pw = ax[ww] & sg.uncov[ww];
                    cp_loc[ww] = pw;
                    cp_cnt += cu_popc(pw);
                }
                if (cp_cnt == 1u) {
                    for (uint32_t ww = 0u; ww < NW; ww++) {
                        if (cp_loc[ww] != 0u) { cp_single = (ww << 5) + cu_ctz(cp_loc[ww]); break; }
                    }
                }
            }
            if (cu_warp_any(lane < n_multi && cp_cnt == 0u)) continue;

            if (u2_cnt == 0u) {
                if (lane == 0u) {
                    cu_emit_leaf_lane(
                        env, sg.chosen_log, d, 1u, xi, 0u, sg.o5_id, env->sm_st, env->sm_size_hist);
                }
                continue;
            }

            uint32_t valid[NW];
            uint32_t v_any = 0u;
            for (uint32_t ww = 0u; ww < NW; ww++) {
                uint32_t fw = (cp_single != 0xFFFFu)
                    ? sm_hankel[cp_single + (ww << 5)]
                    : 0u;
                valid[ww] = fr.cand[ww] & ~cu_warp_or(fw);
            }
            cu_apply_o3_forb_reg<NW>(valid, xi, sg.rho, m, r_less_log);
            for (uint32_t ww = 0u; ww < NW; ww++) v_any |= valid[ww];
            if (v_any == 0u) continue;

            #pragma unroll 1
            for (uint32_t uw = 0u; uw < NW && v_any != 0u; uw++) {
                uint32_t um = sg.uncov[uw] & ~ax[uw];
                if (um == 0u) continue;
                uint32_t ti = (uw << 5) + lane;
                bool in_u2 = ((um >> lane) & 1u) != 0u;
                v_any = 0u;
                #pragma unroll
                for (uint32_t ww = 0u; ww < NW; ww++) {
                    uint32_t hw = in_u2 ? sm_hankel[ti + (ww << 5)] : 0xFFFFFFFFu;
                    valid[ww] &= cu_warp_and(hw);
                    v_any |= valid[ww];
                }
            }
            if (v_any == 0u) continue;

            if (sg.o5_id != 0xFFFFu || ((uint32_t)sg.rho < env->P.num_rho && sg.sigma != 0xFFFFu)) {
                if (lane == 0u) sg.chosen_log[d] = (uint8_t)xi;
                __syncwarp();
                if (cu_o4_o5_cut_warp<NW>(
                        sg.chosen_log, d + 1u, sg.rho, sg.sigma, sg.o5_id, m, env->P.num_rho,
                        env->rank1_log, env->rank2_log, sg.u.rem2.c_priv[0], lane)) {
                    continue;
                }
            }

            uint32_t cp_mask = cu_ballot32(lane <= n_multi && cp_cnt >= 2u);
            uint32_t n_cp = cu_popc(cp_mask);
            if (lane <= n_multi && cp_cnt >= 2u) {
                uint32_t sl = cu_popc(cp_mask & ((1u << lane) - 1u));
                for (uint32_t ww = 0u; ww < NW; ww++) sg.u.rem2.c_priv[sl][ww] = cp_loc[ww];
            }
            __syncwarp();

            #pragma unroll 1
            for (uint32_t vw = 0u; vw < NW; vw++) {
                uint32_t yi = (vw << 5) + lane;
                bool ok_y = false;
                if (yi < m && ((valid[vw] >> lane) & 1u) != 0u) {
                    ok_y = true;
                    uint32_t ay[NW];
                    for (uint32_t ww = 0u; ww < NW; ww++) {
                        ay[ww] = sm_hankel[yi + (ww << 5)];
                    }
                    for (uint32_t k = 0u; k < n_cp; k++) {
                        uint32_t rp = 0u;
                        for (uint32_t ww = 0u; ww < NW; ww++) {
                            rp |= sg.u.rem2.c_priv[k][ww] & ~ay[ww];
                        }
                        if (rp == 0u) { ok_y = false; break; }
                    }
                }
                uint32_t ym = cu_ballot32(ok_y);
                uint32_t ycnt = cu_popc(ym);
                if (ycnt > 0u) {
                    if (pend_cnt + ycnt > 32u) {
                        if (lane < pend_cnt) {
                            cu_emit_leaf_lane(
                                env, sg.chosen_log, d, 2u, fr.rem2_pend_x[lane],
                                sg.u.rem2.pend_y[lane], sg.o5_id, env->sm_st, env->sm_size_hist);
                        }
                        pend_cnt = 0u;
                        __syncwarp();
                    }
                    if (ok_y) {
                        uint32_t sl = pend_cnt + cu_popc(ym & ((1u << lane) - 1u));
                        fr.rem2_pend_x[sl] = (uint8_t)xi;
                        sg.u.rem2.pend_y[sl] = (uint8_t)yi;
                    }
                    pend_cnt += ycnt;
                    __syncwarp();
                }
            }
        }
    }
    if (pend_cnt > 0u && lane < pend_cnt) {
        cu_emit_leaf_lane(
            env, sg.chosen_log, d, 2u, fr.rem2_pend_x[lane],
            sg.u.rem2.pend_y[lane], sg.o5_id, env->sm_st, env->sm_size_hist);
    }
}

template<uint32_t NW>
__device__ inline void cu_hybrid_cov2_dfs_impl(
    const HybridGpuParams P,
    const HybridBlockEnv * __restrict__ env,
    const uint32_t * __restrict__ sm_hankel,
    const uint16_t * __restrict__ r_less_log,
    const uint8_t * __restrict__ rank1_log,
    const uint16_t * __restrict__ s_less_log,
    const uint8_t * __restrict__ rank2_log,
    const uint16_t * __restrict__ t_less_log,
    const uint16_t * __restrict__ inv_deg_u16,
    const HybridWorkItem * __restrict__ items,
    uint32_t * __restrict__ ctrl,
    HybridWorkItem * __restrict__ ov_buf,
    HybridSgStats * __restrict__ sg_stats,
    HybridDfsScratch<NW> &sg,
    uint32_t sg_global_id,
    uint32_t lane
) {
    (void)sg_stats;
    (void)sg_global_id;

    uint32_t soft_census = (P.max_census > 131072u) ? (P.max_census - 131072u) : (P.max_census >> 1);
    uint32_t soft_tree   = (P.max_tree > 65536u)    ? (P.max_tree - 65536u)    : (P.max_tree >> 1);
    uint32_t soft_ov     = (P.max_overflow > 4096u) ? (P.max_overflow - 4096u) : (P.max_overflow >> 1);

    for (;;) {
        uint32_t trunc = 0u;
        if (lane == 0u) {
            trunc = cu_global_load_relaxed(&ctrl[CTRL_TRUNCATED]);
            if (trunc == 0u) {
                uint32_t cc = cu_global_load_relaxed(&ctrl[CTRL_CENSUS_CNT]);
                uint32_t tc = cu_global_load_relaxed(&ctrl[CTRL_TREE_CNT]);
                uint32_t oc = cu_global_load_relaxed(&ctrl[CTRL_OV_CNT]);
                if (cc >= soft_census || tc >= soft_tree || oc >= soft_ov) trunc = 2u;
            }
        }
        trunc = cu_bcast0(trunc);
        if (trunc == 1u) break;

        uint32_t item_idx = 0u;
        if (lane == 0u) item_idx = atomicAdd(&ctrl[CTRL_NEXT_ITEM], 1u);
        item_idx = cu_bcast0(item_idx);
        if (item_idx >= P.num_items) break;

        if (trunc == 2u) {
            if (lane == 0u) {
                uint32_t oidx = atomicAdd(&ctrl[CTRL_OV_CNT], 1u);
                if (oidx < P.max_overflow) {
                    ov_buf[oidx] = items[item_idx];
                } else {
                    atomicExch(&ctrl[CTRL_TRUNCATED], 1u);
                }
            }
            continue;
        }

        if (lane == 0u) {
            const HybridWorkItem &it = items[item_idx];
            for (uint32_t w = 0u; w < NW; w++) {
                sg.stack[0].cov[w] = it.cov[w];
                sg.stack[0].cov2[w] = it.cov2[w];
                sg.stack[0].cand[w] = it.cand[w];
            }
            sg.stack[0].depth = (uint8_t)it.depth;
            sg.stack[0].branch_t = (it.branch_t == 0xFFFFu) ? 0xFFu : (uint8_t)it.branch_t;
            sg.stack[0].sib_len = 0u;
            sg.stack[0].sib_pos = 0u;
            sg.stack[0].sib_slack = 0xFFFFFFFFu;
            sg.rho = it.rho;
            sg.sigma = it.sigma;
            sg.o5_id = it.o5_id;
            for (uint32_t i = 0u; i < it.depth; i++) sg.chosen_log[i] = it.chosen_log[i];
        }
        #pragma unroll
        for (uint32_t w = 0u; w < NW; w++) sg.warm_w[(w << 5) + lane] = 255u;
        __syncwarp();

        int32_t sp = 0;
        uint32_t steps = 0u;

        while (sp >= 0) {
            uint32_t need_spill = 0u;
            if (lane == 0u) {
                if (steps >= P.step_budget || sp + 1 >= (int32_t)HYBRID_MAX_STACK) {
                    need_spill = 1u;
                } else if ((steps & 15u) == 0u) {
                    if (cu_global_load_relaxed(&ctrl[CTRL_TRUNCATED]) != 0u) {
                        need_spill = 1u;
                    } else {
                        uint32_t cc = cu_global_load_relaxed(&ctrl[CTRL_CENSUS_CNT]);
                        uint32_t tc = cu_global_load_relaxed(&ctrl[CTRL_TREE_CNT]);
                        if (cc >= soft_census || tc >= soft_tree) need_spill = 1u;
                    }
                }
            }
            if (cu_bcast0(need_spill) != 0u) {
                cu_hybrid_spill_stack<NW>(env, sg, sp, lane);
                break;
            }

            HybridFrame<NW> &fr = sg.stack[sp];

            if (fr.branch_t != 0xFFu) {
                uint32_t found_xi = 0xFFFFu;
                if (lane == 0u) {
                    if (fr.sib_len > 0u) {
                        if (fr.sib_pos < fr.sib_len) {
                            uint32_t pos = fr.sib_pos;
                            uint32_t raw_d = (uint32_t)fr.sib_drop[pos];
                            if ((raw_d & 0x8000u) != 0u) {
                                uint32_t inc_pen = raw_d & 0x7FFFu;
                                if (inc_pen > fr.sib_slack) {
                                    fr.sib_pos = fr.sib_len;
                                } else {
                                    found_xi = (uint32_t)fr.sib_v[pos];
                                    fr.cand[found_xi >> 5] &= ~(1u << (found_xi & 31u));
                                    fr.sib_pos = (uint8_t)(pos + 1u);
                                }
                            } else {
                                found_xi = (uint32_t)fr.sib_v[pos];
                                fr.cand[found_xi >> 5] &= ~(1u << (found_xi & 31u));
                                if (raw_d > fr.sib_slack) {
                                    fr.sib_pos = fr.sib_len;
                                } else {
                                    fr.sib_slack -= raw_d;
                                    fr.sib_pos = (uint8_t)(pos + 1u);
                                }
                            }
                        }
                    } else {
                        uint32_t bt = fr.branch_t;
                        for (uint32_t w = 0u; w < NW; w++) {
                            uint32_t m_w = sm_hankel[bt + (w << 5)] & fr.cand[w];
                            if (m_w != 0u) {
                                uint32_t bit = cu_ctz(m_w);
                                found_xi = (w << 5) + bit;
                                fr.cand[w] &= ~(1u << bit);
                                break;
                            }
                        }
                    }
                    if (found_xi != 0xFFFFu) sg.chosen_log[fr.depth] = (uint8_t)found_xi;
                }
                __syncwarp();
                found_xi = cu_bcast0(found_xi);
                if (found_xi == 0xFFFFu) {
                    sp -= 1;
                    continue;
                }
                uint32_t nd = (uint32_t)fr.depth + 1u;
                if (cu_o4_o5_cut_warp<NW>(
                        sg.chosen_log, nd, sg.rho, sg.sigma, sg.o5_id, P.m, P.num_rho,
                        rank1_log, rank2_log, sg.u.o45.pre, lane)) {
                    continue;
                }
                HybridFrame<NW> &ch = sg.stack[sp + 1];
                if (lane == 0u) {
                    for (uint32_t w = 0u; w < NW; w++) {
                        uint32_t ax = cu_hankel_word_tight<NW>(sm_hankel, found_xi, w, P.last_w, P.tail_mask);
                        ch.cov2[w] = fr.cov2[w] | (fr.cov[w] & ax);
                        ch.cov[w] = fr.cov[w] | ax;
                        ch.cand[w] = fr.cand[w];
                    }
                    cu_apply_o3_forb_log<NW>(ch.cand, found_xi, sg.rho, P.m, r_less_log);
                    ch.depth = (uint8_t)nd;
                    ch.branch_t = 0xFFu;
                    ch.sib_len = 0u;
                    ch.sib_pos = 0u;
                    ch.sib_slack = 0xFFFFFFFFu;
                }
                __syncwarp();
                cu_apply_o4_o5_forb_warp<NW>(
                    sg.chosen_log, nd, sg.rho, sg.sigma, sg.o5_id, P.m, P.num_rho,
                    P.max_l_stride, rank1_log, s_less_log, rank2_log, t_less_log,
                    sg.u.o45.pre, sg.u.o45.kill, ch.cand, lane);
                __syncwarp();
                sp += 1;
                continue;
            }

            if (lane == 0u) atomicAdd(&env->sm_st->cover_nodes, 1u);
            steps += 1u;

            bool popped = false;
            for (;;) {
                uint32_t d = fr.depth;
                uint32_t uncov_any = 0u;
                for (uint32_t w = 0u; w < NW; w++) {
                    uint32_t uw = cu_word_mask_tight<NW>(w, P.last_w, P.tail_mask) & ~fr.cov[w];
                    if (lane == 0u) sg.uncov[w] = uw;
                    uncov_any |= uw;
                }
                __syncwarp();

                if (uncov_any == 0u) {
                    if (lane == 0u) {
                        cu_emit_leaf_lane(
                            env, sg.chosen_log, d, 0u, 0u, 0u, sg.o5_id, env->sm_st, env->sm_size_hist);
                    }
                    popped = true;
                    break;
                }

                uint32_t rem = P.n - d;
                if (rem == 0u) { popped = true; break; }

                uint32_t pc_loc[NW];
                uint32_t pc_cnt = 0u;
                uint32_t single_pt = 0xFFFFu;
                if (lane < d) {
                    uint32_t ci = sg.chosen_log[lane];
                    for (uint32_t w = 0u; w < NW; w++) {
                        uint32_t priv_w = fr.cov[w] & ~fr.cov2[w];
                        uint32_t pw = sm_hankel[ci + (w << 5)] & priv_w;
                        pc_loc[w] = pw;
                        pc_cnt += cu_popc(pw);
                    }
                    if (pc_cnt == 1u) {
                        for (uint32_t w = 0u; w < NW; w++) {
                            if (pc_loc[w] != 0u) { single_pt = (w << 5) + cu_ctz(pc_loc[w]); break; }
                        }
                    }
                }
                if (cu_warp_any(lane < d && pc_cnt == 0u)) { popped = true; break; }
                if (cu_warp_any(single_pt != 0xFFFFu)) {
                    for (uint32_t w = 0u; w < NW; w++) {
                        uint32_t fw = (single_pt != 0xFFFFu)
                            ? cu_hankel_word_tight<NW>(sm_hankel, single_pt, w, P.last_w, P.tail_mask)
                            : 0u;
                        uint32_t all_fw = cu_warp_or(fw);
                        if (lane == 0u) fr.cand[w] &= ~all_fw;
                    }
                }
                uint32_t multi_mask = cu_ballot32(lane < d && pc_cnt >= 2u);
                uint32_t n_multi = cu_popc(multi_mask);
                if (lane < d && pc_cnt >= 2u) {
                    uint32_t slot_m = cu_popc(multi_mask & ((1u << lane) - 1u));
                    for (uint32_t w = 0u; w < NW; w++) sg.multi_priv[slot_m][w] = pc_loc[w];
                }
                __syncwarp();

                if (rem == 1u) {
                    cu_hybrid_rem1_warp<NW>(
                        env, sm_hankel, P.m, P.last_w, P.tail_mask,
                        sg, fr, d, n_multi, lane);
                    popped = true;
                    break;
                }

                if (rem == 2u) {
                    cu_hybrid_rem2_warp<NW>(
                        env, sm_hankel, r_less_log, P.m, P.last_w, P.tail_mask,
                        sg, fr, d, n_multi, lane);
                    popped = true;
                    break;
                }

                // General rem >= 3 node
                uint32_t uncov_cnt = 0u;
                for (uint32_t w = 0u; w < NW; w++) uncov_cnt += cu_popc(sg.uncov[w]);

                if (lane < 32u) {
                    sg.u.gain_hist[lane] = 0u;
                    sg.u.gain_hist[lane + 32u] = 0u;
                }
                __syncwarp();

                uint32_t my_union[NW];
                for (uint32_t w = 0u; w < NW; w++) my_union[w] = 0u;
                uint32_t my_max_g = 0u;
                uint32_t my_ncand = 0u;

                for (uint32_t w = 0u; w < NW; w++) {
                    uint32_t cw = fr.cand[w];
                    if (cw == 0u) continue;
                    uint32_t xi = (w << 5) + lane;
                    bool keep = false;
                    uint32_t g = 0u;
                    if (xi < P.m && ((cw >> lane) & 1u) != 0u) {
                        uint32_t ax[NW];
                        for (uint32_t ww = 0u; ww < NW; ww++) {
                            ax[ww] = sm_hankel[xi + (ww << 5)];
                            g += cu_popc(ax[ww] & sg.uncov[ww]);
                        }
                        if (g > 0u) {
                            keep = true;
                            for (uint32_t k = 0u; k < n_multi; k++) {
                                uint32_t rp = 0u;
                                for (uint32_t ww = 0u; ww < NW; ww++) {
                                    rp |= sg.multi_priv[k][ww] & ~ax[ww];
                                }
                                if (rp == 0u) { keep = false; break; }
                            }
                            if (keep) {
                                for (uint32_t ww = 0u; ww < NW; ww++) my_union[ww] |= ax[ww];
                                if (g > my_max_g) my_max_g = g;
                                my_ncand += 1u;
                                uint32_t gb = (g < 63u) ? g : 63u;
                                atomicAdd(&sg.u.gain_hist[gb], 1u);
                            }
                        }
                    }
                    uint32_t fw = cu_ballot32(keep);
                    if (lane == 0u) fr.cand[w] = fw;
                }
                uint32_t union_ok = 1u;
                for (uint32_t w = 0u; w < NW; w++) {
                    uint32_t uw = cu_warp_or(my_union[w]);
                    if ((sg.uncov[w] & ~uw) != 0u) union_ok = 0u;
                }
                uint32_t n_cand = cu_warp_sum(my_ncand);
                uint32_t max_gain = cu_warp_max(my_max_g);
                __syncwarp();

                if (n_cand == 0u || union_ok == 0u || max_gain * rem < uncov_cnt) {
                    popped = true;
                    break;
                }

                uint32_t top_ok = 1u;
                if (lane == 0u) {
                    uint32_t top_sum = 0u;
                    uint32_t need = rem;
                    uint32_t g = (max_gain < 63u) ? max_gain : 63u;
                    while (g > 0u && need > 0u) {
                        uint32_t cnt = sg.u.gain_hist[g];
                        uint32_t take = (cnt < need) ? cnt : need;
                        top_sum += take * g;
                        need -= take;
                        g -= 1u;
                    }
                    if (top_sum < uncov_cnt) top_ok = 0u;
                }
                if (cu_bcast0(top_ok) == 0u) { popped = true; break; }

                bool do_wgain = (P.use_wgain != 0u) && (rem >= 3u) && (n_cand > rem);
                uint32_t best_pk = 0xFFFFFFFFu;
                uint32_t my_tw = 0u;
                for (uint32_t w = 0u; w < NW; w++) {
                    uint32_t ti = (w << 5) + lane;
                    if (ti < P.m && ((sg.uncov[w] >> lane) & 1u) != 0u) {
                        uint32_t deg = 0u;
                        for (uint32_t ww = 0u; ww < NW; ww++) {
                            deg += cu_popc(sm_hankel[ti + (ww << 5)] & fr.cand[ww]);
                        }
                        uint32_t pk = (deg << 10) | ti;
                        if (pk < best_pk) best_pk = pk;
                        if (do_wgain && deg > 0u) {
                            uint16_t wt = inv_deg_u16[(deg <= 256u) ? deg : 256u];
                            uint8_t ww = sg.warm_w[ti];
                            if (ww != 255u) {
                                uint32_t wv = ((uint32_t)ww << 3) + (wt >> 3);
                                uint32_t wc = (uint32_t)inv_deg_u16[1];
                                wt = (uint16_t)((wv < wc) ? wv : wc);
                            }
                            sg.u.w_u16[ti] = wt;
                            my_tw += (uint32_t)wt;
                        }
                    }
                }
                uint32_t g_pk = cu_warp_min(best_pk);
                uint32_t best_deg = g_pk >> 10;
                uint32_t best_t = g_pk & 1023u;
                uint32_t total_w = cu_warp_sum(my_tw);
                __syncwarp();

                if (best_deg == 0u) { popped = true; break; }
                if (best_deg == 1u) {
                do_unit_prop:
                    uint32_t fxi = 0xFFFFu;
                    if (lane == 0u) {
                        for (uint32_t w = 0u; w < NW; w++) {
                            uint32_t m_w = cu_hankel_word_tight<NW>(sm_hankel, best_t, w, P.last_w, P.tail_mask) & fr.cand[w];
                            if (m_w != 0u) { fxi = (w << 5) + cu_ctz(m_w); break; }
                        }
                    }
                    fxi = cu_bcast0(fxi);
                    if (fxi == 0xFFFFu) { popped = true; break; }

                    uint32_t new_cov[NW], new_cov2[NW];
                    uint32_t gains_any = 0u;
                    for (uint32_t w = 0u; w < NW; w++) {
                        uint32_t ax = cu_hankel_word_tight<NW>(sm_hankel, fxi, w, P.last_w, P.tail_mask);
                        gains_any |= ax & ~fr.cov[w];
                        new_cov[w] = fr.cov[w] | ax;
                        new_cov2[w] = fr.cov2[w] | (fr.cov[w] & ax);
                    }
                    if (gains_any == 0u) { popped = true; break; }
                    bool my_dead = false;
                    if (lane < d) {
                        uint32_t c_id = sg.chosen_log[lane];
                        uint32_t p_any = 0u;
                        for (uint32_t w = 0u; w < NW; w++) {
                            p_any |= cu_hankel_word_tight<NW>(sm_hankel, c_id, w, P.last_w, P.tail_mask)
                                     & (new_cov[w] & ~new_cov2[w]);
                        }
                        if (p_any == 0u) my_dead = true;
                    }
                    if (cu_warp_any(my_dead)) { popped = true; break; }

                    if (lane == 0u) sg.chosen_log[d] = (uint8_t)fxi;
                    __syncwarp();
                    uint32_t nd = d + 1u;
                    if (cu_o4_o5_cut_warp<NW>(
                            sg.chosen_log, nd, sg.rho, sg.sigma, sg.o5_id, P.m, P.num_rho,
                            rank1_log, rank2_log, sg.u.o45.pre, lane)) {
                        popped = true;
                        break;
                    }
                    if (lane == 0u) {
                        for (uint32_t w = 0u; w < NW; w++) {
                            fr.cov[w] = new_cov[w];
                            fr.cov2[w] = new_cov2[w];
                        }
                        fr.cand[fxi >> 5] &= ~(1u << (fxi & 31u));
                        cu_apply_o3_forb_log<NW>(fr.cand, fxi, sg.rho, P.m, r_less_log);
                        fr.depth = (uint8_t)nd;
                    }
                    __syncwarp();
                    cu_apply_o4_o5_forb_warp<NW>(
                        sg.chosen_log, nd, sg.rho, sg.sigma, sg.o5_id, P.m, P.num_rho,
                        P.max_l_stride, rank1_log, s_less_log, rank2_log, t_less_log,
                        sg.u.o45.pre, sg.u.o45.kill, fr.cand, lane);
                    __syncwarp();
                    continue;
                }

                bool sib_cached = false;
                if (do_wgain) {
                    uint16_t my_g[NW];
                    uint32_t alive_w = 0u;
                    #pragma unroll
                    for (uint32_t w = 0u; w < NW; w++) {
                        uint32_t xi = (w << 5) + lane;
                        if (xi < P.m && ((fr.cand[w] >> lane) & 1u) != 0u) {
                            alive_w |= (1u << w);
                        }
                        my_g[w] = 0u;
                    }
                    #pragma unroll 1
                    for (uint32_t uw = 0u; uw < NW; uw++) {
                        uint32_t um = sg.uncov[uw];
                        while (um != 0u) {
                            uint32_t b = cu_ctz(um);
                            um &= um - 1u;
                            uint32_t ti = (uw << 5) + b;
                            uint32_t wt = (uint32_t)sg.u.w_u16[ti];
                            #pragma unroll
                            for (uint32_t w = 0u; w < NW; w++) {
                                uint32_t hw = sm_hankel[ti + (w << 5)];
                                if (((hw >> lane) & 1u) != 0u) my_g[w] = (uint16_t)((uint32_t)my_g[w] + wt);
                            }
                        }
                    }

                    uint32_t max_rounds = (rem >= 6u) ? 40u : ((rem >= 4u) ? 18u : 10u);
                    uint32_t wg_status = 0u;
                    uint32_t cur_total_w = total_w;
                    uint32_t alive_cnt = n_cand;
                    bool any_del_total = false;
                    uint32_t best_rel_gap = 0xFFFFFFFFu;
                    uint32_t stall_cnt = 0u;
                    uint32_t max_stall = (rem >= 6u) ? 5u : ((rem >= 4u) ? 3u : 2u);
                    uint32_t last_avail = alive_w;
                    uint32_t last_top_w_sum = 0u;
                    uint32_t last_top0_g = 0u;
                    bool wg_updated = false;

                    for (uint32_t rnd = 0u; rnd < max_rounds; rnd++) {
                        uint32_t avail = alive_w;
                        uint32_t top_w_sum = 0u;
                        uint32_t top0_g = 0u;
                        uint32_t last_g = 0u;
                        bool need_cov = (rnd + 1u < max_rounds);
                        uint32_t top_cov_lane = 0u;
                        uint32_t top_cov2_lane = 0u;

                        uint32_t best_c = 0u;
                        if (avail != 0u) {
                            #pragma unroll
                            for (uint32_t w = 0u; w < NW; w++) {
                                if (((avail >> w) & 1u) != 0u) {
                                    uint32_t pk = ((uint32_t)my_g[w] << 9) | ((w << 5) + lane);
                                    if (pk > best_c) best_c = pk;
                                }
                            }
                        }

                        for (uint32_t k = 0u; k < rem; k++) {
                            uint32_t g_win = cu_warp_max(best_c);
                            uint32_t win_g = g_win >> 9;
                            uint32_t win_xi = g_win & 511u;
                            if (win_g == 0u) { last_g = 0u; break; }
                            top_w_sum += win_g;
                            if (k == 0u) top0_g = win_g;
                            last_g = win_g;
                            if (top_w_sum + (rem - 1u - k) * win_g < cur_total_w) {
                                top_w_sum = 0u;
                                break;
                            }
                            if ((win_xi & 31u) == lane) {
                                avail &= ~(1u << (win_xi >> 5));
                                if (k + 1u < rem) {
                                    best_c = 0u;
                                    if (avail != 0u) {
                                        #pragma unroll
                                        for (uint32_t w = 0u; w < NW; w++) {
                                            if (((avail >> w) & 1u) != 0u) {
                                                uint32_t pk = ((uint32_t)my_g[w] << 9) | ((w << 5) + lane);
                                                if (pk > best_c) best_c = pk;
                                            }
                                        }
                                    }
                                }
                            }
                            if (need_cov && lane < NW) {
                                uint32_t h_tc = sm_hankel[win_xi + (lane << 5)];
                                top_cov2_lane |= (top_cov_lane & h_tc);
                                top_cov_lane |= h_tc;
                            }
                        }

                        if (top_w_sum < cur_total_w) { wg_status = 1u; break; }
                        last_avail = avail;
                        last_top_w_sum = top_w_sum;
                        last_top0_g = top0_g;

                        uint32_t top_rm1 = top_w_sum - last_g;
                        bool any_del = false;
                        if (cur_total_w > top_rm1) {
                            uint32_t min_need = cur_total_w - top_rm1;
                            uint32_t round_del = 0u;
                            #pragma unroll
                            for (uint32_t w = 0u; w < NW; w++) {
                                bool kill = (((alive_w >> w) & 1u) != 0u)
                                            && ((uint32_t)my_g[w] < min_need);
                                uint32_t km = cu_ballot32(kill);
                                if (km != 0u) {
                                    round_del += cu_popc(km);
                                    if (kill) {
                                        alive_w &= ~(1u << w);
                                        my_g[w] = 0u;
                                    }
                                    if (lane == 0u) fr.cand[w] &= ~km;
                                }
                            }
                            if (round_del != 0u) {
                                any_del = true;
                                any_del_total = true;
                                alive_cnt = (alive_cnt > round_del) ? (alive_cnt - round_del) : 0u;
                                if (alive_cnt == 0u) { wg_status = 1u; break; }
                            }
                        }

                        uint32_t gap = top_w_sum - cur_total_w;
                        uint32_t rel_gap = (cur_total_w > 0u)
                            ? (uint32_t)((float)(gap << 10) * __frcp_rn((float)cur_total_w))
                            : 1024u;
                        if (any_del) {
                            best_rel_gap = rel_gap;
                            stall_cnt = 0u;
                        } else if (rnd == 0u) {
                            best_rel_gap = rel_gap;
                            if (gap > cur_total_w) break;
                            if (gap * 3u > cur_total_w && max_rounds > 8u) max_rounds = 8u;
                        } else {
                            if (rel_gap + 4u < best_rel_gap) {
                                best_rel_gap = rel_gap;
                                stall_cnt = 0u;
                            } else {
                                if (rel_gap < best_rel_gap) best_rel_gap = rel_gap;
                                stall_cnt += 1u;
                            }
                            if (stall_cnt >= max_stall) break;
                        }
                        if (rnd + 1u >= max_rounds) break;

                        uint32_t missed_lane = (lane < NW) ? (sg.uncov[lane] & ~top_cov_lane) : 0u;
                        uint32_t over_lane   = (lane < NW) ? (sg.uncov[lane] & top_cov2_lane) : 0u;
                        uint32_t missed_cnt  = cu_warp_sum(cu_popc(missed_lane));
                        uint32_t over_cnt    = cu_warp_sum(cu_popc(over_lane));
                        uint32_t act_cnt     = missed_cnt + over_cnt;
                        if (act_cnt == 0u) break;

                        float step_f = (stall_cnt == 0u) ? 1.5f
                            : ((stall_cnt == 1u) ? 1.0f : ((stall_cnt == 2u) ? 0.5f : 0.25f));
                        uint32_t raw_delta = (uint32_t)((float)gap * step_f * __frcp_rn((float)act_cnt)) + 1u;
                        uint32_t delta = raw_delta;
                        if (delta > 8192u) delta = 8192u;
                        if (missed_cnt > 0u) {
                            uint32_t max_hit = (missed_cnt < P.max_cov_deg) ? missed_cnt : P.max_cov_deg;
                            if (max_hit == 0u) max_hit = 1u;
                            uint32_t headroom = (64000u > top0_g) ? (64000u - top0_g) : 0u;
                            uint32_t max_safe = (uint32_t)((float)headroom * __frcp_rn((float)max_hit));
                            if (max_safe == 0u) break;
                            if (delta > max_safe) delta = max_safe;
                        }
                        uint32_t dec_cnt = 0u;
                        #pragma unroll 1
                        for (uint32_t ww = 0u; ww < NW; ww++) {
                            uint32_t mw = __shfl_sync(0xFFFFFFFFu, missed_lane, ww);
                            uint32_t ow = __shfl_sync(0xFFFFFFFFu, over_lane, ww);
                            if ((mw | ow) == 0u) continue;
                            uint32_t ti = (ww << 5) + lane;
                            bool do_dec = false;
                            if (ti < P.m) {
                                if (((mw >> lane) & 1u) != 0u) {
                                    sg.u.w_u16[ti] = (uint16_t)((uint32_t)sg.u.w_u16[ti] + delta);
                                } else if (((ow >> lane) & 1u) != 0u && (uint32_t)sg.u.w_u16[ti] >= delta) {
                                    sg.u.w_u16[ti] = (uint16_t)((uint32_t)sg.u.w_u16[ti] - delta);
                                    do_dec = true;
                                }
                            }
                            uint32_t dw = cu_ballot32(do_dec);
                            dec_cnt += cu_popc(dw);
                            if ((mw | dw) == 0u) continue;
                            #pragma unroll
                            for (uint32_t w = 0u; w < NW; w++) {
                                if (((alive_w >> w) & 1u) != 0u) {
                                    uint32_t hw = sm_hankel[ti + (w << 5)];
                                    int32_t dh = (int32_t)cu_popc(mw & hw) - (int32_t)cu_popc(dw & hw);
                                    my_g[w] = (uint16_t)((int32_t)my_g[w] + (int32_t)delta * dh);
                                }
                            }
                        }
                        if (missed_cnt == 0u && dec_cnt == 0u) break;
                        cur_total_w = cur_total_w + delta * missed_cnt - delta * dec_cnt;
                        wg_updated = true;
                    }

                    if (wg_updated && rem >= 5u) {
                        uint32_t my_mw = 0u;
                        #pragma unroll
                        for (uint32_t w = 0u; w < NW; w++) {
                            uint32_t ti = (w << 5) + lane;
                            if (ti < P.m && ((sg.uncov[w] >> lane) & 1u) != 0u) {
                                uint32_t wv = (uint32_t)sg.u.w_u16[ti];
                                if (wv > my_mw) my_mw = wv;
                            }
                        }
                        uint32_t max_w = cu_warp_max(my_mw);
                        if (max_w > 0u) {
                            float sc = 254.0f * __frcp_rn((float)max_w);
                            #pragma unroll
                            for (uint32_t w = 0u; w < NW; w++) {
                                uint32_t ti = (w << 5) + lane;
                                if (ti < P.m && ((sg.uncov[w] >> lane) & 1u) != 0u) {
                                    uint32_t q = (uint32_t)((float)sg.u.w_u16[ti] * sc);
                                    sg.warm_w[ti] = (uint8_t)((q < 254u) ? q : 254u);
                                }
                            }
                        }
                    }

                    __syncwarp();
                    if (wg_status == 1u) { popped = true; break; }

                    if (any_del_total) {
                        uint32_t bpk = 0xFFFFFFFFu;
                        for (uint32_t w = 0u; w < NW; w++) {
                            uint32_t ti = (w << 5) + lane;
                            if (ti < P.m && ((sg.uncov[w] >> lane) & 1u) != 0u) {
                                uint32_t deg = 0u;
                                for (uint32_t ww = 0u; ww < NW; ww++) {
                                    deg += cu_popc(sm_hankel[ti + (ww << 5)] & fr.cand[ww]);
                                }
                                uint32_t pk = (deg << 10) | ti;
                                if (pk < bpk) bpk = pk;
                            }
                        }
                        uint32_t gpk = cu_warp_min(bpk);
                        best_deg = gpk >> 10;
                        best_t = gpk & 1023u;
                        if (best_deg == 0u) { popped = true; break; }
                        if (best_deg == 1u) { goto do_unit_prop; }
                    }

                    // Cache sorted siblings + O(1) sibling (B) drop bounds when best_deg <= 12
                    // and dual slack is tight enough for sibling drop to fire.
                    uint32_t init_slack = (last_top_w_sum >= cur_total_w) ? (last_top_w_sum - cur_total_w) : 0u;
                    if (best_deg >= 2u && best_deg <= 12u && init_slack < (last_top0_g << 1)) {
                        uint32_t my_gn = 0u;
                        uint32_t rem_avail = last_avail & alive_w;
                        if (rem_avail != 0u) {
                            #pragma unroll
                            for (uint32_t w = 0u; w < NW; w++) {
                                if (((rem_avail >> w) & 1u) != 0u) {
                                    uint32_t gv = (uint32_t)my_g[w];
                                    if (gv > my_gn) my_gn = gv;
                                }
                            }
                        }
                        uint32_t g_next = cu_warp_max(my_gn);
                        uint32_t sib_cnt = 0u;
                        #pragma unroll
                        for (uint32_t w = 0u; w < NW; w++) {
                            uint32_t tc = sm_hankel[best_t + (w << 5)] & fr.cand[w];
                            bool is_cov = ((tc >> lane) & 1u) != 0u;
                            uint32_t cm = cu_ballot32(is_cov);
                            uint32_t cnt = cu_popc(cm);
                            if (cnt > 0u) {
                                if (is_cov) {
                                    uint32_t sl = sib_cnt + cu_popc(cm & ((1u << lane) - 1u));
                                    if (sl < 12u) {
                                        uint32_t gv = (uint32_t)my_g[w];
                                        uint32_t encoded_d;
                                        if (gv >= g_next) {
                                            uint32_t d_ex = gv - g_next;
                                            encoded_d = (d_ex > 0x7FFFu) ? 0x7FFFu : d_ex;
                                        } else {
                                            uint32_t d_in = g_next - gv;
                                            encoded_d = 0x8000u | ((d_in > 0x7FFFu) ? 0x7FFFu : d_in);
                                        }
                                        fr.sib_v[sl] = (uint8_t)((w << 5) + lane);
                                        fr.sib_drop[sl] = (uint16_t)encoded_d;
                                        sg.u.w_u16[sl] = (uint16_t)gv;
                                    }
                                }
                                sib_cnt += cnt;
                                __syncwarp();
                            }
                        }
                        if (lane == 0u && sib_cnt > 0u && sib_cnt <= 12u) {
                            for (uint32_t a = 1u; a < sib_cnt; a++) {
                                uint16_t kk = sg.u.w_u16[a];
                                uint8_t  kv = fr.sib_v[a];
                                uint16_t kd = fr.sib_drop[a];
                                int32_t b = (int32_t)a - 1;
                                while (b >= 0 && (sg.u.w_u16[b] < kk || (sg.u.w_u16[b] == kk && fr.sib_v[b] > kv))) {
                                    sg.u.w_u16[b + 1] = sg.u.w_u16[b];
                                    fr.sib_v[b + 1] = fr.sib_v[b];
                                    fr.sib_drop[b + 1] = fr.sib_drop[b];
                                    b--;
                                }
                                sg.u.w_u16[b + 1] = kk;
                                fr.sib_v[b + 1] = kv;
                                fr.sib_drop[b + 1] = kd;
                            }
                            fr.sib_len = (uint8_t)sib_cnt;
                            fr.sib_pos = 0u;
                            fr.sib_slack = (last_top_w_sum >= cur_total_w) ? (last_top_w_sum - cur_total_w) : 0u;
                        }
                        sib_cached = (sib_cnt > 0u && sib_cnt <= 12u);
                        __syncwarp();
                    }
                }

                if (lane == 0u) {
                    fr.branch_t = (uint8_t)best_t;
                    if (!sib_cached) {
                        fr.sib_len = 0u;
                        fr.sib_pos = 0u;
                        fr.sib_slack = 0xFFFFFFFFu;
                    }
                }
                __syncwarp();
                break;
            }

            if (popped) sp -= 1;
        }
    }

    __syncwarp();
}

// ============================================================================
// Kernel 2: Warp-cooperative Streaming |C| = n Census-Lift Kernel
// ============================================================================

struct __align__(8) SatClause {
    uint32_t pos;
    uint32_t neg;
};

struct SatFrame {
    uint32_t assigned;
    uint32_t val;
};

struct LiftModParams {
    uint32_t m2, two_m2, thresh2, hi_thresh2, recip2;
    uint32_t m3, two_m3, thresh3, hi_thresh3, recip3;
    uint32_t m4, two_m4, thresh4, hi_thresh4, recip4;
};

template<uint32_t NW>
struct HybridLiftScratch {
    static constexpr uint32_t MAX_CL_E2 =
        (NW <= 3u) ? HYBRID_MAX_CL_E2_NW3 :
        ((NW <= 4u) ? HYBRID_MAX_CL_E2_NW4 :
         ((NW <= 5u) ? HYBRID_MAX_CL_E2_NW5 : HYBRID_MAX_CL_E2_NW8));
    SatClause e1_cl[NW * 32u];
    SatClause e2_cl[MAX_CL_E2];
    SatFrame  stk1[HYBRID_MAX_SAT_STK];
    SatFrame  stk2[HYBRID_MAX_SAT_STK];
    uint16_t  raw_c[HYBRID_MAX_N];
    uint16_t  w1[HYBRID_MAX_N];
    uint16_t  w2[HYBRID_MAX_N];
    uint16_t  w3[HYBRID_MAX_N];
    uint8_t   c_log[HYBRID_MAX_N];
    uint32_t  n_cl1;
    uint32_t  n_cl2;
};

__device__ __forceinline__ bool cu_wshift_closes_warp(
    uint32_t n,
    uint32_t e,
    uint32_t my_v,
    const uint32_t * __restrict__ sm_wshift,
    uint32_t lane
) {
    if (e == 0u) return false;
    uint32_t k_odd = cu_popc(cu_ballot32(lane < n && ((my_v & 1u) != 0u)));
    uint32_t min_odd = (n >= 3u) ? 2u : 1u;
    if (k_odd < min_odd) return true;
    uint32_t max_a = (e < 10u) ? e : 10u;
    uint32_t my_tz = (my_v == 0u) ? 32u : cu_ctz(my_v);
    for (uint32_t a = 1u; a <= max_a; a++) {
        uint32_t my_bad = (lane < n && my_tz < a) ? sm_wshift[a * 11u + my_tz] : 0u;
        if (cu_warp_sum(my_bad) < (1u << a)) return true;
    }
    return false;
}

__device__ inline uint32_t cu_warp_sat_unit_prop(
    uint32_t n,
    const SatClause *cl,
    uint32_t n_cl,
    bool require_any_even,
    uint32_t even_if_one,
    uint32_t &cur_asgn,
    uint32_t &cur_val,
    uint32_t &best_var_out,
    bool &best_pref_one_out,
    uint32_t lane
) {
    uint32_t all_vars = (n == 32u) ? 0xFFFFFFFFu : ((1u << n) - 1u);
    uint32_t even_if_zero = all_vars & ~even_if_one;

    for (;;) {
        uint32_t unass = all_vars & ~cur_asgn;
        uint32_t cur_zero = cur_asgn & ~cur_val;
        bool conflict = false;
        uint32_t f_one = 0u;
        uint32_t f_zero = 0u;
        uint32_t best_pk = 0xFFFFFFFFu;

        for (uint32_t i = lane; i < n_cl; i += 32u) {
            uint2 clv = *reinterpret_cast<const uint2 *>(&cl[i]);
            uint32_t pos = clv.x;
            uint32_t neg = clv.y;
            if (((cur_val & pos) | (cur_zero & neg)) != 0u) continue;
            uint32_t rp = pos & unass;
            uint32_t rn = neg & unass;
            uint32_t rm = rp | rn;
            if (rm == 0u) { conflict = true; break; }
            if ((rm & (rm - 1u)) == 0u) {
                if (rp != 0u) f_one |= rm;
                else f_zero |= rm;
            } else {
                uint32_t len = cu_popc(rm);
                uint32_t vidx = cu_ctz(rm);
                uint32_t pref = ((rp >> vidx) & 1u);
                uint32_t pk = (len << 6) | (vidx << 1) | (pref ^ 1u);
                if (pk < best_pk) best_pk = pk;
            }
        }
        if (cu_warp_any(conflict)) return 0u;
        uint32_t all_f1 = cu_warp_or(f_one);
        uint32_t all_f0 = cu_warp_or(f_zero);
        if ((all_f1 & all_f0) != 0u) return 0u;
        uint32_t forced = all_f1 | all_f0;
        bool changed = (forced != 0u);
        if (changed) {
            cur_asgn |= forced;
            cur_val |= all_f1;
        }

        if (require_any_even) {
            uint32_t cz = cur_asgn & ~cur_val;
            uint32_t any_even = (cur_val & even_if_one) | (cz & even_if_zero);
            if (any_even == 0u) {
                uint32_t rm = all_vars & ~cur_asgn;
                if (rm == 0u) return 0u;
                if ((rm & (rm - 1u)) == 0u) {
                    cur_asgn |= rm;
                    if ((rm & even_if_one) != 0u) cur_val |= rm;
                    changed = true;
                }
            }
            if (n >= 3u) {
                uint32_t cz2 = cur_asgn & ~cur_val;
                uint32_t fixed_odd = (cur_val & even_if_zero) | (cz2 & even_if_one);
                uint32_t n_odd = cu_popc(fixed_odd);
                if (n_odd < 2u) {
                    uint32_t rm = all_vars & ~cur_asgn;
                    uint32_t n_rm = cu_popc(rm);
                    if (n_odd + n_rm < 2u) return 0u;
                    if (n_odd + n_rm == 2u && n_rm > 0u) {
                        cur_asgn |= rm;
                        cur_val |= rm & even_if_zero;
                        changed = true;
                    }
                }
            }
        }

        if (!changed) {
            if (cur_asgn == all_vars) return 1u;
            uint32_t g_pk = cu_warp_min(best_pk);
            if (g_pk == 0xFFFFFFFFu) {
                uint32_t rm = all_vars & ~cur_asgn;
                best_var_out = rm & (0u - rm);
                best_pref_one_out = false;
            } else {
                uint32_t vidx = (g_pk >> 1) & 31u;
                best_var_out = 1u << vidx;
                best_pref_one_out = ((g_pk & 1u) == 0u);
            }
            return 2u;
        }
    }
}

__device__ __forceinline__ uint32_t cu_fast_mod_u32(uint32_t prod, uint32_t mod, uint32_t recip) {
    uint32_t q = __umulhi(prod, recip);
    uint32_t r = prod - q * mod;
    if (r >= mod) r -= mod;
    return r;
}

__device__ inline bool cu_e4_quick_closes_warp(
    uint32_t n,
    const LiftModParams &mp,
    const uint16_t *w3,
    const uint32_t *sm_wshift,
    uint32_t lane
) {
    const uint32_t m4 = mp.m4;
    const uint32_t two_m4 = mp.two_m4;
    const uint32_t num_t = m4 >> 1;
    const uint32_t thresh = mp.thresh4;
    const uint32_t hi_thresh = mp.hi_thresh4;
    const uint32_t recip = mp.recip4;
    const uint32_t all_vars = (n == 32u) ? 0xFFFFFFFFu : ((1u << n) - 1u);

    uint32_t cur_asgn = 0u;
    uint32_t cur_val = 0u;
    for (uint32_t i = 0u; i < n; i++) {
        if ((w3[i] & 1u) != 0u) { cur_asgn = 1u << i; break; }
    }

    for (uint32_t pass = 0u; pass < 8u; pass++) {
        uint32_t unass = all_vars & ~cur_asgn;
        uint32_t cur_zero = cur_asgn & ~cur_val;
        uint32_t f_one = 0u;
        uint32_t f_zero = 0u;
        for (uint32_t base = 0u; base < num_t; base += 32u) {
            uint32_t ti = base + lane;
            bool valid_t = (ti < num_t);
            bool is_empty = false;
            if (valid_t) {
                uint32_t t_odd = (ti << 1) + 1u;
                uint32_t pos = 0u, neg = 0u;
                for (uint32_t i = 0u; i < n; i++) {
                    uint32_t r = cu_fast_mod_u32(t_odd * (uint32_t)w3[i], two_m4, recip);
                    uint32_t d = (r <= m4) ? r : (two_m4 - r);
                    if (d <= thresh) neg |= (1u << i);
                    else if (d >= hi_thresh) pos |= (1u << i);
                }
                if (((cur_val & pos) | (cur_zero & neg)) == 0u) {
                    uint32_t rp = pos & unass;
                    uint32_t rn = neg & unass;
                    uint32_t rm = rp | rn;
                    if (rm == 0u) {
                        is_empty = true;
                    } else if ((rm & (rm - 1u)) == 0u) {
                        if (rp != 0u) f_one |= rm;
                        else f_zero |= rm;
                    }
                }
            }
            if (cu_warp_any(is_empty)) return true;
        }
        uint32_t all_f1 = cu_warp_or(f_one);
        uint32_t all_f0 = cu_warp_or(f_zero);
        if ((all_f1 & all_f0) != 0u) return true;
        uint32_t forced = all_f1 | all_f0;
        if (forced == 0u) break;
        cur_asgn |= forced;
        cur_val |= all_f1;
        if (cur_asgn == all_vars) {
            uint32_t my_w4 = 0u;
            if (lane < n) {
                uint32_t wi = (uint32_t)w3[lane];
                my_w4 = (((cur_val >> lane) & 1u) != 0u) ? (m4 - wi) : wi;
            }
            return cu_wshift_closes_warp(n, 4u, my_w4, sm_wshift, lane);
        }
    }
    return false;
}

// Returns 0 = survived, 1 = closed at e = 3, 2 = closed at e = 4 (L = 16).
__device__ inline uint32_t cu_e3_quick_closes_warp(
    uint32_t n,
    const LiftModParams &mp,
    uint32_t max_e,
    const uint16_t *w2,
    uint16_t *w3_out,
    const uint32_t *sm_wshift,
    uint32_t lane
) {
    const uint32_t m3 = mp.m3;
    const uint32_t two_m3 = mp.two_m3;
    const uint32_t num_t = m3 >> 1;
    const uint32_t thresh = mp.thresh3;
    const uint32_t hi_thresh = mp.hi_thresh3;
    const uint32_t recip = mp.recip3;
    const uint32_t all_vars = (n == 32u) ? 0xFFFFFFFFu : ((1u << n) - 1u);

    uint32_t cur_asgn = 0u;
    uint32_t cur_val = 0u;
    for (uint32_t i = 0u; i < n; i++) {
        if ((w2[i] & 1u) != 0u) { cur_asgn = 1u << i; break; }
    }

    for (uint32_t pass = 0u; pass < 8u; pass++) {
        uint32_t unass = all_vars & ~cur_asgn;
        uint32_t cur_zero = cur_asgn & ~cur_val;
        uint32_t f_one = 0u;
        uint32_t f_zero = 0u;
        for (uint32_t base = 0u; base < num_t; base += 32u) {
            uint32_t ti = base + lane;
            bool valid_t = (ti < num_t);
            bool is_empty = false;
            if (valid_t) {
                uint32_t t_odd = (ti << 1) + 1u;
                uint32_t pos = 0u, neg = 0u;
                for (uint32_t i = 0u; i < n; i++) {
                    uint32_t r = cu_fast_mod_u32(t_odd * (uint32_t)w2[i], two_m3, recip);
                    uint32_t d = (r <= m3) ? r : (two_m3 - r);
                    if (d <= thresh) neg |= (1u << i);
                    else if (d >= hi_thresh) pos |= (1u << i);
                }
                if (((cur_val & pos) | (cur_zero & neg)) == 0u) {
                    uint32_t rp = pos & unass;
                    uint32_t rn = neg & unass;
                    uint32_t rm = rp | rn;
                    if (rm == 0u) {
                        is_empty = true;
                    } else if ((rm & (rm - 1u)) == 0u) {
                        if (rp != 0u) f_one |= rm;
                        else f_zero |= rm;
                    }
                }
            }
            if (cu_warp_any(is_empty)) return 1u;
        }
        uint32_t all_f1 = cu_warp_or(f_one);
        uint32_t all_f0 = cu_warp_or(f_zero);
        if ((all_f1 & all_f0) != 0u) return 1u;
        uint32_t forced = all_f1 | all_f0;
        if (forced == 0u) break;
        cur_asgn |= forced;
        cur_val |= all_f1;
        if (cur_asgn == all_vars) {
            uint32_t my_w3 = 0u;
            if (lane < n) {
                uint32_t wi = (uint32_t)w2[lane];
                my_w3 = (((cur_val >> lane) & 1u) != 0u) ? (m3 - wi) : wi;
            }
            if (cu_wshift_closes_warp(n, 3u, my_w3, sm_wshift, lane)) return 1u;
            if (max_e >= 4u) {
                if (lane < n) w3_out[lane] = (uint16_t)my_w3;
                __syncwarp();
                if (cu_e4_quick_closes_warp(n, mp, w3_out, sm_wshift, lane)) {
                    return 2u;
                }
            }
            return 0u;
        }
    }
    return 0u;
}

template<uint32_t NW>
__device__ inline uint32_t cu_lift_e2_warp(
    uint32_t n,
    uint32_t p,
    const LiftModParams &mp,
    uint32_t max_e,
    const uint32_t *sm_wshift,
    HybridLiftScratch<NW> &sg,
    uint32_t *ctrl,
    uint32_t lane
) {
    const uint32_t m2 = mp.m2;
    const uint32_t two_m2 = mp.two_m2;
    const uint32_t num_t = p;
    const uint32_t thresh = mp.thresh2;
    const uint32_t hi_thresh = mp.hi_thresh2;
    const uint32_t recip = mp.recip2;

    uint32_t cur_asgn = 0u;
    uint32_t cur_val = 0u;
    for (uint32_t i = 0u; i < n; i++) {
        if ((sg.w1[i] & 1u) != 0u) { cur_asgn = 1u << i; break; }
    }

    if (lane == 0u) sg.n_cl2 = 0u;
    __syncwarp();

    bool cl_overflow = false;
    for (uint32_t base = 0u; base < num_t; base += 32u) {
        uint32_t ti = base + lane;
        bool valid_t = (ti < num_t);
        uint32_t pos = 0u, neg = 0u;
        bool is_empty = false;
        bool emit_cl = false;
        uint32_t f_one = 0u, f_zero = 0u;
        uint32_t cur_zero = cur_asgn & ~cur_val;
        if (valid_t) {
            uint32_t t_odd = (ti << 1) + 1u;
            for (uint32_t i = 0u; i < n; i++) {
                uint32_t r = cu_fast_mod_u32(t_odd * (uint32_t)sg.w1[i], two_m2, recip);
                uint32_t d = (r <= m2) ? r : (two_m2 - r);
                if (d <= thresh) neg |= (1u << i);
                else if (d >= hi_thresh) pos |= (1u << i);
            }
            uint32_t any = pos | neg;
            if (any == 0u) {
                is_empty = true;
            } else if (((cur_val & pos) | (cur_zero & neg)) == 0u) {
                uint32_t unass = ~cur_asgn;
                uint32_t rp = pos & unass;
                uint32_t rn = neg & unass;
                uint32_t rm = rp | rn;
                if (rm == 0u) {
                    is_empty = true;
                } else if ((rm & (rm - 1u)) == 0u) {
                    if (rp != 0u) f_one = rm;
                    else f_zero = rm;
                } else {
                    emit_cl = true;
                }
            }
        }
        if (cu_warp_any(is_empty)) return 0u;

        if (cu_warp_any((f_one | f_zero) != 0u)) {
            uint32_t af1 = cu_warp_or(f_one);
            uint32_t af0 = cu_warp_or(f_zero);
            if ((af1 & af0) != 0u) return 0u;
            cur_asgn |= af1 | af0;
            cur_val |= af1;
        }

        uint32_t emask = cu_ballot32(emit_cl);
        uint32_t ecnt = cu_popc(emask);
        if (ecnt > 0u) {
            uint32_t cur_n = sg.n_cl2;
            constexpr uint32_t MAX_CL_E2 = HybridLiftScratch<NW>::MAX_CL_E2;
            if (cur_n + ecnt > MAX_CL_E2) {
                cl_overflow = true;
                break;
            }
            if (emit_cl) {
                uint32_t off = cur_n + cu_popc(emask & ((1u << lane) - 1u));
                sg.e2_cl[off].pos = pos;
                sg.e2_cl[off].neg = neg;
            }
            __syncwarp();
            if (lane == 0u) sg.n_cl2 = cur_n + ecnt;
            __syncwarp();
        }
    }
    if (cl_overflow) return 1u;

    uint32_t n_cl2 = sg.n_cl2;
    int32_t top = 0;
    uint32_t ca = cur_asgn;
    uint32_t cv = cur_val;

    for (;;) {
        uint32_t bvar = 0u;
        bool bpref = false;
        uint32_t res = cu_warp_sat_unit_prop(n, sg.e2_cl, n_cl2, false, 0u, ca, cv, bvar, bpref, lane);
        if (res == 2u) {
            if (top + 1 >= (int32_t)HYBRID_MAX_SAT_STK) return 1u;
            uint32_t v1 = bpref ? (cv | bvar) : cv;
            uint32_t v2 = bpref ? cv : (cv | bvar);
            if (lane == 0u) {
                sg.stk2[top].assigned = ca | bvar;
                sg.stk2[top].val = v2;
            }
            top += 1;
            ca |= bvar;
            cv = v1;
            continue;
        }
        if (res == 1u) {
            uint32_t my_w2 = 0u;
            if (lane < n) {
                uint32_t wi = (uint32_t)sg.w1[lane];
                my_w2 = (((cv >> lane) & 1u) != 0u) ? (m2 - wi) : wi;
            }
            if (!cu_wshift_closes_warp(n, 2u, my_w2, sm_wshift, lane)) {
                if (max_e == 2u) return 1u;
                if (lane < n) sg.w2[lane] = (uint16_t)my_w2;
                __syncwarp();
                uint32_t e3r = cu_e3_quick_closes_warp(n, mp, max_e, sg.w2, sg.w3, sm_wshift, lane);
                if (e3r == 0u) return 1u;
                if (lane == 0u) {
                    uint32_t cslot = (e3r == 2u) ? CTRL_LIFT_E4_KILLED : CTRL_LIFT_E3_KILLED;
                    atomicAdd(&ctrl[cslot], 1u);
                }
            }
        }
        if (top == 0) break;
        top -= 1;
        __syncwarp();
        ca = sg.stk2[top].assigned;
        cv = sg.stk2[top].val;
    }
    return 0u;
}

template<uint32_t NW>
__device__ inline void cu_hybrid_census_lift_impl(
    const HybridGpuParams P,
    const uint16_t *exp_tbl,
    const uint32_t *e1_cov0_log,
    const uint32_t *e1_cov1_log,
    const uint32_t *sm_wshift,
    const HybridCensusItem *census_buf,
    uint32_t *ctrl,
    HybridLeaf *fallback_buf,
    HybridLiftScratch<NW> &sg,
    uint32_t lane
) {
    uint32_t trunc = 0u;
    uint32_t num_census = 0u;
    if (lane == 0u) {
        trunc = cu_global_load_relaxed(&ctrl[CTRL_TRUNCATED]);
        num_census = cu_global_load_relaxed(&ctrl[CTRL_CENSUS_CNT]);
    }
    if (cu_bcast0(trunc) != 0u) return;
    num_census = cu_bcast0(num_census);
    if (num_census == 0u) return;

    const uint32_t n = P.n;
    const uint32_t p = P.p;

    // Precompute Barrett reciprocals and thresholds once per warp (zero 64-bit div in loop).
    LiftModParams mp;
    mp.m2 = p << 1; mp.two_m2 = p << 2;
    mp.thresh2 = (mp.two_m2 - 1u) / (n + 1u);
    mp.hi_thresh2 = mp.m2 - mp.thresh2;
    mp.recip2 = (uint32_t)((1ULL << 32) / (uint64_t)mp.two_m2);

    mp.m3 = p << 2; mp.two_m3 = p << 3;
    mp.thresh3 = (mp.two_m3 - 1u) / (n + 1u);
    mp.hi_thresh3 = mp.m3 - mp.thresh3;
    mp.recip3 = (uint32_t)((1ULL << 32) / (uint64_t)mp.two_m3);

    mp.m4 = p << 3; mp.two_m4 = p << 4;
    mp.thresh4 = (mp.two_m4 - 1u) / (n + 1u);
    mp.hi_thresh4 = mp.m4 - mp.thresh4;
    mp.recip4 = (uint32_t)((1ULL << 32) / (uint64_t)mp.two_m4);

    for (;;) {
        uint32_t idx = 0u;
        if (lane == 0u) idx = atomicAdd(&ctrl[CTRL_LIFT_NEXT], 1u);
        idx = cu_bcast0(idx);
        if (idx >= num_census) break;

        uint32_t my_raw = 0u;
        if (lane < n) {
            uint8_t cl = census_buf[idx].c_log[lane];
            sg.c_log[lane] = cl;
            my_raw = (uint32_t)exp_tbl[cl];
            sg.raw_c[lane] = (uint16_t)my_raw;
        }
        uint32_t even_if_one = cu_ballot32(lane < n && ((my_raw & 1u) != 0u));

        if (lane == 0u) sg.n_cl1 = 0u;
        __syncwarp();

        uint32_t cur_asgn = 0u, cur_val = 0u;
        bool e1_dead = false;
        for (uint32_t w = 0u; w < NW; w++) {
            uint32_t ti = (w << 5) + lane;
            bool need_t = (ti < P.m);
            uint32_t pos = 0u, neg = 0u;
            bool is_empty = false;
            bool emit_cl = false;
            uint32_t f_one = 0u, f_zero = 0u;
            uint32_t cur_zero = cur_asgn & ~cur_val;
            if (need_t) {
                for (uint32_t i = 0u; i < n; i++) {
                    uint32_t base = (uint32_t)sg.c_log[i] * P.nw;
                    if (((e1_cov0_log[base + w] >> lane) & 1u) != 0u) neg |= (1u << i);
                    if (((e1_cov1_log[base + w] >> lane) & 1u) != 0u) pos |= (1u << i);
                }
                uint32_t any = pos | neg;
                if (any == 0u) {
                    is_empty = true;
                } else if (((cur_val & pos) | (cur_zero & neg)) == 0u) {
                    uint32_t unass = ~cur_asgn;
                    uint32_t rp = pos & unass;
                    uint32_t rn = neg & unass;
                    uint32_t rm = rp | rn;
                    if (rm == 0u) {
                        is_empty = true;
                    } else if ((rm & (rm - 1u)) == 0u) {
                        if (rp != 0u) f_one = rm;
                        else f_zero = rm;
                    } else {
                        emit_cl = true;
                    }
                }
            }
            if (cu_warp_any(is_empty)) { e1_dead = true; break; }
            if (cu_warp_any((f_one | f_zero) != 0u)) {
                uint32_t af1 = cu_warp_or(f_one);
                uint32_t af0 = cu_warp_or(f_zero);
                if ((af1 & af0) != 0u) { e1_dead = true; break; }
                cur_asgn |= af1 | af0;
                cur_val |= af1;
            }
            uint32_t emask = cu_ballot32(emit_cl);
            uint32_t ecnt = cu_popc(emask);
            if (ecnt > 0u) {
                uint32_t cur_n = sg.n_cl1;
                if (emit_cl) {
                    uint32_t off = cur_n + cu_popc(emask & ((1u << lane) - 1u));
                    sg.e1_cl[off].pos = pos;
                    sg.e1_cl[off].neg = neg;
                }
                __syncwarp();
                if (lane == 0u) sg.n_cl1 = cur_n + ecnt;
                __syncwarp();
            }
        }
        if (e1_dead) {
            if (lane == 0u) {
                atomicAdd(&ctrl[CTRL_LIFT_CLOSED], 1u);
                atomicAdd(&ctrl[CTRL_LIFT_E1_KILLED], 1u);
            }
            continue;
        }

        uint32_t n_cl1 = sg.n_cl1;
        int32_t top = 0;
        uint32_t ca = cur_asgn;
        uint32_t cv = cur_val;

        bool need_fallback = false;
        bool touched_e2 = false;
        for (;;) {
            uint32_t bvar = 0u;
            bool bpref = false;
            uint32_t res = cu_warp_sat_unit_prop(n, sg.e1_cl, n_cl1, true, even_if_one, ca, cv, bvar, bpref, lane);
            if (res == 2u) {
                if (top + 1 >= (int32_t)HYBRID_MAX_SAT_STK) { need_fallback = true; break; }
                uint32_t v1 = bpref ? (cv | bvar) : cv;
                uint32_t v2 = bpref ? cv : (cv | bvar);
                if (lane == 0u) {
                    sg.stk1[top].assigned = ca | bvar;
                    sg.stk1[top].val = v2;
                }
                top += 1;
                ca |= bvar;
                cv = v1;
                continue;
            }
            if (res == 1u) {
                uint32_t my_w1 = 0u;
                if (lane < n) {
                    my_w1 = (((cv >> lane) & 1u) != 0u) ? (p - my_raw) : my_raw;
                }
                if (!cu_wshift_closes_warp(n, 1u, my_w1, sm_wshift, lane)) {
                    if (P.max_e == 1u) { need_fallback = true; break; }
                    if (lane < n) sg.w1[lane] = (uint16_t)my_w1;
                    __syncwarp();
                    touched_e2 = true;
                    if (cu_lift_e2_warp<NW>(n, p, mp, P.max_e, sm_wshift, sg, ctrl, lane) != 0u) {
                        need_fallback = true;
                        break;
                    }
                }
            }
            if (top == 0) break;
            top -= 1;
            __syncwarp();
            ca = sg.stk1[top].assigned;
            cv = sg.stk1[top].val;
        }

        if (lane == 0u) {
            if (need_fallback) {
                uint32_t fidx = atomicAdd(&ctrl[CTRL_FALLBACK_CNT], 1u);
                if (fidx < P.max_fallback) {
                    HybridLeaf lf;
                    for (uint32_t i = 0u; i < n; i++) lf.vals[i] = sg.raw_c[i];
                    cu_insertion_sort_u16(lf.vals, n);
                    for (uint32_t i = n; i < HYBRID_MAX_N; i++) lf.vals[i] = 0u;
                    lf.len = (uint16_t)n;
                    lf.flags = 0u;
                    fallback_buf[fidx] = lf;
                } else {
                    atomicExch(&ctrl[CTRL_TRUNCATED], 1u);
                }
            } else {
                atomicAdd(&ctrl[CTRL_LIFT_CLOSED], 1u);
                if (touched_e2) atomicAdd(&ctrl[CTRL_LIFT_E2_KILLED], 1u);
                else atomicAdd(&ctrl[CTRL_LIFT_E1_KILLED], 1u);
            }
        }
        __syncwarp();
    }
}

// ============================================================================
// CUDA Global Kernel Entry Points
// ============================================================================

static constexpr uint32_t CU_DFS_WARPS_NW3  = 4u;
static constexpr uint32_t CU_DFS_WARPS_NW4  = 4u;
static constexpr uint32_t CU_DFS_WARPS_NW5  = 10u;
static constexpr uint32_t CU_DFS_WARPS_NW6  = 9u;
static constexpr uint32_t CU_DFS_WARPS_NW7  = 8u;
static constexpr uint32_t CU_DFS_WARPS_NW8  = 7u;
static constexpr uint32_t CU_LIFT_WARPS_NW3 = 4u;
static constexpr uint32_t CU_LIFT_WARPS_NW4 = 4u;
static constexpr uint32_t CU_LIFT_WARPS_NW5 = 4u;
static constexpr uint32_t CU_LIFT_WARPS_NW6 = 4u;
static constexpr uint32_t CU_LIFT_WARPS_NW7 = 4u;
static constexpr uint32_t CU_LIFT_WARPS_NW8 = 4u;

__device__ __forceinline__ void cu_init_block_env(
    HybridBlockEnv &sm_env,
    const HybridGpuParams &P,
    const uint32_t *sm_hankel,
    const uint16_t *sm_exp,
    const uint16_t *r_less_log,
    const uint16_t *root_rank_log,
    const uint8_t  *rank1_log,
    const uint16_t *s_less_log,
    const uint8_t  *rank2_log,
    const uint16_t *t_less_log,
    uint32_t *ctrl,
    HybridCensusItem *census_buf,
    HybridLeaf *tree_buf,
    HybridLeaf *fallback_buf,
    HybridWorkItem *ov_buf,
    HybridSmStats *sm_st,
    uint32_t *sm_size_hist
) {
    sm_env.P = P;
    sm_env.sm_hankel = sm_hankel;
    sm_env.sm_exp = sm_exp;
    sm_env.r_less_log = r_less_log;
    sm_env.root_rank_log = root_rank_log;
    sm_env.rank1_log = rank1_log;
    sm_env.s_less_log = s_less_log;
    sm_env.rank2_log = rank2_log;
    sm_env.t_less_log = t_less_log;
    sm_env.ctrl = ctrl;
    sm_env.census_buf = census_buf;
    sm_env.tree_buf = tree_buf;
    sm_env.fallback_buf = fallback_buf;
    sm_env.ov_buf = ov_buf;
    sm_env.sm_st = sm_st;
    sm_env.sm_size_hist = sm_size_hist;
    sm_st->cover_nodes = 0u;
    sm_st->l1_hash_lo = 0ULL;
    sm_st->l1_hash_hi = 0ULL;
    sm_st->l1_covers = 0u;
    sm_st->census_covers = 0u;
    sm_st->tree_covers = 0u;
    sm_st->n_leaves = 0u;
}

__device__ __forceinline__ void cu_flush_block_stats(
    const HybridGpuParams &P,
    const HybridSmStats &sm_st,
    const uint32_t *sm_size_hist,
    HybridSgStats *sg_stats,
    uint32_t blk_first_sg
) {
    HybridSgStats &st = sg_stats[blk_first_sg];
    st.cover_nodes = (uint64_t)sm_st.cover_nodes;
    st.l1_covers = (uint64_t)sm_st.l1_covers;
    st.census_covers = (uint64_t)sm_st.census_covers;
    st.census_e1_fast_killed = 0ULL;
    st.tree_covers = (uint64_t)sm_st.tree_covers;
    st.l1_hash_lo = sm_st.l1_hash_lo;
    st.l1_hash_hi = sm_st.l1_hash_hi;
    for (uint32_t i = 0u; i < 25u; i++) st.size_hist[i] = (uint64_t)sm_size_hist[i];
    st.size_hist[P.n] += (uint64_t)sm_st.n_leaves;
}

__global__ __launch_bounds__(CU_DFS_WARPS_NW3 * 32, 8) void hybrid_cov2_dfs_nw3(
    HybridGpuParams P,
    const uint32_t * __restrict__ hankel_win,
    const uint16_t * __restrict__ exp_tbl,
    const uint16_t * __restrict__ r_less_log,
    const uint16_t * __restrict__ root_rank_log,
    const uint8_t  * __restrict__ rank1_log,
    const uint16_t * __restrict__ s_less_log,
    const uint8_t  * __restrict__ rank2_log,
    const uint16_t * __restrict__ t_less_log,
    const uint16_t * __restrict__ inv_deg_u16,
    const HybridWorkItem * __restrict__ items,
    uint32_t * __restrict__ ctrl,
    HybridCensusItem * __restrict__ census_buf,
    HybridLeaf * __restrict__ tree_buf,
    HybridLeaf * __restrict__ fallback_buf,
    HybridWorkItem * __restrict__ ov_buf,
    HybridSgStats * __restrict__ sg_stats
) {
    __shared__ uint32_t sm_hankel[192];
    __shared__ uint16_t sm_exp[96];
    __shared__ HybridBlockEnv sm_env;
    __shared__ HybridSmStats sm_st;
    __shared__ uint32_t sm_size_hist[25];
    __shared__ HybridDfsScratch<3u> scratch[CU_DFS_WARPS_NW3];

    uint32_t tid = threadIdx.x;
    uint32_t win_len = P.m + 96u;
    for (uint32_t i = tid; i < win_len; i += CU_DFS_WARPS_NW3 * 32u) sm_hankel[i] = hankel_win[i];
    for (uint32_t i = tid; i < P.m; i += CU_DFS_WARPS_NW3 * 32u) sm_exp[i] = exp_tbl[i];
    if (tid < 25u) sm_size_hist[tid] = 0u;
    if (tid == 0u) {
        cu_init_block_env(sm_env, P, sm_hankel, sm_exp, r_less_log, root_rank_log,
                          rank1_log, s_less_log, rank2_log, t_less_log,
                          ctrl, census_buf, tree_buf, fallback_buf, ov_buf,
                          &sm_st, sm_size_hist);
    }
    __syncthreads();

    uint32_t warp_in_blk = tid >> 5;
    uint32_t lane = tid & 31u;
    if (warp_in_blk < CU_DFS_WARPS_NW3) {
        cu_hybrid_cov2_dfs_impl<3u>(
            P, &sm_env, sm_hankel, r_less_log, rank1_log, s_less_log,
            rank2_log, t_less_log, inv_deg_u16, items, ctrl, ov_buf, sg_stats,
            scratch[warp_in_blk], blockIdx.x * CU_DFS_WARPS_NW3 + warp_in_blk, lane);
    }
    __syncthreads();
    if (tid == 0u) cu_flush_block_stats(P, sm_st, sm_size_hist, sg_stats, blockIdx.x * CU_DFS_WARPS_NW3);
}

__global__ __launch_bounds__(CU_DFS_WARPS_NW4 * 32, 8) void hybrid_cov2_dfs_nw4(
    HybridGpuParams P,
    const uint32_t * __restrict__ hankel_win,
    const uint16_t * __restrict__ exp_tbl,
    const uint16_t * __restrict__ r_less_log,
    const uint16_t * __restrict__ root_rank_log,
    const uint8_t  * __restrict__ rank1_log,
    const uint16_t * __restrict__ s_less_log,
    const uint8_t  * __restrict__ rank2_log,
    const uint16_t * __restrict__ t_less_log,
    const uint16_t * __restrict__ inv_deg_u16,
    const HybridWorkItem * __restrict__ items,
    uint32_t * __restrict__ ctrl,
    HybridCensusItem * __restrict__ census_buf,
    HybridLeaf * __restrict__ tree_buf,
    HybridLeaf * __restrict__ fallback_buf,
    HybridWorkItem * __restrict__ ov_buf,
    HybridSgStats * __restrict__ sg_stats
) {
    __shared__ uint32_t sm_hankel[256];
    __shared__ uint16_t sm_exp[128];
    __shared__ HybridBlockEnv sm_env;
    __shared__ HybridSmStats sm_st;
    __shared__ uint32_t sm_size_hist[25];
    __shared__ HybridDfsScratch<4u> scratch[CU_DFS_WARPS_NW4];

    uint32_t tid = threadIdx.x;
    uint32_t win_len = P.m + 128u;
    for (uint32_t i = tid; i < win_len; i += CU_DFS_WARPS_NW4 * 32u) sm_hankel[i] = hankel_win[i];
    for (uint32_t i = tid; i < P.m; i += CU_DFS_WARPS_NW4 * 32u) sm_exp[i] = exp_tbl[i];
    if (tid < 25u) sm_size_hist[tid] = 0u;
    if (tid == 0u) {
        cu_init_block_env(sm_env, P, sm_hankel, sm_exp, r_less_log, root_rank_log,
                          rank1_log, s_less_log, rank2_log, t_less_log,
                          ctrl, census_buf, tree_buf, fallback_buf, ov_buf,
                          &sm_st, sm_size_hist);
    }
    __syncthreads();

    uint32_t warp_in_blk = tid >> 5;
    uint32_t lane = tid & 31u;
    if (warp_in_blk < CU_DFS_WARPS_NW4) {
        cu_hybrid_cov2_dfs_impl<4u>(
            P, &sm_env, sm_hankel, r_less_log, rank1_log, s_less_log,
            rank2_log, t_less_log, inv_deg_u16, items, ctrl, ov_buf, sg_stats,
            scratch[warp_in_blk], blockIdx.x * CU_DFS_WARPS_NW4 + warp_in_blk, lane);
    }
    __syncthreads();
    if (tid == 0u) cu_flush_block_stats(P, sm_st, sm_size_hist, sg_stats, blockIdx.x * CU_DFS_WARPS_NW4);
}

__global__ __launch_bounds__(CU_DFS_WARPS_NW5 * 32, 3) void hybrid_cov2_dfs_nw5(
    HybridGpuParams P,
    const uint32_t * __restrict__ hankel_win,
    const uint16_t * __restrict__ exp_tbl,
    const uint16_t * __restrict__ r_less_log,
    const uint16_t * __restrict__ root_rank_log,
    const uint8_t  * __restrict__ rank1_log,
    const uint16_t * __restrict__ s_less_log,
    const uint8_t  * __restrict__ rank2_log,
    const uint16_t * __restrict__ t_less_log,
    const uint16_t * __restrict__ inv_deg_u16,
    const HybridWorkItem * __restrict__ items,
    uint32_t * __restrict__ ctrl,
    HybridCensusItem * __restrict__ census_buf,
    HybridLeaf * __restrict__ tree_buf,
    HybridLeaf * __restrict__ fallback_buf,
    HybridWorkItem * __restrict__ ov_buf,
    HybridSgStats * __restrict__ sg_stats
) {
    __shared__ uint32_t sm_hankel[320];
    __shared__ uint16_t sm_exp[160];
    __shared__ HybridBlockEnv sm_env;
    __shared__ HybridSmStats sm_st;
    __shared__ uint32_t sm_size_hist[25];
    __shared__ HybridDfsScratch<5u> scratch[CU_DFS_WARPS_NW5];

    uint32_t tid = threadIdx.x;
    uint32_t win_len = P.m + 160u;
    for (uint32_t i = tid; i < win_len; i += CU_DFS_WARPS_NW5 * 32u) sm_hankel[i] = hankel_win[i];
    for (uint32_t i = tid; i < P.m; i += CU_DFS_WARPS_NW5 * 32u) sm_exp[i] = exp_tbl[i];
    if (tid < 25u) sm_size_hist[tid] = 0u;
    if (tid == 0u) {
        cu_init_block_env(sm_env, P, sm_hankel, sm_exp, r_less_log, root_rank_log,
                          rank1_log, s_less_log, rank2_log, t_less_log,
                          ctrl, census_buf, tree_buf, fallback_buf, ov_buf,
                          &sm_st, sm_size_hist);
    }
    __syncthreads();

    uint32_t warp_in_blk = tid >> 5;
    uint32_t lane = tid & 31u;
    if (warp_in_blk < CU_DFS_WARPS_NW5) {
        cu_hybrid_cov2_dfs_impl<5u>(
            P, &sm_env, sm_hankel, r_less_log, rank1_log, s_less_log,
            rank2_log, t_less_log, inv_deg_u16, items, ctrl, ov_buf, sg_stats,
            scratch[warp_in_blk], blockIdx.x * CU_DFS_WARPS_NW5 + warp_in_blk, lane);
    }
    __syncthreads();
    if (tid == 0u) cu_flush_block_stats(P, sm_st, sm_size_hist, sg_stats, blockIdx.x * CU_DFS_WARPS_NW5);
}

__global__ __launch_bounds__(CU_DFS_WARPS_NW6 * 32, 3) void hybrid_cov2_dfs_nw6(
    HybridGpuParams P,
    const uint32_t * __restrict__ hankel_win,
    const uint16_t * __restrict__ exp_tbl,
    const uint16_t * __restrict__ r_less_log,
    const uint16_t * __restrict__ root_rank_log,
    const uint8_t  * __restrict__ rank1_log,
    const uint16_t * __restrict__ s_less_log,
    const uint8_t  * __restrict__ rank2_log,
    const uint16_t * __restrict__ t_less_log,
    const uint16_t * __restrict__ inv_deg_u16,
    const HybridWorkItem * __restrict__ items,
    uint32_t * __restrict__ ctrl,
    HybridCensusItem * __restrict__ census_buf,
    HybridLeaf * __restrict__ tree_buf,
    HybridLeaf * __restrict__ fallback_buf,
    HybridWorkItem * __restrict__ ov_buf,
    HybridSgStats * __restrict__ sg_stats
) {
    __shared__ uint32_t sm_hankel[384];
    __shared__ uint16_t sm_exp[192];
    __shared__ HybridBlockEnv sm_env;
    __shared__ HybridSmStats sm_st;
    __shared__ uint32_t sm_size_hist[25];
    __shared__ HybridDfsScratch<6u> scratch[CU_DFS_WARPS_NW6];

    uint32_t tid = threadIdx.x;
    uint32_t win_len = P.m + 192u;
    for (uint32_t i = tid; i < win_len; i += CU_DFS_WARPS_NW6 * 32u) sm_hankel[i] = hankel_win[i];
    for (uint32_t i = tid; i < P.m; i += CU_DFS_WARPS_NW6 * 32u) sm_exp[i] = exp_tbl[i];
    if (tid < 25u) sm_size_hist[tid] = 0u;
    if (tid == 0u) {
        cu_init_block_env(sm_env, P, sm_hankel, sm_exp, r_less_log, root_rank_log,
                          rank1_log, s_less_log, rank2_log, t_less_log,
                          ctrl, census_buf, tree_buf, fallback_buf, ov_buf,
                          &sm_st, sm_size_hist);
    }
    __syncthreads();

    uint32_t warp_in_blk = tid >> 5;
    uint32_t lane = tid & 31u;
    if (warp_in_blk < CU_DFS_WARPS_NW6) {
        cu_hybrid_cov2_dfs_impl<6u>(
            P, &sm_env, sm_hankel, r_less_log, rank1_log, s_less_log,
            rank2_log, t_less_log, inv_deg_u16, items, ctrl, ov_buf, sg_stats,
            scratch[warp_in_blk], blockIdx.x * CU_DFS_WARPS_NW6 + warp_in_blk, lane);
    }
    __syncthreads();
    if (tid == 0u) cu_flush_block_stats(P, sm_st, sm_size_hist, sg_stats, blockIdx.x * CU_DFS_WARPS_NW6);
}

__global__ __launch_bounds__(CU_DFS_WARPS_NW7 * 32, 3) void hybrid_cov2_dfs_nw7(
    HybridGpuParams P,
    const uint32_t * __restrict__ hankel_win,
    const uint16_t * __restrict__ exp_tbl,
    const uint16_t * __restrict__ r_less_log,
    const uint16_t * __restrict__ root_rank_log,
    const uint8_t  * __restrict__ rank1_log,
    const uint16_t * __restrict__ s_less_log,
    const uint8_t  * __restrict__ rank2_log,
    const uint16_t * __restrict__ t_less_log,
    const uint16_t * __restrict__ inv_deg_u16,
    const HybridWorkItem * __restrict__ items,
    uint32_t * __restrict__ ctrl,
    HybridCensusItem * __restrict__ census_buf,
    HybridLeaf * __restrict__ tree_buf,
    HybridLeaf * __restrict__ fallback_buf,
    HybridWorkItem * __restrict__ ov_buf,
    HybridSgStats * __restrict__ sg_stats
) {
    __shared__ uint32_t sm_hankel[448];
    __shared__ uint16_t sm_exp[224];
    __shared__ HybridBlockEnv sm_env;
    __shared__ HybridSmStats sm_st;
    __shared__ uint32_t sm_size_hist[25];
    __shared__ HybridDfsScratch<7u> scratch[CU_DFS_WARPS_NW7];

    uint32_t tid = threadIdx.x;
    uint32_t win_len = P.m + 224u;
    for (uint32_t i = tid; i < win_len; i += CU_DFS_WARPS_NW7 * 32u) sm_hankel[i] = hankel_win[i];
    for (uint32_t i = tid; i < P.m; i += CU_DFS_WARPS_NW7 * 32u) sm_exp[i] = exp_tbl[i];
    if (tid < 25u) sm_size_hist[tid] = 0u;
    if (tid == 0u) {
        cu_init_block_env(sm_env, P, sm_hankel, sm_exp, r_less_log, root_rank_log,
                          rank1_log, s_less_log, rank2_log, t_less_log,
                          ctrl, census_buf, tree_buf, fallback_buf, ov_buf,
                          &sm_st, sm_size_hist);
    }
    __syncthreads();

    uint32_t warp_in_blk = tid >> 5;
    uint32_t lane = tid & 31u;
    if (warp_in_blk < CU_DFS_WARPS_NW7) {
        cu_hybrid_cov2_dfs_impl<7u>(
            P, &sm_env, sm_hankel, r_less_log, rank1_log, s_less_log,
            rank2_log, t_less_log, inv_deg_u16, items, ctrl, ov_buf, sg_stats,
            scratch[warp_in_blk], blockIdx.x * CU_DFS_WARPS_NW7 + warp_in_blk, lane);
    }
    __syncthreads();
    if (tid == 0u) cu_flush_block_stats(P, sm_st, sm_size_hist, sg_stats, blockIdx.x * CU_DFS_WARPS_NW7);
}

__global__ __launch_bounds__(CU_DFS_WARPS_NW8 * 32, 3) void hybrid_cov2_dfs_nw8(
    HybridGpuParams P,
    const uint32_t * __restrict__ hankel_win,
    const uint16_t * __restrict__ exp_tbl,
    const uint16_t * __restrict__ r_less_log,
    const uint16_t * __restrict__ root_rank_log,
    const uint8_t  * __restrict__ rank1_log,
    const uint16_t * __restrict__ s_less_log,
    const uint8_t  * __restrict__ rank2_log,
    const uint16_t * __restrict__ t_less_log,
    const uint16_t * __restrict__ inv_deg_u16,
    const HybridWorkItem * __restrict__ items,
    uint32_t * __restrict__ ctrl,
    HybridCensusItem * __restrict__ census_buf,
    HybridLeaf * __restrict__ tree_buf,
    HybridLeaf * __restrict__ fallback_buf,
    HybridWorkItem * __restrict__ ov_buf,
    HybridSgStats * __restrict__ sg_stats
) {
    __shared__ uint32_t sm_hankel[512];
    __shared__ uint16_t sm_exp[256];
    __shared__ HybridBlockEnv sm_env;
    __shared__ HybridSmStats sm_st;
    __shared__ uint32_t sm_size_hist[25];
    __shared__ HybridDfsScratch<8u> scratch[CU_DFS_WARPS_NW8];

    uint32_t tid = threadIdx.x;
    uint32_t win_len = P.m + 256u;
    for (uint32_t i = tid; i < win_len; i += CU_DFS_WARPS_NW8 * 32u) sm_hankel[i] = hankel_win[i];
    for (uint32_t i = tid; i < P.m; i += CU_DFS_WARPS_NW8 * 32u) sm_exp[i] = exp_tbl[i];
    if (tid < 25u) sm_size_hist[tid] = 0u;
    if (tid == 0u) {
        cu_init_block_env(sm_env, P, sm_hankel, sm_exp, r_less_log, root_rank_log,
                          rank1_log, s_less_log, rank2_log, t_less_log,
                          ctrl, census_buf, tree_buf, fallback_buf, ov_buf,
                          &sm_st, sm_size_hist);
    }
    __syncthreads();

    uint32_t warp_in_blk = tid >> 5;
    uint32_t lane = tid & 31u;
    if (warp_in_blk < CU_DFS_WARPS_NW8) {
        cu_hybrid_cov2_dfs_impl<8u>(
            P, &sm_env, sm_hankel, r_less_log, rank1_log, s_less_log,
            rank2_log, t_less_log, inv_deg_u16, items, ctrl, ov_buf, sg_stats,
            scratch[warp_in_blk], blockIdx.x * CU_DFS_WARPS_NW8 + warp_in_blk, lane);
    }
    __syncthreads();
    if (tid == 0u) cu_flush_block_stats(P, sm_st, sm_size_hist, sg_stats, blockIdx.x * CU_DFS_WARPS_NW8);
}

__global__ __launch_bounds__(CU_LIFT_WARPS_NW3 * 32, 8) void hybrid_census_lift_nw3(
    HybridGpuParams P,
    const uint16_t * __restrict__ exp_tbl,
    const uint32_t * __restrict__ e1_cov0_log,
    const uint32_t * __restrict__ e1_cov1_log,
    const uint32_t * __restrict__ wshift_cost,
    const HybridCensusItem * __restrict__ census_buf,
    uint32_t * __restrict__ ctrl,
    HybridLeaf * __restrict__ fallback_buf
) {
    __shared__ HybridLiftScratch<3u> scratch[CU_LIFT_WARPS_NW3];
    uint32_t warp_in_blk = threadIdx.x >> 5;
    uint32_t lane = threadIdx.x & 31u;
    if (warp_in_blk >= CU_LIFT_WARPS_NW3) return;
    cu_hybrid_census_lift_impl<3u>(
        P, exp_tbl, e1_cov0_log, e1_cov1_log, wshift_cost,
        census_buf, ctrl, fallback_buf, scratch[warp_in_blk], lane);
}

__global__ __launch_bounds__(CU_LIFT_WARPS_NW4 * 32, 8) void hybrid_census_lift_nw4(
    HybridGpuParams P,
    const uint16_t * __restrict__ exp_tbl,
    const uint32_t * __restrict__ e1_cov0_log,
    const uint32_t * __restrict__ e1_cov1_log,
    const uint32_t * __restrict__ wshift_cost,
    const HybridCensusItem * __restrict__ census_buf,
    uint32_t * __restrict__ ctrl,
    HybridLeaf * __restrict__ fallback_buf
) {
    __shared__ HybridLiftScratch<4u> scratch[CU_LIFT_WARPS_NW4];
    uint32_t warp_in_blk = threadIdx.x >> 5;
    uint32_t lane = threadIdx.x & 31u;
    if (warp_in_blk >= CU_LIFT_WARPS_NW4) return;
    cu_hybrid_census_lift_impl<4u>(
        P, exp_tbl, e1_cov0_log, e1_cov1_log, wshift_cost,
        census_buf, ctrl, fallback_buf, scratch[warp_in_blk], lane);
}

__global__ __launch_bounds__(CU_LIFT_WARPS_NW5 * 32, 8) void hybrid_census_lift_nw5(
    HybridGpuParams P,
    const uint16_t * __restrict__ exp_tbl,
    const uint32_t * __restrict__ e1_cov0_log,
    const uint32_t * __restrict__ e1_cov1_log,
    const uint32_t * __restrict__ wshift_cost,
    const HybridCensusItem * __restrict__ census_buf,
    uint32_t * __restrict__ ctrl,
    HybridLeaf * __restrict__ fallback_buf
) {
    __shared__ HybridLiftScratch<5u> scratch[CU_LIFT_WARPS_NW5];
    uint32_t warp_in_blk = threadIdx.x >> 5;
    uint32_t lane = threadIdx.x & 31u;
    if (warp_in_blk >= CU_LIFT_WARPS_NW5) return;
    cu_hybrid_census_lift_impl<5u>(
        P, exp_tbl, e1_cov0_log, e1_cov1_log, wshift_cost,
        census_buf, ctrl, fallback_buf, scratch[warp_in_blk], lane);
}

__global__ __launch_bounds__(CU_LIFT_WARPS_NW6 * 32, 8) void hybrid_census_lift_nw6(
    HybridGpuParams P,
    const uint16_t * __restrict__ exp_tbl,
    const uint32_t * __restrict__ e1_cov0_log,
    const uint32_t * __restrict__ e1_cov1_log,
    const uint32_t * __restrict__ wshift_cost,
    const HybridCensusItem * __restrict__ census_buf,
    uint32_t * __restrict__ ctrl,
    HybridLeaf * __restrict__ fallback_buf
) {
    __shared__ HybridLiftScratch<6u> scratch[CU_LIFT_WARPS_NW6];
    uint32_t warp_in_blk = threadIdx.x >> 5;
    uint32_t lane = threadIdx.x & 31u;
    if (warp_in_blk >= CU_LIFT_WARPS_NW6) return;
    cu_hybrid_census_lift_impl<6u>(
        P, exp_tbl, e1_cov0_log, e1_cov1_log, wshift_cost,
        census_buf, ctrl, fallback_buf, scratch[warp_in_blk], lane);
}

__global__ __launch_bounds__(CU_LIFT_WARPS_NW7 * 32, 8) void hybrid_census_lift_nw7(
    HybridGpuParams P,
    const uint16_t * __restrict__ exp_tbl,
    const uint32_t * __restrict__ e1_cov0_log,
    const uint32_t * __restrict__ e1_cov1_log,
    const uint32_t * __restrict__ wshift_cost,
    const HybridCensusItem * __restrict__ census_buf,
    uint32_t * __restrict__ ctrl,
    HybridLeaf * __restrict__ fallback_buf
) {
    __shared__ HybridLiftScratch<7u> scratch[CU_LIFT_WARPS_NW7];
    uint32_t warp_in_blk = threadIdx.x >> 5;
    uint32_t lane = threadIdx.x & 31u;
    if (warp_in_blk >= CU_LIFT_WARPS_NW7) return;
    cu_hybrid_census_lift_impl<7u>(
        P, exp_tbl, e1_cov0_log, e1_cov1_log, wshift_cost,
        census_buf, ctrl, fallback_buf, scratch[warp_in_blk], lane);
}

__global__ __launch_bounds__(CU_LIFT_WARPS_NW8 * 32, 8) void hybrid_census_lift_nw8(
    HybridGpuParams P,
    const uint16_t * __restrict__ exp_tbl,
    const uint32_t * __restrict__ e1_cov0_log,
    const uint32_t * __restrict__ e1_cov1_log,
    const uint32_t * __restrict__ wshift_cost,
    const HybridCensusItem * __restrict__ census_buf,
    uint32_t * __restrict__ ctrl,
    HybridLeaf * __restrict__ fallback_buf
) {
    __shared__ HybridLiftScratch<8u> scratch[CU_LIFT_WARPS_NW8];
    uint32_t warp_in_blk = threadIdx.x >> 5;
    uint32_t lane = threadIdx.x & 31u;
    if (warp_in_blk >= CU_LIFT_WARPS_NW8) return;
    cu_hybrid_census_lift_impl<8u>(
        P, exp_tbl, e1_cov0_log, e1_cov1_log, wshift_cost,
        census_buf, ctrl, fallback_buf, scratch[warp_in_blk], lane);
}

#endif // LR_HYBRID_DFS_CU_INCLUDED
