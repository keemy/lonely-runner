#include <metal_stdlib>
using namespace metal;

constant uint32_t MAX_STACK = 10;

struct GpuParams {
    uint32_t n;
    uint32_t half_p;
    uint32_t nw32;
    uint32_t cov_nw32;
    uint32_t unit_prop;
    uint32_t use_wgain;
    uint32_t use_branch4;
    uint32_t use_hw;
    uint32_t step_budget;
    uint32_t max_leaves;
    uint32_t max_overflow;
    uint32_t num_items;
    uint32_t p;
    uint32_t o3_len;
    uint32_t rank1_stride;
    uint32_t num_rho;
    uint32_t wgain_rounds;
    uint32_t wgain_min_rem;
    uint32_t gpu_flags;
    uint32_t p_barrett;
    uint32_t max_cov_deg;
    uint32_t cov_uniform_deg;
};

template<uint32_t NW>
struct PackedWorkItem {
    uint32_t covered[NW];
    uint32_t forb[NW];
    uint16_t acc[22];
    uint16_t tau;
    uint16_t t2;
    uint16_t rem;
    uint16_t depth;
    uint16_t branch_t;
    uint16_t cand_pos;
    uint16_t rho;
    uint16_t sigma;
    uint16_t t1;
    uint16_t _pad;
};

struct GpuLeaf {
    uint16_t acc[24];
};

struct GpuSgStats {
    uint64_t nodes;
    uint64_t prunes;
};

template<uint32_t NW>
struct StackFrame {
    uint32_t covered[NW];
    uint32_t forb[NW];
    uint16_t rem;
    uint16_t depth;
    uint16_t branch_t; // 0xFFFF = unexpanded, 0xFFFE = uncov==0 (scan 1..half)
    uint16_t cand_pos;
    uint16_t top_ub_m1;
    uint16_t have_cap;
    uint16_t need;
    uint16_t sib_len;
    uint32_t sib_slack;
    uint16_t sib_v[8];
    uint16_t sib_drop[8];
};

template<uint32_t NW, uint32_t MAX_H, typename CountT>
struct SgScratch {
    StackFrame<NW> stack[MAX_STACK];
    uint16_t acc[24];
    uint16_t rho;
    uint16_t sigma;
    uint16_t t1;
    uint16_t tau;
    uint16_t t2;
    uint16_t hw_m;
    uint32_t sigma_less[NW];
    uint32_t tau_less[NW];
    CountT cv[MAX_H + 4];
    CountT deg[MAX_H];
    uint16_t w[MAX_H];
    int16_t dw[MAX_H];
    uint32_t uncov[NW];
    uint32_t hw_m0[NW];
    uint32_t hw_g[49];
    uint16_t hw_v[49];
    uint16_t top_v[16];
};

inline bool bit_test(const threadgroup uint32_t *bs, uint32_t bit) {
    return ((bs[bit >> 5] >> (bit & 31u)) & 1u) != 0u;
}

inline void bit_set(threadgroup uint32_t *bs, uint32_t bit) {
    bs[bit >> 5] |= (1u << (bit & 31u));
}

inline uint32_t simd_bitonic_sort_desc_32(uint32_t val, uint lane) {
    for (uint32_t k = 2u; k <= 32u; k <<= 1u) {
        for (uint32_t j = k >> 1u; j > 0u; j >>= 1u) {
            uint32_t pv = simd_shuffle_xor(val, (ushort)j);
            bool keep_max = (((lane & k) == 0u) == ((lane & j) == 0u));
            val = keep_max ? max(val, pv) : min(val, pv);
        }
    }
    return val;
}

template<uint32_t NW, uint32_t MAX_H, typename CountT>
inline void sort_hw_desc(
    threadgroup SgScratch<NW, MAX_H, CountT> &sg,
    uint32_t m,
    uint lane
) {
    if (m <= 32u) {
        uint32_t val = (lane < m) ? ((sg.hw_g[lane] << 10) | (uint32_t)sg.hw_v[lane]) : 0u;
        uint32_t sorted = simd_bitonic_sort_desc_32(val, lane);
        if (lane < m) {
            sg.hw_g[lane] = sorted >> 10;
            sg.hw_v[lane] = (uint16_t)(sorted & 1023u);
        }
    } else {
        if (lane == 0u) {
            for (uint32_t a = 1u; a < m; a++) {
                uint32_t key_g = sg.hw_g[a];
                uint16_t key_v = sg.hw_v[a];
                int b = (int)a - 1;
                while (b >= 0 && sg.hw_g[b] < key_g) {
                    sg.hw_g[b + 1] = sg.hw_g[b];
                    sg.hw_v[b + 1] = sg.hw_v[b];
                    b--;
                }
                sg.hw_g[b + 1] = key_g;
                sg.hw_v[b + 1] = key_v;
            }
        }
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);
}

inline uint32_t full_word(uint32_t half_p, uint32_t w) {
    uint32_t base = w << 5;
    if (base >= half_p) return 0u;
    uint32_t rem = half_p - base;
    if (rem >= 32u) return 0xFFFFFFFFu;
    return (1u << rem) - 1u;
}

template<uint32_t NW, uint32_t MAX_H, typename CountT>
inline uint32_t refresh_deg_and_min(
    const threadgroup uint32_t *uncov,
    const threadgroup uint32_t *forb,
    device const uint32_t *coverer_bits_soa,
    uint32_t half_p,
    uint lane,
    threadgroup CountT *deg
) {
    uint32_t nf[NW];
    #pragma unroll
    for (uint32_t w = 0; w < NW; w++) {
        uint32_t valid_v = full_word(half_p + 1u, w);
        if (w == 0u) valid_v &= ~1u;
        nf[w] = valid_v & ~forb[w];
    }
    uint32_t best_packed = 0xFFFFFFFFu;
    #pragma unroll
    for (uint32_t k = 0; k < NW; k++) {
        if (uncov[k] == 0u) continue;
        uint32_t t = lane + (k << 5);
        if (t < half_p && ((uncov[k] >> lane) & 1u) != 0u) {
            uint32_t d = 0u;
            #pragma unroll
            for (uint32_t w = 0; w < NW; w++) {
                if (nf[w] != 0u) {
                    d += popcount(coverer_bits_soa[w * MAX_H + t] & nf[w]);
                }
            }
            uint32_t dc = (sizeof(CountT) == 1u) ? min(d, 255u) : d;
            deg[t] = (CountT)dc;
            uint32_t pk = (dc << 10) | t;
            if (pk < best_packed) best_packed = pk;
        }
    }
    uint32_t g_pk = simd_min(best_packed);
    simdgroup_barrier(mem_flags::mem_threadgroup);
    return g_pk;
}

inline void emit_leaf(
    const threadgroup uint16_t *acc,
    uint32_t n,
    uint32_t extra_v,
    uint32_t extra_depth,
    uint32_t max_leaves,
    device GpuLeaf *leaves_out,
    device atomic_uint *ctrl
) {
    uint32_t idx = atomic_fetch_add_explicit(&ctrl[1], 1u, memory_order_relaxed);
    if (idx < max_leaves) {
        for (uint32_t i = 0; i < n; i++) {
            leaves_out[idx].acc[i] = (i == extra_depth) ? (uint16_t)extra_v : acc[i];
        }
    }
}

inline uint32_t fast_mod_p(uint32_t x, uint32_t p, uint32_t p_barrett) {
    uint32_t q = mulhi(x, p_barrett);
    uint32_t r = x - q * p;
    return (r >= p) ? (r - p) : r;
}

template<uint32_t NW>
inline void apply_o3_forb(
    uint32_t chosen_v,
    uint32_t limit,
    uint32_t p,
    uint32_t half_p,
    uint32_t p_barrett,
    device const uint16_t *o3_rfwd,
    device const uint16_t *o3_rinv,
    uint lane,
    threadgroup uint32_t *dst_forb
) {
    if (limit == 0u || p == 0u) return;
    for (uint32_t base = 0u; base < limit; base += 32u) {
        uint32_t idx = base + lane;
        uint32_t w1 = 0xFFFFu;
        uint32_t b1 = 0u;
        uint32_t w2 = 0xFFFFu;
        uint32_t b2 = 0u;
        if (idx < limit) {
            uint32_t x1 = fast_mod_p(chosen_v * (uint32_t)o3_rfwd[idx], p, p_barrett);
            if (x1 > half_p) x1 = p - x1;
            if (x1 >= 1u && x1 <= half_p) {
                w1 = x1 >> 5;
                b1 = 1u << (x1 & 31u);
            }
            uint32_t x2 = fast_mod_p(chosen_v * (uint32_t)o3_rinv[idx], p, p_barrett);
            if (x2 > half_p) x2 = p - x2;
            if (x2 >= 1u && x2 <= half_p) {
                w2 = x2 >> 5;
                b2 = 1u << (x2 & 31u);
            }
        }
        #pragma unroll
        for (uint32_t w = 0; w < NW; w++) {
            uint32_t mw = ((w1 == w) ? b1 : 0u) | ((w2 == w) ? b2 : 0u);
            uint32_t gw = simd_or(mw);
            if (lane == 0u && gw != 0u) {
                dst_forb[w] |= gw;
            }
        }
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);
}

// ---------------------------------------------------------------------------------------------
// LogCDFS (B1): discrete-log Hankel coordinates for prime p (fast kernel only, `cover_dfs_fastlog_nw*`).
// With a primitive root g and m = half_p, every speed / time x in 1..m has a log l(x) in [0, m).
// Speed positions are v = l(speed) + 1 (bit 0 stays invalid, exactly like raw speeds 1..m); time
// positions are j = l(time) (0-based, like raw bit t = time - 1). Speed v covers time j iff
// (v - 1 + j) mod m is in L = l(B), so masks(v), coverer_bits(j) and coverers(j) are all windows of
// ONE periodic bit-row `lc_ld` (bit x = [(x mod m) in L]):
//   word w of masks(a) / coverer_bits(a) = bits [a + m - 1 + 32w, +32) of lc_ld,
//   coverers(j) = { ((L[pos] - j) mod m) + 1 : pos < |L| }.
// Work items, overflow frames and leaves stay in raw coordinates (converted at item load / spill),
// so the host, CPU work-stealing and l1_hash are untouched. Branch-candidate / sibling keys keep raw
// tie-breaks; MRV / top-gain ties use log positions by default (LR_LC_TIEPOS, see below).
// ---------------------------------------------------------------------------------------------
// LR_LC_WINTAB=1 (default): `lc_ld` is the sliding-window table T[o] = bits [o, o+32) of the row
// (4 B per bit offset, <= 8.3 KB at nw20): one coalesced load per word, zero shift ALU.
// LR_LC_WINTAB=0: `lc_ld` is the packed bit-row itself (<= 188 B) and windows are funnel-shifted.
#ifndef LR_LC_WINTAB
#define LR_LC_WINTAB 1
#endif
inline uint32_t lc_win(device const uint32_t *lc_ld, uint32_t o) {
#if LR_LC_WINTAB
    return lc_ld[o];
#else
    uint32_t q = o >> 5;
    uint32_t s = o & 31u;
    uint32_t lo = lc_ld[q];
    uint32_t hi = lc_ld[q + 1u];
    return (lo >> s) | ((hi << 1u) << (31u - s));
#endif
}

inline uint32_t lc_word(device const uint32_t *lc_ld, uint32_t a, uint32_t half_p, uint32_t w) {
    return lc_win(lc_ld, a + half_p - 1u + (w << 5));
}

// LR_LC_TIEPOS=1 (default) breaks MRV / top-gain ties by log position instead of raw value: the
// leaf set (and l1_hash) is unchanged, node counts move by <0.2%, and the per-candidate `lc_exp`
// loads (measured 5-7% of GPU time on M5 Max) disappear. LR_LC_TIEPOS=0 = raw-order ties.
#ifndef LR_LC_TIEPOS
#define LR_LC_TIEPOS 1
#endif

inline uint32_t lc_ballot(bool b) {
    return (uint32_t)((simd_vote::vote_t)simd_ballot(b));
}

// Raw-coordinate value of speed position v (1..m) / time position j (0..m-1): exp table lookup.
inline uint32_t lc_raw_speed(device const uint16_t *lc_exp, uint32_t v) {
    return (uint32_t)lc_exp[v - 1u];
}

// Speed position of the pos-th coverer of time position j (nj = m - j in [1, m]).
inline uint32_t lc_coverer(uint32_t l, uint32_t nj, uint32_t half_p) {
    uint32_t x = l + nj;
    x = (x >= half_p) ? (x - half_p) : x;
    return x + 1u;
}

template<uint32_t NW>
inline void apply_o3_forb_lc(
    uint32_t chosen_v,
    uint32_t limit,
    uint32_t half_p,
    uint32_t o3_len,
    device const uint16_t *lc_o3,
    uint lane,
    threadgroup uint32_t *dst_forb
) {
    if (limit == 0u) return;
    uint32_t ci = chosen_v - 1u;
    for (uint32_t base = 0u; base < limit; base += 32u) {
        uint32_t idx = base + lane;
        uint32_t w1 = 0xFFFFu;
        uint32_t b1 = 0u;
        uint32_t w2 = 0xFFFFu;
        uint32_t b2 = 0u;
        if (idx < limit) {
            uint32_t l1 = (uint32_t)lc_o3[idx];
            if (l1 != 0xFFFFu) {
                uint32_t x1 = ci + l1;
                x1 = ((x1 >= half_p) ? (x1 - half_p) : x1) + 1u;
                w1 = x1 >> 5;
                b1 = 1u << (x1 & 31u);
            }
            uint32_t l2 = (uint32_t)lc_o3[o3_len + idx];
            if (l2 != 0xFFFFu) {
                uint32_t x2 = ci + l2;
                x2 = ((x2 >= half_p) ? (x2 - half_p) : x2) + 1u;
                w2 = x2 >> 5;
                b2 = 1u << (x2 & 31u);
            }
        }
        #pragma unroll
        for (uint32_t w = 0; w < NW; w++) {
            uint32_t mw = ((w1 == w) ? b1 : 0u) | ((w2 == w) ? b2 : 0u);
            uint32_t gw = simd_or(mw);
            if (lane == 0u && gw != 0u) {
                dst_forb[w] |= gw;
            }
        }
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);
}

inline uint32_t fold_mul_p(uint32_t a, uint32_t b, uint32_t p, uint32_t half_p, uint32_t p_barrett) {
    uint32_t x = fast_mod_p(a * b, p, p_barrett);
    return (x > half_p) ? (p - x) : x;
}

template<uint32_t NW>
inline void build_rank_less_mask(
    device const uint16_t *coverers_flat,
    device const uint32_t *coverers_off,
    uint16_t time_idx,
    uint16_t rank_lim,
    uint32_t half_p,
    uint lane,
    threadgroup uint32_t *dst_mask
) {
    if (lane < NW) {
        dst_mask[lane] = 0u;
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);
    if (rank_lim == 0u || rank_lim == 0xFFFFu || time_idx == 0xFFFFu) {
        return;
    }
    uint32_t off0 = coverers_off[(uint32_t)time_idx];
    uint32_t off1 = coverers_off[(uint32_t)time_idx + 1u];
    uint32_t lim = min((uint32_t)rank_lim, off1 - off0);
    for (uint32_t base = 0u; base < lim; base += 32u) {
        uint32_t idx = base + lane;
        uint32_t wv = (idx < lim) ? (uint32_t)coverers_flat[off0 + idx] : 0u;
        uint32_t wb = (wv >= 1u && wv <= half_p) ? (wv >> 5) : 0xFFFFu;
        uint32_t bb = (wb < NW) ? (1u << (wv & 31u)) : 0u;
        #pragma unroll
        for (uint32_t w = 0u; w < NW; w++) {
            uint32_t gw = simd_or((wb == w) ? bb : 0u);
            if (lane == 0u && gw != 0u) {
                dst_mask[w] |= gw;
            }
        }
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);
}

template<uint32_t NW>
inline void warp_or_forb_val(
    uint32_t fv,
    uint32_t half_p,
    uint lane,
    threadgroup uint32_t *dst_forb
) {
    bool valid = (fv >= 1u && fv <= half_p);
    if (simd_or(valid ? 1u : 0u) == 0u) return;
    uint32_t wb = valid ? (fv >> 5) : 0xFFFFu;
    uint32_t bb = (wb < NW) ? (1u << (fv & 31u)) : 0u;
    #pragma unroll
    for (uint32_t w = 0u; w < NW; w++) {
        uint32_t gw = simd_or((wb == w) ? bb : 0u);
        if (lane == 0u && gw != 0u) {
            dst_forb[w] |= gw;
        }
    }
}

template<uint32_t NW>
__attribute__((noinline)) bool apply_o4_cut_and_forb_bm(
    constant GpuParams &params,
    device const uint16_t *coverers_flat,
    device const uint32_t *coverers_off,
    device const uint16_t *inv_mod_p,
    const threadgroup uint16_t *acc,
    uint16_t item_sigma,
    uint16_t item_t1,
    const threadgroup uint32_t *sigma_less,
    uint32_t new_depth,
    uint32_t new_v,
    uint lane,
    threadgroup uint32_t *dst_forb
) {
    if ((params.gpu_flags & 128u) == 0u
        || params.p == 0u
        || item_sigma == 0u
        || item_sigma == 0xFFFFu
        || item_t1 == 0xFFFFu
        || new_depth < 4u) {
        return false;
    }
    const uint32_t p = params.p;
    const uint32_t half_p = params.half_p;
    const uint32_t p_barrett = params.p_barrett;
    const uint32_t r_rho = (uint32_t)acc[1];
    if (r_rho == 0u || r_rho > half_p) return false;
    const uint32_t ir = (uint32_t)inv_mod_p[r_rho];
    const uint32_t sigma = (uint32_t)item_sigma;
    const uint32_t lo = new_depth - 1u;

    // 1. Incremental O4 cut (`o4_cut` with full=false) using threadgroup `sigma_less` bitmask
    bool my_cut = false;
    uint32_t my_s = (lane < new_depth) ? (uint32_t)acc[lane] : 0u;
    uint32_t my_inv_s = 0u;
    uint32_t my_b1 = 0u;
    bool my_b1_in_pre = false;
    if (lane < new_depth && my_s > 1u && my_s <= half_p) {
        my_inv_s = (uint32_t)inv_mod_p[my_s];
        my_b1 = fold_mul_p(my_s, r_rho, p, half_p, p_barrett);
        for (uint32_t i = 0u; i < new_depth; i++) {
            if ((uint32_t)acc[i] == my_b1) {
                my_b1_in_pre = true;
                break;
            }
        }
        if (my_b1_in_pre) {
            if (lane >= lo || my_b1 == new_v) {
                for (uint32_t ai = 0u; ai < new_depth; ai++) {
                    uint32_t ratio = fold_mul_p((uint32_t)acc[ai], my_inv_s, p, half_p, p_barrett);
                    if (ratio >= 1u && ratio <= half_p && bit_test(sigma_less, ratio)) {
                        my_cut = true;
                        break;
                    }
                }
            } else {
                uint32_t ratio = fold_mul_p(new_v, my_inv_s, p, half_p, p_barrett);
                if (ratio >= 1u && ratio <= half_p && bit_test(sigma_less, ratio)) {
                    my_cut = true;
                }
            }
        }
    }
    if (simd_or(my_cut ? 1u : 0u) != 0u) {
        return true;
    }

    // 2. Incremental O4 forbid propagation (zero-array register-light scatter)
    bool any_written = false;

    // Case 2a & 2b: b1 not in pre
    uint32_t fv_2 = 0u;
    if (lane < new_depth && my_s > 1u && my_s <= half_p && !my_b1_in_pre) {
        bool trig = false;
        if (lane >= lo) {
            for (uint32_t ai = 0u; ai < new_depth; ai++) {
                uint32_t ratio = fold_mul_p((uint32_t)acc[ai], my_inv_s, p, half_p, p_barrett);
                if (ratio >= 1u && ratio <= half_p && bit_test(sigma_less, ratio)) {
                    trig = true;
                    break;
                }
            }
        } else {
            uint32_t ratio = fold_mul_p(new_v, my_inv_s, p, half_p, p_barrett);
            if (ratio >= 1u && ratio <= half_p && bit_test(sigma_less, ratio)) {
                trig = true;
            }
        }
        if (trig) fv_2 = my_b1;
    }
    if (simd_or((fv_2 >= 1u && fv_2 <= half_p) ? 1u : 0u) != 0u) {
        warp_or_forb_val<NW>(fv_2, half_p, lane, dst_forb);
        any_written = true;
    }

    // Case 3: x_new = fold(new_v / r_rho)
    if (new_v >= 1u && new_v <= half_p) {
        uint32_t x_new = fold_mul_p(new_v, ir, p, half_p, p_barrett);
        if (x_new > 1u && x_new <= half_p) {
            uint32_t inv_x = (uint32_t)inv_mod_p[x_new];
            bool hit_x = false;
            if (lane < new_depth) {
                uint32_t ratio = fold_mul_p((uint32_t)acc[lane], inv_x, p, half_p, p_barrett);
                if (ratio >= 1u && ratio <= half_p && bit_test(sigma_less, ratio)) {
                    hit_x = true;
                }
            }
            if (simd_or(hit_x ? 1u : 0u) != 0u) {
                if (lane == 0u) bit_set(dst_forb, x_new);
                any_written = true;
            }
        }
    }

    // Case 4: prior acc[bi] / r_rho triggered by new_v
    uint32_t fv_4 = 0u;
    if (lane < lo) {
        uint32_t xb = fold_mul_p((uint32_t)acc[lane], ir, p, half_p, p_barrett);
        if (xb > 1u && xb <= half_p) {
            uint32_t inv_xb = (uint32_t)inv_mod_p[xb];
            uint32_t ratio = fold_mul_p(new_v, inv_xb, p, half_p, p_barrett);
            if (ratio >= 1u && ratio <= half_p && bit_test(sigma_less, ratio)) {
                fv_4 = xb;
            }
        }
    }
    if (simd_or((fv_4 >= 1u && fv_4 <= half_p) ? 1u : 0u) != 0u) {
        warp_or_forb_val<NW>(fv_4, half_p, lane, dst_forb);
        any_written = true;
    }

    // Case 1: b1 in pre && (si == lo || b1 == new_v) -> forbid fold(s * coverers[t1][0..sigma])
    uint32_t hit_mask = simd_or((lane < new_depth && my_s > 1u && my_b1_in_pre && (lane >= lo || my_b1 == new_v)) ? (1u << lane) : 0u);
    if (hit_mask != 0u) {
        uint32_t off0 = coverers_off[(uint32_t)item_t1];
        uint32_t off1 = coverers_off[(uint32_t)item_t1 + 1u];
        uint32_t lim = min(sigma, off1 - off0);
        while (hit_mask != 0u) {
            uint32_t si = ctz(hit_mask);
            hit_mask &= (hit_mask - 1u);
            uint32_t sc = (uint32_t)acc[si];
            for (uint32_t base = 0u; base < lim; base += 32u) {
                uint32_t idx = base + lane;
                uint32_t fv = 0u;
                if (idx < lim) {
                    uint32_t wv = (uint32_t)coverers_flat[off0 + idx];
                    fv = fold_mul_p(sc, wv, p, half_p, p_barrett);
                }
                warp_or_forb_val<NW>(fv, half_p, lane, dst_forb);
            }
            any_written = true;
        }
    }

    if (any_written) {
        simdgroup_barrier(mem_flags::mem_threadgroup);
    }
    return false;
}

template<uint32_t NW>
__attribute__((noinline)) bool apply_o5_cut_and_forb_bm(
    constant GpuParams &params,
    device const uint16_t *coverers_flat,
    device const uint32_t *coverers_off,
    device const uint16_t *inv_mod_p,
    const threadgroup uint16_t *acc,
    uint16_t item_tau,
    uint16_t item_t2,
    const threadgroup uint32_t *tau_less,
    uint32_t new_depth,
    uint32_t new_v,
    uint lane,
    threadgroup uint32_t *dst_forb
) {
    if ((params.gpu_flags & 8388608u) == 0u
        || params.p == 0u
        || item_tau == 0u
        || item_tau == 0xFFFFu
        || item_t2 == 0xFFFFu
        || new_depth < 5u) {
        return false;
    }
    const uint32_t p = params.p;
    const uint32_t half_p = params.half_p;
    const uint32_t p_barrett = params.p_barrett;
    const uint32_t r_rho = (uint32_t)acc[1];
    const uint32_t s_sigma = (uint32_t)acc[2];
    if (r_rho == 0u || r_rho > half_p || s_sigma == 0u || s_sigma > half_p) return false;
    const uint32_t ir = (uint32_t)inv_mod_p[r_rho];
    const uint32_t tau = (uint32_t)item_tau;
    const uint32_t lo = new_depth - 1u;

    // 1. Incremental O5 cut (`o5_cut` with full=false)
    bool my_cut = false;
    uint32_t my_s = (lane < new_depth) ? (uint32_t)acc[lane] : 0u;
    uint32_t my_inv_s = 0u;
    uint32_t my_b1 = 0u;
    uint32_t my_b2 = 0u;
    bool hb1 = false;
    bool hb2 = false;
    if (lane < new_depth && my_s > 1u && my_s <= half_p) {
        my_inv_s = (uint32_t)inv_mod_p[my_s];
        my_b1 = fold_mul_p(my_s, r_rho, p, half_p, p_barrett);
        my_b2 = fold_mul_p(my_s, s_sigma, p, half_p, p_barrett);
        for (uint32_t i = 0u; i < new_depth; i++) {
            uint32_t ai = (uint32_t)acc[i];
            if (ai == my_b1) hb1 = true;
            if (ai == my_b2) hb2 = true;
        }
        if (hb1 && hb2) {
            if (lane >= lo || my_b1 == new_v || my_b2 == new_v) {
                for (uint32_t ai = 0u; ai < new_depth; ai++) {
                    uint32_t ratio = fold_mul_p((uint32_t)acc[ai], my_inv_s, p, half_p, p_barrett);
                    if (ratio >= 1u && ratio <= half_p && bit_test(tau_less, ratio)) {
                        my_cut = true;
                        break;
                    }
                }
            } else {
                uint32_t ratio = fold_mul_p(new_v, my_inv_s, p, half_p, p_barrett);
                if (ratio >= 1u && ratio <= half_p && bit_test(tau_less, ratio)) {
                    my_cut = true;
                }
            }
        }
    }
    if (simd_or(my_cut ? 1u : 0u) != 0u) {
        return true;
    }

    // 2. Incremental O5 forbid propagation (zero-array register-light scatter)
    bool any_written = false;

    // Case A & B: hb1 ^ hb2
    uint32_t fv_ab = 0u;
    if (lane < new_depth && my_s > 1u && my_s <= half_p && (hb1 != hb2)) {
        bool trig = false;
        uint32_t target_b = hb1 ? my_b2 : my_b1;
        bool b_is_new = hb1 ? (my_b1 == new_v) : (my_b2 == new_v);
        if (lane >= lo || b_is_new) {
            for (uint32_t ai = 0u; ai < new_depth; ai++) {
                uint32_t ratio = fold_mul_p((uint32_t)acc[ai], my_inv_s, p, half_p, p_barrett);
                if (ratio >= 1u && ratio <= half_p && bit_test(tau_less, ratio)) {
                    trig = true;
                    break;
                }
            }
        } else {
            uint32_t ratio = fold_mul_p(new_v, my_inv_s, p, half_p, p_barrett);
            if (ratio >= 1u && ratio <= half_p && bit_test(tau_less, ratio)) {
                trig = true;
            }
        }
        if (trig) fv_ab = target_b;
    }
    if (simd_or((fv_ab >= 1u && fv_ab <= half_p) ? 1u : 0u) != 0u) {
        warp_or_forb_val<NW>(fv_ab, half_p, lane, dst_forb);
        any_written = true;
    }

    // Case C: bi loop (x = acc[bi] / r_rho, including bi == 0 where acc[0] == 1)
    uint32_t fv_c = 0u;
    if (lane < new_depth && my_s >= 1u && my_s <= half_p) {
        uint32_t x = fold_mul_p(my_s, ir, p, half_p, p_barrett);
        if (x > 1u && x <= half_p) {
            uint32_t xb2 = fold_mul_p(x, s_sigma, p, half_p, p_barrett);
            bool xhb2 = false;
            for (uint32_t i = 0u; i < new_depth; i++) {
                if ((uint32_t)acc[i] == xb2) {
                    xhb2 = true;
                    break;
                }
            }
            if (xhb2) {
                uint32_t inv_x = (uint32_t)inv_mod_p[x];
                bool trig = false;
                if (lane >= lo || xb2 == new_v) {
                    for (uint32_t ai = 0u; ai < new_depth; ai++) {
                        uint32_t ratio = fold_mul_p((uint32_t)acc[ai], inv_x, p, half_p, p_barrett);
                        if (ratio >= 1u && ratio <= half_p && bit_test(tau_less, ratio)) {
                            trig = true;
                            break;
                        }
                    }
                } else {
                    uint32_t ratio = fold_mul_p(new_v, inv_x, p, half_p, p_barrett);
                    if (ratio >= 1u && ratio <= half_p && bit_test(tau_less, ratio)) {
                        trig = true;
                    }
                }
                if (trig) fv_c = x;
            }
        }
    }
    if (simd_or((fv_c >= 1u && fv_c <= half_p) ? 1u : 0u) != 0u) {
        warp_or_forb_val<NW>(fv_c, half_p, lane, dst_forb);
        any_written = true;
    }

    // Case D: hb1 && hb2 && (si >= lo || b1 == new_v || b2 == new_v) -> forbid fold(s * coverers[t2][0..tau])
    uint32_t hit_mask = simd_or(
        (lane < new_depth && my_s > 1u && hb1 && hb2 && (lane >= lo || my_b1 == new_v || my_b2 == new_v))
            ? (1u << lane)
            : 0u
    );
    if (hit_mask != 0u) {
        uint32_t off0 = coverers_off[(uint32_t)item_t2];
        uint32_t off1 = coverers_off[(uint32_t)item_t2 + 1u];
        uint32_t lim = min(tau, off1 - off0);
        while (hit_mask != 0u) {
            uint32_t si = ctz(hit_mask);
            hit_mask &= (hit_mask - 1u);
            uint32_t sc = (uint32_t)acc[si];
            for (uint32_t base = 0u; base < lim; base += 32u) {
                uint32_t idx = base + lane;
                uint32_t fv = 0u;
                if (idx < lim) {
                    uint32_t wv = (uint32_t)coverers_flat[off0 + idx];
                    fv = fold_mul_p(sc, wv, p, half_p, p_barrett);
                }
                warp_or_forb_val<NW>(fv, half_p, lane, dst_forb);
            }
            any_written = true;
        }
    }

    if (any_written) {
        simdgroup_barrier(mem_flags::mem_threadgroup);
    }
    return false;
}

template<uint32_t NW>
inline void flush_act_v_to_forb(
    const thread uint16_t *act_v,
    uint32_t n_groups,
    uint32_t half_p,
    uint lane,
    threadgroup uint32_t *forb
) {
    uint32_t keep_w[NW];
    #pragma unroll
    for (uint32_t w = 0u; w < NW; w++) keep_w[w] = 0u;
    for (uint32_t g = 0u; g < n_groups; g++) {
        uint32_t v = (uint32_t)act_v[g];
        if (v != 0u) keep_w[v >> 5] |= (1u << (v & 31u));
    }
    #pragma unroll
    for (uint32_t w = 0u; w < NW; w++) {
        uint32_t kw = simd_or(keep_w[w]);
        if (lane == 0u) {
            uint32_t valid_v = full_word(half_p + 1u, w);
            if (w == 0u) valid_v &= ~1u;
            forb[w] |= (~kw & valid_v);
        }
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);
}

template<uint32_t NW, uint32_t MAX_H, typename CountT>
inline uint32_t recompact_act_v_and_g(
    uint32_t n_groups,
    uint lane,
    threadgroup SgScratch<NW, MAX_H, CountT> &sg,
    thread uint16_t *act_v,
    thread int32_t *g_loc
) {
    uint32_t na = 0u;
    for (uint32_t g = 0u; g < n_groups; g++) {
        uint16_t v = act_v[g];
        bool av = (v != 0u);
        uint32_t off = simd_prefix_exclusive_sum(av ? 1u : 0u);
        uint32_t cnt = simd_sum(av ? 1u : 0u);
        if (av) sg.dw[na + off] = (int16_t)v;
        na += cnt;
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);
    uint32_t new_ng = (na + 31u) >> 5;
    uint16_t tmp_v[NW];
    for (uint32_t g = 0u; g < new_ng; g++) {
        uint32_t idx = (g << 5) + lane;
        tmp_v[g] = (idx < na) ? (uint16_t)sg.dw[idx] : 0u;
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);
    uint32_t na2 = 0u;
    for (uint32_t g = 0u; g < n_groups; g++) {
        bool av = (act_v[g] != 0u);
        uint32_t off = simd_prefix_exclusive_sum(av ? 1u : 0u);
        uint32_t cnt = simd_sum(av ? 1u : 0u);
        if (av) sg.dw[na2 + off] = (int16_t)((uint16_t)max(0, g_loc[g]));
        na2 += cnt;
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);
    for (uint32_t g = 0u; g < new_ng; g++) {
        uint32_t idx = (g << 5) + lane;
        act_v[g] = tmp_v[g];
        g_loc[g] = (idx < na2) ? (int32_t)(uint16_t)sg.dw[idx] : 0;
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);
    return new_ng;
}

template<uint32_t NW, uint32_t MAX_H, typename CountT>
inline uint32_t compact_active_runners(
    const threadgroup uint32_t *forb,
    uint32_t half_p,
    uint lane,
    threadgroup SgScratch<NW, MAX_H, CountT> &sg,
    thread uint16_t *act_v
) {
    uint32_t na = 0u;
    #pragma unroll
    for (uint32_t k = 0u; k < NW; k++) {
        uint32_t v = lane + (k << 5);
        bool av = (v >= 1u && v <= half_p) && (((forb[k] >> lane) & 1u) == 0u);
        uint32_t off = simd_prefix_exclusive_sum(av ? 1u : 0u);
        uint32_t cnt = simd_sum(av ? 1u : 0u);
        if (av) sg.dw[na + off] = (int16_t)v;
        na += cnt;
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);
    uint32_t n_groups = (na + 31u) >> 5;
    for (uint32_t g = 0u; g < n_groups; g++) {
        uint32_t idx = (g << 5) + lane;
        act_v[g] = (idx < na) ? (uint16_t)sg.dw[idx] : 0u;
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);
    return na;
}

template<uint32_t NW, uint32_t MAX_H, typename CountT, uint32_t SGS_PER_TG>
inline void cover_dfs_impl(
    constant GpuParams &params,
    device const uint32_t *masks,
    device const uint32_t *coverer_bits,
    device const uint16_t *coverers_flat,
    device const uint32_t *coverers_off,
    device const PackedWorkItem<NW> *items,
    device PackedWorkItem<NW> *overflow_out,
    device GpuLeaf *leaves_out,
    device atomic_uint *ctrl,
    device GpuSgStats *out_sg_stats,
    device const uint16_t *o3_rfwd,
    device const uint16_t *o3_rinv,
    device const uint16_t *inv4096,
    device const uint16_t *inv_mod_p,
    device const uint16_t *rank1_flat,
    device const uint32_t *coverer_bits_soa,
    device const uint32_t *masks_soa,
    threadgroup SgScratch<NW, MAX_H, CountT> &sg,
    uint tg_idx,
    uint lane,
    uint sg_id
) {
    const uint32_t half_p = params.half_p;
    const uint32_t n = params.n;
    const uint32_t nw32 = params.nw32;
    const uint32_t cov_nw32 = params.cov_nw32;
    const uint32_t global_sg_id = tg_idx * SGS_PER_TG + sg_id;
    const uint32_t leaf_margin = (params.max_leaves >= 4096u) ? 1024u : 0u;
    const uint32_t ov_margin = (params.max_overflow >= 256u) ? 64u : 0u;
    const bool tight_limits = (params.max_leaves < 4096u || params.max_overflow < 256u);

    uint64_t local_nodes = 0;
    uint64_t local_prunes = 0;

    for (;;) {
        uint32_t item_idx = 0;
        if (lane == 0u) {
            item_idx = atomic_fetch_add_explicit(&ctrl[0], 1u, memory_order_relaxed);
        }
        item_idx = simd_broadcast_first(item_idx);
        if (item_idx >= params.num_items) {
            break;
        }

        if (lane < NW) {
            sg.stack[0].covered[lane] = (lane < nw32) ? items[item_idx].covered[lane] : 0u;
            sg.stack[0].forb[lane] = (lane < cov_nw32) ? items[item_idx].forb[lane] : 0u;
        }
        if (lane < 22u) {
            sg.acc[lane] = items[item_idx].acc[lane];
        } else if (lane < 24u) {
            sg.acc[lane] = 0u;
        }
        if (lane == 0u) {
            uint16_t raw_rho = items[item_idx].rho;
            sg.rho = ((uint32_t)raw_rho <= params.o3_len) ? raw_rho : (uint16_t)params.o3_len;
            sg.sigma = items[item_idx].sigma;
            sg.t1 = items[item_idx].t1;
            sg.tau = items[item_idx].tau;
            sg.t2 = items[item_idx].t2;
            sg.stack[0].rem = items[item_idx].rem;
            sg.stack[0].depth = items[item_idx].depth;
            sg.stack[0].branch_t = items[item_idx].branch_t;
            sg.stack[0].cand_pos = items[item_idx].cand_pos;
            sg.stack[0].top_ub_m1 = 0u;
            sg.stack[0].have_cap = 0u;
            sg.stack[0].need = 0u;
            sg.stack[0].sib_len = 0u;
            sg.stack[0].sib_slack = 0u;
        }
        simdgroup_barrier(mem_flags::mem_threadgroup);
        if ((params.gpu_flags & 128u) != 0u) {
            build_rank_less_mask<NW>(coverers_flat, coverers_off, sg.t1, sg.sigma, half_p, lane, sg.sigma_less);
        }
        if ((params.gpu_flags & 8388608u) != 0u) {
            build_rank_less_mask<NW>(coverers_flat, coverers_off, sg.t2, sg.tau, half_p, lane, sg.tau_less);
        }

        int sp = 0;
        uint32_t iters = 0u;
        const uint32_t rho_lim = (uint32_t)sg.rho;
        bool w_warm = false;
        uint16_t act_v[NW];
        int32_t g_loc[NW];
        uint32_t n_groups = 0u;
        uint32_t alive_na = 0u;
        bool inh_ready = false;
        bool inh_o3_dirty = false;
        uint32_t inh_sum_w = 0u;
        uint32_t inh_tot_g = 0u;
        uint32_t inh_kth_g = 0u;
        uint32_t inh_used_g = 0u;
        uint32_t inh_bitonic_gn = 0u;
        bool inh_have_bgn = false;

        while (sp >= 0) {
            threadgroup StackFrame<NW> &F = sg.stack[sp];
            const bool fresh = (F.branch_t == 0xFFFFu);

            if (fresh) {
                uint32_t do_spill_u = 0u;
                if (lane == 0u) {
                    bool spill = (iters >= params.step_budget);
                    if (!spill && (tight_limits || (iters & 15u) == 0u)) {
                        uint32_t cur_leaves = atomic_load_explicit(&ctrl[1], memory_order_relaxed);
                        uint32_t cur_ov = atomic_load_explicit(&ctrl[2], memory_order_relaxed);
                        if (cur_leaves + leaf_margin >= params.max_leaves
                            || cur_ov + ov_margin >= params.max_overflow) {
                            spill = true;
                        }
                    }
                    do_spill_u = spill ? 1u : 0u;
                }
                do_spill_u = simd_broadcast_first(do_spill_u);
                if (do_spill_u != 0u) {
                    if (lane == 0u) {
                        uint32_t live_cnt = 0u;
                        for (int k = 0; k <= sp; k++) {
                            if (sg.stack[k].sib_len > 0u && sg.stack[k].cand_pos >= sg.stack[k].sib_len) {
                                continue;
                            }
                            live_cnt += 1u;
                        }
                        if (live_cnt > 0u) {
                            uint32_t base_ov = atomic_fetch_add_explicit(&ctrl[2], live_cnt, memory_order_relaxed);
                            uint32_t out_i = 0u;
                            for (int k = 0; k <= sp; k++) {
                                if (sg.stack[k].sib_len > 0u && sg.stack[k].cand_pos >= sg.stack[k].sib_len) {
                                    continue;
                                }
                                uint32_t dst = base_ov + out_i;
                                out_i += 1u;
                                if (dst < params.max_overflow) {
                                    for (uint32_t w = 0; w < NW; w++) {
                                        overflow_out[dst].covered[w] = sg.stack[k].covered[w];
                                        overflow_out[dst].forb[w] = sg.stack[k].forb[w];
                                    }
                                    uint32_t kd = (uint32_t)sg.stack[k].depth;
                                    for (uint32_t i = 0; i < 22u; i++) {
                                        overflow_out[dst].acc[i] = (i < kd) ? sg.acc[i] : 0u;
                                    }
                                    overflow_out[dst].tau = sg.tau;
                                    overflow_out[dst].t2 = sg.t2;
                                    overflow_out[dst].rem = sg.stack[k].rem;
                                    overflow_out[dst].depth = sg.stack[k].depth;
                                    overflow_out[dst].branch_t = 0xFFFFu;
                                    overflow_out[dst].cand_pos = 0u;
                                    overflow_out[dst].rho = sg.rho;
                                    overflow_out[dst].sigma = sg.sigma;
                                    overflow_out[dst].t1 = sg.t1;
                                    overflow_out[dst]._pad = 0u;
                                }
                            }
                        }
                    }
                    simdgroup_barrier(mem_flags::mem_threadgroup);
                    sp = -1;
                    break;
                }
                local_nodes += 1;
                iters += 1u;

                bool pre_r0_ok = false;
                bool pre_r0_del = false;
                bool pre_prune_node = false;
                bool forced_in_up = false;
                uint16_t act_v[NW];
                uint32_t n_groups = 0u;
                uint32_t alive_na = 0u;
                int32_t g_loc[NW];
                uint32_t uc[NW];
                uint32_t pre_used_g = 0u;
                uint32_t pre_sum_w = 0u;
                uint32_t pre_tot_g = 0u;
                uint32_t pre_kth_g = 0u;
                uint32_t pre_top0_g = 0u;
                uint32_t pre_bitonic_gn = 0u;
                bool pre_have_bitonic_gn = false;
                if (w_warm && (params.gpu_flags & 4096u) != 0u
                    && params.use_wgain >= 3u
                    && F.rem >= params.wgain_min_rem && F.rem >= 2u) {
                    if (lane < NW) {
                        sg.uncov[lane] = (lane < nw32) ? (full_word(half_p, lane) & ~F.covered[lane]) : 0u;
                    }
                    simdgroup_barrier(mem_flags::mem_threadgroup);
                    bool pre_any_uc = false;
                    uint32_t my_pre_sum = 0u;
                    #pragma unroll
                    for (uint32_t k = 0; k < NW; k++) {
                        uint32_t ukw = sg.uncov[k];
                        uc[k] = ukw;
                        if (ukw != 0u) {
                            pre_any_uc = true;
                            uint32_t t = lane + (k << 5);
                            if (t < half_p && ((ukw >> lane) & 1u) != 0u) {
                                my_pre_sum += (uint32_t)sg.w[t];
                            }
                        }
                    }
                    if (pre_any_uc) {
                        pre_sum_w = simd_sum(my_pre_sum);
                        uint32_t pre_na = compact_active_runners<NW, MAX_H, CountT>(
                            F.forb, half_p, lane, sg, act_v
                        );
                        if (pre_na < (uint32_t)F.rem) {
                            pre_prune_node = true;
                        } else {
                            alive_na = pre_na;
                            n_groups = (pre_na + 31u) >> 5;
                            for (uint32_t g = 0u; g < n_groups; g++) {
                                uint32_t v = (uint32_t)act_v[g];
                                int32_t gv = 0;
                                if (v != 0u) {
                                    #pragma unroll
                                    for (uint32_t w = 0u; w < NW; w++) {
                                        uint32_t uw = uc[w];
                                        if (uw == 0u) continue;
                                        uint32_t bits = masks_soa[w * MAX_H + v] & uw;
                                        uint32_t base_t = w << 5;
                                        while (bits != 0u) {
                                            uint32_t b = ctz(bits);
                                            bits &= (bits - 1u);
                                            gv += (int32_t)sg.w[base_t + b];
                                        }
                                    }
                                }
                                g_loc[g] = gv;
                            }
                            if (n_groups == 1u) {
                                uint32_t v0 = (uint32_t)act_v[0];
                                uint32_t key = (v0 != 0u && g_loc[0] > 0) ? (((uint32_t)g_loc[0] << 10) | v0) : 0u;
                                uint32_t sorted = simd_bitonic_sort_desc_32(key, lane);
                                uint32_t sg_val = sorted >> 10;
                                if (lane < (uint32_t)F.rem && lane < 16u) {
                                    sg.top_v[lane] = (sg_val > 0u) ? (uint16_t)(sorted & 1023u) : 0u;
                                }
                                pre_tot_g = simd_sum((lane < (uint32_t)F.rem) ? sg_val : 0u);
                                pre_top0_g = simd_broadcast_first(sg_val);
                                pre_kth_g = simd_broadcast(sg_val, (ushort)(F.rem - 1u));
                                pre_bitonic_gn = simd_broadcast(sg_val, (ushort)F.rem);
                                pre_have_bitonic_gn = true;
                            } else {
                                uint32_t used_pg = 0u;
                                for (uint32_t r = 0u; r < F.rem; r++) {
                                    uint32_t my_best = 0u;
                                    for (uint32_t g = 0u; g < n_groups; g++) {
                                        if (act_v[g] != 0u && ((used_pg >> g) & 1u) == 0u && g_loc[g] > 0) {
                                            uint32_t key = ((uint32_t)g_loc[g] << 9) | (g << 5) | lane;
                                            if (key > my_best) my_best = key;
                                        }
                                    }
                                    uint32_t g_best = simd_max(my_best);
                                    uint32_t g_val = g_best >> 9;
                                    if (r == 0u) pre_top0_g = g_val;
                                    if (g_val == 0u) {
                                        if (lane == 0u && r < 16u) sg.top_v[r] = 0u;
                                        pre_kth_g = 0u;
                                        break;
                                    }
                                    uint32_t best_g = (g_best >> 5) & 15u;
                                    uint32_t best_lane = g_best & 31u;
                                    uint32_t best_v = (uint32_t)simd_shuffle(act_v[best_g], (ushort)best_lane);
                                    if (lane == 0u && r < 16u) sg.top_v[r] = (uint16_t)best_v;
                                    if (lane == best_lane) {
                                        used_pg |= (1u << best_g);
                                    }
                                    pre_tot_g += g_val;
                                    pre_kth_g = g_val;
                                }
                                pre_used_g = used_pg;
                            }
                            simdgroup_barrier(mem_flags::mem_threadgroup);
                            if (pre_tot_g < pre_sum_w) {
                                pre_prune_node = true;
                            } else {
                                uint32_t ub_m1 = pre_tot_g - pre_kth_g;
                                uint32_t pre_del_tot = 0u;
                                for (uint32_t g = 0u; g < n_groups; g++) {
                                    uint32_t v = (uint32_t)act_v[g];
                                    uint32_t gvk = (uint32_t)max(0, g_loc[g]);
                                    bool del_here = (v != 0u)
                                        && gvk < pre_kth_g
                                        && (gvk + ub_m1 < pre_sum_w);
                                    uint32_t dcnt = simd_sum(del_here ? 1u : 0u);
                                    if (dcnt != 0u) {
                                        pre_del_tot += dcnt;
                                        if (del_here) {
                                            act_v[g] = 0u;
                                            g_loc[g] = 0;
                                        }
                                    }
                                }
                                if (pre_del_tot != 0u) {
                                    pre_r0_del = true;
                                    alive_na = (alive_na > pre_del_tot) ? (alive_na - pre_del_tot) : 0u;
                                    if (alive_na < (uint32_t)F.rem) {
                                        pre_prune_node = true;
                                    } else {
                                        if (params.wgain_rounds > 1u && n_groups >= 2u
                                            && alive_na <= ((n_groups - 1u) << 5) && pre_top0_g <= 65535u) {
                                            n_groups = recompact_act_v_and_g<NW, MAX_H, CountT>(
                                                n_groups, lane, sg, act_v, g_loc
                                            );
                                        } else {
                                            while (n_groups > 0u && simd_or((uint32_t)act_v[n_groups - 1u]) == 0u) {
                                                n_groups -= 1u;
                                            }
                                        }
                                        flush_act_v_to_forb<NW>(act_v, n_groups, half_p, lane, F.forb);
                                        pre_r0_ok = true;
                                    }
                                } else {
                                    pre_r0_ok = true;
                                }
                            }
                        }
                    }
                }
                if (pre_prune_node) {
                    local_prunes += 1;
                    sp -= 1;
                    continue;
                }

                bool pruned_in_up = false;
                uint32_t casc = 0u;
                for (;;) {
                    uint32_t min_deg = 0xFFFFu;
                    for (;;) {
                        if (lane < NW) {
                            sg.uncov[lane] = (lane < nw32) ? (full_word(half_p, lane) & ~F.covered[lane]) : 0u;
                        }
                        simdgroup_barrier(mem_flags::mem_threadgroup);

                        bool any_uncov = false;
                        #pragma unroll
                        for (uint32_t w = 0; w < NW; w++) {
                            if (sg.uncov[w] != 0u) { any_uncov = true; break; }
                        }

                        if (F.rem == 0u) {
                            if (!any_uncov && lane == 0u) {
                                emit_leaf(sg.acc, n, 0u, n, params.max_leaves, leaves_out, ctrl);
                            }
                            pruned_in_up = true;
                            break;
                        }

                        if (F.rem == 1u) {
                            if (!any_uncov) {
                                #pragma unroll
                                for (uint32_t k = 0; k < NW; k++) {
                                    uint32_t forb_k = F.forb[k];
                                    uint32_t v = lane + (k << 5);
                                    if (v >= 1u && v <= half_p && ((forb_k >> lane) & 1u) == 0u) {
                                        emit_leaf(sg.acc, n, v, F.depth, params.max_leaves, leaves_out, ctrl);
                                    }
                                }
                            } else {
                                uint32_t cand = 0u;
                                if (lane < NW) {
                                    uint32_t valid_v = full_word(half_p + 1u, lane);
                                    if (lane == 0u) valid_v &= ~1u;
                                    cand = valid_v & ~F.forb[lane];
                                }
                                #pragma unroll
                                for (uint32_t tw = 0u; tw < NW; tw++) {
                                    uint32_t bits = sg.uncov[tw];
                                    uint32_t base_t = tw << 5;
                                    while (bits != 0u) {
                                        uint32_t b = ctz(bits);
                                        bits &= (bits - 1u);
                                        if (lane < NW) {
                                            cand &= coverer_bits[(base_t + b) * NW + lane];
                                        }
                                        if (simd_or(cand) == 0u) break;
                                    }
                                    if (simd_or(cand) == 0u) break;
                                }
                                if (lane < NW) {
                                    uint32_t base_v = lane << 5;
                                    while (cand != 0u) {
                                        uint32_t b = ctz(cand);
                                        cand &= (cand - 1u);
                                        emit_leaf(sg.acc, n, base_v + b, F.depth, params.max_leaves, leaves_out, ctrl);
                                    }
                                }
                            }
                            pruned_in_up = true;
                            break;
                        }

                        if (!any_uncov) {
                            min_deg = 0xFFFFu;
                            break;
                        }

                        uint32_t g_pk = refresh_deg_and_min<NW, MAX_H, CountT>(
                            sg.uncov, F.forb, coverer_bits_soa, half_p, lane, sg.deg
                        );
                        min_deg = g_pk >> 10;
                        uint32_t t_min = g_pk & 1023u;

                        if (min_deg == 0u) {
                            local_prunes += 1;
                            pruned_in_up = true;
                            break;
                        }
                        if (min_deg == 1u && params.unit_prop != 0u) {
                            uint32_t off0 = coverers_off[t_min];
                            uint32_t off1 = coverers_off[t_min + 1u];
                            uint32_t my_v = 0xFFFFFFFFu;
                            for (uint32_t i = off0 + lane; i < off1; i += 32u) {
                                uint32_t v = (uint32_t)coverers_flat[i];
                                if (!bit_test(F.forb, v)) {
                                    if (v < my_v) my_v = v;
                                }
                            }
                            uint32_t v_forced = simd_min(my_v);
                            if (v_forced > half_p) {
                                local_prunes += 1;
                                pruned_in_up = true;
                                break;
                            }
                            if (lane < NW) {
                                F.covered[lane] |= masks[v_forced * NW + lane];
                            }
                            if (lane == 0u) {
                                sg.acc[F.depth] = (uint16_t)v_forced;
                                F.depth += 1;
                                F.rem -= 1;
                            }
                            forced_in_up = true;
                            simdgroup_barrier(mem_flags::mem_threadgroup);
                            apply_o3_forb<NW>(v_forced, rho_lim, params.p, half_p, params.p_barrett, o3_rfwd, o3_rinv, lane, F.forb);
                            if (apply_o4_cut_and_forb_bm<NW>(
                                    params,
                                    coverers_flat,
                                    coverers_off,
                                    inv_mod_p,
                                    sg.acc,
                                    sg.sigma,
                                    sg.t1,
                                    sg.sigma_less,
                                    (uint32_t)F.depth,
                                    v_forced,
                                    lane,
                                    F.forb
                                ) || apply_o5_cut_and_forb_bm<NW>(
                                    params,
                                    coverers_flat,
                                    coverers_off,
                                    inv_mod_p,
                                    sg.acc,
                                    sg.tau,
                                    sg.t2,
                                    sg.tau_less,
                                    (uint32_t)F.depth,
                                    v_forced,
                                    lane,
                                    F.forb
                                )) {
                                local_prunes += 1;
                                pruned_in_up = true;
                                break;
                            }
                            continue;
                        }
                        break;
                    }

                    simdgroup_barrier(mem_flags::mem_threadgroup);
                    if (pruned_in_up) {
                        break;
                    }

                    uint32_t need = 0u;
                    #pragma unroll
                    for (uint32_t w = 0; w < NW; w++) {
                        need += popcount(sg.uncov[w]);
                    }
                    if (need == 0u) {
                        if (lane == 0u) {
                            F.branch_t = 0xFFFEu;
                            F.cand_pos = 1u;
                            F.have_cap = 0u;
                        }
                        simdgroup_barrier(mem_flags::mem_threadgroup);
                        break;
                    }

                    #pragma unroll
                    for (uint32_t w = 0; w < NW; w++) {
                        uc[w] = sg.uncov[w];
                    }
                    const bool skip_unw_cap = ((params.gpu_flags & 32768u) != 0u)
                        && (params.use_wgain != 0u)
                        && (F.rem >= params.wgain_min_rem)
                        && (F.rem >= 2u);
                    if (skip_unw_cap) {
                        if (lane == 0u) {
                            F.top_ub_m1 = 0u;
                            F.have_cap = 0u;
                            F.need = (uint16_t)need;
                        }
                    } else {
                        uint32_t c_loc[NW];
                        #pragma unroll
                        for (uint32_t k = 0; k < NW; k++) {
                            uint32_t v = lane + (k << 5);
                            uint32_t forb_k = F.forb[k];
                            bool valid_v = (v >= 1u && v <= half_p);
                            bool avail_v = valid_v && (((forb_k >> lane) & 1u) == 0u);
                            uint32_t c = 0u;
                            if (avail_v) {
                                device const uint32_t *mv = masks + v * NW;
                                #pragma unroll
                                for (uint32_t w = 0; w < NW; w++) {
                                    if (uc[w] != 0u) c += popcount(mv[w] & uc[w]);
                                }
                            }
                            c_loc[k] = c;
                            if (valid_v) {
                                sg.cv[v] = (CountT)c;
                            }
                        }
                        simdgroup_barrier(mem_flags::mem_threadgroup);

                        uint32_t used_cv = 0u;
                        uint32_t tot_cv = 0u;
                        uint32_t kth_cv = 0u;
                        uint32_t top0_cv = 0u;
                        for (uint32_t r = 0; r < F.rem; r++) {
                            uint32_t my_best = 0u;
                            #pragma unroll
                            for (uint32_t k = 0; k < NW; k++) {
                                uint32_t v = lane + (k << 5);
                                if (v >= 1u && v <= half_p && ((used_cv >> k) & 1u) == 0u && c_loc[k] > 0u) {
                                    uint32_t key = (c_loc[k] << 10) | v;
                                    if (key > my_best) my_best = key;
                                }
                            }
                            uint32_t g_best = simd_max(my_best);
                            uint32_t c_val = g_best >> 10;
                            if (r == 0u) top0_cv = c_val;
                            if (c_val == 0u) { kth_cv = 0u; break; }
                            uint32_t best_v = g_best & 1023u;
                            if (lane == (best_v & 31u)) {
                                used_cv |= (1u << (best_v >> 5));
                            }
                            tot_cv += c_val;
                            kth_cv = c_val;
                        }
                        if (tot_cv < need) {
                            local_prunes += 1;
                            pruned_in_up = true;
                            break;
                        }
                        if (lane == 0u) {
                            F.top_ub_m1 = (uint16_t)(tot_cv - kth_cv);
                            F.have_cap = 1u;
                            F.need = (uint16_t)need;
                        }

                        // Unweighted Hunter-Worsley star overlap tightening (use_hw >= 1)
                        if (params.use_hw >= 1u
                            && !((params.gpu_flags & 8192u) != 0u && params.use_wgain != 0u && F.rem >= params.wgain_min_rem)
                            && F.rem >= 2u && (tot_cv - need) <= top0_cv) {
                        uint32_t slack = tot_cv - need;
                        uint32_t min_c = (kth_cv > slack) ? (kth_cv - slack) : 0u;
                        if (lane == 0u) sg.hw_m = 0u;
                        simdgroup_barrier(mem_flags::mem_threadgroup);
                        bool hw_overflow = false;
                        #pragma unroll
                        for (uint32_t k = 0; k < NW; k++) {
                            uint32_t v = lane + (k << 5);
                            bool qual = (v >= 1u && v <= half_p)
                                && (((F.forb[k] >> lane) & 1u) == 0u)
                                && (c_loc[k] >= min_c);
                            uint32_t off = simd_prefix_exclusive_sum(qual ? 1u : 0u);
                            uint32_t cnt = simd_sum(qual ? 1u : 0u);
                            uint32_t base_m = (uint32_t)sg.hw_m;
                            if (base_m + cnt > 48u) {
                                hw_overflow = true;
                                break;
                            }
                            if (qual) {
                                sg.hw_g[base_m + off] = c_loc[k];
                                sg.hw_v[base_m + off] = (uint16_t)v;
                            }
                            if (lane == 0u) sg.hw_m = (uint16_t)(base_m + cnt);
                            simdgroup_barrier(mem_flags::mem_threadgroup);
                        }
                        if (!hw_overflow) {
                            uint32_t m = (uint32_t)sg.hw_m;
                            if (m < F.rem) {
                                local_prunes += 1;
                                pruned_in_up = true;
                                break;
                            }
                            sort_hw_desc(sg, m, lane);
                            bool feasible = false;
                            for (uint32_t i = 0; i <= m - F.rem; i++) {
                                uint32_t c0 = sg.hw_g[i];
                                if (c0 >= need) { feasible = true; break; }
                                if (c0 + (F.rem - 1u) * sg.hw_g[i + 1u] < need) break;
                                uint32_t rem_need = need - c0;
                                uint32_t v0 = (uint32_t)sg.hw_v[i];
                                if (lane < NW) {
                                    sg.hw_m0[lane] = masks[v0 * NW + lane] & sg.uncov[lane];
                                }
                                simdgroup_barrier(mem_flags::mem_threadgroup);
                                uint32_t rc_loc[2] = {0u, 0u};
                                for (uint32_t chunk = 0; chunk < 2u; chunk++) {
                                    uint32_t j = (i + 1u) + lane + (chunk << 5);
                                    if (j < m) {
                                        uint32_t vj = (uint32_t)sg.hw_v[j];
                                        device const uint32_t *mvj = masks + vj * NW;
                                        uint32_t ov = 0u;
                                        #pragma unroll
                                        for (uint32_t w = 0; w < NW; w++) {
                                            ov += popcount(sg.hw_m0[w] & mvj[w]);
                                        }
                                        rc_loc[chunk] = sg.hw_g[j] - ov;
                                    }
                                }
                                uint32_t used_rc = 0u;
                                uint32_t res_sum = 0u;
                                for (uint32_t r = 0; r < F.rem - 1u; r++) {
                                    uint32_t mb = 0u;
                                    for (uint32_t c = 0; c < 2u; c++) {
                                        uint32_t j = (i + 1u) + lane + (c << 5);
                                        if (j < m && ((used_rc >> c) & 1u) == 0u) {
                                            uint32_t ky = (rc_loc[c] << 10) | j;
                                            if (ky > mb) mb = ky;
                                        }
                                    }
                                    uint32_t gb = simd_max(mb);
                                    uint32_t rv = gb >> 10;
                                    if (rv == 0u) break;
                                    uint32_t jbest = gb & 1023u;
                                    uint32_t rpos = jbest - (i + 1u);
                                    if (lane == (rpos & 31u)) used_rc |= (1u << (rpos >> 5));
                                    res_sum += rv;
                                }
                                if (res_sum >= rem_need) { feasible = true; break; }
                            }
                            if (!feasible) {
                                local_prunes += 1;
                                pruned_in_up = true;
                                break;
                            }
                        }
                        }
                    }

                    // Multi-round weighted-gain InvDeg/InvDegSq/Subgrad `(B)/(E)` + weighted HW + HW-(E)
                    bool pruned_dual = false;
                    bool any_del_total = false;
                    bool wg_ran_here = false;
                    uint32_t sum_w = 0u;
                    uint32_t tot_g = 0u;
                    uint32_t kth_g = 0u;
                    uint32_t top0_g = 0u;
                    uint32_t last_used_g = 0u;
                    uint32_t bitonic_g_next = 0u;
                    bool have_bitonic_gn = false;
                    if (params.use_wgain != 0u && F.rem >= params.wgain_min_rem && F.rem >= 2u) {
                        wg_ran_here = true;
                        const uint32_t max_wr = max(1u, params.wgain_rounds);
                        const uint32_t node_max_wr = ((params.gpu_flags & 32u) != 0u)
                            ? (((uint32_t)F.rem <= 3u)
                                ? min(max_wr, 2u)
                                : (((uint32_t)F.rem == 4u) ? min(max_wr, 4u) : max_wr))
                            : max_wr;
                        const bool use_warm_stack = (params.use_wgain >= 3u) && ((params.gpu_flags & 1024u) != 0u);
                        const bool use_w0_64 = (params.use_wgain >= 3u) && ((params.gpu_flags & 16384u) != 0u);
                        const bool sq_init = (params.use_wgain == 2u || params.use_wgain == 4u);
                        const uint32_t w_cap_hard = use_w0_64 ? 1024u : 8192u;
                        const uint32_t mw_lim = use_w0_64 ? 512u : 4096u;
                        bool did_warm_r0 = false;
                        bool reset_cold_next = false;
                        bool loop_del_dirty = false;
                        uint32_t best_gap = 0xFFFFFFFFu;
                        uint32_t stall_cnt = 0u;
                        uint32_t start_wr = 0u;
                        if (pre_r0_ok && !forced_in_up && casc == 0u) {
                            sum_w = pre_sum_w;
                            tot_g = pre_tot_g;
                            kth_g = pre_kth_g;
                            top0_g = pre_top0_g;
                            last_used_g = pre_used_g;
                            bitonic_g_next = pre_bitonic_gn;
                            have_bitonic_gn = pre_have_bitonic_gn;
                            if (pre_r0_del) {
                                any_del_total = true;
                                best_gap = ((tot_g - sum_w) << 10) / max(1u, sum_w);
                                start_wr = 1u;
                            } else if (tot_g > sum_w + (sum_w >> 1)) {
                                uint32_t eff_max_wr0 = ((params.gpu_flags & 8u) != 0u && (uint32_t)F.rem <= 3u)
                                    ? min(node_max_wr, 4u)
                                    : node_max_wr;
                                if (1u < eff_max_wr0) {
                                    reset_cold_next = true;
                                    start_wr = 1u;
                                } else {
                                    start_wr = node_max_wr;
                                }
                            } else {
                                best_gap = ((tot_g - sum_w) << 10) / max(1u, sum_w);
                                start_wr = 1u;
                            }
                        } else {
                            uint32_t na_init = compact_active_runners<NW, MAX_H, CountT>(
                                F.forb, half_p, lane, sg, act_v
                            );
                            if (na_init < (uint32_t)F.rem) {
                                pruned_dual = true;
                                start_wr = node_max_wr;
                            } else {
                                alive_na = na_init;
                                n_groups = (na_init + 31u) >> 5;
                            }
                        }
                        for (uint32_t wr = start_wr; wr < node_max_wr; wr++) {
                            bool do_full_eval = false;
                            uint32_t ch[NW];
                            if (wr == 0u || params.use_wgain <= 2u || reset_cold_next) {
                                do_full_eval = true;
                                uint32_t my_sum_w = 0u;
                                if (reset_cold_next) {
                                    #pragma unroll
                                    for (uint32_t k = 0; k < NW; k++) {
                                        if (uc[k] != 0u) {
                                            uint32_t t = lane + (k << 5);
                                            if (t < half_p && ((uc[k] >> lane) & 1u) != 0u) {
                                                uint32_t wt;
                                                if (use_w0_64) {
                                                    wt = 64u;
                                                } else {
                                                    wt = (uint32_t)inv4096[(uint32_t)sg.deg[t]];
                                                    if (sq_init) wt = max(1u, (wt * wt) >> 12);
                                                }
                                                sg.w[t] = (uint16_t)wt;
                                                my_sum_w += wt;
                                            }
                                        }
                                    }
                                    reset_cold_next = false;
                                } else if (use_warm_stack && wr == 0u) {
                                    if (!w_warm) {
                                        const uint16_t cov_base = use_w0_64 ? 64u : (sq_init ? 16u : 128u);
                                        #pragma unroll
                                        for (uint32_t k = 0; k < NW; k++) {
                                            uint32_t t = lane + (k << 5);
                                            if (t < half_p) {
                                                if (((uc[k] >> lane) & 1u) != 0u) {
                                                    uint32_t wt;
                                                    if (use_w0_64) {
                                                        wt = 64u;
                                                    } else {
                                                        wt = (uint32_t)inv4096[(uint32_t)sg.deg[t]];
                                                        if (sq_init) wt = max(1u, (wt * wt) >> 12);
                                                    }
                                                    sg.w[t] = (uint16_t)wt;
                                                    my_sum_w += wt;
                                                } else {
                                                    sg.w[t] = cov_base;
                                                }
                                            }
                                        }
                                        w_warm = true;
                                    } else {
                                        #pragma unroll
                                        for (uint32_t k = 0; k < NW; k++) {
                                            if (uc[k] != 0u) {
                                                uint32_t t = lane + (k << 5);
                                                if (t < half_p && ((uc[k] >> lane) & 1u) != 0u) {
                                                    uint32_t wt = max(1u, (uint32_t)sg.w[t]);
                                                    sg.w[t] = (uint16_t)wt;
                                                    my_sum_w += wt;
                                                }
                                            }
                                        }
                                        did_warm_r0 = true;
                                    }
                                } else {
                                    bool keep_casc = (wr == 0u) && (params.use_wgain >= 3u)
                                        && ((params.gpu_flags & 64u) != 0u)
                                        && (casc > 0u);
                                    #pragma unroll
                                    for (uint32_t k = 0; k < NW; k++) {
                                        if (uc[k] != 0u) {
                                            uint32_t t = lane + (k << 5);
                                            if (t < half_p && ((uc[k] >> lane) & 1u) != 0u) {
                                                uint32_t wt;
                                                if (keep_casc) {
                                                    wt = max(1u, (uint32_t)sg.w[t]);
                                                } else if (use_w0_64) {
                                                    wt = 64u;
                                                } else {
                                                    wt = (uint32_t)inv4096[(uint32_t)sg.deg[t]];
                                                    if (sq_init) wt = max(1u, (wt * wt) >> 12);
                                                }
                                                sg.w[t] = (uint16_t)wt;
                                                my_sum_w += wt;
                                            }
                                        }
                                    }
                                }
                                sum_w = simd_sum(my_sum_w);
                                simdgroup_barrier(mem_flags::mem_threadgroup);
                            } else {
                                // Bit-parallel once/multi/ge3 across all NW words in 1 SIMD pass
                                uint32_t my_once = 0u;
                                uint32_t my_multi = 0u;
                                uint32_t my_ge3 = 0u;
                                if (lane < NW) {
                                    uint32_t ntop = min((uint32_t)F.rem, 16u);
                                    for (uint32_t r = 0u; r < ntop; r++) {
                                        uint32_t tv = (uint32_t)sg.top_v[r];
                                        if (tv > 0u) {
                                            uint32_t m = masks[tv * NW + lane];
                                            my_ge3 |= (my_multi & m);
                                            my_multi |= (my_once & m);
                                            my_once |= m;
                                        }
                                    }
                                }
                                uint32_t base_sh = 1u + (wr >> 1);
                                uint32_t sh = (((params.gpu_flags & 65536u) != 0u) && best_gap < 64u)
                                    ? min(base_sh + 1u, 4u)
                                    : min(base_sh, 4u);
                                uint32_t my_mw = 0u;
                                int32_t my_dsum = 0;
                                #pragma unroll
                                for (uint32_t tw = 0; tw < NW; tw++) {
                                    uint32_t ow = simd_shuffle(my_once, (ushort)tw);
                                    uint32_t mw = simd_shuffle(my_multi, (ushort)tw);
                                    uint32_t g3 = simd_shuffle(my_ge3, (ushort)tw);
                                    uint32_t zw = uc[tw] & ~ow;
                                    uint32_t mmw = uc[tw] & mw;
                                    uint32_t ch_tw = zw | mmw;
                                    ch[tw] = ch_tw;
                                    if (((ch_tw >> lane) & 1u) != 0u) {
                                        uint32_t t = lane + (tw << 5);
                                        uint32_t old_wt = max(1u, (uint32_t)sg.w[t]);
                                        uint32_t new_wt = old_wt;
                                        if (((zw >> lane) & 1u) != 0u) {
                                            new_wt = min(old_wt + max(1u, old_wt >> sh), w_cap_hard);
                                        } else {
                                            uint32_t d1 = old_wt >> (sh + 1u);
                                            uint32_t dec = d1 + ((((g3 >> lane) & 1u) != 0u) ? d1 : 0u);
                                            new_wt = (old_wt > dec + 1u) ? (old_wt - dec) : 1u;
                                        }
                                        sg.w[t] = (uint16_t)new_wt;
                                        int32_t dwt = (int32_t)new_wt - (int32_t)old_wt;
                                        sg.dw[t] = (int16_t)dwt;
                                        my_dsum += dwt;
                                        if (new_wt > my_mw) my_mw = new_wt;
                                    }
                                }
                                uint32_t g_mw = simd_max(my_mw);
                                if (g_mw > mw_lim) {
                                    do_full_eval = true;
                                    uint32_t my_sum_w = 0u;
                                    if (use_warm_stack) {
                                        #pragma unroll
                                        for (uint32_t tw = 0; tw < NW; tw++) {
                                            uint32_t t = lane + (tw << 5);
                                            if (t < half_p) {
                                                uint32_t wt = max(1u, ((uint32_t)sg.w[t]) >> 1);
                                                sg.w[t] = (uint16_t)wt;
                                                if (((uc[tw] >> lane) & 1u) != 0u) {
                                                    my_sum_w += wt;
                                                }
                                            }
                                        }
                                    } else {
                                        #pragma unroll
                                        for (uint32_t tw = 0; tw < NW; tw++) {
                                            if (uc[tw] != 0u && ((uc[tw] >> lane) & 1u) != 0u) {
                                                uint32_t t = lane + (tw << 5);
                                                uint32_t wt = max(1u, ((uint32_t)sg.w[t]) >> 1);
                                                sg.w[t] = (uint16_t)wt;
                                                my_sum_w += wt;
                                            }
                                        }
                                    }
                                    sum_w = simd_sum(my_sum_w);
                                } else {
                                    sum_w = (uint32_t)((int32_t)sum_w + simd_sum(my_dsum));
                                }
                                simdgroup_barrier(mem_flags::mem_threadgroup);
                            }

                            if (do_full_eval) {
                                for (uint32_t g = 0u; g < n_groups; g++) {
                                    uint32_t v = (uint32_t)act_v[g];
                                    int32_t gv = 0;
                                    if (v != 0u) {
                                        #pragma unroll
                                        for (uint32_t w = 0u; w < NW; w++) {
                                            uint32_t uw = uc[w];
                                            if (uw == 0u) continue;
                                            uint32_t bits = masks_soa[w * MAX_H + v] & uw;
                                            uint32_t base_t = w << 5;
                                            while (bits != 0u) {
                                                uint32_t b = ctz(bits);
                                                bits &= (bits - 1u);
                                                gv += (int32_t)sg.w[base_t + b];
                                            }
                                        }
                                    }
                                    g_loc[g] = gv;
                                }
                            } else {
                                for (uint32_t g = 0u; g < n_groups; g++) {
                                    uint32_t v = (uint32_t)act_v[g];
                                    if (v == 0u) continue;
                                    int32_t dg = 0;
                                    #pragma unroll
                                    for (uint32_t w = 0u; w < NW; w++) {
                                        uint32_t cw = ch[w];
                                        if (cw == 0u) continue;
                                        uint32_t bits = masks_soa[w * MAX_H + v] & cw;
                                        uint32_t base_t = w << 5;
                                        while (bits != 0u) {
                                            uint32_t b = ctz(bits);
                                            bits &= (bits - 1u);
                                            dg += (int32_t)sg.dw[base_t + b];
                                        }
                                    }
                                    g_loc[g] += dg;
                                }
                            }

                            if (n_groups == 1u) {
                                uint32_t v0 = (uint32_t)act_v[0];
                                uint32_t key = (v0 != 0u && g_loc[0] > 0) ? (((uint32_t)g_loc[0] << 10) | v0) : 0u;
                                uint32_t sorted = simd_bitonic_sort_desc_32(key, lane);
                                uint32_t sg_val = sorted >> 10;
                                if (lane < (uint32_t)F.rem && lane < 16u) {
                                    sg.top_v[lane] = (sg_val > 0u) ? (uint16_t)(sorted & 1023u) : 0u;
                                }
                                tot_g = simd_sum((lane < (uint32_t)F.rem) ? sg_val : 0u);
                                top0_g = simd_broadcast_first(sg_val);
                                kth_g = simd_broadcast(sg_val, (ushort)(F.rem - 1u));
                                bitonic_g_next = simd_broadcast(sg_val, (ushort)F.rem);
                                have_bitonic_gn = true;
                            } else {
                                uint32_t used_g = 0u;
                                tot_g = 0u;
                                kth_g = 0u;
                                top0_g = 0u;
                                for (uint32_t r = 0; r < F.rem; r++) {
                                    uint32_t my_best = 0u;
                                    for (uint32_t g = 0u; g < n_groups; g++) {
                                        if (act_v[g] != 0u && ((used_g >> g) & 1u) == 0u && g_loc[g] > 0) {
                                            uint32_t key = ((uint32_t)g_loc[g] << 9) | (g << 5) | lane;
                                            if (key > my_best) my_best = key;
                                        }
                                    }
                                    uint32_t g_best = simd_max(my_best);
                                    uint32_t g_val = g_best >> 9;
                                    if (r == 0u) top0_g = g_val;
                                    if (g_val == 0u) {
                                        if (lane == 0u && r < 16u) sg.top_v[r] = 0u;
                                        kth_g = 0u;
                                        break;
                                    }
                                    uint32_t best_g = (g_best >> 5) & 15u;
                                    uint32_t best_lane = g_best & 31u;
                                    uint32_t best_v = (uint32_t)simd_shuffle(act_v[best_g], (ushort)best_lane);
                                    if (lane == 0u && r < 16u) sg.top_v[r] = (uint16_t)best_v;
                                    if (lane == best_lane) {
                                        used_g |= (1u << best_g);
                                    }
                                    tot_g += g_val;
                                    kth_g = g_val;
                                    if (tot_g + ((uint32_t)F.rem - 1u - r) * g_val < sum_w) {
                                        tot_g = 0u;
                                        break;
                                    }
                                }
                                last_used_g = used_g;
                                have_bitonic_gn = false;
                            }
                            simdgroup_barrier(mem_flags::mem_threadgroup);
                            if (tot_g < sum_w) {
                                pruned_dual = true;
                                break;
                            }

                            // (E) deletions in registers only (defer F.forb flush + refresh_deg_and_min until after wgain loop!)
                            uint32_t ub_m1 = tot_g - kth_g;
                            uint32_t round_del_cnt = 0u;
                            for (uint32_t g = 0u; g < n_groups; g++) {
                                uint32_t v = (uint32_t)act_v[g];
                                uint32_t gvk = (uint32_t)max(0, g_loc[g]);
                                bool del_here = (v != 0u)
                                    && gvk < kth_g
                                    && (gvk + ub_m1 < sum_w);
                                uint32_t dcnt = simd_sum(del_here ? 1u : 0u);
                                if (dcnt != 0u) {
                                    round_del_cnt += dcnt;
                                    if (del_here) {
                                        act_v[g] = 0u;
                                        g_loc[g] = 0;
                                    }
                                }
                            }
                            bool any_del = (round_del_cnt != 0u);
                            if (any_del) {
                                any_del_total = true;
                                loop_del_dirty = true;
                                alive_na = (alive_na > round_del_cnt) ? (alive_na - round_del_cnt) : 0u;
                                if (alive_na < (uint32_t)F.rem) {
                                    pruned_dual = true;
                                    break;
                                }
                            }
                            uint32_t eff_max_wr = ((params.gpu_flags & 8u) != 0u && (uint32_t)F.rem <= 3u)
                                ? min(node_max_wr, 4u)
                                : node_max_wr;
                            if (wr == 0u && did_warm_r0 && !any_del && tot_g > sum_w + (sum_w >> 1) && (wr + 1u < eff_max_wr)) {
                                reset_cold_next = true;
                                best_gap = 0xFFFFFFFFu;
                                stall_cnt = 0u;
                                continue;
                            }
                            uint32_t gap = (uint32_t)(fast::divide((float)(tot_g - sum_w), (float)max(1u, sum_w)) * 1024.0f);
                            if (any_del) {
                                best_gap = gap;
                                stall_cnt = 0u;
                            } else if ((params.gpu_flags & (256u | 512u)) != 0u && params.use_wgain >= 3u) {
                                if (gap + 4u < best_gap) {
                                    best_gap = gap;
                                    stall_cnt = 0u;
                                } else {
                                    if (gap < best_gap) best_gap = gap;
                                    stall_cnt += 1u;
                                }
                                uint32_t max_stall = ((params.gpu_flags & 512u) != 0u) ? 3u : 2u;
                                if (stall_cnt >= max_stall) break;
                            } else {
                                if (gap < best_gap) best_gap = gap;
                            }
                            uint32_t slack = ((params.gpu_flags & 8u) != 0u)
                                ? ((wr == 0u) ? (sum_w >> 1) : ((wr == 1u) ? (sum_w >> 2) : (sum_w >> 3)))
                                : (sum_w >> 1);
                            bool cont_wr = (wr + 1u < eff_max_wr)
                                && (any_del || (params.use_wgain >= 3u && tot_g <= sum_w + slack));
                            if (!cont_wr) break;
                            if (any_del) {
                                if (n_groups >= 2u && alive_na <= ((n_groups - 1u) << 5) && top0_g <= 65535u) {
                                    n_groups = recompact_act_v_and_g<NW, MAX_H, CountT>(
                                        n_groups, lane, sg, act_v, g_loc
                                    );
                                } else {
                                    while (n_groups > 0u && simd_or((uint32_t)act_v[n_groups - 1u]) == 0u) {
                                        n_groups -= 1u;
                                    }
                                }
                            }
                        }

                        if (!pruned_dual) {
                            if (loop_del_dirty) {
                                flush_act_v_to_forb<NW>(act_v, n_groups, half_p, lane, F.forb);
                            }
                            if (any_del_total) {
                                min_deg = refresh_deg_and_min<NW, MAX_H, CountT>(
                                    sg.uncov, F.forb, coverer_bits_soa, half_p, lane, sg.deg
                                ) >> 10;
                                if (min_deg == 0u) {
                                    pruned_dual = true;
                                }
                            }
                        }

                        // Weighted HW tightening + HW-(E) prefix deletion (use_hw >= 2)
                        if (!pruned_dual && params.use_hw >= 2u && (tot_g - sum_w) <= top0_g) {
                            uint32_t min_g = (kth_g > (tot_g - sum_w)) ? (kth_g - (tot_g - sum_w)) : 0u;
                            if (lane == 0u) sg.hw_m = 0u;
                            simdgroup_barrier(mem_flags::mem_threadgroup);
                            bool hw_ov_w = false;
                            for (uint32_t g = 0u; g < n_groups; g++) {
                                uint32_t v = (uint32_t)act_v[g];
                                bool qual = (v != 0u) && ((uint32_t)max(0, g_loc[g]) >= min_g);
                                uint32_t off = simd_prefix_exclusive_sum(qual ? 1u : 0u);
                                uint32_t cnt = simd_sum(qual ? 1u : 0u);
                                uint32_t base_m = (uint32_t)sg.hw_m;
                                if (base_m + cnt > 48u) {
                                    hw_ov_w = true;
                                    break;
                                }
                                if (qual) {
                                    sg.hw_g[base_m + off] = (uint32_t)max(0, g_loc[g]);
                                    sg.hw_v[base_m + off] = (uint16_t)v;
                                }
                                if (lane == 0u) sg.hw_m = (uint16_t)(base_m + cnt);
                                simdgroup_barrier(mem_flags::mem_threadgroup);
                            }
                            if (!hw_ov_w) {
                                uint32_t m = (uint32_t)sg.hw_m;
                                if (m < F.rem) {
                                    pruned_dual = true;
                                } else {
                                    sort_hw_desc(sg, m, lane);
                                    bool feas_w = false;
                                    uint32_t feas_i = 0u;
                                    for (uint32_t i = 0; i <= m - F.rem; i++) {
                                        uint32_t g0 = sg.hw_g[i];
                                        if (g0 >= sum_w) { feas_w = true; feas_i = i; break; }
                                        if (g0 + (F.rem - 1u) * sg.hw_g[i + 1u] < sum_w) break;
                                        uint32_t rem_need_w = sum_w - g0;
                                        uint32_t v0 = (uint32_t)sg.hw_v[i];
                                        if (lane < NW) {
                                            sg.hw_m0[lane] = masks[v0 * NW + lane] & sg.uncov[lane];
                                        }
                                        simdgroup_barrier(mem_flags::mem_threadgroup);
                                        uint32_t rg_loc[2] = {0u, 0u};
                                        for (uint32_t chunk = 0; chunk < 2u; chunk++) {
                                            uint32_t j = (i + 1u) + lane + (chunk << 5);
                                            if (j < m) {
                                                uint32_t vj = (uint32_t)sg.hw_v[j];
                                                device const uint32_t *mvj = masks + vj * NW;
                                                uint32_t ov_w = 0u;
                                                #pragma unroll
                                                for (uint32_t w = 0; w < NW; w++) {
                                                    uint32_t bits = sg.hw_m0[w] & mvj[w];
                                                    while (bits != 0u) {
                                                        uint32_t bb = ctz(bits);
                                                        bits &= (bits - 1u);
                                                        ov_w += (uint32_t)sg.w[(w << 5) + bb];
                                                    }
                                                }
                                                rg_loc[chunk] = sg.hw_g[j] - ov_w;
                                            }
                                        }
                                        uint32_t used_rg = 0u;
                                        uint32_t res_w = 0u;
                                        for (uint32_t r = 0; r < F.rem - 1u; r++) {
                                            uint32_t mb = 0u;
                                            for (uint32_t c = 0; c < 2u; c++) {
                                                uint32_t j = (i + 1u) + lane + (c << 5);
                                                if (j < m && ((used_rg >> c) & 1u) == 0u) {
                                                    uint32_t ky = (rg_loc[c] << 10) | j;
                                                    if (ky > mb) mb = ky;
                                                }
                                            }
                                            uint32_t gb = simd_max(mb);
                                            uint32_t rv = gb >> 10;
                                            if (rv == 0u) break;
                                            uint32_t jbest = gb & 1023u;
                                            uint32_t rpos = jbest - (i + 1u);
                                            if (lane == (rpos & 31u)) used_rg |= (1u << (rpos >> 5));
                                            res_w += rv;
                                        }
                                        if (res_w >= rem_need_w) { feas_w = true; feas_i = i; break; }
                                    }
                                    if (!feas_w) {
                                        pruned_dual = true;
                                    } else if (feas_i > 0u && (params.gpu_flags & 2u) != 0u) {
                                        if (lane == 0u) {
                                            for (uint32_t hk = 0u; hk < feas_i; hk++) {
                                                bit_set(F.forb, (uint32_t)sg.hw_v[hk]);
                                            }
                                        }
                                        simdgroup_barrier(mem_flags::mem_threadgroup);
                                        any_del_total = true;
                                        min_deg = refresh_deg_and_min<NW, MAX_H, CountT>(
                                            sg.uncov, F.forb, coverer_bits_soa, half_p, lane, sg.deg
                                        ) >> 10;
                                        if (min_deg == 0u) pruned_dual = true;
                                    }
                                }
                            }
                        }

                        // Second-order weighted pairwise overlap (lb - 1)-core peeling (flags & 2048u, 0 extra TG bytes)
                        if (!pruned_dual && (params.gpu_flags & 2048u) != 0u && F.rem >= 2u && (tot_g - sum_w) <= top0_g) {
                            uint32_t my_ac = 0u;
                            for (uint32_t g = 0u; g < n_groups; g++) {
                                uint32_t v = (uint32_t)act_v[g];
                                if (v != 0u && !bit_test(F.forb, v)) {
                                    my_ac += 1u;
                                }
                            }
                            uint32_t m_all = simd_sum(my_ac);
                            if (m_all >= 2u && m_all <= 32u) {
                                if (lane == 0u) sg.hw_m = 0u;
                                simdgroup_barrier(mem_flags::mem_threadgroup);
                                for (uint32_t g = 0u; g < n_groups; g++) {
                                    uint32_t v = (uint32_t)act_v[g];
                                    bool qual = (v != 0u) && !bit_test(F.forb, v);
                                    uint32_t off = simd_prefix_exclusive_sum(qual ? 1u : 0u);
                                    uint32_t cnt = simd_sum(qual ? 1u : 0u);
                                    uint32_t base_m = (uint32_t)sg.hw_m;
                                    if (qual) {
                                        sg.hw_g[base_m + off] = (uint32_t)max(0, g_loc[g]);
                                        sg.hw_v[base_m + off] = (uint16_t)v;
                                    }
                                    if (lane == 0u) sg.hw_m = (uint16_t)(base_m + cnt);
                                    simdgroup_barrier(mem_flags::mem_threadgroup);
                                }
                                sort_hw_desc(sg, m_all, lane);
                                uint32_t q_eff = min(m_all, (uint32_t)F.rem);
                                uint32_t p_rem2 = q_eff - 2u;
                                uint32_t my_g = (lane < m_all) ? sg.hw_g[lane] : 0u;
                                uint32_t pfx = simd_prefix_inclusive_sum(my_g);
                                uint32_t lb = simd_min((lane < m_all && pfx >= sum_w) ? (lane + 1u) : 64u);
                                if (lb > (uint32_t)F.rem || lb > m_all) {
                                    pruned_dual = true;
                                } else if (lb >= 2u) {
                                    uint32_t s0 = (p_rem2 == 0u) ? 0u : simd_broadcast(pfx, (ushort)(p_rem2 - 1u));
                                    uint32_t g_p = (p_rem2 < m_all) ? sg.hw_g[p_rem2] : 0u;
                                    uint32_t g_p1 = (p_rem2 + 1u < m_all) ? sg.hw_g[p_rem2 + 1u] : 0u;
                                    uint32_t my_adj = 0u;
                                    for (uint32_t i = 0u; i + 1u < m_all; i++) {
                                        uint32_t vi = (uint32_t)sg.hw_v[i];
                                        uint32_t gi = sg.hw_g[i];
                                        if (lane < NW) {
                                            sg.hw_m0[lane] = masks[vi * NW + lane] & sg.uncov[lane];
                                        }
                                        simdgroup_barrier(mem_flags::mem_threadgroup);
                                        bool compat_gt = false;
                                        if (lane > i && lane < m_all) {
                                            uint32_t gj = my_g;
                                            uint32_t top_rem2;
                                            if (i >= p_rem2) {
                                                top_rem2 = s0;
                                            } else if (lane > p_rem2) {
                                                top_rem2 = s0 - gi + g_p;
                                            } else if (lane == p_rem2) {
                                                top_rem2 = s0 - gi + g_p1;
                                            } else {
                                                top_rem2 = s0 - gi - gj + g_p + g_p1;
                                            }
                                            if (gi + top_rem2 >= sum_w) {
                                                compat_gt = true;
                                            } else {
                                                uint32_t vj = (uint32_t)sg.hw_v[lane];
                                                device const uint32_t *mvj = masks + vj * NW;
                                                uint32_t ov_w = 0u;
                                                #pragma unroll
                                                for (uint32_t w = 0; w < NW; w++) {
                                                    uint32_t bits = sg.hw_m0[w] & mvj[w];
                                                    while (bits != 0u) {
                                                        uint32_t bb = ctz(bits);
                                                        bits &= (bits - 1u);
                                                        ov_w += (uint32_t)sg.w[(w << 5) + bb];
                                                    }
                                                }
                                                compat_gt = (gi + gj + top_rem2 >= sum_w + ov_w);
                                            }
                                            if (compat_gt) my_adj |= (1u << i);
                                        }
                                        uint32_t hi_bits = simd_or(compat_gt ? (1u << lane) : 0u);
                                        if (lane == i) my_adj |= hi_bits;
                                        simdgroup_barrier(mem_flags::mem_threadgroup);
                                    }
                                    uint32_t init_alive = (m_all == 32u) ? 0xFFFFFFFFu : ((1u << m_all) - 1u);
                                    uint32_t alive = init_alive;
                                    uint32_t need_deg = lb - 1u;
                                    for (;;) {
                                        bool drop = (lane < m_all) && (((alive >> lane) & 1u) != 0u)
                                            && (popcount(my_adj & alive) < need_deg);
                                        uint32_t drop_mask = simd_or(drop ? (1u << lane) : 0u);
                                        if (drop_mask == 0u) break;
                                        alive &= ~drop_mask;
                                        if (popcount(alive) < lb) {
                                            pruned_dual = true;
                                            break;
                                        }
                                    }
                                    if (!pruned_dual) {
                                        uint32_t peeled = init_alive & ~alive;
                                        if (peeled != 0u) {
                                            if (lane == 0u) {
                                                uint32_t pm = peeled;
                                                while (pm != 0u) {
                                                    uint32_t bi = ctz(pm);
                                                    pm &= (pm - 1u);
                                                    bit_set(F.forb, (uint32_t)sg.hw_v[bi]);
                                                }
                                            }
                                            simdgroup_barrier(mem_flags::mem_threadgroup);
                                            any_del_total = true;
                                            min_deg = refresh_deg_and_min<NW, MAX_H, CountT>(
                                                sg.uncov, F.forb, coverer_bits_soa, half_p, lane, sg.deg
                                            ) >> 10;
                                            if (min_deg == 0u) pruned_dual = true;
                                        }
                                    }
                                }
                            }
                        }
                        if (!pruned_dual && skip_unw_cap && (params.gpu_flags & 1u) != 0u) {
                            for (uint32_t g = 0u; g < n_groups; g++) {
                                uint32_t v = (uint32_t)act_v[g];
                                if (v != 0u) {
                                    uint32_t gv = (uint32_t)max(0, g_loc[g]);
                                    uint32_t sc = (sizeof(CountT) == 1u)
                                        ? min(255u, (gv + 31u) >> 5)
                                        : min(65535u, gv);
                                    sg.cv[v] = (CountT)sc;
                                }
                            }
                            simdgroup_barrier(mem_flags::mem_threadgroup);
                        }
                    } else if (F.rem >= 3u) {
                        float my_lb = 0.0f;
                        #pragma unroll
                        for (uint32_t k = 0; k < NW; k++) {
                            uint32_t t = lane + (k << 5);
                            if (t < half_p && ((sg.uncov[k] >> lane) & 1u) != 0u) {
                                uint32_t off0 = coverers_off[t];
                                uint32_t off1 = coverers_off[t + 1u];
                                CountT mx = 0u;
                                for (uint32_t i = off0; i < off1; i++) {
                                    uint32_t v = (uint32_t)coverers_flat[i];
                                    CountT c = sg.cv[v];
                                    if (c > mx) mx = c;
                                }
                                if (mx == 0u) { my_lb = 1e9f; break; }
                                my_lb += 1.0f / (float)mx;
                            }
                        }
                        float total_lb = simd_sum(my_lb);
                        if (total_lb > (float)F.rem + 1e-4f) {
                            pruned_dual = true;
                        }
                    }

                    if (pruned_dual) {
                        local_prunes += 1;
                        pruned_in_up = true;
                        break;
                    }

                    if (any_del_total && min_deg == 1u && params.unit_prop != 0u
                        && (params.gpu_flags & 4u) != 0u && casc < 2u) {
                        casc += 1u;
                        continue;
                    }

                    uint32_t best_branch = 0xFFFFFFFFu;
                    const bool use_b4_cpu = (params.gpu_flags & 131072u) != 0u;
                    bool use_wt_tb = !use_b4_cpu && wg_ran_here && (params.use_wgain >= 3u) && (params.use_branch4 != 0u);
                    #pragma unroll
                    for (uint32_t k = 0; k < NW; k++) {
                        if (uc[k] == 0u) continue;
                        uint32_t t = lane + (k << 5);
                        if (t < half_p && ((sg.uncov[k] >> lane) & 1u) != 0u && (uint32_t)sg.deg[t] == min_deg) {
                            uint32_t sc = 0u;
                            if (use_wt_tb) {
                                sc = 4096u - min(4096u, (uint32_t)sg.w[t]);
                            } else if (!use_b4_cpu && params.use_branch4 != 0u) {
                                uint32_t off0 = coverers_off[t];
                                uint32_t off1 = coverers_off[t + 1u];
                                for (uint32_t i = off0; i < off1; i++) {
                                    uint32_t v = (uint32_t)coverers_flat[i];
                                    if (!bit_test(F.forb, v)) sc += (uint32_t)sg.cv[v];
                                }
                            }
                            uint32_t bk = (sc << 10) | t;
                            if (bk < best_branch) best_branch = bk;
                        }
                    }
                    uint32_t g_branch = simd_min(best_branch);
                    uint32_t chosen_bt = g_branch & 1023u;
                    if (lane == 0u) {
                        F.branch_t = (uint16_t)chosen_bt;
                        F.cand_pos = 0u;
                        F.sib_len = 0u;
                        F.sib_slack = 0u;
                    }
                    simdgroup_barrier(mem_flags::mem_threadgroup);

                    // Cache sorted siblings + O(1) sibling (B) drop bounds when min_deg <= 8
                    if (wg_ran_here && min_deg >= 1u && min_deg <= 8u && chosen_bt < half_p) {
                        uint32_t g_next = bitonic_g_next;
                        if (!have_bitonic_gn) {
                            uint32_t my_gn = 0u;
                            for (uint32_t g = 0u; g < n_groups; g++) {
                                uint32_t v = (uint32_t)act_v[g];
                                if (v != 0u
                                    && !bit_test(F.forb, v)
                                    && ((last_used_g >> g) & 1u) == 0u
                                    && g_loc[g] > 0) {
                                    uint32_t gv = (uint32_t)g_loc[g];
                                    if (gv > my_gn) my_gn = gv;
                                }
                            }
                            g_next = simd_max(my_gn);
                        }
                        if (lane == 0u) sg.hw_m = 0u;
                        simdgroup_barrier(mem_flags::mem_threadgroup);
                        const bool sib_wt_order = (params.gpu_flags & 262144u) != 0u;
                        const uint32_t bt_w = chosen_bt >> 5;
                        const uint32_t bt_b = chosen_bt & 31u;
                        device const uint32_t *ms_bt = masks_soa + bt_w * MAX_H;
                        for (uint32_t g = 0u; g < n_groups; g++) {
                            uint32_t v = (uint32_t)act_v[g];
                            bool is_cov = (v != 0u)
                                && !bit_test(F.forb, v)
                                && (((ms_bt[v] >> bt_b) & 1u) != 0u);
                            uint32_t off = simd_prefix_exclusive_sum(is_cov ? 1u : 0u);
                            uint32_t cnt = simd_sum(is_cov ? 1u : 0u);
                            uint32_t base_m = (uint32_t)sg.hw_m;
                            if (is_cov && (base_m + off) < 8u) {
                                uint32_t gv = (uint32_t)max(0, g_loc[g]);
                                uint32_t drop_s = (gv > g_next) ? min(65535u, gv - g_next) : 0u;
                                uint32_t key_s = gv;
                                if (!sib_wt_order) {
                                    uint32_t cvu = 0u;
                                    #pragma unroll
                                    for (uint32_t w = 0; w < NW; w++) {
                                        if (uc[w] != 0u) cvu += popcount(masks_soa[w * MAX_H + v] & uc[w]);
                                    }
                                    key_s = cvu;
                                }
                                F.sib_v[base_m + off] = (uint16_t)v;
                                F.sib_drop[base_m + off] = (uint16_t)drop_s;
                                sg.hw_g[base_m + off] = key_s;
                            }
                            if (lane == 0u) sg.hw_m = (uint16_t)min(8u, base_m + cnt);
                            simdgroup_barrier(mem_flags::mem_threadgroup);
                        }
                        if (lane == 0u) {
                            uint32_t m = (uint32_t)sg.hw_m;
                            for (uint32_t a = 1u; a < m; a++) {
                                uint32_t kk = sg.hw_g[a];
                                uint16_t kv = F.sib_v[a];
                                uint16_t kd = F.sib_drop[a];
                                int b = (int)a - 1;
                                while (b >= 0 && (sg.hw_g[b] < kk || (sg.hw_g[b] == kk && F.sib_v[b] < kv))) {
                                    sg.hw_g[b + 1] = sg.hw_g[b];
                                    F.sib_v[b + 1] = F.sib_v[b];
                                    F.sib_drop[b + 1] = F.sib_drop[b];
                                    b--;
                                }
                                sg.hw_g[b + 1] = kk;
                                F.sib_v[b + 1] = kv;
                                F.sib_drop[b + 1] = kd;
                            }
                            F.sib_len = (uint16_t)m;
                            F.sib_slack = (tot_g >= sum_w) ? (tot_g - sum_w) : 0u;
                            F.cand_pos = 0u;
                        }
                        simdgroup_barrier(mem_flags::mem_threadgroup);
                    }
                    break;
                }
                if (pruned_in_up) {
                    sp -= 1;
                    continue;
                }
            } else {
                if (F.sib_len == 0u && F.branch_t != 0xFFFEu && (F.have_cap != 0u || ((params.gpu_flags & 32768u) != 0u && (params.gpu_flags & 1u) != 0u))) {
                    if (lane < NW) {
                        sg.uncov[lane] = (lane < nw32) ? (full_word(half_p, lane) & ~F.covered[lane]) : 0u;
                    }
                    simdgroup_barrier(mem_flags::mem_threadgroup);
                }
            }

            uint32_t bt = F.branch_t;
            uint32_t chosen_v = 0u;
            uint32_t next_cand_pos = 0u;
            uint32_t chosen_drop = 0u;
            const bool need_cv_val = (F.have_cap != 0u) || ((params.gpu_flags & 32768u) != 0u && (params.gpu_flags & 1u) != 0u);
            bool need_cv_on_demand = !fresh && need_cv_val;
            if (F.sib_len > 0u) {
                if (lane == 0u) {
                    uint32_t pos = (uint32_t)F.cand_pos;
                    uint32_t lim = (uint32_t)F.sib_len;
                    while (pos < lim) {
                        uint32_t sv = (uint32_t)F.sib_v[pos];
                        if (!bit_test(F.forb, sv)) {
                            chosen_v = sv;
                            chosen_drop = (uint32_t)F.sib_drop[pos];
                            next_cand_pos = pos + 1u;
                            break;
                        }
                        pos += 1u;
                    }
                }
                chosen_v = simd_broadcast_first(chosen_v);
                chosen_drop = simd_broadcast_first(chosen_drop);
                next_cand_pos = simd_broadcast_first(next_cand_pos);
            } else if (bt == 0xFFFEu) {
                uint32_t start_v = (uint32_t)F.cand_pos;
                uint32_t best_v = 0xFFFFFFFFu;
                for (uint32_t v = start_v + lane; v <= half_p; v += 32u) {
                    if (!bit_test(F.forb, v)) {
                        if (v < best_v) best_v = v;
                        break;
                    }
                }
                uint32_t g_v = simd_min(best_v);
                if (g_v <= half_p) {
                    chosen_v = g_v;
                    next_cand_pos = g_v + 1u;
                }
            } else {
                uint32_t off0 = coverers_off[bt];
                uint32_t off1 = coverers_off[bt + 1u];
                uint32_t len = off1 - off0;
                if ((params.gpu_flags & 1u) != 0u) {
                    uint32_t my_best = 0u;
                    for (uint32_t pos = 0u; pos < len; pos += 32u) {
                        uint32_t idx = pos + lane;
                        uint32_t v = (idx < len) ? (uint32_t)coverers_flat[off0 + idx] : 0u;
                        bool allowed = (idx < len) && !bit_test(F.forb, v);
                        uint32_t cv_v = 0u;
                        if (allowed && need_cv_val) {
                            if (need_cv_on_demand) {
                                device const uint32_t *mv = masks + v * NW;
                                #pragma unroll
                                for (uint32_t w = 0; w < NW; w++) {
                                    cv_v += popcount(mv[w] & sg.uncov[w]);
                                }
                            } else {
                                cv_v = (uint32_t)sg.cv[v];
                            }
                        }
                        bool la_prune = allowed && (F.have_cap != 0u)
                            && (F.need > cv_v)
                            && ((F.need - cv_v) > F.top_ub_m1);
                        uint32_t any_del = simd_or(la_prune ? 1u : 0u);
                        if (any_del != 0u) {
                            uint32_t w_del = la_prune ? (v >> 5) : 0xFFFFu;
                            uint32_t b_del = la_prune ? (1u << (v & 31u)) : 0u;
                            #pragma unroll
                            for (uint32_t w = 0; w < NW; w++) {
                                uint32_t dw = simd_or((w_del == w) ? b_del : 0u);
                                if (lane == 0u && dw != 0u) F.forb[w] |= dw;
                            }
                            simdgroup_barrier(mem_flags::mem_threadgroup);
                        }
                        if (allowed && !la_prune) {
                            uint32_t key = (cv_v << 10) | v;
                            if (key > my_best) my_best = key;
                        }
                    }
                    uint32_t g_best = simd_max(my_best);
                    if (g_best != 0u) {
                        chosen_v = g_best & 1023u;
                    }
                } else {
                    uint32_t pos = (uint32_t)F.cand_pos;

                    while (pos < len) {
                        uint32_t idx = pos + lane;
                        uint32_t v = (idx < len) ? (uint32_t)coverers_flat[off0 + idx] : 0u;
                        bool allowed = (idx < len) && !bit_test(F.forb, v);
                        uint32_t cv_v = 0u;
                        if (allowed && F.have_cap != 0u) {
                            if (need_cv_on_demand) {
                                device const uint32_t *mv = masks + v * NW;
                                #pragma unroll
                                for (uint32_t w = 0; w < NW; w++) {
                                    cv_v += popcount(mv[w] & sg.uncov[w]);
                                }
                            } else {
                                cv_v = (uint32_t)sg.cv[v];
                            }
                        }
                        bool la_prune = allowed && (F.have_cap != 0u)
                            && (F.need > cv_v)
                            && ((F.need - cv_v) > F.top_ub_m1);
                        uint32_t ok_idx = (allowed && !la_prune) ? idx : 0xFFFFFFFFu;
                        uint32_t first_ok = simd_min(ok_idx);
                        bool do_del = la_prune && (idx < first_ok);
                        uint32_t any_del = simd_or(do_del ? 1u : 0u);
                        if (any_del != 0u) {
                            uint32_t w_del = do_del ? (v >> 5) : 0xFFFFu;
                            uint32_t b_del = do_del ? (1u << (v & 31u)) : 0u;
                            #pragma unroll
                            for (uint32_t w = 0; w < NW; w++) {
                                uint32_t dw = simd_or((w_del == w) ? b_del : 0u);
                                if (lane == 0u && dw != 0u) F.forb[w] |= dw;
                            }
                        }
                        simdgroup_barrier(mem_flags::mem_threadgroup);

                        if (first_ok < len) {
                            chosen_v = (uint32_t)coverers_flat[off0 + first_ok];
                            next_cand_pos = first_ok + 1u;
                            break;
                        }
                        pos += 32u;
                    }
                }
            }

            if (chosen_v == 0u) {
                sp -= 1;
                continue;
            }

            int csp = sp + 1;
            threadgroup StackFrame<NW> &C = sg.stack[csp];
            if (lane < NW) {
                uint32_t m_w = masks[chosen_v * NW + lane];
                C.covered[lane] = F.covered[lane] | m_w;
                C.forb[lane] = F.forb[lane];
            }
            simdgroup_barrier(mem_flags::mem_threadgroup);
            if (lane == 0u) {
                bit_set(F.forb, chosen_v);
                if (F.sib_len > 0u) {
                    if (chosen_drop > F.sib_slack) {
                        F.cand_pos = F.sib_len;
                    } else {
                        F.sib_slack -= chosen_drop;
                        F.cand_pos = (uint16_t)next_cand_pos;
                    }
                } else {
                    F.cand_pos = (uint16_t)next_cand_pos;
                }
                sg.acc[F.depth] = (uint16_t)chosen_v;
                C.rem = F.rem - 1u;
                C.depth = F.depth + 1u;
                C.branch_t = 0xFFFFu;
                C.cand_pos = 0u;
                C.top_ub_m1 = 0u;
                C.have_cap = 0u;
                C.need = 0u;
                C.sib_len = 0u;
                C.sib_slack = 0u;
            }
            simdgroup_barrier(mem_flags::mem_threadgroup);
            apply_o3_forb<NW>(chosen_v, rho_lim, params.p, half_p, params.p_barrett, o3_rfwd, o3_rinv, lane, C.forb);
            if (apply_o4_cut_and_forb_bm<NW>(
                    params,
                    coverers_flat,
                    coverers_off,
                    inv_mod_p,
                    sg.acc,
                    sg.sigma,
                    sg.t1,
                    sg.sigma_less,
                    (uint32_t)C.depth,
                    chosen_v,
                    lane,
                    C.forb
                ) || apply_o5_cut_and_forb_bm<NW>(
                    params,
                    coverers_flat,
                    coverers_off,
                    inv_mod_p,
                    sg.acc,
                    sg.tau,
                    sg.t2,
                    sg.tau_less,
                    (uint32_t)C.depth,
                    chosen_v,
                    lane,
                    C.forb
                )) {
                local_prunes += 1;
                continue;
            }
            sp = csp;
        }
    }

    if (lane == 0u) {
        out_sg_stats[global_sg_id].nodes = local_nodes;
        out_sg_stats[global_sg_id].prunes = local_prunes;
    }
}

struct FastFrameMeta {
    uint8_t rem;
    uint8_t depth;
    uint8_t sib_len;
    uint8_t _pad;
    uint16_t branch_t; // 0xFFFF = fresh, 0xFFFE = uncov==0
    uint16_t cand_pos;
    uint32_t sib_slack;
};

template<uint32_t NW, uint32_t MAX_H>
struct FastSgScratch {
    static constant uint32_t CH_CAP = (MAX_H <= 320u) ? 128u : ((MAX_H <= 512u) ? 96u : 88u);
    FastFrameMeta meta[MAX_STACK];
    uint32_t cur_cov[NW];
    uint32_t cur_forb[NW];
    uint32_t sigma_less[NW];
    uint32_t tau_less[NW];
    uint16_t acc[24];
    // top_v[12] eliminated (-24 B SMEM): register-resident my_top_v via simd_shuffle supports rem<=32.
    // w[MAX_H] eliminated (-384..-512 B SMEM): lane-private packed u16 w_pack[(NW+1)/2] in registers.
    uint16_t rho;
    uint16_t aux_cnt;
    atomic_int g[MAX_H];
    union {
        uint32_t ch_pack[CH_CAP];
        uint32_t ch_packed[64];
    } u;
};

template<uint32_t NP>
inline uint32_t w_pack_get(const thread uint32_t (&w_pack)[NP], uint32_t idx) {
    return ((idx & 1u) != 0u) ? (w_pack[idx >> 1] >> 16) : (w_pack[idx >> 1] & 0xFFFFu);
}

template<uint32_t NP>
inline void w_pack_set(thread uint32_t (&w_pack)[NP], uint32_t idx, uint32_t val) {
    uint32_t p = w_pack[idx >> 1];
    uint32_t v = val & 0xFFFFu;
    w_pack[idx >> 1] = ((idx & 1u) != 0u) ? ((p & 0xFFFFu) | (v << 16)) : ((p & 0xFFFF0000u) | v);
}

inline uint32_t stk_get(const thread uint32_t (&arr)[MAX_STACK], int idx) {
    uint32_t out = arr[0];
    #pragma unroll
    for (int i = 1; i < (int)MAX_STACK; i++) {
        if (i == idx) out = arr[i];
    }
    return out;
}

inline void stk_set(thread uint32_t (&arr)[MAX_STACK], int idx, uint32_t v) {
    #pragma unroll
    for (int i = 0; i < (int)MAX_STACK; i++) {
        if (i == idx) arr[i] = v;
    }
}

template<uint32_t NW, uint32_t MAX_H, bool LOGC>
inline uint32_t refresh_min_deg_only(
    const thread uint32_t (&uc)[NW],
    const threadgroup uint32_t *forb,
    device const uint32_t *coverer_bits_soa,
    uint32_t half_p,
    uint lane,
    uint32_t early_deg,
    device const uint32_t *lc_ld,
    device const uint16_t *lc_exp,
    const thread uint32_t (&w_pack)[(NW + 1u) >> 1],
    bool use_w_tie
) {
    if (LOGC) {
        uint32_t nf[NW];
        #pragma unroll
        for (uint32_t w = 0u; w < NW; w++) {
            uint32_t valid_v = full_word(half_p + 1u, w);
            if (w == 0u) valid_v &= ~1u;
            nf[w] = valid_v & ~forb[w];
        }
        // packed = (deg << 20) | (tie << 10) | log time: tie is min w[t] (S6/C2) or legacy raw_t.
        uint32_t best_packed = 0xFFFFFFFFu;
        #pragma unroll
        for (uint32_t k = 0u; k < NW; k++) {
            uint32_t uk = uc[k];
            if (uk == 0u) continue;
            uint32_t t = lane + (k << 5);
            if (t < half_p && ((uk >> lane) & 1u) != 0u) {
                uint32_t o = t + half_p - 1u;
                uint32_t d = 0u;
                #pragma unroll
                for (uint32_t w = 0u; w < NW; w++) {
                    if (nf[w] != 0u) {
                        d += popcount(lc_win(lc_ld, o + (w << 5)) & nf[w]);
                    }
                }
                uint32_t dc = min(d, 255u);
                uint32_t wk = w_pack_get(w_pack, k);
                uint32_t tie = use_w_tie ? min(255u, wk >> 5) : (LR_LC_TIEPOS ? t : (uint32_t)lc_exp[t]);
                uint32_t pk = (dc << 20) | (tie << 10) | t;
                if (pk < best_packed) best_packed = pk;
            }
            if (early_deg != 0u && simd_any((best_packed >> 20) <= early_deg)) {
                break;
            }
        }
        uint32_t r = simd_min(best_packed);
        return ((r >> 20) << 10) | (r & 1023u);
    }
    uint32_t nf[NW];
    #pragma unroll
    for (uint32_t w = 0u; w < NW; w++) {
        uint32_t valid_v = full_word(half_p + 1u, w);
        if (w == 0u) valid_v &= ~1u;
        nf[w] = valid_v & ~forb[w];
    }
    uint32_t best_packed = 0xFFFFFFFFu;
    #pragma unroll
    for (uint32_t k = 0u; k < NW; k++) {
        uint32_t uk = uc[k];
        if (uk == 0u) continue;
        uint32_t t = lane + (k << 5);
        if (t < half_p && ((uk >> lane) & 1u) != 0u) {
            uint32_t d = 0u;
            #pragma unroll
            for (uint32_t w = 0u; w < NW; w++) {
                if (nf[w] != 0u) {
                    d += popcount(coverer_bits_soa[w * MAX_H + t] & nf[w]);
                }
            }
            uint32_t dc = min(d, 255u);
            uint32_t wk = w_pack_get(w_pack, k);
            uint32_t pk = use_w_tie ? ((dc << 20) | (min(255u, wk >> 5) << 10) | t) : ((dc << 10) | t);
            if (pk < best_packed) best_packed = pk;
        }
        if (early_deg != 0u && simd_any((best_packed >> (use_w_tie ? 20u : 10u)) <= early_deg)) {
            uint32_t r = simd_min(best_packed);
            return use_w_tie ? (((r >> 20) << 10) | (r & 1023u)) : r;
        }
    }
    uint32_t r = simd_min(best_packed);
    return use_w_tie ? (((r >> 20) << 10) | (r & 1023u)) : r;
}

template<bool NEGATE, uint32_t MAX_H, bool LOGC>
inline void sparse_add_coverers_soa(
    uint32_t n_ch,
    const threadgroup uint32_t *ch_pack,
    device const uint16_t *coverers_soa,
    uint32_t max_cov_deg,
    uint32_t cov_uniform_deg,
    uint lane,
    threadgroup atomic_int *g_arr,
    device const uint16_t *lc_L,
    uint32_t half_p
) {
    if (LOGC) {
        // coverers(j) = (L[pos] - j) mod m + 1: |L| warp-uniform constants, zero table traffic.
        for (uint32_t base = 0u; base < n_ch; base += 32u) {
            uint32_t ci = base + lane;
            bool act = (ci < n_ch);
            uint32_t nj = 1u;
            int32_t dwt = 0;
            if (act) {
                uint32_t pk = ch_pack[ci];
                nj = half_p - (pk & 0xFFFFu);
                int32_t raw_dwt = (int32_t)(int16_t)(uint16_t)(pk >> 16);
                dwt = NEGATE ? -raw_dwt : raw_dwt;
            }
            uint32_t pos = 0u;
            for (; pos + 4u <= max_cov_deg; pos += 4u) {
                uint32_t l0 = (uint32_t)lc_L[pos + 0u];
                uint32_t l1 = (uint32_t)lc_L[pos + 1u];
                uint32_t l2 = (uint32_t)lc_L[pos + 2u];
                uint32_t l3 = (uint32_t)lc_L[pos + 3u];
                if (act) {
                    atomic_fetch_add_explicit(&g_arr[lc_coverer(l0, nj, half_p)], dwt, memory_order_relaxed);
                    atomic_fetch_add_explicit(&g_arr[lc_coverer(l1, nj, half_p)], dwt, memory_order_relaxed);
                    atomic_fetch_add_explicit(&g_arr[lc_coverer(l2, nj, half_p)], dwt, memory_order_relaxed);
                    atomic_fetch_add_explicit(&g_arr[lc_coverer(l3, nj, half_p)], dwt, memory_order_relaxed);
                }
            }
            for (; pos < max_cov_deg; pos++) {
                uint32_t l0 = (uint32_t)lc_L[pos];
                if (act) {
                    atomic_fetch_add_explicit(&g_arr[lc_coverer(l0, nj, half_p)], dwt, memory_order_relaxed);
                }
            }
        }
        simdgroup_barrier(mem_flags::mem_threadgroup);
        return;
    }
    for (uint32_t base = 0u; base < n_ch; base += 32u) {
        uint32_t ci = base + lane;
        bool act = (ci < n_ch);
        uint32_t t = 0u;
        int32_t dwt = 0;
        if (act) {
            uint32_t pk = ch_pack[ci];
            t = pk & 0xFFFFu;
            int32_t raw_dwt = (int32_t)(int16_t)(uint16_t)(pk >> 16);
            dwt = NEGATE ? -raw_dwt : raw_dwt;
        }
        if (cov_uniform_deg != 0u) {
            uint32_t pos = 0u;
            for (; pos + 4u <= max_cov_deg; pos += 4u) {
                if (act) {
                    uint32_t v0 = (uint32_t)coverers_soa[(pos + 0u) * MAX_H + t];
                    uint32_t v1 = (uint32_t)coverers_soa[(pos + 1u) * MAX_H + t];
                    uint32_t v2 = (uint32_t)coverers_soa[(pos + 2u) * MAX_H + t];
                    uint32_t v3 = (uint32_t)coverers_soa[(pos + 3u) * MAX_H + t];
                    atomic_fetch_add_explicit(&g_arr[v0], dwt, memory_order_relaxed);
                    atomic_fetch_add_explicit(&g_arr[v1], dwt, memory_order_relaxed);
                    atomic_fetch_add_explicit(&g_arr[v2], dwt, memory_order_relaxed);
                    atomic_fetch_add_explicit(&g_arr[v3], dwt, memory_order_relaxed);
                }
            }
            for (; pos < max_cov_deg; pos++) {
                if (act) {
                    uint32_t v = (uint32_t)coverers_soa[pos * MAX_H + t];
                    atomic_fetch_add_explicit(&g_arr[v], dwt, memory_order_relaxed);
                }
            }
        } else {
            for (uint32_t pos = 0u; pos < max_cov_deg; pos++) {
                if (act) {
                    uint32_t v = (uint32_t)coverers_soa[pos * MAX_H + t];
                    if (v != 0u) {
                        atomic_fetch_add_explicit(&g_arr[v], dwt, memory_order_relaxed);
                    }
                }
            }
        }
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);
}

template<bool NEGATE, uint32_t MAX_H, bool LOGC>
__attribute__((noinline)) void flush_ch_pack_rare(
    thread uint32_t &n_ch,
    const threadgroup uint32_t *ch_pack,
    device const uint16_t *coverers_soa,
    uint32_t max_cov_deg,
    uint32_t cov_uniform_deg,
    uint lane,
    threadgroup atomic_int *g_arr,
    device const uint16_t *lc_L,
    uint32_t half_p
) {
    simdgroup_barrier(mem_flags::mem_threadgroup);
    sparse_add_coverers_soa<NEGATE, MAX_H, LOGC>(n_ch, ch_pack, coverers_soa, max_cov_deg, cov_uniform_deg, lane, g_arr, lc_L, half_p);
    n_ch = 0u;
}

template<uint32_t NW>
inline uint32_t init_alive_w(
    const threadgroup uint32_t *cur_forb,
    uint32_t half_p,
    thread uint32_t (&alive_w)[NW]
) {
    uint32_t na = 0u;
    #pragma unroll
    for (uint32_t k = 0u; k < NW; k++) {
        uint32_t valid_v = full_word(half_p + 1u, k);
        if (k == 0u) valid_v &= ~1u;
        uint32_t av = valid_v & ~cur_forb[k];
        alive_w[k] = av;
        na += popcount(av);
    }
    return na;
}

template<uint32_t NW>
inline void flush_alive_to_forb(
    const thread uint32_t (&alive_w)[NW],
    uint32_t half_p,
    uint lane,
    threadgroup uint32_t *cur_forb
) {
    if (lane == 0u) {
        #pragma unroll
        for (uint32_t k = 0u; k < NW; k++) {
            uint32_t valid_v = full_word(half_p + 1u, k);
            if (k == 0u) valid_v &= ~1u;
            cur_forb[k] |= (~alive_w[k] & valid_v);
        }
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);
}

template<uint32_t NW, uint32_t MAX_H, bool LOGC>
inline void extract_top_rem_sparse(
    const thread uint32_t (&alive_w)[NW],
    threadgroup atomic_int *g_arr,
    uint32_t rem,
    uint32_t sum_w,
    bool write_top_v,
    uint lane,
    threadgroup FastSgScratch<NW, MAX_H> &sg,
    thread uint32_t &tot_g_out,
    thread uint32_t &kth_g_out,
    thread uint32_t &g_next_out,
    thread uint32_t &min_g_out,
    device const uint16_t *lc_exp,
    device const uint16_t *lc_log,
    thread uint32_t &my_top_v_out
) {
    if (write_top_v) my_top_v_out = 0u;
    uint32_t b1 = 0u;
    uint32_t b2 = 0u;
    uint32_t b3 = 0u;
    uint32_t my_min_g = 0xFFFFFFFFu;
    #pragma unroll
    for (uint32_t k = 0u; k < NW; k++) {
        uint32_t av = alive_w[k];
        if (av == 0u) continue;
        if (((av >> lane) & 1u) != 0u) {
            uint32_t v = (k << 5) + lane;
            int32_t gv = atomic_load_explicit(&g_arr[v], memory_order_relaxed);
            uint32_t gvu = (uint32_t)max(0, gv);
            if (gvu < my_min_g) my_min_g = gvu;
            if (gv > 0) {
                uint32_t key = (gvu << 10) | ((LOGC && !LR_LC_TIEPOS) ? lc_raw_speed(lc_exp, v) : v);
                if (key > b1) {
                    b3 = b2;
                    b2 = b1;
                    b1 = key;
                } else if (key > b2) {
                    b3 = b2;
                    b2 = key;
                } else if (key > b3) {
                    b3 = key;
                }
            }
        }
    }
    uint32_t used_k = 0u;
    uint32_t lane_wins = 0u;
    uint32_t tot_g = 0u;
    uint32_t kth_g = 0u;
    for (uint32_t r = 0u; r < rem; r++) {
        uint32_t g_best = simd_max(b1);
        uint32_t g_val = g_best >> 10;
        if (g_val == 0u) {
            if (write_top_v && lane == r) my_top_v_out = 0u;
            kth_g = 0u;
            break;
        }
        uint32_t best_v = g_best & 1023u;
        if (LOGC && !LR_LC_TIEPOS) best_v = (uint32_t)lc_log[best_v] + 1u;
        uint32_t best_k = best_v >> 5;
        uint32_t best_lane = best_v & 31u;
        if (write_top_v && lane == r) my_top_v_out = best_v;
        tot_g += g_val;
        kth_g = g_val;
        if (tot_g + (rem - 1u - r) * g_val < sum_w) {
            tot_g = 0u;
            break;
        }
        bool i_won = (lane == best_lane);
        if (i_won) {
            used_k |= (1u << best_k);
            lane_wins += 1u;
            b1 = b2;
            b2 = b3;
            b3 = 0u;
        }
        bool need_refill = i_won && (lane_wins >= 3u);
        if (simd_any(need_refill)) {
            if (need_refill) {
                uint32_t nb1 = 0u;
                uint32_t nb2 = 0u;
                uint32_t nb3 = 0u;
                #pragma unroll
                for (uint32_t k = 0u; k < NW; k++) {
                    uint32_t av = alive_w[k];
                    if (av == 0u || ((used_k >> k) & 1u) != 0u) continue;
                    if (((av >> lane) & 1u) != 0u) {
                        uint32_t v = (k << 5) + lane;
                        int32_t gv = atomic_load_explicit(&g_arr[v], memory_order_relaxed);
                        if (gv > 0) {
                            uint32_t key = ((uint32_t)gv << 10) | ((LOGC && !LR_LC_TIEPOS) ? lc_raw_speed(lc_exp, v) : v);
                            if (key > nb1) {
                                nb3 = nb2;
                                nb2 = nb1;
                                nb1 = key;
                            } else if (key > nb2) {
                                nb3 = nb2;
                                nb2 = key;
                            } else if (key > nb3) {
                                nb3 = key;
                            }
                        }
                    }
                }
                b1 = nb1;
                b2 = nb2;
                b3 = nb3;
                lane_wins = 0u;
            }
        }
    }
    tot_g_out = tot_g;
    kth_g_out = kth_g;
    g_next_out = simd_max(b1) >> 10;
    min_g_out = simd_min(my_min_g);
}

template<uint32_t NW, uint32_t MAX_H, bool LOGC>
inline uint32_t refresh_min_deg_regw(
    const thread uint32_t (&uc)[NW],
    const thread uint32_t (&alive_w)[NW],
    uint32_t half_p,
    uint lane,
    uint32_t early_deg,
    device const uint32_t *lc_ld,
    const thread uint32_t (&w_pack)[(NW + 1u) >> 1]
) {
    uint32_t best_packed = 0xFFFFFFFFu;
    #pragma unroll
    for (uint32_t k = 0u; k < NW; k++) {
        uint32_t uk = uc[k];
        if (uk == 0u) continue;
        uint32_t t = lane + (k << 5);
        if (t < half_p && ((uk >> lane) & 1u) != 0u) {
            uint32_t o = t + half_p - 1u;
            uint32_t d = 0u;
            #pragma unroll
            for (uint32_t w = 0u; w < NW; w++) {
                uint32_t aw = alive_w[w];
                if (aw != 0u) d += popcount(lc_win(lc_ld, o + (w << 5)) & aw);
            }
            uint32_t dc = min(d, 255u);
            uint32_t wk = w_pack_get(w_pack, k);
            uint32_t tie = min(255u, wk >> 5);
            uint32_t pk = (dc << 20) | (tie << 10) | t;
            if (pk < best_packed) best_packed = pk;
        }
        if (early_deg != 0u && simd_any((best_packed >> 20) <= early_deg)) break;
    }
    uint32_t r = simd_min(best_packed);
    return ((r >> 20) << 10) | (r & 1023u);
}

template<uint32_t NW, uint32_t MAX_H, uint32_t SGS_PER_TG, bool LOGC>
inline void cover_dfs_fast_impl(
    constant GpuParams &params,
    device const uint32_t *masks,
    device const uint32_t *coverer_bits,
    device const uint16_t *coverers_flat,
    device const uint32_t *coverers_off,
    device const PackedWorkItem<NW> *items,
    device PackedWorkItem<NW> *overflow_out,
    device GpuLeaf *leaves_out,
    device atomic_uint *ctrl,
    device GpuSgStats *out_sg_stats,
    device const uint16_t *o3_rfwd,
    device const uint16_t *o3_rinv,
    device const uint16_t *inv_mod_p,
    device const uint32_t *coverer_bits_soa,
    device const uint32_t *masks_soa,
    device const uint16_t *coverers_soa,
    device const uint32_t *lc_ld,
    device const uint16_t *lc_exp,
    device const uint16_t *lc_log,
    device const uint16_t *lc_L,
    device const uint16_t *lc_o3,
    device const uint8_t *warm_w_buf,
    threadgroup FastSgScratch<NW, MAX_H> &sg,
    uint tg_idx,
    uint lane,
    uint sg_id
) {
    const uint32_t half_p = params.half_p;
    const uint32_t n = params.n;
    const uint32_t nw32 = params.nw32;
    const uint32_t cov_nw32 = params.cov_nw32;
    const uint32_t global_sg_id = tg_idx * SGS_PER_TG + sg_id;
    const uint32_t leaf_margin = (params.max_leaves >= 4096u) ? 1024u : 0u;
    const uint32_t ov_margin = (params.max_overflow >= 256u) ? 64u : 0u;
    const bool tight_limits = (params.max_leaves < 4096u || params.max_overflow < 256u);
    const uint32_t max_wr = max(1u, params.wgain_rounds);
    const bool use_warm_first = (params.gpu_flags & 4096u) != 0u;
    const bool use_b1_delta = (params.gpu_flags & 524288u) != 0u;
    const bool use_b3_defer_up = (params.gpu_flags & 2097152u) != 0u;
    const bool use_child0_inh = (params.gpu_flags & 4194304u) != 0u;
    const bool use_fast_adap = (params.gpu_flags & 16777216u) != 0u;
    const bool use_fast_rem2 = (params.gpu_flags & 33554432u) != 0u;
    const bool use_fast_stall = (params.gpu_flags & 67108864u) != 0u;
    const bool use_tail_spill = (params.gpu_flags & 536870912u) != 0u;
    const bool use_fast_rem3 = (params.gpu_flags & 1073741824u) != 0u;
    const bool use_s6_algo = (params.gpu_flags & 134217728u) == 0u;
    const uint32_t CH_FLUSH_LIM = FastSgScratch<NW, MAX_H>::CH_CAP - 32u;
    const uint32_t max_cov_deg = params.max_cov_deg;
    const uint32_t cov_uniform_deg = params.cov_uniform_deg;

    uint64_t local_nodes = 0;
    uint64_t local_prunes = 0;
    uint32_t stk_cov_lane[MAX_STACK];
    uint32_t stk_forb_lane[MAX_STACK];
    uint32_t stk_sib_vd[MAX_STACK];

    for (;;) {
        uint32_t item_idx = 0u;
        if (lane == 0u) {
            item_idx = atomic_fetch_add_explicit(&ctrl[0], 1u, memory_order_relaxed);
        }
        item_idx = simd_broadcast_first(item_idx);
        if (item_idx >= params.num_items) {
            break;
        }

        if (LOGC) {
            // raw -> log coordinates: log time j <- raw bit exp[j]-1, speed position v <- raw speed exp[v-1].
            uint32_t my_c = 0u;
            uint32_t my_f = 0u;
            #pragma unroll
            for (uint32_t k = 0u; k < NW; k++) {
                uint32_t j = (k << 5) + lane;
                bool cb = false;
                bool fb = false;
                if (j < half_p) {
                    uint32_t et = (uint32_t)lc_exp[j] - 1u;
                    cb = ((items[item_idx].covered[et >> 5] >> (et & 31u)) & 1u) != 0u;
                }
                if (j >= 1u && j <= half_p) {
                    uint32_t ev = (uint32_t)lc_exp[j - 1u];
                    fb = ((items[item_idx].forb[ev >> 5] >> (ev & 31u)) & 1u) != 0u;
                }
                uint32_t cw = lc_ballot(cb);
                uint32_t fw = lc_ballot(fb);
                if (lane == k) {
                    my_c = cw;
                    my_f = fw;
                }
            }
            if (lane < NW) {
                sg.cur_cov[lane] = my_c;
                sg.cur_forb[lane] = my_f;
                stk_cov_lane[0] = my_c;
                stk_forb_lane[0] = my_f;
            }
        } else if (lane < NW) {
            uint32_t rc = (lane < nw32) ? items[item_idx].covered[lane] : 0u;
            uint32_t rf = (lane < cov_nw32) ? items[item_idx].forb[lane] : 0u;
            sg.cur_cov[lane] = rc;
            sg.cur_forb[lane] = rf;
            stk_cov_lane[0] = rc;
            stk_forb_lane[0] = rf;
        }
        if (lane < 22u) {
            sg.acc[lane] = items[item_idx].acc[lane];
        } else if (lane < 24u) {
            sg.acc[lane] = 0u;
        }
        uint16_t item_sigma = items[item_idx].sigma;
        uint16_t item_t1 = items[item_idx].t1;
        uint16_t item_tau = items[item_idx].tau;
        uint16_t item_t2 = items[item_idx].t2;
        if (lane == 0u) {
            uint16_t raw_rho = items[item_idx].rho;
            sg.rho = ((uint32_t)raw_rho <= params.o3_len) ? raw_rho : (uint16_t)params.o3_len;
            sg.meta[0].rem = items[item_idx].rem;
            sg.meta[0].depth = items[item_idx].depth;
            uint16_t in_bt = items[item_idx].branch_t;
            if (LOGC && in_bt < 0xFFFEu && (uint32_t)in_bt < half_p) {
                in_bt = lc_log[(uint32_t)in_bt + 1u];
            }
            sg.meta[0].branch_t = in_bt;
            sg.meta[0].cand_pos = items[item_idx].cand_pos;
            sg.meta[0].sib_len = 0u;
            sg.meta[0].sib_slack = 0u;
        }
        simdgroup_barrier(mem_flags::mem_threadgroup);
        const bool use_o4 = !LOGC && ((params.gpu_flags & 128u) != 0u)
            && (params.p != 0u)
            && (item_sigma != 0u)
            && (item_sigma != 0xFFFFu)
            && (item_t1 != 0xFFFFu);
        const bool use_o5 = !LOGC && ((params.gpu_flags & 8388608u) != 0u)
            && (params.p != 0u)
            && (item_tau != 0u)
            && (item_tau != 0xFFFFu)
            && (item_t2 != 0xFFFFu);
        bool o4_mask_built = false;
        bool o5_mask_built = false;

        int sp = 0;
        uint32_t iters = 0u;
        const uint32_t rho_lim = (uint32_t)sg.rho;
        uint32_t wwid = (uint32_t)items[item_idx]._pad;
        bool w_warm = (LOGC && wwid < 0xFFFEu);
        uint32_t w_pack[(NW + 1u) >> 1];
        if (w_warm) {
            device const uint8_t *wp = warm_w_buf + (wwid << 9);
            #pragma unroll
            for (uint32_t k = 0u; k < NW; k++) {
                uint32_t j = (k << 5) + lane;
                uint32_t wv = 512u;
                if (j < half_p) {
                    uint32_t raw_t = (uint32_t)lc_exp[j] - 1u;
                    wv = max(1u, (uint32_t)wp[raw_t]) << 2;
                }
                w_pack_set(w_pack, k, wv);
            }
        } else {
            #pragma unroll
            for (uint32_t k = 0u; k < ((NW + 1u) >> 1); k++) w_pack[k] = (512u << 16) | 512u;
        }
        uint32_t g_uc_lane = 0u;
        uint32_t g_sum_w = 0u;
        bool g_valid = false;
        uint32_t my_top_v = 0u;
        uint32_t uc[NW];
        uint32_t alive_w[NW];
        uint32_t alive_na = 0u;
        bool inh_ready = false;
        bool inh_o3_dirty = false;
        uint32_t inh_sum_w = 0u;
        uint32_t inh_tot_g = 0u;
        uint32_t inh_kth_g = 0u;
        uint32_t inh_g_next = 0u;

        while (sp >= 0) {
            threadgroup FastFrameMeta &F = sg.meta[sp];
            threadgroup uint32_t *cur_cov = sg.cur_cov;
            threadgroup uint32_t *cur_forb = sg.cur_forb;
            const bool fresh = (F.branch_t == 0xFFFFu);

            if (fresh) {
                uint32_t do_spill_u = 0u;
                if (lane == 0u) {
                    bool spill = (iters >= params.step_budget);
                    if (!spill && (tight_limits || (iters & 15u) == 0u)) {
                        uint32_t cur_leaves = atomic_load_explicit(&ctrl[1], memory_order_relaxed);
                        uint32_t cur_ov = atomic_load_explicit(&ctrl[2], memory_order_relaxed);
                        if (cur_leaves + leaf_margin >= params.max_leaves
                            || cur_ov + ov_margin >= params.max_overflow) {
                            spill = true;
                        }
                        if (!spill && use_tail_spill && params.num_items >= 2048u && iters >= 64u) {
                            uint32_t cur_claimed = atomic_load_explicit(&ctrl[0], memory_order_relaxed);
                            if (cur_claimed >= params.num_items) {
                                spill = true;
                            }
                        }
                    }
                    do_spill_u = spill ? 1u : 0u;
                }
                do_spill_u = simd_broadcast_first(do_spill_u);
                if (do_spill_u != 0u) {
                    uint32_t base_ov = 0u;
                    if (lane == 0u) {
                        uint32_t live_cnt = 0u;
                        for (int k = 0; k <= sp; k++) {
                            if (sg.meta[k].sib_len > 0u && sg.meta[k].cand_pos >= sg.meta[k].sib_len) {
                                continue;
                            }
                            live_cnt += 1u;
                        }
                        if (live_cnt > 0u) {
                            base_ov = atomic_fetch_add_explicit(&ctrl[2], live_cnt, memory_order_relaxed);
                        }
                    }
                    base_ov = simd_broadcast_first(base_ov);
                    uint32_t out_i = 0u;
                    for (int k = 0; k <= sp; k++) {
                        if (sg.meta[k].sib_len > 0u && sg.meta[k].cand_pos >= sg.meta[k].sib_len) {
                            continue;
                        }
                        uint32_t dst = base_ov + out_i;
                        out_i += 1u;
                        if (LOGC) {
                            // log -> raw: raw time bit t <- log bit log[t+1]; raw speed v <- position log[v]+1.
                            uint32_t lcw = (k == sp) ? ((lane < NW) ? sg.cur_cov[lane] : 0u) : stk_get(stk_cov_lane, k);
                            uint32_t lfw = (k == sp) ? ((lane < NW) ? sg.cur_forb[lane] : 0u) : stk_get(stk_forb_lane, k);
                            uint32_t my_rc = 0u;
                            uint32_t my_rf = 0u;
                            #pragma unroll
                            for (uint32_t w = 0u; w < NW; w++) {
                                uint32_t t = (w << 5) + lane;
                                uint32_t jc = (t < half_p) ? (uint32_t)lc_log[t + 1u] : 0u;
                                uint32_t jf = (t >= 1u && t <= half_p) ? ((uint32_t)lc_log[t] + 1u) : 0u;
                                uint32_t cwv = simd_shuffle(lcw, (ushort)(jc >> 5));
                                uint32_t fwv = simd_shuffle(lfw, (ushort)(jf >> 5));
                                bool cb = (t < half_p) && (((cwv >> (jc & 31u)) & 1u) != 0u);
                                bool fb = (t >= 1u && t <= half_p) && (((fwv >> (jf & 31u)) & 1u) != 0u);
                                uint32_t cw = lc_ballot(cb);
                                uint32_t fw = lc_ballot(fb);
                                if (lane == w) {
                                    my_rc = cw;
                                    my_rf = fw;
                                }
                            }
                            if (dst < params.max_overflow && lane < NW) {
                                overflow_out[dst].covered[lane] = my_rc;
                                overflow_out[dst].forb[lane] = my_rf;
                            }
                        }
                        if (dst < params.max_overflow) {
                            if (!LOGC && lane < NW) {
                                overflow_out[dst].covered[lane] = (k == sp) ? sg.cur_cov[lane] : stk_get(stk_cov_lane, k);
                                overflow_out[dst].forb[lane] = (k == sp) ? sg.cur_forb[lane] : stk_get(stk_forb_lane, k);
                            }
                            if (lane < 22u) {
                                uint32_t kd = (uint32_t)sg.meta[k].depth;
                                overflow_out[dst].acc[lane] = (lane < kd) ? sg.acc[lane] : 0u;
                            }
                            if (lane == 0u) {
                                overflow_out[dst].tau = item_tau;
                                overflow_out[dst].t2 = item_t2;
                                overflow_out[dst].rem = sg.meta[k].rem;
                                overflow_out[dst].depth = sg.meta[k].depth;
                                overflow_out[dst].branch_t = 0xFFFFu;
                                overflow_out[dst].cand_pos = 0u;
                                overflow_out[dst].rho = sg.rho;
                                overflow_out[dst].sigma = item_sigma;
                                overflow_out[dst].t1 = item_t1;
                                overflow_out[dst]._pad = 0xFFFFu;
                            }
                        }
                    }
                    simdgroup_barrier(mem_flags::mem_threadgroup);
                    sp = -1;
                    break;
                }

                local_nodes += 1;
                iters += 1u;

                bool pre_r0_ok = false;
                bool pre_r0_del = false;
                bool pre_prune_node = false;
                bool forced_in_up = false;
                uint32_t pre_sum_w = 0u;
                uint32_t pre_tot_g = 0u;
                uint32_t pre_kth_g = 0u;
                uint32_t pre_g_next = 0u;

                if (inh_ready && F.rem >= params.wgain_min_rem && F.rem >= 2u) {
                    bool was_o3_dirty = inh_o3_dirty;
                    inh_ready = false;
                    inh_o3_dirty = false;
                    bool pre_any_uc = false;
                    #pragma unroll
                    for (uint32_t k = 0u; k < NW; k++) {
                        uint32_t uk = (k < nw32) ? (full_word(half_p, k) & ~cur_cov[k]) : 0u;
                        uc[k] = uk;
                        if (uk != 0u) pre_any_uc = true;
                    }
                    if (pre_any_uc) {
                        alive_na = init_alive_w<NW>(cur_forb, half_p, alive_w);
                        if (alive_na < (uint32_t)F.rem) {
                            pre_prune_node = true;
                        } else {
                            pre_sum_w = inh_sum_w;
                            if (was_o3_dirty) {
                                uint32_t dummy_min_g = 0u;
                                extract_top_rem_sparse<NW, MAX_H, LOGC>(
                                    alive_w, sg.g, (uint32_t)F.rem, pre_sum_w, true, lane, sg,
                                    pre_tot_g, pre_kth_g, pre_g_next, dummy_min_g, lc_exp, lc_log, my_top_v
                                );
                                simdgroup_barrier(mem_flags::mem_threadgroup);
                                if (pre_tot_g < pre_sum_w) {
                                    pre_prune_node = true;
                                }
                            } else {
                                pre_tot_g = inh_tot_g;
                                pre_kth_g = inh_kth_g;
                                pre_g_next = inh_g_next;
                            }
                            if (!pre_prune_node) {
                                uint32_t ub_m1 = pre_tot_g - pre_kth_g;
                                uint32_t pre_del_tot = 0u;
                                #pragma unroll
                                for (uint32_t k = 0u; k < NW; k++) {
                                    uint32_t av = alive_w[k];
                                    if (av == 0u) continue;
                                    bool live = ((av >> lane) & 1u) != 0u;
                                    uint32_t gvk = live ? (uint32_t)max(0, atomic_load_explicit(&sg.g[(k << 5) + lane], memory_order_relaxed)) : 0u;
                                    bool del_here = live && gvk < pre_kth_g && (gvk + ub_m1 < pre_sum_w);
                                    uint32_t dmask = simd_or(del_here ? (1u << lane) : 0u);
                                    if (dmask != 0u) {
                                        alive_w[k] = av & ~dmask;
                                        pre_del_tot += popcount(dmask);
                                    }
                                }
                                if (pre_del_tot != 0u) {
                                    pre_r0_del = true;
                                    alive_na = (alive_na > pre_del_tot) ? (alive_na - pre_del_tot) : 0u;
                                    if (alive_na < (uint32_t)F.rem) {
                                        pre_prune_node = true;
                                    } else {
                                        flush_alive_to_forb<NW>(alive_w, half_p, lane, cur_forb);
                                        pre_r0_ok = true;
                                    }
                                } else {
                                    pre_r0_ok = true;
                                }
                            }
                        }
                    }
                } else {
                    inh_ready = false;
                    inh_o3_dirty = false;
                }

                if (!pre_r0_ok && !pre_prune_node && w_warm && use_warm_first && F.rem >= params.wgain_min_rem && F.rem >= 2u) {
                    bool pre_any_uc = false;
                    uint32_t n_pre_ch = 0u;
                    if (g_valid) {
                        int32_t my_pre_dsum = 0;
                        #pragma unroll
                        for (uint32_t k = 0u; k < NW; k++) {
                            uint32_t ukw = (k < nw32) ? (full_word(half_p, k) & ~cur_cov[k]) : 0u;
                            uc[k] = ukw;
                            if (ukw != 0u) pre_any_uc = true;
                            uint32_t old_ukw = simd_shuffle(g_uc_lane, (ushort)k);
                            uint32_t add_w = ukw & ~old_ukw;
                            uint32_t sub_w = old_ukw & ~ukw;
                            uint32_t diff_w = add_w | sub_w;
                            if (diff_w == 0u) continue;
                            uint32_t t = lane + (k << 5);
                            bool is_diff = (t < half_p) && (((diff_w >> lane) & 1u) != 0u);
                            int32_t dwt = 0;
                            if (is_diff) {
                                uint32_t wt = max(1u, w_pack_get(w_pack, k));
                                w_pack_set(w_pack, k, wt);
                                dwt = (((add_w >> lane) & 1u) != 0u) ? (int32_t)wt : -(int32_t)wt;
                                my_pre_dsum += dwt;
                            }
                            uint32_t off = simd_prefix_exclusive_sum(is_diff ? 1u : 0u);
                            uint32_t cnt = simd_sum(is_diff ? 1u : 0u);
                            if (is_diff) {
                                sg.u.ch_pack[n_pre_ch + off] = ((uint32_t)(uint16_t)(int16_t)dwt << 16) | t;
                            }
                            n_pre_ch += cnt;
                            if (n_pre_ch > CH_FLUSH_LIM) {
                                flush_ch_pack_rare<false, MAX_H, LOGC>(n_pre_ch, sg.u.ch_pack, coverers_soa, max_cov_deg, cov_uniform_deg, lane, sg.g, lc_L, half_p);
                            }
                        }
                        g_uc_lane = (lane < NW) ? uc[lane] : 0u;
                        simdgroup_barrier(mem_flags::mem_threadgroup);
                        pre_sum_w = (uint32_t)((int32_t)g_sum_w + simd_sum(my_pre_dsum));
                        g_sum_w = pre_sum_w;
                    } else {
                        uint32_t my_pre_sum = 0u;
                        #pragma unroll
                        for (uint32_t k = 0u; k < NW; k++) {
                            atomic_store_explicit(&sg.g[lane + (k << 5)], 0, memory_order_relaxed);
                        }
                        simdgroup_barrier(mem_flags::mem_threadgroup);
                        #pragma unroll
                        for (uint32_t k = 0u; k < NW; k++) {
                            uint32_t ukw = (k < nw32) ? (full_word(half_p, k) & ~cur_cov[k]) : 0u;
                            uc[k] = ukw;
                            uint32_t t = lane + (k << 5);
                            bool is_uc = (t < half_p) && (((ukw >> lane) & 1u) != 0u);
                            if (ukw != 0u) pre_any_uc = true;
                            uint32_t wt = is_uc ? max(1u, w_pack_get(w_pack, k)) : 0u;
                            if (is_uc) {
                                w_pack_set(w_pack, k, wt);
                                my_pre_sum += wt;
                            }
                            uint32_t off = simd_prefix_exclusive_sum(is_uc ? 1u : 0u);
                            uint32_t cnt = simd_sum(is_uc ? 1u : 0u);
                            if (is_uc) {
                                sg.u.ch_pack[n_pre_ch + off] = (wt << 16) | t;
                            }
                            n_pre_ch += cnt;
                            if (n_pre_ch > CH_FLUSH_LIM) {
                                flush_ch_pack_rare<false, MAX_H, LOGC>(n_pre_ch, sg.u.ch_pack, coverers_soa, max_cov_deg, cov_uniform_deg, lane, sg.g, lc_L, half_p);
                            }
                        }
                        g_uc_lane = (lane < NW) ? uc[lane] : 0u;
                        simdgroup_barrier(mem_flags::mem_threadgroup);
                        pre_sum_w = simd_sum(my_pre_sum);
                        g_sum_w = pre_sum_w;
                        g_valid = true;
                    }
                    if (!pre_any_uc) {
                        if (n_pre_ch > 0u) g_valid = false;
                    } else {
                        if (n_pre_ch > 0u) {
                            sparse_add_coverers_soa<false, MAX_H, LOGC>(n_pre_ch, sg.u.ch_pack, coverers_soa, max_cov_deg, cov_uniform_deg, lane, sg.g, lc_L, half_p);
                            n_pre_ch = 0u;
                        }
                        alive_na = init_alive_w<NW>(cur_forb, half_p, alive_w);
                        if (alive_na < (uint32_t)F.rem) {
                            pre_prune_node = true;
                        } else {
                            uint32_t pre_min_g = 0u;
                            extract_top_rem_sparse<NW, MAX_H, LOGC>(
                                alive_w, sg.g, (uint32_t)F.rem, pre_sum_w, true, lane, sg,
                                pre_tot_g, pre_kth_g, pre_g_next, pre_min_g, lc_exp, lc_log, my_top_v
                            );
                            simdgroup_barrier(mem_flags::mem_threadgroup);
                            if (pre_tot_g < pre_sum_w) {
                                pre_prune_node = true;
                            } else {
                                uint32_t ub_m1 = pre_tot_g - pre_kth_g;
                                uint32_t pre_del_tot = 0u;
                                if (pre_min_g < pre_kth_g && (pre_min_g + ub_m1 < pre_sum_w)) {
                                    #pragma unroll
                                    for (uint32_t k = 0u; k < NW; k++) {
                                        uint32_t av = alive_w[k];
                                        if (av == 0u) continue;
                                        bool live = ((av >> lane) & 1u) != 0u;
                                        uint32_t gvk = live ? (uint32_t)max(0, atomic_load_explicit(&sg.g[(k << 5) + lane], memory_order_relaxed)) : 0u;
                                        bool del_here = live && gvk < pre_kth_g && (gvk + ub_m1 < pre_sum_w);
                                        uint32_t dmask = simd_or(del_here ? (1u << lane) : 0u);
                                        if (dmask != 0u) {
                                            alive_w[k] = av & ~dmask;
                                            pre_del_tot += popcount(dmask);
                                        }
                                    }
                                }
                                if (pre_del_tot != 0u) {
                                    pre_r0_del = true;
                                    alive_na = (alive_na > pre_del_tot) ? (alive_na - pre_del_tot) : 0u;
                                    if (alive_na < (uint32_t)F.rem) {
                                        pre_prune_node = true;
                                    } else {
                                        flush_alive_to_forb<NW>(alive_w, half_p, lane, cur_forb);
                                        pre_r0_ok = true;
                                    }
                                } else {
                                    pre_r0_ok = true;
                                }
                            }
                        }
                    }
                }
                if (pre_prune_node) {
                    local_prunes += 1;
                    sp -= 1;
                    if (sp >= 0) {
                        if (lane < NW) {
                            sg.cur_cov[lane] = stk_get(stk_cov_lane, sp);
                            sg.cur_forb[lane] = stk_get(stk_forb_lane, sp);
                        }
                        simdgroup_barrier(mem_flags::mem_threadgroup);
                    }
                    continue;
                }

                bool pruned_in_up = false;
                uint32_t casc = 0u;
                for (;;) {
                    uint32_t min_deg = 0xFFFFu;
                    uint32_t chosen_bt = 0xFFFFu;
                    for (;;) {
                        if (!(pre_r0_ok && !forced_in_up && casc == 0u)) {
                            #pragma unroll
                            for (uint32_t w = 0u; w < NW; w++) {
                                uc[w] = (w < nw32) ? (full_word(half_p, w) & ~cur_cov[w]) : 0u;
                            }
                        }

                        bool any_uncov = false;
                        #pragma unroll
                        for (uint32_t w = 0u; w < NW; w++) {
                            if (uc[w] != 0u) { any_uncov = true; break; }
                        }

                        if (F.rem == 0u) {
                            if (!any_uncov && lane == 0u) {
                                emit_leaf(sg.acc, n, 0u, n, params.max_leaves, leaves_out, ctrl);
                            }
                            pruned_in_up = true;
                            break;
                        }

                        if (F.rem == 1u) {
                            if (!any_uncov) {
                                #pragma unroll
                                for (uint32_t k = 0u; k < NW; k++) {
                                    uint32_t forb_k = cur_forb[k];
                                    uint32_t v = lane + (k << 5);
                                    if (v >= 1u && v <= half_p && ((forb_k >> lane) & 1u) == 0u) {
                                        emit_leaf(sg.acc, n, LOGC ? lc_raw_speed(lc_exp, v) : v, F.depth, params.max_leaves, leaves_out, ctrl);
                                    }
                                }
                            } else {
                                uint32_t cand = 0u;
                                if (lane < NW) {
                                    uint32_t valid_v = full_word(half_p + 1u, lane);
                                    if (lane == 0u) valid_v &= ~1u;
                                    cand = valid_v & ~cur_forb[lane];
                                }
                                #pragma unroll
                                for (uint32_t tw = 0u; tw < NW; tw++) {
                                    uint32_t bits = uc[tw];
                                    uint32_t base_t = tw << 5;
                                    while (bits != 0u) {
                                        uint32_t b = ctz(bits);
                                        bits &= (bits - 1u);
                                        if (lane < NW) {
                                            cand &= LOGC ? lc_word(lc_ld, base_t + b, half_p, lane) : coverer_bits[(base_t + b) * NW + lane];
                                        }
                                        if (simd_or(cand) == 0u) break;
                                    }
                                    if (simd_or(cand) == 0u) break;
                                }
                                if (lane < NW) {
                                    uint32_t base_v = lane << 5;
                                    while (cand != 0u) {
                                        uint32_t b = ctz(cand);
                                        cand &= (cand - 1u);
                                        emit_leaf(sg.acc, n, LOGC ? lc_raw_speed(lc_exp, base_v + b) : (base_v + b), F.depth, params.max_leaves, leaves_out, ctrl);
                                    }
                                }
                            }
                            pruned_in_up = true;
                            break;
                        }

                        if (!any_uncov) {
                            min_deg = 0xFFFFu;
                            break;
                        }

                        if (use_b3_defer_up && casc == 0u && F.rem >= params.wgain_min_rem && F.rem >= 2u) {
                            break;
                        }

                        uint32_t early_d = use_fast_rem3
                            ? ((F.rem == 2u && use_fast_rem2 && !use_o4 && !use_o5) ? 3u : 1u)
                            : 0u;
                        uint32_t g_pk = refresh_min_deg_only<NW, MAX_H, LOGC>(
                            uc, cur_forb, coverer_bits_soa, half_p, lane, early_d, lc_ld, lc_exp, w_pack, false
                        );
                        min_deg = g_pk >> 10;
                        chosen_bt = g_pk & 1023u;

                        if (min_deg == 0u) {
                            local_prunes += 1;
                            pruned_in_up = true;
                            break;
                        }
                        if (F.rem == 2u && min_deg >= 2u && use_fast_rem2 && !use_o4 && !use_o5) {
                            uint32_t avail_lane = 0u;
                            uint32_t saved_forb = 0u;
                            if (lane < NW) {
                                uint32_t valid_v = full_word(half_p + 1u, lane);
                                if (lane == 0u) valid_v &= ~1u;
                                saved_forb = cur_forb[lane];
                                avail_lane = valid_v & ~saved_forb;
                            }
                            uint32_t off0 = LOGC ? 0u : coverers_off[chosen_bt];
                            uint32_t off1 = LOGC ? params.max_cov_deg : coverers_off[chosen_bt + 1u];
                            const uint32_t nj_bt = half_p - chosen_bt;
                            for (uint32_t idx = off0; idx < off1; idx++) {
                                uint32_t u = LOGC ? lc_coverer((uint32_t)lc_L[idx], nj_bt, half_p) : (uint32_t)coverers_flat[idx];
                                if (bit_test(cur_forb, u)) continue;
                                uint32_t cand2 = avail_lane;
                                if (lane == (u >> 5)) {
                                    avail_lane &= ~(1u << (u & 31u));
                                }
                                device const uint32_t *mu = masks + u * NW;
                                #pragma unroll
                                for (uint32_t tw = 0u; tw < NW; tw++) {
                                    uint32_t bits = uc[tw] & ~(LOGC ? lc_word(lc_ld, u, half_p, tw) : mu[tw]);
                                    uint32_t base_t = tw << 5;
                                    while (bits != 0u) {
                                        uint32_t b = ctz(bits);
                                        bits &= (bits - 1u);
                                        if (lane < NW) {
                                            cand2 &= LOGC ? lc_word(lc_ld, base_t + b, half_p, lane) : coverer_bits[(base_t + b) * NW + lane];
                                        }
                                        if (simd_or(cand2) == 0u) break;
                                    }
                                    if (simd_or(cand2) == 0u) break;
                                }
                                if (simd_or(cand2) != 0u) {
                                    if (rho_lim > 0u) {
                                        if (lane < NW) {
                                            cur_forb[lane] = ~cand2;
                                        }
                                        simdgroup_barrier(mem_flags::mem_threadgroup);
                                        if (LOGC) {
                                            apply_o3_forb_lc<NW>(u, rho_lim, half_p, params.o3_len, lc_o3, lane, cur_forb);
                                        } else {
                                            apply_o3_forb<NW>(u, rho_lim, params.p, half_p, params.p_barrett, o3_rfwd, o3_rinv, lane, cur_forb);
                                        }
                                        if (lane < NW) {
                                            cand2 = ~cur_forb[lane];
                                            cur_forb[lane] = saved_forb;
                                        }
                                        simdgroup_barrier(mem_flags::mem_threadgroup);
                                    }
                                    if (simd_or(cand2) != 0u) {
                                        if (lane == 0u) {
                                            sg.acc[F.depth] = (uint16_t)(LOGC ? lc_raw_speed(lc_exp, u) : u);
                                        }
                                        simdgroup_barrier(mem_flags::mem_threadgroup);
                                        if (lane < NW) {
                                            uint32_t base_v = lane << 5;
                                            while (cand2 != 0u) {
                                                uint32_t b = ctz(cand2);
                                                cand2 &= (cand2 - 1u);
                                                emit_leaf(sg.acc, n, LOGC ? lc_raw_speed(lc_exp, base_v + b) : (base_v + b), F.depth + 1u, params.max_leaves, leaves_out, ctrl);
                                            }
                                        }
                                        simdgroup_barrier(mem_flags::mem_threadgroup);
                                    }
                                }
                            }
                            pruned_in_up = true;
                            break;
                        }
                        if (min_deg == 1u) {
                            uint32_t off0 = LOGC ? 0u : coverers_off[chosen_bt];
                            uint32_t off1 = LOGC ? params.max_cov_deg : coverers_off[chosen_bt + 1u];
                            const uint32_t nj_bt = half_p - chosen_bt;
                            uint32_t my_v = 0xFFFFFFFFu;
                            for (uint32_t i = off0 + lane; i < off1; i += 32u) {
                                uint32_t v = LOGC ? lc_coverer((uint32_t)lc_L[i], nj_bt, half_p) : (uint32_t)coverers_flat[i];
                                if (!bit_test(cur_forb, v)) {
                                    if (v < my_v) my_v = v;
                                }
                            }
                            uint32_t v_forced = simd_min(my_v);
                            if (v_forced > half_p) {
                                local_prunes += 1;
                                pruned_in_up = true;
                                break;
                            }
                            if (lane < NW) {
                                cur_cov[lane] |= LOGC ? (lc_word(lc_ld, v_forced, half_p, lane) & full_word(half_p, lane)) : masks[v_forced * NW + lane];
                            }
                            if (lane == 0u) {
                                sg.acc[F.depth] = (uint16_t)(LOGC ? lc_raw_speed(lc_exp, v_forced) : v_forced);
                                F.depth += 1;
                                F.rem -= 1;
                            }
                            forced_in_up = true;
                            simdgroup_barrier(mem_flags::mem_threadgroup);
                            uint32_t rem_after_u = (uint32_t)F.rem;
                            uint32_t dep_after_u = (uint32_t)F.depth;
                            if (rem_after_u >= 1u) {
                                if (LOGC) {
                                    apply_o3_forb_lc<NW>(v_forced, rho_lim, half_p, params.o3_len, lc_o3, lane, cur_forb);
                                } else {
                                    apply_o3_forb<NW>(v_forced, rho_lim, params.p, half_p, params.p_barrett, o3_rfwd, o3_rinv, lane, cur_forb);
                                }
                            }
                            if (rem_after_u >= 5u && (use_o4 || use_o5)) {
                                if (use_o4 && !o4_mask_built) {
                                    build_rank_less_mask<NW>(coverers_flat, coverers_off, item_t1, item_sigma, half_p, lane, sg.sigma_less);
                                    o4_mask_built = true;
                                }
                                if (use_o5 && !o5_mask_built) {
                                    build_rank_less_mask<NW>(coverers_flat, coverers_off, item_t2, item_tau, half_p, lane, sg.tau_less);
                                    o5_mask_built = true;
                                }
                                if ((use_o4 && dep_after_u >= 4u && apply_o4_cut_and_forb_bm<NW>(
                                    params,
                                    coverers_flat,
                                    coverers_off,
                                    inv_mod_p,
                                    sg.acc,
                                    item_sigma,
                                    item_t1,
                                    sg.sigma_less,
                                    dep_after_u,
                                    v_forced,
                                    lane,
                                    cur_forb
                                )) || (use_o5 && dep_after_u >= 5u && apply_o5_cut_and_forb_bm<NW>(
                                    params,
                                    coverers_flat,
                                    coverers_off,
                                    inv_mod_p,
                                    sg.acc,
                                    item_tau,
                                    item_t2,
                                    sg.tau_less,
                                    dep_after_u,
                                    v_forced,
                                    lane,
                                    cur_forb
                                ))) {
                                    local_prunes += 1;
                                    pruned_in_up = true;
                                    break;
                                }
                            }
                            continue;
                        }
                        break;
                    }

                    simdgroup_barrier(mem_flags::mem_threadgroup);
                    if (pruned_in_up) {
                        break;
                    }

                    bool any_uc_after = false;
                    #pragma unroll
                    for (uint32_t w = 0u; w < NW; w++) {
                        if (uc[w] != 0u) any_uc_after = true;
                    }
                    if (!any_uc_after) {
                        if (lane == 0u) {
                            F.branch_t = 0xFFFEu;
                            F.cand_pos = 1u;
                            F.sib_len = 0u;
                            F.sib_slack = 0u;
                        }
                        simdgroup_barrier(mem_flags::mem_threadgroup);
                        break;
                    }

                    bool pruned_dual = false;
                    bool any_del_total = false;
                    bool wg_ran_here = false;
                    uint32_t sum_w = 0u;
                    uint32_t tot_g = 0u;
                    uint32_t kth_g = 0u;
                    uint32_t g_next = 0u;

                    if (F.rem >= params.wgain_min_rem && F.rem >= 2u) {
                        wg_ran_here = true;
                        const uint32_t node_max_wr = use_fast_adap
                            ? ((use_s6_algo && sp == 0)
                                ? min(max_wr, 6u)
                                : (((uint32_t)F.rem <= 3u)
                                    ? min(max_wr, 6u)
                                    : (((uint32_t)F.rem == 4u)
                                        ? min(max_wr, 8u)
                                        : (((uint32_t)F.rem <= 6u || use_s6_algo) ? min(max_wr, 12u) : max_wr))))
                            : max_wr;
                        bool did_warm_r0 = false;
                        bool reset_cold_next = false;
                        bool loop_del_dirty = false;
                        uint32_t best_gap = 0xFFFFFFFFu;
                        uint32_t stall_cnt = 0u;
                        uint32_t start_wr = 0u;
                        if (pre_r0_ok && !forced_in_up && casc == 0u) {
                            sum_w = pre_sum_w;
                            tot_g = pre_tot_g;
                            kth_g = pre_kth_g;
                            g_next = pre_g_next;
                            if (pre_r0_del) {
                                any_del_total = true;
                                best_gap = (uint32_t)(fast::divide((float)(tot_g - sum_w), (float)max(1u, sum_w)) * 1024.0f);
                                start_wr = 1u;
                            } else if (tot_g > sum_w + (sum_w >> 1)) {
                                if (1u < node_max_wr) {
                                    reset_cold_next = true;
                                    start_wr = 1u;
                                } else {
                                    start_wr = node_max_wr;
                                }
                            } else {
                                best_gap = (uint32_t)(fast::divide((float)(tot_g - sum_w), (float)max(1u, sum_w)) * 1024.0f);
                                start_wr = 1u;
                            }
                        } else {
                            alive_na = init_alive_w<NW>(cur_forb, half_p, alive_w);
                            if (alive_na < (uint32_t)F.rem) {
                                pruned_dual = true;
                                start_wr = node_max_wr;
                            }
                        }

                        for (uint32_t wr = start_wr; wr < node_max_wr; wr++) {
                            bool is_uniform_w = false;
                            uint32_t n_ch = 0u;
                            if (wr == 0u || reset_cold_next) {
                                uint32_t my_sum_w = 0u;
                                const uint32_t w0_val = 512u;
                                if (reset_cold_next || !w_warm) {
                                    is_uniform_w = true;
                                    g_valid = false;
                                    #pragma unroll
                                    for (uint32_t k = 0u; k < NW; k++) {
                                        uint32_t t = lane + (k << 5);
                                        if (t < half_p) {
                                            w_pack_set(w_pack, k, w0_val);
                                            if (((uc[k] >> lane) & 1u) != 0u) my_sum_w += w0_val;
                                        }
                                    }
                                    reset_cold_next = false;
                                    w_warm = true;
                                    sum_w = simd_sum(my_sum_w);
                                } else if (g_valid) {
                                    int32_t my_dsum0 = 0;
                                    #pragma unroll
                                    for (uint32_t k = 0u; k < NW; k++) {
                                        uint32_t ukw = uc[k];
                                        uint32_t old_ukw = simd_shuffle(g_uc_lane, (ushort)k);
                                        uint32_t add_w = ukw & ~old_ukw;
                                        uint32_t sub_w = old_ukw & ~ukw;
                                        uint32_t diff_w = add_w | sub_w;
                                        if (diff_w == 0u) continue;
                                        uint32_t t = lane + (k << 5);
                                        bool is_diff = (t < half_p) && (((diff_w >> lane) & 1u) != 0u);
                                        int32_t dwt = 0;
                                        if (is_diff) {
                                            uint32_t wt = max(1u, w_pack_get(w_pack, k));
                                            w_pack_set(w_pack, k, wt);
                                            dwt = (((add_w >> lane) & 1u) != 0u) ? (int32_t)wt : -(int32_t)wt;
                                            my_dsum0 += dwt;
                                        }
                                        uint32_t off = simd_prefix_exclusive_sum(is_diff ? 1u : 0u);
                                        uint32_t cnt = simd_sum(is_diff ? 1u : 0u);
                                        if (is_diff) {
                                            sg.u.ch_pack[n_ch + off] = ((uint32_t)(uint16_t)(int16_t)dwt << 16) | t;
                                        }
                                        n_ch += cnt;
                                        if (n_ch > CH_FLUSH_LIM) {
                                            flush_ch_pack_rare<false, MAX_H, LOGC>(n_ch, sg.u.ch_pack, coverers_soa, max_cov_deg, cov_uniform_deg, lane, sg.g, lc_L, half_p);
                                        }
                                    }
                                    g_uc_lane = (lane < NW) ? uc[lane] : 0u;
                                    sum_w = (uint32_t)((int32_t)g_sum_w + simd_sum(my_dsum0));
                                    g_sum_w = sum_w;
                                    did_warm_r0 = true;
                                } else {
                                    #pragma unroll
                                    for (uint32_t k = 0u; k < NW; k++) {
                                        atomic_store_explicit(&sg.g[lane + (k << 5)], 0, memory_order_relaxed);
                                    }
                                    simdgroup_barrier(mem_flags::mem_threadgroup);
                                    #pragma unroll
                                    for (uint32_t k = 0u; k < NW; k++) {
                                        uint32_t ukw = uc[k];
                                        uint32_t t = lane + (k << 5);
                                        bool is_uc = (t < half_p) && (((ukw >> lane) & 1u) != 0u);
                                        uint32_t wt = is_uc ? max(1u, w_pack_get(w_pack, k)) : 0u;
                                        if (is_uc) {
                                            w_pack_set(w_pack, k, wt);
                                            my_sum_w += wt;
                                        }
                                        uint32_t off = simd_prefix_exclusive_sum(is_uc ? 1u : 0u);
                                        uint32_t cnt = simd_sum(is_uc ? 1u : 0u);
                                        if (is_uc) {
                                            sg.u.ch_pack[n_ch + off] = (wt << 16) | t;
                                        }
                                        n_ch += cnt;
                                        if (n_ch > CH_FLUSH_LIM) {
                                            flush_ch_pack_rare<false, MAX_H, LOGC>(n_ch, sg.u.ch_pack, coverers_soa, max_cov_deg, cov_uniform_deg, lane, sg.g, lc_L, half_p);
                                        }
                                    }
                                    g_uc_lane = (lane < NW) ? uc[lane] : 0u;
                                    sum_w = simd_sum(my_sum_w);
                                    g_sum_w = sum_w;
                                    g_valid = true;
                                    did_warm_r0 = true;
                                }
                                simdgroup_barrier(mem_flags::mem_threadgroup);
                            } else {
                                uint32_t my_once = 0u;
                                uint32_t my_multi = 0u;
                                uint32_t my_ge3 = 0u;
                                {
                                    uint32_t ntop = min((uint32_t)F.rem, 32u);
                                    for (uint32_t r = 0u; r < ntop; r++) {
                                        uint32_t tv = simd_shuffle(my_top_v, (ushort)r);
                                        if (lane < NW && tv > 0u) {
                                            uint32_t m = LOGC ? lc_word(lc_ld, tv, half_p, lane) : masks[tv * NW + lane];
                                            my_ge3 |= (my_multi & m);
                                            my_multi |= (my_once & m);
                                            my_once |= m;
                                        }
                                    }
                                }
                                uint32_t base_sh = 2u + (wr >> 2);
                                uint32_t sh = min(base_sh + ((best_gap < 64u) ? 1u : 0u) + ((best_gap < 20u) ? 1u : 0u), 6u);
                                uint32_t my_mw = 0u;
                                int32_t my_dsum = 0;
                                #pragma unroll
                                for (uint32_t tw = 0u; tw < NW; tw++) {
                                    uint32_t utw = uc[tw];
                                    if (utw == 0u) continue;
                                    uint32_t t = lane + (tw << 5);
                                    uint32_t ow = simd_shuffle(my_once, (ushort)tw);
                                    uint32_t mw = simd_shuffle(my_multi, (ushort)tw);
                                    uint32_t g3 = simd_shuffle(my_ge3, (ushort)tw);
                                    uint32_t zw = utw & ~ow;
                                    uint32_t mmw = utw & mw;
                                    uint32_t ch_tw = zw | mmw;
                                    int32_t dwt = 0;
                                    if (((ch_tw >> lane) & 1u) != 0u) {
                                        uint32_t old_wt = max(1u, w_pack_get(w_pack, tw));
                                        uint32_t new_wt = old_wt;
                                        if (((zw >> lane) & 1u) != 0u) {
                                            new_wt = min(old_wt + max(1u, old_wt >> sh), 16383u);
                                        } else {
                                            uint32_t d1 = old_wt >> (sh + 1u);
                                            uint32_t dec = d1 + ((((g3 >> lane) & 1u) != 0u) ? d1 : 0u);
                                            new_wt = (old_wt > dec + 1u) ? (old_wt - dec) : 1u;
                                        }
                                        w_pack_set(w_pack, tw, new_wt);
                                        dwt = (int32_t)new_wt - (int32_t)old_wt;
                                        my_dsum += dwt;
                                        if (new_wt > my_mw) my_mw = new_wt;
                                    }
                                    bool nz = (dwt != 0);
                                    uint32_t off = simd_prefix_exclusive_sum(nz ? 1u : 0u);
                                    uint32_t cnt = simd_sum(nz ? 1u : 0u);
                                    if (nz) {
                                        sg.u.ch_pack[n_ch + off] = ((uint32_t)(uint16_t)(int16_t)dwt << 16) | t;
                                    }
                                    n_ch += cnt;
                                    if (n_ch > 32u) {
                                        flush_ch_pack_rare<false, MAX_H, LOGC>(n_ch, sg.u.ch_pack, coverers_soa, max_cov_deg, cov_uniform_deg, lane, sg.g, lc_L, half_p);
                                    }
                                }
                                uint32_t g_mw = simd_max(my_mw);
                                if (g_mw > 12288u) {
                                    uint32_t my_sum_w = 0u;
                                    n_ch = 0u;
                                    #pragma unroll
                                    for (uint32_t tw = 0u; tw < NW; tw++) {
                                        atomic_store_explicit(&sg.g[lane + (tw << 5)], 0, memory_order_relaxed);
                                    }
                                    simdgroup_barrier(mem_flags::mem_threadgroup);
                                    #pragma unroll
                                    for (uint32_t tw = 0u; tw < NW; tw++) {
                                        uint32_t t = lane + (tw << 5);
                                        bool is_uc = false;
                                        uint32_t wt = 0u;
                                        if (t < half_p) {
                                            wt = max(1u, w_pack_get(w_pack, tw) >> 1);
                                            w_pack_set(w_pack, tw, wt);
                                            if (((uc[tw] >> lane) & 1u) != 0u) {
                                                is_uc = true;
                                                my_sum_w += wt;
                                            }
                                        }
                                        uint32_t off = simd_prefix_exclusive_sum(is_uc ? 1u : 0u);
                                        uint32_t cnt = simd_sum(is_uc ? 1u : 0u);
                                        if (is_uc) {
                                            sg.u.ch_pack[n_ch + off] = (wt << 16) | t;
                                        }
                                        n_ch += cnt;
                                        if (n_ch > CH_FLUSH_LIM) {
                                            flush_ch_pack_rare<false, MAX_H, LOGC>(n_ch, sg.u.ch_pack, coverers_soa, max_cov_deg, cov_uniform_deg, lane, sg.g, lc_L, half_p);
                                        }
                                    }
                                    sum_w = simd_sum(my_sum_w);
                                    g_uc_lane = (lane < NW) ? uc[lane] : 0u;
                                    g_sum_w = sum_w;
                                    g_valid = true;
                                } else {
                                    sum_w = (uint32_t)((int32_t)sum_w + simd_sum(my_dsum));
                                    if (g_valid) g_sum_w = sum_w;
                                }
                                simdgroup_barrier(mem_flags::mem_threadgroup);
                            }

                            if (is_uniform_w) {
                                #pragma unroll
                                for (uint32_t k = 0u; k < NW; k++) {
                                    uint32_t v = (k << 5) + lane;
                                    uint32_t cnt = 0u;
                                    if (((alive_w[k] >> lane) & 1u) != 0u) {
                                        if (LOGC) {
                                            uint32_t o = v + half_p - 1u;
                                            #pragma unroll
                                            for (uint32_t w = 0u; w < NW; w++) {
                                                uint32_t uw = uc[w];
                                                if (uw != 0u) cnt += popcount(lc_win(lc_ld, o + (w << 5)) & uw);
                                            }
                                        } else {
                                        #pragma unroll
                                        for (uint32_t w = 0u; w < NW; w++) {
                                            uint32_t uw = uc[w];
                                            if (uw != 0u) cnt += popcount(masks_soa[w * MAX_H + v] & uw);
                                        }
                                        }
                                    }
                                    atomic_store_explicit(&sg.g[v], (int32_t)(cnt * 512u), memory_order_relaxed);
                                }
                                simdgroup_barrier(mem_flags::mem_threadgroup);
                            } else if (n_ch > 0u) {
                                sparse_add_coverers_soa<false, MAX_H, LOGC>(n_ch, sg.u.ch_pack, coverers_soa, max_cov_deg, cov_uniform_deg, lane, sg.g, lc_L, half_p);
                            }

                            uint32_t round_min_g = 0u;
                            extract_top_rem_sparse<NW, MAX_H, LOGC>(
                                alive_w, sg.g, (uint32_t)F.rem, sum_w, true, lane, sg,
                                tot_g, kth_g, g_next, round_min_g, lc_exp, lc_log, my_top_v
                            );
                            simdgroup_barrier(mem_flags::mem_threadgroup);
                            if (tot_g < sum_w) {
                                pruned_dual = true;
                                break;
                            }

                            uint32_t ub_m1 = tot_g - kth_g;
                            uint32_t round_del_cnt = 0u;
                            if (round_min_g < kth_g && (round_min_g + ub_m1 < sum_w)) {
                                #pragma unroll
                                for (uint32_t k = 0u; k < NW; k++) {
                                    uint32_t av = alive_w[k];
                                    if (av == 0u) continue;
                                    bool live = ((av >> lane) & 1u) != 0u;
                                    uint32_t gvk = live ? (uint32_t)max(0, atomic_load_explicit(&sg.g[(k << 5) + lane], memory_order_relaxed)) : 0u;
                                    bool del_here = live && gvk < kth_g && (gvk + ub_m1 < sum_w);
                                    uint32_t dmask = simd_or(del_here ? (1u << lane) : 0u);
                                    if (dmask != 0u) {
                                        alive_w[k] = av & ~dmask;
                                        round_del_cnt += popcount(dmask);
                                    }
                                }
                            }
                            bool any_del = (round_del_cnt != 0u);
                            if (any_del) {
                                any_del_total = true;
                                loop_del_dirty = true;
                                alive_na = (alive_na > round_del_cnt) ? (alive_na - round_del_cnt) : 0u;
                                if (alive_na < (uint32_t)F.rem) {
                                    pruned_dual = true;
                                    break;
                                }
                            }
                            if (wr == 0u && did_warm_r0 && !any_del && tot_g > sum_w + (sum_w >> 1) && (wr + 1u < node_max_wr)) {
                                reset_cold_next = true;
                                best_gap = 0xFFFFFFFFu;
                                stall_cnt = 0u;
                                continue;
                            }
                            uint32_t gap = (uint32_t)(fast::divide((float)(tot_g - sum_w), (float)max(1u, sum_w)) * 1024.0f);
                            if (use_fast_stall) {
                                if (any_del || gap + 4u < best_gap) {
                                    best_gap = gap;
                                    stall_cnt = 0u;
                                } else {
                                    if (gap < best_gap) best_gap = gap;
                                    stall_cnt += 1u;
                                    if (stall_cnt >= 3u) break;
                                }
                            } else if (any_del || gap < best_gap) {
                                best_gap = gap;
                            }
                            bool cont_wr = (wr + 1u < node_max_wr)
                                && (any_del || (tot_g <= sum_w + (sum_w >> 1)));
                            if (!cont_wr) break;
                        }

                        if (!pruned_dual) {
                            if (loop_del_dirty) {
                                flush_alive_to_forb<NW>(alive_w, half_p, lane, cur_forb);
                            }
                            if (any_del_total || (use_b3_defer_up && casc == 0u)) {
                                uint32_t g_pk2 = LOGC
                                    ? refresh_min_deg_regw<NW, MAX_H, LOGC>(uc, alive_w, half_p, lane, use_fast_rem3 ? 1u : 0u, lc_ld, w_pack)
                                    : refresh_min_deg_only<NW, MAX_H, LOGC>(uc, cur_forb, coverer_bits_soa, half_p, lane, use_fast_rem3 ? 1u : 0u, lc_ld, lc_exp, w_pack, use_s6_algo);
                                min_deg = g_pk2 >> 10;
                                chosen_bt = g_pk2 & 1023u;
                                if (min_deg == 0u) {
                                    pruned_dual = true;
                                }
                            }
                        }
                    }

                    if (pruned_dual) {
                        local_prunes += 1;
                        pruned_in_up = true;
                        break;
                    }

                    if ((any_del_total || (use_b3_defer_up && casc == 0u)) && min_deg == 1u && casc < 3u) {
                        casc += 1u;
                        continue;
                    }

                    if (lane == 0u) {
                        F.branch_t = (uint16_t)chosen_bt;
                        F.cand_pos = 0u;
                        F.sib_len = 0u;
                        F.sib_slack = 0u;
                    }
                    simdgroup_barrier(mem_flags::mem_threadgroup);

                    if (wg_ran_here && min_deg >= 1u && min_deg <= 32u && chosen_bt < half_p) {
                        if (lane == 0u) sg.aux_cnt = 0u;
                        simdgroup_barrier(mem_flags::mem_threadgroup);
                        uint32_t off0 = LOGC ? 0u : coverers_off[chosen_bt];
                        uint32_t off1 = LOGC ? params.max_cov_deg : coverers_off[chosen_bt + 1u];
                        uint32_t clen = off1 - off0;
                        const uint32_t nj_bt = half_p - chosen_bt;
                        for (uint32_t pos = 0u; pos < clen; pos += 32u) {
                            uint32_t idx = pos + lane;
                            uint32_t v = (idx < clen)
                                ? (LOGC ? lc_coverer((uint32_t)lc_L[idx], nj_bt, half_p) : (uint32_t)coverers_flat[off0 + idx])
                                : 0u;
                            bool is_cov = (v != 0u) && !bit_test(cur_forb, v);
                            uint32_t off = simd_prefix_exclusive_sum(is_cov ? 1u : 0u);
                            uint32_t cnt = simd_sum(is_cov ? 1u : 0u);
                            uint32_t base_m = (uint32_t)sg.aux_cnt;
                            if (is_cov && (base_m + off) < 32u) {
                                uint32_t gv = (uint32_t)max(0, atomic_load_explicit(&sg.g[v], memory_order_relaxed));
                                uint32_t drop_s = (gv > g_next) ? min(65535u, gv - g_next) : 0u;
                                uint32_t g_key = min(gv >> 4, 131071u);
                                uint32_t v_key = LOGC ? lc_raw_speed(lc_exp, v) : v;
                                sg.u.ch_packed[base_m + off] = (g_key << 15) | (v_key << 5) | (base_m + off);
                                sg.u.ch_packed[32u + base_m + off] = (drop_s << 10) | v;
                            }
                            if (lane == 0u) sg.aux_cnt = (uint16_t)min(32u, base_m + cnt);
                            simdgroup_barrier(mem_flags::mem_threadgroup);
                        }
                        uint32_t m = (uint32_t)sg.aux_cnt;
                        uint32_t sort_k = (lane < m) ? sg.u.ch_packed[lane] : 0u;
                        uint32_t sorted_k = simd_bitonic_sort_desc_32(sort_k, lane);
                        uint32_t vd_lane = (lane < m) ? sg.u.ch_packed[32u + (sorted_k & 31u)] : 0u;
                        uint32_t sib_slack_local = (tot_g >= sum_w) ? (tot_g - sum_w) : 0u;
                        uint32_t drop_lane = (lane < m) ? (vd_lane >> 10) : 0u;
                        uint32_t prior_drop = simd_prefix_exclusive_sum(drop_lane);
                        uint32_t m_eff = simd_sum((lane < m && prior_drop <= sib_slack_local) ? 1u : 0u);
                        m = m_eff;
                        if (lane >= m) vd_lane = 0u;
                        if (lane == 0u) {
                            F.sib_len = (uint16_t)m;
                            F.sib_slack = sib_slack_local;
                            F.cand_pos = 0u;
                        }
                        simdgroup_barrier(mem_flags::mem_threadgroup);
                        if (use_b1_delta && F.rem >= 3u && m >= 1u) {
                            const bool skip_root_la = use_s6_algo && (sp == 0);
                            uint32_t gv_lane = (lane < m) ? (uint32_t)max(0, atomic_load_explicit(&sg.g[vd_lane & 1023u], memory_order_relaxed)) : 0u;
                            uint32_t prev_sub_lane = 0u;
                            uint32_t last_c_sum = sum_w;
                            uint32_t keep_mask = skip_root_la
                                ? (((m >= 32u) ? 0xFFFFFFFFu : ((1u << m) - 1u)) & ~1u)
                                : 0u;
                            bool sv0_captured = false;
                            for (int si = skip_root_la ? 0 : ((int)m - 1); si >= 0; si--) {
                                uint32_t vd = simd_shuffle(vd_lane, (ushort)si);
                                uint32_t sv = vd & 1023u;
                                uint32_t g_sv = simd_shuffle(gv_lane, (ushort)si);
                                uint32_t c_sum_w = (sum_w > g_sv) ? (sum_w - g_sv) : 0u;
                                bool pruned_sv = false;
                                uint32_t c_tot = 0u;
                                uint32_t c_kth = 0u;
                                uint32_t c_g_next = 0u;
                                if (c_sum_w > 0u) {
                                    uint32_t cur_sub_lane = (lane < NW) ? (uc[lane] & (LOGC ? lc_word(lc_ld, sv, half_p, lane) : masks[sv * NW + lane])) : 0u;
                                    uint32_t add_lane = prev_sub_lane & ~cur_sub_lane;
                                    uint32_t chg_lane = prev_sub_lane ^ cur_sub_lane;
                                    uint32_t n_dwm = 0u;
                                    #pragma unroll
                                    for (uint32_t tw = 0u; tw < NW; tw++) {
                                        uint32_t chg_w = simd_shuffle(chg_lane, (ushort)tw);
                                        if (chg_w == 0u) continue;
                                        uint32_t add_w = simd_shuffle(add_lane, (ushort)tw);
                                        uint32_t t = lane + (tw << 5);
                                        bool is_d = (t < half_p) && (((chg_w >> lane) & 1u) != 0u);
                                        uint32_t off = simd_prefix_exclusive_sum(is_d ? 1u : 0u);
                                        uint32_t cnt = simd_sum(is_d ? 1u : 0u);
                                        if (is_d) {
                                            int32_t ws = (((add_w >> lane) & 1u) != 0u) ? (int32_t)w_pack_get(w_pack, tw) : -(int32_t)w_pack_get(w_pack, tw);
                                            sg.u.ch_pack[n_dwm + off] = ((uint32_t)(uint16_t)(int16_t)ws << 16) | t;
                                        }
                                        n_dwm += cnt;
                                        if (n_dwm > CH_FLUSH_LIM) {
                                            flush_ch_pack_rare<false, MAX_H, LOGC>(n_dwm, sg.u.ch_pack, coverers_soa, max_cov_deg, cov_uniform_deg, lane, sg.g, lc_L, half_p);
                                        }
                                    }
                                    simdgroup_barrier(mem_flags::mem_threadgroup);
                                    if (n_dwm > 0u) {
                                        sparse_add_coverers_soa<false, MAX_H, LOGC>(n_dwm, sg.u.ch_pack, coverers_soa, max_cov_deg, cov_uniform_deg, lane, sg.g, lc_L, half_p);
                                    }
                                    prev_sub_lane = cur_sub_lane;
                                    last_c_sum = c_sum_w;
                                    uint32_t c_rem = (uint32_t)F.rem - 1u;
                                    uint32_t c_dummy_min = 0u;
                                    extract_top_rem_sparse<NW, MAX_H, LOGC>(
                                        alive_w, sg.g, c_rem, c_sum_w, (use_child0_inh && si == 0), lane, sg,
                                        c_tot, c_kth, c_g_next, c_dummy_min, lc_exp, lc_log, my_top_v
                                    );
                                    if (use_child0_inh && si == 0) {
                                        simdgroup_barrier(mem_flags::mem_threadgroup);
                                    }
                                    if (c_tot < c_sum_w) {
                                        pruned_sv = true;
                                    }
                                }
                                if (pruned_sv) {
                                    local_prunes += 1;
                                    uint32_t drop_sv = vd >> 10;
                                    if (drop_sv > sib_slack_local) {
                                        keep_mask = 0u;
                                        break;
                                    }
                                    sib_slack_local -= drop_sv;
                                    if (lane == 0u) {
                                        bit_set(cur_forb, sv);
                                    }
                                    alive_w[sv >> 5] &= ~(1u << (sv & 31u));
                                    alive_na = (alive_na > 0u) ? (alive_na - 1u) : 0u;
                                    simdgroup_barrier(mem_flags::mem_threadgroup);
                                } else {
                                    keep_mask |= (1u << (uint32_t)si);
                                    if (use_child0_inh && si == 0 && c_sum_w > 0u && ((uint32_t)F.rem - 1u) >= params.wgain_min_rem) {
                                        inh_sum_w = c_sum_w;
                                        inh_tot_g = c_tot;
                                        inh_kth_g = c_kth;
                                        inh_g_next = c_g_next;
                                        sv0_captured = true;
                                    }
                                }
                            }
                            if (g_valid) {
                                g_uc_lane = (lane < NW) ? (uc[lane] & ~prev_sub_lane) : 0u;
                                g_sum_w = last_c_sum;
                            }
                            uint32_t out_m = popcount(keep_mask);
                            if (out_m == 0u) {
                                pruned_in_up = true;
                                break;
                            }
                            bool kept = (lane < m) && (((keep_mask >> lane) & 1u) != 0u);
                            uint32_t k_off = simd_prefix_exclusive_sum(kept ? 1u : 0u);
                            simdgroup_barrier(mem_flags::mem_threadgroup);
                            if (kept) sg.u.ch_packed[k_off] = vd_lane;
                            if (lane == 0u) {
                                F.sib_len = (uint16_t)out_m;
                                F.sib_slack = sib_slack_local;
                            }
                            simdgroup_barrier(mem_flags::mem_threadgroup);
                            m = out_m;
                            vd_lane = (lane < m) ? sg.u.ch_packed[lane] : 0u;
                            if (sv0_captured) {
                                inh_ready = true;
                            }
                        }
                        stk_set(stk_sib_vd, sp, vd_lane);
                    }
                    break;
                }
                if (pruned_in_up) {
                    sp -= 1;
                    if (sp >= 0) {
                        if (lane < NW) {
                            sg.cur_cov[lane] = stk_get(stk_cov_lane, sp);
                            sg.cur_forb[lane] = stk_get(stk_forb_lane, sp);
                        }
                        simdgroup_barrier(mem_flags::mem_threadgroup);
                    }
                    continue;
                }
            } else {
                if (F.sib_len == 0u && F.branch_t != 0xFFFEu) {
                    #pragma unroll
                    for (uint32_t w = 0u; w < NW; w++) {
                        uc[w] = (w < nw32) ? (full_word(half_p, w) & ~cur_cov[w]) : 0u;
                    }
                }
            }

            uint32_t bt = F.branch_t;
            uint32_t chosen_v = 0u;
            uint32_t next_cand_pos = 0u;
            uint32_t chosen_drop = 0u;
            if (F.sib_len > 0u) {
                uint32_t vd_lane = stk_get(stk_sib_vd, sp);
                uint32_t sv = vd_lane & 1023u;
                bool ok = (lane >= (uint32_t)F.cand_pos) && (lane < (uint32_t)F.sib_len)
                    && (sv > 0u) && !bit_test(cur_forb, sv);
                uint32_t first_pos = simd_min(ok ? lane : 32u);
                if (first_pos < 32u) {
                    uint32_t vd_pick = simd_shuffle(vd_lane, (ushort)first_pos);
                    chosen_v = vd_pick & 1023u;
                    chosen_drop = vd_pick >> 10;
                    next_cand_pos = first_pos + 1u;
                }
            } else if (bt == 0xFFFEu) {
                uint32_t start_v = (uint32_t)F.cand_pos;
                uint32_t best_v = 0xFFFFFFFFu;
                if (LOGC) {
                    // keep the legacy raw enumeration order: cand_pos is a raw speed in LOGC too.
                    for (uint32_t vr = start_v + lane; vr <= half_p; vr += 32u) {
                        if (vr >= 1u && !bit_test(cur_forb, (uint32_t)lc_log[vr] + 1u)) {
                            if (vr < best_v) best_v = vr;
                            break;
                        }
                    }
                    uint32_t g_v = simd_min(best_v);
                    if (g_v <= half_p) {
                        chosen_v = (uint32_t)lc_log[g_v] + 1u;
                        next_cand_pos = g_v + 1u;
                    }
                } else {
                for (uint32_t v = start_v + lane; v <= half_p; v += 32u) {
                    if (!bit_test(cur_forb, v)) {
                        if (v < best_v) best_v = v;
                        break;
                    }
                }
                uint32_t g_v = simd_min(best_v);
                if (g_v <= half_p) {
                    chosen_v = g_v;
                    next_cand_pos = g_v + 1u;
                }
                }
            } else {
                uint32_t off0 = LOGC ? 0u : coverers_off[bt];
                uint32_t off1 = LOGC ? params.max_cov_deg : coverers_off[bt + 1u];
                uint32_t len = off1 - off0;
                const uint32_t nj_b = half_p - bt;
                uint32_t my_best = 0u;
                for (uint32_t pos = 0u; pos < len; pos += 32u) {
                    uint32_t idx = pos + lane;
                    uint32_t v = (idx < len)
                        ? (LOGC ? lc_coverer((uint32_t)lc_L[idx], nj_b, half_p) : (uint32_t)coverers_flat[off0 + idx])
                        : 0u;
                    bool allowed = (idx < len) && !bit_test(cur_forb, v);
                    if (allowed) {
                        uint32_t cv_v = 0u;
                        if (!fresh || F.rem < params.wgain_min_rem) {
                            if (LOGC) {
                                #pragma unroll
                                for (uint32_t w = 0u; w < NW; w++) {
                                    cv_v += popcount(lc_word(lc_ld, v, half_p, w) & uc[w]);
                                }
                            } else {
                            device const uint32_t *mv = masks + v * NW;
                            #pragma unroll
                            for (uint32_t w = 0u; w < NW; w++) {
                                cv_v += popcount(mv[w] & uc[w]);
                            }
                            }
                        } else {
                            cv_v = min(255u, ((uint32_t)max(0, atomic_load_explicit(&sg.g[v], memory_order_relaxed)) + 31u) >> 5);
                        }
                        // LOGC: (cv << 20) | (raw << 10) | pos keeps the legacy argmax over (cv << 10) | raw.
                        uint32_t key = LOGC ? ((cv_v << 20) | (lc_raw_speed(lc_exp, v) << 10) | v) : ((cv_v << 10) | v);
                        if (key > my_best) my_best = key;
                    }
                }
                uint32_t g_best = simd_max(my_best);
                if (g_best != 0u) {
                    chosen_v = g_best & 1023u;
                }
            }

            if (chosen_v == 0u) {
                inh_ready = false;
                inh_o3_dirty = false;
                sp -= 1;
                if (sp >= 0) {
                    if (lane < NW) {
                        sg.cur_cov[lane] = stk_get(stk_cov_lane, sp);
                        sg.cur_forb[lane] = stk_get(stk_forb_lane, sp);
                    }
                    simdgroup_barrier(mem_flags::mem_threadgroup);
                }
                continue;
            }

            int csp = sp + 1;
            uint32_t old_cov_lane = (lane < NW) ? cur_cov[lane] : 0u;
            uint32_t old_forb_lane = (lane < NW) ? cur_forb[lane] : 0u;
            uint32_t par_forb_lane = old_forb_lane | ((lane == (chosen_v >> 5)) ? (1u << (chosen_v & 31u)) : 0u);
            if (lane < NW) {
                stk_set(stk_cov_lane, sp, old_cov_lane);
                stk_set(stk_forb_lane, sp, par_forb_lane);
                cur_cov[lane] = old_cov_lane | (LOGC ? (lc_word(lc_ld, chosen_v, half_p, lane) & full_word(half_p, lane)) : masks[chosen_v * NW + lane]);
                cur_forb[lane] = old_forb_lane;
            }
            if (lane == 0u) {
                if (F.sib_len > 0u) {
                    if (chosen_drop > F.sib_slack) {
                        F.cand_pos = F.sib_len;
                    } else {
                        F.sib_slack -= chosen_drop;
                        F.cand_pos = (uint16_t)next_cand_pos;
                    }
                } else {
                    F.cand_pos = (uint16_t)next_cand_pos;
                }
                sg.acc[F.depth] = (uint16_t)(LOGC ? lc_raw_speed(lc_exp, chosen_v) : chosen_v);
                sg.meta[csp].rem = F.rem - 1u;
                sg.meta[csp].depth = F.depth + 1u;
                sg.meta[csp].branch_t = 0xFFFFu;
                sg.meta[csp].cand_pos = 0u;
                sg.meta[csp].sib_len = 0u;
                sg.meta[csp].sib_slack = 0u;
            }
            simdgroup_barrier(mem_flags::mem_threadgroup);
            uint32_t child_rem = (uint32_t)sg.meta[csp].rem;
            uint32_t child_dep = (uint32_t)sg.meta[csp].depth;
            if (child_rem >= 1u) {
                if (LOGC) {
                    apply_o3_forb_lc<NW>(chosen_v, rho_lim, half_p, params.o3_len, lc_o3, lane, cur_forb);
                } else {
                    apply_o3_forb<NW>(chosen_v, rho_lim, params.p, half_p, params.p_barrett, o3_rfwd, o3_rinv, lane, cur_forb);
                }
            }
            bool o45_cut = false;
            if (child_rem >= 5u && (use_o4 || use_o5)) {
                if (use_o4 && !o4_mask_built) {
                    build_rank_less_mask<NW>(coverers_flat, coverers_off, item_t1, item_sigma, half_p, lane, sg.sigma_less);
                    o4_mask_built = true;
                }
                if (use_o5 && !o5_mask_built) {
                    build_rank_less_mask<NW>(coverers_flat, coverers_off, item_t2, item_tau, half_p, lane, sg.tau_less);
                    o5_mask_built = true;
                }
                o45_cut = (use_o4 && child_dep >= 4u && apply_o4_cut_and_forb_bm<NW>(
                    params,
                    coverers_flat,
                    coverers_off,
                    inv_mod_p,
                    sg.acc,
                    item_sigma,
                    item_t1,
                    sg.sigma_less,
                    child_dep,
                    chosen_v,
                    lane,
                    cur_forb
                )) || (use_o5 && child_dep >= 5u && apply_o5_cut_and_forb_bm<NW>(
                    params,
                    coverers_flat,
                    coverers_off,
                    inv_mod_p,
                    sg.acc,
                    item_tau,
                    item_t2,
                    sg.tau_less,
                    child_dep,
                    chosen_v,
                    lane,
                    cur_forb
                ));
            }
            if (o45_cut) {
                if (lane < NW) {
                    cur_cov[lane] = old_cov_lane;
                    cur_forb[lane] = par_forb_lane;
                }
                simdgroup_barrier(mem_flags::mem_threadgroup);
                inh_ready = false;
                inh_o3_dirty = false;
                if (lane == 0u) local_prunes += 1;
                continue;
            }
            if (inh_ready) {
                uint32_t o3_diff = (lane < NW) ? (cur_forb[lane] ^ old_forb_lane) : 0u;
                inh_o3_dirty = (simd_or(o3_diff) != 0u);
            }
            sp = csp;
        }
    }

    if (lane == 0u) {
        out_sg_stats[global_sg_id].nodes = local_nodes;
        out_sg_stats[global_sg_id].prunes = local_prunes;
    }
}

#define DEFINE_COVER_KERNEL(NAME, NW_V, MAX_H_V, COUNT_T, SGS_V) \
kernel void NAME( \
    constant GpuParams &params [[buffer(0)]], \
    device const uint32_t *masks [[buffer(1)]], \
    device const uint32_t *coverer_bits [[buffer(2)]], \
    device const uint16_t *coverers_flat [[buffer(3)]], \
    device const uint32_t *coverers_off [[buffer(4)]], \
    device const PackedWorkItem<NW_V> *items [[buffer(5)]], \
    device PackedWorkItem<NW_V> *overflow_out [[buffer(6)]], \
    device GpuLeaf *leaves_out [[buffer(7)]], \
    device atomic_uint *ctrl [[buffer(8)]], \
    device GpuSgStats *out_sg_stats [[buffer(9)]], \
    device const uint16_t *o3_rfwd [[buffer(10)]], \
    device const uint16_t *o3_rinv [[buffer(11)]], \
    device const uint16_t *inv4096 [[buffer(12)]], \
    device const uint16_t *inv_mod_p [[buffer(13)]], \
    device const uint16_t *rank1_flat [[buffer(14)]], \
    device const uint32_t *coverer_bits_soa [[buffer(15)]], \
    device const uint32_t *masks_soa [[buffer(16)]], \
    device const uint16_t *coverers_soa [[buffer(17)]], \
    uint tg_idx [[threadgroup_position_in_grid]], \
    uint lane [[thread_index_in_simdgroup]], \
    uint sg_id [[simdgroup_index_in_threadgroup]] \
) { \
    (void)coverers_soa; \
    threadgroup SgScratch<NW_V, MAX_H_V, COUNT_T> tg_mem[SGS_V]; \
    cover_dfs_impl<NW_V, MAX_H_V, COUNT_T, SGS_V>( \
        params, masks, coverer_bits, coverers_flat, coverers_off, \
        items, overflow_out, leaves_out, ctrl, out_sg_stats, \
        o3_rfwd, o3_rinv, inv4096, inv_mod_p, rank1_flat, coverer_bits_soa, masks_soa, \
        tg_mem[sg_id], tg_idx, lane, sg_id); \
}

#define DEFINE_FAST_COVER_KERNEL(NAME, NW_V, MAX_H_V, SGS_V) \
kernel void NAME( \
    constant GpuParams &params [[buffer(0)]], \
    device const uint32_t *masks [[buffer(1)]], \
    device const uint32_t *coverer_bits [[buffer(2)]], \
    device const uint16_t *coverers_flat [[buffer(3)]], \
    device const uint32_t *coverers_off [[buffer(4)]], \
    device const PackedWorkItem<NW_V> *items [[buffer(5)]], \
    device PackedWorkItem<NW_V> *overflow_out [[buffer(6)]], \
    device GpuLeaf *leaves_out [[buffer(7)]], \
    device atomic_uint *ctrl [[buffer(8)]], \
    device GpuSgStats *out_sg_stats [[buffer(9)]], \
    device const uint16_t *o3_rfwd [[buffer(10)]], \
    device const uint16_t *o3_rinv [[buffer(11)]], \
    device const uint16_t *inv4096 [[buffer(12)]], \
    device const uint16_t *inv_mod_p [[buffer(13)]], \
    device const uint16_t *rank1_flat [[buffer(14)]], \
    device const uint32_t *coverer_bits_soa [[buffer(15)]], \
    device const uint32_t *masks_soa [[buffer(16)]], \
    device const uint16_t *coverers_soa [[buffer(17)]], \
    uint tg_idx [[threadgroup_position_in_grid]], \
    uint lane [[thread_index_in_simdgroup]], \
    uint sg_id [[simdgroup_index_in_threadgroup]] \
) { \
    (void)inv4096; (void)rank1_flat; \
    threadgroup FastSgScratch<NW_V, MAX_H_V> tg_mem[SGS_V]; \
    cover_dfs_fast_impl<NW_V, MAX_H_V, SGS_V, false>( \
        params, masks, coverer_bits, coverers_flat, coverers_off, \
        items, overflow_out, leaves_out, ctrl, out_sg_stats, \
        o3_rfwd, o3_rinv, inv_mod_p, coverer_bits_soa, masks_soa, coverers_soa, \
        masks, coverers_soa, coverers_soa, coverers_soa, coverers_soa, (device const uint8_t *)masks, \
        tg_mem[sg_id], tg_idx, lane, sg_id); \
}

#define DEFINE_FASTLOG_COVER_KERNEL(NAME, NW_V, MAX_H_V, SGS_V) \
kernel void NAME( \
    constant GpuParams &params [[buffer(0)]], \
    device const uint32_t *masks [[buffer(1)]], \
    device const uint32_t *coverer_bits [[buffer(2)]], \
    device const uint16_t *coverers_flat [[buffer(3)]], \
    device const uint32_t *coverers_off [[buffer(4)]], \
    device const PackedWorkItem<NW_V> *items [[buffer(5)]], \
    device PackedWorkItem<NW_V> *overflow_out [[buffer(6)]], \
    device GpuLeaf *leaves_out [[buffer(7)]], \
    device atomic_uint *ctrl [[buffer(8)]], \
    device GpuSgStats *out_sg_stats [[buffer(9)]], \
    device const uint16_t *o3_rfwd [[buffer(10)]], \
    device const uint16_t *o3_rinv [[buffer(11)]], \
    device const uint16_t *inv_mod_p [[buffer(13)]], \
    device const uint32_t *lc_ld [[buffer(18)]], \
    device const uint16_t *lc_exp [[buffer(19)]], \
    device const uint16_t *lc_log [[buffer(20)]], \
    device const uint16_t *lc_L [[buffer(21)]], \
    device const uint16_t *lc_o3 [[buffer(22)]], \
    device const uint8_t *warm_w_buf [[buffer(23)]], \
    uint tg_idx [[threadgroup_position_in_grid]], \
    uint lane [[thread_index_in_simdgroup]], \
    uint sg_id [[simdgroup_index_in_threadgroup]] \
) { \
    threadgroup FastSgScratch<NW_V, MAX_H_V> tg_mem[SGS_V]; \
    cover_dfs_fast_impl<NW_V, MAX_H_V, SGS_V, true>( \
        params, masks, coverer_bits, coverers_flat, coverers_off, \
        items, overflow_out, leaves_out, ctrl, out_sg_stats, \
        o3_rfwd, o3_rinv, inv_mod_p, masks, masks, coverers_flat, \
        lc_ld, lc_exp, lc_log, lc_L, lc_o3, warm_w_buf, \
        tg_mem[sg_id], tg_idx, lane, sg_id); \
}

#if !defined(LR_SELECT_NW) || LR_SELECT_NW == 4
DEFINE_COVER_KERNEL(cover_dfs_simd_nw4, 4u, 128u, uint8_t, 4u)
DEFINE_FAST_COVER_KERNEL(cover_dfs_fast_nw4, 4u, 128u, 4u)
DEFINE_FASTLOG_COVER_KERNEL(cover_dfs_fastlog_nw4, 4u, 128u, 4u)
#endif
#if !defined(LR_SELECT_NW) || LR_SELECT_NW == 5
DEFINE_COVER_KERNEL(cover_dfs_simd_nw5, 5u, 160u, uint8_t, 4u)
DEFINE_FAST_COVER_KERNEL(cover_dfs_fast_nw5, 5u, 160u, 4u)
DEFINE_FASTLOG_COVER_KERNEL(cover_dfs_fastlog_nw5, 5u, 160u, 4u)
#endif
#if !defined(LR_SELECT_NW) || LR_SELECT_NW == 7
DEFINE_COVER_KERNEL(cover_dfs_simd_nw7, 7u, 224u, uint8_t, 4u)
DEFINE_FAST_COVER_KERNEL(cover_dfs_fast_nw7, 7u, 224u, 4u)
DEFINE_FASTLOG_COVER_KERNEL(cover_dfs_fastlog_nw7, 7u, 224u, 4u)
#endif
#if !defined(LR_SELECT_NW) || LR_SELECT_NW == 8
DEFINE_COVER_KERNEL(cover_dfs_simd_nw8, 8u, 256u, uint8_t, 4u)
DEFINE_FAST_COVER_KERNEL(cover_dfs_fast_nw8, 8u, 256u, 4u)
DEFINE_FASTLOG_COVER_KERNEL(cover_dfs_fastlog_nw8, 8u, 256u, 4u)
#endif
#if !defined(LR_SELECT_NW) || LR_SELECT_NW == 10
DEFINE_COVER_KERNEL(cover_dfs_simd_nw10, 10u, 320u, uint8_t, 4u)
DEFINE_FAST_COVER_KERNEL(cover_dfs_fast_nw10, 10u, 320u, 4u)
DEFINE_FASTLOG_COVER_KERNEL(cover_dfs_fastlog_nw10, 10u, 320u, 4u)
#endif
#if !defined(LR_SELECT_NW) || LR_SELECT_NW == 12
DEFINE_COVER_KERNEL(cover_dfs_simd_nw12, 12u, 384u, uint8_t, 2u)
DEFINE_FAST_COVER_KERNEL(cover_dfs_fast_nw12, 12u, 384u, 4u)
DEFINE_FASTLOG_COVER_KERNEL(cover_dfs_fastlog_nw12, 12u, 384u, 4u)
#endif
#if !defined(LR_SELECT_NW) || LR_SELECT_NW == 14
DEFINE_COVER_KERNEL(cover_dfs_simd_nw14, 14u, 448u, uint8_t, 2u)
DEFINE_FAST_COVER_KERNEL(cover_dfs_fast_nw14, 14u, 448u, 4u)
DEFINE_FASTLOG_COVER_KERNEL(cover_dfs_fastlog_nw14, 14u, 448u, 4u)
#endif
#if !defined(LR_SELECT_NW) || LR_SELECT_NW == 16
DEFINE_COVER_KERNEL(cover_dfs_simd_nw16, 16u, 512u, uint8_t, 2u)
DEFINE_FAST_COVER_KERNEL(cover_dfs_fast_nw16, 16u, 512u, 4u)
DEFINE_FASTLOG_COVER_KERNEL(cover_dfs_fastlog_nw16, 16u, 512u, 4u)
#endif
#if !defined(LR_SELECT_NW) || LR_SELECT_NW == 20
DEFINE_COVER_KERNEL(cover_dfs_simd_nw20, 20u, 640u, uint16_t, 2u)
DEFINE_FAST_COVER_KERNEL(cover_dfs_fast_nw20, 20u, 640u, 4u)
DEFINE_FASTLOG_COVER_KERNEL(cover_dfs_fastlog_nw20, 20u, 640u, 4u)
#endif
