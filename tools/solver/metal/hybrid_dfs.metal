// Purpose-built Metal GPU kernel for Silver Theorem H (`lr_hybrid`) — Breakthrough B5:
// 1. `hybrid_cov2_dfs_nw{4,8}`: SIMD-group-cooperative inclusion-minimal cover DFS with
//    `(cov, cov2, cand)` bitsets in LogCDFS discrete-log Hankel coordinates (threadgroup-cached
//    `<= 2 KB` window table + `exp_tbl`), warp-parallel O3/O4/O5 symmetry breaking & exact O5
//    leaf canonicalization, 32-lane batched leaf canonicalization + orbit-invariant 128-bit
//    `l1_hash` + fused `is_tight_mod_p`, popcount-based weighted-gain `(B)/(E)` pruning,
//    fast warp-parallel `rem == 1` / `rem == 2` leaf handlers, and lossless stack spilling.
// 2. `hybrid_census_lift_nw{4,8}`: SIMD-group-cooperative streaming `|C| = n` census-lift kernel
//    running warp-parallel `e = 1` SAT + `wshift`, `e = 2` zero-division Barrett SAT + `wshift`,
//    and `e = 3` quick empty/unit filter, routing only tight orbits / deep survivors to CPU fallback.

#include <metal_stdlib>
using namespace metal;

constant uint32_t MAX_N = 24u;
constant uint32_t MAX_STACK = 19u;
constant uint32_t MAX_CL_E2_NW4 = 256u;
constant uint32_t MAX_CL_E2_NW8 = 384u;
constant uint32_t MAX_SAT_STK = 26u;

constant uint32_t CTRL_NEXT_ITEM      = 0u;
constant uint32_t CTRL_CENSUS_CNT     = 1u;
constant uint32_t CTRL_TREE_CNT       = 2u;
constant uint32_t CTRL_OV_CNT         = 3u;
constant uint32_t CTRL_FALLBACK_CNT   = 4u;
constant uint32_t CTRL_TRUNCATED      = 5u;
constant uint32_t CTRL_LIFT_NEXT      = 6u;
constant uint32_t CTRL_LIFT_CLOSED    = 7u;
constant uint32_t CTRL_LIFT_E1_KILLED = 8u;
constant uint32_t CTRL_LIFT_E2_KILLED = 9u;
constant uint32_t CTRL_LIFT_E3_KILLED = 10u;
constant uint32_t CTRL_LIFT_E4_KILLED = 11u;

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

// Compact 24-byte device-only census item streamed from Kernel 1 -> Kernel 2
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
// Small helpers & exact 128-bit splitmix64 orbit-invariant hash
// ============================================================================

inline uint32_t ballot32(bool b) {
    return (uint32_t)((simd_vote::vote_t)simd_ballot(b));
}

inline uint32_t mod_add_m(uint32_t a, uint32_t b, uint32_t m) {
    uint32_t s = a + b;
    return (s >= m) ? (s - m) : s;
}

inline uint32_t mod_sub_m(uint32_t a, uint32_t b, uint32_t m) {
    return (a >= b) ? (a - b) : (a + m - b);
}

inline uint64_t splitmix64_mix(uint64_t x) {
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

inline void l1_tuple_hash128(
    uint32_t p,
    const thread uint16_t *sorted_raw,
    uint32_t len,
    thread uint64_t &out_lo,
    thread uint64_t &out_hi
) {
    uint64_t h0 = 0x243f6a8885a308d3ULL ^ ((uint64_t)len << 32) ^ (uint64_t)p;
    uint64_t h1 = 0x13198a2e03707344ULL ^ ((uint64_t)p << 32) ^ (uint64_t)len;
    for (uint32_t i = 0u; i < len; i++) {
        uint64_t v = (uint64_t)sorted_raw[i];
        h0 = splitmix64_mix(h0 ^ (v * 0x9e3779b97f4a7c15ULL));
        h1 = splitmix64_mix(h1 ^ ((v * 0xd1b54a32d192ed03ULL) + 0x517cc1b727220a95ULL));
    }
    out_lo = splitmix64_mix(h0 ^ 0xe7037ed1a0b428dbULL);
    out_hi = splitmix64_mix(h1 ^ 0xa0761d6478bd642fULL);
}

inline void insertion_sort_u16(thread uint16_t *arr, uint32_t len) {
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

inline void add_u128(
    thread uint64_t &acc_lo,
    thread uint64_t &acc_hi,
    uint64_t add_lo,
    uint64_t add_hi
) {
    uint64_t nlo = acc_lo + add_lo;
    uint64_t carry = (nlo < acc_lo) ? 1ULL : 0ULL;
    acc_lo = nlo;
    acc_hi = acc_hi + add_hi + carry;
}

inline uint32_t hankel_word_tg(
    const threadgroup uint32_t *tg_hankel,
    uint32_t idx,
    uint32_t w,
    uint32_t last_w,
    uint32_t tail_mask
) {
    if (w > last_w) return 0u;
    uint32_t v = tg_hankel[idx + (w << 5)];
    return (w == last_w) ? (v & tail_mask) : v;
}

// ============================================================================
// Exact O5 Leaf Canonicalization + Fused Lex-Min Hash & Tight-mod-p Check
// ============================================================================

inline bool leaf_is_canonical_o5_log(
    const thread uint8_t *c_log,
    const thread uint16_t *sorted_raw,
    uint32_t len,
    uint32_t m,
    uint32_t num_rho,
    uint16_t o5_id,
    const threadgroup uint16_t *tg_exp,
    const device uint16_t *root_rank_log,
    const device uint8_t *rank1_log,
    const device uint8_t *rank2_log
) {
    if (len <= 1u || num_rho == 0u) return true;
    uint16_t rho = 0xFFFFu;
    for (uint32_t i = 0u; i < len; i++) {
        uint16_t r = root_rank_log[c_log[i]];
        if (r < rho) rho = r;
    }
    uint8_t st = 0xFFu;
    uint8_t tt = 0xFFu;
    const device uint8_t *rk1 = nullptr;
    const device uint8_t *rk2 = nullptr;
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

    uint8_t u_log[MAX_N];
    uint16_t u_raw[MAX_N];
    for (uint32_t si = 0u; si < len; si++) {
        uint32_t s = c_log[si];
        if (s == 0u) continue;
        uint16_t ru = 0xFFFFu;
        for (uint32_t i = 0u; i < len; i++) {
            uint32_t y = mod_sub_m(c_log[i], s, m);
            u_log[i] = (uint8_t)y;
            uint16_t r = root_rank_log[y];
            if (r < ru) ru = r;
        }
        if (ru < rho) return false;
        if (ru > rho) continue;
        if ((uint32_t)rho < num_rho) {
            uint8_t su = 0xFFu;
            for (uint32_t i = 0u; i < len; i++) {
                uint8_t r = rk1[u_log[i]];
                if (r < su) su = r;
            }
            if (su < st) return false;
            if (su > st) continue;
            if (st != 0xFFu && o5_id != 0xFFFFu) {
                uint8_t tu = 0xFFu;
                for (uint32_t i = 0u; i < len; i++) {
                    uint8_t r = rk2[u_log[i]];
                    if (r < tu) tu = r;
                }
                if (tu < tt) return false;
                if (tu > tt) continue;
            }
        }
        for (uint32_t i = 0u; i < len; i++) {
            u_raw[i] = tg_exp[u_log[i]];
        }
        insertion_sort_u16(u_raw, len);
        for (uint32_t i = 0u; i < len; i++) {
            if (u_raw[i] < sorted_raw[i]) return false;
            if (u_raw[i] > sorted_raw[i]) break;
        }
    }
    return true;
}

// Computes exact orbit-invariant 128-bit lex-min hash AND fuses `is_tight_mod_p`:
// a distinct `len`-set lies in the (Z/pZ)* unit-orbit of {1..len} iff its lex-min
// representative `best` satisfies `best[len - 1] == len`!
inline bool canon_lex_min_hash_and_tight_log(
    const thread uint8_t *c_log,
    uint32_t len,
    uint32_t p,
    uint32_t m,
    const threadgroup uint16_t *tg_exp,
    thread uint64_t &out_lo,
    thread uint64_t &out_hi
) {
    if (len <= 1u) {
        uint16_t tmp[1];
        tmp[0] = (len == 1u) ? tg_exp[c_log[0]] : 0u;
        l1_tuple_hash128(p, tmp, len, out_lo, out_hi);
        return (len == 1u);
    }
    uint16_t min_r = 0xFFFFu;
    for (uint32_t si = 0u; si < len; si++) {
        uint32_t sx = c_log[si];
        for (uint32_t yi = 0u; yi < len; yi++) {
            if (yi == si) continue;
            uint16_t r = tg_exp[mod_sub_m(c_log[yi], sx, m)];
            if (r < min_r) min_r = r;
        }
    }
    uint16_t best[MAX_N];
    uint16_t tmp[MAX_N];
    for (uint32_t i = 0u; i < len; i++) best[i] = 0xFFFFu;
    for (uint32_t si = 0u; si < len; si++) {
        uint32_t sx = c_log[si];
        bool has_min = false;
        for (uint32_t yi = 0u; yi < len; yi++) {
            if (yi != si && tg_exp[mod_sub_m(c_log[yi], sx, m)] == min_r) {
                has_min = true;
                break;
            }
        }
        if (!has_min) continue;
        for (uint32_t yi = 0u; yi < len; yi++) {
            tmp[yi] = tg_exp[mod_sub_m(c_log[yi], sx, m)];
        }
        insertion_sort_u16(tmp, len);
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
    l1_tuple_hash128(p, best, len, out_lo, out_hi);
    bool is_std = (best[len - 1u] == (uint16_t)len);
    bool is_u19 = (len == 19u && best[16] == 17u && best[17] == 19u && best[18] == 36u);
    return is_std || is_u19;
}

// ============================================================================
// O3 / O4 / O5 Cuts & Forbid Propagation
// ============================================================================

template<uint32_t NW>
inline void apply_o3_forb_log_tg(
    threadgroup uint32_t *cand,
    uint32_t xi,
    uint16_t rho,
    uint32_t m,
    const device uint16_t *r_less_log
) {
    if (rho == 0xFFFFu || rho == 0u) return;
    for (uint32_t k = 0u; k < (uint32_t)rho; k++) {
        uint32_t rl = r_less_log[k];
        uint32_t p1 = mod_add_m(xi, rl, m);
        uint32_t q1 = mod_sub_m(xi, rl, m);
        cand[p1 >> 5] &= ~(1u << (p1 & 31u));
        cand[q1 >> 5] &= ~(1u << (q1 & 31u));
    }
}

template<uint32_t NW>
inline void apply_o3_forb_log_priv(
    thread uint32_t *cand,
    uint32_t xi,
    uint16_t rho,
    uint32_t m,
    const device uint16_t *r_less_log
) {
    if (rho == 0xFFFFu || rho == 0u) return;
    for (uint32_t k = 0u; k < (uint32_t)rho; k++) {
        uint32_t rl = r_less_log[k];
        uint32_t p1 = mod_add_m(xi, rl, m);
        uint32_t q1 = mod_sub_m(xi, rl, m);
        cand[p1 >> 5] &= ~(1u << (p1 & 31u));
        cand[q1 >> 5] &= ~(1u << (q1 & 31u));
    }
}

// Warp-parallel O4 + O5 cut check across lanes `si = lane < depth`!
template<uint32_t NW>
inline bool o4_o5_cut_warp(
    const threadgroup uint8_t *chosen,
    uint32_t depth,
    uint16_t rho,
    uint16_t sigma,
    uint16_t o5_id,
    uint32_t m,
    uint32_t num_rho,
    const device uint8_t *rank1_log,
    const device uint8_t *rank2_log,
    uint32_t lane
) {
    bool do_o4 = (depth >= 3u) && ((uint32_t)rho < num_rho) && (sigma != 0xFFFFu);
    bool do_o5 = (depth >= 4u) && (o5_id != 0xFFFFu);
    if (!do_o4 && !do_o5) return false;

    uint32_t pre[NW];
    for (uint32_t w = 0u; w < NW; w++) pre[w] = 0u;
    for (uint32_t i = 0u; i < depth; i++) {
        uint32_t v = chosen[i];
        pre[v >> 5] |= (1u << (v & 31u));
    }

    uint32_t lo = depth - 1u;
    uint32_t new_v = chosen[lo];
    bool my_cut = false;

    if (lane < depth) {
        uint32_t s = chosen[lane];
        if (s != 0u) {
            uint32_t r_rho = chosen[1];
            uint32_t b1 = mod_add_m(s, r_rho, m);
            bool hb1 = ((pre[b1 >> 5] >> (b1 & 31u)) & 1u) != 0u;
            if (do_o4 && hb1) {
                const device uint8_t *rk1 = rank1_log + ((uint32_t)rho * m);
                uint8_t sig8 = (uint8_t)sigma;
                bool bnew = (lane < lo) && (b1 == new_v);
                uint32_t a_lo = (lane >= lo || bnew) ? 0u : lo;
                for (uint32_t ai = a_lo; ai < depth; ai++) {
                    if (rk1[mod_sub_m(chosen[ai], s, m)] < sig8) {
                        my_cut = true;
                        break;
                    }
                }
            }
            if (!my_cut && do_o5 && hb1) {
                const device uint8_t *rk2 = rank2_log + ((uint32_t)o5_id * m);
                uint8_t tau = rk2[chosen[3]];
                if (tau != 0xFFu) {
                    uint32_t s_sig = chosen[2];
                    uint32_t b2 = mod_add_m(s, s_sig, m);
                    if (((pre[b2 >> 5] >> (b2 & 31u)) & 1u) != 0u) {
                        bool bnew = (lane < lo) && (b1 == new_v || b2 == new_v);
                        uint32_t a_lo = (lane >= lo || bnew) ? 0u : lo;
                        for (uint32_t ai = a_lo; ai < depth; ai++) {
                            if (rk2[mod_sub_m(chosen[ai], s, m)] < tau) {
                                my_cut = true;
                                break;
                            }
                        }
                    }
                }
            }
        }
    }
    return simd_any(my_cut);
}

// Warp-parallel O4 + O5 forbid propagation across lanes `lane < depth`!
template<uint32_t NW>
inline void apply_o4_o5_forb_warp(
    const threadgroup uint8_t *chosen,
    uint32_t depth,
    uint16_t rho,
    uint16_t sigma,
    uint16_t o5_id,
    uint32_t m,
    uint32_t num_rho,
    uint32_t max_l_stride,
    const device uint8_t *rank1_log,
    const device uint16_t *s_less_log,
    const device uint8_t *rank2_log,
    const device uint16_t *t_less_log,
    threadgroup uint32_t *cand,
    uint32_t lane
) {
    bool do_o4 = (depth >= 3u) && ((uint32_t)rho < num_rho) && (sigma > 0u) && (sigma != 0xFFFFu);
    bool do_o5 = (depth >= 4u) && (o5_id != 0xFFFFu);
    if (!do_o4 && !do_o5) return;

    uint32_t pre[NW];
    uint32_t kill[NW];
    for (uint32_t w = 0u; w < NW; w++) { pre[w] = 0u; kill[w] = 0u; }
    for (uint32_t i = 0u; i < depth; i++) {
        uint32_t v = chosen[i];
        pre[v >> 5] |= (1u << (v & 31u));
    }

    uint32_t lo = depth - 1u;
    uint32_t new_v = chosen[lo];
    uint32_t r_rho = chosen[1];

    if (do_o4 && lane < depth) {
        const device uint8_t *rk1 = rank1_log + ((uint32_t)rho * m);
        const device uint16_t *s_less = s_less_log + ((uint32_t)rho * max_l_stride);
        uint8_t sig8 = (uint8_t)sigma;
        uint32_t s = chosen[lane];
        if (s != 0u) {
            uint32_t b1 = mod_add_m(s, r_rho, m);
            if (((pre[b1 >> 5] >> (b1 & 31u)) & 1u) != 0u) {
                if (lane >= lo || b1 == new_v) {
                    for (uint32_t k = 0u; k < (uint32_t)sigma; k++) {
                        uint32_t fv = mod_add_m(s, s_less[k], m);
                        kill[fv >> 5] |= (1u << (fv & 31u));
                    }
                }
            } else if (lane >= lo) {
                for (uint32_t ai = 0u; ai < depth; ai++) {
                    if (rk1[mod_sub_m(chosen[ai], s, m)] < sig8) {
                        kill[b1 >> 5] |= (1u << (b1 & 31u));
                        break;
                    }
                }
            } else if (rk1[mod_sub_m(new_v, s, m)] < sig8) {
                kill[b1 >> 5] |= (1u << (b1 & 31u));
            }
        }
        uint32_t x = mod_sub_m(chosen[lane], r_rho, m);
        if (x > 0u) {
            if (lane == lo) {
                for (uint32_t ai = 0u; ai < depth; ai++) {
                    if (rk1[mod_sub_m(chosen[ai], x, m)] < sig8) {
                        kill[x >> 5] |= (1u << (x & 31u));
                        break;
                    }
                }
            } else if (rk1[mod_sub_m(new_v, x, m)] < sig8) {
                kill[x >> 5] |= (1u << (x & 31u));
            }
        }
    }

    if (do_o5 && lane < depth) {
        const device uint8_t *rk2 = rank2_log + ((uint32_t)o5_id * m);
        uint8_t tau = rk2[chosen[3]];
        if (tau > 0u && tau != 0xFFu) {
            const device uint16_t *t_less = t_less_log + ((uint32_t)o5_id * max_l_stride);
            uint32_t s_sig = chosen[2];
            uint32_t s = chosen[lane];
            if (s != 0u) {
                uint32_t b1 = mod_add_m(s, r_rho, m);
                uint32_t b2 = mod_add_m(s, s_sig, m);
                bool hb1 = ((pre[b1 >> 5] >> (b1 & 31u)) & 1u) != 0u;
                bool hb2 = ((pre[b2 >> 5] >> (b2 & 31u)) & 1u) != 0u;
                if (hb1 && hb2) {
                    if (lane >= lo || b1 == new_v || b2 == new_v) {
                        for (uint32_t k = 0u; k < (uint32_t)tau; k++) {
                            uint32_t fv = mod_add_m(s, t_less[k], m);
                            kill[fv >> 5] |= (1u << (fv & 31u));
                        }
                    }
                } else if (hb1) {
                    if (lane >= lo || b1 == new_v) {
                        for (uint32_t ai = 0u; ai < depth; ai++) {
                            if (rk2[mod_sub_m(chosen[ai], s, m)] < tau) {
                                kill[b2 >> 5] |= (1u << (b2 & 31u));
                                break;
                            }
                        }
                    } else if (rk2[mod_sub_m(new_v, s, m)] < tau) {
                        kill[b2 >> 5] |= (1u << (b2 & 31u));
                    }
                } else if (hb2) {
                    if (lane >= lo || b2 == new_v) {
                        for (uint32_t ai = 0u; ai < depth; ai++) {
                            if (rk2[mod_sub_m(chosen[ai], s, m)] < tau) {
                                kill[b1 >> 5] |= (1u << (b1 & 31u));
                                break;
                            }
                        }
                    } else if (rk2[mod_sub_m(new_v, s, m)] < tau) {
                        kill[b1 >> 5] |= (1u << (b1 & 31u));
                    }
                }
            }
            uint32_t x = mod_sub_m(chosen[lane], r_rho, m);
            if (x > 0u) {
                uint32_t b2 = mod_add_m(x, s_sig, m);
                if (((pre[b2 >> 5] >> (b2 & 31u)) & 1u) != 0u) {
                    if (lane >= lo || b2 == new_v) {
                        for (uint32_t ai = 0u; ai < depth; ai++) {
                            if (rk2[mod_sub_m(chosen[ai], x, m)] < tau) {
                                kill[x >> 5] |= (1u << (x & 31u));
                                break;
                            }
                        }
                    } else if (rk2[mod_sub_m(new_v, x, m)] < tau) {
                        kill[x >> 5] |= (1u << (x & 31u));
                    }
                }
            }
        }
    }

    for (uint32_t w = 0u; w < NW; w++) {
        uint32_t kw = simd_or(kill[w]);
        if (lane == 0u) cand[w] &= ~kw;
    }
}

// ============================================================================
// Leaf emission: O5 canonicalize -> fused lex-min hash & tight -> stream to K2/tree
// ============================================================================

inline void emit_leaf_lane(
    const thread uint8_t *c_log,
    uint32_t len,
    uint16_t o5_id,
    constant HybridGpuParams &P,
    const threadgroup uint16_t *tg_exp,
    const device uint16_t *root_rank_log,
    const device uint8_t *rank1_log,
    const device uint8_t *rank2_log,
    device atomic_uint *ctrl,
    device HybridCensusItem *census_buf,
    device HybridLeaf *tree_buf,
    device HybridLeaf *fallback_buf,
    thread uint64_t &my_l1,
    thread uint64_t &my_cens,
    thread uint64_t &my_tree,
    thread uint64_t &my_h_lo,
    thread uint64_t &my_h_hi,
    thread uint64_t &my_n_leaves,
    threadgroup uint32_t *sg_size_hist_lt_n
) {
    uint16_t sorted_raw[MAX_N];
    for (uint32_t i = 0u; i < len; i++) {
        sorted_raw[i] = tg_exp[c_log[i]];
    }
    insertion_sort_u16(sorted_raw, len);
    if (!leaf_is_canonical_o5_log(
            c_log, sorted_raw, len, P.m, P.num_rho, o5_id,
            tg_exp, root_rank_log, rank1_log, rank2_log)) {
        return;
    }

    my_l1 += 1ULL;
    uint64_t hlo = 0ULL, hhi = 0ULL;
    bool may_tight = canon_lex_min_hash_and_tight_log(c_log, len, P.p, P.m, tg_exp, hlo, hhi);
    add_u128(my_h_lo, my_h_hi, hlo, hhi);
    if (len == P.n) {
        my_n_leaves += 1ULL;
    } else {
        sg_size_hist_lt_n[len] += 1u;
    }

    if (len > P.s0) {
        my_cens += 1ULL;
        if (may_tight || P.max_e == 0u) {
            uint32_t idx = atomic_fetch_add_explicit(&ctrl[CTRL_FALLBACK_CNT], 1u, memory_order_relaxed);
            if (idx < P.max_fallback) {
                HybridLeaf lf;
                for (uint32_t i = 0u; i < len; i++) lf.vals[i] = sorted_raw[i];
                for (uint32_t i = len; i < MAX_N; i++) lf.vals[i] = 0u;
                lf.len = (uint16_t)len;
                lf.flags = may_tight ? 1u : 0u;
                fallback_buf[idx] = lf;
            } else {
                atomic_store_explicit(&ctrl[CTRL_TRUNCATED], 1u, memory_order_relaxed);
            }
            return;
        }
        // Stream compact 24-byte cover directly into device census_buf for Kernel 2!
        uint32_t idx = atomic_fetch_add_explicit(&ctrl[CTRL_CENSUS_CNT], 1u, memory_order_relaxed);
        if (idx < P.max_census) {
            HybridCensusItem ci;
            for (uint32_t i = 0u; i < len; i++) ci.c_log[i] = c_log[i];
            for (uint32_t i = len; i < MAX_N; i++) ci.c_log[i] = 0u;
            census_buf[idx] = ci;
        } else {
            atomic_store_explicit(&ctrl[CTRL_TRUNCATED], 1u, memory_order_relaxed);
        }
    } else {
        my_tree += 1ULL;
        uint32_t idx = atomic_fetch_add_explicit(&ctrl[CTRL_TREE_CNT], 1u, memory_order_relaxed);
        if (idx < P.max_tree) {
            HybridLeaf lf;
            for (uint32_t i = 0u; i < len; i++) lf.vals[i] = sorted_raw[i];
            for (uint32_t i = len; i < MAX_N; i++) lf.vals[i] = 0u;
            lf.len = (uint16_t)len;
            lf.flags = 0u;
            tree_buf[idx] = lf;
        } else {
            atomic_store_explicit(&ctrl[CTRL_TRUNCATED], 1u, memory_order_relaxed);
        }
    }
}

// ============================================================================
// Kernel 1: Compact-SMEM SIMD-group-cooperative cov2 Minimal-Cover DFS
// ============================================================================

template<uint32_t NW>
struct HybridFrame {
    uint32_t cov[NW];
    uint32_t cov2[NW];
    uint32_t cand[NW];
    uint16_t depth;
    uint16_t branch_t; // 0xFFFF = unexpanded
};

// Compact per-SG scratch (<= 2.0 KB for NW=4 -> 3 TGs/core = 12 SGs/core on Apple Silicon!)
template<uint32_t NW>
struct HybridDfsScratch {
    HybridFrame<NW> stack[MAX_STACK];
    uint8_t  chosen_log[MAX_N];
    uint16_t rho;
    uint16_t sigma;
    uint16_t o5_id;
    uint16_t _pad;
    uint32_t multi_priv[MAX_N][NW];
    uint32_t uncov[NW];
    union {
        struct {
            uint32_t c_priv[MAX_N][NW];
            uint8_t  pend_x[32];
            uint8_t  pend_y[32];
        } rem2;
        uint16_t w_u16[NW * 32];
        uint32_t gain_hist[64];
        uint64_t red_tmp[32];
    } u;
    uint32_t size_hist[25];
};

template<uint32_t NW>
inline uint64_t reduce_u64_tg(threadgroup uint64_t *red_tmp, uint64_t val, uint32_t lane) {
    red_tmp[lane] = val;
    simdgroup_barrier(mem_flags::mem_threadgroup);
    uint64_t s = 0ULL;
    if (lane == 0u) {
        for (uint32_t l = 0u; l < 32u; l++) s += red_tmp[l];
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);
    return s;
}

template<uint32_t NW>
inline void hybrid_cov2_dfs_impl(
    constant HybridGpuParams &P,
    const threadgroup uint32_t *tg_hankel,
    const threadgroup uint16_t *tg_exp,
    const device uint16_t *r_less_log,
    const device uint16_t *root_rank_log,
    const device uint8_t *rank1_log,
    const device uint16_t *s_less_log,
    const device uint8_t *rank2_log,
    const device uint16_t *t_less_log,
    const device uint16_t *inv_deg_u16,
    const device HybridWorkItem *items,
    device atomic_uint *ctrl,
    device HybridCensusItem *census_buf,
    device HybridLeaf *tree_buf,
    device HybridLeaf *fallback_buf,
    device HybridWorkItem *ov_buf,
    device HybridSgStats *sg_stats,
    threadgroup HybridDfsScratch<NW> &sg,
    uint32_t sg_global_id,
    uint32_t lane
) {
    uint64_t cover_nodes = 0ULL;
    uint64_t my_l1 = 0ULL;
    uint64_t my_cens = 0ULL;
    uint64_t my_tree = 0ULL;
    uint64_t my_h_lo = 0ULL;
    uint64_t my_h_hi = 0ULL;
    uint64_t my_n_leaves = 0ULL;

    if (lane < 25u) sg.size_hist[lane] = 0u;
    simdgroup_barrier(mem_flags::mem_threadgroup);

    // Generous soft headroom eliminates CTRL_TRUNCATED wasted work across 2,000+ concurrent warps!
    uint32_t soft_census = (P.max_census > 131072u) ? (P.max_census - 131072u) : (P.max_census >> 1);
    uint32_t soft_tree   = (P.max_tree > 65536u)    ? (P.max_tree - 65536u)    : (P.max_tree >> 1);
    uint32_t soft_ov     = (P.max_overflow > 4096u) ? (P.max_overflow - 4096u) : (P.max_overflow >> 1);

    for (;;) {
        uint32_t trunc = 0u;
        if (lane == 0u) {
            trunc = atomic_load_explicit(&ctrl[CTRL_TRUNCATED], memory_order_relaxed);
            if (trunc == 0u) {
                uint32_t cc = atomic_load_explicit(&ctrl[CTRL_CENSUS_CNT], memory_order_relaxed);
                uint32_t tc = atomic_load_explicit(&ctrl[CTRL_TREE_CNT], memory_order_relaxed);
                uint32_t oc = atomic_load_explicit(&ctrl[CTRL_OV_CNT], memory_order_relaxed);
                if (cc >= soft_census || tc >= soft_tree || oc >= soft_ov) trunc = 2u;
            }
        }
        trunc = simd_broadcast_first(trunc);
        if (trunc == 1u) break;

        uint32_t item_idx = 0u;
        if (lane == 0u) {
            item_idx = atomic_fetch_add_explicit(&ctrl[CTRL_NEXT_ITEM], 1u, memory_order_relaxed);
        }
        item_idx = simd_broadcast_first(item_idx);
        if (item_idx >= P.num_items) break;

        if (trunc == 2u) {
            if (lane == 0u) {
                uint32_t oidx = atomic_fetch_add_explicit(&ctrl[CTRL_OV_CNT], 1u, memory_order_relaxed);
                if (oidx < P.max_overflow) {
                    ov_buf[oidx] = items[item_idx];
                } else {
                    atomic_store_explicit(&ctrl[CTRL_TRUNCATED], 1u, memory_order_relaxed);
                }
            }
            continue;
        }

        if (lane == 0u) {
            const device HybridWorkItem &it = items[item_idx];
            for (uint32_t w = 0u; w < NW; w++) {
                sg.stack[0].cov[w] = it.cov[w];
                sg.stack[0].cov2[w] = it.cov2[w];
                sg.stack[0].cand[w] = it.cand[w];
            }
            sg.stack[0].depth = it.depth;
            sg.stack[0].branch_t = it.branch_t;
            sg.rho = it.rho;
            sg.sigma = it.sigma;
            sg.o5_id = it.o5_id;
            for (uint32_t i = 0u; i < it.depth; i++) {
                sg.chosen_log[i] = it.chosen_log[i];
            }
        }
        simdgroup_barrier(mem_flags::mem_threadgroup);

        int32_t sp = 0;
        uint32_t steps = 0u;

        while (sp >= 0) {
            bool need_spill = false;
            if (lane == 0u) {
                if (atomic_load_explicit(&ctrl[CTRL_TRUNCATED], memory_order_relaxed) != 0u) {
                    need_spill = true;
                } else if (steps >= P.step_budget || sp + 1 >= (int32_t)MAX_STACK) {
                    need_spill = true;
                } else {
                    uint32_t cc = atomic_load_explicit(&ctrl[CTRL_CENSUS_CNT], memory_order_relaxed);
                    uint32_t tc = atomic_load_explicit(&ctrl[CTRL_TREE_CNT], memory_order_relaxed);
                    if (cc >= soft_census || tc >= soft_tree) need_spill = true;
                }
            }
            need_spill = simd_broadcast_first(need_spill ? 1u : 0u) != 0u;
            if (need_spill) {
                if (lane == 0u) {
                    if (atomic_load_explicit(&ctrl[CTRL_TRUNCATED], memory_order_relaxed) == 0u) {
                        for (int32_t f = 0; f <= sp; f++) {
                            uint16_t bt = sg.stack[f].branch_t;
                            bool has_work = (bt == 0xFFFFu);
                            if (!has_work) {
                                for (uint32_t w = 0u; w < NW; w++) {
                                    uint32_t tc = hankel_word_tg(tg_hankel, bt, w, P.last_w, P.tail_mask);
                                    if ((tc & sg.stack[f].cand[w]) != 0u) { has_work = true; break; }
                                }
                            }
                            if (!has_work) continue;
                            uint32_t oidx = atomic_fetch_add_explicit(&ctrl[CTRL_OV_CNT], 1u, memory_order_relaxed);
                            if (oidx < P.max_overflow) {
                                HybridWorkItem out_it;
                                for (uint32_t w = 0u; w < NW; w++) {
                                    out_it.cov[w] = sg.stack[f].cov[w];
                                    out_it.cov2[w] = sg.stack[f].cov2[w];
                                    out_it.cand[w] = sg.stack[f].cand[w];
                                }
                                for (uint32_t w = NW; w < 8u; w++) {
                                    out_it.cov[w] = 0u; out_it.cov2[w] = 0u; out_it.cand[w] = 0u;
                                }
                                uint16_t d = sg.stack[f].depth;
                                for (uint32_t i = 0u; i < d; i++) out_it.chosen_log[i] = sg.chosen_log[i];
                                for (uint32_t i = d; i < MAX_N; i++) out_it.chosen_log[i] = 0u;
                                out_it.rho = sg.rho;
                                out_it.sigma = sg.sigma;
                                out_it.o5_id = sg.o5_id;
                                out_it.depth = d;
                                out_it.branch_t = bt;
                                out_it._pad = 0u;
                                ov_buf[oidx] = out_it;
                            } else {
                                atomic_store_explicit(&ctrl[CTRL_TRUNCATED], 1u, memory_order_relaxed);
                                break;
                            }
                        }
                    }
                }
                simdgroup_barrier(mem_flags::mem_threadgroup);
                break;
            }

            threadgroup HybridFrame<NW> &fr = sg.stack[sp];

            // Already-expanded frame: advance to next sibling with warp-parallel O4/O5 cut & forbid!
            if (fr.branch_t != 0xFFFFu) {
                uint32_t found_xi = 0xFFFFu;
                if (lane == 0u) {
                    uint32_t bt = fr.branch_t;
                    for (uint32_t w = 0u; w < NW; w++) {
                        uint32_t m_w = hankel_word_tg(tg_hankel, bt, w, P.last_w, P.tail_mask) & fr.cand[w];
                        if (m_w != 0u) {
                            uint32_t bit = ctz(m_w);
                            found_xi = (w << 5) + bit;
                            fr.cand[w] &= ~(1u << bit);
                            break;
                        }
                    }
                    if (found_xi != 0xFFFFu) {
                        sg.chosen_log[fr.depth] = (uint8_t)found_xi;
                    }
                }
                simdgroup_barrier(mem_flags::mem_threadgroup);
                found_xi = simd_broadcast_first(found_xi);
                if (found_xi == 0xFFFFu) {
                    sp -= 1;
                    continue;
                }
                uint32_t nd = (uint32_t)fr.depth + 1u;
                bool cut = o4_o5_cut_warp<NW>(
                    sg.chosen_log, nd, sg.rho, sg.sigma, sg.o5_id, P.m, P.num_rho,
                    rank1_log, rank2_log, lane);
                if (cut) {
                    continue;
                }
                threadgroup HybridFrame<NW> &ch = sg.stack[sp + 1];
                if (lane == 0u) {
                    for (uint32_t w = 0u; w < NW; w++) {
                        uint32_t ax = hankel_word_tg(tg_hankel, found_xi, w, P.last_w, P.tail_mask);
                        ch.cov2[w] = fr.cov2[w] | (fr.cov[w] & ax);
                        ch.cov[w] = fr.cov[w] | ax;
                        ch.cand[w] = fr.cand[w];
                    }
                    apply_o3_forb_log_tg<NW>(ch.cand, found_xi, sg.rho, P.m, r_less_log);
                    ch.depth = (uint16_t)nd;
                    ch.branch_t = 0xFFFFu;
                }
                simdgroup_barrier(mem_flags::mem_threadgroup);
                apply_o4_o5_forb_warp<NW>(
                    sg.chosen_log, nd, sg.rho, sg.sigma, sg.o5_id, P.m, P.num_rho,
                    P.max_l_stride, rank1_log, s_less_log, rank2_log, t_less_log, ch.cand, lane);
                simdgroup_barrier(mem_flags::mem_threadgroup);
                sp += 1;
                continue;
            }

            if (lane == 0u) cover_nodes += 1ULL;
            steps += 1u;

            bool popped = false;
            for (;;) {
                uint32_t d = fr.depth;
                uint32_t uncov_any = 0u;
                for (uint32_t w = 0u; w < NW; w++) {
                    uint32_t all_w = (w < P.last_w) ? 0xFFFFFFFFu : ((w == P.last_w) ? P.tail_mask : 0u);
                    uint32_t uw = all_w & ~fr.cov[w];
                    if (lane == 0u) sg.uncov[w] = uw;
                    uncov_any |= uw;
                }
                simdgroup_barrier(mem_flags::mem_threadgroup);

                if (uncov_any == 0u) {
                    if (lane == 0u) {
                        uint8_t c_loc[MAX_N];
                        for (uint32_t i = 0u; i < d; i++) c_loc[i] = sg.chosen_log[i];
                        emit_leaf_lane(
                            c_loc, d, sg.o5_id, P, tg_exp, root_rank_log, rank1_log, rank2_log,
                            ctrl, census_buf, tree_buf, fallback_buf,
                            my_l1, my_cens, my_tree, my_h_lo, my_h_hi, my_n_leaves, sg.size_hist);
                    }
                    popped = true;
                    break;
                }

                uint32_t rem = P.n - d;
                if (rem == 0u) {
                    popped = true;
                    break;
                }

                // Parallel irredundance + single-private-time elimination across lanes < d
                uint32_t pc_loc[NW];
                uint32_t pc_cnt = 0u;
                uint32_t single_pt = 0xFFFFu;
                if (lane < d) {
                    uint32_t ci = sg.chosen_log[lane];
                    for (uint32_t w = 0u; w < NW; w++) {
                        uint32_t priv_w = fr.cov[w] & ~fr.cov2[w];
                        uint32_t pw = hankel_word_tg(tg_hankel, ci, w, P.last_w, P.tail_mask) & priv_w;
                        pc_loc[w] = pw;
                        pc_cnt += popcount(pw);
                    }
                    if (pc_cnt == 1u) {
                        for (uint32_t w = 0u; w < NW; w++) {
                            if (pc_loc[w] != 0u) { single_pt = (w << 5) + ctz(pc_loc[w]); break; }
                        }
                    }
                }
                if (simd_any(lane < d && pc_cnt == 0u)) {
                    popped = true;
                    break;
                }
                for (uint32_t w = 0u; w < NW; w++) {
                    uint32_t fw = (single_pt != 0xFFFFu)
                        ? hankel_word_tg(tg_hankel, single_pt, w, P.last_w, P.tail_mask)
                        : 0u;
                    uint32_t all_fw = simd_or(fw);
                    if (lane == 0u) fr.cand[w] &= ~all_fw;
                }
                uint32_t multi_mask = ballot32(lane < d && pc_cnt >= 2u);
                uint32_t n_multi = popcount(multi_mask);
                if (lane < d && pc_cnt >= 2u) {
                    uint32_t slot_m = popcount(multi_mask & ((1u << lane) - 1u));
                    for (uint32_t w = 0u; w < NW; w++) sg.multi_priv[slot_m][w] = pc_loc[w];
                }
                simdgroup_barrier(mem_flags::mem_threadgroup);

                // ---- Fast rem == 1 exact leaf handler (32-lane batched!) ----
                if (rem == 1u) {
                    uint32_t valid[NW];
                    for (uint32_t w = 0u; w < NW; w++) valid[w] = fr.cand[w];
                    for (uint32_t w = 0u; w < NW; w++) {
                        uint32_t um = sg.uncov[w];
                        while (um != 0u) {
                            uint32_t bit = ctz(um);
                            um &= um - 1u;
                            uint32_t ti = (w << 5) + bit;
                            for (uint32_t ww = 0u; ww < NW; ww++) {
                                valid[ww] &= hankel_word_tg(tg_hankel, ti, ww, P.last_w, P.tail_mask);
                            }
                        }
                    }
                    uint32_t any_v = 0u;
                    for (uint32_t w = 0u; w < NW; w++) any_v |= valid[w];
                    if (any_v != 0u) {
                        uint8_t c_loc[MAX_N];
                        for (uint32_t i = 0u; i < d; i++) c_loc[i] = sg.chosen_log[i];
                        uint32_t pend_cnt = 0u;
                        for (uint32_t w = 0u; w < NW; w++) {
                            uint32_t xi = (w << 5) + lane;
                            bool ok = false;
                            if (xi < P.m && ((valid[w] >> lane) & 1u) != 0u) {
                                ok = true;
                                for (uint32_t k = 0u; k < n_multi; k++) {
                                    uint32_t rem_p = 0u;
                                    for (uint32_t ww = 0u; ww < NW; ww++) {
                                        uint32_t ax = hankel_word_tg(tg_hankel, xi, ww, P.last_w, P.tail_mask);
                                        rem_p |= sg.multi_priv[k][ww] & ~ax;
                                    }
                                    if (rem_p == 0u) { ok = false; break; }
                                }
                            }
                            uint32_t mm = ballot32(ok);
                            uint32_t cnt = popcount(mm);
                            if (cnt > 0u) {
                                if (pend_cnt + cnt > 32u) {
                                    if (lane < pend_cnt) {
                                        c_loc[d] = sg.u.rem2.pend_x[lane];
                                        emit_leaf_lane(
                                            c_loc, P.n, sg.o5_id, P, tg_exp, root_rank_log, rank1_log, rank2_log,
                                            ctrl, census_buf, tree_buf, fallback_buf,
                                            my_l1, my_cens, my_tree, my_h_lo, my_h_hi, my_n_leaves, sg.size_hist);
                                    }
                                    pend_cnt = 0u;
                                    simdgroup_barrier(mem_flags::mem_threadgroup);
                                }
                                if (ok) {
                                    uint32_t sl = pend_cnt + popcount(mm & ((1u << lane) - 1u));
                                    sg.u.rem2.pend_x[sl] = (uint8_t)xi;
                                }
                                pend_cnt += cnt;
                                simdgroup_barrier(mem_flags::mem_threadgroup);
                            }
                        }
                        if (pend_cnt > 0u) {
                            if (lane < pend_cnt) {
                                c_loc[d] = sg.u.rem2.pend_x[lane];
                                emit_leaf_lane(
                                    c_loc, P.n, sg.o5_id, P, tg_exp, root_rank_log, rank1_log, rank2_log,
                                    ctrl, census_buf, tree_buf, fallback_buf,
                                    my_l1, my_cens, my_tree, my_h_lo, my_h_hi, my_n_leaves, sg.size_hist);
                            }
                        }
                    }
                    popped = true;
                    break;
                }

                // ---- Fast rem == 2 exact bitset-intersection handler (warp-parallel + 32-lane leaf batcher!) ----
                if (rem == 2u) {
                    uint32_t best_pk = 0xFFFFFFFFu;
                    for (uint32_t w = 0u; w < NW; w++) {
                        uint32_t ti = (w << 5) + lane;
                        if (ti < P.m && ((sg.uncov[w] >> lane) & 1u) != 0u) {
                            uint32_t deg = 0u;
                            for (uint32_t ww = 0u; ww < NW; ww++) {
                                deg += popcount(hankel_word_tg(tg_hankel, ti, ww, P.last_w, P.tail_mask) & fr.cand[ww]);
                            }
                            uint32_t pk = (deg << 10) | ti;
                            if (pk < best_pk) best_pk = pk;
                        }
                    }
                    uint32_t g_pk = simd_min(best_pk);
                    uint32_t best_deg = g_pk >> 10;
                    uint32_t best_t = g_pk & 1023u;
                    if (best_deg > 0u) {
                        uint32_t rem_cand[NW];
                        uint32_t t_cands[NW];
                        for (uint32_t w = 0u; w < NW; w++) {
                            rem_cand[w] = fr.cand[w];
                            t_cands[w] = hankel_word_tg(tg_hankel, best_t, w, P.last_w, P.tail_mask) & fr.cand[w];
                        }
                        uint8_t c_loc[MAX_N];
                        for (uint32_t i = 0u; i < d; i++) c_loc[i] = sg.chosen_log[i];
                        uint32_t pend_cnt = 0u;

                        for (uint32_t tw = 0u; tw < NW; tw++) {
                            uint32_t tm = t_cands[tw];
                            while (tm != 0u) {
                                uint32_t bit = ctz(tm);
                                tm &= tm - 1u;
                                uint32_t xi = (tw << 5) + bit;
                                rem_cand[tw] &= ~(1u << bit);

                                uint32_t ax[NW];
                                uint32_t u2[NW];
                                uint32_t u2_any = 0u;
                                for (uint32_t ww = 0u; ww < NW; ww++) {
                                    ax[ww] = hankel_word_tg(tg_hankel, xi, ww, P.last_w, P.tail_mask);
                                    u2[ww] = sg.uncov[ww] & ~ax[ww];
                                    u2_any |= u2[ww];
                                }

                                // Warp-parallel irredundance check & c_priv build across lanes 0..n_multi!
                                uint32_t cp_loc[NW];
                                uint32_t cp_cnt = 0u;
                                uint32_t cp_single = 0xFFFFu;
                                if (lane < n_multi) {
                                    for (uint32_t ww = 0u; ww < NW; ww++) {
                                        uint32_t pw = sg.multi_priv[lane][ww] & ~ax[ww];
                                        cp_loc[ww] = pw;
                                        cp_cnt += popcount(pw);
                                    }
                                    if (cp_cnt == 1u) {
                                        for (uint32_t ww = 0u; ww < NW; ww++) {
                                            if (cp_loc[ww] != 0u) { cp_single = (ww << 5) + ctz(cp_loc[ww]); break; }
                                        }
                                    }
                                } else if (lane == n_multi) {
                                    // Lane n_multi computes x_priv for the newly added xi!
                                    for (uint32_t ww = 0u; ww < NW; ww++) {
                                        uint32_t c_cov = fr.cov[ww] | ax[ww];
                                        uint32_t c_cov2 = fr.cov2[ww] | (fr.cov[ww] & ax[ww]);
                                        uint32_t pw = ax[ww] & (c_cov & ~c_cov2);
                                        cp_loc[ww] = pw;
                                        cp_cnt += popcount(pw);
                                    }
                                    if (cp_cnt == 1u) {
                                        for (uint32_t ww = 0u; ww < NW; ww++) {
                                            if (cp_loc[ww] != 0u) { cp_single = (ww << 5) + ctz(cp_loc[ww]); break; }
                                        }
                                    }
                                }
                                if (simd_any(lane < n_multi && cp_cnt == 0u)) continue;

                                if (u2_any == 0u) {
                                    // Minimal (n-1)-cover! Emit on lane 0
                                    if (lane == 0u) {
                                        c_loc[d] = (uint8_t)xi;
                                        emit_leaf_lane(
                                            c_loc, d + 1u, sg.o5_id, P, tg_exp, root_rank_log, rank1_log, rank2_log,
                                            ctrl, census_buf, tree_buf, fallback_buf,
                                            my_l1, my_cens, my_tree, my_h_lo, my_h_hi, my_n_leaves, sg.size_hist);
                                    }
                                    continue;
                                }

                                // Apply single-priv eliminations + O3 forbid + u2 intersections to valid
                                uint32_t valid[NW];
                                uint32_t v_any = 0u;
                                for (uint32_t ww = 0u; ww < NW; ww++) {
                                    uint32_t fw = (cp_single != 0xFFFFu)
                                        ? hankel_word_tg(tg_hankel, cp_single, ww, P.last_w, P.tail_mask)
                                        : 0u;
                                    valid[ww] = rem_cand[ww] & ~simd_or(fw);
                                }
                                apply_o3_forb_log_priv<NW>(valid, xi, sg.rho, P.m, r_less_log);
                                for (uint32_t ww = 0u; ww < NW; ww++) v_any |= valid[ww];
                                if (v_any == 0u) continue;

                                for (uint32_t uw = 0u; uw < NW && v_any != 0u; uw++) {
                                    uint32_t um = u2[uw];
                                    while (um != 0u) {
                                        uint32_t ub = ctz(um);
                                        um &= um - 1u;
                                        uint32_t ti = (uw << 5) + ub;
                                        v_any = 0u;
                                        for (uint32_t ww = 0u; ww < NW; ww++) {
                                            valid[ww] &= hankel_word_tg(tg_hankel, ti, ww, P.last_w, P.tail_mask);
                                            v_any |= valid[ww];
                                        }
                                        if (v_any == 0u) break;
                                    }
                                }
                                if (v_any == 0u) continue;

                                // Compact remaining multi-priv masks into sg.c_priv[0..n_cp] in parallel
                                uint32_t cp_mask = ballot32(lane <= n_multi && cp_cnt >= 2u);
                                uint32_t n_cp = popcount(cp_mask);
                                if (lane <= n_multi && cp_cnt >= 2u) {
                                    uint32_t sl = popcount(cp_mask & ((1u << lane) - 1u));
                                    for (uint32_t ww = 0u; ww < NW; ww++) sg.u.rem2.c_priv[sl][ww] = cp_loc[ww];
                                }
                                simdgroup_barrier(mem_flags::mem_threadgroup);

                                // Check surviving yi across 32 lanes & batch into pend_x/pend_y[32]!
                                for (uint32_t vw = 0u; vw < NW; vw++) {
                                    uint32_t yi = (vw << 5) + lane;
                                    bool ok_y = false;
                                    if (yi < P.m && ((valid[vw] >> lane) & 1u) != 0u) {
                                        ok_y = true;
                                        for (uint32_t k = 0u; k < n_cp; k++) {
                                            uint32_t rp = 0u;
                                            for (uint32_t ww = 0u; ww < NW; ww++) {
                                                uint32_t ay = hankel_word_tg(tg_hankel, yi, ww, P.last_w, P.tail_mask);
                                                rp |= sg.u.rem2.c_priv[k][ww] & ~ay;
                                            }
                                            if (rp == 0u) { ok_y = false; break; }
                                        }
                                    }
                                    uint32_t ym = ballot32(ok_y);
                                    uint32_t ycnt = popcount(ym);
                                    if (ycnt > 0u) {
                                        if (pend_cnt + ycnt > 32u) {
                                            // Full 32-lane parallel leaf wave!
                                            if (lane < pend_cnt) {
                                                c_loc[d] = sg.u.rem2.pend_x[lane];
                                                c_loc[d + 1u] = sg.u.rem2.pend_y[lane];
                                                emit_leaf_lane(
                                                    c_loc, P.n, sg.o5_id, P, tg_exp, root_rank_log, rank1_log, rank2_log,
                                                    ctrl, census_buf, tree_buf, fallback_buf,
                                                    my_l1, my_cens, my_tree, my_h_lo, my_h_hi, my_n_leaves, sg.size_hist);
                                            }
                                            pend_cnt = 0u;
                                            simdgroup_barrier(mem_flags::mem_threadgroup);
                                        }
                                        if (ok_y) {
                                            uint32_t sl = pend_cnt + popcount(ym & ((1u << lane) - 1u));
                                            sg.u.rem2.pend_x[sl] = (uint8_t)xi;
                                            sg.u.rem2.pend_y[sl] = (uint8_t)yi;
                                        }
                                        pend_cnt += ycnt;
                                        simdgroup_barrier(mem_flags::mem_threadgroup);
                                    }
                                }
                            }
                        }
                        // Flush remaining batched leaves in one parallel 32-lane wave!
                        if (pend_cnt > 0u) {
                            if (lane < pend_cnt) {
                                c_loc[d] = sg.u.rem2.pend_x[lane];
                                c_loc[d + 1u] = sg.u.rem2.pend_y[lane];
                                emit_leaf_lane(
                                    c_loc, P.n, sg.o5_id, P, tg_exp, root_rank_log, rank1_log, rank2_log,
                                    ctrl, census_buf, tree_buf, fallback_buf,
                                    my_l1, my_cens, my_tree, my_h_lo, my_h_hi, my_n_leaves, sg.size_hist);
                            }
                        }
                    }
                    popped = true;
                    break;
                }

                // ---- General rem >= 3 node: parallel candidate filter + top-rem capacity bound ----
                uint32_t uncov_cnt = 0u;
                for (uint32_t w = 0u; w < NW; w++) uncov_cnt += popcount(sg.uncov[w]);

                threadgroup atomic_uint *gain_hist = (threadgroup atomic_uint *)sg.u.gain_hist;
                if (lane < 32u) {
                    atomic_store_explicit(&gain_hist[lane], 0u, memory_order_relaxed);
                    atomic_store_explicit(&gain_hist[lane + 32u], 0u, memory_order_relaxed);
                }
                simdgroup_barrier(mem_flags::mem_threadgroup);

                uint32_t my_union[NW];
                for (uint32_t w = 0u; w < NW; w++) my_union[w] = 0u;
                uint32_t my_max_g = 0u;
                uint32_t my_ncand = 0u;
                uint32_t filt[NW];

                for (uint32_t w = 0u; w < NW; w++) {
                    uint32_t xi = (w << 5) + lane;
                    bool keep = false;
                    uint32_t g = 0u;
                    if (xi < P.m && ((fr.cand[w] >> lane) & 1u) != 0u) {
                        uint32_t ax[NW];
                        for (uint32_t ww = 0u; ww < NW; ww++) {
                            ax[ww] = hankel_word_tg(tg_hankel, xi, ww, P.last_w, P.tail_mask);
                            g += popcount(ax[ww] & sg.uncov[ww]);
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
                                atomic_fetch_add_explicit(&gain_hist[gb], 1u, memory_order_relaxed);
                            }
                        }
                    }
                    filt[w] = ballot32(keep);
                }
                for (uint32_t w = 0u; w < NW; w++) {
                    if (lane == 0u) fr.cand[w] = filt[w];
                }
                uint32_t union_ok = 1u;
                for (uint32_t w = 0u; w < NW; w++) {
                    uint32_t uw = simd_or(my_union[w]);
                    if ((sg.uncov[w] & ~uw) != 0u) union_ok = 0u;
                }
                uint32_t n_cand = simd_sum(my_ncand);
                uint32_t max_gain = simd_max(my_max_g);
                simdgroup_barrier(mem_flags::mem_threadgroup);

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
                        uint32_t cnt = atomic_load_explicit(&gain_hist[g], memory_order_relaxed);
                        uint32_t take = (cnt < need) ? cnt : need;
                        top_sum += take * g;
                        need -= take;
                        g -= 1u;
                    }
                    if (top_sum < uncov_cnt) top_ok = 0u;
                }
                if (simd_broadcast_first(top_ok) == 0u) {
                    popped = true;
                    break;
                }

                bool do_wgain = (P.use_wgain != 0u) && (rem >= 3u) && (n_cand > rem);
                uint32_t best_pk = 0xFFFFFFFFu;
                uint32_t my_tw = 0u;
                for (uint32_t w = 0u; w < NW; w++) {
                    uint32_t ti = (w << 5) + lane;
                    if (ti < P.m && ((sg.uncov[w] >> lane) & 1u) != 0u) {
                        uint32_t deg = 0u;
                        for (uint32_t ww = 0u; ww < NW; ww++) {
                            deg += popcount(hankel_word_tg(tg_hankel, ti, ww, P.last_w, P.tail_mask) & filt[ww]);
                        }
                        uint32_t pk = (deg << 10) | ti;
                        if (pk < best_pk) best_pk = pk;
                        if (do_wgain && deg > 0u) {
                            uint16_t wt = inv_deg_u16[(deg <= 256u) ? deg : 256u];
                            sg.u.w_u16[ti] = wt;
                            my_tw += (uint32_t)wt;
                        }
                    } else if (ti < NW * 32u) {
                        sg.u.w_u16[ti] = 0u;
                    }
                }
                uint32_t g_pk = simd_min(best_pk);
                uint32_t best_deg = g_pk >> 10;
                uint32_t best_t = g_pk & 1023u;
                uint32_t total_w = simd_sum(my_tw);
                simdgroup_barrier(mem_flags::mem_threadgroup);

                if (best_deg == 0u) {
                    popped = true;
                    break;
                }
                if (best_deg == 1u) {
                    uint32_t fxi = 0xFFFFu;
                    if (lane == 0u) {
                        for (uint32_t w = 0u; w < NW; w++) {
                            uint32_t m_w = hankel_word_tg(tg_hankel, best_t, w, P.last_w, P.tail_mask) & fr.cand[w];
                            if (m_w != 0u) { fxi = (w << 5) + ctz(m_w); break; }
                        }
                    }
                    fxi = simd_broadcast_first(fxi);
                    if (fxi == 0xFFFFu) { popped = true; break; }

                    uint32_t new_cov[NW], new_cov2[NW];
                    uint32_t gains_any = 0u;
                    for (uint32_t w = 0u; w < NW; w++) {
                        uint32_t ax = hankel_word_tg(tg_hankel, fxi, w, P.last_w, P.tail_mask);
                        gains_any |= ax & ~fr.cov[w];
                        new_cov[w] = fr.cov[w] | ax;
                        new_cov2[w] = fr.cov2[w] | (fr.cov[w] & ax);
                    }
                    if (gains_any == 0u) { popped = true; break; }
                    // Warp-parallel irredundance check for forced move!
                    bool my_dead = false;
                    if (lane < d) {
                        uint32_t c_id = sg.chosen_log[lane];
                        uint32_t p_any = 0u;
                        for (uint32_t w = 0u; w < NW; w++) {
                            p_any |= hankel_word_tg(tg_hankel, c_id, w, P.last_w, P.tail_mask)
                                     & (new_cov[w] & ~new_cov2[w]);
                        }
                        if (p_any == 0u) my_dead = true;
                    }
                    if (simd_any(my_dead)) { popped = true; break; }

                    if (lane == 0u) sg.chosen_log[d] = (uint8_t)fxi;
                    simdgroup_barrier(mem_flags::mem_threadgroup);
                    uint32_t nd = d + 1u;
                    if (o4_o5_cut_warp<NW>(
                            sg.chosen_log, nd, sg.rho, sg.sigma, sg.o5_id, P.m, P.num_rho,
                            rank1_log, rank2_log, lane)) {
                        popped = true;
                        break;
                    }
                    if (lane == 0u) {
                        for (uint32_t w = 0u; w < NW; w++) {
                            fr.cov[w] = new_cov[w];
                            fr.cov2[w] = new_cov2[w];
                        }
                        fr.cand[fxi >> 5] &= ~(1u << (fxi & 31u));
                        apply_o3_forb_log_tg<NW>(fr.cand, fxi, sg.rho, P.m, r_less_log);
                        fr.depth = (uint16_t)nd;
                    }
                    simdgroup_barrier(mem_flags::mem_threadgroup);
                    apply_o4_o5_forb_warp<NW>(
                        sg.chosen_log, nd, sg.rho, sg.sigma, sg.o5_id, P.m, P.num_rho,
                        P.max_l_stride, rank1_log, s_less_log, rank2_log, t_less_log, fr.cand, lane);
                    simdgroup_barrier(mem_flags::mem_threadgroup);
                    continue;
                }

                // ---- Multi-round register-resident GPU Weighted-Gain (B)/(E) Pruning ----
                if (do_wgain) {
                    uint16_t my_g[NW];
                    for (uint32_t w = 0u; w < NW; w++) {
                        uint32_t xi = (w << 5) + lane;
                        uint32_t acc_g = 0u;
                        if (xi < P.m && ((filt[w] >> lane) & 1u) != 0u) {
                            for (uint32_t ww = 0u; ww < NW; ww++) {
                                uint32_t hit = hankel_word_tg(tg_hankel, xi, ww, P.last_w, P.tail_mask) & sg.uncov[ww];
                                while (hit != 0u) {
                                    uint32_t b = ctz(hit);
                                    hit &= hit - 1u;
                                    acc_g += (uint32_t)sg.u.w_u16[(ww << 5) + b];
                                }
                            }
                        }
                        my_g[w] = (uint16_t)acc_g;
                    }

                    uint32_t max_rounds = 7u;
                    uint32_t wg_status = 0u;
                    uint32_t cur_total_w = total_w;

                    for (uint32_t rnd = 0u; rnd < max_rounds; rnd++) {
                        uint32_t used_mask = 0u;
                        uint32_t top_w_sum = 0u;
                        uint32_t top0_g = 0u;
                        uint32_t last_g = 0u;
                        uint32_t top_cov[NW];
                        for (uint32_t ww = 0u; ww < NW; ww++) top_cov[ww] = 0u;

                        for (uint32_t k = 0u; k < rem; k++) {
                            uint32_t best_c = 0u;
                            for (uint32_t w = 0u; w < NW; w++) {
                                if (((used_mask >> w) & 1u) == 0u) {
                                    uint32_t xi = (w << 5) + lane;
                                    if (xi < P.m && ((filt[w] >> lane) & 1u) != 0u) {
                                        uint32_t pk = ((uint32_t)my_g[w] << 9) | xi;
                                        if (pk > best_c) best_c = pk;
                                    }
                                }
                            }
                            uint32_t g_win = simd_max(best_c);
                            uint32_t win_g = g_win >> 9;
                            uint32_t win_xi = g_win & 511u;
                            if (win_g == 0u) break;
                            top_w_sum += win_g;
                            if (k == 0u) top0_g = win_g;
                            last_g = win_g;
                            if ((win_xi & 31u) == lane) {
                                used_mask |= (1u << (win_xi >> 5));
                            }
                            for (uint32_t ww = 0u; ww < NW; ww++) {
                                top_cov[ww] |= hankel_word_tg(tg_hankel, win_xi, ww, P.last_w, P.tail_mask);
                            }
                        }

                        if (top_w_sum < cur_total_w) {
                            wg_status = 1u;
                            break;
                        }

                        uint32_t top_rm1 = top_w_sum - last_g;
                        if (cur_total_w > top_rm1) {
                            uint32_t min_need = cur_total_w - top_rm1;
                            uint32_t any_kill = 0u;
                            for (uint32_t w = 0u; w < NW; w++) {
                                uint32_t xi = (w << 5) + lane;
                                bool kill = (xi < P.m) && (((filt[w] >> lane) & 1u) != 0u)
                                            && ((uint32_t)my_g[w] < min_need);
                                uint32_t km = ballot32(kill);
                                if (km != 0u) {
                                    any_kill = 1u;
                                    if (lane == 0u) fr.cand[w] &= ~km;
                                }
                            }
                            if (any_kill != 0u) {
                                wg_status = 2u;
                                break;
                            }
                        }

                        uint32_t gap = top_w_sum - cur_total_w;
                        if (rnd == 0u) {
                            if (gap * 3u > cur_total_w) break;
                            if (gap * 7u > cur_total_w && max_rounds > 3u) max_rounds = 3u;
                        }
                        if (rnd + 1u >= max_rounds) break;

                        uint32_t missed[NW];
                        uint32_t missed_cnt = 0u;
                        for (uint32_t ww = 0u; ww < NW; ww++) {
                            missed[ww] = sg.uncov[ww] & ~top_cov[ww];
                            missed_cnt += popcount(missed[ww]);
                        }
                        if (missed_cnt == 0u) break;

                        uint32_t raw_delta = (gap * 3u) / (2u * missed_cnt) + 1u;
                        uint32_t max_hit = (missed_cnt < P.max_cov_deg) ? missed_cnt : P.max_cov_deg;
                        if (max_hit == 0u) max_hit = 1u;
                        uint32_t headroom = (65000u > top0_g) ? (65000u - top0_g) : 0u;
                        uint32_t max_safe = headroom / max_hit;
                        if (max_safe == 0u) break;
                        uint32_t delta = raw_delta;
                        if (delta > max_safe) delta = max_safe;
                        if (delta > 8192u) delta = 8192u;
                        cur_total_w += delta * missed_cnt;

                        for (uint32_t w = 0u; w < NW; w++) {
                            uint32_t xi = (w << 5) + lane;
                            if (xi < P.m && ((filt[w] >> lane) & 1u) != 0u) {
                                uint32_t hits = 0u;
                                for (uint32_t ww = 0u; ww < NW; ww++) {
                                    hits += popcount(missed[ww] & hankel_word_tg(tg_hankel, xi, ww, P.last_w, P.tail_mask));
                                }
                                my_g[w] = (uint16_t)((uint32_t)my_g[w] + delta * hits);
                            }
                        }
                    }

                    simdgroup_barrier(mem_flags::mem_threadgroup);
                    if (wg_status == 1u) {
                        popped = true;
                        break;
                    }
                    if (wg_status == 2u) {
                        continue;
                    }
                }

                if (lane == 0u) {
                    fr.branch_t = (uint16_t)best_t;
                }
                simdgroup_barrier(mem_flags::mem_threadgroup);
                break;
            }

            if (popped) {
                sp -= 1;
            }
        }
    }

    // Compact end-of-kernel reduction reusing 256-byte union red_tmp buffer
    uint64_t tot_l1   = reduce_u64_tg<NW>(sg.u.red_tmp, my_l1, lane);
    uint64_t tot_cens = reduce_u64_tg<NW>(sg.u.red_tmp, my_cens, lane);
    uint64_t tot_tree = reduce_u64_tg<NW>(sg.u.red_tmp, my_tree, lane);
    uint64_t tot_nlf  = reduce_u64_tg<NW>(sg.u.red_tmp, my_n_leaves, lane);

    // 128-bit additive hash reduction (exact carry across all 32 lanes)
    sg.u.red_tmp[lane] = my_h_lo;
    simdgroup_barrier(mem_flags::mem_threadgroup);
    uint64_t tot_hlo = 0ULL, tot_hhi = 0ULL;
    if (lane == 0u) {
        for (uint32_t l = 0u; l < 32u; l++) {
            uint64_t v = sg.u.red_tmp[l];
            uint64_t nlo = tot_hlo + v;
            if (nlo < tot_hlo) tot_hhi += 1ULL;
            tot_hlo = nlo;
        }
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);
    sg.u.red_tmp[lane] = my_h_hi;
    simdgroup_barrier(mem_flags::mem_threadgroup);
    if (lane == 0u) {
        for (uint32_t l = 0u; l < 32u; l++) {
            tot_hhi += sg.u.red_tmp[l];
        }
        HybridSgStats st;
        st.cover_nodes = cover_nodes;
        st.l1_covers = tot_l1;
        st.census_covers = tot_cens;
        st.census_e1_fast_killed = 0ULL;
        st.tree_covers = tot_tree;
        st.l1_hash_lo = tot_hlo;
        st.l1_hash_hi = tot_hhi;
        for (uint32_t i = 0u; i < 25u; i++) st.size_hist[i] = (uint64_t)sg.size_hist[i];
        st.size_hist[P.n] += tot_nlf;
        sg_stats[sg_global_id] = st;
    }
}

// ============================================================================
// Kernel 2: SIMD-group-cooperative Streaming |C| = n Census-Lift Kernel
// ============================================================================

struct SatClause {
    uint32_t pos;
    uint32_t neg;
};

struct SatFrame {
    uint32_t assigned;
    uint32_t val;
};

template<uint32_t NW>
struct HybridLiftScratch {
    SatClause e1_cl[NW * 32u];
    SatClause e2_cl[(NW == 4u) ? MAX_CL_E2_NW4 : MAX_CL_E2_NW8];
    SatFrame  stk1[MAX_SAT_STK];
    SatFrame  stk2[MAX_SAT_STK];
    uint32_t  raw_c[MAX_N];
    uint32_t  w1[MAX_N];
    uint32_t  w2[MAX_N];
    uint32_t  w3[MAX_N];
    uint32_t  n_cl1;
    uint32_t  n_cl2;
};

inline bool wshift_closes_gpu(
    uint32_t n,
    uint32_t e,
    const threadgroup uint32_t *v,
    const device uint32_t *wshift_cost
) {
    if (e == 0u) return false;
    uint32_t k_odd = 0u;
    for (uint32_t i = 0u; i < n; i++) {
        if ((v[i] & 1u) != 0u) k_odd += 1u;
    }
    uint32_t min_odd = (n >= 3u) ? 2u : 1u;
    if (k_odd < min_odd) return true;
    uint32_t max_a = (e < 10u) ? e : 10u;
    for (uint32_t a = 1u; a <= max_a; a++) {
        uint32_t d = 1u << a;
        uint32_t bad = 0u;
        const device uint32_t *row = wshift_cost + (a * 11u);
        for (uint32_t i = 0u; i < n; i++) {
            uint32_t x = v[i];
            uint32_t tz = (x == 0u) ? a : ctz(x);
            if (tz < a) {
                bad += row[tz];
                if (bad >= d) break;
            }
        }
        if (bad < d) return true;
    }
    return false;
}

inline uint32_t warp_sat_unit_prop(
    uint32_t n,
    const threadgroup SatClause *cl,
    uint32_t n_cl,
    bool require_any_even,
    uint32_t even_if_one,
    thread uint32_t &cur_asgn,
    thread uint32_t &cur_val,
    thread uint32_t &best_var_out,
    thread bool &best_pref_one_out,
    uint32_t lane
) {
    uint32_t all_vars = (n == 32u) ? 0xFFFFFFFFu : ((1u << n) - 1u);
    uint32_t even_if_zero = all_vars & ~even_if_one;

    for (;;) {
        uint32_t unass = all_vars & ~cur_asgn;
        bool conflict = false;
        uint32_t f_one = 0u;
        uint32_t f_zero = 0u;
        uint32_t best_pk = 0xFFFFFFFFu;

        for (uint32_t i = lane; i < n_cl; i += 32u) {
            uint32_t pos = cl[i].pos;
            uint32_t neg = cl[i].neg;
            if (((cur_val & pos) | ((cur_asgn & ~cur_val) & neg)) != 0u) {
                continue;
            }
            uint32_t rp = pos & unass;
            uint32_t rn = neg & unass;
            uint32_t rm = rp | rn;
            if (rm == 0u) {
                conflict = true;
                break;
            }
            if ((rm & (rm - 1u)) == 0u) {
                if (rp != 0u) f_one |= rm;
                else f_zero |= rm;
            } else {
                uint32_t len = popcount(rm);
                uint32_t vidx = ctz(rm);
                uint32_t pref = ((rp >> vidx) & 1u);
                uint32_t pk = (len << 6) | (vidx << 1) | (pref ^ 1u);
                if (pk < best_pk) best_pk = pk;
            }
        }
        if (simd_any(conflict)) return 0u;
        uint32_t all_f1 = simd_or(f_one);
        uint32_t all_f0 = simd_or(f_zero);
        if ((all_f1 & all_f0) != 0u) return 0u;
        uint32_t forced = all_f1 | all_f0;
        bool changed = (forced != 0u);
        if (changed) {
            cur_asgn |= forced;
            cur_val |= all_f1;
        }

        if (require_any_even) {
            uint32_t any_even = (cur_val & even_if_one) | ((cur_asgn & ~cur_val) & even_if_zero);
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
                uint32_t fixed_odd = (cur_val & even_if_zero) | ((cur_asgn & ~cur_val) & even_if_one);
                uint32_t n_odd = popcount(fixed_odd);
                if (n_odd < 2u) {
                    uint32_t rm = all_vars & ~cur_asgn;
                    uint32_t n_rm = popcount(rm);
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
            uint32_t g_pk = simd_min(best_pk);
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

inline uint32_t fast_mod_u32(uint32_t prod, uint32_t mod, uint32_t recip) {
    uint32_t q = mulhi(prod, recip);
    uint32_t r = prod - q * mod;
    if (r >= mod) r -= mod;
    if (r >= mod) r -= mod;
    return r;
}

// Zero-SMEM iterative multi-pass unit-propagation filter at level e = 3 (mod 8p).
// Chains unit propagations until fixpoint and checks wshift(n, 3, w3) if fully determined!
// Zero-SMEM iterative multi-pass unit-propagation filter at level e = 4 (mod 16p, L = 16).
inline bool e4_quick_closes_warp(
    uint32_t n,
    uint32_t p,
    const threadgroup uint32_t *w3,
    const device uint32_t *wshift_cost,
    uint32_t lane
) {
    uint32_t m4 = p << 3;
    uint32_t two_m4 = p << 4;
    uint32_t num_t = m4 >> 1;
    uint32_t thresh = (two_m4 - 1u) / (n + 1u);
    uint32_t hi_thresh = m4 - thresh;
    uint32_t recip = (uint32_t)((1ULL << 32) / (uint64_t)two_m4);
    uint32_t all_vars = (n == 32u) ? 0xFFFFFFFFu : ((1u << n) - 1u);

    uint32_t cur_asgn = 0u;
    uint32_t cur_val = 0u;
    for (uint32_t i = 0u; i < n; i++) {
        if ((w3[i] & 1u) != 0u) { cur_asgn = 1u << i; break; }
    }

    for (uint32_t pass = 0u; pass < 8u; pass++) {
        uint32_t unass = all_vars & ~cur_asgn;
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
                    uint32_t r = fast_mod_u32(t_odd * w3[i], two_m4, recip);
                    uint32_t d = (r <= m4) ? r : (two_m4 - r);
                    if (d <= thresh) neg |= (1u << i);
                    else if (d >= hi_thresh) pos |= (1u << i);
                }
                if (((cur_val & pos) | ((cur_asgn & ~cur_val) & neg)) == 0u) {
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
            if (simd_any(is_empty)) return true;
        }
        uint32_t all_f1 = simd_or(f_one);
        uint32_t all_f0 = simd_or(f_zero);
        if ((all_f1 & all_f0) != 0u) return true;
        uint32_t forced = all_f1 | all_f0;
        if (forced == 0u) break;
        cur_asgn |= forced;
        cur_val |= all_f1;
        if (cur_asgn == all_vars) {
            uint32_t k_odd = 0u;
            for (uint32_t i = 0u; i < n; i++) {
                uint32_t x = (((cur_val >> i) & 1u) != 0u) ? (m4 - w3[i]) : w3[i];
                if ((x & 1u) != 0u) k_odd += 1u;
            }
            if (k_odd < ((n >= 3u) ? 2u : 1u)) return true;
            for (uint32_t a = 1u; a <= 4u; a++) {
                uint32_t d = 1u << a;
                uint32_t bad = 0u;
                const device uint32_t *row = wshift_cost + (a * 11u);
                for (uint32_t i = 0u; i < n; i++) {
                    uint32_t x = (((cur_val >> i) & 1u) != 0u) ? (m4 - w3[i]) : w3[i];
                    uint32_t tz = (x == 0u) ? a : ctz(x);
                    if (tz < a) {
                        bad += row[tz];
                        if (bad >= d) break;
                    }
                }
                if (bad < d) return true;
            }
            return false;
        }
    }
    return false;
}

// Returns 0 = survived, 1 = closed at e = 3, 2 = closed at e = 4 (L = 16).
inline uint32_t e3_quick_closes_warp(
    uint32_t n,
    uint32_t p,
    uint32_t max_e,
    const threadgroup uint32_t *w2,
    threadgroup uint32_t *w3_out,
    const device uint32_t *wshift_cost,
    uint32_t lane
) {
    uint32_t m3 = p << 2;
    uint32_t two_m3 = p << 3;
    uint32_t num_t = m3 >> 1;
    uint32_t thresh = (two_m3 - 1u) / (n + 1u);
    uint32_t hi_thresh = m3 - thresh;
    uint32_t recip = (uint32_t)((1ULL << 32) / (uint64_t)two_m3);
    uint32_t all_vars = (n == 32u) ? 0xFFFFFFFFu : ((1u << n) - 1u);

    uint32_t cur_asgn = 0u;
    uint32_t cur_val = 0u;
    for (uint32_t i = 0u; i < n; i++) {
        if ((w2[i] & 1u) != 0u) { cur_asgn = 1u << i; break; }
    }

    for (uint32_t pass = 0u; pass < 8u; pass++) {
        uint32_t unass = all_vars & ~cur_asgn;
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
                    uint32_t r = fast_mod_u32(t_odd * w2[i], two_m3, recip);
                    uint32_t d = (r <= m3) ? r : (two_m3 - r);
                    if (d <= thresh) neg |= (1u << i);
                    else if (d >= hi_thresh) pos |= (1u << i);
                }
                if (((cur_val & pos) | ((cur_asgn & ~cur_val) & neg)) == 0u) {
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
            if (simd_any(is_empty)) return 1u;
        }
        uint32_t all_f1 = simd_or(f_one);
        uint32_t all_f0 = simd_or(f_zero);
        if ((all_f1 & all_f0) != 0u) return 1u;
        uint32_t forced = all_f1 | all_f0;
        if (forced == 0u) break;
        cur_asgn |= forced;
        cur_val |= all_f1;
        if (cur_asgn == all_vars) {
            // Uniquely forced e = 3 lift! Check wshift(n, 3, w3) directly!
            if (lane < n) {
                uint32_t wi = w2[lane];
                w3_out[lane] = (((cur_val >> lane) & 1u) != 0u) ? (m3 - wi) : wi;
            }
            simdgroup_barrier(mem_flags::mem_threadgroup);
            if (wshift_closes_gpu(n, 3u, w3_out, wshift_cost)) return 1u;
            if (max_e >= 4u && e4_quick_closes_warp(n, p, w3_out, wshift_cost, lane)) {
                return 2u;
            }
            return 0u;
        }
    }
    return 0u;
}

template<uint32_t NW>
inline uint32_t lift_e2_warp(
    uint32_t n,
    uint32_t p,
    uint32_t max_e,
    const device uint32_t *wshift_cost,
    threadgroup HybridLiftScratch<NW> &sg,
    device atomic_uint *ctrl,
    uint32_t lane
) {
    uint32_t m2 = p << 1;
    uint32_t two_m2 = p << 2;
    uint32_t num_t = p;
    uint32_t thresh = (two_m2 - 1u) / (n + 1u);
    uint32_t hi_thresh = m2 - thresh;
    uint32_t recip = (uint32_t)((1ULL << 32) / (uint64_t)two_m2);

    uint32_t init_asgn = 0u;
    uint32_t init_val = 0u;
    for (uint32_t i = 0u; i < n; i++) {
        if ((sg.w1[i] & 1u) != 0u) { init_asgn = 1u << i; break; }
    }

    if (lane == 0u) sg.n_cl2 = 0u;
    simdgroup_barrier(mem_flags::mem_threadgroup);

    uint32_t f_one = 0u, f_zero = 0u;
    bool cl_overflow = false;
    for (uint32_t base = 0u; base < num_t; base += 32u) {
        uint32_t ti = base + lane;
        bool valid_t = (ti < num_t);
        uint32_t pos = 0u, neg = 0u;
        bool is_empty = false;
        bool emit_cl = false;
        if (valid_t) {
            uint32_t t_odd = (ti << 1) + 1u;
            for (uint32_t i = 0u; i < n; i++) {
                uint32_t r = fast_mod_u32(t_odd * sg.w1[i], two_m2, recip);
                uint32_t d = (r <= m2) ? r : (two_m2 - r);
                if (d <= thresh) neg |= (1u << i);
                else if (d >= hi_thresh) pos |= (1u << i);
            }
            uint32_t any = pos | neg;
            if (any == 0u) {
                is_empty = true;
            } else if ((init_asgn & neg) == 0u) {
                if ((any & (any - 1u)) == 0u) {
                    if (pos != 0u) f_one |= any;
                    else f_zero |= any;
                } else {
                    emit_cl = true;
                }
            }
        }
        if (simd_any(is_empty)) return 0u;

        uint32_t emask = ballot32(emit_cl);
        uint32_t ecnt = popcount(emask);
        if (ecnt > 0u) {
            uint32_t cur_n = sg.n_cl2;
            constexpr uint32_t MAX_CL_E2 = (NW == 4u) ? MAX_CL_E2_NW4 : MAX_CL_E2_NW8;
            if (cur_n + ecnt > MAX_CL_E2) {
                cl_overflow = true;
                break;
            }
            if (emit_cl) {
                uint32_t off = cur_n + popcount(emask & ((1u << lane) - 1u));
                sg.e2_cl[off].pos = pos;
                sg.e2_cl[off].neg = neg;
            }
            simdgroup_barrier(mem_flags::mem_threadgroup);
            if (lane == 0u) sg.n_cl2 = cur_n + ecnt;
            simdgroup_barrier(mem_flags::mem_threadgroup);
        }
    }
    if (cl_overflow) return 1u;

    uint32_t all_f1 = simd_or(f_one);
    uint32_t all_f0 = simd_or(f_zero);
    if ((all_f1 & (all_f0 | init_asgn)) != 0u) return 0u;
    init_asgn |= all_f1 | all_f0;
    init_val |= all_f1;

    uint32_t n_cl2 = sg.n_cl2;
    int32_t top = 0;
    if (lane == 0u) {
        sg.stk2[0].assigned = init_asgn;
        sg.stk2[0].val = init_val;
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);

    while (top >= 0) {
        uint32_t ca = sg.stk2[top].assigned;
        uint32_t cv = sg.stk2[top].val;
        top -= 1;

        uint32_t bvar = 0u;
        bool bpref = false;
        uint32_t res = warp_sat_unit_prop(n, sg.e2_cl, n_cl2, false, 0u, ca, cv, bvar, bpref, lane);
        if (res == 0u) continue;
        if (res == 1u) {
            if (lane < n) {
                uint32_t wi = sg.w1[lane];
                sg.w2[lane] = (((cv >> lane) & 1u) != 0u) ? (m2 - wi) : wi;
            }
            simdgroup_barrier(mem_flags::mem_threadgroup);
            if (wshift_closes_gpu(n, 2u, sg.w2, wshift_cost)) {
                continue;
            }
            if (max_e == 2u) return 1u;
            uint32_t e3r = e3_quick_closes_warp(n, p, max_e, sg.w2, sg.w3, wshift_cost, lane);
            if (e3r != 0u) {
                if (lane == 0u) {
                    uint32_t cslot = (e3r == 2u) ? CTRL_LIFT_E4_KILLED : CTRL_LIFT_E3_KILLED;
                    atomic_fetch_add_explicit(&ctrl[cslot], 1u, memory_order_relaxed);
                }
                continue;
            }
            return 1u;
        } else {
            if (top + 2 >= (int32_t)MAX_SAT_STK) return 1u;
            uint32_t v1 = bpref ? (cv | bvar) : cv;
            uint32_t v2 = bpref ? cv : (cv | bvar);
            if (lane == 0u) {
                sg.stk2[top + 1].assigned = ca | bvar;
                sg.stk2[top + 1].val = v2;
                sg.stk2[top + 2].assigned = ca | bvar;
                sg.stk2[top + 2].val = v1;
            }
            simdgroup_barrier(mem_flags::mem_threadgroup);
            top += 2;
        }
    }
    return 0u;
}

template<uint32_t NW>
inline void hybrid_census_lift_impl(
    constant HybridGpuParams &P,
    const device uint16_t *exp_tbl,
    const device uint32_t *e1_cov0_log,
    const device uint32_t *e1_cov1_log,
    const device uint32_t *wshift_cost,
    const device HybridCensusItem *census_buf,
    device atomic_uint *ctrl,
    device HybridLeaf *fallback_buf,
    threadgroup HybridLiftScratch<NW> &sg,
    uint32_t lane
) {
    uint32_t trunc = 0u;
    uint32_t num_census = 0u;
    if (lane == 0u) {
        trunc = atomic_load_explicit(&ctrl[CTRL_TRUNCATED], memory_order_relaxed);
        num_census = atomic_load_explicit(&ctrl[CTRL_CENSUS_CNT], memory_order_relaxed);
    }
    trunc = simd_broadcast_first(trunc);
    num_census = simd_broadcast_first(num_census);
    if (trunc != 0u || num_census == 0u) return;

    uint32_t n = P.n;
    uint32_t p = P.p;

    for (;;) {
        uint32_t idx = 0u;
        if (lane == 0u) {
            idx = atomic_fetch_add_explicit(&ctrl[CTRL_LIFT_NEXT], 1u, memory_order_relaxed);
        }
        idx = simd_broadcast_first(idx);
        if (idx >= num_census) break;

        uint8_t c_log[MAX_N];
        for (uint32_t i = 0u; i < n; i++) {
            c_log[i] = census_buf[idx].c_log[i];
        }
        uint32_t my_raw = (lane < n) ? (uint32_t)exp_tbl[c_log[lane]] : 0u;
        if (lane < n) sg.raw_c[lane] = my_raw;
        uint32_t even_if_one = ballot32(lane < n && ((my_raw & 1u) != 0u));

        if (lane == 0u) sg.n_cl1 = 0u;
        simdgroup_barrier(mem_flags::mem_threadgroup);

        // Build e = 1 clauses in parallel across 32 lanes (all m odd times!)
        uint32_t f_one = 0u, f_zero = 0u;
        bool e1_dead = false;
        for (uint32_t w = 0u; w < NW; w++) {
            uint32_t ti = (w << 5) + lane;
            bool need_t = (ti < P.m);
            uint32_t pos = 0u, neg = 0u;
            bool is_empty = false;
            bool emit_cl = false;
            if (need_t) {
                for (uint32_t i = 0u; i < n; i++) {
                    uint32_t base = (uint32_t)c_log[i] * NW;
                    if (((e1_cov0_log[base + w] >> lane) & 1u) != 0u) neg |= (1u << i);
                    if (((e1_cov1_log[base + w] >> lane) & 1u) != 0u) pos |= (1u << i);
                }
                uint32_t any = pos | neg;
                if (any == 0u) {
                    is_empty = true;
                } else if ((any & (any - 1u)) == 0u) {
                    if (pos != 0u) f_one |= any;
                    else f_zero |= any;
                } else {
                    emit_cl = true;
                }
            }
            if (simd_any(is_empty)) { e1_dead = true; break; }
            uint32_t emask = ballot32(emit_cl);
            uint32_t ecnt = popcount(emask);
            if (ecnt > 0u) {
                uint32_t cur_n = sg.n_cl1;
                if (emit_cl) {
                    uint32_t off = cur_n + popcount(emask & ((1u << lane) - 1u));
                    sg.e1_cl[off].pos = pos;
                    sg.e1_cl[off].neg = neg;
                }
                simdgroup_barrier(mem_flags::mem_threadgroup);
                if (lane == 0u) sg.n_cl1 = cur_n + ecnt;
                simdgroup_barrier(mem_flags::mem_threadgroup);
            }
        }
        if (e1_dead) {
            if (lane == 0u) {
                atomic_fetch_add_explicit(&ctrl[CTRL_LIFT_CLOSED], 1u, memory_order_relaxed);
                atomic_fetch_add_explicit(&ctrl[CTRL_LIFT_E1_KILLED], 1u, memory_order_relaxed);
            }
            continue;
        }
        uint32_t all_f1 = simd_or(f_one);
        uint32_t all_f0 = simd_or(f_zero);
        if ((all_f1 & all_f0) != 0u) {
            if (lane == 0u) {
                atomic_fetch_add_explicit(&ctrl[CTRL_LIFT_CLOSED], 1u, memory_order_relaxed);
                atomic_fetch_add_explicit(&ctrl[CTRL_LIFT_E1_KILLED], 1u, memory_order_relaxed);
            }
            continue;
        }
        uint32_t init_asgn = all_f1 | all_f0;
        uint32_t init_val  = all_f1;

        uint32_t n_cl1 = sg.n_cl1;
        int32_t top = 0;
        if (lane == 0u) {
            sg.stk1[0].assigned = init_asgn;
            sg.stk1[0].val = init_val;
        }
        simdgroup_barrier(mem_flags::mem_threadgroup);

        bool need_fallback = false;
        bool touched_e2 = false;
        while (top >= 0) {
            uint32_t ca = sg.stk1[top].assigned;
            uint32_t cv = sg.stk1[top].val;
            top -= 1;

            uint32_t bvar = 0u;
            bool bpref = false;
            uint32_t res = warp_sat_unit_prop(n, sg.e1_cl, n_cl1, true, even_if_one, ca, cv, bvar, bpref, lane);
            if (res == 0u) continue;
            if (res == 1u) {
                if (lane < n) {
                    uint32_t x = sg.raw_c[lane];
                    sg.w1[lane] = (((cv >> lane) & 1u) != 0u) ? (p - x) : x;
                }
                simdgroup_barrier(mem_flags::mem_threadgroup);
                if (wshift_closes_gpu(n, 1u, sg.w1, wshift_cost)) {
                    continue;
                }
                if (P.max_e == 1u) {
                    need_fallback = true;
                    break;
                }
                touched_e2 = true;
                uint32_t r2 = lift_e2_warp<NW>(n, p, P.max_e, wshift_cost, sg, ctrl, lane);
                if (r2 != 0u) {
                    need_fallback = true;
                    break;
                }
            } else {
                if (top + 2 >= (int32_t)MAX_SAT_STK) {
                    need_fallback = true;
                    break;
                }
                uint32_t v1 = bpref ? (cv | bvar) : cv;
                uint32_t v2 = bpref ? cv : (cv | bvar);
                if (lane == 0u) {
                    sg.stk1[top + 1].assigned = ca | bvar;
                    sg.stk1[top + 1].val = v2;
                    sg.stk1[top + 2].assigned = ca | bvar;
                    sg.stk1[top + 2].val = v1;
                }
                simdgroup_barrier(mem_flags::mem_threadgroup);
                top += 2;
            }
        }

        if (lane == 0u) {
            if (need_fallback) {
                uint32_t fidx = atomic_fetch_add_explicit(&ctrl[CTRL_FALLBACK_CNT], 1u, memory_order_relaxed);
                if (fidx < P.max_fallback) {
                    HybridLeaf lf;
                    for (uint32_t i = 0u; i < n; i++) lf.vals[i] = (uint16_t)sg.raw_c[i];
                    insertion_sort_u16(lf.vals, n);
                    for (uint32_t i = n; i < MAX_N; i++) lf.vals[i] = 0u;
                    lf.len = (uint16_t)n;
                    lf.flags = 0u;
                    fallback_buf[fidx] = lf;
                } else {
                    atomic_store_explicit(&ctrl[CTRL_TRUNCATED], 1u, memory_order_relaxed);
                }
            } else {
                atomic_fetch_add_explicit(&ctrl[CTRL_LIFT_CLOSED], 1u, memory_order_relaxed);
                if (touched_e2) {
                    atomic_fetch_add_explicit(&ctrl[CTRL_LIFT_E2_KILLED], 1u, memory_order_relaxed);
                } else {
                    atomic_fetch_add_explicit(&ctrl[CTRL_LIFT_E1_KILLED], 1u, memory_order_relaxed);
                }
            }
        }
        simdgroup_barrier(mem_flags::mem_threadgroup);
    }
}

// ============================================================================
// Kernel Entry Points (NW = 4 for p <= 257, NW = 8 for 257 < p <= 513)
// ============================================================================

constant uint32_t DFS_SGS_PER_TG_NW4  = 4u;
constant uint32_t DFS_SGS_PER_TG_NW8  = 2u;
constant uint32_t LIFT_SGS_PER_TG_NW4 = 4u;
constant uint32_t LIFT_SGS_PER_TG_NW8 = 4u;

kernel void hybrid_cov2_dfs_nw4(
    constant HybridGpuParams &P            [[buffer(0)]],
    const device uint32_t *hankel_win      [[buffer(1)]],
    const device uint16_t *exp_tbl         [[buffer(2)]],
    const device uint16_t *r_less_log      [[buffer(3)]],
    const device uint16_t *root_rank_log   [[buffer(4)]],
    const device uint8_t  *rank1_log       [[buffer(5)]],
    const device uint16_t *s_less_log      [[buffer(6)]],
    const device uint8_t  *rank2_log       [[buffer(7)]],
    const device uint16_t *t_less_log      [[buffer(8)]],
    const device uint16_t *inv_deg_u16     [[buffer(9)]],
    const device HybridWorkItem *items     [[buffer(10)]],
    device atomic_uint *ctrl               [[buffer(11)]],
    device HybridCensusItem *census_buf    [[buffer(12)]],
    device HybridLeaf *tree_buf            [[buffer(13)]],
    device HybridLeaf *fallback_buf        [[buffer(14)]],
    device HybridWorkItem *ov_buf          [[buffer(15)]],
    device HybridSgStats *sg_stats         [[buffer(16)]],
    uint32_t tg_id                         [[threadgroup_position_in_grid]],
    uint32_t tid_in_tg                     [[thread_index_in_threadgroup]],
    uint32_t sg_in_tg                      [[simdgroup_index_in_threadgroup]],
    uint32_t lane                          [[thread_index_in_simdgroup]]
) {
    threadgroup uint32_t tg_hankel[256];
    threadgroup uint16_t tg_exp[128];
    threadgroup HybridDfsScratch<4u> scratch[DFS_SGS_PER_TG_NW4];

    uint32_t win_len = P.m + 128u;
    for (uint32_t i = tid_in_tg; i < win_len; i += DFS_SGS_PER_TG_NW4 * 32u) {
        tg_hankel[i] = hankel_win[i];
    }
    for (uint32_t i = tid_in_tg; i < P.m; i += DFS_SGS_PER_TG_NW4 * 32u) {
        tg_exp[i] = exp_tbl[i];
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    if (sg_in_tg >= DFS_SGS_PER_TG_NW4) return;
    hybrid_cov2_dfs_impl<4u>(
        P, tg_hankel, tg_exp, r_less_log, root_rank_log, rank1_log, s_less_log,
        rank2_log, t_less_log, inv_deg_u16,
        items, ctrl, census_buf, tree_buf, fallback_buf, ov_buf, sg_stats,
        scratch[sg_in_tg], tg_id * DFS_SGS_PER_TG_NW4 + sg_in_tg, lane);
}

kernel void hybrid_cov2_dfs_nw8(
    constant HybridGpuParams &P            [[buffer(0)]],
    const device uint32_t *hankel_win      [[buffer(1)]],
    const device uint16_t *exp_tbl         [[buffer(2)]],
    const device uint16_t *r_less_log      [[buffer(3)]],
    const device uint16_t *root_rank_log   [[buffer(4)]],
    const device uint8_t  *rank1_log       [[buffer(5)]],
    const device uint16_t *s_less_log      [[buffer(6)]],
    const device uint8_t  *rank2_log       [[buffer(7)]],
    const device uint16_t *t_less_log      [[buffer(8)]],
    const device uint16_t *inv_deg_u16     [[buffer(9)]],
    const device HybridWorkItem *items     [[buffer(10)]],
    device atomic_uint *ctrl               [[buffer(11)]],
    device HybridCensusItem *census_buf    [[buffer(12)]],
    device HybridLeaf *tree_buf            [[buffer(13)]],
    device HybridLeaf *fallback_buf        [[buffer(14)]],
    device HybridWorkItem *ov_buf          [[buffer(15)]],
    device HybridSgStats *sg_stats         [[buffer(16)]],
    uint32_t tg_id                         [[threadgroup_position_in_grid]],
    uint32_t tid_in_tg                     [[thread_index_in_threadgroup]],
    uint32_t sg_in_tg                      [[simdgroup_index_in_threadgroup]],
    uint32_t lane                          [[thread_index_in_simdgroup]]
) {
    threadgroup uint32_t tg_hankel[512];
    threadgroup uint16_t tg_exp[256];
    threadgroup HybridDfsScratch<8u> scratch[DFS_SGS_PER_TG_NW8];

    uint32_t win_len = P.m + 256u;
    for (uint32_t i = tid_in_tg; i < win_len; i += DFS_SGS_PER_TG_NW8 * 32u) {
        tg_hankel[i] = hankel_win[i];
    }
    for (uint32_t i = tid_in_tg; i < P.m; i += DFS_SGS_PER_TG_NW8 * 32u) {
        tg_exp[i] = exp_tbl[i];
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    if (sg_in_tg >= DFS_SGS_PER_TG_NW8) return;
    hybrid_cov2_dfs_impl<8u>(
        P, tg_hankel, tg_exp, r_less_log, root_rank_log, rank1_log, s_less_log,
        rank2_log, t_less_log, inv_deg_u16,
        items, ctrl, census_buf, tree_buf, fallback_buf, ov_buf, sg_stats,
        scratch[sg_in_tg], tg_id * DFS_SGS_PER_TG_NW8 + sg_in_tg, lane);
}

kernel void hybrid_census_lift_nw4(
    constant HybridGpuParams &P            [[buffer(0)]],
    const device uint16_t *exp_tbl         [[buffer(1)]],
    const device uint32_t *e1_cov0_log     [[buffer(2)]],
    const device uint32_t *e1_cov1_log     [[buffer(3)]],
    const device uint32_t *wshift_cost     [[buffer(4)]],
    const device HybridCensusItem *census_buf [[buffer(5)]],
    device atomic_uint *ctrl               [[buffer(6)]],
    device HybridLeaf *fallback_buf        [[buffer(7)]],
    uint32_t sg_in_tg                      [[simdgroup_index_in_threadgroup]],
    uint32_t lane                          [[thread_index_in_simdgroup]]
) {
    threadgroup HybridLiftScratch<4u> scratch[LIFT_SGS_PER_TG_NW4];
    if (sg_in_tg >= LIFT_SGS_PER_TG_NW4) return;
    hybrid_census_lift_impl<4u>(
        P, exp_tbl, e1_cov0_log, e1_cov1_log, wshift_cost,
        census_buf, ctrl, fallback_buf, scratch[sg_in_tg], lane);
}

kernel void hybrid_census_lift_nw8(
    constant HybridGpuParams &P            [[buffer(0)]],
    const device uint16_t *exp_tbl         [[buffer(1)]],
    const device uint32_t *e1_cov0_log     [[buffer(2)]],
    const device uint32_t *e1_cov1_log     [[buffer(3)]],
    const device uint32_t *wshift_cost     [[buffer(4)]],
    const device HybridCensusItem *census_buf [[buffer(5)]],
    device atomic_uint *ctrl               [[buffer(6)]],
    device HybridLeaf *fallback_buf        [[buffer(7)]],
    uint32_t sg_in_tg                      [[simdgroup_index_in_threadgroup]],
    uint32_t lane                          [[thread_index_in_simdgroup]]
) {
    threadgroup HybridLiftScratch<8u> scratch[LIFT_SGS_PER_TG_NW8];
    if (sg_in_tg >= LIFT_SGS_PER_TG_NW8) return;
    hybrid_census_lift_impl<8u>(
        P, exp_tbl, e1_cov0_log, e1_cov1_log, wshift_cost,
        census_buf, ctrl, fallback_buf, scratch[sg_in_tg], lane);
}
