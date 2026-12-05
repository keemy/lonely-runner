#include <metal_stdlib>
using namespace metal;

constant uint32_t MAX_STACK = 14;
constant uint32_t ITEM_WORDS = 20;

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
};

struct GpuWorkItem {
    uint32_t covered[ITEM_WORDS];
    uint32_t forb[ITEM_WORDS];
    uint16_t acc[24];
    uint16_t rem;
    uint16_t depth;
    uint16_t branch_t;
    uint16_t cand_pos;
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
    uint16_t acc[24];
    uint16_t rem;
    uint16_t depth;
    uint16_t branch_t; // 0xFFFF = unexpanded, 0xFFFE = uncov==0 (scan 1..half)
    uint16_t cand_pos;
    uint16_t top_ub_m1;
    uint16_t have_cap;
    uint16_t need;
    uint16_t _pad;
};

template<uint32_t NW, uint32_t MAX_H>
struct SgScratch {
    StackFrame<NW> stack[MAX_STACK];
    uint16_t cv[MAX_H + 4];
    uint16_t deg[MAX_H];
    uint16_t w[MAX_H];
    uint32_t uncov[NW];
    uint32_t hw_m0[NW];
    uint32_t hw_g[49];
    uint16_t hw_v[49];
    uint16_t hw_m;
};

inline bool bit_test(const threadgroup uint32_t *bs, uint32_t bit) {
    return ((bs[bit >> 5] >> (bit & 31u)) & 1u) != 0u;
}

inline void bit_set(threadgroup uint32_t *bs, uint32_t bit) {
    bs[bit >> 5] |= (1u << (bit & 31u));
}

inline uint32_t full_word(uint32_t half_p, uint32_t w) {
    uint32_t base = w << 5;
    if (base >= half_p) return 0u;
    uint32_t rem = half_p - base;
    if (rem >= 32u) return 0xFFFFFFFFu;
    return (1u << rem) - 1u;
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

template<uint32_t NW, uint32_t MAX_H, uint32_t SGS_PER_TG>
inline void cover_dfs_impl(
    constant GpuParams &params,
    device const uint32_t *masks,
    device const uint32_t *coverer_bits,
    device const uint16_t *coverers_flat,
    device const uint32_t *coverers_off,
    device const GpuWorkItem *items,
    device GpuWorkItem *overflow_out,
    device GpuLeaf *leaves_out,
    device atomic_uint *ctrl,
    device GpuSgStats *out_sg_stats,
    threadgroup SgScratch<NW, MAX_H> &sg,
    uint tg_idx,
    uint lane,
    uint sg_id
) {
    const uint32_t half_p = params.half_p;
    const uint32_t n = params.n;
    const uint32_t nw32 = params.nw32;
    const uint32_t cov_nw32 = params.cov_nw32;
    const uint32_t max_k = (half_p + 31u) >> 5;
    const uint32_t global_sg_id = tg_idx * SGS_PER_TG + sg_id;

    uint64_t local_nodes = 0;
    uint64_t local_prunes = 0;

    for (;;) {
        uint32_t item_idx = 0;
        if (lane == 0) {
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
        if (lane < 24u) {
            sg.stack[0].acc[lane] = items[item_idx].acc[lane];
        }
        if (lane == 0) {
            sg.stack[0].rem = items[item_idx].rem;
            sg.stack[0].depth = items[item_idx].depth;
            sg.stack[0].branch_t = items[item_idx].branch_t;
            sg.stack[0].cand_pos = items[item_idx].cand_pos;
            sg.stack[0].top_ub_m1 = 0;
            sg.stack[0].have_cap = 0;
            sg.stack[0].need = 0;
        }
        simdgroup_barrier(mem_flags::mem_threadgroup);

        int sp = 0;
        uint32_t iters = 0;

        while (sp >= 0) {
            threadgroup StackFrame<NW> &F = sg.stack[sp];
            const bool fresh = (F.branch_t == 0xFFFFu);

            if (fresh) {
                uint32_t cur_leaves = atomic_load_explicit(&ctrl[1], memory_order_relaxed);
                uint32_t cur_ov = atomic_load_explicit(&ctrl[2], memory_order_relaxed);
                uint32_t leaf_margin = (params.max_leaves >= 4096u) ? 1024u : 0u;
                uint32_t ov_margin = (params.max_overflow >= 256u) ? 64u : 0u;
                if (iters >= params.step_budget
                    || cur_leaves + leaf_margin >= params.max_leaves
                    || cur_ov + ov_margin >= params.max_overflow) {
                    if (lane == 0) {
                        uint32_t base_ov = atomic_fetch_add_explicit(&ctrl[2], (uint32_t)(sp + 1), memory_order_relaxed);
                        for (int k = 0; k <= sp; k++) {
                            uint32_t dst = base_ov + (uint32_t)k;
                            if (dst < params.max_overflow) {
                                for (uint32_t w = 0; w < NW; w++) {
                                    overflow_out[dst].covered[w] = sg.stack[k].covered[w];
                                    overflow_out[dst].forb[w] = sg.stack[k].forb[w];
                                }
                                for (uint32_t w = NW; w < ITEM_WORDS; w++) {
                                    overflow_out[dst].covered[w] = 0u;
                                    overflow_out[dst].forb[w] = 0u;
                                }
                                for (uint32_t i = 0; i < 24u; i++) {
                                    overflow_out[dst].acc[i] = sg.stack[k].acc[i];
                                }
                                overflow_out[dst].rem = sg.stack[k].rem;
                                overflow_out[dst].depth = sg.stack[k].depth;
                                overflow_out[dst].branch_t = sg.stack[k].branch_t;
                                overflow_out[dst].cand_pos = sg.stack[k].cand_pos;
                            }
                        }
                    }
                    simdgroup_barrier(mem_flags::mem_threadgroup);
                    sp = -1;
                    break;
                }
                local_nodes += 1;
                iters += 1;

                // Unit propagation + degree computation loop
                bool pruned_in_up = false;
                uint32_t min_deg = 0xFFFFu;
                for (;;) {
                    if (lane < NW) {
                        sg.uncov[lane] = (lane < nw32) ? (full_word(half_p, lane) & ~F.covered[lane]) : 0u;
                    }
                    simdgroup_barrier(mem_flags::mem_threadgroup);

                    bool any_uncov = false;
                    for (uint32_t w = 0; w < nw32; w++) {
                        if (sg.uncov[w] != 0u) { any_uncov = true; break; }
                    }

                    if (F.rem == 0u) {
                        if (!any_uncov && lane == 0) {
                            emit_leaf(F.acc, n, 0, n, params.max_leaves, leaves_out, ctrl);
                        }
                        pruned_in_up = true;
                        break;
                    }

                    if (F.rem == 1u) {
                        if (!any_uncov) {
                            for (uint32_t v = 1u + lane; v <= half_p; v += 32u) {
                                if (!bit_test(F.forb, v)) {
                                    emit_leaf(F.acc, n, v, F.depth, params.max_leaves, leaves_out, ctrl);
                                }
                            }
                        } else {
                            uint32_t first_t = 0u;
                            for (uint32_t w = 0; w < nw32; w++) {
                                uint32_t uw = sg.uncov[w];
                                if (uw != 0u) {
                                    first_t = (w << 5) + ctz(uw);
                                    break;
                                }
                            }
                            uint32_t off0 = coverers_off[first_t];
                            uint32_t off1 = coverers_off[first_t + 1u];
                            for (uint32_t i = off0 + lane; i < off1; i += 32u) {
                                uint32_t v = (uint32_t)coverers_flat[i];
                                if (!bit_test(F.forb, v)) {
                                    device const uint32_t *mv = masks + v * ITEM_WORDS;
                                    bool covers_all = true;
                                    for (uint32_t w = 0; w < nw32; w++) {
                                        if ((sg.uncov[w] & ~mv[w]) != 0u) {
                                            covers_all = false;
                                            break;
                                        }
                                    }
                                    if (covers_all) {
                                        emit_leaf(F.acc, n, v, F.depth, params.max_leaves, leaves_out, ctrl);
                                    }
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

                    uint32_t best_packed = 0xFFFFFFFFu;
                    for (uint32_t k = 0; k < max_k; k++) {
                        uint32_t t = lane + (k << 5);
                        if (t < half_p && bit_test(sg.uncov, t)) {
                            device const uint32_t *cb = coverer_bits + t * ITEM_WORDS;
                            uint32_t d = 0u;
                            for (uint32_t w = 0; w < cov_nw32; w++) {
                                d += popcount(cb[w] & ~F.forb[w]);
                            }
                            sg.deg[t] = (uint16_t)d;
                            uint32_t pk = (d << 10) | t;
                            if (pk < best_packed) best_packed = pk;
                        }
                    }
                    uint32_t g_pk = simd_min(best_packed);
                    min_deg = g_pk >> 10;
                    uint32_t t_min = g_pk & 1023u;
                    simdgroup_barrier(mem_flags::mem_threadgroup);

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
                        if (lane < nw32) {
                            F.covered[lane] |= masks[v_forced * ITEM_WORDS + lane];
                        }
                        if (lane == 0) {
                            F.acc[F.depth] = (uint16_t)v_forced;
                            F.depth += 1;
                            F.rem -= 1;
                        }
                        simdgroup_barrier(mem_flags::mem_threadgroup);
                        continue;
                    }
                    break;
                }

                simdgroup_barrier(mem_flags::mem_threadgroup);
                if (pruned_in_up) {
                    sp -= 1;
                    continue;
                }

                uint32_t need = 0u;
                for (uint32_t w = 0; w < nw32; w++) {
                    need += popcount(sg.uncov[w]);
                }
                if (need == 0u) {
                    if (lane == 0) {
                        F.branch_t = 0xFFFEu;
                        F.cand_pos = 1u;
                        F.have_cap = 0u;
                    }
                    simdgroup_barrier(mem_flags::mem_threadgroup);
                } else {
                    uint32_t c_loc[NW];
                    for (uint32_t k = 0; k < max_k; k++) {
                        uint32_t v = 1u + lane + (k << 5);
                        uint32_t c = 0u;
                        if (v <= half_p && !bit_test(F.forb, v)) {
                            device const uint32_t *mv = masks + v * ITEM_WORDS;
                            for (uint32_t w = 0; w < nw32; w++) {
                                c += popcount(mv[w] & sg.uncov[w]);
                            }
                        }
                        c_loc[k] = c;
                        if (v <= half_p) {
                            sg.cv[v] = (uint16_t)c;
                        }
                    }
                    simdgroup_barrier(mem_flags::mem_threadgroup);

                    uint32_t used_cv = 0u;
                    uint32_t tot_cv = 0u;
                    uint32_t kth_cv = 0u;
                    uint32_t top0_cv = 0u;
                    for (uint32_t r = 0; r < F.rem; r++) {
                        uint32_t my_best = 0u;
                        for (uint32_t k = 0; k < max_k; k++) {
                            uint32_t v = 1u + lane + (k << 5);
                            if (v <= half_p && ((used_cv >> k) & 1u) == 0u && !bit_test(F.forb, v)) {
                                uint32_t key = (c_loc[k] << 10) | v;
                                if (key > my_best) my_best = key;
                            }
                        }
                        uint32_t g_best = simd_max(my_best);
                        uint32_t c_val = g_best >> 10;
                        if (r == 0u) top0_cv = c_val;
                        if (c_val == 0u) { kth_cv = 0u; break; }
                        for (uint32_t k = 0; k < max_k; k++) {
                            uint32_t v = 1u + lane + (k << 5);
                            if (v <= half_p && ((used_cv >> k) & 1u) == 0u && ((c_loc[k] << 10) | v) == g_best) {
                                used_cv |= (1u << k);
                            }
                        }
                        tot_cv += c_val;
                        kth_cv = c_val;
                    }
                    if (tot_cv < need) {
                        local_prunes += 1;
                        sp -= 1;
                        continue;
                    }
                    if (lane == 0) {
                        F.top_ub_m1 = (uint16_t)(tot_cv - kth_cv);
                        F.have_cap = 1u;
                        F.need = (uint16_t)need;
                    }

                    // Unweighted Hunter-Worsley star overlap tightening (use_hw >= 1)
                    if (params.use_hw >= 1u && F.rem >= 2u && (tot_cv - need) <= top0_cv) {
                        uint32_t slack = tot_cv - need;
                        uint32_t min_c = (kth_cv > slack) ? (kth_cv - slack) : 0u;
                        if (lane == 0) sg.hw_m = 0u;
                        simdgroup_barrier(mem_flags::mem_threadgroup);
                        bool hw_overflow = false;
                        for (uint32_t k = 0; k < max_k; k++) {
                            uint32_t v = 1u + lane + (k << 5);
                            bool qual = (v <= half_p) && !bit_test(F.forb, v) && (c_loc[k] >= min_c);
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
                            if (lane == 0) sg.hw_m = (uint16_t)(base_m + cnt);
                            simdgroup_barrier(mem_flags::mem_threadgroup);
                        }
                        if (!hw_overflow) {
                            uint32_t m = (uint32_t)sg.hw_m;
                            if (m < F.rem) {
                                local_prunes += 1;
                                sp -= 1;
                                continue;
                            }
                            if (lane == 0) {
                                for (uint32_t a = 1; a < m; a++) {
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
                            simdgroup_barrier(mem_flags::mem_threadgroup);
                            bool feasible = false;
                            for (uint32_t i = 0; i <= m - F.rem; i++) {
                                uint32_t c0 = sg.hw_g[i];
                                if (c0 >= need) { feasible = true; break; }
                                if (c0 + (F.rem - 1u) * sg.hw_g[i + 1u] < need) break;
                                uint32_t rem_need = need - c0;
                                uint32_t v0 = (uint32_t)sg.hw_v[i];
                                if (lane < nw32) {
                                    sg.hw_m0[lane] = masks[v0 * ITEM_WORDS + lane] & sg.uncov[lane];
                                }
                                simdgroup_barrier(mem_flags::mem_threadgroup);
                                uint32_t rc_loc[2] = {0u, 0u};
                                for (uint32_t chunk = 0; chunk < 2u; chunk++) {
                                    uint32_t j = (i + 1u) + lane + (chunk << 5);
                                    if (j < m) {
                                        uint32_t vj = (uint32_t)sg.hw_v[j];
                                        device const uint32_t *mvj = masks + vj * ITEM_WORDS;
                                        uint32_t ov = 0u;
                                        for (uint32_t w = 0; w < nw32; w++) {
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
                                sp -= 1;
                                continue;
                            }
                        }
                    }

                    // Weighted-gain 1-round InvDeg (SCALE=4096) or Cap2 lb check for rem >= 3
                    bool pruned_dual = false;
                    if (params.use_wgain != 0u && F.rem >= 3u) {
                        uint32_t my_sum_w = 0u;
                        for (uint32_t k = 0; k < max_k; k++) {
                            uint32_t t = lane + (k << 5);
                            if (t < half_p && bit_test(sg.uncov, t)) {
                                uint32_t d = (uint32_t)sg.deg[t];
                                uint32_t wt = (d > 0u) ? (4096u / d) : 4096u;
                                if (wt == 0u) wt = 1u;
                                sg.w[t] = (uint16_t)wt;
                                my_sum_w += wt;
                            }
                        }
                        uint32_t sum_w = simd_sum(my_sum_w);
                        simdgroup_barrier(mem_flags::mem_threadgroup);

                        uint32_t g_loc[NW];
                        for (uint32_t k = 0; k < max_k; k++) {
                            uint32_t v = 1u + lane + (k << 5);
                            uint32_t gv = 0u;
                            if (v <= half_p && !bit_test(F.forb, v) && c_loc[k] > 0u) {
                                device const uint32_t *mv = masks + v * ITEM_WORDS;
                                for (uint32_t w = 0; w < nw32; w++) {
                                    uint32_t bits = mv[w] & sg.uncov[w];
                                    while (bits != 0u) {
                                        uint32_t b = ctz(bits);
                                        bits &= (bits - 1u);
                                        gv += (uint32_t)sg.w[(w << 5) + b];
                                    }
                                }
                            }
                            g_loc[k] = gv;
                        }
                        uint32_t used_g = 0u;
                        uint32_t tot_g = 0u;
                        uint32_t kth_g = 0u;
                        uint32_t top0_g = 0u;
                        for (uint32_t r = 0; r < F.rem; r++) {
                            uint32_t my_best = 0u;
                            for (uint32_t k = 0; k < max_k; k++) {
                                uint32_t v = 1u + lane + (k << 5);
                                if (v <= half_p && ((used_g >> k) & 1u) == 0u && !bit_test(F.forb, v)) {
                                    uint32_t key = (g_loc[k] << 10) | v;
                                    if (key > my_best) my_best = key;
                                }
                            }
                            uint32_t g_best = simd_max(my_best);
                            uint32_t g_val = g_best >> 10;
                            if (r == 0u) top0_g = g_val;
                            if (g_val == 0u) { kth_g = 0u; break; }
                            for (uint32_t k = 0; k < max_k; k++) {
                                uint32_t v = 1u + lane + (k << 5);
                                if (v <= half_p && ((used_g >> k) & 1u) == 0u && ((g_loc[k] << 10) | v) == g_best) {
                                    used_g |= (1u << k);
                                }
                            }
                            tot_g += g_val;
                            kth_g = g_val;
                        }
                        if (tot_g < sum_w) {
                            pruned_dual = true;
                        } else {
                            // (E) deletions into F.forb
                            uint32_t ub_m1 = tot_g - kth_g;
                            uint32_t del_words[NW];
                            for (uint32_t w = 0; w < cov_nw32; w++) del_words[w] = 0u;
                            bool any_del_local = false;
                            for (uint32_t k = 0; k < max_k; k++) {
                                uint32_t v = 1u + lane + (k << 5);
                                if (v <= half_p && !bit_test(F.forb, v) && g_loc[k] < kth_g && g_loc[k] + ub_m1 < sum_w) {
                                    del_words[v >> 5] |= (1u << (v & 31u));
                                    any_del_local = true;
                                }
                            }
                            uint32_t any_del = simd_or(any_del_local ? 1u : 0u);
                            if (any_del != 0u) {
                                for (uint32_t w = 0; w < cov_nw32; w++) {
                                    uint32_t dw = simd_or(del_words[w]);
                                    if (lane == 0 && dw != 0u) F.forb[w] |= dw;
                                }
                                simdgroup_barrier(mem_flags::mem_threadgroup);
                                uint32_t best_packed = 0xFFFFFFFFu;
                                for (uint32_t k = 0; k < max_k; k++) {
                                    uint32_t t = lane + (k << 5);
                                    if (t < half_p && bit_test(sg.uncov, t)) {
                                        device const uint32_t *cb = coverer_bits + t * ITEM_WORDS;
                                        uint32_t d = 0u;
                                        for (uint32_t w = 0; w < cov_nw32; w++) {
                                            d += popcount(cb[w] & ~F.forb[w]);
                                        }
                                        sg.deg[t] = (uint16_t)d;
                                        uint32_t pk = (d << 10) | t;
                                        if (pk < best_packed) best_packed = pk;
                                    }
                                }
                                uint32_t g_pk = simd_min(best_packed);
                                min_deg = g_pk >> 10;
                                simdgroup_barrier(mem_flags::mem_threadgroup);
                                if (min_deg == 0u) {
                                    pruned_dual = true;
                                }
                            }
                            // Weighted HW tightening inside wgain (use_hw >= 2)
                            if (!pruned_dual && params.use_hw >= 2u && (tot_g - sum_w) <= top0_g) {
                                uint32_t min_g = (kth_g > (tot_g - sum_w)) ? (kth_g - (tot_g - sum_w)) : 0u;
                                if (lane == 0) sg.hw_m = 0u;
                                simdgroup_barrier(mem_flags::mem_threadgroup);
                                bool hw_ov_w = false;
                                for (uint32_t k = 0; k < max_k; k++) {
                                    uint32_t v = 1u + lane + (k << 5);
                                    bool qual = (v <= half_p) && !bit_test(F.forb, v) && (g_loc[k] >= min_g);
                                    uint32_t off = simd_prefix_exclusive_sum(qual ? 1u : 0u);
                                    uint32_t cnt = simd_sum(qual ? 1u : 0u);
                                    uint32_t base_m = (uint32_t)sg.hw_m;
                                    if (base_m + cnt > 48u) {
                                        hw_ov_w = true;
                                        break;
                                    }
                                    if (qual) {
                                        sg.hw_g[base_m + off] = g_loc[k];
                                        sg.hw_v[base_m + off] = (uint16_t)v;
                                    }
                                    if (lane == 0) sg.hw_m = (uint16_t)(base_m + cnt);
                                    simdgroup_barrier(mem_flags::mem_threadgroup);
                                }
                                if (!hw_ov_w) {
                                    uint32_t m = (uint32_t)sg.hw_m;
                                    if (m < F.rem) {
                                        pruned_dual = true;
                                    } else {
                                        if (lane == 0) {
                                            for (uint32_t a = 1; a < m; a++) {
                                                uint32_t kg = sg.hw_g[a];
                                                uint16_t kv = sg.hw_v[a];
                                                int b = (int)a - 1;
                                                while (b >= 0 && sg.hw_g[b] < kg) {
                                                    sg.hw_g[b + 1] = sg.hw_g[b];
                                                    sg.hw_v[b + 1] = sg.hw_v[b];
                                                    b--;
                                                }
                                                sg.hw_g[b + 1] = kg;
                                                sg.hw_v[b + 1] = kv;
                                            }
                                        }
                                        simdgroup_barrier(mem_flags::mem_threadgroup);
                                        bool feas_w = false;
                                        for (uint32_t i = 0; i <= m - F.rem; i++) {
                                            uint32_t g0 = sg.hw_g[i];
                                            if (g0 >= sum_w) { feas_w = true; break; }
                                            if (g0 + (F.rem - 1u) * sg.hw_g[i + 1u] < sum_w) break;
                                            uint32_t rem_need_w = sum_w - g0;
                                            uint32_t v0 = (uint32_t)sg.hw_v[i];
                                            if (lane < nw32) {
                                                sg.hw_m0[lane] = masks[v0 * ITEM_WORDS + lane] & sg.uncov[lane];
                                            }
                                            simdgroup_barrier(mem_flags::mem_threadgroup);
                                            uint32_t rg_loc[2] = {0u, 0u};
                                            for (uint32_t chunk = 0; chunk < 2u; chunk++) {
                                                uint32_t j = (i + 1u) + lane + (chunk << 5);
                                                if (j < m) {
                                                    uint32_t vj = (uint32_t)sg.hw_v[j];
                                                    device const uint32_t *mvj = masks + vj * ITEM_WORDS;
                                                    uint32_t ov_w = 0u;
                                                    for (uint32_t w = 0; w < nw32; w++) {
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
                                            if (res_w >= rem_need_w) { feas_w = true; break; }
                                        }
                                        if (!feas_w) pruned_dual = true;
                                    }
                                }
                            }
                        }
                    } else if (F.rem >= 3u) {
                        float my_lb = 0.0f;
                        for (uint32_t k = 0; k < max_k; k++) {
                            uint32_t t = lane + (k << 5);
                            if (t < half_p && bit_test(sg.uncov, t)) {
                                uint32_t off0 = coverers_off[t];
                                uint32_t off1 = coverers_off[t + 1u];
                                uint16_t mx = 0u;
                                for (uint32_t i = off0; i < off1; i++) {
                                    uint32_t v = (uint32_t)coverers_flat[i];
                                    uint16_t c = sg.cv[v];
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
                        sp -= 1;
                        continue;
                    }

                    uint32_t best_branch = 0xFFFFFFFFu;
                    for (uint32_t k = 0; k < max_k; k++) {
                        uint32_t t = lane + (k << 5);
                        if (t < half_p && bit_test(sg.uncov, t) && (uint32_t)sg.deg[t] == min_deg) {
                            uint32_t sc = 0u;
                            if (params.use_branch4 != 0u) {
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
                    if (lane == 0) {
                        F.branch_t = (uint16_t)(g_branch & 1023u);
                        F.cand_pos = 0u;
                    }
                    simdgroup_barrier(mem_flags::mem_threadgroup);
                }
            } else {
                if (F.branch_t != 0xFFFEu && F.have_cap != 0u) {
                    if (lane < nw32) {
                        sg.uncov[lane] = full_word(half_p, lane) & ~F.covered[lane];
                    }
                    simdgroup_barrier(mem_flags::mem_threadgroup);
                }
            }

            uint32_t bt = F.branch_t;
            uint32_t chosen_v = 0u;
            uint32_t next_cand_pos = 0u;
            bool need_cv_on_demand = !fresh && (F.have_cap != 0u);
            if (bt == 0xFFFEu) {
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
                uint32_t pos = (uint32_t)F.cand_pos;

                while (pos < len) {
                    uint32_t idx = pos + lane;
                    uint32_t v = (idx < len) ? (uint32_t)coverers_flat[off0 + idx] : 0u;
                    bool allowed = (idx < len) && !bit_test(F.forb, v);
                    uint32_t cv_v = 0u;
                    if (allowed && F.have_cap != 0u) {
                        if (need_cv_on_demand) {
                            device const uint32_t *mv = masks + v * ITEM_WORDS;
                            for (uint32_t w = 0; w < nw32; w++) {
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
                    uint32_t del_w[NW];
                    for (uint32_t w = 0; w < cov_nw32; w++) del_w[w] = 0u;
                    if (la_prune && idx < first_ok) {
                        del_w[v >> 5] |= (1u << (v & 31u));
                    }
                    for (uint32_t w = 0; w < cov_nw32; w++) {
                        uint32_t dw = simd_or(del_w[w]);
                        if (lane == 0 && dw != 0u) F.forb[w] |= dw;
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

            if (chosen_v == 0u) {
                sp -= 1;
                continue;
            }

            int csp = sp + 1;
            threadgroup StackFrame<NW> &C = sg.stack[csp];
            if (lane < NW) {
                uint32_t m_w = (lane < nw32) ? masks[chosen_v * ITEM_WORDS + lane] : 0u;
                C.covered[lane] = F.covered[lane] | m_w;
                C.forb[lane] = F.forb[lane];
            }
            if (lane < 24u) {
                C.acc[lane] = F.acc[lane];
            }
            simdgroup_barrier(mem_flags::mem_threadgroup);
            if (lane == 0) {
                bit_set(F.forb, chosen_v);
                F.cand_pos = (uint16_t)next_cand_pos;
                C.acc[F.depth] = (uint16_t)chosen_v;
                C.rem = F.rem - 1;
                C.depth = F.depth + 1;
                C.branch_t = 0xFFFFu;
                C.cand_pos = 0;
                C.top_ub_m1 = 0;
                C.have_cap = 0;
                C.need = 0;
            }
            simdgroup_barrier(mem_flags::mem_threadgroup);
            sp = csp;
        }
    }

    if (lane == 0) {
        out_sg_stats[global_sg_id].nodes = local_nodes;
        out_sg_stats[global_sg_id].prunes = local_prunes;
    }
}

#define DEFINE_COVER_KERNEL(NAME, NW_V, MAX_H_V, SGS_V) \
kernel void NAME( \
    constant GpuParams &params [[buffer(0)]], \
    device const uint32_t *masks [[buffer(1)]], \
    device const uint32_t *coverer_bits [[buffer(2)]], \
    device const uint16_t *coverers_flat [[buffer(3)]], \
    device const uint32_t *coverers_off [[buffer(4)]], \
    device const GpuWorkItem *items [[buffer(5)]], \
    device GpuWorkItem *overflow_out [[buffer(6)]], \
    device GpuLeaf *leaves_out [[buffer(7)]], \
    device atomic_uint *ctrl [[buffer(8)]], \
    device GpuSgStats *out_sg_stats [[buffer(9)]], \
    uint tg_idx [[threadgroup_position_in_grid]], \
    uint lane [[thread_index_in_simdgroup]], \
    uint sg_id [[simdgroup_index_in_threadgroup]] \
) { \
    threadgroup SgScratch<NW_V, MAX_H_V> tg_mem[SGS_V]; \
    cover_dfs_impl<NW_V, MAX_H_V, SGS_V>( \
        params, masks, coverer_bits, coverers_flat, coverers_off, \
        items, overflow_out, leaves_out, ctrl, out_sg_stats, \
        tg_mem[sg_id], tg_idx, lane, sg_id); \
}

DEFINE_COVER_KERNEL(cover_dfs_simd_nw5, 5u, 160u, 4u)
DEFINE_COVER_KERNEL(cover_dfs_simd_nw10, 10u, 320u, 4u)
DEFINE_COVER_KERNEL(cover_dfs_simd_nw16, 16u, 512u, 2u)
DEFINE_COVER_KERNEL(cover_dfs_simd_nw20, 20u, 640u, 2u)
