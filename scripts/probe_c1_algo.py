#!/usr/bin/env python3
"""Campaign C Algorithmic Deep-Pruning Probe & Out-of-Tree A/B Harness.

Reproduces the Campaign C algorithmic research track (`c1-algo-deep-pruning`):
  1. Out-of-tree Metal shader generator (`--mode gen-metal`) applying the winning
     `F_A_top3_rtv` stack on top of `tools/solver/metal/cover_dfs.metal` without
     modifying any tracked repository files:
       - `F3_u16`: lane-private packed `u16` dual weights (`w0=512`, `halve>12288`,
         eliminates `sg.w[MAX_H]` SMEM traffic & `halve>240` rebuilds) with 2-tier
         gap-adaptive step (`sh = min(2 + (wr>>2) + (best_gap<64) + (best_gap<20), 6)`).
       - `B1-symdiff`: incremental `uc ^ g_uc_lane` delta on warm `wr=0` / `pre_r0_warm`.
       - `no-cvu`: sort branching candidates by `sg.g[v]` DESC (eliminates `O(m*NW)` popcount loop).
       - `D(prev)^D(cur)` direct sibling lookahead (eliminates `g_bak[NW]` 12-16 regs/lane).
       - `reg_topv`: register-resident `top_v[0..31]` via `simd_shuffle` (`-24 B` SMEM,
         fixes `rem > 12` MW subgradient truncation on `k >= 19`).
       - `TOP3_EXTRACT`: 3-slot (`b1, b2, b3`) per-lane extraction in `extract_top_rem_sparse`.
       - Optional `--rprop` (`1-reg` damp-only Rprop, `-7.3%` nodes) and `--prop-stall`.
  2. Out-of-tree `wgain.rs` patcher (`--mode gen-wgain`) applying the matching
     CPU-steal `step_mode == 7` upgrade (`w0_cold=256`, 2-tier `sh <= 6`, proportional stall).
  3. GPU-verified `8/8` `--parity` + 10-rep `par_k13_p179` stress runner (`--mode parity`).
  4. Warm-cache, direction-reversed, strictly interleaved 8-prime Track `G` A/B runner
     (`--mode ab`) measuring `sol_ms`, `GPUTOTAL gpu_ms`, `gpu_nodes`, and `cpu_nodes`
     for both `--gpu-only` (`LR_GPU_CPU_STEAL=0`) and Production (`LR_GPU_CPU_STEAL=1`).
"""

import argparse
import json
import math
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

BASE_ENV: Dict[str, str] = {
    "LR_ORDERLY": "4",
    "LR_ORDERLY_LEAF": "1",
    "LR_WSHIFT": "1",
    "LR_BRANCH": "4",
    "LR_WGAIN": "4",
    "LR_WGAIN_ROUNDS": "9",
    "LR_WGAIN_MIN_REM": "2",
    "LR_WGAIN_PATTAB": "2",
    "LR_WGAIN_STEP": "1",
    "LR_HW": "0",
    "LR_CPU_STEAL": "1",
    "LR_DOM_LIFT": "1",
    "LR_DOM3": "1",
    "LR_GPU": "1",
    "LR_GPU_LOGC": "1",
    "LR_GPU_FLAGS": "1735124037",
    "LR_GPU_BATCH": "65536",
    "LR_GPU_STEPS": "1024",
    "LR_GPU_DBUF_PACE": "1",
    "LR_SHARD_INFO": "1",
    "LR_GPU_DEBUG": "1",
}

# Exact 8-prime Track G benchmark suite matching scripts/bench_solver_1_5x.py
PRIMES_8: List[Tuple[str, int, int, str, Dict[str, str]]] = [
    ("k18_p647", 17, 647, "2,2", {"LR_SPLIT_DEPTH": "4", "LR_SHARD": "17/16384"}),
    ("k18_p701", 17, 701, "2,2", {"LR_SPLIT_DEPTH": "4", "LR_SHARD": "17/65536"}),
    ("k19_p683", 18, 683, "2,2", {"LR_SPLIT_DEPTH": "4", "LR_SHARD": "101/560818"}),
    ("k19_p701", 18, 701, "2,2", {"LR_SPLIT_DEPTH": "4", "LR_SHARD": "101/597275"}),
    ("k20_p797", 19, 797, "2,2", {"LR_SPLIT_DEPTH": "2", "LR_SAMPLE": "18:6"}),
    ("k20_p859", 19, 859, "2,2", {"LR_SPLIT_DEPTH": "2", "LR_SAMPLE": "10:6"}),
    ("k21_p881", 20, 881, "2,2", {"LR_SPLIT_DEPTH": "2", "LR_SAMPLE": "33:7"}),
    ("k21_p941", 20, 941, "2,2", {"LR_SPLIT_DEPTH": "2", "LR_SAMPLE": "2:7"}),
]

WARM_SHARDS: List[Tuple[int, int, str, Dict[str, str]]] = [
    (17, 701, "2,2", {"LR_SPLIT_DEPTH": "2", "LR_SAMPLE": "1:10"}),
    (19, 797, "2,2", {"LR_SPLIT_DEPTH": "2", "LR_SAMPLE": "1:10"}),
    (20, 941, "2,2", {"LR_SPLIT_DEPTH": "2", "LR_SAMPLE": "1:11"}),
]

RE_GPU = re.compile(r"GPUSTATS.*?nodes=(\d+)")
RE_DEV = re.compile(r'GPUSTATS dev="([^"]+)"')
RE_CN = re.compile(r"cover_nodes=(\d+)")
RE_SOL = re.compile(r"time=([0-9.]+)ms\s+cover_nodes=")
RE_GPUTOT = re.compile(r"^GPUTOTAL\s+gpu_ms=([0-9.]+)", re.M)
RE_PAR = re.compile(r"l1_covers=\d+ l1_hash=[0-9a-f]+")


def rep_once(src: str, old: str, new: str) -> str:
    cnt = src.count(old)
    if cnt != 1:
        raise ValueError(f"Expected 1 occurrence of anchor {old[:80]!r}, found {cnt}")
    return src.replace(old, new, 1)


def generate_metal_shader(
    src_path: Path,
    out_path: Path,
    enable_rprop: bool = False,
    enable_prop_stall: bool = False,
) -> None:
    """Transform `cover_dfs.metal` into an out-of-tree `F_A_top3_rtv` shader."""
    src = src_path.read_text()
    anchor = (
        "template<uint32_t NW, uint32_t MAX_H, uint32_t SGS_PER_TG, bool LOGC>\n"
        "inline void cover_dfs_fast_impl("
    )
    idx_fast = src.index(anchor)
    head = src[:idx_fast]
    body = src[idx_fast:]

    # 1. Eliminate sg.top_v[12] (-24 B SMEM) in FastSgScratch
    head = rep_once(
        head,
        "    uint16_t top_v[12];\n",
        "    // top_v[12] eliminated (-24 B SMEM): register-resident my_top_v supports rem<=32\n",
    )

    # 2. Upgrade extract_top_rem_sparse to TOP3_EXTRACT + register-resident my_top_v
    head = rep_once(
        head,
        "    device const uint16_t *lc_exp,\n    device const uint16_t *lc_log\n) {",
        "    device const uint16_t *lc_exp,\n    device const uint16_t *lc_log,\n"
        "    thread uint32_t &my_top_v_out\n) {",
    )
    head = rep_once(
        head,
        "    uint32_t b1 = 0u;\n    uint32_t b2 = 0u;",
        "    if (write_top_v) my_top_v_out = 0u;\n"
        "    uint32_t b1 = 0u;\n    uint32_t b2 = 0u;\n    uint32_t b3 = 0u;",
    )
    head = rep_once(
        head,
        "                if (key > b1) {\n                    b2 = b1;\n                    b1 = key;\n                } else if (key > b2) {\n                    b2 = key;\n                }",
        "                if (key > b1) {\n                    b3 = b2;\n                    b2 = b1;\n                    b1 = key;\n"
        "                } else if (key > b2) {\n                    b3 = b2;\n                    b2 = key;\n"
        "                } else if (key > b3) {\n                    b3 = key;\n                }",
    )
    head = rep_once(
        head,
        "            if (write_top_v && lane == 0u && r < 12u) sg.top_v[r] = 0u;",
        "            if (write_top_v && lane == r) my_top_v_out = 0u;",
    )
    head = rep_once(
        head,
        "        if (write_top_v && lane == 0u && r < 12u) {\n            sg.top_v[r] = (uint16_t)best_v;\n        }",
        "        if (write_top_v && lane == r) my_top_v_out = best_v;",
    )
    head = rep_once(
        head,
        "            b1 = b2;\n            b2 = 0u;\n        }\n        bool need_refill = i_won && (lane_wins >= 2u);",
        "            b1 = b2;\n            b2 = b3;\n            b3 = 0u;\n        }\n"
        "        bool need_refill = i_won && (lane_wins >= 3u);",
    )
    head = rep_once(
        head,
        "                uint32_t nb1 = 0u;\n                uint32_t nb2 = 0u;",
        "                uint32_t nb1 = 0u;\n                uint32_t nb2 = 0u;\n                uint32_t nb3 = 0u;",
    )
    head = rep_once(
        head,
        "                            if (key > nb1) {\n                                nb2 = nb1;\n                                nb1 = key;\n                            } else if (key > nb2) {\n                                nb2 = key;\n                            }",
        "                            if (key > nb1) {\n                                nb3 = nb2;\n                                nb2 = nb1;\n                                nb1 = key;\n"
        "                            } else if (key > nb2) {\n                                nb3 = nb2;\n                                nb2 = key;\n"
        "                            } else if (key > nb3) {\n                                nb3 = key;\n                            }",
    )
    head = rep_once(
        head,
        "                b1 = nb1;\n                b2 = nb2;\n                lane_wins = 0u;",
        "                b1 = nb1;\n                b2 = nb2;\n                b3 = nb3;\n                lane_wins = 0u;",
    )

    # 3. Direct-register + direct-alive_w refresh_min_deg helper
    head += """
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
            uint32_t wk = (k & 1u) ? (w_pack[k >> 1] >> 16) : (w_pack[k >> 1] & 0xFFFFu);
            uint32_t tie = min(255u, wk >> 5);
            uint32_t pk = (dc << 20) | (tie << 10) | t;
            if (pk < best_packed) best_packed = pk;
        }
        if (early_deg != 0u && simd_any((best_packed >> 20) <= early_deg)) break;
    }
    uint32_t r = simd_min(best_packed);
    return ((r >> 20) << 10) | (r & 1023u);
}
"""

    # 4. Lane-private packed u16 weights + B1-symdiff + reg_topv state
    body = rep_once(
        body,
        "        bool w_warm = false;",
        "        bool w_warm = false;\n"
        "        uint32_t w_pack[(NW + 1u) >> 1];\n"
        "        #pragma unroll\n"
        "        for (uint32_t k = 0u; k < ((NW + 1u) >> 1); k++) w_pack[k] = (512u << 16) | 512u;\n"
        "#define W_GET(idx) (((idx) & 1u) ? (w_pack[(idx) >> 1] >> 16) : (w_pack[(idx) >> 1] & 0xFFFFu))\n"
        "#define W_SET(idx, val) do { uint32_t _p = w_pack[(idx) >> 1]; uint32_t _v = (uint32_t)(val) & 0xFFFFu; "
        "w_pack[(idx) >> 1] = ((idx) & 1u) ? ((_p & 0xFFFFu) | (_v << 16)) : ((_p & 0xFFFF0000u) | _v); } while (0)\n"
        "        uint32_t g_uc_lane = 0u;\n"
        "        uint32_t g_sum_w = 0u;\n"
        "        bool g_valid = false;\n"
        "        uint32_t my_top_v = 0u;",
    )

    # Patch all 4 extract_top_rem_sparse call sites in body
    for old_call in [
        "                                extract_top_rem_sparse<NW, MAX_H, LOGC>(\n"
        "                                    alive_w, sg.g, (uint32_t)F.rem, pre_sum_w, true, lane, sg,\n"
        "                                    pre_tot_g, pre_kth_g, pre_g_next, dummy_min_g, lc_exp, lc_log\n"
        "                                );",
        "                            extract_top_rem_sparse<NW, MAX_H, LOGC>(\n"
        "                                alive_w, sg.g, (uint32_t)F.rem, pre_sum_w, true, lane, sg,\n"
        "                                pre_tot_g, pre_kth_g, pre_g_next, pre_min_g, lc_exp, lc_log\n"
        "                            );",
        "                            extract_top_rem_sparse<NW, MAX_H, LOGC>(\n"
        "                                alive_w, sg.g, (uint32_t)F.rem, sum_w, true, lane, sg,\n"
        "                                tot_g, kth_g, g_next, round_min_g, lc_exp, lc_log\n"
        "                            );",
        "                                    extract_top_rem_sparse<NW, MAX_H, LOGC>(\n"
        "                                        alive_w, sg.g, c_rem, c_sum_w, (use_child0_inh && si == 0), lane, sg,\n"
        "                                        c_tot, c_kth, c_g_next, c_dummy_min, lc_exp, lc_log\n"
        "                                    );",
    ]:
        body = rep_once(
            body,
            old_call,
            old_call.replace("lc_exp, lc_log\n", "lc_exp, lc_log, my_top_v\n"),
        )

    # 5. Patch pre_r0_warm to B1-symdiff + w_pack
    body = rep_once(
        body,
        """                    bool pre_any_uc = false;
                    uint32_t my_pre_sum = 0u;
                    uint32_t n_pre_ch = 0u;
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
                        uint32_t wt = is_uc ? max(1u, (uint32_t)sg.w[t]) : 0u;
                        if (is_uc) {
                            sg.w[t] = (uint8_t)wt;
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
                    simdgroup_barrier(mem_flags::mem_threadgroup);
                    if (pre_any_uc) {
                        pre_sum_w = simd_sum(my_pre_sum);""",
        """                    bool pre_any_uc = false;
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
                                uint32_t wt = max(1u, W_GET(k));
                                W_SET(k, wt);
                                dwt = (((add_w >> lane) & 1u) != 0u) ? (int32_t)wt : -(int32_t)wt;
                                my_pre_dsum += dwt;
                            }
                            uint32_t off = simd_prefix_exclusive_sum(is_diff ? 1u : 0u);
                            uint32_t cnt = simd_sum(is_diff ? 1u : 0u);
                            if (is_diff) sg.u.ch_pack[n_pre_ch + off] = ((uint32_t)(uint16_t)(int16_t)dwt << 16) | t;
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
                            uint32_t wt = is_uc ? max(1u, W_GET(k)) : 0u;
                            if (is_uc) { W_SET(k, wt); my_pre_sum += wt; }
                            uint32_t off = simd_prefix_exclusive_sum(is_uc ? 1u : 0u);
                            uint32_t cnt = simd_sum(is_uc ? 1u : 0u);
                            if (is_uc) sg.u.ch_pack[n_pre_ch + off] = (wt << 16) | t;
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
                    if (pre_any_uc) {
                        if (n_pre_ch > 0u) {
                            sparse_add_coverers_soa<false, MAX_H, LOGC>(n_pre_ch, sg.u.ch_pack, coverers_soa, max_cov_deg, cov_uniform_deg, lane, sg.g, lc_L, half_p);
                            n_pre_ch = 0u;
                        }""",
    )

    # 6. Patch MW loop (F3_u16 + B1-symdiff + reg_topv + optional rprop/prop_stall)
    rprop_decl = (
        "                        uint32_t prev_up_lane = 0u;\n"
        "                        uint32_t prev_dn_lane = 0u;\n"
        if enable_rprop
        else ""
    )
    if rprop_decl:
        body = rep_once(
            body,
            "                        uint32_t stall_cnt = 0u;\n                        uint32_t start_wr = 0u;",
            "                        uint32_t stall_cnt = 0u;\n                        uint32_t start_wr = 0u;\n" + rprop_decl,
        )

    body = rep_once(
        body,
        """                                const uint32_t w0_val = use_s6_algo ? 96u : 32u;
                                if (reset_cold_next) {
                                    is_uniform_w = true;
                                    #pragma unroll
                                    for (uint32_t k = 0u; k < NW; k++) {
                                        uint32_t ukw = uc[k];
                                        if (ukw != 0u) {
                                            uint32_t t = lane + (k << 5);
                                            if (t < half_p && ((ukw >> lane) & 1u) != 0u) {
                                                sg.w[t] = (uint8_t)w0_val;
                                                my_sum_w += w0_val;
                                            }
                                        }
                                    }
                                    reset_cold_next = false;
                                } else if (!w_warm) {
                                    is_uniform_w = true;
                                    #pragma unroll
                                    for (uint32_t k = 0u; k < NW; k++) {
                                        uint32_t t = lane + (k << 5);
                                        if (t < half_p) {
                                            sg.w[t] = (uint8_t)w0_val;
                                            if (((uc[k] >> lane) & 1u) != 0u) {
                                                my_sum_w += w0_val;
                                            }
                                        }
                                    }
                                    w_warm = true;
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
                                        uint32_t wt = is_uc ? max(1u, (uint32_t)sg.w[t]) : 0u;
                                        if (is_uc) {
                                            sg.w[t] = (uint8_t)wt;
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
                                    did_warm_r0 = true;
                                }
                                sum_w = simd_sum(my_sum_w);""",
        """                                const uint32_t w0_val = 512u;
                                if (reset_cold_next || !w_warm) {
                                    is_uniform_w = true;
                                    g_valid = false;
                                    #pragma unroll
                                    for (uint32_t k = 0u; k < NW; k++) {
                                        uint32_t t = lane + (k << 5);
                                        if (t < half_p) {
                                            W_SET(k, w0_val);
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
                                            uint32_t wt = max(1u, W_GET(k));
                                            W_SET(k, wt);
                                            dwt = (((add_w >> lane) & 1u) != 0u) ? (int32_t)wt : -(int32_t)wt;
                                            my_dsum0 += dwt;
                                        }
                                        uint32_t off = simd_prefix_exclusive_sum(is_diff ? 1u : 0u);
                                        uint32_t cnt = simd_sum(is_diff ? 1u : 0u);
                                        if (is_diff) sg.u.ch_pack[n_ch + off] = ((uint32_t)(uint16_t)(int16_t)dwt << 16) | t;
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
                                        uint32_t wt = is_uc ? max(1u, W_GET(k)) : 0u;
                                        if (is_uc) { W_SET(k, wt); my_sum_w += wt; }
                                        uint32_t off = simd_prefix_exclusive_sum(is_uc ? 1u : 0u);
                                        uint32_t cnt = simd_sum(is_uc ? 1u : 0u);
                                        if (is_uc) sg.u.ch_pack[n_ch + off] = (wt << 16) | t;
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
                                }""",
    )

    body = rep_once(
        body,
        """                                if (lane < NW) {
                                    uint32_t ntop = min((uint32_t)F.rem, 12u);
                                    for (uint32_t r = 0u; r < ntop; r++) {
                                        uint32_t tv = (uint32_t)sg.top_v[r];
                                        if (tv > 0u) {
                                            uint32_t m = LOGC ? lc_word(lc_ld, tv, half_p, lane) : masks[tv * NW + lane];
                                            my_ge3 |= (my_multi & m);
                                            my_multi |= (my_once & m);
                                            my_once |= m;
                                        }
                                    }
                                }""",
        """                                {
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
                                }""",
    )

    rprop_step = (
        """                                        bool is_up = (((zw >> lane) & 1u) != 0u);
                                        uint32_t flip = ((is_up ? prev_dn_lane : prev_up_lane) >> tw) & 1u;
                                        uint32_t eff_sh = sh + flip;
                                        uint32_t bit_tw = 1u << tw;
                                        if (is_up) { prev_up_lane |= bit_tw; prev_dn_lane &= ~bit_tw; }
                                        else { prev_dn_lane |= bit_tw; prev_up_lane &= ~bit_tw; }"""
        if enable_rprop
        else """                                        bool is_up = (((zw >> lane) & 1u) != 0u);
                                        uint32_t eff_sh = sh;"""
    )

    body = rep_once(
        body,
        """                                uint32_t base_sh = use_s6_algo ? (2u + (wr >> 2)) : (1u + (wr >> 1));
                                uint32_t sh = (best_gap < 64u) ? min(base_sh + 1u, 4u) : min(base_sh, 4u);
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
                                        uint32_t old_wt = max(1u, (uint32_t)sg.w[t]);
                                        uint32_t new_wt = old_wt;
                                        if (((zw >> lane) & 1u) != 0u) {
                                            new_wt = min(old_wt + max(1u, old_wt >> sh), 255u);
                                        } else {
                                            uint32_t d1 = old_wt >> (sh + 1u);
                                            uint32_t dec = d1 + ((((g3 >> lane) & 1u) != 0u) ? d1 : 0u);
                                            new_wt = (old_wt > dec + 1u) ? (old_wt - dec) : 1u;
                                        }
                                        sg.w[t] = (uint8_t)new_wt;""",
        f"""                                uint32_t base_sh = 2u + (wr >> 2);
                                uint32_t sh = min(base_sh + ((best_gap < 64u) ? 1u : 0u) + ((best_gap < 20u) ? 1u : 0u), 6u);
                                uint32_t my_mw = 0u;
                                int32_t my_dsum = 0;
                                #pragma unroll
                                for (uint32_t tw = 0u; tw < NW; tw++) {{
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
                                    if (((ch_tw >> lane) & 1u) != 0u) {{
{rprop_step}
                                        uint32_t old_wt = max(1u, W_GET(tw));
                                        uint32_t new_wt = old_wt;
                                        if (is_up) {{
                                            new_wt = min(old_wt + max(1u, old_wt >> eff_sh), 16383u);
                                        }} else {{
                                            uint32_t d1 = old_wt >> (eff_sh + 1u);
                                            uint32_t dec = d1 + ((((g3 >> lane) & 1u) != 0u) ? d1 : 0u);
                                            new_wt = (old_wt > dec + 1u) ? (old_wt - dec) : 1u;
                                        }}
                                        W_SET(tw, new_wt);""",
    )

    body = rep_once(
        body,
        "                                if (g_mw > (use_s6_algo ? 240u : 192u)) {",
        "                                if (g_mw > 12288u) {",
    )
    body = rep_once(
        body,
        """                                            wt = max(1u, ((uint32_t)sg.w[t]) >> 1);
                                            sg.w[t] = (uint8_t)wt;""",
        """                                            wt = max(1u, W_GET(tw) >> 1);
                                            W_SET(tw, wt);""",
    )
    body = rep_once(
        body,
        """                                    sum_w = simd_sum(my_sum_w);
                                } else {
                                    sum_w = (uint32_t)((int32_t)sum_w + simd_sum(my_dsum));
                                }""",
        """                                    sum_w = simd_sum(my_sum_w);
                                    g_uc_lane = (lane < NW) ? uc[lane] : 0u;
                                    g_sum_w = sum_w;
                                    g_valid = true;
                                } else {
                                    sum_w = (uint32_t)((int32_t)sum_w + simd_sum(my_dsum));
                                    if (g_valid) g_sum_w = sum_w;
                                }""",
    )
    body = rep_once(
        body,
        "atomic_store_explicit(&sg.g[v], (int32_t)(use_s6_algo ? (cnt * 96u) : (cnt << 5)), memory_order_relaxed);",
        "atomic_store_explicit(&sg.g[v], (int32_t)(cnt * 512u), memory_order_relaxed);",
    )

    if enable_prop_stall:
        body = rep_once(
            body,
            "                            if (use_fast_stall) {\n                                if (any_del || gap + 4u < best_gap) {",
            "                            if (use_fast_stall) {\n"
            "                                uint32_t sthr = (best_gap < 24u) ? 1u : ((best_gap < 64u) ? 4u : 8u);\n"
            "                                if (any_del || gap + sthr <= best_gap) {",
        )

    body = rep_once(
        body,
        """                            if (any_del_total || (use_b3_defer_up && casc == 0u)) {
                                uint32_t g_pk2 = refresh_min_deg_only<NW, MAX_H, LOGC>(
                                    uc, cur_forb, coverer_bits_soa, half_p, lane, use_fast_rem3 ? 1u : 0u, lc_ld, lc_exp, sg.w, use_s6_algo
                                );""",
        """                            if (any_del_total || (use_b3_defer_up && casc == 0u)) {
                                uint32_t g_pk2 = LOGC
                                    ? refresh_min_deg_regw<NW, MAX_H, LOGC>(uc, alive_w, half_p, lane, use_fast_rem3 ? 1u : 0u, lc_ld, w_pack)
                                    : refresh_min_deg_only<NW, MAX_H, LOGC>(uc, cur_forb, coverer_bits_soa, half_p, lane, use_fast_rem3 ? 1u : 0u, lc_ld, lc_exp, sg.w, use_s6_algo);""",
    )

    # 7. no-cvu sibling sort by sg.g[v] DESC
    body = rep_once(
        body,
        """                                uint32_t cvu = 0u;
                                if (LOGC) {
                                    uint32_t o = v + half_p - 1u;
                                    #pragma unroll
                                    for (uint32_t w = 0u; w < NW; w++) {
                                        uint32_t uw = uc[w];
                                        if (uw != 0u) cvu += popcount(lc_win(lc_ld, o + (w << 5)) & uw);
                                    }
                                } else {
                                #pragma unroll
                                for (uint32_t w = 0u; w < NW; w++) {
                                    uint32_t uw = uc[w];
                                    if (uw != 0u) cvu += popcount(masks_soa[w * MAX_H + v] & uw);
                                }
                                }
                                uint32_t v_key = LOGC ? lc_raw_speed(lc_exp, v) : v;
                                sg.u.ch_packed[base_m + off] = (cvu << 15) | (v_key << 5) | (base_m + off);""",
        """                                uint32_t g_key = min(gv >> 4, 131071u);
                                uint32_t v_key = LOGC ? lc_raw_speed(lc_exp, v) : v;
                                sg.u.ch_packed[base_m + off] = (g_key << 15) | (v_key << 5) | (base_m + off);""",
    )

    # 8. D(prev)^D(cur) direct sibling LA (eliminates g_bak[NW])
    body = rep_once(
        body,
        """                        if (use_b1_delta && F.rem >= 3u && m >= 1u) {
                            const bool skip_root_la = use_s6_algo && (sp == 0);
                            int32_t g_bak[NW];
                            if (!skip_root_la) {
                                #pragma unroll
                                for (uint32_t k = 0u; k < NW; k++) {
                                    g_bak[k] = atomic_load_explicit(&sg.g[(k << 5) + lane], memory_order_relaxed);
                                }
                            }
                            uint32_t keep_mask = skip_root_la
                                ? (((m >= 32u) ? 0xFFFFFFFFu : ((1u << m) - 1u)) & ~1u)
                                : 0u;
                            bool sv0_captured = false;
                            for (int si = skip_root_la ? 0 : ((int)m - 1); si >= 0; si--) {
                                uint32_t vd = simd_shuffle(vd_lane, (ushort)si);
                                uint32_t sv = vd & 1023u;
                                uint32_t g_sv = (uint32_t)max(0, atomic_load_explicit(&sg.g[sv], memory_order_relaxed));
                                uint32_t c_sum_w = (sum_w > g_sv) ? (sum_w - g_sv) : 0u;
                                bool pruned_sv = false;
                                uint32_t c_tot = 0u;
                                uint32_t c_kth = 0u;
                                uint32_t c_g_next = 0u;
                                if (c_sum_w > 0u) {
                                    uint32_t n_dwm = 0u;
                                    #pragma unroll
                                    for (uint32_t tw = 0u; tw < NW; tw++) {
                                        uint32_t dm = uc[tw] & (LOGC ? lc_word(lc_ld, sv, half_p, tw) : masks[sv * NW + tw]);
                                        if (dm == 0u) continue;
                                        uint32_t t = lane + (tw << 5);
                                        bool is_d = (t < half_p) && (((dm >> lane) & 1u) != 0u);
                                        uint32_t off = simd_prefix_exclusive_sum(is_d ? 1u : 0u);
                                        uint32_t cnt = simd_sum(is_d ? 1u : 0u);
                                        if (is_d) {
                                            sg.u.ch_pack[n_dwm + off] = ((uint32_t)sg.w[t] << 16) | t;
                                        }
                                        n_dwm += cnt;
                                        if (n_dwm > CH_FLUSH_LIM) {
                                            flush_ch_pack_rare<true, MAX_H, LOGC>(n_dwm, sg.u.ch_pack, coverers_soa, max_cov_deg, cov_uniform_deg, lane, sg.g, lc_L, half_p);
                                        }
                                    }
                                    simdgroup_barrier(mem_flags::mem_threadgroup);
                                    if (n_dwm > 0u) {
                                        sparse_add_coverers_soa<true, MAX_H, LOGC>(n_dwm, sg.u.ch_pack, coverers_soa, max_cov_deg, cov_uniform_deg, lane, sg.g, lc_L, half_p);
                                    }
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
                                    if (si > 0) {
                                        #pragma unroll
                                        for (uint32_t k = 0u; k < NW; k++) {
                                            atomic_store_explicit(&sg.g[(k << 5) + lane], g_bak[k], memory_order_relaxed);
                                        }
                                        simdgroup_barrier(mem_flags::mem_threadgroup);
                                    }
                                }""",
        """                        if (use_b1_delta && F.rem >= 3u && m >= 1u) {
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
                                            int32_t ws = (((add_w >> lane) & 1u) != 0u) ? (int32_t)W_GET(tw) : -(int32_t)W_GET(tw);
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
                                    if (c_tot < c_sum_w) pruned_sv = true;
                                }""",
    )
    body = rep_once(
        body,
        "                            uint32_t out_m = popcount(keep_mask);",
        "                            if (g_valid) {\n"
        "                                g_uc_lane = (lane < NW) ? (uc[lane] & ~prev_sub_lane) : 0u;\n"
        "                                g_sum_w = last_c_sum;\n"
        "                            }\n"
        "                            uint32_t out_m = popcount(keep_mask);",
    )

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(head + body)
    print(f"Wrote {out_path} (rprop={enable_rprop}, prop_stall={enable_prop_stall})")


def generate_wgain_rs(src_path: Path, out_path: Path) -> None:
    """Apply matching step_mode==7 CPU-steal upgrade into an out-of-tree wgain.rs."""
    wg = src_path.read_text()
    wg = rep_once(
        wg,
        "    let w0_cold: u16 = if u8_mode {\n"
        "        24u16.min(w_rescale_thresh)\n"
        "    } else if tight255_mode {\n"
        "        48u16.min(w_rescale_thresh)\n"
        "    } else {\n"
        "        64u16.min(w_rescale_thresh)\n"
        "    };\n"
        "    let max_sh",
        "    static C1_WGAIN_ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();\n"
        '    let c1_wgain = *C1_WGAIN_ON.get_or_init(|| std::env::var("LR_C1_WGAIN").map(|v| v != "0").unwrap_or(true));\n'
        "    let w0_cold: u16 = if u8_mode {\n"
        "        24u16.min(w_rescale_thresh)\n"
        "    } else if tight255_mode {\n"
        "        48u16.min(w_rescale_thresh)\n"
        "    } else if c1_wgain {\n"
        "        256u16.min(w_rescale_thresh)\n"
        "    } else {\n"
        "        64u16.min(w_rescale_thresh)\n"
        "    };\n"
        "    let max_sh",
    )
    wg = rep_once(
        wg,
        "            } else if step_mode >= 1 && best_gap < 64 {\n"
        "                (base_sh + 1).min(max_sh)\n"
        "            } else {\n"
        "                base_sh.min(max_sh)\n"
        "            };",
        "            } else if step_mode == 7 && c1_wgain && !u8_mode {\n"
        "                let bonus = (if best_gap < 64 { 1u32 } else { 0u32 }) + (if best_gap < 20 { 1u32 } else { 0u32 });\n"
        "                (base_sh + bonus).min(6u32)\n"
        "            } else if step_mode >= 1 && best_gap < 64 {\n"
        "                (base_sh + 1).min(max_sh)\n"
        "            } else {\n"
        "                base_sh.min(max_sh)\n"
        "            };",
    )
    wg = rep_once(
        wg,
        "        if fast_exit >= 1 {\n"
        "            if round_del > 0 || cur_gap + 4 < best_gap {\n"
        "                best_gap = cur_gap;\n"
        "                stall_cnt = 0;\n"
        "            } else {\n"
        "                stall_cnt += 1;\n"
        "                if stall_cnt >= 3 {\n"
        "                    break;\n"
        "                }\n"
        "            }\n"
        "        }",
        "        if fast_exit >= 1 {\n"
        "            let sthr = if step_mode == 7 && c1_wgain {\n"
        "                if best_gap < 24 { 1u64 } else if best_gap < 64 { 4u64 } else { 8u64 }\n"
        "            } else { 5u64 };\n"
        "            if round_del > 0 || cur_gap + sthr <= best_gap {\n"
        "                best_gap = cur_gap;\n"
        "                stall_cnt = 0;\n"
        "            } else {\n"
        "                if c1_wgain && cur_gap < best_gap { best_gap = cur_gap; }\n"
        "                stall_cnt += 1;\n"
        "                if stall_cnt >= 3 {\n"
        "                    break;\n"
        "                }\n"
        "            }\n"
        "        }",
    )
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(wg)
    print(f"Wrote {out_path}")


def run_one(
    bin_path: str,
    n: int,
    p: int,
    steps: str,
    extra_env: Dict[str, str],
    threads: int = 6,
) -> Dict[str, Any]:
    env = {k: v for k, v in os.environ.items() if not k.startswith("LR_")}
    env.update(BASE_ENV)
    env.update(extra_env)
    t0 = time.perf_counter()
    proc = subprocess.run(
        [
            bin_path,
            "solve",
            str(n),
            str(p),
            steps,
            "--threads",
            str(threads),
            "--max-survivors",
            "1000",
            "--gpu-pct",
            "95",
        ],
        env=env,
        capture_output=True,
        text=True,
        check=True,
    )
    wall = time.perf_counter() - t0
    txt = proc.stdout + "\n" + proc.stderr
    m_dev = RE_DEV.search(txt)
    if not m_dev or not m_dev.group(1):
        raise RuntimeError(f"GPU init failed (CPU fallback) for {bin_path} on n={n} p={p}")
    gn = int(RE_GPU.search(txt).group(1))
    cn = int(RE_CN.search(txt).group(1))
    sol = float(RE_SOL.search(txt).group(1))
    m_gt = RE_GPUTOT.search(txt)
    gm = float(m_gt.group(1)) if m_gt else 0.0
    m_par = RE_PAR.search(txt)
    return {
        "wall_s": wall,
        "sol_ms": sol,
        "gpu_ms": gm,
        "gpu_nodes": gn,
        "cpu_nodes": cn,
        "parity": m_par.group(0) if m_par else "",
    }


def run_parity(cand_bin: str, ref_bin: str, threads: int, stress_reps: int) -> None:
    cmd = [
        sys.executable,
        "scripts/bench_solver_1_5x.py",
        "--mode",
        "local",
        "--bin",
        cand_bin,
        "--ref-bin",
        ref_bin,
        "--threads",
        str(threads),
        "--parity",
        "--debug-gpu",
    ]
    subprocess.run(cmd, check=True)
    for steal in ("0", "1"):
        for rep in range(stress_reps):
            r = run_one(
                cand_bin,
                12,
                179,
                "2,2,2,2",
                {"LR_GPU_CPU_STEAL": steal, "LR_C1_WGAIN": "1"},
                threads=threads,
            )
            exp = "l1_covers=108906 l1_hash=160857f301083cafe9ce3a4a696282b7"
            if r["parity"] != exp:
                raise SystemExit(f"Stress parity mismatch steal={steal} rep={rep}: {r['parity']}")
    print(f"Stress parity PASS: {2 * stress_reps}/{2 * stress_reps} par_k13_p179 bit-exact!")


def run_ab(
    base_bin: str,
    cand_bin: str,
    threads: int,
    reps: int,
    steal: str,
    out_json: str,
) -> None:
    for b in (base_bin, cand_bin):
        for n, p, steps, extra in WARM_SHARDS:
            e = dict(extra)
            e["LR_GPU_CPU_STEAL"] = "0"
            run_one(b, n, p, steps, e, threads=2)

    data: Dict[str, Dict[str, List[Dict[str, Any]]]] = {
        "BASE": {c[0]: [] for c in PRIMES_8},
        "CAND": {c[0]: [] for c in PRIMES_8},
    }
    for rep in range(reps):
        for cname, n, p, steps, extra in PRIMES_8:
            order = [("BASE", base_bin), ("CAND", cand_bin)]
            if rep % 2 == 1:
                order = list(reversed(order))
            for label, b in order:
                e = dict(extra)
                e["LR_GPU_CPU_STEAL"] = steal
                r = run_one(b, n, p, steps, e, threads=threads)
                data[label][cname].append(r)

    print(f"\n=== Interleaved {reps}-Rep 8-Prime A/B (steal={steal}, threads={threads}) ===")
    b_ms, c_ms, b_gm, c_gm, nd_r = [], [], [], [], []
    for cname, *_ in PRIMES_8:
        bs = min(x["sol_ms"] for x in data["BASE"][cname]) / 1000.0
        cs = min(x["sol_ms"] for x in data["CAND"][cname]) / 1000.0
        bg = min(x["gpu_ms"] for x in data["BASE"][cname]) / 1000.0
        cg = min(x["gpu_ms"] for x in data["CAND"][cname]) / 1000.0
        bn = data["BASE"][cname][0]["gpu_nodes"]
        cn = data["CAND"][cname][0]["gpu_nodes"]
        b_ms.append(bs)
        c_ms.append(cs)
        b_gm.append(bg)
        c_gm.append(cg)
        nd_r.append(cn / max(bn, 1))
        print(
            f"  {cname:9s} | sol: {bs:5.2f}s -> {cs:5.2f}s ({bs/cs:.3f}x) | "
            f"gpu: {bg:5.2f}s -> {cg:5.2f}s ({bg/cg:.3f}x) | nodes: {bn/1e6:5.1f}M -> {cn/1e6:5.1f}M ({cn/bn:.3f}x)"
        )
    gm_sol = math.exp(sum(math.log(b / c) for b, c in zip(b_ms, c_ms)) / len(b_ms))
    gm_gpu = math.exp(sum(math.log(b / c) for b, c in zip(b_gm, c_gm)) / len(b_gm))
    gm_nd = math.exp(sum(math.log(r) for r in nd_r) / len(nd_r))
    print(
        f"  TOTAL     | sol: {sum(b_ms):5.2f}s -> {sum(c_ms):5.2f}s ({sum(b_ms)/sum(c_ms):.3f}x sum, {gm_sol:.3f}x gm) | "
        f"gpu: {sum(b_gm):5.2f}s -> {sum(c_gm):5.2f}s ({sum(b_gm)/sum(c_gm):.3f}x sum, {gm_gpu:.3f}x gm) | nd_gm={gm_nd:.3f}x"
    )
    if out_json:
        Path(out_json).write_text(json.dumps(data, indent=2))


def main() -> None:
    ap = argparse.ArgumentParser(description="Campaign C algorithmic deep-pruning probe harness")
    ap.add_argument("--mode", choices=["gen-metal", "gen-wgain", "parity", "ab"], required=True)
    ap.add_argument("--src", default="tools/solver/metal/cover_dfs.metal")
    ap.add_argument("--out", default="")
    ap.add_argument("--rprop", action="store_true")
    ap.add_argument("--prop-stall", action="store_true")
    ap.add_argument("--bin", default="/tmp/c1_champ/target/release/lr-solver")
    ap.add_argument("--ref-bin", default="/tmp/c1_base/target/release/lr-solver")
    ap.add_argument("--threads", type=int, default=6)
    ap.add_argument("--reps", type=int, default=2)
    ap.add_argument("--steal", choices=["0", "1"], default="0")
    ap.add_argument("--stress-reps", type=int, default=5)
    args = ap.parse_args()

    if args.mode == "gen-metal":
        out = Path(args.out or "/tmp/c1_algo_out/cover_dfs.metal")
        generate_metal_shader(Path(args.src), out, enable_rprop=args.rprop, enable_prop_stall=args.prop_stall)
    elif args.mode == "gen-wgain":
        src = Path("tools/solver/src/wgain.rs" if args.src.endswith(".metal") else args.src)
        out = Path(args.out or "/tmp/c1_algo_out/wgain.rs")
        generate_wgain_rs(src, out)
    elif args.mode == "parity":
        run_parity(args.bin, args.ref_bin, args.threads, args.stress_reps)
    elif args.mode == "ab":
        run_ab(args.ref_bin, args.bin, args.threads, args.reps, args.steal, args.out)


if __name__ == "__main__":
    main()
