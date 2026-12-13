// CUDA port of tools/solver/metal/cover_dfs.metal
// Warp-cooperative (32-lane) level-1 cover DFS (p <= 1280, up to 20 x uint32_t bitsets).
// Includes both the general `cover_dfs_simd_nw*` kernel and the sparse fast `cover_dfs_fast_nw*` kernel.

#pragma once

#include <stdint.h>
#include <cuda_runtime.h>

static constexpr uint32_t MAX_STACK = 10u;
#ifndef LR_CUDA_FASTLOG_MAX_STACK
#define LR_CUDA_FASTLOG_MAX_STACK 9u
#endif
#ifndef LR_CUDA_FASTLOG_MAX_STACK_NW16
#define LR_CUDA_FASTLOG_MAX_STACK_NW16 5u
#endif
static constexpr uint32_t FASTLOG_MAX_STACK = LR_CUDA_FASTLOG_MAX_STACK;
#ifndef LR_CUDA_FASTLOG_MAX_SIB
#define LR_CUDA_FASTLOG_MAX_SIB 16u
#endif
static constexpr uint32_t FASTLOG_MAX_SIB = LR_CUDA_FASTLOG_MAX_SIB;
static constexpr uint32_t FULL_MASK = 0xFFFFFFFFu;

// Campaign C Wave C2: stacked microarchitecture + algorithmic dual-pruning switches (default ON).
#ifndef LR_C2_W_REG
#define LR_C2_W_REG 1
#endif
#ifndef LR_C2_W16
#define LR_C2_W16 0
#endif
#ifndef LR_C2_F3_GAP_STEP
#define LR_C2_F3_GAP_STEP 1
#endif
#ifndef LR_C2_REG_TOPV
#define LR_C2_REG_TOPV 1
#endif
#ifndef LR_C2_NO_CVU
#define LR_C2_NO_CVU 1
#endif
#ifndef LR_C2_LC_MIN
#define LR_C2_LC_MIN 1
#endif
#ifndef LR_C2_LANEMASK
#define LR_C2_LANEMASK 1
#endif
#ifndef LR_C2_HALFWARP_POS
#define LR_C2_HALFWARP_POS 1
#endif
#ifndef LR_C2_B1_SYMDIFF
#define LR_C2_B1_SYMDIFF 1
#endif
#ifndef LR_C2_TOP3_EXTRACT
#define LR_C2_TOP3_EXTRACT 1
#endif
#ifndef LR_C2_BRANCHLESS_RMD
#define LR_C2_BRANCHLESS_RMD 1
#endif
#ifndef LR_C2_SMEM_PACK
#define LR_C2_SMEM_PACK 1
#endif
#ifndef LR_C2_RPROP
#define LR_C2_RPROP 0
#endif
#ifndef LR_C2_PROP_STALL
#define LR_C2_PROP_STALL 0
#endif
// Campaign C Wave C3: nearest-int u8 weight decay (+1.88% pure GPU, -3.26M nodes, 0 extra regs/spills).
#ifndef LR_C3_U8_ROUND
#define LR_C3_U8_ROUND 1
#endif
// Campaign F Wave F2: offload casc/pruned_in_up to SMEM only on pre-Blackwell (< sm_120)
// to eliminate sm_86 register spills without extra __syncwarp overhead on sm_120.
#ifndef LR_F2_SMEM_CASC_PRUNED
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ < 1200)
#define LR_F2_SMEM_CASC_PRUNED 1
#else
#define LR_F2_SMEM_CASC_PRUNED 0
#endif
#endif
#ifndef LR_CUDA_FASTLOG_MAX_STACK_NW12
#define LR_CUDA_FASTLOG_MAX_STACK_NW12 (LR_C2_SMEM_PACK ? 8u : LR_CUDA_FASTLOG_MAX_STACK)
#endif
#ifndef LR_CUDA_FASTLOG_MAX_STACK_NW14
#define LR_CUDA_FASTLOG_MAX_STACK_NW14 (LR_C2_SMEM_PACK ? 6u : LR_CUDA_FASTLOG_MAX_STACK)
#endif

// Wave S6/C2: algorithmic dual-convergence tuning (default ON; disabled by gpu_flags bit 1<<27 = 134217728).
#ifndef LR_CUDA_S6_SP1_CAP
#define LR_CUDA_S6_SP1_CAP 10u
#endif

// Wave S6: upload warp-uniform lc_L[0..max_cov_deg) into per-TU __constant__ memory (LDCU / LDC broadcast).
#ifndef LR_CUDA_CONST_LC_L
#define LR_CUDA_CONST_LC_L 1
#endif
static constexpr uint32_t LR_CUDA_CONST_LC_L_CAP = 640u;

#ifndef LR_CUDA_SIB_IN_SMEM
#define LR_CUDA_SIB_IN_SMEM 1
#endif

// 0 (default) = native int32_t g[MAX_H] with 4x-unrolled fire-and-forget ATOMS.ADD (0-way bank/word collision).
// 1 = compact uint16_t g[MAX_H] (Wave S3 16-lane sub-warp SMEM budget <= 3,100 B).
#ifndef LR_CUDA_FASTLOG_G16
#define LR_CUDA_FASTLOG_G16 0
#endif
#if LR_CUDA_FASTLOG_G16
using FastLogG = uint16_t;
#else
using FastLogG = int32_t;
#endif

// When LR_CUDA_FASTLOG_G16=1:
// 0 = 32-bit packed atomicAdd on uint16_t g[MAX_H] (guarded by alive_w);
// 1 = atomic-free uint16_t g[v] += dwt + __syncwarp() per pos (bijection property).
#ifndef LR_CUDA_FASTLOG_G16_NOATOMIC
#define LR_CUDA_FASTLOG_G16_NOATOMIC 1
#endif

// Allow compile-time A/B testing of __noinline__ vs __forceinline__ on shared fastlog helpers.
#ifndef LR_CUDA_FASTLOG_NOINLINE_HELPERS
#define LR_CUDA_FASTLOG_NOINLINE_HELPERS 0
#endif

#ifndef LR_CUDA_FAST_MIN_BLOCKS_SMALL
#define LR_CUDA_FAST_MIN_BLOCKS_SMALL 5
#endif

#ifndef LR_CUDA_FAST_MIN_BLOCKS_NW10_12
#define LR_CUDA_FAST_MIN_BLOCKS_NW10_12 5
#endif

#ifndef LR_CUDA_FAST_MIN_BLOCKS_MED
#define LR_CUDA_FAST_MIN_BLOCKS_MED 4
#endif

#ifndef LR_CUDA_FAST_MIN_BLOCKS_LARGE
#define LR_CUDA_FAST_MIN_BLOCKS_LARGE 3
#endif

// Architecture-split launch bounds for cover_dfs_fastlog_nw*:
// sm_120 (Blackwell): 28w/SM (72r, 0 B spills): nw12 4w x 7, nw14 14w x 2 (non-4w SMEM metadata savings), nw16 4w x 7.
// sm_86 (Ampere): 24w/SM (80r, UNROLL_SM86=2): nw4..16 4w x 6.
#if LR_CUDA_FASTLOG_G16 || (LR_CUDA_FASTLOG_MAX_STACK_NW16 <= 5u)
#define LR_CUDA_FASTLOG_NW16_4W 1
#else
#define LR_CUDA_FASTLOG_NW16_4W 0
#endif
#ifndef LR_CUDA_FASTLOG_TPB_NW12
#if defined(__CUDA_ARCH__) && __CUDA_ARCH__ >= 1200
#define LR_CUDA_FASTLOG_TPB_NW12 256
#else
#define LR_CUDA_FASTLOG_TPB_NW12 128
#endif
#endif
#ifndef LR_CUDA_FASTLOG_TPB_NW16
#if defined(__CUDA_ARCH__) && __CUDA_ARCH__ >= 1200
#define LR_CUDA_FASTLOG_TPB_NW16 480
#elif LR_CUDA_FASTLOG_NW16_4W
#define LR_CUDA_FASTLOG_TPB_NW16 128
#else
#define LR_CUDA_FASTLOG_TPB_NW16 64
#endif
#endif
#if defined(__CUDA_ARCH__) && __CUDA_ARCH__ >= 1200
#define LR_FASTLOG_UNROLL_K _Pragma("unroll")
#ifndef LR_CUDA_FASTLOG_TPB_NW14
#define LR_CUDA_FASTLOG_TPB_NW14 512
#endif
#ifndef LR_CUDA_FASTLOG_MIN_BLOCKS_SMALL
#define LR_CUDA_FASTLOG_MIN_BLOCKS_SMALL 7
#endif
#ifndef LR_CUDA_FASTLOG_MIN_BLOCKS_NW10_12
#if LR_CUDA_FASTLOG_TPB_NW12 >= 256
#define LR_CUDA_FASTLOG_MIN_BLOCKS_NW10_12 4
#else
#define LR_CUDA_FASTLOG_MIN_BLOCKS_NW10_12 7
#endif
#endif
#ifndef LR_CUDA_FASTLOG_MIN_BLOCKS_NW14
#define LR_CUDA_FASTLOG_MIN_BLOCKS_NW14 2
#endif
#ifndef LR_CUDA_FASTLOG_MIN_BLOCKS_NW16
#if LR_CUDA_FASTLOG_TPB_NW16 >= 480
#define LR_CUDA_FASTLOG_MIN_BLOCKS_NW16 2
#elif LR_CUDA_FASTLOG_NW16_4W
#define LR_CUDA_FASTLOG_MIN_BLOCKS_NW16 7
#else
#define LR_CUDA_FASTLOG_MIN_BLOCKS_NW16 11
#endif
#endif
#ifndef LR_CUDA_FASTLOG_MIN_BLOCKS_LARGE
#define LR_CUDA_FASTLOG_MIN_BLOCKS_LARGE 4
#endif
#else
#ifndef LR_CUDA_FASTLOG_TPB_NW14
#define LR_CUDA_FASTLOG_TPB_NW14 448
#endif
#ifndef LR_CUDA_FASTLOG_UNROLL_SM86
#define LR_CUDA_FASTLOG_UNROLL_SM86 2
#endif
#if LR_CUDA_FASTLOG_UNROLL_SM86 == 4
#define LR_FASTLOG_UNROLL_K _Pragma("unroll 4")
#elif LR_CUDA_FASTLOG_UNROLL_SM86 == 2
#define LR_FASTLOG_UNROLL_K _Pragma("unroll 2")
#elif LR_CUDA_FASTLOG_UNROLL_SM86 == 0
#define LR_FASTLOG_UNROLL_K _Pragma("unroll")
#else
#define LR_FASTLOG_UNROLL_K _Pragma("unroll 1")
#endif
#ifndef LR_CUDA_FASTLOG_MIN_BLOCKS_SMALL
#define LR_CUDA_FASTLOG_MIN_BLOCKS_SMALL 6
#endif
#ifndef LR_CUDA_FASTLOG_MIN_BLOCKS_NW10_12
#define LR_CUDA_FASTLOG_MIN_BLOCKS_NW10_12 7
#endif
#ifndef LR_CUDA_FASTLOG_MIN_BLOCKS_NW14
#define LR_CUDA_FASTLOG_MIN_BLOCKS_NW14 2
#endif
#ifndef LR_CUDA_FASTLOG_MIN_BLOCKS_NW16
#if LR_CUDA_FASTLOG_NW16_4W
#define LR_CUDA_FASTLOG_MIN_BLOCKS_NW16 7
#else
#define LR_CUDA_FASTLOG_MIN_BLOCKS_NW16 10
#endif
#endif
#ifndef LR_CUDA_FASTLOG_MIN_BLOCKS_LARGE
#define LR_CUDA_FASTLOG_MIN_BLOCKS_LARGE 4
#endif
#endif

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

struct alignas(4) GpuLeaf {
    uint16_t acc[24];
};

struct GpuSgStats {
    uint64_t nodes;
    uint64_t prunes;
};

static_assert(sizeof(GpuParams) == 88u, "GpuParams size mismatch");
static_assert(sizeof(GpuLeaf) == 48u, "GpuLeaf size mismatch");
static_assert(sizeof(GpuSgStats) == 16u, "GpuSgStats size mismatch");
static_assert(sizeof(PackedWorkItem<4>) == 8u * 4u + 64u, "PackedWorkItem<4> size mismatch");
static_assert(sizeof(PackedWorkItem<5>) == 8u * 5u + 64u, "PackedWorkItem<5> size mismatch");
static_assert(sizeof(PackedWorkItem<7>) == 8u * 7u + 64u, "PackedWorkItem<7> size mismatch");
static_assert(sizeof(PackedWorkItem<8>) == 8u * 8u + 64u, "PackedWorkItem<8> size mismatch");
static_assert(sizeof(PackedWorkItem<10>) == 8u * 10u + 64u, "PackedWorkItem<10> size mismatch");
static_assert(sizeof(PackedWorkItem<12>) == 8u * 12u + 64u, "PackedWorkItem<12> size mismatch");
static_assert(sizeof(PackedWorkItem<14>) == 8u * 14u + 64u, "PackedWorkItem<14> size mismatch");
static_assert(sizeof(PackedWorkItem<16>) == 8u * 16u + 64u, "PackedWorkItem<16> size mismatch");
static_assert(sizeof(PackedWorkItem<20>) == 8u * 20u + 64u, "PackedWorkItem<20> size mismatch");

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
struct alignas(8) SgScratch {
    StackFrame<NW> stack[MAX_STACK];
    alignas(4) uint16_t acc[24];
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

struct FastFrameMeta {
    uint32_t sib_slack;
    uint16_t branch_t; // 0xFFFF = fresh, 0xFFFE = uncov==0
    uint16_t cand_pos;
    uint8_t rem;
    uint8_t depth;
    uint8_t sib_len;
    uint8_t _pad;
};

// Compact 8-byte stack frame metadata for FastLogSgScratch (saves 40 B vs 12-byte FastFrameMeta,
// bringing nw14 to 3,576 B/warp -> 14,304 B/4-warp block <= 14 KB -> 7 blocks/SM = 28 warps/SM on sm_120).
struct FastLogFrameMeta {
    // w0: bits 0..23 = sib_slack (<= 16,777,215), bits 24..27 = sib_shift (0..15), bits 28..31 = rem (0..15)
    uint32_t w0;
    // w1: bits 0..10 = branch_t_enc (0..1023, 1024=0xFFFE, 1025=0xFFFF),
    //     bits 11..20 = cand_pos (0..1023), bits 21..25 = depth (0..31), bits 26..31 = sib_len (0..63)
    uint32_t w1;

    __device__ __forceinline__ uint32_t get_sib_slack() const { return w0 & 0x00FFFFFFu; }
    __device__ __forceinline__ uint32_t get_sib_shift() const { return (w0 >> 24) & 0xFu; }
    __device__ __forceinline__ uint32_t get_rem() const { return w0 >> 28; }
    __device__ __forceinline__ uint32_t get_branch_t() const {
        uint32_t e = w1 & 0x7FFu;
        return (e == 1025u) ? 0xFFFFu : ((e == 1024u) ? 0xFFFEu : e);
    }
    __device__ __forceinline__ uint32_t get_cand_pos() const { return (w1 >> 11) & 0x3FFu; }
    __device__ __forceinline__ uint32_t get_depth() const { return (w1 >> 21) & 0x1Fu; }
    __device__ __forceinline__ uint32_t get_sib_len() const { return w1 >> 26; }

    __device__ __forceinline__ void set_w0(uint32_t slack, uint32_t shift, uint32_t rem) {
        w0 = (slack & 0x00FFFFFFu) | ((shift & 0xFu) << 24) | ((rem & 0xFu) << 28);
    }
    __device__ __forceinline__ void set_w1(uint32_t bt, uint32_t cp, uint32_t dep, uint32_t slen) {
        uint32_t e = (bt == 0xFFFFu) ? 1025u : ((bt == 0xFFFEu) ? 1024u : (bt & 0x3FFu));
        w1 = e | ((cp & 0x3FFu) << 11) | ((dep & 0x1Fu) << 21) | ((slen & 0x3Fu) << 26);
    }
    __device__ __forceinline__ void set_rem_depth(uint32_t rem, uint32_t dep) {
        w0 = (w0 & 0x0FFFFFFFu) | ((rem & 0xFu) << 28);
        w1 = (w1 & ~(0x1Fu << 21)) | ((dep & 0x1Fu) << 21);
    }
    __device__ __forceinline__ void set_slack_shift(uint32_t slack, uint32_t shift) {
        w0 = (w0 & 0xF0000000u) | (slack & 0x00FFFFFFu) | ((shift & 0xFu) << 24);
    }
    __device__ __forceinline__ void set_slack_cp(uint32_t slack, uint32_t cp) {
        w0 = (w0 & 0xFF000000u) | (slack & 0x00FFFFFFu);
        w1 = (w1 & ~(0x3FFu << 11)) | ((cp & 0x3FFu) << 11);
    }
};

template<uint32_t NW, uint32_t MAX_H>
struct alignas(8) FastSgScratch {
    FastFrameMeta meta[MAX_STACK];
    uint32_t cur_cov[NW];
    uint32_t cur_forb[NW];
    uint32_t uc[NW];
    uint32_t alive_w[NW];
    uint32_t sigma_less[NW];
    uint32_t tau_less[NW];
    alignas(4) uint16_t acc[24];
    uint16_t top_v[12];
    uint16_t rho;
    uint16_t aux_cnt;
    uint16_t sigma;
    uint16_t t1;
    uint16_t tau;
    uint16_t t2;
    int32_t g[MAX_H];
    static constexpr uint32_t CH_CAP = (MAX_H <= 256u) ? 128u : ((MAX_H <= 320u) ? 80u : ((MAX_H <= 512u) ? 96u : 88u));
    union {
        uint32_t ch_pack[CH_CAP];
        uint32_t ch_packed[64];
    } u;
    uint32_t stk_cov[MAX_STACK - 1][NW];
    uint32_t stk_forb[MAX_STACK - 1][NW];
#if LR_CUDA_SIB_IN_SMEM
    uint32_t stk_sib_vd[MAX_STACK - 1][32];
#endif
    uint8_t w[MAX_H];
};

// Lean SMEM scratch dedicated to `cover_dfs_fastlog_nw*` (LogCDFS):
// - Drops dead `sigma_less[NW]` and `tau_less[NW]` (O4/O5 use legacy `cover_dfs_fast`).
// - Packs `FastLogFrameMeta` into 8 B (down from 12 B) and `stk_sib_vd` into quantized `uint16_t[FASTLOG_MAX_SIB]`.
// - Keeps native `int32_t g[MAX_H]` by default (`LR_CUDA_FASTLOG_G16=0`) for 4x-unrolled fire-and-forget ATOMS.ADD
//   with 0-way bank/word collisions; `-DLR_CUDA_FASTLOG_G16=1` shrinks g to `uint16_t` for Wave S3 <=3.1KB budgets.
// - Compacts `ch_pack` to 64 words (256 B) with pre-write full-warp flushing (0 sibling flushes for |L|<=64).
// Sizes at G16=0, MAX_STACK=9 (nw16=5), MAX_SIB=16: nw12=3,552 B, nw14=3,968 B, nw16=3,840 B (all 6 blks x 4w = 24w/SM on sm_120).
template<uint32_t NW, uint32_t MAX_H>
struct alignas(8) FastLogSgScratch {
    static constexpr uint32_t MAX_STK = (NW == 16u)
        ? LR_CUDA_FASTLOG_MAX_STACK_NW16
        : ((NW == 14u) ? LR_CUDA_FASTLOG_MAX_STACK_NW14
                       : ((NW == 12u) ? LR_CUDA_FASTLOG_MAX_STACK_NW12 : LR_CUDA_FASTLOG_MAX_STACK));
    FastLogFrameMeta meta[MAX_STK];
    uint32_t cur_cov[NW];
    uint32_t cur_forb[NW];
    uint32_t uc[NW];
    uint32_t alive_w[NW];
    alignas(4) uint16_t acc[24];
#if !LR_C2_REG_TOPV
    uint16_t top_v[12];
#endif
    uint16_t rho;
    uint16_t outer_alive_na;
    uint16_t sigma;
    uint16_t t1;
    uint16_t tau;
    uint16_t t2;
    uint32_t local_nodes;
    uint32_t local_prunes;
    uint16_t outer_iters;
    int8_t outer_sp;
    uint8_t outer_flags; // bit0=w_warm, bit1=inh_ready, bit2=inh_o3_dirty, bit3=fresh, bit4=pre_r0_ok, bit5=pre_r0_del, bit6=forced_in_up, bit7=pruned_in_up(sm<120)
    uint32_t outer_g_sum_w;
    uint32_t outer_casc;
    alignas(4) FastLogG g[MAX_H];
    static constexpr uint32_t CH_CAP = 64u;
    union {
        uint32_t ch_pack[CH_CAP];
        struct {
            uint32_t sort_k[32];
            uint16_t sib_v[32];
        } sib;
        struct {
            uint32_t sum_w;
            uint32_t tot_g;
            uint32_t kth_g;
            uint32_t g_next;
        } inh;
    } u;
    uint32_t stk_cov[MAX_STK - 1][NW];
    uint32_t stk_forb[MAX_STK - 1][NW];
    // Campaign F SP0_SIB32: sp=0 gets 32 siblings, sp=1 gets 16, sp>=2 gets 8 (-48 B SMEM on nw12/14).
    static constexpr uint32_t SIB_POOL_CAP = 48u + ((MAX_STK > 3u) ? ((MAX_STK - 3u) * 8u) : 0u);
    uint16_t stk_sib_pool[SIB_POOL_CAP];
#if !LR_C2_W_REG
    uint8_t w[MAX_H];
#endif
};

// Lane-private register-resident dual weights (eliminates 100% of sg.w SMEM traffic):
// - LR_C2_W16=1 (F3_u16): packed uint16_t (2 per u32, w0=512, max=16383, halve>12288)
// - LR_C2_W16=0 (u8): packed uint8_t (4 per u32, w0=96, max=255, halve>240)
// Scalar fields r0..r9 (never array-indexed) guarantee 100% register allocation in nvcc.
template<uint32_t NW>
struct FastLogWReg {
#if LR_C2_W16
    static constexpr uint32_t NREG = (NW + 1u) / 2u;
    uint32_t r0, r1, r2, r3, r4, r5, r6, r7, r8, r9;

    __device__ __forceinline__ uint32_t get_word(uint32_t wi) const {
        if constexpr (NREG <= 1u) return r0;
        else if constexpr (NREG == 2u) return (wi == 0u) ? r0 : r1;
        else if constexpr (NREG == 3u) return (wi == 0u) ? r0 : ((wi == 1u) ? r1 : r2);
        else if constexpr (NREG == 4u) return (wi < 2u) ? ((wi == 0u) ? r0 : r1) : ((wi == 2u) ? r2 : r3);
        else if constexpr (NREG == 5u) return (wi < 2u) ? ((wi == 0u) ? r0 : r1) : ((wi < 4u) ? ((wi == 2u) ? r2 : r3) : r4);
        else if constexpr (NREG == 6u) return (wi < 3u) ? ((wi == 0u) ? r0 : ((wi == 1u) ? r1 : r2))
                                                        : ((wi == 3u) ? r3 : ((wi == 4u) ? r4 : r5));
        else if constexpr (NREG == 7u) return (wi < 4u) ? ((wi < 2u) ? ((wi == 0u) ? r0 : r1) : ((wi == 2u) ? r2 : r3))
                                                        : ((wi == 4u) ? r4 : ((wi == 5u) ? r5 : r6));
        else if constexpr (NREG == 8u) return (wi < 4u) ? ((wi < 2u) ? ((wi == 0u) ? r0 : r1) : ((wi == 2u) ? r2 : r3))
                                                        : ((wi < 6u) ? ((wi == 4u) ? r4 : r5) : ((wi == 6u) ? r6 : r7));
        else return (wi < 5u)
            ? ((wi < 2u) ? ((wi == 0u) ? r0 : r1) : ((wi < 4u) ? ((wi == 2u) ? r2 : r3) : r4))
            : ((wi < 7u) ? ((wi == 5u) ? r5 : r6) : ((wi < 9u) ? ((wi == 7u) ? r7 : r8) : r9));
    }
    __device__ __forceinline__ void set_word(uint32_t wi, uint32_t val) {
        if (wi == 0u) r0 = val;
        if constexpr (NREG >= 2u) { if (wi == 1u) r1 = val; }
        if constexpr (NREG >= 3u) { if (wi == 2u) r2 = val; }
        if constexpr (NREG >= 4u) { if (wi == 3u) r3 = val; }
        if constexpr (NREG >= 5u) { if (wi == 4u) r4 = val; }
        if constexpr (NREG >= 6u) { if (wi == 5u) r5 = val; }
        if constexpr (NREG >= 7u) { if (wi == 6u) r6 = val; }
        if constexpr (NREG >= 8u) { if (wi == 7u) r7 = val; }
        if constexpr (NREG >= 9u) { if (wi == 8u) r8 = val; }
        if constexpr (NREG >= 10u) { if (wi == 9u) r9 = val; }
    }
    __device__ __forceinline__ uint32_t get(uint32_t k) const {
        uint32_t w = get_word(k >> 1);
        return ((k & 1u) != 0u) ? (w >> 16) : (w & 0xFFFFu);
    }
    __device__ __forceinline__ void set(uint32_t k, uint32_t v) {
        uint32_t wi = k >> 1;
        uint32_t w = get_word(wi);
        uint32_t vv = v & 0xFFFFu;
        w = ((k & 1u) != 0u) ? ((w & 0x0000FFFFu) | (vv << 16)) : ((w & 0xFFFF0000u) | vv);
        set_word(wi, w);
    }
    __device__ __forceinline__ void fill(uint32_t v) {
        uint32_t vv = v & 0xFFFFu;
        uint32_t p = vv | (vv << 16);
        r0 = p;
        if constexpr (NREG >= 2u) r1 = p;
        if constexpr (NREG >= 3u) r2 = p;
        if constexpr (NREG >= 4u) r3 = p;
        if constexpr (NREG >= 5u) r4 = p;
        if constexpr (NREG >= 6u) r5 = p;
        if constexpr (NREG >= 7u) r6 = p;
        if constexpr (NREG >= 8u) r7 = p;
        if constexpr (NREG >= 9u) r8 = p;
        if constexpr (NREG >= 10u) r9 = p;
    }
    static __device__ __forceinline__ uint32_t halve_u16x2(uint32_t w) {
        uint32_t h = (w >> 1) & 0x7FFF7FFFu;
        uint32_t z = ((~(h + 0x7FFF7FFFu)) & 0x80008000u) >> 15;
        return h | z;
    }
    __device__ __forceinline__ void halve_all() {
        r0 = halve_u16x2(r0);
        if constexpr (NREG >= 2u) r1 = halve_u16x2(r1);
        if constexpr (NREG >= 3u) r2 = halve_u16x2(r2);
        if constexpr (NREG >= 4u) r3 = halve_u16x2(r3);
        if constexpr (NREG >= 5u) r4 = halve_u16x2(r4);
        if constexpr (NREG >= 6u) r5 = halve_u16x2(r5);
        if constexpr (NREG >= 7u) r6 = halve_u16x2(r6);
        if constexpr (NREG >= 8u) r7 = halve_u16x2(r7);
        if constexpr (NREG >= 9u) r8 = halve_u16x2(r8);
        if constexpr (NREG >= 10u) r9 = halve_u16x2(r9);
    }
    __device__ __forceinline__ uint32_t tie_u8(uint32_t k) const {
        uint32_t t = get(k) >> 5;
        return (t < 255u) ? t : 255u;
    }
#else
    static constexpr uint32_t NREG = (NW + 3u) / 4u;
    uint32_t r0, r1, r2, r3, r4;

    __device__ __forceinline__ uint32_t get_word(uint32_t wi) const {
        if constexpr (NREG <= 1u) return r0;
        else if constexpr (NREG == 2u) return (wi == 0u) ? r0 : r1;
        else if constexpr (NREG == 3u) return (wi == 0u) ? r0 : ((wi == 1u) ? r1 : r2);
        else if constexpr (NREG == 4u) return (wi < 2u) ? ((wi == 0u) ? r0 : r1) : ((wi == 2u) ? r2 : r3);
        else return (wi < 2u) ? ((wi == 0u) ? r0 : r1) : ((wi < 4u) ? ((wi == 2u) ? r2 : r3) : r4);
    }
    __device__ __forceinline__ void set_word(uint32_t wi, uint32_t val) {
        if (wi == 0u) r0 = val;
        if constexpr (NREG >= 2u) { if (wi == 1u) r1 = val; }
        if constexpr (NREG >= 3u) { if (wi == 2u) r2 = val; }
        if constexpr (NREG >= 4u) { if (wi == 3u) r3 = val; }
        if constexpr (NREG >= 5u) { if (wi == 4u) r4 = val; }
    }
    __device__ __forceinline__ uint32_t get(uint32_t k) const {
        uint32_t w = get_word(k >> 2);
        return (w >> ((k & 3u) << 3)) & 0xFFu;
    }
    __device__ __forceinline__ void set(uint32_t k, uint32_t v) {
        uint32_t wi = k >> 2;
        uint32_t sh = (k & 3u) << 3;
        uint32_t w = get_word(wi);
        w = (w & ~(0xFFu << sh)) | ((v & 0xFFu) << sh);
        set_word(wi, w);
    }
    __device__ __forceinline__ void fill(uint32_t v) {
        uint32_t p = (v & 0xFFu) * 0x01010101u;
        r0 = p;
        if constexpr (NREG >= 2u) r1 = p;
        if constexpr (NREG >= 3u) r2 = p;
        if constexpr (NREG >= 4u) r3 = p;
        if constexpr (NREG >= 5u) r4 = p;
    }
    static __device__ __forceinline__ uint32_t halve_u8x4(uint32_t w) {
        uint32_t h = (w >> 1) & 0x7F7F7F7Fu;
        uint32_t z = ((~(h + 0x7F7F7F7Fu)) & 0x80808080u) >> 7;
        return h | z;
    }
    __device__ __forceinline__ void halve_all() {
        r0 = halve_u8x4(r0);
        if constexpr (NREG >= 2u) r1 = halve_u8x4(r1);
        if constexpr (NREG >= 3u) r2 = halve_u8x4(r2);
        if constexpr (NREG >= 4u) r3 = halve_u8x4(r3);
        if constexpr (NREG >= 5u) r4 = halve_u8x4(r4);
    }
    __device__ __forceinline__ uint32_t tie_u8(uint32_t k) const {
        return get(k);
    }
#endif
};

static_assert(sizeof(FastLogFrameMeta) == 8u, "FastLogFrameMeta size mismatch");
#if !LR_CUDA_FASTLOG_G16 && LR_CUDA_FASTLOG_MAX_STACK == 9u && LR_CUDA_FASTLOG_MAX_SIB == 16u
#if LR_C2_W_REG && LR_C2_SMEM_PACK
static_assert(sizeof(FastLogSgScratch<12u, 384u>) <= 3040u, "FastLogSgScratch<12> E2 32w SMEM budget");
static_assert(sizeof(FastLogSgScratch<14u, 448u>) <= 3440u, "FastLogSgScratch<14> E2 14wx2=28w SMEM budget");
static_assert(sizeof(FastLogSgScratch<16u, 512u>) <= 3336u, "FastLogSgScratch<16> E2 4wx7=28w SMEM budget");
#else
static_assert(sizeof(FastLogSgScratch<12u, 384u>) <= 3584u, "FastLogSgScratch<12> 7-blk SMEM budget");
static_assert(sizeof(FastLogSgScratch<14u, 448u>) <= 3968u, "FastLogSgScratch<14> 6-blk 24w/SM sm_120 SMEM budget");
#if LR_CUDA_FASTLOG_NW16_4W
static_assert(sizeof(FastLogSgScratch<16u, 512u>) <= 3968u, "FastLogSgScratch<16> 6-blk 24w/SM sm_120 SMEM budget");
#else
static_assert(sizeof(FastLogSgScratch<16u, 512u>) <= 4608u, "FastLogSgScratch<16> 11x2w SMEM budget");
#endif
#endif
#endif

// ---------------- Host Launcher Declarations (Split-TU Build) ----------------

#define LR_DECLARE_SIMD_TU(SUFFIX) \
    void lr_launch_simd_##SUFFIX( \
        dim3 grid, dim3 block, size_t smem, cudaStream_t stream, \
        const GpuParams &params, \
        const uint32_t *masks, const uint32_t *coverer_bits, \
        const uint16_t *coverers_flat, const uint32_t *coverers_off, \
        const uint8_t *items_raw, uint8_t *overflow_raw, \
        GpuLeaf *leaves_out, uint32_t *ctrl, \
        const uint16_t *o3_rfwd, const uint16_t *o3_rinv, \
        const uint16_t *inv4096, const uint16_t *inv_mod_p, \
        const uint16_t *rank1_flat, const uint32_t *coverer_bits_soa, \
        const uint32_t *masks_soa); \
    const void *lr_fn_simd_##SUFFIX();

#define LR_DECLARE_FAST_TU(SUFFIX) \
    void lr_launch_fast_##SUFFIX( \
        dim3 grid, dim3 block, size_t smem, cudaStream_t stream, \
        const GpuParams &params, \
        const uint32_t *masks, const uint32_t *coverer_bits, \
        const uint16_t *coverers_flat, const uint32_t *coverers_off, \
        const uint8_t *items_raw, uint8_t *overflow_raw, \
        GpuLeaf *leaves_out, uint32_t *ctrl, \
        const uint16_t *o3_rfwd, const uint16_t *o3_rinv, \
        const uint16_t *inv_mod_p, \
        const uint32_t *coverer_bits_soa, const uint32_t *masks_soa, \
        const uint16_t *coverers_soa); \
    const void *lr_fn_fast_##SUFFIX(); \
    void lr_launch_fastlog_##SUFFIX( \
        dim3 grid, dim3 block, size_t smem, cudaStream_t stream, \
        const GpuParams &params, \
        const uint8_t *items_raw, uint8_t *overflow_raw, \
        GpuLeaf *leaves_out, uint32_t *ctrl, \
        const uint32_t *lc_ld, const uint16_t *lc_exp, const uint16_t *lc_log, \
        const uint16_t *lc_l, const uint16_t *lc_o3, \
        const uint8_t *warm_w_buf); \
    const void *lr_fn_fastlog_##SUFFIX(); \
    cudaError_t lr_set_lc_l_##SUFFIX(const uint16_t *h_l, size_t l_len);

LR_DECLARE_SIMD_TU(nw4)
LR_DECLARE_FAST_TU(nw4)
LR_DECLARE_SIMD_TU(nw5)
LR_DECLARE_FAST_TU(nw5)
LR_DECLARE_SIMD_TU(nw7)
LR_DECLARE_FAST_TU(nw7)
LR_DECLARE_SIMD_TU(nw8)
LR_DECLARE_FAST_TU(nw8)
LR_DECLARE_SIMD_TU(nw10)
LR_DECLARE_FAST_TU(nw10)
LR_DECLARE_SIMD_TU(nw12)
LR_DECLARE_FAST_TU(nw12)
LR_DECLARE_SIMD_TU(nw14)
LR_DECLARE_FAST_TU(nw14)
LR_DECLARE_SIMD_TU(nw16)
LR_DECLARE_FAST_TU(nw16)
LR_DECLARE_SIMD_TU(nw20)
LR_DECLARE_SIMD_TU(nw20_u8)
LR_DECLARE_FAST_TU(nw20)

#undef LR_DECLARE_SIMD_TU
#undef LR_DECLARE_FAST_TU

#ifndef LR_CUDA_BRIDGE_ONLY

// ---------------- Device Math & Warp Primitives ----------------

template<typename T>
__device__ __forceinline__ T lr_ldg(const T *ptr) {
#if defined(__CUDA_ARCH__) && __CUDA_ARCH__ >= 350
    return __ldg(ptr);
#else
    return *ptr;
#endif
}

__device__ __forceinline__ uint32_t lr_min_u32(uint32_t a, uint32_t b) { return a < b ? a : b; }
__device__ __forceinline__ uint32_t lr_max_u32(uint32_t a, uint32_t b) { return a > b ? a : b; }
__device__ __forceinline__ int32_t lr_max_i32(int32_t a, int32_t b) { return a > b ? a : b; }

__device__ __forceinline__ uint32_t lr_fast_gap(uint32_t diff, uint32_t sum_w) {
    float den = (float)lr_max_u32(1u, sum_w);
#ifdef __CUDA_ARCH__
    return (uint32_t)(__fdividef((float)diff, den) * 1024.0f);
#else
    return (uint32_t)(((float)diff / den) * 1024.0f);
#endif
}

__device__ __forceinline__ uint32_t lr_ctz(uint32_t x) {
    return (x == 0u) ? 32u : (uint32_t)(__ffs((int)x) - 1);
}

__device__ __forceinline__ uint32_t lr_popcnt(uint32_t x) {
    return (uint32_t)__popc(x);
}

__device__ __forceinline__ uint32_t lr_mulhi(uint32_t a, uint32_t b) {
    return __umulhi(a, b);
}

__device__ __forceinline__ uint32_t global_load_relaxed_u32(const uint32_t *addr) {
    return *(const volatile uint32_t *)addr;
}

__device__ __forceinline__ uint32_t warp_shfl_xor(uint32_t v, uint32_t mask) {
    return __shfl_xor_sync(FULL_MASK, v, (int)mask);
}

__device__ __forceinline__ uint32_t warp_shfl(uint32_t v, uint32_t src_lane) {
    return __shfl_sync(FULL_MASK, v, (int)src_lane);
}

__device__ __forceinline__ uint32_t warp_bcast0(uint32_t v) {
    return __shfl_sync(FULL_MASK, v, 0);
}

__device__ __forceinline__ bool warp_any(bool p) {
    return __any_sync(FULL_MASK, p ? 1 : 0) != 0;
}

__device__ __forceinline__ uint32_t warp_ballot(bool p) {
    return __ballot_sync(FULL_MASK, p ? 1 : 0);
}

__device__ __forceinline__ uint32_t warp_or(uint32_t v) {
#if __CUDA_ARCH__ >= 800
    return __reduce_or_sync(FULL_MASK, v);
#else
    v |= __shfl_xor_sync(FULL_MASK, v, 16);
    v |= __shfl_xor_sync(FULL_MASK, v, 8);
    v |= __shfl_xor_sync(FULL_MASK, v, 4);
    v |= __shfl_xor_sync(FULL_MASK, v, 2);
    v |= __shfl_xor_sync(FULL_MASK, v, 1);
    return v;
#endif
}

__device__ __forceinline__ uint32_t warp_min_u32(uint32_t v) {
#if __CUDA_ARCH__ >= 800
    return __reduce_min_sync(FULL_MASK, v);
#else
    uint32_t o;
    o = __shfl_xor_sync(FULL_MASK, v, 16); if (o < v) v = o;
    o = __shfl_xor_sync(FULL_MASK, v, 8);  if (o < v) v = o;
    o = __shfl_xor_sync(FULL_MASK, v, 4);  if (o < v) v = o;
    o = __shfl_xor_sync(FULL_MASK, v, 2);  if (o < v) v = o;
    o = __shfl_xor_sync(FULL_MASK, v, 1);  if (o < v) v = o;
    return v;
#endif
}

__device__ __forceinline__ uint32_t warp_max_u32(uint32_t v) {
#if __CUDA_ARCH__ >= 800
    return __reduce_max_sync(FULL_MASK, v);
#else
    uint32_t o;
    o = __shfl_xor_sync(FULL_MASK, v, 16); if (o > v) v = o;
    o = __shfl_xor_sync(FULL_MASK, v, 8);  if (o > v) v = o;
    o = __shfl_xor_sync(FULL_MASK, v, 4);  if (o > v) v = o;
    o = __shfl_xor_sync(FULL_MASK, v, 2);  if (o > v) v = o;
    o = __shfl_xor_sync(FULL_MASK, v, 1);  if (o > v) v = o;
    return v;
#endif
}

__device__ __forceinline__ uint32_t warp_sum_u32(uint32_t v) {
#if __CUDA_ARCH__ >= 800
    return __reduce_add_sync(FULL_MASK, v);
#else
    v += __shfl_xor_sync(FULL_MASK, v, 16);
    v += __shfl_xor_sync(FULL_MASK, v, 8);
    v += __shfl_xor_sync(FULL_MASK, v, 4);
    v += __shfl_xor_sync(FULL_MASK, v, 2);
    v += __shfl_xor_sync(FULL_MASK, v, 1);
    return v;
#endif
}

__device__ __forceinline__ int32_t warp_sum_i32(int32_t v) {
#if __CUDA_ARCH__ >= 800
    return __reduce_add_sync(FULL_MASK, v);
#else
    v += __shfl_xor_sync(FULL_MASK, v, 16);
    v += __shfl_xor_sync(FULL_MASK, v, 8);
    v += __shfl_xor_sync(FULL_MASK, v, 4);
    v += __shfl_xor_sync(FULL_MASK, v, 2);
    v += __shfl_xor_sync(FULL_MASK, v, 1);
    return v;
#endif
}

__device__ __forceinline__ float warp_sum_f32(float v) {
    v += __shfl_xor_sync(FULL_MASK, v, 16);
    v += __shfl_xor_sync(FULL_MASK, v, 8);
    v += __shfl_xor_sync(FULL_MASK, v, 4);
    v += __shfl_xor_sync(FULL_MASK, v, 2);
    v += __shfl_xor_sync(FULL_MASK, v, 1);
    return v;
}

__device__ __forceinline__ void warp_bool_scan(bool pred, uint32_t lane, uint32_t &off_out, uint32_t &cnt_out) {
    uint32_t mask = __ballot_sync(FULL_MASK, pred ? 1 : 0);
#if LR_C2_LANEMASK
    uint32_t lt_mask;
    asm("mov.u32 %0, %%lanemask_lt;" : "=r"(lt_mask));
    (void)lane;
#else
    uint32_t lt_mask = (1u << lane) - 1u;
#endif
    off_out = (uint32_t)__popc(mask & lt_mask);
    cnt_out = (uint32_t)__popc(mask);
}

__device__ __forceinline__ uint32_t warp_prefix_incl_u32(uint32_t v, uint32_t lane) {
    uint32_t n;
    n = __shfl_up_sync(FULL_MASK, v, 1);  if (lane >= 1u)  v += n;
    n = __shfl_up_sync(FULL_MASK, v, 2);  if (lane >= 2u)  v += n;
    n = __shfl_up_sync(FULL_MASK, v, 4);  if (lane >= 4u)  v += n;
    n = __shfl_up_sync(FULL_MASK, v, 8);  if (lane >= 8u)  v += n;
    n = __shfl_up_sync(FULL_MASK, v, 16); if (lane >= 16u) v += n;
    return v;
}

__device__ __forceinline__ uint32_t warp_prefix_excl_u32(uint32_t v, uint32_t lane) {
    return warp_prefix_incl_u32(v, lane) - v;
}

__device__ __forceinline__ bool bit_test(const uint32_t *bs, uint32_t bit) {
    return ((bs[bit >> 5] >> (bit & 31u)) & 1u) != 0u;
}

__device__ __forceinline__ void bit_set(uint32_t *bs, uint32_t bit) {
    bs[bit >> 5] |= (1u << (bit & 31u));
}

__device__ __forceinline__ uint32_t simd_bitonic_sort_desc_32(uint32_t val, uint32_t lane) {
    for (uint32_t k = 2u; k <= 32u; k <<= 1u) {
        for (uint32_t j = k >> 1u; j > 0u; j >>= 1u) {
            uint32_t pv = warp_shfl_xor(val, j);
            bool keep_max = (((lane & k) == 0u) == ((lane & j) == 0u));
            val = keep_max ? lr_max_u32(val, pv) : lr_min_u32(val, pv);
        }
    }
    return val;
}

template<uint32_t NW, uint32_t MAX_H, typename CountT>
__device__ __forceinline__ void sort_hw_desc(
    SgScratch<NW, MAX_H, CountT> &sg,
    uint32_t m,
    uint32_t lane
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
    __syncwarp(FULL_MASK);
}

__device__ __forceinline__ uint32_t full_word(uint32_t half_p, uint32_t w) {
    uint32_t base = w << 5;
    if (base >= half_p) return 0u;
    uint32_t rem = half_p - base;
    if (rem >= 32u) return 0xFFFFFFFFu;
    return (1u << rem) - 1u;
}

template<uint32_t NW, uint32_t MAX_H, typename CountT>
__device__ __forceinline__ uint32_t refresh_deg_and_min(
    const uint32_t *uncov,
    const uint32_t *forb,
    const uint32_t * __restrict__ coverer_bits_soa,
    uint32_t half_p,
    uint32_t lane,
    CountT *deg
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
                    d += lr_popcnt(coverer_bits_soa[w * MAX_H + t] & nf[w]);
                }
            }
            uint32_t dc = (sizeof(CountT) == 1u) ? lr_min_u32(d, 255u) : d;
            deg[t] = (CountT)dc;
            uint32_t pk = (dc << 10) | t;
            if (pk < best_packed) best_packed = pk;
        }
    }
    uint32_t g_pk = warp_min_u32(best_packed);
    __syncwarp(FULL_MASK);
    return g_pk;
}

__device__ __forceinline__ void emit_leaf_at(
    const uint16_t *acc,
    uint32_t n,
    uint32_t extra_v,
    uint32_t extra_depth,
    uint32_t idx,
    uint32_t max_leaves,
    GpuLeaf * __restrict__ leaves_out
) {
    if (idx < max_leaves) {
        uint32_t *dst32 = reinterpret_cast<uint32_t *>(leaves_out[idx].acc);
        const uint32_t *src32 = reinterpret_cast<const uint32_t *>(acc);
        uint32_t pairs = (n + 1u) >> 1;
        for (uint32_t p2 = 0u; p2 < pairs; p2++) {
            uint32_t i0 = p2 << 1;
            uint32_t w = src32[p2];
            if (i0 == extra_depth) {
                w = (w & 0xFFFF0000u) | (extra_v & 0xFFFFu);
            } else if (i0 + 1u == extra_depth) {
                w = (w & 0x0000FFFFu) | ((extra_v & 0xFFFFu) << 16);
            }
            dst32[p2] = w;
        }
    }
}

__device__ __forceinline__ void emit_leaf(
    const uint16_t *acc,
    uint32_t n,
    uint32_t extra_v,
    uint32_t extra_depth,
    uint32_t max_leaves,
    GpuLeaf * __restrict__ leaves_out,
    uint32_t * __restrict__ ctrl
) {
    uint32_t idx = atomicAdd(&ctrl[1], 1u);
    emit_leaf_at(acc, n, extra_v, extra_depth, idx, max_leaves, leaves_out);
}

__device__ __forceinline__ uint32_t fast_mod_p(uint32_t x, uint32_t p, uint32_t p_barrett) {
    uint32_t q = lr_mulhi(x, p_barrett);
    uint32_t r = x - q * p;
    return (r >= p) ? (r - p) : r;
}

template<uint32_t NW>
__device__ __forceinline__ void apply_o3_forb(
    uint32_t chosen_v,
    uint32_t limit,
    uint32_t p,
    uint32_t half_p,
    uint32_t p_barrett,
    const uint16_t * __restrict__ o3_rfwd,
    const uint16_t * __restrict__ o3_rinv,
    uint32_t lane,
    uint32_t *dst_forb
) {
    if (limit == 0u || p == 0u) return;
    for (uint32_t base = 0u; base < limit; base += 32u) {
        uint32_t idx = base + lane;
        if (idx < limit) {
            uint32_t x1 = fast_mod_p(chosen_v * (uint32_t)lr_ldg(&o3_rfwd[idx]), p, p_barrett);
            if (x1 > half_p) x1 = p - x1;
            if (x1 >= 1u && x1 <= half_p) {
                atomicOr(&dst_forb[x1 >> 5], 1u << (x1 & 31u));
            }
            uint32_t x2 = fast_mod_p(chosen_v * (uint32_t)lr_ldg(&o3_rinv[idx]), p, p_barrett);
            if (x2 > half_p) x2 = p - x2;
            if (x2 >= 1u && x2 <= half_p) {
                atomicOr(&dst_forb[x2 >> 5], 1u << (x2 & 31u));
            }
        }
    }
    __syncwarp(FULL_MASK);
}

__device__ __forceinline__ uint32_t fold_mul_p(uint32_t a, uint32_t b, uint32_t p, uint32_t half_p, uint32_t p_barrett) {
    uint32_t x = fast_mod_p(a * b, p, p_barrett);
    return (x > half_p) ? (p - x) : x;
}

// ---------------------------------------------------------------------------------------------
// LogCDFS (B1): discrete-log Hankel coordinates for prime p (`cover_dfs_fastlog_*`), mirrors
// cover_dfs.metal. Speed positions v = log(speed) + 1 (1..m), time positions j = log(time) (0..m-1);
// v covers j iff (v - 1 + j) mod m in L. `ld` is the sliding-window table T[o] = bits [o, o+32) of
// the periodic row [(x mod m) in L] (<= 8.3 KB, L1-resident), so
//   word w of masks(a) / coverer_bits(a) = T[a + m - 1 + 32w],
//   coverers(j) = { ((L[pos] - j) mod m) + 1 }.
// Items / overflow frames / leaves stay raw (converted at item load and spill); ties in the MRV and
// top-gain argmax use log positions (LR_LC_TIEPOS=1, same leaf set / l1_hash).
// ---------------------------------------------------------------------------------------------
#ifndef LR_LC_TIEPOS
#define LR_LC_TIEPOS 1
#endif

struct LcTabs {
    const uint32_t * __restrict__ ld;
    const uint16_t * __restrict__ ex;
    const uint16_t * __restrict__ lg;
    const uint16_t * __restrict__ L;
    const uint16_t * __restrict__ o3;
};

__device__ __forceinline__ uint32_t lc_word(const LcTabs &lc, uint32_t a, uint32_t half_p, uint32_t w) {
    return lr_ldg(&lc.ld[a + half_p - 1u + (w << 5)]);
}

__device__ __forceinline__ uint32_t lc_raw_speed(const LcTabs &lc, uint32_t v) {
    return (uint32_t)lr_ldg(&lc.ex[v - 1u]);
}

__device__ __forceinline__ uint32_t lc_coverer(uint32_t l, uint32_t nj, uint32_t half_p) {
#if LR_C2_LC_MIN
    uint32_t x = l + nj;
    uint32_t xm = x - half_p;
    return min(x, xm) + 1u;
#else
    uint32_t x = l + nj;
    x = (x >= half_p) ? (x - half_p) : x;
    return x + 1u;
#endif
}

__device__ __forceinline__ uint32_t lc_coverer_fast(uint32_t l, uint32_t nj, uint32_t nj_m) {
    uint32_t x = l + nj;
    uint32_t xm = l + nj_m;
    return min(x, xm) + 1u;
}

template<uint32_t NW>
__device__ __forceinline__ void apply_o3_forb_lc(
    uint32_t chosen_v,
    uint32_t limit,
    uint32_t half_p,
    uint32_t o3_len,
    const LcTabs &lc,
    uint32_t lane,
    uint32_t *dst_forb
) {
    if (limit == 0u) return;
    uint32_t ci = chosen_v - 1u;
    #pragma unroll 1
    for (uint32_t base = 0u; base < limit; base += 32u) {
        uint32_t idx = base + lane;
        if (idx < limit) {
            uint32_t l1 = (uint32_t)lr_ldg(&lc.o3[idx]);
            if (l1 != 0xFFFFu) {
                uint32_t x1 = ci + l1;
                x1 = ((x1 >= half_p) ? (x1 - half_p) : x1) + 1u;
                atomicOr(&dst_forb[x1 >> 5], 1u << (x1 & 31u));
            }
            uint32_t l2 = (uint32_t)lr_ldg(&lc.o3[o3_len + idx]);
            if (l2 != 0xFFFFu) {
                uint32_t x2 = ci + l2;
                x2 = ((x2 >= half_p) ? (x2 - half_p) : x2) + 1u;
                atomicOr(&dst_forb[x2 >> 5], 1u << (x2 & 31u));
            }
        }
    }
    __syncwarp(FULL_MASK);
}

template<uint32_t NW>
__device__ __forceinline__ void build_rank_less_mask(
    const uint16_t * __restrict__ coverers_flat,
    const uint32_t * __restrict__ coverers_off,
    uint16_t time_idx,
    uint16_t rank_lim,
    uint32_t half_p,
    uint32_t lane,
    uint32_t *dst_mask
) {
    if (lane < NW) {
        dst_mask[lane] = 0u;
    }
    __syncwarp(FULL_MASK);
    if (rank_lim == 0u || rank_lim == 0xFFFFu || time_idx == 0xFFFFu) {
        return;
    }
    uint32_t off0 = coverers_off[(uint32_t)time_idx];
    uint32_t off1 = coverers_off[(uint32_t)time_idx + 1u];
    uint32_t lim = lr_min_u32((uint32_t)rank_lim, off1 - off0);
    for (uint32_t base = 0u; base < lim; base += 32u) {
        uint32_t idx = base + lane;
        uint32_t wv = (idx < lim) ? (uint32_t)coverers_flat[off0 + idx] : 0u;
        uint32_t wb = (wv >= 1u && wv <= half_p) ? (wv >> 5) : 0xFFFFu;
        uint32_t bb = (wb < NW) ? (1u << (wv & 31u)) : 0u;
        #pragma unroll
        for (uint32_t w = 0u; w < NW; w++) {
            uint32_t gw = warp_or((wb == w) ? bb : 0u);
            if (lane == 0u && gw != 0u) {
                dst_mask[w] |= gw;
            }
        }
    }
    __syncwarp(FULL_MASK);
}

template<uint32_t NW>
__device__ __noinline__ bool apply_o4_cut_and_forb_bm(
    const GpuParams &params,
    const uint16_t * __restrict__ coverers_flat,
    const uint32_t * __restrict__ coverers_off,
    const uint16_t * __restrict__ inv_mod_p,
    const uint16_t *acc,
    uint16_t item_sigma,
    uint16_t item_t1,
    const uint32_t *sigma_less,
    uint32_t new_depth,
    uint32_t new_v,
    uint32_t lane,
    uint32_t *dst_forb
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

    // 1. Incremental O4 cut (`o4_cut` with full=false) using shared-memory `sigma_less` bitmask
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
    if (warp_any(my_cut)) {
        return true;
    }

    // 2. Incremental O4 forbid propagation (zero-array shared-memory atomicOr)
    // Case 2a & 2b: b1 not in pre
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
        if (trig && my_b1 >= 1u && my_b1 <= half_p) {
            atomicOr(&dst_forb[my_b1 >> 5], 1u << (my_b1 & 31u));
        }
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
            if (warp_any(hit_x) && lane == 0u) {
                atomicOr(&dst_forb[x_new >> 5], 1u << (x_new & 31u));
            }
        }
    }

    // Case 4: prior acc[bi] / r_rho triggered by new_v
    if (lane < lo) {
        uint32_t xb = fold_mul_p((uint32_t)acc[lane], ir, p, half_p, p_barrett);
        if (xb > 1u && xb <= half_p) {
            uint32_t inv_xb = (uint32_t)inv_mod_p[xb];
            uint32_t ratio = fold_mul_p(new_v, inv_xb, p, half_p, p_barrett);
            if (ratio >= 1u && ratio <= half_p && bit_test(sigma_less, ratio)) {
                atomicOr(&dst_forb[xb >> 5], 1u << (xb & 31u));
            }
        }
    }

    // Case 1: b1 in pre && (si == lo || b1 == new_v) -> forbid fold(s * coverers[t1][0..sigma])
    uint32_t hit_mask = warp_ballot(lane < new_depth && my_s > 1u && my_b1_in_pre && (lane >= lo || my_b1 == new_v));
    if (hit_mask != 0u) {
        uint32_t off0 = coverers_off[(uint32_t)item_t1];
        uint32_t off1 = coverers_off[(uint32_t)item_t1 + 1u];
        uint32_t lim = lr_min_u32(sigma, off1 - off0);
        while (hit_mask != 0u) {
            uint32_t si = lr_ctz(hit_mask);
            hit_mask &= (hit_mask - 1u);
            uint32_t sc = (uint32_t)acc[si];
            for (uint32_t base = 0u; base < lim; base += 32u) {
                uint32_t idx = base + lane;
                if (idx < lim) {
                    uint32_t wv = (uint32_t)coverers_flat[off0 + idx];
                    uint32_t fv = fold_mul_p(sc, wv, p, half_p, p_barrett);
                    if (fv >= 1u && fv <= half_p) {
                        atomicOr(&dst_forb[fv >> 5], 1u << (fv & 31u));
                    }
                }
            }
        }
    }

    __syncwarp(FULL_MASK);
    return false;
}

template<uint32_t NW>
__device__ __noinline__ bool apply_o5_cut_and_forb_bm(
    const GpuParams &params,
    const uint16_t * __restrict__ coverers_flat,
    const uint32_t * __restrict__ coverers_off,
    const uint16_t * __restrict__ inv_mod_p,
    const uint16_t *acc,
    uint16_t item_tau,
    uint16_t item_t2,
    const uint32_t *tau_less,
    uint32_t new_depth,
    uint32_t new_v,
    uint32_t lane,
    uint32_t *dst_forb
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
    if (warp_any(my_cut)) {
        return true;
    }

    // 2. Incremental O5 forbid propagation (zero-array shared-memory atomicOr)
    // Case A & B: hb1 ^ hb2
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
        if (trig && target_b >= 1u && target_b <= half_p) {
            atomicOr(&dst_forb[target_b >> 5], 1u << (target_b & 31u));
        }
    }

    // Case C: bi loop (x = acc[bi] / r_rho, including bi == 0)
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
                if (trig) {
                    atomicOr(&dst_forb[x >> 5], 1u << (x & 31u));
                }
            }
        }
    }

    // Case D: hb1 && hb2 && (si >= lo || b1 == new_v || b2 == new_v)
    uint32_t hit_mask = warp_ballot(
        lane < new_depth && my_s > 1u && hb1 && hb2 && (lane >= lo || my_b1 == new_v || my_b2 == new_v)
    );
    if (hit_mask != 0u) {
        uint32_t off0 = coverers_off[(uint32_t)item_t2];
        uint32_t off1 = coverers_off[(uint32_t)item_t2 + 1u];
        uint32_t lim = lr_min_u32(tau, off1 - off0);
        while (hit_mask != 0u) {
            uint32_t si = lr_ctz(hit_mask);
            hit_mask &= (hit_mask - 1u);
            uint32_t sc = (uint32_t)acc[si];
            for (uint32_t base = 0u; base < lim; base += 32u) {
                uint32_t idx = base + lane;
                if (idx < lim) {
                    uint32_t wv = (uint32_t)coverers_flat[off0 + idx];
                    uint32_t fv = fold_mul_p(sc, wv, p, half_p, p_barrett);
                    if (fv >= 1u && fv <= half_p) {
                        atomicOr(&dst_forb[fv >> 5], 1u << (fv & 31u));
                    }
                }
            }
        }
    }

    __syncwarp(FULL_MASK);
    return false;
}

template<uint32_t NW>
__device__ __forceinline__ void flush_act_v_to_forb(
    const uint16_t *act_v,
    uint32_t n_groups,
    uint32_t half_p,
    uint32_t lane,
    uint32_t *forb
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
        uint32_t kw = warp_or(keep_w[w]);
        if (lane == 0u) {
            uint32_t valid_v = full_word(half_p + 1u, w);
            if (w == 0u) valid_v &= ~1u;
            forb[w] |= (~kw & valid_v);
        }
    }
    __syncwarp(FULL_MASK);
}

template<uint32_t NW, uint32_t MAX_H, typename CountT>
__device__ __forceinline__ uint32_t recompact_act_v_and_g(
    uint32_t n_groups,
    uint32_t lane,
    SgScratch<NW, MAX_H, CountT> &sg,
    uint16_t *act_v,
    int32_t *g_loc
) {
    uint32_t na = 0u;
    for (uint32_t g = 0u; g < n_groups; g++) {
        uint16_t v = act_v[g];
        bool av = (v != 0u);
        uint32_t off, cnt;
        warp_bool_scan(av, lane, off, cnt);
        if (av) sg.dw[na + off] = (int16_t)v;
        na += cnt;
    }
    __syncwarp(FULL_MASK);
    uint32_t new_ng = (na + 31u) >> 5;
    uint16_t tmp_v[NW];
    for (uint32_t g = 0u; g < new_ng; g++) {
        uint32_t idx = (g << 5) + lane;
        tmp_v[g] = (idx < na) ? (uint16_t)sg.dw[idx] : 0u;
    }
    __syncwarp(FULL_MASK);
    uint32_t na2 = 0u;
    for (uint32_t g = 0u; g < n_groups; g++) {
        bool av = (act_v[g] != 0u);
        uint32_t off, cnt;
        warp_bool_scan(av, lane, off, cnt);
        if (av) sg.dw[na2 + off] = (int16_t)((uint16_t)lr_max_i32(0, g_loc[g]));
        na2 += cnt;
    }
    __syncwarp(FULL_MASK);
    for (uint32_t g = 0u; g < new_ng; g++) {
        uint32_t idx = (g << 5) + lane;
        act_v[g] = tmp_v[g];
        g_loc[g] = (idx < na2) ? (int32_t)(uint16_t)sg.dw[idx] : 0;
    }
    __syncwarp(FULL_MASK);
    return new_ng;
}

template<uint32_t NW, uint32_t MAX_H, typename CountT>
__device__ __forceinline__ uint32_t compact_active_runners(
    const uint32_t *forb,
    uint32_t half_p,
    uint32_t lane,
    SgScratch<NW, MAX_H, CountT> &sg,
    uint16_t *act_v
) {
    uint32_t na = 0u;
    #pragma unroll
    for (uint32_t k = 0u; k < NW; k++) {
        uint32_t v = lane + (k << 5);
        bool av = (v >= 1u && v <= half_p) && (((forb[k] >> lane) & 1u) == 0u);
        uint32_t off, cnt;
        warp_bool_scan(av, lane, off, cnt);
        if (av) sg.dw[na + off] = (int16_t)v;
        na += cnt;
    }
    __syncwarp(FULL_MASK);
    uint32_t n_groups = (na + 31u) >> 5;
    for (uint32_t g = 0u; g < n_groups; g++) {
        uint32_t idx = (g << 5) + lane;
        act_v[g] = (idx < na) ? (uint16_t)sg.dw[idx] : 0u;
    }
    __syncwarp(FULL_MASK);
    return na;
}

// ---------------- General Warp-Cooperative DFS Kernel ----------------

template<uint32_t NW, uint32_t MAX_H, typename CountT>
__device__ void cover_dfs_impl(
    const GpuParams &params,
    const uint32_t * __restrict__ masks,
    const uint32_t * __restrict__ coverer_bits,
    const uint16_t * __restrict__ coverers_flat,
    const uint32_t * __restrict__ coverers_off,
    const PackedWorkItem<NW> * __restrict__ items,
    PackedWorkItem<NW> * __restrict__ overflow_out,
    GpuLeaf * __restrict__ leaves_out,
    uint32_t * __restrict__ ctrl,
    const uint16_t * __restrict__ o3_rfwd,
    const uint16_t * __restrict__ o3_rinv,
    const uint16_t * __restrict__ inv4096,
    const uint16_t * __restrict__ inv_mod_p,
    const uint16_t * __restrict__ rank1_flat,
    const uint32_t * __restrict__ coverer_bits_soa,
    const uint32_t * __restrict__ masks_soa,
    SgScratch<NW, MAX_H, CountT> &sg,
    uint32_t lane
) {
    (void)rank1_flat;
    const uint32_t half_p = params.half_p;
    const uint32_t n = params.n;
    const uint32_t nw32 = params.nw32;
    const uint32_t cov_nw32 = params.cov_nw32;
    const uint32_t leaf_margin = (params.max_leaves >= 4096u) ? 1024u : 0u;
    const uint32_t ov_margin = (params.max_overflow >= 256u) ? 64u : 0u;
    const bool tight_limits = (params.max_leaves < 4096u || params.max_overflow < 256u);

    uint64_t local_nodes = 0;
    uint64_t local_prunes = 0;
    const uint32_t tot_warps = gridDim.x * (blockDim.x >> 5);

    for (;;) {
        uint32_t item_idx = 0;
        if (lane == 0u) {
            item_idx = atomicAdd(&ctrl[0], 1u);
        }
        item_idx = warp_bcast0(item_idx);
        if (item_idx >= params.num_items) {
            if (lane == 0u) {
                atomicAdd(&ctrl[3], 1u);
            }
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
        __syncwarp(FULL_MASK);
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

        while (sp >= 0) {
            StackFrame<NW> &F = sg.stack[sp];
            const bool fresh = (F.branch_t == 0xFFFFu);

            if (fresh) {
                uint32_t do_spill_u = 0u;
                if (lane == 0u) {
                    bool spill = (iters >= params.step_budget) || (sp >= (int)(MAX_STACK - 1u) && F.rem >= 2u);
                    if (!spill && (tight_limits || (iters & 15u) == 0u)) {
                        uint32_t cur_leaves = global_load_relaxed_u32(&ctrl[1]);
                        uint32_t cur_ov = global_load_relaxed_u32(&ctrl[2]);
                        if (cur_leaves + leaf_margin >= params.max_leaves
                            || cur_ov + ov_margin >= params.max_overflow) {
                            spill = true;
                        }
                        if (!spill && ((params.gpu_flags & 536870912u) != 0u) && params.num_items >= 2048u && iters >= 96u) {
                            uint32_t cur_claimed = global_load_relaxed_u32(&ctrl[0]);
                            if (cur_claimed >= params.num_items) {
                                uint32_t done_w = global_load_relaxed_u32(&ctrl[3]);
                                if ((done_w << 2) >= tot_warps) {
                                    spill = true;
                                }
                            }
                        }
                    }
                    do_spill_u = spill ? 1u : 0u;
                }
                do_spill_u = warp_bcast0(do_spill_u);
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
                            uint32_t base_ov = atomicAdd(&ctrl[2], live_cnt);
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
                    __syncwarp(FULL_MASK);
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
                    __syncwarp(FULL_MASK);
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
                        pre_sum_w = warp_sum_u32(my_pre_sum);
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
                                            uint32_t b = lr_ctz(bits);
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
                                pre_tot_g = warp_sum_u32((lane < (uint32_t)F.rem) ? sg_val : 0u);
                                pre_top0_g = warp_bcast0(sg_val);
                                pre_kth_g = warp_shfl(sg_val, (uint32_t)(F.rem - 1u));
                                pre_bitonic_gn = warp_shfl(sg_val, (uint32_t)F.rem);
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
                                    uint32_t g_best = warp_max_u32(my_best);
                                    uint32_t g_val = g_best >> 9;
                                    if (r == 0u) pre_top0_g = g_val;
                                    if (g_val == 0u) {
                                        if (lane == 0u && r < 16u) sg.top_v[r] = 0u;
                                        pre_kth_g = 0u;
                                        break;
                                    }
                                    uint32_t best_g = (g_best >> 5) & 15u;
                                    uint32_t best_lane = g_best & 31u;
                                    uint32_t best_v = warp_shfl((uint32_t)act_v[best_g], best_lane);
                                    if (lane == 0u && r < 16u) sg.top_v[r] = (uint16_t)best_v;
                                    if (lane == best_lane) {
                                        used_pg |= (1u << best_g);
                                    }
                                    pre_tot_g += g_val;
                                    pre_kth_g = g_val;
                                }
                                pre_used_g = used_pg;
                            }
                            __syncwarp(FULL_MASK);
                            if (pre_tot_g < pre_sum_w) {
                                pre_prune_node = true;
                            } else {
                                uint32_t ub_m1 = pre_tot_g - pre_kth_g;
                                uint32_t pre_del_tot = 0u;
                                for (uint32_t g = 0u; g < n_groups; g++) {
                                    uint32_t v = (uint32_t)act_v[g];
                                    uint32_t gvk = (uint32_t)lr_max_i32(0, g_loc[g]);
                                    bool del_here = (v != 0u)
                                        && gvk < pre_kth_g
                                        && (gvk + ub_m1 < pre_sum_w);
                                    uint32_t dcnt = lr_popcnt(warp_ballot(del_here));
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
                                            while (n_groups > 0u && warp_or((uint32_t)act_v[n_groups - 1u]) == 0u) {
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
                        __syncwarp(FULL_MASK);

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
                                        uint32_t b = lr_ctz(bits);
                                        bits &= (bits - 1u);
                                        if (lane < NW) {
                                            cand &= coverer_bits[(base_t + b) * NW + lane];
                                        }
                                        if (warp_or(cand) == 0u) break;
                                    }
                                    if (warp_or(cand) == 0u) break;
                                }
                                if (lane < NW) {
                                    uint32_t base_v = lane << 5;
                                    while (cand != 0u) {
                                        uint32_t b = lr_ctz(cand);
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
                            uint32_t v_forced = warp_min_u32(my_v);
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
                            __syncwarp(FULL_MASK);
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

                    __syncwarp(FULL_MASK);
                    if (pruned_in_up) {
                        break;
                    }

                    uint32_t need = 0u;
                    #pragma unroll
                    for (uint32_t w = 0; w < NW; w++) {
                        need += lr_popcnt(sg.uncov[w]);
                    }
                    if (need == 0u) {
                        if (lane == 0u) {
                            F.branch_t = 0xFFFEu;
                            F.cand_pos = 1u;
                            F.have_cap = 0u;
                        }
                        __syncwarp(FULL_MASK);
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
                                const uint32_t *mv = masks + v * NW;
                                #pragma unroll
                                for (uint32_t w = 0; w < NW; w++) {
                                    if (uc[w] != 0u) c += lr_popcnt(mv[w] & uc[w]);
                                }
                            }
                            c_loc[k] = c;
                            if (valid_v) {
                                sg.cv[v] = (CountT)c;
                            }
                        }
                        __syncwarp(FULL_MASK);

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
                            uint32_t g_best = warp_max_u32(my_best);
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
                            __syncwarp(FULL_MASK);
                            bool hw_overflow = false;
                            #pragma unroll
                            for (uint32_t k = 0; k < NW; k++) {
                                uint32_t v = lane + (k << 5);
                                bool qual = (v >= 1u && v <= half_p)
                                    && (((F.forb[k] >> lane) & 1u) == 0u)
                                    && (c_loc[k] >= min_c);
                                uint32_t off, cnt;
                                warp_bool_scan(qual, lane, off, cnt);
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
                                __syncwarp(FULL_MASK);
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
                                    __syncwarp(FULL_MASK);
                                    uint32_t rc_loc[2] = {0u, 0u};
                                    for (uint32_t chunk = 0; chunk < 2u; chunk++) {
                                        uint32_t j = (i + 1u) + lane + (chunk << 5);
                                        if (j < m) {
                                            uint32_t vj = (uint32_t)sg.hw_v[j];
                                            const uint32_t *mvj = masks + vj * NW;
                                            uint32_t ov = 0u;
                                            #pragma unroll
                                            for (uint32_t w = 0; w < NW; w++) {
                                                ov += lr_popcnt(sg.hw_m0[w] & mvj[w]);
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
                                        uint32_t gb = warp_max_u32(mb);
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
                        const uint32_t max_wr = lr_max_u32(1u, params.wgain_rounds);
                        const uint32_t node_max_wr = ((params.gpu_flags & 32u) != 0u)
                            ? (((uint32_t)F.rem <= 3u)
                                ? lr_min_u32(max_wr, 2u)
                                : (((uint32_t)F.rem == 4u) ? lr_min_u32(max_wr, 4u) : max_wr))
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
                                best_gap = ((tot_g - sum_w) << 10) / lr_max_u32(1u, sum_w);
                                start_wr = 1u;
                            } else if (tot_g > sum_w + (sum_w >> 1)) {
                                uint32_t eff_max_wr0 = ((params.gpu_flags & 8u) != 0u && (uint32_t)F.rem <= 3u)
                                    ? lr_min_u32(node_max_wr, 4u)
                                    : node_max_wr;
                                if (1u < eff_max_wr0) {
                                    reset_cold_next = true;
                                    start_wr = 1u;
                                } else {
                                    start_wr = node_max_wr;
                                }
                            } else {
                                best_gap = ((tot_g - sum_w) << 10) / lr_max_u32(1u, sum_w);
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
                                                    if (sq_init) wt = lr_max_u32(1u, (wt * wt) >> 12);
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
                                                        if (sq_init) wt = lr_max_u32(1u, (wt * wt) >> 12);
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
                                                    uint32_t wt = lr_max_u32(1u, (uint32_t)sg.w[t]);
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
                                                    wt = lr_max_u32(1u, (uint32_t)sg.w[t]);
                                                } else if (use_w0_64) {
                                                    wt = 64u;
                                                } else {
                                                    wt = (uint32_t)inv4096[(uint32_t)sg.deg[t]];
                                                    if (sq_init) wt = lr_max_u32(1u, (wt * wt) >> 12);
                                                }
                                                sg.w[t] = (uint16_t)wt;
                                                my_sum_w += wt;
                                            }
                                        }
                                    }
                                }
                                sum_w = warp_sum_u32(my_sum_w);
                                __syncwarp(FULL_MASK);
                            } else {
                                uint32_t my_once = 0u;
                                uint32_t my_multi = 0u;
                                uint32_t my_ge3 = 0u;
                                if (lane < NW) {
                                    uint32_t ntop = lr_min_u32((uint32_t)F.rem, 16u);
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
                                    ? lr_min_u32(base_sh + 1u, 4u)
                                    : lr_min_u32(base_sh, 4u);
                                uint32_t my_mw = 0u;
                                int32_t my_dsum = 0;
                                #pragma unroll
                                for (uint32_t tw = 0; tw < NW; tw++) {
                                    uint32_t ow = warp_shfl(my_once, tw);
                                    uint32_t mw = warp_shfl(my_multi, tw);
                                    uint32_t g3 = warp_shfl(my_ge3, tw);
                                    uint32_t zw = uc[tw] & ~ow;
                                    uint32_t mmw = uc[tw] & mw;
                                    uint32_t ch_tw = zw | mmw;
                                    ch[tw] = ch_tw;
                                    if (((ch_tw >> lane) & 1u) != 0u) {
                                        uint32_t t = lane + (tw << 5);
                                        uint32_t old_wt = lr_max_u32(1u, (uint32_t)sg.w[t]);
                                        uint32_t new_wt = old_wt;
                                        if (((zw >> lane) & 1u) != 0u) {
                                            new_wt = lr_min_u32(old_wt + lr_max_u32(1u, old_wt >> sh), w_cap_hard);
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
                                uint32_t g_mw = warp_max_u32(my_mw);
                                if (g_mw > mw_lim) {
                                    do_full_eval = true;
                                    uint32_t my_sum_w = 0u;
                                    if (use_warm_stack) {
                                        #pragma unroll
                                        for (uint32_t tw = 0; tw < NW; tw++) {
                                            uint32_t t = lane + (tw << 5);
                                            if (t < half_p) {
                                                uint32_t wt = lr_max_u32(1u, ((uint32_t)sg.w[t]) >> 1);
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
                                                uint32_t wt = lr_max_u32(1u, ((uint32_t)sg.w[t]) >> 1);
                                                sg.w[t] = (uint16_t)wt;
                                                my_sum_w += wt;
                                            }
                                        }
                                    }
                                    sum_w = warp_sum_u32(my_sum_w);
                                } else {
                                    sum_w = (uint32_t)((int32_t)sum_w + warp_sum_i32(my_dsum));
                                }
                                __syncwarp(FULL_MASK);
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
                                                uint32_t b = lr_ctz(bits);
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
                                            uint32_t b = lr_ctz(bits);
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
                                tot_g = warp_sum_u32((lane < (uint32_t)F.rem) ? sg_val : 0u);
                                top0_g = warp_bcast0(sg_val);
                                kth_g = warp_shfl(sg_val, (uint32_t)(F.rem - 1u));
                                bitonic_g_next = warp_shfl(sg_val, (uint32_t)F.rem);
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
                                    uint32_t g_best = warp_max_u32(my_best);
                                    uint32_t g_val = g_best >> 9;
                                    if (r == 0u) top0_g = g_val;
                                    if (g_val == 0u) {
                                        if (lane == 0u && r < 16u) sg.top_v[r] = 0u;
                                        kth_g = 0u;
                                        break;
                                    }
                                    uint32_t best_g = (g_best >> 5) & 15u;
                                    uint32_t best_lane = g_best & 31u;
                                    uint32_t best_v = warp_shfl((uint32_t)act_v[best_g], best_lane);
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
                            __syncwarp(FULL_MASK);
                            if (tot_g < sum_w) {
                                pruned_dual = true;
                                break;
                            }

                            uint32_t ub_m1 = tot_g - kth_g;
                            uint32_t round_del_cnt = 0u;
                            for (uint32_t g = 0u; g < n_groups; g++) {
                                uint32_t v = (uint32_t)act_v[g];
                                uint32_t gvk = (uint32_t)lr_max_i32(0, g_loc[g]);
                                bool del_here = (v != 0u)
                                    && gvk < kth_g
                                    && (gvk + ub_m1 < sum_w);
                                uint32_t dcnt = lr_popcnt(warp_ballot(del_here));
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
                                ? lr_min_u32(node_max_wr, 4u)
                                : node_max_wr;
                            if (wr == 0u && did_warm_r0 && !any_del && tot_g > sum_w + (sum_w >> 1) && (wr + 1u < eff_max_wr)) {
                                reset_cold_next = true;
                                best_gap = 0xFFFFFFFFu;
                                stall_cnt = 0u;
                                continue;
                            }
                            uint32_t gap = lr_fast_gap(tot_g - sum_w, sum_w);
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
                                    while (n_groups > 0u && warp_or((uint32_t)act_v[n_groups - 1u]) == 0u) {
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
                            __syncwarp(FULL_MASK);
                            bool hw_ov_w = false;
                            for (uint32_t g = 0u; g < n_groups; g++) {
                                uint32_t v = (uint32_t)act_v[g];
                                bool qual = (v != 0u) && ((uint32_t)lr_max_i32(0, g_loc[g]) >= min_g);
                                uint32_t off, cnt;
                                warp_bool_scan(qual, lane, off, cnt);
                                uint32_t base_m = (uint32_t)sg.hw_m;
                                if (base_m + cnt > 48u) {
                                    hw_ov_w = true;
                                    break;
                                }
                                if (qual) {
                                    sg.hw_g[base_m + off] = (uint32_t)lr_max_i32(0, g_loc[g]);
                                    sg.hw_v[base_m + off] = (uint16_t)v;
                                }
                                if (lane == 0u) sg.hw_m = (uint16_t)(base_m + cnt);
                                __syncwarp(FULL_MASK);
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
                                        __syncwarp(FULL_MASK);
                                        uint32_t rg_loc[2] = {0u, 0u};
                                        for (uint32_t chunk = 0; chunk < 2u; chunk++) {
                                            uint32_t j = (i + 1u) + lane + (chunk << 5);
                                            if (j < m) {
                                                uint32_t vj = (uint32_t)sg.hw_v[j];
                                                const uint32_t *mvj = masks + vj * NW;
                                                uint32_t ov_w = 0u;
                                                #pragma unroll
                                                for (uint32_t w = 0; w < NW; w++) {
                                                    uint32_t bits = sg.hw_m0[w] & mvj[w];
                                                    while (bits != 0u) {
                                                        uint32_t bb = lr_ctz(bits);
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
                                            uint32_t gb = warp_max_u32(mb);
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
                                        __syncwarp(FULL_MASK);
                                        any_del_total = true;
                                        min_deg = refresh_deg_and_min<NW, MAX_H, CountT>(
                                            sg.uncov, F.forb, coverer_bits_soa, half_p, lane, sg.deg
                                        ) >> 10;
                                        if (min_deg == 0u) pruned_dual = true;
                                    }
                                }
                            }
                        }

                        // Second-order weighted pairwise overlap (lb - 1)-core peeling (flags & 2048u)
                        if (!pruned_dual && (params.gpu_flags & 2048u) != 0u && F.rem >= 2u && (tot_g - sum_w) <= top0_g) {
                            uint32_t my_ac = 0u;
                            for (uint32_t g = 0u; g < n_groups; g++) {
                                uint32_t v = (uint32_t)act_v[g];
                                if (v != 0u && !bit_test(F.forb, v)) {
                                    my_ac += 1u;
                                }
                            }
                            uint32_t m_all = warp_sum_u32(my_ac);
                            if (m_all >= 2u && m_all <= 32u) {
                                if (lane == 0u) sg.hw_m = 0u;
                                __syncwarp(FULL_MASK);
                                for (uint32_t g = 0u; g < n_groups; g++) {
                                    uint32_t v = (uint32_t)act_v[g];
                                    bool qual = (v != 0u) && !bit_test(F.forb, v);
                                    uint32_t off, cnt;
                                    warp_bool_scan(qual, lane, off, cnt);
                                    uint32_t base_m = (uint32_t)sg.hw_m;
                                    if (qual) {
                                        sg.hw_g[base_m + off] = (uint32_t)lr_max_i32(0, g_loc[g]);
                                        sg.hw_v[base_m + off] = (uint16_t)v;
                                    }
                                    if (lane == 0u) sg.hw_m = (uint16_t)(base_m + cnt);
                                    __syncwarp(FULL_MASK);
                                }
                                sort_hw_desc(sg, m_all, lane);
                                uint32_t q_eff = lr_min_u32(m_all, (uint32_t)F.rem);
                                uint32_t p_rem2 = q_eff - 2u;
                                uint32_t my_g = (lane < m_all) ? sg.hw_g[lane] : 0u;
                                uint32_t pfx = warp_prefix_incl_u32(my_g, lane);
                                uint32_t lb = warp_min_u32((lane < m_all && pfx >= sum_w) ? (lane + 1u) : 64u);
                                if (lb > (uint32_t)F.rem || lb > m_all) {
                                    pruned_dual = true;
                                } else if (lb >= 2u) {
                                    uint32_t s0 = (p_rem2 == 0u) ? 0u : warp_shfl(pfx, p_rem2 - 1u);
                                    uint32_t g_p = (p_rem2 < m_all) ? sg.hw_g[p_rem2] : 0u;
                                    uint32_t g_p1 = (p_rem2 + 1u < m_all) ? sg.hw_g[p_rem2 + 1u] : 0u;
                                    uint32_t my_adj = 0u;
                                    for (uint32_t i = 0u; i + 1u < m_all; i++) {
                                        uint32_t vi = (uint32_t)sg.hw_v[i];
                                        uint32_t gi = sg.hw_g[i];
                                        if (lane < NW) {
                                            sg.hw_m0[lane] = masks[vi * NW + lane] & sg.uncov[lane];
                                        }
                                        __syncwarp(FULL_MASK);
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
                                                const uint32_t *mvj = masks + vj * NW;
                                                uint32_t ov_w = 0u;
                                                #pragma unroll
                                                for (uint32_t w = 0; w < NW; w++) {
                                                    uint32_t bits = sg.hw_m0[w] & mvj[w];
                                                    while (bits != 0u) {
                                                        uint32_t bb = lr_ctz(bits);
                                                        bits &= (bits - 1u);
                                                        ov_w += (uint32_t)sg.w[(w << 5) + bb];
                                                    }
                                                }
                                                compat_gt = (gi + gj + top_rem2 >= sum_w + ov_w);
                                            }
                                            if (compat_gt) my_adj |= (1u << i);
                                        }
                                        uint32_t hi_bits = warp_ballot(compat_gt);
                                        if (lane == i) my_adj |= hi_bits;
                                        __syncwarp(FULL_MASK);
                                    }
                                    uint32_t init_alive = (m_all == 32u) ? 0xFFFFFFFFu : ((1u << m_all) - 1u);
                                    uint32_t alive = init_alive;
                                    uint32_t need_deg = lb - 1u;
                                    for (;;) {
                                        bool drop = (lane < m_all) && (((alive >> lane) & 1u) != 0u)
                                            && (lr_popcnt(my_adj & alive) < need_deg);
                                        uint32_t drop_mask = warp_ballot(drop);
                                        if (drop_mask == 0u) break;
                                        alive &= ~drop_mask;
                                        if (lr_popcnt(alive) < lb) {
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
                                                    uint32_t bi = lr_ctz(pm);
                                                    pm &= (pm - 1u);
                                                    bit_set(F.forb, (uint32_t)sg.hw_v[bi]);
                                                }
                                            }
                                            __syncwarp(FULL_MASK);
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
                                    uint32_t gv = (uint32_t)lr_max_i32(0, g_loc[g]);
                                    uint32_t sc = (sizeof(CountT) == 1u)
                                        ? lr_min_u32(255u, (gv + 31u) >> 5)
                                        : lr_min_u32(65535u, gv);
                                    sg.cv[v] = (CountT)sc;
                                }
                            }
                            __syncwarp(FULL_MASK);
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
                        float total_lb = warp_sum_f32(my_lb);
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
                                sc = 4096u - lr_min_u32(4096u, (uint32_t)sg.w[t]);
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
                    uint32_t g_branch = warp_min_u32(best_branch);
                    uint32_t chosen_bt = g_branch & 1023u;
                    if (lane == 0u) {
                        F.branch_t = (uint16_t)chosen_bt;
                        F.cand_pos = 0u;
                        F.sib_len = 0u;
                        F.sib_slack = 0u;
                    }
                    __syncwarp(FULL_MASK);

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
                            g_next = warp_max_u32(my_gn);
                        }
                        if (lane == 0u) sg.hw_m = 0u;
                        __syncwarp(FULL_MASK);
                        const bool sib_wt_order = (params.gpu_flags & 262144u) != 0u;
                        const uint32_t bt_w = chosen_bt >> 5;
                        const uint32_t bt_b = chosen_bt & 31u;
                        const uint32_t *ms_bt = masks_soa + bt_w * MAX_H;
                        for (uint32_t g = 0u; g < n_groups; g++) {
                            uint32_t v = (uint32_t)act_v[g];
                            bool is_cov = (v != 0u)
                                && !bit_test(F.forb, v)
                                && (((ms_bt[v] >> bt_b) & 1u) != 0u);
                            uint32_t off, cnt;
                            warp_bool_scan(is_cov, lane, off, cnt);
                            uint32_t base_m = (uint32_t)sg.hw_m;
                            if (is_cov && (base_m + off) < 8u) {
                                uint32_t gv = (uint32_t)lr_max_i32(0, g_loc[g]);
                                uint32_t drop_s = (gv > g_next) ? lr_min_u32(65535u, gv - g_next) : 0u;
                                uint32_t key_s = gv;
                                if (!sib_wt_order) {
                                    uint32_t cvu = 0u;
                                    #pragma unroll
                                    for (uint32_t w = 0; w < NW; w++) {
                                        if (uc[w] != 0u) cvu += lr_popcnt(masks_soa[w * MAX_H + v] & uc[w]);
                                    }
                                    key_s = cvu;
                                }
                                F.sib_v[base_m + off] = (uint16_t)v;
                                F.sib_drop[base_m + off] = (uint16_t)drop_s;
                                sg.hw_g[base_m + off] = key_s;
                            }
                            if (lane == 0u) sg.hw_m = (uint16_t)lr_min_u32(8u, base_m + cnt);
                            __syncwarp(FULL_MASK);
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
                        __syncwarp(FULL_MASK);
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
                    __syncwarp(FULL_MASK);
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
                chosen_v = warp_bcast0(chosen_v);
                chosen_drop = warp_bcast0(chosen_drop);
                next_cand_pos = warp_bcast0(next_cand_pos);
            } else if (bt == 0xFFFEu) {
                uint32_t start_v = (uint32_t)F.cand_pos;
                uint32_t best_v = 0xFFFFFFFFu;
                for (uint32_t v = start_v + lane; v <= half_p; v += 32u) {
                    if (!bit_test(F.forb, v)) {
                        if (v < best_v) best_v = v;
                        break;
                    }
                }
                uint32_t g_v = warp_min_u32(best_v);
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
                                const uint32_t *mv = masks + v * NW;
                                #pragma unroll
                                for (uint32_t w = 0; w < NW; w++) {
                                    cv_v += lr_popcnt(mv[w] & sg.uncov[w]);
                                }
                            } else {
                                cv_v = (uint32_t)sg.cv[v];
                            }
                        }
                        bool la_prune = allowed && (F.have_cap != 0u)
                            && (F.need > cv_v)
                            && ((F.need - cv_v) > F.top_ub_m1);
                        if (warp_any(la_prune)) {
                            uint32_t w_del = la_prune ? (v >> 5) : 0xFFFFu;
                            uint32_t b_del = la_prune ? (1u << (v & 31u)) : 0u;
                            #pragma unroll
                            for (uint32_t w = 0; w < NW; w++) {
                                uint32_t dw = warp_or((w_del == w) ? b_del : 0u);
                                if (lane == 0u && dw != 0u) F.forb[w] |= dw;
                            }
                            __syncwarp(FULL_MASK);
                        }
                        if (allowed && !la_prune) {
                            uint32_t key = (cv_v << 10) | v;
                            if (key > my_best) my_best = key;
                        }
                    }
                    uint32_t g_best = warp_max_u32(my_best);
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
                                const uint32_t *mv = masks + v * NW;
                                #pragma unroll
                                for (uint32_t w = 0; w < NW; w++) {
                                    cv_v += lr_popcnt(mv[w] & sg.uncov[w]);
                                }
                            } else {
                                cv_v = (uint32_t)sg.cv[v];
                            }
                        }
                        bool la_prune = allowed && (F.have_cap != 0u)
                            && (F.need > cv_v)
                            && ((F.need - cv_v) > F.top_ub_m1);
                        uint32_t ok_idx = (allowed && !la_prune) ? idx : 0xFFFFFFFFu;
                        uint32_t first_ok = warp_min_u32(ok_idx);
                        bool do_del = la_prune && (idx < first_ok);
                        if (warp_any(do_del)) {
                            uint32_t w_del = do_del ? (v >> 5) : 0xFFFFu;
                            uint32_t b_del = do_del ? (1u << (v & 31u)) : 0u;
                            #pragma unroll
                            for (uint32_t w = 0; w < NW; w++) {
                                uint32_t dw = warp_or((w_del == w) ? b_del : 0u);
                                if (lane == 0u && dw != 0u) F.forb[w] |= dw;
                            }
                        }
                        __syncwarp(FULL_MASK);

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
            StackFrame<NW> &C = sg.stack[csp];
            if (lane < NW) {
                uint32_t m_w = masks[chosen_v * NW + lane];
                C.covered[lane] = F.covered[lane] | m_w;
                C.forb[lane] = F.forb[lane];
            }
            __syncwarp(FULL_MASK);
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
            __syncwarp(FULL_MASK);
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
        if (local_nodes != 0ull) {
            atomicAdd(reinterpret_cast<unsigned long long *>(&ctrl[4]), (unsigned long long)local_nodes);
        }
        if (local_prunes != 0ull) {
            atomicAdd(reinterpret_cast<unsigned long long *>(&ctrl[6]), (unsigned long long)local_prunes);
        }
    }
}

// ---------------- Sparse Fast Warp-Cooperative DFS Kernel ----------------

#if !LR_CUDA_SIB_IN_SMEM
__device__ __forceinline__ uint32_t stk_get(const uint32_t (&arr)[MAX_STACK - 1], int idx) {
    uint32_t out = arr[0];
    #pragma unroll
    for (int i = 1; i < (int)(MAX_STACK - 1); i++) {
        if (i == idx) out = arr[i];
    }
    return out;
}

__device__ __forceinline__ void stk_set(uint32_t (&arr)[MAX_STACK - 1], int idx, uint32_t v) {
    #pragma unroll
    for (int i = 0; i < (int)(MAX_STACK - 1); i++) {
        if (i == idx) arr[i] = v;
    }
}
#endif

template<uint32_t NW, uint32_t MAX_H, bool LOGC>
__device__ __forceinline__ uint32_t refresh_min_deg_only(
    const uint32_t *uc,
    const uint32_t *forb,
    const uint32_t * __restrict__ coverer_bits_soa,
    uint32_t half_p,
    uint32_t lane,
    uint32_t early_deg,
    const LcTabs &lc
) {
    if (LOGC) {
        // packed = (deg << 20) | (tie << 10) | log time; tie = log time (LR_LC_TIEPOS) or raw time.
        uint32_t best_packed = 0xFFFFFFFFu;
        #pragma unroll 1
        for (uint32_t k = 0u; k < NW; k++) {
            uint32_t uk = uc[k];
            if (uk == 0u) continue;
            uint32_t t = lane + (k << 5);
            if (t < half_p && ((uk >> lane) & 1u) != 0u) {
                uint32_t o = t + half_p - 1u;
                uint32_t d = 0u;
                #pragma unroll
                for (uint32_t w = 0u; w < NW; w++) {
                    uint32_t valid_v = full_word(half_p + 1u, w);
                    if (w == 0u) valid_v &= ~1u;
                    uint32_t nfw = valid_v & ~forb[w];
                    if (nfw != 0u) {
                        d += lr_popcnt(lr_ldg(&lc.ld[o + (w << 5)]) & nfw);
                    }
                }
                uint32_t dc = lr_min_u32(d, 255u);
                uint32_t tie = LR_LC_TIEPOS ? t : (uint32_t)lr_ldg(&lc.ex[t]);
                uint32_t pk = (dc << 20) | (tie << 10) | t;
                if (pk < best_packed) best_packed = pk;
            }
            if (early_deg != 0u && warp_any((best_packed >> 20) <= early_deg)) {
                break;
            }
        }
        uint32_t r = warp_min_u32(best_packed);
        return ((r >> 20) << 10) | (r & 1023u);
    }
    uint32_t best_packed = 0xFFFFFFFFu;
    #pragma unroll 1
    for (uint32_t k = 0u; k < NW; k++) {
        uint32_t uk = uc[k];
        if (uk == 0u) continue;
        uint32_t t = lane + (k << 5);
        if (t < half_p && ((uk >> lane) & 1u) != 0u) {
            uint32_t d = 0u;
            #pragma unroll
            for (uint32_t w = 0u; w < NW; w++) {
                uint32_t valid_v = full_word(half_p + 1u, w);
                if (w == 0u) valid_v &= ~1u;
                uint32_t nfw = valid_v & ~forb[w];
                if (nfw != 0u) {
                    d += lr_popcnt(lr_ldg(&coverer_bits_soa[w * MAX_H + t]) & nfw);
                }
            }
            uint32_t dc = lr_min_u32(d, 255u);
            uint32_t pk = (dc << 10) | t;
            if (pk < best_packed) best_packed = pk;
        }
        if (early_deg != 0u && warp_any((best_packed >> 10) <= early_deg)) {
            return warp_min_u32(best_packed);
        }
    }
    return warp_min_u32(best_packed);
}

template<bool NEGATE, uint32_t MAX_H, bool LOGC>
__device__ __forceinline__ void sparse_add_coverers_soa(
    uint32_t n_ch,
    const uint32_t *ch_pack,
    const uint16_t * __restrict__ coverers_soa,
    uint32_t max_cov_deg,
    uint32_t cov_uniform_deg,
    uint32_t lane,
    int32_t *g_arr,
    const LcTabs &lc,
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
                uint32_t l0 = (uint32_t)lr_ldg(&lc.L[pos + 0u]);
                uint32_t l1 = (uint32_t)lr_ldg(&lc.L[pos + 1u]);
                uint32_t l2 = (uint32_t)lr_ldg(&lc.L[pos + 2u]);
                uint32_t l3 = (uint32_t)lr_ldg(&lc.L[pos + 3u]);
                if (act) {
                    atomicAdd(&g_arr[lc_coverer(l0, nj, half_p)], dwt);
                    atomicAdd(&g_arr[lc_coverer(l1, nj, half_p)], dwt);
                    atomicAdd(&g_arr[lc_coverer(l2, nj, half_p)], dwt);
                    atomicAdd(&g_arr[lc_coverer(l3, nj, half_p)], dwt);
                }
            }
            for (; pos < max_cov_deg; pos++) {
                uint32_t l0 = (uint32_t)lr_ldg(&lc.L[pos]);
                if (act) {
                    atomicAdd(&g_arr[lc_coverer(l0, nj, half_p)], dwt);
                }
            }
        }
        __syncwarp(FULL_MASK);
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
                    uint32_t v0 = (uint32_t)lr_ldg(&coverers_soa[(pos + 0u) * MAX_H + t]);
                    uint32_t v1 = (uint32_t)lr_ldg(&coverers_soa[(pos + 1u) * MAX_H + t]);
                    uint32_t v2 = (uint32_t)lr_ldg(&coverers_soa[(pos + 2u) * MAX_H + t]);
                    uint32_t v3 = (uint32_t)lr_ldg(&coverers_soa[(pos + 3u) * MAX_H + t]);
                    atomicAdd(&g_arr[v0], dwt);
                    atomicAdd(&g_arr[v1], dwt);
                    atomicAdd(&g_arr[v2], dwt);
                    atomicAdd(&g_arr[v3], dwt);
                }
            }
            for (; pos < max_cov_deg; pos++) {
                if (act) {
                    uint32_t v = (uint32_t)lr_ldg(&coverers_soa[pos * MAX_H + t]);
                    atomicAdd(&g_arr[v], dwt);
                }
            }
        } else {
            for (uint32_t pos = 0u; pos < max_cov_deg; pos++) {
                if (act) {
                    uint32_t v = (uint32_t)lr_ldg(&coverers_soa[pos * MAX_H + t]);
                    if (v != 0u) {
                        atomicAdd(&g_arr[v], dwt);
                    }
                }
            }
        }
    }
    __syncwarp(FULL_MASK);
}

template<bool NEGATE, uint32_t MAX_H, bool LOGC>
__device__ __noinline__ void flush_ch_pack_rare(
    uint32_t &n_ch,
    const uint32_t *ch_pack,
    const uint16_t * __restrict__ coverers_soa,
    uint32_t max_cov_deg,
    uint32_t cov_uniform_deg,
    uint32_t lane,
    int32_t *g_arr,
    const LcTabs &lc,
    uint32_t half_p
) {
    __syncwarp(FULL_MASK);
    sparse_add_coverers_soa<NEGATE, MAX_H, LOGC>(n_ch, ch_pack, coverers_soa, max_cov_deg, cov_uniform_deg, lane, g_arr, lc, half_p);
    n_ch = 0u;
}

template<uint32_t NW>
__device__ __forceinline__ uint32_t init_alive_w(
    const uint32_t *cur_forb,
    uint32_t half_p,
    uint32_t lane,
    uint32_t *alive_w
) {
    uint32_t av = 0u;
    if (lane < NW) {
        uint32_t valid_v = full_word(half_p + 1u, lane);
        if (lane == 0u) valid_v &= ~1u;
        av = valid_v & ~cur_forb[lane];
        alive_w[lane] = av;
    }
    uint32_t na = warp_sum_u32(lr_popcnt(av));
    __syncwarp(FULL_MASK);
    return na;
}

template<uint32_t NW>
__device__ __forceinline__ void flush_alive_to_forb(
    const uint32_t *alive_w,
    uint32_t half_p,
    uint32_t lane,
    uint32_t *cur_forb
) {
    if (lane < NW) {
        uint32_t valid_v = full_word(half_p + 1u, lane);
        if (lane == 0u) valid_v &= ~1u;
        cur_forb[lane] |= (~alive_w[lane] & valid_v);
    }
    __syncwarp(FULL_MASK);
}

template<uint32_t NW, uint32_t MAX_H, bool LOGC>
__device__ __forceinline__ void extract_top_rem_sparse(
    const uint32_t *alive_w,
    const int32_t *g_arr,
    uint32_t rem,
    uint32_t sum_w,
    bool write_top_v,
    uint32_t lane,
    FastSgScratch<NW, MAX_H> &sg,
    uint32_t &tot_g_out,
    uint32_t &kth_g_out,
    uint32_t &g_next_out,
    uint32_t &min_g_out,
    const LcTabs &lc
) {
    uint32_t b1 = 0u;
    uint32_t b2 = 0u;
    uint32_t my_min_g = 0xFFFFFFFFu;
    #pragma unroll
    for (uint32_t k = 0u; k < NW; k++) {
        uint32_t av = alive_w[k];
        if (av == 0u) continue;
        if (((av >> lane) & 1u) != 0u) {
            uint32_t v = (k << 5) + lane;
            int32_t gv = g_arr[v];
            uint32_t gvu = (uint32_t)lr_max_i32(0, gv);
            if (gvu < my_min_g) my_min_g = gvu;
            if (gv > 0) {
                uint32_t key = (gvu << 10) | ((LOGC && !LR_LC_TIEPOS) ? lc_raw_speed(lc, v) : v);
                if (key > b1) {
                    b2 = b1;
                    b1 = key;
                } else if (key > b2) {
                    b2 = key;
                }
            }
        }
    }
    uint32_t used_k = 0u;
    uint32_t lane_wins = 0u;
    uint32_t tot_g = 0u;
    uint32_t kth_g = 0u;
    for (uint32_t r = 0u; r < rem; r++) {
        uint32_t g_best = warp_max_u32(b1);
        uint32_t g_val = g_best >> 10;
        if (g_val == 0u) {
            if (write_top_v && lane == 0u && r < 12u) sg.top_v[r] = 0u;
            kth_g = 0u;
            break;
        }
        uint32_t best_v = g_best & 1023u;
        if (LOGC && !LR_LC_TIEPOS) best_v = (uint32_t)lr_ldg(&lc.lg[best_v]) + 1u;
        uint32_t best_k = best_v >> 5;
        uint32_t best_lane = best_v & 31u;
        if (write_top_v && lane == 0u && r < 12u) {
            sg.top_v[r] = (uint16_t)best_v;
        }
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
            b2 = 0u;
        }
        bool need_refill = i_won && (lane_wins >= 2u);
        if (warp_any(need_refill)) {
            if (need_refill) {
                uint32_t nb1 = 0u;
                uint32_t nb2 = 0u;
                #pragma unroll
                for (uint32_t k = 0u; k < NW; k++) {
                    uint32_t av = alive_w[k];
                    if (av == 0u || ((used_k >> k) & 1u) != 0u) continue;
                    if (((av >> lane) & 1u) != 0u) {
                        uint32_t v = (k << 5) + lane;
                        int32_t gv = g_arr[v];
                        if (gv > 0) {
                            uint32_t key = ((uint32_t)gv << 10) | ((LOGC && !LR_LC_TIEPOS) ? lc_raw_speed(lc, v) : v);
                            if (key > nb1) {
                                nb2 = nb1;
                                nb1 = key;
                            } else if (key > nb2) {
                                nb2 = key;
                            }
                        }
                    }
                }
                b1 = nb1;
                b2 = nb2;
                lane_wins = 0u;
            }
        }
    }
    tot_g_out = tot_g;
    kth_g_out = kth_g;
    g_next_out = warp_max_u32(b1) >> 10;
    min_g_out = warp_min_u32(my_min_g);
}

template<uint32_t NW, uint32_t MAX_H, bool LOGC>
__device__ __noinline__ void fast_rem2_solve(
    const GpuParams &params,
    const uint32_t * __restrict__ masks,
    const uint32_t * __restrict__ coverer_bits,
    const uint16_t * __restrict__ coverers_flat,
    const uint32_t * __restrict__ coverers_off,
    GpuLeaf * __restrict__ leaves_out,
    uint32_t * __restrict__ ctrl,
    const uint16_t * __restrict__ o3_rfwd,
    const uint16_t * __restrict__ o3_rinv,
    FastSgScratch<NW, MAX_H> &sg,
    uint32_t chosen_bt,
    uint32_t depth,
    uint32_t lane,
    const LcTabs &lc
) {
    uint32_t *cur_forb = sg.cur_forb;
    uint32_t avail_lane = 0u;
    uint32_t saved_forb = 0u;
    if (lane < NW) {
        uint32_t valid_v = full_word(params.half_p + 1u, lane);
        if (lane == 0u) valid_v &= ~1u;
        saved_forb = cur_forb[lane];
        avail_lane = valid_v & ~saved_forb;
    }
    const uint32_t half_p = params.half_p;
    uint32_t off0 = LOGC ? 0u : lr_ldg(&coverers_off[chosen_bt]);
    uint32_t off1 = LOGC ? params.max_cov_deg : lr_ldg(&coverers_off[chosen_bt + 1u]);
    const uint32_t nj_bt = half_p - chosen_bt;
    for (uint32_t cidx = off0; cidx < off1; cidx++) {
        uint32_t u = LOGC ? lc_coverer((uint32_t)lr_ldg(&lc.L[cidx]), nj_bt, half_p) : (uint32_t)lr_ldg(&coverers_flat[cidx]);
        if (bit_test(cur_forb, u)) continue;
        uint32_t cand2 = avail_lane;
        if (lane == (u >> 5)) {
            avail_lane &= ~(1u << (u & 31u));
        }
        const uint32_t * __restrict__ mu = masks + u * NW;
        #pragma unroll
        for (uint32_t tw = 0u; tw < NW; tw++) {
            uint32_t bits = sg.uc[tw] & ~(LOGC ? lc_word(lc, u, half_p, tw) : lr_ldg(&mu[tw]));
            uint32_t base_t = tw << 5;
            while (bits != 0u) {
                uint32_t b = lr_ctz(bits);
                bits &= (bits - 1u);
                if (lane < NW) {
                    cand2 &= LOGC ? lc_word(lc, base_t + b, half_p, lane) : lr_ldg(&coverer_bits[(base_t + b) * NW + lane]);
                }
                if (warp_or(cand2) == 0u) break;
            }
            if (warp_or(cand2) == 0u) break;
        }
        if (warp_or(cand2) != 0u) {
            if (sg.rho > 0u) {
                if (lane < NW) {
                    cur_forb[lane] = ~cand2;
                }
                __syncwarp(FULL_MASK);
                if (LOGC) {
                    apply_o3_forb_lc<NW>(u, (uint32_t)sg.rho, half_p, params.o3_len, lc, lane, cur_forb);
                } else {
                    apply_o3_forb<NW>(u, (uint32_t)sg.rho, params.p, params.half_p, params.p_barrett, o3_rfwd, o3_rinv, lane, cur_forb);
                }
                if (lane < NW) {
                    cand2 = ~cur_forb[lane];
                    cur_forb[lane] = saved_forb;
                }
                __syncwarp(FULL_MASK);
            }
            uint32_t my_cnt = lr_popcnt(cand2);
            uint32_t my_off = warp_prefix_excl_u32(my_cnt, lane);
            uint32_t tot_cnt = warp_shfl(my_off + my_cnt, 31u);
            if (tot_cnt != 0u) {
                if (lane == 0u) {
                    sg.acc[depth] = (uint16_t)(LOGC ? lc_raw_speed(lc, u) : u);
                }
                uint32_t base_idx = 0u;
                if (lane == 0u) base_idx = atomicAdd(&ctrl[1], tot_cnt);
                base_idx = warp_bcast0(base_idx);
                __syncwarp(FULL_MASK);
                uint32_t lidx = base_idx + my_off;
                uint32_t base_v = lane << 5;
                while (cand2 != 0u) {
                    uint32_t b = lr_ctz(cand2);
                    cand2 &= (cand2 - 1u);
                    emit_leaf_at(sg.acc, params.n, LOGC ? lc_raw_speed(lc, base_v + b) : (base_v + b), depth + 1u, lidx, params.max_leaves, leaves_out);
                    lidx += 1u;
                }
                __syncwarp(FULL_MASK);
            }
        }
    }
}

template<uint32_t NW, uint32_t MAX_H, bool LOGC>
__device__ void cover_dfs_fast_impl(
    const GpuParams &params,
    const uint32_t * __restrict__ masks,
    const uint32_t * __restrict__ coverer_bits,
    const uint16_t * __restrict__ coverers_flat,
    const uint32_t * __restrict__ coverers_off,
    const PackedWorkItem<NW> * __restrict__ items,
    PackedWorkItem<NW> * __restrict__ overflow_out,
    GpuLeaf * __restrict__ leaves_out,
    uint32_t * __restrict__ ctrl,
    const uint16_t * __restrict__ o3_rfwd,
    const uint16_t * __restrict__ o3_rinv,
    const uint16_t * __restrict__ inv_mod_p,
    const uint32_t * __restrict__ coverer_bits_soa,
    const uint32_t * __restrict__ masks_soa,
    const uint16_t * __restrict__ coverers_soa,
    FastSgScratch<NW, MAX_H> &sg,
    uint32_t lane,
    const LcTabs &lc
) {
    uint64_t local_nodes = 0ull;
    uint64_t local_prunes = 0ull;
    const uint32_t tot_warps = gridDim.x * (blockDim.x >> 5);
#if !LR_CUDA_SIB_IN_SMEM
    uint32_t stk_sib_vd[MAX_STACK - 1];
#endif

    for (;;) {
        uint32_t item_idx = 0u;
        if (lane == 0u) {
            item_idx = atomicAdd(&ctrl[0], 1u);
        }
        item_idx = warp_bcast0(item_idx);
        if (item_idx >= params.num_items) {
            if (lane == 0u) {
                atomicAdd(&ctrl[3], 1u);
            }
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
                if (j < params.half_p) {
                    uint32_t et = (uint32_t)lr_ldg(&lc.ex[j]) - 1u;
                    cb = ((items[item_idx].covered[et >> 5] >> (et & 31u)) & 1u) != 0u;
                }
                if (j >= 1u && j <= params.half_p) {
                    uint32_t ev = (uint32_t)lr_ldg(&lc.ex[j - 1u]);
                    fb = ((items[item_idx].forb[ev >> 5] >> (ev & 31u)) & 1u) != 0u;
                }
                uint32_t cw = warp_ballot(cb);
                uint32_t fw = warp_ballot(fb);
                if (lane == k) {
                    my_c = cw;
                    my_f = fw;
                }
            }
            if (lane < NW) {
                sg.cur_cov[lane] = my_c;
                sg.cur_forb[lane] = my_f;
                sg.stk_cov[0][lane] = my_c;
                sg.stk_forb[0][lane] = my_f;
            }
        } else if (lane < NW) {
            uint32_t rc = (lane < params.nw32) ? items[item_idx].covered[lane] : 0u;
            uint32_t rf = (lane < params.cov_nw32) ? items[item_idx].forb[lane] : 0u;
            sg.cur_cov[lane] = rc;
            sg.cur_forb[lane] = rf;
            sg.stk_cov[0][lane] = rc;
            sg.stk_forb[0][lane] = rf;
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
            sg.meta[0].rem = (uint8_t)items[item_idx].rem;
            sg.meta[0].depth = (uint8_t)items[item_idx].depth;
            uint16_t in_bt = items[item_idx].branch_t;
            if (LOGC && in_bt < 0xFFFEu && (uint32_t)in_bt < params.half_p) {
                in_bt = lr_ldg(&lc.lg[(uint32_t)in_bt + 1u]);
            }
            sg.meta[0].branch_t = in_bt;
            sg.meta[0].cand_pos = items[item_idx].cand_pos;
            sg.meta[0].sib_len = 0u;
            sg.meta[0].sib_slack = 0u;
        }
        __syncwarp(FULL_MASK);
        const bool use_o4 = !LOGC && ((params.gpu_flags & 128u) != 0u)
            && (params.p != 0u)
            && (sg.sigma != 0u)
            && (sg.sigma != 0xFFFFu)
            && (sg.t1 != 0xFFFFu);
        const bool use_o5 = !LOGC && ((params.gpu_flags & 8388608u) != 0u)
            && (params.p != 0u)
            && (sg.tau != 0u)
            && (sg.tau != 0xFFFFu)
            && (sg.t2 != 0xFFFFu);
        bool o4_mask_built = false;
        bool o5_mask_built = false;

        int sp = 0;
        uint32_t iters = 0u;
        bool w_warm = false;
        uint32_t alive_na = 0u;
        bool inh_ready = false;
        bool inh_o3_dirty = false;
        uint32_t inh_sum_w = 0u;
        uint32_t inh_tot_g = 0u;
        uint32_t inh_kth_g = 0u;
        uint32_t inh_g_next = 0u;

        while (sp >= 0) {
            FastFrameMeta &F = sg.meta[sp];
            uint32_t *cur_cov = sg.cur_cov;
            uint32_t *cur_forb = sg.cur_forb;
            const bool fresh = (F.branch_t == 0xFFFFu);

            if (fresh) {
                uint32_t do_spill_u = 0u;
                if (lane == 0u) {
                    bool spill = (iters >= params.step_budget) || (sp >= (int)(MAX_STACK - 1u) && F.rem >= 2u);
                    bool tight = (params.max_leaves < 4096u || params.max_overflow < 256u);
                    if (!spill && (tight || (iters & 15u) == 0u)) {
                        uint32_t cur_leaves = global_load_relaxed_u32(&ctrl[1]);
                        uint32_t cur_ov = global_load_relaxed_u32(&ctrl[2]);
                        uint32_t leaf_margin = (params.max_leaves >= 4096u) ? 1024u : 0u;
                        uint32_t ov_margin = (params.max_overflow >= 256u) ? 64u : 0u;
                        if (cur_leaves + leaf_margin >= params.max_leaves
                            || cur_ov + ov_margin >= params.max_overflow) {
                            spill = true;
                        }
                        if (!spill && ((params.gpu_flags & 536870912u) != 0u) && params.num_items >= 2048u && iters >= 96u) {
                            uint32_t cur_claimed = global_load_relaxed_u32(&ctrl[0]);
                            if (cur_claimed >= params.num_items) {
                                uint32_t done_w = global_load_relaxed_u32(&ctrl[3]);
                                if ((done_w << 2) >= tot_warps) {
                                    spill = true;
                                }
                            }
                        }
                    }
                    do_spill_u = spill ? 1u : 0u;
                }
                do_spill_u = warp_bcast0(do_spill_u);
                if (do_spill_u != 0u) {
                    uint32_t base_ov = 0u;
                    if (lane == 0u) {
                        uint32_t live_cnt = 0u;
                        for (int k = 0; k <= sp; k++) {
                            if (sg.meta[k].sib_len > 0u && sg.meta[k].cand_pos >= (uint16_t)sg.meta[k].sib_len) {
                                continue;
                            }
                            live_cnt += 1u;
                        }
                        if (live_cnt > 0u) {
                            base_ov = atomicAdd(&ctrl[2], live_cnt);
                        }
                    }
                    base_ov = warp_bcast0(base_ov);
                    uint32_t out_i = 0u;
                    for (int k = 0; k <= sp; k++) {
                        if (sg.meta[k].sib_len > 0u && sg.meta[k].cand_pos >= (uint16_t)sg.meta[k].sib_len) {
                            continue;
                        }
                        uint32_t dst = base_ov + out_i;
                        out_i += 1u;
                        if (LOGC) {
                            // log -> raw: raw time bit t <- log bit log[t+1]; raw speed v <- position log[v]+1.
                            const uint32_t *lcb = (k == sp) ? sg.cur_cov : sg.stk_cov[k];
                            const uint32_t *lfb = (k == sp) ? sg.cur_forb : sg.stk_forb[k];
                            uint32_t my_rc = 0u;
                            uint32_t my_rf = 0u;
                            #pragma unroll
                            for (uint32_t w = 0u; w < NW; w++) {
                                uint32_t t = (w << 5) + lane;
                                bool cb = false;
                                bool fb = false;
                                if (t < params.half_p) {
                                    uint32_t jc = (uint32_t)lr_ldg(&lc.lg[t + 1u]);
                                    cb = ((lcb[jc >> 5] >> (jc & 31u)) & 1u) != 0u;
                                }
                                if (t >= 1u && t <= params.half_p) {
                                    uint32_t jf = (uint32_t)lr_ldg(&lc.lg[t]) + 1u;
                                    fb = ((lfb[jf >> 5] >> (jf & 31u)) & 1u) != 0u;
                                }
                                uint32_t cw = warp_ballot(cb);
                                uint32_t fw = warp_ballot(fb);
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
                                overflow_out[dst].covered[lane] = (k == sp) ? sg.cur_cov[lane] : sg.stk_cov[k][lane];
                                overflow_out[dst].forb[lane] = (k == sp) ? sg.cur_forb[lane] : sg.stk_forb[k][lane];
                            }
                            if (lane < 22u) {
                                uint32_t kd = (uint32_t)sg.meta[k].depth;
                                overflow_out[dst].acc[lane] = (lane < kd) ? sg.acc[lane] : 0u;
                            }
                            if (lane == 0u) {
                                overflow_out[dst].tau = sg.tau;
                                overflow_out[dst].t2 = sg.t2;
                                overflow_out[dst].rem = (uint16_t)sg.meta[k].rem;
                                overflow_out[dst].depth = (uint16_t)sg.meta[k].depth;
                                overflow_out[dst].branch_t = 0xFFFFu;
                                overflow_out[dst].cand_pos = 0u;
                                overflow_out[dst].rho = sg.rho;
                                overflow_out[dst].sigma = sg.sigma;
                                overflow_out[dst].t1 = sg.t1;
                                overflow_out[dst]._pad = 0u;
                            }
                        }
                    }
                    __syncwarp(FULL_MASK);
                    sp = -1;
                    break;
                }

                if (lane == 0u) local_nodes += 1ull;
                iters += 1u;

                bool pre_r0_ok = false;
                bool pre_r0_del = false;
                bool pre_prune_node = false;
                bool forced_in_up = false;
                uint32_t pre_sum_w = 0u;
                uint32_t pre_tot_g = 0u;
                uint32_t pre_kth_g = 0u;
                uint32_t pre_g_next = 0u;

                if (inh_ready && (uint32_t)F.rem >= params.wgain_min_rem && F.rem >= 2u) {
                    bool was_o3_dirty = inh_o3_dirty;
                    inh_ready = false;
                    inh_o3_dirty = false;
                    uint32_t uk_lane = 0u;
                    if (lane < NW) {
                        uk_lane = (lane < params.nw32) ? (full_word(params.half_p, lane) & ~cur_cov[lane]) : 0u;
                        sg.uc[lane] = uk_lane;
                    }
                    bool pre_any_uc = (warp_or(uk_lane) != 0u);
                    __syncwarp(FULL_MASK);
                    if (pre_any_uc) {
                        alive_na = init_alive_w<NW>(cur_forb, params.half_p, lane, sg.alive_w);
                        if (alive_na < (uint32_t)F.rem) {
                            pre_prune_node = true;
                        } else {
                            pre_sum_w = inh_sum_w;
                            if (was_o3_dirty) {
                                uint32_t dummy_min_g = 0u;
                                extract_top_rem_sparse<NW, MAX_H, LOGC>(
                                    sg.alive_w, sg.g, (uint32_t)F.rem, pre_sum_w, true, lane, sg,
                                    pre_tot_g, pre_kth_g, pre_g_next, dummy_min_g, lc
                                );
                                __syncwarp(FULL_MASK);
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
                                    uint32_t av = sg.alive_w[k];
                                    if (av == 0u) continue;
                                    bool live = ((av >> lane) & 1u) != 0u;
                                    uint32_t gvk = live ? (uint32_t)lr_max_i32(0, sg.g[(k << 5) + lane]) : 0u;
                                    bool del_here = live && gvk < pre_kth_g && (gvk + ub_m1 < pre_sum_w);
                                    uint32_t dmask = warp_ballot(del_here);
                                    if (dmask != 0u) {
                                        if (lane == 0u) sg.alive_w[k] = av & ~dmask;
                                        pre_del_tot += lr_popcnt(dmask);
                                    }
                                }
                                __syncwarp(FULL_MASK);
                                if (pre_del_tot != 0u) {
                                    pre_r0_del = true;
                                    alive_na = (alive_na > pre_del_tot) ? (alive_na - pre_del_tot) : 0u;
                                    if (alive_na < (uint32_t)F.rem) {
                                        pre_prune_node = true;
                                    } else {
                                        flush_alive_to_forb<NW>(sg.alive_w, params.half_p, lane, cur_forb);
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

                if (!pre_r0_ok && !pre_prune_node && w_warm && ((params.gpu_flags & 4096u) != 0u) && (uint32_t)F.rem >= params.wgain_min_rem && F.rem >= 2u) {
                    bool pre_any_uc = false;
                    uint32_t my_pre_sum = 0u;
                    uint32_t n_pre_ch = 0u;
                    #pragma unroll
                    for (uint32_t k = 0u; k < NW; k++) {
                        sg.g[lane + (k << 5)] = 0;
                    }
                    __syncwarp(FULL_MASK);
                    #pragma unroll
                    for (uint32_t k = 0u; k < NW; k++) {
                        uint32_t ukw = (k < params.nw32) ? (full_word(params.half_p, k) & ~cur_cov[k]) : 0u;
                        if (lane == 0u) sg.uc[k] = ukw;
                        uint32_t t = lane + (k << 5);
                        bool is_uc = (t < params.half_p) && (((ukw >> lane) & 1u) != 0u);
                        if (ukw != 0u) pre_any_uc = true;
                        uint32_t wt = is_uc ? lr_max_u32(1u, (uint32_t)sg.w[t]) : 0u;
                        if (is_uc) {
                            sg.w[t] = (uint8_t)wt;
                            my_pre_sum += wt;
                        }
                        uint32_t off, cnt;
                        warp_bool_scan(is_uc, lane, off, cnt);
                        if (is_uc) {
                            sg.u.ch_pack[n_pre_ch + off] = (wt << 16) | t;
                        }
                        n_pre_ch += cnt;
                        if (n_pre_ch > FastSgScratch<NW, MAX_H>::CH_CAP - 32u) {
                            flush_ch_pack_rare<false, MAX_H, LOGC>(n_pre_ch, sg.u.ch_pack, coverers_soa, params.max_cov_deg, params.cov_uniform_deg, lane, sg.g, lc, params.half_p);
                        }
                    }
                    __syncwarp(FULL_MASK);
                    if (pre_any_uc) {
                        pre_sum_w = warp_sum_u32(my_pre_sum);
                        alive_na = init_alive_w<NW>(cur_forb, params.half_p, lane, sg.alive_w);
                        if (alive_na < (uint32_t)F.rem) {
                            pre_prune_node = true;
                        } else {
                            if (n_pre_ch > 0u) {
                                sparse_add_coverers_soa<false, MAX_H, LOGC>(n_pre_ch, sg.u.ch_pack, coverers_soa, params.max_cov_deg, params.cov_uniform_deg, lane, sg.g, lc, params.half_p);
                            }
                            uint32_t pre_min_g = 0u;
                            extract_top_rem_sparse<NW, MAX_H, LOGC>(
                                sg.alive_w, sg.g, (uint32_t)F.rem, pre_sum_w, true, lane, sg,
                                pre_tot_g, pre_kth_g, pre_g_next, pre_min_g, lc
                            );
                            __syncwarp(FULL_MASK);
                            if (pre_tot_g < pre_sum_w) {
                                pre_prune_node = true;
                            } else {
                                uint32_t ub_m1 = pre_tot_g - pre_kth_g;
                                uint32_t pre_del_tot = 0u;
                                if (pre_min_g < pre_kth_g && (pre_min_g + ub_m1 < pre_sum_w)) {
                                    #pragma unroll
                                    for (uint32_t k = 0u; k < NW; k++) {
                                        uint32_t av = sg.alive_w[k];
                                        if (av == 0u) continue;
                                        bool live = ((av >> lane) & 1u) != 0u;
                                        uint32_t gvk = live ? (uint32_t)lr_max_i32(0, sg.g[(k << 5) + lane]) : 0u;
                                        bool del_here = live && gvk < pre_kth_g && (gvk + ub_m1 < pre_sum_w);
                                        uint32_t dmask = warp_ballot(del_here);
                                        if (dmask != 0u) {
                                            if (lane == 0u) sg.alive_w[k] = av & ~dmask;
                                            pre_del_tot += lr_popcnt(dmask);
                                        }
                                    }
                                    __syncwarp(FULL_MASK);
                                }
                                if (pre_del_tot != 0u) {
                                    pre_r0_del = true;
                                    alive_na = (alive_na > pre_del_tot) ? (alive_na - pre_del_tot) : 0u;
                                    if (alive_na < (uint32_t)F.rem) {
                                        pre_prune_node = true;
                                    } else {
                                        flush_alive_to_forb<NW>(sg.alive_w, params.half_p, lane, cur_forb);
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
                    if (lane == 0u) local_prunes += 1ull;
                    sp -= 1;
                    if (sp >= 0) {
                        if (lane < NW) {
                            sg.cur_cov[lane] = sg.stk_cov[sp][lane];
                            sg.cur_forb[lane] = sg.stk_forb[sp][lane];
                        }
                        __syncwarp(FULL_MASK);
                    }
                    continue;
                }

                bool pruned_in_up = false;
                uint32_t casc = 0u;
                for (;;) {
                    uint32_t min_deg = 0xFFFFu;
                    uint32_t chosen_bt = 0xFFFFu;
                    for (;;) {
                        uint32_t uc_lane = 0u;
                        if (!(pre_r0_ok && !forced_in_up && casc == 0u)) {
                            if (lane < NW) {
                                uc_lane = (lane < params.nw32) ? (full_word(params.half_p, lane) & ~cur_cov[lane]) : 0u;
                                sg.uc[lane] = uc_lane;
                            }
                            __syncwarp(FULL_MASK);
                        } else {
                            if (lane < NW) uc_lane = sg.uc[lane];
                        }

                        bool any_uncov = (warp_or(uc_lane) != 0u);

                        if (F.rem == 0u) {
                            if (!any_uncov && lane == 0u) {
                                emit_leaf(sg.acc, params.n, 0u, params.n, params.max_leaves, leaves_out, ctrl);
                            }
                            pruned_in_up = true;
                            break;
                        }

                        if (F.rem == 1u) {
                            if (!any_uncov) {
                                // Warp-aggregated leaf emission for all allowed runners
                                uint32_t cand = 0u;
                                if (lane < NW) {
                                    uint32_t valid_v = full_word(params.half_p + 1u, lane);
                                    if (lane == 0u) valid_v &= ~1u;
                                    cand = valid_v & ~cur_forb[lane];
                                }
                                uint32_t my_cnt = lr_popcnt(cand);
                                uint32_t my_off = warp_prefix_excl_u32(my_cnt, lane);
                                uint32_t tot_cnt = warp_shfl(my_off + my_cnt, 31u);
                                if (tot_cnt != 0u) {
                                    uint32_t base_idx = 0u;
                                    if (lane == 0u) base_idx = atomicAdd(&ctrl[1], tot_cnt);
                                    base_idx = warp_bcast0(base_idx);
                                    uint32_t idx = base_idx + my_off;
                                    uint32_t base_v = lane << 5;
                                    while (cand != 0u) {
                                        uint32_t b = lr_ctz(cand);
                                        cand &= (cand - 1u);
                                        emit_leaf_at(sg.acc, params.n, LOGC ? lc_raw_speed(lc, base_v + b) : (base_v + b), (uint32_t)F.depth, idx, params.max_leaves, leaves_out);
                                        idx += 1u;
                                    }
                                }
                            } else {
                                uint32_t cand = 0u;
                                if (lane < NW) {
                                    uint32_t valid_v = full_word(params.half_p + 1u, lane);
                                    if (lane == 0u) valid_v &= ~1u;
                                    cand = valid_v & ~cur_forb[lane];
                                }
                                #pragma unroll 1
                                for (uint32_t tw = 0u; tw < NW; tw++) {
                                    uint32_t bits = sg.uc[tw];
                                    uint32_t base_t = tw << 5;
                                    while (bits != 0u) {
                                        uint32_t b = lr_ctz(bits);
                                        bits &= (bits - 1u);
                                        if (lane < NW) {
                                            cand &= LOGC ? lc_word(lc, base_t + b, params.half_p, lane) : lr_ldg(&coverer_bits[(base_t + b) * NW + lane]);
                                        }
                                        if (warp_or(cand) == 0u) break;
                                    }
                                    if (warp_or(cand) == 0u) break;
                                }
                                uint32_t my_cnt = lr_popcnt(cand);
                                uint32_t my_off = warp_prefix_excl_u32(my_cnt, lane);
                                uint32_t tot_cnt = warp_shfl(my_off + my_cnt, 31u);
                                if (tot_cnt != 0u) {
                                    uint32_t base_idx = 0u;
                                    if (lane == 0u) base_idx = atomicAdd(&ctrl[1], tot_cnt);
                                    base_idx = warp_bcast0(base_idx);
                                    uint32_t idx = base_idx + my_off;
                                    uint32_t base_v = lane << 5;
                                    while (cand != 0u) {
                                        uint32_t b = lr_ctz(cand);
                                        cand &= (cand - 1u);
                                        emit_leaf_at(sg.acc, params.n, LOGC ? lc_raw_speed(lc, base_v + b) : (base_v + b), (uint32_t)F.depth, idx, params.max_leaves, leaves_out);
                                        idx += 1u;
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

                        if (((params.gpu_flags & 2097152u) != 0u) && casc == 0u && (uint32_t)F.rem >= params.wgain_min_rem && F.rem >= 2u) {
                            break;
                        }

                        uint32_t early_d = ((params.gpu_flags & 1073741824u) != 0u)
                            ? ((F.rem == 2u && ((params.gpu_flags & 33554432u) != 0u) && !use_o4 && !use_o5) ? 3u : 1u)
                            : 0u;
                        uint32_t g_pk = refresh_min_deg_only<NW, MAX_H, LOGC>(
                            sg.uc, cur_forb, coverer_bits_soa, params.half_p, lane, early_d, lc
                        );
                        min_deg = g_pk >> 10;
                        chosen_bt = g_pk & 1023u;

                        if (min_deg == 0u) {
                            if (lane == 0u) local_prunes += 1ull;
                            pruned_in_up = true;
                            break;
                        }
                        if (F.rem == 2u && min_deg >= 2u && ((params.gpu_flags & 33554432u) != 0u) && !use_o4 && !use_o5) {
                            fast_rem2_solve<NW, MAX_H, LOGC>(
                                params, masks, coverer_bits, coverers_flat, coverers_off,
                                leaves_out, ctrl, o3_rfwd, o3_rinv, sg, chosen_bt, (uint32_t)F.depth, lane, lc
                            );
                            pruned_in_up = true;
                            break;
                        }
                        if (min_deg == 1u) {
                            uint32_t off0 = LOGC ? 0u : lr_ldg(&coverers_off[chosen_bt]);
                            uint32_t off1 = LOGC ? params.max_cov_deg : lr_ldg(&coverers_off[chosen_bt + 1u]);
                            const uint32_t nj_bt = params.half_p - chosen_bt;
                            uint32_t my_v = 0xFFFFFFFFu;
                            for (uint32_t i = off0 + lane; i < off1; i += 32u) {
                                uint32_t v = LOGC ? lc_coverer((uint32_t)lr_ldg(&lc.L[i]), nj_bt, params.half_p) : (uint32_t)lr_ldg(&coverers_flat[i]);
                                if (!bit_test(cur_forb, v)) {
                                    if (v < my_v) my_v = v;
                                }
                            }
                            uint32_t v_forced = warp_min_u32(my_v);
                            if (v_forced > params.half_p) {
                                if (lane == 0u) local_prunes += 1ull;
                                pruned_in_up = true;
                                break;
                            }
                            if (lane < NW) {
                                cur_cov[lane] |= LOGC ? (lc_word(lc, v_forced, params.half_p, lane) & full_word(params.half_p, lane)) : lr_ldg(&masks[v_forced * NW + lane]);
                            }
                            if (lane == 0u) {
                                sg.acc[F.depth] = (uint16_t)(LOGC ? lc_raw_speed(lc, v_forced) : v_forced);
                                F.depth += 1u;
                                F.rem -= 1u;
                            }
                            forced_in_up = true;
                            __syncwarp(FULL_MASK);
                            uint32_t rem_after_u = (uint32_t)F.rem;
                            uint32_t dep_after_u = (uint32_t)F.depth;
                            if (rem_after_u >= 1u) {
                                if (LOGC) {
                                    apply_o3_forb_lc<NW>(v_forced, (uint32_t)sg.rho, params.half_p, params.o3_len, lc, lane, cur_forb);
                                } else {
                                    apply_o3_forb<NW>(v_forced, (uint32_t)sg.rho, params.p, params.half_p, params.p_barrett, o3_rfwd, o3_rinv, lane, cur_forb);
                                }
                            }
                            if (rem_after_u >= 5u && (use_o4 || use_o5)) {
                                if (use_o4 && !o4_mask_built) {
                                    build_rank_less_mask<NW>(coverers_flat, coverers_off, sg.t1, sg.sigma, params.half_p, lane, sg.sigma_less);
                                    o4_mask_built = true;
                                }
                                if (use_o5 && !o5_mask_built) {
                                    build_rank_less_mask<NW>(coverers_flat, coverers_off, sg.t2, sg.tau, params.half_p, lane, sg.tau_less);
                                    o5_mask_built = true;
                                }
                                if ((use_o4 && dep_after_u >= 4u && apply_o4_cut_and_forb_bm<NW>(
                                    params,
                                    coverers_flat,
                                    coverers_off,
                                    inv_mod_p,
                                    sg.acc,
                                    sg.sigma,
                                    sg.t1,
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
                                    sg.tau,
                                    sg.t2,
                                    sg.tau_less,
                                    dep_after_u,
                                    v_forced,
                                    lane,
                                    cur_forb
                                ))) {
                                    if (lane == 0u) local_prunes += 1ull;
                                    pruned_in_up = true;
                                    break;
                                }
                            }
                            continue;
                        }
                        break;
                    }

                    __syncwarp(FULL_MASK);
                    if (pruned_in_up) {
                        break;
                    }

                    bool any_uc_after = (warp_or((lane < NW) ? sg.uc[lane] : 0u) != 0u);
                    if (!any_uc_after) {
                        if (lane == 0u) {
                            F.branch_t = 0xFFFEu;
                            F.cand_pos = 1u;
                            F.sib_len = 0u;
                            F.sib_slack = 0u;
                        }
                        __syncwarp(FULL_MASK);
                        break;
                    }

                    bool pruned_dual = false;
                    bool any_del_total = false;
                    bool wg_ran_here = false;
                    uint32_t sum_w = 0u;
                    uint32_t tot_g = 0u;
                    uint32_t kth_g = 0u;
                    uint32_t g_next = 0u;
                    const uint32_t max_wr = lr_max_u32(1u, params.wgain_rounds);
                    const uint32_t node_max_wr = ((params.gpu_flags & 16777216u) != 0u)
                        ? (((uint32_t)F.rem <= 3u)
                            ? lr_min_u32(max_wr, 6u)
                            : (((uint32_t)F.rem == 4u)
                                ? lr_min_u32(max_wr, 8u)
                                : (((uint32_t)F.rem <= 6u) ? lr_min_u32(max_wr, 12u) : max_wr)))
                        : max_wr;
                    const bool use_fast_stall = (params.gpu_flags & 67108864u) != 0u;

                    if ((uint32_t)F.rem >= params.wgain_min_rem && F.rem >= 2u) {
                        wg_ran_here = true;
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
                                best_gap = lr_fast_gap(tot_g - sum_w, sum_w);
                                start_wr = 1u;
                            } else if (tot_g > sum_w + (sum_w >> 1)) {
                                if (1u < node_max_wr) {
                                    reset_cold_next = true;
                                    start_wr = 1u;
                                } else {
                                    start_wr = node_max_wr;
                                }
                            } else {
                                best_gap = lr_fast_gap(tot_g - sum_w, sum_w);
                                start_wr = 1u;
                            }
                        } else {
                            alive_na = init_alive_w<NW>(cur_forb, params.half_p, lane, sg.alive_w);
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
                                if (reset_cold_next) {
                                    is_uniform_w = true;
                                    #pragma unroll
                                    for (uint32_t k = 0u; k < NW; k++) {
                                        uint32_t ukw = sg.uc[k];
                                        if (ukw != 0u) {
                                            uint32_t t = lane + (k << 5);
                                            if (t < params.half_p && ((ukw >> lane) & 1u) != 0u) {
                                                sg.w[t] = 32u;
                                                my_sum_w += 32u;
                                            }
                                        }
                                    }
                                    reset_cold_next = false;
                                } else if (!w_warm) {
                                    is_uniform_w = true;
                                    #pragma unroll
                                    for (uint32_t k = 0u; k < NW; k++) {
                                        uint32_t t = lane + (k << 5);
                                        if (t < params.half_p) {
                                            sg.w[t] = 32u;
                                            if (((sg.uc[k] >> lane) & 1u) != 0u) {
                                                my_sum_w += 32u;
                                            }
                                        }
                                    }
                                    w_warm = true;
                                } else {
                                    #pragma unroll
                                    for (uint32_t k = 0u; k < NW; k++) {
                                        sg.g[lane + (k << 5)] = 0;
                                    }
                                    __syncwarp(FULL_MASK);
                                    #pragma unroll
                                    for (uint32_t k = 0u; k < NW; k++) {
                                        uint32_t ukw = sg.uc[k];
                                        uint32_t t = lane + (k << 5);
                                        bool is_uc = (t < params.half_p) && (((ukw >> lane) & 1u) != 0u);
                                        uint32_t wt = is_uc ? lr_max_u32(1u, (uint32_t)sg.w[t]) : 0u;
                                        if (is_uc) {
                                            sg.w[t] = (uint8_t)wt;
                                            my_sum_w += wt;
                                        }
                                        uint32_t off, cnt;
                                        warp_bool_scan(is_uc, lane, off, cnt);
                                        if (is_uc) {
                                            sg.u.ch_pack[n_ch + off] = (wt << 16) | t;
                                        }
                                        n_ch += cnt;
                                        if (n_ch > FastSgScratch<NW, MAX_H>::CH_CAP - 32u) {
                                            flush_ch_pack_rare<false, MAX_H, LOGC>(n_ch, sg.u.ch_pack, coverers_soa, params.max_cov_deg, params.cov_uniform_deg, lane, sg.g, lc, params.half_p);
                                        }
                                    }
                                    did_warm_r0 = true;
                                }
                                sum_w = warp_sum_u32(my_sum_w);
                                __syncwarp(FULL_MASK);
                            } else {
                                uint32_t my_once = 0u;
                                uint32_t my_multi = 0u;
                                uint32_t my_ge3 = 0u;
                                if (lane < NW) {
                                    uint32_t ntop = lr_min_u32((uint32_t)F.rem, 12u);
                                    for (uint32_t r = 0u; r < ntop; r++) {
                                        uint32_t tv = (uint32_t)sg.top_v[r];
                                        if (tv > 0u) {
                                            uint32_t m = LOGC ? lc_word(lc, tv, params.half_p, lane) : lr_ldg(&masks[tv * NW + lane]);
                                            my_ge3 |= (my_multi & m);
                                            my_multi |= (my_once & m);
                                            my_once |= m;
                                        }
                                    }
                                }
                                uint32_t base_sh = 1u + (wr >> 1);
                                uint32_t sh = (best_gap < 64u) ? lr_min_u32(base_sh + 1u, 4u) : lr_min_u32(base_sh, 4u);
                                uint32_t my_mw = 0u;
                                int32_t my_dsum = 0;
                                #pragma unroll
                                for (uint32_t tw = 0u; tw < NW; tw++) {
                                    uint32_t utw = sg.uc[tw];
                                    if (utw == 0u) continue;
                                    uint32_t t = lane + (tw << 5);
                                    uint32_t ow = warp_shfl(my_once, tw);
                                    uint32_t mw = warp_shfl(my_multi, tw);
                                    uint32_t g3 = warp_shfl(my_ge3, tw);
                                    uint32_t zw = utw & ~ow;
                                    uint32_t mmw = utw & mw;
                                    uint32_t ch_tw = zw | mmw;
                                    int32_t dwt = 0;
                                    if (((ch_tw >> lane) & 1u) != 0u) {
                                        uint32_t old_wt = lr_max_u32(1u, (uint32_t)sg.w[t]);
                                        uint32_t new_wt = old_wt;
                                        if (((zw >> lane) & 1u) != 0u) {
                                            new_wt = lr_min_u32(old_wt + lr_max_u32(1u, old_wt >> sh), 255u);
                                        } else {
                                            uint32_t d1 = old_wt >> (sh + 1u);
                                            uint32_t dec = d1 + ((((g3 >> lane) & 1u) != 0u) ? d1 : 0u);
                                            new_wt = (old_wt > dec + 1u) ? (old_wt - dec) : 1u;
                                        }
                                        sg.w[t] = (uint8_t)new_wt;
                                        dwt = (int32_t)new_wt - (int32_t)old_wt;
                                        my_dsum += dwt;
                                        if (new_wt > my_mw) my_mw = new_wt;
                                    }
                                    bool nz = (dwt != 0);
                                    uint32_t off, cnt;
                                    warp_bool_scan(nz, lane, off, cnt);
                                    if (nz) {
                                        sg.u.ch_pack[n_ch + off] = ((uint32_t)(uint16_t)(int16_t)dwt << 16) | t;
                                    }
                                    n_ch += cnt;
                                    if (n_ch > FastSgScratch<NW, MAX_H>::CH_CAP - 32u) {
                                        flush_ch_pack_rare<false, MAX_H, LOGC>(n_ch, sg.u.ch_pack, coverers_soa, params.max_cov_deg, params.cov_uniform_deg, lane, sg.g, lc, params.half_p);
                                    }
                                }
                                uint32_t g_mw = warp_max_u32(my_mw);
                                if (g_mw > 192u) {
                                    uint32_t my_sum_w = 0u;
                                    n_ch = 0u;
                                    #pragma unroll
                                    for (uint32_t tw = 0u; tw < NW; tw++) {
                                        sg.g[lane + (tw << 5)] = 0;
                                    }
                                    __syncwarp(FULL_MASK);
                                    #pragma unroll
                                    for (uint32_t tw = 0u; tw < NW; tw++) {
                                        uint32_t t = lane + (tw << 5);
                                        bool is_uc = false;
                                        uint32_t wt = 0u;
                                        if (t < params.half_p) {
                                            wt = lr_max_u32(1u, ((uint32_t)sg.w[t]) >> 1);
                                            sg.w[t] = (uint8_t)wt;
                                            if (((sg.uc[tw] >> lane) & 1u) != 0u) {
                                                is_uc = true;
                                                my_sum_w += wt;
                                            }
                                        }
                                        uint32_t off, cnt;
                                        warp_bool_scan(is_uc, lane, off, cnt);
                                        if (is_uc) {
                                            sg.u.ch_pack[n_ch + off] = (wt << 16) | t;
                                        }
                                        n_ch += cnt;
                                        if (n_ch > FastSgScratch<NW, MAX_H>::CH_CAP - 32u) {
                                            flush_ch_pack_rare<false, MAX_H, LOGC>(n_ch, sg.u.ch_pack, coverers_soa, params.max_cov_deg, params.cov_uniform_deg, lane, sg.g, lc, params.half_p);
                                        }
                                    }
                                    sum_w = warp_sum_u32(my_sum_w);
                                } else {
                                    sum_w = (uint32_t)((int32_t)sum_w + warp_sum_i32(my_dsum));
                                }
                                __syncwarp(FULL_MASK);
                            }

                            if (is_uniform_w) {
                                #pragma unroll 1
                                for (uint32_t k = 0u; k < NW; k++) {
                                    uint32_t v = (k << 5) + lane;
                                    uint32_t cnt = 0u;
                                    if (((sg.alive_w[k] >> lane) & 1u) != 0u) {
                                        #pragma unroll
                                        for (uint32_t w = 0u; w < NW; w++) {
                                            uint32_t uw = sg.uc[w];
                                            if (uw != 0u) cnt += lr_popcnt((LOGC ? lr_ldg(&lc.ld[v + params.half_p - 1u + (w << 5)]) : lr_ldg(&masks_soa[w * MAX_H + v])) & uw);
                                        }
                                    }
                                    sg.g[v] = (int32_t)(cnt << 5);
                                }
                                __syncwarp(FULL_MASK);
                            } else if (n_ch > 0u) {
                                sparse_add_coverers_soa<false, MAX_H, LOGC>(n_ch, sg.u.ch_pack, coverers_soa, params.max_cov_deg, params.cov_uniform_deg, lane, sg.g, lc, params.half_p);
                            }

                            uint32_t round_min_g = 0u;
                            extract_top_rem_sparse<NW, MAX_H, LOGC>(
                                sg.alive_w, sg.g, (uint32_t)F.rem, sum_w, true, lane, sg,
                                tot_g, kth_g, g_next, round_min_g, lc
                            );
                            __syncwarp(FULL_MASK);
                            if (tot_g < sum_w) {
                                pruned_dual = true;
                                break;
                            }

                            uint32_t ub_m1 = tot_g - kth_g;
                            uint32_t round_del_cnt = 0u;
                            if (round_min_g < kth_g && (round_min_g + ub_m1 < sum_w)) {
                                #pragma unroll
                                for (uint32_t k = 0u; k < NW; k++) {
                                    uint32_t av = sg.alive_w[k];
                                    if (av == 0u) continue;
                                    bool live = ((av >> lane) & 1u) != 0u;
                                    uint32_t gvk = live ? (uint32_t)lr_max_i32(0, sg.g[(k << 5) + lane]) : 0u;
                                    bool del_here = live && gvk < kth_g && (gvk + ub_m1 < sum_w);
                                    uint32_t dmask = warp_ballot(del_here);
                                    if (dmask != 0u) {
                                        if (lane == 0u) sg.alive_w[k] = av & ~dmask;
                                        round_del_cnt += lr_popcnt(dmask);
                                    }
                                }
                                __syncwarp(FULL_MASK);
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
                            uint32_t gap = lr_fast_gap(tot_g - sum_w, sum_w);
                            if (use_fast_stall) {
#if LR_C2_PROP_STALL
                                uint32_t sthr = (best_gap < 24u) ? 1u : ((best_gap < 64u) ? 4u : 8u);
                                if (any_del || gap + sthr <= best_gap) {
#else
                                if (any_del || gap + 4u < best_gap) {
#endif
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
                                flush_alive_to_forb<NW>(sg.alive_w, params.half_p, lane, cur_forb);
                            }
                            if (any_del_total || (((params.gpu_flags & 2097152u) != 0u) && casc == 0u)) {
                                uint32_t g_pk2 = refresh_min_deg_only<NW, MAX_H, LOGC>(
                                    sg.uc, cur_forb, coverer_bits_soa, params.half_p, lane,
                                    ((params.gpu_flags & 1073741824u) != 0u) ? 1u : 0u, lc
                                );
                                min_deg = g_pk2 >> 10;
                                chosen_bt = g_pk2 & 1023u;
                                if (min_deg == 0u) {
                                    pruned_dual = true;
                                }
                            }
                        }
                    }

                    if (pruned_dual) {
                        if (lane == 0u) local_prunes += 1ull;
                        pruned_in_up = true;
                        break;
                    }

                    if ((any_del_total || (((params.gpu_flags & 2097152u) != 0u) && casc == 0u)) && min_deg == 1u && casc < 3u) {
                        casc += 1u;
                        continue;
                    }

                    if (lane == 0u) {
                        F.branch_t = (uint16_t)chosen_bt;
                        F.cand_pos = 0u;
                        F.sib_len = 0u;
                        F.sib_slack = 0u;
                    }
                    __syncwarp(FULL_MASK);

                    if (wg_ran_here && min_deg >= 1u && min_deg <= 32u && chosen_bt < params.half_p) {
                        if (lane == 0u) sg.aux_cnt = 0u;
                        __syncwarp(FULL_MASK);
                        uint32_t off0 = LOGC ? 0u : lr_ldg(&coverers_off[chosen_bt]);
                        uint32_t off1 = LOGC ? params.max_cov_deg : lr_ldg(&coverers_off[chosen_bt + 1u]);
                        uint32_t clen = off1 - off0;
                        const uint32_t nj_bt = params.half_p - chosen_bt;
                        for (uint32_t pos = 0u; pos < clen; pos += 32u) {
                            uint32_t idx = pos + lane;
                            uint32_t v = (idx < clen)
                                ? (LOGC ? lc_coverer((uint32_t)lr_ldg(&lc.L[idx]), nj_bt, params.half_p) : (uint32_t)lr_ldg(&coverers_flat[off0 + idx]))
                                : 0u;
                            bool is_cov = (v != 0u) && !bit_test(cur_forb, v);
                            uint32_t off, cnt;
                            warp_bool_scan(is_cov, lane, off, cnt);
                            uint32_t base_m = (uint32_t)sg.aux_cnt;
                            if (is_cov && (base_m + off) < 32u) {
                                uint32_t gv = (uint32_t)lr_max_i32(0, sg.g[v]);
                                uint32_t drop_s = (gv > g_next) ? lr_min_u32(65535u, gv - g_next) : 0u;
                                uint32_t cvu = 0u;
                                #pragma unroll
                                for (uint32_t w = 0u; w < NW; w++) {
                                    uint32_t uw = sg.uc[w];
                                    if (uw != 0u) cvu += lr_popcnt((LOGC ? lr_ldg(&lc.ld[v + params.half_p - 1u + (w << 5)]) : lr_ldg(&masks_soa[w * MAX_H + v])) & uw);
                                }
                                uint32_t v_key = LOGC ? lc_raw_speed(lc, v) : v;
                                sg.u.ch_packed[base_m + off] = (cvu << 15) | (v_key << 5) | (base_m + off);
                                sg.u.ch_packed[32u + base_m + off] = (drop_s << 10) | v;
                            }
                            if (lane == 0u) sg.aux_cnt = (uint16_t)lr_min_u32(32u, base_m + cnt);
                            __syncwarp(FULL_MASK);
                        }
                        uint32_t m = (uint32_t)sg.aux_cnt;
                        uint32_t sort_k = (lane < m) ? sg.u.ch_packed[lane] : 0u;
                        uint32_t sorted_k = simd_bitonic_sort_desc_32(sort_k, lane);
                        uint32_t vd_lane = (lane < m) ? sg.u.ch_packed[32u + (sorted_k & 31u)] : 0u;
                        uint32_t sib_slack_local = (tot_g >= sum_w) ? (tot_g - sum_w) : 0u;
                        uint32_t drop_lane = (lane < m) ? (vd_lane >> 10) : 0u;
                        uint32_t prior_drop = warp_prefix_excl_u32(drop_lane, lane);
                        uint32_t m_eff = lr_popcnt(warp_ballot(lane < m && prior_drop <= sib_slack_local));
                        m = m_eff;
                        if (lane >= m) vd_lane = 0u;
                        if (lane == 0u) {
                            F.sib_len = (uint8_t)m;
                            F.sib_slack = sib_slack_local;
                            F.cand_pos = 0u;
                        }
                        __syncwarp(FULL_MASK);
                        if (((params.gpu_flags & 524288u) != 0u) && F.rem >= 3u && m >= 1u) {
                            const bool use_child0_inh = (params.gpu_flags & 4194304u) != 0u;
                            uint32_t keep_mask = 0u;
                            bool sv0_captured = false;
                            for (int si = (int)m - 1; si >= 0; si--) {
                                uint32_t vd = warp_shfl(vd_lane, (uint32_t)si);
                                uint32_t sv = vd & 1023u;
                                uint32_t g_sv = (uint32_t)lr_max_i32(0, sg.g[sv]);
                                uint32_t c_sum_w = (sum_w > g_sv) ? (sum_w - g_sv) : 0u;
                                bool pruned_sv = false;
                                uint32_t c_tot = 0u;
                                uint32_t c_kth = 0u;
                                uint32_t c_g_next = 0u;
                                if (c_sum_w > 0u) {
                                    uint32_t n_dwm = 0u;
                                    bool dwm_flushed = false;
                                    #pragma unroll
                                    for (uint32_t tw = 0u; tw < NW; tw++) {
                                        uint32_t dm = sg.uc[tw] & (LOGC ? lc_word(lc, sv, params.half_p, tw) : lr_ldg(&masks[sv * NW + tw]));
                                        if (dm == 0u) continue;
                                        uint32_t t = lane + (tw << 5);
                                        bool is_d = (t < params.half_p) && (((dm >> lane) & 1u) != 0u);
                                        uint32_t off, cnt;
                                        warp_bool_scan(is_d, lane, off, cnt);
                                        if (is_d) {
                                            sg.u.ch_pack[n_dwm + off] = ((uint32_t)sg.w[t] << 16) | t;
                                        }
                                        n_dwm += cnt;
                                        if (n_dwm > FastSgScratch<NW, MAX_H>::CH_CAP - 32u) {
                                            flush_ch_pack_rare<true, MAX_H, LOGC>(n_dwm, sg.u.ch_pack, coverers_soa, params.max_cov_deg, params.cov_uniform_deg, lane, sg.g, lc, params.half_p);
                                            dwm_flushed = true;
                                        }
                                    }
                                    __syncwarp(FULL_MASK);
                                    if (n_dwm > 0u) {
                                        sparse_add_coverers_soa<true, MAX_H, LOGC>(n_dwm, sg.u.ch_pack, coverers_soa, params.max_cov_deg, params.cov_uniform_deg, lane, sg.g, lc, params.half_p);
                                    }
                                    uint32_t c_rem = (uint32_t)F.rem - 1u;
                                    uint32_t c_dummy_min = 0u;
                                    extract_top_rem_sparse<NW, MAX_H, LOGC>(
                                        sg.alive_w, sg.g, c_rem, c_sum_w, (use_child0_inh && si == 0), lane, sg,
                                        c_tot, c_kth, c_g_next, c_dummy_min, lc
                                    );
                                    if (use_child0_inh && si == 0) {
                                        __syncwarp(FULL_MASK);
                                    }
                                    if (c_tot < c_sum_w) {
                                        pruned_sv = true;
                                    }
                                    // Exact inverse restore without g_bak[NW] registers/local spills:
                                    // sg.u.ch_pack[0..n_dwm] is untouched when !dwm_flushed (99.99% of calls).
                                    if (si > 0) {
                                        if (!dwm_flushed) {
                                            if (n_dwm > 0u) {
                                                sparse_add_coverers_soa<false, MAX_H, LOGC>(n_dwm, sg.u.ch_pack, coverers_soa, params.max_cov_deg, params.cov_uniform_deg, lane, sg.g, lc, params.half_p);
                                            }
                                        } else {
                                            uint32_t n_rst = 0u;
                                            #pragma unroll
                                            for (uint32_t tw = 0u; tw < NW; tw++) {
                                                uint32_t dm = sg.uc[tw] & (LOGC ? lc_word(lc, sv, params.half_p, tw) : lr_ldg(&masks[sv * NW + tw]));
                                                if (dm == 0u) continue;
                                                uint32_t t = lane + (tw << 5);
                                                bool is_d = (t < params.half_p) && (((dm >> lane) & 1u) != 0u);
                                                uint32_t off, cnt;
                                                warp_bool_scan(is_d, lane, off, cnt);
                                                if (is_d) {
                                                    sg.u.ch_pack[n_rst + off] = ((uint32_t)sg.w[t] << 16) | t;
                                                }
                                                n_rst += cnt;
                                                if (n_rst > FastSgScratch<NW, MAX_H>::CH_CAP - 32u) {
                                                    flush_ch_pack_rare<false, MAX_H, LOGC>(n_rst, sg.u.ch_pack, coverers_soa, params.max_cov_deg, params.cov_uniform_deg, lane, sg.g, lc, params.half_p);
                                                }
                                            }
                                            __syncwarp(FULL_MASK);
                                            if (n_rst > 0u) {
                                                sparse_add_coverers_soa<false, MAX_H, LOGC>(n_rst, sg.u.ch_pack, coverers_soa, params.max_cov_deg, params.cov_uniform_deg, lane, sg.g, lc, params.half_p);
                                            }
                                        }
                                    }
                                }
                                if (pruned_sv) {
                                    if (lane == 0u) local_prunes += 1ull;
                                    uint32_t drop_sv = vd >> 10;
                                    if (drop_sv > sib_slack_local) {
                                        keep_mask = 0u;
                                        break;
                                    }
                                    sib_slack_local -= drop_sv;
                                    if (lane == 0u) {
                                        bit_set(cur_forb, sv);
                                        sg.alive_w[sv >> 5] &= ~(1u << (sv & 31u));
                                    }
                                    alive_na = (alive_na > 0u) ? (alive_na - 1u) : 0u;
                                    __syncwarp(FULL_MASK);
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
                            uint32_t out_m = lr_popcnt(keep_mask);
                            if (out_m == 0u) {
                                pruned_in_up = true;
                                break;
                            }
                            bool kept = (lane < m) && (((keep_mask >> lane) & 1u) != 0u);
                            uint32_t k_off, k_cnt;
                            warp_bool_scan(kept, lane, k_off, k_cnt);
                            (void)k_cnt;
                            __syncwarp(FULL_MASK);
                            if (kept) sg.u.ch_packed[k_off] = vd_lane;
                            if (lane == 0u) {
                                F.sib_len = (uint8_t)out_m;
                                F.sib_slack = sib_slack_local;
                            }
                            __syncwarp(FULL_MASK);
                            m = out_m;
                            vd_lane = (lane < m) ? sg.u.ch_packed[lane] : 0u;
                            if (sv0_captured) {
                                inh_ready = true;
                            }
                        }
#if LR_CUDA_SIB_IN_SMEM
                        sg.stk_sib_vd[sp][lane] = vd_lane;
                        __syncwarp(FULL_MASK);
#else
                        stk_set(stk_sib_vd, sp, vd_lane);
#endif
                    }
                    break;
                }
                if (pruned_in_up) {
                    sp -= 1;
                    if (sp >= 0) {
                        if (lane < NW) {
                            sg.cur_cov[lane] = sg.stk_cov[sp][lane];
                            sg.cur_forb[lane] = sg.stk_forb[sp][lane];
                        }
                        __syncwarp(FULL_MASK);
                    }
                    continue;
                }
            } else {
                if (F.sib_len == 0u && F.branch_t != 0xFFFEu) {
                    if (lane < NW) {
                        sg.uc[lane] = (lane < params.nw32) ? (full_word(params.half_p, lane) & ~cur_cov[lane]) : 0u;
                    }
                    __syncwarp(FULL_MASK);
                }
            }

            uint32_t bt = F.branch_t;
            uint32_t chosen_v = 0u;
            uint32_t next_cand_pos = 0u;
            uint32_t chosen_drop = 0u;
            if (F.sib_len > 0u) {
#if LR_CUDA_SIB_IN_SMEM
                uint32_t vd_lane = sg.stk_sib_vd[sp][lane];
#else
                uint32_t vd_lane = stk_get(stk_sib_vd, sp);
#endif
                uint32_t sv = vd_lane & 1023u;
                bool ok = (lane >= (uint32_t)F.cand_pos) && (lane < (uint32_t)F.sib_len)
                    && (sv > 0u) && !bit_test(cur_forb, sv);
                uint32_t first_pos = warp_min_u32(ok ? lane : 32u);
                if (first_pos < 32u) {
                    uint32_t vd_pick = warp_shfl(vd_lane, first_pos);
                    chosen_v = vd_pick & 1023u;
                    chosen_drop = vd_pick >> 10;
                    next_cand_pos = first_pos + 1u;
                }
            } else if (bt == 0xFFFEu) {
                uint32_t start_v = (uint32_t)F.cand_pos;
                uint32_t best_v = 0xFFFFFFFFu;
                if (LOGC) {
                    // keep the legacy raw enumeration order: cand_pos is a raw speed in LOGC too.
                    for (uint32_t vr = start_v + lane; vr <= params.half_p; vr += 32u) {
                        if (vr >= 1u && !bit_test(cur_forb, (uint32_t)lr_ldg(&lc.lg[vr]) + 1u)) {
                            if (vr < best_v) best_v = vr;
                            break;
                        }
                    }
                    uint32_t g_v = warp_min_u32(best_v);
                    if (g_v <= params.half_p) {
                        chosen_v = (uint32_t)lr_ldg(&lc.lg[g_v]) + 1u;
                        next_cand_pos = g_v + 1u;
                    }
                } else {
                    for (uint32_t v = start_v + lane; v <= params.half_p; v += 32u) {
                        if (!bit_test(cur_forb, v)) {
                            if (v < best_v) best_v = v;
                            break;
                        }
                    }
                    uint32_t g_v = warp_min_u32(best_v);
                    if (g_v <= params.half_p) {
                        chosen_v = g_v;
                        next_cand_pos = g_v + 1u;
                    }
                }
            } else {
                uint32_t off0 = LOGC ? 0u : lr_ldg(&coverers_off[bt]);
                uint32_t off1 = LOGC ? params.max_cov_deg : lr_ldg(&coverers_off[bt + 1u]);
                uint32_t len = off1 - off0;
                const uint32_t nj_b = params.half_p - bt;
                uint32_t my_best = 0u;
                for (uint32_t pos = 0u; pos < len; pos += 32u) {
                    uint32_t idx = pos + lane;
                    uint32_t v = (idx < len)
                        ? (LOGC ? lc_coverer((uint32_t)lr_ldg(&lc.L[idx]), nj_b, params.half_p) : (uint32_t)lr_ldg(&coverers_flat[off0 + idx]))
                        : 0u;
                    bool allowed = (idx < len) && !bit_test(cur_forb, v);
                    if (allowed) {
                        uint32_t cv_v = 0u;
                        if (!fresh || (uint32_t)F.rem < params.wgain_min_rem) {
                            if (LOGC) {
                                #pragma unroll
                                for (uint32_t w = 0u; w < NW; w++) {
                                    cv_v += lr_popcnt(lc_word(lc, v, params.half_p, w) & sg.uc[w]);
                                }
                            } else {
                                const uint32_t *mv = masks + v * NW;
                                #pragma unroll
                                for (uint32_t w = 0u; w < NW; w++) {
                                    cv_v += lr_popcnt(lr_ldg(&mv[w]) & sg.uc[w]);
                                }
                            }
                        } else {
                            cv_v = lr_min_u32(255u, ((uint32_t)lr_max_i32(0, sg.g[v]) + 31u) >> 5);
                        }
                        // LOGC: (cv << 20) | (raw << 10) | pos keeps the legacy argmax over (cv << 10) | raw.
                        uint32_t key = LOGC ? ((cv_v << 20) | (lc_raw_speed(lc, v) << 10) | v) : ((cv_v << 10) | v);
                        if (key > my_best) my_best = key;
                    }
                }
                uint32_t g_best = warp_max_u32(my_best);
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
                        sg.cur_cov[lane] = sg.stk_cov[sp][lane];
                        sg.cur_forb[lane] = sg.stk_forb[sp][lane];
                    }
                    __syncwarp(FULL_MASK);
                }
                continue;
            }

            int csp = sp + 1;
            uint32_t old_cov_lane = (lane < NW) ? cur_cov[lane] : 0u;
            uint32_t old_forb_lane = (lane < NW) ? cur_forb[lane] : 0u;
            uint32_t par_forb_lane = old_forb_lane | ((lane == (chosen_v >> 5)) ? (1u << (chosen_v & 31u)) : 0u);
            if (lane < NW) {
                sg.stk_cov[sp][lane] = old_cov_lane;
                sg.stk_forb[sp][lane] = par_forb_lane;
                cur_cov[lane] = old_cov_lane | (LOGC ? (lc_word(lc, chosen_v, params.half_p, lane) & full_word(params.half_p, lane)) : lr_ldg(&masks[chosen_v * NW + lane]));
                cur_forb[lane] = old_forb_lane;
            }
            if (lane == 0u) {
                if (F.sib_len > 0u) {
                    if (chosen_drop > F.sib_slack) {
                        F.cand_pos = (uint16_t)F.sib_len;
                    } else {
                        F.sib_slack -= chosen_drop;
                        F.cand_pos = (uint16_t)next_cand_pos;
                    }
                } else {
                    F.cand_pos = (uint16_t)next_cand_pos;
                }
                sg.acc[F.depth] = (uint16_t)(LOGC ? lc_raw_speed(lc, chosen_v) : chosen_v);
                sg.meta[csp].rem = F.rem - 1u;
                sg.meta[csp].depth = F.depth + 1u;
                sg.meta[csp].branch_t = 0xFFFFu;
                sg.meta[csp].cand_pos = 0u;
                sg.meta[csp].sib_len = 0u;
                sg.meta[csp].sib_slack = 0u;
            }
            __syncwarp(FULL_MASK);
            uint32_t child_rem = (uint32_t)sg.meta[csp].rem;
            uint32_t child_dep = (uint32_t)sg.meta[csp].depth;
            if (child_rem >= 1u) {
                if (LOGC) {
                    apply_o3_forb_lc<NW>(chosen_v, (uint32_t)sg.rho, params.half_p, params.o3_len, lc, lane, cur_forb);
                } else {
                    apply_o3_forb<NW>(chosen_v, (uint32_t)sg.rho, params.p, params.half_p, params.p_barrett, o3_rfwd, o3_rinv, lane, cur_forb);
                }
            }
            bool o45_cut = false;
            if (child_rem >= 5u && (use_o4 || use_o5)) {
                if (use_o4 && !o4_mask_built) {
                    build_rank_less_mask<NW>(coverers_flat, coverers_off, sg.t1, sg.sigma, params.half_p, lane, sg.sigma_less);
                    o4_mask_built = true;
                }
                if (use_o5 && !o5_mask_built) {
                    build_rank_less_mask<NW>(coverers_flat, coverers_off, sg.t2, sg.tau, params.half_p, lane, sg.tau_less);
                    o5_mask_built = true;
                }
                o45_cut = (use_o4 && child_dep >= 4u && apply_o4_cut_and_forb_bm<NW>(
                    params,
                    coverers_flat,
                    coverers_off,
                    inv_mod_p,
                    sg.acc,
                    sg.sigma,
                    sg.t1,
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
                    sg.tau,
                    sg.t2,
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
                __syncwarp(FULL_MASK);
                inh_ready = false;
                inh_o3_dirty = false;
                if (lane == 0u) local_prunes += 1ull;
                continue;
            }
            if (inh_ready) {
                uint32_t o3_diff = (lane < NW) ? (cur_forb[lane] ^ old_forb_lane) : 0u;
                inh_o3_dirty = (warp_or(o3_diff) != 0u);
            }
            sp = csp;
        }
    }

    if (lane == 0u) {
        if (local_nodes != 0ull) {
            atomicAdd(reinterpret_cast<unsigned long long *>(&ctrl[4]), (unsigned long long)local_nodes);
        }
        if (local_prunes != 0ull) {
            atomicAdd(reinterpret_cast<unsigned long long *>(&ctrl[6]), (unsigned long long)local_prunes);
        }
    }
}

// ---------------- Dedicated Lean LogCDFS Kernel (`cover_dfs_fastlog_nw*`) ----------------
// Uses `FastLogSgScratch<NW, MAX_H>` (uint16_t g, quantized uint16_t stk_sib_vd, no sigma/tau_less)
// and `__noinline__` cold-path splitting to reach 24+ warps/SM (50%+ occupancy) with 0 spills.

#if LR_CUDA_FASTLOG_NOINLINE_HELPERS
#define LR_FASTLOG_HELPER_ATTR __device__ __noinline__
#else
#define LR_FASTLOG_HELPER_ATTR __device__ __forceinline__
#endif

#ifndef LR_CUDA_FASTLOG_INLINE_SIB
#define LR_CUDA_FASTLOG_INLINE_SIB 1
#endif
#if LR_CUDA_FASTLOG_INLINE_SIB
#define LR_FASTLOG_SIB_ATTR __device__ __forceinline__
#else
#define LR_FASTLOG_SIB_ATTR __device__ __noinline__
#endif

#ifndef LR_CUDA_FASTLOG_INLINE_PRER0
#define LR_CUDA_FASTLOG_INLINE_PRER0 1
#endif
#if LR_CUDA_FASTLOG_INLINE_PRER0
#define LR_FASTLOG_PRER0_ATTR __device__ __forceinline__
#else
#define LR_FASTLOG_PRER0_ATTR __device__ __noinline__
#endif

#ifndef LR_CUDA_FASTLOG_INLINE_FLUSH
#define LR_CUDA_FASTLOG_INLINE_FLUSH 1
#endif
#if LR_CUDA_FASTLOG_INLINE_FLUSH
#define LR_FASTLOG_FLUSH_ATTR __device__ __forceinline__
#else
#define LR_FASTLOG_FLUSH_ATTR __device__ __noinline__
#endif

#ifndef LR_CUDA_FASTLOG_NOINLINE_SPARSE_ADD
#define LR_CUDA_FASTLOG_NOINLINE_SPARSE_ADD 0
#endif
#if LR_CUDA_FASTLOG_NOINLINE_SPARSE_ADD
#define LR_FASTLOG_SPARSE_ADD_ATTR __device__ __noinline__
#else
#define LR_FASTLOG_SPARSE_ADD_ATTR __device__ __forceinline__
#endif

#if LR_CUDA_CONST_LC_L
__constant__ alignas(8) uint16_t c_lc_L[LR_CUDA_CONST_LC_L_CAP];
__constant__ alignas(16) uint32_t c_lc_L4[LR_CUDA_CONST_LC_L_CAP];
#endif

__device__ __forceinline__ uint32_t lr_load_lc_l_uniform(
    const uint16_t * __restrict__ lc_L,
    uint32_t pos
) {
#if LR_CUDA_CONST_LC_L
    (void)lc_L;
    return (uint32_t)c_lc_L[pos];
#else
    return (uint32_t)lr_ldg(&lc_L[pos]);
#endif
}

template<uint32_t NW, uint32_t MAX_H>
__device__ __forceinline__ void fastlog_zero_g(FastLogG *g_arr, uint32_t lane) {
#if LR_CUDA_FASTLOG_G16
    uint32_t *g32 = reinterpret_cast<uint32_t *>(g_arr);
    constexpr uint32_t NW16 = MAX_H >> 1;
    #pragma unroll
    for (uint32_t off = 0u; off < NW16; off += 32u) {
        uint32_t idx = off + lane;
        if (idx < NW16) g32[idx] = 0u;
    }
#else
    #pragma unroll
    for (uint32_t k = 0u; k < NW; k++) {
        g_arr[lane + (k << 5)] = 0;
    }
#endif
}

#if LR_CUDA_FASTLOG_G16 && !LR_CUDA_FASTLOG_G16_NOATOMIC
__device__ __forceinline__ void fastlog_atomic_add_u16_alive(
    uint16_t *g_arr,
    const uint32_t *alive_w,
    uint32_t v,
    int32_t dwt
) {
    if (bit_test(alive_w, v)) {
        uint32_t *g32 = reinterpret_cast<uint32_t *>(g_arr);
        uint32_t delta32 = ((v & 1u) != 0u) ? ((uint32_t)dwt << 16) : (uint32_t)dwt;
        atomicAdd(&g32[v >> 1], delta32);
    }
}
#endif

template<bool NEGATE>
LR_FASTLOG_SPARSE_ADD_ATTR void sparse_add_coverers_fastlog(
    uint32_t n_ch,
    const uint32_t *ch_pack,
    uint32_t max_cov_deg,
    uint32_t lane,
    FastLogG *g_arr,
    const uint32_t *alive_w,
    const uint16_t * __restrict__ lc_L,
    uint32_t half_p
) {
    // coverers(j) = (L[pos] - j) mod m + 1: |L| warp-uniform constants, zero table traffic.
    (void)alive_w;
    for (uint32_t base = 0u; base < n_ch; base += 32u) {
#if LR_C2_HALFWARP_POS && !LR_CUDA_FASTLOG_G16
        uint32_t rem_items = n_ch - base;
        uint32_t p_start = 0u;
        uint32_t p_end = max_cov_deg;
        uint32_t sub_lane = lane;
        if (rem_items <= 16u) {
            sub_lane = lane & 15u;
            uint32_t mid = (max_cov_deg >> 1) & ~3u;
            p_start = (lane < 16u) ? 0u : mid;
            p_end = (lane < 16u) ? mid : max_cov_deg;
        }
        uint32_t ci = base + sub_lane;
        bool act = (sub_lane < rem_items);
#else
        uint32_t ci = base + lane;
        bool act = (ci < n_ch);
        uint32_t p_start = 0u;
        uint32_t p_end = max_cov_deg;
#endif
        uint32_t nj = 1u;
        int32_t dwt = 0;
        if (act) {
            uint32_t pk = ch_pack[ci];
            nj = half_p - (pk & 0xFFFFu);
            int32_t raw_dwt = (int32_t)(int16_t)(uint16_t)(pk >> 16);
            dwt = NEGATE ? -raw_dwt : raw_dwt;
        }
#if LR_CUDA_FASTLOG_G16
#if LR_CUDA_FASTLOG_G16_NOATOMIC
        uint16_t dwt16 = (uint16_t)dwt;
        for (uint32_t pos = 0u; pos < max_cov_deg; pos++) {
            uint32_t l0 = lr_load_lc_l_uniform(lc_L, pos);
            if (act) {
                uint32_t v = lc_coverer(l0, nj, half_p);
                g_arr[v] = (uint16_t)(g_arr[v] + dwt16);
            }
            __syncwarp(FULL_MASK);
        }
#else
        if (act) {
            uint32_t pos = 0u;
            for (; pos + 2u <= max_cov_deg; pos += 2u) {
                uint32_t l0 = lr_load_lc_l_uniform(lc_L, pos + 0u);
                uint32_t l1 = lr_load_lc_l_uniform(lc_L, pos + 1u);
                fastlog_atomic_add_u16_alive(g_arr, alive_w, lc_coverer(l0, nj, half_p), dwt);
                fastlog_atomic_add_u16_alive(g_arr, alive_w, lc_coverer(l1, nj, half_p), dwt);
            }
            for (; pos < max_cov_deg; pos++) {
                uint32_t l0 = lr_load_lc_l_uniform(lc_L, pos);
                fastlog_atomic_add_u16_alive(g_arr, alive_w, lc_coverer(l0, nj, half_p), dwt);
            }
        }
#endif
#else
        // Native int32_t g[MAX_H]: pre-shifted uint4 c_lc_L4 loads + sorted t4 address math + red.shared.add.s32.
        if (act) {
#if LR_CUDA_CONST_LC_L
            const uint32_t g_base = (uint32_t)__cvta_generic_to_shared(g_arr + 1);
            const uint4 * __restrict__ l4v = reinterpret_cast<const uint4 *>(c_lc_L4);
            uint32_t p4 = p_start >> 2;
            const uint32_t p4_end = p_end >> 2;
            const uint32_t t4 = (half_p - nj) << 2;
            const uint32_t base_lo = g_base - t4;
            const uint32_t base_hi = base_lo + (half_p << 2);
#if !defined(__CUDA_ARCH__) || __CUDA_ARCH__ >= 1200
            #pragma unroll 1
            for (; p4 + 1u < p4_end; p4 += 2u) {
                uint4 lv0 = l4v[p4];
                uint4 lv1 = l4v[p4 + 1u];
                uint32_t a0 = ((lv0.x >= t4) ? base_lo : base_hi) + lv0.x;
                uint32_t a1 = ((lv0.y >= t4) ? base_lo : base_hi) + lv0.y;
                uint32_t a2 = ((lv0.z >= t4) ? base_lo : base_hi) + lv0.z;
                uint32_t a3 = ((lv0.w >= t4) ? base_lo : base_hi) + lv0.w;
                uint32_t a4 = ((lv1.x >= t4) ? base_lo : base_hi) + lv1.x;
                uint32_t a5 = ((lv1.y >= t4) ? base_lo : base_hi) + lv1.y;
                uint32_t a6 = ((lv1.z >= t4) ? base_lo : base_hi) + lv1.z;
                uint32_t a7 = ((lv1.w >= t4) ? base_lo : base_hi) + lv1.w;
                asm volatile("red.shared.add.s32 [%0], %1;" :: "r"(a0), "r"(dwt));
                asm volatile("red.shared.add.s32 [%0], %1;" :: "r"(a1), "r"(dwt));
                asm volatile("red.shared.add.s32 [%0], %1;" :: "r"(a2), "r"(dwt));
                asm volatile("red.shared.add.s32 [%0], %1;" :: "r"(a3), "r"(dwt));
                asm volatile("red.shared.add.s32 [%0], %1;" :: "r"(a4), "r"(dwt));
                asm volatile("red.shared.add.s32 [%0], %1;" :: "r"(a5), "r"(dwt));
                asm volatile("red.shared.add.s32 [%0], %1;" :: "r"(a6), "r"(dwt));
                asm volatile("red.shared.add.s32 [%0], %1;" :: "r"(a7), "r"(dwt));
            }
            if (p4 < p4_end) {
                uint4 lv = l4v[p4];
                uint32_t a0 = ((lv.x >= t4) ? base_lo : base_hi) + lv.x;
                uint32_t a1 = ((lv.y >= t4) ? base_lo : base_hi) + lv.y;
                uint32_t a2 = ((lv.z >= t4) ? base_lo : base_hi) + lv.z;
                uint32_t a3 = ((lv.w >= t4) ? base_lo : base_hi) + lv.w;
                asm volatile("red.shared.add.s32 [%0], %1;" :: "r"(a0), "r"(dwt));
                asm volatile("red.shared.add.s32 [%0], %1;" :: "r"(a1), "r"(dwt));
                asm volatile("red.shared.add.s32 [%0], %1;" :: "r"(a2), "r"(dwt));
                asm volatile("red.shared.add.s32 [%0], %1;" :: "r"(a3), "r"(dwt));
            }
#else
            #pragma unroll 1
            for (; p4 < p4_end; p4++) {
                uint4 lv = l4v[p4];
                uint32_t a0 = ((lv.x >= t4) ? base_lo : base_hi) + lv.x;
                uint32_t a1 = ((lv.y >= t4) ? base_lo : base_hi) + lv.y;
                uint32_t a2 = ((lv.z >= t4) ? base_lo : base_hi) + lv.z;
                uint32_t a3 = ((lv.w >= t4) ? base_lo : base_hi) + lv.w;
                asm volatile("red.shared.add.s32 [%0], %1;" :: "r"(a0), "r"(dwt));
                asm volatile("red.shared.add.s32 [%0], %1;" :: "r"(a1), "r"(dwt));
                asm volatile("red.shared.add.s32 [%0], %1;" :: "r"(a2), "r"(dwt));
                asm volatile("red.shared.add.s32 [%0], %1;" :: "r"(a3), "r"(dwt));
            }
#endif
            #pragma unroll 1
            for (uint32_t pos = p4_end << 2; pos < p_end; pos++) {
                uint32_t lx = c_lc_L4[pos];
                uint32_t ax = ((lx >= t4) ? base_lo : base_hi) + lx;
                asm volatile("red.shared.add.s32 [%0], %1;" :: "r"(ax), "r"(dwt));
            }
            asm volatile("" ::: "memory");
#else
            uint32_t pos = p_start;
            for (; pos + 4u <= p_end; pos += 4u) {
                uint32_t l0 = lr_load_lc_l_uniform(lc_L, pos + 0u);
                uint32_t l1 = lr_load_lc_l_uniform(lc_L, pos + 1u);
                uint32_t l2 = lr_load_lc_l_uniform(lc_L, pos + 2u);
                uint32_t l3 = lr_load_lc_l_uniform(lc_L, pos + 3u);
                atomicAdd(&g_arr[lc_coverer(l0, nj, half_p)], dwt);
                atomicAdd(&g_arr[lc_coverer(l1, nj, half_p)], dwt);
                atomicAdd(&g_arr[lc_coverer(l2, nj, half_p)], dwt);
                atomicAdd(&g_arr[lc_coverer(l3, nj, half_p)], dwt);
            }
            #pragma unroll 1
            for (; pos < p_end; pos++) {
                uint32_t l0 = lr_load_lc_l_uniform(lc_L, pos);
                atomicAdd(&g_arr[lc_coverer(l0, nj, half_p)], dwt);
            }
#endif
        }
#endif
    }
    __syncwarp(FULL_MASK);
}

#if !LR_CUDA_FASTLOG_NOINLINE_SPARSE_ADD
template<bool NEGATE>
LR_FASTLOG_FLUSH_ATTR void flush_ch_pack_fastlog_rare(
    uint32_t n_ch,
    const uint32_t *ch_pack,
    uint32_t max_cov_deg,
    uint32_t lane,
    FastLogG *g_arr,
    const uint32_t *alive_w,
    const uint16_t * __restrict__ lc_L,
    uint32_t half_p
) {
    __syncwarp(FULL_MASK);
    sparse_add_coverers_fastlog<NEGATE>(n_ch, ch_pack, max_cov_deg, lane, g_arr, alive_w, lc_L, half_p);
}
#endif

// Flush full 32-lane chunks from ch_pack[0..n_ch) before appending `cnt` items so every flush has
// 100% 32/32 lane utilization and CH_CAP=64 holds up to 64 items before flushing.
template<bool NEGATE>
__device__ __forceinline__ void fastlog_flush_full_warps(
    uint32_t &n_ch,
    uint32_t *ch_pack,
    uint32_t max_cov_deg,
    uint32_t lane,
    FastLogG *g_arr,
    const uint32_t *alive_w,
    const uint16_t * __restrict__ lc_L,
    uint32_t half_p
) {
    uint32_t n_flush = n_ch & ~31u;
    if (n_flush == 0u) n_flush = n_ch;
#if LR_CUDA_FASTLOG_NOINLINE_SPARSE_ADD
    __syncwarp(FULL_MASK);
    sparse_add_coverers_fastlog<NEGATE>(n_flush, ch_pack, max_cov_deg, lane, g_arr, alive_w, lc_L, half_p);
#else
    flush_ch_pack_fastlog_rare<NEGATE>(n_flush, ch_pack, max_cov_deg, lane, g_arr, alive_w, lc_L, half_p);
#endif
    uint32_t rem_ch = n_ch - n_flush;
    if (lane < rem_ch) {
        ch_pack[lane] = ch_pack[n_flush + lane];
    }
    __syncwarp(FULL_MASK);
    n_ch = rem_ch;
}

template<uint32_t NW, uint32_t MAX_H>
LR_FASTLOG_HELPER_ATTR uint32_t fastlog_refresh_min_deg(
    const uint32_t *uc,
    const uint32_t *alive_w,
    uint32_t half_p,
    uint32_t lane,
    uint32_t early_deg,
    const LcTabs &lc,
#if LR_C2_W_REG
    bool use_w_tie,
    const FastLogWReg<NW> &wreg
#else
    const uint8_t *w_tie
#endif
) {
    uint32_t best_packed = 0xFFFFFFFFu;
    uint32_t uc_lane_rmd = (lane < NW) ? uc[lane] : 0u;
    uint32_t uc_m = warp_ballot(uc_lane_rmd != 0u);
    const uint32_t early_thr = (early_deg + 1u) << 20;
    #pragma unroll 1
    while (uc_m != 0u) {
        uint32_t k = lr_ctz(uc_m);
        uc_m &= (uc_m - 1u);
        uint32_t uk = warp_shfl(uc_lane_rmd, k);
        uint32_t t = lane + (k << 5);
        if (t < half_p && ((uk >> lane) & 1u) != 0u) {
            const uint32_t *ld_o = lc.ld + (t + half_p - 1u);
            uint32_t d = 0u;
            #pragma unroll
            for (uint32_t w = 0u; w < NW; w++) {
                uint32_t nfw = alive_w[w];
#if LR_C2_BRANCHLESS_RMD
                d += lr_popcnt(lr_ldg(&ld_o[w << 5]) & nfw);
#else
                if (nfw != 0u) {
                    d += lr_popcnt(lr_ldg(&ld_o[w << 5]) & nfw);
                }
#endif
            }
            uint32_t dc = lr_min_u32(d, 255u);
#if LR_C2_W_REG
            uint32_t tie = use_w_tie
                ? wreg.tie_u8(k)
                : (LR_LC_TIEPOS ? t : (uint32_t)lr_ldg(&lc.ex[t]));
#else
            uint32_t tie = (w_tie != nullptr)
                ? (uint32_t)w_tie[t]
                : (LR_LC_TIEPOS ? t : (uint32_t)lr_ldg(&lc.ex[t]));
#endif
            uint32_t pk = (dc << 20) | (tie << 10) | t;
            if (pk < best_packed) best_packed = pk;
        }
        if (early_deg != 0u && warp_any(best_packed < early_thr)) {
            break;
        }
    }
    uint32_t r = warp_min_u32(best_packed);
    return ((r >> 20) << 10) | (r & 1023u);
}

template<uint32_t NW, uint32_t MAX_H, bool EARLY_SURVIVE = false>
LR_FASTLOG_HELPER_ATTR void extract_top_rem_fastlog(
    const uint32_t *alive_w,
    const FastLogG *g_arr,
    uint32_t rem,
    uint32_t sum_w,
    bool write_top_v,
    uint32_t lane,
    FastLogSgScratch<NW, MAX_H> &sg,
    uint32_t &tot_g_out,
    uint32_t &kth_g_out,
    uint32_t &g_next_out,
    uint32_t &min_g_out,
    const LcTabs &lc
#if LR_C2_REG_TOPV
    , uint32_t &my_top_v_out
#endif
) {
#if LR_C2_REG_TOPV
    (void)sg;
    if (write_top_v) my_top_v_out = 0u;
#endif
    uint32_t b1 = 0u;
    uint32_t b2 = 0u;
#if LR_C2_TOP3_EXTRACT
    uint32_t b3 = 0u;
#endif
    uint32_t my_min_g = 0xFFFFFFFFu;
#if LR_C2_TOP3_EXTRACT && LR_LC_TIEPOS
    LR_FASTLOG_UNROLL_K
    for (uint32_t k = 0u; k < NW; k++) {
        uint32_t av = alive_w[k];
        uint32_t v = (k << 5) + lane;
        bool live = ((av >> lane) & 1u) != 0u;
        uint32_t gvu = (uint32_t)g_arr[v];
        uint32_t key = live ? ((gvu << 10) | v) : 0u;
        uint32_t t1 = lr_min_u32(b1, key);
        b1 = lr_max_u32(b1, key);
        uint32_t t2 = lr_min_u32(b2, t1);
        b2 = lr_max_u32(b2, t1);
        b3 = lr_max_u32(b3, t2);
    }
#else
    LR_FASTLOG_UNROLL_K
    for (uint32_t k = 0u; k < NW; k++) {
        uint32_t av = alive_w[k];
        if (av == 0u) continue;
        if (((av >> lane) & 1u) != 0u) {
            uint32_t v = (k << 5) + lane;
            int32_t gvi = (int32_t)g_arr[v];
            uint32_t gvu = (gvi > 0) ? (uint32_t)gvi : 0u;
            if constexpr (!EARLY_SURVIVE) { if (gvu < my_min_g) my_min_g = gvu; }
#if LR_C2_TOP3_EXTRACT
            {
                uint32_t key = (gvu > 0u) ? ((gvu << 10) | (LR_LC_TIEPOS ? v : lc_raw_speed(lc, v))) : 0u;
                uint32_t t1 = lr_min_u32(b1, key);
                b1 = lr_max_u32(b1, key);
                uint32_t t2 = lr_min_u32(b2, t1);
                b2 = lr_max_u32(b2, t1);
                b3 = lr_max_u32(b3, t2);
            }
#else
            if (gvu > 0u) {
                uint32_t key = (gvu << 10) | (LR_LC_TIEPOS ? v : lc_raw_speed(lc, v));
                if (key > b1) {
                    b2 = b1;
                    b1 = key;
                } else if (key > b2) {
                    b2 = key;
                }
            }
#endif
        }
    }
#endif
    uint32_t used_k = 0u;
    uint32_t lane_wins = 0u;
    uint32_t tot_g = 0u;
    uint32_t kth_g = 0u;
    for (uint32_t r = 0u; r < rem; r++) {
        uint32_t g_best = warp_max_u32(b1);
        uint32_t g_val = g_best >> 10;
        if (g_val == 0u) {
#if LR_C2_REG_TOPV
            if (write_top_v && lane == r) my_top_v_out = 0u;
#else
            if (write_top_v && lane == 0u && r < 12u) sg.top_v[r] = 0u;
#endif
            kth_g = 0u;
            break;
        }
        uint32_t best_v = g_best & 1023u;
        if (!LR_LC_TIEPOS) best_v = (uint32_t)lr_ldg(&lc.lg[best_v]) + 1u;
        uint32_t best_k = best_v >> 5;
        uint32_t best_lane = best_v & 31u;
#if LR_C2_REG_TOPV
        if (write_top_v && lane == r) {
            my_top_v_out = best_v;
        }
#else
        if (write_top_v && lane == 0u && r < 12u) {
            sg.top_v[r] = (uint16_t)best_v;
        }
#endif
        tot_g += g_val;
        kth_g = g_val;
        if constexpr (EARLY_SURVIVE) {
            if (!write_top_v && tot_g >= sum_w) break;
        }
        if (tot_g + (rem - 1u - r) * g_val < sum_w) {
            tot_g = 0u;
            break;
        }
        bool i_won = (lane == best_lane);
#if LR_C2_TOP3_EXTRACT
        used_k |= (i_won ? (1u << best_k) : 0u);
        lane_wins += (uint32_t)i_won;
        b1 = i_won ? b2 : b1;
        b2 = i_won ? b3 : b2;
        b3 = i_won ? 0u : b3;
#else
        if (i_won) {
            used_k |= (1u << best_k);
            lane_wins += 1u;
            b1 = b2;
            b2 = 0u;
        }
#endif
#if LR_C2_TOP3_EXTRACT
        bool need_refill = i_won && (lane_wins >= 3u);
        if (r >= 2u && warp_any(need_refill)) {
#else
        bool need_refill = i_won && (lane_wins >= 2u);
        if (warp_any(need_refill)) {
#endif
            if (need_refill) {
                uint32_t nb1 = 0u;
                uint32_t nb2 = 0u;
#if LR_C2_TOP3_EXTRACT
                uint32_t nb3 = 0u;
#endif
                #pragma unroll 1
                for (uint32_t k = 0u; k < NW; k++) {
                    uint32_t av = alive_w[k];
                    if (av == 0u || ((used_k >> k) & 1u) != 0u) continue;
                    if (((av >> lane) & 1u) != 0u) {
                        uint32_t v = (k << 5) + lane;
                        int32_t gvi = (int32_t)g_arr[v];
                        if (gvi > 0) {
                            uint32_t key = ((uint32_t)gvi << 10) | (LR_LC_TIEPOS ? v : lc_raw_speed(lc, v));
                            if (key > nb1) {
#if LR_C2_TOP3_EXTRACT
                                nb3 = nb2;
#endif
                                nb2 = nb1;
                                nb1 = key;
                            } else if (key > nb2) {
#if LR_C2_TOP3_EXTRACT
                                nb3 = nb2;
#endif
                                nb2 = key;
                            }
#if LR_C2_TOP3_EXTRACT
                            else if (key > nb3) {
                                nb3 = key;
                            }
#endif
                        }
                    }
                }
                b1 = nb1;
                b2 = nb2;
#if LR_C2_TOP3_EXTRACT
                b3 = nb3;
#endif
                lane_wins = 0u;
            }
        }
    }
    tot_g_out = tot_g;
    kth_g_out = kth_g;
    if constexpr (!EARLY_SURVIVE) {
        g_next_out = warp_max_u32(b1) >> 10;
        (void)my_min_g;
        min_g_out = 0u;
    } else if (write_top_v) {
        g_next_out = warp_max_u32(b1) >> 10;
    }
}

template<uint32_t NW, uint32_t MAX_H>
__device__ __noinline__ void fastlog_load_item(
    uint32_t half_p,
    uint32_t o3_len,
    const PackedWorkItem<NW> * __restrict__ items,
    uint32_t item_idx,
    FastLogSgScratch<NW, MAX_H> *sg_ptr,
    uint32_t lane,
    const uint16_t * __restrict__ lc_ex,
    const uint16_t * __restrict__ lc_lg
) {
    FastLogSgScratch<NW, MAX_H> &sg = *sg_ptr;
    uint32_t my_c = 0u;
    uint32_t my_f = 0u;
    #pragma unroll 1
    for (uint32_t k = 0u; k < NW; k++) {
        uint32_t j = (k << 5) + lane;
        bool cb = false;
        bool fb = false;
        if (j < half_p) {
            uint32_t et = (uint32_t)lr_ldg(&lc_ex[j]) - 1u;
            cb = ((items[item_idx].covered[et >> 5] >> (et & 31u)) & 1u) != 0u;
        }
        if (j >= 1u && j <= half_p) {
            uint32_t ev = (uint32_t)lr_ldg(&lc_ex[j - 1u]);
            fb = ((items[item_idx].forb[ev >> 5] >> (ev & 31u)) & 1u) != 0u;
        }
        uint32_t cw = warp_ballot(cb);
        uint32_t fw = warp_ballot(fb);
        if (lane == k) {
            my_c = cw;
            my_f = fw;
        }
    }
    if (lane < NW) {
        sg.cur_cov[lane] = my_c;
        sg.cur_forb[lane] = my_f;
        sg.stk_cov[0][lane] = my_c;
        sg.stk_forb[0][lane] = my_f;
    }
    if (lane < 22u) {
        sg.acc[lane] = items[item_idx].acc[lane];
    } else if (lane < 24u) {
        sg.acc[lane] = 0u;
    }
    if (lane == 0u) {
        uint16_t raw_rho = items[item_idx].rho;
        sg.rho = ((uint32_t)raw_rho <= o3_len) ? raw_rho : (uint16_t)o3_len;
        sg.sigma = items[item_idx].sigma;
        sg.t1 = items[item_idx].t1;
        sg.tau = items[item_idx].tau;
        sg.t2 = items[item_idx].t2;
        uint16_t in_bt = items[item_idx].branch_t;
        if (in_bt < 0xFFFEu && (uint32_t)in_bt < half_p) {
            in_bt = lr_ldg(&lc_lg[(uint32_t)in_bt + 1u]);
        }
        sg.meta[0].set_w0(0u, 0u, (uint32_t)items[item_idx].rem);
        sg.meta[0].set_w1((uint32_t)in_bt, (uint32_t)items[item_idx].cand_pos, (uint32_t)items[item_idx].depth, 0u);
    }
    __syncwarp(FULL_MASK);
}

template<uint32_t NW, uint32_t MAX_H>
__device__ __noinline__ void fastlog_spill_stack(
    uint32_t half_p,
    uint32_t max_overflow,
    PackedWorkItem<NW> * __restrict__ overflow_out,
    uint32_t * __restrict__ ctrl,
    int sp,
    FastLogSgScratch<NW, MAX_H> *sg_ptr,
    uint32_t lane,
    const uint16_t * __restrict__ lc_lg
) {
    FastLogSgScratch<NW, MAX_H> &sg = *sg_ptr;
    uint32_t base_ov = 0u;
    if (lane == 0u) {
        uint32_t live_cnt = 0u;
        for (int k = 0; k <= sp; k++) {
            uint32_t sl = sg.meta[k].get_sib_len();
            if (sl > 0u && sg.meta[k].get_cand_pos() >= sl) {
                continue;
            }
            live_cnt += 1u;
        }
        if (live_cnt > 0u) {
            base_ov = atomicAdd(&ctrl[2], live_cnt);
        }
    }
    base_ov = warp_bcast0(base_ov);
    uint32_t out_i = 0u;
    for (int k = 0; k <= sp; k++) {
        uint32_t sl = sg.meta[k].get_sib_len();
        if (sl > 0u && sg.meta[k].get_cand_pos() >= sl) {
            continue;
        }
        uint32_t dst = base_ov + out_i;
        out_i += 1u;
        const uint32_t *lcb = (k == sp) ? sg.cur_cov : sg.stk_cov[k];
        const uint32_t *lfb = (k == sp) ? sg.cur_forb : sg.stk_forb[k];
        uint32_t my_rc = 0u;
        uint32_t my_rf = 0u;
        #pragma unroll 1
        for (uint32_t w = 0u; w < NW; w++) {
            uint32_t t = (w << 5) + lane;
            bool cb = false;
            bool fb = false;
            if (t < half_p) {
                uint32_t jc = (uint32_t)lr_ldg(&lc_lg[t + 1u]);
                cb = ((lcb[jc >> 5] >> (jc & 31u)) & 1u) != 0u;
            }
            if (t >= 1u && t <= half_p) {
                uint32_t jf = (uint32_t)lr_ldg(&lc_lg[t]) + 1u;
                fb = ((lfb[jf >> 5] >> (jf & 31u)) & 1u) != 0u;
            }
            uint32_t cw = warp_ballot(cb);
            uint32_t fw = warp_ballot(fb);
            if (lane == w) {
                my_rc = cw;
                my_rf = fw;
            }
        }
        if (dst < max_overflow) {
            if (lane < NW) {
                overflow_out[dst].covered[lane] = my_rc;
                overflow_out[dst].forb[lane] = my_rf;
            }
            if (lane < 22u) {
                uint32_t kd = sg.meta[k].get_depth();
                overflow_out[dst].acc[lane] = (lane < kd) ? sg.acc[lane] : 0u;
            }
            if (lane == 0u) {
                overflow_out[dst].tau = sg.tau;
                overflow_out[dst].t2 = sg.t2;
                overflow_out[dst].rem = (uint16_t)sg.meta[k].get_rem();
                overflow_out[dst].depth = (uint16_t)sg.meta[k].get_depth();
                overflow_out[dst].branch_t = 0xFFFFu;
                overflow_out[dst].cand_pos = 0u;
                overflow_out[dst].rho = sg.rho;
                overflow_out[dst].sigma = sg.sigma;
                overflow_out[dst].t1 = sg.t1;
                overflow_out[dst]._pad = 0xFFFFu;
            }
        }
    }
    __syncwarp(FULL_MASK);
}

template<uint32_t NW, uint32_t MAX_H>
__device__ __noinline__ void fastlog_rem01_solve(
    uint32_t packed_meta,
    uint32_t max_leaves,
    GpuLeaf * __restrict__ leaves_out,
    uint32_t * __restrict__ ctrl,
    FastLogSgScratch<NW, MAX_H> *sg_ptr,
    const uint32_t * __restrict__ lc_ld,
    const uint16_t * __restrict__ lc_ex
) {
    const uint32_t lane = threadIdx.x & 31u;
    const uint32_t n = packed_meta & 31u;
    const uint32_t half_p = (packed_meta >> 5) & 1023u;
    const uint32_t rem = (packed_meta >> 15) & 3u;
    const bool any_uncov = ((packed_meta >> 17) & 1u) != 0u;
    const uint32_t depth = (packed_meta >> 18) & 31u;
    FastLogSgScratch<NW, MAX_H> &sg = *sg_ptr;
    if (rem == 0u) {
        if (!any_uncov && lane == 0u) {
            emit_leaf(sg.acc, n, 0u, n, max_leaves, leaves_out, ctrl);
        }
        return;
    }
    uint32_t cand = 0u;
    if (lane < NW) {
        uint32_t valid_v = full_word(half_p + 1u, lane);
        if (lane == 0u) valid_v &= ~1u;
        cand = valid_v & ~sg.cur_forb[lane];
    }
    if (any_uncov) {
        #pragma unroll 1
        for (uint32_t tw = 0u; tw < NW; tw++) {
            uint32_t bits = sg.uc[tw];
            uint32_t base_t = tw << 5;
            while (bits != 0u) {
                uint32_t b = lr_ctz(bits);
                bits &= (bits - 1u);
                if (lane < NW) {
                    cand &= lr_ldg(&lc_ld[(base_t + b) + half_p - 1u + (lane << 5)]);
                }
                if (warp_or(cand) == 0u) break;
            }
            if (warp_or(cand) == 0u) break;
        }
    }
    uint32_t my_cnt = lr_popcnt(cand);
    uint32_t my_off = warp_prefix_excl_u32(my_cnt, lane);
    uint32_t tot_cnt = warp_shfl(my_off + my_cnt, 31u);
    if (tot_cnt != 0u) {
        uint32_t base_idx = 0u;
        if (lane == 0u) base_idx = atomicAdd(&ctrl[1], tot_cnt);
        base_idx = warp_bcast0(base_idx);
        uint32_t idx = base_idx + my_off;
        uint32_t base_v = lane << 5;
        while (cand != 0u) {
            uint32_t b = lr_ctz(cand);
            cand &= (cand - 1u);
            emit_leaf_at(sg.acc, n, (uint32_t)lr_ldg(&lc_ex[base_v + b - 1u]), depth, idx, max_leaves, leaves_out);
            idx += 1u;
        }
    }
}

template<uint32_t NW, uint32_t MAX_H>
__device__ __noinline__ void fastlog_rem2_solve(
    uint32_t packed0,
    uint32_t packed1,
    uint32_t max_leaves,
    GpuLeaf * __restrict__ leaves_out,
    uint32_t * __restrict__ ctrl,
    FastLogSgScratch<NW, MAX_H> *sg_ptr,
    const uint32_t * __restrict__ lc_ld,
    const uint16_t * __restrict__ lc_ex,
    const uint16_t * __restrict__ lc_L,
    const uint16_t * __restrict__ lc_o3
) {
    const uint32_t lane = threadIdx.x & 31u;
    const uint32_t n = packed0 & 31u;
    const uint32_t half_p = (packed0 >> 5) & 1023u;
    const uint32_t max_cov_deg = (packed0 >> 15) & 511u;
    const uint32_t depth = (packed0 >> 24) & 31u;
    const uint32_t o3_len = packed1 & 0xFFFFu;
    const uint32_t chosen_bt = packed1 >> 16;
    FastLogSgScratch<NW, MAX_H> &sg = *sg_ptr;
    const LcTabs lc = {lc_ld, lc_ex, nullptr, lc_L, lc_o3};
    uint32_t *cur_forb = sg.cur_forb;
    uint32_t avail_lane = 0u;
    uint32_t saved_forb = 0u;
    if (lane < NW) {
        uint32_t valid_v = full_word(half_p + 1u, lane);
        if (lane == 0u) valid_v &= ~1u;
        saved_forb = cur_forb[lane];
        avail_lane = valid_v & ~saved_forb;
    }
    const uint32_t off1 = max_cov_deg;
    const uint32_t nj_bt = half_p - chosen_bt;
    for (uint32_t cidx = 0u; cidx < off1; cidx++) {
        uint32_t u = lc_coverer(lr_load_lc_l_uniform(lc_L, cidx), nj_bt, half_p);
        if (bit_test(cur_forb, u)) continue;
        uint32_t cand2 = avail_lane;
        if (lane == (u >> 5)) {
            avail_lane &= ~(1u << (u & 31u));
        }
        #pragma unroll 1
        for (uint32_t tw = 0u; tw < NW; tw++) {
            uint32_t bits = sg.uc[tw] & ~lc_word(lc, u, half_p, tw);
            uint32_t base_t = tw << 5;
            while (bits != 0u) {
                uint32_t b = lr_ctz(bits);
                bits &= (bits - 1u);
                if (lane < NW) {
                    cand2 &= lc_word(lc, base_t + b, half_p, lane);
                }
                if (warp_or(cand2) == 0u) break;
            }
            if (warp_or(cand2) == 0u) break;
        }
        if (warp_or(cand2) != 0u) {
            if (sg.rho > 0u) {
                if (lane < NW) {
                    cur_forb[lane] = ~cand2;
                }
                __syncwarp(FULL_MASK);
                apply_o3_forb_lc<NW>(u, (uint32_t)sg.rho, half_p, o3_len, lc, lane, cur_forb);
                if (lane < NW) {
                    cand2 = ~cur_forb[lane];
                    cur_forb[lane] = saved_forb;
                }
                __syncwarp(FULL_MASK);
            }
            uint32_t my_cnt = lr_popcnt(cand2);
            uint32_t my_off = warp_prefix_excl_u32(my_cnt, lane);
            uint32_t tot_cnt = warp_shfl(my_off + my_cnt, 31u);
            if (tot_cnt != 0u) {
                if (lane == 0u) {
                    sg.acc[depth] = (uint16_t)lc_raw_speed(lc, u);
                }
                uint32_t base_idx = 0u;
                if (lane == 0u) base_idx = atomicAdd(&ctrl[1], tot_cnt);
                base_idx = warp_bcast0(base_idx);
                __syncwarp(FULL_MASK);
                uint32_t lidx = base_idx + my_off;
                uint32_t base_v = lane << 5;
                while (cand2 != 0u) {
                    uint32_t b = lr_ctz(cand2);
                    cand2 &= (cand2 - 1u);
                    emit_leaf_at(sg.acc, n, lc_raw_speed(lc, base_v + b), depth + 1u, lidx, max_leaves, leaves_out);
                    lidx += 1u;
                }
                __syncwarp(FULL_MASK);
            }
        }
    }
}

// Returns ((uint64_t)n_ch << 32) | (uint64_t)sum_w (zero reference params).
template<uint32_t NW, uint32_t MAX_H>
__device__ __noinline__ uint64_t fastlog_halve_weights(
    uint32_t half_p,
    uint32_t max_cov_deg,
    FastLogSgScratch<NW, MAX_H> *sg_ptr,
    uint32_t lane,
    const uint16_t * __restrict__ lc_L
#if LR_C2_W_REG
    , FastLogWReg<NW> wreg_halved
#endif
) {
    FastLogSgScratch<NW, MAX_H> &sg = *sg_ptr;
    uint32_t my_sum_w = 0u;
    uint32_t n_ch = 0u;
    fastlog_zero_g<NW, MAX_H>(sg.g, lane);
    __syncwarp(FULL_MASK);
    #pragma unroll 1
    for (uint32_t tw = 0u; tw < NW; tw++) {
        uint32_t t = lane + (tw << 5);
        bool is_uc = false;
        uint32_t wt = 0u;
        if (t < half_p) {
#if LR_C2_W_REG
            wt = wreg_halved.get(tw);
#else
            wt = lr_max_u32(1u, ((uint32_t)sg.w[t]) >> 1);
            sg.w[t] = (uint8_t)wt;
#endif
            if (((sg.uc[tw] >> lane) & 1u) != 0u) {
                is_uc = true;
                my_sum_w += wt;
            }
        }
        uint32_t off, cnt;
        warp_bool_scan(is_uc, lane, off, cnt);
        if (n_ch + cnt > FastLogSgScratch<NW, MAX_H>::CH_CAP) {
            fastlog_flush_full_warps<false>(n_ch, sg.u.ch_pack, max_cov_deg, lane, sg.g, sg.alive_w, lc_L, half_p);
        }
        if (is_uc) {
            sg.u.ch_pack[n_ch + off] = (wt << 16) | t;
        }
        n_ch += cnt;
    }
    uint32_t sum_w = warp_sum_u32(my_sum_w);
    return ((uint64_t)n_ch << 32) | (uint64_t)sum_w;
}

// Returns ((uint64_t)next_cand_pos << 32) | (uint64_t)chosen_v (zero reference params).
template<uint32_t NW, uint32_t MAX_H>
__device__ __noinline__ uint64_t fastlog_pick_fallback(
    uint32_t packed0,
    uint32_t packed1,
    FastLogSgScratch<NW, MAX_H> *sg_ptr,
    const uint32_t * __restrict__ lc_ld,
    const uint16_t * __restrict__ lc_ex,
    const uint16_t * __restrict__ lc_lg,
    const uint16_t * __restrict__ lc_L
) {
    const uint32_t lane = threadIdx.x & 31u;
    const uint32_t half_p = packed0 & 1023u;
    const uint32_t max_cov_deg = (packed0 >> 10) & 511u;
    const uint32_t wgain_min_rem = (packed0 >> 19) & 15u;
    const uint32_t rem = (packed0 >> 23) & 15u;
    const bool fresh = ((packed0 >> 27) & 1u) != 0u;
    const uint32_t bt = packed1 & 0xFFFFu;
    const uint32_t cand_pos = packed1 >> 16;
    FastLogSgScratch<NW, MAX_H> &sg = *sg_ptr;
    const LcTabs lc = {lc_ld, lc_ex, lc_lg, lc_L, nullptr};
    uint32_t chosen_v = 0u;
    uint32_t next_cand_pos = 0u;
    if (bt == 0xFFFEu) {
        uint32_t best_v = 0xFFFFFFFFu;
        for (uint32_t vr = cand_pos + lane; vr <= half_p; vr += 32u) {
            if (vr >= 1u && !bit_test(sg.cur_forb, (uint32_t)lr_ldg(&lc_lg[vr]) + 1u)) {
                if (vr < best_v) best_v = vr;
                break;
            }
        }
        uint32_t g_v = warp_min_u32(best_v);
        if (g_v <= half_p) {
            chosen_v = (uint32_t)lr_ldg(&lc_lg[g_v]) + 1u;
            next_cand_pos = g_v + 1u;
        }
    } else {
        uint32_t len = max_cov_deg;
        const uint32_t nj_b = half_p - bt;
        uint32_t my_best = 0u;
        for (uint32_t pos = 0u; pos < len; pos += 32u) {
            uint32_t idx = pos + lane;
            uint32_t v = (idx < len) ? lc_coverer((uint32_t)lr_ldg(&lc_L[idx]), nj_b, half_p) : 0u;
            bool allowed = (idx < len) && !bit_test(sg.cur_forb, v);
            if (allowed) {
                uint32_t cv_v = 0u;
                if (!fresh || rem < wgain_min_rem) {
                    #pragma unroll
                    for (uint32_t w = 0u; w < NW; w++) {
                        cv_v += lr_popcnt(lc_word(lc, v, half_p, w) & sg.uc[w]);
                    }
                } else {
                    cv_v = lr_min_u32(255u, ((uint32_t)sg.g[v] + 31u) >> 5);
                }
                uint32_t key = (cv_v << 20) | (lc_raw_speed(lc, v) << 10) | v;
                if (key > my_best) my_best = key;
            }
        }
        uint32_t g_best = warp_max_u32(my_best);
        if (g_best != 0u) {
            chosen_v = g_best & 1023u;
        }
    }
    return ((uint64_t)next_cand_pos << 32) | (uint64_t)chosen_v;
}

// Reads initial inh_* from sg.u.inh, writes resulting pre_* back to sg.u.inh.
// Returns ((uint64_t)alive_na << 32) | (uint32_t)status (0=skip, 1=ok, 2=ok+del, 3=pruned).
template<uint32_t NW, uint32_t MAX_H>
LR_FASTLOG_PRER0_ATTR uint64_t fastlog_pre_r0_inh(
    uint32_t half_p,
    uint32_t nw32,
    uint32_t rem,
    bool was_o3_dirty,
    FastLogSgScratch<NW, MAX_H> *sg_ptr,
    uint32_t lane,
    const uint16_t * __restrict__ lc_ex,
    const uint16_t * __restrict__ lc_lg
#if LR_C2_REG_TOPV
    , uint32_t &my_top_v
#endif
) {
    FastLogSgScratch<NW, MAX_H> &sg = *sg_ptr;
    const LcTabs lc = {nullptr, lc_ex, lc_lg, nullptr, nullptr};
    uint32_t pre_sum_w = sg.u.inh.sum_w;
    uint32_t pre_tot_g = sg.u.inh.tot_g;
    uint32_t pre_kth_g = sg.u.inh.kth_g;
    uint32_t pre_g_next = sg.u.inh.g_next;

    uint32_t uk_lane = 0u;
    if (lane < NW) {
        uk_lane = (lane < nw32) ? (full_word(half_p, lane) & ~sg.cur_cov[lane]) : 0u;
        sg.uc[lane] = uk_lane;
    }
    bool pre_any_uc = (warp_or(uk_lane) != 0u);
    __syncwarp(FULL_MASK);
    if (!pre_any_uc) return 0ull;

    uint32_t alive_na = init_alive_w<NW>(sg.cur_forb, half_p, lane, sg.alive_w);
    if (alive_na < rem) return ((uint64_t)alive_na << 32) | 3ull;

    if (was_o3_dirty) {
        uint32_t dummy_min_g = 0u;
        extract_top_rem_fastlog<NW, MAX_H>(
            sg.alive_w, sg.g, rem, pre_sum_w, true, lane, sg,
            pre_tot_g, pre_kth_g, pre_g_next, dummy_min_g, lc
#if LR_C2_REG_TOPV
            , my_top_v
#endif
        );
        __syncwarp(FULL_MASK);
        if (pre_tot_g < pre_sum_w) return ((uint64_t)alive_na << 32) | 3ull;
    }

    uint32_t ub_m1 = pre_tot_g - pre_kth_g;
    uint32_t pre_del_tot = 0u;
    int32_t del_thr = (pre_sum_w > ub_m1) ? (int32_t)lr_min_u32(pre_kth_g, pre_sum_w - ub_m1) : 0;
    if (del_thr > 0) {
        uint32_t del_thr_u = (uint32_t)del_thr;
        #pragma unroll 4
        for (uint32_t k = 0u; k < NW; k++) {
            uint32_t av = sg.alive_w[k];
            bool del_here = (((av >> lane) & 1u) != 0u) & ((uint32_t)sg.g[(k << 5) + lane] < del_thr_u);
            uint32_t dmask = warp_ballot(del_here);
            if (lane == 0u) sg.alive_w[k] = av & ~dmask;
            pre_del_tot += lr_popcnt(dmask);
        }
    }
    __syncwarp(FULL_MASK);

    if (lane == 0u) {
        sg.u.inh.sum_w = pre_sum_w;
        sg.u.inh.tot_g = pre_tot_g;
        sg.u.inh.kth_g = pre_kth_g;
        sg.u.inh.g_next = pre_g_next;
    }
    __syncwarp(FULL_MASK);
    if (pre_del_tot != 0u) {
        alive_na = (alive_na > pre_del_tot) ? (alive_na - pre_del_tot) : 0u;
        if (alive_na < rem) return ((uint64_t)alive_na << 32) | 3ull;
        flush_alive_to_forb<NW>(sg.alive_w, half_p, lane, sg.cur_forb);
        return ((uint64_t)alive_na << 32) | 2ull;
    }
    return ((uint64_t)alive_na << 32) | 1ull;
}

// Writes resulting pre_* to sg.u.inh.
// Returns ((uint64_t)alive_na << 32) | (uint32_t)status (0=skip, 1=ok, 2=ok+del, 3=pruned).
template<uint32_t NW, uint32_t MAX_H>
LR_FASTLOG_PRER0_ATTR uint64_t fastlog_pre_r0_warm(
    uint32_t half_p,
    uint32_t nw32,
    uint32_t max_cov_deg,
    uint32_t rem,
    FastLogSgScratch<NW, MAX_H> *sg_ptr,
    uint32_t lane,
    const uint16_t * __restrict__ lc_ex,
    const uint16_t * __restrict__ lc_lg,
    const uint16_t * __restrict__ lc_L
#if LR_C2_W_REG
    , FastLogWReg<NW> &wreg
#endif
#if LR_C2_B1_SYMDIFF
    , uint32_t &g_uc_lane, uint32_t &g_valid_lane, uint32_t &g_sum_w
#endif
#if LR_C2_REG_TOPV
    , uint32_t &my_top_v
#endif
) {
    FastLogSgScratch<NW, MAX_H> &sg = *sg_ptr;
    const LcTabs lc = {nullptr, lc_ex, lc_lg, lc_L, nullptr};
    uint32_t uk_lane = 0u;
    if (lane < NW) {
        uk_lane = (lane < nw32) ? (full_word(half_p, lane) & ~sg.cur_cov[lane]) : 0u;
        sg.uc[lane] = uk_lane;
    }
    bool pre_any_uc = (warp_or(uk_lane) != 0u);
    __syncwarp(FULL_MASK);
    if (!pre_any_uc) return 0ull;

    uint32_t alive_na = init_alive_w<NW>(sg.cur_forb, half_p, lane, sg.alive_w);
    if (alive_na < rem) return ((uint64_t)alive_na << 32) | 3ull;

    uint32_t n_pre_ch = 0u;
    uint32_t pre_sum_w = 0u;
#if LR_C2_B1_SYMDIFF
    uint32_t al_lane = (lane < NW) ? sg.alive_w[lane] : 0u;
    bool valid_all = (warp_or(al_lane & ~g_valid_lane) == 0u);
    uint32_t diff_lane = uk_lane ^ g_uc_lane;
    bool use_sd = valid_all && (warp_sum_u32(lr_popcnt(diff_lane)) < warp_sum_u32(lr_popcnt(uk_lane)));
    if (!use_sd) {
        fastlog_zero_g<NW, MAX_H>(sg.g, lane);
        __syncwarp(FULL_MASK);
    }
    uint32_t chg_lane = use_sd ? diff_lane : uk_lane;
    uint32_t add_lane = use_sd ? (uk_lane & ~g_uc_lane) : uk_lane;
    int32_t my_dsum = 0;
#if LR_C2_W_REG && !LR_C2_W16
    uint32_t _sd1_m = warp_ballot((lane < NW) && (chg_lane != 0u));
    #pragma unroll 1
    while (_sd1_m != 0u) {
        uint32_t k = lr_ctz(_sd1_m);
        _sd1_m &= (_sd1_m - 1u);
        uint32_t chg_w = warp_shfl(chg_lane, k);
        uint32_t add_w = warp_shfl(add_lane, k);
        uint32_t t = lane + (k << 5);
        bool is_d = (t < half_p) && (((chg_w >> lane) & 1u) != 0u);
        int32_t w_signed = 0;
        uint32_t _rw_sd = wreg.get_word(k >> 2);
        if (is_d) {
            int32_t wt = (int32_t)((_rw_sd >> ((k & 3u) << 3)) & 0xFFu);
            w_signed = (((add_w >> lane) & 1u) != 0u) ? wt : -wt;
            my_dsum += w_signed;
        }
#else
    #pragma unroll 1
    for (uint32_t k = 0u; k < NW; k++) {
        uint32_t chg_w = warp_shfl(chg_lane, k);
        if (chg_w == 0u) continue;
        uint32_t add_w = warp_shfl(add_lane, k);
        uint32_t t = lane + (k << 5);
        bool is_d = (t < half_p) && (((chg_w >> lane) & 1u) != 0u);
        int32_t w_signed = 0;
        if (is_d) {
#if LR_C2_W_REG
            int32_t wt = (int32_t)lr_max_u32(1u, wreg.get(k));
#else
            int32_t wt = (int32_t)lr_max_u32(1u, (uint32_t)sg.w[t]);
#endif
            w_signed = (((add_w >> lane) & 1u) != 0u) ? wt : -wt;
            my_dsum += w_signed;
        }
#endif
        uint32_t off, cnt;
        warp_bool_scan(is_d, lane, off, cnt);
        if (n_pre_ch + cnt > FastLogSgScratch<NW, MAX_H>::CH_CAP) {
            fastlog_flush_full_warps<false>(n_pre_ch, sg.u.ch_pack, max_cov_deg, lane, sg.g, sg.alive_w, lc_L, half_p);
        }
        if (is_d) {
            sg.u.ch_pack[n_pre_ch + off] = __byte_perm(t, (uint32_t)w_signed, 0x5410u);
        }
        n_pre_ch += cnt;
    }
    __syncwarp(FULL_MASK);
    pre_sum_w = (uint32_t)((use_sd ? (int32_t)g_sum_w : 0) + warp_sum_i32(my_dsum));
    g_uc_lane = uk_lane;
    if (!use_sd) g_valid_lane = 0xFFFFFFFFu;
    g_sum_w = pre_sum_w;
#else
    {
        uint32_t my_pre_sum = 0u;
        fastlog_zero_g<NW, MAX_H>(sg.g, lane);
        __syncwarp(FULL_MASK);
        #pragma unroll 1
        for (uint32_t k = 0u; k < NW; k++) {
            uint32_t ukw = sg.uc[k];
            if (ukw == 0u) continue;
            uint32_t t = lane + (k << 5);
            bool is_uc = (t < half_p) && (((ukw >> lane) & 1u) != 0u);
#if LR_C2_W_REG
            uint32_t wt = is_uc ? lr_max_u32(1u, wreg.get(k)) : 0u;
            if (is_uc) {
                my_pre_sum += wt;
            }
#else
            uint32_t wt = is_uc ? lr_max_u32(1u, (uint32_t)sg.w[t]) : 0u;
            if (is_uc) {
                sg.w[t] = (uint8_t)wt;
                my_pre_sum += wt;
            }
#endif
            uint32_t off, cnt;
            warp_bool_scan(is_uc, lane, off, cnt);
            if (n_pre_ch + cnt > FastLogSgScratch<NW, MAX_H>::CH_CAP) {
                fastlog_flush_full_warps<false>(n_pre_ch, sg.u.ch_pack, max_cov_deg, lane, sg.g, sg.alive_w, lc_L, half_p);
            }
            if (is_uc) {
                sg.u.ch_pack[n_pre_ch + off] = (wt << 16) | t;
            }
            n_pre_ch += cnt;
        }
        __syncwarp(FULL_MASK);
        pre_sum_w = warp_sum_u32(my_pre_sum);
    }
#endif
    if (n_pre_ch > 0u) {
        sparse_add_coverers_fastlog<false>(n_pre_ch, sg.u.ch_pack, max_cov_deg, lane, sg.g, sg.alive_w, lc_L, half_p);
    }
    uint32_t pre_tot_g = 0u, pre_kth_g = 0u, pre_g_next = 0u, pre_min_g = 0u;
    extract_top_rem_fastlog<NW, MAX_H>(
        sg.alive_w, sg.g, rem, pre_sum_w, true, lane, sg,
        pre_tot_g, pre_kth_g, pre_g_next, pre_min_g, lc
#if LR_C2_REG_TOPV
        , my_top_v
#endif
    );
    __syncwarp(FULL_MASK);
    if (pre_tot_g < pre_sum_w) return ((uint64_t)alive_na << 32) | 3ull;

    uint32_t ub_m1 = pre_tot_g - pre_kth_g;
    uint32_t pre_del_tot = 0u;
    (void)pre_min_g;
    if (pre_sum_w > ub_m1) {
        uint32_t del_thr_u = lr_min_u32(pre_kth_g, pre_sum_w - ub_m1);
        if (del_thr_u > 0u) {
            #pragma unroll 4
            for (uint32_t k = 0u; k < NW; k++) {
                uint32_t av = sg.alive_w[k];
                bool del_here = (((av >> lane) & 1u) != 0u) & ((uint32_t)sg.g[(k << 5) + lane] < del_thr_u);
                uint32_t dmask = warp_ballot(del_here);
                if (lane == 0u) sg.alive_w[k] = av & ~dmask;
                pre_del_tot += lr_popcnt(dmask);
            }
        }
        __syncwarp(FULL_MASK);
    }
    if (lane == 0u) {
        sg.u.inh.sum_w = pre_sum_w;
        sg.u.inh.tot_g = pre_tot_g;
        sg.u.inh.kth_g = pre_kth_g;
        sg.u.inh.g_next = pre_g_next;
    }
    __syncwarp(FULL_MASK);
    if (pre_del_tot != 0u) {
        alive_na = (alive_na > pre_del_tot) ? (alive_na - pre_del_tot) : 0u;
        if (alive_na < rem) return ((uint64_t)alive_na << 32) | 3ull;
        flush_alive_to_forb<NW>(sg.alive_w, half_p, lane, sg.cur_forb);
        return ((uint64_t)alive_na << 32) | 2ull;
    }
    return ((uint64_t)alive_na << 32) | 1ull;
}

// Builds sorted sibling list + runs lookahead + saves quantized uint16_t stk_sib_vd[sp].
// Writes child-0 inherited dual state to sg.u.inh when captured.
// Returns ((uint64_t)alive_na << 32) | ((prunes_added << 2) | (inh_ready ? 2 : 0) | (pruned_in_up ? 1 : 0)).
template<uint32_t NW, uint32_t MAX_H>
LR_FASTLOG_SIB_ATTR uint64_t fastlog_sibling_build_and_lookahead(
    uint32_t half_p,
    uint32_t max_cov_deg,
    uint32_t gpu_flags,
    uint32_t wgain_min_rem,
    FastLogSgScratch<NW, MAX_H> *sg_ptr,
    int sp,
    uint32_t chosen_bt,
    uint32_t sum_w,
    uint32_t tot_g,
    uint32_t g_next,
    uint32_t alive_na,
    uint32_t lane,
    const uint32_t * __restrict__ lc_ld,
    const uint16_t * __restrict__ lc_ex,
    const uint16_t * __restrict__ lc_lg,
    const uint16_t * __restrict__ lc_L
#if LR_C2_W_REG
    , const FastLogWReg<NW> &wreg
#endif
#if LR_C2_B1_SYMDIFF
    , uint32_t &g_uc_lane, uint32_t &g_sum_w
#endif
#if LR_C2_REG_TOPV
    , uint32_t &my_top_v
#endif
) {
    FastLogSgScratch<NW, MAX_H> &sg = *sg_ptr;
    const LcTabs lc = {lc_ld, lc_ex, lc_lg, lc_L, nullptr};
    FastLogFrameMeta &F = sg.meta[sp];
    uint32_t *cur_forb = sg.cur_forb;
    uint32_t prunes_added = 0u;
    uint32_t inh_flag = 0u;
    uint32_t m_reg = 0u;
    const uint32_t clen = max_cov_deg;
    const uint32_t nj_bt = half_p - chosen_bt;
    for (uint32_t pos = 0u; pos < clen; pos += 32u) {
        uint32_t idx = pos + lane;
        uint32_t v = (idx < clen) ? lc_coverer(lr_load_lc_l_uniform(lc_L, idx), nj_bt, half_p) : 0u;
        bool is_cov = (v != 0u) && !bit_test(cur_forb, v);
        uint32_t off, cnt;
        warp_bool_scan(is_cov, lane, off, cnt);
        uint32_t base_m = m_reg;
        m_reg = lr_min_u32(32u, base_m + cnt);
        if (is_cov && (base_m + off) < 32u) {
#if LR_C2_NO_CVU
            int32_t gvi_c = (int32_t)sg.g[v];
            uint32_t gv_s = (gvi_c > 0) ? (uint32_t)gvi_c : 0u;
            uint32_t g_key = lr_min_u32(gv_s >> 4, 131071u);
            uint32_t v_key = lc_raw_speed(lc, v);
            sg.u.sib.sort_k[base_m + off] = (g_key << 15) | (v_key << 5) | (base_m + off);
#else
            const uint32_t *ld_v = lc_ld + (v + half_p - 1u);
            uint32_t cvu = 0u;
            #pragma unroll
            for (uint32_t w = 0u; w < NW; w++) {
                uint32_t uw = sg.uc[w];
                if (uw != 0u) cvu += lr_popcnt(lr_ldg(&ld_v[w << 5]) & uw);
            }
            uint32_t v_key = lc_raw_speed(lc, v);
            sg.u.sib.sort_k[base_m + off] = (cvu << 15) | (v_key << 5) | (base_m + off);
#endif
            sg.u.sib.sib_v[base_m + off] = (uint16_t)v;
        }
    }
    __syncwarp(FULL_MASK);
    uint32_t m = m_reg;
    uint32_t sort_k = (lane < m) ? sg.u.sib.sort_k[lane] : 0u;
    uint32_t sorted_k = simd_bitonic_sort_desc_32(sort_k, lane);
    uint32_t v_lane = (lane < m) ? (uint32_t)sg.u.sib.sib_v[sorted_k & 31u] : 0u;
    uint32_t gv_lane = (lane < m) ? (uint32_t)sg.g[v_lane] : 0u;
    uint32_t drop_lane = (lane < m && gv_lane > g_next) ? lr_min_u32(65535u, gv_lane - g_next) : 0u;
    uint32_t vd_lane = (lane < m) ? ((drop_lane << 10) | v_lane) : 0u;
    uint32_t sib_slack_local = (tot_g >= sum_w) ? (tot_g - sum_w) : 0u;
    if (sib_slack_local > 0x00FFFFFFu) {
        drop_lane = 0u;
        vd_lane = (lane < m) ? v_lane : 0u;
        sib_slack_local = 0x00FFFFFFu;
    }
    uint32_t prior_drop = warp_prefix_excl_u32(drop_lane, lane);
    uint32_t m_eff = lr_popcnt(warp_ballot(lane < m && prior_drop <= sib_slack_local));
    m = m_eff;
    if (lane >= m) vd_lane = 0u;
    const uint32_t f_rem = F.get_rem();
    const uint32_t f_dep = F.get_depth();
    if (lane == 0u) {
        F.set_w0(sib_slack_local, 0u, f_rem);
        F.set_w1(chosen_bt, 0u, f_dep, m);
    }
    __syncwarp(FULL_MASK);

    uint32_t cap_sum_w = 0u, cap_tot_g = 0u, cap_kth_g = 0u, cap_g_next = 0u;
    if (((gpu_flags & 524288u) != 0u) && f_rem >= 3u && m >= 1u) {
        const bool s6_algo = (gpu_flags & 134217728u) == 0u;
        const bool use_child0_inh = (gpu_flags & 4194304u) != 0u;
        const bool skip_root_la = s6_algo && (sp == 0);
        uint32_t keep_mask = skip_root_la
            ? (((m >= 32u) ? 0xFFFFFFFFu : ((1u << m) - 1u)) & ~1u)
            : 0u;
        const int start_si = skip_root_la ? 0 : ((int)m - 1);
        // Direct sibling-to-sibling symmetric-difference delta D(prev) Δ D(cur):
        // keeps `prev_sub_lane` (1 reg/lane) so sg.g transitions directly si -> si-1
        // in a single pass with zero restore ATOMS.ADD and 0 B extra SMEM.
        uint32_t prev_sub_lane = 0u;
        for (int si = start_si; si >= 0; si--) {
            uint32_t vd = warp_shfl(vd_lane, (uint32_t)si);
            uint32_t sv = vd & 1023u;
            uint32_t g_sv = warp_shfl(gv_lane, (uint32_t)si);
            uint32_t c_sum_w = (sum_w > g_sv) ? (sum_w - g_sv) : 0u;
            bool pruned_sv = false;
            uint32_t c_tot = 0u;
            uint32_t c_kth = 0u;
            uint32_t c_g_next = 0u;
            if (c_sum_w > 0u) {
                uint32_t cur_sub_lane = (lane < NW) ? (sg.uc[lane] & lc_word(lc, sv, half_p, lane)) : 0u;
                uint32_t add_lane = prev_sub_lane & ~cur_sub_lane;
                uint32_t chg_lane = prev_sub_lane ^ cur_sub_lane;
                uint32_t n_dwm = 0u;
                uint32_t chg_wmask = warp_ballot((lane < NW) && (chg_lane != 0u));
                #pragma unroll 1
                while (chg_wmask != 0u) {
                    uint32_t tw = lr_ctz(chg_wmask);
                    chg_wmask &= (chg_wmask - 1u);
                    uint32_t chg_w = warp_shfl(chg_lane, tw);
                    uint32_t add_w = warp_shfl(add_lane, tw);
                    uint32_t t = lane + (tw << 5);
                    bool is_d = (t < half_p) && (((chg_w >> lane) & 1u) != 0u);
                    uint32_t off, cnt;
                    warp_bool_scan(is_d, lane, off, cnt);
                    if (n_dwm + cnt > FastLogSgScratch<NW, MAX_H>::CH_CAP) {
                        fastlog_flush_full_warps<false>(n_dwm, sg.u.ch_pack, max_cov_deg, lane, sg.g, sg.alive_w, lc_L, half_p);
                    }
#if LR_C2_W_REG && !LR_C2_W16
                    uint32_t _rw_s = wreg.get_word(tw >> 2);
                    if (is_d) {
                        int32_t wt = (int32_t)((_rw_s >> ((tw & 3u) << 3)) & 0xFFu);
                        int32_t w_signed = (((add_w >> lane) & 1u) != 0u) ? wt : -wt;
                        sg.u.ch_pack[n_dwm + off] = __byte_perm(t, (uint32_t)w_signed, 0x5410u);
                    }
#else
                    if (is_d) {
#if LR_C2_W_REG
                        int32_t wt = (int32_t)wreg.get(tw);
                        int32_t w_signed = (((add_w >> lane) & 1u) != 0u) ? wt : -wt;
#else
                        int32_t w_signed = (((add_w >> lane) & 1u) != 0u)
                            ? (int32_t)sg.w[t]
                            : -(int32_t)sg.w[t];
#endif
                        sg.u.ch_pack[n_dwm + off] = __byte_perm(t, (uint32_t)w_signed, 0x5410u);
                    }
#endif
                    n_dwm += cnt;
                }
                __syncwarp(FULL_MASK);
                if (n_dwm > 0u) {
                    sparse_add_coverers_fastlog<false>(n_dwm, sg.u.ch_pack, max_cov_deg, lane, sg.g, sg.alive_w, lc_L, half_p);
                }
                prev_sub_lane = cur_sub_lane;
#if LR_C2_B1_SYMDIFF
                g_uc_lane = (lane < NW) ? (sg.uc[lane] & ~prev_sub_lane) : 0u;
                g_sum_w = c_sum_w;
#endif
                uint32_t c_rem = f_rem - 1u;
                uint32_t c_dummy_min = 0u;
                extract_top_rem_fastlog<NW, MAX_H, true>(
                    sg.alive_w, sg.g, c_rem, c_sum_w, (use_child0_inh && si == 0), lane, sg,
                    c_tot, c_kth, c_g_next, c_dummy_min, lc
#if LR_C2_REG_TOPV
                    , my_top_v
#endif
                );
#if !LR_C2_REG_TOPV
                if (use_child0_inh && si == 0) {
                    __syncwarp(FULL_MASK);
                }
#endif
                if (c_tot < c_sum_w) {
                    pruned_sv = true;
                }
            }
            if (pruned_sv) {
                prunes_added += 1u;
                uint32_t drop_sv = vd >> 10;
                if (drop_sv > sib_slack_local) {
                    keep_mask = 0u;
                    break;
                }
                sib_slack_local -= drop_sv;
                if (lane == 0u) {
                    bit_set(cur_forb, sv);
                    sg.alive_w[sv >> 5] &= ~(1u << (sv & 31u));
                }
                alive_na = (alive_na > 0u) ? (alive_na - 1u) : 0u;
                __syncwarp(FULL_MASK);
            } else {
                keep_mask |= (1u << (uint32_t)si);
                if (use_child0_inh && si == 0 && c_sum_w > 0u && (f_rem - 1u) >= wgain_min_rem) {
                    cap_sum_w = c_sum_w;
                    cap_tot_g = c_tot;
                    cap_kth_g = c_kth;
                    cap_g_next = c_g_next;
                    inh_flag = 2u;
                }
            }
        }
        uint32_t out_m = lr_popcnt(keep_mask);
        if (out_m == 0u) {
            return ((uint64_t)alive_na << 32) | (uint64_t)((prunes_added << 2) | 1u);
        }
        bool kept = (lane < m) && (((keep_mask >> lane) & 1u) != 0u);
        uint32_t k_off, k_cnt;
        warp_bool_scan(kept, lane, k_off, k_cnt);
        (void)k_cnt;
        __syncwarp(FULL_MASK);
        if (kept) sg.u.ch_pack[k_off] = vd_lane;
        if (lane == 0u) {
            F.set_w0(sib_slack_local, 0u, f_rem);
            F.set_w1(chosen_bt, 0u, f_dep, out_m);
        }
        __syncwarp(FULL_MASK);
        m = out_m;
        vd_lane = (lane < m) ? sg.u.ch_pack[lane] : 0u;
        __syncwarp(FULL_MASK);
        if (inh_flag != 0u && lane == 0u) {
            sg.u.inh.sum_w = cap_sum_w;
            sg.u.inh.tot_g = cap_tot_g;
            sg.u.inh.kth_g = cap_kth_g;
            sg.u.inh.g_next = cap_g_next;
        }
    }

    // Sound conservative 6-bit drop quantization into stk_sib_pool (sp=0:32, sp=1:16, sp>=2:8).
    const uint32_t cap_sp = (sp == 0) ? 32u : ((sp == 1) ? 16u : 8u);
    if (m <= cap_sp && sp < (int)(FastLogSgScratch<NW, MAX_H>::MAX_STK - 1u)) {
        uint32_t sib_sh = (sib_slack_local < 63u) ? 0u : (27u - (uint32_t)__clz((int)sib_slack_local));
        uint32_t drop_q = lr_min_u32(63u, (vd_lane >> 10) >> sib_sh);
        if (lane < cap_sp) {
            const uint32_t sib_base = (sp == 0) ? 0u : ((sp == 1) ? 32u : (48u + ((uint32_t)(sp - 2) << 3)));
            uint16_t vd16 = (lane < m) ? (uint16_t)((drop_q << 10) | (vd_lane & 1023u)) : (uint16_t)0u;
            sg.stk_sib_pool[sib_base + lane] = vd16;
        }
        if (lane == 0u) {
            F.set_slack_shift(sib_slack_local, sib_sh);
        }
    } else {
        if (lane == 0u) {
            F.set_w0(sib_slack_local, 0u, f_rem);
            F.set_w1(chosen_bt, 0u, f_dep, 0u);
        }
        inh_flag = 0u;
    }
    __syncwarp(FULL_MASK);
    return ((uint64_t)alive_na << 32) | (uint64_t)((prunes_added << 2) | inh_flag);
}

#if LR_C2_W_REG && !LR_C2_W16
template<uint32_t NW>
__device__ __noinline__ FastLogWReg<NW> fastlog_load_warm_w(
    uint32_t half_p,
    const uint8_t * __restrict__ warm_w_buf,
    uint32_t wwid,
    const uint16_t * __restrict__ lc_ex,
    uint32_t lane
) {
    FastLogWReg<NW> wreg;
    const uint8_t *wp = warm_w_buf + ((size_t)wwid << 9);
    #pragma unroll
    for (uint32_t wi = 0u; wi < FastLogWReg<NW>::NREG; wi++) {
        uint32_t rw = 0u;
        #pragma unroll
        for (uint32_t b = 0u; b < 4u; b++) {
            uint32_t k = (wi << 2) + b;
            uint32_t wv = 96u;
            if (k < NW) {
                uint32_t j = (k << 5) + lane;
                if (j < half_p) {
                    uint32_t raw_t = (uint32_t)lr_ldg(&lc_ex[j]) - 1u;
                    wv = lr_max_u32(1u, (uint32_t)lr_ldg(&wp[raw_t]));
                }
            }
            rw |= (wv << (b << 3));
        }
        wreg.set_word(wi, rw);
    }
    return wreg;
}
#endif

template<uint32_t NW, uint32_t MAX_H>
__device__ void cover_dfs_fastlog_impl(
    const GpuParams &params,
    const PackedWorkItem<NW> * __restrict__ items,
    PackedWorkItem<NW> * __restrict__ overflow_out,
    GpuLeaf * __restrict__ leaves_out,
    uint32_t * __restrict__ ctrl,
    FastLogSgScratch<NW, MAX_H> &sg,
    uint32_t lane,
    const LcTabs &lc,
    const uint8_t * __restrict__ warm_w_buf
) {
    if (lane == 0u) {
        sg.local_nodes = 0u;
        sg.local_prunes = 0u;
    }

    for (;;) {
        uint32_t item_idx = 0u;
        if (lane == 0u) {
            item_idx = atomicAdd(&ctrl[0], 1u);
        }
        item_idx = warp_bcast0(item_idx);
        if (item_idx >= params.num_items) {
            if (lane == 0u) {
                atomicAdd(&ctrl[3], 1u);
            }
            break;
        }

        fastlog_load_item<NW, MAX_H>(params.half_p, params.o3_len, items, item_idx, &sg, lane, lc.ex, lc.lg);

#if LR_C2_W_REG && !LR_C2_W16
        uint32_t wwid = warp_bcast0((lane == 0u) ? (uint32_t)items[item_idx]._pad : 0u);
        bool init_w_warm = (warm_w_buf != nullptr && wwid < 0xFFFEu);
        FastLogWReg<NW> wreg;
        if (init_w_warm) {
            wreg = fastlog_load_warm_w<NW>(params.half_p, warm_w_buf, wwid, lc.ex, lane);
        } else {
            wreg.fill(96u);
        }
#elif LR_C2_W_REG
        (void)warm_w_buf;
        bool init_w_warm = false;
        FastLogWReg<NW> wreg;
        wreg.fill(512u);
#else
        (void)warm_w_buf;
        bool init_w_warm = false;
#endif
        if (lane == 0u) {
            sg.outer_sp = 0;
            sg.outer_iters = 0u;
            sg.outer_flags = init_w_warm ? 1u : 0u;
            sg.outer_g_sum_w = 0u;
            sg.outer_alive_na = 0u;
        }
        __syncwarp(FULL_MASK);
#if LR_C2_B1_SYMDIFF
        uint32_t g_uc_lane = 0u;
        uint32_t g_valid_lane = 0u;
#endif
#if LR_C2_REG_TOPV
        uint32_t my_top_v = 0u;
#endif

        while ((int)sg.outer_sp >= 0) {
            const int sp_cur = (int)sg.outer_sp;
            uint32_t *cur_cov = sg.cur_cov;
            uint32_t *cur_forb = sg.cur_forb;
            const bool fresh_now = (sg.meta[sp_cur].get_branch_t() == 0xFFFFu);
            if (lane == 0u) {
                uint8_t fl = sg.outer_flags;
                sg.outer_flags = fresh_now ? (uint8_t)(fl | 8u) : (uint8_t)(fl & ~8u);
            }
            __syncwarp(FULL_MASK);

            if (fresh_now) {
                uint32_t do_spill_u = 0u;
                if (lane == 0u) {
                    uint32_t iters_now = (uint32_t)sg.outer_iters;
                    bool fast_rem2_on = ((params.gpu_flags & 33554432u) != 0u);
                    bool spill = (iters_now >= params.step_budget) || (sp_cur >= (int)(FastLogSgScratch<NW, MAX_H>::MAX_STK - 1u) && sg.meta[sp_cur].get_rem() >= (fast_rem2_on ? 3u : 2u));
                    bool tight = (params.max_leaves < 4096u || params.max_overflow < 256u);
                    if (!spill && (tight || (iters_now & 15u) == 0u)) {
                        uint32_t cur_leaves = global_load_relaxed_u32(&ctrl[1]);
                        uint32_t cur_ov = global_load_relaxed_u32(&ctrl[2]);
                        uint32_t leaf_margin = (params.max_leaves >= 4096u) ? 1024u : 0u;
                        uint32_t ov_margin = (params.max_overflow >= 256u) ? 64u : 0u;
                        if (cur_leaves + leaf_margin >= params.max_leaves
                            || cur_ov + ov_margin >= params.max_overflow) {
                            spill = true;
                        }
                        if (!spill && ((params.gpu_flags & 536870912u) != 0u) && params.num_items >= 2048u && iters_now >= 96u) {
                            uint32_t cur_claimed = global_load_relaxed_u32(&ctrl[0]);
                            if (cur_claimed >= params.num_items) {
                                uint32_t done_w = global_load_relaxed_u32(&ctrl[3]);
                                uint32_t tot_warps = gridDim.x * (blockDim.x >> 5);
                                if ((done_w << 2) >= tot_warps) {
                                    spill = true;
                                }
                            }
                        }
                    }
                    do_spill_u = spill ? 1u : 0u;
                }
                do_spill_u = warp_bcast0(do_spill_u);
                if (do_spill_u != 0u) {
                    fastlog_spill_stack<NW, MAX_H>(params.half_p, params.max_overflow, overflow_out, ctrl, sp_cur, &sg, lane, lc.lg);
                    if (lane == 0u) sg.outer_sp = -1;
                    __syncwarp(FULL_MASK);
                    break;
                }

                if (lane == 0u) {
                    sg.local_nodes += 1u;
                    sg.outer_iters = (uint16_t)(sg.outer_iters + 1u);
                }

                bool pre_r0_ok = false;
                bool pre_r0_del = false;
                bool pre_prune_node = false;

                uint32_t cur_rem = sg.meta[sp_cur].get_rem();
                uint8_t fl0 = sg.outer_flags;
                if (((fl0 & 2u) != 0u) && cur_rem >= params.wgain_min_rem && cur_rem >= 2u) {
                    bool was_o3_dirty = ((fl0 & 4u) != 0u);
                    if (lane == 0u) sg.outer_flags = (uint8_t)(fl0 & ~6u);
                    uint64_t res = fastlog_pre_r0_inh<NW, MAX_H>(
                        params.half_p, params.nw32, cur_rem, was_o3_dirty,
                        &sg, lane, lc.ex, lc.lg
#if LR_C2_REG_TOPV
                        , my_top_v
#endif
                    );
                    if (lane == 0u) sg.outer_alive_na = (uint16_t)(res >> 32);
                    uint32_t st = (uint32_t)res;
                    if (st == 3u) pre_prune_node = true;
                    else if (st >= 1u) { pre_r0_ok = true; pre_r0_del = (st == 2u); }
                } else {
                    if (lane == 0u) sg.outer_flags = (uint8_t)(fl0 & ~6u);
                }

                if (!pre_r0_ok && !pre_prune_node && ((fl0 & 1u) != 0u) && ((params.gpu_flags & 4096u) != 0u) && cur_rem >= params.wgain_min_rem && cur_rem >= 2u) {
#if LR_C2_B1_SYMDIFF
                    uint32_t tmp_g_sum_w = sg.outer_g_sum_w;
#endif
                    uint64_t res = fastlog_pre_r0_warm<NW, MAX_H>(
                        params.half_p, params.nw32, params.max_cov_deg, cur_rem,
                        &sg, lane, lc.ex, lc.lg, lc.L
#if LR_C2_W_REG
                        , wreg
#endif
#if LR_C2_B1_SYMDIFF
                        , g_uc_lane, g_valid_lane, tmp_g_sum_w
#endif
#if LR_C2_REG_TOPV
                        , my_top_v
#endif
                    );
#if LR_C2_B1_SYMDIFF
                    if (lane == 0u) sg.outer_g_sum_w = tmp_g_sum_w;
#endif
                    if (lane == 0u) sg.outer_alive_na = (uint16_t)(res >> 32);
                    uint32_t st = (uint32_t)res;
                    if (st == 3u) pre_prune_node = true;
                    else if (st >= 1u) { pre_r0_ok = true; pre_r0_del = (st == 2u); }
                }
                if (lane == 0u) {
                    uint8_t fl1 = (uint8_t)(sg.outer_flags & ~0x70u);
                    if (pre_r0_ok) fl1 |= 0x10u;
                    if (pre_r0_del) fl1 |= 0x20u;
                    sg.outer_flags = fl1;
                }
                __syncwarp(FULL_MASK);

                if (pre_prune_node) {
                    int nsp = (int)sg.outer_sp - 1;
                    if (lane == 0u) {
                        sg.local_prunes += 1u;
                        sg.outer_sp = (int8_t)nsp;
                    }
                    if (nsp >= 0) {
                        if (lane < NW) {
                            sg.cur_cov[lane] = sg.stk_cov[nsp][lane];
                            sg.cur_forb[lane] = sg.stk_forb[nsp][lane];
                        }
                    }
                    __syncwarp(FULL_MASK);
                    continue;
                }

                constexpr bool SMEM_CASC_PRUNED = (LR_F2_SMEM_CASC_PRUNED != 0) || (NW >= 14u);
                bool pruned_in_up = false;
                uint32_t casc = 0u;
                if constexpr (SMEM_CASC_PRUNED) {
                    if (lane == 0u) {
                        sg.outer_flags &= (uint8_t)~0x80u;
                        sg.outer_casc = 0u;
                    }
                    __syncwarp(FULL_MASK);
                }
                for (;;) {
                    uint32_t min_deg = 0xFFFFu;
                    uint32_t chosen_bt = 0xFFFFu;
                    for (;;) {
                        uint32_t uc_lane = 0u;
                        const uint32_t cur_casc = SMEM_CASC_PRUNED ? sg.outer_casc : casc;
                        if (!(((sg.outer_flags & 0x50u) == 0x10u) && cur_casc == 0u)) {
                            if (lane < NW) {
                                uc_lane = (lane < params.nw32) ? (full_word(params.half_p, lane) & ~cur_cov[lane]) : 0u;
                                sg.uc[lane] = uc_lane;
                            }
                            __syncwarp(FULL_MASK);
                        } else {
                            if (lane < NW) uc_lane = sg.uc[lane];
                        }

                        bool any_uncov = (warp_or(uc_lane) != 0u);

                        uint32_t f_rem_u = sg.meta[(int)sg.outer_sp].get_rem();
                        if (f_rem_u <= 1u) {
                            uint32_t pm = (params.n & 31u)
                                | ((params.half_p & 1023u) << 5)
                                | ((f_rem_u & 3u) << 15)
                                | ((any_uncov ? 1u : 0u) << 17)
                                | ((sg.meta[(int)sg.outer_sp].get_depth() & 31u) << 18);
                            fastlog_rem01_solve<NW, MAX_H>(
                                pm, params.max_leaves,
                                leaves_out, ctrl, &sg, lc.ld, lc.ex
                            );
                            if constexpr (SMEM_CASC_PRUNED) {
                                if (lane == 0u) sg.outer_flags |= 0x80u;
                            } else {
                                pruned_in_up = true;
                            }
                            break;
                        }

                        if (!any_uncov) {
                            min_deg = 0xFFFFu;
                            break;
                        }

                        if (((params.gpu_flags & 2097152u) != 0u) && cur_casc == 0u && f_rem_u >= params.wgain_min_rem && f_rem_u >= 2u) {
                            break;
                        }

                        uint32_t early_d = ((params.gpu_flags & 1073741824u) != 0u)
                            ? ((f_rem_u == 2u && ((params.gpu_flags & 33554432u) != 0u)) ? 3u : 1u)
                            : 0u;
                        if (lane < NW) {
                            uint32_t valid_v = full_word(params.half_p + 1u, lane);
                            if (lane == 0u) valid_v &= ~1u;
                            sg.alive_w[lane] = valid_v & ~cur_forb[lane];
                        }
                        __syncwarp(FULL_MASK);
                        uint32_t g_pk = fastlog_refresh_min_deg<NW, MAX_H>(
                            sg.uc, sg.alive_w, params.half_p, lane, early_d, lc,
#if LR_C2_W_REG
                            false, wreg
#else
                            nullptr
#endif
                        );
                        min_deg = g_pk >> 10;
                        chosen_bt = g_pk & 1023u;

                        if (min_deg == 0u) {
                            if constexpr (SMEM_CASC_PRUNED) {
                                if (lane == 0u) { sg.local_prunes += 1u; sg.outer_flags |= 0x80u; }
                            } else {
                                if (lane == 0u) sg.local_prunes += 1u;
                                pruned_in_up = true;
                            }
                            break;
                        }
                        if (f_rem_u == 2u && min_deg >= 2u && ((params.gpu_flags & 33554432u) != 0u)) {
                            uint32_t p0 = (params.n & 31u)
                                | ((params.half_p & 1023u) << 5)
                                | ((params.max_cov_deg & 511u) << 15)
                                | ((sg.meta[(int)sg.outer_sp].get_depth() & 31u) << 24);
                            uint32_t p1 = (params.o3_len & 0xFFFFu) | (chosen_bt << 16);
                            fastlog_rem2_solve<NW, MAX_H>(
                                p0, p1, params.max_leaves,
                                leaves_out, ctrl, &sg,
                                lc.ld, lc.ex, lc.L, lc.o3
                            );
                            if constexpr (SMEM_CASC_PRUNED) {
                                if (lane == 0u) sg.outer_flags |= 0x80u;
                            } else {
                                pruned_in_up = true;
                            }
                            break;
                        }
                        if (min_deg == 1u) {
                            const uint32_t off1 = params.max_cov_deg;
                            const uint32_t nj_bt = params.half_p - chosen_bt;
                            uint32_t my_v = 0xFFFFFFFFu;
                            for (uint32_t i = lane; i < off1; i += 32u) {
                                uint32_t v = lc_coverer((uint32_t)lr_ldg(&lc.L[i]), nj_bt, params.half_p);
                                if (!bit_test(cur_forb, v)) {
                                    if (v < my_v) my_v = v;
                                }
                            }
                            uint32_t v_forced = warp_min_u32(my_v);
                            if (v_forced > params.half_p) {
                                if constexpr (SMEM_CASC_PRUNED) {
                                    if (lane == 0u) { sg.local_prunes += 1u; sg.outer_flags |= 0x80u; }
                                } else {
                                    if (lane == 0u) sg.local_prunes += 1u;
                                    pruned_in_up = true;
                                }
                                break;
                            }
                            if (lane < NW) {
                                cur_cov[lane] |= (lc_word(lc, v_forced, params.half_p, lane) & full_word(params.half_p, lane));
                            }
                            if (lane == 0u) {
                                FastLogFrameMeta &Fm = sg.meta[(int)sg.outer_sp];
                                uint32_t d_now = Fm.get_depth();
                                sg.acc[d_now] = (uint16_t)lc_raw_speed(lc, v_forced);
                                Fm.set_rem_depth(f_rem_u - 1u, d_now + 1u);
                                sg.outer_flags |= 0x40u;
                            }
                            __syncwarp(FULL_MASK);
                            if (f_rem_u >= 2u) {
                                apply_o3_forb_lc<NW>(v_forced, (uint32_t)sg.rho, params.half_p, params.o3_len, lc, lane, cur_forb);
                            }
                            continue;
                        }
                        break;
                    }

                    __syncwarp(FULL_MASK);
                    if (SMEM_CASC_PRUNED ? ((sg.outer_flags & 0x80u) != 0u) : pruned_in_up) {
                        break;
                    }

                    bool any_uc_after = (warp_or((lane < NW) ? sg.uc[lane] : 0u) != 0u);
                    if (!any_uc_after) {
                        if (lane == 0u) {
                            FastLogFrameMeta &Fm = sg.meta[(int)sg.outer_sp];
                            uint32_t d_now = Fm.get_depth();
                            uint32_t r_now = Fm.get_rem();
                            Fm.set_w0(0u, 0u, r_now);
                            Fm.set_w1(0xFFFEu, 1u, d_now, 0u);
                        }
                        __syncwarp(FULL_MASK);
                        break;
                    }

                    bool pruned_dual = false;
                    bool any_del_total = false;
                    bool wg_ran_here = false;
                    uint32_t sum_w = 0u;
                    uint32_t tot_g = 0u;
                    uint32_t kth_g = 0u;
                    uint32_t g_next = 0u;
                    const bool s6_algo = (params.gpu_flags & 134217728u) == 0u;
#if LR_C2_W_REG && LR_C2_W16
                    const uint32_t w0 = s6_algo ? 512u : 256u;
                    const uint32_t w_max = 16383u;
                    const uint32_t halve_thr = 12288u;
#else
                    const uint32_t w0 = s6_algo ? 96u : 32u;
                    const uint32_t w_max = 255u;
                    const uint32_t halve_thr = s6_algo ? 240u : 192u;
#endif
                    const uint32_t wg_rem = sg.meta[(int)sg.outer_sp].get_rem();
                    const uint32_t max_wr = lr_max_u32(1u, params.wgain_rounds);
                    uint32_t node_max_wr = max_wr;
                    if ((params.gpu_flags & 16777216u) != 0u) {
                        if (s6_algo && ((int)sg.outer_sp == 0)) {
                            node_max_wr = lr_min_u32(max_wr, 6u);
                        } else if (wg_rem <= 3u) {
                            node_max_wr = lr_min_u32(max_wr, 6u);
                        } else if (wg_rem == 4u) {
                            node_max_wr = lr_min_u32(max_wr, 8u);
                        } else if (s6_algo) {
                            node_max_wr = lr_min_u32(max_wr, LR_CUDA_S6_SP1_CAP);
                        } else if (wg_rem <= 6u) {
                            node_max_wr = lr_min_u32(max_wr, 12u);
                        }
                    }

                    if (wg_rem >= params.wgain_min_rem && wg_rem >= 2u) {
                        wg_ran_here = true;
                        bool did_warm_r0 = false;
                        bool reset_cold_next = false;
                        bool loop_del_dirty = false;
                        uint32_t best_gap = 0xFFFFFFFFu;
                        uint32_t start_wr = 0u;
#if LR_C2_RPROP
                        uint32_t prev_dir_lane = 0u;
#endif
                        uint32_t alive_na = (uint32_t)sg.outer_alive_na;
                        const uint32_t casc_r0 = SMEM_CASC_PRUNED ? sg.outer_casc : casc;
                        if (((sg.outer_flags & 0x50u) == 0x10u) && casc_r0 == 0u) {
                            sum_w = sg.u.inh.sum_w;
                            tot_g = sg.u.inh.tot_g;
                            kth_g = sg.u.inh.kth_g;
                            g_next = sg.u.inh.g_next;
                            if ((sg.outer_flags & 0x20u) != 0u) {
                                any_del_total = true;
                                best_gap = lr_fast_gap(tot_g - sum_w, sum_w);
                                start_wr = 1u;
                            } else if (tot_g > sum_w + (sum_w >> 1)) {
                                if (1u < node_max_wr) {
                                    reset_cold_next = true;
                                    start_wr = 1u;
                                } else {
                                    start_wr = node_max_wr;
                                }
                            } else {
                                best_gap = lr_fast_gap(tot_g - sum_w, sum_w);
                                start_wr = 1u;
                            }
                        } else {
                            alive_na = init_alive_w<NW>(cur_forb, params.half_p, lane, sg.alive_w);
                            if (alive_na < wg_rem) {
                                pruned_dual = true;
                                start_wr = node_max_wr;
                            }
                        }

                        for (uint32_t wr = start_wr; wr < node_max_wr; wr++) {
                            bool is_uniform_w = false;
                            uint32_t n_ch = 0u;
                            if (wr == 0u || reset_cold_next) {
                                uint32_t my_sum_w = 0u;
#if LR_C2_RPROP
                                prev_dir_lane = 0u;
#endif
                                if (reset_cold_next) {
                                    is_uniform_w = true;
#if LR_C2_W_REG
                                    #pragma unroll 1
                                    for (uint32_t k = 0u; k < NW; k++) {
                                        uint32_t ukw = sg.uc[k];
                                        if (ukw != 0u) {
                                            uint32_t t = lane + (k << 5);
                                            if (t < params.half_p && ((ukw >> lane) & 1u) != 0u) {
                                                wreg.set(k, w0);
                                                my_sum_w += w0;
                                            }
                                        }
                                    }
#else
                                    #pragma unroll
                                    for (uint32_t k = 0u; k < NW; k++) {
                                        uint32_t ukw = sg.uc[k];
                                        if (ukw != 0u) {
                                            uint32_t t = lane + (k << 5);
                                            if (t < params.half_p && ((ukw >> lane) & 1u) != 0u) {
                                                sg.w[t] = (uint8_t)w0;
                                                my_sum_w += w0;
                                            }
                                        }
                                    }
#endif
                                    reset_cold_next = false;
                                    sum_w = warp_sum_u32(my_sum_w);
                                } else if ((sg.outer_flags & 1u) == 0u) {
                                    is_uniform_w = true;
#if LR_C2_W_REG
                                    wreg.fill(w0);
                                    uint32_t my_uc_cnt = (lane < NW) ? lr_popcnt(sg.uc[lane]) : 0u;
                                    sum_w = warp_sum_u32(my_uc_cnt) * w0;
#else
                                    #pragma unroll
                                    for (uint32_t k = 0u; k < NW; k++) {
                                        uint32_t t = lane + (k << 5);
                                        if (t < params.half_p) {
                                            sg.w[t] = (uint8_t)w0;
                                            if (((sg.uc[k] >> lane) & 1u) != 0u) {
                                                my_sum_w += w0;
                                            }
                                        }
                                    }
                                    sum_w = warp_sum_u32(my_sum_w);
#endif
                                    if (lane == 0u) sg.outer_flags |= 1u;
                                } else {
#if LR_C2_B1_SYMDIFF
                                    uint32_t cur_uk_l = (lane < NW) ? sg.uc[lane] : 0u;
                                    uint32_t cur_al_l = (lane < NW) ? sg.alive_w[lane] : 0u;
                                    bool can_sd = (warp_or(cur_al_l & ~g_valid_lane) == 0u);
                                    uint32_t diff_l = cur_uk_l ^ g_uc_lane;
                                    bool use_sd = can_sd && (warp_sum_u32(lr_popcnt(diff_l)) < warp_sum_u32(lr_popcnt(cur_uk_l)));
                                    if (!use_sd) {
                                        fastlog_zero_g<NW, MAX_H>(sg.g, lane);
                                        __syncwarp(FULL_MASK);
                                    }
                                    uint32_t chg_l = use_sd ? diff_l : cur_uk_l;
                                    uint32_t add_l = use_sd ? (cur_uk_l & ~g_uc_lane) : cur_uk_l;
                                    int32_t my_ds = 0;
#if LR_C2_W_REG && !LR_C2_W16
                                    uint32_t _sd2_m = warp_ballot((lane < NW) && (chg_l != 0u));
                                    #pragma unroll 1
                                    while (_sd2_m != 0u) {
                                        uint32_t k = lr_ctz(_sd2_m);
                                        _sd2_m &= (_sd2_m - 1u);
                                        uint32_t chg_w = warp_shfl(chg_l, k);
                                        uint32_t add_w = warp_shfl(add_l, k);
                                        uint32_t t = lane + (k << 5);
                                        bool is_d = (t < params.half_p) && (((chg_w >> lane) & 1u) != 0u);
                                        int32_t w_signed = 0;
                                        uint32_t _rw_sd2 = wreg.get_word(k >> 2);
                                        if (is_d) {
                                            int32_t wt = (int32_t)((_rw_sd2 >> ((k & 3u) << 3)) & 0xFFu);
                                            w_signed = (((add_w >> lane) & 1u) != 0u) ? wt : -wt;
                                            my_ds += w_signed;
                                        }
#else
                                    #pragma unroll 1
                                    for (uint32_t k = 0u; k < NW; k++) {
                                        uint32_t chg_w = warp_shfl(chg_l, k);
                                        if (chg_w == 0u) continue;
                                        uint32_t add_w = warp_shfl(add_l, k);
                                        uint32_t t = lane + (k << 5);
                                        bool is_d = (t < params.half_p) && (((chg_w >> lane) & 1u) != 0u);
                                        int32_t w_signed = 0;
                                        if (is_d) {
#if LR_C2_W_REG
                                            int32_t wt = (int32_t)lr_max_u32(1u, wreg.get(k));
#else
                                            int32_t wt = (int32_t)lr_max_u32(1u, (uint32_t)sg.w[t]);
#endif
                                            w_signed = (((add_w >> lane) & 1u) != 0u) ? wt : -wt;
                                            my_ds += w_signed;
                                        }
#endif
                                        uint32_t off, cnt;
                                        warp_bool_scan(is_d, lane, off, cnt);
                                        if (n_ch + cnt > FastLogSgScratch<NW, MAX_H>::CH_CAP) {
                                            fastlog_flush_full_warps<false>(n_ch, sg.u.ch_pack, params.max_cov_deg, lane, sg.g, sg.alive_w, lc.L, params.half_p);
                                        }
                                        if (is_d) {
                                            sg.u.ch_pack[n_ch + off] = __byte_perm(t, (uint32_t)w_signed, 0x5410u);
                                        }
                                        n_ch += cnt;
                                    }
                                    sum_w = (uint32_t)((use_sd ? (int32_t)sg.outer_g_sum_w : 0) + warp_sum_i32(my_ds));
                                    g_uc_lane = cur_uk_l;
                                    if (!use_sd) g_valid_lane = 0xFFFFFFFFu;
                                    if (lane == 0u) sg.outer_g_sum_w = sum_w;
#else
                                    {
                                        fastlog_zero_g<NW, MAX_H>(sg.g, lane);
                                        __syncwarp(FULL_MASK);
                                        #pragma unroll 1
                                        for (uint32_t k = 0u; k < NW; k++) {
                                            uint32_t ukw = sg.uc[k];
                                            uint32_t t = lane + (k << 5);
                                            bool is_uc = (t < params.half_p) && (((ukw >> lane) & 1u) != 0u);
#if LR_C2_W_REG
                                            uint32_t wt = is_uc ? lr_max_u32(1u, wreg.get(k)) : 0u;
                                            if (is_uc) {
                                                my_sum_w += wt;
                                            }
#else
                                            uint32_t wt = is_uc ? lr_max_u32(1u, (uint32_t)sg.w[t]) : 0u;
                                            if (is_uc) {
                                                sg.w[t] = (uint8_t)wt;
                                                my_sum_w += wt;
                                            }
#endif
                                            uint32_t off, cnt;
                                            warp_bool_scan(is_uc, lane, off, cnt);
                                            if (n_ch + cnt > FastLogSgScratch<NW, MAX_H>::CH_CAP) {
                                                fastlog_flush_full_warps<false>(n_ch, sg.u.ch_pack, params.max_cov_deg, lane, sg.g, sg.alive_w, lc.L, params.half_p);
                                            }
                                            if (is_uc) {
                                                sg.u.ch_pack[n_ch + off] = (wt << 16) | t;
                                            }
                                            n_ch += cnt;
                                        }
                                        sum_w = warp_sum_u32(my_sum_w);
                                    }
#endif
                                    did_warm_r0 = true;
                                }
                                __syncwarp(FULL_MASK);
                            } else {
                                uint32_t my_once = 0u;
                                uint32_t my_multi = 0u;
                                uint32_t my_ge3 = 0u;
#if LR_C2_REG_TOPV
                                if constexpr (NW <= 16u) {
                                    uint32_t ntop = lr_min_u32(wg_rem, 32u);
                                    uint32_t w_idx = lane & 15u;
                                    uint32_t half_hi = lane >> 4;
                                    bool act_w = (w_idx < NW);
                                    #pragma unroll 1
                                    for (uint32_t r = 0u; r < ntop; r += 2u) {
                                        uint32_t r_lane = r + half_hi;
                                        uint32_t tv = warp_shfl(my_top_v, r_lane);
                                        if (act_w && tv > 0u) {
                                            uint32_t m = lc_word(lc, tv, params.half_p, w_idx);
                                            my_ge3 |= (my_multi & m);
                                            my_multi |= (my_once & m);
                                            my_once |= m;
                                        }
                                    }
                                    uint32_t o1 = __shfl_down_sync(FULL_MASK, my_once, 16);
                                    uint32_t m1 = __shfl_down_sync(FULL_MASK, my_multi, 16);
                                    uint32_t g1 = __shfl_down_sync(FULL_MASK, my_ge3, 16);
                                    if (lane < 16u) {
                                        my_ge3 = my_ge3 | g1 | (my_multi & o1) | (m1 & my_once);
                                        my_multi = my_multi | m1 | (my_once & o1);
                                        my_once = my_once | o1;
                                    }
                                } else {
                                    uint32_t ntop = lr_min_u32(wg_rem, 32u);
                                    for (uint32_t r = 0u; r < ntop; r++) {
                                        uint32_t tv = warp_shfl(my_top_v, r);
                                        if (lane < NW && tv > 0u) {
                                            uint32_t m = lc_word(lc, tv, params.half_p, lane);
                                            my_ge3 |= (my_multi & m);
                                            my_multi |= (my_once & m);
                                            my_once |= m;
                                        }
                                    }
                                }
#else
                                if (lane < NW) {
                                    uint32_t ntop = lr_min_u32(wg_rem, 12u);
                                    for (uint32_t r = 0u; r < ntop; r++) {
                                        uint32_t tv = (uint32_t)sg.top_v[r];
                                        if (tv > 0u) {
                                            uint32_t m = lc_word(lc, tv, params.half_p, lane);
                                            my_ge3 |= (my_multi & m);
                                            my_multi |= (my_once & m);
                                            my_once |= m;
                                        }
                                    }
                                }
#endif
                                uint32_t base_sh = s6_algo ? (2u + (wr >> 2)) : (1u + (wr >> 1));
#if LR_C2_F3_GAP_STEP
                                uint32_t sh = s6_algo
                                    ? lr_min_u32(
                                          base_sh + ((best_gap < 64u) ? 1u : 0u) + ((best_gap < 20u) ? 1u : 0u),
                                          (LR_C2_W_REG && LR_C2_W16) ? 6u : 5u)
                                    : ((best_gap < 64u) ? lr_min_u32(base_sh + 1u, 4u) : lr_min_u32(base_sh, 4u));
#else
                                uint32_t sh = (best_gap < 64u) ? lr_min_u32(base_sh + 1u, 4u) : lr_min_u32(base_sh, 4u);
#endif
#if LR_C2_W_REG && !LR_C2_W16
                                int32_t my_dsum = 0;
                                bool need_halve_lane = false;
                                {
                                    uint32_t uc_l = (lane < NW) ? sg.uc[lane] : 0u;
                                    // Reuse my_once -> zw_l, my_multi -> mmw_l, my_ge3 -> g3_l (0 extra regs!)
                                    my_once = uc_l & ~my_once;
                                    my_multi = uc_l & my_multi;
                                    my_ge3 = my_multi & my_ge3;
                                }
                                uint32_t ch_wmask = warp_ballot((lane < NW) && ((my_once | my_multi) != 0u));
#if !LR_C2_RPROP
                                const uint32_t lane_bit = 1u << lane;
                                const uint32_t sh_p1 = sh + 1u;
                                const uint32_t half_add = 1u << sh;
                                const uint32_t halve_bias = s6_algo ? 0x0F0F0F0Fu : 0x3F3F3F3Fu;
#endif
                                #pragma unroll 1
                                for (uint32_t wi = 0u; wi < FastLogWReg<NW>::NREG; wi++) {
                                    uint32_t sub = (ch_wmask >> (wi << 2)) & 0xFu;
                                    if (sub == 0u) continue;
                                    uint32_t rw = wreg.get_word(wi);
                                    #pragma unroll 1
                                    while (sub != 0u) {
                                        uint32_t b = lr_ctz(sub);
                                        sub &= (sub - 1u);
                                        uint32_t tw = (wi << 2) + b;
                                        uint32_t zw = warp_shfl(my_once, tw);
                                        uint32_t mmw = warp_shfl(my_multi, tw);
#if !LR_C2_RPROP
                                        uint32_t g3 = warp_shfl(my_ge3, tw);
                                        uint32_t shb = b << 3;
                                        uint32_t old_wt = (rw >> shb) & 0xFFu;
                                        bool is_up = (zw & lane_bit) != 0u;
                                        bool is_dn = (mmw & lane_bit) != 0u;
                                        uint32_t up_wt = lr_min_u32(old_wt + lr_max_u32(1u, old_wt >> sh), 255u);
                                        uint32_t d1 = (old_wt + half_add) >> sh_p1;
                                        uint32_t dec = ((g3 & lane_bit) != 0u) ? (d1 + d1) : d1;
                                        uint32_t dn_wt = (uint32_t)lr_max_i32(1, (int32_t)old_wt - (int32_t)dec);
                                        uint32_t new_wt = is_up ? up_wt : (is_dn ? dn_wt : old_wt);
                                        int32_t dwt = (int32_t)new_wt - (int32_t)old_wt;
                                        rw += ((uint32_t)dwt << shb);
                                        my_dsum += dwt;
                                        bool nz = (dwt != 0);
                                        uint32_t off, cnt;
                                        warp_bool_scan(nz, lane, off, cnt);
                                        if (n_ch + cnt > FastLogSgScratch<NW, MAX_H>::CH_CAP) {
                                            fastlog_flush_full_warps<false>(n_ch, sg.u.ch_pack, params.max_cov_deg, lane, sg.g, sg.alive_w, lc.L, params.half_p);
                                        }
                                        if (nz) {
                                            sg.u.ch_pack[n_ch + off] = __byte_perm(lane + (tw << 5), (uint32_t)dwt, 0x5410u);
                                        }
                                        n_ch += cnt;
#else
                                        uint32_t g3 = (mmw != 0u) ? warp_shfl(my_ge3, tw) : 0u;
                                        uint32_t shb = b << 3;
                                        uint32_t old_wt = (rw >> shb) & 0xFFu;
                                        bool is_up = ((zw >> lane) & 1u) != 0u;
                                        bool is_dn = ((mmw >> lane) & 1u) != 0u;
                                        uint32_t eff_sh = sh;
                                        if (tw < 16u) {
                                            uint32_t flip = ((is_up ? (prev_dir_lane >> 16) : prev_dir_lane) >> tw) & 1u;
                                            eff_sh = sh + flip;
                                            uint32_t bit_up = 1u << tw;
                                            uint32_t bit_dn = 1u << (tw + 16u);
                                            uint32_t next_dir = is_up ? ((prev_dir_lane | bit_up) & ~bit_dn)
                                                                      : ((prev_dir_lane | bit_dn) & ~bit_up);
                                            if (is_up | is_dn) prev_dir_lane = next_dir;
                                        }
                                        uint32_t up_wt = lr_min_u32(old_wt + lr_max_u32(1u, old_wt >> eff_sh), 255u);
                                        uint32_t d1 = (old_wt + (1u << eff_sh)) >> (eff_sh + 1u);
                                        uint32_t dec = d1 << ((g3 >> lane) & 1u);
                                        uint32_t dn_wt = (old_wt > dec + 1u) ? (old_wt - dec) : 1u;
                                        uint32_t new_wt = is_up ? up_wt : (is_dn ? dn_wt : old_wt);
                                        int32_t dwt = (int32_t)new_wt - (int32_t)old_wt;
                                        rw = (rw & ~(0xFFu << shb)) | (new_wt << shb);
                                        my_dsum += dwt;
                                        bool nz = (dwt != 0);
                                        uint32_t off, cnt;
                                        warp_bool_scan(nz, lane, off, cnt);
                                        if (cnt != 0u) {
                                            if (n_ch + cnt > FastLogSgScratch<NW, MAX_H>::CH_CAP) {
                                                fastlog_flush_full_warps<false>(n_ch, sg.u.ch_pack, params.max_cov_deg, lane, sg.g, sg.alive_w, lc.L, params.half_p);
                                            }
                                            if (nz) {
                                                sg.u.ch_pack[n_ch + off] = ((uint32_t)(uint16_t)(int16_t)dwt << 16) | (lane + (tw << 5));
                                            }
                                            n_ch += cnt;
                                        }
#endif
                                    }
                                    wreg.set_word(wi, rw);
                                    uint32_t hi = rw & 0x80808080u;
#if !LR_C2_RPROP
                                    uint32_t cy = ((rw & 0x7F7F7F7Fu) + halve_bias) & 0x80808080u;
#else
                                    uint32_t cy = ((rw & 0x7F7F7F7Fu) + (s6_algo ? 0x0F0F0F0Fu : 0x3F3F3F3Fu)) & 0x80808080u;
#endif
                                    need_halve_lane |= ((hi & cy) != 0u);
                                }
                                (void)w_max;
                                (void)halve_thr;
                                if (warp_any(need_halve_lane)) {
#else
                                uint32_t my_mw = 0u;
                                int32_t my_dsum = 0;
                                #pragma unroll 1
                                for (uint32_t tw = 0u; tw < NW; tw++) {
                                    uint32_t utw = sg.uc[tw];
                                    if (utw == 0u) continue;
                                    uint32_t t = lane + (tw << 5);
                                    uint32_t ow = warp_shfl(my_once, tw);
                                    uint32_t mw = warp_shfl(my_multi, tw);
                                    uint32_t g3 = warp_shfl(my_ge3, tw);
                                    uint32_t zw = utw & ~ow;
                                    uint32_t mmw = utw & mw;
                                    uint32_t ch_tw = zw | mmw;
                                    int32_t dwt = 0;
                                    if (((ch_tw >> lane) & 1u) != 0u) {
                                        bool is_up = (((zw >> lane) & 1u) != 0u);
#if LR_C2_RPROP
                                        uint32_t flip = (tw < 16u) ? (((is_up ? (prev_dir_lane >> 16) : prev_dir_lane) >> tw) & 1u) : 0u;
                                        uint32_t eff_sh = sh + flip;
                                        if (tw < 16u) {
                                            uint32_t bit_up = 1u << tw;
                                            uint32_t bit_dn = 1u << (tw + 16u);
                                            if (is_up) {
                                                prev_dir_lane = (prev_dir_lane | bit_up) & ~bit_dn;
                                            } else {
                                                prev_dir_lane = (prev_dir_lane | bit_dn) & ~bit_up;
                                            }
                                        }
#else
                                        uint32_t eff_sh = sh;
#endif
#if LR_C2_W_REG
                                        uint32_t old_wt = lr_max_u32(1u, wreg.get(tw));
#else
                                        uint32_t old_wt = lr_max_u32(1u, (uint32_t)sg.w[t]);
#endif
                                        uint32_t new_wt = old_wt;
                                        if (is_up) {
                                            new_wt = lr_min_u32(old_wt + lr_max_u32(1u, old_wt >> eff_sh), w_max);
                                        } else {
#if LR_C3_U8_ROUND && !LR_C2_W16
                                            uint32_t d1 = (old_wt + (1u << eff_sh)) >> (eff_sh + 1u);
#else
                                            uint32_t d1 = old_wt >> (eff_sh + 1u);
#endif
                                            uint32_t dec = d1 + ((((g3 >> lane) & 1u) != 0u) ? d1 : 0u);
                                            new_wt = (old_wt > dec + 1u) ? (old_wt - dec) : 1u;
                                        }
#if LR_C2_W_REG
                                        wreg.set(tw, new_wt);
#else
                                        sg.w[t] = (uint8_t)new_wt;
#endif
                                        dwt = (int32_t)new_wt - (int32_t)old_wt;
                                        my_dsum += dwt;
                                        if (new_wt > my_mw) my_mw = new_wt;
                                    }
                                    bool nz = (dwt != 0);
                                    uint32_t off, cnt;
                                    warp_bool_scan(nz, lane, off, cnt);
                                    if (n_ch + cnt > FastLogSgScratch<NW, MAX_H>::CH_CAP) {
                                        fastlog_flush_full_warps<false>(n_ch, sg.u.ch_pack, params.max_cov_deg, lane, sg.g, sg.alive_w, lc.L, params.half_p);
                                    }
                                    if (nz) {
                                        sg.u.ch_pack[n_ch + off] = ((uint32_t)(uint16_t)(int16_t)dwt << 16) | t;
                                    }
                                    n_ch += cnt;
                                }
                                uint32_t g_mw = warp_max_u32(my_mw);
                                if (g_mw > halve_thr) {
#endif
#if LR_C2_W_REG
                                    wreg.halve_all();
                                    uint64_t hr = fastlog_halve_weights<NW, MAX_H>(params.half_p, params.max_cov_deg, &sg, lane, lc.L, wreg);
#else
                                    uint64_t hr = fastlog_halve_weights<NW, MAX_H>(params.half_p, params.max_cov_deg, &sg, lane, lc.L);
#endif
                                    sum_w = (uint32_t)hr;
                                    n_ch = (uint32_t)(hr >> 32);
#if LR_C2_B1_SYMDIFF
                                    g_uc_lane = (lane < NW) ? sg.uc[lane] : 0u;
                                    g_valid_lane = 0xFFFFFFFFu;
                                    if (lane == 0u) sg.outer_g_sum_w = sum_w;
#endif
                                } else {
                                    sum_w = (uint32_t)((int32_t)sum_w + warp_sum_i32(my_dsum));
#if LR_C2_B1_SYMDIFF
                                    if (lane == 0u) sg.outer_g_sum_w = sum_w;
#endif
                                }
                                __syncwarp(FULL_MASK);
                            }

                            if (is_uniform_w) {
                                #pragma unroll 1
                                for (uint32_t k = 0u; k < NW; k++) {
                                    uint32_t v = (k << 5) + lane;
                                    uint32_t cnt = 0u;
                                    if (((sg.alive_w[k] >> lane) & 1u) != 0u) {
                                        const uint32_t *ld_v = lc.ld + (v + params.half_p - 1u);
                                        #pragma unroll 1
                                        for (uint32_t w = 0u; w < NW; w++) {
                                            cnt += lr_popcnt(lr_ldg(&ld_v[w << 5]) & sg.uc[w]);
                                        }
                                    }
                                    sg.g[v] = (FastLogG)(cnt * w0);
                                }
#if LR_C2_B1_SYMDIFF
                                g_uc_lane = (lane < NW) ? sg.uc[lane] : 0u;
                                g_valid_lane = (lane < NW) ? sg.alive_w[lane] : 0u;
                                if (lane == 0u) sg.outer_g_sum_w = sum_w;
#endif
                                __syncwarp(FULL_MASK);
                            } else if (n_ch > 0u) {
                                sparse_add_coverers_fastlog<false>(n_ch, sg.u.ch_pack, params.max_cov_deg, lane, sg.g, sg.alive_w, lc.L, params.half_p);
                            }

                            uint32_t round_min_g = 0u;
                            extract_top_rem_fastlog<NW, MAX_H>(
                                sg.alive_w, sg.g, wg_rem, sum_w, true, lane, sg,
                                tot_g, kth_g, g_next, round_min_g, lc
#if LR_C2_REG_TOPV
                                , my_top_v
#endif
                            );
                            __syncwarp(FULL_MASK);
                            if (tot_g < sum_w) {
                                pruned_dual = true;
                                break;
                            }

                            uint32_t ub_m1 = tot_g - kth_g;
                            uint32_t round_del_cnt = 0u;
                            (void)round_min_g;
                            if (sum_w > ub_m1) {
                                uint32_t del_thr_u = lr_min_u32(kth_g, sum_w - ub_m1);
                                if (del_thr_u > 0u) {
                                    #pragma unroll 4
                                    for (uint32_t k = 0u; k < NW; k++) {
                                        uint32_t av = sg.alive_w[k];
                                        bool del_here = (((av >> lane) & 1u) != 0u) & ((uint32_t)sg.g[(k << 5) + lane] < del_thr_u);
                                        uint32_t dmask = warp_ballot(del_here);
                                        if (lane == 0u) sg.alive_w[k] = av & ~dmask;
                                        round_del_cnt += lr_popcnt(dmask);
                                    }
                                }
                                __syncwarp(FULL_MASK);
                            }
                            bool any_del = (round_del_cnt != 0u);
                            if (any_del) {
                                any_del_total = true;
                                loop_del_dirty = true;
                                alive_na = (alive_na > round_del_cnt) ? (alive_na - round_del_cnt) : 0u;
                                if (alive_na < wg_rem) {
                                    pruned_dual = true;
                                    break;
                                }
                            }
                            if (wr == 0u && did_warm_r0 && !any_del && tot_g > sum_w + (sum_w >> 1) && (wr + 1u < node_max_wr)) {
                                reset_cold_next = true;
                                best_gap = 0xFFFFFFFFu;
                                continue;
                            }
                            uint32_t gap = lr_fast_gap(tot_g - sum_w, sum_w);
                            if (any_del || gap < best_gap) {
                                best_gap = gap;
                            }
                            bool cont_wr = (wr + 1u < node_max_wr)
                                && (any_del || (tot_g <= sum_w + (sum_w >> 1)));
                            if (!cont_wr) break;
                        }

                        if (!pruned_dual) {
                            if (lane == 0u) sg.outer_alive_na = (uint16_t)alive_na;
                            if (loop_del_dirty) {
                                flush_alive_to_forb<NW>(sg.alive_w, params.half_p, lane, cur_forb);
                            }
                            if (any_del_total || (((params.gpu_flags & 2097152u) != 0u) && (SMEM_CASC_PRUNED ? sg.outer_casc : casc) == 0u)) {
                                uint32_t g_pk2 = fastlog_refresh_min_deg<NW, MAX_H>(
                                    sg.uc, sg.alive_w, params.half_p, lane,
                                    ((params.gpu_flags & 1073741824u) != 0u) ? 1u : 0u,
                                    lc,
#if LR_C2_W_REG
                                    s6_algo, wreg
#else
                                    s6_algo ? sg.w : nullptr
#endif
                                );
                                min_deg = g_pk2 >> 10;
                                chosen_bt = g_pk2 & 1023u;
                                if (min_deg == 0u) {
                                    pruned_dual = true;
                                }
                            }
                        }
                    }

                    if (pruned_dual) {
                        if constexpr (SMEM_CASC_PRUNED) {
                            if (lane == 0u) { sg.local_prunes += 1u; sg.outer_flags |= 0x80u; }
                            __syncwarp(FULL_MASK);
                        } else {
                            if (lane == 0u) sg.local_prunes += 1u;
                            pruned_in_up = true;
                        }
                        break;
                    }

                    if constexpr (SMEM_CASC_PRUNED) {
                        if ((any_del_total || (((params.gpu_flags & 2097152u) != 0u) && sg.outer_casc == 0u)) && min_deg == 1u && sg.outer_casc < 3u) {
                            if (lane == 0u) sg.outer_casc += 1u;
                            __syncwarp(FULL_MASK);
                            continue;
                        }
                    } else {
                        if ((any_del_total || (((params.gpu_flags & 2097152u) != 0u) && casc == 0u)) && min_deg == 1u && casc < 3u) {
                            casc += 1u;
                            continue;
                        }
                    }

                    if (lane == 0u) {
                        FastLogFrameMeta &Fm = sg.meta[(int)sg.outer_sp];
                        uint32_t d_now = Fm.get_depth();
                        Fm.set_w0(0u, 0u, wg_rem);
                        Fm.set_w1(chosen_bt, 0u, d_now, 0u);
                    }
                    __syncwarp(FULL_MASK);

                    if (wg_ran_here && min_deg >= 1u && min_deg <= 32u && chosen_bt < params.half_p) {
#if LR_C2_B1_SYMDIFF
                        uint32_t tmp_g_sum_w = sg.outer_g_sum_w;
#endif
                        uint64_t sres = fastlog_sibling_build_and_lookahead<NW, MAX_H>(
                            params.half_p, params.max_cov_deg, params.gpu_flags, params.wgain_min_rem,
                            &sg, (int)sg.outer_sp, chosen_bt, sum_w, tot_g, g_next, (uint32_t)sg.outer_alive_na, lane,
                            lc.ld, lc.ex, lc.lg, lc.L
#if LR_C2_W_REG
                            , wreg
#endif
#if LR_C2_B1_SYMDIFF
                            , g_uc_lane, tmp_g_sum_w
#endif
#if LR_C2_REG_TOPV
                            , my_top_v
#endif
                        );
#if LR_C2_B1_SYMDIFF
                        if (lane == 0u) sg.outer_g_sum_w = tmp_g_sum_w;
#endif
                        uint32_t sflags = (uint32_t)sres;
                        if (lane == 0u) {
                            sg.outer_alive_na = (uint16_t)(sres >> 32);
                            sg.local_prunes += (sflags >> 2);
                            if ((sflags & 2u) != 0u) sg.outer_flags |= 2u;
                            if constexpr (SMEM_CASC_PRUNED) {
                                if ((sflags & 1u) != 0u) sg.outer_flags |= 0x80u;
                            }
                        }
                        if constexpr (!SMEM_CASC_PRUNED) {
                            if ((sflags & 1u) != 0u) pruned_in_up = true;
                        }
                        __syncwarp(FULL_MASK);
                    }
                    break;
                }
                if (SMEM_CASC_PRUNED ? ((sg.outer_flags & 0x80u) != 0u) : pruned_in_up) {
                    int nsp = (int)sg.outer_sp - 1;
                    if (lane == 0u) sg.outer_sp = (int8_t)nsp;
                    if (nsp >= 0) {
                        if (lane < NW) {
                            sg.cur_cov[lane] = sg.stk_cov[nsp][lane];
                            sg.cur_forb[lane] = sg.stk_forb[nsp][lane];
                        }
                    }
                    __syncwarp(FULL_MASK);
                    continue;
                }
            } else {
                FastLogFrameMeta &Fm = sg.meta[(int)sg.outer_sp];
                if (Fm.get_sib_len() == 0u && Fm.get_branch_t() != 0xFFFEu) {
                    if (lane < NW) {
                        sg.uc[lane] = (lane < params.nw32) ? (full_word(params.half_p, lane) & ~cur_cov[lane]) : 0u;
                    }
                    __syncwarp(FULL_MASK);
                }
            }

            const int sp_now = (int)sg.outer_sp;
            FastLogFrameMeta &F = sg.meta[sp_now];
            uint32_t bt = F.get_branch_t();
            uint32_t f_sib_len = F.get_sib_len();
            uint32_t f_cand_pos = F.get_cand_pos();
            uint32_t chosen_v = 0u;
            uint32_t next_cand_pos = 0u;
            uint32_t chosen_drop = 0u;
            if (f_sib_len > 0u) {
                const uint32_t cap_sp = (sp_now == 0) ? 32u : ((sp_now == 1) ? 16u : 8u);
                const uint32_t sib_base = (sp_now == 0) ? 0u : ((sp_now == 1) ? 32u : (48u + ((uint32_t)(sp_now - 2) << 3)));
                uint32_t vd_lane = (lane < cap_sp) ? (uint32_t)sg.stk_sib_pool[sib_base + lane] : 0u;
                uint32_t sv = vd_lane & 1023u;
                bool ok = (lane >= f_cand_pos) && (lane < f_sib_len)
                    && (sv > 0u) && !bit_test(cur_forb, sv);
                uint32_t first_pos = warp_min_u32(ok ? lane : 32u);
                if (first_pos < 32u) {
                    uint32_t vd_pick = warp_shfl(vd_lane, first_pos);
                    chosen_v = vd_pick & 1023u;
                    chosen_drop = (vd_pick >> 10) << F.get_sib_shift();
                    next_cand_pos = first_pos + 1u;
                }
            } else {
                bool was_fresh = ((sg.outer_flags & 8u) != 0u);
                uint32_t p0 = (params.half_p & 1023u)
                    | ((params.max_cov_deg & 511u) << 10)
                    | ((params.wgain_min_rem & 15u) << 19)
                    | ((F.get_rem() & 15u) << 23)
                    | ((was_fresh ? 1u : 0u) << 27);
                uint32_t p1 = (bt & 0xFFFFu) | (f_cand_pos << 16);
                uint64_t pres = fastlog_pick_fallback<NW, MAX_H>(
                    p0, p1, &sg, lc.ld, lc.ex, lc.lg, lc.L
                );
                chosen_v = (uint32_t)pres;
                next_cand_pos = (uint32_t)(pres >> 32);
            }

            if (chosen_v == 0u) {
                int nsp = sp_now - 1;
                if (lane == 0u) {
                    sg.outer_flags &= (uint8_t)~6u;
                    sg.outer_sp = (int8_t)nsp;
                }
                if (nsp >= 0) {
                    if (lane < NW) {
                        sg.cur_cov[lane] = sg.stk_cov[nsp][lane];
                        sg.cur_forb[lane] = sg.stk_forb[nsp][lane];
                    }
                }
                __syncwarp(FULL_MASK);
                continue;
            }

            int csp = sp_now + 1;
            if (csp >= (int)FastLogSgScratch<NW, MAX_H>::MAX_STK) {
                fastlog_spill_stack<NW, MAX_H>(
                    params.half_p, params.max_overflow, overflow_out, ctrl,
                    sp_now, &sg, lane, lc.lg
                );
                if (lane == 0u) sg.outer_sp = -1;
                __syncwarp(FULL_MASK);
                break;
            }
            uint32_t old_cov_lane = (lane < NW) ? cur_cov[lane] : 0u;
            uint32_t old_forb_lane = (lane < NW) ? cur_forb[lane] : 0u;
            uint32_t par_forb_lane = old_forb_lane | ((lane == (chosen_v >> 5)) ? (1u << (chosen_v & 31u)) : 0u);
            if (lane < NW) {
                sg.stk_cov[sp_now][lane] = old_cov_lane;
                sg.stk_forb[sp_now][lane] = par_forb_lane;
                cur_cov[lane] = old_cov_lane | (lc_word(lc, chosen_v, params.half_p, lane) & full_word(params.half_p, lane));
                cur_forb[lane] = old_forb_lane;
            }
            uint32_t child_rem = F.get_rem() - 1u;
            if (lane == 0u) {
                uint32_t cur_slack = F.get_sib_slack();
                if (f_sib_len > 0u) {
                    if (chosen_drop > cur_slack) {
                        F.set_slack_cp(cur_slack, f_sib_len);
                    } else {
                        F.set_slack_cp(cur_slack - chosen_drop, next_cand_pos);
                    }
                } else {
                    F.set_slack_cp(cur_slack, next_cand_pos);
                }
                uint32_t f_dep_now = F.get_depth();
                sg.acc[f_dep_now] = (uint16_t)lc_raw_speed(lc, chosen_v);
                sg.meta[csp].set_w0(0u, 0u, child_rem);
                sg.meta[csp].set_w1(0xFFFFu, 0u, f_dep_now + 1u, 0u);
                sg.outer_sp = (int8_t)csp;
            }
            __syncwarp(FULL_MASK);
            if (child_rem >= 1u) {
                apply_o3_forb_lc<NW>(chosen_v, (uint32_t)sg.rho, params.half_p, params.o3_len, lc, lane, cur_forb);
            }
            if ((sg.outer_flags & 2u) != 0u) {
                uint32_t o3_diff = (lane < NW) ? (cur_forb[lane] ^ old_forb_lane) : 0u;
                bool dirty = (warp_or(o3_diff) != 0u);
                if (lane == 0u) {
                    if (dirty) sg.outer_flags |= 4u;
                    else sg.outer_flags &= (uint8_t)~4u;
                }
                __syncwarp(FULL_MASK);
            }
        }
    }

    if (lane == 0u) {
        if (sg.local_nodes != 0u) {
            atomicAdd(reinterpret_cast<unsigned long long *>(&ctrl[4]), (unsigned long long)sg.local_nodes);
        }
        if (sg.local_prunes != 0u) {
            atomicAdd(reinterpret_cast<unsigned long long *>(&ctrl[6]), (unsigned long long)sg.local_prunes);
        }
    }
}

#undef LR_FASTLOG_HELPER_ATTR
#undef LR_FASTLOG_SPARSE_ADD_ATTR

static inline cudaError_t lr_upload_const_lc_l_tu(const uint16_t *h_l, size_t l_len) {
#if LR_CUDA_CONST_LC_L
    if (l_len > 0u && l_len <= LR_CUDA_CONST_LC_L_CAP) {
        cudaError_t e1 = cudaMemcpyToSymbol(c_lc_L, h_l, l_len * sizeof(uint16_t), 0, cudaMemcpyHostToDevice);
        if (e1 == cudaSuccess) {
            uint32_t h_l4[LR_CUDA_CONST_LC_L_CAP];
            size_t n4 = (l_len + 3u) & ~size_t(3u);
            if (n4 > LR_CUDA_CONST_LC_L_CAP) n4 = LR_CUDA_CONST_LC_L_CAP;
            for (size_t i = 0; i < l_len; i++) h_l4[i] = ((uint32_t)h_l[i]) << 2;
            for (size_t i = l_len; i < n4; i++) h_l4[i] = 0u;
            e1 = cudaMemcpyToSymbol(c_lc_L4, h_l4, n4 * sizeof(uint32_t), 0, cudaMemcpyHostToDevice);
        }
        return e1;
    }
#endif
    (void)h_l;
    (void)l_len;
    return cudaSuccess;
}

// ---------------- Kernel Entrypoints (dynamic shared memory + tuned launch bounds) ----------------

#define DEFINE_CUDA_COVER_KERNEL(SUFFIX, NW_V, MAX_H_V, COUNT_T, MAX_TPB, MIN_BLK) \
__global__ __launch_bounds__(MAX_TPB, MIN_BLK) void cover_dfs_simd_##SUFFIX( \
    GpuParams params, \
    const uint32_t * __restrict__ masks, \
    const uint32_t * __restrict__ coverer_bits, \
    const uint16_t * __restrict__ coverers_flat, \
    const uint32_t * __restrict__ coverers_off, \
    const uint8_t * __restrict__ items_raw, \
    uint8_t * __restrict__ overflow_raw, \
    GpuLeaf * __restrict__ leaves_out, \
    uint32_t * __restrict__ ctrl, \
    const uint16_t * __restrict__ o3_rfwd, \
    const uint16_t * __restrict__ o3_rinv, \
    const uint16_t * __restrict__ inv4096, \
    const uint16_t * __restrict__ inv_mod_p, \
    const uint16_t * __restrict__ rank1_flat, \
    const uint32_t * __restrict__ coverer_bits_soa, \
    const uint32_t * __restrict__ masks_soa \
) { \
    extern __shared__ uint64_t dyn_smem[]; \
    auto *tg_mem = reinterpret_cast<SgScratch<NW_V, MAX_H_V, COUNT_T> *>(dyn_smem); \
    const uint32_t lane = threadIdx.x & 31u; \
    const uint32_t sg_id = threadIdx.x >> 5; \
    cover_dfs_impl<NW_V, MAX_H_V, COUNT_T>( \
        params, masks, coverer_bits, coverers_flat, coverers_off, \
        reinterpret_cast<const PackedWorkItem<NW_V> *>(items_raw), \
        reinterpret_cast<PackedWorkItem<NW_V> *>(overflow_raw), \
        leaves_out, ctrl, \
        o3_rfwd, o3_rinv, inv4096, inv_mod_p, rank1_flat, coverer_bits_soa, masks_soa, \
        tg_mem[sg_id], lane); \
} \
void lr_launch_simd_##SUFFIX( \
    dim3 grid, dim3 block, size_t smem, cudaStream_t stream, \
    const GpuParams &params, \
    const uint32_t *masks, const uint32_t *coverer_bits, \
    const uint16_t *coverers_flat, const uint32_t *coverers_off, \
    const uint8_t *items_raw, uint8_t *overflow_raw, \
    GpuLeaf *leaves_out, uint32_t *ctrl, \
    const uint16_t *o3_rfwd, const uint16_t *o3_rinv, \
    const uint16_t *inv4096, const uint16_t *inv_mod_p, \
    const uint16_t *rank1_flat, const uint32_t *coverer_bits_soa, \
    const uint32_t *masks_soa \
) { \
    cover_dfs_simd_##SUFFIX<<<grid, block, smem, stream>>>( \
        params, masks, coverer_bits, coverers_flat, coverers_off, \
        items_raw, overflow_raw, leaves_out, ctrl, \
        o3_rfwd, o3_rinv, inv4096, inv_mod_p, rank1_flat, coverer_bits_soa, masks_soa); \
} \
const void *lr_fn_simd_##SUFFIX() { \
    return reinterpret_cast<const void *>(cover_dfs_simd_##SUFFIX); \
}

#define DEFINE_CUDA_FAST_COVER_KERNEL_TPB(SUFFIX, NW_V, MAX_H_V, MAX_TPB, MIN_BLK_FAST, FASTLOG_TPB, MIN_BLK_FASTLOG) \
__global__ __launch_bounds__(MAX_TPB, MIN_BLK_FAST) void cover_dfs_fast_##SUFFIX( \
    GpuParams params, \
    const uint32_t * __restrict__ masks, \
    const uint32_t * __restrict__ coverer_bits, \
    const uint16_t * __restrict__ coverers_flat, \
    const uint32_t * __restrict__ coverers_off, \
    const uint8_t * __restrict__ items_raw, \
    uint8_t * __restrict__ overflow_raw, \
    GpuLeaf * __restrict__ leaves_out, \
    uint32_t * __restrict__ ctrl, \
    const uint16_t * __restrict__ o3_rfwd, \
    const uint16_t * __restrict__ o3_rinv, \
    const uint16_t * __restrict__ inv_mod_p, \
    const uint32_t * __restrict__ coverer_bits_soa, \
    const uint32_t * __restrict__ masks_soa, \
    const uint16_t * __restrict__ coverers_soa \
) { \
    extern __shared__ uint64_t dyn_smem[]; \
    auto *tg_mem = reinterpret_cast<FastSgScratch<NW_V, MAX_H_V> *>(dyn_smem); \
    const uint32_t lane = threadIdx.x & 31u; \
    const uint32_t sg_id = threadIdx.x >> 5; \
    const LcTabs lc_none = {nullptr, nullptr, nullptr, nullptr, nullptr}; \
    cover_dfs_fast_impl<NW_V, MAX_H_V, false>( \
        params, masks, coverer_bits, coverers_flat, coverers_off, \
        reinterpret_cast<const PackedWorkItem<NW_V> *>(items_raw), \
        reinterpret_cast<PackedWorkItem<NW_V> *>(overflow_raw), \
        leaves_out, ctrl, \
        o3_rfwd, o3_rinv, inv_mod_p, coverer_bits_soa, masks_soa, coverers_soa, \
        tg_mem[sg_id], lane, lc_none); \
} \
__global__ __launch_bounds__(FASTLOG_TPB, MIN_BLK_FASTLOG) void cover_dfs_fastlog_##SUFFIX( \
    GpuParams params, \
    const uint8_t * __restrict__ items_raw, \
    uint8_t * __restrict__ overflow_raw, \
    GpuLeaf * __restrict__ leaves_out, \
    uint32_t * __restrict__ ctrl, \
    LcTabs lc, \
    const uint8_t * __restrict__ warm_w_buf \
) { \
    extern __shared__ uint64_t dyn_smem[]; \
    auto *tg_mem = reinterpret_cast<FastLogSgScratch<NW_V, MAX_H_V> *>(dyn_smem); \
    const uint32_t lane = threadIdx.x & 31u; \
    const uint32_t sg_id = threadIdx.x >> 5; \
    cover_dfs_fastlog_impl<NW_V, MAX_H_V>( \
        params, \
        reinterpret_cast<const PackedWorkItem<NW_V> *>(items_raw), \
        reinterpret_cast<PackedWorkItem<NW_V> *>(overflow_raw), \
        leaves_out, ctrl, \
        tg_mem[sg_id], lane, lc, warm_w_buf); \
} \
void lr_launch_fastlog_##SUFFIX( \
    dim3 grid, dim3 block, size_t smem, cudaStream_t stream, \
    const GpuParams &params, \
    const uint8_t *items_raw, uint8_t *overflow_raw, \
    GpuLeaf *leaves_out, uint32_t *ctrl, \
    const uint32_t *lc_ld, const uint16_t *lc_exp, const uint16_t *lc_log, \
    const uint16_t *lc_l, const uint16_t *lc_o3, \
    const uint8_t *warm_w_buf \
) { \
    const LcTabs lc = {lc_ld, lc_exp, lc_log, lc_l, lc_o3}; \
    cover_dfs_fastlog_##SUFFIX<<<grid, block, smem, stream>>>( \
        params, items_raw, overflow_raw, leaves_out, ctrl, lc, warm_w_buf); \
} \
const void *lr_fn_fastlog_##SUFFIX() { \
    return reinterpret_cast<const void *>(cover_dfs_fastlog_##SUFFIX); \
} \
cudaError_t lr_set_lc_l_##SUFFIX(const uint16_t *h_l, size_t l_len) { \
    return lr_upload_const_lc_l_tu(h_l, l_len); \
} \
void lr_launch_fast_##SUFFIX( \
    dim3 grid, dim3 block, size_t smem, cudaStream_t stream, \
    const GpuParams &params, \
    const uint32_t *masks, const uint32_t *coverer_bits, \
    const uint16_t *coverers_flat, const uint32_t *coverers_off, \
    const uint8_t *items_raw, uint8_t *overflow_raw, \
    GpuLeaf *leaves_out, uint32_t *ctrl, \
    const uint16_t *o3_rfwd, const uint16_t *o3_rinv, \
    const uint16_t *inv_mod_p, \
    const uint32_t *coverer_bits_soa, const uint32_t *masks_soa, \
    const uint16_t *coverers_soa \
) { \
    cover_dfs_fast_##SUFFIX<<<grid, block, smem, stream>>>( \
        params, masks, coverer_bits, coverers_flat, coverers_off, \
        items_raw, overflow_raw, leaves_out, ctrl, \
        o3_rfwd, o3_rinv, inv_mod_p, coverer_bits_soa, masks_soa, coverers_soa); \
} \
const void *lr_fn_fast_##SUFFIX() { \
    return reinterpret_cast<const void *>(cover_dfs_fast_##SUFFIX); \
}

#define DEFINE_CUDA_FAST_COVER_KERNEL(SUFFIX, NW_V, MAX_H_V, MAX_TPB, MIN_BLK_FAST, MIN_BLK_FASTLOG) \
    DEFINE_CUDA_FAST_COVER_KERNEL_TPB(SUFFIX, NW_V, MAX_H_V, MAX_TPB, MIN_BLK_FAST, MAX_TPB, MIN_BLK_FASTLOG)

#if !defined(LR_CUDA_SPLIT_TU) || defined(LR_CUDA_TU_SIMD_NW4)
DEFINE_CUDA_COVER_KERNEL(nw4,  4u,  128u, uint8_t,  128, 3)
#endif
#if !defined(LR_CUDA_SPLIT_TU) || defined(LR_CUDA_TU_FAST_NW4)
DEFINE_CUDA_FAST_COVER_KERNEL(nw4,  4u,  128u, 128, LR_CUDA_FAST_MIN_BLOCKS_SMALL, LR_CUDA_FASTLOG_MIN_BLOCKS_SMALL)
#endif

#if !defined(LR_CUDA_SPLIT_TU) || defined(LR_CUDA_TU_SIMD_NW5)
DEFINE_CUDA_COVER_KERNEL(nw5,  5u,  160u, uint8_t,  128, 3)
#endif
#if !defined(LR_CUDA_SPLIT_TU) || defined(LR_CUDA_TU_FAST_NW5)
DEFINE_CUDA_FAST_COVER_KERNEL(nw5,  5u,  160u, 128, LR_CUDA_FAST_MIN_BLOCKS_SMALL, LR_CUDA_FASTLOG_MIN_BLOCKS_SMALL)
#endif

#if !defined(LR_CUDA_SPLIT_TU) || defined(LR_CUDA_TU_SIMD_NW7)
DEFINE_CUDA_COVER_KERNEL(nw7,  7u,  224u, uint8_t,  128, 3)
#endif
#if !defined(LR_CUDA_SPLIT_TU) || defined(LR_CUDA_TU_FAST_NW7)
DEFINE_CUDA_FAST_COVER_KERNEL(nw7,  7u,  224u, 128, LR_CUDA_FAST_MIN_BLOCKS_SMALL, LR_CUDA_FASTLOG_MIN_BLOCKS_SMALL)
#endif

#if !defined(LR_CUDA_SPLIT_TU) || defined(LR_CUDA_TU_SIMD_NW8)
DEFINE_CUDA_COVER_KERNEL(nw8,  8u,  256u, uint8_t,  128, 3)
#endif
#if !defined(LR_CUDA_SPLIT_TU) || defined(LR_CUDA_TU_FAST_NW8)
DEFINE_CUDA_FAST_COVER_KERNEL(nw8,  8u,  256u, 128, LR_CUDA_FAST_MIN_BLOCKS_SMALL, LR_CUDA_FASTLOG_MIN_BLOCKS_SMALL)
#endif

#if !defined(LR_CUDA_SPLIT_TU) || defined(LR_CUDA_TU_SIMD_NW10)
DEFINE_CUDA_COVER_KERNEL(nw10, 10u, 320u, uint8_t,  128, 3)
#endif
#if !defined(LR_CUDA_SPLIT_TU) || defined(LR_CUDA_TU_FAST_NW10)
DEFINE_CUDA_FAST_COVER_KERNEL(nw10, 10u, 320u, 128, LR_CUDA_FAST_MIN_BLOCKS_NW10_12, LR_CUDA_FASTLOG_MIN_BLOCKS_NW10_12)
#endif

#if !defined(LR_CUDA_SPLIT_TU) || defined(LR_CUDA_TU_SIMD_NW12)
DEFINE_CUDA_COVER_KERNEL(nw12, 12u, 384u, uint8_t,  64, 4)
#endif
#if !defined(LR_CUDA_SPLIT_TU) || defined(LR_CUDA_TU_FAST_NW12)
DEFINE_CUDA_FAST_COVER_KERNEL_TPB(nw12, 12u, 384u, 128, LR_CUDA_FAST_MIN_BLOCKS_NW10_12, LR_CUDA_FASTLOG_TPB_NW12, LR_CUDA_FASTLOG_MIN_BLOCKS_NW10_12)
#endif

#if !defined(LR_CUDA_SPLIT_TU) || defined(LR_CUDA_TU_SIMD_NW14)
DEFINE_CUDA_COVER_KERNEL(nw14, 14u, 448u, uint8_t,  64, 4)
#endif
#if !defined(LR_CUDA_SPLIT_TU) || defined(LR_CUDA_TU_FAST_NW14)
DEFINE_CUDA_FAST_COVER_KERNEL_TPB(nw14, 14u, 448u, 128, LR_CUDA_FAST_MIN_BLOCKS_MED, LR_CUDA_FASTLOG_TPB_NW14, LR_CUDA_FASTLOG_MIN_BLOCKS_NW14)
#endif

#if !defined(LR_CUDA_SPLIT_TU) || defined(LR_CUDA_TU_SIMD_NW16)
DEFINE_CUDA_COVER_KERNEL(nw16, 16u, 512u, uint8_t,  64, 4)
#endif
#if !defined(LR_CUDA_SPLIT_TU) || defined(LR_CUDA_TU_FAST_NW16)
DEFINE_CUDA_FAST_COVER_KERNEL_TPB(nw16, 16u, 512u, 128, LR_CUDA_FAST_MIN_BLOCKS_MED, LR_CUDA_FASTLOG_TPB_NW16, LR_CUDA_FASTLOG_MIN_BLOCKS_NW16)
#endif

#if !defined(LR_CUDA_SPLIT_TU) || defined(LR_CUDA_TU_SIMD_NW20)
DEFINE_CUDA_COVER_KERNEL(nw20, 20u, 640u, uint16_t, 64, 4)
#endif
#if !defined(LR_CUDA_SPLIT_TU) || defined(LR_CUDA_TU_SIMD_NW20_U8)
DEFINE_CUDA_COVER_KERNEL(nw20_u8, 20u, 640u, uint8_t, 128, 2)
#endif
#if !defined(LR_CUDA_SPLIT_TU) || defined(LR_CUDA_TU_FAST_NW20)
DEFINE_CUDA_FAST_COVER_KERNEL(nw20, 20u, 640u, 128, LR_CUDA_FAST_MIN_BLOCKS_LARGE, LR_CUDA_FASTLOG_MIN_BLOCKS_LARGE)
#endif

#endif // !LR_CUDA_BRIDGE_ONLY
