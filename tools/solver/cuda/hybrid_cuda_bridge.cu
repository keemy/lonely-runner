// Purpose-built CUDA host bridge for Silver Theorem H (`lr_hybrid`) — Breakthrough B5.
// Implements the exact same 3-function C FFI (`lr_hybrid_gpu_init`, `lr_hybrid_gpu_run_batch`,
// `lr_hybrid_gpu_free`) as `tools/solver/metal/hybrid_bridge.m`, with pinned host buffers and
// device-only `HybridCensusItem` streaming between Kernel 1 and Kernel 2 on a single CUDA stream.

#include "hybrid_dfs.cu"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct LrHybridCudaCtx {
    int device_id;
    uint32_t nw;
    uint32_t dfs_warps_per_blk;
    uint32_t lift_warps_per_blk;
    uint32_t max_dfs_warps;
    uint32_t max_lift_warps;
    cudaStream_t stream;
    cudaEvent_t ev_start;
    cudaEvent_t ev_mid;
    cudaEvent_t ev_end;

    uint8_t  *d_ro_slab;
    uint32_t *d_hankel_win;
    uint16_t *d_exp_tbl;
    uint16_t *d_r_less_log;
    uint16_t *d_root_rank_log;
    uint8_t  *d_rank1_log;
    uint16_t *d_s_less_log;
    uint8_t  *d_rank2_log;
    uint16_t *d_t_less_log;
    uint32_t *d_e1_cov0_log;
    uint32_t *d_e1_cov1_log;
    uint16_t *d_inv_deg;
    uint32_t *d_wshift_cost;

    uint32_t *d_ctrl;
    uint32_t *h_ctrl;

    HybridWorkItem *h_items_wc;
    HybridWorkItem *d_items;
    size_t items_cap;
    HybridCensusItem *d_census;
    size_t census_cap;
    HybridLeaf *d_tree;
    HybridLeaf *h_tree;
    size_t tree_cap;
    int zc_tree;
    HybridLeaf *d_fallback;
    HybridLeaf *h_fallback;
    size_t fallback_cap;
    int zc_fallback;
    HybridWorkItem *d_ov;
    HybridWorkItem *h_ov;
    size_t ov_cap;
    int zc_ov;
    HybridSgStats *d_sg_stats;
    HybridSgStats *h_sg_stats;
    size_t sg_stats_cap;

    int debug;
    char dev_name[128];
};

static void hyb_write_err(char *buf, size_t len, const char *msg) {
    if (buf && len > 0) {
        snprintf(buf, len, "%s", msg ? msg : "unknown CUDA error");
    }
}

static void hyb_write_cuda_err(char *buf, size_t len, const char *where, cudaError_t err) {
    if (buf && len > 0) {
        snprintf(buf, len, "%s: %s (%d)", where, cudaGetErrorString(err), (int)err);
    }
}

static inline size_t hyb_align_up_256(size_t n) {
    return (n + 255u) & ~size_t(255u);
}

extern "C" void lr_hybrid_gpu_free(void *ctx_ptr);

extern "C" void *lr_hybrid_gpu_init(
    const char *msl_source,
    uint32_t nw,
    const uint32_t *hankel_win, size_t hankel_win_len,
    const uint16_t *exp_tbl, size_t exp_tbl_len,
    const uint16_t *l_list, size_t l_list_len,
    const uint16_t *r_less_log, size_t r_less_log_len,
    const uint16_t *root_rank_log, size_t root_rank_log_len,
    const uint8_t  *rank1_log, size_t rank1_log_len,
    const uint16_t *s_less_log, size_t s_less_log_len,
    const uint8_t  *rank2_log, size_t rank2_log_len,
    const uint16_t *t_less_log, size_t t_less_log_len,
    const uint32_t *e1_cov0_log, size_t e1_cov0_len,
    const uint32_t *e1_cov1_log, size_t e1_cov1_len,
    const uint16_t *inv_deg_u16, size_t inv_deg_len,
    const uint32_t *wshift_cost, size_t wshift_cost_len,
    char *err_buf, size_t err_len,
    char *dev_name_out, size_t dev_name_len
) {
    (void)msl_source;
    (void)l_list;
    (void)l_list_len;

    int dev_count = 0;
    cudaError_t err = cudaGetDeviceCount(&dev_count);
    if (err != cudaSuccess || dev_count <= 0) {
        hyb_write_err(err_buf, err_len, "no CUDA devices found");
        return nullptr;
    }
    int dev_id = 0;
    const char *dev_env = getenv("LR_CUDA_DEVICE");
    if (dev_env && dev_env[0] != '\0') {
        int d = atoi(dev_env);
        if (d >= 0 && d < dev_count) dev_id = d;
    }
    err = cudaSetDevice(dev_id);
    if (err != cudaSuccess) {
        hyb_write_cuda_err(err_buf, err_len, "cudaSetDevice", err);
        return nullptr;
    }
    cudaDeviceProp prop;
    memset(&prop, 0, sizeof(prop));
    err = cudaGetDeviceProperties(&prop, dev_id);
    if (err != cudaSuccess) {
        hyb_write_cuda_err(err_buf, err_len, "cudaGetDeviceProperties", err);
        return nullptr;
    }

    LrHybridCudaCtx *ctx = (LrHybridCudaCtx *)calloc(1, sizeof(LrHybridCudaCtx));
    if (!ctx) {
        hyb_write_err(err_buf, err_len, "host allocation failed");
        return nullptr;
    }
    ctx->device_id = dev_id;
    size_t m_eff = exp_tbl_len;
    if (m_eff == 0u) m_eff = (size_t)nw * 32u;
    if (m_eff <= 96u) {
        ctx->nw = 3u;
        ctx->dfs_warps_per_blk = CU_DFS_WARPS_NW3;
        ctx->lift_warps_per_blk = CU_LIFT_WARPS_NW3;
    } else if (m_eff <= 128u) {
        ctx->nw = 4u;
        ctx->dfs_warps_per_blk = CU_DFS_WARPS_NW4;
        ctx->lift_warps_per_blk = CU_LIFT_WARPS_NW4;
    } else if (m_eff <= 160u) {
        ctx->nw = 5u;
        ctx->dfs_warps_per_blk = CU_DFS_WARPS_NW5;
        ctx->lift_warps_per_blk = CU_LIFT_WARPS_NW5;
    } else if (m_eff <= 192u) {
        ctx->nw = 6u;
        ctx->dfs_warps_per_blk = CU_DFS_WARPS_NW6;
        ctx->lift_warps_per_blk = CU_LIFT_WARPS_NW6;
    } else if (m_eff <= 224u) {
        ctx->nw = 7u;
        ctx->dfs_warps_per_blk = CU_DFS_WARPS_NW7;
        ctx->lift_warps_per_blk = CU_LIFT_WARPS_NW7;
    } else {
        ctx->nw = 8u;
        ctx->dfs_warps_per_blk = CU_DFS_WARPS_NW8;
        ctx->lift_warps_per_blk = CU_LIFT_WARPS_NW8;
    }

    // Occupancy-based resident persistent grid sizing (eliminates 3x oversubscription).
    int dfs_blks_sm = 4, lift_blks_sm = 6;
    const void *dfs_fn = nullptr;
    const void *lift_fn = nullptr;
    switch (ctx->nw) {
        case 3u:
            dfs_fn = (const void *)hybrid_cov2_dfs_nw3;
            lift_fn = (const void *)hybrid_census_lift_nw3;
            break;
        case 4u:
            dfs_fn = (const void *)hybrid_cov2_dfs_nw4;
            lift_fn = (const void *)hybrid_census_lift_nw4;
            break;
        case 5u:
            dfs_fn = (const void *)hybrid_cov2_dfs_nw5;
            lift_fn = (const void *)hybrid_census_lift_nw5;
            break;
        case 6u:
            dfs_fn = (const void *)hybrid_cov2_dfs_nw6;
            lift_fn = (const void *)hybrid_census_lift_nw6;
            break;
        case 7u:
            dfs_fn = (const void *)hybrid_cov2_dfs_nw7;
            lift_fn = (const void *)hybrid_census_lift_nw7;
            break;
        default:
            dfs_fn = (const void *)hybrid_cov2_dfs_nw8;
            lift_fn = (const void *)hybrid_census_lift_nw8;
            break;
    }
    (void)cudaFuncSetAttribute(dfs_fn, cudaFuncAttributePreferredSharedMemoryCarveout, cudaSharedmemCarveoutMaxShared);
    (void)cudaFuncSetAttribute(lift_fn, cudaFuncAttributePreferredSharedMemoryCarveout, cudaSharedmemCarveoutMaxShared);
    (void)cudaGetLastError();
    if (cudaOccupancyMaxActiveBlocksPerMultiprocessor(&dfs_blks_sm, dfs_fn, (int)(ctx->dfs_warps_per_blk * 32u), 0) != cudaSuccess || dfs_blks_sm <= 0) {
        (void)cudaGetLastError();
        dfs_blks_sm = 4;
    }
    if (cudaOccupancyMaxActiveBlocksPerMultiprocessor(&lift_blks_sm, lift_fn, (int)(ctx->lift_warps_per_blk * 32u), 0) != cudaSuccess || lift_blks_sm <= 0) {
        (void)cudaGetLastError();
        lift_blks_sm = 6;
    }
    ctx->max_dfs_warps = (uint32_t)(prop.multiProcessorCount * dfs_blks_sm * (int)ctx->dfs_warps_per_blk);
    ctx->max_lift_warps = (uint32_t)(prop.multiProcessorCount * lift_blks_sm * (int)ctx->lift_warps_per_blk);
    if (ctx->max_dfs_warps < ctx->dfs_warps_per_blk) ctx->max_dfs_warps = ctx->dfs_warps_per_blk;
    if (ctx->max_lift_warps < ctx->lift_warps_per_blk) ctx->max_lift_warps = ctx->lift_warps_per_blk;
    const char *ms_env = getenv("LR_HYBRID_GPU_MAX_SGS");
    if (ms_env && ms_env[0] != '\0') {
        int mv = atoi(ms_env);
        if (mv >= 128 && mv <= 16384) {
            ctx->max_dfs_warps = (uint32_t)mv;
            ctx->max_lift_warps = (uint32_t)mv;
        }
    }
    ctx->debug = (getenv("LR_GPU_DEBUG") != nullptr) ? 1 : 0;
    snprintf(ctx->dev_name, sizeof(ctx->dev_name), "%s", prop.name);
    if (dev_name_out && dev_name_len > 0) {
        snprintf(dev_name_out, dev_name_len, "%s", ctx->dev_name);
    }

    // Coalesce all 12 read-only tables into 1 cudaMalloc + 1 cudaMemcpy slab.
    size_t sz[12] = {
        (hankel_win_len > 0 ? hankel_win_len : 1) * sizeof(uint32_t),
        (exp_tbl_len > 0 ? exp_tbl_len : 1) * sizeof(uint16_t),
        (r_less_log_len > 0 ? r_less_log_len : 1) * sizeof(uint16_t),
        (root_rank_log_len > 0 ? root_rank_log_len : 1) * sizeof(uint16_t),
        (rank1_log_len > 0 ? rank1_log_len : 1) * sizeof(uint8_t),
        (s_less_log_len > 0 ? s_less_log_len : 1) * sizeof(uint16_t),
        (rank2_log_len > 0 ? rank2_log_len : 1) * sizeof(uint8_t),
        (t_less_log_len > 0 ? t_less_log_len : 1) * sizeof(uint16_t),
        (e1_cov0_len > 0 ? e1_cov0_len : 1) * sizeof(uint32_t),
        (e1_cov1_len > 0 ? e1_cov1_len : 1) * sizeof(uint32_t),
        (inv_deg_len > 0 ? inv_deg_len : 1) * sizeof(uint16_t),
        (wshift_cost_len > 0 ? wshift_cost_len : 1) * sizeof(uint32_t),
    };
    const void *srcs[12] = {
        (hankel_win_len > 0 && hankel_win) ? (const void *)hankel_win : nullptr,
        (exp_tbl_len > 0 && exp_tbl) ? (const void *)exp_tbl : nullptr,
        (r_less_log_len > 0 && r_less_log) ? (const void *)r_less_log : nullptr,
        (root_rank_log_len > 0 && root_rank_log) ? (const void *)root_rank_log : nullptr,
        (rank1_log_len > 0 && rank1_log) ? (const void *)rank1_log : nullptr,
        (s_less_log_len > 0 && s_less_log) ? (const void *)s_less_log : nullptr,
        (rank2_log_len > 0 && rank2_log) ? (const void *)rank2_log : nullptr,
        (t_less_log_len > 0 && t_less_log) ? (const void *)t_less_log : nullptr,
        (e1_cov0_len > 0 && e1_cov0_log) ? (const void *)e1_cov0_log : nullptr,
        (e1_cov1_len > 0 && e1_cov1_log) ? (const void *)e1_cov1_log : nullptr,
        (inv_deg_len > 0 && inv_deg_u16) ? (const void *)inv_deg_u16 : nullptr,
        (wshift_cost_len > 0 && wshift_cost) ? (const void *)wshift_cost : nullptr,
    };
    size_t off[12];
    size_t slab_b = 0;
    for (int i = 0; i < 12; i++) {
        off[i] = slab_b;
        slab_b += hyb_align_up_256(sz[i]);
    }
    uint8_t *h_stage = (uint8_t *)calloc(1, slab_b);
    if (!h_stage) {
        hyb_write_err(err_buf, err_len, "host alloc hybrid RO slab");
        lr_hybrid_gpu_free(ctx);
        return nullptr;
    }
    for (int i = 0; i < 12; i++) {
        if (srcs[i] != nullptr) memcpy(h_stage + off[i], srcs[i], sz[i]);
    }

    if ((err = cudaStreamCreateWithFlags(&ctx->stream, cudaStreamNonBlocking)) != cudaSuccess
        || (err = cudaEventCreate(&ctx->ev_start)) != cudaSuccess
        || (err = cudaEventCreate(&ctx->ev_mid)) != cudaSuccess
        || (err = cudaEventCreate(&ctx->ev_end)) != cudaSuccess
        || (err = cudaMalloc((void **)&ctx->d_ro_slab, slab_b)) != cudaSuccess
        || (err = cudaMemcpy(ctx->d_ro_slab, h_stage, slab_b, cudaMemcpyHostToDevice)) != cudaSuccess
        || (err = cudaMalloc((void **)&ctx->d_ctrl, 16 * sizeof(uint32_t))) != cudaSuccess
        || (err = cudaMallocHost((void **)&ctx->h_ctrl, 16 * sizeof(uint32_t))) != cudaSuccess) {
        free(h_stage);
        hyb_write_cuda_err(err_buf, err_len, "lr_hybrid_gpu_init", err);
        lr_hybrid_gpu_free(ctx);
        return nullptr;
    }
    free(h_stage);
    ctx->d_hankel_win    = reinterpret_cast<uint32_t *>(ctx->d_ro_slab + off[0]);
    ctx->d_exp_tbl       = reinterpret_cast<uint16_t *>(ctx->d_ro_slab + off[1]);
    ctx->d_r_less_log    = reinterpret_cast<uint16_t *>(ctx->d_ro_slab + off[2]);
    ctx->d_root_rank_log = reinterpret_cast<uint16_t *>(ctx->d_ro_slab + off[3]);
    ctx->d_rank1_log     = reinterpret_cast<uint8_t  *>(ctx->d_ro_slab + off[4]);
    ctx->d_s_less_log    = reinterpret_cast<uint16_t *>(ctx->d_ro_slab + off[5]);
    ctx->d_rank2_log     = reinterpret_cast<uint8_t  *>(ctx->d_ro_slab + off[6]);
    ctx->d_t_less_log    = reinterpret_cast<uint16_t *>(ctx->d_ro_slab + off[7]);
    ctx->d_e1_cov0_log   = reinterpret_cast<uint32_t *>(ctx->d_ro_slab + off[8]);
    ctx->d_e1_cov1_log   = reinterpret_cast<uint32_t *>(ctx->d_ro_slab + off[9]);
    ctx->d_inv_deg       = reinterpret_cast<uint16_t *>(ctx->d_ro_slab + off[10]);
    ctx->d_wshift_cost   = reinterpret_cast<uint32_t *>(ctx->d_ro_slab + off[11]);

    if (ctx->debug) {
        cudaFuncAttributes dfs_attr, lift_attr;
        cudaFuncGetAttributes(&dfs_attr, dfs_fn);
        cudaFuncGetAttributes(&lift_attr, lift_fn);
        fprintf(stderr, "HYBRID_CUDADBG dev=%s SMs=%d nw=%u dfs=(regs=%d localB=%zu wpb=%u activeW=%d maxW=%u) lift=(regs=%d wpb=%u activeW=%d maxW=%u)\n",
            ctx->dev_name, prop.multiProcessorCount, ctx->nw,
            dfs_attr.numRegs, dfs_attr.localSizeBytes, ctx->dfs_warps_per_blk, dfs_blks_sm * (int)ctx->dfs_warps_per_blk, ctx->max_dfs_warps,
            lift_attr.numRegs, ctx->lift_warps_per_blk, lift_blks_sm * (int)ctx->lift_warps_per_blk, ctx->max_lift_warps);
    }
    return (void *)ctx;
}

extern "C" int lr_hybrid_gpu_run_batch(
    void *ctx_ptr,
    const HybridGpuParams *params,
    const HybridWorkItem *items,
    uint32_t num_items,
    HybridSgStats *stats_out,
    uint32_t *ctrl_out,
    const HybridLeaf **tree_ptr_out,
    const HybridLeaf **fallback_ptr_out,
    const HybridWorkItem **ov_ptr_out,
    double *gpu_ms_out,
    char *err_buf, size_t err_len
) {
    if (!ctx_ptr || !params || !stats_out || !ctrl_out) {
        hyb_write_err(err_buf, err_len, "invalid argument to lr_hybrid_gpu_run_batch");
        return -1;
    }
    LrHybridCudaCtx *ctx = (LrHybridCudaCtx *)ctx_ptr;
    memset(stats_out, 0, sizeof(HybridSgStats));
    memset(ctrl_out, 0, 16 * sizeof(uint32_t));
    if (tree_ptr_out) *tree_ptr_out = nullptr;
    if (fallback_ptr_out) *fallback_ptr_out = nullptr;
    if (ov_ptr_out) *ov_ptr_out = nullptr;
    if (gpu_ms_out) *gpu_ms_out = 0.0;
    if (num_items == 0u) return 0;

    cudaError_t err = cudaSetDevice(ctx->device_id);
    if (err != cudaSuccess) {
        hyb_write_cuda_err(err_buf, err_len, "cudaSetDevice", err);
        return -1;
    }

    if ((size_t)num_items > ctx->items_cap) {
        if (ctx->h_items_wc) { cudaFreeHost(ctx->h_items_wc); ctx->h_items_wc = nullptr; }
        if (ctx->d_items) { cudaFree(ctx->d_items); ctx->d_items = nullptr; }
        ctx->items_cap = 0;
        size_t cap = (size_t)num_items < 8192u ? 8192u : (size_t)num_items * 2u;
        if ((err = cudaHostAlloc((void **)&ctx->h_items_wc, cap * sizeof(HybridWorkItem), cudaHostAllocWriteCombined)) != cudaSuccess
            || (err = cudaMalloc((void **)&ctx->d_items, cap * sizeof(HybridWorkItem))) != cudaSuccess) {
            hyb_write_cuda_err(err_buf, err_len, "alloc items", err);
            return -1;
        }
        ctx->items_cap = cap;
    }
    if ((size_t)params->max_census > ctx->census_cap) {
        if (ctx->d_census) { cudaFree(ctx->d_census); ctx->d_census = nullptr; }
        ctx->census_cap = 0;
        size_t cap = (size_t)params->max_census;
        err = cudaMalloc((void **)&ctx->d_census, cap * sizeof(HybridCensusItem));
        if (err != cudaSuccess) { hyb_write_cuda_err(err_buf, err_len, "alloc d_census", err); return -1; }
        ctx->census_cap = cap;
    }
    if ((size_t)params->max_tree > ctx->tree_cap) {
        if (ctx->d_tree && !ctx->zc_tree) cudaFree(ctx->d_tree);
        ctx->d_tree = nullptr;
        if (ctx->h_tree) { cudaFreeHost(ctx->h_tree); ctx->h_tree = nullptr; }
        ctx->zc_tree = 0;
        ctx->tree_cap = 0;
        size_t cap = (size_t)params->max_tree;
        if ((err = cudaHostAlloc((void **)&ctx->h_tree, cap * sizeof(HybridLeaf), cudaHostAllocMapped)) == cudaSuccess
            && (err = cudaHostGetDevicePointer((void **)&ctx->d_tree, ctx->h_tree, 0)) == cudaSuccess) {
            ctx->zc_tree = 1;
        } else {
            (void)cudaGetLastError();
            if (ctx->h_tree) { cudaFreeHost(ctx->h_tree); ctx->h_tree = nullptr; }
            ctx->d_tree = nullptr;
            if ((err = cudaMalloc((void **)&ctx->d_tree, cap * sizeof(HybridLeaf))) != cudaSuccess
                || (err = cudaMallocHost((void **)&ctx->h_tree, cap * sizeof(HybridLeaf))) != cudaSuccess) {
                hyb_write_cuda_err(err_buf, err_len, "alloc tree", err);
                return -1;
            }
        }
        ctx->tree_cap = cap;
    }
    if ((size_t)params->max_fallback > ctx->fallback_cap) {
        if (ctx->d_fallback && !ctx->zc_fallback) cudaFree(ctx->d_fallback);
        ctx->d_fallback = nullptr;
        if (ctx->h_fallback) { cudaFreeHost(ctx->h_fallback); ctx->h_fallback = nullptr; }
        ctx->zc_fallback = 0;
        ctx->fallback_cap = 0;
        size_t cap = (size_t)params->max_fallback;
        if ((err = cudaHostAlloc((void **)&ctx->h_fallback, cap * sizeof(HybridLeaf), cudaHostAllocMapped)) == cudaSuccess
            && (err = cudaHostGetDevicePointer((void **)&ctx->d_fallback, ctx->h_fallback, 0)) == cudaSuccess) {
            ctx->zc_fallback = 1;
        } else {
            (void)cudaGetLastError();
            if (ctx->h_fallback) { cudaFreeHost(ctx->h_fallback); ctx->h_fallback = nullptr; }
            ctx->d_fallback = nullptr;
            if ((err = cudaMalloc((void **)&ctx->d_fallback, cap * sizeof(HybridLeaf))) != cudaSuccess
                || (err = cudaMallocHost((void **)&ctx->h_fallback, cap * sizeof(HybridLeaf))) != cudaSuccess) {
                hyb_write_cuda_err(err_buf, err_len, "alloc fallback", err);
                return -1;
            }
        }
        ctx->fallback_cap = cap;
    }
    if ((size_t)params->max_overflow > ctx->ov_cap) {
        if (ctx->d_ov && !ctx->zc_ov) cudaFree(ctx->d_ov);
        ctx->d_ov = nullptr;
        if (ctx->h_ov) { cudaFreeHost(ctx->h_ov); ctx->h_ov = nullptr; }
        ctx->zc_ov = 0;
        ctx->ov_cap = 0;
        size_t cap = (size_t)params->max_overflow;
        if ((err = cudaHostAlloc((void **)&ctx->h_ov, cap * sizeof(HybridWorkItem), cudaHostAllocMapped)) == cudaSuccess
            && (err = cudaHostGetDevicePointer((void **)&ctx->d_ov, ctx->h_ov, 0)) == cudaSuccess) {
            ctx->zc_ov = 1;
        } else {
            (void)cudaGetLastError();
            if (ctx->h_ov) { cudaFreeHost(ctx->h_ov); ctx->h_ov = nullptr; }
            ctx->d_ov = nullptr;
            if ((err = cudaMalloc((void **)&ctx->d_ov, cap * sizeof(HybridWorkItem))) != cudaSuccess
                || (err = cudaMallocHost((void **)&ctx->h_ov, cap * sizeof(HybridWorkItem))) != cudaSuccess) {
                hyb_write_cuda_err(err_buf, err_len, "alloc ov", err);
                return -1;
            }
        }
        ctx->ov_cap = cap;
    }

    uint32_t needed_dfs = (num_items < ctx->max_dfs_warps) ? num_items : ctx->max_dfs_warps;
    uint32_t dfs_blks = (needed_dfs + ctx->dfs_warps_per_blk - 1u) / ctx->dfs_warps_per_blk;
    if (dfs_blks == 0u) dfs_blks = 1u;
    uint32_t total_dfs_warps = dfs_blks * ctx->dfs_warps_per_blk;

    if ((size_t)total_dfs_warps > ctx->sg_stats_cap) {
        if (ctx->d_sg_stats) cudaFree(ctx->d_sg_stats);
        if (ctx->h_sg_stats) cudaFreeHost(ctx->h_sg_stats);
        size_t cap = (size_t)ctx->max_dfs_warps > (size_t)total_dfs_warps ? (size_t)ctx->max_dfs_warps : (size_t)total_dfs_warps;
        if ((err = cudaMalloc((void **)&ctx->d_sg_stats, cap * sizeof(HybridSgStats))) != cudaSuccess
            || (err = cudaMallocHost((void **)&ctx->h_sg_stats, cap * sizeof(HybridSgStats))) != cudaSuccess) {
            hyb_write_cuda_err(err_buf, err_len, "alloc sg_stats", err);
            return -1;
        }
        ctx->sg_stats_cap = cap;
    }

    memcpy(ctx->h_items_wc, items, (size_t)num_items * sizeof(HybridWorkItem));
    if ((err = cudaMemcpyAsync(ctx->d_items, ctx->h_items_wc, (size_t)num_items * sizeof(HybridWorkItem),
                               cudaMemcpyHostToDevice, ctx->stream)) != cudaSuccess
        || (err = cudaMemsetAsync(ctx->d_ctrl, 0, 16 * sizeof(uint32_t), ctx->stream)) != cudaSuccess
        || (err = cudaMemsetAsync(ctx->d_sg_stats, 0, (size_t)total_dfs_warps * sizeof(HybridSgStats),
                                  ctx->stream)) != cudaSuccess) {
        hyb_write_cuda_err(err_buf, err_len, "H2D / memset", err);
        return -1;
    }

    cudaEventRecord(ctx->ev_start, ctx->stream);

    uint32_t lift_blks = (ctx->max_lift_warps + ctx->lift_warps_per_blk - 1u) / ctx->lift_warps_per_blk;
    if (lift_blks == 0u) lift_blks = 1u;

    if (ctx->nw == 3u) {
        hybrid_cov2_dfs_nw3<<<dfs_blks, ctx->dfs_warps_per_blk * 32u, 0, ctx->stream>>>(
            *params, ctx->d_hankel_win, ctx->d_exp_tbl, ctx->d_r_less_log, ctx->d_root_rank_log,
            ctx->d_rank1_log, ctx->d_s_less_log, ctx->d_rank2_log, ctx->d_t_less_log,
            ctx->d_inv_deg, ctx->d_items, ctx->d_ctrl, ctx->d_census, ctx->d_tree,
            ctx->d_fallback, ctx->d_ov, ctx->d_sg_stats);
        if (ctx->debug) cudaEventRecord(ctx->ev_mid, ctx->stream);
        hybrid_census_lift_nw3<<<lift_blks, ctx->lift_warps_per_blk * 32u, 0, ctx->stream>>>(
            *params, ctx->d_exp_tbl, ctx->d_e1_cov0_log, ctx->d_e1_cov1_log, ctx->d_wshift_cost,
            ctx->d_census, ctx->d_ctrl, ctx->d_fallback);
    } else if (ctx->nw == 4u) {
        hybrid_cov2_dfs_nw4<<<dfs_blks, ctx->dfs_warps_per_blk * 32u, 0, ctx->stream>>>(
            *params, ctx->d_hankel_win, ctx->d_exp_tbl, ctx->d_r_less_log, ctx->d_root_rank_log,
            ctx->d_rank1_log, ctx->d_s_less_log, ctx->d_rank2_log, ctx->d_t_less_log,
            ctx->d_inv_deg, ctx->d_items, ctx->d_ctrl, ctx->d_census, ctx->d_tree,
            ctx->d_fallback, ctx->d_ov, ctx->d_sg_stats);
        if (ctx->debug) cudaEventRecord(ctx->ev_mid, ctx->stream);
        hybrid_census_lift_nw4<<<lift_blks, ctx->lift_warps_per_blk * 32u, 0, ctx->stream>>>(
            *params, ctx->d_exp_tbl, ctx->d_e1_cov0_log, ctx->d_e1_cov1_log, ctx->d_wshift_cost,
            ctx->d_census, ctx->d_ctrl, ctx->d_fallback);
    } else if (ctx->nw == 5u) {
        hybrid_cov2_dfs_nw5<<<dfs_blks, ctx->dfs_warps_per_blk * 32u, 0, ctx->stream>>>(
            *params, ctx->d_hankel_win, ctx->d_exp_tbl, ctx->d_r_less_log, ctx->d_root_rank_log,
            ctx->d_rank1_log, ctx->d_s_less_log, ctx->d_rank2_log, ctx->d_t_less_log,
            ctx->d_inv_deg, ctx->d_items, ctx->d_ctrl, ctx->d_census, ctx->d_tree,
            ctx->d_fallback, ctx->d_ov, ctx->d_sg_stats);
        if (ctx->debug) cudaEventRecord(ctx->ev_mid, ctx->stream);
        hybrid_census_lift_nw5<<<lift_blks, ctx->lift_warps_per_blk * 32u, 0, ctx->stream>>>(
            *params, ctx->d_exp_tbl, ctx->d_e1_cov0_log, ctx->d_e1_cov1_log, ctx->d_wshift_cost,
            ctx->d_census, ctx->d_ctrl, ctx->d_fallback);
    } else if (ctx->nw == 6u) {
        hybrid_cov2_dfs_nw6<<<dfs_blks, ctx->dfs_warps_per_blk * 32u, 0, ctx->stream>>>(
            *params, ctx->d_hankel_win, ctx->d_exp_tbl, ctx->d_r_less_log, ctx->d_root_rank_log,
            ctx->d_rank1_log, ctx->d_s_less_log, ctx->d_rank2_log, ctx->d_t_less_log,
            ctx->d_inv_deg, ctx->d_items, ctx->d_ctrl, ctx->d_census, ctx->d_tree,
            ctx->d_fallback, ctx->d_ov, ctx->d_sg_stats);
        if (ctx->debug) cudaEventRecord(ctx->ev_mid, ctx->stream);
        hybrid_census_lift_nw6<<<lift_blks, ctx->lift_warps_per_blk * 32u, 0, ctx->stream>>>(
            *params, ctx->d_exp_tbl, ctx->d_e1_cov0_log, ctx->d_e1_cov1_log, ctx->d_wshift_cost,
            ctx->d_census, ctx->d_ctrl, ctx->d_fallback);
    } else if (ctx->nw == 7u) {
        hybrid_cov2_dfs_nw7<<<dfs_blks, ctx->dfs_warps_per_blk * 32u, 0, ctx->stream>>>(
            *params, ctx->d_hankel_win, ctx->d_exp_tbl, ctx->d_r_less_log, ctx->d_root_rank_log,
            ctx->d_rank1_log, ctx->d_s_less_log, ctx->d_rank2_log, ctx->d_t_less_log,
            ctx->d_inv_deg, ctx->d_items, ctx->d_ctrl, ctx->d_census, ctx->d_tree,
            ctx->d_fallback, ctx->d_ov, ctx->d_sg_stats);
        if (ctx->debug) cudaEventRecord(ctx->ev_mid, ctx->stream);
        hybrid_census_lift_nw7<<<lift_blks, ctx->lift_warps_per_blk * 32u, 0, ctx->stream>>>(
            *params, ctx->d_exp_tbl, ctx->d_e1_cov0_log, ctx->d_e1_cov1_log, ctx->d_wshift_cost,
            ctx->d_census, ctx->d_ctrl, ctx->d_fallback);
    } else {
        hybrid_cov2_dfs_nw8<<<dfs_blks, ctx->dfs_warps_per_blk * 32u, 0, ctx->stream>>>(
            *params, ctx->d_hankel_win, ctx->d_exp_tbl, ctx->d_r_less_log, ctx->d_root_rank_log,
            ctx->d_rank1_log, ctx->d_s_less_log, ctx->d_rank2_log, ctx->d_t_less_log,
            ctx->d_inv_deg, ctx->d_items, ctx->d_ctrl, ctx->d_census, ctx->d_tree,
            ctx->d_fallback, ctx->d_ov, ctx->d_sg_stats);
        if (ctx->debug) cudaEventRecord(ctx->ev_mid, ctx->stream);
        hybrid_census_lift_nw8<<<lift_blks, ctx->lift_warps_per_blk * 32u, 0, ctx->stream>>>(
            *params, ctx->d_exp_tbl, ctx->d_e1_cov0_log, ctx->d_e1_cov1_log, ctx->d_wshift_cost,
            ctx->d_census, ctx->d_ctrl, ctx->d_fallback);
    }

    err = cudaGetLastError();
    if (err != cudaSuccess) {
        hyb_write_cuda_err(err_buf, err_len, "kernel launch", err);
        return -1;
    }

    cudaEventRecord(ctx->ev_end, ctx->stream);

    if ((err = cudaMemcpyAsync(ctx->h_ctrl, ctx->d_ctrl, 16 * sizeof(uint32_t),
                               cudaMemcpyDeviceToHost, ctx->stream)) != cudaSuccess
        || (err = cudaMemcpyAsync(ctx->h_sg_stats, ctx->d_sg_stats,
                                  (size_t)total_dfs_warps * sizeof(HybridSgStats),
                                  cudaMemcpyDeviceToHost, ctx->stream)) != cudaSuccess
        || (err = cudaStreamSynchronize(ctx->stream)) != cudaSuccess) {
        hyb_write_cuda_err(err_buf, err_len, "D2H ctrl/stats", err);
        return -1;
    }

    float ms = 0.0f;
    cudaEventElapsedTime(&ms, ctx->ev_start, ctx->ev_end);
    if (gpu_ms_out) *gpu_ms_out = (ms > 0.0f) ? (double)ms : 0.0;
    if (ctx->debug) {
        float dfs_ms = 0.0f, lift_ms = 0.0f;
        cudaEventElapsedTime(&dfs_ms, ctx->ev_start, ctx->ev_mid);
        cudaEventElapsedTime(&lift_ms, ctx->ev_mid, ctx->ev_end);
        fprintf(stderr, "HYBRID_CUDABATCH items=%u cens=%u dfs_ms=%.2f lift_ms=%.2f tot_ms=%.2f\n",
            num_items, ctx->h_ctrl[CTRL_CENSUS_CNT], dfs_ms, lift_ms, ms);
    }

    memcpy(ctrl_out, ctx->h_ctrl, 16 * sizeof(uint32_t));
    uint32_t trunc = ctrl_out[CTRL_TRUNCATED];
    if (trunc == 0u) {
        uint32_t tc = ctrl_out[CTRL_TREE_CNT];
        uint32_t fc = ctrl_out[CTRL_FALLBACK_CNT];
        uint32_t oc = ctrl_out[CTRL_OV_CNT];
        if (!ctx->zc_tree && tc > 0u && tc <= params->max_tree) {
            err = cudaMemcpy(ctx->h_tree, ctx->d_tree, (size_t)tc * sizeof(HybridLeaf), cudaMemcpyDeviceToHost);
            if (err != cudaSuccess) { hyb_write_cuda_err(err_buf, err_len, "D2H tree", err); return -1; }
        }
        if (!ctx->zc_fallback && fc > 0u && fc <= params->max_fallback) {
            err = cudaMemcpy(ctx->h_fallback, ctx->d_fallback, (size_t)fc * sizeof(HybridLeaf), cudaMemcpyDeviceToHost);
            if (err != cudaSuccess) { hyb_write_cuda_err(err_buf, err_len, "D2H fallback", err); return -1; }
        }
        if (!ctx->zc_ov && oc > 0u && oc <= params->max_overflow) {
            err = cudaMemcpy(ctx->h_ov, ctx->d_ov, (size_t)oc * sizeof(HybridWorkItem), cudaMemcpyDeviceToHost);
            if (err != cudaSuccess) { hyb_write_cuda_err(err_buf, err_len, "D2H ov", err); return -1; }
        }
    }

    uint64_t h_lo = 0ULL, h_hi = 0ULL;
    for (uint32_t i = 0u; i < total_dfs_warps; i++) {
        const HybridSgStats &s = ctx->h_sg_stats[i];
        stats_out->cover_nodes           += s.cover_nodes;
        stats_out->l1_covers             += s.l1_covers;
        stats_out->census_covers         += s.census_covers;
        stats_out->census_e1_fast_killed += s.census_e1_fast_killed;
        stats_out->tree_covers           += s.tree_covers;
        uint64_t nlo = h_lo + s.l1_hash_lo;
        uint64_t carry = (nlo < h_lo) ? 1ULL : 0ULL;
        h_lo = nlo;
        h_hi = h_hi + s.l1_hash_hi + carry;
        for (uint32_t k = 0u; k < 25u; k++) stats_out->size_hist[k] += s.size_hist[k];
    }
    stats_out->l1_hash_lo = h_lo;
    stats_out->l1_hash_hi = h_hi;

    if (tree_ptr_out)     *tree_ptr_out     = ctx->h_tree;
    if (fallback_ptr_out) *fallback_ptr_out = ctx->h_fallback;
    if (ov_ptr_out)       *ov_ptr_out       = ctx->h_ov;
    return 0;
}

extern "C" void lr_hybrid_gpu_free(void *ctx_ptr) {
    if (!ctx_ptr) return;
    LrHybridCudaCtx *ctx = (LrHybridCudaCtx *)ctx_ptr;
    if (ctx->stream) cudaStreamSynchronize(ctx->stream);
    if (ctx->d_ro_slab)       cudaFree(ctx->d_ro_slab);
    if (ctx->d_ctrl)          cudaFree(ctx->d_ctrl);
    if (ctx->h_ctrl)          cudaFreeHost(ctx->h_ctrl);
    if (ctx->h_items_wc)      cudaFreeHost(ctx->h_items_wc);
    if (ctx->d_items)         cudaFree(ctx->d_items);
    if (ctx->d_census)        cudaFree(ctx->d_census);
    if (ctx->d_tree && !ctx->zc_tree) cudaFree(ctx->d_tree);
    if (ctx->h_tree)          cudaFreeHost(ctx->h_tree);
    if (ctx->d_fallback && !ctx->zc_fallback) cudaFree(ctx->d_fallback);
    if (ctx->h_fallback)      cudaFreeHost(ctx->h_fallback);
    if (ctx->d_ov && !ctx->zc_ov) cudaFree(ctx->d_ov);
    if (ctx->h_ov)            cudaFreeHost(ctx->h_ov);
    if (ctx->d_sg_stats)      cudaFree(ctx->d_sg_stats);
    if (ctx->h_sg_stats)      cudaFreeHost(ctx->h_sg_stats);
    if (ctx->ev_start)        cudaEventDestroy(ctx->ev_start);
    if (ctx->ev_mid)          cudaEventDestroy(ctx->ev_mid);
    if (ctx->ev_end)          cudaEventDestroy(ctx->ev_end);
    if (ctx->stream)          cudaStreamDestroy(ctx->stream);
    free(ctx);
}
