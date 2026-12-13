// Double-buffered pinned-memory CUDA bridge implementing the 5-function C FFI
// shared with tools/solver/src/metal_gpu.rs.
// OS-agnostic (Windows MSVC + Linux GCC/Clang), zero external pthread dependency.

#include "cover_dfs.cu"

#include <atomic>
#include <condition_variable>
#include <mutex>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct LrCudaSlot {
    cudaStream_t stream;
    cudaEvent_t ev_start;
    cudaEvent_t ev_end;
    cudaEvent_t ev_done;

    uint8_t *h_items;
    uint8_t *d_items;
    size_t items_cap;

    uint8_t *h_ov;
    uint8_t *d_ov;
    size_t ov_cap;

    GpuLeaf *h_leaves;
    GpuLeaf *d_leaves;
    size_t leaves_cap;

    uint32_t *h_ctrl;
    uint32_t *d_ctrl;

    uint8_t *h_warm_w;
    uint8_t *d_warm_w;
    size_t warm_w_cap;
    size_t warm_w_bytes;

    int zc_ov;
    int zc_leaves;
    int pending;
    uint32_t pending_total_sgs;
    uint32_t pending_num_items;
    uint32_t pending_max_leaves;
    uint32_t pending_max_overflow;

    std::mutex lock;

    LrCudaSlot()
        : stream(nullptr),
          ev_start(nullptr),
          ev_end(nullptr),
          ev_done(nullptr),
          h_items(nullptr),
          d_items(nullptr),
          items_cap(0),
          h_ov(nullptr),
          d_ov(nullptr),
          ov_cap(0),
          h_leaves(nullptr),
          d_leaves(nullptr),
          leaves_cap(0),
          h_ctrl(nullptr),
          d_ctrl(nullptr),
          h_warm_w(nullptr),
          d_warm_w(nullptr),
          warm_w_cap(0),
          warm_w_bytes(0),
          zc_ov(0),
          zc_leaves(0),
          pending(0),
          pending_total_sgs(0),
          pending_num_items(0),
          pending_max_leaves(0),
          pending_max_overflow(0) {}
};

struct LrCudaCtx {
    int device_id;
    const void *simd_kernel_ptr;
    const void *fast_kernel_ptr;
    const char *kernel_name;
    const char *fast_kernel_name;
    size_t simd_scratch_bytes;
    size_t fast_scratch_bytes;
    size_t fastlog_scratch_bytes;
    uint32_t sgs_per_tg;
    uint32_t fast_sgs_per_tg;
    uint32_t fastlog_sgs_per_tg;
    int use_fast_kernel;
    int use_nw20_u8;
    uint32_t max_sgs;
    uint32_t simd_max_sgs;
    uint32_t fast_max_sgs;
    uint32_t fastlog_max_sgs;
    uint32_t max_sgs_override;
    int num_sms;
    uint32_t kernel_nw;
    size_t item_bytes;

    uint32_t *d_masks;
    uint32_t *d_coverer_bits;
    uint16_t *d_coverers_flat;
    uint32_t *d_coverers_off;
    uint16_t *d_o3_rfwd;
    uint16_t *d_o3_rinv;
    uint16_t *d_inv4096;
    uint16_t *d_inv_mod_p;
    uint16_t *d_rank1_flat;
    uint32_t *d_coverer_bits_soa;
    uint32_t *d_masks_soa;
    uint16_t *d_coverers_soa;
    uint8_t *d_legacy_slab;
    uint8_t *h_legacy_stage;
    size_t legacy_slab_bytes;
    size_t legacy_off[12];
    std::mutex legacy_mu;
    // LogCDFS (B1): Hankel log-coordinate fast kernel (prime p; nullptr => legacy fast kernel).
    const void *fastlog_kernel_ptr;
    uint32_t *d_lc_ld;
    uint16_t *d_lc_exp;
    uint16_t *d_lc_log;
    uint16_t *d_lc_l;
    uint16_t *d_lc_o3;
    uint8_t *d_lc_slab;
    int lc_l_bucket;

    int legacy_kernels_inited;
    int debug;
    int gpu_util;
    int blocking_sync;
    int stream_prio;
    double total_gpu_ms;
    LrCudaSlot slots[2];
    char dev_name[128];

    LrCudaCtx()
        : device_id(0),
          simd_kernel_ptr(nullptr),
          fast_kernel_ptr(nullptr),
          kernel_name(""),
          fast_kernel_name(""),
          simd_scratch_bytes(0),
          fast_scratch_bytes(0),
          fastlog_scratch_bytes(0),
          sgs_per_tg(2),
          fast_sgs_per_tg(2),
          fastlog_sgs_per_tg(4),
          use_fast_kernel(1),
          use_nw20_u8(0),
          max_sgs(2048),
          simd_max_sgs(1024),
          fast_max_sgs(1024),
          fastlog_max_sgs(1024),
          max_sgs_override(0),
          num_sms(1),
          kernel_nw(20),
          item_bytes(0),
          d_masks(nullptr),
          d_coverer_bits(nullptr),
          d_coverers_flat(nullptr),
          d_coverers_off(nullptr),
          d_o3_rfwd(nullptr),
          d_o3_rinv(nullptr),
          d_inv4096(nullptr),
          d_inv_mod_p(nullptr),
          d_rank1_flat(nullptr),
          d_coverer_bits_soa(nullptr),
          d_masks_soa(nullptr),
          d_coverers_soa(nullptr),
          d_legacy_slab(nullptr),
          h_legacy_stage(nullptr),
          legacy_slab_bytes(0),
          fastlog_kernel_ptr(nullptr),
          d_lc_ld(nullptr),
          d_lc_exp(nullptr),
          d_lc_log(nullptr),
          d_lc_l(nullptr),
          d_lc_o3(nullptr),
          d_lc_slab(nullptr),
          lc_l_bucket(-1),
          legacy_kernels_inited(0),
          debug(0),
          gpu_util(85),
          blocking_sync(1),
          stream_prio(0),
          total_gpu_ms(0.0) {
        dev_name[0] = '\0';
    }
};

static void write_err(char *buf, size_t len, const char *msg) {
    if (buf && len > 0) {
        snprintf(buf, len, "%s", msg ? msg : "unknown CUDA error");
    }
}

static void write_cuda_err(char *buf, size_t len, const char *where, cudaError_t err) {
    if (buf && len > 0) {
        snprintf(buf, len, "%s: %s (%d)", where, cudaGetErrorString(err), (int)err);
    }
}

static inline size_t align_up_256(size_t n) {
    return (n + 255u) & ~size_t(255u);
}

static void free_slot(LrCudaSlot *S) {
    if (S->stream) {
        cudaStreamSynchronize(S->stream);
    }
    if (S->h_items) { cudaFreeHost(S->h_items); S->h_items = nullptr; }
    if (S->d_items) { cudaFree(S->d_items); S->d_items = nullptr; }
    if (S->d_ov && !S->zc_ov) { cudaFree(S->d_ov); } S->d_ov = nullptr;
    if (S->h_ov) { cudaFreeHost(S->h_ov); S->h_ov = nullptr; } S->zc_ov = 0;
    if (S->d_leaves && !S->zc_leaves) { cudaFree(S->d_leaves); } S->d_leaves = nullptr;
    if (S->h_leaves) { cudaFreeHost(S->h_leaves); S->h_leaves = nullptr; } S->zc_leaves = 0;
    if (S->h_ctrl) { cudaFreeHost(S->h_ctrl); S->h_ctrl = nullptr; }
    if (S->d_ctrl) { cudaFree(S->d_ctrl); S->d_ctrl = nullptr; }
    if (S->h_warm_w) { cudaFreeHost(S->h_warm_w); S->h_warm_w = nullptr; }
    if (S->d_warm_w) { cudaFree(S->d_warm_w); S->d_warm_w = nullptr; }
    S->warm_w_cap = 0;
    S->warm_w_bytes = 0;
    if (S->ev_start) { cudaEventDestroy(S->ev_start); S->ev_start = nullptr; }
    if (S->ev_end) { cudaEventDestroy(S->ev_end); S->ev_end = nullptr; }
    if (S->ev_done) { cudaEventDestroy(S->ev_done); S->ev_done = nullptr; }
    if (S->stream) { cudaStreamDestroy(S->stream); S->stream = nullptr; }
    S->items_cap = 0;
    S->ov_cap = 0;
    S->leaves_cap = 0;
    S->pending = 0;
}

static std::mutex g_lc_l_mu;
static std::condition_variable g_lc_l_cv;
static const LrCudaCtx *g_lc_l_owner[9] = {
    nullptr, nullptr, nullptr, nullptr, nullptr, nullptr, nullptr, nullptr, nullptr
};

static int lc_l_bucket_for_nw(uint32_t kernel_nw) {
    switch (kernel_nw) {
        case 4u:  return 0;
        case 5u:  return 1;
        case 7u:  return 2;
        case 8u:  return 3;
        case 10u: return 4;
        case 12u: return 5;
        case 14u: return 6;
        case 16u: return 7;
        default:  return 8;
    }
}

static void release_lc_l_bucket(LrCudaCtx *ctx) {
    if (ctx && ctx->lc_l_bucket >= 0) {
        {
            std::lock_guard<std::mutex> guard(g_lc_l_mu);
            if (g_lc_l_owner[ctx->lc_l_bucket] == ctx) {
                g_lc_l_owner[ctx->lc_l_bucket] = nullptr;
            }
        }
        g_lc_l_cv.notify_all();
        ctx->lc_l_bucket = -1;
    }
}

static void free_ctx(LrCudaCtx *ctx) {
    if (!ctx) return;
    cudaSetDevice(ctx->device_id);
    for (int s = 0; s < 2; s++) {
        std::lock_guard<std::mutex> guard(ctx->slots[s].lock);
        free_slot(&ctx->slots[s]);
    }
    release_lc_l_bucket(ctx);
    if (ctx->d_legacy_slab) cudaFree(ctx->d_legacy_slab);
    if (ctx->h_legacy_stage) free(ctx->h_legacy_stage);
    if (ctx->d_lc_slab) cudaFree(ctx->d_lc_slab);
    if (ctx->debug) {
        fprintf(stderr, "GPUTOTAL gpu_ms=%.2f\n", ctx->total_gpu_ms);
    }
    delete ctx;
}

static cudaError_t configure_smem(const void *kernel_fn, size_t smem_bytes) {
    // Request maximum SMEM carveout (100 KB on sm_89/sm_120 instead of default 64 KB)
    // so multi-block occupancy (e.g. 5-7 blocks/SM for cover_dfs_fast_nw8) is not
    // artificially throttled when per-block SMEM is <= 48 KB.
    cudaError_t cerr = cudaFuncSetAttribute(
        kernel_fn,
        cudaFuncAttributePreferredSharedMemoryCarveout,
        cudaSharedmemCarveoutMaxShared
    );
    if (cerr != cudaSuccess) {
        (void)cudaGetLastError();
    }
    if (smem_bytes > 48u * 1024u) {
        return cudaFuncSetAttribute(
            kernel_fn,
            cudaFuncAttributeMaxDynamicSharedMemorySize,
            (int)smem_bytes
        );
    }
    return cudaSuccess;
}

static void launch_selected_kernel(
    const LrCudaCtx *ctx,
    const LrCudaSlot *S,
    const GpuParams &params,
    int pick_fast,
    int pick_log,
    uint32_t num_tgs,
    uint32_t threads_per_tg,
    size_t smem_bytes
) {
    dim3 grid(num_tgs);
    dim3 block(threads_per_tg);
#define LR_LAUNCH_FAST(SUFFIX) \
    lr_launch_fast_##SUFFIX( \
        grid, block, smem_bytes, S->stream, \
        params, \
        ctx->d_masks, \
        ctx->d_coverer_bits, \
        ctx->d_coverers_flat, \
        ctx->d_coverers_off, \
        S->d_items, \
        S->d_ov, \
        S->d_leaves, \
        S->d_ctrl, \
        ctx->d_o3_rfwd, \
        ctx->d_o3_rinv, \
        ctx->d_inv_mod_p, \
        ctx->d_coverer_bits_soa, \
        ctx->d_masks_soa, \
        ctx->d_coverers_soa \
    )
#define LR_LAUNCH_FASTLOG(SUFFIX) \
    lr_launch_fastlog_##SUFFIX( \
        grid, block, smem_bytes, S->stream, \
        params, \
        S->d_items, \
        S->d_ov, \
        S->d_leaves, \
        S->d_ctrl, \
        ctx->d_lc_ld, \
        ctx->d_lc_exp, \
        ctx->d_lc_log, \
        ctx->d_lc_l, \
        ctx->d_lc_o3, \
        (S->warm_w_bytes > 0u ? S->d_warm_w : nullptr) \
    )
#define LR_LAUNCH_SIMD(SUFFIX) \
    lr_launch_simd_##SUFFIX( \
        grid, block, smem_bytes, S->stream, \
        params, \
        ctx->d_masks, \
        ctx->d_coverer_bits, \
        ctx->d_coverers_flat, \
        ctx->d_coverers_off, \
        S->d_items, \
        S->d_ov, \
        S->d_leaves, \
        S->d_ctrl, \
        ctx->d_o3_rfwd, \
        ctx->d_o3_rinv, \
        ctx->d_inv4096, \
        ctx->d_inv_mod_p, \
        ctx->d_rank1_flat, \
        ctx->d_coverer_bits_soa, \
        ctx->d_masks_soa \
    )

    if (pick_fast && pick_log) {
        switch (ctx->kernel_nw) {
            case 4u:  LR_LAUNCH_FASTLOG(nw4);  break;
            case 5u:  LR_LAUNCH_FASTLOG(nw5);  break;
            case 7u:  LR_LAUNCH_FASTLOG(nw7);  break;
            case 8u:  LR_LAUNCH_FASTLOG(nw8);  break;
            case 10u: LR_LAUNCH_FASTLOG(nw10); break;
            case 12u: LR_LAUNCH_FASTLOG(nw12); break;
            case 14u: LR_LAUNCH_FASTLOG(nw14); break;
            case 16u: LR_LAUNCH_FASTLOG(nw16); break;
            default:  LR_LAUNCH_FASTLOG(nw20); break;
        }
    } else if (pick_fast) {
        switch (ctx->kernel_nw) {
            case 4u:  LR_LAUNCH_FAST(nw4);  break;
            case 5u:  LR_LAUNCH_FAST(nw5);  break;
            case 7u:  LR_LAUNCH_FAST(nw7);  break;
            case 8u:  LR_LAUNCH_FAST(nw8);  break;
            case 10u: LR_LAUNCH_FAST(nw10); break;
            case 12u: LR_LAUNCH_FAST(nw12); break;
            case 14u: LR_LAUNCH_FAST(nw14); break;
            case 16u: LR_LAUNCH_FAST(nw16); break;
            default:  LR_LAUNCH_FAST(nw20); break;
        }
    } else {
        switch (ctx->kernel_nw) {
            case 4u:  LR_LAUNCH_SIMD(nw4);  break;
            case 5u:  LR_LAUNCH_SIMD(nw5);  break;
            case 7u:  LR_LAUNCH_SIMD(nw7);  break;
            case 8u:  LR_LAUNCH_SIMD(nw8);  break;
            case 10u: LR_LAUNCH_SIMD(nw10); break;
            case 12u: LR_LAUNCH_SIMD(nw12); break;
            case 14u: LR_LAUNCH_SIMD(nw14); break;
            case 16u: LR_LAUNCH_SIMD(nw16); break;
            default:
                if (ctx->use_nw20_u8) {
                    LR_LAUNCH_SIMD(nw20_u8);
                } else {
                    LR_LAUNCH_SIMD(nw20);
                }
                break;
        }
    }
#undef LR_LAUNCH_FAST
#undef LR_LAUNCH_FASTLOG
#undef LR_LAUNCH_SIMD
}

extern "C" {

void *lr_metal_init(
    const char *msl_source,
    uint32_t kernel_nw,
    const uint32_t *masks,
    size_t masks_len,
    const uint32_t *coverer_bits,
    size_t coverer_bits_len,
    const uint16_t *coverers_flat,
    size_t coverers_flat_len,
    const uint32_t *coverers_off,
    size_t coverers_off_len,
    const uint16_t *o3_rfwd,
    size_t o3_len,
    const uint16_t *o3_rinv,
    const uint16_t *inv4096,
    size_t inv4096_len,
    const uint16_t *inv_mod_p,
    size_t inv_mod_p_len,
    const uint16_t *rank1_flat,
    size_t rank1_flat_len,
    const uint32_t *coverer_bits_soa,
    size_t coverer_bits_soa_len,
    const uint32_t *masks_soa,
    size_t masks_soa_len,
    const uint16_t *coverers_soa,
    size_t coverers_soa_len,
    char *err_buf,
    size_t err_len,
    char *dev_name_out,
    size_t dev_name_len,
    uint32_t gpu_util
) {
    (void)msl_source;

    int dev_count = 0;
    cudaError_t err = cudaGetDeviceCount(&dev_count);
    if (err != cudaSuccess || dev_count <= 0) {
        if (err != cudaSuccess) {
            write_cuda_err(err_buf, err_len, "cudaGetDeviceCount", err);
        } else {
            write_err(err_buf, err_len, "no CUDA devices found");
        }
        return nullptr;
    }

    int dev_id = 0;
    const char *dev_env = getenv("LR_CUDA_DEVICE");
    if (dev_env != nullptr && dev_env[0] != '\0') {
        int dv = atoi(dev_env);
        if (dv >= 0 && dv < dev_count) dev_id = dv;
    }
    err = cudaSetDevice(dev_id);
    if (err != cudaSuccess) {
        write_cuda_err(err_buf, err_len, "cudaSetDevice", err);
        return nullptr;
    }

    int blocking_sync = 1;
    const char *spin_env = getenv("LR_CUDA_SPIN_WAIT");
    if (spin_env != nullptr && spin_env[0] != '\0' && atoi(spin_env) != 0) {
        blocking_sync = 0;
    }
    {
        // Enable mapped zero-copy host buffers (eliminates post-kernel WDDM D2H roundtrip)
        // and blocking sync by default so hybrid CPU workers & OS stay uncontended.
        // Ignore cudaErrorSetOnActiveProcess if the primary context is already active; per-slot
        // cudaEventBlockingSync events still enforce blocking waits in all cases.
        unsigned int dev_flags = (blocking_sync ? cudaDeviceScheduleBlockingSync : cudaDeviceScheduleAuto)
            | cudaDeviceMapHost;
        cudaError_t ferr = cudaSetDeviceFlags(dev_flags);
        if (ferr != cudaSuccess) {
            (void)cudaGetLastError();
        }
    }

    int dbg_flag = (getenv("LR_GPU_DEBUG") != nullptr) ? 1 : 0;
    cudaDeviceProp prop;
    memset(&prop, 0, sizeof(prop));
    if (dbg_flag) {
        err = cudaGetDeviceProperties(&prop, dev_id);
        if (err != cudaSuccess) {
            write_cuda_err(err_buf, err_len, "cudaGetDeviceProperties", err);
            return nullptr;
        }
    } else {
        int sms = 0;
        err = cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount, dev_id);
        if (err != cudaSuccess || sms <= 0) {
            write_cuda_err(err_buf, err_len, "cudaDeviceGetAttribute(SMs)", err);
            return nullptr;
        }
        prop.multiProcessorCount = sms;
        snprintf(prop.name, sizeof(prop.name), "CUDA-GPU");
    }
    int max_optin_smem = 49152;
    cudaDeviceGetAttribute(&max_optin_smem, cudaDevAttrMaxSharedMemoryPerBlockOptin, dev_id);
    if (max_optin_smem < 49152) max_optin_smem = 49152;

    int least_prio = 0;
    int greatest_prio = 0;
    if (cudaDeviceGetStreamPriorityRange(&least_prio, &greatest_prio) != cudaSuccess) {
        least_prio = 0;
        greatest_prio = 0;
        (void)cudaGetLastError();
    }

    LrCudaCtx *ctx = new LrCudaCtx();
    ctx->device_id = dev_id;
    ctx->debug = dbg_flag;
    ctx->gpu_util = (int)(gpu_util > 100u ? 100u : gpu_util);
    ctx->blocking_sync = blocking_sync;
    int use_low_prio = (ctx->gpu_util < 100 && least_prio != greatest_prio) ? 1 : 0;
    ctx->stream_prio = use_low_prio ? least_prio : 0;

    uint32_t max_simd_wpb = 4u;
    uint32_t max_fast_wpb = 4u;
    ctx->num_sms = prop.multiProcessorCount;
    if (kernel_nw <= 4u) {
        ctx->kernel_nw = 4u;
        ctx->simd_kernel_ptr = lr_fn_simd_nw4();
        ctx->fast_kernel_ptr = lr_fn_fast_nw4();
        ctx->kernel_name = "cover_dfs_simd_nw4";
        ctx->fast_kernel_name = "cover_dfs_fast_nw4";
        ctx->simd_scratch_bytes = sizeof(SgScratch<4u, 128u, uint8_t>);
        ctx->fast_scratch_bytes = sizeof(FastSgScratch<4u, 128u>);
        ctx->fastlog_scratch_bytes = sizeof(FastLogSgScratch<4u, 128u>);
        ctx->sgs_per_tg = 4u;
        ctx->fast_sgs_per_tg = 4u;
        ctx->fastlog_sgs_per_tg = 4u;
    } else if (kernel_nw <= 5u) {
        ctx->kernel_nw = 5u;
        ctx->simd_kernel_ptr = lr_fn_simd_nw5();
        ctx->fast_kernel_ptr = lr_fn_fast_nw5();
        ctx->kernel_name = "cover_dfs_simd_nw5";
        ctx->fast_kernel_name = "cover_dfs_fast_nw5";
        ctx->simd_scratch_bytes = sizeof(SgScratch<5u, 160u, uint8_t>);
        ctx->fast_scratch_bytes = sizeof(FastSgScratch<5u, 160u>);
        ctx->fastlog_scratch_bytes = sizeof(FastLogSgScratch<5u, 160u>);
        ctx->sgs_per_tg = 4u;
        ctx->fast_sgs_per_tg = 4u;
        ctx->fastlog_sgs_per_tg = 4u;
    } else if (kernel_nw <= 7u) {
        ctx->kernel_nw = 7u;
        ctx->simd_kernel_ptr = lr_fn_simd_nw7();
        ctx->fast_kernel_ptr = lr_fn_fast_nw7();
        ctx->kernel_name = "cover_dfs_simd_nw7";
        ctx->fast_kernel_name = "cover_dfs_fast_nw7";
        ctx->simd_scratch_bytes = sizeof(SgScratch<7u, 224u, uint8_t>);
        ctx->fast_scratch_bytes = sizeof(FastSgScratch<7u, 224u>);
        ctx->fastlog_scratch_bytes = sizeof(FastLogSgScratch<7u, 224u>);
        ctx->sgs_per_tg = 4u;
        ctx->fast_sgs_per_tg = 4u;
        ctx->fastlog_sgs_per_tg = 4u;
    } else if (kernel_nw <= 8u) {
        ctx->kernel_nw = 8u;
        ctx->simd_kernel_ptr = lr_fn_simd_nw8();
        ctx->fast_kernel_ptr = lr_fn_fast_nw8();
        ctx->kernel_name = "cover_dfs_simd_nw8";
        ctx->fast_kernel_name = "cover_dfs_fast_nw8";
        ctx->simd_scratch_bytes = sizeof(SgScratch<8u, 256u, uint8_t>);
        ctx->fast_scratch_bytes = sizeof(FastSgScratch<8u, 256u>);
        ctx->fastlog_scratch_bytes = sizeof(FastLogSgScratch<8u, 256u>);
        ctx->sgs_per_tg = 4u;
        ctx->fast_sgs_per_tg = 4u;
        ctx->fastlog_sgs_per_tg = 4u;
    } else if (kernel_nw <= 10u) {
        ctx->kernel_nw = 10u;
        ctx->simd_kernel_ptr = lr_fn_simd_nw10();
        ctx->fast_kernel_ptr = lr_fn_fast_nw10();
        ctx->kernel_name = "cover_dfs_simd_nw10";
        ctx->fast_kernel_name = "cover_dfs_fast_nw10";
        ctx->simd_scratch_bytes = sizeof(SgScratch<10u, 320u, uint8_t>);
        ctx->fast_scratch_bytes = sizeof(FastSgScratch<10u, 320u>);
        ctx->fastlog_scratch_bytes = sizeof(FastLogSgScratch<10u, 320u>);
        ctx->sgs_per_tg = 4u;
        ctx->fast_sgs_per_tg = 4u;
        ctx->fastlog_sgs_per_tg = 4u;
    } else if (kernel_nw <= 12u) {
        ctx->kernel_nw = 12u;
        ctx->simd_kernel_ptr = lr_fn_simd_nw12();
        ctx->fast_kernel_ptr = lr_fn_fast_nw12();
        ctx->kernel_name = "cover_dfs_simd_nw12";
        ctx->fast_kernel_name = "cover_dfs_fast_nw12";
        ctx->simd_scratch_bytes = sizeof(SgScratch<12u, 384u, uint8_t>);
        ctx->fast_scratch_bytes = sizeof(FastSgScratch<12u, 384u>);
        ctx->fastlog_scratch_bytes = sizeof(FastLogSgScratch<12u, 384u>);
        ctx->sgs_per_tg = 2u;
        ctx->fast_sgs_per_tg = 4u;
        ctx->fastlog_sgs_per_tg = (ctx->fastlog_scratch_bytes > 4096u) ? 2u : 4u;
        max_simd_wpb = 2u;
    } else if (kernel_nw <= 14u) {
        ctx->kernel_nw = 14u;
        ctx->simd_kernel_ptr = lr_fn_simd_nw14();
        ctx->fast_kernel_ptr = lr_fn_fast_nw14();
        ctx->kernel_name = "cover_dfs_simd_nw14";
        ctx->fast_kernel_name = "cover_dfs_fast_nw14";
        ctx->simd_scratch_bytes = sizeof(SgScratch<14u, 448u, uint8_t>);
        ctx->fast_scratch_bytes = sizeof(FastSgScratch<14u, 448u>);
        ctx->fastlog_scratch_bytes = sizeof(FastLogSgScratch<14u, 448u>);
        ctx->sgs_per_tg = 2u;
        ctx->fast_sgs_per_tg = 4u;
        ctx->fastlog_sgs_per_tg = (ctx->fastlog_scratch_bytes > 4096u) ? 2u : 4u;
        max_simd_wpb = 2u;
    } else if (kernel_nw <= 16u) {
        ctx->kernel_nw = 16u;
        ctx->simd_kernel_ptr = lr_fn_simd_nw16();
        ctx->fast_kernel_ptr = lr_fn_fast_nw16();
        ctx->kernel_name = "cover_dfs_simd_nw16";
        ctx->fast_kernel_name = "cover_dfs_fast_nw16";
        ctx->simd_scratch_bytes = sizeof(SgScratch<16u, 512u, uint8_t>);
        ctx->fast_scratch_bytes = sizeof(FastSgScratch<16u, 512u>);
        ctx->fastlog_scratch_bytes = sizeof(FastLogSgScratch<16u, 512u>);
        ctx->sgs_per_tg = 2u;
        ctx->fast_sgs_per_tg = 4u;
        ctx->fastlog_sgs_per_tg = (ctx->fastlog_scratch_bytes > 4096u) ? 2u : 4u;
        max_simd_wpb = 2u;
    } else {
        ctx->kernel_nw = 20u;
        uint32_t max_cov_deg = 0u;
        if (coverers_off != nullptr && coverers_off_len >= 2u) {
            for (size_t t = 0u; t + 1u < coverers_off_len; t++) {
                uint32_t d = coverers_off[t + 1u] - coverers_off[t];
                if (d > max_cov_deg) max_cov_deg = d;
            }
        }
        uint32_t max_mask_pop = 0u;
        if (masks != nullptr && masks_len >= 20u) {
            size_t n_runners = masks_len / 20u;
            for (size_t r = 0u; r < n_runners; r++) {
                uint32_t pop = 0u;
                const uint32_t *row = masks + r * 20u;
                for (size_t w = 0u; w < 20u; w++) {
                    uint32_t x = row[w];
                    x = x - ((x >> 1) & 0x55555555u);
                    x = (x & 0x33333333u) + ((x >> 2) & 0x33333333u);
                    pop += (((x + (x >> 4)) & 0x0F0F0F0Fu) * 0x01010101u) >> 24;
                }
                if (pop > max_mask_pop) max_mask_pop = pop;
            }
        }
        if (max_cov_deg < 256u && max_mask_pop < 256u) {
            ctx->use_nw20_u8 = 1;
            ctx->simd_kernel_ptr = lr_fn_simd_nw20_u8();
            ctx->kernel_name = "cover_dfs_simd_nw20_u8";
            ctx->simd_scratch_bytes = sizeof(SgScratch<20u, 640u, uint8_t>);
            ctx->sgs_per_tg = 4u;
            max_simd_wpb = 4u;
        } else {
            ctx->use_nw20_u8 = 0;
            ctx->simd_kernel_ptr = lr_fn_simd_nw20();
            ctx->kernel_name = "cover_dfs_simd_nw20";
            ctx->simd_scratch_bytes = sizeof(SgScratch<20u, 640u, uint16_t>);
            ctx->sgs_per_tg = 2u;
            max_simd_wpb = 2u;
        }
        ctx->fast_kernel_ptr = lr_fn_fast_nw20();
        ctx->fast_kernel_name = "cover_dfs_fast_nw20";
        ctx->fast_scratch_bytes = sizeof(FastSgScratch<20u, 640u>);
        ctx->fastlog_scratch_bytes = sizeof(FastLogSgScratch<20u, 640u>);
        ctx->fast_sgs_per_tg = 4u;
        ctx->fastlog_sgs_per_tg = 4u;
        max_fast_wpb = 4u;
    }

    const char *wpb_env = getenv("LR_GPU_WARPS_PER_BLOCK");
    if (wpb_env != nullptr && wpb_env[0] != '\0') {
        int wpb = atoi(wpb_env);
        if (wpb < 1) wpb = 1;
        if (wpb > 16) wpb = 16;
        uint32_t max_simd = (uint32_t)((size_t)max_optin_smem / ctx->simd_scratch_bytes);
        uint32_t max_fast = (uint32_t)((size_t)max_optin_smem / ctx->fast_scratch_bytes);
        uint32_t max_fastlog = (uint32_t)((size_t)max_optin_smem / ctx->fastlog_scratch_bytes);
        if (max_simd > max_simd_wpb) max_simd = max_simd_wpb;
        if (max_fast > max_fast_wpb) max_fast = max_fast_wpb;
        if (max_fastlog > 16u) max_fastlog = 16u;
        if (max_simd < 1u) max_simd = 1u;
        if (max_fast < 1u) max_fast = 1u;
        if (max_fastlog < 1u) max_fastlog = 1u;
        ctx->sgs_per_tg = ((uint32_t)wpb < max_simd) ? (uint32_t)wpb : max_simd;
        ctx->fast_sgs_per_tg = ((uint32_t)wpb < max_fast) ? (uint32_t)wpb : max_fast;
        ctx->fastlog_sgs_per_tg = ((uint32_t)wpb < max_fastlog) ? (uint32_t)wpb : max_fastlog;
    }

    while (ctx->sgs_per_tg > 1u && ctx->sgs_per_tg * ctx->simd_scratch_bytes > (size_t)max_optin_smem) {
        ctx->sgs_per_tg -= 1u;
    }
    while (ctx->fast_sgs_per_tg > 1u && ctx->fast_sgs_per_tg * ctx->fast_scratch_bytes > (size_t)max_optin_smem) {
        ctx->fast_sgs_per_tg -= 1u;
    }
    while (ctx->fastlog_sgs_per_tg > 1u && ctx->fastlog_sgs_per_tg * ctx->fastlog_scratch_bytes > (size_t)max_optin_smem) {
        ctx->fastlog_sgs_per_tg -= 1u;
    }

    const char *fk_env = getenv("LR_GPU_FAST_KERNEL");
    ctx->use_fast_kernel = (fk_env != nullptr) ? (atoi(fk_env) != 0 ? 1 : 0) : 1;

    // Exact resident persistent grid via cudaOccupancyMaxActiveBlocksPerMultiprocessor:
    // avoids 2.4x-3.0x oversubscription so tail-spill (`(done_w << 2) >= tot_warps`) triggers at
    // 25% idle resident warps instead of 60%-75%, with zero wave-2/3 empty block launches.
    // On LogCDFS-only init (masks_len == 0), skip configuring unused legacy simd/fast kernels.
    int simd_blks_sm = 2, fast_blks_sm = 4;
    if (masks_len > 0u) {
        err = configure_smem(ctx->simd_kernel_ptr, ctx->sgs_per_tg * ctx->simd_scratch_bytes);
        if (err != cudaSuccess) {
            write_cuda_err(err_buf, err_len, "configure_smem(simd)", err);
            free_ctx(ctx);
            return nullptr;
        }
        err = configure_smem(ctx->fast_kernel_ptr, ctx->fast_sgs_per_tg * ctx->fast_scratch_bytes);
        if (err != cudaSuccess) {
            write_cuda_err(err_buf, err_len, "configure_smem(fast)", err);
            free_ctx(ctx);
            return nullptr;
        }
        cudaError_t oerr_simd = cudaOccupancyMaxActiveBlocksPerMultiprocessor(
            &simd_blks_sm, ctx->simd_kernel_ptr, (int)(ctx->sgs_per_tg * 32u),
            ctx->sgs_per_tg * ctx->simd_scratch_bytes
        );
        if (oerr_simd != cudaSuccess || simd_blks_sm <= 0) {
            (void)cudaGetLastError();
            simd_blks_sm = 2;
        }
        cudaError_t oerr_fast = cudaOccupancyMaxActiveBlocksPerMultiprocessor(
            &fast_blks_sm, ctx->fast_kernel_ptr, (int)(ctx->fast_sgs_per_tg * 32u),
            ctx->fast_sgs_per_tg * ctx->fast_scratch_bytes
        );
        if (oerr_fast != cudaSuccess || fast_blks_sm <= 0) {
            (void)cudaGetLastError();
            fast_blks_sm = 4;
        }
        ctx->legacy_kernels_inited = 1;
    }
    ctx->simd_max_sgs = (uint32_t)(prop.multiProcessorCount * simd_blks_sm * (int)ctx->sgs_per_tg);
    ctx->fast_max_sgs = (uint32_t)(prop.multiProcessorCount * fast_blks_sm * (int)ctx->fast_sgs_per_tg);
    if (ctx->simd_max_sgs < ctx->sgs_per_tg) ctx->simd_max_sgs = ctx->sgs_per_tg;
    if (ctx->fast_max_sgs < ctx->fast_sgs_per_tg) ctx->fast_max_sgs = ctx->fast_sgs_per_tg;
    ctx->fastlog_max_sgs = ctx->fast_max_sgs;
    ctx->max_sgs = ctx->fast_max_sgs;

    const char *ms_env = getenv("LR_GPU_MAX_SGS");
    if (ms_env != nullptr && ms_env[0] != '\0') {
        int mv = atoi(ms_env);
        if (mv < 128) mv = 128;
        if (mv > 32768) mv = 32768;
        ctx->max_sgs_override = (uint32_t)mv;
        ctx->simd_max_sgs = (uint32_t)mv;
        ctx->fast_max_sgs = (uint32_t)mv;
        ctx->fastlog_max_sgs = (uint32_t)mv;
        ctx->max_sgs = (uint32_t)mv;
    }
    ctx->item_bytes = (size_t)(8u * ctx->kernel_nw + 64u);

    if (ctx->debug && ctx->legacy_kernels_inited) {
        cudaFuncAttributes simd_attr, fast_attr;
        cudaFuncGetAttributes(&simd_attr, ctx->simd_kernel_ptr);
        cudaFuncGetAttributes(&fast_attr, ctx->fast_kernel_ptr);
        fprintf(
            stderr,
            "GPUDBG device=%s SMs=%d optinSMEM=%d kernel=%s regs=%d localB=%zu scratchB=%zu warpsPerBlk=%u activeWarpsPerSM=%d maxSgs=%u\n",
            prop.name, prop.multiProcessorCount, max_optin_smem,
            ctx->kernel_name, simd_attr.numRegs, simd_attr.localSizeBytes,
            ctx->simd_scratch_bytes, ctx->sgs_per_tg, simd_blks_sm * (int)ctx->sgs_per_tg,
            ctx->simd_max_sgs
        );
        fprintf(
            stderr,
            "GPUDBG kernel=%s regs=%d localB=%zu scratchB=%zu warpsPerBlk=%u activeWarpsPerSM=%d enabled=%d maxSgs=%u gpuUtil=%d streamPrio=%d blockingSync=%d\n",
            ctx->fast_kernel_name, fast_attr.numRegs, fast_attr.localSizeBytes,
            ctx->fast_scratch_bytes, ctx->fast_sgs_per_tg, fast_blks_sm * (int)ctx->fast_sgs_per_tg,
            ctx->use_fast_kernel, ctx->fast_max_sgs,
            ctx->gpu_util, ctx->stream_prio, ctx->blocking_sync
        );
    }

    // Coalesce all 12 legacy tables into a single WDDM cudaMalloc + single cudaMemcpy.
    // Skipped on LogCDFS-only init (masks_len == 0).
    if (masks_len > 0u) {
        size_t sz[12] = {
            (masks_len > 0 ? masks_len : 1) * sizeof(uint32_t),
            (coverer_bits_len > 0 ? coverer_bits_len : 1) * sizeof(uint32_t),
            (coverers_flat_len > 0 ? coverers_flat_len : 1) * sizeof(uint16_t),
            (coverers_off_len > 0 ? coverers_off_len : 1) * sizeof(uint32_t),
            (o3_len > 0 ? o3_len : 1) * sizeof(uint16_t),
            (o3_len > 0 ? o3_len : 1) * sizeof(uint16_t),
            (inv4096_len > 0 ? inv4096_len : 1) * sizeof(uint16_t),
            (inv_mod_p_len > 0 ? inv_mod_p_len : 1) * sizeof(uint16_t),
            (rank1_flat_len > 0 ? rank1_flat_len : 1) * sizeof(uint16_t),
            (coverer_bits_soa_len > 0 ? coverer_bits_soa_len : 1) * sizeof(uint32_t),
            (masks_soa_len > 0 ? masks_soa_len : 1) * sizeof(uint32_t),
            (coverers_soa_len > 0 ? coverers_soa_len : 1) * sizeof(uint16_t),
        };
        const void *srcs[12] = {
            masks_len > 0 ? (const void *)masks : nullptr,
            coverer_bits_len > 0 ? (const void *)coverer_bits : nullptr,
            coverers_flat_len > 0 ? (const void *)coverers_flat : nullptr,
            coverers_off_len > 0 ? (const void *)coverers_off : nullptr,
            o3_len > 0 ? (const void *)o3_rfwd : nullptr,
            o3_len > 0 ? (const void *)o3_rinv : nullptr,
            inv4096_len > 0 ? (const void *)inv4096 : nullptr,
            inv_mod_p_len > 0 ? (const void *)inv_mod_p : nullptr,
            rank1_flat_len > 0 ? (const void *)rank1_flat : nullptr,
            coverer_bits_soa_len > 0 ? (const void *)coverer_bits_soa : nullptr,
            masks_soa_len > 0 ? (const void *)masks_soa : nullptr,
            coverers_soa_len > 0 ? (const void *)coverers_soa : nullptr,
        };
        size_t off[12];
        size_t total_b = 0;
        for (int i = 0; i < 12; i++) {
            off[i] = total_b;
            total_b += align_up_256(sz[i]);
        }
        uint8_t *h_stage = (uint8_t *)calloc(1, total_b);
        if (!h_stage) {
            write_err(err_buf, err_len, "host alloc legacy slab");
            free_ctx(ctx);
            return nullptr;
        }
        for (int i = 0; i < 12; i++) {
            if (srcs[i] != nullptr) {
                memcpy(h_stage + off[i], srcs[i], sz[i]);
            }
        }
        // Defer legacy slab upload until a non-LogCDFS kernel actually launches so
        // production LogCDFS runs pay zero WDDM cudaMalloc/cudaMemcpy overhead for unused tables.
        ctx->h_legacy_stage = h_stage;
        ctx->legacy_slab_bytes = total_b;
        memcpy(ctx->legacy_off, off, sizeof(off));
    }

    unsigned int done_ev_flags =
        (ctx->blocking_sync ? cudaEventBlockingSync : cudaEventDefault) | cudaEventDisableTiming;
    for (int s = 0; s < 2; s++) {
        LrCudaSlot *S = &ctx->slots[s];
        cudaError_t s_err = (ctx->gpu_util < 100 && least_prio != greatest_prio)
            ? cudaStreamCreateWithPriority(&S->stream, cudaStreamNonBlocking, ctx->stream_prio)
            : cudaStreamCreateWithFlags(&S->stream, cudaStreamNonBlocking);
        if ((err = s_err) != cudaSuccess
            || (err = cudaEventCreate(&S->ev_start)) != cudaSuccess
            || (err = cudaEventCreate(&S->ev_end)) != cudaSuccess
            || (err = cudaEventCreateWithFlags(&S->ev_done, done_ev_flags)) != cudaSuccess
            || (err = cudaHostAlloc((void **)&S->h_ctrl, 8 * sizeof(uint32_t), cudaHostAllocDefault)) != cudaSuccess
            || (err = cudaMalloc((void **)&S->d_ctrl, 8 * sizeof(uint32_t))) != cudaSuccess) {
            write_cuda_err(err_buf, err_len, "init slot streams/ctrl", err);
            free_ctx(ctx);
            return nullptr;
        }
    }

    snprintf(ctx->dev_name, sizeof(ctx->dev_name), "%s", prop.name);
    if (dev_name_out && dev_name_len > 0) {
        snprintf(dev_name_out, dev_name_len, "%s", ctx->dev_name);
    }
    return (void *)ctx;
}

int lr_metal_slot_prepare(
    void *ctx_ptr,
    uint32_t slot,
    uint32_t num_items,
    uint32_t max_leaves,
    uint32_t max_overflow,
    uint8_t **items_ptr_out,
    char *err_buf,
    size_t err_len
) {
    if (!ctx_ptr || slot >= 2u) {
        write_err(err_buf, err_len, "invalid ctx or slot");
        return -1;
    }
    LrCudaCtx *ctx = (LrCudaCtx *)ctx_ptr;
    cudaSetDevice(ctx->device_id);
    LrCudaSlot *S = &ctx->slots[slot];
    std::lock_guard<std::mutex> guard(S->lock);

    if (S->pending) {
        cudaError_t serr = S->ev_done ? cudaEventSynchronize(S->ev_done) : cudaStreamSynchronize(S->stream);
        S->pending = 0;
        if (serr != cudaSuccess) {
            write_cuda_err(err_buf, err_len, "cudaEventSynchronize(prepare)", serr);
            return -1;
        }
    }

    cudaError_t err = cudaSuccess;
    size_t item_bytes = ctx->item_bytes;

    size_t req_items = num_items > 0 ? (size_t)num_items : 1;
    if (req_items > S->items_cap) {
        size_t new_cap = req_items <= 32768 ? 32768 : req_items;
        if (S->h_items) { cudaFreeHost(S->h_items); S->h_items = nullptr; }
        if (S->d_items) { cudaFree(S->d_items); S->d_items = nullptr; }
        S->items_cap = 0;
        // h_items is strictly write-only from CPU (sequential copy_nonoverlapping in metal_gpu.rs),
        // so WriteCombined avoids cache snooping on PCIe H2D DMA.
        if ((err = cudaHostAlloc((void **)&S->h_items, new_cap * item_bytes, cudaHostAllocWriteCombined)) != cudaSuccess
            || (err = cudaMalloc((void **)&S->d_items, new_cap * item_bytes)) != cudaSuccess) {
            write_cuda_err(err_buf, err_len, "alloc items buffers", err);
            return -1;
        }
        S->items_cap = new_cap;
    }

    size_t req_ov = max_overflow > 0 ? (size_t)max_overflow : 1;
    if (req_ov > S->ov_cap) {
        // Pre-size >= 32768 (matches max_ov <= 24576 for 32K batches) so slots never
        // trigger mid-run WDDM cudaFreeHost/cudaHostAlloc sync stalls while halving pinned RAM.
        size_t new_cap = req_ov < 32768 ? 32768 : req_ov;
        if (S->d_ov && !S->zc_ov) { cudaFree(S->d_ov); } S->d_ov = nullptr;
        if (S->h_ov) { cudaFreeHost(S->h_ov); S->h_ov = nullptr; }
        S->zc_ov = 0;
        S->ov_cap = 0;
        if ((err = cudaHostAlloc((void **)&S->h_ov, new_cap * item_bytes, cudaHostAllocMapped)) == cudaSuccess
            && (err = cudaHostGetDevicePointer((void **)&S->d_ov, S->h_ov, 0)) == cudaSuccess) {
            S->zc_ov = 1;
        } else {
            (void)cudaGetLastError();
            if (S->h_ov) { cudaFreeHost(S->h_ov); S->h_ov = nullptr; }
            S->d_ov = nullptr;
            if ((err = cudaHostAlloc((void **)&S->h_ov, new_cap * item_bytes, cudaHostAllocDefault)) != cudaSuccess
                || (err = cudaMalloc((void **)&S->d_ov, new_cap * item_bytes)) != cudaSuccess) {
                write_cuda_err(err_buf, err_len, "alloc overflow buffers", err);
                return -1;
            }
        }
        S->ov_cap = new_cap;
    }

    size_t req_leaves = max_leaves > 0 ? (size_t)max_leaves : 1;
    if (req_leaves > S->leaves_cap) {
        if (S->d_leaves && !S->zc_leaves) { cudaFree(S->d_leaves); } S->d_leaves = nullptr;
        if (S->h_leaves) { cudaFreeHost(S->h_leaves); S->h_leaves = nullptr; }
        S->zc_leaves = 0;
        S->leaves_cap = 0;
        if ((err = cudaHostAlloc((void **)&S->h_leaves, req_leaves * sizeof(GpuLeaf), cudaHostAllocMapped)) == cudaSuccess
            && (err = cudaHostGetDevicePointer((void **)&S->d_leaves, S->h_leaves, 0)) == cudaSuccess) {
            S->zc_leaves = 1;
        } else {
            (void)cudaGetLastError();
            if (S->h_leaves) { cudaFreeHost(S->h_leaves); S->h_leaves = nullptr; }
            S->d_leaves = nullptr;
            if ((err = cudaHostAlloc((void **)&S->h_leaves, req_leaves * sizeof(GpuLeaf), cudaHostAllocDefault)) != cudaSuccess
                || (err = cudaMalloc((void **)&S->d_leaves, req_leaves * sizeof(GpuLeaf))) != cudaSuccess) {
                write_cuda_err(err_buf, err_len, "alloc leaves buffers", err);
                return -1;
            }
        }
        S->leaves_cap = req_leaves;
    }

    *items_ptr_out = S->h_items;
    return 0;
}

int lr_metal_slot_commit(
    void *ctx_ptr,
    uint32_t slot,
    const GpuParams *params_in,
    char *err_buf,
    size_t err_len
) {
    if (!ctx_ptr || slot >= 2u || !params_in) {
        write_err(err_buf, err_len, "invalid ctx, slot, or params");
        return -1;
    }
    LrCudaCtx *ctx = (LrCudaCtx *)ctx_ptr;
    cudaSetDevice(ctx->device_id);
    LrCudaSlot *S = &ctx->slots[slot];
    std::lock_guard<std::mutex> guard(S->lock);

    uint32_t num_items = params_in->num_items;
    if (num_items == 0u) {
        S->pending = 0;
        S->pending_total_sgs = 0;
        S->pending_num_items = 0;
        return 0;
    }

    const uint32_t fast_forbid = 2u | 8u | 32u | 256u | 512u | 2048u | 262144u;
    const uint32_t fast_req = 1u | 4u | 64u | 1024u | 16384u | 32768u | 65536u | 131072u;
    int pick_fast = ctx->use_fast_kernel
        && ctx->fast_kernel_ptr != nullptr
        && params_in->use_wgain == 4u
        && params_in->use_hw == 0u
        && params_in->unit_prop != 0u
        && params_in->use_branch4 != 0u
        && ((params_in->gpu_flags & fast_forbid) == 0u)
        && ((params_in->gpu_flags & fast_req) == fast_req);

    // LogCDFS: O4/O5 (bits 128 / 8388608) keep the legacy fast kernel.
    int pick_log = pick_fast && ctx->fastlog_kernel_ptr != nullptr
        && ((params_in->gpu_flags & (128u | 8388608u)) == 0u);

    if (!pick_log && !ctx->legacy_kernels_inited) {
        write_err(err_buf, err_len, "legacy CUDA kernel requested on LogCDFS-only context");
        return -1;
    }
    if (!pick_log && !ctx->d_legacy_slab) {
        std::lock_guard<std::mutex> lguard(ctx->legacy_mu);
        if (!ctx->d_legacy_slab && ctx->h_legacy_stage && ctx->legacy_slab_bytes > 0) {
            cudaError_t lerr = cudaMalloc((void **)&ctx->d_legacy_slab, ctx->legacy_slab_bytes);
            if (lerr == cudaSuccess) {
                lerr = cudaMemcpy(ctx->d_legacy_slab, ctx->h_legacy_stage, ctx->legacy_slab_bytes, cudaMemcpyHostToDevice);
            }
            if (lerr != cudaSuccess) {
                if (ctx->d_legacy_slab) { cudaFree(ctx->d_legacy_slab); ctx->d_legacy_slab = nullptr; }
                write_cuda_err(err_buf, err_len, "lazy upload legacy tables", lerr);
                return -1;
            }
            free(ctx->h_legacy_stage);
            ctx->h_legacy_stage = nullptr;
            const size_t *off = ctx->legacy_off;
            ctx->d_masks = reinterpret_cast<uint32_t *>(ctx->d_legacy_slab + off[0]);
            ctx->d_coverer_bits = reinterpret_cast<uint32_t *>(ctx->d_legacy_slab + off[1]);
            ctx->d_coverers_flat = reinterpret_cast<uint16_t *>(ctx->d_legacy_slab + off[2]);
            ctx->d_coverers_off = reinterpret_cast<uint32_t *>(ctx->d_legacy_slab + off[3]);
            ctx->d_o3_rfwd = reinterpret_cast<uint16_t *>(ctx->d_legacy_slab + off[4]);
            ctx->d_o3_rinv = reinterpret_cast<uint16_t *>(ctx->d_legacy_slab + off[5]);
            ctx->d_inv4096 = reinterpret_cast<uint16_t *>(ctx->d_legacy_slab + off[6]);
            ctx->d_inv_mod_p = reinterpret_cast<uint16_t *>(ctx->d_legacy_slab + off[7]);
            ctx->d_rank1_flat = reinterpret_cast<uint16_t *>(ctx->d_legacy_slab + off[8]);
            ctx->d_coverer_bits_soa = reinterpret_cast<uint32_t *>(ctx->d_legacy_slab + off[9]);
            ctx->d_masks_soa = reinterpret_cast<uint32_t *>(ctx->d_legacy_slab + off[10]);
            ctx->d_coverers_soa = reinterpret_cast<uint16_t *>(ctx->d_legacy_slab + off[11]);
        }
    }

    uint32_t sgs_per_tg = pick_log
        ? ctx->fastlog_sgs_per_tg
        : (pick_fast ? ctx->fast_sgs_per_tg : ctx->sgs_per_tg);
    size_t smem_bytes = (size_t)sgs_per_tg * (pick_log
        ? ctx->fastlog_scratch_bytes
        : (pick_fast ? ctx->fast_scratch_bytes : ctx->simd_scratch_bytes));
    uint32_t threads_per_tg = sgs_per_tg * 32u;
    uint32_t max_sgs = pick_log
        ? ctx->fastlog_max_sgs
        : (pick_fast ? ctx->fast_max_sgs : ctx->simd_max_sgs);
    uint32_t needed_sgs = num_items < max_sgs ? num_items : max_sgs;
    uint32_t num_tgs = (needed_sgs + sgs_per_tg - 1u) / sgs_per_tg;
    if (num_tgs == 0u) num_tgs = 1u;
    uint32_t total_sgs = num_tgs * sgs_per_tg;

    cudaError_t err = cudaSuccess;
    if ((err = cudaMemcpyAsync(S->d_items, S->h_items, (size_t)num_items * ctx->item_bytes, cudaMemcpyHostToDevice, S->stream)) != cudaSuccess
        || (pick_log && S->warm_w_bytes > 0u && (err = cudaMemcpyAsync(S->d_warm_w, S->h_warm_w, S->warm_w_bytes, cudaMemcpyHostToDevice, S->stream)) != cudaSuccess)
        || (err = cudaMemsetAsync(S->d_ctrl, 0, 8 * sizeof(uint32_t), S->stream)) != cudaSuccess) {
        (void)cudaStreamSynchronize(S->stream);
        S->pending = 0;
        write_cuda_err(err_buf, err_len, "H2D / memset async", err);
        return -1;
    }

    if (ctx->debug) {
        cudaEventRecord(S->ev_start, S->stream);
    }

    launch_selected_kernel(ctx, S, *params_in, pick_fast, pick_log, num_tgs, threads_per_tg, smem_bytes);

    err = cudaGetLastError();
    if (err != cudaSuccess) {
        (void)cudaStreamSynchronize(S->stream);
        S->pending = 0;
        write_cuda_err(err_buf, err_len, "kernel launch", err);
        return -1;
    }

    if (ctx->debug) {
        cudaEventRecord(S->ev_end, S->stream);
    }

    if ((err = cudaMemcpyAsync(S->h_ctrl, S->d_ctrl, 8 * sizeof(uint32_t), cudaMemcpyDeviceToHost, S->stream)) != cudaSuccess
        || (err = cudaEventRecord(S->ev_done, S->stream)) != cudaSuccess) {
        (void)cudaStreamSynchronize(S->stream);
        S->pending = 0;
        write_cuda_err(err_buf, err_len, "D2H ctrl async", err);
        return -1;
    }
    // Flush WDDM command queue packet immediately after async D2H + event record.
    (void)cudaStreamQuery(S->stream);

    S->pending = 1;
    S->pending_total_sgs = total_sgs;
    S->pending_num_items = num_items;
    S->pending_max_leaves = params_in->max_leaves;
    S->pending_max_overflow = params_in->max_overflow;
    return 0;
}

int lr_metal_slot_wait(
    void *ctx_ptr,
    uint32_t slot,
    const GpuLeaf **leaves_ptr_out,
    uint32_t *raw_leaves_out,
    const uint8_t **ov_ptr_out,
    uint32_t *raw_ov_out,
    uint64_t *nodes_out,
    uint64_t *prunes_out,
    char *err_buf,
    size_t err_len
) {
    if (!ctx_ptr || slot >= 2u) {
        write_err(err_buf, err_len, "invalid ctx or slot");
        return -1;
    }
    LrCudaCtx *ctx = (LrCudaCtx *)ctx_ptr;
    cudaSetDevice(ctx->device_id);
    LrCudaSlot *S = &ctx->slots[slot];
    std::lock_guard<std::mutex> guard(S->lock);

    if (!S->pending) {
        *leaves_ptr_out = nullptr;
        *raw_leaves_out = 0;
        *ov_ptr_out = nullptr;
        *raw_ov_out = 0;
        *nodes_out = 0;
        *prunes_out = 0;
        return 0;
    }

    cudaError_t err = S->ev_done ? cudaEventSynchronize(S->ev_done) : cudaStreamSynchronize(S->stream);
    S->pending = 0;
    if (err != cudaSuccess) {
        write_cuda_err(err_buf, err_len, "cudaEventSynchronize(wait)", err);
        return -1;
    }

    float gpu_ms_f = 0.0f;
    if (ctx->debug) {
        if (cudaEventElapsedTime(&gpu_ms_f, S->ev_start, S->ev_end) == cudaSuccess) {
            ctx->total_gpu_ms += (double)gpu_ms_f;
        }
    }

    uint32_t raw_leaves = S->h_ctrl[1];
    uint32_t raw_ov = S->h_ctrl[2];
    int truncated = (raw_leaves > S->pending_max_leaves) || (raw_ov > S->pending_max_overflow);

    if (!truncated) {
        int need_sync2 = 0;
        if (raw_leaves > 0u && !S->zc_leaves) {
            err = cudaMemcpyAsync(
                S->h_leaves,
                S->d_leaves,
                (size_t)raw_leaves * sizeof(GpuLeaf),
                cudaMemcpyDeviceToHost,
                S->stream
            );
            if (err != cudaSuccess) {
                write_cuda_err(err_buf, err_len, "D2H leaves async", err);
                return -1;
            }
            need_sync2 = 1;
        }
        if (raw_ov > 0u && !S->zc_ov) {
            err = cudaMemcpyAsync(
                S->h_ov,
                S->d_ov,
                (size_t)raw_ov * ctx->item_bytes,
                cudaMemcpyDeviceToHost,
                S->stream
            );
            if (err != cudaSuccess) {
                (void)cudaStreamSynchronize(S->stream);
                write_cuda_err(err_buf, err_len, "D2H overflow async", err);
                return -1;
            }
            need_sync2 = 1;
        }
        if (need_sync2) {
            if (S->ev_done) {
                err = cudaEventRecord(S->ev_done, S->stream);
                if (err == cudaSuccess) {
                    err = cudaEventSynchronize(S->ev_done);
                }
            } else {
                err = cudaStreamSynchronize(S->stream);
            }
            if (err != cudaSuccess) {
                write_cuda_err(err_buf, err_len, "cudaEventSynchronize(D2H)", err);
                return -1;
            }
        }
    }

    uint64_t sum_nodes = 0;
    uint64_t sum_prunes = 0;
    memcpy(&sum_nodes, &S->h_ctrl[4], sizeof(uint64_t));
    memcpy(&sum_prunes, &S->h_ctrl[6], sizeof(uint64_t));

    *raw_leaves_out = raw_leaves;
    *raw_ov_out = raw_ov;
    *leaves_ptr_out = S->h_leaves;
    *ov_ptr_out = S->h_ov;
    *nodes_out = sum_nodes;
    *prunes_out = sum_prunes;

    if (ctx->debug) {
        fprintf(
            stderr,
            "GPUBATCH slot=%u items=%u sgs=%u nodes=%llu prunes=%llu leaves=%u ov=%u gpu_ms=%.2f\n",
            slot,
            S->pending_num_items,
            S->pending_total_sgs,
            (unsigned long long)sum_nodes,
            (unsigned long long)sum_prunes,
            raw_leaves,
            raw_ov,
            (double)gpu_ms_f
        );
    }
    return 0;
}

void lr_metal_destroy(void *ctx_ptr) {
    if (ctx_ptr) {
        free_ctx((LrCudaCtx *)ctx_ptr);
    }
}

int lr_metal_slot_set_warm_w(
    void *ctx_ptr,
    uint32_t slot,
    const uint8_t *data,
    size_t len
) {
    if (!ctx_ptr || slot >= 2u) return -1;
    LrCudaCtx *ctx = (LrCudaCtx *)ctx_ptr;
    cudaSetDevice(ctx->device_id);
    LrCudaSlot *S = &ctx->slots[slot];
    std::lock_guard<std::mutex> guard(S->lock);
    if (S->pending) {
        (void)(S->ev_done ? cudaEventSynchronize(S->ev_done) : cudaStreamSynchronize(S->stream));
        S->pending = 0;
    }
    if (!data || len == 0u) {
        S->warm_w_bytes = 0;
        return 0;
    }
    if (len > S->warm_w_cap) {
        // Pre-size >= 4 MiB (8,192 warm weight tables) so double-buffered slots avoid
        // mid-run WDDM cudaFree/cudaMalloc implicit GPU synchronization stalls.
        size_t new_cap = len < (4u * 1024u * 1024u) ? (4u * 1024u * 1024u) : (len * 2u);
        if (S->h_warm_w) { cudaFreeHost(S->h_warm_w); S->h_warm_w = nullptr; }
        if (S->d_warm_w) { cudaFree(S->d_warm_w); S->d_warm_w = nullptr; }
        S->warm_w_cap = 0;
        S->warm_w_bytes = 0;
        cudaError_t err = cudaHostAlloc((void **)&S->h_warm_w, new_cap, cudaHostAllocWriteCombined);
        if (err == cudaSuccess) {
            err = cudaMalloc((void **)&S->d_warm_w, new_cap);
        }
        if (err != cudaSuccess) {
            if (S->h_warm_w) { cudaFreeHost(S->h_warm_w); S->h_warm_w = nullptr; }
            if (S->d_warm_w) { cudaFree(S->d_warm_w); S->d_warm_w = nullptr; }
            return -1;
        }
        S->warm_w_cap = new_cap;
    }
    memcpy(S->h_warm_w, data, len);
    S->warm_w_bytes = len;
    return 0;
}

// LogCDFS (B1): upload the discrete-log Hankel tables (sliding-window table `ld`) and arm
// `cover_dfs_fastlog_nw*`. Returns 0 when armed; non-zero leaves the legacy fast kernel.
int lr_metal_set_logc(
    void *ctx_ptr,
    const uint32_t *ld,
    size_t ld_len,
    const uint16_t *exp_tab,
    size_t exp_len,
    const uint16_t *log_tab,
    size_t log_len,
    const uint16_t *l_tab,
    size_t l_len,
    const uint16_t *o3_log,
    size_t o3_log_len,
    char *err_buf,
    size_t err_len
) {
    if (!ctx_ptr || !ld || ld_len == 0 || !exp_tab || exp_len == 0 || !log_tab || log_len == 0 || !l_tab || l_len == 0) {
        write_err(err_buf, err_len, "invalid LogCDFS tables");
        return -1;
    }
    LrCudaCtx *ctx = (LrCudaCtx *)ctx_ptr;
    const char *wt_env = getenv("LR_GPU_LC_WINTAB");
    if (wt_env != nullptr && atoi(wt_env) == 0) {
        write_err(err_buf, err_len, "CUDA LogCDFS requires the sliding-window table (LR_GPU_LC_WINTAB=1)");
        return -1;
    }
#if LR_CUDA_FASTLOG_G16
    if (l_len > 255u) {
        write_err(err_buf, err_len, "CUDA LogCDFS uint16_t gain requires |L| <= 255");
        return -1;
    }
#endif
#if LR_CUDA_CONST_LC_L
    if (l_len > LR_CUDA_CONST_LC_L_CAP) {
        write_err(err_buf, err_len, "CUDA LogCDFS __constant__ c_lc_L requires |L| <= 640");
        return -1;
    }
#endif
    cudaSetDevice(ctx->device_id);
    const void *fn = nullptr;
    switch (ctx->kernel_nw) {
        case 4u:  fn = lr_fn_fastlog_nw4();  break;
        case 5u:  fn = lr_fn_fastlog_nw5();  break;
        case 7u:  fn = lr_fn_fastlog_nw7();  break;
        case 8u:  fn = lr_fn_fastlog_nw8();  break;
        case 10u: fn = lr_fn_fastlog_nw10(); break;
        case 12u: fn = lr_fn_fastlog_nw12(); break;
        case 14u: fn = lr_fn_fastlog_nw14(); break;
        case 16u: fn = lr_fn_fastlog_nw16(); break;
        default:  fn = lr_fn_fastlog_nw20(); break;
    }
    // Match compiled __launch_bounds__ block geometry (e.g. 14w/blk on sm_120 nw14, 4w/blk on sm_86)
    // while honoring any explicit LR_GPU_WARPS_PER_BLOCK override and opt-in SMEM limits.
    {
        cudaFuncAttributes fl_init_attr;
        if (cudaFuncGetAttributes(&fl_init_attr, fn) == cudaSuccess && fl_init_attr.maxThreadsPerBlock >= 32) {
            uint32_t compiled_wpb = (uint32_t)(fl_init_attr.maxThreadsPerBlock / 32);
            if (compiled_wpb > 16u) compiled_wpb = 16u;
            const char *wpb_env_fl = getenv("LR_GPU_WARPS_PER_BLOCK");
            if (wpb_env_fl == nullptr || wpb_env_fl[0] == '\0') {
                ctx->fastlog_sgs_per_tg = compiled_wpb;
            } else if (ctx->fastlog_sgs_per_tg > compiled_wpb) {
                ctx->fastlog_sgs_per_tg = compiled_wpb;
            }
            int max_optin_smem_fl = 49152;
            cudaDeviceGetAttribute(&max_optin_smem_fl, cudaDevAttrMaxSharedMemoryPerBlockOptin, ctx->device_id);
            if (max_optin_smem_fl < 49152) max_optin_smem_fl = 49152;
            while (ctx->fastlog_sgs_per_tg > 1u && ctx->fastlog_sgs_per_tg * ctx->fastlog_scratch_bytes > (size_t)max_optin_smem_fl) {
                ctx->fastlog_sgs_per_tg -= 1u;
            }
        } else {
            (void)cudaGetLastError();
        }
    }
    cudaError_t err = configure_smem(fn, ctx->fastlog_sgs_per_tg * ctx->fastlog_scratch_bytes);
    if (err != cudaSuccess) {
        write_cuda_err(err_buf, err_len, "configure_smem(fastlog)", err);
        return -1;
    }
    int fl_blks_sm = 0;
    cudaError_t oerr_fl = cudaOccupancyMaxActiveBlocksPerMultiprocessor(
        &fl_blks_sm, fn, (int)(ctx->fastlog_sgs_per_tg * 32u),
        ctx->fastlog_sgs_per_tg * ctx->fastlog_scratch_bytes
    );
    if (oerr_fl != cudaSuccess || fl_blks_sm <= 0) {
        (void)cudaGetLastError();
        fl_blks_sm = 4;
    }
    if (ctx->max_sgs_override == 0u) {
        uint32_t res_sgs = (uint32_t)(ctx->num_sms * fl_blks_sm * (int)ctx->fastlog_sgs_per_tg);
        if (res_sgs < ctx->fastlog_sgs_per_tg) res_sgs = ctx->fastlog_sgs_per_tg;
        ctx->fastlog_max_sgs = res_sgs;
    }
    uint16_t none16 = 0xFFFFu;
    {
        if (ctx->d_lc_slab) {
            cudaFree(ctx->d_lc_slab);
            ctx->d_lc_slab = nullptr;
        }
        size_t sz[5] = {
            ld_len * sizeof(uint32_t),
            exp_len * sizeof(uint16_t),
            log_len * sizeof(uint16_t),
            l_len * sizeof(uint16_t),
            (o3_log_len > 0 ? o3_log_len : 1) * sizeof(uint16_t),
        };
        const void *srcs[5] = {
            (const void *)ld,
            (const void *)exp_tab,
            (const void *)log_tab,
            (const void *)l_tab,
            (const void *)(o3_log_len > 0 ? o3_log : &none16),
        };
        size_t off[5];
        size_t total_b = 0;
        for (int i = 0; i < 5; i++) {
            off[i] = total_b;
            total_b += align_up_256(sz[i]);
        }
        uint8_t *h_stage = (uint8_t *)calloc(1, total_b);
        if (!h_stage) {
            write_err(err_buf, err_len, "host alloc LogCDFS slab");
            return -1;
        }
        for (int i = 0; i < 5; i++) {
            memcpy(h_stage + off[i], srcs[i], sz[i]);
        }
        err = cudaMalloc((void **)&ctx->d_lc_slab, total_b);
        if (err == cudaSuccess) {
            err = cudaMemcpy(ctx->d_lc_slab, h_stage, total_b, cudaMemcpyHostToDevice);
        }
        free(h_stage);
        if (err != cudaSuccess) {
            write_cuda_err(err_buf, err_len, "LogCDFS table upload", err);
            return -1;
        }
        ctx->d_lc_ld = reinterpret_cast<uint32_t *>(ctx->d_lc_slab + off[0]);
        ctx->d_lc_exp = reinterpret_cast<uint16_t *>(ctx->d_lc_slab + off[1]);
        ctx->d_lc_log = reinterpret_cast<uint16_t *>(ctx->d_lc_slab + off[2]);
        ctx->d_lc_l = reinterpret_cast<uint16_t *>(ctx->d_lc_slab + off[3]);
        ctx->d_lc_o3 = reinterpret_cast<uint16_t *>(ctx->d_lc_slab + off[4]);
    }
#if LR_CUDA_CONST_LC_L
    {
        int bucket = lc_l_bucket_for_nw(ctx->kernel_nw);
        {
            std::unique_lock<std::mutex> lk(g_lc_l_mu);
            g_lc_l_cv.wait(lk, [&]() {
                return g_lc_l_owner[bucket] == nullptr || g_lc_l_owner[bucket] == ctx;
            });
            g_lc_l_owner[bucket] = ctx;
        }
        ctx->lc_l_bucket = bucket;
        cudaError_t c_err = cudaSuccess;
        switch (ctx->kernel_nw) {
            case 4u:  c_err = lr_set_lc_l_nw4(l_tab, l_len);  break;
            case 5u:  c_err = lr_set_lc_l_nw5(l_tab, l_len);  break;
            case 7u:  c_err = lr_set_lc_l_nw7(l_tab, l_len);  break;
            case 8u:  c_err = lr_set_lc_l_nw8(l_tab, l_len);  break;
            case 10u: c_err = lr_set_lc_l_nw10(l_tab, l_len); break;
            case 12u: c_err = lr_set_lc_l_nw12(l_tab, l_len); break;
            case 14u: c_err = lr_set_lc_l_nw14(l_tab, l_len); break;
            case 16u: c_err = lr_set_lc_l_nw16(l_tab, l_len); break;
            default:  c_err = lr_set_lc_l_nw20(l_tab, l_len); break;
        }
        if (c_err != cudaSuccess) {
            release_lc_l_bucket(ctx);
            write_cuda_err(err_buf, err_len, "LogCDFS __constant__ c_lc_L upload", c_err);
            return -1;
        }
    }
#endif
    ctx->fastlog_kernel_ptr = fn;
    if (ctx->debug) {
        cudaFuncAttributes fl_attr;
        cudaFuncGetAttributes(&fl_attr, fn);
        fprintf(
            stderr,
            "GPUDBG kernel=cover_dfs_fastlog_nw%u logc=1 regs=%d localB=%zu scratchB=%zu warpsPerBlk=%u activeWarpsPerSM=%d maxSgs=%u ld_words=%zu m=%zu |L|=%zu\n",
            ctx->kernel_nw, fl_attr.numRegs, fl_attr.localSizeBytes,
            ctx->fastlog_scratch_bytes, ctx->fastlog_sgs_per_tg,
            fl_blks_sm * (int)ctx->fastlog_sgs_per_tg, ctx->fastlog_max_sgs,
            ld_len, exp_len, l_len
        );
    }
    return 0;
}

static std::atomic<int> g_cached_sm_major(-1);
static std::atomic<int> g_prewarmed(0);

int lr_cuda_sm_major(void) {
    int v = g_cached_sm_major.load(std::memory_order_relaxed);
    if (v >= 0) return v;
    int dev_id = 0;
    const char *env_dev = getenv("LR_CUDA_DEVICE");
    if (env_dev && env_dev[0]) dev_id = atoi(env_dev);
    int major = 0;
    if (cudaDeviceGetAttribute(&major, cudaDevAttrComputeCapabilityMajor, dev_id) != cudaSuccess) {
        major = 0;
    }
    g_cached_sm_major.store(major, std::memory_order_relaxed);
    return major;
}

int lr_cuda_prewarm(void) {
    int major = lr_cuda_sm_major();
    if (g_prewarmed.exchange(1, std::memory_order_acq_rel) == 0) {
        int dev_id = 0;
        const char *env_dev = getenv("LR_CUDA_DEVICE");
        if (env_dev && env_dev[0]) dev_id = atoi(env_dev);
        if (cudaSetDevice(dev_id) == cudaSuccess) {
            (void)cudaFree(0);
        }
    }
    return major;
}

} // extern "C"
