#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define ITEM_WORDS 20

typedef struct {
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
} GpuParams;

typedef struct {
    uint16_t acc[24];
} GpuLeaf;

typedef struct {
    uint64_t nodes;
    uint64_t prunes;
} GpuSgStats;

typedef struct {
    id<MTLBuffer> params_buf;
    id<MTLBuffer> ctrl_buf;
    id<MTLBuffer> items_buf;
    size_t items_cap;
    id<MTLBuffer> ov_buf;
    size_t ov_cap;
    id<MTLBuffer> leaves_buf;
    size_t leaves_cap;
    id<MTLBuffer> sg_stats_buf;
    size_t sg_stats_cap;
    id<MTLBuffer> warm_w_buf;
    size_t warm_w_cap;
    id<MTLCommandBuffer> pending_cmd;
    uint32_t pending_total_sgs;
    uint32_t pending_num_items;
    pthread_mutex_t lock;
} LrMetalSlot;

typedef struct {
    id<MTLDevice> device;
    id<MTLCommandQueue> queue;
    id<MTLComputePipelineState> pipeline;
    id<MTLComputePipelineState> fast_pipeline;
    uint32_t sgs_per_tg;
    uint32_t fast_sgs_per_tg;
    int use_fast_kernel;
    uint32_t max_sgs;
    uint32_t kernel_nw;
    size_t item_bytes;
    id<MTLBuffer> masks_buf;
    id<MTLBuffer> coverer_bits_buf;
    id<MTLBuffer> coverers_flat_buf;
    id<MTLBuffer> coverers_off_buf;
    id<MTLBuffer> o3_rfwd_buf;
    id<MTLBuffer> o3_rinv_buf;
    id<MTLBuffer> inv4096_buf;
    id<MTLBuffer> inv_mod_p_buf;
    id<MTLBuffer> rank1_flat_buf;
    id<MTLBuffer> coverer_bits_soa_buf;
    id<MTLBuffer> masks_soa_buf;
    id<MTLBuffer> coverers_soa_buf;
    // LogCDFS (B1): Hankel log-coordinate fast kernel (prime p only; NULL pipeline => legacy fast).
    id<MTLLibrary> lib;
    char *msl_copy;
    char fastlog_name[64];
    char fastlog_cache_key[64];
    id<MTLComputePipelineState> fastlog_pipeline;
    id<MTLBuffer> lc_ld_buf;
    id<MTLBuffer> lc_exp_buf;
    id<MTLBuffer> lc_log_buf;
    id<MTLBuffer> lc_l_buf;
    id<MTLBuffer> lc_o3_buf;
    int debug;
    int gpu_util;
    double total_gpu_ms;
    LrMetalSlot slots[2];
    char dev_name[128];
} LrMetalCtx;

static void write_err(char *buf, size_t len, const char *msg) {
    if (buf && len > 0) {
        snprintf(buf, len, "%s", msg ? msg : "unknown error");
    }
}

static uint64_t fnv1a_64(const char *s) {
    uint64_t h = 14695981039346656037ULL;
    for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
        h ^= (uint64_t)(*p);
        h *= 1099511628211ULL;
    }
    return h;
}

static id<MTLComputePipelineState> build_pipeline_with_cache(
    id<MTLDevice> device,
    id<MTLFunction> fn,
    const char *msl_source,
    const char *kernel_name,
    NSError **err_out
) {
    id<MTLComputePipelineState> pipeline = nil;
    if (@available(macOS 11.0, *)) {
        NSString *devName = [device name] ?: @"apple";
        uint64_t h = fnv1a_64(msl_source) ^ fnv1a_64(kernel_name) ^ fnv1a_64([devName UTF8String]);
        NSString *cachePath = [NSTemporaryDirectory()
            stringByAppendingPathComponent:[NSString stringWithFormat:@"lr_metal_%s_%016llx.binarchive", kernel_name, h]];
        NSURL *cacheURL = [NSURL fileURLWithPath:cachePath];

        MTLBinaryArchiveDescriptor *archDesc = [[MTLBinaryArchiveDescriptor alloc] init];
        BOOL exists = [[NSFileManager defaultManager] fileExistsAtPath:cachePath];
        if (exists) {
            archDesc.url = cacheURL;
        }
        NSError *archErr = nil;
        id<MTLBinaryArchive> archive = [device newBinaryArchiveWithDescriptor:archDesc error:&archErr];
        if (!archive && exists) {
            // Corrupt/stale cache file: fall back to a fresh empty archive
            archDesc.url = nil;
            archive = [device newBinaryArchiveWithDescriptor:archDesc error:&archErr];
            exists = NO;
        }
        if (archive) {
            MTLComputePipelineDescriptor *pdesc = [[MTLComputePipelineDescriptor alloc] init];
            pdesc.computeFunction = fn;
            pdesc.binaryArchives = @[archive];
            NSError *perr = nil;
            pipeline = [device newComputePipelineStateWithDescriptor:pdesc
                                                              options:MTLPipelineOptionNone
                                                           reflection:nil
                                                                error:&perr];
            if (pipeline && !exists) {
                NSError *serr = nil;
                if ([archive addComputePipelineFunctionsWithDescriptor:pdesc error:&serr]) {
                    [archive serializeToURL:cacheURL error:&serr];
                }
            }
            if (pipeline) {
                return pipeline;
            }
        }
    }
    return [device newComputePipelineStateWithFunction:fn error:err_out];
}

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
    @autoreleasepool {
        id<MTLDevice> device = MTLCreateSystemDefaultDevice();
        if (!device) {
            write_err(err_buf, err_len, "MTLCreateSystemDefaultDevice returned nil");
            return NULL;
        }
        id<MTLCommandQueue> queue = [device newCommandQueue];
        if (!queue) {
            write_err(err_buf, err_len, "newCommandQueue returned nil");
            return NULL;
        }
        const char *kernel_name = "cover_dfs_simd_nw20";
        const char *fast_kernel_name = "cover_dfs_fast_nw20";
        uint32_t sgs_per_tg = 2;
        uint32_t fast_sgs_per_tg = 4;
        if (kernel_nw <= 4) {
            kernel_nw = 4;
            kernel_name = "cover_dfs_simd_nw4";
            fast_kernel_name = "cover_dfs_fast_nw4";
            sgs_per_tg = 4;
            fast_sgs_per_tg = 4;
        } else if (kernel_nw <= 5) {
            kernel_nw = 5;
            kernel_name = "cover_dfs_simd_nw5";
            fast_kernel_name = "cover_dfs_fast_nw5";
            sgs_per_tg = 4;
            fast_sgs_per_tg = 4;
        } else if (kernel_nw <= 7) {
            kernel_nw = 7;
            kernel_name = "cover_dfs_simd_nw7";
            fast_kernel_name = "cover_dfs_fast_nw7";
            sgs_per_tg = 4;
            fast_sgs_per_tg = 4;
        } else if (kernel_nw <= 8) {
            kernel_nw = 8;
            kernel_name = "cover_dfs_simd_nw8";
            fast_kernel_name = "cover_dfs_fast_nw8";
            sgs_per_tg = 4;
            fast_sgs_per_tg = 4;
        } else if (kernel_nw <= 10) {
            kernel_nw = 10;
            kernel_name = "cover_dfs_simd_nw10";
            fast_kernel_name = "cover_dfs_fast_nw10";
            sgs_per_tg = 4;
            fast_sgs_per_tg = 4;
        } else if (kernel_nw <= 12) {
            kernel_nw = 12;
            kernel_name = "cover_dfs_simd_nw12";
            fast_kernel_name = "cover_dfs_fast_nw12";
            sgs_per_tg = 2;
            fast_sgs_per_tg = 4;
        } else if (kernel_nw <= 14) {
            kernel_nw = 14;
            kernel_name = "cover_dfs_simd_nw14";
            fast_kernel_name = "cover_dfs_fast_nw14";
            sgs_per_tg = 2;
            fast_sgs_per_tg = 4;
        } else if (kernel_nw <= 16) {
            kernel_nw = 16;
            kernel_name = "cover_dfs_simd_nw16";
            fast_kernel_name = "cover_dfs_fast_nw16";
            sgs_per_tg = 2;
            fast_sgs_per_tg = 4;
        } else {
            kernel_nw = 20;
            fast_sgs_per_tg = 3;
        }
        const char *fsgs_env = getenv("LR_GPU_FAST_SGS");
        if (fsgs_env && fsgs_env[0] != '\0') {
            int v = atoi(fsgs_env);
            if (v >= 1 && (uint32_t)v <= fast_sgs_per_tg) {
                fast_sgs_per_tg = (uint32_t)v;
            }
        }

        NSString *src = [NSString stringWithUTF8String:msl_source];
        MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
        const char *lc_tp_env = getenv("LR_GPU_LC_TIEPOS");
        int lc_tiepos = (lc_tp_env != NULL && atoi(lc_tp_env) == 0) ? 0 : 1;
        const char *lc_wt_env = getenv("LR_GPU_LC_WINTAB");
        int lc_wintab = (lc_wt_env != NULL && atoi(lc_wt_env) == 0) ? 0 : 1;
        opts.preprocessorMacros = @{
            @"LR_SELECT_NW": @(kernel_nw),
            @"LR_LC_TIEPOS": @(lc_tiepos),
            @"LR_LC_WINTAB": @(lc_wintab)
        };
        NSError *err = nil;
        id<MTLLibrary> lib = [device newLibraryWithSource:src options:opts error:&err];
        if (!lib) {
            write_err(err_buf, err_len, err ? [[err localizedDescription] UTF8String] : "MSL compile error");
            return NULL;
        }
        NSString *kns = [NSString stringWithUTF8String:kernel_name];
        id<MTLFunction> fn = [lib newFunctionWithName:kns];
        if (!fn) {
            write_err(err_buf, err_len, "selected cover_dfs_simd kernel not found in MSL library");
            return NULL;
        }
        id<MTLComputePipelineState> pipeline = build_pipeline_with_cache(device, fn, msl_source, kernel_name, &err);
        if (!pipeline) {
            write_err(err_buf, err_len, err ? [[err localizedDescription] UTF8String] : "pipeline build error");
            return NULL;
        }
        id<MTLComputePipelineState> fast_pipeline = nil;
        NSString *fkns = [NSString stringWithUTF8String:fast_kernel_name];
        id<MTLFunction> ffn = [lib newFunctionWithName:fkns];
        if (ffn) {
            NSError *ferr = nil;
            fast_pipeline = build_pipeline_with_cache(device, ffn, msl_source, fast_kernel_name, &ferr);
        }
        const char *fk_env = getenv("LR_GPU_FAST_KERNEL");
        int use_fast_kernel = (fk_env != NULL) ? (atoi(fk_env) != 0 ? 1 : 0) : 1;
        uint32_t max_sgs = 2048;
        const char *ms_env = getenv("LR_GPU_MAX_SGS");
        if (ms_env != NULL) {
            int mv = atoi(ms_env);
            if (mv < 256) mv = 256;
            if (mv > 16384) mv = 16384;
            max_sgs = (uint32_t)mv;
        }
        if (getenv("LR_GPU_DEBUG") != NULL) {
            fprintf(
                stderr,
                "GPUDBG kernel=%s maxThreadsPerTG=%lu simdWidth=%lu staticTGMem=%lu sgsPerTG=%u\n",
                kernel_name,
                (unsigned long)pipeline.maxTotalThreadsPerThreadgroup,
                (unsigned long)pipeline.threadExecutionWidth,
                (unsigned long)pipeline.staticThreadgroupMemoryLength,
                sgs_per_tg
            );
            if (fast_pipeline) {
                fprintf(
                    stderr,
                    "GPUDBG kernel=%s maxThreadsPerTG=%lu simdWidth=%lu staticTGMem=%lu sgsPerTG=%u enabled=%d maxSgs=%u gpuUtil=%u\n",
                    fast_kernel_name,
                    (unsigned long)fast_pipeline.maxTotalThreadsPerThreadgroup,
                    (unsigned long)fast_pipeline.threadExecutionWidth,
                    (unsigned long)fast_pipeline.staticThreadgroupMemoryLength,
                    fast_sgs_per_tg,
                    use_fast_kernel,
                    max_sgs,
                    gpu_util > 100u ? 100u : gpu_util
                );
            }
        }

        id<MTLBuffer> masks_buf = [device newBufferWithBytes:masks
                                                      length:masks_len * sizeof(uint32_t)
                                                     options:MTLResourceStorageModeShared];
        id<MTLBuffer> cov_bits_buf = [device newBufferWithBytes:coverer_bits
                                                         length:coverer_bits_len * sizeof(uint32_t)
                                                        options:MTLResourceStorageModeShared];
        size_t flat_bytes = (coverers_flat_len > 0 ? coverers_flat_len : 1) * sizeof(uint16_t);
        uint16_t zero16 = 0;
        id<MTLBuffer> flat_buf = [device newBufferWithBytes:(coverers_flat_len > 0 ? coverers_flat : &zero16)
                                                     length:flat_bytes
                                                    options:MTLResourceStorageModeShared];
        id<MTLBuffer> off_buf = [device newBufferWithBytes:coverers_off
                                                    length:coverers_off_len * sizeof(uint32_t)
                                                   options:MTLResourceStorageModeShared];
        size_t o3_bytes = (o3_len > 0 ? o3_len : 1) * sizeof(uint16_t);
        id<MTLBuffer> o3_rfwd_buf = [device newBufferWithBytes:(o3_len > 0 ? o3_rfwd : &zero16)
                                                        length:o3_bytes
                                                       options:MTLResourceStorageModeShared];
        id<MTLBuffer> o3_rinv_buf = [device newBufferWithBytes:(o3_len > 0 ? o3_rinv : &zero16)
                                                        length:o3_bytes
                                                       options:MTLResourceStorageModeShared];
        size_t inv_bytes = (inv4096_len > 0 ? inv4096_len : 1) * sizeof(uint16_t);
        id<MTLBuffer> inv4096_buf = [device newBufferWithBytes:(inv4096_len > 0 ? inv4096 : &zero16)
                                                        length:inv_bytes
                                                       options:MTLResourceStorageModeShared];
        size_t inv_mod_bytes = (inv_mod_p_len > 0 ? inv_mod_p_len : 1) * sizeof(uint16_t);
        id<MTLBuffer> inv_mod_p_buf = [device newBufferWithBytes:(inv_mod_p_len > 0 ? inv_mod_p : &zero16)
                                                          length:inv_mod_bytes
                                                         options:MTLResourceStorageModeShared];
        size_t rank1_bytes = (rank1_flat_len > 0 ? rank1_flat_len : 1) * sizeof(uint16_t);
        id<MTLBuffer> rank1_flat_buf = [device newBufferWithBytes:(rank1_flat_len > 0 ? rank1_flat : &zero16)
                                                           length:rank1_bytes
                                                          options:MTLResourceStorageModeShared];
        uint32_t zero32 = 0;
        size_t cov_soa_bytes = (coverer_bits_soa_len > 0 ? coverer_bits_soa_len : 1) * sizeof(uint32_t);
        id<MTLBuffer> cov_soa_buf = [device newBufferWithBytes:(coverer_bits_soa_len > 0 ? coverer_bits_soa : &zero32)
                                                        length:cov_soa_bytes
                                                       options:MTLResourceStorageModeShared];
        size_t masks_soa_bytes = (masks_soa_len > 0 ? masks_soa_len : 1) * sizeof(uint32_t);
        id<MTLBuffer> masks_soa_buf = [device newBufferWithBytes:(masks_soa_len > 0 ? masks_soa : &zero32)
                                                          length:masks_soa_bytes
                                                         options:MTLResourceStorageModeShared];
        size_t coverers_soa_bytes = (coverers_soa_len > 0 ? coverers_soa_len : 1) * sizeof(uint16_t);
        id<MTLBuffer> coverers_soa_buf = [device newBufferWithBytes:(coverers_soa_len > 0 ? coverers_soa : &zero16)
                                                             length:coverers_soa_bytes
                                                            options:MTLResourceStorageModeShared];

        LrMetalCtx *ctx = (LrMetalCtx *)calloc(1, sizeof(LrMetalCtx));
        ctx->device = device;
        ctx->queue = queue;
        ctx->pipeline = pipeline;
        ctx->fast_pipeline = fast_pipeline;
        ctx->sgs_per_tg = sgs_per_tg;
        ctx->fast_sgs_per_tg = fast_sgs_per_tg;
        ctx->use_fast_kernel = use_fast_kernel;
        ctx->max_sgs = max_sgs;
        ctx->kernel_nw = kernel_nw;
        ctx->item_bytes = (size_t)(8u * kernel_nw + 64u);
        ctx->masks_buf = masks_buf;
        ctx->coverer_bits_buf = cov_bits_buf;
        ctx->coverers_flat_buf = flat_buf;
        ctx->coverers_off_buf = off_buf;
        ctx->o3_rfwd_buf = o3_rfwd_buf;
        ctx->o3_rinv_buf = o3_rinv_buf;
        ctx->inv4096_buf = inv4096_buf;
        ctx->inv_mod_p_buf = inv_mod_p_buf;
        ctx->rank1_flat_buf = rank1_flat_buf;
        ctx->coverer_bits_soa_buf = cov_soa_buf;
        ctx->masks_soa_buf = masks_soa_buf;
        ctx->coverers_soa_buf = coverers_soa_buf;
        ctx->lib = lib;
        ctx->msl_copy = strdup(msl_source);
        snprintf(ctx->fastlog_name, sizeof(ctx->fastlog_name), "cover_dfs_fastlog_nw%u", kernel_nw);
        snprintf(ctx->fastlog_cache_key, sizeof(ctx->fastlog_cache_key), "cover_dfs_fastlog_nw%u_tp%d_wt%d", kernel_nw, lc_tiepos, lc_wintab);
        ctx->fastlog_pipeline = nil;
        ctx->debug = (getenv("LR_GPU_DEBUG") != NULL) ? 1 : 0;
        ctx->gpu_util = (int)(gpu_util > 100u ? 100u : gpu_util);
        ctx->total_gpu_ms = 0.0;
        for (int s = 0; s < 2; s++) {
            ctx->slots[s].params_buf = [device newBufferWithLength:sizeof(GpuParams) options:MTLResourceStorageModeShared];
            ctx->slots[s].ctrl_buf = [device newBufferWithLength:8 * sizeof(uint32_t) options:MTLResourceStorageModeShared];
            ctx->slots[s].warm_w_buf = [device newBufferWithLength:4096 options:MTLResourceStorageModeShared];
            ctx->slots[s].warm_w_cap = 4096;
            memset([ctx->slots[s].warm_w_buf contents], 0, 4096);
            pthread_mutex_init(&ctx->slots[s].lock, NULL);
        }

        const char *dname = [[device name] UTF8String];
        snprintf(ctx->dev_name, sizeof(ctx->dev_name), "%s", dname ? dname : "Apple GPU");
        if (dev_name_out && dev_name_len > 0) {
            snprintf(dev_name_out, dev_name_len, "%s", ctx->dev_name);
        }
        return (void *)ctx;
    }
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
    @autoreleasepool {
        if (!ctx_ptr || slot >= 2) {
            write_err(err_buf, err_len, "invalid ctx or slot");
            return -1;
        }
        LrMetalCtx *ctx = (LrMetalCtx *)ctx_ptr;
        LrMetalSlot *S = &ctx->slots[slot];
        pthread_mutex_lock(&S->lock);
        if (S->pending_cmd != nil) {
            [S->pending_cmd waitUntilCompleted];
            S->pending_cmd = nil;
        }
        id<MTLDevice> dev = ctx->device;
        size_t item_bytes = ctx->item_bytes;
        size_t req_items = num_items > 0 ? (size_t)num_items : 1;
        if (req_items > S->items_cap) {
            size_t new_cap = req_items < 4096 ? 4096 : req_items * 2;
            S->items_buf = [dev newBufferWithLength:new_cap * item_bytes options:MTLResourceStorageModeShared];
            S->items_cap = new_cap;
        }
        size_t req_ov = max_overflow > 0 ? (size_t)max_overflow : 1;
        if (req_ov > S->ov_cap) {
            size_t new_cap = req_ov < 8192 ? 8192 : req_ov;
            S->ov_buf = [dev newBufferWithLength:new_cap * item_bytes options:MTLResourceStorageModeShared];
            S->ov_cap = new_cap;
        }
        size_t req_leaves = max_leaves > 0 ? (size_t)max_leaves : 1;
        if (req_leaves > S->leaves_cap) {
            S->leaves_buf = [dev newBufferWithLength:req_leaves * sizeof(GpuLeaf) options:MTLResourceStorageModeShared];
            S->leaves_cap = req_leaves;
        }
        uint32_t max_sgs = ctx->max_sgs;
        uint32_t needed_sgs = num_items < max_sgs ? num_items : max_sgs;
        uint32_t sgs_per_tg = ctx->fast_sgs_per_tg > ctx->sgs_per_tg ? ctx->fast_sgs_per_tg : ctx->sgs_per_tg;
        uint32_t num_tgs = (needed_sgs + sgs_per_tg - 1) / sgs_per_tg;
        if (num_tgs == 0) num_tgs = 1;
        uint32_t total_sgs = num_tgs * sgs_per_tg;
        if (total_sgs > S->sg_stats_cap) {
            S->sg_stats_buf = [dev newBufferWithLength:(size_t)total_sgs * sizeof(GpuSgStats) options:MTLResourceStorageModeShared];
            S->sg_stats_cap = total_sgs;
        }
        if (!S->items_buf || !S->ov_buf || !S->leaves_buf || !S->sg_stats_buf) {
            write_err(err_buf, err_len, "Metal shared buffer allocation failed");
            pthread_mutex_unlock(&S->lock);
            return -1;
        }
        *items_ptr_out = (uint8_t *)[S->items_buf contents];
        pthread_mutex_unlock(&S->lock);
        return 0;
    }
}

int lr_metal_slot_commit(
    void *ctx_ptr,
    uint32_t slot,
    const GpuParams *params_in,
    char *err_buf,
    size_t err_len
) {
    @autoreleasepool {
        if (!ctx_ptr || slot >= 2) {
            write_err(err_buf, err_len, "invalid ctx or slot");
            return -1;
        }
        LrMetalCtx *ctx = (LrMetalCtx *)ctx_ptr;
        LrMetalSlot *S = &ctx->slots[slot];
        pthread_mutex_lock(&S->lock);
        uint32_t num_items = params_in->num_items;
        if (num_items == 0) {
            S->pending_cmd = nil;
            S->pending_total_sgs = 0;
            S->pending_num_items = 0;
            pthread_mutex_unlock(&S->lock);
            return 0;
        }

        const uint32_t fast_forbid = 2u | 8u | 32u | 256u | 512u | 2048u | 262144u;
        const uint32_t fast_req = 1u | 4u | 64u | 1024u | 16384u | 32768u | 65536u | 131072u;
        int pick_fast = ctx->use_fast_kernel
            && ctx->fast_pipeline != nil
            && params_in->use_wgain == 4u
            && params_in->use_hw == 0u
            && params_in->unit_prop != 0u
            && params_in->use_branch4 != 0u
            && ((params_in->gpu_flags & fast_forbid) == 0u)
            && ((params_in->gpu_flags & fast_req) == fast_req);
        id<MTLComputePipelineState> active_pipe = pick_fast ? ctx->fast_pipeline : ctx->pipeline;
        // LogCDFS: O4/O5 (bits 128 / 8388608) keep the legacy fast kernel.
        int pick_log = pick_fast && ctx->fastlog_pipeline != nil
            && ((params_in->gpu_flags & (128u | 8388608u)) == 0u);
        if (pick_log) active_pipe = ctx->fastlog_pipeline;
        uint32_t sgs_per_tg = pick_fast ? ctx->fast_sgs_per_tg : ctx->sgs_per_tg;
        uint32_t threads_per_tg = sgs_per_tg * 32;
        uint32_t max_sgs = ctx->max_sgs;
        uint32_t needed_sgs = num_items < max_sgs ? num_items : max_sgs;
        uint32_t num_tgs = (needed_sgs + sgs_per_tg - 1) / sgs_per_tg;
        if (num_tgs == 0) num_tgs = 1;
        uint32_t total_sgs = num_tgs * sgs_per_tg;

        memcpy([S->params_buf contents], params_in, sizeof(GpuParams));
        memset([S->ctrl_buf contents], 0, 8 * sizeof(uint32_t));
        memset([S->sg_stats_buf contents], 0, (size_t)total_sgs * sizeof(GpuSgStats));

        id<MTLCommandBuffer> cmd = [ctx->queue commandBuffer];
        if (!cmd) {
            write_err(err_buf, err_len, "commandBuffer returned nil");
            pthread_mutex_unlock(&S->lock);
            return -1;
        }
        id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder];
        [enc setComputePipelineState:active_pipe];
        [enc setBuffer:S->params_buf offset:0 atIndex:0];
        [enc setBuffer:ctx->masks_buf offset:0 atIndex:1];
        [enc setBuffer:ctx->coverer_bits_buf offset:0 atIndex:2];
        [enc setBuffer:ctx->coverers_flat_buf offset:0 atIndex:3];
        [enc setBuffer:ctx->coverers_off_buf offset:0 atIndex:4];
        [enc setBuffer:S->items_buf offset:0 atIndex:5];
        [enc setBuffer:S->ov_buf offset:0 atIndex:6];
        [enc setBuffer:S->leaves_buf offset:0 atIndex:7];
        [enc setBuffer:S->ctrl_buf offset:0 atIndex:8];
        [enc setBuffer:S->sg_stats_buf offset:0 atIndex:9];
        [enc setBuffer:ctx->o3_rfwd_buf offset:0 atIndex:10];
        [enc setBuffer:ctx->o3_rinv_buf offset:0 atIndex:11];
        [enc setBuffer:ctx->inv4096_buf offset:0 atIndex:12];
        [enc setBuffer:ctx->inv_mod_p_buf offset:0 atIndex:13];
        [enc setBuffer:ctx->rank1_flat_buf offset:0 atIndex:14];
        [enc setBuffer:ctx->coverer_bits_soa_buf offset:0 atIndex:15];
        [enc setBuffer:ctx->masks_soa_buf offset:0 atIndex:16];
        [enc setBuffer:ctx->coverers_soa_buf offset:0 atIndex:17];
        if (pick_log) {
            [enc setBuffer:ctx->lc_ld_buf offset:0 atIndex:18];
            [enc setBuffer:ctx->lc_exp_buf offset:0 atIndex:19];
            [enc setBuffer:ctx->lc_log_buf offset:0 atIndex:20];
            [enc setBuffer:ctx->lc_l_buf offset:0 atIndex:21];
            [enc setBuffer:ctx->lc_o3_buf offset:0 atIndex:22];
            [enc setBuffer:S->warm_w_buf offset:0 atIndex:23];
        }

        MTLSize tg_size = MTLSizeMake(threads_per_tg, 1, 1);
        MTLSize grid_size = MTLSizeMake(num_tgs, 1, 1);
        [enc dispatchThreadgroups:grid_size threadsPerThreadgroup:tg_size];
        [enc endEncoding];
        [cmd commit];

        S->pending_cmd = cmd;
        S->pending_total_sgs = total_sgs;
        S->pending_num_items = num_items;
        pthread_mutex_unlock(&S->lock);
        return 0;
    }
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
    @autoreleasepool {
        if (!ctx_ptr || slot >= 2) {
            write_err(err_buf, err_len, "invalid ctx or slot");
            return -1;
        }
        LrMetalCtx *ctx = (LrMetalCtx *)ctx_ptr;
        LrMetalSlot *S = &ctx->slots[slot];
        pthread_mutex_lock(&S->lock);
        if (S->pending_cmd == nil) {
            *leaves_ptr_out = NULL;
            *raw_leaves_out = 0;
            *ov_ptr_out = NULL;
            *raw_ov_out = 0;
            *nodes_out = 0;
            *prunes_out = 0;
            pthread_mutex_unlock(&S->lock);
            return 0;
        }

        [S->pending_cmd waitUntilCompleted];
        if ([S->pending_cmd status] != MTLCommandBufferStatusCompleted) {
            NSError *cerr = [S->pending_cmd error];
            write_err(err_buf, err_len, cerr ? [[cerr localizedDescription] UTF8String] : "GPU command buffer failed");
            S->pending_cmd = nil;
            pthread_mutex_unlock(&S->lock);
            return -1;
        }
        double gpu_ms = 0.0;
        if (ctx->debug) {
            gpu_ms = ([S->pending_cmd GPUEndTime] - [S->pending_cmd GPUStartTime]) * 1000.0;
            ctx->total_gpu_ms += gpu_ms;
        }
        S->pending_cmd = nil;

        const uint32_t *ctrl = (const uint32_t *)[S->ctrl_buf contents];
        *raw_leaves_out = ctrl[1];
        *raw_ov_out = ctrl[2];
        *leaves_ptr_out = (const GpuLeaf *)[S->leaves_buf contents];
        *ov_ptr_out = (const uint8_t *)[S->ov_buf contents];

        const GpuSgStats *sgs = (const GpuSgStats *)[S->sg_stats_buf contents];
        uint64_t sum_nodes = 0;
        uint64_t sum_prunes = 0;
        for (uint32_t i = 0; i < S->pending_total_sgs; i++) {
            sum_nodes += sgs[i].nodes;
            sum_prunes += sgs[i].prunes;
        }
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
                ctrl[1],
                ctrl[2],
                gpu_ms
            );
        }
        pthread_mutex_unlock(&S->lock);
        return 0;
    }
}

void lr_metal_destroy(void *ctx_ptr) {
    @autoreleasepool {
        if (ctx_ptr) {
            LrMetalCtx *ctx = (LrMetalCtx *)ctx_ptr;
            for (int s = 0; s < 2; s++) {
                pthread_mutex_lock(&ctx->slots[s].lock);
                if (ctx->slots[s].pending_cmd != nil) {
                    [ctx->slots[s].pending_cmd waitUntilCompleted];
                    ctx->slots[s].pending_cmd = nil;
                }
                pthread_mutex_unlock(&ctx->slots[s].lock);
                pthread_mutex_destroy(&ctx->slots[s].lock);
            }
            if (ctx->debug) {
                fprintf(stderr, "GPUTOTAL gpu_ms=%.2f\n", ctx->total_gpu_ms);
            }
            if (ctx->msl_copy) free(ctx->msl_copy);
            free(ctx);
        }
    }
}

int lr_metal_slot_set_warm_w(
    void *ctx_ptr,
    uint32_t slot,
    const uint8_t *data,
    size_t len
) {
    @autoreleasepool {
        if (!ctx_ptr || slot >= 2) return -1;
        LrMetalCtx *ctx = (LrMetalCtx *)ctx_ptr;
        LrMetalSlot *S = &ctx->slots[slot];
        pthread_mutex_lock(&S->lock);
        if (S->pending_cmd != nil) {
            [S->pending_cmd waitUntilCompleted];
            S->pending_cmd = nil;
        }
        size_t req = len > 0 ? len : 64;
        if (req > S->warm_w_cap) {
            size_t new_cap = req < 65536 ? 65536 : req * 2;
            S->warm_w_buf = [ctx->device newBufferWithLength:new_cap options:MTLResourceStorageModeShared];
            S->warm_w_cap = new_cap;
        }
        if (data && len > 0) {
            memcpy([S->warm_w_buf contents], data, len);
        }
        pthread_mutex_unlock(&S->lock);
        return 0;
    }
}

// LogCDFS (B1): upload the discrete-log Hankel tables and build `cover_dfs_fastlog_nw*`.
// Returns 0 when the log-coordinate fast kernel is armed; non-zero leaves the legacy fast kernel.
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
    @autoreleasepool {
        if (!ctx_ptr || !ld || ld_len == 0 || !exp_tab || exp_len == 0 || !log_tab || log_len == 0 || !l_tab || l_len == 0) {
            write_err(err_buf, err_len, "invalid LogCDFS tables");
            return -1;
        }
        LrMetalCtx *ctx = (LrMetalCtx *)ctx_ptr;
        if (!ctx->lib || !ctx->msl_copy) {
            write_err(err_buf, err_len, "Metal library unavailable");
            return -1;
        }
        NSString *lkns = [NSString stringWithUTF8String:ctx->fastlog_name];
        id<MTLFunction> lfn = [ctx->lib newFunctionWithName:lkns];
        if (!lfn) {
            write_err(err_buf, err_len, "cover_dfs_fastlog kernel not found in MSL library");
            return -1;
        }
        NSError *lerr = nil;
        id<MTLComputePipelineState> lp = build_pipeline_with_cache(ctx->device, lfn, ctx->msl_copy, ctx->fastlog_cache_key, &lerr);
        if (!lp) {
            write_err(err_buf, err_len, lerr ? [[lerr localizedDescription] UTF8String] : "fastlog pipeline build error");
            return -1;
        }
        id<MTLDevice> device = ctx->device;
        uint16_t zero16 = 0xFFFFu;
        ctx->lc_ld_buf = [device newBufferWithBytes:ld length:ld_len * sizeof(uint32_t) options:MTLResourceStorageModeShared];
        ctx->lc_exp_buf = [device newBufferWithBytes:exp_tab length:exp_len * sizeof(uint16_t) options:MTLResourceStorageModeShared];
        ctx->lc_log_buf = [device newBufferWithBytes:log_tab length:log_len * sizeof(uint16_t) options:MTLResourceStorageModeShared];
        ctx->lc_l_buf = [device newBufferWithBytes:l_tab length:l_len * sizeof(uint16_t) options:MTLResourceStorageModeShared];
        ctx->lc_o3_buf = [device newBufferWithBytes:(o3_log_len > 0 ? o3_log : &zero16)
                                             length:(o3_log_len > 0 ? o3_log_len : 1) * sizeof(uint16_t)
                                            options:MTLResourceStorageModeShared];
        if (!ctx->lc_ld_buf || !ctx->lc_exp_buf || !ctx->lc_log_buf || !ctx->lc_l_buf || !ctx->lc_o3_buf) {
            write_err(err_buf, err_len, "LogCDFS buffer allocation failed");
            return -1;
        }
        ctx->fastlog_pipeline = lp;
        if (ctx->debug) {
            fprintf(
                stderr,
                "GPUDBG kernel=%s staticTGMem=%lu logc=1 ld_words=%zu m=%zu |L|=%zu (legacy hot tables bypassed)\n",
                ctx->fastlog_name,
                (unsigned long)lp.staticThreadgroupMemoryLength,
                ld_len,
                exp_len,
                l_len
            );
        }
        return 0;
    }
}
