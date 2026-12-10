// Purpose-built Metal host bridge for Silver Theorem H (`lr_hybrid`) — Breakthrough B5.
// Standalone Obj-C bridge compiling & caching `hybrid_cov2_dfs_nw{4,8}` and
// `hybrid_census_lift_nw{4,8}` with zero-copy unified-memory buffers and MTLBinaryArchive cache.

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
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
} HybridGpuParams;

typedef struct {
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
} HybridWorkItem;

typedef struct {
    uint8_t c_log[24];
} HybridCensusItem;

typedef struct {
    uint16_t vals[24];
    uint16_t len;
    uint16_t flags;
} HybridLeaf;

typedef struct {
    uint64_t cover_nodes;
    uint64_t l1_covers;
    uint64_t census_covers;
    uint64_t census_e1_fast_killed;
    uint64_t tree_covers;
    uint64_t l1_hash_lo;
    uint64_t l1_hash_hi;
    uint64_t size_hist[25];
} HybridSgStats;

typedef struct {
    id<MTLDevice> device;
    id<MTLCommandQueue> queue;
    id<MTLComputePipelineState> dfs_pipe;
    id<MTLComputePipelineState> lift_pipe;
    uint32_t nw;
    uint32_t dfs_sgs_per_tg;
    uint32_t lift_sgs_per_tg;
    uint32_t max_dfs_sgs;
    uint32_t max_lift_sgs;

    id<MTLBuffer> hankel_win_buf;
    id<MTLBuffer> exp_tbl_buf;
    id<MTLBuffer> r_less_log_buf;
    id<MTLBuffer> root_rank_log_buf;
    id<MTLBuffer> rank1_log_buf;
    id<MTLBuffer> s_less_log_buf;
    id<MTLBuffer> rank2_log_buf;
    id<MTLBuffer> t_less_log_buf;
    id<MTLBuffer> e1_cov0_log_buf;
    id<MTLBuffer> e1_cov1_log_buf;
    id<MTLBuffer> inv_deg_buf;
    id<MTLBuffer> wshift_cost_buf;

    id<MTLBuffer> params_buf;
    id<MTLBuffer> ctrl_buf;
    id<MTLBuffer> items_buf;
    size_t items_cap;
    id<MTLBuffer> census_buf;
    size_t census_cap;
    id<MTLBuffer> tree_buf;
    size_t tree_cap;
    id<MTLBuffer> fallback_buf;
    size_t fallback_cap;
    id<MTLBuffer> ov_buf;
    size_t ov_cap;
    id<MTLBuffer> sg_stats_buf;
    size_t sg_stats_cap;

    int debug;
    char dev_name[128];
} LrHybridMetalCtx;

static void write_err(char *buf, size_t len, const char *msg) {
    if (buf && len > 0) {
        snprintf(buf, len, "%s", msg ? msg : "unknown Metal error");
    }
}

static uint64_t fnv1a_64(const char *s) {
    uint64_t h = 14695981039346656037ULL;
    for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
        h ^= (uint64_t)(*p);
        h *= 10995911628211ULL;
    }
    return h;
}

static id<MTLComputePipelineState> build_hybrid_pipeline_cached(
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
            stringByAppendingPathComponent:[NSString stringWithFormat:@"lr_hybrid_metal_%s_%016llx.binarchive", kernel_name, h]];
        NSURL *cacheURL = [NSURL fileURLWithPath:cachePath];

        MTLBinaryArchiveDescriptor *archDesc = [[MTLBinaryArchiveDescriptor alloc] init];
        BOOL exists = [[NSFileManager defaultManager] fileExistsAtPath:cachePath];
        if (exists) {
            archDesc.url = cacheURL;
        }
        NSError *archErr = nil;
        id<MTLBinaryArchive> archive = [device newBinaryArchiveWithDescriptor:archDesc error:&archErr];
        if (!archive && exists) {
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
            if (pipeline) return pipeline;
        }
    }
    return [device newComputePipelineStateWithFunction:fn error:err_out];
}

static id<MTLBuffer> make_ro_buf(id<MTLDevice> dev, const void *ptr, size_t nbytes) {
    uint64_t zero = 0;
    if (nbytes == 0 || ptr == NULL) {
        return [dev newBufferWithBytes:&zero length:sizeof(zero) options:MTLResourceStorageModeShared];
    }
    return [dev newBufferWithBytes:ptr length:nbytes options:MTLResourceStorageModeShared];
}

void *lr_hybrid_gpu_init(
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
    (void)l_list;
    (void)l_list_len;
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
        uint32_t sel_nw = (nw <= 4u) ? 4u : 8u;
        const char *dfs_name  = (sel_nw == 4u) ? "hybrid_cov2_dfs_nw4"    : "hybrid_cov2_dfs_nw8";
        const char *lift_name = (sel_nw == 4u) ? "hybrid_census_lift_nw4" : "hybrid_census_lift_nw8";
        uint32_t dfs_sgs_per_tg = (sel_nw == 4u) ? 4u : 2u;
        uint32_t lift_sgs_per_tg = 4u;

        NSString *src = [NSString stringWithUTF8String:msl_source];
        MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
        NSError *err = nil;
        id<MTLLibrary> lib = [device newLibraryWithSource:src options:opts error:&err];
        if (!lib) {
            write_err(err_buf, err_len, err ? [[err localizedDescription] UTF8String] : "MSL compile error");
            return NULL;
        }

        id<MTLFunction> dfs_fn = [lib newFunctionWithName:[NSString stringWithUTF8String:dfs_name]];
        id<MTLFunction> lift_fn = [lib newFunctionWithName:[NSString stringWithUTF8String:lift_name]];
        if (!dfs_fn || !lift_fn) {
            write_err(err_buf, err_len, "hybrid Metal kernel functions not found in library");
            return NULL;
        }
        id<MTLComputePipelineState> dfs_pipe = build_hybrid_pipeline_cached(device, dfs_fn, msl_source, dfs_name, &err);
        if (!dfs_pipe) {
            write_err(err_buf, err_len, err ? [[err localizedDescription] UTF8String] : "dfs pipeline build error");
            return NULL;
        }
        id<MTLComputePipelineState> lift_pipe = build_hybrid_pipeline_cached(device, lift_fn, msl_source, lift_name, &err);
        if (!lift_pipe) {
            write_err(err_buf, err_len, err ? [[err localizedDescription] UTF8String] : "lift pipeline build error");
            return NULL;
        }

        LrHybridMetalCtx *ctx = (LrHybridMetalCtx *)calloc(1, sizeof(LrHybridMetalCtx));
        ctx->device = device;
        ctx->queue = queue;
        ctx->dfs_pipe = dfs_pipe;
        ctx->lift_pipe = lift_pipe;
        ctx->nw = sel_nw;
        ctx->dfs_sgs_per_tg = dfs_sgs_per_tg;
        ctx->lift_sgs_per_tg = lift_sgs_per_tg;
        ctx->max_dfs_sgs = 4096u;
        ctx->max_lift_sgs = 4096u;
        const char *ms_env = getenv("LR_HYBRID_GPU_MAX_SGS");
        if (ms_env && ms_env[0] != '\0') {
            int mv = atoi(ms_env);
            if (mv >= 128 && mv <= 8192) {
                ctx->max_dfs_sgs = (uint32_t)mv;
                ctx->max_lift_sgs = (uint32_t)mv;
            }
        }
        ctx->debug = (getenv("LR_GPU_DEBUG") != NULL) ? 1 : 0;

        ctx->hankel_win_buf    = make_ro_buf(device, hankel_win,    hankel_win_len * sizeof(uint32_t));
        ctx->exp_tbl_buf       = make_ro_buf(device, exp_tbl,       exp_tbl_len * sizeof(uint16_t));
        ctx->r_less_log_buf    = make_ro_buf(device, r_less_log,    r_less_log_len * sizeof(uint16_t));
        ctx->root_rank_log_buf = make_ro_buf(device, root_rank_log, root_rank_log_len * sizeof(uint16_t));
        ctx->rank1_log_buf     = make_ro_buf(device, rank1_log,     rank1_log_len * sizeof(uint8_t));
        ctx->s_less_log_buf    = make_ro_buf(device, s_less_log,    s_less_log_len * sizeof(uint16_t));
        ctx->rank2_log_buf     = make_ro_buf(device, rank2_log,     rank2_log_len * sizeof(uint8_t));
        ctx->t_less_log_buf    = make_ro_buf(device, t_less_log,    t_less_log_len * sizeof(uint16_t));
        ctx->e1_cov0_log_buf   = make_ro_buf(device, e1_cov0_log,   e1_cov0_len * sizeof(uint32_t));
        ctx->e1_cov1_log_buf   = make_ro_buf(device, e1_cov1_log,   e1_cov1_len * sizeof(uint32_t));
        ctx->inv_deg_buf       = make_ro_buf(device, inv_deg_u16,   inv_deg_len * sizeof(uint16_t));
        ctx->wshift_cost_buf   = make_ro_buf(device, wshift_cost,   wshift_cost_len * sizeof(uint32_t));

        ctx->params_buf = [device newBufferWithLength:sizeof(HybridGpuParams) options:MTLResourceStorageModeShared];
        ctx->ctrl_buf   = [device newBufferWithLength:16 * sizeof(uint32_t) options:MTLResourceStorageModeShared];

        const char *dname = [[device name] UTF8String];
        snprintf(ctx->dev_name, sizeof(ctx->dev_name), "%s", dname ? dname : "Apple GPU");
        if (dev_name_out && dev_name_len > 0) {
            snprintf(dev_name_out, dev_name_len, "%s", ctx->dev_name);
        }
        if (ctx->debug) {
            fprintf(stderr,
                "HYBRID_GPUDBG dev=%s nw=%u dfs=%s(tgMem=%lu sgs=%u) lift=%s(tgMem=%lu sgs=%u)\n",
                ctx->dev_name, sel_nw,
                dfs_name, (unsigned long)dfs_pipe.staticThreadgroupMemoryLength, dfs_sgs_per_tg,
                lift_name, (unsigned long)lift_pipe.staticThreadgroupMemoryLength, lift_sgs_per_tg);
        }
        return (void *)ctx;
    }
}

int lr_hybrid_gpu_run_batch(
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
    @autoreleasepool {
        if (!ctx_ptr || !params || !stats_out || !ctrl_out) {
            write_err(err_buf, err_len, "invalid argument to lr_hybrid_gpu_run_batch");
            return -1;
        }
        LrHybridMetalCtx *ctx = (LrHybridMetalCtx *)ctx_ptr;
        memset(stats_out, 0, sizeof(HybridSgStats));
        memset(ctrl_out, 0, 16 * sizeof(uint32_t));
        if (tree_ptr_out) *tree_ptr_out = NULL;
        if (fallback_ptr_out) *fallback_ptr_out = NULL;
        if (ov_ptr_out) *ov_ptr_out = NULL;
        if (gpu_ms_out) *gpu_ms_out = 0.0;
        if (num_items == 0u) return 0;

        id<MTLDevice> dev = ctx->device;
        if ((size_t)num_items > ctx->items_cap) {
            size_t cap = (size_t)num_items < 4096u ? 4096u : (size_t)num_items * 2u;
            ctx->items_buf = [dev newBufferWithLength:cap * sizeof(HybridWorkItem) options:MTLResourceStorageModeShared];
            ctx->items_cap = cap;
        }
        if ((size_t)params->max_census > ctx->census_cap) {
            size_t cap = (size_t)params->max_census;
            ctx->census_buf = [dev newBufferWithLength:cap * sizeof(HybridCensusItem) options:MTLResourceStorageModePrivate];
            ctx->census_cap = cap;
        }
        if ((size_t)params->max_tree > ctx->tree_cap) {
            size_t cap = (size_t)params->max_tree;
            ctx->tree_buf = [dev newBufferWithLength:cap * sizeof(HybridLeaf) options:MTLResourceStorageModeShared];
            ctx->tree_cap = cap;
        }
        if ((size_t)params->max_fallback > ctx->fallback_cap) {
            size_t cap = (size_t)params->max_fallback;
            ctx->fallback_buf = [dev newBufferWithLength:cap * sizeof(HybridLeaf) options:MTLResourceStorageModeShared];
            ctx->fallback_cap = cap;
        }
        if ((size_t)params->max_overflow > ctx->ov_cap) {
            size_t cap = (size_t)params->max_overflow;
            ctx->ov_buf = [dev newBufferWithLength:cap * sizeof(HybridWorkItem) options:MTLResourceStorageModeShared];
            ctx->ov_cap = cap;
        }

        uint32_t needed_dfs_sgs = (num_items < ctx->max_dfs_sgs) ? num_items : ctx->max_dfs_sgs;
        uint32_t dfs_tgs = (needed_dfs_sgs + ctx->dfs_sgs_per_tg - 1u) / ctx->dfs_sgs_per_tg;
        if (dfs_tgs == 0u) dfs_tgs = 1u;
        uint32_t total_dfs_sgs = dfs_tgs * ctx->dfs_sgs_per_tg;

        if ((size_t)total_dfs_sgs > ctx->sg_stats_cap) {
            ctx->sg_stats_buf = [dev newBufferWithLength:(size_t)total_dfs_sgs * sizeof(HybridSgStats)
                                                 options:MTLResourceStorageModeShared];
            ctx->sg_stats_cap = (size_t)total_dfs_sgs;
        }
        if (!ctx->items_buf || !ctx->census_buf || !ctx->tree_buf || !ctx->fallback_buf
            || !ctx->ov_buf || !ctx->sg_stats_buf) {
            write_err(err_buf, err_len, "Metal buffer allocation failed");
            return -1;
        }

        memcpy([ctx->items_buf contents], items, (size_t)num_items * sizeof(HybridWorkItem));
        memcpy([ctx->params_buf contents], params, sizeof(HybridGpuParams));
        memset([ctx->ctrl_buf contents], 0, 16 * sizeof(uint32_t));
        memset([ctx->sg_stats_buf contents], 0, (size_t)total_dfs_sgs * sizeof(HybridSgStats));

        int profile_split = (getenv("LR_GPU_PROFILE") != NULL);
        if (profile_split) {
            id<MTLCommandBuffer> cmd1 = [ctx->queue commandBuffer];
            id<MTLComputeCommandEncoder> enc1 = [cmd1 computeCommandEncoder];
            [enc1 setComputePipelineState:ctx->dfs_pipe];
            [enc1 setBuffer:ctx->params_buf        offset:0 atIndex:0];
            [enc1 setBuffer:ctx->hankel_win_buf    offset:0 atIndex:1];
            [enc1 setBuffer:ctx->exp_tbl_buf       offset:0 atIndex:2];
            [enc1 setBuffer:ctx->r_less_log_buf    offset:0 atIndex:3];
            [enc1 setBuffer:ctx->root_rank_log_buf offset:0 atIndex:4];
            [enc1 setBuffer:ctx->rank1_log_buf     offset:0 atIndex:5];
            [enc1 setBuffer:ctx->s_less_log_buf    offset:0 atIndex:6];
            [enc1 setBuffer:ctx->rank2_log_buf     offset:0 atIndex:7];
            [enc1 setBuffer:ctx->t_less_log_buf    offset:0 atIndex:8];
            [enc1 setBuffer:ctx->inv_deg_buf       offset:0 atIndex:9];
            [enc1 setBuffer:ctx->items_buf         offset:0 atIndex:10];
            [enc1 setBuffer:ctx->ctrl_buf          offset:0 atIndex:11];
            [enc1 setBuffer:ctx->census_buf        offset:0 atIndex:12];
            [enc1 setBuffer:ctx->tree_buf          offset:0 atIndex:13];
            [enc1 setBuffer:ctx->fallback_buf      offset:0 atIndex:14];
            [enc1 setBuffer:ctx->ov_buf            offset:0 atIndex:15];
            [enc1 setBuffer:ctx->sg_stats_buf      offset:0 atIndex:16];
            [enc1 dispatchThreadgroups:MTLSizeMake(dfs_tgs, 1, 1)
                 threadsPerThreadgroup:MTLSizeMake(ctx->dfs_sgs_per_tg * 32u, 1, 1)];
            [enc1 endEncoding];
            [cmd1 commit];
            [cmd1 waitUntilCompleted];
            double t1 = ([cmd1 GPUEndTime] - [cmd1 GPUStartTime]) * 1000.0;

            uint32_t lift_tgs = (ctx->max_lift_sgs + ctx->lift_sgs_per_tg - 1u) / ctx->lift_sgs_per_tg;
            if (lift_tgs == 0u) lift_tgs = 1u;
            id<MTLCommandBuffer> cmd2 = [ctx->queue commandBuffer];
            id<MTLComputeCommandEncoder> enc2 = [cmd2 computeCommandEncoder];
            [enc2 setComputePipelineState:ctx->lift_pipe];
            [enc2 setBuffer:ctx->params_buf      offset:0 atIndex:0];
            [enc2 setBuffer:ctx->exp_tbl_buf     offset:0 atIndex:1];
            [enc2 setBuffer:ctx->e1_cov0_log_buf offset:0 atIndex:2];
            [enc2 setBuffer:ctx->e1_cov1_log_buf offset:0 atIndex:3];
            [enc2 setBuffer:ctx->wshift_cost_buf offset:0 atIndex:4];
            [enc2 setBuffer:ctx->census_buf      offset:0 atIndex:5];
            [enc2 setBuffer:ctx->ctrl_buf        offset:0 atIndex:6];
            [enc2 setBuffer:ctx->fallback_buf    offset:0 atIndex:7];
            [enc2 dispatchThreadgroups:MTLSizeMake(lift_tgs, 1, 1)
                 threadsPerThreadgroup:MTLSizeMake(ctx->lift_sgs_per_tg * 32u, 1, 1)];
            [enc2 endEncoding];
            [cmd2 commit];
            [cmd2 waitUntilCompleted];
            double t2 = ([cmd2 GPUEndTime] - [cmd2 GPUStartTime]) * 1000.0;
            const uint32_t *cp = (const uint32_t *)[ctx->ctrl_buf contents];
            fprintf(stderr, "  BATCH_PROF items=%u dfs_ms=%.2f lift_ms=%.2f cens=%u tree=%u ov=%u fb=%u trunc=%u\n",
                num_items, t1, t2, cp[1], cp[2], cp[3], cp[4], cp[5]);
            if (gpu_ms_out) *gpu_ms_out = ((t1 > 0.0) ? t1 : 0.0) + ((t2 > 0.0) ? t2 : 0.0);
        } else {
        id<MTLCommandBuffer> cmd = [ctx->queue commandBuffer];
        if (!cmd) {
            write_err(err_buf, err_len, "commandBuffer returned nil");
            return -1;
        }

        // Kernel 1: cov2 minimal-cover DFS + inline e=1 fast filter
        {
            id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder];
            [enc setComputePipelineState:ctx->dfs_pipe];
            [enc setBuffer:ctx->params_buf        offset:0 atIndex:0];
            [enc setBuffer:ctx->hankel_win_buf    offset:0 atIndex:1];
            [enc setBuffer:ctx->exp_tbl_buf       offset:0 atIndex:2];
            [enc setBuffer:ctx->r_less_log_buf    offset:0 atIndex:3];
            [enc setBuffer:ctx->root_rank_log_buf offset:0 atIndex:4];
            [enc setBuffer:ctx->rank1_log_buf     offset:0 atIndex:5];
            [enc setBuffer:ctx->s_less_log_buf    offset:0 atIndex:6];
            [enc setBuffer:ctx->rank2_log_buf     offset:0 atIndex:7];
            [enc setBuffer:ctx->t_less_log_buf    offset:0 atIndex:8];
            [enc setBuffer:ctx->inv_deg_buf       offset:0 atIndex:9];
            [enc setBuffer:ctx->items_buf         offset:0 atIndex:10];
            [enc setBuffer:ctx->ctrl_buf          offset:0 atIndex:11];
            [enc setBuffer:ctx->census_buf        offset:0 atIndex:12];
            [enc setBuffer:ctx->tree_buf          offset:0 atIndex:13];
            [enc setBuffer:ctx->fallback_buf      offset:0 atIndex:14];
            [enc setBuffer:ctx->ov_buf            offset:0 atIndex:15];
            [enc setBuffer:ctx->sg_stats_buf      offset:0 atIndex:16];

            MTLSize grid = MTLSizeMake(dfs_tgs, 1, 1);
            MTLSize tg   = MTLSizeMake(ctx->dfs_sgs_per_tg * 32u, 1, 1);
            [enc dispatchThreadgroups:grid threadsPerThreadgroup:tg];
            [enc endEncoding];
        }

        // Kernel 2: streaming |C| = n census lift (same command buffer, zero CPU roundtrip!)
        {
            uint32_t lift_tgs = (ctx->max_lift_sgs + ctx->lift_sgs_per_tg - 1u) / ctx->lift_sgs_per_tg;
            if (lift_tgs == 0u) lift_tgs = 1u;
            id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder];
            [enc setComputePipelineState:ctx->lift_pipe];
            [enc setBuffer:ctx->params_buf      offset:0 atIndex:0];
            [enc setBuffer:ctx->exp_tbl_buf     offset:0 atIndex:1];
            [enc setBuffer:ctx->e1_cov0_log_buf offset:0 atIndex:2];
            [enc setBuffer:ctx->e1_cov1_log_buf offset:0 atIndex:3];
            [enc setBuffer:ctx->wshift_cost_buf offset:0 atIndex:4];
            [enc setBuffer:ctx->census_buf      offset:0 atIndex:5];
            [enc setBuffer:ctx->ctrl_buf        offset:0 atIndex:6];
            [enc setBuffer:ctx->fallback_buf    offset:0 atIndex:7];

            MTLSize grid = MTLSizeMake(lift_tgs, 1, 1);
            MTLSize tg   = MTLSizeMake(ctx->lift_sgs_per_tg * 32u, 1, 1);
            [enc dispatchThreadgroups:grid threadsPerThreadgroup:tg];
            [enc endEncoding];
        }

        [cmd commit];
        [cmd waitUntilCompleted];
        if ([cmd status] != MTLCommandBufferStatusCompleted) {
            NSError *cerr = [cmd error];
            write_err(err_buf, err_len, cerr ? [[cerr localizedDescription] UTF8String] : "Metal command buffer failed");
            return -1;
        }
        if (gpu_ms_out) {
            double dt = ([cmd GPUEndTime] - [cmd GPUStartTime]) * 1000.0;
            *gpu_ms_out = (dt > 0.0) ? dt : 0.0;
        }
        }

        const uint32_t *ctrl = (const uint32_t *)[ctx->ctrl_buf contents];
        memcpy(ctrl_out, ctrl, 16 * sizeof(uint32_t));

        const HybridSgStats *sarr = (const HybridSgStats *)[ctx->sg_stats_buf contents];
        uint64_t h_lo = 0ULL, h_hi = 0ULL;
        for (uint32_t i = 0u; i < total_dfs_sgs; i++) {
            stats_out->cover_nodes           += sarr[i].cover_nodes;
            stats_out->l1_covers             += sarr[i].l1_covers;
            stats_out->census_covers         += sarr[i].census_covers;
            stats_out->census_e1_fast_killed += sarr[i].census_e1_fast_killed;
            stats_out->tree_covers           += sarr[i].tree_covers;
            uint64_t nlo = h_lo + sarr[i].l1_hash_lo;
            uint64_t carry = (nlo < h_lo) ? 1ULL : 0ULL;
            h_lo = nlo;
            h_hi = h_hi + sarr[i].l1_hash_hi + carry;
            for (uint32_t k = 0u; k < 25u; k++) {
                stats_out->size_hist[k] += sarr[i].size_hist[k];
            }
        }
        stats_out->l1_hash_lo = h_lo;
        stats_out->l1_hash_hi = h_hi;

        if (tree_ptr_out)     *tree_ptr_out     = (const HybridLeaf *)[ctx->tree_buf contents];
        if (fallback_ptr_out) *fallback_ptr_out = (const HybridLeaf *)[ctx->fallback_buf contents];
        if (ov_ptr_out)       *ov_ptr_out       = (const HybridWorkItem *)[ctx->ov_buf contents];
        return 0;
    }
}

void lr_hybrid_gpu_free(void *ctx_ptr) {
    @autoreleasepool {
        if (!ctx_ptr) return;
        LrHybridMetalCtx *ctx = (LrHybridMetalCtx *)ctx_ptr;
        ctx->hankel_win_buf = nil;
        ctx->exp_tbl_buf = nil;
        ctx->r_less_log_buf = nil;
        ctx->root_rank_log_buf = nil;
        ctx->rank1_log_buf = nil;
        ctx->s_less_log_buf = nil;
        ctx->rank2_log_buf = nil;
        ctx->t_less_log_buf = nil;
        ctx->e1_cov0_log_buf = nil;
        ctx->e1_cov1_log_buf = nil;
        ctx->inv_deg_buf = nil;
        ctx->wshift_cost_buf = nil;
        ctx->params_buf = nil;
        ctx->ctrl_buf = nil;
        ctx->items_buf = nil;
        ctx->census_buf = nil;
        ctx->tree_buf = nil;
        ctx->fallback_buf = nil;
        ctx->ov_buf = nil;
        ctx->sg_stats_buf = nil;
        ctx->dfs_pipe = nil;
        ctx->lift_pipe = nil;
        ctx->queue = nil;
        ctx->device = nil;
        free(ctx);
    }
}
