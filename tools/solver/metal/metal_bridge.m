#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct {
    uint32_t n;
    uint32_t half_p;
    uint32_t nw32;
    uint32_t cov_nw32;
    uint32_t unit_prop;
    uint32_t use_wgain;
    uint32_t use_branch4;
    uint32_t step_budget;
    uint32_t max_leaves;
    uint32_t max_overflow;
    uint32_t num_items;
    uint32_t _pad;
} GpuParams;

typedef struct {
    uint32_t covered[16];
    uint32_t forb[16];
    uint16_t acc[24];
    uint16_t rem;
    uint16_t depth;
    uint16_t branch_t;
    uint16_t cand_pos;
} GpuWorkItem;

typedef struct {
    uint16_t acc[24];
} GpuLeaf;

typedef struct {
    uint64_t nodes;
    uint64_t prunes;
} GpuSgStats;

typedef struct {
    id<MTLDevice> device;
    id<MTLCommandQueue> queue;
    id<MTLComputePipelineState> pipeline;
    id<MTLBuffer> masks_buf;
    id<MTLBuffer> coverer_bits_buf;
    id<MTLBuffer> coverers_flat_buf;
    id<MTLBuffer> coverers_off_buf;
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
    pthread_mutex_t lock;
    char dev_name[128];
} LrMetalCtx;

static void write_err(char *buf, size_t len, const char *msg) {
    if (buf && len > 0) {
        snprintf(buf, len, "%s", msg ? msg : "unknown error");
    }
}

void *lr_metal_init(
    const char *msl_source,
    const uint32_t *masks,
    size_t masks_len,
    const uint32_t *coverer_bits,
    size_t coverer_bits_len,
    const uint16_t *coverers_flat,
    size_t coverers_flat_len,
    const uint32_t *coverers_off,
    size_t coverers_off_len,
    char *err_buf,
    size_t err_len,
    char *dev_name_out,
    size_t dev_name_len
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
        NSString *src = [NSString stringWithUTF8String:msl_source];
        MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
        NSError *err = nil;
        id<MTLLibrary> lib = [device newLibraryWithSource:src options:opts error:&err];
        if (!lib) {
            write_err(err_buf, err_len, err ? [[err localizedDescription] UTF8String] : "MSL compile error");
            return NULL;
        }
        id<MTLFunction> fn = [lib newFunctionWithName:@"cover_dfs_simd_kernel"];
        if (!fn) {
            write_err(err_buf, err_len, "cover_dfs_simd_kernel not found in MSL library");
            return NULL;
        }
        id<MTLComputePipelineState> pipeline = [device newComputePipelineStateWithFunction:fn error:&err];
        if (!pipeline) {
            write_err(err_buf, err_len, err ? [[err localizedDescription] UTF8String] : "pipeline build error");
            return NULL;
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

        LrMetalCtx *ctx = (LrMetalCtx *)calloc(1, sizeof(LrMetalCtx));
        ctx->device = device;
        ctx->queue = queue;
        ctx->pipeline = pipeline;
        ctx->masks_buf = masks_buf;
        ctx->coverer_bits_buf = cov_bits_buf;
        ctx->coverers_flat_buf = flat_buf;
        ctx->coverers_off_buf = off_buf;
        ctx->params_buf = [device newBufferWithLength:sizeof(GpuParams) options:MTLResourceStorageModeShared];
        ctx->ctrl_buf = [device newBufferWithLength:8 * sizeof(uint32_t) options:MTLResourceStorageModeShared];
        pthread_mutex_init(&ctx->lock, NULL);

        const char *dname = [[device name] UTF8String];
        snprintf(ctx->dev_name, sizeof(ctx->dev_name), "%s", dname ? dname : "Apple GPU");
        if (dev_name_out && dev_name_len > 0) {
            snprintf(dev_name_out, dev_name_len, "%s", ctx->dev_name);
        }
        return (void *)ctx;
    }
}

int lr_metal_run_batch(
    void *ctx_ptr,
    const GpuParams *params_in,
    const GpuWorkItem *items,
    uint32_t num_items,
    GpuWorkItem *overflow_out,
    uint32_t max_overflow,
    uint32_t *out_overflow_cnt,
    GpuLeaf *leaves_out,
    uint32_t max_leaves,
    uint32_t *out_leaf_cnt,
    uint64_t *out_nodes,
    uint64_t *out_prunes,
    char *err_buf,
    size_t err_len
) {
    @autoreleasepool {
        if (!ctx_ptr || num_items == 0) {
            *out_overflow_cnt = 0;
            *out_leaf_cnt = 0;
            *out_nodes = 0;
            *out_prunes = 0;
            return 0;
        }
        LrMetalCtx *ctx = (LrMetalCtx *)ctx_ptr;
        pthread_mutex_lock(&ctx->lock);
        id<MTLDevice> dev = ctx->device;

        GpuParams params = *params_in;
        params.max_leaves = max_leaves;
        params.max_overflow = max_overflow;
        params.num_items = num_items;
        memcpy([ctx->params_buf contents], &params, sizeof(GpuParams));

        const uint32_t sgs_per_tg = 2;
        const uint32_t threads_per_tg = sgs_per_tg * 32;
        uint32_t max_sgs = 4096;
        uint32_t needed_sgs = num_items < max_sgs ? num_items : max_sgs;
        uint32_t num_tgs = (needed_sgs + sgs_per_tg - 1) / sgs_per_tg;
        if (num_tgs == 0) num_tgs = 1;
        uint32_t total_sgs = num_tgs * sgs_per_tg;

        if (num_items > ctx->items_cap) {
            size_t new_cap = num_items < 4096 ? 4096 : (size_t)num_items * 2;
            ctx->items_buf = [dev newBufferWithLength:new_cap * sizeof(GpuWorkItem) options:MTLResourceStorageModeShared];
            ctx->items_cap = new_cap;
        }
        memcpy([ctx->items_buf contents], items, (size_t)num_items * sizeof(GpuWorkItem));

        size_t req_ov = max_overflow > 0 ? max_overflow : 1;
        if (req_ov > ctx->ov_cap) {
            ctx->ov_buf = [dev newBufferWithLength:req_ov * sizeof(GpuWorkItem) options:MTLResourceStorageModeShared];
            ctx->ov_cap = req_ov;
        }

        size_t req_leaves = max_leaves > 0 ? max_leaves : 1;
        if (req_leaves > ctx->leaves_cap) {
            ctx->leaves_buf = [dev newBufferWithLength:req_leaves * sizeof(GpuLeaf) options:MTLResourceStorageModeShared];
            ctx->leaves_cap = req_leaves;
        }

        if (total_sgs > ctx->sg_stats_cap) {
            ctx->sg_stats_buf = [dev newBufferWithLength:(size_t)total_sgs * sizeof(GpuSgStats) options:MTLResourceStorageModeShared];
            ctx->sg_stats_cap = total_sgs;
        }

        memset([ctx->ctrl_buf contents], 0, 8 * sizeof(uint32_t));
        memset([ctx->sg_stats_buf contents], 0, (size_t)total_sgs * sizeof(GpuSgStats));

        id<MTLCommandBuffer> cmd = [ctx->queue commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder];
        [enc setComputePipelineState:ctx->pipeline];
        [enc setBuffer:ctx->params_buf offset:0 atIndex:0];
        [enc setBuffer:ctx->masks_buf offset:0 atIndex:1];
        [enc setBuffer:ctx->coverer_bits_buf offset:0 atIndex:2];
        [enc setBuffer:ctx->coverers_flat_buf offset:0 atIndex:3];
        [enc setBuffer:ctx->coverers_off_buf offset:0 atIndex:4];
        [enc setBuffer:ctx->items_buf offset:0 atIndex:5];
        [enc setBuffer:ctx->ov_buf offset:0 atIndex:6];
        [enc setBuffer:ctx->leaves_buf offset:0 atIndex:7];
        [enc setBuffer:ctx->ctrl_buf offset:0 atIndex:8];
        [enc setBuffer:ctx->sg_stats_buf offset:0 atIndex:9];

        MTLSize tg_size = MTLSizeMake(threads_per_tg, 1, 1);
        MTLSize grid_size = MTLSizeMake(num_tgs, 1, 1);
        [enc dispatchThreadgroups:grid_size threadsPerThreadgroup:tg_size];
        [enc endEncoding];
        [cmd commit];
        [cmd waitUntilCompleted];

        if ([cmd status] != MTLCommandBufferStatusCompleted) {
            NSError *cerr = [cmd error];
            write_err(err_buf, err_len, cerr ? [[cerr localizedDescription] UTF8String] : "GPU command buffer failed");
            pthread_mutex_unlock(&ctx->lock);
            return -1;
        }

        const uint32_t *ctrl = (const uint32_t *)[ctx->ctrl_buf contents];
        uint32_t raw_leaves = ctrl[1];
        uint32_t raw_ov = ctrl[2];
        uint32_t cl_leaves = raw_leaves < max_leaves ? raw_leaves : max_leaves;
        uint32_t cl_ov = raw_ov < max_overflow ? raw_ov : max_overflow;
        if (cl_leaves > 0 && leaves_out) {
            memcpy(leaves_out, [ctx->leaves_buf contents], (size_t)cl_leaves * sizeof(GpuLeaf));
        }
        if (cl_ov > 0 && overflow_out) {
            memcpy(overflow_out, [ctx->ov_buf contents], (size_t)cl_ov * sizeof(GpuWorkItem));
        }
        *out_leaf_cnt = cl_leaves;
        *out_overflow_cnt = cl_ov;

        const GpuSgStats *sgs = (const GpuSgStats *)[ctx->sg_stats_buf contents];
        uint64_t sum_nodes = 0;
        uint64_t sum_prunes = 0;
        for (uint32_t i = 0; i < total_sgs; i++) {
            sum_nodes += sgs[i].nodes;
            sum_prunes += sgs[i].prunes;
        }
        *out_nodes = sum_nodes;
        *out_prunes = sum_prunes;
        pthread_mutex_unlock(&ctx->lock);
        return 0;
    }
}

void lr_metal_destroy(void *ctx_ptr) {
    @autoreleasepool {
        if (ctx_ptr) {
            LrMetalCtx *ctx = (LrMetalCtx *)ctx_ptr;
            pthread_mutex_destroy(&ctx->lock);
            free(ctx);
        }
    }
}
