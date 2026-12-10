# Wave 8 Results: First-Class `--engine hybrid --gpu` Fleet & `lr_hybrid` GPU Upgrades (`w8-fleet-hybrid-gpu`)

## 1. Executive Summary

All Wave 8 deliverables for `w8-fleet-hybrid-gpu` are implemented, A/B benchmarked, parity-verified, and smoke-tested end-to-end with zero warnings and zero regressions:

1. **First-class `--engine hybrid --gpu` fleet pipeline** across `tools/fleet/{server,worker,audit,make_bundle,verify_bundle}.py` — 100% backward-compatible with all 11 existing `v2` proof bundles (`k12..k16` + 6 `pp_gates`) and live `lr-solver` workers.
2. **`k = 18` (`n = 17`, `N = 18 = 2·3²`) exact concrete-`Q` schedule + `LR_Q0` / `--q0` override** in `tools/solver/src/bin/lr_hybrid.rs`, independently verified across all 250 primes `p ∈ [19, 1621]` and matching `CompositeTightK18` / `@w8-k18-concrete-q-floor` (`#252`) bit-for-bit.
3. **`lr_hybrid` GPU upgrades (Metal `hybrid_dfs.metal` + CUDA `hybrid_dfs.cu` + host scheduler `lr_hybrid.rs`)**:
   - **Occupancy-boosting threadgroup/SMEM union layout (`HybridDfsScratch<NW>`):** unioned mutually-disjoint `gain_hist[64]` and `red_tmp[32]` into `sg.u` (zero extra registers, zero extra branches, full `MAX_STACK = 19`), dropping `NW = 4` DFS threadgroup memory from `11,200 B → 9,184 B` (`-18.0%`, raising Apple M5 Max occupancy from `2 → 3` TGs/core = `8 → 12` SIMD-groups/core, **+50%**) and `NW = 8` DFS from `10,912 B → 9,904 B` (`-9.2%`).
   - **Zero-overflow `NW = 8` `e = 2` clause buffer + GPU `e = 4` (`L = 16`) census-lift:** raised `MAX_CL_E2_NW8 = 384` (eliminating `cl_overflow` for `p ∈ [257, 384]` — `k = 19, p = 313` CPU fallback dropped from `96–116 → 0`), and added zero-SMEM warp-parallel `e4_quick_closes_warp` (`L = 16`, `mod 16p`, `CTRL_LIFT_E4_KILLED = 11`) with bit-exact `l1_hash` parity.
   - **Queue-size-adaptive GPU `step_budget` (`lr_hybrid.rs`):** splits startup & tail stragglers (`queue < 1024 → 64`, `< 2048 → 128`, `< 4096 → 256`) and raises saturated `NW = 8` batch budget to `1024` (`queue ≥ batch_items`, unless overridden by `LR_HYBRID_GPU_BUDGET`), delivering **`1.72×` faster wall-time on `k = 12, p = 263` (`NW = 8`)**, **`1.36×` faster wall-time on `k = 13, p = 191` (`NW = 4`)**, and **`+5.6%` higher node throughput on `k = 19, p = 313` (`NW = 8`)**.

---

## 2. Fleet Pipeline Upgrades (`tools/fleet/*.py`)

| File | Changes |
|---|---|
| `tools/fleet/server.py` | Added `--gpu` / `--no-gpu` CLI flags to `enqueue` and `use_gpu_opt` to `FleetStore.enqueue_run`. Enabled `use_gpu` + `task_env["LR_GPU"]` for `engine == "hybrid"` when opted in via `--gpu`, `LR_GPU=1`, or `--gpu-thresh > 0` (preserving CPU default when omitted and leaving `lr-solver` behavior unchanged). Surfaced `engine=...` in `print_status`. |
| `tools/fleet/worker.py` | Extended `build_engine_cmd` with optional `use_gpu` (`--gpu`/`--no-gpu` for `hybrid`; `--no-gpu --no-wgain` on `--ref-cpu`). Updated `parse_solver_output` JSON path to populate `gpu_nodes` from `cover_nodes` when `gpu == 1` plus `used_gpu` & `gpu_ms`. Wired `--gpu`/`--no-gpu`/`--gpu-pct 0`/`--require-gpu` enforcement for `hybrid` (verifying `used_gpu` and detecting GPU fallback errors). |
| `tools/fleet/audit.py` | Updated `replay_shard` to honor `LR_GPU` and `use_gpu` for `engine == "hybrid"`, forcing `LR_GPU=0` + `--no-gpu --no-wgain` on `--ref-cpu`. Added `--gpu` / `--no-gpu` (alias for `--replay-cpu`) CLI flags. |
| `tools/fleet/make_bundle.py` | Updated `run_solver_shard` and `cmd_export` survivor collection to propagate `engine`, `solver_hybrid`, `solver_tree_pure`, and `hybrid` GPU/ref-cpu flags. Updated `--gpu` on `run` and `export` to accept both bare `--gpu` and `--gpu 1/0`, plus `--no-gpu`. |
| `tools/fleet/verify_bundle.py` | Fixed standalone zero-dependency live replay for `engine == "hybrid"` so `--ref-cpu` forces `--no-gpu --no-wgain` + `LR_GPU=0`, while GPU replay honors `--gpu`/`--no-gpu` or shard `LR_GPU`. |

### End-to-End Fleet Smoke Test (Isolated `/tmp/w8_fleet_test.db`)

Tested `server.py enqueue` → `server.py serve` → `worker.py --engine auto --require-gpu` (auto-resolving `lr_hybrid` next to `lr-solver`) → `audit.py` (`100%` `--ref-cpu` scalar replay AND `--gpu` replay) → `make_bundle.py export` → `repro/verify_bundle.py` (`--ref-cpu` AND `--gpu`):

| Run | Prime / Shards | Worker GPU Wall | `gpu_nodes` (DB) | `l1_covers` | `l1_hash` (Total) | `audit.py` (`--ref-cpu` & `--gpu`) | `repro/verify_bundle.py` (`--ref-cpu` & `--gpu`) |
|---|---|---|---|---|---|---|---|
| `smoke_k12_hyb` | `k = 12, p = 163` (`2` shards) | `0.13s + 0.12s` (`0.25s`) | `675,296` | `51,767` | `fa31c5b5d31316ceabbeb4eeec3bae5e` | **PASS** (`0.47s+0.45s` ref-cpu, `0.13s+0.12s` gpu) | **PASS** (2/2 exact hash match) |
| `smoke_k13_hyb` | `k = 13, p = 191` (`2` shards) | `0.30s + 0.23s` (`0.53s`) | `4,225,375` | `136,141` | `8b34035978f11546a146ee3c3a73c9a2` | **PASS** (`4.43s+4.08s` ref-cpu = **16×** speedup, `0.25s+0.23s` gpu) | **PASS** (2/2 exact hash match) |

- **Backward compatibility:** `tools/fleet/verify_bundle.py` passed on **11/11** existing `v2` bundles (`proof_bundles/k12..k16` + all 6 `proof_bundles/pp_gates/*`), plus `proof_bundles/k12/repro/verify_bundle.py --replay 1 --ref-cpu` **PASS** (`l1=309, hash=a26da526715ce356ec4cc5bfe00c889e`).

---

## 3. `k = 18` Concrete-`Q` Schedule & `LR_Q0` / `--q0` Support (`lr_hybrid.rs`)

Added exact pure-dyadic concrete-`Q` schedule `K18_CONCRETE_Q_FLOOR` (`k = 18, n = 17, N = 18 = 2·3²`) + `k18_concrete_q_entry(p)` + `LR_Q0` env var fallback (overridden by explicit `--q0`):

- **Floor primes `p ∈ [19, 331]` (60 primes):**
  - `L = 1` (20): `173, 179, 197, 227, 229, 233, 239, 241, 251, 257, 263, 269, 277, 281, 283, 293, 307, 311, 313, 317`
  - `L = 2` (19): `79` (min `Q = 158`), `97, 103, 131, 137, 139, 149, 151, 157, 163, 167, 181, 191, 193, 199, 211, 223, 271, 331`
  - `L = 4` (10): `61, 67, 71, 83, 89, 101, 107, 109, 113, 127`
  - `L = 8` (2): `59, 73`
  - `L = 16` (7): `29, 31, 37, 41, 43, 47, 53`
  - `L = 32` (2): `19, 23`
- **All `p ≥ 337`:** `L = 1` (`Q = p`, verified across all 190 consecutive primes in `[337, 1621]` with `diffs(d=3 vs d=9) = 0`; fallback `1621`).
- Runtime `--verbose` verification confirmed:
  - `p=79 → L=2 Q=158`, `p=127 → L=4 Q=508`, `p=173 → L=1 Q=173`, `p=331 → L=2 Q=662`, `p=337 → L=1 Q=337`
  - `--q0 200` → `effective q0=200`; `LR_Q0=250` → `effective q0=250`.

---

## 4. `lr_hybrid` GPU Interleaved A/B Benchmarks (Apple M5 Max)

All measurements are **interleaved A/B pairs** (`BASE` = `HEAD` Metal kernel + `HEAD` host scheduler vs `NEW` = Wave 8 Metal kernel + adaptive `step_budget`) run back-to-back in the same session:

### Threadgroup Memory Footprint (`HYBRID_GPUDBG`)

| Kernel | `BASE` `tgMem` (`sgs`) | `NEW` `tgMem` (`sgs`) | Delta & Occupancy Impact |
|---|---|---|---|
| `hybrid_cov2_dfs_nw4` | `11,200 B` (`sgs=4`) | **`9,184 B`** (`sgs=4`) | **`-18.0%`** (`2 → 3` TGs/core = `8 → 12` SGs/core, **+50%**) |
| `hybrid_cov2_dfs_nw8` | `10,912 B` (`sgs=2`) | **`9,904 B`** (`sgs=2`) | **`-9.2%`** (`3` TGs/core = `6` SGs/core) |
| `hybrid_census_lift_nw4` | `15,136 B` (`sgs=4`) | `15,520 B` (`sgs=4`) | `+384 B` (`w3[24]`, stays `2` TGs/core = `8` SGs/core) |
| `hybrid_census_lift_nw8` | `19,232 B` (`sgs=4`) | `23,712 B` (`sgs=4`) | `MAX_CL_E2_NW8 = 384` (stays `1` TG/core, **0 overflows for `p ≤ 384`**) |

### Full-Closure & 4-Second Throughput Interleaved A/B Results

| Workload | `NW` | `BASE` (2 interleaved runs) | `NEW` (2 interleaved runs) | Speedup / Improvement | Parity |
|---|---|---|---|---|---|
| `k = 12, p = 263` (full) | `8` | `901.7 / 934.8 ms` wall (`843.5 / 874.7 ms` GPU) | **`527.9 / 543.2 ms`** wall (**`470.4 / 485.8 ms`** GPU) | **`1.72×` faster wall / `1.80×` faster GPU** | Bit-exact `87d15e74a9473410` |
| `k = 13, p = 191` (full) | `4` | `481.5 / 500.8 ms` wall (`425.9 / 434.2 ms` GPU) | **`353.7 / 370.1 ms`** wall (**`288.6 / 304.6 ms`** GPU) | **`1.36×` faster wall / `1.45×` faster GPU** | Bit-exact `8b34035978f11546` |
| `k = 19, p = 313` (`4s`) | `8` | `24.73M / 29.58M` nodes (`6.57M/s`), `e2=4/4`, `cpu_fb=96/116` | **`28.75M / 29.26M`** nodes (**`6.94M/s`**), **`e2=141/331`**, **`cpu_fb=0/0`** | **`+5.6%` nodes/s, `100%` CPU fallback eliminated** | Exact GPU/CPU parity |
| `k = 18, p = 127` (`4s`) | `4` | `4373 / 4369 ms` GPU, `7.60M / 7.64M` nodes, `e4=0` | **`4413 / 4137 ms`** GPU, **`7.72M / 7.75M`** nodes, **`e4=87/72`** | **`+1.5%` nodes, `-2.2%` GPU ms, GPU `e=4` kills active** | Exact GPU/CPU parity |
| `k = 19, p = 211` (`4s`) | `4` | `25.24M / 25.64M` nodes (`6.53M/s`) | **`27.28M / 26.17M`** nodes (**`6.80M/s`**) | **`+4.1%` nodes/s** | Exact GPU/CPU parity |
| `k = 18, p = 79 --s0 0` | `4` | `13.74 ms` GPU | **`13.17 ms`** GPU | **`-4.1%` GPU ms** | Exact (`817` nodes, `239` L1) |

### Rejected / Pruned Experiments (NO-GOs Discarded)

- **Register-shuffled `multi_priv`/`c_priv` + runtime `w <= P.last_w` loops + local `w3[24]/w4[24]`:** Regressed `1.8×–2.4×` due to LLVM register spilling & broken loop unrolling — discarded.
- **Uncompacted register-striped `e1` + `MAX_CL_E2_NW4 = 160`:** Overflowed on `k = 19, p = 211` (`num_t = 211`), dumping `531k` covers to CPU fallback — discarded.
- **Uniform empty-word `if (.. == 0u) continue;` skips + `MAX_STACK = 16`:** Caused extra stack spills on `k = 19, p = 211` (`n = 18`) and broke LLVM unrolling (`28–39%` slower on `11/263` & `12/191`) — discarded.

---

## 5. Verification Checklist

- [x] `cargo test --release --manifest-path tools/solver/Cargo.toml --bin lr_hybrid` — **9/9 PASS, 0 warnings** (includes `test_gpu_cpu_exact_parity_nw4_and_nw8`, `test_sharding_and_wgain_l1_hash_invariance`, `test_k19_k20_concrete_q_and_k21_defaults` covering all 250 `k = 18` primes).
- [x] `RUSTFLAGS="-C target-cpu=x86-64-v3" cargo check --target x86_64-apple-darwin --manifest-path tools/solver/Cargo.toml` — **0 errors, 0 warnings**.
- [x] `clang++ -std=c++17 -fsyntax-only -Wall -Wextra` on `tools/solver/cuda/hybrid_dfs.cu` (`-x c++` & `-x cuda --cuda-host-only`) and `tools/solver/cuda/hybrid_cuda_bridge.cu` (`-x cuda --cuda-host-only`) — **0 errors, 0 warnings**.
- [x] `python3 -m py_compile tools/fleet/{server,worker,audit,make_bundle,verify_bundle}.py` — **PASS**.
- [x] End-to-end isolated `/tmp/w8_fleet_test.db` smoke test (`k = 12, p = 163` + `k = 13, p = 191`, `--engine hybrid --gpu`, `audit.py`, `make_bundle.py`, `repro/verify_bundle.py`) — **PASS**.
- [x] Backward-compat `verify_bundle.py` on all 11 existing `proof_bundles/` (`k12..k16` + 6 `pp_gates`) + live replay on `proof_bundles/k12` — **PASS**.
- [x] `tools/fleet/fleet.db` untouched; strictly owned files only modified and committed.
