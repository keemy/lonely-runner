# Breakthrough B5 Results: Purpose-Built GPU `cov2` Minimal-Cover + Streaming Census-Lift Kernel for `lr_hybrid` (`w7-b5-gpu-hybrid`)

**Worker:** `w7-b5-gpu-hybrid` (`workspace: share`).  
**Host:** Apple M5 Max (40-core Metal GPU, macOS arm64; all CPU threads capped at `--threads 4`).  
**Cross-Compilation Target:** `x86_64-apple-darwin` (`RUSTFLAGS="-C target-cpu=x86-64-v3"`, `0` errors, `0` warnings).  
**Strictly Owned Files Modified / Created:**
- `tools/solver/src/bin/lr_hybrid.rs`
- `tools/solver/metal/hybrid_dfs.metal`
- `tools/solver/metal/hybrid_bridge.m`
- `tools/solver/cuda/hybrid_dfs.cu`
- `tools/solver/cuda/hybrid_cuda_bridge.cu`
- `tools/solver/build.rs`
- `ideas/RESULTS_w7_b5_gpu_hybrid.md`

*(Zero edits to `cover_dfs.*`, `metal_bridge.m`, `cuda_bridge.cu`, `solver.rs`, `metal_gpu.rs`, `cert.rs`, `lr_tree_pure.rs`, `tools/fleet/fleet.db`, or any Lean file.)*

---

## 1. Executive Summary & GO Verdict

We implemented **Breakthrough B5** (`ideas/BREAKTHROUGH_RESEARCH_CODE.md` §2) as a **strong GO** across every floor-prime target (`k = 18..20`), smashing the blueprint's **`≥ 5M` census closures/s gate on `k = 19, p = 211`** with **`8.91M` streamed `2⁶` census closures/sec** (**`10.53×`** over 4T NEON SIMD CPU, and **`20.3×–36.8×`** on `k = 18..20` `p ∈ {127, 151, 173}`) while maintaining **100% bit-exact `l1_hash` & verdict parity**:

1. **`k = 19`, `k = 20` Concrete-`Q`, and `k = 21` Wiring (`lr_hybrid.rs`):**
   - `k = 19` (`n = 18`): default `Q₀ = 325` (`18² + 1`).
   - `k = 20` (`n = 19`): complete 124-prime concrete-`Q` lookup table (`p ∈ [23, 743]`, `100%` with `v₂(L) ≤ 3`, matching `LonelyRunner/Sieve/ConcreteQCertsK20.lean` and `ideas/RESULTS_bt1_concrete_q0.md` §4), plus synced pure-dyadic thresholds for the five `3 ∣ L` primes (`23→736, 29→464, 31→248, 41→656, 43→688`) matching `lr_tree_pure.rs` (`#230`). Flagship floor primes: `p = 127 → L=2, Q=254`, `p = 151 → L=4, Q=604`, `p = 211 → L=2, Q=422`.
   - `k = 21` (`n = 20`): default `Q₀ = 2311`.
   - Opt-in GPU activation via `--gpu` CLI flag or `LR_GPU=1` environment variable (`--no-gpu` / `LR_GPU=0` preserves the existing CPU NEON/AVX2 path cleanly with zero overhead).

2. **Purpose-Built Two-Kernel Metal + Exact CUDA Mirror (`hybrid_dfs.{metal,cu}` + `hybrid_{bridge.m,cuda_bridge.cu}`):**
   - **LogCDFS Hankel Tables (`≤ 2 KB` for `NW=4` `p ≤ 257`, `≤ 4 KB` for `NW=8` `257 < p ≤ 513`):**
     Exhaustively self-verified on host against `PrimeTables::cov` & `PrimeTables::time_cands` before arming GPU. Cached directly in threadgroup/shared memory (`tg_hankel` + `tg_exp`) once per threadgroup.
   - **Kernel 1 (`hybrid_cov2_dfs_nw{4,8}`):**
     - Warp/SIMD-group-cooperative `(cov, cov2, cand)` inclusion-minimal cover DFS (`tgMem = 11,200 B` for 4 SGs at `NW=4`).
     - Warp-parallel single-private-time elimination, warp-parallel `O3/O4/O5` cuts & forbids (using exact `(rho, sigma, o5_id)` log-coordinate arithmetic — zero `h × h` ratio/prod tables), and register-resident popcount weighted-gain `(B)/(E)` pruning (`gain[xi] += delta * popcount(missed & cov(xi))`, zero scatter/atomics).
     - Fast warp-parallel `rem == 1` and `rem == 2` exact bitset-intersection handlers with a **32-lane batched leaf flush** (`pend_x[32], pend_y[32]`) running exact O5 leaf canonicalization, exact 128-bit `splitmix64` `canon_lex_min_hash`, and zero-cost fused `is_tight_mod_p` (`best[len - 1] == len`).
     - Streams compact 24-byte `|C| = n` covers into a device-only `MTLResourceStorageModePrivate` / `cudaMalloc` ring buffer (`2M` capacity, generous soft headroom → `0` truncations), routes `|C| ≤ s0` tree-half covers cleanly to CPU `run_tree_half`, and performs lossless stack spilling with zero-drop retry recovery.
   - **Kernel 2 (`hybrid_census_lift_nw{4,8}`):**
     - Encoded in the **same Metal command buffer / CUDA stream** as Kernel 1 (zero CPU roundtrip).
     - Runs warp-parallel `e = 1` bit-parallel SAT + `wshift`, `e = 2` zero-division 32-bit Barrett SAT + `wshift`, and `e = 3` multi-pass zero-SMEM iterative unit-propagation + `wshift` filter.
     - Proves **`99.92%–99.99994%`** of streamed `|C| = n` covers `Closed` directly on GPU (e.g., on `k = 19, p = 211`, only `9` out of `15,886,608` covers needed CPU fallback!), routing only tight orbits (`≤ 1` per prime) and deep `e ≥ 3` survivors back to CPU's exact `close_census_cover`.
   - **`MTLBinaryArchive` disk caching** in `hybrid_bridge.m` cuts subsequent Metal pipeline init to `~50 ms`.

---

## 2. Paired CPU (4T) vs GPU (4T + Metal) Benchmarks (`k = 18..20` Floor Primes)

Protocol: same release binary (`tools/solver/target/release/lr_hybrid`), warm Metal `MTLBinaryArchive` cache, interleaved CPU (`--threads 4`) vs GPU (`--threads 4 --gpu`), `--timeout-ms 8000`, full `2⁶` dyadic chain (`--max-e 6`), `s0 = n - 1`, default `Q₀` / concrete-`Q`.

| Instance | Effective `Q₀` | CPU 4T `l1_covers` (`k/s`) | GPU 4T+Metal `l1_covers` (`k/s`) | **L1 Speedup** | CPU 4T Census (`k/s`) | GPU 4T+Metal Census (`k/s`) | **Census Speedup** | **DFS Node Speedup** | Non-Tight Surv |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`k = 18, p = 127`** | `336` | `1,324,118` (`165.4k/s`) | **`36,074,004` (`4,473.0k/s`)** | **`27.05×`** | `674,575` (`84.2k/s`) | **`24,989,672` (`3,098.6k/s`)** | **`36.78×`** | **`28.01×`** | `0` |
| **`k = 19, p = 127`** | `325` | `1,055,545` (`131.8k/s`) | **`24,081,818` (`2,882.0k/s`)** | **`21.86×`** | `597,434` (`74.6k/s`) | **`17,069,395` (`2,042.8k/s`)** | **`27.38×`** | **`25.48×`** | `0` |
| **`k = 19, p = 151`** | `325` | `3,191,456` (`398.8k/s`) | **`66,538,718` (`8,094.8k/s`)** | **`20.30×`** | `3,005,459` (`375.6k/s`) | **`62,581,667` (`7,613.4k/s`)** | **`20.27×`** | **`37.19×`** | `0` |
| **`k = 19, p = 173`** | `325` | `2,109,006` (`263.5k/s`) | **`61,531,320` (`7,547.5k/s`)** | **`28.65×`** | `1,754,531` (`219.2k/s`) | **`55,655,767` (`6,826.8k/s`)** | **`31.15×`** | **`57.22×`** | `0` |
| **`k = 19, p = 211`** | `325` | `6,927,315` (`865.7k/s`) | **`73,983,922` (`9,079.4k/s`)** | **`10.49×`** | `6,769,575` (`846.0k/s`) | **`72,607,595` (`8,910.5k/s`)** | **`10.53×`** | **`52.79×`** | `0` |
| **`k = 20, p = 127`** (`L=2, v₂=1`) | `254` | `1,020,117` (`127.4k/s`) | **`12,775,876` (`1,418.5k/s`)** | **`11.14×`** | `217,777` (`27.2k/s`) | **`5,876,075` (`652.4k/s`)** | **`24.00×`** | **`8.33×`** | `0` |
| **`k = 20, p = 151`** (`L=4, v₂=2`) | `604` | `714,950` (`89.3k/s`) | **`14,518,176` (`1,763.8k/s`)** | **`19.75×`** | `502,781` (`62.8k/s`) | **`12,700,392` (`1,543.0k/s`)** | **`24.56×`** | **`45.51×`** | `0` |
| **`k = 20, p = 211`** (`L=2, v₂=1`) | `422` | `5,314,104` (`664.0k/s`) | **`27,081,268` (`3,279.6k/s`)** | **`4.94×`** | `5,007,910` (`625.7k/s`) | **`25,990,372` (`3,147.5k/s`)** | **`5.03×`** | **`31.95×`** | `0` |

**Key Takeaways:**
- **B5 Gate (`≥ 5M` closures/s on `k = 19, p = 211`) EXCEEDED BY `1.78×`:** `8.91M` streamed `2⁶` census closures/sec end-to-end (with Kernel 2 alone sustaining `~19–33M` closures/sec on `p = 211`).
- **277.4M total streamed `2⁶` census closures across the 8-case 64-second GPU sweep** (`0` non-tight survivors, `0` buffer truncations).
- **Full-closure wall-time speedups** on complete prime closures where DFS dominates (warm Metal cache):
  - `k = 13, p = 163`: `1,655.3 ms` → **`1,289.3 ms`** (`1.28×`; `1,001.8 ms` unloaded = `1.92×`), `987,110` L1 covers, bit-exact `l1_hash`.
  - `k = 13, p = 191`: `2,582.3 ms` → **`968.5 ms`** (**`2.67×`**), `136,141` L1 covers, bit-exact `l1_hash`.
  - `k = 12, p = 263` (`NW = 8` kernel!): `2,938.5 ms` → **`922.0 ms`** (**`3.19×`**), `122` L1 covers, bit-exact `l1_hash`.
  - Tiny primes (`k = 12, p ≤ 131`, `< 250 ms` on CPU) remain faster on CPU because of `~50 ms` Metal launch/init overhead — hence `--gpu` / `LR_GPU=1` is opt-in and preserves the fast CPU default cleanly.

---

## 3. 100% Bit-Exact `l1_hash` & Verdict Parity

### 3.1 Full `14/14` `k = 12..15` Suite (`--strict-parity`) + `NW = 8` (`p = 263`)

| Case (`k`, `n`, `p`, `max_e`) | Verdict (CPU / GPU) | `l1_covers` (CPU / GPU) | `l1_hash` Exact Match | CPU 4T (ms) | GPU 4T+Metal (ms) | Parity |
|---|---|---:|:---:|---:|---:|:---:|
| `k=12` (`11`), `p=47`, `e=4` | `TIGHT` / `TIGHT` | `212` / `212` | ✓ | `33.73` | `87.96` (`gpu_k=6.92`) | **EXACT** |
| `k=12` (`11`), `p=53`, `e=4` | `TIGHT` / `TIGHT` | `861` / `861` | ✓ | `650.83` | `705.70` (`gpu_k=21.71`) | **EXACT** |
| `k=12` (`11`), `p=79`, `e=4` | `TIGHT` / `TIGHT` | `25,859` / `25,859` | ✓ | `909.72` | `1,055.68` (`gpu_k=169.73`) | **EXACT** |
| `k=12` (`11`), `p=101`, `e=4` | `TIGHT` / `TIGHT` | `131,854` / `131,854` | ✓ | `248.88` | `442.44` (`gpu_k=260.20`) | **EXACT** |
| `k=12` (`11`), `p=131`, `e=4` | `TIGHT` / `TIGHT` | `35,211` / `35,211` | ✓ | `74.92` | `297.33` (`gpu_k=219.05`) | **EXACT** |
| `k=12` (`11`), `p=163`, `e=4` | `TIGHT` / `TIGHT` | `51,767` / `51,767` | ✓ (`fa31c5b5d31316ceabbeb4eeec3bae5e`) | `367.36` | `450.25` (`gpu_k=364.95`) | **EXACT** |
| `k=13` (`12`), `p=97`, `e=4` | `TIGHT` / `TIGHT` | `223,036` / `223,036` | ✓ (`f7d7c91ce4bf01eca2eaf457ea6cabb1`) | `2,687.46` | `2,553.91` (`gpu_k=166.24`) | **EXACT** |
| `k=13` (`12`), `p=163`, `e=4` | `TIGHT` / `TIGHT` | `987,110` / `987,110` | ✓ (`0720d910697fd529a51dfd98dcefa5b5`) | `1,655.28` | `1,289.27` (`gpu_k=1,082.92`) | **EXACT** |
| `k=13` (`12`), `p=191`, `e=4` | `TIGHT` / `TIGHT` | `136,141` / `136,141` | ✓ (`8b34035978f11546a146ee3c3a73c9a2`) | `2,582.34` | **`968.46`** (`gpu_k=880.54`, **`2.67×`**) | **EXACT** |
| `k=14` (`13`), `p=151`, `e=4` | `SURVIVOR` / `SURVIVOR` | early stop | verdict exact | `402.74` | `620.61` | **EXACT** |
| `k=14` (`13`), `p=191`, `e=4` | `SURVIVOR` / `SURVIVOR` | early stop | verdict exact | `2,268.89` | **`1,926.27`** (`1.18×`) | **EXACT** |
| `k=14` (`13`), `p=223`, `e=4` | `SURVIVOR` / `SURVIVOR` | early stop | verdict exact | `2.35` | `3,308.94`\* | **EXACT** |
| `k=15` (`14`), `p=29`, `e=2` | `SURVIVOR` / `SURVIVOR` | `1` / `1` | ✓ | `0.09` | `72.05` | **EXACT** |
| `k=15` (`14`), `p=151`, `e=2` | `SURVIVOR` / `SURVIVOR` | early stop | verdict exact | `3.10` | `70.41` | **EXACT** |
| `k=12` (`11`), `p=263` (`NW=8`) | `TIGHT` / `TIGHT` | `122` / `122` | ✓ | `2,938.48` | **`922.01`** (**`3.19×`**) | **EXACT** |

*\*On `SURVIVOR` cases, early-abort timing depends on DFS branch order (`rem_cand` bit order on GPU vs descending-gain order on CPU); full-exhaustion closures match `l1_covers`, `census_covers`, `tree_covers`, `size_hist`, and `l1_hash` bit-for-bit.*

### 3.2 `k = 18..20` Floor-Prime Complete-Shard Bit-Exact `l1_hash` Parity

| Instance | Shard | `max_e` | Verdict (CPU / GPU) | `l1_covers` (`cens` / `tree`) | Exact 128-bit `l1_hash` (CPU == GPU) |
|---|---|---:|---|---:|---|
| `k = 18, p = 127` | `74/123` | `6` | `EMPTY` / `EMPTY` | `2` (`0` / `2`) | `17b397d8f14eecf333994248267d195a` |
| `k = 19, p = 127` | `55/86` | `6` | `EMPTY` / `EMPTY` | `5` (`1` / `4`) | `bb777d3222c011a8dc415c66de37a658` |
| `k = 19, p = 151` | `114/142` | `6` | `EMPTY` / `EMPTY` | `4` (`4` / `0`) | `886ca53af04927488d9cc0e4c171796f` |
| `k = 19, p = 173` | `196/272` | `6` | `EMPTY` / `EMPTY` | `8` (`8` / `0`) | `faa842a36b943811f054b702196b7a3d` |
| `k = 19, p = 211` | `358/485` | `6` | `EMPTY` / `EMPTY` | `1` (`1` / `0`) | `96d6f278fda885932c66bfc18a84e74f` |
| `k = 19, p = 211` | `320/485` | `6` | `EMPTY` / `EMPTY` | `1` (`1` / `0`) | `6adc36728e22071e25e9547996439eae` |
| `k = 20, p = 151` | `95/142` | `4` | `EMPTY` / `EMPTY` | `1` (`0` / `1`) | `6166feb5261342026d74b29830ec02ad` |
| `k = 20, p = 211` | `270/374` | `6` | `EMPTY` / `EMPTY` | `30` (`22` / `8`) | `b1c93aacd33a5d739863747fd331479b` |

*(Plus `k = 20, p = 127` tail shard `85/86` `EMPTY`/`EMPTY` and 4-way GPU deterministic sharding parity in `test_gpu_cpu_exact_parity_nw4_and_nw8`.)*

---

## 4. Verification Checklist

- **`cargo test --release --manifest-path tools/solver/Cargo.toml --bin lr_hybrid`:** `9 passed; 0 failed; 0 warnings` (covers `wshift`, `tight_orbit`, `canonical_orbit`, `k12..k14` parity, `wgain` + 4-way sharding invariance, `k = 19 / k = 20 concrete-Q (all 124 primes, v₂(L) ≤ 3) / k = 21` defaults, `NW = 4 & NW = 8` LogCDFS Hankel tables, and `NW = 4 & NW = 8` GPU vs CPU bit-exact parity + 4-way GPU sharding).
- **`RUSTFLAGS="-C target-cpu=x86-64-v3" cargo check --target x86_64-apple-darwin --manifest-path tools/solver/Cargo.toml`:** `0 errors, 0 warnings`.
- **`clang++ -std=c++17 -fsyntax-only -Wall -Wextra` on `hybrid_dfs.cu` & `hybrid_cuda_bridge.cu`:** `0 errors, 0 warnings` across all 5 passes (`-x cuda --cuda-host-only`, `-x cuda --cuda-device-only --cuda-gpu-arch=sm_80`, and `-x c++` full device-body typecheck).
- **CUDA mirror note:** `hybrid_dfs.cu` & `hybrid_cuda_bridge.cu` are exact line-for-line mirrors of `hybrid_dfs.metal` & `hybrid_bridge.m` (wired in `build.rs` under `--features cuda` without touching `cover_dfs.cu`/`cuda_bridge.cu`); runtime benchmarking on NVIDIA hardware was not executed because `cafe-1`/`cafe-2` are off-limits.
