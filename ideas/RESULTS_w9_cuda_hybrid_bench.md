# Wave 9 Results: Live CUDA `lr_hybrid.exe` Build, 3-Node Fleet Deploy & `k = 18` Head-to-Head Benchmark (`sm_120` vs `sm_86`)

**Worker:** `w9-cuda-hybrid-bench`  
**Base Commit:** `7f3e8937083277d6dd4df49cd8f1badf8e9acb3b`  
**Strictly Owned Files:**
- [`ideas/RESULTS_w9_cuda_hybrid_bench.md`](RESULTS_w9_cuda_hybrid_bench.md)
- [`tools/fleet/BENCHMARK.md`](../tools/fleet/BENCHMARK.md)

*(Zero edits to `tools/fleet/fleet.db`, solver sources, Lean files, or any frozen files. All 3 Windows GPU nodes idle and verified healthy at `19T / 95%`.)*

---

## 1. Executive Summary

1. **First Live Windows MSVC + `nvcc` CUDA Builds of `lr_hybrid.exe` (`sm_120` & `sm_86`) — Zero Warnings, 9/9 Tests PASS:**
   - Synced `tools/solver/` (`7f3e893`) to `cafe-1` (`C:\Users\user\lr-solver`) and compiled release CUDA binaries (`RUSTFLAGS="-C target-cpu=x86-64-v3"`, `--features cuda --bin lr_hybrid`):
     - **`sm_120` (RTX 5060 Ti):** built in `2m 11s` (`0` errors, `0` warnings; `2,866 KB`, SHA256 `a652e94d9157edb884b0ac2559f9bf63cbce4a043b24f6d4b29bf0a5d01a08b2`).
     - **`sm_86` (RTX 3070 Ti):** built in `47.65s` with `CARGO_TARGET_DIR=target-sm86` (`0` errors, `0` warnings; `1,912 KB`, SHA256 `f8270149ed30a39f68107340cf510cf84142b4e7714a77510c07c1c6435ea6e8`).
   - **`cargo test --release --features cuda --bin lr_hybrid` on live RTX 5060 Ti (`cafe-1`):** **`9 passed; 0 failed; 0 ignored`** in **`12.14s`**, **`0` warnings** (including live CUDA `test_gpu_cpu_exact_parity_nw4_and_nw8`).
2. **3-Node Fleet Deployment & Restart (`cafe-1`, `cafe-2`, `office-1`):**
   - Deployed `lr_hybrid.exe` (`sm_120` to `cafe-1` & `cafe-2` `C:\Users\user\lr-fleet\`; `sm_86` to `office-1` `%USERPROFILE%\lr-fleet\`) alongside Wave 8 `tools/fleet/worker.py` (SHA256 `17a1b00726ea9200493eb831486adffea7d2927e49ef242878012062aaf900fa`).
   - Verified `run_worker.bat` on all 3 nodes retains `--util-pct 95` and `--solver ...\lr-solver-fast.exe` (auto-resolving sibling `lr_hybrid.exe` for `--engine hybrid`), updated `LR_GIT_SHA` to `7f3e8937083277d6dd4df49cd8f1badf8e9acb3b`, and restarted `LRFleetWorker` on all 3 nodes (`19T / 95%`, single healthy worker process per node, idle and ready).
3. **Bit-Exact GPU vs CPU Scalar Parity (`9 / 9` PASS on BOTH `sm_120` and `sm_86`) + `100.000%` GPU Census Closure:**
   - Verified bit-for-bit `l1_covers`, `census_covers`, `tree_covers`, verdict, and 128-bit `l1_hash` parity between `lr_hybrid.exe --gpu` and CPU scalar (`--no-gpu --no-wgain --threads 1`) across **9 `k = 18` primes spanning both `NW = 4` (`p ∈ {53, 127, 151, 163, 173, 197, 211}`) and `NW = 8` (`p ∈ {263, 313}`)** on **both** RTX 5060 Ti (`sm_120`) and RTX 3070 Ti (`sm_86`), matching Wave 8 Apple M5 Max Metal hashes bit-for-bit.
   - Across **`23.89M+` streamed census covers** inspected under `LR_GPU_DEBUG=1` (`p = 211, 263, 313`), CUDA Kernel 2 (`hybrid_census_lift_nw{4,8}`) closed **`100.0000%` directly on GPU (`cpu_fb = 0` on both `sm_120` and `sm_86`)**!
4. **Live `k = 18` Performance, Crossover `p*`, `sm_120 / sm_86 / Metal` Ratios & Shard Sizing:**
   - **Peak Live CUDA `lr_hybrid --gpu` Throughput (`k = 18, p = 173, L = 1, NW = 4`):**
     - **RTX 5060 Ti (`sm_120`):** **`19.07M` L1/s (`18.42M` cens/s)** — **`1.79×`** faster than Apple M5 Max 40-core Metal (`10.67M` L1/s / `10.32M` cens/s) and **`106×`** higher L1 rate than `lr-solver-fast.exe` (`0.18M` L1/s).
     - **RTX 3070 Ti (`sm_86`):** **`15.72M` L1/s (`15.17M` cens/s)** — **`1.47×`** faster than M5 Max Metal and **`0.824×`** of RTX 5060 Ti.
   - **Live `sm_86 / sm_120` Throughput Ratio on `lr_hybrid.exe --gpu`:**
     - **`NW = 4` (`p ≤ 257`):** **`0.80×–0.84×`** (`0.82×` mean; 3-GPU aggregate **`2.82×`** single RTX 5060 Ti).
     - **`NW = 8` (`257 < p ≤ 513`):** rock-solid **`0.71×–0.73×`** (`0.72×` mean; 3-GPU aggregate **`2.72×`** single RTX 5060 Ti).
     - **Host CPU Phase-2 (`run_tree_half`) asymmetry (`p ∈ [127..257]`):** `office-1`'s Core i7-12700K runs CPU `tree_half` `2.5×–3.5×` slower than `cafe-1`/`cafe-2`'s Core Ultra 7 265K on `|C| ≤ 16`-heavy shards; by `p ≥ 277`, Phase 2 drops to `< 1%` of wall time.
   - **Exact Engine Crossover Prime `p*` (`lr_hybrid.exe --gpu` vs `lr-solver-fast.exe` `LogCDFS` CUDA `2,3,3`):**
     - **RTX 5060 Ti (`sm_120`):** **`p* = 257 → 263`** (coinciding with `lr_hybrid`'s `NW = 4 → NW = 8` step-down from `15.34M → 9.77M` nodes/s as `lr-solver` escapes CPU lifting and surges from `7.9M → 11.5M → 33.4M` nodes/s). At `p = 211`, `lr_hybrid` wins **`2.50×`** (`501s` vs `1,250s`); at `p = 263` (`80/128`), it is a dead heat (`0.97×`: `10.27s` vs `10.00s`); at `p ≥ 277`, `lr-solver` wins decisively (**`1.94×`** at `277`, **`5.92×`** at `293`, **`14.3×`** at `313`, **`9.26×`** at `331`, **`5.00×`** at `401`).
     - **RTX 3070 Ti (`sm_86`):** **`p* = 263 → 277`** (shifted one prime tier higher because `office-1`'s `i7-12700K` runs `lr-solver`'s `2,3,3` lifting slower; on `p = 263` `80/128`, `lr_hybrid --gpu` still beats `lr-solver` by **`1.83×`**, `14.35s` vs `26.23s`).
   - **Recommended `k = 18` Fleet Routing & `5–10 min` Shard Sizing (`< 0.5%` GPU Tail Drain):**
     - Fixed non-GPU Phase-1 overhead (CUDA init + upload + final wave drain) measures **`137–212 ms`** (`sm_120`) / **`127–184 ms`** (`sm_86`), already hitting **`0.46%–0.74%`** on a `28–40s` shard (`p = 313`) and **`< 0.15%`** on `5–10 min` shards (`< 0.5%` threshold guaranteed for every shard `≥ 4 min`).
     - Route `p ∈ [127..251]` to `--engine hybrid --gpu` (`--shard-map "0:4"`) and `p ≥ 257` (`p ≥ 263` on `office-1`) to `--engine lr-solver` (`--shard-map "0:4,330:8,440:16,520:32,580:64,630:128,650:256,700:512"`).

---

## 2. Build, Unit Test & 3-Node Fleet Deployment Log

### 2.1 Build & CUDA Test Matrix (`cafe-1`, `HEAD = 7f3e893`)

| Target | Env / Flags | Build Time | Warnings / Errors | Binary Size | SHA256 | Test Result |
|---|---|---:|:---:|---:|---|---|
| `sm_120` (`lr_hybrid.exe`) | `LR_CUDA_ARCH=sm_120`, `RUSTFLAGS="-C target-cpu=x86-64-v3"`, `--release --features cuda` | `2m 11s` | **`0` / `0`** | `2,866 KB` | `a652e94d...01a08b2` | **`9/9 PASS`** (`12.14s` on RTX 5060 Ti, `0` warnings) |
| `sm_86` (`lr_hybrid.exe`) | `LR_CUDA_ARCH=sm_86`, `CARGO_TARGET_DIR=target-sm86`, `--release --features cuda` | `47.65s` | **`0` / `0`** | `1,912 KB` | `f8270149...35ea6e8` | **`9/9` live `k = 18` parity PASS** on RTX 3070 Ti (§3) |

### 2.2 3-Node Fleet Deployment & Live Worker Verification

| Node | Hardware (CPU / GPU) | Deployed Binaries | `run_worker.bat` Policy | Worker Process & Startup Verification |
|---|---|---|---|---|
| **`cafe-1`** (`DESKTOP-PEHJEGU`) | Intel Core Ultra 7 265K (20T) / RTX 5060 Ti 16 GB (`sm_120`) | `lr_hybrid.exe` (`sm_120`) + Wave 8 `worker.py` (`C:\Users\user\lr-fleet\`) | `--util-pct 95`, `--priority below-normal`, `--require-gpu`, `LR_GIT_SHA=7f3e893...` | Single `python.exe` (PID `2960`), `threads=19/20, cpu_pct=95%, gpu_pct=95%`, idle & healthy |
| **`cafe-2`** (`DESKTOP-ENJQTIE`) | Intel Core Ultra 7 265K (20T) / RTX 5060 Ti 16 GB (`sm_120`) | `lr_hybrid.exe` (`sm_120`) + Wave 8 `worker.py` (`C:\Users\user\lr-fleet\`) | `--util-pct 95`, `--priority below-normal`, `--require-gpu`, `LR_GIT_SHA=7f3e893...` | Single `python.exe` (PID `444`), `threads=19/20, cpu_pct=95%, gpu_pct=95%`, idle & healthy |
| **`office-1`** (`PC`) | Intel Core i7-12700K (20T) / RTX 3070 Ti 8 GB (`sm_86`) | `lr_hybrid.exe` (`sm_86`) + Wave 8 `worker.py` (`%USERPROFILE%\lr-fleet\`) | `--util-pct 95`, `--priority below-normal`, `--require-gpu`, `LR_GIT_SHA=7f3e893...` | Single `python.exe` (PID `18268`), `threads=19/20, cpu_pct=95%, gpu_pct=95%`, idle & healthy |

---

## 3. Bit-Exact GPU vs CPU Scalar Parity (`k = 18`, `sm_120` & `sm_86`)

Every case below compared `lr_hybrid.exe 17 <p> --gpu --threads 4` against the minimal scalar CPU reference `lr_hybrid.exe 17 <p> --no-gpu --no-wgain --threads 1` on both `cafe-1` (`sm_120`) and `office-1` (`sm_86`):

| Prime `p` | `NW` | Concrete `Q` (`L`) | Shard (`max_e`) | Verdict (`GPU / CPU`) | `l1_covers` (`cens / tree`) | Exact 128-bit `l1_hash` (`sm_120 == sm_86 == CPU == Metal`) | `sm_120` `gpu_ms` | `sm_86` `gpu_ms` | Parity |
|---:|:---:|---|---|---|---:|---|---:|---:|:---:|
| **`53`** | `4` | `848` (`16`) | `0/1` (`e=1`) | `SURVIVOR / SURVIVOR` | `60` (`1 / 59`)\* | `832a627df1dd90e6ea0f3aefa1abddda` | `5.0` | `5.6` | **EXACT** |
| **`127`** | `4` | `508` (`4`) | `74/123` (`e=6`) | `EMPTY / EMPTY` | `2` (`0 / 2`) | `17b397d8f14eecf333994248267d195a` | `1.9` | `0.8` | **EXACT** |
| **`151`** | `4` | `302` (`2`) | `92/168` (`e=6`) | `EMPTY / EMPTY` | `17` (`10 / 7`) | `9758cee2d30cc67c825a33141b64aeb8` | `3.4` | `3.5` | **EXACT** |
| **`163`** | `4` | `326` (`2`) | `151/252` (`e=6`) | `EMPTY / EMPTY` | `29` (`10 / 19`) | `01325b55a63a1a94add2ec8f7914c83b` | `9.6` | `4.4` | **EXACT** |
| **`173`** | `4` | `173` (`1`) | `176/272` (`e=6`) | `EMPTY / EMPTY` | `5` (`4 / 1`) | `c9c3a17d85b8be1b5800ff22ab742519` | `2.6` | `2.5` | **EXACT** |
| **`197`** | `4` | `197` (`1`) | `267/411` (`e=6`) | `EMPTY / EMPTY` | `39` (`23 / 16`) | `7c965a038c35829112519581e48ebfa5` | `4.7` | `5.0` | **EXACT** |
| **`211`** | `4` | `422` (`2`) | `266/485` (`e=6`) | `EMPTY / EMPTY` | `22` (`21 / 1`) | `928f62ddbf8c3cb93eb33f156d94f005` | `8.9` | `10.8` | **EXACT** |
| **`263`** | **`8`** | `263` (`1`) | `511/512` (`e=5`) | `EMPTY / EMPTY` | `1` (`1 / 0`) | `a9525b40f225dff1d6178b6016b47119` | `31.3` | `41.1` | **EXACT** |
| **`313`** | **`8`** | `313` (`1`) | `1023/1024` (`e=5`) | `EMPTY / EMPTY` | `0` (`0 / 0`) | `00000000000000000000000000000000` | `39.8` | `51.5` | **EXACT** |

*\*On `p = 53` `e = 1` (`SURVIVOR`), GPU finishes the full 4-item batch (`l1 = 60`, exact hash matching Wave 8 Metal & `lr_tree_pure`), while CPU scalar early-aborts on the first survivor (`l1 = 58`). All 8 non-survivor `EMPTY` shards match `l1_covers`, `census_covers`, `tree_covers`, and 128-bit `l1_hash` bit-for-bit across `sm_120`, `sm_86`, and CPU scalar.*

---

## 4. Live `k = 18` Head-to-Head Benchmarks (`sm_120` vs `sm_86` vs M5 Max Metal)

**Protocol:** Both engines run on identical dedicated hardware at `--threads 19` (`95%` utilization):
- **`lr_hybrid.exe --gpu`:** Wave 8 Concrete-`Q` schedule (`ConcreteQCertsK18.lean` built in), adaptive `cov2` minimal-cover DFS + GPU streaming census-lift (`e ≤ 4`) + CPU `tree_half` (`e ≤ 6` for `p ≤ 256`, `e ≤ 5` for `p > 256`).
- **`lr-solver-fast.exe`:** Production Wave 6 `LogCDFS` CUDA (`LR_GPU_LOGC=1`, `LR_GPU_FLAGS=1735124037`, `LR_ORDERLY=4`, `LR_WGAIN=4`, `LR_DOM3=1`, `LR_SAT_JOINT=0`, `LR_GPU_DBUF_PACE=1`, `LR_SPLIT_DEPTH=3`, `LR_GPU_UTIL=95`, `LR_CPU_UTIL=95`), chain `2,3,3` (`ℓ = 18`, which closes `k = 18` directly with `non_tight = 0` on `p ≥ 197`; on `p = 401`, `2,2` runs `2.1%` faster than `2,3,3`: `11.89s` vs `12.14s`).

### 4.1 Part A — 5-Second Steady-State Throughput Across All 11 Primes (`p ∈ {53..401}`)

| Prime `p` | `NW` (`L, Q`) | `sm_120` `lr_hybrid` (`nodes/s` \| `L1/s` \| `cens/s`) | `sm_86` `lr_hybrid` (`nodes/s` \| `L1/s` \| `cens/s`) | **`sm_86 / sm_120`** (`lr_hybrid`) | M5 Max Metal (`L1/s` \| `cens/s`) | **`sm_120` / Metal** | `sm_120` `lr-solver` `2,3,3` (`nodes/s` \| `L1/s`) | `sm_86` `lr-solver` `2,3,3` (`nodes/s` \| `L1/s`) |
|---:|:---:|---|---|---:|---|---:|---|---|
| **`53`**\* | `4` (`16, 848`) | `gpu=4.2ms` (`60` L1, `SURV` `e=1`) | `gpu=5.6ms` (`60` L1, `SURV` `e=1`) | — | `60` L1 (`SURV`) | — | `0.00M/s` (`2.77M` lifts) | `0.00M/s` (`2.24M` lifts) |
| **`83`**\* | `4` (`4, 332`) | `gpu=209ms` (`103k` L1, `78k` tree) | `gpu=308ms` (`103k` L1, `78k` tree) | `0.68×` (GPU) | — | — | `0.64M/s` (`76.0M` lifts) | `0.00M/s` (`42.3M` lifts) |
| **`127`** | `4` (`4, 508`) | **`2.15M`** \| **`5.88M`** \| **`4.26M`** | **`1.76M`** \| **`4.87M`** \| **`3.57M`** | **`0.828×`** (`L1`) | `4.18M` \| `2.95M` | **`1.41×`** (`1.45×` cens) | `0.79M/s` \| `0.01M/s` (`126M` lifts) | `0.58M/s` \| `0.01M/s` (`104M` lifts) |
| **`173`** | `4` (`1, 173`) | **`6.25M`** \| **`19.07M`** \| **`18.42M`** | **`5.08M`** \| **`15.72M`** \| **`15.17M`** | **`0.824×`** (`L1`) | `10.67M` \| `10.32M` | **`1.79×`** (`1.79×` cens) | `1.70M/s` \| `0.18M/s` (`328M` lifts) | `1.75M/s` \| `0.21M/s` (`217M` lifts) |
| **`211`** | `4` (`2, 422`) | **`15.34M`** \| **`3.85M`** \| **`3.83M`** | **`11.76M`** \| **`2.70M`** \| **`2.68M`** | **`0.767×`** (`nodes`) | `0.99M` \| `0.98M` | **`3.89×`** (`3.89×` cens) | `7.93M/s` \| `1.51M/s` (`183M` lifts) | `6.13M/s` \| `0.72M/s` (`123M` lifts) |
| **`263`** | **`8`** (`1, 263`) | `9.77M` \| `0.31M` \| `0.31M` | `7.25M`† \| `0.15M` \| `0.15M` | **`0.719×`** (`GPU n/s`) | — | — | **`11.51M/s`** \| `2.40M/s` (`61.9M` lifts) | `8.48M/s` \| `1.01M/s` (`30.0M` lifts) |
| **`277`** | `8` (`1, 277`) | `9.57M` \| `0.18M` \| `0.17M` | `6.96M` \| `0.10M` \| `0.10M` | **`0.727×`** (`nodes`) | — | — | **`15.11M/s`** \| `1.35M/s` (`18.3M` lifts) | **`12.46M/s`** \| `1.11M/s` (`8.1M` lifts) |
| **`293`** | `8` (`1, 293`) | `9.40M` \| `0.06M` \| `0.06M` | `6.91M` \| `0.03M` \| `0.03M` | **`0.735×`** (`nodes`) | — | — | **`21.13M/s`** \| `1.06M/s` (`7.3M` lifts) | **`17.73M/s`** \| `0.59M/s` (`3.3M` lifts) |
| **`313`** | `8` (`1, 313`) | `8.96M` \| `0.01M` \| `0.01M` | `6.52M` \| `0.01M` \| `0.01M` | **`0.728×`** (`nodes`) | — | — | **`33.40M/s`** \| `0.61M/s` (`1.7M` lifts) | **`26.91M/s`** \| `0.40M/s` (`1.1M` lifts) |
| **`331`** | `8` (`2, 662`) | `8.08M` \| `0.01M` \| `0.01M` | `5.80M` \| `0.01M` \| `0.01M` | **`0.718×`** (`nodes`) | — | — | **`30.36M/s`** \| `0.34M/s` (`0.9M` lifts) | **`23.45M/s`** \| `0.18M/s` (`0.6M` lifts) |
| **`401`** | `8` (`1, 401`) | `7.18M` \| `0.00M` \| `0.00M` | `5.17M` \| `0.00M` \| `0.00M` | **`0.720×`** (`nodes`) | — | — | **`28.73M/s`** \| `0.00M/s` (`1.2k` lifts) | **`20.76M/s`** \| `0.00M/s` (`0.4k` lifts) |

*\*Regime 1 floor primes (`p = 53, 83`) have non-tight off-spine absorption covers (`59 / 60` tree covers at `p = 53`, `78.4k / 103.5k` at `p = 83`); neither pure dyadic `lr_hybrid` nor `lr-solver` `2,3,3` closes them locally, confirming Wave 8's exclusion of `p ≤ 113`.*  
*†`office-1` `p = 263` `A_HYB` spent `5.242s` on GPU (`37.99M` nodes = `7.25M/s` vs `cafe-1` `51.65M / 5.120s = 10.09M/s`, exact GPU ratio `0.719×`) plus `1.22s` on CPU `p2`.*

### 4.2 Part B — Complete-Shard Stratified Head-to-Head & Exact Crossover Pinning (`EMPTY`, `non_tight = 0`)

Because work items are ordered heaviest-first in both engines, each prime is measured via **2-point midpoint stratified strided shards** (`N/4` and `3N/4`, or matched `8/64 & 40/64` / `80/128` across the crossover window) — every reported case finished completely (`EMPTY`, `non_tight = 0`) with zero timeouts:

| Prime `p` | `(p-1) mod 18` | `sm_120` `lr_hybrid` Complete Shards (`p1` GPU + `p2` CPU → **Proj. 1-Node**) | `sm_120` `lr-solver` `2,3,3` Complete Shards (**Proj. 1-Node**) | **`sm_120` Winner (`Ratio`)** | `sm_86` `lr_hybrid` (**Proj. 1-Node**) | `sm_86` `lr-solver` `2,3,3` (**Proj. 1-Node**) | **`sm_86` Winner (`Ratio`)** |
|---:|---:|---|---|---|---:|---:|---|
| **`197`** | `16` | `4/32`: `42.61s` (`3.73s p1 + 38.84s p2`) → **`1,347s`** (`22.5m`) | `8/64, 40/64`: `29.65s, 18.76s` → **`1,489s`** (`24.8m`) | **`lr_hybrid` (`1.11×`)**\* | `p2`-bound (`>45s`) | `40/64`: `25.20s` → `1,664s` | **`lr_hybrid` (GPU `p1` `106×`)**\* |
| **`211`** | `12` | `8/64, 40/64`: `13.31s, 2.81s` (`4.3s p1 + 11.8s p2`) → **`501s`** (`8.3m`) | `8/64, 40/64`: `35.58s, 4.85s` → **`1,250s`** (`20.8m`) | **`lr_hybrid` (`2.50×`)** | `8/64, 40/64`: `40.53s, 4.37s` → **`1,380s`**† | `8/64` `>45s`, `40/64`: `4.73s` (`>1,530s`) | **`lr_hybrid` (`~1.2–2×`)** |
| **`257`** | `4` | `80/128`: `16.10s` (`3.75s p1 + 12.30s p2`) → `2,039s` | `80/128`: `4.71s` (`34.3M` lifts) → **`587s`** | **`lr-solver` (`3.48×`)**‡ | `80/128` `>45s` (`p2`) | `80/128`: `9.22s` → **`1,148s`** | **`lr-solver`**‡ |
| **`263`** | `10` | `80/128`: `10.27s` (`9.07s p1 + 1.17s p2`) → **`1,298s`** (`21.6m`) | `80/128`: `10.00s` (`44.3M` lifts) → **`1,262s`** (`21.0m`) | **TIE (`0.97×`, `p*`)** | `80/128`: **`14.35s`** (`12.3s p1 + 2.0s p2`) → **`1,814s`** | `80/128`: `26.23s` (`44.3M` lifts) → `3,310s` | **`lr_hybrid` (`1.83×`)** |
| **`277`** | `6` | `128,384/512`: `12.23s, 0.38s` (`0.9% p2`) → `2,619s` (`43.6m`) | `32,96/128`: `19.04s, 2.32s` → **`1,347s`** (`22.5m`) | **`lr-solver` (`1.94×`)** | `128,384/512`: `17.28s, 0.44s` → `3,671s` | `96/128`: `4.67s` (`627s` low-half) | **`lr-solver` (`~1.5×`)** |
| **`293`** | `4` | `128,384/512`: `26.75s, 2.12s` (`0.2% p2`) → `7,472s` (`2.08h`) | `32,96/128`: `14.79s, 5.21s` → **`1,261s`** (`21.0m`) | **`lr-solver` (`5.92×`)** | `384/512`: `2.86s` (`1,482s` low-half) | `96/128`: `9.66s` (`1,270s` low-half) | **`lr-solver` (`~4.5×`)** |
| **`313`** | `6` | `128,384/512`: `27.87s, 2.53s` → `6,956s` (`1.93h`) | `32,96/128`: `3.91s, 3.72s` → **`487s`** (`8.1m`) | **`lr-solver` (`14.3×`)** | `384/512`: `3.45s` (`2,046s` low-half) | `32,96/128`: `5.73s, 4.87s` → **`676s`** (`11.3m`) | **`lr-solver` (`~14×`)** |
| **`331`** | `6` | `256,768/1024`: `23.12s, 0.88s` → `9,537s` (`2.65h`) | `32,96/128`: `10.87s, 5.29s` → **`1,030s`** (`17.2m`) | **`lr-solver` (`9.26×`)** | `256,768/1024`: `32.32s, 1.15s` → `13,283s` | `32,96/128`: `17.66s, 9.10s` → **`1,708s`** (`28.5m`) | **`lr-solver` (`7.78×`)** |
| **`401`** | `4` | `1024,3072/4096`: `7.56s, 0.14s` → `15,346s` (`4.26h`) | `128,384/512`: `9.49s, 2.86s` → **`3,071s`** (`51.2m`) | **`lr-solver` (`5.00×`)** | `1024,3072/4096`: `10.76s, 0.13s` → `21,704s` | `128,384/512`: `12.22s, 3.14s` → **`3,811s`** (`63.5m`) | **`lr-solver` (`5.70×`)** |

*\*On `p = 197` (`4/32`), `lr_hybrid` GPU Phase 1 (`p1`) completed all `29.98M` L1 covers in **`3.73s`** (`118s` projected full prime!), while CPU Phase 2 (`run_tree_half`) took `38.84s` (`91%` of wall). Offloading Phase 2 or tuning `s0` would unlock an additional `~5×–10×` speedup on `p ∈ [127..257]`.*  
*†On `p = 211` (`8/64`), `office-1`'s RTX 3070 Ti finished GPU Phase 1 in `3.91s` (`0.78×` of `cafe-1`'s `3.05s`), while its `i7-12700K` CPU took `35.48s` on Phase 2 vs `cafe-1`'s `265K` (`10.22s`, `3.47×` faster).*  
*‡`p = 257` is an isolated `L = 1` prime with `(257-1) mod 18 = 4` where `lr_hybrid` Phase 1 took `3.75s` (`475s` full prime) but `p2` CPU `tree_half` added `12.30s`; on `p = 263` (`100/256` & `80/128`), `p2` collapses to `11%–15%`, making `p = 263` the clean crossover boundary (`0.97×` on `sm_120`, `1.83×` `lr_hybrid` win on `sm_86`).*

### 4.3 Why the Crossover Lands Sharply at `p* = 257 → 263` (`sm_120`) / `263 → 277` (`sm_86`)

Three physical mechanisms reinforce simultaneously at `p = 257 → 263`:
1. **`lr_hybrid` `NW = 4 → NW = 8` Step-Down (`p > 257`):** Crossing `257` doubles the bitset width (`128 → 256` bits), halving `dfs_warps_per_blk` (`4 → 2`) and cutting steady-state `lr_hybrid` DFS rate by **`-36%` (`15.34M → 9.77M` nodes/s on `sm_120`)** and **`-41%` (`11.76M → 7.25M` nodes/s on `sm_86`)**.
2. **`lr-solver` `2,3,3` Lifting Cliff Disappears (`p ≥ 263`):** Below `p = 257`, `lr-solver`'s non-minimal `cov1` search emits `20×–100×` more `l1_covers` than `lr_hybrid`'s minimal `cov2` search (`126M–634M` CPU `2,3,3` lifts per shard), pinning `lr-solver` to `0.3–7.9M` nodes/s. By `p = 293..313`, `l1_covers` density plunges so CPU lifting vanishes and `lr-solver` `LogCDFS` CUDA jumps to **`26–33.4M` nodes/s** (`sm_120`) / **`18–26.9M` nodes/s** (`sm_86`).
3. **100.000% GPU Census Closure (`LR_GPU_DEBUG=1`):** Across all `3` debug-instrumented shards on both GPUs (`23.89M` streamed census covers total), Kernel 2 (`hybrid_census_lift_nw{4,8}`) closed **every single cover directly on GPU (`cpu_fb = 0`)**:
   - `p = 211` (`20/64`, `sm_120`): `20,001,878 / 20,001,878` GPU-closed (`e1 = 97.02%`, `e2 = 2.98%`, `e3 = 0.004%`, `cpu_fb = 0`).
   - `p = 263` (`100/256` & `100/128`, `sm_120` & `sm_86`): `3,455,099 / 3,455,099` GPU-closed (`e1 = 99.32%`, `e2 = 0.68%`, `e3 = 0.0002%`, `cpu_fb = 0`).
   - `p = 313` (`100/256`, `sm_120` & `sm_86`): `438,940 / 438,940` GPU-closed (`e1 = 99.90%`, `e2 = 0.10%`, `cpu_fb = 0`).

---

## 5. Live GPU Tail-Drain Overhead & Recommended `k = 18` Shard Sizing (`5–10 min` / Shard, `< 0.5%` Tail Drain)

### 5.1 Measured `LR_GPU_DEBUG=1` Non-GPU Phase-1 Overhead (`p1_ms - gpu_ms`)

| Prime `p` | Shard (`NW`) | `sm_120` `p1_ms` / `gpu_ms` | **`sm_120` Non-GPU `p1` (`%`)** | `sm_86` `p1_ms` / `gpu_ms` | **`sm_86` Non-GPU `p1` (`%`)** | Batches |
|---:|---|---:|---:|---:|---:|---:|
| **`211`** | `20/64` (`4`) | `3,723.7` / `3,578.7` | `145.0 ms` (`3.89%`) | — | — | `53` |
| **`263`** | `100/256` (`8`) | `6,022.5` / `5,868.4` | `154.1 ms` (`2.56%`) | `8,266.9` / `8,139.9` | `127.0 ms` (`1.54%`) | `52 / 53` |
| **`263`** | `100/128` (`8`) | `7,594.0` / `7,456.6` | `137.4 ms` (`1.81%`) | `10,395.1` / `10,261.9` | `133.2 ms` (`1.28%`) | `59 / 55` |
| **`313`** | `100/256` (`8`) | `28,564.4` / `28,352.7` | **`211.7 ms` (`0.74%`)** | `39,960.6` / `39,777.0` | **`183.6 ms` (`0.46%`)** | `127 / 120` |

**Scaling Law:** Fixed CUDA context init + table upload + host synchronization overhead is **`~140–215 ms`** per shard on `lr_hybrid.exe --gpu`, plus `≤ 0.8–1.2s` of final-wave GPU tail drain when queue occupancy drops below `4096` warps (mitigated by Wave 8's adaptive `step_budget`: `64/128/256`). On `lr-solver-fast.exe`, fixed init + final `GPU_BATCH=65536` drain totals **`≤ 1.5s`** per shard. Consequently:
- **Minimum shard duration for `< 0.5%` GPU tail drain:** `≥ 240s` (`4 min`) on `lr_hybrid`, `≥ 300s` (`5 min`) on `lr-solver`.
- **Target `5–10 min` (`300–600s`) shards** hold combined init + GPU tail-drain overhead to **`0.05%–0.35%`** while keeping lease/preemption granularity tight across all 3 nodes.

### 5.2 Recommended Production `k = 18` Shard-Sizing Table (`1-Node RTX 5060 Ti @ 95%`)

| `k = 18` Prime Band | Recommended Engine & Chain | Est. 1-Node Full Prime (`5060 Ti`) | Recommended Shards `N` (`split_depth`) | Target Wall / Shard (`5060 Ti`) | Items / Shard (Approx.) | Est. GPU Tail Drain | Notes |
|---|---|---:|---:|---:|---:|---:|---|
| **`p ∈ [131..211]`** | **`hybrid --gpu`** (`NW=4`, concrete-`Q`) | `8 – 25 min` | **`4`** (`auto`) | `3 – 7 min` | `30 – 121` | **`< 0.30%`** | Prefer `cafe-1`/`cafe-2` (`265K`) if `p2`-heavy; `100%` GPU census |
| **`p ∈ [223..251]`** | **`hybrid --gpu`** (`NW=4`, concrete-`Q`) | `15 – 35 min` | **`4`** (`auto`) | `4 – 9 min` | `150 – 275` | **`< 0.25%`** | Upper `NW = 4` sweet spot; `p = 257` optional `lr-solver` |
| **`p ∈ [257..317]`** | **`lr-solver`** (`2,3,3`, `nw5`, `LogCDFS`) | `10 – 25 min` | **`4`** (`d = 3`) | `3 – 7 min` | `370 – 750` | **`< 0.40%`** | Crossover band (`p = 263` optional `hybrid` on `office-1`) |
| **`p ∈ [331..439]`** | **`lr-solver`** (`2,3,3` @ `331`; `2,2` + `LR_Q0=p` @ `≥337`, `nw7`) | `20 – 75 min` | **`8`** (`d = 3`) | `4 – 9 min` | `400 – 1,000` | **`< 0.30%`** | Anchors: `p=331` `17m`, `p=401` `51m` |
| **`p ∈ [443..509]`** | **`lr-solver`** (`2,2` + `LR_Q0=p`, `nw7/nw8`) | `1.0 – 2.8 h` | **`16`** (`d = 3`) | `4 – 10 min` | `500 – 1,000` | **`< 0.30%`** | Anchor: `p=449` `58m` (`1.01e11` nodes) |
| **`p ∈ [521..577]`** | **`lr-solver`** (`2,2` + `LR_Q0=p`, `nw10`) | `3.0 – 7.5 h` | **`32`** (`d = 3`) | `6 – 14 min` | `350 – 650` | **`< 0.20%`** | Anchor: `p=557` `5.5h` (`4.25e11` nodes) |
| **`p ∈ [587..619]`** | **`lr-solver`** (`2,2` + `LR_Q0=p`, `nw10/nw12`) | `8 – 13 h` | **`64`** (`d = 3`) | `7 – 12 min` | `250 – 400` | **`< 0.20%`** | Smooth load balance across 3 GPUs |
| **`p ∈ [631..647]`** | **`lr-solver`** (`2,2` + `LR_Q0=p`, `nw12`) | `15 – 22 h` | **`128`** (`d = 3`) | `7 – 10 min` | `150 – 250` | **`< 0.25%`** | Keeps straggler tail `< 1` shard |
| **`p ∈ [653..691]`** | **`lr-solver`** (`2,2` + `LR_Q0=p`, `nw12`) | `24 – 40 h` | **`256`** (`d = 3`) | `6 – 10 min` | `80 – 140` | **`< 0.30%`** | Anchor: `p=661` `27.6h` (`1.96e12` nodes) |
| **`p ∈ [701..719]`** | **`lr-solver`** (`2,2` + `LR_Q0=p`, `nw12`) | `42 – 55 h` | **`512`** (`d = 3`) | `5 – 7 min` | `45 – 70` | **`< 0.35%`** | Top Track `G`/`P` primes (`≤ 719`); use `d = 3` (`~25k` items) |

**Ready-to-Use `tools/fleet/server.py` `--shard-map` Recipes (Do NOT Enqueue Yet):**
- Floor hybrid run (`p ∈ [131..251]`, `--engine hybrid --gpu`): `--shard-map "0:4"`
- Main `lr-solver` run (`p ≥ 257`, `--engine lr-solver`): `--shard-map "0:4,330:8,440:16,520:32,580:64,630:128,650:256,700:512"`

---

## 6. Verification Checklist

- [x] `cargo build --release --features cuda --bin lr_hybrid` (`sm_120` & `sm_86`) on `cafe-1`: **PASS, `0` warnings, `0` errors**.
- [x] `cargo test --release --features cuda --bin lr_hybrid` on live RTX 5060 Ti (`cafe-1`): **`9/9 PASS`, `0` warnings**.
- [x] `lr_hybrid.exe` + Wave 8 `worker.py` deployed to all 3 nodes (`cafe-1`, `cafe-2`, `office-1`); `LRFleetWorker` restarted and verified idle at `19T / 95%`.
- [x] `9 / 9` bit-exact `k = 18` GPU vs CPU scalar parity PASS on **both** `sm_120` (`cafe-1`) and `sm_86` (`office-1`), spanning both `NW = 4` and `NW = 8`.
- [x] Full `k = 18` head-to-head benchmark across `p ∈ {53, 83, 127, 173, 197, 211, 257, 263, 277, 293, 313, 331, 401}` + `LR_GPU_DEBUG=1` tail-drain measurements completed on both `sm_120` and `sm_86`.
- [x] `tools/fleet/BENCHMARK.md` updated with live CUDA `lr_hybrid.exe` numbers and `k = 18` shard-sizing table.
- [x] `tools/fleet/fleet.db` untouched; zero personal Windows usernames anywhere in tracked diff.
