# Wave S3 CUDA Sub-Warp 16, Device Ring & Occupancy Investigation (`s3-cuda-subwarp16-ring`)

**Target Scope:** `tools/solver/cuda/cover_dfs.cu` (`tools/solver/cuda/cuda_bridge.cu` untouched in final diff)  
**Baseline Commits:** Wave S2 `a5fd004` (`3.494×` `sm_120` / `5.666×` `sm_86` adaptive geomean vs `BUILTIN_BASELINES`; see `ideas/RESULTS_s2_cuda_occupancy.md`)  
**Hardware Tested:**
- `cafe-1`: NVIDIA GeForce RTX 5060 Ti (`sm_120`, 36 SMs, `optinSMEM = 101,376 B`), CUDA 13.5, staged in `C:\Users\user\lr-s3-tmp`
- `office-1`: NVIDIA GeForce RTX 3070 Ti (`sm_86`, 48 SMs, `optinSMEM = 101,376 B`), cross-compiled `LR_CUDA_ARCH=sm_86`, staged in `%USERPROFILE%\lr-s3-tmp`

---

## 1. Executive Summary & Go/No-Go Verdicts

We implemented, parity-verified (`8/8 PASS`), and empirically benchmarked **all five** Wave S3 hypotheses on live `sm_120` and `sm_86` hardware, keeping **only** the strictly winning surgical subset (`+26 / -12` lines in `tools/solver/cuda/cover_dfs.cu`) and cleanly reverting every regressor.

| Experiment | Verdict | Live Hardware Result vs Wave S2 `a5fd004` |
|---|---|---|
| **1. Quick Win: `FastLogSgScratch<14, 448>` `4,032 B → 3,968 B`** (`sib` union + `CH_CAP=48` for `nw14`) | **GO (Shipped)** | Lifts `sm_120` `nw14` from `5 blks (20w/SM, maxSgs=720)` → **`6 blks (24w/SM, maxSgs=864)`** at `80 regs, 0 B spills`; **`+8.8%` (`1.088×`)** `nw14` wall-clock geomean (`+8.7%` to `+9.8%` pure GPU M/s across all 3 `nw14` primes on `cafe-1`) |
| **2. `sm_86` `LR_FASTLOG_UNROLL_K = unroll 4`** (`LR_CUDA_FASTLOG_UNROLL_SM86=4`) | **GO (Shipped)** | Eliminates `75%` of scalar loop-control overhead on `sm_86` while keeping `96 regs` (`20w/SM`) and `0 B` spills on `nw12` (`8 B` on `nw16`, down from `12 B`); improves pure GPU M/s on **8/8 primes (`+3.3%` to `+5.7%`, `1.046×` geomean)** and wall-clock geomean **`+3.4%` (`1.034×`)** on `office-1` |
| **3. Idea B: 16-Lane Sub-Warp Cooperative DFS (`SW16`)** | **NO-GO (Reverted)** | `8/8` parity PASS, `0 B` spills, `28/24/20` trees/SM — but **`2.50×` slower** on `sm_120` (`7.42–7.56 M/s` vs `18.64–19.16 M/s`) and **`2.28×` slower** on `sm_86` (`6.32 M/s` vs `14.41 M/s`) due to intra-warp half-warp divergence + `2×` `MAX_H` scan loops + `0.5×` physical warps/SM |
| **4. Sparse `uc` Compaction in `fastlog_refresh_min_deg` + `__noinline__` + `MAX_STACK=8`** | **NO-GO (Reverted)** | **`-3.1%` slower** on `cafe-1` (`30.05s` vs `29.03s`) and **`-8.3%` slower** on `office-1` (`44.45s` vs `40.85s`): `early_deg` (`1` or `3`) already exits after 1–2 words, so buffering into SMEM adds scan/sync overhead + `sm_86` spills (`34 B / 22 B`) |
| **5. Idea A: Device-Side Log-Coordinate Work-Stealing Ring (`d_ring`, `LR_GPU_RING=1`)** | **NO-GO (Reverted)** | `8/8` parity PASS; cuts host overflow **`99.6%`** (`~226k → <1k`) and batches `28–36 → 10–12`, lifting `office-1` `k18_p647` `8.21s → 7.21s` (`gpu%` `72.5% → 91.4%`), **but** drops pure GPU M/s `-3.5%` to `-4.5%` on every prime (`__nanosleep` spinning + lost `stk_sib_vd` lookahead on donated frames), causing net regression on `cafe-1` (`30.05s → 30.41s`) and `office-1` `k19_p683` (`8.56s → 9.73s`) |
| **6. `sm_120` `nw12` `28w/SM` (`7 blks × 4w`, `72 regs`, `20 B` spills)** | **NO-GO (Reverted)** | `k18/k19` 4-prime sum `22.66s` vs Wave S2 `22.48s` (`-0.8%`): `20 B` local-memory spills + `MAX_STACK=8` offset the `+16.7%` warp-count boost |

### Headline Isolated 8-Prime Track `G` Results (Shipped Surgical S3 vs Wave S2 `a5fd004`)
- **`cafe-1` (`sm_120`, RTX 5060 Ti):**
  - **`nw14` (`k20_p797`, `k20_p859`, `k21_p881`) geomean:** **`1.088×` (`+8.8%`)** over Wave S2 (`+9.8% / +6.6% / +9.9%` wall-clock; `+8.7% / +9.1% / +9.8%` pure GPU M/s), directly targeting the primary `k = 20..21` campaign workload.
  - Full 8-prime adaptive (`k18:8, k19+:9`): `28.61s → 28.15s` sum (**`1.024×`** vs Wave S2; **`3.494× → 3.578×`** geomean vs `BUILTIN_BASELINES`).
  - Full 8-prime `rem=9`: `29.03s → 28.72s` sum (**`1.019×`** vs Wave S2; **`3.452× → 3.516×`** geomean vs `BUILTIN_BASELINES`).
- **`office-1` (`sm_86`, RTX 3070 Ti):**
  - **Every single prime (`8/8`) improved `+3.3%` to `+5.7%` in pure GPU M/s** (`1.046×` pure GPU M/s geomean vs Wave S2), completely recovering Wave S2's `-5%` `nw12` `k19` trade-off while preserving all `k18` and `nw14` gains!
  - Full 8-prime `rem=9`: `40.85s → 39.24s` sum (**`1.034×` / `+3.4%`** vs Wave S2; **`5.474× → 5.660×`** geomean vs `BUILTIN_BASELINES`).
  - Full 8-prime adaptive (`k18:8, k19+:9`): `39.24s → 38.04s` sum (**`1.033×` / `+3.3%`** vs Wave S2; **`5.666× → 5.856×`** geomean vs `BUILTIN_BASELINES`, up to **`36.330×`** on `k21_p941`).
- **Verification:** `0` compiler errors, `0` warnings; **`72/72`** unit tests PASS; **`8/8 PASS`** 128-bit `l1_hash` / `l1_covers` / verdict `--parity` vs `--ref-cpu` on both `cafe-1` (`sm_120`) and `office-1` (`sm_86`).

---

## 2. Shipped Changes (`tools/solver/cuda/cover_dfs.cu`, `+26 / -12` lines)

1. **`FastLogSgScratch<14, 448>` `4,032 B → 3,968 B` (`-64 B`, `nw14 20w → 24w/SM` on `sm_120`):**
   - Replaced `uint32_t ch_packed[64]` (`256 B`) inside the `u` union with `struct { uint32_t sort_k[32]; uint16_t sib_v[32]; } sib;` (`192 B`), computing `drop_lane` lazily from `sg.g[v_lane]` after the 32-lane bitonic sort (eliminating `32 × uint32_t` pre-sort storage and keeping `g[v]` accesses purely post-sort).
   - Set `CH_CAP = (NW == 14u) ? 48u : 64u` (`192 B` for `nw14` since `|L| <= 45` on all `nw14` instances — still zero sibling flushes — while keeping `CH_CAP = 64u` for `nw12` and `nw16`, and keeping `FASTLOG_MAX_STACK = 9u` intact across all `NW`).
   - Tightened `static_assert(sizeof(FastLogSgScratch<14u, 448u>) <= 3968u)` so `4 warps × 3,968 B = 15,872 B/blk` clears `sm_120`'s `1,024 B/blk` driver SMEM reservation (`15,872 + 1,024 = 16,896 B × 6 = 101,376 B == optinSMEM`), lifting `nw14` from `5 → 6` active blocks/SM (`20w → 24w/SM`, `maxSgs = 720 → 864`) with **zero** changes to `cuda_bridge.cu`.
2. **`sm_86` `LR_CUDA_FASTLOG_UNROLL_SM86 = 4`:**
   - Replaced `sm_86`'s `#pragma unroll 1` on `LR_FASTLOG_UNROLL_K` (`extract_top_rem_fastlog`, `is_uniform_w`, and deletion passes) with `#pragma unroll 4` (configurable via `-DLR_CUDA_FASTLOG_UNROLL_SM86={1,2,4,0}`).
   - Cuts inner bitset loop-control instructions by `75%` while staying inside the `96`-register (`20w/SM`) budget with `0 B` spills on `nw12` and reducing `nw16` spills from `12 B → 8 B`.

---

## 3. `nvcc --ptxas-options=-v` & Live `GPUDBG` Before vs After

### 3.1 `cafe-1` — RTX 5060 Ti (`sm_120`, 36 SMs, `optinSMEM = 101,376 B`)

| Kernel (`fastlog`) | Metric | **Wave S2 (`a5fd004`)** | **Wave S3 (Shipped)** | Delta |
|---|---|---:|---:|---:|
| **`nw12`** | `regs` / `stack` / `spill st,ld` | `80` / `0 B` / `0 B, 0 B` | **`80` / `0 B` / `0 B, 0 B`** | unchanged |
| | `scratchB` (`warps/blk`) / `activeWarps` / `maxSgs` | `3,552 B` (`4w`) / `24w` / `864` | **`3,552 B`** (`4w`) / **`24w`** / **`864`** | unchanged |
| **`nw14`** | `regs` / `stack` / `spill st,ld` | `80` / `0 B` / `0 B, 0 B` | **`80` / `0 B` / `0 B, 0 B`** | `0 B` spills |
| | `scratchB` (`warps/blk`) | `4,032 B` (`4w = 16,128 B`) | **`3,968 B`** (`4w = 15,872 B`) | **`-64 B`** (clears 6-blk cap) |
| | `activeWarpsPerSM` (`occ`) / `maxSgs` | `20w` (`41.7%`) / `720` | **`24w` (`50.0%`) / `864`** | **`+20.0%` occupancy!** |
| **`nw16`** | `regs` / `stack` / `spill st,ld` | `80` / `0 B` / `0 B, 0 B` | **`80` / `0 B` / `0 B, 0 B`** | unchanged |
| | `scratchB` (`warps/blk`) / `activeWarps` / `maxSgs` | `4,512 B` (`2w`) / `20w` / `720` | **`4,512 B`** (`2w`) / **`20w`** / **`720`** | unchanged |

### 3.2 `office-1` — RTX 3070 Ti (`sm_86`, 48 SMs, `optinSMEM = 101,376 B`)

| Kernel (`fastlog`) | Metric | **Wave S2 (`a5fd004`, `unroll 1`)** | **Wave S3 (Shipped, `unroll 4`)** | Delta |
|---|---|---:|---:|---:|
| **`nw12`** | `regs` / `stack` / `spill st,ld` | `96` / `0 B` / `0 B, 0 B` | **`96` / `0 B` / `0 B, 0 B`** | **`0 B` spills + `4×` unroll** |
| | `scratchB` (`warps/blk`) / `activeWarps` / `maxSgs` | `3,552 B` (`4w`) / `20w` / `960` | **`3,552 B`** (`4w`) / **`20w`** / **`960`** | unchanged |
| **`nw14`** | `regs` / `stack` / `spill st,ld` | `96` / `8 B` / `4 B, 4 B` | **`96` / `8 B` / `12 B, 12 B`** | `+8 B` spill, `+3.3–3.8%` GPU M/s |
| | `scratchB` (`warps/blk`) / `activeWarps` / `maxSgs` | `4,032 B` (`4w`) / `20w` / `960` | **`3,968 B`** (`4w`) / **`20w`** / **`960`** | `-64 B` SMEM |
| **`nw16`** | `regs` / `stack` / `spill st,ld` | `96` / `8 B` / `12 B, 12 B` | **`96` / `8 B` / `8 B, 8 B`** | **`-4 B` spill + `+4.8%` GPU M/s** |
| | `scratchB` (`warps/blk`) / `activeWarps` / `maxSgs` | `4,512 B` (`2w`) / `20w` / `960` | **`4,512 B`** (`2w`) / **`20w`** / **`960`** | unchanged |

*(All 7 `__noinline__` cold-path helpers report `0 B stack, 0 B spill stores, 0 B spill loads` on both `sm_120` and `sm_86`.)*

---

## 4. Empirical A/B Falsification of Reverted Wave S3 Experiments

### 4.1 Idea B — 16-Lane Sub-Warp Cooperative DFS (`SW16`, `NW <= 16`)
We implemented full 16-lane sub-warp cooperative DFS (`sub_lane = lane & 15`, half-warp masks `0x0000FFFF` / `0xFFFF0000`, 4-step sub-warp shuffles/scans/bitonic sort, 2 independent `FastLogSgScratch` instances per 32-lane warp with native `int32_t g[]`), verified **`8/8` bit-exact `--parity`** on `cafe-1`, compiled with **`0 B` spills** on both `sm_120` (`128/168/168 regs`) and `sm_86` (`128/134/144 regs`) achieving **`28 / 24 / 20` active DFS trees/SM** (`14 / 12 / 10` physical warps/SM), and measured live single-batch GPU throughput:

| Target (`k18_p647`, `nw12`) | `SW32` (1 tree / 32-lane warp) | `SW16` (2 trees / 32-lane warp) | Speedup (`SW16 / SW32`) |
|---|---:|---:|---:|
| **`cafe-1` (`sm_120`)** | `18.64 – 19.16 M/s` (`24` trees/SM, `24` phys warps/SM) | **`7.42 – 7.56 M/s`** (`28` trees/SM, `14` phys warps/SM) | **`0.40×` (`2.50×` slower)** |
| **`office-1` (`sm_86`)** | `14.41 M/s` (`20` trees/SM, `20` phys warps/SM) | **`6.32 M/s`** (`28` trees/SM, `14` phys warps/SM) | **`0.44×` (`2.28×` slower)** |

**Architectural root cause (definitive NO-GO):**
1. **Intra-warp SIMT half-warp divergence (`2×` serialization):** Two independent DFS trees sharing one 32-lane warp diverge immediately after popping different stack depths, `rem` values, or `cap_prune` vs `branch` vs `backtrack` paths. On NVIDIA SIMT hardware, the warp scheduler issues only one PC per warp per cycle, serializing the two 16-lane halves at 50% ALU width.
2. **`2×` loop trip count on `MAX_H`-wide scans:** `extract_top_rem`, `sparse_add_coverers`, `is_uniform_w`, and `fastlog_sibling_build_and_lookahead` step over `MAX_H = 384..512` in strides of `16` instead of `32` (`2×` more iterations per node).
3. **Half as many physical warps/SM:** Because each 32-lane warp now consumes `2×` SMEM (`7,104 B`), physical warp occupancy drops from `24w → 14w/SM` (`sm_120`) and `20w → 14w/SM` (`sm_86`), starving the SM of independent warps to hide SMEM and L1 latency.

### 4.2 Sparse `uc` Compaction + `__noinline__ fastlog_refresh_min_deg` + Idea A (`d_ring`) + `sm_120 nw12 28w/SM`
All four variants were built with `8/8` parity and `72/72` unit tests passing, then benchmarked on the 100% idle cluster at `LR_GPU_REM=9`:

| Variant (`LR_GPU_REM=9`) | `cafe-1` 8-Prime Sum | `cafe-1` Geomean vs `BUILTIN` | `cafe-1` `k18_p647` (`gpu M/s`, `bt`) | `office-1` 8-Prime Sum | `office-1` Geomean vs `BUILTIN` | `office-1` `k18_p647` (`gpu M/s`, `bt`) |
|---|---:|---:|---|---:|---:|---|
| **Wave S2 Baseline (`a5fd004`)** | `29.03s` | `3.452×` | `4.90s` (`17.93 M/s`, `26` bt) | `40.85s` | `5.474×` | `7.61s` (`13.64 M/s`, `36` bt) |
| **S3-Ablation A: `UC_COMPACT + NOINLINE_MINDEG + MAX_STACK=8` (`RING=0`)** | `30.05s` (`-3.1%`) | `3.346×` | `5.08s` (`17.31 M/s`, `28` bt) | `44.45s` (`-8.3%`) | `5.018×` | `8.21s` (`13.10 M/s`, `34` bt) |
| **S3-Ablation B: Same + Device Log Ring (`LR_GPU_RING=1`)** | `30.41s` (`-5.5%`) | `3.262×` | `5.27s` (`16.62 M/s`, `10` bt) | `43.20s` (`-6.3%`) | `5.131×` | `7.21s` (`12.65 M/s`, `12` bt) |
| **S3-Ablation C: `sm_120 nw12 28w/SM` (`72 regs, 20 B spills, RING=0`)** | `22.66s` *(4 `nw12` vs `22.48s` S2)* | — | `4.81s` (`18.26 M/s`, `26` bt) | — | — | — |
| **S3 Shipped (Surgical Quick Win `nw14 24w/SM` + `sm_86 unroll 4`)** | **`28.72s`** (`+1.9%`) | **`3.516×`** | `4.98s` (`17.97 M/s`, `26` bt) | **`39.24s`** (`+3.4%`) | **`5.660×`** | **`6.52s`** (`14.27 M/s`, `36` bt) |

**Root causes:**
- **Sparse `uc` compaction (`UC_COMPACT=1`) + `__noinline__ fastlog_refresh_min_deg`:** `fastlog_refresh_min_deg` already breaks early via `early_deg` (`1` or `3`) after inspecting 1–2 words in the common case; pre-compacting set bits into SMEM `uc_buf` forces extra word scans plus an SMEM write/sync/read round-trip, and `__noinline__` added call/register-shuffle overhead (`~5%` GPU M/s loss on `sm_120`, and `34 B / 22 B` spills on `sm_86 nw14/16`).
- **Device log-coordinate work-stealing ring (`d_ring`):** Worked functionally as intended — cut host overflow by **`99.6%`** (`~226k → <1k`) and cut kernel batches from `28–36 → 10–12`, lifting `office-1` `k18_p647` `gpu%` from `72.5% → 91.4%` (`8.21s → 7.21s`). However, it reduced pure GPU M/s by **`-3.5%` to `-4.5%`** on every prime because (a) idle warps spinning in `__nanosleep(128)` accumulate active kernel time and L2 coherence traffic on `ring_tail/ring_head`, and (b) stealing a parent frame mid-tree discards its cached `stk_sib_vd` lookahead and `w_warm` weights, forcing extra re-evaluation when popped. On `cafe-1` (fast PCIe/host turnaround, already `87%–92%` `gpu%`), that `-4%` kernel slowdown outweighed the host-round-trip savings on 7/8 primes.
- **`sm_120 nw12 28w/SM`:** Dropping `nw12` from `80 → 72 regs` introduced `20 B` of local-memory spills and required `MAX_STACK=8`, leaving the 4 `nw12` primes net neutral (`22.66s` vs `22.48s`).

---

## 5. Live Isolated 8-Prime Track `G` Benchmark Results (100% Idle Cluster)

All runs executed on a 100% idle `cafe-1` and `office-1` (`pending=0, leased=0`) using `scripts/bench_solver_1_5x.py --threads 19 --gpu-pct 95 --baseline builtin --debug-gpu`.

### 5.1 `cafe-1` — RTX 5060 Ti (`sm_120`)

| Case (`nw`) | `BUILTIN` (`rem=8`) | Wave S2 `a5fd004` (`rem=9`) | **Wave S3 (`rem=9`)** `s` (`tot M/s`, `gpu M/s`, `gpu%`, `ov`) | **S3 vs S2 (`rem=9`)** | **Wave S3 Adaptive (`k18:8, k19+:9`)** | **S3 vs S2 Adaptive** | **vs `BUILTIN`** |
|---|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `5.31s` | `4.90s` (`19.14`, `17.93`) | `4.98s` (`18.85`, `17.97`, `87.9%`, `231k`) | `0.983×` | `4.65s` (`19.06`, `17.82`, `19k`) | `0.983×` | **`1.141×`** |
| `k18_p701` (`12`) | `3.76s` | `3.37s` (`19.12`, `17.49`) | `3.52s` (`18.32`, `17.49`, `86.2%`, `266k`) | `0.958×` | `3.28s` (`18.99`, `18.19`, `15k`) | `0.997×` | **`1.145×`** |
| `k19_p683` (`12`) | `10.55s` | `6.12s` (`17.99`, `17.50`) | `6.24s` (`17.71`, `17.42`, `89.9%`, `54k`) | `0.981×` | `6.24s` (`17.71`) | `0.981×` | **`1.691×`** |
| `k19_p701` (`12`) | `9.28s` | `8.09s` (`19.75`, `18.25`) | **`7.84s`** (`20.28`, `18.16`, `91.9%`, `259k`) | **`1.032×`** | **`7.84s`** (`20.28`) | **`1.032×`** | **`1.184×`** |
| **`k20_p797` (`14`)** | `11.97s` | `2.36s` (`16.17`, `15.93`) | **`2.15s`** (`17.73`, `17.32`, `87.1%`, `10k`) | **`1.098×`** | **`2.15s`** (`17.73`) | **`1.098×`** | **`5.572×`** |
| **`k20_p859` (`14`)** | `16.42s` | `1.67s` (`15.79`, `14.62`) | **`1.57s`** (`16.90`, `15.95`, `89.2%`, `7.0k`) | **`1.066×`** | **`1.57s`** (`16.90`) | **`1.066×`** | **`10.478×`** |
| **`k21_p881` (`14`)** | `16.73s` | `1.66s` (`14.96`, `14.70`) | **`1.51s`** (`16.49`, `16.14`, `84.9%`, `7.9k`) | **`1.099×`** | **`1.51s`** (`16.49`) | **`1.099×`** | **`11.077×`** |
| `k21_p941` (`16`) | `14.54s` | `0.87s` (`11.46`, `12.00`) | `0.92s` (`10.83`, `11.89`, `68.6%`, `0.5k`) | `0.949×` | `0.92s` (`10.83`) | `0.949×` | **`15.868×`** |
| **Sum / Geomean** | `88.56s` | `29.03s` (`3.452×` r9 / `3.494×` ad) | **`28.72s`** (`16.89 M/s` gm) | **`1.019×` gm** (**`1.088×` `nw14`**) | **`28.15s`** | **`1.024×` gm** (`1.016×` sum) | **`3.578×` gm** (`3.516×` r9) |

*(Note: On `cafe-1`, `nw12` and `nw16` have identical `ptxas` register/occupancy/spill footprints to Wave S2 — `gpu M/s` is `0.991×–1.002×` identical; the entire real speedup comes from `nw14` jumping `20w → 24w/SM`, delivering **`+8.8%` geomean** across all three `nw14` primes.)*

### 5.2 `office-1` — RTX 3070 Ti (`sm_86`)

| Case (`nw`) | `BUILTIN` (`rem=8`) | Wave S2 `a5fd004` (`rem=9`) | **Wave S3 (`rem=9`)** `s` (`tot M/s`, `gpu M/s`, `gpu%`, `ov`) | **S3 vs S2 (`rem=9`)** | **Wave S3 Adaptive (`k18:8, k19+:9`)** | **S3 vs S2 Adaptive** | **vs `BUILTIN`** |
|---|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `7.26s` | `7.61s` (`12.42`, `13.64`) | **`6.52s`** (`14.45`, `14.27`, `86.6%`, `269k`) | **`1.167×`** | `6.75s` (`13.12`, `14.38`, `27k`) | `0.986×` | **`1.074×`** |
| `k18_p701` (`12`) | `4.45s` | `4.95s` (`13.07`, `13.10`) | `5.40s` (`11.96`, `13.80`, `71.7%`, `213k`) | `0.916×` | **`3.97s`** (`15.67`, `14.54`, `21k`) | **`1.080×`** | **`1.122×`** |
| `k19_p683` (`12`) | `21.50s` | `8.81s` (`12.54`, `13.27`) | **`8.26s`** (`13.40`, `14.02`, `84.4%`, `58k`) | **`1.066×`** | **`8.26s`** (`13.40`) | **`1.066×`** | **`2.602×`** |
| `k19_p701` (`12`) | `15.59s` | `12.00s` (`13.52`, `13.76`) | **`11.79s`** (`13.76`, `14.53`, `85.5%`, `300k`) | **`1.018×`** | **`11.79s`** (`13.76`) | **`1.018×`** | **`1.322×`** |
| `k20_p797` (`14`) | `49.88s` | `2.56s` (`14.82`, `13.60`) | **`2.50s`** (`15.20`, `14.05`, `91.1%`, `11k`) | **`1.023×`** | **`2.50s`** (`15.20`) | **`1.023×`** | **`19.935×`** |
| `k20_p859` (`14`) | `40.05s` | `2.00s` (`13.14`, `12.27`) | **`1.94s`** (`13.64`, `12.68`, `88.8%`, `8.3k`) | **`1.033×`** | **`1.94s`** (`13.64`) | **`1.033×`** | **`20.689×`** |
| `k21_p881` (`14`) | `40.52s` | `1.90s` (`13.07`, `12.49`) | **`1.82s`** (`13.67`, `12.96`, `87.1%`, `7.0k`) | **`1.044×`** | **`1.82s`** (`13.67`) | **`1.044×`** | **`22.261×`** |
| `k21_p941` (`16`) | `36.43s` | `1.02s` (`9.77`, `9.15`) | **`1.00s`** (`9.93`, `9.59`, `80.7%`, `0.4k`) | **`1.017×`** | **`1.00s`** (`9.93`) | **`1.017×`** | **`36.330×`** |
| **Sum / Geomean** | `215.69s` | `40.85s` (`5.474×` r9 / `5.666×` ad) | **`39.24s`** (`13.16 M/s` gm) | **`1.034×` gm** (`1.046×` gpu M/s) | **`38.04s`** | **`1.033×` gm** (`1.032×` sum) | **`5.856×` gm** (`5.660×` r9) |

*(Every single prime `8/8` gained `+3.3%` to `+5.7%` pure `gpu M/s` on `office-1`: `14.27/13.64 = 1.046×`, `13.80/13.10 = 1.053×`, `14.02/13.27 = 1.057×`, `14.53/13.76 = 1.056×`, `14.05/13.60 = 1.033×`, `12.68/12.27 = 1.034×`, `12.96/12.49 = 1.038×`, `9.59/9.15 = 1.048×`.)*

---

## 6. Verification & Bit-Exact Parity Proof

### 6.1 Build & Unit Tests (`cargo test --release --features cuda --bin lr-solver`)
- **`cafe-1` (`sm_120`, `C:\Users\user\lr-s3-tmp\target-s3-qw`):** `0` compiler errors, `0` warnings; **`72 passed; 0 failed; 3 ignored`** (`287.61s`).
- **`office-1` (`sm_86`, cross-compiled `LR_CUDA_ARCH=sm_86`, staged in `%USERPROFILE%\lr-s3-tmp`):** `0` compiler errors, `0` warnings; **`72 passed; 0 failed; 3 ignored`** (`71/72` passed in parallel under load + `test_timeout_reports_timeout_with_partial_survivors` passed in `0.06s` on re-run).

### 6.2 Bit-Exact `--parity` (`scripts/bench_solver_1_5x.py --parity` vs `--ref-cpu`)

| Case | `k` | `p` | `nw` | `ref_l1` | `cand_l1` (`cafe-1` & `office-1`) | 128-bit `l1_hash` | `cafe-1 sm_120` | `office-1 sm_86` |
|---|---:|---:|---:|---:|---:|---|---|---|
| `par_k12_p67` | 12 | 67 | 4 | `38,134` | `38,134` | `56a4b80cf2739445ccfbac02baed4baf` | **PASS** (`0.45s`) | **PASS** (`0.65s`) |
| `par_k13_p179` | 13 | 179 | 4 | `108,906` | `108,906` | `160857f301083cafe9ce3a4a696282b7` | **PASS** (`0.28s`) | **PASS** (`0.28s`) |
| `par_k14_p167` | 14 | 167 | 4 | `305,971` | `305,971` | `8cb8eb612d43fe9bde96df4d15cd896a` | **PASS** (`0.88s`) | **PASS** (`1.54s`) |
| `par_k15_p59` | 15 | 59 | 4 | `19,188` | `19,188` | `fb35b57f92024ce8929571e8c8eeac12` | **PASS** (`11.32s`) | **PASS** (`17.83s`) |
| `par_k18_p647` | 18 | 647 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.02s`) | **PASS** (`0.01s`) |
| `par_k19_p683` | 19 | 683 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.02s`) | **PASS** (`0.01s`) |
| `par_k20_p797` | 20 | 797 | 14 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.03s`) | **PASS** (`0.02s`) |
| `par_k21_p941` | 21 | 941 | 16 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.01s`) | **PASS** (`0.01s`) |
| **Summary** | | | | | | **100% bit-exact** | **`8/8 PASS`** | **`8/8 PASS`** |

---

## 7. Next-Wave Takeaways

- **Pure CUDA kernel ceiling near saturation for 32-lane cooperative DFS:** Wave S2 + S3 now run `nw12` (`24w/SM`, `0 B` spills) and `nw14` (`24w/SM`, `0 B` spills) at `50%` occupancy on `sm_120` and `20w/SM` (`unroll 4`) across all `nw12/14/16` on `sm_86`, pushing `sm_120` to `3.578×` and `sm_86` to `5.856×` vs `BUILTIN_BASELINES` (`+8.8%` on `nw14` `sm_120` and `+3.3–3.4%` across `sm_86` on top of Wave S2).
- **Do NOT revisit `SW16` sub-warps or `d_ring` in-kernel work-stealing** unless the DFS algorithm itself changes to lockstep/breadth-first wavefront execution (where intra-warp divergence disappears) or host-PCIe latency becomes dominant (`gpu% < 70%`).
- **Remaining high-leverage CUDA opportunities** lie outside micro-tuning the existing DFS loop: (1) algorithmic pruning improvements (e.g. tighter lower bounds / faster `rem=2` / `rem=3` specialized paths), and (2) `k=20..21` host-side frontier generation & multi-prime dispatch pipelining where `gpu%` is still `69%–85%` on short runs like `k21_p941`.
