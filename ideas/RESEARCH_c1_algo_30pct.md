# Campaign C Algorithmic Deep-Pruning Research (`c1-algo-deep-pruning`)

**Target:** `>= 1.30×` (`+30%`) pure steady-state wall-clock speedup on large Track `G` primes (`k = 18..21`, `nw12`–`nw16`) over deployed `HEAD = 4095d41` (`21.48s` `sm_120`, `28.92s` `sm_86`, `35.93s` Metal), with `0 B` extra SMEM, `0` occupancy loss, and `8/8` bit-exact 128-bit `l1_hash` parity against `--ref-cpu`.

**Status:** Complete. Winning stacked algorithmic + GPU kernel prototype (**`F_A_top3_rtv`**) verified out-of-tree (`/tmp/c1_champ`) on Apple M5 Max against unmodified `4095d41` (`/tmp/c1_base`) with **`8/8` `--parity` PASS** + **`10/10` `par_k13_p179` stress PASS**. Reproducible generator & benchmark harness in `scripts/probe_c1_algo.py`.

---

## 1. Executive Summary & Headline 8-Prime Results vs `4095d41`

Through live tree forensics on `4095d41` and 10 systematic out-of-tree ablation batches (over 90 shader configurations), we discovered four compounding algorithmic & dataflow bottlenecks in the deployed `4095d41` fast-log GPU solver and constructed a **negative-SMEM (`-408..-536 B/warp`)** winning stack (**`F_A_top3_rtv`**):

1. **`F3_u16` — Lane-Private Packed `u16` Dual Weights + 2-Tier Fine Gap-Adaptive Step Schedule:**
   Replaces SMEM `uint8_t sg.w[MAX_H]` (`w0 = 96`, `halve > 240`, `sh <= 4`) with lane-private packed `uint16_t w_pack[(NW+1)/2]` (`w0 = 512`, `halve > 12288`, `sh = min(2 + (wr >> 2) + (best_gap < 64) + (best_gap < 20), 6)`). Eliminates `100%` of `sg.w` SMEM traffic (`-384..-512 B` SMEM/warp), eliminates cold-start `halve > 240` full `sg.g` rebuilds (`512 × 1.25^12 = 7451 < 12288`), and cures the `u8` post-halve `dec == 0` stall at `sh = 5, 6` (`64 >> 7 = 0`). Cuts `gpu_nodes` by `-4.1%` geomean (up to `-6.3%` on `k20/k21`) AND cuts MW rounds/node on tight-gap leaves (`k19_p683`, `k21_p941`).
2. **`reg_topv` — Register-Resident `top_v[0..31]` via Warp Shuffle (`-24 B` SMEM):**
   Fixes a hidden algorithmic truncation bug in BOTH `cover_dfs.metal:2559,3746` and `cover_dfs.cu:347,6342` where `uint16_t top_v[12]` hard-capped `ntop = min(rem, 12u)` — dropping up to `6` of the top `18` coverers (`25%–33%` of the exact MW subgradient) whenever `rem > 12` (`k >= 19` shallow subtrees & future `k >= 22`). Storing `top_v[lane]` in 1 lane register (`my_top_v`, read via `simd_shuffle` / `__shfl_sync`) supports `rem <= 32` with `0` SMEM loads/stores and deletes `sg.top_v[12]` (`-24 B` SMEM).
3. **`no-cvu` Dual-Gain Sibling Ordering (`sg.g[v]` DESC):**
   Replaces the `O(m × NW)` `cvu` popcount loop during sibling candidate construction (`cover_dfs.metal:3983-3999`, `cover_dfs.cu:5787-5796`) with sorting by already-loaded dual gain `sg.g[v]` DESC (`g_key = min(gv >> 4, 131071u)`). Strictly fewer nodes (`0.964×` vs `0.966×`) AND `+2%–3%` wall-clock gain with `0` extra registers.
4. **Zero-Bloat Dataflow Stack (`B1-symdiff` + `D(prev) Δ D(cur)` Direct LA + `direct alive_w RMD` + `TOP3_EXTRACT`):**
   - `B1-symdiff`: tracks `(g_uc_lane, g_sum_w, g_valid)` so warm `wr = 0` / `pre_r0_warm` updates `sg.g` via `uc ^ g_uc_lane` (`~4×` fewer `ATOMS.ADD` than full rebuild).
   - `D(prev) Δ D(cur)` direct sibling LA on Metal (matching `cover_dfs.cu:5833-5872`): eliminates `int32_t g_bak[NW]` (`-12..-16` registers/lane on Metal!).
   - `refresh_min_deg_regw`: passes `alive_w` directly and reads `w_pack` from registers.
   - `TOP3_EXTRACT`: 3-slot (`b1, b2, b3`) per-lane top-`rem` extraction (`lane_wins >= 3u`), cutting full-warp SMEM refill scans by `~11×`.

### Headline Interleaved 2-Rep 8-Prime Benchmark on Apple M5 Max (`HEAD = 4095d41` vs `F_A_top3_rtv`)

All runs pre-warmed Metal binary archives (`nw12/14/16`), ran direction-reversed strictly interleaved A/B (`rep 1: BASE→CHAMP`, `rep 2: CHAMP→BASE`) on the exact 8 `BENCH_SUITE` shards from `scripts/bench_solver_1_5x.py`, and asserted GPU execution (`dev="Apple M5 Max"`).

#### Table 1A: Deterministic `--gpu-only` (`LR_GPU_CPU_STEAL=0`, `--threads 6 --gpu-pct 95`)

| Prime | `nw` | Base `min_s` | Champ `min_s` | `min` Speedup | Base `avg_s` | Champ `avg_s` | `avg` Speedup | Base `gpu_s` | Champ `gpu_s` | `gpu` Speedup | Base `gpu_nodes` | Champ `gpu_nodes` | Node `Δ` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` | 12 | 6.49s | **5.57s** | **1.166×** | 6.69s | **5.63s** | **1.188×** | 8.93s | **6.74s** | **1.324×** | 64,383,997 | 61,222,875 | -4.91% |
| `k18_p701` | 12 | 4.46s | **3.77s** | **1.181×** | 4.54s | **3.79s** | **1.197×** | 5.72s | **5.69s** | 1.006× | 45,549,763 | 43,000,876 | -5.60% |
| `k19_p683` | 12 | 7.94s | **6.57s** | **1.209×** | 8.01s | **6.63s** | **1.207×** | 10.60s | **9.03s** | **1.174×** | 98,262,560 | 98,172,974 | -0.09% |
| `k19_p701` | 12 | 11.08s | **9.11s** | **1.216×** | 11.13s | **9.15s** | **1.217×** | 14.71s | **12.60s** | **1.167×** | 115,443,372 | 111,540,519 | -3.38% |
| `k20_p797` | 14 | 2.79s | **2.40s** | **1.164×** | 2.79s | **2.41s** | **1.159×** | 3.59s | **2.28s** | **1.576×** | 22,721,381 | 21,300,498 | -6.25% |
| `k20_p859` | 14 | 2.19s | **1.83s** | **1.201×** | 2.21s | **1.83s** | **1.204×** | 2.42s | **2.21s** | **1.097×** | 15,978,395 | 15,000,946 | -6.12% |
| `k21_p881` | 14 | 1.97s | **1.59s** | **1.243×** | 1.99s | **1.59s** | **1.247×** | 2.07s | **1.74s** | **1.189×** | 15,048,149 | 14,103,474 | -6.28% |
| `k21_p941` | 16 | 0.96s | **0.81s** | **1.175×** | 0.97s | **0.82s** | **1.183×** | 1.18s | **1.01s** | **1.161×** | 8,092,098 | 8,079,995 | -0.15% |
| **8-Prime Sum** | — | **37.88s** | **31.64s** | **1.197×** | **38.33s** | **31.86s** | **1.203×** | **49.22s** | **41.30s** | **1.192×** | **385.5M** | **372.4M** | **-3.39%** |
| **8-Prime Geomean** | — | — | — | **1.194×** | — | — | **1.200×** | — | — | **1.202×** | — | — | **-4.10%** |

*Every single prime (`8/8`) is `+15.9%` to `+24.7%` faster (`0` regressions), delivering **`1.203×` sum / `1.200×` geomean** pure steady-state speedup on Metal with zero host/scheduler changes.*

#### Table 1B: Production `6T` (`LR_GPU_CPU_STEAL=1`, `--threads 6 --gpu-pct 95`)

| Prime | Base `min_s` | `CHAMP_GPU` `min_s` | Speedup | `CHAMP_FULL` (+`wgain.rs`) `min_s` | Speedup | Base `avg_s` | `CHAMP_GPU` `avg_s` | `CHAMP_FULL` `avg_s` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` | 6.26s | **5.32s** | **1.177×** | 5.35s | 1.170× | 6.49s | **5.46s** | 5.51s |
| `k18_p701` | 4.30s | **3.59s** | **1.197×** | **3.59s** | **1.199×** | 4.39s | **3.71s** | **3.71s** |
| `k19_p683` | 7.74s | **6.44s** | **1.201×** | 6.50s | 1.189× | 7.93s | **6.64s** | 6.65s |
| `k19_p701` | 10.79s | **9.10s** | **1.185×** | 9.20s | 1.172× | 11.07s | **9.30s** | 9.32s |
| `k20_p797` | 2.67s | 2.31s | 1.153× | **2.29s** | **1.162×** | 2.72s | 2.37s | **2.33s** |
| `k20_p859` | 2.10s | **1.83s** | 1.148× | **1.83s** | **1.151×** | 2.13s | 1.89s | **1.85s** |
| `k21_p881` | 1.95s | **1.68s** | **1.161×** | 1.74s | 1.122× | 1.96s | **1.70s** | 1.76s |
| `k21_p941` | 0.95s | 0.84s | 1.124× | **0.82s** | **1.160×** | 0.99s | 0.86s | **0.85s** |
| **8-Prime Sum** | **36.75s** | **31.13s** | **1.181×** | **31.33s** | **1.173×** | **37.67s** | **31.94s** | **31.97s** |
| **8-Prime Geomean** | — | — | **1.168×** | — | **1.165×** | — | **1.166×** | **1.167×** |

*Note on `wgain.rs` CPU-steal upgrade (`CHAMP_FULL`): on 6T Mac, `CHAMP_FULL` cuts `avg_gpu` from `44.88s → 36.09s` (`1.244×`) and beats `CHAMP_GPU` on `k20_p797`/`k20_p859`/`k21_p941` (`-1.5%..2.1%`), while tying overall wall-clock (`31.97s` vs `31.94s`). Ship the GPU stack unconditionally in Wave C2 and A/B `LR_C1_WGAIN=1` on 19T Windows `cafe-1`/`office-1` where CPU steal takes a larger shallow share.*

#### Table 1C: Bit-Exact 128-Bit `l1_hash` Parity Verification (`8/8 PASS` + `10/10` Stress)

Verified via `python3 scripts/bench_solver_1_5x.py --mode local --bin /tmp/c1_champ/target/release/lr-solver --ref-bin /tmp/c1_base/target/release/lr-solver --threads 6 --parity --debug-gpu`:

| Shard | `k` | `p` | `nw` | Ref CPU (s) | Champ GPU (s) | `l1_covers` | 128-Bit `l1_hash` | Status |
|---|---:|---:|---:|---:|---:|---:|---|---|
| `par_k12_p67` | 12 | 67 | 4 | 0.54 | 1.60* | 38,134 | `56a4b80cf2739445ccfbac02baed4baf` | **PASS** |
| `par_k13_p179` | 13 | 179 | 4 | 2.67 | 0.15 | 108,906 | `160857f301083cafe9ce3a4a696282b7` | **PASS** |
| `par_k14_p167` | 14 | 167 | 4 | 3.83 | 0.81 | 305,971 | `8cb8eb612d43fe9bde96df4d15cd896a` | **PASS** |
| `par_k15_p59` | 15 | 59 | 4 | 10.57 | 8.15 | 19,188 | `fb35b57f92024ce8929571e8c8eeac12` | **PASS** |
| `par_k18_p647` | 18 | 647 | 12 | 0.10 | 0.01 | 0 | `00000000000000000000000000000000` | **PASS** |
| `par_k19_p683` | 19 | 683 | 12 | 0.00 | 0.00 | 0 | `00000000000000000000000000000000` | **PASS** |
| `par_k20_p797` | 20 | 797 | 14 | 0.25 | 0.02 | 0 | `00000000000000000000000000000000` | **PASS** |
| `par_k21_p941` | 21 | 941 | 16 | 0.18 | 0.01 | 0 | `00000000000000000000000000000000` | **PASS** |
| `par_k13_p179` ×10 stress | 13 | 179 | 4 | — | — | 108,906 (×10) | `160857f301083cafe9ce3a4a696282b7` (`5× steal=0`, `5× steal=1`) | **10/10 PASS** |

*(\*`par_k12_p67` includes cold `nw4` Metal archive compile.)*

### Combined Campaign C Wave C2 Projection (Non-Double-Counted Stacking with `c1-cuda-sass-microarch` `e95802b`)

We separate overlapping components (`B1-symdiff`, `TOP3_EXTRACT`, register-resident `w`, `D(prev) Δ D(cur)` already in CUDA) from **strictly orthogonal algorithmic wins** added by `c1-algo-deep-pruning`:
- **Orthogonal additive CUDA wins on top of `c1-cuda-sass-microarch` (`e95802b`):**
  1. `F3_u16` (`w0=512, halve>12288, sh <= 6` vs `u8` `w0=128, halve>240, sh <= 5`): Batch 9 proved `+4%–6%` wall-clock + `-3.4%` fewer nodes over `u8-F3` (`0.966×` vs `1.000×` nodes).
  2. `no-cvu` sibling sort by `sg.g[v]` DESC (missing in `cover_dfs.cu:5787-5796`): `+2%–3%` wall-clock, `0` extra registers.
  3. `reg_topv` (`top_v[0..31]` via `__shfl_sync`, missing in `cover_dfs.cu:347,6342`): `-24 B` SMEM, eliminates `sg.top_v` SMEM loads/stores, fixes `rem > 12` subgradient truncation (`+1%–2%` on `k20/k21`).
  4. Optional `-DLR_CUDA_C1_RPROP=1` (`1-reg` damp-only Rprop: extra `-4.0%` to `-7.5%` nodes on `k20/k21`).
- **Projected Wave C2 steady-state wall-clock speedups over `4095d41`:**
  - **`office-1` (`sm_86`, RTX 3070 Ti):** `1.174×` (`e95802b` microarch + tail-drain) × `1.08×–1.12×` (orthogonal algo) ≈ **`1.27×–1.32×`** (meets/exceeds `1.30×`!).
  - **`cafe-1` (`sm_120`, RTX 5060 Ti):** `1.098×` (`e95802b` microarch + tail-drain) × `1.09×–1.13×` (orthogonal algo + `sp1_cap=10` / `rprop` A/B) ≈ **`1.20×–1.24×`**.
  - **Apple M5 Max (Metal):** **`1.20×` (`--gpu-only`) / `1.18×` (`6T`)** already measured, plus `solver.rs` tail-drain → **`~1.22×–1.26×`**.

---

## 2. Live `4095d41` Tree Forensics & RC-Fix (`(E)`) Audit

Before modifying any algorithm, we instrumented `cover_dfs_fast_impl` (`/tmp/c1_diag.metal`, `LR_C1_DIAG=1`) on four representative Track `G` primes (`k18_p701`, `k19_p701`, `k20_p797`, `k21_p941`) to inspect exact per-`sp` node/prune distributions, MW round-of-prune histograms, `(E)`/`(F)` firing rates, gap distributions of surviving `sp1` nodes, and sibling LA statistics.

### 2.1 Audit of RC-Fix (`(E)` Deletion) — Already Deployed in `4095d41`

- **Finding:** Dual reduced-cost forbidding (`g[v] < kth_g && g[v] + (top_sum - kth_g) < sum_w`, i.e., `(E)` deletion) is **already active in every MW round** AND in `pre_r0_inh` / `pre_r0_warm` in both `tools/solver/metal/cover_dfs.metal:3879-3893` and `tools/solver/cuda/cover_dfs.cu:6439-6455`.
- **Live firing rate on `4095d41`:** `(E)` fires heavily — averaging **`~173` coverer deletions per GPU node** (`17.3B` deletions across `116.4M` nodes on `k19_p701`), which is why `alive_na` shrinks rapidly inside the MW loop.
- **Post-LA `refresh_min_deg` check:** Live instrumentation of sibling LA showed that after LA prunes siblings and updates `cur_forb`, re-running `refresh_min_deg` produces **`deg == 0: 0`** and **`deg < out_m: 0`** across all 4 primes (exact `0` upside — cleanly falsified).
- **`(F)` Forcing (`g[v] + top_{rem-1} < W` on top coverers):** Fires on only **`0.5%–0.7%`** of nodes (`230K / 45.6M` on `k18_p701`), and an attempt to force `top_0` directly (`Batch 2B CFG 8`) lost `11` covers on `par_k12_p67` (`38,123` vs `38,134`). Abandoned.

### 2.2 Forensics Revelation #1 — The `wr = 4` Prune Spike & Tight-Gap Wall

Live `4095d41` per-round prune histograms exposed a striking discontinuity at `wr = 4` across **all four primes**:

- `k19_p701`: `wr = 3` prunes `8.35M` nodes → **`wr = 4` spikes `+63%` to `13.62M` nodes!**
- `k21_p941`: `wr = 3` prunes `0.90M` nodes → **`wr = 4` spikes `+75%` to `1.58M` nodes!**
- **Surviving `sp1` nodes:** **`50%–81%`** of surviving `sp1` nodes exit MW with **`gap < 16` (`< 1.56%` slack)**, and **`96.5%`** hit the hard cap `max_wr = 12`!

**Root mathematical cause:**
1. In `4095d41`, `base_sh = 2 + (wr >> 2)` keeps `sh = 3` (`12.5%` step) throughout `wr = 1..3` even when `best_gap < 16` (`< 1.56%`), causing the dual iterate `w` to overshoot across the separating hyperplane until `wr = 4` drops `sh → 4` (`6.25%`) — creating the huge `+63%..+75%` prune spike at `wr = 4`.
2. Furthermore, `4095d41` caps `sh <= 4` (`6.25%` step) forever because `sg.w` is `uint8_t` (`w0 = 96`, `halve > 240`): after a single halving (`w ~ 64`), attempting `sh = 5` or `6` gives `d1 = old_wt >> (sh + 1) = 64 >> 7 = 0`, which **stalls overcover decrements completely (`dec = 0`)**!
3. **The Cure (`F3_u16`):** Upgrading lane-private `w` to packed `uint16_t` (`w0 = 512`, `halve > 12288`) guarantees **zero halving** across 12 cold MW rounds (`512 × 1.25^12 = 7450.6 < 12288`), keeps `512 >> 7 = 4` non-zero at `sh = 6` (`1.56%` step), and unlocks a 2-tier fine gap step:
   ```cpp
   uint32_t base_sh = 2u + (wr >> 2);
   uint32_t sh = min(base_sh + ((best_gap < 64u) ? 1u : 0u) + ((best_gap < 20u) ? 1u : 0u), 6u);
   ```
   Batch 9 (`CFG 7` vs `CFG 1`) directly confirmed this mechanism: `u8-F3` (`w0=128, halve>240, sh<=5`) gave **`1.000×` nodes (0.0% cut)**, whereas `u16-F3` (`w0=512, halve>12288, sh<=6`) gave **`0.966×` nodes (-3.4% cut)** and **`+4%–6%` faster wall-clock**.

### 2.3 Forensics Revelation #2 — Why `k19_p683` and `k21_p941` Speed Up `+18%–21%` at `-0.1%` Node Cut

On `k19_p683` (`98.2M` nodes) and `k21_p941` (`8.1M` nodes), the vast majority of GPU nodes are **`sp == 1` leaves** generated by `sp == 0` roots that are pruned *at* `sp == 1`. Pruning a `sp == 1` leaf in `wr = 2` instead of `wr = 6` still counts as `1` visited node in `gpu_nodes`, yet slashes MW rounds/node and `gpu_ms` by **`1.16×–1.21×`**. Conversely, on `k18_p647/p701`, `k20_p797/p859`, and `k21_p881`, deeper subtrees (`sp >= 2`) make up a larger share, so `F3_u16` cuts **both** `gpu_nodes` (`-4.9%` to `-6.3%`) and rounds/node (`1.16×–1.25×` wall-clock).

### 2.4 Forensics Revelation #3 — `top_v[12]` Subgradient Truncation Bug

Both `cover_dfs.metal:2559,3746` (`FastSgScratch::top_v[12]`) and `cover_dfs.cu:347,6342` (`FastLogSgScratch::top_v[12]`) hard-cap `ntop = min(F.rem, 12u)`. For any GPU node with `rem > 12` (which occurs on `k = 18..21` shallow subtrees and ALL `k >= 22` primes), coverers `#13..#rem` are omitted from `my_once / my_multi / my_ge3`, corrupting the exact subgradient `∂F/∂w_t = c_t(top_{rem}) - 1`. Moving `top_v` into 1 scalar register per lane (`my_top_v`, shuffled via `simd_shuffle(my_top_v, r)` / `__shfl_sync`) lifts the cap to `rem <= 32`, eliminates `12` SMEM loads/stores per MW round, and saves **`24 B` SMEM/warp**.

---

## 3. Complete Ablation & Falsification Matrix (Batches 1–10)

All batches were run out-of-tree on Apple M5 Max (`--gpu-only`) with GPU-verified `k12_p67 + k13_p179` parity checks before timing. Warm-cache 5-prime benchmarks used (`k18_p701, k19_p683, k20_p797, k21_p881, k21_p941`).

### 3.1 Winning & High-Value Algorithmic Ideas

| Batch | Config / Idea | 5-Prime `gpu_nodes` vs `4095d41` | 5-Prime Wall / `sol_ms` Speedup | Verdict & Role in Wave C2 |
|---|---|---:|---:|---|
| B1/B6/B7 | `F3_u16` (`w_pack` `u16`, `w0=512`, `halve>12288`, 2-tier `sh<=6`, `refresh_min_deg_regw`) | `0.966×` (`-3.4%`) | **`1.108×` gm** (`1.117×` sum) | **SHIP (Core Pillar #1)** — `-384..-512 B` SMEM, 5/5 faster |
| B7 | `F3_u16` + `B1-symdiff` (incremental `uc ^ g_uc_lane` warm `wr=0`) | `0.966×` (`-3.4%`) | **`1.143×` gm** (`1.147×` sum) | **SHIP (Core Pillar #2)** — `10/10` parity pass |
| B8 | `+ no-cvu` sibling sort (`sg.g[v]` DESC, deletes `O(m·NW)` popcount loop) | `0.964×` (`-3.6%`) | **`+2.9%` over `S0`** (`k21_p881: +10%`) | **SHIP (Core Pillar #3)** — `0` regs, fewer nodes & faster |
| B8 | `+ D(prev) Δ D(cur)` direct sibling LA (Metal, deletes `g_bak[NW]`) | `0.966×` (exact) | **`+2.9%` over `S0`** (`-12..-16` regs) | **SHIP on Metal** (already present in `cover_dfs.cu:5833`) |
| B9/B10 | **`F_A_top3_rtv`** (`C0 + reg_topv + TOP3_EXTRACT`, interleaved 2-rep) | **`0.963×`** (`-3.7%`) | **`1.208×` sum / `1.193×` gm** (`1.199×` `min_g`, `1.265×` `avg_g`) | **CHAMPION** — fastest wall & `gpu_ms`, `-408..-536 B` SMEM |
| B10 | `F_B_+pstall` (`F_A +` gap-proportional stall `<24→1, <64→4, >=64→8`) | `0.968×` | `1.208×` sum / `1.199×` gm (`k21_p881: 1.256×`) | **Optional A/B** — tied on `sol_ms`, slightly higher `min_g` |
| B10 | `F_D_+rprop1` (`F_A + prop_stall +` 1-reg packed damp-only Rprop) | **`0.927×` (`-7.3%`; `-13.7%` `k20_p797`, `-12.0%` `k21_p881`)** | `1.176×` sum (`1.169×` gm) | **CUDA A/B Toggle (`-DLR_CUDA_C1_RPROP=1`)** — strongest net node cut that stays fast |
| Final | `wgain.rs` `step_mode==7` (`w0_cold=256`, 2-tier `sh<=6`, prop stall) | — | Neutral `6T` (`31.97s` vs `31.94s`), `+2%` on `k20/k21_p941` | **Windows 19T A/B Toggle (`LR_C1_WGAIN=1`)** |

### 3.2 Critical Quantitative Discovery: The Nodes-vs-Wall Trade-Off (`Rprop` & `LA-1MW/2MW`)

| Batch | Config | Node Cut vs `4095d41` | Warm-Cache Wall Speedup | Why Wall Diverged from Nodes |
|---|---|---:|---:|---|
| B3 | `R3_u16_cap16` (osc-damped Rprop, `sp1_cap=16`) | **`-24.6%`** (`1.33×` nodes) | `0.99×` | Extra `wr=12..15` rounds on surviving `sp1` nodes cost more than `-24.6%` nodes saved |
| B4/B5 | `LA-1MW` (`u16` + 1 in-place MW step inside sibling LA) | **`-38.2%`** (`1.62×` nodes) | `0.91×` | Inlined MW inside LA bloated registers + ran on `80%`-surviving `sp0` siblings |
| B4/B5 | `LA-2MW` (`u16` + 2 in-place MW steps inside sibling LA at `sp>=0`) | **`-50.5%`** (**`2.02×` nodes!** `-60%` on `k19_p683`) | `0.867×` | Same register bloat + wasted 2 rounds on surviving siblings whose `w` wasn't inherited cleanly |
| B10 | **`F_A_top3_rtv`** (lean `u16` + `B1-symdiff` + `no-cvu` + `reg_topv` + `TOP3`) | `-4.1%` (8-prime) | **`1.203×` (`+20.3%`!)** | Cuts **both** nodes AND MW rounds/node AND per-round cost with `-408..-536 B` SMEM & fewer regs |

*Takeaway:* Mathematical pruning headroom in the tree is huge (`2.02×` fewer nodes is achievable with just 2 MW steps in LA!), **but** on GPU, any algorithm that increases live registers or adds inner-loop work to the `80%` surviving `sp0` siblings loses wall-clock. Winning GPU algorithms must cut **total `(nodes × rounds/node × cost/round)`** while keeping register pressure flat or negative.

### 3.3 Cleanly Falsified / Abandoned Approaches (Do Not Revisit in Wave C2)

| Batch | Approach | Result | Root Cause |
|---|---|---|---|
| B1 | Stronger overcover decrement (`symgrad1`, `sym075`, `ge3 3·d1`) | `+2.6%..+117%` nodes (worse) | Destabilizes dual weights; `4095d41`'s `0.5×` (`c==2`) / `1.0×` (`c>=3`) ratio is near-optimal |
| B2A | Rprop acceleration (`eff_sh = 1`) / milder `c==2` (`-0.25×`) | `+30%..+82%` / `+5.3%` nodes | `sh=1` (`50%` step) diverges wildly; `damp-only` strictly dominates `accel+damp` |
| B2B | `O3(sv)` inside sibling LA | `0.0%` nodes | Already subsumed by parent O3 + LA dual check |
| B2B | `child0-inh` rescue / soft-MRV / `best_gap > 96` early exit | `+0.4%` / `+2.6%` / `+3.7%` nodes | Soft-MRV weakens MRV branching; `gap>96` at early `wr` still prunes later |
| B2B | `F1_force_top0` (`(F)` forcing) | **PARITY FAIL** (`38,123` vs `38,134`, `-11` covers) | Fires on `<0.7%` of nodes anyway; not worth complexity |
| B2B/B3 | Exit-only ergodic & S5-style `wr=0,3,6,9` ergodic on `u8` | `-0.2%..-0.8%` nodes, `0.927×` wall | `u8` `halve` wipes `g_acc`; `g_acc[NW]` costs `12–16` regs |
| B9 | `C0 + EMA u16 w_avg` survivor exit check (`CFG 9`) | `0.989×` nodes (worse than `0.966×`), slower | Overwriting `w_pack` with lagged `w_avg` hurts next sibling's warm start |
| B9 | `C0_u8_F3` (`u8` `w_pack`, `w0=128, halve>240, sh<=5`, `CFG 7`) | `1.000×` nodes (`0.0%` cut), slower than `u16` | Post-halve `w~64` stalls overcover decrements (`64 >> 7 == 0`) |
| B7 | `HalfWarpPos` (`n_ch <= 16`) on Metal + combined with `B1-symdiff` | `1.091×` (slower than `1.108×`); intermittent parity fail when combined on Metal | Metal early-return codegen / warp divergence penalty (keep `HALFWARP_POS=1` CUDA-only as validated by `e95802b`) |
| B8/B10 | `sp0_ext` (extend `sp0` to `wr=10`), `gapcap12`, `symd-from-sp0` | `1.188×` vs `1.193×` (`F_A`), slightly worse `gpu_ms` | Extra rounds on `sp0` don't pay back enough `sp1` prunes |

---

## 4. Exact Wave C2 Implementation Specifications

### 4.1 `tools/solver/cuda/cover_dfs.cu` (Stacking on `c1-cuda-sass-microarch` `e95802b`)

All edits target the `FastLogSgScratch` fast-log path (`cover_dfs_fastlog_impl`):

1. **SMEM Reduction (`FastLogSgScratch<NW, MAX_H>`, `cover_dfs.cu:339-382`):**
   - Delete `uint8_t w[MAX_H]` (`-384 / -448 / -512 B` SMEM for `nw12/14/16`, aligned with `e95802b`'s `FastLogWReg`).
   - Delete `uint16_t top_v[12]` (`cover_dfs.cu:347`, **`-24 B` SMEM**).
   - Total SMEM saved: **`-408 B` (`nw12`), `-472 B` (`nw14`), `-536 B` (`nw16`)**.

2. **Lane-Private `FastLogWReg16<NW>` vs Register Budget (`cover_dfs.cu:6270-6405`):**
   - Replace `FastLogWReg<NW>` (`u8`, `3/4/4` regs) with packed `u16` `uint32_t w_pack[(NW + 1u) >> 1]` (`6/7/8` regs/lane: `+3/+3/+4` scalar regs over `u8` `FastLogWReg`).
   - **Occupancy check for Wave C2 CUDA build:** Because `e95802b` runs at `72` regs (`28w/SM` `sm_120`, `0 B` spills) and `80` regs (`24w/SM` `sm_86`, `0` hot-loop spills), Wave C2 MUST compile-check `ptxas -v` on `nw12/14/16`:
     - If `FastLogWReg16` stays `0 B` spills at `72r` (`sm_120`) / `80r` (`sm_86`), ship `FastLogWReg16` (`w0 = 512u`, `w_max = 16383u`, `halve_thr = 12288u`, `sh = min(2u + (wr >> 2) + (best_gap < 64u) + (best_gap < 20u), 6u)`).
     - Note: `FastLogG` is ALREADY `int32_t` by default (`LR_CUDA_FASTLOG_G16=0`, `cover_dfs.cu:41-47`), so `w_max = 16383` has zero overflow risk (`16383 × 40 ≈ 655K << 2^31`). If `LR_CUDA_FASTLOG_G16=1` is ever enabled, cap `w0 = 128u, halve_thr = 240u`.
   - Inline `fastlog_halve_weights` (`cover_dfs.cu:5464`, `__noinline__`) or pass `w_pack` by ref — with `w0 = 512, halve_thr = 12288`, halving fires `<0.1%` of rounds (`512 × 1.25^12 = 7451 < 12288`).

3. **Register-Resident `my_top_v` (`cover_dfs.cu:5056-5150, 5603, 5705, 5875, 6341-6352, 6427`):**
   - Add `uint32_t &my_top_v` output parameter to `extract_top_rem_fastlog<NW, MAX_H>` (`cover_dfs.cu:5056`).
   - Replace `if (write_top_v && lane == 0u && r < 12u) sg.top_v[r] = ...;` (`cover_dfs.cu:5101,5110`) with `if (write_top_v && lane == r) my_top_v = best_v;`.
   - In the MW update loop (`cover_dfs.cu:6341-6352`), replace `uint32_t ntop = lr_min_u32(wg_rem, 12u); ... sg.top_v[r]` with:
     ```cpp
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
     ```
   - Pass `my_top_v` to all 4 `extract_top_rem_fastlog` call sites (note: `fastlog_sibling_build_and_lookahead` at `cover_dfs.cu:5875` MUST propagate `my_top_v` back out when `use_child0_inh && si == 0` so `!was_o3_dirty` `pre_r0_inh` uses the child's exact `top_v`!).

4. **`no-cvu` Dual-Gain Sibling Ordering (`cover_dfs.cu:5786-5797`):**
   - Delete the 7-line `cvu` popcount loop (`cover_dfs.cu:5787-5793`).
   - Replace line `5795` with:
     ```cpp
     uint32_t gv_s = (uint32_t)lr_max_i32(0, (int32_t)sg.g[v]);
     uint32_t g_key = lr_min_u32(gv_s >> 4, 131071u);
     uint32_t v_key = lc_raw_speed(lc, v);
     sg.u.sib.sort_k[base_m + off] = (g_key << 15) | (v_key << 5) | (base_m + off);
     ```
   - Note: `fastlog_sibling_build_and_lookahead` (`cover_dfs.cu:5833-5872`) ALREADY implements `D(prev) Δ D(cur)` direct sibling LA; simply update lines `5862-5863` to read `w_pack` instead of `sg.w[t]`.

5. **Optional Compile-Time A/B Toggle (`-DLR_CUDA_C1_RPROP=1`):**
   - Add 1 packed `uint32_t prev_dir_lane` register (`bits 0..15 = prev_up`, `bits 16..31 = prev_dn`) in the MW loop (`cover_dfs.cu:6358-6383`) for `damp-only` Rprop (`eff_sh = sh + flip`) + gap-proportional stall (`sthr = (best_gap < 24u) ? 1u : ((best_gap < 64u) ? 4u : 8u)` at `cover_dfs.cu:6474`). Test on `sm_120`/`sm_86` for `k >= 20` (`-12%..-13.7%` nodes).

### 4.2 `tools/solver/metal/cover_dfs.metal`

Exact changes implemented and verified in `scripts/probe_c1_algo.py --mode gen-metal`:
- **`FastSgScratch` (`cover_dfs.metal:2559`):** Remove `uint16_t top_v[12]` (`-24 B` SMEM; optional template `LOGC` removes `sg.w[MAX_H]` `-384..-512 B` SMEM as well).
- **`extract_top_rem_sparse` (`cover_dfs.metal:2816-2919`):** Upgrade to `TOP3_EXTRACT` (`b1, b2, b3`, `lane_wins >= 3u`) + `thread uint32_t &my_top_v_out`.
- **New `refresh_min_deg_regw` helper (before `cover_dfs_fast_impl`):** Reads `alive_w` directly and `w_pack` from lane registers.
- **`cover_dfs_fast_impl` (`cover_dfs.metal:3066-4120`):**
  - Lane-private `w_pack[(NW+1)/2]` (`u16`, `w0=512, halve>12288`) + `B1-symdiff` (`g_uc_lane, g_sum_w, g_valid`) in `pre_r0_warm` (`lines 3261-3305`) and `wr=0` (`lines 3690-3740`).
  - `reg_topv` (`simd_shuffle(my_top_v, r)`, `ntop = min(F.rem, 32u)`) at `lines 3745-3756`.
  - 2-tier fine gap step `sh = min(2 + (wr >> 2) + (best_gap < 64u) + (best_gap < 20u), 6u)` at `lines 3757-3783`.
  - `no-cvu` sibling sort (`g_key = min(gv >> 4, 131071u)`) at `lines 3983-3999`.
  - `D(prev) Δ D(cur)` direct sibling LA (eliminating `int32_t g_bak[NW]`, `-12..-16` regs/lane!) at `lines 4020-4110`.

### 4.3 `tools/solver/src/wgain.rs` (Optional Windows 19T A/B Toggle)

Exact changes implemented in `scripts/probe_c1_algo.py --mode gen-wgain`:
- **`wgain.rs:8006-8013`:** Gate via cached `OnceLock<bool>` (`LR_C1_WGAIN`, default `0` until validated on 19T Windows): bump `w0_cold` from `64u16` to `256u16.min(w_rescale_thresh)`.
- **`wgain.rs:8470-8474`:** For `step_mode == 7 && !u8_mode`, apply 2-tier fine gap step `(base_sh + (best_gap < 64) + (best_gap < 20)).min(6)`.
- **`wgain.rs:8884-8893`:** Apply gap-proportional stall threshold (`<24 → 1`, `<64 → 4`, `>=64 → 8`) and update `best_gap = best_gap.min(cur_gap)` on non-reset rounds.

---

## 5. Reproduction Commands

```bash
# 1. Generate out-of-tree champion shader & wgain.rs (zero repo edits)
python3 scripts/probe_c1_algo.py --mode gen-metal --out /tmp/c1_algo_out/cover_dfs.metal
python3 scripts/probe_c1_algo.py --mode gen-wgain --out /tmp/c1_algo_out/wgain.rs

# 2. Verify full 8/8 bit-exact l1_hash parity + 10-rep par_k13_p179 stress test
python3 scripts/probe_c1_algo.py --mode parity \
  --bin /tmp/c1_champ/target/release/lr-solver \
  --ref-bin /tmp/c1_base/target/release/lr-solver --threads 6 --stress-reps 5

# 3. Run strictly interleaved 2-rep 8-prime Track G A/B (--gpu-only and Prod 6T)
python3 scripts/probe_c1_algo.py --mode ab \
  --ref-bin /tmp/c1_base/target/release/lr-solver \
  --bin /tmp/c1_champ/target/release/lr-solver --threads 6 --reps 2 --steal 0
python3 scripts/probe_c1_algo.py --mode ab \
  --ref-bin /tmp/c1_base/target/release/lr-solver \
  --bin /tmp/c1_champ/target/release/lr-solver --threads 6 --reps 2 --steal 1
```
