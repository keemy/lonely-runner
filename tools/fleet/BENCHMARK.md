# Cluster Benchmark & High-`k` Time Estimate Table (`k = 12..21`)

**Date:** 2026-12-11 *(Wave 11 Update: Unobstructed High Prime-Power Gates `2^8=256, 2^9=512, 3^5=243, 3^6=729, 5^4=625, 23^2=529, 29^2=841` + Wave 9/10 `WSqrt+HKZ3+Deg2` `k = 12..21` Budgets & 3-GPU `@ 95%` ETAs; Live CUDA `lr_hybrid.exe` `sm_120`/`sm_86` Benchmarks)*  
**Cluster Hardware (3 GPU worker nodes = `2.90×` single RTX 5060 Ti on `lr-solver`; `2.82×` `NW=4` / `2.72×` `NW=8` on `lr_hybrid --gpu`):**
- **`cafe-1`** (`DESKTOP-PEHJEGU`, `100.94.45.40`): Intel Core Ultra 7 265K (20T; fleet worker deployed at `--util-pct 95` = **19T**, `--priority below-normal`; `85%` baseline ETAs below scale `~1.08×` faster @ 95%) + **NVIDIA GeForce RTX 5060 Ti (16 GB, `sm_120`)** (**`1.00×`** baseline).
- **`cafe-2`** (`DESKTOP-ENJQTIE`, `100.73.190.101`): Identical Intel Core Ultra 7 265K (19T @ 95%) + **NVIDIA GeForce RTX 5060 Ti (16 GB, `sm_120`)** (**`1.00×`** baseline).
- **`office-1`** (`desktop-office-1` / `PC`): Intel Core i7-12700K (20T; 19T @ 95%) + **NVIDIA GeForce RTX 3070 Ti (8 GB, `sm_86`)**, live-measured at **`15.33M` GPU nodes/s ≈ `0.90×`** of RTX 5060 Ti on `lr-solver` `nw12` (**`0.80×–0.84×`** on `lr_hybrid` `NW=4`, **`0.72×`** on `lr_hybrid` `NW=8`) → **3-GPU cluster effective rate = `2.90×`** (`lr-solver`) / **`2.82×`** (`lr_hybrid` `NW=4`) / **`2.72×`** (`lr_hybrid` `NW=8`).
- **Coordinator / Auditor:** Apple M5 Max (`ns-macbook-pro`, 18 cores, 40-core Metal GPU), hosting [`tools/fleet/server.py`](server.py) ([`fleet.db`](fleet.db)) over Tailscale.

**Solver Binaries (v2 + Wave 6/7/8 Stack):**
- **Top-Prime Cover Solver (`lr-solver-fast.exe`, v2 + B1 `LogCDFS` CUDA):** AVX2 `x86-64-v3` + CUDA `sm_120` (`cafe-1`/`cafe-2`) / `sm_86` (`office-1`), Stage 2 `LR_DOM3=1`, `LR_GPU_DBUF_PACE=1`, packed `FastSgScratch` / `CH_CAP=192`, `nw20_u8`, order-independent 128-bit additive `l1_hash`, and **B1 `LogCDFS` (`cover_dfs_fastlog_nw*`, default ON for prime `p`)** replacing `61–157 KB` SoA cover tables with `≤ 8 KB` discrete-log Hankel sliding-window tables (**live RTX 5060 Ti speedup: `1.25×` on `nw10`/`nw12` scaling to `1.63×` on `nw20`**, `15/15` bit-exact `l1_hash` parity; composite `PrimePowerGate` moduli `qᵉ` keep the legacy fast kernel automatically).
- **Floor-Prime Accelerators (`lr_hybrid.exe --gpu` B5 CUDA + `lr_tree_pure` + Concrete-`Q`):** Purpose-built two-kernel GPU `cov2` minimal-cover + streaming census-lift engine (`hybrid_dfs.{metal,cu}`, built for both `sm_120` & `sm_86` with `0` warnings, `9/9` CUDA unit tests PASS, `9/9` live `k = 18` bit-exact `l1_hash` parity on both GPUs, and deployed across `cafe-1`/`cafe-2`/`office-1` alongside Wave 8 `worker.py`), achieving live **`19.07M` L1/s (`18.42M` cens/s) on RTX 5060 Ti (`sm_120`)** and **`15.72M` L1/s (`15.17M` cens/s) on RTX 3070 Ti (`sm_86`)** on `k = 18, p = 173` (**`1.79×` / `1.47×` vs Apple M5 Max Metal** and **`100.000%` GPU Kernel-2 census closure / `cpu_fb = 0`** across `23.89M+` covers), combined with pure-kernel **Concrete-`Q`** thresholds (`CompositeTightConcreteQ.lean`, `ConcreteQCertsK18.lean` covering `130/130` primes `p ∈ [19, 773]` with `min Q = 158`, `ConcreteQCertsK20.lean` covering `124/124` primes `p ∈ [23, 743]`, `ConcreteQCertsK20D5.lean`) cutting dyadic lift depth by `10×–100×` (`L = 1..8`).

---

## 1. Audited Full Cluster Benchmarks (`k = 12..16`, S6 Track G, v2 Re-Run)

All five v2 runs (`k12_g_v2`..`k16_g_v2`, executed on 2 nodes `cafe-1 + cafe-2` prior to `LogCDFS` & `office-1`) are recorded in [`tools/fleet/fleet.db`](fleet.db), 100% audited with minimal scalar CPU reference replays (`audit.py --ref-cpu`, [`audit_k12_v2.json`](audit_k12_v2.json)–[`audit_k16_v2.json`](audit_k16_v2.json)) confirming shard completeness, exact `LR_SHARD_INFO` work-item partition sum, `ln(D) + ∑ ln(p) ≥ B`, zero bad survivors, and **bit-for-bit 128-bit `l1_hash` parity** across Windows CUDA/AVX2 workers and macOS scalar `--ref-cpu` replays, and exported as tamper-evident **`lr-proof-bundle-v2`** packages in [`proof_bundles/`](../../proof_bundles/) (`SHA256SUMS` + `repro/verify_bundle.py` + live `--replay 2 --ref-cpu` PASS).

| `k` (`n`) | Run ID | Bound `B` (`D₀`) | Chain / Expect | Primes (`#`, range) | Shards | **v2 1-Node Sum** *(v1 raw)* | **v2 2-Node Wall** *(v1 raw)* | Total Nodes (`CPU + GPU`) | Avg Rate v2 (`M/s`) | `l1_covers` | 128-bit `total_l1_hash` | Proof Bundle |
|---:|---|---:|---|---|---:|---:|---:|---:|---:|---:|---|---|
| **12** (`11`) | `k12_g_v2` | `173.7268` (`27,720`) | `2,2,3` / `EMPTY` | `33` (`67..251`) | `33` | **3.8s** *(3.7s)* | **7.7s*** *(16.5s)* | `0.013B` | **3.30**† | `4,346,747` | `f55790b16720d8868d5cb49de8080a80` | [`k12`](../../proof_bundles/k12) |
| **13** (`12`) | `k13_g_v2` | `214.5499` (`360,360`) | `2,2,2,2` / `TIGHT` | `36` (`179..401`) | `54` | **27.1s** *(22.5s)* | **22.5s*** *(20.1s)* | `0.387B` | **14.30** | `2,511,182` | `791ef9bbd726e6c9d2a653239d342e25` | [`k13`](../../proof_bundles/k13) |
| **14** (`13`) | `k14_g_v2` | `265.3835` (`360,360`) | `2,2,2,2,7` / `EMPTY` | `46` (`131..401`) | `91` | **3.63m** (`217.8s`) *(3.42m)*‡ | **2.15m** (`128.9s`) *(2.07m)* | `2.033B` | **9.34**† | `79,954,572` | `518b037f30b22a61413ab1f51d10efc` | [`k14`](../../proof_bundles/k14) |
| **15** (`14`) | `k15_g_v2` | `314.3662` (`360,360`) | `2,3,5` / `EMPTY` | `52` (`191..509`) | `203` | **24.64m** (`1,478.4s`) *(48.69m old / 27.0m v1 recal)*§ | **13.01m** (`780.4s`) *(25.82m)* | `34.219B` | **23.15** | `316,317,243` | `99241221d6e97902657cbaf8313fa8e7` | [`k15`](../../proof_bundles/k15) |
| **16** (`15`) | `k16_g_v2` | `375.3193` (`720,720`) | `2,2,2,2` / `EMPTY` | `62` (`191..571`) | `436` | **4.54h** (`16,342.7s`) *(5.76h mix / 4.36h v1 recal)*‖ | **2.31h** (`8,333.6s`) *(3.49h)* | `279.515B` | **17.10** | `5,564,767,062` | `ca783a6cb57b8ae713d2f0dc4f6c65d4` | [`k16`](../../proof_bundles/k16) |

\* *Queue overhead on sub-second tasks:* For `k12_g_v2`, `cafe-1` (`13` shards, `2.12s`) and `cafe-2` (`20` shards, `1.72s`) finished in `7.70s` wall. For `k13_g_v2`, `cafe-1` (`24` shards, `13.10s`) and `cafe-2` (`30` shards, `13.96s`) finished in `22.46s` wall (`~8.5s` HTTP/CUDA-init across 54 tiny shards).  
† *Lifting-heavy small primes & CUDA init* lower average `nodes/s` on `k = 12` (`p = 67..199`) and `k = 14` (`p = 131..241`, `80.0M` `l1_covers`).  
‡ *`LR_SAT_JOINT` tuning on `k = 14` (`[2,2,2,2,7]`):* Keep `LR_SAT_JOINT=0` when `dom_dfs_prime_lift` already dominates (`k = 14`: `617.2s → 217.8s` 1-node), and `LR_SAT_JOINT=1|2` for deep composite chains (`k = 20 [2,2,5,7]`, `k = 21 [3,7,7]`).  
§ *`k = 15` (`[2,3,5]`) `LR_DOM3=1` speedup:* `50.35s → 13.41s` (`3.75×`) on `p = 191`; `1.98×` faster end-to-end (`48.69m → 24.64m` 1-node; `1.89×` 2-node efficiency).  
‖ *`k = 16` (`[2,2,2,2]`) v2 full-cluster run:* `3.49h → 2.31h` (`1.51×`, **`1.961×` cluster efficiency** across `cafe-1` `8,073.6s` / `cafe-2` `8,269.1s`).

---

## 2. Live Hardware Calibration Anchors (`k = 17..21`, `LogCDFS` CUDA & `office-1` RTX 3070 Ti)

All high-`k` projections combine:
1. **Validated tree-size anchors (`Nodes`):** Ground-truth stratified shards (`LR_SPLIT_DEPTH=3`) for `k = 17` (`p = 331, 449, 571, 643, 661`) and `k = 18` (`p = 449`) plus exact Horvitz-Thompson `LR_SAMPLE` (`N = 400..800`, 0 timeouts, validated within `0.85×–1.13×`) for `k = 18..21` (`p = 557..1049`).
2. **Live RTX 5060 Ti (`cafe-1`/`cafe-2`) v2 + `LogCDFS` CUDA throughput (`85%` util):**
   - Baseline v2 steady-state probes across `nw7`..`nw20_u8` (`p = 331..1049`).
   - **Live `LogCDFS` CUDA speedup (`cover_dfs_fastlog_nw*`, default ON for prime `p`):** measured **`1.25×` on `nw10`/`nw12`** scaling smoothly to **`1.63×` on `nw20`** as the replaced SoA tables grow from `42–61 KB` (`nw10`/`nw12`) to `157 KB` (`nw20`). Piece-wise multipliers used in Section 3:
     `nw4: 1.05×`, `nw7: 1.12×`, `nw8: 1.16×`, **`nw10: 1.25×` (measured)**, **`nw12: 1.25×` (measured)**, `nw14: 1.345×` *(linear interp.)*, `nw16: 1.44×` *(linear interp.)*, **`nw20: 1.63×` (measured)**.
3. **Live 3rd GPU node `office-1` (`desktop-office-1`, RTX 3070 Ti `sm_86`, 8 GB):** measured at **`15.33M` GPU nodes/s ≈ `0.90×`** of a single RTX 5060 Ti node (`cafe-1`/`cafe-2`), lifting total cluster throughput from `2.00×` → **`2.90×`** (`1.45×` hardware boost on top of `LogCDFS` and Wave 7/8 bound cuts).

| `k` (`n`) | Anchor `p` (`(p-1) mod k`, `nw`) | Nodes (`± 1σ`) | v2 Rate (`85%`) | **`LogCDFS` Mult** | **v2 + `LogCDFS` (`cafe-1/2`, `85%`)** | **1-Node Time (`LogCDFS`)** | **3-GPU Time (`2.90×`)** |
|---:|---:|---:|---:|---:|---:|---:|---:|
| **17** (`16`) | `331` (`7`, `nw7`) | `5.46e9` *(shard 1/8)* | `~31.6 M/s` | `1.12×` | **`~35.4 M/s`** | **2.6m** | **53s** |
| **17** (`16`) | `449` (`6`, `nw7`) | `3.67e10` *(shard 1/32)* | `26.1 M/s` | `1.12×` | **`29.2 M/s`** | **20.9m** | **7.2m** |
| **17** (`16`) | `571` (`9`, `nw10`) | `1.27e11` *(shards 1,129/256)* | `15.5 M/s` | **`1.25×`** | **`19.4 M/s`** | **1.82h** | **37.7m** |
| **17** (`16`) | `643` (`13`, `nw12`) | `2.25e11` *(shards 1,257/512)* | `14.2 M/s` | **`1.25×`** | **`17.8 M/s`** | **3.52h** | **1.21h** |
| **17** (`16`) | `661` (`14`, `nw12`) | `2.82e11` *(shards 1,257/512)* | `14.2 M/s` | **`1.25×`** | **`17.8 M/s`** *(~`19.9 M/s` @ 100%)* | **4.41h** | **1.52h** |
| **18** (`17`) | `449` (`16`, `nw7`) | `1.01e11` *(shards 0,64/128)* | `26.1 M/s` | `1.12×` | **`29.2 M/s`** | **57.6m** | **19.9m** |
| **18** (`17`) | `557` (`16`, `nw10`) | `4.25e11 ± 1.22e11` | `17.3 M/s` | **`1.25×`** | **`21.6 M/s`** | **5.5h** | **1.88h** |
| **18** (`17`) | `661` (`12`, `nw12`) | `1.96e12 ± 0.41e12` | `15.8 M/s` | **`1.25×`** | **`19.8 M/s`** | **27.6h** | **9.5h** |
| **18** (`17`) | `733` (`12`, `nw12`) | `4.02e12 ± 1.21e12` | `15.3 M/s` | **`1.25×`** | **`19.1 M/s`** | **58.4h** (`2.43d`) | **20.1h** |
| **19** (`18`) | `661` (`14`, `nw12`) | `6.62e12 ± 1.24e12` | `~13.0 M/s` | **`1.25×`** | **`~16.3 M/s`** | **4.7d** | **1.63d** |
| **19** (`18`) | `733` (`10`, `nw12`) | `1.67e13 ± 0.25e13` | `13.0 M/s` | **`1.25×`** | **`16.3 M/s`** | **11.9d** | **4.10d** |
| **19** (`18`) | `811` (`12`, `nw14`) | `3.47e13 ± 0.45e13` | `8.67 M/s` | `1.345×` | **`11.7 M/s`** | **34.4d** | **11.9d** |
| **20** (`19`) | `757` (`16`, `nw12`) | `1.24e14 ± 0.22e14` | `12.7 M/s` | **`1.25×`** | **`15.9 M/s`** | **90.4d** | **31.2d** |
| **20** (`19`) | `887` (`6`, `nw14`) | `7.23e14 ± 1.23e14` | `9.38 M/s` | `1.345×` | **`12.6 M/s`** | **1.82y** | **228.8d** |
| **20** (`19`) | `937` (`16`, `nw16`) | `8.39e14 ± 2.65e14` | `~9.5 M/s` | `1.44×` | **`~13.7 M/s`** | **1.94y** | **244.8d** |
| **21** (`20`) | `859` (`18`, `nw14`) | `1.15e15 ± 0.23e15` | `12.3 M/s` | `1.345×` | **`16.5 M/s`** | **2.20y** | **277.3d** |
| **21** (`20`) | `967` (`0`, `nw16`) | `6.22e15 ± 1.43e15` | `11.1 M/s` | `1.44×` | **`16.0 M/s`** | **12.3y** | **4.25y** |
| **21** (`20`) | `1009` (`0`, `nw16`) | `7.63e15 ± 1.45e15` | `11.4 M/s` | `1.44×` | **`16.4 M/s`** | **14.7y** | **5.08y** |
| **21** (`20`) | `1049` (`19`, `nw20_u8`) | `5.39e15 ± 1.01e15` | `7.82 M/s` | **`1.63×`** | **`12.7 M/s`** *(~`14.7 M/s` @ 100%)* | **13.4y** | **4.62y** |
| **Node `office-1`** | RTX 3070 Ti (`sm_86`, 8 GB) | Live CUDA throughput | — | `LogCDFS` ON | **`15.33M` GPU n/s (`≈ 0.90×` RTX 5060 Ti)** | — | **Cluster `2.90×`** |

**Live B5 GPU `lr_hybrid.exe --gpu` Floor-Prime Anchors (Live CUDA `sm_120` & `sm_86` Deployed vs Apple M5 Max Metal; full tables in Section 4 & [`ideas/RESULTS_w9_cuda_hybrid_bench.md`](../../ideas/RESULTS_w9_cuda_hybrid_bench.md)):**
- `k = 18, p = 127` (`L = 4, Q = 508, NW = 4`): **RTX 5060 Ti `5.88M` L1/s (`4.26M` cens/s)** | **RTX 3070 Ti `4.87M` L1/s (`3.57M` cens/s, `0.83×`)** | M5 Max Metal `4.18M` L1/s (`2.95M` cens/s) — **`1.41×–1.45×` CUDA vs Metal**.
- `k = 18, p = 173` (`L = 1, Q = 173, NW = 4`): **RTX 5060 Ti `19.07M` L1/s (`18.42M` cens/s)** | **RTX 3070 Ti `15.72M` L1/s (`15.17M` cens/s, `0.824×`)** | M5 Max Metal `10.67M` L1/s (`10.32M` cens/s) — **`1.79×` CUDA `sm_120` / `1.47×` `sm_86` vs Metal** (`106×` `lr-solver` L1 rate).
- `k = 18, p = 211` (`L = 2, Q = 422, NW = 4`): **RTX 5060 Ti `15.34M` nodes/s (`3.85M` L1/s, `2.50×` faster wall than `lr-solver`)** | **RTX 3070 Ti `11.76M` nodes/s (`2.70M` L1/s, `0.77×`)** | M5 Max Metal `0.99M` L1/s — **`3.89×` CUDA `sm_120` vs Metal**.
- `k = 19, p = 151 / 173 / 211` (`Q₀ = 325`, Metal baseline): **`7.61M / 6.83M / 8.91M` cens/s (`20.3× / 31.2× / 10.5×`)**, `99.92%–99.99994%` closed directly on GPU (expected `~1.5×–2.0×` higher on RTX 5060 Ti CUDA).
- `k = 20, p = 127 / 151 / 211` (Concrete-`Q` `L = 2/4/2`, Metal baseline): **`0.65M / 1.54M / 3.15M` cens/s (`24.0× / 24.6× / 5.0×`)**.

---

## 3. Recalibrated High-`k` Full-Proof Time Estimate Tables (`k = 12..21`, 3-GPU Cluster)

**Analytic Bounds Stack:**
- **`k = 17` (`n = 16`):** Wave 1 pure-kernel `StagedCellsW17.lean` (`B = 441.1670`, `D₀ = 12,252,240`).
- **`k = 18..21` (`n = 17..20`):** Wave 8 pure-kernel **`Mix(.70, .50)` (`q(u) = 1 + (3/7)√u`) + `HKZ-3 (γ₃³ = 2)` + `BT#4a`** in [`LonelyRunner/Sieve/SqrtMetricW.lean`](../../LonelyRunner/Sieve/SqrtMetricW.lean) & [`StagedCellsWSqrt18..21.lean`](../../LonelyRunner/Sieve/StagedCellsWSqrt18.lean) (`M = 512, Q = 256`, strictly `[propext, Classical.choice, Quot.sound]`):
  - **Track `G` (`B_target`):** **`508.6450`** (`-3.75` vs Allikvere), **`579.7945`** (`-13.05`), **`665.1135`** (`-15.86`), **`759.5712`** (`-21.16`).
  - **Pure-Kernel Track `P` (zero `GenumCaps`, `B_target`):** **`516.1285`** (`-6.62`), **`597.4558`** (`-10.26`), **`683.9277`** (`-22.15`), **`778.7743`** (`-36.51`, **beating Allikvere Track `G` `780.73` by `-1.95` nats with ZERO `GenumCaps`!**).

**Decoupled Nodes × Piecewise-`nw` `LogCDFS` Model:** Inverse-variance weighted Bayesian log-linear tree-size regression (`b₀ = 0.39(k-1) ± 0.05(k-1)`, `β = 2.1(k-1)`):

$$N(k, p) = \exp\!\left(\hat{a}_k + \hat{b}_k (\ln p - \bar{x}_k) - 2.1(k-1)\,\frac{(p-1) \bmod k}{p-1}\right), \qquad T_{\text{1n}}(k, p) = \frac{N(k, p)}{R_{\text{v2}}\!\left(k, \mathrm{nw}(p)\right) \cdot \mathrm{LogCDFS}(\mathrm{nw}(p))}$$

with cost-per-nat optimal prime selection (`T_1n(k, p) / ln p`) and **3-GPU cluster time = `T_1n / 2.90`** (`cafe-1` `1.00×` + `cafe-2` `1.00×` + `office-1` `0.90×` @ 85% utilization; divide by `~1.13×` for dedicated 100% headless runs).

### A. Ready-to-Run Safe (`p ≥ 211`) + `PrimePowerGate` + Validated Floor (`[31]`, `[37]`) — Track `G` & Pure-Kernel Track `P`

| `k` (`n`) | Track & Bound `B` (`D₀`) | Best Ready-to-Run List (`PP + Validated Floor`) | **1 Node (`5060 Ti` + `LogCDFS`)** *(Base `none`)* | **1σ Range (`1-node`)** | **2-Node (`cafe-1+2`)** | **Current 3-GPU Cluster (`2.90×`)** *(100% headless)* | **Speedup vs Prior 2-Node W1** | **10 Nodes** | **100 Nodes** |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|
| **12–16** | Measured (`k12..16_g_v2`) | Audited v2 bundles (`k16`: `62p [191..571]`) | **4.54h** (`k16`, pre-LogC) | — | **2.31h** (`k16`) | **~1.3h** *(est. w/ LogC+3G)* | — | ~23m | ~2.3m |
| **17** (`16`) | `G` `W17`: **`441.17`** (`12.25M`) | **`5c_7c + [31]`**: `69p` (`31..643`) | **2.1d** (`50.3h`) *(2.6d)* | `2.0d – 2.2d` | **25.1h** (`1.05d`) | **`17.3h`** *(`15.3h`)* | **`1.78×`** | **5.0h** | **30m** |
| **18** (`17`) | `G` `WSqrt`: **`508.65`** (`12.25M`) | **`5c_7c`**: `79p` (`211..719`) | **27.6d** *(34.1d)* | `24.5d – 31.1d` | **13.8d** | **`9.5d`** *(`8.4d`)* | **`1.93×`** | **2.8d** | **6.6h** |
| **18** (`17`) | `G` `WSqrt`: **`508.65`** (`12.25M`) | **`q2_7c`** *(no `125`)*: `80p` (`211..719`) | **29.4d** *(34.1d)* | `26.1d – 33.2d` | **14.7d** | **`10.2d`** *(`9.0d`)* | **`1.80×`** | **2.9d** | **7.1h** |
| **18** (`17`) | **`P` (zero `GenumCaps`)**: **`516.13`** | **`q2_7c`**: `81p` (`211..719`) | **31.7d** | `28.0d – 35.8d` | **15.8d** | **`10.9d`** *(`9.7d`)* | **`1.67×`** | **3.2d** | **7.6h** |
| **19** (`18`) | `G` `WSqrt`: **`579.79`** (`232.8M`) | **`q2_7c + [37]`**: `90p` (`37..769`) | **243.9d** (`0.67y`) *(317.8d)* | `219d – 272d` | **121.9d** (`4.0 mo`) | **`84.1d`** (`2.8 mo`) *(`74.4d`)* | **`2.18×`** | **24.4d** | **2.4d** |
| **19** (`18`) | **`P` (zero `GenumCaps`)**: **`597.46`** | **`q2_7c + [37]`**: `93p` (`37..797`) | **317.8d** (`0.87y`) | `288d – 350d` | **158.9d** (`5.2 mo`) | **`109.6d`** (`3.6 mo`) *(`97.0d`)* | **`1.67×`** | **31.8d** | **3.2d** |
| **20** (`19`) | `G` `WSqrt`: **`665.11`** (`232.8M`) | **`5c_7c`**: `102p` (`211..877`) | **15.64y** *(19.59y)* | `13.8y – 17.7y` | **7.82y** | **`5.39y`** *(`4.77y`)* | **`2.40×`** | **1.56y** | **57.1d** |
| **20** (`19`) | `G` `WSqrt`: **`665.11`** (`232.8M`) | **`q2_7c`**: `102p` (`211..877`) | **16.44y** *(19.59y)* | `14.5y – 18.7y` | **8.22y** | **`5.67y`** *(`5.02y`)* | **`2.29×`** | **1.64y** | **60.0d** |
| **20** (`19`) | **`P` (zero `GenumCaps`)**: **`683.93`** | **`q2_7c`**: `105p` (`211..919`) | **19.59y** | `17.3y – 22.1y` | **9.80y** | **`6.76y`** *(`5.98y`)* | **`1.92×`** | **1.96y** | **71.6d** |
| **21** (`20`) | `G` `WSqrt`: **`759.57`** (`232.8M`) | **`q2_7c`**: `116p` (`211..983`, **no `nw20`**) | **115.8y** *(141.5y)* | `101y – 133y` | **57.9y** | **`39.9y`** *(`35.3y`)* | **`2.51×`** | **11.6y** | **1.16y** |
| **21** (`20`) | **`P` (zero `GenumCaps`)**: **`778.77`** | **`q2_7c`**: `119p` (`211..997`, **no `nw20`**) | **144.9y** | `127y – 165y` | **72.4y** | **`50.0y`** *(`44.2y`)* | **`2.01×`** | **14.5y** | **1.45y** |

### B. Concrete-`Q` + B5 GPU `lr_hybrid` (`10.5×–36.8×`) Lowered-Floor Lists (`p < 211`, Cover-Tree Cost + B5 Floor Feasibility†)

Combining **Wave 8 `WSqrt+HKZ3+BT4a`**, **`LogCDFS` CUDA**, **Concrete-`Q` (`L = 1..8`, `10×–100×` shallower dyadic chains)**, and **B5 GPU `lr_hybrid` (`hybrid_dfs.cu`, `10.5×–36.8×` census speedup on floor primes `p ∈ [127..211]`)** cuts total 3-GPU wall time by **`3.1×–20.4×`** vs the prior Wave 1 2-node baseline:

| `k` (`n`) | Track & Lowered-Floor Regime (`#p`, range) | Floor Accelerator | **1 Node (`5060 Ti` + `LogCDFS`)** | **1σ Range (`1-node`)** | **2-Node** | **Current 3-GPU Cluster (`2.90×`)** | **Total Speedup vs W1 2-Node** | **10 Nodes** | **100 Nodes** |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|
| **17** (`16`) | `G` `p ≥ 131 + 5c_7c`: `72p` (`131..593`) | `lr_hybrid` / `lr-solver` | **17.7h** | `16.8h – 18.7h` | **8.8h** | **`6.1h`** | **`6.3×`** | **1.8h** | **10.6m** |
| **18** (`17`) | **`G` Concrete-`Q` `p ≥ 131 + 5c_7c`**: `82p` (`131..647`) | Concrete-`Q` (`L ≤ 4`) + B5 (`36.8×`) | **12.5d** | `11.2d – 13.9d` | **6.2d** | **`4.3d`** *(`3.8d` @ 100%)* | **`4.9×`** | **1.2d** | **3.0h** |
| **18** (`17`) | **`P` Concrete-`Q` `p ≥ 163 + q2_7c`**: `83p` (`163..683`) | Concrete-`Q` (`L ≤ 2`) + B5 | **19.6d** | `17.5d – 21.9d` | **9.8d** | **`6.7d`** *(`6.0d` @ 100%)* | **`3.1×`** | **2.0d** | **4.7h** |
| **19** (`18`) | **`G` B5 Floor `p ≥ 127 + [37] + q2_7c`**: `94p` (`37..701`) | `Q₀ = 325` + B5 (`10.5×–31.2×`) | **88.5d** | `75.0d – 104.5d` | **44.3d** | **`30.5d`** (`1.0 mo`) | **`8.1×`** | **8.9d** | **21.2h** |
| **19** (`18`) | `G` Aggressive `p ≥ 31` excl. `+ 5c_7c`: `96p` (`31..643`) | `lr_tree_pure` + B5 | **49.3d** | `40.1d – 60.6d` | **24.6d** | **`17.0d`** | **`14.5×`** | **4.9d** | **11.8h** |
| **20** (`19`) | **`G` Concrete-`Q` B5 `p ≥ 127 + q2_7c`**: `106p` (`127..773`) | Concrete-`Q` (`L ≤ 4`) + B5 (`24.6×`) | **5.67y** | `4.71y – 6.83y` | **2.84y** | **`1.96y`** | **`7.9×`** | **207d** | **20.7d** |
| **20** (`19`) | `G` Concrete-`Q` `p ≥ 29` excl `{41,43,61}` `+ q2_7c`: `112p` (`29..739`) | `ConcreteQCertsK20` (`50/59` TIGHT) + B5 | **2.19y** | `1.71y – 2.80y` | **1.09y** | **`275.6d`** (`0.75y`) | **`20.4×`** | **79.9d** | **8.0d** |
| **21** (`20`) | **`G` B5 Floor `p ≥ 127 + q2_7c`**: `120p` (`127..881`) | `Q₀ = 2311` + B5 GPU `lr_hybrid` | **47.0y** | `38.3y – 57.6y` | **23.5y** | **`16.2y`** | **`7.7×`** | **4.70y** | **171.6d** |
| **21** (`20`) | `G` Aggressive `p ≥ 29` excl `{43}` `+ q2_7c`: `127p` (`29..839`) | `lr_tree_pure` (`[41]` `5.2s`) + B5 | **20.1y** | `15.3y – 26.4y` | **10.0y** | **`6.93y`** | **`18.0×`** | **2.01y** | **73.4d** |

† **Key Caveats & Practical Cluster Takeaways (`cafe-1` + `cafe-2` + `office-1`):**
1. **Validated vs B5-Accelerated Floor Primes:** Table A lists (`p ≥ 211` plus Band-1 validated `[31]` at `k = 17` and `[37]` at `k = 19`) are **100% ready for zero-risk enqueue right now**. Table B's `p ∈ [127..199]` tiers are now practical via **Concrete-`Q`** (cutting `k = 18` to `L = 1..4`, `k = 20` to `L = 2..4`, `50/59` `k = 20` floor primes already validated `TIGHT`) plus **B5 GPU `lr_hybrid`** (`hybrid_dfs.cu`, `10.5×–36.8×` census acceleration, `8.91M` cens/s on `k = 19 p = 211`); aggressive `p < 127` rows still reflect cover-tree cost only and require fleet-sharded `lr_tree_pure` / `lr_hybrid` verification of medium-lift primes.
2. **Unobstructed `PrimePowerGate` Bundles (`q²` Coprime-`ℓ` & Prime-`k` Tight-Orbit Obstructions):** Because `q²` has a universal coprime-`ℓ` `v_q = 1 < 2` obstruction whenever `q + 2 ≤ k ≤ 2q - 1` (eliminating `121, 169` for `k ≥ 17`, `289` for `k ≥ 19`, and `361` for `k = 21`) and prime `k` has a tight-orbit obstruction whenever `v_q((k-1)!) < e` and `k ∤ ℓ` (eliminating `125, 343` at `k = 13`, `343` at `k = 17`, and `343, 529, 625` at `k = 19`), Wave 11 unlocks high-exponent **`2^8 = 256` / `2^9 = 512`** (`4 ∣ ℓ`, unobstructed across **all `k = 12..21`**), **`3^5 = 243`** (`3 ∣ ℓ`, unobstructed across **all `k = 12..21`**, `k12..15_243` already bundled), **`5^4 = 625`** (zero-lift replacement for `5^3 = 125` on composite `k = 18, 20, 21`), **`23^2 = 529`** (zero-lift, unobstructed on composite `k = 18, 20, 21`), **`3^6 = 729`** (`k = 21`), and **`29^2 = 841`** (`k = 21`). See Section 3C below for the full Wave 11 recalibrated table (`+9.85` to `+29.59` nats over `baseLcm`).
3. **3-GPU Cluster Feasibility Summary (`cafe-1` + `cafe-2` + `office-1`, `2.90×` @ 85% / `3.13×` @ 95%):**
   - **`k = 17`:** **`16.1h` @ 95%** (`17.3h` @ 85% / `15.4h` @ 100%) safe `p ≥ 211 + [31]` (`WSqrt G = 435.22` + Wave 11 `[243, 289, 512]`, `69p [31..643]`), dropping to **`4.8h` @ 95%** (`5.3h` @ 85%) with `hybrid_p131`!
   - **`k = 18`:** **`7.72d` @ 95%** (`8.34d` @ 85% / `7.38d` @ 100%) safe `p ≥ 211` Track `G_deg2` (`503.59`, `77p [211..701]` with Wave 11 `[243, 289, 343, 512, 529, 625]`, `~5.5h` total PP gate cost!) — **`8.87d` @ 95%** pure-kernel Track `P` (zero `GenumCaps`, `79p [211..701]`) — plunging to **`3.06d` @ 95%** (`3.30d` @ 85% / `2.92d` @ 100%) with Concrete-`Q` + B5 GPU `lr_hybrid` (`p ≥ 131`)!
   - **`k = 19`:** **`79.7d` (`2.6 mo`) @ 95%** (`86.1d` @ 85%) safe `p ≥ 211 + [37]` Track `G_deg2` (`578.98`, `[125, 243, 361, 512]`, `90p`) and **`106.4d` @ 95%** pure-kernel Track `P` — plunging to **`28.4d` (`< 1 month`!) @ 95%** (`30.7d` @ 85%) with B5 GPU `lr_hybrid` on `p ≥ 127`!
   - **`k = 20`:** **`4.68y` @ 95%** (`5.05y` @ 85%, `101p [211..859]`) safe `p ≥ 211` Track `G` with Wave 11 `[243, 343, 361, 512, 529, 625]` (**`4.83y` @ 95%** zero-lift without `243`; **`5.86y` @ 95%** Track `P`) — plunging to **`1.68y` @ 95%** (`1.81y` @ 85%) with Concrete-`Q` + B5 GPU `lr_hybrid` (`p ≥ 127`)!
   - **`k = 21`:** **`32.07y` @ 95%** (`34.63y` @ 85%, `114p [211..983]`) safe `p ≥ 211` Track `G_deg2` (`758.32`) with Wave 11 `[343, 512, 529, 625, 729, 841]` (**`34.46y` @ 95%** without `841`; **`39.72y` @ 95%** pure-kernel Track `P` with ZERO `nw20` primes!) — dropping to **`13.33y` @ 95%** (`14.39y` @ 85%) with B5 `p ≥ 127`!

### C. Wave 11 Recalibrated Budgets: Combined High Prime-Power Gates (`2^8/2^9 + 3^5/3^6 + 5^4 + 23^2/29^2`) + Wave 9/10 `WSqrt + HKZ-3 + Deg2` (`k = 12..21`, `lr-wbounds pick-primes` PASS)

Full empirical sweep & ROI breakdown (`nats / GPU-hour` vs `p_max`): [`ideas/RESULTS_w11_high_pp_gates.md`](../../ideas/RESULTS_w11_high_pp_gates.md) (generated by [`scripts/probe_high_pp_gates.py`](../../scripts/probe_high_pp_gates.py), combining odd-`pp` `LR_ORDERLY=5` `--inb-prod` sweeps with `w11-even-pow2-solver`'s verified `2^6..2^9` gates; `100%` `verify_log_bound_cert_sub: PASS`).

| `k` (`n`) | Track (`B_target`) & Floor | Wave 11 Unobstructed High-PP Suite | Extra Nats (`+Δ` vs W10) | Prime List (`#p`, range) | Dropped Top Primes vs `none` | **3-GPU @ 85%** | **3-GPU @ 95%** (`cafe-1+2+office-1`) | **3-GPU @ 100%** | Est. PP Gate Cost (`3-GPU @ 95%`) |
|---:|---|---|---:|---|---|---:|---:|---:|---:|
| **12** (`11`) | `P` (`176.85`) `p > 12` / `B47` | `[121, 243, 512]` | **`+9.85`** (`+7.45`) | `36p [..191]` / `33p [..227]` | `[13,197,199]` / `[193,239]` | — | **< 4s** *(bundled)* | — | `3.8s` (M5) |
| **13** (`12`) | `G` (`216.55`) `B157` / `p > 13` | `[169, 243, 512]` | **`+10.02`** (`+7.45`) | `36p [..373]` / `43p [..233]` | `[389]` / `[227,241]` | — | **< 12s** *(bundled)* | — | `12.7s` (M5) |
| **14** (`13`) | `G_deg2` (`263.96`) `p ≥ 131` | `[169, 243, 512]` | **`+10.02`** (`+7.45`) | `44p [..419]` (`44p [..389]` w/`256`) | `[337,383,401]` | — | **~1.1m** *(bundled)* | — | `1.6m` (M5) |
| **15** (`14`) | `G_deg2` (`312.85`) `p ≥ 191` | `[243, 343, 512]` | **`+11.35`** (`+7.45`) | `50p [..509]` (`P`: `52p [..509]`) | `[421,487]` (`P`: `[467,523]`) | — | **~7m** | — | `~17m` (M5) |
| **16** (`15`) | `G_deg2` (`370.89`) `p ≥ 191` | `[125, 243, 343, 512]` | **`+13.87`** (`+6.76`) | `59p [..557]` (`P`: `60p [..571]`) | `[571,607]` (`P`: `[547,569]`) | — | **~1.0h** | — | `~0.4h` |
| **17** (`16`) | `G` (`435.22`) `p ≥ 211+[31]` | `[125, 243, 289, 512]` *(or no `125`)* | **`+12.81`** (`+6.76`) | **`69p [31,211..643]`** | **`[617, 661]`** | `17.3h` | **`16.1h`** | `15.4h` | `~0.9h` (`243+512`) |
| **17** (`16`) | `G` (`435.22`) `hybrid_p131` | `[125, 243, 289, 512]` | **`+12.81`** (`+6.76`) | **`71p [131..577]`** | **`[571, 593]`** | `5.3h` | **`4.8h`** | `4.6h` | `~0.9h` |
| **18** (`17`) | `G_deg2` (`503.59`) `safe_p211` | `[243, 256, 289, 343]` *(fast, no `125`)* | **`+12.79`** (`+6.07` vs `289,343`) | `79p [211..701]` | `[691, 719]` | `9.58d` | **`8.87d`** | `8.48d` | `~0.6h` (`243+256`) |
| **18** (`17`) | **`G_deg2` (`503.59`) `safe_p211`** | **`[243, 289, 343, 512, 529, 625]`** | **`+24.59`** (`+14.64` vs W9) | **`77p [211..701]`** | **`[653, 673, 691, 719]`** | `8.34d` | **`7.72d`** | `7.38d` | **`~5.5h`** (`3.7×–13×` ROI) |
| **18** (`17`) | **`P` (`516.13`, 0 `Genum`) `safe_p211`** | **`[243, 289, 343, 512, 529, 625]`** | **`+24.59`** (`+14.64` vs W9) | **`79p [211..701]`** | **`[691, 709, 719, 733]`** | `9.58d` | **`8.87d`** | `8.48d` | **`~5.5h`** |
| **18** (`17`) | **`G_deg2` (`503.59`) `hybrid_p131`** | **`[243, 289, 343, 512, 529, 625]`** | **`+24.59`** (`+14.64` vs W9) | **`80p [131..647]`** | **`[599, 619, 641, 643]`** | `3.30d` | **`3.06d`** | `2.92d` | **`~5.5h`** |
| **19** (`18`) | **`G_deg2` (`578.98`) `p ≥ 211+[37]`** | **`[125, 243, 361, 512]`** *(prime `k`)* | **`+12.92`** (`+6.76` vs W10) | **`90p [37,211..797]`** | **`[743, 769]`** | `86.11d` | **`79.73d`** | `76.20d` | `~0.95d` (`243+512`) |
| **19** (`18`) | **`G_deg2` (`578.98`) `hybrid_p127+[37]`** | **`[125, 243, 361, 512]`** | **`+12.92`** (`+6.76` vs W10) | **`94p [37,127..701]`** | **`[647, 673]`** | `30.71d` | **`28.44d`** | `27.18d` | `~0.95d` |
| **19** (`18`) | **`P` (`597.46`, 0 `Genum`) `p ≥ 211+[37]`** | **`[125, 243, 361, 512]`** | **`+12.92`** (`+6.76` vs W10) | **`93p [37,211..797]`** | **`[761, 811]`** | `114.95d` | **`106.43d`** | `101.72d` | `~0.95d` |
| **20** (`19`) | **`G` (`665.11`) `safe_p211`** | **`[243, 343, 361, 512, 529, 625]`** | **`+24.70`** (`+14.64` vs W10) | **`101p [211..859]`** | **`[821, 823, 877, 919]`** | `5.05y` | **`4.68y`** | `4.47y` | `~27.6d` *(no `243`)* |
| **20** (`19`) | **`G` (`665.11`) `hybrid_p127`** | **`[343, 361, 512, 529, 625]`** *(0-lift)* | **`+21.40`** (`+11.34` vs W10) | **`105p [127..797]`** | **`[743, 769, 787, 839]`** | `1.81y` | **`1.68y`** | `1.60y` | **`~27.6d`** (`4×–500×` ROI) |
| **20** (`19`) | **`P` (`683.93`, 0 `Genum`) `safe_p211`** | **`[343, 361, 512, 529, 625]`** | **`+21.40`** (`+11.34` vs W10) | **`104p [211..877]`** | **`[863, 887, 919]`** | `6.33y` | **`5.86y`** | `5.60y` | **`~27.6d`** |
| **21** (`20`) | **`G_deg2` (`758.32`) `safe_p211`** | **`[343, 512, 529, 625, 729]`** *(0-lift)* | **`+22.85`** (`+15.74` vs W10) | **`115p [211..983]`** | **`[947, 953, 977]`** | `37.21y` | **`34.46y`** | `32.93y` | **`~70.6d`** (`23×–2500×` ROI) |
| **21** (`20`) | **`G_deg2` (`758.32`) `safe_p211`** | **`[343, 512, 529, 625, 729, 841]`** | **`+29.59`** (`+22.48` vs W10) | **`114p [211..983]`** | **`[929, 947, 953, 977]`** | `34.63y` | **`32.07y`** | `30.65y` | `~1.44y` (`841`: `2.6×` ROI) |
| **21** (`20`) | **`G_deg2` (`758.32`) `hybrid_p127`** | **`[343, 512, 529, 625, 729, 841]`** | **`+29.59`** (`+22.48` vs W10) | **`118p [127..881]`** | **`[821, 823, 877, 919]`** | `14.39y` | **`13.33y`** | `12.74y` | `~1.44y` |
| **21** (`20`) | **`P` (`778.77`, 0 `Genum`) `safe_p211`** | **`[343, 512, 529, 625, 729, 841]`** | **`+29.59`** (`+22.48` vs W10) | **`117p [211..983]`** *(0 `nw20`!)* | **`[947, 971, 997, 1049]`** | `42.90y` | **`39.72y`** | `37.96y` | `~1.44y` |

---

## 4. Live CUDA `lr_hybrid.exe --gpu` vs `lr-solver-fast.exe` (`k = 18`) Crossover & Shard-Sizing Table

Full Wave 9 live hardware report: [`ideas/RESULTS_w9_cuda_hybrid_bench.md`](../../ideas/RESULTS_w9_cuda_hybrid_bench.md) (`9/9` bit-exact `k = 18` GPU vs CPU scalar `l1_hash` parity PASS on both `cafe-1` `sm_120` and `office-1` `sm_86`, spanning `NW = 4` and `NW = 8`; **`100.000%` GPU Kernel-2 census closure / `cpu_fb = 0`** across `23.89M+` streamed covers).

### 4.1 Head-to-Head `k = 18` Throughput, Stratified Full-Prime Runtime & Engine Crossover (`19T / 95%`)

| Prime `p` | `NW` (`L, Q`) | `sm_120` `lr_hybrid --gpu` (Steady Rate \| **Proj. 1-Node**) | `sm_120` `lr-solver` `2,3,3` (Steady Rate \| **Proj. 1-Node**) | `sm_86` `lr_hybrid --gpu` (`sm_86 / sm_120`) | `sm_86` `lr-solver` `2,3,3` | **Winner (`sm_120` / `sm_86`)** |
|---:|:---:|---|---|---|---|---|
| **`53, 83`** | `4` | Regime 1 (`SURV` / `78k` tree) | Lifting stall (`2.8M–76M` lifts) | Regime 1 | Lifting stall | Excluded (`p ≤ 113`) |
| **`127`** | `4` (`4, 508`) | **`5.88M` L1/s** (`4.26M` cens/s) | `0.01M` L1/s (`126M` lifts) | **`4.87M` L1/s** (`0.828×`) | `0.01M` L1/s | **`lr_hybrid`** (`>100×` L1) |
| **`173`** | `4` (`1, 173`) | **`19.07M` L1/s** (`18.42M` cens/s) | `0.18M` L1/s (`328M` lifts) | **`15.72M` L1/s** (`0.824×`) | `0.21M` L1/s | **`lr_hybrid`** (`106×` L1) |
| **`197`** | `4` (`1, 197`) | **`1,347s`** (`118s` GPU `p1` + CPU `p2`) | `1,489s` (`0.4M/s`, `634M` lifts) | `p2`-bound (`i7-12700K`) | `1,664s` | **`lr_hybrid`** (`1.11×`) |
| **`211`** | `4` (`2, 422`) | **`15.34M/s`** \| **`501s`** (`8.3m`) | `7.93M/s` \| `1,250s` (`20.8m`) | **`11.76M/s`** (`0.767×`) \| **`1,380s`** | `6.13M/s` \| `>1,530s` | **`lr_hybrid`** (**`2.50×`** / `~1.5×`) |
| **`263`** | **`8`** (`1, 263`) | `9.77M/s` \| `1,298s` (`80/128`) | `11.51M/s` \| **`1,262s`** (`80/128`) | **`7.25M/s`** (`0.719×`) \| **`1,814s`** | `8.48M/s` \| `3,310s` | **TIE `p*` (`0.97×`)** / **`lr_hybrid` (`1.83×`)** |
| **`277`** | `8` (`1, 277`) | `9.57M/s` \| `2,619s` (`43.6m`) | **`15.11M/s`** \| **`1,347s`** (`22.5m`) | `6.96M/s` (`0.727×`) \| `3,671s` | **`12.46M/s`** | **`lr-solver`** (`1.94×` / `~1.5×`) |
| **`293`** | `8` (`1, 293`) | `9.40M/s` \| `7,472s` (`2.08h`) | **`21.13M/s`** \| **`1,261s`** (`21.0m`) | `6.91M/s` (`0.735×`) | **`17.73M/s`** | **`lr-solver`** (`5.92×` / `~4.5×`) |
| **`313`** | `8` (`1, 313`) | `8.96M/s` \| `6,956s` (`1.93h`) | **`33.40M/s`** \| **`487s`** (`8.1m`) | `6.52M/s` (`0.728×`) | **`26.91M/s`** \| **`676s`** | **`lr-solver`** (**`14.3×`** / `~14×`) |
| **`331`** | `8` (`2, 662`) | `8.08M/s` \| `9,537s` (`2.65h`) | **`30.36M/s`** \| **`1,030s`** (`17.2m`) | `5.80M/s` (`0.718×`) \| `13,283s` | **`23.45M/s`** \| **`1,708s`** | **`lr-solver`** (`9.26×` / `7.78×`) |
| **`401`** | `8` (`1, 401`) | `7.18M/s` \| `15,346s` (`4.26h`) | **`28.73M/s`** \| **`3,071s`** (`51.2m`)\* | `5.17M/s` (`0.720×`) \| `21,704s` | **`20.76M/s`** \| **`3,811s`** | **`lr-solver`** (`5.00×` / `5.70×`) |

*\*On `p = 401` (`p ≥ 337`), `lr-solver` with Concrete-`Q` `2,2` + `LR_Q0=p` runs `2.1%` faster than `2,3,3` (`11.89s` vs `12.14s` on `128/256`).*  
**Exact Crossover Summary:** **`p* = 257 → 263` on RTX 5060 Ti (`sm_120`)** and **`p* = 263 → 277` on RTX 3070 Ti (`sm_86`)** (driven by `lr_hybrid`'s `NW = 4 → 8` step-down at `p > 257` coinciding with `lr-solver` escaping CPU `2,3,3` lifting).

### 4.2 Recommended `k = 18` Shard-Sizing Table (`5–10 min` / Shard on RTX 5060 Ti, `< 0.5%` GPU Tail Drain)

Measured fixed non-GPU Phase-1 overhead on `lr_hybrid.exe --gpu` is **`137–212 ms`** (`sm_120`) / **`127–184 ms`** (`sm_86`) (`0.46%–0.74%` even on a `28–40s` shard at `p = 313`), plus `≤ 1.0–1.5s` final-wave GPU tail drain → any shard **`≥ 4–5 min`** holds GPU tail drain strictly **`< 0.5%`** (`0.05%–0.35%` at `5–10 min`):

| `k = 18` Prime Band | Engine & Chain | Est. 1-Node Time (`5060 Ti`) | Shards `N` (`split_depth`) | Target Wall / Shard | Est. GPU Tail Drain |
|---|---|---:|---:|---:|---:|
| **`p ∈ [131..211]`** | `hybrid --gpu` (`NW = 4`, concrete-`Q`) | `8 – 25 min` | **`4`** (`auto`) | `3 – 7 min` | `< 0.30%` |
| **`p ∈ [223..251]`** | `hybrid --gpu` (`NW = 4`, concrete-`Q`) | `15 – 35 min` | **`4`** (`auto`) | `4 – 9 min` | `< 0.25%` |
| **`p ∈ [257..317]`** | `lr-solver` (`2,3,3`, `nw5`, `LogCDFS`) | `10 – 25 min` | **`4`** (`d = 3`) | `3 – 7 min` | `< 0.40%` |
| **`p ∈ [331..439]`** | `lr-solver` (`2,3,3` @ `331`; `2,2` + `LR_Q0=p` @ `≥337`, `nw7`) | `20 – 75 min` | **`8`** (`d = 3`) | `4 – 9 min` | `< 0.30%` |
| **`p ∈ [443..509]`** | `lr-solver` (`2,2` + `LR_Q0=p`, `nw7/nw8`) | `1.0 – 2.8 h` | **`16`** (`d = 3`) | `4 – 10 min` | `< 0.30%` |
| **`p ∈ [521..577]`** | `lr-solver` (`2,2` + `LR_Q0=p`, `nw10`) | `3.0 – 7.5 h` | **`32`** (`d = 3`) | `6 – 14 min` | `< 0.20%` |
| **`p ∈ [587..619]`** | `lr-solver` (`2,2` + `LR_Q0=p`, `nw10/nw12`) | `8 – 13 h` | **`64`** (`d = 3`) | `7 – 12 min` | `< 0.20%` |
| **`p ∈ [631..647]`** | `lr-solver` (`2,2` + `LR_Q0=p`, `nw12`) | `15 – 22 h` | **`128`** (`d = 3`) | `7 – 10 min` | `< 0.25%` |
| **`p ∈ [653..691]`** | `lr-solver` (`2,2` + `LR_Q0=p`, `nw12`) | `24 – 40 h` | **`256`** (`d = 3`) | `6 – 10 min` | `< 0.30%` |
| **`p ∈ [701..719]`** | `lr-solver` (`2,2` + `LR_Q0=p`, `nw12`) | `42 – 55 h` | **`512`** (`d = 3`) | `5 – 7 min` | `< 0.35%` |

- **Ready `--shard-map` strings:** `hybrid --gpu` (`p ∈ [131..251]`): `--shard-map "0:4"`; `lr-solver` (`p ≥ 257`): `--shard-map "0:4,330:8,440:16,520:32,580:64,630:128,650:256,700:512"`.

---

## 5. Campaign B Final Deployed `lr-solver-fast.exe` (`4095d41`, `S6-Algo-Core` + `S6-CUDA-SASS-Turbo`) & Combined Campaign A (`W15Sharp`) + B Track `G` 3-PC ETAs

Full Campaign B closeout report: [`ideas/RESULTS_solver_speedup_1_5x.md`](../../ideas/RESULTS_solver_speedup_1_5x.md) (deployed atomically to `cafe-1` & `cafe-2` `sm_120` SHA-256 `3954c20ff8d2b9184b22995e24898011f1195d3ae46263be16f1eb773e970015`, `office-1` `sm_86` SHA-256 `c24301efac76e35d7d5fb3155b886ce8e16d7eb1452724e889e6dd2877609fc0`; `98/98` local + `72/72` CUDA unit tests PASS; live `8/8 PASS` bit-exact 128-bit `l1_hash` `--parity` on deployed `cafe-1`, `office-1`, and Metal).

### 5.1 Deployed `4095d41` Steady-State Speedup & Throughput (`--threads 19 --gpu-pct 95` CUDA / `--threads 6` Metal)

**HONEST Primary Metric — TRUE Pure Steady-State Wall-Clock Geomean vs `c8cc88d` (`LR_GPU_REM=9` adaptive):**

| Kernel Width (`p` band) / Metric | **`cafe-1` / `cafe-2` (`sm_120`, RTX 5060 Ti)** | **`office-1` (`sm_86`, RTX 3070 Ti)** | **Apple M5 Max (Metal, `6T`)** | **`sm_86 / sm_120`** | **3-PC Cluster Mult (`sm_120`-eq)** |
|---|---:|---:|---:|---:|---:|
| **`nw12`** (`p ∈ [601..768]`) | **`19.8–21.6 M/s`** *(`-15%` to `-21%` nodes, `24w/SM`, `0 B` spills)* | **`13.3–17.7 M/s`** *(`-15%` to `-20%` nodes, `20w/SM`, `0 B` spills)* | **`1.27×–1.44×` steady** *(`-16%` to `-26%` GPU nodes)* | `0.73×–0.85×` | **`~2.79×`** |
| **`nw14`** (`p ∈ [769..896]`) | **`14.3–16.6 M/s`** *(`-35%` to `-36%` nodes, `24w/SM`, `0 B` spills)* | **`12.3–14.6 M/s`** *(`-35%` nodes, `20w/SM`, **`0 B` spills**)* | **`1.39×–1.48×` steady** *(`-42%` GPU nodes)* | `0.84×–0.89×` | **`~2.86×`** |
| **`nw16`** (`p ∈ [897..1024]`) | **`10.9 M/s`** *(`-14.4%` nodes, **`24w/SM` `+20%` occ**, `0 B` spills)* | **`11.4 M/s`** *(`-14.5%` nodes, `20w/SM`, `unroll 4`)* | **`1.338×` steady** *(`-18.1%` GPU nodes)* | `1.04×` | **`~3.04×`** |
| **PRIMARY: TRUE Pure Steady-State vs `c8cc88d`** | **`1.530×`** *(`21.48s` vs `32.22s`; cap10: **`1.562×`**; `1.438×` `gpu_ms`)* | **`1.516×` ad / `1.647×` r9** *(`28.92s` vs `40.14s`/`44.48s`; `1.399×` `gpu_ms`)* | **`1.386×`** *(`35.93s` vs `50.09s`; **`1.535×`** `gpu_ms`)* | — | **`0` regressions (`8/8` primes)** |
| **SECONDARY: End-to-End vs `BUILTIN`** | **`4.706×`** *(cap10: `4.805×`)* | **`7.998×`** *(peak `48.860×` `k21_p941`)* | **`2.968×`** *(peak `10.445×` `k21_p941`)* | — | — |

### 5.2 Combined Campaign A (`StagedCellsW15Sharp{17..21}`) + Campaign B (`4095d41`) Track `G` 3-PC `@ 95%` ETAs (`k = 17..21`)

Strictly **Track `G` ONLY (`k >= 13`)**, combining Section 3C's Wave 11 `@ 95%` baseline with:
1. **Campaign A Wave 15/16 Pure-Kernel `StagedCellsW15Sharp{17..21}` (`CubeSharpCore` + `RelationCapsSpecConeV2` + `GenumCapsW15R6`, zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`):**
   - `k = 17`: `435.22 → 433.25` (**`-1.97` nats**, drops top prime `p = 661`, `~1.09×` cost cut)
   - `k = 18`: `503.59 → 496.76` (**`-6.83` nats** vs W11 / `-6.16` vs W12, `-1` prime on `4/4` endpoints, `~1.10×`)
   - `k = 19`: `578.98 → 572.51` (**`-6.47` nats** vs W11 / `-5.81` vs W12, crosses `572.5578`, `-1` prime on `3/3` endpoints, `~1.12×`)
   - `k = 20`: `665.11 → 658.43` (**`-6.69` nats** vs W11 / `-5.44` vs W12, `-1` prime `p_max 919 → 877`, `~1.12×`)
   - `k = 21`: `758.32 → 751.63` (**`-6.69` nats** vs W11 / `-5.22` vs W12, `-1` prime on `3/3` endpoints, `~1.12×`)
2. **Campaign B Final Deployed `4095d41` (`S6-Algo-Core` + `S6-CUDA-SASS-Turbo`, `1.530×` `sm_120` / `1.516×` `sm_86` steady-state geomean; `1.47×–1.59×` on `nw12`, `1.64×–1.83×` on `nw14`, `1.26×–1.48×` on `nw16`):**

| `k` (`n`) | Track `G` Regime (Wave 11 PP Suite + `W15Sharp`) | Dominant `nw` Band | Pre-Campaign-A/B 3-PC `@ 95%` (Sec. 3C) | **Campaign A (`W15Sharp`) Boost** | **Campaign B (`4095d41`) Steady Boost** | **Combined Boost** | **Updated 3-PC `@ 95%` ETA (`cafe-1+2+office-1`)** |
|---:|---|---|---:|---:|---:|---:|---:|
| **17** (`16`) | `G` `W15Sharp17` (`433.25`) `p ≥ 211+[31]` | `nw7`–`nw12` | `16.1h` (`4.8h` `hybrid_p131`) | `~1.09×` (`-1.97` nats, drops `661`) | `~1.35×` (`nw7..12` blended) | **`~1.47×`** | **`~11.0h`** (**`~3.4h`** `hybrid_p131`) |
| **18** (`17`) | `G` `W15Sharp18` (`496.76`) `safe_p211` | `nw12` | `7.72d` (`3.06d` `hybrid_p131`) | `~1.10×` (`-6.83` nats, `-1p`) | **`~1.50×`** (`1.47×–1.59×` `nw12`) | **`~1.65×`** | **`~4.7d`** (**`~1.9d`** `hybrid_p131`) |
| **19** (`18`) | `G` `W15Sharp19` (`572.51`) `p ≥ 211+[37]` | `nw12`–`nw14` | `79.7d` (`28.4d` `hybrid_p127`) | `~1.12×` (`-6.47` nats, `-1p`) | **`~1.42×`** (`nw12/14` steady) | **`~1.59×`** | **`~50d`** (`1.6 mo`; **`~18.5d`** `hybrid_p127`) |
| **20** (`19`) | `G` `W15Sharp20` (`658.43`) `safe_p211` | **`nw14`** | `4.68y` (`1.68y` `hybrid_p127`) | `~1.12×` (`-6.69` nats, `-1p`) | **`~1.75×`** (`1.64×–1.83×` `nw14`) *(**`8×–30×`** vs pre-S1!)* | **`~1.96×`** | **`~2.4y`** (**`~0.88y` / `10.5 mo`** `hybrid_p127`) |
| **21** (`20`) | `G` `W15Sharp21` (`751.63`) `safe_p211` | **`nw14`–`nw16`** | `32.1y` (`13.3y` `hybrid_p127`) | `~1.12×` (`-6.69` nats, `-1p`) | **`~1.50×`** (`nw14/16`; `~1.71×` `nw14`) *(**`15×–49×`** vs pre-S1!)* | **`~1.68×`** (`~1.91×` `hyb`) | **`~19.1y`** (**`~7.0y`** `hybrid_p127`, `nw14`-dom.) |
