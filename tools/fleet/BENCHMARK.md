# Cluster Benchmark & High-`k` Time Estimate Table (`k = 12..21`)

**Date:** 2026-12-10 *(Wave 8 Recalibration: 3-GPU Cluster + Live `LogCDFS` CUDA + `WSqrt+HKZ3+BT4a` + Concrete-`Q` + B5 GPU `lr_hybrid`)*  
**Cluster Hardware (3 GPU worker nodes = `2.90×` single RTX 5060 Ti):**
- **`cafe-1`** (`DESKTOP-PEHJEGU`, `100.94.45.40`): Intel Core Ultra 7 265K (20T; worker capped at `--util-pct 85` = **17T**, `--priority below-normal`) + **NVIDIA GeForce RTX 5060 Ti (16 GB, `sm_120`)** @ 85% GPU util (**`1.00×`** baseline).
- **`cafe-2`** (`DESKTOP-ENJQTIE`, `100.73.190.101`): Identical Intel Core Ultra 7 265K (17T @ 85%) + **NVIDIA GeForce RTX 5060 Ti (16 GB, `sm_120`)** @ 85% GPU util (**`1.00×`** baseline).
- **`office-1`** (`desktop-office-1`): **NVIDIA GeForce RTX 3070 Ti (8 GB, `sm_86`)**, live-measured at **`15.33M` GPU nodes/s ≈ `0.90×`** of an RTX 5060 Ti node → **3-GPU cluster effective rate = `2.90×`** single RTX 5060 Ti (**`1.45×`** over the prior 2-node cluster).
- **Coordinator / Auditor:** Apple M5 Max (`ns-macbook-pro`, 18 cores, 40-core Metal GPU), hosting [`tools/fleet/server.py`](server.py) ([`fleet.db`](fleet.db)) over Tailscale.

**Solver Binaries (v2 + Wave 6/7/8 Stack):**
- **Top-Prime Cover Solver (`lr-solver-fast.exe`, v2 + B1 `LogCDFS` CUDA):** AVX2 `x86-64-v3` + CUDA `sm_120` (`cafe-1`/`cafe-2`) / `sm_86` (`office-1`), Stage 2 `LR_DOM3=1`, `LR_GPU_DBUF_PACE=1`, packed `FastSgScratch` / `CH_CAP=192`, `nw20_u8`, order-independent 128-bit additive `l1_hash`, and **B1 `LogCDFS` (`cover_dfs_fastlog_nw*`, default ON for prime `p`)** replacing `61–157 KB` SoA cover tables with `≤ 8 KB` discrete-log Hankel sliding-window tables (**live RTX 5060 Ti speedup: `1.25×` on `nw10`/`nw12` scaling to `1.63×` on `nw20`**, `15/15` bit-exact `l1_hash` parity; composite `PrimePowerGate` moduli `qᵉ` keep the legacy fast kernel automatically).
- **Floor-Prime Accelerators (`lr_hybrid --gpu` B5 + `lr_tree_pure` + Concrete-`Q`):** Purpose-built two-kernel GPU `cov2` minimal-cover + streaming census-lift engine (`hybrid_dfs.{metal,cu}`, wired end-to-end in `tools/fleet/{server,worker,audit,make_bundle,verify_bundle}.py` with `--engine hybrid --gpu`, **`10.5×–36.8×`** census speedup, up to **`10.32M` cens/s / `10.67M` L1/s** on `k = 18, p = 173`, **`8.91M` cens/s** on `k = 19, p = 211`, and **`36.8×`** on `k = 18, p = 127`), combined with pure-kernel **Concrete-`Q`** thresholds (`CompositeTightConcreteQ.lean`, `ConcreteQCertsK18.lean` covering `130/130` primes `p ∈ [19, 773]` with `min Q = 158`, `ConcreteQCertsK20.lean` covering `124/124` primes `p ∈ [23, 743]`, `ConcreteQCertsK20D5.lean`) cutting dyadic lift depth by `10×–100×` (`L = 1..8`).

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

**Live B5 GPU `lr_hybrid` Floor-Prime Anchors (Metal 40-core GPU; exact CUDA mirror `hybrid_dfs.cu` ready for `cafe-1`/`cafe-2`/`office-1`):**
- `k = 18, p = 127` (`Q₀ = 336`, `2⁶`): **`3.10M` cens/s (`36.8×` vs 4T SIMD CPU)**, `4.47M` L1/s (`27.1×`).
- `k = 19, p = 151 / 173 / 211` (`Q₀ = 325`, `2⁶`): **`7.61M / 6.83M / 8.91M` cens/s (`20.3× / 31.2× / 10.5×`)**, `99.92%–99.99994%` closed directly on GPU.
- `k = 20, p = 127 / 151 / 211` (Concrete-`Q` `L = 2/4/2`, `Q = 254/604/422`): **`0.65M / 1.54M / 3.15M` cens/s (`24.0× / 24.6× / 5.0×`)**.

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
2. **Unobstructed `PrimePowerGate` Bundles (`q²` Coprime-`ℓ` Obstruction):** Because `q²` has a universal coprime-`ℓ` `v_q = 1 < 2` obstruction whenever `q + 2 ≤ k ≤ 2q - 1` (eliminating `121, 169` for `k ≥ 17`, `289` for `k ≥ 19`, and `361` for `k = 21`; verified directly at `k = 18` in `ConcreteQCertsK18.lean` / `k18_floor_validated.json`), the **100% unobstructed `PrimePowerGate` bundles** are `[125, 289, 343]` (`k = 17, 18`), `[125, 343, 361]` (`k = 19, 20`), and `[125, 343]` (`k = 21`), giving 3-GPU safe `p ≥ 211` Track `G` / Track `P` ETAs of **`18.7h`** (`k = 17`, `70p [31..661]`), **`10.2d` / `10.9d`** (`k = 18`, `80p / 81p [211..719]` — identical to `q2_7c`!), **`92.1d` / `121.1d`** (`k = 19`, `91p / 93p`), **`5.83y` / `7.35y`** (`k = 20`, `103p / 106p`), and **`42.9y` / `53.6y`** (`k = 21`, `117p / 120p`). Discharging the 2–3 unobstructed prime-power gates adds `< 0.5%` overhead for `k ≥ 16` (`≤ 0.035%` at `k = 20, 21`).
3. **3-GPU Cluster Feasibility Summary (`cafe-1` + `cafe-2` + `office-1`, `2.90×`):**
   - **`k = 17`:** **`17.3h` @ 85% (`15.3h` @ 100%)** on the 3-GPU cluster using safe Table A (`5c_7c + [31]`, `69p [31..643]`) — down from `30.8h` on 2 nodes!
   - **`k = 18`:** **`9.5d` (`5c_7c`) / `10.2d` (`q2_7c`)** safe `p ≥ 211` Track `G` (**`10.9d` pure-kernel Track `P`**, zero `GenumCaps`, `9.7d` @ 100%) on the 3-GPU cluster — or **`4.3d` (`3.8d` @ 100%)** using Concrete-`Q` + B5 GPU `lr_hybrid` on `p ∈ [131..199]`! *(If Wave 8's `(17, 5, 7)` degree-2 SOS unlocks `B ≈ 502.2`, safe `k = 18` drops an additional ~`15%`.)*
   - **`k = 19`:** **`84.1d` (`2.8 mo`)** safe `p ≥ 211` Track `G` (**`109.6d`** pure-kernel Track `P`) on our 3-GPU cluster — plunging to **`30.5d` (`1.0 month`!)** on our 3-GPU cluster with B5 GPU `lr_hybrid` on `p ∈ [127..199]` (`21.2h` on 100 nodes)!
   - **`k = 20`:** **`5.39y`–`5.67y`** safe `p ≥ 211` on 3 GPUs (**`57–60d`** on 100 nodes), plunging to **`1.96y`** (`20.7d` on 100 nodes) with Concrete-`Q` + B5 GPU `lr_hybrid` (`p ≥ 127`) and **`275.6d` (`< 1 year` on 3 GPUs, `8.0d` on 100 nodes!)** with the full Concrete-`Q` `p ≥ 29` floor!
   - **`k = 21`:** **`39.9y`** safe `p ≥ 211` Track `G` (**`50.0y`** pure-kernel Track `P`, zero `GenumCaps`, `1.16y` / `1.45y` on 100 nodes), dropping to **`16.2y`** (`172d` on 100 nodes) with B5 `p ≥ 127` and **`6.93y`** (`73.4d` on 100 nodes) with full aggressive floor + `WSqrt+HKZ3+BT4a`!
