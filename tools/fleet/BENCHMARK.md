# Cluster Benchmark & High-`k` Time Estimate Table (`k = 12..21`)

**Date:** 2026-12-09  
**Cluster Hardware (2 worker nodes):**
- **`cafe-1`** (`DESKTOP-PEHJEGU`, `100.94.45.40`): Intel Core Ultra 7 265K (20T; worker capped at `--util-pct 85` = **17T**, `--priority below-normal`) + **NVIDIA GeForce RTX 5060 Ti (16 GB)** @ 85% GPU util.
- **`cafe-2`** (`DESKTOP-ENJQTIE`, `100.73.190.101`): Identical Intel Core Ultra 7 265K (17T @ 85%) + **NVIDIA GeForce RTX 5060 Ti (16 GB)** @ 85% GPU util.
- **Coordinator / Auditor:** Apple M5 Max (`ns-macbook-pro`, 18 cores, Metal GPU), hosting [`tools/fleet/server.py`](server.py) ([`fleet.db`](fleet.db)) over Tailscale.

**Solver Binary (v2):** `lr-solver-fast.exe` (SHA256 `a62f9c44ba366f9bcbd5d560b6974cc5f69a31e053bf4a5612a2920f6064118e`, git `e633504f251a0fa735e6df377f68fd4c007910b6`, AVX2 `x86-64-v3` + CUDA `sm_120` with Stage 2 `LR_DOM3=1`, `LR_GPU_DBUF_PACE=1`, packed `FastSgScratch` / `CH_CAP=192`, `nw20_u8`, and order-independent 128-bit additive `l1_hash`; `64/64` `cargo test --release --features cuda` PASS on live `cafe-1` hardware). Invoked with production flags (`LR_ORDERLY=4`, `LR_ORDERLY_LEAF=1`, `LR_WSHIFT=1`, `LR_BRANCH=4`, `LR_WGAIN=4`, `LR_WGAIN_ROUNDS=9`, `LR_WGAIN_MIN_REM=2`, `LR_WGAIN_PATTAB=2`, `LR_WGAIN_STEP=1`, `LR_DOM_LIFT=1`, `LR_DOM3=1`, `LR_GPU_DBUF_PACE=1`, `LR_GPU_FLAGS=2876485`, `LR_GPU_BATCH=65536`, `LR_GPU_STEPS=1024`, `LR_CPU_STEAL=1`, `LR_GPU_CPU_STEAL=1`; `LR_SAT_JOINT=0` on `k = 14` `[2,2,2,2,7]` and `k = 16` `[2,2,2,2]`).

---

## 1. Audited Full Cluster Benchmarks (`k = 12..16`, S6 Track G, v2 Re-Run)

All five v2 runs (`k12_g_v2`..`k16_g_v2`) are recorded in [`tools/fleet/fleet.db`](fleet.db), 100% audited with minimal scalar CPU reference replays (`audit.py --ref-cpu`, [`audit_k12_v2.json`](audit_k12_v2.json)–[`audit_k16_v2.json`](audit_k16_v2.json)) confirming shard completeness, exact `LR_SHARD_INFO` work-item partition sum, `ln(D) + ∑ ln(p) ≥ B`, zero bad survivors, and **bit-for-bit 128-bit `l1_hash` parity** across Windows CUDA/AVX2 workers and macOS scalar `--ref-cpu` replays, and exported as tamper-evident **`lr-proof-bundle-v2`** packages in [`proof_bundles/`](../../proof_bundles/) (`SHA256SUMS` + `repro/verify_bundle.py` + live `--replay 2 --ref-cpu` PASS).

| `k` (`n`) | Run ID | Bound `B` (`D₀`) | Chain / Expect | Primes (`#`, range) | Shards | **v2 1-Node Sum** *(v1 raw)* | **v2 2-Node Wall** *(v1 raw)* | Total Nodes (`CPU + GPU`) | Avg Rate v2 (`M/s`) | `l1_covers` | 128-bit `total_l1_hash` | Proof Bundle |
|---:|---|---:|---|---|---:|---:|---:|---:|---:|---:|---|---|
| **12** (`11`) | `k12_g_v2` | `173.7268` (`27,720`) | `2,2,3` / `EMPTY` | `33` (`67..251`) | `33` | **3.8s** *(3.7s)* | **7.7s*** *(16.5s)* | `0.013B` | **3.30**† | `4,346,747` | `f55790b16720d8868d5cb49de8080a80` | [`k12_g`](../../proof_bundles/k12_g) *(+ Track P [`k12`](../../proof_bundles/k12))* |
| **13** (`12`) | `k13_g_v2` | `214.5499` (`360,360`) | `2,2,2,2` / `TIGHT` | `36` (`179..401`) | `54` | **27.1s** *(22.5s)* | **22.5s*** *(20.1s)* | `0.387B` | **14.30** | `2,511,182` | `791ef9bbd726e6c9d2a653239d342e25` | [`k13_g`](../../proof_bundles/k13_g) *(+ Track P [`k13`](../../proof_bundles/k13))* |
| **14** (`13`) | `k14_g_v2` | `265.3835` (`360,360`) | `2,2,2,2,7` / `EMPTY` | `46` (`131..401`) | `91` | **3.63m** (`217.8s`) *(3.42m)*‡ | **2.15m** (`128.9s`) *(2.07m)* | `2.033B` | **9.34**† | `79,954,572` | `518b037f730b22a61413ab1f51d10efc` | [`k14`](../../proof_bundles/k14) |
| **15** (`14`) | `k15_g_v2` | `314.3662` (`360,360`) | `2,3,5` / `EMPTY` | `52` (`191..509`) | `203` | **24.64m** (`1,478.4s`) *(48.69m old / 27.0m v1 recal)*§ | **13.01m** (`780.4s`) *(25.82m)* | `34.219B` | **23.15** | `316,317,243` | `99241221d6e97902657cbaf8313fa8e7` | [`k15`](../../proof_bundles/k15) |
| **16** (`15`) | `k16_g_v2` | `375.3193` (`720,720`) | `2,2,2,2` / `EMPTY` | `62` (`191..571`) | `436` | **4.54h** (`16,342.7s`) *(5.76h mix / 4.36h v1 recal)*‖ | **2.31h** (`8,333.6s`) *(3.49h)* | `279.515B` | **17.10** | `5,564,767,062` | `ca783a6cb57b8ae713d2f0dc4f6c65d4` | [`k16`](../../proof_bundles/k16) |

\* *Queue overhead on sub-second tasks:* For `k12_g_v2`, `cafe-1` (`13` shards, `2.12s`) and `cafe-2` (`20` shards, `1.72s`) finished in `7.70s` wall (including HTTP claim/complete overhead). For `k13_g_v2`, `cafe-1` (`24` shards, `13.10s`) and `cafe-2` (`30` shards, `13.96s`) finished in `22.46s` wall (`~8.5s` HTTP/CUDA-init across 54 tiny shards).  
† *Lifting-heavy small primes & CUDA init* lower average `nodes/s` on `k = 12` (`p = 67..199`) and `k = 14` (`p = 131..241`, `80.0M` `l1_covers`).  
‡ *Important `LR_SAT_JOINT` tuning finding on `k = 14` (`[2,2,2,2,7]`):* Running `k14_g_v2` with Stage 2's default `LR_SAT_JOINT=1` initially took `617.2s` 1-node (`331.2s` 2-node) because `LR_SAT_JOINT=1` escalated `T13`/`U13*` covers on `ell = 112` to CDCL SAT instead of letting `dom_dfs_prime_lift` close the final `c = 7` step (`k=14 p=139`: `16.46s` with `SJ=1` vs `0.53s` with `SJ=0`, `31×`). Setting `LR_SAT_JOINT=0` restored full speed (`217.8s` 1-node / `128.9s` 2-node) with identical `l1_covers = 79,954,572`. Keep `LR_SAT_JOINT=1|2` for deep composite chains (`k = 20 [2,2,5,7]`, `k = 21 [3,7,7]`) and `LR_SAT_JOINT=0` when `dom_dfs_prime_lift` already dominates (`k = 14 [2,2,2,2,7]`).  
§ *`k = 15` (`[2,3,5]`) `LR_DOM3=1` speedup:* Direct live A/B on `cafe-1` (`k=15 p=191`, 17T) measured **`50.35s → 13.41s` (`3.75×` speedup)** with exact `l1_covers = 48,679,318` and bit-identical `l1_hash = 2ee01bdaf0fc662df7b4ff2b2f509773`. Across the full `k = 15` run, `k15_g_v2` ran **`1.98×` faster** than v1 (`48.69m → 24.64m` 1-node; `25.82m → 13.01m` 2-node, **`1.89×` cluster efficiency** across `cafe-1` `730.1s` / `cafe-2` `748.2s`), and **`1.096×` faster** (`-8.7%` runtime) than v1's fast-binary recalibration (`27.0m → 24.64m`).  
‖ *`k = 16` (`[2,2,2,2]`) v2 full-cluster run:* `k16_g_v2` finished **`1.51×` faster** in real wall time than v1's mixed-binary run (`3.49h → 2.31h`, **`1.961×` cluster efficiency** across `cafe-1` `8,073.6s` / `cafe-2` `8,269.1s`, with lifting outlier `p = 193` prioritized early so zero tail straggler occurred). Live A/B on `cafe-1` (`k=16 p=541 0/32`, 85% GPU) confirmed `LR_GPU_DBUF_PACE=1` gives **`+2.1%`** (`26.93s → 26.37s`, exact `l1_hash`). On `nw8` (`p = 491, 499`), v2 is `~4%` slower than v1 `fast` (`20.1–20.6 M/s` vs `20.9–21.6 M/s`) due to opt-in GPU O4/O5 kernel plumbing & `l1_hash`, whereas `nw12` (`k = 17..20`) gains **`+13%..+34%`** from `FastSgScratch` SMEM packing (Section 2 below).

*(Note: All five `k = 12..16` Track `G` prime lists beat both the conservative `scripts/staged_cells_w_low_data.json` `B_target` values shown above and the tightened Lean `StagedCellsWLowG` / `StagedCellsW16` `B_target` values `173.7118 / 214.5499 / 265.3735 / 314.3562 / 375.3093`. `proof_bundles/k13_g/survivors.jsonl` also stores all `288` (`36 × 8`) tight-orbit survivor vectors independently verified via pure-Python `in_tight_orbit_mod_p`.)*

---

## 2. Direct Calibration Anchors for High `k` (`k = 17..21`, v2 Live Hardware Probes)

All high-`k` projections combine:
1. **Validated tree-size anchors (`Nodes`):** Ground-truth stratified shards (`LR_SPLIT_DEPTH=3`) for `k = 17` (`p = 331, 449, 571, 643, 661`) and `k = 18` (`p = 449`) plus exact Horvitz-Thompson `LR_SAMPLE` (`N = 400..800`, 0 timeouts, validated within `0.85×–1.13×` across six ground-truth points) for `k = 18..21` (`p = 557..1049`).
2. **Fresh live v2 RTX 5060 Ti throughput probes (`cafe-1` & `cafe-2`, `85%` util + `100%` spot checks, `LR_GPU_DBUF_PACE=1`):** 20-second steady-state probes across every CUDA bitset width (`nw7` through **`nw20_u8` at `p = 1049`**), plus direct full-shard confirmation on `k = 17 p = 571 (1/256)` and `p = 661 (1/512)` (matching the 20s probe to `0.0%`: `14.16 M/s` vs `14.16 M/s`!).

| `k` (`n`) | Anchor `p` (`(p-1) mod k`, CUDA `nw`) | Nodes (`± 1σ`) | v1 Rate (`85%`) | **v2 Rate (`cafe-1/2`, `85%`)** | **v2 vs v1** | **v2 Full-Prime Time (`1-node`)** |
|---:|---:|---:|---:|---:|---:|---:|
| **17** (`16`) | `331` (`7`, `nw7`) | `5.46e9` *(shard 1/8)* | `31.6 M/s` | `~31.6 M/s` | — | **2.9m** (`173s`) |
| **17** (`16`) | `449` (`6`, `nw7`) | `3.67e10` *(shard 1/32)* | `25.9 M/s` | **`26.1 M/s`** | `1.01×` | **23.4m** (`1,406s`) |
| **17** (`16`) | `571` (`9`, `nw10`) | `1.27e11` *(shards 1,129/256)* | `16.7 M/s` | **`15.5 M/s`** *(direct shard 1/256)* | `0.93×` | **2.28h** (`8,194s`) |
| **17** (`16`) | `643` (`13`, `nw12`) | `2.25e11` *(shards 1,257/512)* | `13.2 M/s` | **`14.2 M/s`** | **`1.08×`** | **4.40h** (`15,845s`) |
| **17** (`16`) | `661` (`14`, `nw12`) | `2.82e11` *(shards 1,257/512)* | `12.5 M/s` | **`14.2 M/s`** *(direct 1/512; **15.9 M/s** @ 100%)* | **`1.13×`** | **5.52h** *(4.93h @ 100%)* |
| **18** (`17`) | `449` (`16`, `nw7`) | `1.01e11` *(shards 0,64/128)* | `25.9 M/s` | **`26.1 M/s`** | `1.01×` | **1.07h** (`3,870s`) |
| **18** (`17`) | `557` (`16`, `nw10`) | `4.25e11 ± 1.22e11` | `17.4 M/s` | **`17.3 M/s`** | `0.99×` | **6.8h** |
| **18** (`17`) | `661` (`12`, `nw12`) | `1.96e12 ± 0.41e12` | `11.8 M/s` | **`15.8 M/s`** | **`1.34×`** | **34.5h** (`1.44d`) |
| **18** (`17`) | `733` (`12`, `nw12`) | `4.02e12 ± 1.21e12` | `11.9 M/s` | **`15.3 M/s`** | **`1.29×`** | **73.0h** (`3.04d`) |
| **19** (`18`) | `661` (`14`, `nw12`) | `6.62e12 ± 1.24e12` | `~11.5 M/s` | `~13.0 M/s` *(nw12)* | **`~1.13×`** | **5.9d** (`141h`) |
| **19** (`18`) | `733` (`10`, `nw12`) | `1.67e13 ± 0.25e13` | `10.5 M/s` | **`13.0 M/s`** | **`1.24×`** | **14.9d** (`357h`) |
| **19** (`18`) | `797` (`17`, `nw14`) | — *(rate probe)* | — | **`8.75 M/s`** | — | — |
| **19** (`18`) | `811` (`12`, `nw14`) | `3.47e13 ± 0.45e13` | `8.30 M/s` | **`8.67 M/s`** | **`1.04×`** | **46.3d** |
| **20** (`19`) | `757` (`16`, `nw12`) | `1.24e14 ± 0.22e14` | `10.6 M/s` | **`12.7 M/s`** | **`1.20×`** | **113d** (`0.31y`) |
| **20** (`19`) | `887` (`6`, `nw14`) | `7.23e14 ± 1.23e14` | `9.91 M/s` | **`9.38 M/s`** | `0.95×` | **2.44y** (`892d`) |
| **20** (`19`) | `937` (`16`, `nw16`) | `8.39e14 ± 2.65e14` | `~9.5 M/s` | `~9.5 M/s` *(est.)* | — | **2.80y** |
| **21** (`20`) | `859` (`18`, `nw14`) | `1.15e15 ± 0.23e15` | `11.7 M/s` | **`12.3 M/s`** | **`1.05×`** | **2.96y** |
| **21** (`20`) | `967` (`0`, `nw16`) | `6.22e15 ± 1.43e15` | `~11.4 M/s` | **`10.6–11.4 M/s`** *(983: 10.6 M/s)* | — | **17.9y** |
| **21** (`20`) | `1009` (`0`, `nw16`) | `7.63e15 ± 1.45e15` | `11.4 M/s` | **`11.4 M/s`** | `1.00×` | **21.2y** |
| **21** (`20`) | `1049` (`19`, **`nw20_u8`**‡) | `5.39e15 ± 1.01e15` | `~11.0 M/s` *(unprobed est.)* | **`7.82 M/s`** *(**9.03 M/s** @ 100%)* | **measured!** | **21.8y**‡ *(18.9y @ 100%)* |

‡ *`p = 1049 > 1025` is the first prime crossing into CUDA's `nw20_u8` (`640`-bit `BitSet10`) kernel; eliminated completely when `q2_7c` lowers `k = 21` `p_max` to `983`.*

**Key live hardware findings:**
1. **Major CUDA `nw12` occupancy win (`+13%..+34%`):** Stage 2's `FastSgScratch` SMEM packing + `CH_CAP=192` + `LR_GPU_DBUF_PACE=1` boosted every `nw12` anchor (`p ∈ [577..769]`) by **`1.13×–1.34×`** on RTX 5060 Ti (`k=17 p=661`: `12.5 → 14.2 M/s`; `k=18 p=661`: `11.8 → 15.8 M/s`; `k=18 p=733`: `11.9 → 15.3 M/s`; `k=19 p=733`: `10.5 → 13.0 M/s`; `k=20 p=757`: `10.6 → 12.7 M/s`).
2. **First live `nw20_u8` (`p > 1025`) measurement:** `k = 21 p = 1049` runs cleanly via `cover_dfs_simd_nw20_u8` at **`7.82 M/s`** (`85%` util) / **`9.03 M/s`** (`100%` util) — confirming a `~31%` throughput drop crossing `p = 1025` (`nw16` `11.4 M/s` → `nw20_u8` `7.82 M/s`). Consequently, **Wave 1 (`780.7272`) + `PrimePowerGate` `q2_7c`** dropping `k = 21`'s `p_max` from **`1049 → 983`** eliminates `nw20` completely and delivers an even larger real-world speedup!
3. **100% vs 85% utilization measured live:** Running headless at `--util-pct 100` (`20T` + `100%` GPU) measured **`+12.2%`** on `k = 17 p = 661` (`14.2 → 15.9 M/s`) and **`+15.5%`** on `k = 21 p = 1049` (`7.82 → 9.03 M/s`).

---

## 3. Recalibrated High-`k` Full-Proof Time Estimate Table (`k = 12..21`)

All `k = 17..21` prime lists below use **Wave 1's Lean-verified `(M = 2048, Q = 256)` Track `G / baseLcm` bounds** in [`LonelyRunner/Sieve/StagedCellsW17..21.lean`](../../LonelyRunner/Sieve/StagedCellsW17.lean) (`441.1670 / 512.3971 / 592.8470 / 680.9709 / 780.7272` — closing `k = 21`'s `+0.55` nat gap and shaving `-0.08` to `-1.00` nats off the earlier `M = 512, Q = 128` baseline), combined with formalized **`PrimePowerGate`** bundles (`q2_7c` / `5c_7c`, [`PrimePowerGate.lean`](../../LonelyRunner/Sieve/PrimePowerGate.lean)) and **sharded-validated floor primes** (`[31]` at `k = 17`, `[37]` at `k = 19`, 100% `--ref-cpu` verified in [`ideas/FLOOR_VALIDATED_k17_k21.md`](../../ideas/FLOOR_VALIDATED_k17_k21.md) & [`ideas/lists/floor_validated_k17_k21.json`](../../ideas/lists/floor_validated_k17_k21.json)).

**Decoupled Nodes × Piecewise-`nw` Model:** To avoid distorting log-linear slopes across the newly measured `nw12` boost (`+24–34%`) and `nw16 → nw20_u8` cliff (`-31%`), we fit pure tree-size `Nodes(k, p)` via inverse-variance weighted Bayesian log-linear regression (`b₀ = 0.39(k-1) ± 0.05(k-1)`, `β = 2.1(k-1)`):

$$N(k, p) = \exp\!\left(\hat{a}_k + \hat{b}_k (\ln p - \bar{x}_k) - 2.1(k-1)\,\frac{(p-1) \bmod k}{p-1}\right), \qquad T(k, p) = \frac{N(k, p)}{R_{\text{v2}}\!\left(k, \mathrm{nw}(p)\right)}$$

giving posterior node slopes $\hat{b}_k/(k-1) = 0.353, 0.362, 0.423, 0.397, 0.373$ across `k = 17..21` with **Birge ratios `1.00` (`k = 18..21`) and `1.19` (`k = 17`)** and every anchor predicted within **`0.87×–1.14×`**. All times are for **`lr-solver-fast.exe` v2 @ 85% utilization** (`1` node = 1× RTX 5060 Ti + 17T Core Ultra 7 265K; divide by `~1.12–1.15×` for dedicated 100% headless runs).

### A. Ready-to-Run Safe (`p ≥ 211`) + `PrimePowerGate` + Validated Floor (`[31]`, `[37]`) Track `G` Lists

| `k` (`n`) | Wave 1 `B` (`D₀`) | Baseline Safe `p ≥ 211` (`none`) | **Best Ready-to-Run (`PP + Validated Floor`)** | **1 Node (`1× 5060 Ti`, Best)** *(Baseline)* | **1σ Range (`1-node`, Best)** | **Current 2-Node Cluster (Best)** *(Baseline)* | **10 Nodes (Best)** | **100 Nodes (Best)** |
|---:|---:|---|---|---:|---:|---:|---:|---:|
| **12** (`11`) | `173.71` (`27,720`) | `33p` (`67..251`) | **Measured (`k12_g_v2`)** | **3.8s** | — | **7.7s** *(queue)* | — | — |
| **13** (`12`) | `214.55` (`360,360`) | `36p` (`179..401`) | **Measured (`k13_g_v2`)** | **27.1s** | — | **22.5s** *(queue)* | — | — |
| **14** (`13`) | `265.37` (`360,360`) | `46p` (`131..401`) | **Measured (`k14_g_v2`)** | **3.6m** (`218s`) | — | **2.15m** (`129s`) | ~22s | — |
| **15** (`14`) | `314.36` (`360,360`) | `52p` (`191..509`) | **Measured (`k15_g_v2`)** | **24.6m** (`1,478s`) | — | **13.0m** (`780s`) | **2.5m** | ~15s |
| **16** (`15`) | `375.31` (`720,720`) | `62p` (`191..571`) | **Measured (`k16_g_v2`)** | **4.54h** (`16,343s`) | — | **2.31h** (`8,334s`) | **27.2m** | **2.7m** |
| **17** (`16`) | **`441.17`** (`12.25M`) | `71p` (`211..661`) | **`5c_7c + [31]`**: `69p` (`31..643`) | **2.6d** (`61.6h`) *(3.2d)* | `2.3d – 2.9d` *(±11%)* | **30.8h** (`1.28d`) *(38.7h)* | **6.2h** | **37m** |
| **18** (`17`) | **`512.40`** (`12.25M`) | `82p` (`211..733`) | **`q2_7c` / `5c_7c`**: `80p` (`211..719`) | **37.0d** *(42.8d)* | `30.6d – 44.7d` *(±19%)* | **18.5d** *(21.4d)* | **3.7d** | **8.9h** |
| **19** (`18`) | **`592.85`** (`232.8M`) | `94p` (`211..811`) | **`q2_7c + [37]`**: `92p` (`37..797`) | **339d** (`0.93y`) *(1.27y)* | `292d – 1.08y` *(±15%)* | **170d** (`5.6 mo`) *(232d)* | **33.9d** | **3.4d** |
| **20** (`19`) | **`680.97`** (`232.8M`) | `107p` (`211..919`) | **`q2_7c`**: `105p` (`211..919`) | **25.8y** *(30.7y)* | `21.2y – 31.2y` *(±19%)* | **12.9y** *(15.3y)* | **2.57y** | **94.0d** |
| **21** (`20`) | **`780.73`** (`232.8M`) | `121p` (`211..1049`‡) | **`q2_7c`**: `119p` (`211..983`, **no `nw20`**) | **202y** *(255y)* | `166y – 246y` *(±20%)* | **101y** *(127y)* | **20.2y** | **2.02y** |

‡ *In the `k = 21` baseline safe list (`121p [211..1049]`), `p = 1049` is the sole prime exceeding `p = 1025` (`nw20_u8`, `7.82 M/s`); adding `PrimePowerGate` `q2_7c` lowers `p_max` to `983` (`nw16`), eliminating `nw20` entirely.*

### B. Aggressive Unvalidated Floor-Lowered Lists (`p < 211`, Cover-Tree Cost Only†)

If future fleet-scale lifting/tree screening validates lower-floor primes below `p = 211` (cf. [`ideas/FLOOR_VALIDATED_k17_k21.md`](../../ideas/FLOOR_VALIDATED_k17_k21.md) §3 — note `p ∈ [127..211]` require distributed shards rather than local 45s validation), cover-tree work drops an additional **`2.4–8.3×`** vs Table A Best (**`2.7–9.9×`** vs Safe `p ≥ 211` baseline):

| `k` (`n`) | Floor + `PrimePowerGate` List (`#`, range) | Speedup vs Safe `p ≥ 211` (`none`) | **1 Node (`1× 5060 Ti`)** *(no PP)* | **1σ Range (`1-node`)** | **Current 2-Node Cluster** | **10 Nodes** | **100 Nodes** |
|---:|---|---:|---:|---:|---:|---:|---:|
| **17** (`16`) | `72p` (`131..577`, `+5c_7c`) | **`3.6×`** | **21.4h** *(26.5h)* | `19.3h – 23.8h` *(±11%)* | **10.7h** | **2.1h** | **13m** |
| **18** (`17`) | `83p` (`131..647`, `+5c_7c`) | **`2.7×`** | **15.7d** *(18.3d)* | `13.2d – 18.6d` *(±17%)* | **7.8d** | **37.6h** (`1.57d`) | **3.8h** |
| **19** (`18`) | `96p` (`31..701`, Silver-excl. `+5c_7c`) | **`4.6×`** | **100.3d** *(131.2d)* | `85.8d – 117.2d` *(±16%)* | **50.1d** | **10.0d** | **24.1h** |
| **20** (`19`) | `115p` (`29..739`, excl. `41,43,61` `+q2_7c`) | **`9.9×`** | **3.10y** *(3.70y)* | `2.35y – 4.09y` *(±28%)* | **1.55y** | **113d** | **11.3d** |
| **21** (`20`) | `131p` (`29..839`, excl. `43` `+q2_7c`) | **`7.9×`** | **32.4y** *(37.6y)* | `24.2y – 43.5y` *(±29%)* | **16.2y** | **3.24y** | **119d** |

† **Key Caveats & Practical Takeaways:**
1. **Validated vs Unvalidated Floor Primes:** Table A lists are **100% ready to enqueue right now** (`p ≥ 211` plus the two Band-1 `ℓ = 1` validated floor primes `k = 17 p = 31` and `k = 19 p = 37`, which close in `4–5 ms` with `--ref-cpu` `l1_hash` PASS). Table B excludes small-prime lifting blowups (`p ≲ 151`) and requires fleet-sharded validation (`LR_SAT_JOINT` + `--cascade`) for medium floor primes `p ∈ [127..211]`.
2. **Prime-Power Gate Verification Overhead:** Discharging the 4–6 prime-power gates (`qᵉ ∈ {125, 343, 121, 169, 289, 361}`, already wired in `tools/fleet/server.py --pp-suite` & `make_bundle.py --pp-gate-bundle` and demonstrated in [`proof_bundles/pp_gates/`](../../proof_bundles/pp_gates/)) adds `< 0.5%` overhead for `k ≥ 16` (`≤ 0.035%` at `k = 20, 21`).
3. **100% Headless Utilization Bonus:** Dedicated headless runs at `--util-pct 100` (`20T` + `100%` GPU) measured **`1.12–1.16×`** additional throughput (`k=17 p=661`: `15.9` vs `14.2 M/s`; `k=21 p=1049`: `9.03` vs `7.82 M/s`), bringing **`k = 17` (`5c_7c + [31]`) down to ~`27h` (~`1.1` days)** on the current 2-node cluster!
4. **Cluster Feasibility Summary (`cafe-1` + `cafe-2` vs Scaled Fleet):**
   - **`k = 17`:** **~31h (`1.28d`) @ 85% (~27h @ 100%)** right now on `cafe-1` + `cafe-2` using Table A (`5c_7c + [31]`, `69p [31..643]`, `0` unvalidated floor risk)!
   - **`k = 18`:** **~18.5d @ 85% (~16d @ 100%)** on the current 2 nodes with `q2_7c` (`80p [211..719]`, down from `24.4d` in v1 thanks to Wave 1 + `nw12` `+29–34%`!), or **~3.7d** on 10 nodes.
   - **`k = 19`:** **< 1 GPU-year** (`339d` 1-node / **`33.9d`** on 10 nodes / **`3.4d`** on 100 nodes) with `q2_7c + [37]` (`92p [37..797]`, down from `1.57y` in v1!).
   - **`k = 20`:** **`~94d`** on 100 nodes (`q2_7c`, safe `p ≥ 211`), or **`~11.3d`** on 100 nodes if aggressive floor primes close (closing `k = 20 p = 37` and `k = 21 p = 41` Band-1 tight lifts in Lean is a clean high-value follow-up).
   - **`k = 21`:** **`~2.02y`** on 100 nodes (`q2_7c`, `119p [211..983]`, completely avoiding `nw20`), or **`~3.9 months`** (`119d`) on 100 nodes with aggressive floor primes — still needing further analytic bound tightening or GPU-native pruning alongside fleet scaling.
