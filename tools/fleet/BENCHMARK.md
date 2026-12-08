# Cluster Benchmark & High-`k` Time Estimate Table (`k = 12..21`)

**Date:** 2026-12-08  
**Cluster Hardware (2 worker nodes):**
- **`cafe-1`** (`DESKTOP-PEHJEGU`, `100.94.45.40`): Intel Core Ultra 7 265K (20T; worker capped at `--util-pct 85` = **17T**, `--priority below-normal`) + **NVIDIA GeForce RTX 5060 Ti (16 GB)** @ 85% GPU util.
- **`cafe-2`** (`DESKTOP-ENJQTIE`, `100.73.190.101`): Identical Intel Core Ultra 7 265K (17T @ 85%) + **NVIDIA GeForce RTX 5060 Ti (16 GB)** @ 85% GPU util.
- **Coordinator / Auditor:** Apple M5 Max (`ns-macbook-pro`, 18 cores, Metal GPU), hosting [`tools/fleet/server.py`](server.py) ([`fleet.db`](fleet.db)) over Tailscale.

**Solver Binary:** `lr-solver-fast.exe` (SHA256 `8D9D1A3E62ED65BD8EB41EF66B8A822EC09C5BA1795FD8102CE1CD01BEF04E48`, AVX2 `wgain` + CUDA `sm_120` hybrid frontier stealing), invoked with production flags (`LR_ORDERLY=4`, `LR_ORDERLY_LEAF=1`, `LR_WSHIFT=1`, `LR_BRANCH=4`, `LR_WGAIN=4`, `LR_WGAIN_ROUNDS=9`, `LR_WGAIN_MIN_REM=2`, `LR_WGAIN_PATTAB=2`, `LR_WGAIN_STEP=1`, `LR_DOM_LIFT=1`, `LR_GPU_FLAGS=2876485`, `LR_GPU_BATCH=65536`, `LR_GPU_STEPS=1024`, `LR_CPU_STEAL=1`, `LR_GPU_CPU_STEAL=1`).

---

## 1. Audited Full Cluster Benchmarks (`k = 12..16`, S6 Track G)

All five runs (`k12_g`..`k16_g`) are recorded in [`tools/fleet/fleet.db`](fleet.db) and 100% verified by [`tools/fleet/audit.py`](audit.py) (shard completeness, exact `LR_SHARD_INFO` work-item partition sum, `ln(D) + ∑ ln(p) ≥ B` against both the run bound and the updated S6+3a bound in [`LonelyRunner/Sieve/BOUNDS.md`](../../LonelyRunner/Sieve/BOUNDS.md), zero bad survivors, and independent Mac M5 Max replays in [`audit_k12.json`](audit_k12.json)–[`audit_k16.json`](audit_k16.json) plus fresh-seed verification replays).

| `k` (`n`) | Run ID | Run `B` (`3a` `B` / `D₀`) | Chain / Expect | Primes (`#`, range) | Shards | Raw Sum Worker Time (`1-node`) | Raw 2-Node Wall | **Recalibrated `fast` Binary (`1-node` / `2-node`)** | Total Nodes (`CPU + GPU`) | Avg Rate `fast` *(raw)* (`M/s`) | `l1_covers` | Growth vs `k-1` (`fast`) |
|---:|---|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **12** (`11`) | `k12_g` | `173.7268` (`173.7118` / `27,720`) | `2,2,3` / `EMPTY` | `33` (`67..251`) | `33` | **3.7s** (`3.67s`) | 16.5s* | **3.7s / ~2s*** | `0.013B` | **3.45**† | `4.35M` | — |
| **13** (`12`) | `k13_g` | `214.5499` (`214.5499` / `360,360`) | `2,2,2,2` / `TIGHT` | `36` (`179..401`) | `54` | **22.5s** (`22.51s`) | **20.1s*** | **22.5s / 11.3s*** | `0.386B` | **17.13** | `2.51M` | **`6.1×`** |
| **14** (`13`) | `k14_g` | `265.3835` (`265.3735` / `360,360`) | `2,2,2,2,7` / `EMPTY` | `46` (`131..401`) | `91` | **205.1s** (`3.4m`) | **124.0s** (`2.1m`) | **3.4m / 1.7m** | `2.030B` | **9.90**† | `80.0M` | **`9.1×`** |
| **15** (`14`) | `k15_g` | `314.3662` (`314.3562` / `360,360`) | `2,3,5` / `EMPTY` | `52` (`191..509`) | `203` | 2,921.1s (`48.7m`)‡ | 1,549.1s (`25.8m`)‡ | **27.0m / 13.5m** | `34.84B` | **21.5** *(11.93)*‡ | `316.3M` | **`7.9×`** |
| **16** (`15`) | `k16_g` | `375.3193` (`375.3093` / `720,720`) | `2,2,2,2` / `EMPTY` | `62` (`191..571`) | `436` | 20,729.7s (`5.76h`)§ | 12,567.9s (`3.49h`)§ | **4.36h / 2.18h** *(4.14h excl. `p=193`)* | `282.15B` | **18.0** *(13.61)*§ | `5,565M` | **`9.7×`** |

\* *Queue overhead on sub-second tasks:* For `k12_g`, `cafe-1` finished all 33 primes (`3.67s` total solver time, `16.46s` HTTP claim/complete span) before `cafe-2` completed SSH login. For `k13_g`, `cafe-1` (`25` shards, `11.00s`) and `cafe-2` (`29` shards, `11.51s`) split evenly; `~8.6s` of the `20.11s` wall was HTTP/process-launch overhead across 54 tiny shards. For `k14_g`, `cafe-1` (`44` shards, `94.77s`) and `cafe-2` (`47` shards, `110.35s`) achieved `1.65×` cluster speedup (including `~14s` HTTP/spawn overhead over 91 shards).  
† *Lifting-heavy small primes & CUDA init* lower the average `nodes/s` on `k=12` (CUDA init + `p=79..157` lifting) and `k=14` (`p=131..241` lifting with `80.0M` `l1_covers`, led by `p=137` at `10.17s` / `0.13 M/s`); on `4`-shard GPU primes (`p=337..373`), `k=14` runs at `10.8–15.1 M/s` (dropping to `7.0–8.6 M/s` on `8`-shard `p=383..401` due to per-process CUDA startup on ~2s shards).  
‡ *Old binary recalibration (`k15_g`):* `k15_g` ran 100% on the earlier `lr-solver.exe` (before the AVX2/CUDA rewrite). Direct same-shard re-runs on `cafe-1` with `lr-solver-fast.exe` measured **`2.03–2.08×`** speedup on tree-dominated primes (`p=373`: `6.83s → 3.29s`; `p=467`: `27.45s → 13.26s`; `p=509`: `10.66s → 5.25s`), `1.49×` at mid-range (`p=307`: `11.37s → 7.63s`), and `1.14×` on lifting-heavy small primes (`p=211`: `52.48s → 45.93s`). Piecewise recalibration (`p ≤ 251`: `424.8s / 1.14`, `251 < p ≤ 337`: `161.1s / 1.49`, `p > 337`: `2,335.2s / 2.05`) yields **`1,620s` (`27.0m`, `21.5 M/s` avg)** 1-node time.  
§ *Mixed binary recalibration (`k16_g`):* In `fleet.db`, `cafe-1` switched to `lr-solver-fast.exe` after its first `75` shards (`p=523 7/16`) while `cafe-2` switched after its first `111` shards (`p=499 0/16`), giving `186` old-binary shards (`p=503..571`, `11,737.3s`) and `250` fast-binary shards (`p=191..523`, `8,992.4s`). Direct same-shard re-runs on `cafe-1` measured **`1.74×`** speedup at `p > 513` (`nw10`: `p=541 0/32` `44.66s → 25.70s`; `p=557 0/32` `55.26s → 31.78s`; `p=571 0/32` `64.94s → 37.61s`), while overlapping fast-vs-old shards in `fleet.db` directly measured **`1.96×`** at `p ≤ 513` (`nw8`: `p=503, 509`, `19.4–20.2 M/s` fast vs `9.9–10.3 M/s` old). Applying `1.74×` to the `176` old shards at `p > 513` (`11,146.2s`) and `1.96×` to the `10` old shards at `p ≤ 513` (`591.1s`) yields **`15,700s` (`4.36h`, `18.0 M/s` avg)** recalibrated 1-node time (`14,888s` / `4.14h` excluding the single lifting outlier `p=193` at `812.3s` with `2.61B` `l1_covers`).

### Single-Node Speedup vs Apple M5 Max (18T + Metal GPU)

From clean independent replay checks (`audit_k12..15.json`) and `k=15/16` recalibration:
- **`k=13` (`p=353, 373`):** 1× RTX 5060 Ti (@ 85%) is **`1.68–1.85×`** faster than idle M5 Max.
- **`k=14` (`p=373, 401`):** **`1.77–1.89×`** faster than idle M5 Max (`1.27×` on lifting-heavy `p=241`).
- **`k=15` (`p=373 3/4`):** **`2.03×`** faster than idle M5 Max (`3.29s` fast binary vs `6.67s` M5 Max).
- **`k=16` (`p=557`):** **`~2.9×`** faster than M5 Max (`~31.4s` est. fast binary on `4/32` [`54.62s / 1.74`; `0/32` measured `31.78s`] vs `90.91s` M5 Max on `4/32`). *(Note: `audit_k16.json` recorded higher apparent ratios of `3.5–5.7×` on `p=277, 421, 523 1/16`, but M5 Max exhibited `2×` background-contention variance during `audit_k16` — e.g., `p=523 1/16` took `282.5s` vs `141.5s` on `14/16` despite similar `79.9s` vs `74.2s` worker times.)*

---

## 2. Direct Calibration Anchors for High `k` (`k = 17..21`)

To avoid blind exponential extrapolation, high-`k` estimates are anchored by **two direct measurement methods** on `lr-solver-fast.exe`:
1. **Direct stratified shards (`LR_SPLIT_DEPTH=3`, `LR_SHARD=i/N`, round-robin `idx % N == i` with `4–6%` shard CV) on `cafe-1` & `cafe-2` (@ 85%):** Exact full-prime wall time and GPU+CPU throughput for `k=17` (`p=331, 449, 571, 643, 661`) and `k=18` (`p=449`), plus 20-second steady-state GPU+CPU throughput probes (`M nodes/s`) on `cafe-2` for `k=18..21` (`p=557..1009`).
2. **Exact Horvitz-Thompson subtree sampling (`LR_SAMPLE=seed:depth`, `N=400..800` samples, 0 timeouts):** Unbiased node-count estimator of the exact `WGAIN4 + O4` solver. Validated against **six** ground-truth full/shard measurements across `k=15..18` (and independently confirmed depth-invariant on `k=17 p=661` across `depth=6, 7, 8` at `N=400`: `2.50e11, 3.01e11, 3.18e11` vs actual `2.82e11`):
   - `k=15 p=509`: `LR_SAMPLE = 1.43e9` vs actual `1.69e9` (`0.85×`)
   - `k=16 p=571`: `LR_SAMPLE = 1.93e10` vs actual `1.74e10` (`1.11×`)
   - `k=17 p=449`: `LR_SAMPLE = 3.99e10` vs actual shard `3.67e10` (`1.09×`)
   - `k=17 p=571`: `LR_SAMPLE = 1.14e11` vs actual shards `1.27e11` (`0.90×`)
   - `k=17 p=661`: `LR_SAMPLE = 3.17e11` vs actual shards `2.82e11` (`1.13×`)
   - `k=18 p=449`: `LR_SAMPLE = 1.10e11` vs actual shards `1.01e11` (`1.09×`)

| `k` (`n`) | Anchor `p` (`(p-1) mod k`, CUDA `nw`) | Measurement Method | Measured Nodes (`± 1σ`) | Measured Cluster Rate (`cafe-1/2`, 85%) | Est. Full-Prime Time (`1-node`) |
|---:|---:|---|---:|---:|---:|
| **17** (`16`) | `331` (`7`, `nw7`) | Direct shard `1/8` (`21.61s`, EMPTY) | `5.46e9` | `31.6 M/s` | **2.9m** (`173s`) |
| **17** (`16`) | `449` (`6`, `nw7`) | Direct shard `1/32` (`44.33s`, EMPTY) | `3.67e10` | `25.9 M/s` | **23.6m** (`1,419s`) |
| **17** (`16`) | `571` (`9`, `nw10`) | Direct shards `1,129/256` (`29.66s` avg, EMPTY) | `1.27e11` | `16.7 M/s` | **2.11h** (`7,593s`) |
| **17** (`16`) | `643` (`13`, `nw12`) | Direct shards `1,257/512` (`33.47s` avg, EMPTY) | `2.25e11` | `13.2 M/s` | **4.76h** (`17,134s`) |
| **17** (`16`) | `661` (`14`, `nw12`) | Direct shards `1,257/512` (`43.96s` avg, EMPTY) | `2.82e11` *(LR_S `3.17e11`)* | `12.5 M/s` | **6.25h** (`22,505s`) |
| **18** (`17`) | `449` (`16`, `nw7`) | Direct shards `0,64/128` (`30.44s` avg, EMPTY) | `1.01e11` *(LR_S `1.10e11`)* | `25.9 M/s` | **1.08h** (`3,896s`) |
| **18** (`17`) | `557` (`16`, `nw10`) | `LR_SAMPLE` (`N=200`) + `cafe-2` rate probe | `4.25e11 ± 1.22e11` | `17.4 M/s` | **6.8h** |
| **18** (`17`) | `661` (`12`, `nw12`) | `LR_SAMPLE` (`N=800`) + `cafe-2` rate probe | `1.96e12 ± 0.41e12` | `11.8 M/s` | **46.1h** (`1.9d`) |
| **18** (`17`) | `733` (`12`, `nw12`) | `LR_SAMPLE` (`N=800`) + `cafe-2` rate probe | `4.02e12 ± 1.21e12` | `11.9 M/s` | **93.8h** (`3.9d`) |
| **19** (`18`) | `661` (`14`, `nw12`) | `LR_SAMPLE` (`N=600`) | `6.62e12 ± 1.24e12` | `~11.5 M/s` *(est.)* | **6.7d** (`160h`) |
| **19** (`18`) | `733` (`10`, `nw12`) | `LR_SAMPLE` (`N=800`) + `cafe-2` rate probe | `1.67e13 ± 0.25e13` | `10.5 M/s` | **18.4d** (`442h`) |
| **19** (`18`) | `811` (`12`, `nw14`) | `LR_SAMPLE` (`N=800`) + `cafe-2` rate probe | `3.47e13 ± 0.45e13` | `8.30 M/s` | **48.4d** |
| **20** (`19`) | `757` (`16`, `nw12`) | `LR_SAMPLE` (`N=800`) + `cafe-2` rate probe | `1.24e14 ± 0.22e14` | `10.6 M/s` | **135d** (`0.37y`) |
| **20** (`19`) | `887` (`6`, `nw14`) | `LR_SAMPLE` (`N=800`) + `cafe-2` rate probe | `7.23e14 ± 1.23e14` | `9.91 M/s` | **2.31y** (`844d`) |
| **20** (`19`) | `937` (`16`, `nw16`) | `LR_SAMPLE` (`N=400`) | `8.39e14 ± 2.65e14` | `~9.5 M/s` *(est.)* | **2.80y** |
| **21** (`20`) | `859` (`18`, `nw14`) | `LR_SAMPLE` (`N=800`) + `cafe-2` rate probe | `1.15e15 ± 0.23e15` | `11.7 M/s` | **3.11y** |
| **21** (`20`) | `967` (`0`, `nw16`) | `LR_SAMPLE` (`N=400`) | `6.22e15 ± 1.43e15` | `~11.4 M/s` *(est.)* | **17.3y** |
| **21** (`20`) | `1009` (`0`, `nw16`) | `LR_SAMPLE` (`N=800`) + `cafe-2` rate probe | `7.63e15 ± 1.45e15` | `11.4 M/s` | **21.2y** |
| **21** (`20`) | `1049` (`19`, **`nw20`**‡) | `LR_SAMPLE` (`N=400`) | `5.39e15 ± 1.01e15` | `~11.0 M/s` *(est.‡)* | **15.5y**‡ |

*(Note how the `1 mod k` residue effect is directly confirmed at `k=21`: `p=1049` with `(p-1) mod 21 = 19` has a **smaller** tree (`5.39e15`) than `p=967` (`6.22e15`, `r=0`) despite being 8.5% larger.)*  
‡ **`nw20` kernel cliff (`p > 1025`):** In [`tools/solver/cuda/cuda_bridge.cu`](../solver/cuda/cuda_bridge.cu#L497-L509), crossing `p = 1025` switches from `nw16` (`512` bits, `fast_sgs_per_tg = 4`, `uint8_t` counts) to `nw20` (`640` bits, `fast_sgs_per_tg = 2`, `uint16_t` counts), halving max warps/block. Because `p=1049` was not rate-probed on `cafe-2`, its rate carries higher uncertainty (`±25%`), propagated into the `k=21` Table A `1σ` band below; notably, adding the Lean-proved `q2_7c` prime-power gates lowers `k=21` `p_max` from `1049` to `997`, avoiding `nw20` completely.

---

## 3. High-`k` Full-Proof Time Estimate Table (`k = 12..21`, Current S6+3a Track G)

All `k = 17..21` prime lists below use the **current Lean-verified S6+3a Track G bounds** in [`LonelyRunner/Sieve/BOUNDS.md`](../../LonelyRunner/Sieve/BOUNDS.md) (`441.3507 / 512.6635 / 593.1826 / 681.0533 / 781.7276` on `baseLcm`, Workstream 3a — shaving `-2.32` to `-8.20` nats off the earlier `c3236b2` S6 baseline) and are generated and verified (`verify_log_bound_cert_sub: PASS`) by `lr-wbounds pick-primes`. We also show the immediate, provable reduction from the already-formalized unobstructed **Prime-Power Gates** in [`LonelyRunner/Sieve/PrimePowerGate.lean`](../../LonelyRunner/Sieve/PrimePowerGate.lean) (`q2_7c`: `[343, 121, 169, 289(, 361)]`, `+11.69..+14.63` nats; `5c_7c`: `+ 125`, `+14.91..+17.85` nats for `k ≤ 19`).

Per-prime wall times are integrated using an inverse-variance weighted Bayesian log-linear model matching `lr-wbounds`'s `prime_cost_model` prior (`b₀ = 0.45(k-1) ± 0.05(k-1)`, `β = 2.1(k-1)`):

$$T(k, p) = \exp\!\left(\hat{a}_k + \hat{b}_k (\ln p - \bar{x}_k) - 2.1(k-1)\,\frac{(p-1) \bmod k}{p-1}\right)$$

which captures both tree-size growth (`Nodes ∝ p^{0.35..0.43(k-1)}`) and GPU bitset-width throughput decay (`Rate ∝ p^{-1.4..-1.7}` across `nw7..nw16`), giving posterior wall slopes $\hat{b}_k/(k-1) = 0.440, 0.459, 0.459, 0.447, 0.424$ across `k = 17..21` (anchor fit ratios within `0.84×–1.19×`). Out-of-sample validation from 4 sparse anchors on the full `k = 14, 15, 16` cluster runs gives `pred/actual = 1.00×, 0.98×, 1.04×` on tree-dominated primes (`0.98×` on full `k=16` excl. `p=193`). The `1σ` bands propagate all three error terms via the delta method: (i) anchor measurement/`LR_SAMPLE` SE (Birge-inflated if $\chi^2/\text{dof} > 1$), (ii) slope uncertainty across the effective prime shift $|\ln p_{\text{eff}} - \bar{x}_k|\,\sigma_b$, and (iii) systematic rate/kernel uncertainty (`10%` at `k=17`, `15%` at `k=18..21` `nw ≤ 16`, `22%` when `nw20` enters). All times are for **`lr-solver-fast.exe` @ 85% utilization** (`1` node = 1× RTX 5060 Ti + 17T Core Ultra 7 265K), assuming near-linear sharded scaling (`LR_SPLIT_DEPTH=3..4`).

### A. Safe-Floor S6+3a Track G Lists (`p ≥ 211` for `k ≥ 17`, minimal small-prime lifting risk)

| `k` (`n`) | S6+3a `B` (`D₀`) | Prime List (`#`, range) | Status / Method | **1 Node (`1× 5060 Ti`)** | **1σ Range (`1-node`)** | **Current 2-Node Cluster** | **10 Nodes** | **100 Nodes** | **With `PrimePowerGate` (`+q2_7c` / `+5c_7c`, 1-Node)** |
|---:|---:|---|---|---:|---:|---:|---:|---:|---:|
| **12** (`11`) | `173.71` (`27,720`) | `33p` (`67..251`) | **Measured (`k12_g`)** | **3.7s** | — | **~2s** *(16.5s queue)* | — | — | — |
| **13** (`12`) | `214.55` (`360,360`) | `36p` (`179..401`) | **Measured (`k13_g`)** | **22.5s** | — | **20.1s** *(11.3s compute)* | — | — | — |
| **14** (`13`) | `265.37` (`360,360`) | `46p` (`131..401`) | **Measured (`k14_g`)** | **3.4m** (`205s`) | — | **2.1m** (`124s`) | ~21s | — | — |
| **15** (`14`) | `314.36` (`360,360`) | `52p` (`191..509`) | **Measured + recal.** | **27.0m** *(48.7m old)* | — | **13.5m** *(25.8m old)* | **2.7m** | ~16s | — |
| **16** (`15`) | `375.31` (`720,720`) | `62p` (`191..571`) | **Measured + recal.** | **4.36h** *(5.76h mix)* | — | **2.18h** *(3.49h mix)* | **26.2m** | **2.6m** | — |
| **17** (`16`) | `441.35` (`12.25M`) | `71p` (`211..661`) | **Direct shards (`×5`)** | **3.3d** (`79h`) | `2.9d – 3.7d` *(±12%)* | **39.5h** (`1.65d`) | **7.9h** | **47m** | **3.0d** (`69p`) / **2.8d** (`69p`) |
| **18** (`17`) | `512.66` (`12.25M`) | `82p` (`211..733`) | **Shard + `LR_SAMPLE`** | **48.9d** | `39.8d – 60.0d` *(±21%)* | **24.4d** | **4.9d** | **11.7h** | **43.6d** (`80p`) / **41.3d** (`80p`, `≤719`) |
| **19** (`18`) | `593.18` (`232.8M`) | `94p` (`211..811`) | **`LR_SAMPLE` + rate** | **1.57y** (`575d`) | `1.30y – 1.91y` *(±19%)* | **287d** (`9.4 mo`) | **57.5d** | **5.7d** | **1.32y** (`92p`, `≤797`) / **1.20y** (`91p`, `≤797`) |
| **20** (`19`) | `681.05` (`232.8M`) | `107p` (`211..919`) | **`LR_SAMPLE` + rate** | **30.0y** | `24.3y – 36.9y` *(±21%)* | **15.0y** | **3.00y** | **110d** | **25.2y** (`105p`, `≤919`) |
| **21** (`20`) | `781.73` (`232.8M`) | `122p` (`211..1049`‡) | **`LR_SAMPLE` + rate** | **237y** | `183y – 308y` *(±26%)* | **119y** | **23.7y** | **2.37y** | **205y** (`119p`, `≤997`, no `nw20`) |

### B. Floor-Lowered S6+3a Track G Lists (Aggressive `p_min`, Search-Tree Cost Only†)

Lowering `p_min` via `pick_and_solve.py` / floor schedules drops the top primes and cuts cover-tree work by **`2.5–7.5×`** (`2.8–9.0×` combined with `PrimePowerGate`):

| `k` (`n`) | Floor Prime List (`#`, range) | Speedup vs Safe `p≥211` | **1 Node (`1× 5060 Ti`)** | **1σ Range (`1-node`)** | **Current 2-Node Cluster** | **10 Nodes** | **100 Nodes** | **With `PrimePowerGate` (`+q2_7c` / `+5c_7c`, 1-Node)** |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| **17** (`16`) | `74p` (`131..593`) | **`3.1×`** | **25.6h** (`1.07d`) | `22.8h – 28.8h` *(±12%)* | **12.8h** | **2.6h** | **15m** | **22.9h** (`72p`) / **20.7h** (`72p`, `≤577`) |
| **18** (`17`) | `85p` (`131..683`) | **`2.5×`** | **19.9d** | `16.4d – 24.0d` *(±19%)* | **9.9d** | **47.7h** (`2.0d`) | **4.8h** | **17.4d** (`83p`, `≤647`) / **15.9d** (`83p`, `≤647`) |
| **19** (`18`) | `99p` (`31..719`, Silver-style excl.) | **`3.2×`** | **179.5d** (`0.49y`) | `143d – 226d` *(±23%)* | **89.7d** (`3.0 mo`) | **17.9d** | **43.1h** (`1.8d`) | **151.2d** (`97p`, `≤701`) / **139.0d** (`96p`, `≤701`) |
| **20** (`19`) | `117p` (`29..739`, excl. `41,43,61`) | **`7.5×`** | **3.99y** | `2.98y – 5.33y` *(±29%)* | **1.99y** | **146d** | **14.6d** | **3.35y** (`115p`, `≤739`) |
| **21** (`20`) | `133p` (`29..859`, excl. `43`) | **`7.2×`** | **33.0y** | `24.5y – 44.4y` *(±30%)* | **16.5y** | **3.30y** | **121d** | **28.1y** (`131p`, `≤839`) |

† **Important Caveats for Table B & High `k`:**
1. **Small-prime lifting blowups are excluded from Table B:** At `p < 211`, level-1 covers explode exponentially (for example, `k=16 p=193` took `812s` on lifting alone; at `k=20/21`, `p < 300` requires smallest-level-first cascades `ℓ = 20, 28, 35, 63, 140, 147` and per-prime screening via `scripts/pick_and_solve.py` to exclude lifting blowup outliers).
2. **Prime-Power Gate Verification Cost (`q2_7c` / `5c_7c`):** The `PrimePowerGate` columns above reflect the cover-tree time of the shortened prime lists; discharging the 4–6 small prime-power gates themselves (`qᵉ ∈ {125, 343, 121, 169, 289, 361}`) adds `< 0.5%` overhead for `k ≥ 16` (`≤ 0.035%` at `k = 20, 21`, per [`ideas/SUMMARY_k12_k21_provable_improvements.md`](../../ideas/SUMMARY_k12_k21_provable_improvements.md)).
3. **Algorithmic Pruning Status (`k ≥ 19`):** All estimates assume the **current production GPU+CPU `WGAIN4 + O4` kernel** (`LR_DUALINH=0`). Note that Workstreams 2a and 2b ([`ideas/RESULTS_second_order_direct.md`](../../ideas/RESULTS_second_order_direct.md), [`ideas/RESULTS_fast_lp_dual.md`](../../ideas/RESULTS_fast_lp_dual.md)) formally evaluated direct second-order bounds and `< 0.5 ms` AMX+NEON LP duals (`1.56–2.15×` faster than `O4+DI10`) and reached **strict NO-GO** against GPU (`0.06–0.97×` vs `Metal GPU12`, which clears a full `rem = 9` subtree in `39–53 μs`). Therefore, near-term speedups at `k = 20, 21` must come from **bound tightening** (currently within `+0.005–0.030` nats of the `R++(M=512)` floor for `k ≤ 20`, so higher-`M`/new-geometry bounds are needed) or genuinely GPU-native pruning rather than CPU LP duals.
4. **100% vs 85% Utilization:** Running dedicated headless workers at `--util-pct 100` (20T + 100% GPU duty cycle + double-buffered `max_in_flight = 2` GPU streams in [`solver.rs`](../solver/src/solver.rs#L8298), vs single-slot `max_in_flight = 1` at `85%`) should yield `≥ 1.15–1.20×` additional throughput per node (not separately benchmarked).
5. **Practical Takeaways for the Current 2-Node Cluster:**
   - **`k = 17` is immediately feasible right now:** **~1.65 days** (`p ≥ 211`, or **~1.4 days** with `5c_7c`) — or **~10–13 hours** with screened `p ≥ 131` — on `cafe-1` + `cafe-2`!
   - **`k = 18` is feasible with modest expansion:** **~21–24 days** (`p ≥ 211`) or **~8–10 days** (`p ≥ 131`) on the current 2 nodes — or **~1.6–4.9 days** on a 10-node RTX 5060 Ti cluster.
   - **`k = 19` needs a mid-sized fleet (~20–50 GPUs):** **`~14–18 days`** on 10 nodes or **`~1.4–1.8 days`** on 100 nodes with floor primes (`~4.4–5.7 days` on 100 nodes at `p ≥ 211`).
   - **`k = 20` is reachable on a 100-GPU fleet with floor primes (`~12–15 days`)**, while **`k = 21`** (`~3.4–4 months` on 100 nodes even with floor + `q2_7c`) requires further bound or GPU-native algorithmic breakthroughs alongside fleet scaling.
