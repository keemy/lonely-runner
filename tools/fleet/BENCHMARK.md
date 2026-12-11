# Cluster Benchmark & High-`k` Time Estimate Table (`k = 12..21`)

**Updated:** 2026-12-11 *(Campaign A `StagedCellsW15Sharp{12..21}` + Campaign B Deployed `4095d41` `S6-Algo-Core` + `S6-CUDA-SASS-Turbo` + Closed High-`k` Cherries)*

**Cluster Hardware (3 GPU worker nodes @ `--util-pct 95` = 19T/node, `~2.79×–3.04×` single RTX 5060 Ti by `nw` band):**
- **`cafe-1`** (`DESKTOP-PEHJEGU`, `100.94.45.40`): Intel Core Ultra 7 265K (19T @ 95%) + **RTX 5060 Ti (16 GB, `sm_120`)** (`1.00×`).
- **`cafe-2`** (`DESKTOP-ENJQTIE`, `100.73.190.101`): Intel Core Ultra 7 265K (19T @ 95%) + **RTX 5060 Ti (16 GB, `sm_120`)** (`1.00×`).
- **`office-1`** (`desktop-office-1` / `PC`): Intel Core i7-12700K (19T @ 95%) + **RTX 3070 Ti (8 GB, `sm_86`)** (`0.73×–1.04×` of RTX 5060 Ti across `nw12`–`nw16`; `0.72×–0.83×` on `lr_hybrid`).
- **Coordinator / Auditor:** Apple M5 Max (`ns-macbook-pro`, 18 cores, 40-core Metal GPU), running [`tools/fleet/server.py`](server.py) ([`fleet.db`](fleet.db)).

**Deployed Production Binaries:**
- **`lr-solver-fast.exe` (`4095d41`, `S6-Algo-Core` + `S6-CUDA-SASS-Turbo`, `x86-64-v3`):**
  - `cafe-1` & `cafe-2` (`sm_120`): SHA-256 `3954c20ff8d2b9184b22995e24898011f1195d3ae46263be16f1eb773e970015`
  - `office-1` (`sm_86`): SHA-256 `c24301efac76e35d7d5fb3155b886ce8e16d7eb1452724e889e6dd2877609fc0`
  - Verified: `98/98` local + `72/72` CUDA unit tests PASS; live deployed `8/8 PASS` bit-exact 128-bit `l1_hash` `--parity` on `cafe-1`, `office-1`, and Metal.
- **`lr_tree_pure.exe` (`9f0c176` Band-2 turbo):** SHA-256 `E5734F31...` across all 3 PCs (`177×–840×` faster Band-2 lifting).
- **`lr_hybrid.exe --gpu` (`sm_120` / `sm_86`):** Two-kernel GPU `cov2` + streaming census-lift (`9/9` live `k = 18` parity PASS, `100.000%` GPU Kernel-2 closure).

---

## 1. Deployed `4095d41` Steady-State GPU Benchmarks (`k = 18..21`, `nw12`–`nw16`)

Full Campaign B closeout: [`ideas/RESULTS_solver_speedup_1_5x.md`](../../ideas/RESULTS_solver_speedup_1_5x.md).  
**Primary Metric (Honest):** TRUE pure steady-state wall-clock geomean vs `c8cc88d` (`LR_GPU_REM=9` adaptive), `--threads 19 --gpu-pct 95` (CUDA) / `--threads 6` (Metal), `0` regressions across `8/8` primes on all 3 GPUs.

| Kernel Width (`p` band) / Metric | **`cafe-1` / `cafe-2` (`sm_120`, RTX 5060 Ti)** | **`office-1` (`sm_86`, RTX 3070 Ti)** | **Apple M5 Max (Metal, `6T`)** | **`sm_86 / sm_120`** | **3-PC Mult (`sm_120`-eq)** |
|---|---:|---:|---:|---:|---:|
| **`nw12`** (`p ∈ [601..768]`) | **`19.8–21.6 M/s`** *(`-15%..-21%` nodes, `24w/SM`, `0 B` spills)* | **`13.3–17.7 M/s`** *(`-15%..-20%` nodes, `20w/SM`, `0 B` spills)* | **`1.27×–1.44×`** *(`-16%..-26%` GPU nodes)* | `0.73×–0.85×` | **`~2.79×`** |
| **`nw14`** (`p ∈ [769..896]`) | **`14.3–16.6 M/s`** *(`-35%..-36%` nodes, `24w/SM`, `0 B` spills)* | **`12.3–14.6 M/s`** *(`-35%` nodes, `20w/SM`, `0 B` spills)* | **`1.39×–1.48×`** *(`-42%` GPU nodes)* | `0.84×–0.89×` | **`~2.86×`** |
| **`nw16`** (`p ∈ [897..1024]`) | **`10.9 M/s`** *(`-14.4%` nodes, `24w/SM`, `0 B` spills)* | **`11.4 M/s`** *(`-14.5%` nodes, `20w/SM`, `unroll 4`)* | **`1.338×`** *(`-18.1%` GPU nodes)* | `1.04×` | **`~3.04×`** |
| **PRIMARY: Pure Steady-State vs `c8cc88d`** | **`1.530×`** *(`21.48s` vs `32.22s`; cap10: **`1.562×`**; `1.438×` `gpu_ms`)* | **`1.516×` ad / `1.647×` r9** *(`28.92s` vs `40.14s`/`44.48s`; `1.399×` `gpu_ms`)* | **`1.386×`** *(`35.93s` vs `50.09s`; **`1.535×`** `gpu_ms`)* | — | **`8/8` parity PASS** |
| **SECONDARY: End-to-End vs `BUILTIN`** | **`4.706×`** *(cap10: `4.805×`)* | **`7.998×`** *(peak `48.86×` `k21_p941`)* | **`2.968×`** *(peak `10.45×` `k21_p941`)* | — | — |

---

## 2. Measured Cluster Proof Runs (`k = 12..17`) & Closed High-`k` Cherries

All v2 proof bundles (`k = 12..17`) are audited with scalar `--ref-cpu` bit-exact 128-bit `l1_hash` parity (`0` bad survivors) in [`proof_bundles/`](../../proof_bundles/).

| `k` (`n`) | Run / Bundle | Primes (`#`, range) | Shards | **1-Node Sum** | **Cluster Wall** | `l1_covers` | Status / Notes |
|---:|---|---|---:|---:|---:|---:|---|
| **12** (`11`) | `k12_g_v2` / `k12_w10` | `33p [67..251]` / `34p` | `33` / `34` | `3.8s` / `13.7s` | **`7.7s`** (2-PC) | `4.35M` | [`proof_bundles/k12`](../../proof_bundles/k12) |
| **13** (`12`) | `k13_roi` / `k13_g_v2` | `42p` ROI / `36p [179..401]` | `42` / `54` | `21.9s` / `27.1s` | **`12.25s`** (3-PC ROI) | `18.51M` | [`proof_bundles/k13`](../../proof_bundles/k13) |
| **14** (`13`) | `k14_roi` / `k14_g_v2` | `48p` ROI / `46p [131..401]` | `86` / `91` | `223.9s` / `217.8s` | **`82.7s`** (3-PC ROI) | `79.97M` | [`proof_bundles/k14`](../../proof_bundles/k14) |
| **15** (`14`) | `k15_roi` / `k15_g_v2` | `56p` ROI / `52p [191..509]` | `129` / `203` | `13.7m` / `24.6m` | **`4.94m`** (3-PC ROI) | `425.6M` | [`proof_bundles/k15`](../../proof_bundles/k15) |
| **16** (`15`) | `k16_g_v2` / `k16_roi_main` | `62p [191..571]` / `40p` main | `436` / `170` | `4.54h` / `1.16h` | **`2.31h`** (2-PC v2) | `5.56B` / `586.8M` | [`proof_bundles/k16`](../../proof_bundles/k16) *(ROI `137..239` `80/80` TIGHT)* |
| **17** (`16`) | `k17_g_v2` + `pp_289` | `71p [31, 211..661]` + `289` | `3,537 + 32` | `52.2h` (`78s` pp) | **`~17.4h`** (3-PC) | `20.11B` | [`proof_bundles/k17`](../../proof_bundles/k17) (`NO GAP`, `0` bad surv) |
| **19** (`18`) | `k19_cherry_73` | `p = 73` (`+4.29` nats) | `128/128` | `8.36h` (`30,091.6s`) | **`~2.8h`** (3-PC) | `20,755` | **CLOSED `TIGHT`** (`0` bad surv) |
| **21** (`20`) | `k21_cherry_p37` | `p = 37` (`+3.61` nats) | `256/256` | `2.18h` (`7,857.6s`) | **`~44m`** (3-PC) | `493,456` | **CLOSED `TIGHT`** (`0` bad surv) |

---

## 3. High-`k` Track `G` 3-PC `@ 95%` ETAs (`k = 17..21`, Combined `W15Sharp` + `4095d41`)

Strictly **Track `G` ONLY (`k ≥ 13`)**, combining pure-kernel Campaign A (`StagedCellsW15Sharp{17..21}`), Wave 11 unobstructed high-`PP` gates, and deployed Campaign B `4095d41` (`1.530×` `sm_120` / `1.516×` `sm_86` steady-state geomean).

| `k` (`n`) | `W15Sharp` `log B` | `+PP` / `+Cherry` (Closed) | Dominant `nw` | Pre-A/B 3-PC `@ 95%` | **Combined Boost** (`A × B`) | **Safe `p ≥ 211` 3-PC `@ 95%` ETA** | **Hybrid `p ≥ 127/131` 3-PC `@ 95%` ETA** |
|---:|---:|---|---:|---:|---:|---:|---:|
| **17** (`16`) | **`433.25`** | `+6.30` / `+6.80` (`29,31`) | `nw7`–`nw12` | `16.1h` (`4.8h` hyb) | **`~1.47×`** (`1.09×` × `1.35×`) | **`~11.0h`** | **`~3.4h`** (`p ≥ 131`) |
| **18** (`17`) | **`496.76`** | `+24.59` / `+6.80` (`29,31`) | `nw12` | `7.72d` (`3.06d` hyb) | **`~1.65×`** (`1.10×` × `1.50×`) | **`~4.7d`** | **`~1.9d`** (`p ≥ 131`) |
| **19** (`18`) | **`572.51`** | `+12.92` / `+11.33` (`31,37,73`) | `nw12`–`nw14` | `79.7d` (`28.4d` hyb) | **`~1.59×`** (`1.12×` × `1.42×`) | **`~50d`** (`1.6 mo`) | **`~18.5d`** (`p ≥ 127`) |
| **20** (`19`) | **`658.43`** | `+24.70` / `+3.61` (`37`) | **`nw14`** | `4.68y` (`1.68y` hyb) | **`~1.96×`** (`1.12×` × `1.75×`) | **`~2.4y`** | **`~10.5 mo`** (`0.88y`, `p ≥ 127`) |
| **21** (`20`) | **`751.63`** | `+29.59` / `+7.32` (`37,41`) | **`nw14`–`nw16`** | `32.1y` (`13.3y` hyb) | **`~1.68×`** (`~1.91×` hyb) | **`~19.1y`** | **`~7.0y`** (`p ≥ 127`) |

*Notes: Both ETA columns are 100% **Track `G`** (`StagedCellsW15Sharp{17..21}`); **`Safe p ≥ 211`** is kept strictly as a consistent benchmarking reference (free of `[127..199]` floor-prime exception variance), while **`Hybrid p ≥ 127/131`** is the practical production target. The `k = 19` ETA above is conservative (pre-`p = 73` closure); adding closed `p = 73` (`+4.29` nats) plus queued `{53, 71}` (`+8.23` nats) shaves an additional `1–2` top primes.*

---

## 4. `lr_hybrid --gpu` Crossover (`k = 18`) & Production Shard Map

Full live hardware crossover report: [`ideas/RESULTS_w9_cuda_hybrid_bench.md`](../../ideas/RESULTS_w9_cuda_hybrid_bench.md) (`19T / 95%`, `100.000%` GPU Kernel-2 census closure).  
**Exact Engine Crossover:** **`p* = 257 → 263` on RTX 5060 Ti (`sm_120`)** and **`p* = 263 → 277` on RTX 3070 Ti (`sm_86`)**.

| `k = 18` Prime `p` | `NW` (`L, Q`) | `sm_120` `lr_hybrid --gpu` | `sm_120` `lr-solver` (`2,3,3`) | `sm_86` `lr_hybrid` (`sm_86/120`) | Winner (`sm_120` / `sm_86`) |
|---:|:---:|---|---|---|---|
| **`127`** | `4` (`4, 508`) | **`5.88M` L1/s** (`4.26M` cens/s) | `0.01M` L1/s | **`4.87M` L1/s** (`0.83×`) | **`lr_hybrid`** (`>100×`) |
| **`173`** | `4` (`1, 173`) | **`19.07M` L1/s** (`18.42M` cens/s) | `0.18M` L1/s | **`15.72M` L1/s** (`0.82×`) | **`lr_hybrid`** (`106×`) |
| **`211`** | `4` (`2, 422`) | **`15.34M/s` \| `501s`** | `7.93M/s` \| `1,250s` | **`11.76M/s`** (`0.77×`) \| **`1,380s`** | **`lr_hybrid`** (`2.50×` / `~1.5×`) |
| **`263`** | `8` (`1, 263`) | `9.77M/s` \| `1,298s` | `11.51M/s` \| **`1,262s`** | **`7.25M/s`** (`0.72×`) \| **`1,814s`** | **TIE `p*`** / **`lr_hybrid`** (`1.83×`) |
| **`277`** | `8` (`1, 277`) | `9.57M/s` \| `2,619s` | **`15.11M/s` \| `1,347s`** | `6.96M/s` (`0.73×`) | **`lr-solver`** (`1.94×` / `~1.5×`) |
| **`313`** | `8` (`1, 313`) | `8.96M/s` \| `6,956s` | **`33.40M/s` \| `487s`** | `6.52M/s` (`0.73×`) | **`lr-solver`** (`14.3×` / `~14×`) |
| **`401`** | `8` (`1, 401`) | `7.18M/s` \| `15,346s` | **`28.73M/s` \| `3,071s`** | `5.17M/s` (`0.72×`) | **`lr-solver`** (`5.00×` / `5.70×`) |

**Recommended `k = 18` `--shard-map` (`5–10 min` / shard on RTX 5060 Ti, `< 0.5%` GPU tail drain):**
- `hybrid --gpu` (`p ∈ [131..251]`): `--shard-map "0:4"`
- `lr-solver` (`p ≥ 257`, `split_depth = 3`): `--shard-map "0:4,330:8,440:16,520:32,580:64,630:128,650:256,700:512"`
