# Cluster Benchmark & High-`k` Time Estimate Table (`k = 12..21`)

**Updated:** 2026-12-12 *(100%-Sound `StagedCellsW17Sound{12..21}` `dd473c8` + Campaign E Wave E2 Deployed `7f7e327` `+39%`–`+48%` + Expanded 5-PC GPU Fleet + Sailbox CPU-Only Burst)*

**Cluster Hardware — Expanded 5-PC GPU Fleet (`--util-pct 95` = 19T/node, `~4.73×–4.82×` single RTX 5060 Ti; 3-PC reference `cafe-1..2` + `office-1` = `~2.73×–2.82×`):**
- **`cafe-1`, `cafe-2`, `cafe-3`, `cafe-4`** (4 nodes): Intel Core Ultra 7 265K (19T @ 95%) + **RTX 5060 Ti (16 GB, `sm_120`)** (`1.00×` each; `4.00×` combined).
- **`office-1`** (1 node): Intel Core i7-12700K (19T @ 95%) + **RTX 3070 Ti (8 GB, `sm_86`)** (`0.73×–0.82×` of RTX 5060 Ti across `nw12`–`nw16` on `7f7e327`; `0.72×–0.83×` on `lr_hybrid`).
- **Sailbox CPU-Only Burst Fleet** ([`tools/fleet/sail_runner.py`](sail_runner.py), [`SAILBOX_FLEET.md`](SAILBOX_FLEET.md)): Ephemeral `--no-network` `N × 8`-vCPU Linux `x86_64` (`x86-64-v3`) Sailboxes for `lr_tree_pure` cherries (`14 × 8v ≈ 1.0×` 3-PC `57T` CPU, `~$0.017/used vCPU-hr`, zero persistent volumes).
- **Coordinator / Auditor:** Apple M5 Max (18 cores, 40-core Metal GPU), running [`tools/fleet/server.py`](server.py) ([`fleet.db`](fleet.db)).

**Deployed Production Binaries (`HEAD = 7f7e327` / `a8093aa`, zero `-D` flags, untouched `build.rs`):**
- **`lr-solver-fast.exe` (`7f7e327`, Campaign E Wave E2, `x86-64-v3`):**
  - `cafe-1..4` (`sm_120`): isolated 8-prime **`11.087s` med / `11.142s` live** (**`1.476×` wall_sum / `1.485×` wall_gm** vs `ded5d4b` med `16.366s`; `1.470×` vs `16.292s` iso; **`~2.91×` cumulative** vs `c8cc88d`).
  - `office-1` (`sm_86`): isolated 8-prime **`15.408s` med / `15.699s` live** (**`1.390×`–`1.425×` wall_sum / `1.463×`–`1.512×` wall_gm** vs `ded5d4b` `21.410s` rec / `21.951s` live; **`~2.61×–2.89×` cumulative** vs `c8cc88d`).
  - Local Metal (`Apple M5 Max`, `6T`): **`28.637s`** (**`1.105×` wall / `1.254×` GPU** vs `ded5d4b` `31.642s`; **`~1.84×` wall / `~2.71×` GPU cumulative** vs `c8cc88d`).
  - Verified: `99/99` local + `93/93` CUDA unit tests (`72` `lr-solver` + `10` `lr_hybrid` + `11` `lr_tree_pure`) PASS, `0` warnings; **`32/32 PASS`** bit-exact 128-bit `l1_hash` `--parity` (`8/8` `cafe-1`, `8/8` `office-1`, `8/8` Metal default, `8/8` Metal `LR_FAST_REM2=1`).
- **`lr_tree_pure.exe` (`fb3e42c` coupled-`WShift` + `a8093aa` `--e1-shard` level-2 sub-sharding with 128-bit `e1_hash` parity):** deployed across fleet PCs + Sailbox `x86-64-v3` cache (`0` bad survivors across all closed Band-2 cherries; `11/11` unit tests PASS).
- **`lr_hybrid.exe --gpu` (`sm_120` / `sm_86`):** Two-kernel GPU `cov2` + streaming census-lift (`9/9` live `k = 18` parity PASS, `100.000%` GPU Kernel-2 closure).

---

## 1. Deployed `7f7e327` (Campaign E Wave E2) Steady-State GPU Benchmarks (`k = 18..21`, `nw12`–`nw16`)

Full Campaign E closeout: [`ideas/RESULTS_e2_solver_20pct.md`](../../ideas/RESULTS_e2_solver_20pct.md) · Campaign B/C history: [`ideas/RESULTS_solver_speedup_1_5x.md`](../../ideas/RESULTS_solver_speedup_1_5x.md).  
**Primary Metric (Honest):** TRUE pure steady-state wall-clock speedup vs `ded5d4b` (exact `PROD_SOLVER_ENV`, zero `--env` overrides, zero `-D` compile flags, `--threads 19 --gpu-pct 95` CUDA / `--threads 6` Metal), **`0` regressions on `8/8` CUDA primes**, stacking `e1_champ` CUDA/WDDM zero-copy (`SM86_28W` `28w/SM`, `WREG_BALLOT`, `SPARSE_V4/T4`, `ZC_OUT`, `FAST_INIT`) + `FAST_REM2` + incremental-`cvu` `P18+P19+CAND8` + lock-free `CPU_WARM_W` (`-10.2%` to `-12.4%` nodes; `RPROP1` dropped).

| Kernel Width (`p` band) / Metric | **`cafe-1..4` (`sm_120`, RTX 5060 Ti)** | **`office-1` (`sm_86`, RTX 3070 Ti)** | **Apple M5 Max (Metal, `6T`)** | **`sm_86 / sm_120`** | **3-PC / 5-PC Mult (`sm_120`-eq)** |
|---|---:|---:|---:|---:|---:|
| **`nw12`** (`p ∈ [601..768]`) | **`30.8–38.4 M/s`** *(`32w/SM`, `64r`)* | **`23.5–24.6 M/s`** *(`28w/SM`, `72r`, `+16.7%` occ)* | **`1.14×–1.50×` `gpu_s`** | `0.62×–0.80×` (`0.73×` gm) | **`~2.73×` / `~4.73×`** |
| **`nw14`** (`p ∈ [769..896]`) | **`23.0–25.5 M/s`** *(`28w/SM`, `72r`, `0 B` spills)* | **`18.8–20.9 M/s`** *(`28w/SM`, `72r`)* | **`1.10×–1.16×` `gpu_s`** | `0.81×–0.82×` (`0.82×` gm) | **`~2.82×` / `~4.82×`** |
| **`nw16`** (`p ∈ [897..1024]`) | **`29.3 M/s`** *(`28w/SM`, `72r`)* | **`23.1 M/s`** *(`28w/SM`, `72r`)* | **`1.11×` `gpu_s`** | `0.79×` | **`~2.79×` / `~4.79×`** |
| **Campaign E vs `ded5d4b` (C3)** | **`1.476×` sum / `1.485×` gm** *(`11.087s` med / `11.142s` live vs `16.366s`)* | **`1.390×`–`1.425×` sum / `1.463×`–`1.512×` gm** *(`15.408s` med / `15.699s` live vs `21.41–21.95s`)* | **`1.105×` wall / `1.254×` GPU** *(`28.637s` vs `31.642s`)* | — | **`32/32` parity PASS** |
| **Cumulative Steady-State vs `c8cc88d` (`B × C × E`)** | **`~2.91×`** *(`11.087s` vs `32.22s`)* | **`~2.61×` ad / `~2.89×` r9** *(`15.408s` vs `40.14s`/`44.48s`)* | **`~1.84×` wall / `~2.71×` GPU** | — | **`0` CUDA regressions** |

---

## 2. Measured Cluster Proof Runs (`k = 12..17`) & Live High-`k` Cherry Closures

All v2 proof bundles (`k = 12..17`) are audited with scalar `--ref-cpu` bit-exact 128-bit `l1_hash` parity (`0` bad survivors) in [`proof_bundles/`](../../proof_bundles/) and wired into [`LonelyRunner/StandardW17.lean`](../../LonelyRunner/StandardW17.lean).

| `k` (`n`) | Run / Bundle | Primes (`#`, range) | Shards (Sail + PC) | **1-Node Sum** | **Cluster Wall** | `l1_covers` | Status / Notes |
|---:|---|---|---:|---:|---:|---:|---|
| **12** (`11`) | `k12_g_v2` / `k12_w10` | `33/34p [47..239]` | `33` / `34` | `3.8s` / `13.7s` | **`7.7s`** (2-PC) | `4.35M` | [`proof_bundles/k12`](../../proof_bundles/k12) *(W17Sound Track `P`, drops `251`)* |
| **13** (`12`) | `k13_roi` / `k13_g_v2` | `42p` ROI / `36/37p [157..373]` | `42` / `54` | `21.9s` / `27.1s` | **`12.25s`** (3-PC ROI) | `18.51M` | [`proof_bundles/k13`](../../proof_bundles/k13) *(W17Sound, drops `389`)* |
| **14** (`13`) | `k14_roi` / `k14_g_v2` | `48p` ROI / `45/46p [131..389]` | `86` / `91` | `223.9s` / `217.8s` | **`82.7s`** (3-PC ROI) | `79.97M` | [`proof_bundles/k14`](../../proof_bundles/k14) *(W17Sound, drops `401`)* |
| **15** (`14`) | `k15_roi` / `k15_g_v2` | `56p` ROI / `51/52p [191..491]` | `129` / `203` | `13.7m` / `24.6m` | **`4.94m`** (3-PC ROI) | `425.6M` | [`proof_bundles/k15`](../../proof_bundles/k15) *(W17Sound, drops `509`)* |
| **16** (`15`) | `k16_g_v2` / `k16_roi_main` | `59/62p [191..547]` | `436` / `170` | `4.54h` / `1.16h` | **`2.31h`** (2-PC v2) | `5.56B` | [`proof_bundles/k16`](../../proof_bundles/k16) *(W17Sound, drops `557,569,571`)* |
| **17** (`16`) | `k17_g_v2` + `pp_289` | `68/71p [31, 211..641]` + `289` | `3,537 + 32` | `52.2h` (`78s` pp) | **`~17.4h`** (3-PC) | `20.11B` | [`proof_bundles/k17`](../../proof_bundles/k17) *(W17Sound, drops `643,659,661`, NO GAP)* |
| **17** (`16`) | `k17_cherry_67` | `p = 67` (`+4.205` nats) | `16/16` (`0 + 16`) | `25.8s` | **`28.1s`** | `7,215` | **CLOSED `TIGHT`** (`0` bad surv) |
| **17** (`16`) | `k17_cherry_59` | `p = 59` (`+4.078` nats) | `128/128` (`52 + 76`) | `53.5m` (`3,208s`) | **`11.3m`** | `1,985` | **CLOSED `TIGHT`** (`0` bad surv, Sail + PC) |
| **17** (`16`) | `k17_cherry_47` | `p = 47` (`+3.850` nats) | `256/256` (`119 + 137`) | `23.2m` (`1,392s`) | **`2.9m`** | `2,080,994` | **CLOSED `TIGHT`** (`0` bad surv, Sail + PC) |
| **18** (`17`) | `k18_cherry_71` | `p = 71` (`+4.263` nats) | `64/64` (`0 + 64`) | `77.7s` | **`1.8m`** | `12,801` | **CLOSED `TIGHT`** (`0` bad surv) |
| **18** (`17`) | `k18_cherry_53_v2` | `p = 53` (`+3.970` nats) | `128/128` (`72 + 56`) | `8.2m` (`491.6s`) | **`1.2m`** | `1,034,818` | **CLOSED `TIGHT`** (`0` bad surv, Sail + PC) |
| **18** (`17`) | `k18_cherry_67` | `p = 67` (`+4.205` nats) | `256/256` (`144 + 112`) | `4.17h` (`15,006s`) | — *(shared)* | `7,979` | **CLOSED `TIGHT`** (`0` bad surv, Sail + PC) |
| **19** (`18`) | `k19_cherry_73` | `p = 73` (`+4.290` nats) | `128/128` (`0 + 128`) | `8.36h` (`30,092s`) | **`3.23h`** | `20,755` | **CLOSED `TIGHT`** (`0` bad surv) |
| **19** (`18`) | `k19_cherry_71_v3` | `p = 71` (`+4.263` nats) | `512/512` (`0 + 512`) | `4.23h` (`15,243s`) | **`1.43h`** | `15,839` | **CLOSED `TIGHT`** (`0` bad surv) |
| **19** (`18`) | `k19_cherry_53_v3` | `p = 53` (`+3.970` nats) | `512/512` (`0 + 512`) | `12.06h` (`43,425s`) | **`5.16h`** | `15,975,314` | **CLOSED `TIGHT`** (`0` bad surv) |
| **20** (`19`) | `k20_cherry_p59` | `p = 59` (`+4.078` nats) | `120/120` (`29 + 91`) | `2.62h` (`9,424s`) | **`25.2m`** | `120` | **CLOSED `TIGHT`** (`0` bad surv, Sail + PC) |
| **20** (`19`) | `k20_cherry_p73` | `p = 73` (`+4.290` nats) | **`511/512`** (`338 + 174`) | `216.8h` (`780,529s`) | **`16.5h`** | `20,964` | **ACTIVE `99.8%`** (`1` final shard leased, `0` bad surv) |
| **21** (`20`) | `k21_cherry_p37` | `p = 37` (`+3.611` nats) | `256/256` (`0 + 256`) | `2.18h` (`7,858s`) | **`1.10h`** | `493,456` | **CLOSED `TIGHT`** (`0` bad surv) |

*Active/queued CPU cherries in `fleet.db`: `k19_cherry_67` (`0/512`, `17` leased), `k19_cherry_89` (`0/1024`), `k20_cherry_p71` (`0/512`), `k20_cherry_p79` (`0/512`), `k21_cherry_p31` (`28/256` done, `0` bad surv), `k21_cherry_p79` (`0/1024`).*

---

## 3. High-`k` Track `G` ETAs (`k = 17..21`, 100%-Sound `W17Sound` + Campaign E `7f7e327` + Live Closed Cherries)

Strictly **Track `G` ONLY (`k ≥ 13`)**, combining 100%-sound pure-kernel `StagedCellsW17Sound{17..21}`, Wave 11 unobstructed high-`PP` gates + live closed cherries, and deployed Campaign E Wave E2 (`7f7e327`, measured per-`k` 3-PC speedup `1.42× / 1.46× / 1.44× / 1.47× / 1.51×` over `ded5d4b`; **5-PC expanded fleet `2.43×–2.54×` faster than 3-PC `ded5d4b`**). Every prime set is verified by `lr-wbounds pick-primes` (`verify_log_bound_cert_sub: PASS`). Both **5-PC expanded fleet** (`cafe-1..4` + `office-1`) and **3-PC reference** (`cafe-1..2` + `office-1`) are shown at `@ 95%`.

| `k` (`n`) | `W17Sound` `log B` (`Δ` vs W15) | `+PP` / `+Cherry` (Closed) | Dominant `nw` (Safe / Hyb) | Prior `W15+4095d41` 3-PC (Safe / Hyb) | **Safe `p ≥ 211` (`#p, p_max`) — 5-PC / 3-PC (`@ 95%`)** | **Hybrid `p ≥ 127/131` (`#p, p_max`) — 5-PC / 3-PC (`@ 95%`)** | **5-PC Boost vs `W15+4095`** (Safe / Hyb) |
|---:|---:|---|---|---:|---|---|---:|
| **17** (`16`) | **`421.02`** (`-12.23`) | `+6.30` / `+18.93` (`29,31,47,59,67`) | `nw10` / `nw8` | `~11.0h` / `~3.4h` | **`~2.7h`** / `~4.5h` (`64p+5c, 607`) | **`~48m`** / `~1.4h` (`67p+5c, 523`, `p ≥ 131`) | **`4.13×`** / **`4.28×`** |
| **18** (`17`) | **`483.30`** (`-13.46`) | `+24.59` / `+19.24` (`29,31,53,67,71`) | `nw10`–`12` / `nw10` | `~4.7d` / `~1.9d` | **`~25.1h`** / `~42.8h` (`71p+5c, 661`) | **`~8.5h`** / `~14.5h` (`74p+5c, 593`, `p ≥ 131`) | **`4.50×`** / **`5.38×`** |
| **19** (`18`) | **`560.78`** (`-11.73`) | `+12.92` / `+19.57` (`31,37,53,71,73`) | `nw12` / `nw10`–`12` | `~50d` / `~18.5d` | **`~10.4d`** / `~18.4d` (`84p+5c, 739`) | **`~3.9d`** / `~6.8d` (`87p+5c, 661`, `p ≥ 127`) | **`4.79×`** / **`4.77×`** |
| **20** (`19`) | **`644.60`** (`-13.83`) | `+24.70` / `+7.69` (`37,59`) | `nw12`–`14` / `nw12` | `~2.4y` / `~10.5 mo` | **`~7.2 mo`** / `~1.02y` (`97p+2c, 859`) | **`~2.5 mo`** (`76.9d`) / `~4.3 mo` (`100p+2c, 757`, `p ≥ 127`) | **`3.98×`** / **`4.15×`** |
| **21** (`20`) | **`738.10`** (`-13.53`) | `+29.59` / `+7.32` (`37,41`) | `nw14` / `nw12`–`14` | `~19.1y` / `~7.0y` | **`~5.01y`** / `~8.43y` (`110p+2c, 941`) | **`~1.84y`** / `~3.10y` (`114p+2c, 859`, `p ≥ 127`) | **`3.81×`** / **`3.80×`** |

*Notes:*
- *Both ETA columns are 100% **Track `G`** (`StagedCellsW17Sound{17..21}`) floor-prime compute ETAs; **`Safe p ≥ 211`** is kept strictly as a consistent benchmarking reference, while **`Hybrid p ≥ 127/131`** is the production target.*
- ***Zero-cherry pure `W17Sound + PP` reference (5-PC / 3-PC, `7f7e327`):** `k=17` `~3.6h / ~6.2h` (Safe) & `~1.1h / ~1.8h` (Hyb); `k=18` `~31.8h / ~2.3d` (Safe) & `~11.6h / ~19.7h` (Hyb); `k=19` `~13.7d / ~24.2d` (Safe) & `~5.0d / ~8.9d` (Hyb); `k=20` `~7.9 mo / ~1.11y` (Safe) & `~84.3d / ~4.7 mo` (Hyb); `k=21` `~5.47y / ~9.18y` (Safe) & `~2.01y / ~3.37y` (Hyb).*
- ***With currently active/queued CPU cherries (5-PC / 3-PC):**
  - `k = 19` + running `p = 67`: **`~3.5d` / `~6.3d`** Hyb (`87p+6c, 661`); + queued `p = 89`: **`~3.2d` / `~5.7d`** Hyb (`86p+7c, 643`) & **`~9.5d` / `~16.8d`** Safe. Excluding `k = 19` floor exceptions `[139, 229, 233]` gives `87p+5c` (`p_max = 683`, **`~4.6d`** 5-PC / `~8.1d` 3-PC closed).
  - `k = 20` + `p = 73` (`511/512` done!): **`~2.3 mo` (`69.9d`) / `~3.9 mo`** Hyb (`100p+3c, 757`) & **`~6.7 mo` / `~11.3 mo`** Safe (`96p+3c, 839`); + queued `{71, 79}`: **`~2.1 mo` (`64.0d`) / `~3.6 mo`** Hyb (`98p+5c, 739`) & **`~6.1 mo` / `~10.4 mo`** Safe.
  - `k = 21` + partial `p = 31` (`28/256`): **`~1.69y` / `~2.83y`** Hyb (`113p+3c, 859`) & **`~4.58y` / `~7.69y`** Safe (`109p+3c, 941`).*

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
- `lr-solver` (`p ≥ 257`, `split_depth = 3`): `--shard-map "0:4,330:8,440:16,520:32,580:64,630:128,650:256"`
