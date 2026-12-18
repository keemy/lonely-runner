# Cluster Benchmark & High-`k` Time Estimate Table (`k = 12..21`)

**Updated:** 2026-12-18 *(End-to-End `k ≤ 18` Proved `EighteenRunnersN2` + `proof_bundles/k18/` + Wave N2 `StagedCellsN2Delta{18..21}` **`466.50 / 532.90 (+D_512, p_max = 659, retires 661) / 611.50 / 705.25`** + `lr_hybrid` 13 Stacked Algo+CUDA Waves (`9559b6a`, saturated optimum deployed live on all 5 GPU PCs) + `lr-solver` `d449c94` `S1` (`1.448×` `sm_120` on `k = 20 nw12`) + `k = 19` Live on 5-PC Fleet)*

**Cluster Hardware — Expanded 5-PC GPU Fleet (`--util-pct 95` = 19T/node, `~4.73×–4.82×` single RTX 5060 Ti; 3-PC reference `cafe-1..2` + `office-1` = `~2.73×–2.82×`):**
- **`cafe-1`, `cafe-2`, `cafe-3`, `cafe-4`** (4 nodes): Intel Core Ultra 7 265K (19T @ 95%) + **RTX 5060 Ti (16 GB, `sm_120`)** (`1.00×` each; `4.00×` combined).
- **`office-1`** (1 node): Intel Core i7-12700K (19T @ 95%) + **RTX 3070 Ti (8 GB, `sm_86`)** (`0.73×–0.82×` of RTX 5060 Ti across `nw12`–`nw16` on `7f7e327`; `0.72×–0.83×` on `lr_hybrid`).
- **Sailbox CPU-Only Burst Fleet** ([`tools/fleet/sail_runner.py`](sail_runner.py), [`SAILBOX_FLEET.md`](SAILBOX_FLEET.md)): Ephemeral `--no-network` `N × 8`-vCPU Linux `x86_64` (`x86-64-v3`) Sailboxes for `lr_tree_pure` cherries (`14 × 8v ≈ 1.0×` 3-PC `57T` CPU, `~$0.017/used vCPU-hr`, zero persistent volumes).
- **Coordinator / Auditor:** Apple M5 Max (18 cores, 40-core Metal GPU), running [`tools/fleet/server.py`](server.py) ([`fleet.db`](fleet.db)).

**Deployed Production Binaries (`lr-solver-fast.exe` `d449c94` `S1`, `lr_hybrid.exe` `9559b6a` Wave 13, `lr_tree_pure.exe` `a8093aa`, zero `-D` flags, untouched `build.rs`):**
- **`lr-solver-fast.exe` (`d449c94` `S1` on top of `41e198c` Campaign F Wave F2 + `b038fb1` divisible-prime CEGAR SAT lifter, `x86-64-v3`):**
  - `d449c94` `S1` (`LR_C3_NW12_REM8` scoped to `n <= 18`): **`1.448×` real `sm_120` wall-clock speedup** on heavy `k = 20 p = 739` (`nw12`, `11.02s → 7.61s`, `15.4×` fewer GPU items, `2.60×` fewer GPU nodes, `0` regressions across `k = 18..21`, `100%` GPU parity).
  - `cafe-1..4` (`sm_120`): isolated 8-prime **`9.556s` wall_sum** (**`1.190×` wall_sum / `1.191×` wall_gm** vs `7f7e327` `11.374s`; **`3.37×` cumulative** vs `c8cc88d`; `0 B` spills, `32w/SM` `nw14`, `30w/SM` `nw16`).
  - `office-1` (`sm_86`): isolated 8-prime **`13.246s` wall_sum** (**`1.177×` wall_sum / `1.158×` wall_gm** vs `7f7e327` `15.591s`; **`3.07×` cumulative** vs `c8cc88d`; `0 B` spills all `nw12`–`16`).
  - `b038fb1` divisible-prime CEGAR SAT lifter (`c ∣ q_old`, `c ∈ {3, 5, 7}`, exact Hensel stabilizer): `>30×` compute cut closing `k = 18 p = 625` (`512/512` `EMPTY`, `8.22h` 1-GPU sum).
  - Local Metal (`Apple M5 Max`, `6T`): **`28.637s`** (`7f7e327`, `1.105×` wall / `1.254×` GPU vs `ded5d4b`; `~1.84×` wall / `~2.71×` GPU cumulative vs `c8cc88d`).
  - Verified: `100/100` local + `94/94` CUDA unit tests PASS, `0` warnings; bit-exact 128-bit `l1_hash` `--parity` across `sm_120`, `sm_86`, and Metal.
- **`lr_tree_pure.exe` (`fb3e42c` coupled-`WShift` + `a8093aa` `--e1-shard` level-2 sub-sharding with 128-bit `e1_hash` parity):** deployed across fleet PCs + Sailbox `x86-64-v3` cache (`0` bad survivors across all closed Band-1/2 cherries).
- **`lr_hybrid.exe --gpu` (`9559b6a`: 13 stacked algo + CUDA waves on top of Round 6 + `41e198c` F2, `sm_120` / `sm_86`, saturated optimum deployed live on all 5 GPU PCs):**
  - Waves 1–3 (`7dd7d98`): **`8.10×–13.57×` Phase 2**, streaming Phase 1 + spill cutting `k = 19 p = 199` RSS `54.2 GB → 142.7 MB`, bit-parallel transposed SAT + `sync_channel(2)` pipelining (`1.21×–1.97×` GPU E2E), tight `nw5`/`nw7` kernels (`1.395×` GPU Phase 1).
  - Waves 4–6 (`42437bc`, `74f2bd2`, `3740f0f`): specialized `nw3`/`nw6`, `cu_hybrid_rem1_warp`, Kernel 2 `56r / 0B` spills (`1.07×–1.28×` lift), `nw3` `64r/32w/SM`, `filt[NW]` elim, sparse `wgain` + `missed` update, incremental `best_c` → pushing crossover **`p* > 293`** on both `k = 19` and `k = 20`.
  - Waves 7–13 (`e221b24` → `9559b6a`): sibling `(B)` inclusion-penalty pruning (`sib=12`), two-sided Lagrangian dual ascent + max-normalized 8-bit `warm_w` (`rem >= 5` guard), fused `w_u16 + my_g` + direct `sm_hankel`, block-shared stats/hist + `rem2_pend_x` union + occupancy-optimal WPB (`32/30/27/24/21` activeW/SM) + `REDUX.SYNC.AND` in `rem1`/`rem2` → **`2.58×` GPU DFS over Wave 6** (`20 293`: `14.23s → 5.52s`, `332.5M → 59.4M` nodes `-82.1%`; `20 331`: `56.3M → 7.47M` nodes `-86.7%`; `115/115` local + `20/20` CUDA PASS; Wave 14 confirmed `sm_120` saturation).

---

## 1. Deployed `41e198c` (Campaign F Wave F2) & `7f7e327` Steady-State GPU Benchmarks (`k = 18..21`, `nw12`–`nw16`)

Full closeouts: [`ideas/RESULTS_f2_solver_20pct.md`](../../ideas/RESULTS_f2_solver_20pct.md) · [`ideas/RESULTS_e2_solver_20pct.md`](../../ideas/RESULTS_e2_solver_20pct.md) · [`ideas/RESULTS_solver_speedup_1_5x.md`](../../ideas/RESULTS_solver_speedup_1_5x.md).  
**Primary Metric (Honest):** TRUE pure steady-state wall-clock speedup (exact `PROD_SOLVER_ENV`, zero `--env` overrides, zero `-D` compile flags, `--threads 19 --gpu-pct 95` CUDA / `--threads 6` Metal), **`0` regressions on `8/8` CUDA primes**, stacking Campaign E (`7f7e327`) + Campaign F2 (`41e198c`: zero-spill `FastLogSgScratch`, `SP0_SIB32`, `32w/SM nw14` & `30w/SM nw16`, WDDM flush & pinned pool reuse, `PRMT` SASS trim).

| Kernel Width (`p` band) / Metric | **`cafe-1..4` (`sm_120`, RTX 5060 Ti)** | **`office-1` (`sm_86`, RTX 3070 Ti)** | **Apple M5 Max (Metal, `6T`)** | **`sm_86 / sm_120`** | **3-PC / 5-PC Mult (`sm_120`-eq)** |
|---|---:|---:|---:|---:|---:|
| **`nw12`** (`p ∈ [601..768]`) | **`30.8–38.4 M/s`** *(`32w/SM`, `64r`)* | **`23.5–24.6 M/s`** *(`28w/SM`, `72r`, `+16.7%` occ)* | **`1.14×–1.50×` `gpu_s`** | `0.62×–0.80×` (`0.73×` gm) | **`~2.73×` / `~4.73×`** |
| **`nw14`** (`p ∈ [769..896]`) | **`32w/SM`, `64r`, `0 B` spills** *(F2 unlock)* | **`28w/SM`, `72r`, `0 B` spills** | **`1.10×–1.16×` `gpu_s`** | `0.81×–0.82×` (`0.82×` gm) | **`~2.82×` / `~4.82×`** |
| **`nw16`** (`p ∈ [897..1024]`) | **`30w/SM`, `64r`, `0 B` spills** *(F2 unlock)* | **`28w/SM`, `72r`, `0 B` spills** | **`1.11×` `gpu_s`** | `0.79×` | **`~2.79×` / `~4.79×`** |
| **Campaign E (`7f7e327`) vs `ded5d4b`** | **`1.476×` sum / `1.485×` gm** *(`11.087s` med)* | **`1.390×`–`1.425×` sum** *(`15.408s` med)* | **`1.105×` wall / `1.254×` GPU** *(`28.637s`)* | — | **`32/32` parity PASS** |
| **Campaign F2 (`41e198c`) vs `7f7e327`** | **`1.190×` sum / `1.191×` gm** *(`9.556s` vs `11.374s`)* | **`1.177×` sum / `1.158×` gm** *(`13.246s` vs `15.591s`)* | `L1-staged WC pack` | **`1.188×` 5-PC / `1.186×` 3-PC** | **`8/8` primes won** |
| **`lr_hybrid --gpu` F2 (`nw8` `p=257`)** | **`20.55 M/s`** *(`1.163×` vs `7f7e327`)* | **`19.27 M/s`** *(`1.460×` vs `7f7e327`)* | — | `0.94×` | **`REDUX` warp ops** |
| **Cumulative Steady-State vs `c8cc88d`** | **`3.37×`** *(`9.556s` vs `32.22s`)* | **`3.07×`** *(`13.246s` vs `40.14s`)* | **`~1.84×` wall / `~2.71×` GPU** | — | **`0` CUDA regressions** |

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
| **18** (`17`) | `k18_fs_hyb` | `6p [179..251]` | `272/272` | `8.17h` | — *(5-PC)* | `12.27B` | **CLOSED `TIGHT`** (`0` bad surv, `lr_hybrid --gpu`) |
| **18** (`17`) | `k18_fs_main` | `49p [257..563]` | `584/584` | `40.49h` | — *(5-PC)* | `40.74B` | **CLOSED `EMPTY`** (`0` bad surv, `lr-solver`) |
| **18** (`17`) | `k18_fs_pp` | `{289, 512, 529, 625}` (`+17.40` nats) | `1,216/1,216` | `16.29h` | — *(5-PC)* | `12.96B` | **CLOSED `EMPTY`** (`0` bad surv; `625` via `b038fb1` in `8.22h`) |
| **18** (`17`) | `k18_fs_finish` + `k18_fs_close` | `14p [569..683]` + `{619, 701}` | `704 + 128` | `12.96h` (`close`) | — *(5-PC)* | `53.01B` *(total)* | **PROVED & BUNDLED** ([`proof_bundles/k18`](../../proof_bundles/k18), `EighteenRunnersN2.lean`, `2,650` sh, `0` surv, `14/14 SHA256SUMS OK`) |
| **19** (`18`) | `k19_fs_hyb` + `k19_fs_tail` | `90p` (`p_max = 661`, retires `{613, 683}`, `log = 535.95 > 532.90`) | `1,568` *(live)* | — *(active)* | — *(5-PC)* | — | **ACTIVE on 5-PC fleet** (`PlannedCerts` PASS, `{613, 683}` held in reserve, `0` bad surv) |
| **19** (`18`) | `k19_cherry_73` | `p = 73` (`+4.290` nats) | `128/128` (`0 + 128`) | `8.36h` (`30,092s`) | **`3.23h`** | `20,755` | **CLOSED `TIGHT`** (`0` bad surv) |
| **19** (`18`) | `k19_cherry_71_v3` | `p = 71` (`+4.263` nats) | `512/512` (`0 + 512`) | `4.23h` (`15,243s`) | **`1.43h`** | `15,839` | **CLOSED `TIGHT`** (`0` bad surv) |
| **19** (`18`) | `k19_cherry_53_v3` | `p = 53` (`+3.970` nats) | `512/512` (`0 + 512`) | `12.06h` (`43,425s`) | **`5.16h`** | `15,975,314` | **CLOSED `TIGHT`** (`0` bad surv) |
| **20** (`19`) | `k20_cherry_p31_e8` | `p = 31` (`+3.434` nats) | **`2,048/2,048`** | — *(Sailbox)* | **`4h 18m`** | — | **CLOSED `TIGHT`** (`0` bad surv, `tight=2`, eliminates `733`; `6` cherries = `+23.15` nats) |
| **20** (`19`) | `k20_cherry_p59` | `p = 59` (`+4.078` nats) | `120/120` (`29 + 91`) | `2.62h` (`9,424s`) | **`25.2m`** | `120` | **CLOSED `TIGHT`** (`0` bad surv, Sail + PC) |
| **20** (`19`) | `k20_cherry_p73` | `p = 73` (`+4.290` nats) | **`512/512`** | `217.63h` | **`~16.6h`** | `21,005` | **CLOSED `TIGHT`** (`0` bad surv, Sail + PC) |
| **20** (`19`) | `k20_cherry_p79` | `p = 79` (`+4.369` nats) | **`512/512`** | `2.56h` | — *(shared)* | `57,149` | **CLOSED `TIGHT`** (`0` bad surv, `tight=3`) |
| **21** (`20`) | `k21_cherry_p31` | `p = 31` (`+3.434` nats) | **`256/256`** | `73.74h` | — *(shared)* | `886,780` | **CLOSED `TIGHT`** (`0` bad surv, `tight=1`) |
| **21** (`20`) | `k21_cherry_p37` | `p = 37` (`+3.611` nats) | `256/256` (`0 + 256`) | `2.18h` (`7,858s`) | **`1.10h`** | `493,456` | **CLOSED `TIGHT`** (`0` bad surv) |

*Eliminated CPU cherry candidates (auto-paused on single-item `wi = 1` >60m Sailbox timeouts): `k19_cherry_67`, `k19_cherry_89`, `k20_cherry_p71`, `k21_cherry_p79`.*

---

## 3. High-`k` Track `G` ETAs (`k = 17..21`, Wave N2 `StagedCellsN2Delta` + Campaign F2 `41e198c` + Live Closed Cherries)

Strictly **Track `G` ONLY (`k ≥ 13`)**, combining pure-kernel `StagedCellsW17Sound17` (`k = 17`) and **Wave N2 `StagedCellsN2Delta{18..21}`** (**`466.50 / 532.90 / 611.50 / 705.25`**), live closed cherries (`k = 20` `6` cherries = `+23.15` nats), and deployed **`d449c94` `lr-solver` (`S1` `1.448×` `k = 20 nw12`)** + **`9559b6a` `lr_hybrid` (13 stacked algo+CUDA waves)**. Every prime set is verified by `PlannedCerts.lean` / `lr-wbounds pick-primes`. Both **5-PC expanded fleet** (`cafe-1..4` + `office-1`) and **3-PC reference** (`cafe-1..2` + `office-1`) are shown at `@ 95%`.

| `k` (`n`) | Active `log B` (`Δ` vs W15 / W17) | `+PP` / `+Cherry` (Closed) | Dominant `nw` (Safe / Hyb) | Prior `W15+4095d41` 3-PC (Safe / Hyb) | **Safe `p ≥ 211` (`#p, p_max`) — 5-PC / 3-PC (`@ 95%`)** | **Hybrid `p ≥ 127/131` (`#p, p_max`) — 5-PC / 3-PC (`@ 95%`)** | **5-PC Boost vs `W15+4095`** (Safe / Hyb) |
|---:|---:|---|---|---:|---|---|---:|
| **17** (`16`) | **`421.02`** (`-12.23` / `W17`) | `+6.30` / `+18.93` (`29,31,47,59,67`) | `nw10` / `nw8` | `~11.0h` / `~3.4h` | **`~2.3h`** / `~3.8h` (`64p+5c, 607`) | **`~40m`** / `~1.2h` (`67p+5c, 523`, `p ≥ 131`) | **`4.84×`** / **`5.05×`** |
| **18** (`17`) | **`466.50`** (`-30.26` / `-16.80`) | `+17.40` (`289,512,529,625`) / `+19.24` (`29,31,53,67,71`) | `nw10`–`12` / `nw10` | `~4.7d` / `~1.9d` | **`~19.4h`** / `~33.1h` (`69p+5c, 647`) | **`~6.3h`** / `~10.8h` (`72p+5c, 593`, `p ≥ 131`) | **`5.83×`** / **`7.20×`** |
| **19** (`18`) | **`532.90`** (`-39.61` / `-27.88`) | — / `+19.57` (`31,37,53,71,73`) | `nw12` / `nw10`–`12` | `~50d` / `~18.5d` | **`~6.1d`** (ref @ `542`) | **`-9.10` nats vs `542` (`90p`, `p_max = 661`, retires `{613, 683}`) + Wave 13 `lr_hybrid`** | **`>8.2×`** |
| **20** (`19`) | **`611.50`** (`-46.93` / `-33.10`) | `+3.14` (`529`) / **`+23.15`** (`29,31,37,59,73,79`) | `nw12`–`14` / `nw12` | `~2.4y` / `~10.5 mo` | **`~4.3 mo`** (ref @ `628`) | **`-16.50` nats vs `628` (`103p`, `p_max = 709`, retires `719` via `529`, `Q₀ = 457`) + `S1` `1.448×` `nw12` + Wave 13 `lr_hybrid`** | **`>11×`** |
| **21** (`20`) | **`705.25`** (`-46.38` / `-32.85`) | opt. / `+10.76` (`31,37,41`) | `nw14` / `nw12`–`14` | `~19.1y` / `~7.0y` | **`~3.51y`** (ref @ `725`) | **`-19.75` nats vs `725` (`115p + 667`, `p_max = 827`, retires `829` via `667`, `Q₀ = 457`)** | **`>9×`** |

*Notes:*
- *Both ETA columns are 100% **Track `G`** (`StagedCellsW17Sound17` + `StagedCellsN2Delta{18..21}`) floor-prime compute ETAs; **`Safe p ≥ 211`** is kept strictly as a consistent benchmarking reference, while **`Hybrid p ≥ 127/131`** is the production target.*
- ***Zero-cherry pure `Wave N2 + PP` reference (5-PC / 3-PC, `41e198c` F2):** `k=18` `~24.8h / ~42.3h` (Safe `72p, 701`) & `~8.8h / ~15.1h` (Hyb `75p, 593`); `k=19` `~8.0d / ~14.2d` (Safe `83p, 739`) & `~3.0d / ~5.2d` (Hyb `86p, 661`); `k=20` `~5.2 mo / ~8.9 mo` (Safe `95p, 859`) & `~1.8 mo (53.9d) / ~3.0 mo` (Hyb `99p, 739`); `k=21` `~3.85y / ~6.49y` (Safe `109p, 941`) & `~1.42y / ~2.39y` (Hyb `113p, 859`).*
- ***Hybrid floor-exception adjustments (5-PC / 3-PC, `41e198c` F2):**
  - `k = 18` excluding hybrid `max_e = 6` exceptions `{139, 193}`: **`~7.2h` / `~12.2h`** (`72p+5c, p_max = 593`, `~34` 1-GPU-h).
  - `k = 19` excluding hybrid floor exceptions `{139, 229, 233}`: **`~2.7d` / `~4.8d`** (`83p+5c, p_max = 643`, `~315` 1-GPU-h).*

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
