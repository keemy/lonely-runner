# Cluster Benchmark & High-`k` Time Estimate Table (`k = 12..21`)

**Updated:** 2026-12-12 *(Campaign D `StagedCellsW17Quartic{12..21}` `07259c9` + Campaign C Wave C3 Deployed `ded5d4b` + `fb3e42c` Band-2 Coupled-`WShift` Cherries)*

**Cluster Hardware (3 GPU worker nodes @ `--util-pct 95` = 19T/node, `~2.76×–2.98×` single RTX 5060 Ti by `nw` band):**
- **`cafe-1`** (`<cafe-1-host>`, `<cafe-1-ip>`): Intel Core Ultra 7 265K (19T @ 95%) + **RTX 5060 Ti (16 GB, `sm_120`)** (`1.00×`).
- **`cafe-2`** (`<cafe-2-host>`, `<cafe-2-ip>`): Intel Core Ultra 7 265K (19T @ 95%) + **RTX 5060 Ti (16 GB, `sm_120`)** (`1.00×`).
- **`office-1`** (`<office-1-host>` / `PC`): Intel Core i7-12700K (19T @ 95%) + **RTX 3070 Ti (8 GB, `sm_86`)** (`0.76×–0.83×` of RTX 5060 Ti across `nw12`–`nw16`; `0.72×–0.83×` on `lr_hybrid`).
- **Coordinator / Auditor:** Apple M5 Max (`<coordinator-host>`, 18 cores, 40-core Metal GPU), running [`tools/fleet/server.py`](server.py) ([`fleet.db`](fleet.db)).

**Deployed Production Binaries (`HEAD = ded5d4b`, zero `-D` flags, untouched `build.rs`):**
- **`lr-solver-fast.exe` (`ded5d4b`, Campaign C Wave C3, `x86-64-v3`):**
  - `cafe-1` & `cafe-2` (`sm_120`): SHA-256 `c71ee267...` (`31,193,088 B`; live isolated 8-prime sanity **`16.01s`** = **`1.342×` sum / `1.360×` gm** vs `4095d41`)
  - `office-1` (`sm_86`): SHA-256 `c71d3104...` (`16,719,872 B`; isolated **`21.41s`** = **`1.320×` live / `1.351×` rec** vs `4095d41`)
  - Verified: `99/99` local + `72/72` CUDA unit tests PASS; live deployed **`8/8 PASS`** bit-exact 128-bit `l1_hash` `--parity` on `cafe-1`, `office-1`, and Metal.
- **`lr_tree_pure.exe` (`fb3e42c` coupled multi-divisor dyadic `WShift`):** SHA-256 `83ba31bf...` (`446,976 B`) across all 3 PCs (`0` survivors across all `48/48` `k = 17..21` Band-2 candidates; `11/11` unit tests PASS).
- **`lr_hybrid.exe --gpu` (`sm_120` / `sm_86`):** Two-kernel GPU `cov2` + streaming census-lift (`9/9` live `k = 18` parity PASS, `100.000%` GPU Kernel-2 closure).

---

## 1. Deployed `ded5d4b` (Campaign C Wave C3) Steady-State GPU Benchmarks (`k = 18..21`, `nw12`–`nw16`)

Full Campaign B & C closeout: [`ideas/RESULTS_solver_speedup_1_5x.md`](../../ideas/RESULTS_solver_speedup_1_5x.md) · [`ideas/RESULTS_c3_break_130.md`](../../ideas/RESULTS_c3_break_130.md) · [`ideas/RESULTS_c2_metal_host.md`](../../ideas/RESULTS_c2_metal_host.md).  
**Primary Metric (Honest):** TRUE pure steady-state wall-clock speedup vs `4095d41` (`--baseline s6`, exact `PROD_SOLVER_ENV`, zero `--env` overrides, `--threads 19 --gpu-pct 95` CUDA / `--threads 6` Metal), **`0` regressions on `8/8` primes** across all 3 GPUs.

| Kernel Width (`p` band) / Metric | **`cafe-1` / `cafe-2` (`sm_120`, RTX 5060 Ti)** | **`office-1` (`sm_86`, RTX 3070 Ti)** | **Apple M5 Max (Metal, `6T`)** | **`sm_86 / sm_120`** | **3-PC Mult (`sm_120`-eq)** |
|---|---:|---:|---:|---:|---:|
| **`nw12`** (`p ∈ [601..768]`) | **`25.3–29.6 M/s`** *(`32w/SM`, `nw12_rem8`, `64r`)* | **`19.6–21.1 M/s`** *(`24w/SM`, `rem9`, `80r`)* | **`1.16×–1.21×` vs `4095d41`** *(`1.26×–1.46×` `gpu_ms`)* | `0.76×–0.81×` | **`~2.79×`** |
| **`nw14`** (`p ∈ [769..896]`) | **`19.4–22.1 M/s`** *(`28w/SM`, `72r`, `0 B` spills)* | **`16.0–17.9 M/s`** *(`24w/SM`, `80r`)* | **`1.18×–1.21×` vs `4095d41`** *(`1.40×–1.63×` `gpu_ms`)* | `0.81×–0.83×` | **`~2.82×`** |
| **`nw16`** (`p ∈ [897..1024]`) | **`21.0 M/s`** *(`28w/SM`, `72r`, `0 B` spills)* | **`16.9 M/s`** *(`24w/SM`, `80r`)* | **`1.20×` vs `4095d41`** *(`1.41×` `gpu_ms` gm)* | `0.81×` | **`~2.81×`** |
| **Campaign C vs `4095d41` (`--baseline s6`)** | **`1.32×–1.35×` iso / `1.342×` live** *(`16.01s` live, `1.360×` gm; `15.97–16.37s` iso vs `21.48s`/`21.63s`)* | **`1.320×` live / `1.351×` rec** *(`21.41–21.43s` vs `28.27s`/`28.92s`; `1.305×–1.311×` gm)* | **`1.200×` wall / `1.410×` `gpu_ms`** *(`30.25–30.57s` vs `36.05–36.62s`, `F_A_top3_rtv`)* | — | **`8/8` parity PASS** |
| **Cumulative Steady-State vs `c8cc88d` (`B × C`)** | **`~2.02×–2.07×`** *(`16.01s` vs `32.22s`)* | **`~2.00×–2.05×`** *(`21.41s` vs `40.14s` ad)* | **`~1.66×` wall / `~2.16×` `gpu_ms`** *(`30.25s` vs `50.09s`)* | — | **`0` regressions** |

---

## 2. Measured Cluster Proof Runs (`k = 12..17`) & Closed High-`k` Cherries

All v2 proof bundles (`k = 12..17`) are audited with scalar `--ref-cpu` bit-exact 128-bit `l1_hash` parity (`0` bad survivors) in [`proof_bundles/`](../../proof_bundles/).

| `k` (`n`) | Run / Bundle | Primes (`#`, range) | Shards | **1-Node Sum** | **Cluster Wall** | `l1_covers` | Status / Notes |
|---:|---|---|---:|---:|---:|---:|---|
| **12** (`11`) | `k12_g_v2` / `k12_w10` | `33p [67..251]` / `34p` | `33` / `34` | `3.8s` / `13.7s` | **`7.7s`** (2-PC) | `4.35M` | [`proof_bundles/k12`](../../proof_bundles/k12) *(W17 reuse: `33p`, `3.1s` 1n)* |
| **13** (`12`) | `k13_roi` / `k13_g_v2` | `42p` ROI / `36p [179..401]` | `42` / `54` | `21.9s` / `27.1s` | **`12.25s`** (3-PC ROI) | `18.51M` | [`proof_bundles/k13`](../../proof_bundles/k13) *(W17 reuse: `36p`, drops `389`)* |
| **14** (`13`) | `k14_roi` / `k14_g_v2` | `48p` ROI / `46p [131..401]` | `86` / `91` | `223.9s` / `217.8s` | **`82.7s`** (3-PC ROI) | `79.97M` | [`proof_bundles/k14`](../../proof_bundles/k14) *(W17 reuse: `44p`, `-15.0%`)* |
| **15** (`14`) | `k15_roi` / `k15_g_v2` | `56p` ROI / `52p [191..509]` | `129` / `203` | `13.7m` / `24.6m` | **`4.94m`** (3-PC ROI) | `425.6M` | [`proof_bundles/k15`](../../proof_bundles/k15) *(W17 reuse: `50p`, `-15.1%`)* |
| **16** (`15`) | `k16_g_v2` / `k16_roi_main` | `62p [191..571]` / `40p` main | `436` / `170` | `4.54h` / `1.16h` | **`2.31h`** (2-PC v2) | `5.56B` / `586.8M` | [`proof_bundles/k16`](../../proof_bundles/k16) *(W17 reuse: `58p`, `-29.8%`)* |
| **17** (`16`) | `k17_g_v2` + `pp_289` | `71p [31, 211..661]` + `289` | `3,537 + 32` | `52.2h` (`78s` pp) | **`~17.4h`** (3-PC) | `20.11B` | [`proof_bundles/k17`](../../proof_bundles/k17) *(W17 reuse: `67p`, `-26.4%` w/ `289`)* |
| **17** (`16`) | `k17_cherry_p67` *(local)* | `p = 67` (`+4.205` nats) | `1/1` *(local `2T`)* | `105.05s` (`2T`) | **`~6.6s`** (3-PC eq.) | `7,215` | **CLOSED `TIGHT`** (`0` surv, `l1_hash = c3598be8…`) |
| **18** (`17`) | `k18_cherry_71` | `p = 71` (`+4.263` nats) | `64/64` | `77.7s` | **`~1.7m`** (3-PC) | `12,801` | **CLOSED `TIGHT`** (`0` bad surv) |
| **19** (`18`) | `k19_cherry_73` | `p = 73` (`+4.290` nats) | `128/128` | `8.36h` (`30,091.6s`) | **`~2.8h`** (3-PC) | `20,755` | **CLOSED `TIGHT`** (`0` bad surv) |
| **19** (`18`) | `k19_cherry_71_v3` | `p = 71` (`+4.263` nats) | `512/512` | `4.23h` (`15,242.7s`) | **`1.40h`** (3-PC) | `15,839` | **CLOSED `TIGHT`** (`0` bad surv, `fb3e42c`) |
| **21** (`20`) | `k21_cherry_p37` | `p = 37` (`+3.611` nats) | `256/256` | `2.18h` (`7,857.6s`) | **`~44m`** (3-PC) | `493,456` | **CLOSED `TIGHT`** (`0` bad surv) |

---

## 3. High-`k` Track `G` 3-PC `@ 95%` ETAs (`k = 17..21`, Combined `W17Quartic` + `ded5d4b` + Closed Cherries)

Strictly **Track `G` ONLY (`k ≥ 13`)**, combining pure-kernel Campaign D (`StagedCellsW17Quartic{17..21}` `07259c9`), Wave 11 unobstructed high-`PP` gates + closed cherries, and deployed Campaign B × C (`4095d41` → `ded5d4b`, per-`k` measured C3 speedup `1.26× / 1.28× / 1.36× / 1.29× / 1.35×` over `4095d41`). All prime lists are exact `lr-wbounds pick-primes` (`verify_log_bound_cert_sub: PASS`).

| `k` (`n`) | `W17Quartic` `log B` (`Δ` vs W15/16) | `+PP` / `+Cherry` (Closed) | Dominant `nw` (Safe / Hyb) | Prior `W15+4095d41` (Safe / Hyb) | **Total Boost vs W11** (`D+Ch × B × C`) | **Safe `p ≥ 211` 3-PC `@ 95%` ETA** (`#p, p_max`) | **Hybrid `p ≥ 127/131` 3-PC `@ 95%` ETA** (`#p, p_max`) |
|---:|---:|---|---|---:|---:|---:|---:|
| **17** (`16`) | **`416.45`** (`-16.79`) | `+6.30` / `+11.01` (`29,31,67`) | `nw10` / `nw8` | `~11.0h` / `~3.4h` | **`2.40×`** / **`2.61×`** | **`~7.2h`** (`65p, 643`) | **`~2.1h`** (`68p, 523`, `p ≥ 131`) |
| **18** (`17`) | **`475.44`** (`-21.32`) | `+24.59` / `+11.06` (`29,31,71`) | `nw10`–`12` / `nw10` | `~4.7d` / `~1.9d` | **`2.94×`** / **`3.48×`** | **`~2.6d`** (`71p, 661`) | **`~21.1h`** (`74p, 593`, `p ≥ 131`) |
| **19** (`18`) | **`549.46`** (`-23.05`) | `+12.92` / `+15.60` (`31,37,71,73`) | `nw12` / `nw10`–`12` | `~50d` / `~18.5d` | **`3.30×`** / **`3.17×`** | **`~24.2d`** (`83p, 739`) | **`~9.0d`** (`86p, 661`, `p ≥ 127`) |
| **20** (`19`) | **`623.36`** (`-35.07`) | `+24.70` / `+3.61` (`37`) | `nw12`–`14` / `nw12` | `~2.4y` / `~10.5 mo` | **`4.00×`** / **`4.16×`** | **`~1.17y`** (`94p, 839`) | **`~4.8 mo`** (`0.40y`, `98p, 739`, `p ≥ 127`) |
| **21** (`20`) | **`712.62`** (`-39.01`) | `+29.59` / `+7.32` (`37,41`) | `nw14` / `nw12`–`14` | `~19.1y` / `~7.0y` | **`3.70×`** / **`4.04×`** | **`~8.7y`** (`106p, 919`) | **`~3.3y`** (`110p, 839`, `p ≥ 127`) |

*Notes: Both ETA columns are 100% **Track `G`** (`StagedCellsW17Quartic{17..21}`) floor-prime compute ETAs; **`Safe p ≥ 211`** is kept strictly as a consistent benchmarking reference (free of `[127..199]` floor-prime exception variance), while **`Hybrid p ≥ 127/131`** is the practical production target. Pure analytic `W17Quartic + PP` (zero cherries) ETAs are `~8.2h / ~2.3h` (`k=17`), `~3.05d / ~1.08d` (`k=18`), `~28.3d / ~10.6d` (`k=19`), `~1.28y / ~5.0 mo` (`k=20`), `~9.4y / ~3.6y` (`k=21`). Adding currently queued `fb3e42c` Band-2 CPU GO cherries (`k=18 {53, 67}`, `k=19 {53, 67}`, `k=20 {59, 73, 79}`) trims `Hybrid` further to **`~19.0h`** (`k=18`), **`~7.6d`** (`k=19`, `p_max=643`), and **`~4.0 mo`** (`k=20`, with `Safe p ≥ 211` dropping below 1 year to **`~11.8 mo`**). Excluding `k=19` floor exceptions `[139, 229, 233]` gives `86p` (`p_max=683`, `~10.6d` closed / `~9.0d` with `{53, 67}`).*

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
