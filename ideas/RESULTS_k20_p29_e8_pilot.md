# Workstream 3 Results: `k = 20, p = 29` Depth-8 Pilot, `k = 18..20` Reopening Probes & `k = 19..21` Tail-Prime GPU Cost Optimization

**Date:** 2026-12-17  
**Scope:** Workstream 3 of [`ideas/K20_VALIDATED_ROADMAP.md`](K20_VALIDATED_ROADMAP.md) (§2 and §3) plus `k = 18..21` back-port extension.  
**Hardware:** Local coordinator (Apple M5 Max, 18-core CPU, 40-core Metal GPU); fleet CPU calibration from read-only `tools/fleet/fleet.db` (`cafe-1..4`, `office-1`, ephemeral `8v` Sailboxes).

---

## Executive Summary

1. **`k = 20, p = 29` at `--max-e 8` PASSES (GO for full closure):**
   - **64/64 randomized nonadjacent shards (`seed = 20261217`) closed `EMPTY`** with **`0` non-tight survivors** and **`0` timeouts** (`1,067` of `548,488` `2q` roots = `0.1945%`). Combined with the 16 prior strided shards in [`ideas/k20_validation/tree.jsonl`](k20_validation/tree.jsonl), **80/80 shards are `EMPTY`** (`0` survivors).
   - **Both tight-root shards explicitly located and closed `TIGHT`:**
     - `std = [1..19]` (`idx = 477,290`, **shard `18538/32768`**): **`TIGHT`** in `1,017.84 ms` (`closed_tight = 1` at `2^4 · 29 = 464`, `survivors = 0`).
     - `u19Base = [1..17, 19, 36]` (`idx = 477,294`, **shard `18542/32768`**): **`TIGHT`** in `722.17 ms` (`closed_tight = 1` at `2^7 · 29 = 3,712 ≥ 2,081`, `survivors = 0`).
   - **Projected full closure (`32,768` shards):** **`25.79 ± 6.73` 4T M5 Max wall-hours** (`29.28 ± 6.47` h on the combined 80-shard mean) → **`~1.2–1.6` wall-hours** on the 5-PC CPU fleet (`95T`) or **`~0.85–1.15` wall-hours** on a **16 × 8vCPU Sailbox burst** (**`~$2.0–$2.6` total**). Saving `+ln(29) = +3.3673` nats (~4–5 5-PC GPU-days on `k = 20`) delivers an **`~80×–120×` wall-clock ROI**.
2. **`k = 18..20` `--max-e 8` survivor-reopening back-port (`k=18 p=37`, `k=18 p=41`, `k=20 p=41`): NO-GO:**
   - All three are **Band-2** (`1.08M`, `4.17M`, `6.49M` `2q` roots vs `548,488` for Band-1 `k = 20, p = 29`). Fine `2q` shards (`10–28` work items) timed out at `15 s` at both `e = 7` and `e = 8` on 5/6 shard pairs, implying `>273`, `>750`, and `>1,092` 4T-hours (`>40×` heavier than `k = 20, p = 29`).
3. **Metal GPU Tail-Prime Swap Confirmation (`k = 19, 20, 21`):**
   - **`k = 20` (`701..797`, 40 seeds interleaved, `280/280` `EMPTY`):** Measured a sharp **`nw12 → nw14` kernel-width cliff at `p = 768`** (`751` `nw12`: `6.52 M/s` GPU / `9.97 M/s` wall vs `797` `nw14`: `4.76 M/s` GPU / `7.18 M/s` wall — **`-27.0%` GPU / `-28.0%` wall**, matching CUDA `sm_120` `-28%` and `sm_86` `-23%`). This **flips the raw Knuth tie-break (`751` vs `797`) decisively in favor of `{751, 757}`** (`751 / 797 = 0.735×` throughput-adjusted wall cost): dropping `{701, 727, 733}` and adding **`{751, 757}`** cuts dropped-prime work by **`+36.2%` wall / `+43.7%` GPU** (`~8%–10%` of the `521..739` tail, confirming Knuth's `~10%` prediction), vs only `+23.2%` wall / `+32.0%` GPU for `{757, 797}`.
   - **`k = 19` (`601..683`, all `nw12`):** Drop `{613, 631}` → Add **`{643, 661}`** (`-11.1%` tail window, `-34.5%` GPU-adj on dropped primes, Hybrid+PP); or Drop `{631, 647, 653}` → Add **`{659, 661, 683}`** (`-13.2%` tail window, Hybrid zero-PP).
   - **`k = 21` (`797..887`, all `nw14`):** Drop `{809}` → Add **`{839}`** (`-13.2%` tail window, `-31.4%` Knuth / `-16.3%` GPU-adj, Hybrid+PP); or Drop `{821, 823}` → Add **`{859, 881}`** (`-8.4%` tail window, `-23.0%` Knuth / `-25.9%` wall-adj, Hybrid zero-PP).

---

## 1. `k = 20, p = 29` `--max-e 8` 64-Shard Randomized Pilot & Tight-Root Verification

### 1.1 Exact Tight-Root Shard Location & Closure

Using the exact `band1_dyadic_horn` enumeration and `canon_vec_fast` order of `tools/solver/src/bin/lr_tree_pure.rs` (`548,488` primitive `2q` orbits, `549,100` nonempty Horn words; verified bit-exact `l1_hash = aa8e4f195c9e3ed30cf3bf8ac9d2c3c7` on shard `0/32768`), the canonical mod-`58` (`2q`) images of both tight families were located and run with:
```sh
tools/solver/target/release/lr_tree_pure 19 29 --q0 464 --max-e 8 --threads 4 --timeout-ms 120000 --shard <idx>/32768 --trace
```

| Family | Canonical mod `2q = 58` | Orbit Index (`0..548487`) | Shard (`idx / 32768`) | `l1_hash` | Verdict | `wall_ms` (4T) | Nodes | `closed_tight` (Modulus) | `survivors` |
|---|---|---:|---:|---|---|---:|---:|---|---:|
| **`std`** `[1..19]` | `[1..19]` | `477,290` | **`18538/32768`** | `b2418602360ea3e349d9c3ff902a4477` | **`TIGHT`** | `1,017.84` | `1,462,300` | `1` at `2^4 · 29 = 464` | **`0`** |
| **`u19Base`** `[1..17, 19, 36]` | `[1..17, 19, 22]` | `477,294` | **`18542/32768`** | `66f9e9ca293da6ea053a8c5f0bdbf86a` | **`TIGHT`** | `722.17` | `907,274` | `1` at `2^7 · 29 = 3,712` | **`0`** |

Both tight families close cleanly with `0` non-tight survivors. Note that `u19Base` closes at `3,712 ≥ 2,081` (covered by `CompositeTightK20.lean`), while `std` closes at `464` (covered by the concrete `Q = 464` D4/D5 certificate path noted in `K20_VALIDATED_ROADMAP.md` §1).

### 1.2 64-Shard Randomized Pilot (`seed = 20261217`)

Sixty-four nonadjacent shard indices (`|a - b| ≥ 2`) in `0..32768` avoiding the 16 already-tested indices `{0, 2048, ..., 30720}` were drawn with Python `random.Random(20261217)` and run sequentially at `--threads 4 --q0 464 --max-e 8 --timeout-ms 120000` (total elapsed `182.1 s`).

| Sample | Shards | Verdicts | `survivors` | `closed_tight` | `work_items` (% of `548,488`) | Min `wall_ms` | Median `wall_ms` | Mean ± SE `wall_ms` | p95 `wall_ms` | Max `wall_ms` |
|---|---:|---|---:|---:|---|---:|---:|---:|---:|---:|
| **64-shard pilot (`seed=20261217`)** | 64 | **64 `EMPTY`** | **0** | 0 | `1,067` (`0.1945%`) | `464.92` | `897.24` | **`2,833.58 ± 739.19`** | `13,309.29` | `28,256.90` |
| Prior strided (`tree.jsonl`) | 16 | 16 `EMPTY` | 0 | 0 | `268` (`0.0489%`) | `633.13` | `1,383.30` | `4,751.23 ± 1,861.40` | `23,439.90` | `24,862.36` |
| **Combined unbiased + strided** | **80** | **80 `EMPTY`** | **0** | 0 | `1,335` (`0.2434%`) | `464.92` | `942.89` | **`3,217.11 ± 711.06`** | `22,983.49` | `28,256.90` |

- **Heaviest pilot shards:** `23852` (`28.26 s`, `12.49M` nodes, `8,266` `wshift`), `24678` (`26.10 s`, `11.36M` nodes, `8,266` `wshift`), `15478` (`23.32 s`, `11.74M` nodes, `8,266` `wshift`), `16916` (`13.45 s`, `11.07M` nodes, `5,949` `wshift`).
- **Startup overhead note:** Lowest-node shards (`409k–530k` nodes, `0` `wshift`) finish in `465–600 ms`, showing `~150–250 ms` of per-invocation `band1_dyadic_horn` setup. Using `N = 1,024` or `2,048` shards in production (instead of `32,768`) saves `~1.5–2.0` 4T-hours of redundant startup while keeping per-shard wall time in the `~1–2 min` sweet spot.

### 1.3 Full-Prime Projections (`32,768` Shards) & ROI

Calibration from `fleet.db` (`k20_cherry_p73` steady-state `lr_tree_pure`): `cafe-1..4` (19T) average `~98 Mnodes/s` each (`office-1` 19T `~77 Mnodes/s`, 5-PC CPU total `~470 Mnodes/s`), and `1 × 8v` Sailbox runs at `~42.8 Mnodes/s` (`~0.43×` of a `cafe` node; `16 × 8v` Sailboxes = `~1.45×` of the 5-PC CPU fleet). Scaling from 4T Apple M5 Max P-cores (`~18–21×` to 5-PC 95T CPU; `~26–30×` to 16 × 8v Sailbox):

| Execution Target | Projected Wall-Clock (64-shard mean) | Projected Wall-Clock (80-shard combined) | Core / vCPU-Hours | Est. Cloud Cost |
|---|---:|---:|---:|---:|
| **4T Apple M5 Max** (single local process) | **`25.79 ± 6.73 h`** | `29.28 ± 6.47 h` | `103.2–117.1` core-h | `$0` (local) |
| **5-PC CPU Fleet** (`cafe-1..4` + `office-1`, 95T) | **`~1.2–1.5 h`** | `~1.4–1.7 h` | `~120–160` thread-h | `$0` (owned) |
| **16 × 8vCPU Sailbox Burst** (`128 vCPU`) | **`~0.85–1.05 h`** | `~1.0–1.2 h` | `~110–155` vCPU-h | **`~$1.9–$2.6`** (`$0.017/vCPU-hr`) |

- **ROI vs `k = 20` GPU tail:** Closing `p = 29` adds **`+ln(29) = +3.3673` nats**, saving **~4–5 5-PC GPU-days** (~20–25 single-GPU-days) on `k = 20`. Against `~1.0 h` on a 16-Sailbox burst (`~$2.2`) or `~1.5 h` on the 5-PC CPU fleet, this is an **`~80×–120×` wall-clock ROI** — a clear **GO**.

---

## 2. Back-Port `--max-e 8` Survivor-Reopening Probes (`k = 18..20`)

To check whether the other `--max-e 7` survivor obstructions in [`ideas/CHERRY_AND_PP_MATRIX_k12_k21.md`](CHERRY_AND_PP_MATRIX_k12_k21.md) also collapse at `--max-e 8`, we probed fine `2q` shards (`10–28` work items each, `4T`, `--timeout-ms 15000`) at both `--max-e 7` and `--max-e 8`:

| Case | Band (`2q` Roots) | Shard | `wi` | `e = 7` Verdict / Wall / Nodes | `e = 8` Verdict / Wall / Nodes | Implied 4T Wall Lower Bound | Decision |
|---|---|---|---:|---|---|---:|---|
| **`k = 18, p = 37`** | Band-2 (`1,079,366`) | `0/65536` | 16 | `TIMEOUT` `15.07s` / `245.5M` (`surv=0`) | `TIMEOUT` `15.09s` / `239.5M` (`surv=0`) | **`>273` 4T-h** | **NO-GO** |
| **`k = 18, p = 37`** | Band-2 (`1,079,366`) | `32768/65536` | 13 | `TIMEOUT` `15.08s` / `136.7M` (`surv=0`) | `TIMEOUT` `15.09s` / `136.5M` (`surv=0`) | *(5-PC `k=18` GPU is `~6.3h`)* | **NO-GO** |
| **`k = 18, p = 41`** | Band-2 (`4,168,378`) | `0/262144` | 22 | `TIMEOUT` `15.07s` / `61.7M` (`surv=0`) | `TIMEOUT` `15.08s` / `61.9M` (`surv=0`) | **`>750` 4T-h** | **NO-GO** |
| **`k = 18, p = 41`** | Band-2 (`4,168,378`) | `131072/262144` | 10 | `EMPTY` `5.51s` / `13.5M` (`surv=0`) | `EMPTY` `5.48s` / `13.5M` (`surv=0`) | *(ROI `<< 1×`)* | **NO-GO** |
| **`k = 20, p = 41`** | Band-2 (`6,490,258`) | `0/262144` | 28 | `TIMEOUT` `15.13s` / `171.5M` (`surv=0`) | `TIMEOUT` `15.15s` / `171.2M` (`surv=0`) | **`>1,092` 4T-h** | **NO-GO** |
| **`k = 20, p = 41`** | Band-2 (`6,490,258`) | `131072/262144` | 16 | `TIMEOUT` `15.13s` / `297.6M` (`surv=0`) | `TIMEOUT` `15.15s` / `296.7M` (`surv=0`) | **`>40×` heavier than `k=20 p=29`** | **NO-GO** |

**Takeaway:** `k = 20, p = 29` is uniquely viable because it is **Band-1** (`548k` Horn-pruned `2q` roots, `2.83 s` mean per `1/32768`). All three Band-2 candidates (`k=18 p=37, 41`; `k=20 p=41`) are `10×–100×` too deep even before hitting `e = 7` leaves.

---

## 3. Local M5 Max Metal GPU Timing Check: `k = 20` Competing Tail Primes (`701..797`)

We ran an interleaved **40-seed** (`LR_SAMPLE=seed:6`, `LR_SPLIT_DEPTH=2`, chain `[2,2,5]`, `--threads 6`, exact `PROD_SOLVER_ENV` with `LR_GPU_DEBUG=1`) Metal GPU benchmark across all 7 competing primes (`280/280` `EMPTY`, `0` timeouts, `140.0 s` total).

### 3.1 Per-Prime Measured Metal Throughput vs 2-Seed Knuth Nodes

| Prime `p` | Kernel `nw` | Active GPU Subtrees (`/40`) | Total GPU Nodes | Total `gpu_ms` | **Metal GPU `M/s`** | **Metal Wall `M/s`** | 2-Seed Knuth Nodes (`tail.csv`) | Throughput-Adj Cost (`Knuth / M_wall`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`701`** | `nw12` | 8 | `22,893,015` | `3,492.1` | `6.56` | `10.71` | `1.5884 × 10¹⁶` | `1.483 × 10¹⁵` |
| **`727`** | `nw12` | 14 | `50,301,846` | `7,103.1` | `7.08` | `11.57` | `1.9053 × 10¹⁶` | `1.647 × 10¹⁵` |
| **`733`** | `nw12` | 17 | `167,033,702` | `27,165.3` | `6.15` | `9.54` | `1.4525 × 10¹⁶` | `1.522 × 10¹⁵` |
| **`739`** | `nw12` | 12 | `39,637,690` | `5,939.7` | `6.67` | `10.30` | `1.1498 × 10¹⁶` | `1.117 × 10¹⁵` |
| **`751`** | `nw12` | 15 | `134,068,655` | `20,556.7` | **`6.52`** | **`9.97`** | `1.6581 × 10¹⁶` | **`1.663 × 10¹⁵`** |
| **`757`** | `nw12` | 8 | `19,252,272` | `2,683.0` | `7.18` | `9.16` | `1.1973 × 10¹⁶` | `1.307 × 10¹⁵` |
| **`797`** | **`nw14`** | 10 | `21,135,121` | `4,439.6` | **`4.76`** | **`7.18`** | `1.6262 × 10¹⁶` | **`2.265 × 10¹⁵`** |

### 3.2 Key Finding: The `p = 768` (`nw12 → nw14`) Cliff Flips `751` vs `797`

| Swap Comparison (Drop `{701, 727, 733}`) | Raw 2-Seed Knuth | **Metal GPU-Rate Adj (`Knuth / M_gpu`)** | **Metal Wall-Rate Adj (`Knuth / M_wall`)** | Est. Saving on `521..739` Tail |
|---|---:|---:|---:|---:|
| **Add `{751, 757}`** (`log = 628.0105`, stays `nw12`) | `-42.3%` of dropped 3 | **`-43.7%`** of dropped 3 | **`-36.2%`** of dropped 3 | **`~8.4%–10.2%`** *(confirms `~10%`)* |
| **Add `{757, 797}`** (`log = 628.0700`, `797` is `nw14`) | `-42.9%` of dropped 3 | `-32.0%` of dropped 3 | `-23.2%` of dropped 3 | `~5.4%–7.5%` |
| **`751 / 797` cost ratio** | `1.020×` (`797` +2%) | **`0.744×` (`751` wins by 25.6%)** | **`0.735×` (`751` wins by 26.5%)** | **Select `{751, 757}`** |

- **Why Knuth alone missed this:** Raw Knuth nodes gave `797` a negligible `2.0%` edge over `751` (`1.626e16` vs `1.658e16`), but `p = 797 > 768` crosses into the wider `nw14` GPU kernel, cutting Metal throughput by **`27.0%` GPU / `28.0%` wall** (`6.52 → 4.76 M/s` GPU). The exact same `nw12 → nw14` cliff exists on CUDA (`sm_120`: `34.7–45.2` → `25.0–27.0 M/s`, `-28%`; `sm_86`: `25.0–28.2` → `19.5–21.6 M/s`, `-23%` in `ideas/RESULTS_f2_solver_20pct.md`).
- **Recommendation for `k = 20`:** Choose **`Drop {701, 727, 733} + Add {751, 757}`** (keeping every prime in `nw12`) over `{757, 797}`.

---

## 4. Extended Tail-Prime Swap Analysis: `k = 19` (`601..683`) & `k = 21` (`797..887`)

We ran full **2-seed 60,000-probe Knuth scans** (`seeds 79, 373`, `LR_ORDERLY=4 LR_SPLIT_DEPTH=3`) across all 15 primes of `k = 19` (`601..683`, all `nw12`) and all 16 primes of `k = 21` (`797..887`, all `nw14`), followed by exact subset-knapsack optimization and a **20-seed interleaved local M5 Max Metal GPU timing check** (`LR_SAMPLE`, `depth = 5` for `k = 19`, `depth = 7` for `k = 21`, chain `[2,2]`, `0` timeouts) on the competing swap primes.

### 4.1 `k = 19` (`n = 18`, `log B = 542.00`, Hybrid `p ≥ 127 \ {139, 229, 233}`, all `nw12`)

| Prime `p` | 2-Seed Knuth Mean (`rel_se`) | Metal GPU `M/s` (`act/20`) | Metal Wall `M/s` | Role |
|---:|---:|---:|---:|---|
| `601` / `607` | `4.64e14` (`4.6%`) / `3.56e14` (`4.5%`) | — | — | Keep (cheap) |
| **`613`** | **`8.48e14`** (`5.4%`) | `7.83` (`9`) | `5.51` | **Drop (Hybrid+PP)** |
| `617` / `619` | `6.91e14` (`4.3%`) / `6.54e14` (`5.4%`) | — | — | Keep |
| **`631`** | **`9.32e14`** (`5.9%`) | `8.46` (`13`) | `6.44` | **Drop (both)** |
| **`641`** / **`643`** | `6.27e14` (`4.3%`) / **`5.78e14`** (`5.0%`) | `8.80` (`10`, `p=643`) | `7.86` | **Add `643` (Hybrid+PP)** |
| **`647`** | **`1.246e15`** (`6.2%`) | `8.46` (`11`) | `4.91` | **Drop (zero-PP)** |
| **`653`** | **`9.78e14`** (`4.0%`) | `7.23` (`8`) | `6.65` | **Drop (zero-PP)** |
| **`659`** | **`7.57e14`** (`4.6%`) | `11.21` (`10`) | `6.37` | **Add (zero-PP)** |
| **`661`** | **`6.93e14`** (`3.8%`) | `8.96` (`11`) | `5.97` | **Add (both)** |
| `673` / `677` | `1.243e15` (`4.5%`) / `9.87e14` (`3.1%`) | — | — | Avoid (spikes) |
| **`683`** | **`7.35e14`** (`4.4%`) | `5.32`* (`8`) | `1.27`* | **Add (zero-PP)** |

*\*Note: On `k = 19, p = 683`, the 8 active random subtrees drew only `7.9M` total GPU nodes (vs `148M` on `661`), under-saturating Metal batches; in steady-state `RESULTS_f2_solver_20pct.md`, `k19_p683` is the fastest `nw12` prime (`45.24 M/s` `sm_120`).*

- **Optimal `k = 19` Hybrid+PP swap (`+20.81` PP nats):** **Drop `{613, 631}` → Add `{643, 661}`** (`+0.094` nats surplus; **`-11.11%`** of the `601..641` tail window; **`-28.5%` Knuth / `-34.5%` Metal GPU-adj / `-36.4%` Metal wall-adj** on the 2 dropped primes).
- **Optimal `k = 19` Hybrid zero-PP swap:** **Drop `{631, 647, 653}` → Add `{659, 661, 683}`** (`+0.110` nats surplus; **`-13.15%`** of the `601..653` tail window; **`-30.7%` Knuth / `-28.0%` Metal GPU-adj** on the 3 dropped primes).

### 4.2 `k = 21` (`n = 20`, `log B = 725.00`, Hybrid `p ≥ 127`, all `nw14`)

| Prime `p` | 2-Seed Knuth Mean (`rel_se`) | Metal GPU `M/s` (`act/20`) | Metal Wall `M/s` | Role |
|---:|---:|---:|---:|---|
| `797` | `1.007e17` (`5.3%`) | — | — | Keep (cheapest in window) |
| **`809`** | **`1.864e17`** (`5.8%`) | `6.05` (`9`) | `7.65` | **Drop (Hybrid+PP)** |
| `811` | `1.580e17` (`5.0%`) | — | — | Keep |
| **`821`** | **`3.150e17`** (`5.9%`) | `4.56` (`7`) | `6.60` | **Drop (zero-PP)** |
| **`823`** | **`2.651e17`** (`5.7%`) | `5.75` (`6`) | `8.29` | **Drop (zero-PP)** |
| `827` / `829` | `2.300e17` (`5.3%`) / `2.157e17` (`5.9%`) | — | — | Keep (zero-PP) |
| **`839`** | **`1.279e17`** (`5.2%`) | `4.95` (`5`) | `5.78` | **Add (Hybrid+PP, `2.46×` cheaper than `821`!)** |
| `853` / `857` | `2.548e17` (`4.6%`) / `2.430e17` (`5.8%`) | — | — | Avoid |
| **`859`** | **`2.091e17`** (`5.5%`) | `6.12` (`7`) | `8.31` | **Add (zero-PP)** |
| `863` / `877` | `4.646e17` (`5.5%`) / `2.855e17` (`5.7%`) | — | — | Avoid (heavy spikes) |
| **`881`** | **`2.374e17`** (`5.5%`) | `13.22`* (`2`) | `7.01` | **Add (zero-PP)** |
| `883` / `887` | `7.000e17` (`5.6%`) / `5.723e17` (`5.2%`) | — | — | Avoid (`5.5×` of `839`!) |

*\*Note: `k = 21, p = 881` had only 2 active `depth = 7` subtrees (`2.55M` nodes), so its Metal wall rate `7.01 M/s` is the reliable steady-state indicator (matching `809..859` `nw14` wall rates of `5.78–8.31 M/s`).*

- **Optimal `k = 21` Hybrid+PP swap (`+29.59` PP nats):** **Drop `{809}` → Add `{839}`** (`+0.036` nats surplus; **`-13.15%`** of the `797..811` tail window; **`-31.4%` Knuth / `-16.3%` Metal GPU-adj / `-9.2%` Metal wall-adj** on `809`).
- **Optimal `k = 21` Hybrid zero-PP swap:** **Drop `{821, 823}` → Add `{859, 881}`** (`+0.113` nats surplus; **`-8.36%`** of the `797..839` tail window; **`-23.0%` Knuth / `-25.9%` Metal wall-adj** on `{821, 823}`).
- **Uniform `nw14` advantage:** Unlike `k = 20`'s `751` vs `797` (`nw12` vs `nw14`) cliff, all 16 primes in `k = 21`'s `797..887` window stay inside `nw14` (`769 ≤ p ≤ 896`), so Knuth node rankings transfer cleanly to GPU wall time without a kernel-width penalty.
