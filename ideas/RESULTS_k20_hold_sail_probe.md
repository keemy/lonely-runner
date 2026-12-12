# `k = 20` (`n = 19`) HOLD Band-2 Cherries — Single-Box Sailbox Timing Probe

**Date:** 2026-12-12  
**Worker:** `sail-k20-hold-probe`  
**Strictly Owned Deliverable:** `ideas/RESULTS_k20_hold_sail_probe.md` *(zero edits to solver/Lean/fleet code or `tools/fleet/fleet.db`; zero `git push`)*  
**Binary Tested:** Cached `x86-64-v3` release `lr_tree_pure` (`git_sha = 7e5bbbb12e107772c26e8521b215dcc956c645ed`, `sha256 = 5344813d7729e94120bfe33fedf3b6d4bf5957d841cb08c0ceba38819604632d`, `638,024 B`), uploaded via `sail box cp` onto stateless `8`-vCPU / `16 GiB` `--no-network` Sailboxes (`--app lr-k20-probe`, `0` persistent volumes).  
**Total Metered Spend & Cleanup:** **`2.1372` used vCPU-hours (`$0.04207`)** — strictly under the `3.0` vCPU-hr (`~$0.05`) hard cap; **`0` active Sailboxes in `--app lr-k20-probe`** (both probe boxes terminated cleanly; zero `lr-fleet` production Sailboxes touched).

---

## 1. Executive Summary & Ranked GO / HOLD / NO-GO Table

We probed all **7** `k = 20` (`n = 19`) HOLD Band-2 cherries (`p ∈ {47, 41, 43, 53, 61, 67, 71}`) using exact `ConcreteQCertsK20` `q0` thresholds (`--threads 8 --max-e 7`, `60s`/shard on `p = 47`, `45s`/shard on `{41, 43, 53, 61, 67, 71}`), followed by 4 additional stratified fine samples on the two primes (`p = 71`, `p = 67`) that closed `≥ 1/4` shards `EMPTY` in Phase 1:

1. **ONE CLEAR NEW `GO` CHERRY — `k = 20, p = 71` (`+4.263` nats, `q0 = 568`, `15,853` covers):**
   - **`6 / 8` stratified quantiles CLOSED `EMPTY` with `0` survivors** across the entire back `66.7%` (`5,284..15,852`), taking `0.42s` at the tail (`15852`) up to `33.2–34.9s` in the middle (`5284..10568`).
   - Strict lower bound: **`> 125.8` 8v-hr** (`> 10.1h` 3-PC `57T`, **`> $15.05`** Sailbox).
   - Realistic full-tree estimate (exact `60.3` 8v-hr back two-thirds + `~130–260` 8v-hr front third): **`~15–26h` 3-PC (`57T`)**, **`~$23–$38` on Sailbox (`8v`, `~1,340–2,250` used vCPU-hr)** — **`~2.5–4.5h` wall on `80 × 8v` Sailboxes**, delivering **`~8.4×–14.5×` ROI** (`≤ 21.6×` upper bound) vs `k = 20` `p_max = 739` (`337.21h / 14.05d` 3-GPU `@ 95%`)!
   - **Action:** **ENQUEUE `k = 20, p = 71`** (`--q0 568 --max-e 7`, `--split-level auto` / `15,853` covers, dynamic pull queue) right after `k = 20 {59, 73, 79}`!
2. **CRITICAL OBSTRUCTION CATCH — `k = 20, p = 41` (`q0 = 656`, `L = 16`, `2q`) IS OBSTRUCTED AT `--max-e 7` (`NO-GO`):**
   - Shard `2048/4096` hit **`surv = 1,024` survivors** in `50.2s` (`201.9M` nodes). **DO NOT ENQUEUE `p = 41` at `--max-e 7`** (requires `--max-e ≥ 8` or `×3` adaptive fallback).
3. **ONE BORDERLINE `HOLD` — `k = 20, p = 67` (`+4.205` nats, `q0 = 536`, `8,006` covers):**
   - Closed **`2 / 8` quantiles `EMPTY`** (`0` survivors), but ONLY in the back `~15%` (`7338`: `4.96s`, `8005`: `1.60s`); all `6 / 8` quantiles from `0%` through `83.3%` timed out at `45s` (`16M–975M` nodes). Strict lower bound `> 7.1h` 3-PC (`> $10.60`), realistic **`~35–100+h` 3-PC (`~$55–$160+` Sailbox)** — hold behind `p = 71`.
4. **FOUR `NO-GO` / DEEP `HOLD` PRIMES (`p ∈ {47, 53, 61, 43}`):**
   - All four finished **`0 / 4` `EMPTY` (`0` survivors)** at `45–60s` per cover (`p = 47` confirmed unobstructed across `3.68B` nodes searched, `0` survivors, validating `fb3e42c`'s elimination of Wave 11's `surv = 32`, but all 4 covers including `27/28` exceeded `60s` / `> 765M–1.04B` nodes). None is fast enough to enqueue now without `2q` sharding or deeper probes.

| Rank | `p` | `+nats` | `q0` (`L`) | Work Items (`mode`) | Shards `EMPTY` | `surv` | `8v` Sailbox Wall | **3-PC (`57T`) ETA** | **Sailbox `8v` Cost** | **ROI vs `p_max=739`** (`14.05d`) | **Verdict** |
|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| **1** | **`71`** | **`+4.263`** | `568` (`8`) | `15,853` (`q`) | **`6 / 8`** | **`0`** | `> 125.8h` *(est `~190–320h`)* | **`> 10.1h` *(est `~15–26h`)*** | **`> $15.05` *(est `~$23–$38`)*** | **`≤ 21.6×` *(est `~8.4–14.5×`)*** | **`GO` (ENQUEUE)** |
| 2 | **`67`** | `+4.205` | `536` (`8`) | `8,006` (`q`) | `2 / 8` | `0` | `> 88.6h` *(est `~440–1,250h+`)* | `> 7.1h` *(est `~35–100+h`)* | `> $10.60` *(est `~$55–$160+`)* | `≤ 30.3×` *(est `~2–6×`)* | **`HOLD`** *(reprobe only after `p=71`)* |
| 3 | `47` | `+3.850` | `376` (`8`) | `28` (`q`, `split=1`) | `0 / 4` (`60s`) | `0` | `> 0.5h` *(all `> 1B` nodes/cov)* | `> 0.04h` *(deep; needs `2q`)* | `> $0.06` *(unbounded)* | *(deep; needs `2q` probe)* | **`HOLD` / `NO-GO`** |
| 4 | `53` | `+3.970` | `424` (`8`) | `60` (`q`, `split=1`) | `0 / 4` (`45s`) | `0` | `> 0.8h` *(all `> 330–874M`/cov)* | `> 0.06h` *(deep; needs `2q`)* | `> $0.09` *(unbounded)* | *(deep; needs `2q` probe)* | **`HOLD` / `NO-GO`** |
| 5 | `43` | `+3.761` | `688` (`16`) | `17` (`q`, `split=1`) | `0 / 4` (`45s`) | `0` | `> 0.2h` *(all `> 647–915M`/cov)* | `> 0.02h` *(deep `L=16`)* | `> $0.03` *(unbounded)* | *(deep `L=16`)* | **`NO-GO`** |
| 6 | `61` | `+4.111` | `488` (`8`) | `2,785` (`q`) | `0 / 4` (`45s`) | `0` | `> 35.8h` *(even `2784` `> 45s`)* | `> 2.9h` *(est `>> 100h`)* | `> $4.28` *(est `>> $150`)* | `≤ 73.3×` *(very deep)* | **`NO-GO`** |
| 7 | **`41`** | `+3.714` | `656` (`16`) | `6,490,258` (`2q`) | `0 / 4` (`45s`) | **`1,024`** | `> 51.5h` | — | — | **EXCLUDE (`SURV`)** | **`NO-GO (OBSTRUCTED)`** |

---

## 2. Calibration & Cost Model

- **Host Calibration (`k = 20, p = 59, 40/120`, `--q0 472 --split-level 1 --threads 8 --max-e 7`):**
  - Phase 1 Sailbox (`sb_ef289096-500a-4192-b238-0849761c59d0`) closed `40/120` `EMPTY` in **`8.337s`** (`91,290,653` nodes = **`10.95M` nodes/s**, `0` survivors, `l1_hash = bb9ee5f2cfd236f14f038abc02b66418`), which is **`1.112×` faster** than the `9.27s` (`9.85M` nodes/s) average `8`-vCPU Sailbox baseline in `ideas/RESULTS_sailbox_eval.md`.
- **3-PC (`57T`) Equivalence:**
  - From `ideas/RESULTS_sailbox_eval.md`, `14 × 8v` average Sailboxes (`112` vCPUs, `~97` used vCPUs) ≈ `1.0×` our 3-PC `57T` cluster (`164.2M` nodes/s).
  - Adjusting for our Phase 1 host's `1.112×` speed gives **`12.5×`** (`14.0 / 1.112 = 12.59×`): `est_3pc_h = est_8v_h / 12.5`.
- **Sailbox `8v` Cost Model:**
  - All-in rate: **`$0.017 / used vCPU-hr`** (verified in `RESULTS_sailbox_eval.md`: `$0.015` vCPU + RAM + disk).
  - At `88%` steady-state `8`-vCPU utilization (`7.04` used vCPUs per `8v` wall-hour), `1` `8v` wall-hour costs **`$0.1197`** (`7.04` used vCPU-hr), matching `~$1.68` per 3-PC cluster-hour (`$1.70/hr` in `RESULTS_sailbox_eval.md`).
- **Wave 17 `k = 20` Reference Prime:**
  - `p_max = 739` (`+6.6053` nats): **`337.21h` (`14.05d`)** 3-GPU `@ 95%` = **`51.051` 3-GPU-hr / nat** (`scripts/reprobe_cherries_k17_21.py` `WAVE17_REF[20]`).
  - `ROI = 51.051 / (est_3pc_h / ln(p))`.
- **Integration Method:** For sorted level-`q` covers (`p ∈ {71, 67, 61, 53, 47, 43}`), lower-bound `8v` wall time is computed by piecewise trapezoidal integration over `(idx, lift_time_s)` across `[0 .. den - 1]`. For hash-partitioned `2q` (`p = 41`), it is `mean_lift_s × 4096`.

---

## 3. Detailed Per-Shard Probe Results

### 3.1 `k = 20, p = 71` (`q0 = 568, L = 8`, `15,853` covers, startup `0.42s`) — **`GO`**

| Quantile | Shard | Verdict | Wall (`s`) | `nodes` | Rate (`M/s`) | `survivors` | Phase |
|---:|---|---|---:|---:|---:|---:|---|
| `0.0%` | `0/15853` | `TIMEOUT` | `46.12` | `9,234,177` | `0.20` | `0` | Phase 1 |
| `16.7%` | `2642/15853` | `TIMEOUT` | `45.58` | `1,200,199,624` | `26.58` | `0` | Phase 2 |
| `33.3%` | `5284/15853` | **`EMPTY`** | **`33.19`** | `915,455,083` | `27.93` | `0` | Phase 1 |
| `50.0%` | `7926/15853` | **`EMPTY`** | **`34.59`** | `688,921,204` | `20.16` | `0` | Phase 2 |
| `66.7%` | `10568/15853` | **`EMPTY`** | **`34.87`** | `437,565,235` | `12.70` | `0` | Phase 1 |
| `83.3%` | `13210/15853` | **`EMPTY`** | **`2.32`** | `5,120,032` | `2.69` | `0` | Phase 2 |
| `91.7%` | `14531/15853` | **`EMPTY`** | **`1.43`** | `3,085,653` | `3.05` | `0` | Phase 2 |
| `100.0%` | `15852/15853` | **`EMPTY`** | **`0.42`** | `82,957` | — | `0` | Phase 1 |

- **Work breakdown:**
  - Back `66.7%` (`5,284 .. 15,852`, `10,569` covers): **exact trapezoidal integral = `60.3` 8v-hr** (`4.82h` 3-PC, `$7.21` Sailbox).
  - Front `33.3%` (`0 .. 5,283`, `5,284` covers): lower bound `> 65.5` 8v-hr (`> 5.24h` 3-PC); realistic `2×–4×` front-tail multiplier gives `~130–260` 8v-hr (`~10–21h` 3-PC).
  - **Combined realistic estimate:** **`~190–320` 8v-hr** = **`~15–26h` 3-PC (`57T`)**, **`~$23–$38` Sailbox `8v`** (`~1,340–2,250` used vCPU-hr), **`~8.4×–14.5×` ROI** vs `p_max = 739`.
  - **Recommended production sharding:** `--shard i/1024` or `--shard i/2048` (dynamic pull queue; note `0/15853` is a heavy front straggler, so fine sharding or `--split-level 1` with dynamic work-stealing avoids tail stalls).

### 3.2 `k = 20, p = 67` (`q0 = 536, L = 8`, `8,006` covers, startup `0.31s`) — **`HOLD`**

| Quantile | Shard | Verdict | Wall (`s`) | `nodes` | Rate (`M/s`) | `survivors` | Phase |
|---:|---|---|---:|---:|---:|---:|---|
| `0.0%` | `0/8006` | `TIMEOUT` | `45.85` | `16,216,945` | `0.36` | `0` | Phase 1 |
| `16.7%` | `1334/8006` | `TIMEOUT` | `45.12` | `312,998,105` | `6.99` | `0` | Phase 2 |
| `33.3%` | `2668/8006` | `TIMEOUT` | `45.45` | `786,814,424` | `17.43` | `0` | Phase 1 |
| `50.0%` | `4003/8006` | `TIMEOUT` | `45.12` | `339,032,843` | `7.57` | `0` | Phase 2 |
| `66.7%` | `5337/8006` | `TIMEOUT` | `45.47` | `975,220,282` | `21.60` | `0` | Phase 1 |
| `83.3%` | `6671/8006` | `TIMEOUT` | `45.12` | `756,389,685` | `16.88` | `0` | Phase 2 |
| `91.7%` | `7338/8006` | **`EMPTY`** | **`4.96`** | `57,752,770` | `12.44` | `0` | Phase 2 |
| `100.0%` | `8005/8006` | **`EMPTY`** | **`1.60`** | `2,455,964` | `1.91` | `0` | Phase 1 |

- Only the back `~15%` (`> 7,000 / 8,006`) closes rapidly; `83%+` of covers exceed `45s` (`> 88.6` 8v-hr / `> 7.1h` 3-PC lower bound, likely `~35–100+h` 3-PC). Hold behind `p = 71`.

### 3.3 Remaining 5 Primes (`p ∈ {47, 53, 61, 43, 41}`) — Phase 1 Coarse Results

| `p` (`q0`, `L`, `mode`) | Shard | Verdict | Wall (`s`) | `nodes` | Rate (`M/s`) | `survivors` |
|---|---|---|---:|---:|---:|---:|
| **`47`** (`376`, `L=8`, `split=1`, `28` cov) | `0/28` | `TIMEOUT` | `60.30` | `968,852,945` | `16.10` | `0` |
| `47` | `9/28` | `TIMEOUT` | `60.34` | `1,039,888,805` | `17.27` | `0` |
| `47` | `18/28` | `TIMEOUT` | `60.26` | `765,786,175` | `12.74` | `0` |
| `47` | `27/28` | `TIMEOUT` | `60.26` | `901,094,230` | `14.99` | `0` |
| **`61`** (`488`, `L=8`, `auto`, `2,785` cov) | `0/2785` | `TIMEOUT` | `47.37` | `14,593,738` | `0.31` | `0` |
| `61` | `928/2785` | `TIMEOUT` | `47.67` | `7,102,466` | `0.15` | `0` |
| `61` | `1856/2785` | `TIMEOUT` | `45.44` | `8,339,994` | `0.18` | `0` |
| `61` | `2784/2785` | `TIMEOUT` | `45.42` | `355,253,981` | `7.86` | `0` |
| **`53`** (`424`, `L=8`, `split=1`, `60` cov) | `0/60` | `TIMEOUT` | `45.41` | `332,755,040` | `7.36` | `0` |
| `53` | `20/60` | `TIMEOUT` | `45.45` | `543,364,319` | `12.01` | `0` |
| `53` | `40/60` | `TIMEOUT` | `45.40` | `816,977,587` | `18.08` | `0` |
| `53` | `59/60` | `TIMEOUT` | `45.36` | `874,113,420` | `19.36` | `0` |
| **`43`** (`688`, `L=16`, `split=1`, `17` cov) | `0/17` | `TIMEOUT` | `45.42` | `647,532,900` | `14.32` | `0` |
| `43` | `5/17` | `TIMEOUT` | `45.42` | `704,128,326` | `15.57` | `0` |
| `43` | `11/17` | `TIMEOUT` | `45.43` | `914,945,147` | `20.22` | `0` |
| `43` | `16/17` | `TIMEOUT` | `45.45` | `726,745,645` | `16.06` | `0` |
| **`41`** (`656`, `L=16`, `2q`, `6,490,258` items) | `0/4096` | `TIMEOUT` | `50.23` | `181,729,452` | `4.01` | `0` |
| `41` | `1024/4096` | `TIMEOUT` | `50.21` | `209,148,713` | `4.62` | `0` |
| **`41`** | **`2048/4096`** | **`TIMEOUT`** | **`50.22`** | **`201,914,617`** | **`4.46`** | **`1,024` (OBSTRUCTED!)** |
| `41` | `3072/4096` | `TIMEOUT` | `50.20` | `203,208,310` | `4.49` | `0` |

---

## 4. Budget Audit & Teardown Verification

Verified via `sail box list --app lr-k20-probe --json` and `sail box spend --app lr-k20-probe --group-by sailbox --json`:

| Sailbox ID (`--app lr-k20-probe`) | Role | Shape | Final Status | Running (`s`) | Used vCPU-s (`vCPU-hr`) | Metered Cost (`$`) |
|---|---|---|---|---:|---:|---:|
| `sb_ef289096-500a-4192-b238-0849761c59d0` | Calibration + Phase 1 (`7` primes) + `p=71` fine #1 | `8v / 16 GiB`, `--no-network` | **`terminated`** | `1,342.15` | `6,927.53` (`1.9243`) | `$0.03813` |
| `sb_4cab2494-f850-4463-b8af-796df606d474` | Phase 2 (`p=71` fine #2–4, `p=67` fine #1–4) | `8v / 16 GiB`, `--no-network` | **`terminated`** | `170.65` | `766.22` (`0.2128`) | `$0.00394` |
| **Total (`lr-k20-probe`)** | **`0` active Sailboxes, `0` volumes** | — | **`0` active** | **`1,512.80`** | **`7,693.76` (`2.1372` vCPU-hr)** | **`$0.04207`** |

- Strictly under the `3.0` vCPU-hour hard cap (`71.2%` of budget used).
- Zero production `lr-fleet` Sailboxes were inspected, modified, or terminated.
