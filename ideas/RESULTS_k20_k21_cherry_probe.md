# `k = 20` (`n = 19`) & `k = 21` (`n = 20`) Band-1/2 Small-Prime Cherry Probe & Idle 3-PC Cluster Queue

**Worker:** `s2-k20-k21-cherry-probe`  
**Date:** 2026-12-11  
**Owned Deliverables:**
- [`scripts/cherry_k20_k21_probe.py`](../scripts/cherry_k20_k21_probe.py) (`python3 -m py_compile` PASS; Python 3.9 clean)
- [`ideas/lists/k20_k21_cherry_probe.json`](lists/k20_k21_cherry_probe.json) (full coarse + fine shard JSON, Track `G` ROI, `lr-wbounds` impact, and ranked queue)
- `ideas/RESULTS_k20_k21_cherry_probe.md` *(this report)*

---

## 1. Executive Summary & Headline Findings

Using post-turbo `tools/solver/target/release/lr_tree_pure` (`--threads 4 --max-e 7`, keeping the local Mac responsive), we systematically probed all **31** Band-1/2 small-prime candidates across **`k = 20`** (`[23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]`) and **`k = 21`** (`[29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]`) via stratified 4-shard `15s` probes (`--stage coarse`), followed by 8-shard / 1-item fine-shard calibration (`--stage fine`) on high-potential candidates:

1. **`q²`-Obstruction & PP-Dominance Pre-Screen (`ideas/CHERRY_AND_PP_MATRIX_k12_k21.md`):**
   - Universal `q²` coprime-`ℓ` obstruction (`q + 2 ≤ k ≤ 2q - 1`) affects only `q ∈ {11, 13, 17}` at `k = 20` and `q ∈ {11, 13, 17, 19}` at `k = 21` — all already inside `baseLcm(19) = baseLcm(20) = 232,792,560`. **None** of `p ∈ [23..89]` is `q²`-obstructed.
   - **Wave 11 PP dominance:** `k = 20, p = 23` is dominated by zero-lift `23² = 529` (`6.31d` 3-GPU, `+6.27` nats); `k = 21, p = 29` overlaps with optional `29² = 841` (`1.25y` 3-GPU, `+6.73` nats).
2. **Two Already-Closed Band-1 Cherries Verified:**
   - **`k = 21, p = 41`** (`+3.714` nats): **CLOSED `TIGHT` locally in `11.847s`** (`--threads 4`, `14,735,422` nodes, `l1_covers = 2,272`, `l1_hash = 0c1f647fd64f93ee5d4880f5cdc38923`, `survivors = 0`).
   - **`k = 20, p = 37`** (`+3.611` nats): previously closed `TIGHT` (`34.69s` @ 6T, `l1_covers = 29,436`, `l1_hash = 5bd921cc353398720e783bf92407f29d`, `survivors = 0`); verified `4/4` shards `EMPTY` in `0.92s–1.42s` @ 4T (`~19s` on 3-PC cluster).
3. **Three Newly Discovered High-ROI Idle 3-PC Cluster Targets (`~0.7h – 12h` wall, `75× – 10,084×` ROI):**
   - **#1 Immediate Target — `k = 21, p = 37` (`+3.611` nats, Band-1, `493,456` items):** **`8/8` fine shards (`1/16384`) CLOSED `EMPTY` (`0` survivors)** with remarkably uniform work (`1.13M–1.83M` nodes/shard) → unbiased full tree **`2.36×10¹⁰` nodes ≈ `42.5 min` (`0.71h`) on the 3-PC cluster** (**`5,010×–10,084×` ROI** vs `k = 21` `p_max = 881..941`!).
   - **#2 Immediate Target — `k = 21, p = 31` (`+3.434` nats, Band-1, `886,780` items):** **`7/8` fine shards (`1/32768`) CLOSED `EMPTY` (`0` survivors)** → **`> 4.72×10¹⁰` nodes = `> 2.39h` (realistic `~3–6h`) on 3-PC cluster** (**`~500×–2,840×` ROI**!).
     - **Synergy (`k = 21` `[31, 37]` together = `+7.045` nats in `~3.5–7h` 3-PC CPU time):** drops an entire top prime in every Track `G_deg2` regime — **`p_max: 881 → 859`** on `hybrid_p127` (**`-277.3 days` / `-0.76y`**), **`p_max: 983 → 941`** on `safe_p211` without `841` (**`-805.3 days` / `-2.21y`**, completely replacing `1.25y` `29² = 841`!), and drops `907` on `safe_p211` full PP (**`-761.9 days` / `-2.09y`**)!
   - **#3 Immediate Target — `k = 20, p = 79` (`+4.369` nats, Band-2, `57,149` items, Concrete-`Q` `q0 = 316 = 4·79`):** **`7/8` single-item shards CLOSED `EMPTY` (`0` survivors)** (back 50% close in `< 3ms`, middle 37.5% in `1.7–3.8s`; only heavy front covers take `> 15–45s`) → **`> 1.93×10¹¹` nodes = `> 4.57h` (realistic `~6–14h`) on 3-PC cluster** (**`~75×–327×` ROI**!).
     - **Impact (`k = 20` `[37, 79]` = `+7.980` nats):** drops **`p_max: 797 → 773`** on `hybrid_p127` 0-lift PP (**`-56.8 days` / `-9.3%`**) and drops **`827`** on `safe_p211` 0-lift PP (**`-125.2 days` / `-7.3%`** vs `[37]`, matching full PP without `55d` `3⁵ = 243`!).
4. **Two Hidden `--max-e 7` Obstructions Caught & Excluded (`SURVIVOR`):**
   - **`k = 20, p = 29` (`548,488` items):** coarse 4/128 probe timed out before reaching survivors, but fine `1/32768` calibration caught **`surv = 8` non-tight survivors at `--max-e 7`** (reconfirmed `surv = 6` on `16384/32768`, `surv = 2` on `20480/32768`) → **DO NOT QUEUE at `--max-e 7`**.
   - **`k = 20, p = 47` (`28` items):** prior unsharded 45s run in `small_prime_cherries_k16_k21.json` hit **`surv = 32`** at `--max-e 7` → **DO NOT QUEUE**.
5. **Key Architectural Finding (`ConcreteQCertsK21` Leverage):**
   - `k = 20, p = 79` closes `7/8` single items rapidly because `ConcreteQCertsK20` gives **`q0 = 316 = 4·79` (`L = 4`)**, whereas `k = 21, p = 79` currently falls back to generic **`q0 = 2311` (`L = 32`, `8×` deeper)** and times out `0/4`. Materializing `ConcreteQCertsK21` for `p ∈ [67..89]` is the highest-leverage lever to unlock `k = 21` Band-2 cherries.

---

## 2. Calibration & ROI Model

- **3-PC CPU Scaling (`lr_tree_pure` is pure integer/bitset CPU, `--no-gpu`):**
  - Local probe: Apple M5 Max at `--threads 4`.
  - Idle 3-PC cluster: `cafe-1` (Core Ultra 7 265K, 19T @ 95%) + `cafe-2` (Core Ultra 7 265K, 19T @ 95%) + `office-1` (Core i7-12700K, 19T @ 95%) = `57T`.
  - Accounting for M5 Max IPC advantage and mixed P/E scaling, we use a conservative **`8.5×`** multiplier over M5 Max `4T` (`est_3pc_s = est_mac_4t_s / 8.5`; steady-state node rates are taken from 15s coarse shards so fixed Horn/cover startup is not inflated).
- **Track `G` Reference Top Primes (`tools/fleet/BENCHMARK.md` §2–3, 3-GPU `@ 95%` = `2.90 × 1.08 = 3.132×` single RTX 5060 Ti `LogCDFS`):**
  - **`k = 20` (`B = 665.1135`, `StagedCellsWSqrt20`):**
    - `p_max = 797` (`+6.681` nats, `hybrid_p127`): **`56.75d`** (`733,981` cluster-s/nat)
    - `p_max = 859` (`+6.756` nats, `safe_p211`): **`96.42d`** (`1,233,147` cluster-s/nat)
  - **`k = 21` (`B = 758.3217`, `StagedCellsWSqrt21Deg2`):**
    - `p_max = 881` (`+6.781` nats, `hybrid_p127`): **`277.37d`** (`3,534,110` cluster-s/nat)
    - `p_max = 941` (`+6.847` nats, `safe_p211`): **`563.79d`** (`7,114,278` cluster-s/nat)
- **ROI Definition:** `ROI = (cluster-s/nat of top prime p_max) / (3-PC cluster-s/nat of cherry p)`. When a cherry's wall time is a lower bound (`>`), its ROI is an upper bound (`≤`).

---

## 3. Full Candidate Probe Tables (`lr_tree_pure --threads 4 --max-e 7`)

### 3.1 `k = 20` (`n = 19`, `B = 665.1135`, `D₀ = 232,792,560`)

| `p` | Band | `+nats` | `q₀` (`L`) | `total_work_items` | Verdict (`Status`) | Fine Calibration / Notes | Est. 3-PC Wall | Est. 3-PC s/nat | ROI vs `797` / `859` |
|---:|---|---:|---:|---:|---|---|---:|---:|---:|
| **`23`** | Band-1 | `+3.135` | `736` (`32`) | `9,627,678` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` @ `1/65536`; **PP-dominated by `23²=529`** | `> 23.4h` | `> 26,870` | `≤ 27× / ≤ 46×` *(skip: `529`)* |
| **`29`** | Band-1 | `+3.367` | `464` (`16`) | `548,488` | **`SURVIVOR`** (`SURVIVOR_AT_MAX_E7`) | **`surv = 8` on `1/32768` (`5/8` done)** — obstructed at `max_e=7` | — | — | **EXCLUDE (`SURV`)** |
| **`31`** | Band-1 | `+3.434` | `248` (`8`) | `5,567,443` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` @ `1/65536` (`57.7k` nodes / `28s`) | `> 15.1h` | `> 15,830` | `≤ 46× / ≤ 78×` *(deep)* |
| **`37`** | Band-1 | `+3.611` | `296` (`8`) | `29,436` | **`TIGHT`** (`ALREADY_CLOSED`) | **Closed `TIGHT`** (`34.69s` @ 6T; `4/4` shards `0.9–1.4s`, `l1=29,436`, `hash=5bd921cc…`) | **`~18.6s`** | **`5.15`** | **`142,780× / 239,883×`** |
| **`41`** | Band-2 | `+3.714` | `656` (`16`) | `17` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` single-item `15s` shards (`22.3M` nodes) | `> 0.51m` | `> 8.3` | *(1-item >15s; deep)* |
| **`43`** | Band-2 | `+3.761` | `688` (`16`) | `17` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` single-item `15s` shards (`26.5M` nodes) | `> 0.51m` | `> 8.2` | *(1-item >15s; deep)* |
| **`47`** | Band-2 | `+3.850` | `376` (`8`) | `28` | **`SURVIVOR`** (`PRIOR_SURVIVOR`) | **`surv = 32`** in prior unsharded 45s probe | — | — | **EXCLUDE (`SURV`)** |
| **`53`** | Band-2 | `+3.970` | `424` (`8`) | `60` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` single-item `15s` shards (`52.9M` nodes) | `> 1.78m` | `> 26.9` | *(1-item >15s; deep)* |
| **`59`** | Band-2 | `+4.078` | `472` (`8`) | `120` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` single-item `15s` shards (`53.4M` nodes) | `> 3.55m` | `> 52.2` | *(1-item >15s; deep)* |
| **`61`** | Band-2 | `+4.111` | `488` (`8`) | `2,785` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` single-item `5s` shards (`5.76M` nodes) | `> 28.2m` | `> 411` | *(1-item >5s; deep)* |
| **`67`** | Band-2 | `+4.205` | `536` (`8`) | `8,006` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` single-item `5s` shards (`8.59M` nodes) | `> 1.35h` | `> 1,155` | *(1-item >5s; deep)* |
| **`71`** | Band-2 | `+4.263` | `568` (`8`) | `15,853` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` single-item `5s` shards (`6.32M` nodes) | `> 2.67h` | `> 2,257` | *(1-item >5s; deep)* |
| **`73`** | Band-2 | `+4.290` | `292` (`4`) | `21,005` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` single-item `15s` shards (`est > 3.72e11` nodes) | `> 4.10h` | `> 3,441` | `≤ 213× / ≤ 358×` *(needs GPU/longer probe)* |
| **`79`** | Band-2 | **`+4.369`** | **`316` (`4`)** | **`57,149`** | **`UNOBSTRUCTED`** (`LOWER_BOUND`) | **`7/8` single-item shards CLOSED `EMPTY` (`surv=0`, `est > 1.93e11` nodes)** | **`> 4.57h`** *(~6–14h)* | **`> 3,766`** | **`≤ 195× / ≤ 327×`** *(~75–180× real)* |
| **`83`** | Band-2 | `+4.419` | `332` (`4`) | `172,990` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` single-item `15s` shards (`est > 2.24e12` nodes) | `> 52.6h` | `> 42,840` | `≤ 17× / ≤ 29×` *(better on `lr_hybrid --gpu`)* |
| **`89`** | Band-2 | `+4.489` | `356` (`4`) | `497,263` | `UNOBSTRUCTED` (`LOWER_BOUND`) | `1/4` single-item `15s` shards closed (`surv=0`, `est > 3.68e12` nodes) | `> 10.4d` | `> 200,380` | `≤ 3.7× / ≤ 6.2×` *(better on `lr_hybrid --gpu`)* |

### 3.2 `k = 21` (`n = 20`, `B = 758.3217`, `D₀ = 232,792,560`)

| `p` | Band | `+nats` | `q₀` (`L`) | `total_work_items` | Verdict (`Status`) | Fine Calibration / Notes | Est. 3-PC Wall | Est. 3-PC s/nat | ROI vs `881` / `941` |
|---:|---|---:|---:|---:|---|---|---:|---:|---:|
| **`29`** | Band-1 | `+3.367` | `2311` (`128`) | `3,484,474` | **`UNOBSTRUCTED`** (`LOWER_BOUND`) | **`3/4` fine shards (`1/262144`) CLOSED `EMPTY` (`surv=0`, `est > 2.74e12` nodes)**; overlaps `841` | **`> 4.67d`** *(~6–10d)* | `> 119,872` | **`≤ 29.5× / ≤ 59.4×`** *(opt. 0-`841`)* |
| **`31`** | Band-1 | **`+3.434`** | `2311` (`128`) | **`886,780`** | **`UNOBSTRUCTED`** (`LOWER_BOUND`) | **`7/8` fine shards (`1/32768`) CLOSED `EMPTY` (`surv=0`, `est > 4.72e10` nodes)** | **`> 2.39h`** *(~3–6h)* | **`> 2,505`** | **`≤ 1,411× / ≤ 2,841×`** *(~500–2,000× real)* |
| **`37`** | Band-1 | **`+3.611`** | `2311` (`64`) | **`493,456`** | **`UNOBSTRUCTED`** (`EXACT_ETA`) | **`8/8` fine shards (`1/16384`) CLOSED `EMPTY` (`surv=0`, `2.36e10 ± 8%` nodes)** | **`42.5m` (`0.71h`)** | **`705.5`** | **`5,010× / 10,084×`** |
| **`41`** | Band-1 | **`+3.714`** | `2311` (`64`) | **`2,272`** | **`TIGHT`** (`CLOSED_LOCAL`) | **CLOSED `TIGHT` locally in `11.847s` @ 4T** (`l1=2,272`, `hash=0c1f647f…`, `surv=0`) | **`1.4s`** | **`0.38`** | **`9.4M× / 19.0M×`** |
| **`43`** | Band-2 | `+3.761` | `2311` (`64`) | `17` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` single-item `15s` shards (`37.7M` nodes) | `> 0.51m` | `> 8.2` | *(needs Concrete-`Q`)* |
| **`47`** | Band-2 | `+3.850` | `2311` (`64`) | `28` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` single-item `15s` shards (`30.8M` nodes) | `> 0.83m` | `> 13.0` | *(needs Concrete-`Q`)* |
| **`53`** | Band-2 | `+3.970` | `2311` (`64`) | `60` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` single-item `15s` shards (`18.9M` nodes) | `> 1.80m` | `> 27.2` | *(needs Concrete-`Q`)* |
| **`59`** | Band-2 | `+4.078` | `2311` (`64`) | `120` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` single-item `15s` shards (`22.4M` nodes) | `> 3.57m` | `> 52.5` | *(needs Concrete-`Q`)* |
| **`61`** | Band-2 | `+4.111` | `2311` (`64`) | `159` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` single-item `5s` shards (`9.17M` nodes) | `> 1.62m` | `> 23.6` | *(needs Concrete-`Q`)* |
| **`67`** | Band-2 | `+4.205` | `2311` (`64`) | `8,006` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` single-item `5s` shards (`5.31M` nodes) | `> 1.34h` | `> 1,149` | *(needs Concrete-`Q`)* |
| **`71`** | Band-2 | `+4.263` | `2311` (`64`) | `15,853` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` single-item `5s` shards (`6.38M` nodes) | `> 2.77h` | `> 2,337` | *(needs Concrete-`Q`)* |
| **`73`** | Band-2 | `+4.290` | `2311` (`32`) | `21,010` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` single-item `5s` shards (`11.0M` nodes) | `> 3.52h` | `> 2,957` | *(needs Concrete-`Q`)* |
| **`79`** | Band-2 | `+4.369` | `2311` (`32`) | `60,326` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` single-item `15s` shards (`est > 6.75e11` nodes; `L=32` vs `k=20` `L=4`) | `> 25.8h` | `> 21,275` | *(needs `ConcreteQCertsK21`)* |
| **`83`** | Band-2 | `+4.419` | `2311` (`32`) | `115,487` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` single-item `5s` shards (`est > 4.73e8` partial) | `> 76.2h` | `> 62,100` | *(needs `ConcreteQCertsK21`)* |
| **`89`** | Band-2 | `+4.489` | `2311` (`32`) | `498,234` | `TIMEOUT` (`ALL_TIMEOUT`) | `0/4` coarse `4/128` shards (cover enum ~14s/shard) | `> 7.64m` | `> 102` | *(needs `ConcreteQCertsK21` / GPU)* |

---

## 4. `lr-wbounds pick-primes` Track `G` Budget Impact (100% `verify_log_bound_cert_sub: PASS`)

Every row below was executed with `tools/wbounds/target/release/lr-wbounds pick-primes` (`verify_log_bound_cert_sub: PASS`), measuring exact dropped top primes and 3-GPU `@ 95%` floor savings when adding our verified tractable cherries on top of Wave 11 unobstructed PP suites:

### 4.1 `k = 20` Track `G` (`B = 665.1135`, `D₀ = 232,792,560`)

| Floor Regime & Wave 11 PP Suite | Cherries (`--extras`) | Floor Primes (`#`, `p_max`) | Margin | Dropped vs `[]` | 3-GPU `@ 95%` Floor ETA | **Saved vs Baseline (`[37]`)** |
|---|---|---:|---:|---|---:|---:|
| `hybrid_p127` + 0-lift `[343,361,512,529,625]` | `[]` | `105p` (`797`) | `+1.0197` | — | `612.4d` (`1.68y`) | — |
| `hybrid_p127` + 0-lift `[343,361,512,529,625]` | `[37]` *(closed)* | `105p` (`797`) | `+4.6306` | `[]` | `612.4d` (`1.68y`) | `0.0d` *(builds `+4.63` buffer)* |
| **`hybrid_p127` + 0-lift `[343,361,512,529,625]`** | **`[37, 79]`** | **`104p` (`773`)** | **`+2.3192`** | **`[797]`** | **`555.6d` (`1.52y`)** | **`-56.8d` (`-0.16y`, `-9.3%`)** |
| `safe_p211` + 0-lift `[343,361,512,529,625]` | `[]` | `101p` (`877`) | `+0.0488` | — | `1,764.2d` (`4.83y`) | — |
| `safe_p211` + 0-lift `[343,361,512,529,625]` | `[37]` *(closed)* | `101p` (`859`) | `+3.5178` | `-[877] +[761]` | `1,709.6d` (`4.68y`) | `baseline` (`-54.7d` vs `[]`) |
| **`safe_p211` + 0-lift `[343,361,512,529,625]`** | **`[37, 79]`** | **`100p` (`859`)** | **`+1.1694`** | **`-[827, 877] +[761]`** | **`1,584.4d` (`4.34y`)** | **`-125.2d` (`-0.34y`, `-7.3%`)** *(replaces `55d` `243`!)* |
| `safe_p211` + full `[243,343,361,512,529,625]` | `[37]` / `[37, 79]` | `100p` (`859`) | `+0.0958` / `+4.4653` | `[827]` | `1,584.4d` (`4.34y`) | `+4.37` buffer *(1 more cherry drops `859`!)* |

### 4.2 `k = 21` Track `G_deg2` (`B = 758.3217`, `D₀ = 232,792,560`)

| Floor Regime & Wave 11 PP Suite | Cherries (`--extras`) | Floor Primes (`#`, `p_max`) | Margin | Dropped vs `[]` | 3-GPU `@ 95%` Floor ETA | **Saved vs Baseline (`[41]`)** |
|---|---|---:|---:|---|---:|---:|
| `hybrid_p127` + 0-`841` `[343,512,529,625,729]` | `[]` | `119p` (`881`) | `+3.2000` | — | `5,191.6d` (`14.21y`) | — |
| `hybrid_p127` + 0-`841` `[343,512,529,625,729]` | `[41]` *(closed)* | `118p` (`881`) | `+0.1370` | `[877]` | `4,868.1d` (`13.33y`) | `baseline` (`-323.4d` vs `[]`) |
| **`hybrid_p127` + 0-`841` `[343,512,529,625,729]`** | **`[31, 37, 41]`** | **`117p` (`881`)** | **`+0.4332`** | **`[853, 877]`** | **`4,569.4d` (`12.51y`)** | **`-298.7d` (`-0.82y`, `-6.1%`)** *(replaces `1.25y` `841`!)* |
| `hybrid_p127` + full `[343,512,529,625,729,841]` | `[41]` *(closed)* | `117p` (`881`) | `+0.1229` | `[853]` | `4,569.4d` (`12.51y`) | `baseline` (`-298.7d` vs `[]`) |
| **`hybrid_p127` + full `[343,512,529,625,729,841]`** | **`[31, 37, 41]`** | **`116p` (`859`)** | **`+0.3867`** | **`[853, 881]`** | **`4,292.1d` (`11.75y`)** | **`-277.3d` (`-0.76y`, `-6.1%`)** |
| `safe_p211` + 0-`841` `[343,512,529,625,729]` | `[41]` *(closed)* | `114p` (`983`) | `+0.2031` | `[929]` | `11,712.2d` (`32.07y`) | `baseline` (`-873.7d` vs `[]`) |
| **`safe_p211` + 0-`841` `[343,512,529,625,729]`** | **`[31, 37, 41]`** | **`113p` (`941`)** | **`+0.3574`** | **`[929, 983]`** | **`10,906.9d` (`29.86y`)** | **`-805.3d` (`-2.21y`, `-6.9%`)** *(replaces `1.25y` `841`!)* |
| `safe_p211` + full `[343,512,529,625,729,841]` | `[41]` *(closed)* | `113p` (`941`) | `+0.0471` | `[983]` | `10,906.9d` (`29.86y`) | `baseline` (`-805.4d` vs `[]`) |
| **`safe_p211` + full `[343,512,529,625,729,841]`** | **`[31, 37, 41]`** | **`112p` (`941`)** | **`+0.2818`** | **`[907, 983]`** | **`10,145.0d` (`27.78y`)** | **`-761.9d` (`-2.09y`, `-7.0%`)** |

---

## 5. Ranked Idle-Cluster Closure Queue & Exact `server.py enqueue` Commands

Queue in strict priority order on idle 3-PC cluster time (`cafe-1` + `cafe-2` + `office-1`, `--no-gpu`, pure CPU `tree-pure`) after `k = 19` (`53, 71, 73`):

### Tier A — Immediate High-ROI Queue (`~4–20 hours` combined wall → saves `57–125 days` on `k = 20` and `277–805 days` on `k = 21`!)

1. **Rank #1 — `k = 21, p = 37` (`+3.611` nats, `8/8` fine shards `EMPTY`, exact ETA `~42.5 min` on 3-PC, `5,010×–10,084×` ROI):**
   ```bash
   python3 tools/fleet/server.py enqueue \
     --run-id k21_cherry_p37 \
     --k 21 --n 20 --bound 758.3217 --d 232792560 \
     --engine tree-pure --expect TIGHT --max-e 7 --no-gpu \
     --primes 37 --shards 256
   ```

2. **Rank #2 — `k = 21, p = 31` (`+3.434` nats, `7/8` fine shards `EMPTY`, ETA `> 2.39h` / realistic `~3–6h` on 3-PC, `~500×–2,840×` ROI; pairs with `p = 37` to drop `p_max = 881` or `983`!):**
   ```bash
   python3 tools/fleet/server.py enqueue \
     --run-id k21_cherry_p31 \
     --k 21 --n 20 --bound 758.3217 --d 232792560 \
     --engine tree-pure --expect TIGHT --max-e 7 --no-gpu \
     --primes 31 --shards 256
   ```

3. **Rank #3 — `k = 20, p = 79` (`+4.369` nats, `7/8` single-item shards `EMPTY`, `q0 = 316`, ETA `> 4.57h` / realistic `~6–14h` on 3-PC, `~75×–327×` ROI; pairs with `p = 37` to drop `p_max = 797` or `827`!):**
   *(Uses `--shards 512` so heavy front covers under descending-`s` ordering spread evenly across all 3 PCs via modulo-512 round-robin sharding.)*
   ```bash
   python3 tools/fleet/server.py enqueue \
     --run-id k20_cherry_p79 \
     --k 20 --n 19 --bound 665.1135 --d 232792560 \
     --engine tree-pure --expect TIGHT --max-e 7 --no-gpu \
     --primes 79 --shards 512
   ```

### Tier B — Already-Closed Fast Fleet Proof-Bundle Reproductions (`< 20s` on 3-PC)

4. **`k = 21, p = 41` (`1.4s` 3-PC, already closed `TIGHT` locally in `11.85s` @ 4T, `l1_hash = 0c1f647fd64f93ee5d4880f5cdc38923`):**
   ```bash
   python3 tools/fleet/server.py enqueue \
     --run-id k21_cherry_p41 \
     --k 21 --n 20 --bound 758.3217 --d 232792560 \
     --engine tree-pure --expect TIGHT --max-e 7 --no-gpu \
     --primes 41 --shards 16
   ```
5. **`k = 20, p = 37` (`~19s` 3-PC, already closed `TIGHT` in `34.69s` @ 6T, `l1_hash = 5bd921cc353398720e783bf92407f29d`):**
   ```bash
   python3 tools/fleet/server.py enqueue \
     --run-id k20_cherry_p37 \
     --k 20 --n 19 --bound 665.1135 --d 232792560 \
     --engine tree-pure --expect TIGHT --max-e 7 --no-gpu \
     --primes 37 --shards 16
   ```

### Tier C — Optional Multi-Day Idle Backlog (Only After Tier A + `k = 19` Cherries)

6. **`k = 21, p = 29` (`+3.367` nats, `3/4` fine shards `EMPTY`, ETA `> 4.67d` / realistic `~6–10d` on 3-PC, `≤ 29.5×–59.4×` ROI; useful only if `29² = 841` is omitted and paired with another `~3.5`-nat cherry or bound cut):**
   ```bash
   python3 tools/fleet/server.py enqueue \
     --run-id k21_cherry_p29 \
     --k 21 --n 20 --bound 758.3217 --d 232792560 \
     --engine tree-pure --expect TIGHT --max-e 7 --no-gpu \
     --primes 29 --shards 512
   ```
7. **`k = 20, p = 89` (`+4.489` nats, `1/4` fine shards `EMPTY`, ETA `> 10.4d` on 3-PC CPU, `≤ 3.7×–6.2×` ROI):** **Prefer benchmarking `lr_hybrid --gpu` first** rather than spending 10+ days of CPU time (`p = 89` has `497k` covers where GPU Kernel-2 census dominates CPU `lr_tree_pure`).

---

## 6. Verification & Hygiene Checklist

- `python3 -m py_compile scripts/cherry_k20_k21_probe.py`: **PASS** (Python `3.9.6`, zero `X | Y` unions, zero backslashes in f-strings).
- `ideas/lists/k20_k21_cherry_probe.json`: valid JSON (`31` coarse probes + `9` fine calibrations + `7` ranked queue entries + `7` `lr-wbounds` suites, `100%` `verify_log_bound_cert_sub: PASS`).
- Disjoint file ownership strictly respected: ONLY `scripts/cherry_k20_k21_probe.py`, `ideas/lists/k20_k21_cherry_probe.json`, `ideas/RESULTS_k20_k21_cherry_probe.md` created; zero edits to solver code, Lean files, or `tools/fleet/fleet.db`; zero personal Windows usernames anywhere.
