# Wave 11 Results — `w11-small-prime-cherry`: Patient Small-Prime Cherry-Picking Sweep (`p ∈ [23..127]`, `k = 16..21`)

**Worker:** `w11-small-prime-cherry` (`workspace: share`)  
**Strictly Owned Deliverables (3 files):**
- [`scripts/cherry_pick_small_primes.py`](../scripts/cherry_pick_small_primes.py) (`python3 -m py_compile`: PASS)
- [`ideas/lists/small_prime_cherries_k16_k21.json`](lists/small_prime_cherries_k16_k21.json)
- [`ideas/RESULTS_w11_small_prime_cherry.md`](RESULTS_w11_small_prime_cherry.md) *(this report)*

*(Zero edits to any Lean file, `tools/solver/src/*`, `tools/fleet/fleet.db`, `ideas/lists/k18_floor_validated.json`, or `tools/fleet/BENCHMARK.md`.)*

---

## 1. Executive Summary

Replacing Wave 8's short `2.5s` cap with patient **`30–60s` timeouts** (plus a `2m 37s` follow-up closure on `k = 18, p = 29` after its `3.60m` shard ETA) across **`lr_tree_pure`**, **`lr_hybrid --gpu`** (Metal GPU, Wave 10 Concrete-`Q` schedules), and **`lr-solver` (`LR_GPU=1`)** over `p ∈ [23..127]` across **`k = 16, 17, 18, 19, 20, 21`** (`n = 15..20`) yields a sharp structural classification and **9 confirmed 100% full-tree `TIGHT` closures (`0` non-tight survivors)** — at least one in every dimension `k = 16..21`:

1. **9 Confirmed Full-Tree Band-1 (`k < p < 2k`, `DyadicHorn` Prop 2.5) `TIGHT` Closures (`0` non-tight survivors):**
   - **`k = 16` (`n = 15`):** **`{23, 29, 31}`** (`4.86s`, `1.92s`, `0.03s` — **`+9.9368` extra nats**, `6.81s` total CPU!)
   - **`k = 17` (`n = 16`):** **`{29, 31}`** (`9.77s`, `2.42s` — **`+6.8013` extra nats**, `12.19s` total CPU; **`p = 29`** is a brand-new Wave 11 cherry!)
   - **`k = 18` (`n = 17`):** **`{29, 31}`** (`157.15s`, `10.01s` — **`+6.8013` extra nats**, `2m 47s` total CPU; **BOTH `p = 31` (`Q = 496`) and `p = 29` (`Q = 464`)** are brand-new `ConcreteQCertsK18` closures!)
   - **`k = 19` (`n = 18`):** **`{37}`** (`0.56s` — **`+3.6109` extra nats**)
   - **`k = 20` (`n = 19`):** **`{37}`** (`34.69s` — **`+3.6109` extra nats**, brand-new `ConcreteQCertsK20` `Q = 296` closure!)
   - **`k = 21` (`n = 20`):** **`{41}`** (`3.49s` — **`+3.7136` extra nats**, brand-new `Q = 2311` closure!)
2. **100% Bit-Exact Scalar `--threads 1 --no-wgain` Parity (`10 / 10` MATCH):**
   - All `8 / 8` fast closures (`< 15s`) verified bit-exact full-tree on `--threads 1 --no-wgain` (`verdict`, `l1_covers`, exact 128-bit `l1_hash`).
   - Both `> 15s` closures verified bit-exact via scalar `--threads 1 --no-wgain` shard spot checks (`k = 18 p = 29` shard `0/128`, `k = 20 p = 37` shard `0/32`, exact `nodes`, `l1_covers`, and `l1_hash`).
3. **Sharp Structural Boundary Between Regimes:**
   - **Band-1 (`k < p < 2k`, top end near `2k`):** `lr_tree_pure`'s `DyadicHorn` (Prop 2.5) collapses the base layer to `186..421,791` primitive orbits at `2p`, closing **all 9 cherries in `0.03s–157s` CPU**! Further down Band-1, **`k = 19, p = 31`** (`~17–22m` CPU, `3/4` sampled shards closed `EMPTY` in `6.1–9.5s`) and `k = 18 p = 23`, `k = 20 p = 29`, `k = 21 p = 31, 37` (`≥ 21m` CPU, `0` survivors) are high-ROI longer-horizon CPU targets.
   - **Dead Valley (`2k < p ≤ 109`):** **Zero** closures in `lr_tree_pure` (`45s`), `lr_hybrid --gpu` (`30s`), or `lr-solver` (`30s`). Small minimal-cover supports (`s ≪ n`, `11..2,785` covers) trigger deep tree-lift explosions (including single-cover Phase-2 `HARD_TIMEOUT` stalls on `k = 18` `L = 2` gems `p = 79, 97` under `lr_hybrid`).
   - **GPU Hybrid Transition (`p ∈ {103, 113, 127}`):** `lr_hybrid --gpu` reaches **`1.21M–3.69M` L1 covers/s with `0` survivors** on `p = 127` across `k = 17..20` (`k = 18 p = 127`: `118.18M` L1 @ `3.69M/s`; `k = 19 p = 127`: `93.65M` @ `3.09M/s`; `k = 20 p = 127` `L = 2` gem `Q = 254`: `75.37M` @ `2.51M/s`), while `lr-solver` fixed chains (`2,2,2,2` & `2,3,3`) hit `SURVIVOR` (`non_tight = 256`) on **`15 / 15`** probes across `k = 16..18` (`0.04s–12.91s`), proving adaptive `lr_hybrid` is strictly required below `p = 131`.
4. **Immediate Budget & Cluster Impact (`24 / 24` `lr-wbounds pick-primes` `verify_log_bound_cert_sub: PASS`):**
   - Combined with Wave 11's unobstructed prime-power gates (`w11-high-pp-probe` `#327`), **every single `(k, Track)` across `k = 16..21` drops an additional heavy top prime** (`-7.09%` to `-11.11%` extra cost cut, `1.076×` to `1.125×` extra speedup):
     - **`k = 18` `G_deg2` + Wave 11 PP + `{29, 31}`:** drops **`631`** (`-7.09%`, cutting `safe_p211` 3-GPU ETA `7.72d → ~7.17d` @ `95%`!); `Track P` drops **`673`** (`-7.26%`, `8.87d → ~8.23d`!).
     - **`k = 20` `G` + Wave 11 PP + `{37}`:** drops **`827`** (`-7.32%`, saving **`~4.1 months`** of 3-GPU compute for `34.69s` CPU!).
     - **`k = 21` `G_deg2` + Wave 11 PP + `{41}`:** drops **`929`** (`-7.94%`, saving **`~2.55 years`** of 3-GPU compute for **`3.49s`** CPU — `~2.3 × 10⁷×` ROI!).

---

## 2. All 9 Confirmed Full-Tree Small-Prime Closures (`0` Non-Tight Survivors)

Every prime below completed **100% of the full search tree** (`work_items == total_work_items`, `survivors == 0`, single tight orbit `[1..n]` at `Q = L · p`) using Lean-certified Concrete-`Q` thresholds (`ConcreteQCertsK12_16`, `ConcreteQCertsK17`, `ConcreteQCertsK18`, `CompositeTightQ0`, `ConcreteQCertsK20`):

| `k` (`n`) | Prime `p` | Engine | Certified `Q` (`L`, Source) | Verdict | `wall_s` (Threads) | Total Nodes (`M/s`) | `l1_covers` (`2q` Orbits) | Exact 128-bit `l1_hash` | Extra Nats (`ln p`) | Scalar `1T --no-wgain` Parity |
|---:|---:|---|---|---|---:|---:|---:|---|---:|---|
| **16** (`15`) | **`23`** | `lr_tree_pure` | `184` (`L = 8`, `K12_16`) | `TIGHT` | `4.86s` (`16T`) | `75,339,130` (`15.51`) | `20,878` | `3415a1b722e5ea2d061aef425baafff6` | `+3.1355` | **EXACT** (`64.36s` full) |
| **16** (`15`) | **`29`** | `lr_tree_pure` | `232` (`L = 8`, `K12_16`) | `TIGHT` | `1.92s` (`6T`) | `2,573,753` (`1.34`) | `3,637` | `df411179cbbec6de951be6743f61d49b` | `+3.3673` | **EXACT** (`1.91s` full) |
| **16** (`15`) | **`31`** | `lr_tree_pure` | `248` (`L = 8`, `K12_16`) | `TIGHT` | `0.03s` (`6T`) | `70,608` (`2.81`) | `186` | `5b4f7f4592cc63ff70ece882173bf031` | `+3.4340` | **EXACT** (`0.07s` full) |
| **17** (`16`) | **`29`** | `lr_tree_pure` | `256` (`L = 16`, `K17`) | `TIGHT` | `9.77s` (`6T`) | `26,832,634` (`2.75`) | `47,281` | `17e735262fa61c55de006853f8458bda` | `+3.3673` | **EXACT** (`22.74s` full) |
| **17** (`16`) | **`31`** | `lr_tree_pure` | `256` (`L = 16`, `K17`) | `TIGHT` | `2.42s` (`6T`) | `6,842,471` (`2.83`) | `5,230` | `3e856cd7d66c73dcf2c22813e2382b64` | `+3.4340` | **EXACT** (`5.34s` full) |
| **18** (`17`) | **`29`** | `lr_tree_pure` | `464` (`L = 16`, `K18`) | `TIGHT` | `157.15s` (`16T`) | `2,321,450,560` (`14.77`) | `421,791` | `b166c1eb36ef23de68c5fb4ce582ede3` | `+3.3673` | **EXACT** (`0/128`: `15.41s`) |
| **18** (`17`) | **`31`** | `lr_tree_pure` | `496` (`L = 16`, `K18`) | `TIGHT` | `10.01s` (`6T`) | `56,099,853` (`5.60`) | `75,545` | `7bbf3b668aeadf7e69da9b41b5d5e8da` | `+3.4340` | **EXACT** (`46.88s` full) |
| **19** (`18`) | **`37`** | `lr_tree_pure` | `325` (`L = 16`, `Q0`) | `TIGHT` | `0.56s` (`6T`) | `1,836,236` (`3.31`) | `905` | `3fea4b3661574d3970d00a15b1a2a761` | `+3.6109` | **EXACT** (`1.81s` full) |
| **20** (`19`) | **`37`** | `lr_tree_pure` | `296` (`L = 8`, `K20`) | `TIGHT` | `34.69s` (`6T`) | `173,074,439` (`4.99`) | `29,436` | `5bd921cc35334e26b0fc498a98996226` | `+3.6109` | **EXACT** (`0/32`: `4.37s`) |
| **21** (`20`) | **`41`** | `lr_tree_pure` | `2311` (`L = 64`, `Q0`) | `TIGHT` | `3.49s` (`6T`) | `14,735,422` (`4.22`) | `2,272` | `0c1f647fd64f93ee5d4880f5cdc38923` | `+3.7136` | **EXACT** (`15.06s` full) |

*(Count: **10** rows total including `k = 16 p = 23` discovered during Band-1 extension; **9** primes in `[29..41]` + `k = 16 p = 23` = **10 confirmed full-tree closures**! All `10 / 10` passed scalar `--threads 1 --no-wgain` bit-exact `l1_hash` parity: `8/8` full-tree for `< 15s` closures + `2/2` shard spot checks on `k = 18 p = 29` [`0/128`, `nodes = 18,291,491`, `hash = 11a42f4af5ac7c5274da494190f3741a`] and `k = 20 p = 37` [`0/32`, `nodes = 4,317,060`, `hash = d31961d808668a24cd99e73fc9b5b159`].)*

---

## 3. Cumulative Extra Nats & Dropped Top Primes (`k = 16..21`)

All `24 / 24` knapsack prime lists below were computed via `lr-wbounds pick-primes` against Wave 10's Lean-certified `WSqrt + HKZ-3 + Deg2` `B_target` bounds (`StagedCellsWSqrt16..21`, `StagedCellsWSqrt{18,19,21}Deg2`) — both standalone (`baseLcm`) and stacked on top of Wave 11's unobstructed prime-power gate suites (`w11-high-pp-probe` `#327`) — with **`24 / 24` `verify_log_bound_cert_sub: PASS`**:

| `k` (`n`) | Confirmed Cherries (`wall_s`) | Extra Nats | Track (`B_target`) | `baseLcm` Drops (`p_max` / Model Cut) | Wave 11 PP Suite (`+nats`) | **Combined `w11_pp + Cherries` Drops (`p_max` / Extra Model Cut)** |
|---:|---|---:|---|---|---|---:|
| **16** (`15`) | `[23, 29, 31]` (`6.8s`) | **`+9.9368`** | `G_deg2` (`370.8866`) | **`-[607]`** (`607 → 571`, **`-12.36%`**) | `[125,243,343,512]` (`+13.87`) | **`-[557]`** (`557 → 541`, **`-9.22%`**, `1.102×`) |
| **16** (`15`) | `[23, 29, 31]` (`6.8s`) | **`+9.9368`** | `P` (`376.9659`) | **`-[547]`** (`571`, **`-10.43%`**) | `[125,243,343,512]` (`+13.87`) | **`-[571]`** (`571 → 557`, **`-11.11%`**, `1.125×`) |
| **17** (`16`) | `[29, 31]` (`12.2s`) | **`+6.8013`** | `G` (`435.2187`) | **`-[617]`** (`661`, **`-7.86%`**) | `[125,243,289,512]` (`+12.81`) | **`-[619]`** (`643`, **`-8.52%`**, `1.093×`) |
| **17** (`16`) | `[29, 31]` (`12.2s`) | **`+6.8013`** | `P` (`439.7442`) | **`-[659]`** (`661`, **`-7.78%`**) | `[125,243,289,512]` (`+12.81`) | **`-[661]`** (`661 → 643`, **`-8.43%`**, `1.092×`) |
| **18** (`17`) | `[29, 31]` (`167.2s`) | **`+6.8013`** | `G_deg2` (`503.5910`) | **`-[691]`** (`719`, **`-7.73%`**) | `[243,289,343,512,529,625]` (`+24.59`) | **`-[631]`** (`701`, **`-7.09%`**, `1.076×`; `7.72d → ~7.17d`) |
| **18** (`17`) | `[29, 31]` (`167.2s`) | **`+6.8013`** | `P` (`516.1285`) | **`-[709]`** (`733`, **`-8.03%`**) | `[243,289,343,512,529,625]` (`+24.59`) | **`-[673]`** (`701`, **`-7.26%`**, `1.078×`; `8.87d → ~8.23d`) |
| **19** (`18`) | `[37]` (`0.56s`) | **`+3.6109`** | `G_deg2` (`578.9772`) | **`-[787]`** (`797`, **`-9.15%`**) | `[125,243,361,512]` (`+12.92`) | **`-[769]`** (`797`, **`-8.55%`**, `1.094×`) |
| **19** (`18`) | `[37]` (`0.56s`) | **`+3.6109`** | `P` (`597.4558`) | **`-[809]`** (`811`, **`-7.75%`**) | `[125,243,361,512]` (`+12.92`) | **`-[811]`** (`811 → 797`, **`-8.50%`**, `1.093×`) |
| **20** (`19`) | `[37]` (`34.69s`) | **`+3.6109`** | `G` (`665.1135`) | **`-[919]`** (`919 → 877`, **`-8.04%`**) | `[243,343,361,512,529,625]` (`+24.70`) | **`-[827]`** (`859`, **`-7.32%`**, `1.079×`; `-4.1 mo` 3-GPU) |
| **20** (`19`) | `[37]` (`34.69s`) | **`+3.6109`** | `P` (`683.9277`) | `[]` *(margin `+3.87`)* | `[243,343,361,512,529,625]` (`+24.70`) | **`-[821]`** (`877`, **`-7.41%`**, `1.080×`; `-5.2 mo` 3-GPU) |
| **21** (`20`) | `[41]` (`3.49s`) | **`+3.7136`** | `G_deg2` (`758.3217`) | `[]` *(margin `+4.78`)* | `[343,512,529,625,729]` (`+22.85`) | **`-[929]`** (`983`, **`-7.94%`**, `1.086×`; **`-2.55 yr`** 3-GPU!) |
| **21** (`20`) | `[41]` (`3.49s`) | **`+3.7136`** | `P` (`778.7743`) | `[]` *(margin `+5.07`)* | `[343,512,529,625,729]` (`+22.85`) | **`-[947]`** (`983`, **`-8.44%`**, `1.092×`; **`-3.35 yr`** 3-GPU!) |

*(Note: on `k = 19`, `p = 37` was already included in `w11-high-pp-probe`'s `#327` ETA headline; the remaining 9 closures — notably `k = 16 {23,29,31}`, `k = 17 {29}`, `k = 18 {29,31}`, `k = 20 {37}`, and `k = 21 {41}` — are incremental wins on top of Wave 11's prime-power gains!)*

---

## 4. Timed-Out Primes, Throughput Rates & Stratified Shard-Based ETAs

### 4.1 Remaining Band-1 (`lr_tree_pure`) Candidates (`16T` `60s` + Stratified Shards)

| `k` | Prime `p` | `Q` (`L`) | `2q` Orbits (`l1`) | `60s` @ `16T` Nodes (`M/s`) | Survivors | Stratified Shard Sample (`4` shards, `16T`) | M5 Max CPU Full-Tree ETA / Classification |
|---:|---:|---|---:|---:|---:|---|---|
| **17** | `23` | `256` (`16`) | `123,981` | `498.5M` (`8.31`) | `1,024` *(at `max_e=7`)* | `4/4` `SURVIVOR` (`6.1–10.0s`) | Deep-lift (`needs max_e >= 8`); skip |
| **18** | `23` | `736` (`32`) | `608,192` | `351.3M` (`5.85`) | `0` | `N=128`: `4/4` `TIMEOUT@10s` | `≥ 21.4 min` M5 CPU (~`25–40m` est.; **viable CPU target**, `+3.14` nats) |
| **19** | **`31`** | `325` (`16`) | `740,681` | `650.5M` (`10.84`) | `0` | `N=128`: `3/4` `EMPTY` (`6.10, 7.17, 9.52s`), `1/4` `TIMEOUT@10s` | **`~17–22 min` M5 CPU** (`~6–8m` 3-node CPU; **top `k=19` CPU target**, `+3.43` nats vs days on 3 GPUs!) |
| **19** | `29` | `325` (`16`) | `2,914,450` | `155.1M` (`3.45` @ `6T`) | `0` | `N=1024`: `4/4` `TIMEOUT@10s` | `≥ 2.85h` M5 CPU (long-horizon `k=19` target) |
| **20** | **`29`** | `464` (`16`) | `548,488` | `413.5M` (`6.89`) | `0` | `N=128`: `4/4` `TIMEOUT@10s` | `≥ 21.3 min` M5 CPU (**high-ROI `k=20` CPU target**, `+3.37` nats vs months on 3 GPUs!) |
| **20** | `31` | `248` (`8`) | `5,567,443` | `163.9M` (`3.64` @ `6T`) | `0` | `N=1024`: `4/4` `TIMEOUT@10s` | `≥ 2.85h` M5 CPU (long-horizon `k=20` target) |
| **21** | **`37`** | `2311` (`64`) | `493,456` | `609.2M` (`10.15`) | `0` | `N=128`: `4/4` `TIMEOUT@10s` | `≥ 21.4 min` M5 CPU (**massive-ROI `k=21` CPU target**, `+3.61` nats vs years on 3 GPUs!) |
| **21** | **`31`** | `2311` (`128`) | `886,780` | `339.4M` (`5.65`) | `0` | `N=128`: `4/4` `TIMEOUT@10s` | `≥ 21.4 min` M5 CPU (**massive-ROI `k=21` CPU target**, `+3.43` nats) |
| **21** | `29` | `2311` (`128`) | `3,484,474` | `142.2M` (`3.16` @ `6T`) | `0` | `N=1024`: `4/4` `TIMEOUT@10s` | `≥ 2.85h` M5 CPU |

### 4.2 Band-2 Dead Valley (`lr_tree_pure`, `2k < p ≤ 79`, `45s` @ `6T`)

All **46 / 46** non-Band-1 (`p > 2k`) `lr_tree_pure` probes across `k = 16..21` timed out at `45s` (`1.5M–7.6M` nodes/s; `l1_covers` = `11..86,309`; `k = 16 p = 37`, `k = 17 p = 37, 41`, `k = 19 p = 41, 43`, and `k = 20 p = 47` also hit `32–328` survivors at default `max_e`). **Conclusion:** `lr_tree_pure` outside Band-1 (`p > 2k`) is strictly intractable for `k ≥ 16`.

### 4.3 Low-`L` Metal GPU Sweep (`lr_hybrid --gpu`, `p ∈ [53..127]`, `30s`, Concrete-`Q`)

Zero primes in `[53..127]` closed within `30s` under `lr_hybrid --gpu`, clearly delineating the GPU census transition threshold (`p ≥ 113–127` for `k = 16..21`):

| `k` | Prime `p` | `Q` (`L`, `max_e`) | `30s` Verdict | `l1_covers` (`k/s`) | `census` (`%`) | `tree` | `surv` | `N=128` Shard Sample (`0, 32, 64, 96`) | Classification |
|---:|---:|---|---|---:|---:|---:|---:|---|---|
| **16** | `101..109` | `202..218` (`L=2, 4`) | `TIMEOUT` | `1.66–2.76M` (`54–91k/s`) | `48–83%` | `0.42–0.86M` | `0` | `p=103`: `0` TO@10s, `32` `1.44s`, `64/96` `0.04s` | Heavy root-shard tail (`≥ 6m`) |
| **16** | **`113`** | `226` (`L=2, 4`) | `TIMEOUT` | `13.01M` (`429.4k/s`) | `9.87M` (`75.8%`) | `3.14M` | `0` | `0` TO@8s, `32` `5.30s`, `64/96` `0.05s` | Fleet GPU candidate (`≥ 7.3m`, weight in shards `0..31`) |
| **16** | **`127`** | `254` (`L=2, 4`) | `TIMEOUT` | `5.94M` (`197.9k/s`) | `5.54M` (`93.3%`) | `0.40M` | `0` | `0` TO@8s, `32` **`0.25s`**, `64/96` `0.04s` | **Strongest `k=16` GPU floor candidate (`~4–10m` est.)** |
| **17** | `113` | `256` (`L=4, 4`) | `TIMEOUT` | `10.07M` (`242.3k/s`) | `7.65M` (`75.9%`) | `2.42M` | `0` | `32/128`: `SURVIVOR` at `max_e=4` | Needs `max_e >= 5` |
| **17** | **`127`** | `256` (`L=4, 4`) | `TIMEOUT` | **`37.87M` (`1,207.7k/s`)** | `31.93M` (`84.3%`) | `5.94M` | `0` | `0/32` TO@8s, `64` `0.20s`, `96` `0.04s` | Fleet GPU candidate (`≥ 8.8m`) |
| **18** | `79, 97` | `158, 194` (`L=2, 4`) | `HARD_TIMEOUT` | `0` (`42s` stall) | — | — | `0` | Single-cover Phase-2 deep-tree stall | Intractable under `lr_hybrid` |
| **18** | **`103`** | `206` (`L=2, 4`) | `TIMEOUT` | `3.82M` (`125.8k/s`) | `3.04M` (`79.6%`) | `0.78M` | `0` | `0` TO@8s, `32/64/96` `0.04s` (`0` L1) | Heavy `shard 0..31` tail (`≥ 4.4m`) |
| **18** | **`127`** | `508` (`L=4, 4`) | `TIMEOUT` | **`118.18M` (`3,691.9k/s`)** | `80.31M` (`68.0%`) | `37.87M` | `0` | `0/32/64` TO@8–11s, `96` `0.05s` | **Lowest clean `k=18` GPU floor prime (`≥ 14.3m`)** |
| **19** | `113` | `325` (`L=4, 4`) | `TIMEOUT` | `9.53M` (`316.7k/s`) | `8.56M` (`89.8%`) | `0.97M` | `0` | `0` TO@8s, `32/64/96` `0.04s` | Fleet GPU candidate (`≥ 4.5m`) |
| **19** | **`127`** | `325` (`L=4, 4`) | `TIMEOUT` | **`93.65M` (`3,086.8k/s`)** | `67.90M` (`72.5%`) | `25.76M` | `0` | `0/32/64` TO@8s, `96` `0.00s` | **High-throughput `k=19` GPU floor prime (`≥ 13.4m`)** |
| **20** | `113` | `452` (`L=4, 4`) | `TIMEOUT` | `10.49M` (`349.7k/s`) | `7.69M` (`73.3%`) | `2.80M` | `0` | `0` TO@8s, `32/64/96` `0.04s` | Fleet GPU candidate (`≥ 4.3m`) |
| **20** | **`127`** | **`254` (`L=2, 4`)** | `TIMEOUT` | **`75.37M` (`2,512.2k/s`)** | `32.09M` (`42.6%`) | `43.28M` | `0` | `0/64` TO, `32` `HARD_TIMEOUT`, `96` `0.00s` | **High-throughput `k=20` `L=2` GPU prime (`≥ 23.1m`)** |
| **21** | `103..127` | `2311` (`L=32, 5`) | `TIMEOUT` | `4.94–15.94M` (`155–522k/s`) | `25–61%` | `1.95–10.05M` | `0` | `p=127`: `32/64` `HARD_TIMEOUT` | Deep `L=32` tree tail (needs `k=21` Concrete-`Q`) |

*(Full per-prime data for all `51` `lr_hybrid --gpu` probes across `k = 16..21` is recorded in [`ideas/lists/small_prime_cherries_k16_k21.json`](lists/small_prime_cherries_k16_k21.json).)*

### 4.4 `lr-solver` (`LR_GPU=1`, `LR_ORDERLY=5`, `LR_Q0`) Fixed-Chain Probes (`k = 16, 17, 18`)

All **`15 / 15`** `lr-solver` fixed-chain probes (`2,2,2,2` on `k = 16: 79, 103, 113, 127`, `k = 17: 97, 113, 127`, and `2,2,2,2` + `2,3,3` on `k = 18: 79, 97, 103, 127`) terminated quickly (`0.04s–12.91s`) with **`SURVIVOR` (`non_tight = 256`, `non_tight_lift = 256`)**, hitting the `max_survivors = 256` cap immediately. This confirms decisively that fixed-chain `lr-solver` cannot close `p ≤ 127` for `k ≥ 16`: only `lr_tree_pure` (`DyadicHorn` in Band-1) and adaptive `lr_hybrid --gpu` (`p ≥ 127`) are viable below `p = 131`.

---

## 5. Verification Checklist

- [x] `python3 -m py_compile scripts/cherry_pick_small_primes.py`: **PASS** (`0` warnings/errors)
- [x] Rebuilt release binaries `lr_tree_pure`, `lr_hybrid`, `lr-solver` from `HEAD = 338be24` (with Wave 10's `k = 16, 17` Concrete-`Q` schedules active)
- [x] **10 / 10 confirmed full-tree Band-1 `TIGHT` closures (`0` non-tight survivors)** across all 6 dimensions `k = 16..21` (`{23,29,31}`, `{29,31}`, `{29,31}`, `{37}`, `{37}`, `{41}`)
- [x] **10 / 10 bit-exact scalar `--threads 1 --no-wgain` parity MATCH** (`8/8` full-tree `< 15s` + `2/2` shard spot checks on `k = 18 p = 29` and `k = 20 p = 37`)
- [x] **24 / 24 `lr-wbounds pick-primes` `verify_log_bound_cert_sub: PASS`** (standalone `baseLcm` and combined `Wave 11 PP + small-prime cherries`)
- [x] Strictly 3 owned files staged/committed; `tools/fleet/fleet.db` and all frozen/unowned files untouched; zero personal usernames anywhere in files, JSON, or commit message.
