# Wave 11: 3-GPU PC Cluster Reruns & Regenerated `v2` Proof Bundles (`k = 12, 13, 14`)

**Worker:** `w11-k12-14-cluster`  
**Base commit:** `c5c91d6`  
**Cluster Hardware:** 3 live Windows GPU nodes (`cafe-1`: RTX 5060 Ti 19T, `cafe-2`: RTX 5060 Ti 19T, `office-1`: RTX 3070 Ti 19T) running Wave 6 `LogCDFS` CUDA (`LR_GPU_LOGC=1`, `LR_GPU_FLAGS=1735124037`, `LR_DOM3=1`, `LR_GPU_DBUF_PACE=1`, `LR_SAT_JOINT=0` for `k = 14`).  
**Owned deliverables:**
- `proof_bundles/k12/*` (`k12_wsqrt_track_p`, `lr-proof-bundle-v2`, `NO GAP`, **zero `GenumCaps`**)
- `proof_bundles/k13/*` (`k13_wsqrt_track_g`, `lr-proof-bundle-v2`, `NO GAP`, `296` verified tight survivors)
- `proof_bundles/k14/*` (`k14_wsqrt_track_g_deg2`, `lr-proof-bundle-v2`, `NO GAP`, `G_deg2` sound caps)
- `ideas/RESULTS_w11_k12_14_cluster.md` (this report)

---

## 1. Before-vs-After Cluster Benchmark (`k = 12, 13, 14`)

Previous baseline (`k12_g_v2`, `k13_g_v2`, `k14_g_v2`) ran on 2× RTX 5060 Ti (`cafe-1`, `cafe-2`) with legacy `LR_GPU_FLAGS=2876485` against legacy `StagedCellsWLowG` bounds. Wave 11 (`k12_w10`, `k13_w10`, `k14_w10`) ran sequentially (uncontended per-run wall-clock) across all 3 GPUs (`cafe-1`, `cafe-2`, `office-1`) with `LogCDFS` (`LR_GPU_FLAGS=1735124037`) closing the 100%-sound Wave 10 `StagedCellsWSqrt12/13/14` targets.

| `k` (`n`) | Run ID | Track & Lean Module | `B_target` | Primes (`count`, range) | `ln D` (`margin`) | Shards | Cluster Wall (s) | GPU-Wall Sum (s) | Speedup (Cluster / GPU-Wall) | `l1_covers` / `total_l1_hash` |
|---:|---|---|---:|---|---:|---:|---:|---:|---|---|
| **12 (11)** | `k12_g_v2` (before) | `G` (`StagedCellsWLowG`, legacy) | `173.7268` | `33p` `[67..251]` | `174.0210` (`+0.2942`) | `33` | `7.70 s` | `3.84 s` | — | `4,346,747` / `f55790b1...` |
| **12 (11)** | **`k12_w10` (after)** | **`P` (`StagedCellsWSqrt12`, zero `GenumCaps`)** | **`176.8471`** | **`34p` `[47..251] \ {53,59,61,73,229,241}`** | **`177.8711` (`+1.0240`)** | **`34`** | **`10.64 s`* (`~1.6 s` warm)** | **`13.68 s`* (`3.09 s` on `cafe-1/2`)** | **`-19.5%` warm** (`+1` prime, drops `GenumCaps`!) | `4,347,852` / `ee6456af...` |
| **13 (12)** | `k13_g_v2` (before) | `G` (`StagedCellsWLowG`, legacy) | `214.5499` | `36p` `[179..401]` | `214.5663` (`+0.0164`) | `54` | `22.46 s` | `27.05 s` | — | `2,511,182` / `791ef9bb...` |
| **13 (12)** | **`k13_w10` (after)** | **`G` (`StagedCellsWSqrt13`, `genumCaps12_clean`)** | **`216.5542`** | **`37p` `[157..389] \ {353,367,379,383}`** | **`217.2218` (`+0.6676`)** | **`46`** | **`11.66 s`** | **`20.44 s`** | **`1.93×` cluster / `1.32×` GPU-wall (`-24.4%`)** | `12,591,950` / `0c296940...` |
| **14 (13)** | `k14_g_v2` (before) | `G` (`StagedCellsWLowG`, legacy) | `265.3835` | `46p` `[131..401] \ {379}` | `265.6865` (`+0.3030`) | `91` | `128.92 s` | `217.80 s` | — | `79,954,572` / `518b037f...` |
| **14 (13)** | **`k14_w10` (after)** | **`G_deg2` (`StagedCellsWSqrt14`, `genumCaps13_deg2`)** | **`263.9565`** | **`46p` `[131..401] \ {379}`** | **`265.6865` (`+1.7300`)** | **`91`** | **`81.54 s`** | **`201.97 s`** | **`1.58×` cluster (`-36.8%`) / `1.08×` GPU-wall (`-7.3%`)** | `79,954,572` / **`518b037f...` (bit-exact!)** |
| **Total** | `k12+k13+k14` v2 | Legacy `StagedCellsWLowG` (2 GPUs) | — | `115p` | — | `178` | `159.08 s` | `248.69 s` | — | — |
| **Total** | **`k12+k13+k14` w10** | **Sound Wave 10 `WSqrt12/13/14` (3 GPUs + `LogCDFS`)** | — | **`117p`** | **All `NO GAP`** | **`171`** | **`103.84 s` (`93.3 s` warm)** | **`236.09 s` (`225.5 s` warm)** | **`1.53×` cluster (`1.71×` warm)** | **`0` fail, `0` bad surv** |

*\*Note on `k12_w10`:* `cafe-1` (`17` shards, `1.52 s`) and `cafe-2` (`16` shards, `1.57 s`) finished `33/34` shards in **`3.09 s`** combined GPU-wall (`-19.5%` vs `k12_g_v2`'s `3.84 s`, even after adding `p = 47`). `office-1` (RTX 3070 Ti) incurred a one-time **`10.58 s`** cold CUDA PTX JIT warm-up on its first task (`p = 251`); all subsequent `k13_w10` and `k14_w10` tasks ran warm.

---

## 2. Per-Node Breakdown & `LogCDFS` Parity Analysis

### 2.1 Per-Node Shard & Wall-Time Distribution

| Run ID | `cafe-1` (RTX 5060 Ti) | `cafe-2` (RTX 5060 Ti) | `office-1` (RTX 3070 Ti) | Total Shards (`gpu` / `cpu`) |
|---|---|---|---|---|
| `k12_w10` | `17` shards (`3` GPU), `1.52 s` | `16` shards (`2` GPU), `1.57 s` | `1` shard (`1` GPU), `10.58 s`* | `34` (`6` GPU, `28` CPU) |
| `k13_w10` | `14` shards (`8` GPU), `4.92 s` | `13` shards (`7` GPU), `5.02 s` | `19` shards (`12` GPU), `10.50 s` | `46` (`27` GPU, `19` CPU) |
| `k14_w10` | `33` shards (`24` GPU), `62.00 s` | `30` shards (`23` GPU), `60.57 s` | `28` shards (`22` GPU), `79.39 s` | `91` (`69` GPU, `22` CPU) |

### 2.2 Apples-to-Apples `LogCDFS` Speedup & 128-Bit Hash Parity (`k = 14`)
Because `k14_w10` uses the exact same `46` Knapsack-optimal primes `[131..401] \ {379}` and identical `91`-shard partition (`0:1,330:4,380:8`) as `k14_g_v2`, it provides a direct apples-to-apples benchmark of `LogCDFS` (`LR_GPU_FLAGS=1735124037`) on RTX 5060 Ti + 3-node scaling:
- **Exact 128-bit parity:** `total_l1_covers = 79,954,572` and additive 128-bit `total_l1_hash = 518b037f730b22a61413ab1f51d10efc` match `k14_g_v2` **bit-for-bit across all 46 primes / 91 shards**.
- **Per-shard RTX 5060 Ti (`p ≥ 331`, 56 heavy GPU shards):** `2.490 s/shard` (`139.41 s / 56` in `k14_g_v2`) → **`2.190 s/shard`** (`81.01 s / 37` on `cafe-1`/`cafe-2` in `k14_w10`), a **`1.14×` per-shard speedup** from `LogCDFS` + `LR_GPU_FLAGS=1735124037` alone.
- **3-GPU cluster scaling:** Total `k = 14` wall-clock dropped from `128.92 s` to **`81.54 s`** (**`1.58×` speedup**, `-36.8%`).

### 2.3 Prime-Set Optimization Notes (`lr-wbounds pick-primes`, All `verify_log_bound_cert_sub: PASS`)
- **`k = 12` (`k12_w10`, `B = 176.8471`, `baseLcm = 27720`, `chain = [2,2,3]`, `expect = EMPTY`):**
  - Local probe confirmed `p = 61` and `p = 73` admit non-tight survivors for chain `[2,2,3]`, while `p = 47` is `EMPTY` in `61 ms`.
  - `lr-wbounds pick-primes --k 12 --bound 176.8471 --d 27720 --p-min 47 --exclude 53,59,61,73` selects Knapsack DP `34p [47..251] \ {53,59,61,73,229,241}` (`ln D = 177.8711`, margin `+1.0240`, saving `4.59%` measured / `7.36%` model over consecutive `[47..239]` by dropping `229 ≡ 1 mod 12` for `251 ≡ 11 mod 12`).
  - **Trust upgrade:** Uses **Track `P`** (`LonelyRunner.StagedCellsWSqrt12.tables_11_P_baseLcm_all_ok`, `genum_required = false`), eliminating `GenumCaps` completely for `k = 12`.
- **`k = 13` (`k13_w10`, `B = 216.5542`, `baseLcm = 360360`, `chain = [2,2,2,2]`, `expect = TIGHT`):**
  - Wave 10 `ConcreteQCertsK17.hypTightH_12_ge144` (`∀ Q ≥ 144`) covers all primes `p ≥ 149`.
  - `lr-wbounds pick-primes --k 13 --bound 216.5542 --d 360360 --p-min 157` selects Knapsack DP `37p [157..389] \ {353,367,379,383}` (`ln D = 217.2218`, margin `+0.6676`), which drops the heavy top primes `353, 367, 401` (`-25.0%` GPU nodes, `-24.4%` GPU-wall vs `k13_g_v2`) and matches `LonelyRunner.StagedCellsWSqrt13.primes_12_G_baseLcm_B157` (`lonelyRunnerPosInt_WSqrtHkz_12_G_baseLcm_B157`) **prime-for-prime**.
- **`k = 14` (`k14_w10`, `B = 263.9565`, `baseLcm = 360360`, `chain = [2,2,2,2,7]`, `expect = EMPTY`):**
  - Local probe confirmed `p = 109, 113, 127` timeout (`> 5–15 s`, `> 115M–285M` lifts) for `[2,2,2,2,7]`, establishing `p_min = 131` as the exact floor.
  - `lr-wbounds pick-primes --k 14 --bound 263.9565 --d 360360 --p-min 131` selects Knapsack DP `46p [131..401] \ {379}` (`ln D = 265.6865`, margin **`+1.7300`**, saving `2.80%` over consecutive `[131..389]` by dropping `379 ≡ 1 mod 14` for `401 ≡ 9 mod 14`).
  - Wired to `LonelyRunner.StagedCellsWSqrt14.tables_13_G_deg2_baseLcm_all_ok` (`GenumCapsDeg2Low.genumCaps13_deg2`).

---

## 3. Independent Audit & Bundle Verification Log

Every run passed both an independent `tools/fleet/audit.py --replay-count 3 --ref-cpu` shard audit (from live `fleet.db`) and a full offline + live `--replay 3 --ref-cpu` verification on the exported `lr-proof-bundle-v2` directory (`6/6` distinct `--ref-cpu` shard replays matched bit-exact `l1_hash` per dimension = **`18/18` total `--ref-cpu` matches** across `k = 12, 13, 14`!).

| Bundle | `shasum -a 256 -c SHA256SUMS` | `repro/verify_bundle.py` | `audit.py --ref-cpu` (`3/3`) | `verify_bundle.py --replay 3 --ref-cpu` (`3/3`) | Lean Closure / Axioms |
|---|---|---|---|---|---|
| `proof_bundles/k12` (`k12_wsqrt_track_p`) | **13/13 OK** | **PASS** (`NO GAP`, `lnD=177.871116 >= 176.8471`, `l1=4,347,852`, `survivors=0`) | **3/3 MATCH** (`p=97, 107, 227`) | **3/3 MATCH** (`p=71, 109, 239`) | `39` modules (`StagedCellsWSqrt12`, Track `P`, **zero `GenumCaps`**) |
| `proof_bundles/k13` (`k13_wsqrt_track_g`) | **13/13 OK** | **PASS** (`NO GAP`, `lnD=217.221825 >= 216.5542`, `l1=12,591,950`, **`296` tight survivors verified**) | **3/3 MATCH** (`p=191, 199, 331`) | **3/3 MATCH** (`p=211, 347, 389[1/4]`) | `51` modules (`StagedCellsWSqrt13` + `ConcreteQCertsK17`, `genumCaps12_clean`) |
| `proof_bundles/k14` (`k14_wsqrt_track_g_deg2`) | **13/13 OK** | **PASS** (`NO GAP`, `lnD=265.686529 >= 263.9565`, `l1=79,954,572`, `survivors=0`) | **3/3 MATCH** (`p=197, 229, 367[2/4]`) | **3/3 MATCH** (`p=241, 373[2/4], 401[3/8]`) | `48` modules (`StagedCellsWSqrt14` + `GenumCapsDeg2Low`, `genumCaps13_deg2`) |

### Privacy & Hygiene Verification
- `git status`: strictly owned files only (`proof_bundles/k12/*`, `proof_bundles/k13/*`, `proof_bundles/k14/*`, `ideas/RESULTS_w11_k12_14_cluster.md`); `tools/fleet/fleet.db` untouched and unstaged.
- Personal path / username scan across all 3 bundles and report: **`0` matches** (only `cafe-1`, `cafe-2`, `office-1`).
