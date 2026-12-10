# Wave 11 3-GPU Cluster Re-Benchmark (`k = 12..15`, Track `G`)

**Date:** 2026-12-11  
**Cluster (`HEAD = c1354f6`, `--util-pct 95`):** `cafe-1` (RTX 5060 Ti `sm_120`, 19T) + `cafe-2` (RTX 5060 Ti `sm_120`, 19T) + `office-1` (RTX 3070 Ti `sm_86`, 19T).  
**Deployed Binaries (`0` errors, `0` warnings, CUDA parity tests PASS):** `lr-solver-fast.exe` (`LogCDFS` + Wave 11 even `2^e` + `--inb-prod`), `lr_hybrid.exe` (`sm_120` & `sm_86`, Wave 10 `ConcreteQCertsK12_16`), and `lr_tree_pure.exe` (`x86-64-v3`).

---

## 1. End-to-End Track `G` Comparison (`v2 2-GPU` → `w10 3-GPU` → `w11 3-GPU`)

All `k ≥ 13` rows are **Track `G`** (`WSqrt + HKZ-3 + Deg2`); `k = 12` has `P = G` (`176.8471`, zero `GenumCaps`).

| `k` (`n`) | Track `G` Bound `B` | Prior `v2` (2-GPU, pre-LogC) | Prior `w10` (3-GPU `LogCDFS`, no PP/cherries) | **Wave 11 Full Stack (3-GPU + PP + Cherries + `LogCDFS`)** | **Wall Speedup vs `v2`** | Sub-Run Breakdown (1-Node Sum) |
|---:|---:|---:|---:|---:|---:|---|
| **12** (`11`) | `176.85` (`P=G`) | `7.7s` wall (`3.8s` 1n) | `10.64s` wall (`~1.6s` warm) | **`12.13s` wall** (`19.21s` 1n; `+2.96s` for `125` `2,2,3,5` fix) | queue-bound | `32p [47..239] + [121,125,243,512]`: `19.2s` 1n (`512` `8.8s`, `125` `2.96s`) |
| **13** (`12`) | `216.55` | `22.5s` wall (`27.1s` 1n) | **`11.66s` wall** | **`116.93s` wall** (`171.05s` 1n; **`~10–12s` w/o `p=83`**) | `0.19×` *(10× slower due to `p=83`)* | `main` (`20p + [169,243,512]`): **`19.46s`** · `hyb` (`11p [97..149]`): **`13.22s`** · `tp` (`10p`): **`138.37s`** (`p=83` alone `104.8s` on `office-1`!) |
| **14** (`13`) | `263.96` (`Deg2`) | `128.9s` wall (`217.8s` 1n) | **`81.54s` wall** | **`100.76s` wall** (`274.85s` 1n; `169` rerun `2,2,7`) | `1.28×` vs `v2` (`0.81×` vs `w10`) | `tp` (`4p [19,23,41,53]`): **`6.53s`** · `main` (`42p + [169,243,512]`): `268.32s` (`512` `~60s` + `243` `17.5s` > replaced `[379..401]`) |
| **15** (`14`) | `312.85` (`Deg2`) | `780.4s` (`13.01m`) wall (`1,478.4s` 1n) | — | **`437.79s` (`7.30m`) wall** (`1,230.75s` 1n; **`< 4.0m` w/o `243,512`**) | **`1.78×` vs `v2`** (**`~3.3×`** w/o `243,512`) | `main` (`42p [191..449] + [243,343,512]`): `1,120.6s` (`243` unsharded **`182.4s`**, `512` **`263.6s`**!) · `hyb` (`6p [149..179]`): **`37.2s`** · `tp` (`6p [23..89]`): `72.9s` (`p=73` `44.4s`) |

---

## 2. Key Engineering Findings (Crossover Between Small `k = 12..15` and High `k ≥ 17`)

1. **`LogCDFS` CUDA + `lr_hybrid --gpu` Crush `k = 15` (`13.01m → 7.30m`, and `< 4.0m` Without Heavy PP Gates):**
   - On `k = 15`, all `42` main-floor primes `[191..449] \ {421}` + `p = 343` + `6` `lr_hybrid --gpu` floor primes `[149..179]` took only **`~710s` 1-node sum (`< 4.0m` wall on 3 GPUs = `~3.3×` faster than `k15_g_v2`)**.
   - Adding `3⁵ = 243` (`182.4s` on 1 unsharded task on `cafe-1`) and `2⁹ = 512` (`263.6s` 1-node sum across 8 shards) added **`446s` 1-node sum** — which is MORE than the `~150s` saved by dropping `[457..509]` on `k = 15` because composite `q^e` gates run the legacy CUDA kernel + CPU lifting, whereas ordinary primes run `LogCDFS` CUDA at `20–35M` nodes/s!
2. **Same Crossover Explains `k = 13` and `k = 14`:**
   - At `k = 13`, `k13_w10` (`[157..389]` on 3 GPUs) already finished in **`11.66s`**. Adding CPU `tree-pure` cherries (`p = 83` = `104.8s` on `office-1`, `p = 67` = `21.8s`) dominated the entire run. Keeping only sub-second cherries (`17, 19, 23, 31, 37`) + `hybrid` `[97..149]` (`13.2s` 1-node) finishes `k = 13` in **`~10–12s`**.
   - At `k = 14`, the 4 `tree-pure` cherries (`19, 23, 41, 53`) were a clean win (**`6.53s` 1-node sum!**), while `243 + 512` (`~78s` 1-node) cost slightly more than `[379..401]` (`~50s` on `LogCDFS`), making `k = 14` fastest with `4` cherries + `LogCDFS` (`~60s` wall) and no `243/512`.
3. **Rule of Thumb Going Forward:**
   - **For `k ≤ 15`:** `LogCDFS` CUDA makes top primes so fast (`1–15s`) that **only sub-5s cherries + `lr_hybrid` floor primes** beat top primes; skip `243` and `512` unless benchmarking PP gates.
   - **For `k ≥ 17..21`:** Top primes take hours to years, so **`243, 512, 529, 625`** flip from `< 0.5×` ROI at `k = 14/15` to **`3.7×–68×` ROI** at `k = 18..21`!
4. **Two PP Chain Fixes Caught Immediately:**
   - `k = 12, p = 125` (`5³`) requires `5 ∣ ℓ` (`2,2,3,5` → closed `EMPTY` in **`2.96s`** on `office-1`, `l1_hash = 7ef856cff1ff64dc1179e6a17e62b7d1`).
   - `k = 14, p = 169` (`13²`) requires `14 ∣ ℓ` (`2,2,7` → re-enqueued on `cafe-1`).

---

## 3. Bit-Exact Cross-Platform Parity Verification (Windows CUDA `sm_120`/`sm_86` vs macOS Scalar `--ref-cpu`)

- **CUDA unit tests on `cafe-1` (`HEAD = c1354f6`):**
  - `test_even_pow2_cover_tables_orderly_and_gpu_parity`: **PASS** (`4.79s`)
  - `test_gpu_cpu_exact_parity_nw4_and_nw8`: **PASS** (`7.22s`)
- **Live `audit.py --ref-cpu` replays (Windows `cafe-1`/`cafe-2`/`office-1` vs macOS Apple M5 Max scalar `1T`):**
  - `k12_w11_main`: **`2/2` MATCH** (`p = 109` `cafe-2` `l1 = 627,605`; `p = 227` `cafe-2` `l1 = 1,253`) + `p = 512` `office-1` vs macOS CPU (`EMPTY`, `l1 = 1,085` exact)
  - `k13_w11_main`: **`2/2` MATCH** (`p = 179` `cafe-1` `l1 = 108,906`; `p = 239` `office-1` `l1 = 76,518`)
  - `k13_w11_tp`: **`2/2` MATCH** (`p = 23` `cafe-2` `l1 = 630`; `p = 47` `cafe-2` `l1 = 261`)
  - `k13_w11_hyb`: **`2/2` MATCH** (`p = 103` `cafe-1` `l1 = 96,405`; `p = 137` `cafe-2` `l1 = 691,931`)
  - `k14_w11_tp`: **`2/2` MATCH** (`p = 19` `cafe-2` `l1 = 7,986`; `p = 53` `cafe-1` `l1 = 679`)
  - `k14_w11_main`: **`2/2` MATCH** (`p = 181` `cafe-1` `l1 = 1,578,383`; `p = 277 [0/2]` `cafe-2` `l1 = 9,531`)
  - `k15_w11_tp`: **`MATCH`** (`p = 29` `office-1` `l1 = 148`)
  - **Total verified across all 3 engines (`lr-solver`, `lr_hybrid`, `lr_tree_pure`) & all 3 Windows PCs: `13/13` MATCH (`0` mismatches).**

---

## 4. ROI-Filtered 3-PC Re-Run (`k = 13..15`, Track `G` — `257/257` Shards, `0` Failed, `0` Bad Survivors)

Dropping every cherry prime and PP gate with measured ROI `< 1×` vs `LogCDFS` `p_max` (`k = 13`: dropped `31, 47, 61, 67, 71, 83, 109, 512`; `k = 14`: dropped `169, 243, 512`; `k = 15`: dropped `73, 243, 512`) produced clean new 3-GPU cluster records across `k = 13..15`:

| `k` (`n`) | Track `G` Bound `B` | Prior `v2` *(2-GPU)* | Wave 11 Unpruned *(3-GPU)* | **Wave 11 ROI-Filtered *(3-GPU)*** | **1-Node Sum** *(vs `v2`)* | **Speedup vs `v2`** | Shards (`failed` / `bad`) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| **13** (`12`) | `216.55` | `22.5s` | `116.93s` | **`12.25s` wall** | `21.95s` *(vs `27.1s`)* | **`1.84×`** (`9.5×` vs unpruned) | `42/42` (`0` / `0`) |
| **14** (`13`) | `263.96` | `128.9s` | `100.76s` | **`82.69s` wall** | `223.92s` *(vs `217.8s`)* | **`1.56×`** (`1.22×` vs unpruned) | `86/86` (`0` / `0`) |
| **15** (`14`) | `312.85` | `780.4s` (`13.01m`) | `437.79s` (`7.30m`) | **`296.22s` (`4.94m`) wall** | **`822.68s` (`13.71m`)** *(vs `24.64m`)* | **`2.63×`** (`1.48×` vs unpruned) | `129/129` (`0` / `0`) |

