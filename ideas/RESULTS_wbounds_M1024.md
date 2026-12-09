# W-Sliced Geometry Tightening (`k = 14..21`, `M = 2048`, `Q = 256`, & `k = 21` Gap Closure)

All headline bounds, prime drops, and search-cost savings below are strictly on **`baseLcm`** (`sound ∀ s < j`, zero reliance on `D_forced`, zero `W*` conjecture, zero `hcoloop`). All Lean proofs use pure-kernel `decide +kernel`, `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` new `native_decide`, and axioms strictly within `[propext, Classical.choice, Quot.sound]`.

---

## 1. Executive Summary

1. **Closed `k = 21`'s `+0.55` nat gap to its `R++` floor:**
   - Root cause in `tools/wbounds/src/staged_w.rs`: `step_shifts_pdd` previously throttled the `PD` class closure check using `B_target` instead of `min_log_n = min log(D * N_Q)` across the prime lists covering `B_target`, whereas Lean's `PddWaste.checkPDWitnessCellSharpPddQ` already checks directly against `D * N_Q` (while `Dmax` continues to use `B_target`).
   - Separating `pd_tgt = min_log_n - 0.002` from `dmax_tgt = B_target` breaks the `st 3 → st 4` Stage-2 pinch point (`W_lo = 1/2`, cell `(6, 8, D = 5049)`) cleanly:
     - At `(M = 512, Q = 128)`: `k = 21 G/baseLcm` drops **`781.7276 → 781.1932`** (`B_scen = 781.1900`, gap `+0.0151` to `rppW = 781.1781`, **`Δ = -0.5344` nats**).
     - Combined with `(M = 2048, Q = 256)`: `k = 21 G/baseLcm` drops **`781.7276 → 780.7272`** (`B_scen = 780.7262`, gap `+0.0100` to `rppW = 780.7172`, **`Δ = -1.0004` nats**).
2. **Dyadic coarse-to-fine kernel checker (`RppWSlice.rppPassTableFastWQD`):**
   - Added a verified coarse-to-fine dyadic block checker (`checkPhiBlockDyadic` / `withinRppWNatQDyadic` / `rppPassTableFastWQD_sound`, `M ≤ 65536`) to `LonelyRunner/Sieve/RppWSlice.lean` (100% backwards-compatible with existing `rppPassTableFastWQ`).
   - Cut full-slice `n = 20, W_hi = 7/2` (`170` rows) `M = 2048, Q = 256` `decide +kernel` runtime from **`50.93s` → `7.09s`** (and `~1.6s` excluding `import` startup — a **>25×** kernel evaluation speedup), allowing all five `BudgetTablesW16..20.lean` modules (`137` slices, `18,010` rows at `M = 2048, Q = 256`) to compile cleanly in ~4 minutes total.
3. **10,000× Rust `rpp-w` exact precomputation speedup:**
   - Replaced the naive 4-nested `Q128` loop in `tools/wbounds/src/rpp_w.rs` with overflow-safe (`u128` + `BigUint` fallback) per-`k` precomputation (`precompute_rpp_rad_w_exact`), cutting all 581 fine-`W` slices across `n = 13..20` from `>5.5 CPU-min` to **`0.04s`** (`M = 512`) / **`0.07s`** (`M = 2048`) / **`0.13s`** (`M = 4096`), verified 100% bit-for-bit identical against all 168 pre-existing `BudgetTablesW*.lean` slices (`n = 13..20`) and a new unit test (`test_fast_exact_rpp_matches_naive`).
4. **Phase B Materialization (`k = 17..21` at `M = 2048, Q = 256`; `k = 7..16` untouched at `M = 512, Q = 128`):**
   - `k = 17` Track `P` (`p > 17`) drops top consecutive prime **`{467}`** (`84 [..467] → 83 [..463]`, **`-10.13% .. -11.43%`** under `∑ p^α`); `k = 18 P` (`p ≥ 163`) & `G` (`p > 18`) and `k = 19 P` (`p ≥ 331`) each drop 1 Knapsack prime (`86→85`, `94→93`, `93→92`); `k = 19 G_SetII` (`p ≥ 331`) drops top consecutive prime **`{919}`** (`91 [..919] → 90 [..911]`, **`-7.02% .. -8.13%`** under `∑ p^α`, `Silver_Q18` margin `+22.45` nats); `k = 21 G` drops **`-1.0004` nats** to **`780.7272`**.

---

## 2. Phase A Probe Table (`k = 14..21`, `baseLcm`, Sound `∀ s < j`)

All probe values below use exact Lean `SchurShapeWCerts` (`4,207` entries) and `RelationCaps` (`scCap13..20`) tables (`lr-wbounds build-w* --probe --base-only`).

| `k` (`n`) | Track | `B_old` (`M512,Q128`) | `M1024,Q128` | `M2048,Q128` | `M512,Q256` | `M1024,Q256` | `M2048,Q256` (`rppW`) | `M4096,Q256` (`rppW`) | Gate Decision |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| 14 (13) | `G` | `265.3735` | `265.3323` | `265.3148` | `265.2326` | `265.2059` | `265.2001` | `265.1598` | **NO-GO** (`-0.16`, 0 drops) |
| 14 (13) | `P` | `274.5307` | `274.5257` | `274.5257` | `274.4997` | `274.4997` | `274.4997` (`272.04`) | `274.4997` (`272.02`) | **NO-GO** (`-0.02`, 0 drops) |
| 15 (14) | `G` | `314.3562` | `314.2800` | `314.2594` | `314.3002` | `314.2377` | `314.2164` | `314.2164` | **NO-GO** (`-0.13`, 0 drops) |
| 15 (14) | `P` | `333.0436` | `333.0335` | `333.0335` | `333.0060` | `333.0060` | `333.0060` (`330.05`) | `333.0060` (`330.04`) | **NO-GO** (`-0.03`, 0 drops) |
| 16 (15) | `G` | `375.3093` | `375.2660` | `375.2660` | `375.2420` | `375.2300` | `375.2105` | `375.1889` | **NO-GO** (`-0.09`, 0 drops) |
| 16 (15) | `P` | `386.2614` | `386.2243` | `386.2243` | `386.1903` | `386.1760` | `386.1664` | `386.1664` | **NO-GO** (`-0.08`, 0 drops) |
| **17 (16)** | **`P`** | `447.0382` | `446.8480` | `446.8268` | `446.8883` | `446.7832` | **`446.7725`** | `446.7605` | **GO** (`{467}` dropped!) |
| 17 (16) | `G` | `441.3507` | `441.2887` | `441.2529` | `441.1920` | `441.1517` | `441.1470` | `441.1175` | Bundled in `W17` (`-0.18`) |
| **18 (17)** | **`P`** | `523.0505` | `522.9292` | `522.7749` | `522.8721` | `522.8023` | **`522.7309`** | `522.7220` | **GO** (`-0.30`, Knap `86→85`) |
| **18 (17)** | **`G`** | `512.6635` | `512.5494` | `512.4905` | `512.4952` | `512.4307` | **`512.3770`** | `512.3688` | **GO** (Knap `p>18` `94→93`) |
| **19 (18)** | **`P`** | `607.9078` | `607.8558` | `607.8263` | `607.7116` | `607.6928` | **`607.6825`** | `607.6548` | **GO** (Knap `p≥331` `93→92`) |
| 19 (18) | `G_SetI` | `599.6216` | `599.6115` | `599.6115` | `599.4430` | `599.4430` | `599.4430` (`599.21`) | `599.4430` (`599.21`) | Bundled in `W19` (`-0.17`) |
| **19 (18)** | **`G_SetII`** | `593.1826` | `593.0040` | `592.9835` | `592.9824` | `592.8472` | **`592.8370`** | `592.8370` | **GO** (`-0.34`, `{919}` dropped!) |
| 20 (19) | `P` | `706.2535` | `706.2434` | `706.2434` | `706.0642` | `706.0642` | `706.0642` (`701.19`) | `706.0642` (`701.19`) | Bundled in `W20` (`-0.18`) |
| 20 (19) | `G` | `681.0533` | `681.0076` | `680.9609` | `680.9842` | `680.9842` | `680.9609` | `680.7948` | Bundled in `W20` (`-0.08`) |
| 21 (20) | `P` | `815.3228` | `815.3078` | `815.3078` | `815.2710` | `815.2710` | `815.2710` (`804.10`) | `815.2710` (`804.07`) | Bundled in `W21` (`-0.04`) |
| **21 (20)** | **`G`** | `781.7276` | `781.1932`* | `780.98`* | `780.96`* | `780.93`* | **`780.7172`** | `780.6931` | **STRONG GO** (`-1.00`, gap closed!) |

*\*With `min_log_n` `PD`-threshold gap closure; without it, `k = 21 G` stalled at `781.7175` (`Q=128`) / `781.5063` (`Q=256`).*

Note: `(M = 4096, Q = 256)` adds `< 0.03` nats everywhere except `k = 20 G` (`-0.17` nats, `0` dropped primes), making `(M = 2048, Q = 256)` the clean Pareto knee.

---

## 3. Exact Materialized Lean Bounds (`k = 17..21`, `M = 2048`, `Q = 256`, `baseLcm`)

| `k` (`n`) | Track | `B_old` (`M512,Q128`) | **`B_new` (`M2048,Q256`)** | `B_scen` | `R++` floor | Gap | `ΔB` | Intervals / Stages / Dmax / PD | Emitted Lean Prime Lists / Drops |
|---:|---|---:|---:|---:|---:|---:|---:|---|---|
| **17** (`16`) | **`P`** | `447.0382` | **`446.8025`** | `446.8011` | `446.7725` | `+0.0300` | **`-0.2357`** | `15 / 89 / 222 / 1,679` | `p>17`: consec **`84→83` (`{467}` dropped, `-10.1%..-11.4%`)**, Knap `83 [19..491]` (`p_max 509→491`) |
| **17** (`16`) | `G` | `441.3507` | **`441.1670`** | `441.1633` | `441.1470` | `+0.0200` | `-0.1837` | `11 / 53 / 121 / 1,029` | `p>17`: `82 [19..509]`; `p≥257`: `70 [257..691]` |
| **18** (`17`) | **`P`** | `523.0505` | **`522.7510`** | `522.7479` | `522.7309` | `+0.0201` | **`-0.2995`** | `21 / 148 / 274 / 3,029` | `p≥163`: Knap **`86→85`** `[163..701]`; `p>18`: `95 [19..593]`; `p≥257`: `82 [257..809]` |
| **18** (`17`) | **`G`** | `512.6635` | **`512.3971`** | `512.3958` | `512.3770` | `+0.0201` | **`-0.2664`** | `24 / 145 / 312 / 3,096` | `p>18`: Knap **`94→93`** `[23..571]` (drops `19`); `p≥163`: `84 [163..701]`; `p≥211`: `82 [211..733]` |
| **19** (`18`) | **`P`** | `607.9078` | **`607.7126`** | `607.7090` | `607.6825` | `+0.0301` | `-0.1952` | `17 / 153 / 234 / 3,457` | `p≥331`: Knap **`93→92`** `[331..947]`; `p>19`: `107 [29..643]`; `p≥211`: `96 [211..829]` |
| **19** (`18`) | `G_SetI` | `599.6216` | **`599.4480`** | `599.4257` | `599.2099` | `+0.2381` | `-0.1736` | `12 / 122 / 205 / 2,484` | `p>19`: `106 [23..643]`; `p≥331`: `91 [331..929]`; `Silver_Q18`: `+15.85` margin |
| **19** (`18`) | **`G_SetII`** | `593.1826` | **`592.8470`** | `592.8452` | `592.8370` | `+0.0100` | **`-0.3356`** | `18 / 125 / 250 / 2,993` | `p≥331`: consec **`91→90` (`{919}` dropped, `-7.0%..-8.1%`)**, Knap `90 [331..929]`; `Silver_Q18`: **`+22.45`** margin |
| **20** (`19`) | `P` | `706.2535` | **`706.0742`** | `706.0467` | `701.1890` | `+4.8852` | `-0.1793` | `4 / 38 / 64 / 915` | `p>20`: `123 [23..757]`; `p≥347`: `106 [347..1051]` |
| **20** (`19`) | `G` | `681.0533` | **`680.9709`** | `680.9709` | `680.9609` | `+0.0100` | `-0.0824` | `14 / 121 / 241 / 3,042` | `p>20`: `119 [23..739]` (`+1.90` margin); `p≥347`: `103 [347..1039]` |
| **21** (`20`) | `P` | `815.3228` | **`815.2810`** | `815.0890` | `804.0951` | `+11.1859` | `-0.0418` | `3 / 26 / 54 / 747` | `p>21`: `139 [23..881]`; `p≥401`: `120 [401..1237]` |
| **21** (`20`) | **`G`** | `781.7276` | **`780.7272`** | `780.7262` | `780.7172` | **`+0.0100`** | **`-1.0004`** | `15 / 157 / 302 / 4,264` | `p>21`: `134 [23..839]` (`+1.67` margin); floor `133 [29..823]\{43}` (`+1.47` margin); `p≥401`: `116 [401..1217]` |

*(Secondary `D_forced` tracks in `StagedCellsW17..21` also tightened cleanly and passed `verify-w`: `k=17 P`: `446.8025`, `G`: `441.1670`; `k=18 P`: `522.7510`, `G`: `512.3971`; `k=19 P`: `610.7414`, `G_SetI`: `603.7247`, `G_SetII`: `592.8470`; `k=20 P`: `711.9553`, `G`: `686.3690`; `k=21 P`: `821.1621`, `G`: `789.1893`.)*

---

## 4. Module Reorganization (`BudgetTablesW` vs `BudgetTablesWLow`)

- **`LonelyRunner/Sieve/BudgetTablesWLow.lean`** (`n = 6..15`, `k = 7..16`): stays untouched at `(Q = 128, M = 512)` (`BudgetTablesWLow1 ++ BudgetTablesW15`), preserving `StagedCellsWLow*` and `StagedCellsW16` with zero churn.
- **`LonelyRunner/Sieve/BudgetTablesW.lean`** (`n = 16..20`, `k = 17..21`): unifies `BudgetTablesW16..20` at `(Q = 256, M = 2048)` using the new dyadic coarse-to-fine checker `RppWSlice.rppPassTableFastWQD`. `StagedCellsW17..21` all import `BudgetTablesW`.

---

## 5. Exact Verification Outputs

- **Rust Unit Tests (`cargo test --release --manifest-path tools/wbounds/Cargo.toml`):**
  - `8 passed; 0 failed; 0 ignored` in `0.54s` (**0 warnings**), including new `rpp_w::tests::test_fast_exact_rpp_matches_naive`.
- **Rust Exact-Rational Verifier (`lr-wbounds verify-w`):**
  - `lr-wbounds verify-w --in scripts/staged_cells_w_data.json --workers 12`: **`All 18 W-sliced tracks verified cleanly in 41.89s!`**
  - `lr-wbounds verify-w --in scripts/staged_cells_w16_data.json --workers 12`: **`All 4 W-sliced tracks verified cleanly in 6.02s!`**
- **Lean Targeted Build (`lake build`):**
  ```
  lake build LonelyRunner.Sieve.RppWSlice LonelyRunner.Sieve.BudgetTablesWLow \
    LonelyRunner.Sieve.BudgetTablesW16 LonelyRunner.Sieve.BudgetTablesW17 \
    LonelyRunner.Sieve.BudgetTablesW18 LonelyRunner.Sieve.BudgetTablesW19 \
    LonelyRunner.Sieve.BudgetTablesW20 LonelyRunner.Sieve.BudgetTablesW \
    LonelyRunner.Sieve.StagedCellsW16 LonelyRunner.Sieve.StagedCellsW17 \
    LonelyRunner.Sieve.StagedCellsW18 LonelyRunner.Sieve.StagedCellsW19 \
    LonelyRunner.Sieve.StagedCellsW20 LonelyRunner.Sieve.StagedCellsW21
  Build completed successfully (18462 jobs).
  ```
  **0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 new `native_decide`.**
- **Lean Axiom Audit (`lake env lean --stdin`, 28 theorems):**
  Every audited theorem (`RppWSlice.rppPassTableFastWQD_sound`, `BudgetTablesWLow.rppAllOKWQ_of_lookup`, `BudgetTablesW.rppAllOKWQ_of_lookup`, `BudgetTablesW{16..20}.rppAllOKWQ_table_sound`, and all `StagedCellsW{17..21}.lonelyRunnerPosInt_W_*_baseLcm_*` endpoints including `Silver_Q18`) depends **strictly on `[propext, Classical.choice, Quot.sound]`**.
- **Lean Dyadic Checker Benchmark (`n = 20, W_hi = 7/2`, `170` rows):**
  - `rppPassTableFastWQ` (`M = 512, Q = 128`): `12.52s`
  - `rppPassTableFastWQ` (`M = 1024, Q = 256`): `26.72s`
  - `rppPassTableFastWQ` (`M = 2048, Q = 256`): `50.93s`
  - **`rppPassTableFastWQD` (`M = 2048, Q = 256`): `7.09s`** (exit `0`)
- **Strict Scope Compliance:** Only owned files (`tools/wbounds/src/{rpp_w,staged_w}.rs`, `LonelyRunner/Sieve/RppWSlice.lean`, `LonelyRunner/Sieve/BudgetTablesW{,Low,16..20}.lean`, `LonelyRunner/Sieve/StagedCellsW{17..21}.lean`, `ideas/RESULTS_wbounds_M1024.md`) modified and committed; zero edits to any frozen or out-of-scope files.
