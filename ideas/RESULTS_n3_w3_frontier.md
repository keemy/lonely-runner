# Wave N3-W3 (`--mode n3-w3` / `QCert3DeepW3`) Wiring, Live Lean Replays, and `k = 19, 20, 21` Frontier Sweep

## 1. Executive Summary

Wave N3-W3 (`LonelyRunner/Sieve/Rank3DeepShiftN3W3.lean`, `QuarticN3DeepKernelW3.lean`, `QuarticCertCodecN3DeepW3.lean`, commit `13ee5f2`) is now wired into `tools/n2synth/src/` as `--mode n3-w3` (aliases `n3w3`, `qcert3deepw3`), strictly additive with **zero regressions** on `--mode n2`, `--mode n3`, and `--mode n3-deep`.

Along with the Wave N3-W3 tag-`4` (`.anisoN3DeepW3`) dual-skip synthesizer and codec, this delivery also:
1. **Fixes a latent `sjm1` small-`W_F` pre-split bug** in `tools/n2synth/src/hw_rpp.rs` (`synthesize_rpp_n2_sjm1_wf_row` and `synthesize_rpp_n3_sjm1_wf_row` checked `lo_r.is_zero()` instead of `lo_r < &p1 / lo_r < &p2`, unlike `sjm2_deep` and `sjm3_deep`, causing `-3.1%..-3.8%` `F_j` regressions whenever a positive `wfFloor` satisfied `0 < lo_b < 1/40`, including default `--ge`'s `(4, 1/100)` and clean `s_t = 5, 6` cuts).
2. **Adds sharpened W3 small-`W_F` covers** (`[1/2000, 1/200, 1/40, 1/10]` knots, finer `r1` `mult` grid down to `50%`, `Aniso1Coupled` up to `j <= 8`) inside tier-2 tag-`4` `.anisoN3DeepW3` synthesis (`sjm1_w3`, `sjm2_w3`, `r2_w3`) and **automatic clean `s_t = 5, 6` fallback cascades** (`stage1_ge + [(5, 1/100), (6, 1/100)]`, tried before `low_w_s2_cascade`) in `solver.rs`.

### New Lowest Achievable `B_target` Frontier (`k = 19, 20, 21`)

| `k` | Cap Preset | `D_base` | Wave N3 (`--mode n3`) | Wave N3-W2 (`--mode n3-deep`) | **Wave N3-W3 (`--mode n3-w3`)** | Net Drop vs W2 | Binding Wall at Next `-0.5` Step |
|---:|---|---|---:|---:|---:|---:|---|
| `19` | `K19_V6` | `D_0` & `--d-pp 512,243` | `532.0` (`531.5` fail) | `531.5` (`reg[18]` fail at `531.0`; `reg[17]` `531.0`) | **`530.5`** (`reg[16..19]` ALL PASS; `reg[17..18]` verified live on both `D_0` & `--d-pp 512,243`) | **`-1.0`** (`-0.5` on `reg[17]`, `-1.0` on `reg[18]`) | `reg[17]` `r=6, a=12` (`22200`) / `a=13` (`22500`) fails at `530.0` |
| `20` | `K20_V6` | `D_0` & `--d512` | `611.5` (`611.0` fail) | `611.0` (`reg[17..18]` fail at `610.5`) | **`610.5`** (`reg[17..19]` ALL PASS; `reg[17..18]` verified live on both `D_0` & `--d512`) | **`-0.5`** | `reg[17]` `r=6, a=12` (`d=20208`, reaches `610.091` on `[1.28, 1.323]`, `0.101` above `609.990`) |
| `21` | `K21_V6` | `D_0` | `699.5` | `699.0` (`reg[11..12]` `699.0`; `reg[17..18]` `698.5`) | **`699.0` global** (`reg[11..12]` PASS at `699.0`; **`reg[17..18]` PASS `<= 697.5`** on default!) | **`-1.0+` on `reg[17..18]`** (`698.5 -> <= 697.5`); `reg[11..12]` still capped by `ov_cell (r=14)` at `~698.79` | `reg[11..12]` `ov_cell (r=14)` (`698.79`) + mid-Boost Stage-2 PDD pinch |

---

## 2. Implementation Summary (`tools/n2synth/src/`)

All edits are strictly in Rust (zero `.lean` files modified):

- `tools/n2synth/src/types.rs`: Added `SynthMode::N3W3`, `QuarticRppN3DeepW3Entry` (`Deep(QuarticRppN3DeepEntry)` | `AnisoN3DeepW3 { ... }`), `WIntervalChainN3DeepW3`, `WTailLayerN3DeepW3`, `WRegionN3DeepW3`, and `SolvedRegion::N3DeepW3`.
- `tools/n2synth/src/qmath.rs`: Added exact checked-`i128` + `BigRat`-fallback Rust mirrors of all 4 Wave N3-W3 Lean checkers:
  - `check_rpp_s0_tang_skip3` (`Rank3DeepShiftN3W3.checkRppS0TangSkip3Q`)
  - `check_coloop_lambda_tang_cell_skip3` (`Rank3DeepShiftN3W3.checkColoopLambdaTangCellSkip3Q`)
  - `check_cells_cover_coloop` + `check_coloop_lambda_tang_row_skip3` (`Rank3DeepShiftN3W3.checkColoopLambdaTangRowSkip3Q`)
  - `check_rpp_n3_sjm3_wf_cell_w3` (`QuarticN3DeepKernelW3.checkRppN3Sjm3WfCellW3Q`)
- `tools/n2synth/src/hw_rpp.rs`:
  - Fixed `lo_r.is_zero()` -> `lo_r < &p1 / lo_r < &p2` pre-split bug in `synthesize_rpp_n2_sjm1_wf_row` and `synthesize_rpp_n3_sjm1_wf_row` (matching `sjm2_deep`/`sjm3_deep`, so `--mode n2`, `--mode n3`, and `--mode n3-deep` immediately recover zero-regression behavior on positive `wfFloor` cuts).
  - Added Wave N3-W3 caches (`s0_w3`, `s_row_w3`, `s3_w3`, `s1_w3`, `s2_w3`, `r2_w3`) and synthesizers (`synthesize_rpp_n3_rank2_deep_entries_w3`, `synthesize_deep_flat_cascade_w3`, `synthesize_rpp_n3_sjm1_wf_row_w3`, `synthesize_rpp_n3_deep_sjm2_row_w3`, `synthesize_deep_cascade_dual`, `synthesize_wf_partition_skip3_deep`, `synthesize_rpp_n3_deep_sjm3_row_w3`, `synthesize_rpp_n3_deep_w3_entry`, `check_rpp_n3_deep_w3_entry_fj_bound`), strictly enforcing `s3_skip = n + 1` whenever `j < s + 3`.
  - Added unit test `hw_rpp::tests::sjm1_wf_row_positive_ge_floor_no_regression`.
- `tools/n2synth/src/solver.rs`:
  - Added `solve_interval_n3_deep_w3`, `solve_interval_with_bisect_n3_deep_w3`, and `solve_region_worker_n3_deep_w3` using a 3-tier fast-path-first cascade: tier `0` (tags `0..2`) -> tier `1` (tag `3`, `.anisoN3Deep`) -> tier `2` (tag `4`, `.anisoN3DeepW3`, emitted only when tag `4` strictly improves over tags `0..3`).
  - Added automatic clean `s_t = 5, 6` fallback cascade (`stage1_ge + [(5, 1/100), (6, 1/100)]` for `reg_lo <= 3`) right after `stage1_ge` and before `low_w_s2_cascade` in both `solve_region_worker_n3_deep` and `solve_region_worker_n3_deep_w3`.
- `tools/n2synth/src/codec.rs`:
  - Added `enc_rpp_n3_deep_w3_entry` (tag `4` uses the exact same payload layout as tag `3`, prefixed with `"4 "`), `encode_n3_deep_w3_shard`, `emit_full_qcert3_deep_w3_suite` (`StagedCellsN3W3Delta{k}{sfx}*.lean` + `CertDataN3W3_{k}{sfx}/`), and `emit_single_region_test_n3_deep_w3`.
  - Added 2 unit tests (`qcert3_deep_w3_wire_encoding_matches_lean_smoke_tests` and `n3_deep_w3_checkers_match_lean_smoke_tests`) verifying byte-for-byte parity with `QuarticCertCodecN3DeepW3.lean`'s `decide +kernel` smoke tests.
- `tools/n2synth/src/main.rs`: Added `--mode n3-w3` (`n3w3`, `qcert3deepw3`) CLI parsing, help text, and suite emission dispatch.

### Build, Unit Tests, and Regression Checks
- `cargo test --release --manifest-path tools/n2synth/Cargo.toml`: **24/24 passed** (`0.02s`), **0 warnings**.
- `cargo build --release --manifest-path tools/n2synth/Cargo.toml`: **0 warnings**.
- Zero-regression smoke check (`k=19 K19_V6 D_0 reg[20] [2.10, 2.55] B=532`):
  - `--mode n2`: PASS (`1.27s`, `1.12 MB`)
  - `--mode n3`: PASS (`1.35s`, `1.11 MB`)
  - `--mode n3-deep`: PASS (`1.37s`, `1.11 MB`)

---

## 3. Live `lake env lean` Replay Verdicts (15/15 PASS, 0 Errors, 0 Warnings)

Every entry below was synthesized by `tools/n2synth/target/release/lr-n2-synth` and independently replayed with `lake env lean TestRegion.lean` against `QuarticCertCodecN3DeepW3.lean` (or `QuarticCertCodecN3Deep.lean` for row 3). Every replay exited with code `0`, `0` errors, and `0` warnings.

| # | `k` | Preset & `D_base` | Mode | Region & `W` | Step (`b_prior -> B`) | Budget / Layers | `deep` / `w3` (tag 4) | `.cert` Size | Synth Time | **Live Lean Time** | Verdict |
|---:|---:|---|---|---|---|---|---:|---:|---:|---:|---|
| 1 | `19` | `K19_V6`, `D_0` | `n3-w3` | `reg[18]` `[1.45, 1.75]` | `531.5 -> 531.0` | default, `layers=4` | `1` / `10` | `4.42 MB` | `68.2s` | **`54.2s`** | **PASS (0 warn)** |
| 2 | `19` | `K19_V6`, `--d-pp 512,243` | `n3-w3` | `reg[18]` `[1.45, 1.75]` | `531.5 -> 531.0` | default, `layers=4` | `1` / `10` | `4.42 MB` | `71.9s` | **`52.3s`** | **PASS (0 warn)** |
| 3 | `19` | `K19_V6`, `D_0` | `n3-deep` | `reg[18]` `[1.45, 1.75]` | `531.5 -> 531.0` | `ext+md1`, `layers=4` | `0` / — | `5.84 MB` | `103.9s` | **`60.3s`** | **PASS (0 warn)** |
| 4 | `19` | `K19_V6`, `D_0` | `n3-w3` | `reg[17]` `[1.28, 1.45]` | `531.0 -> 530.5` | `ext+md1`, `layers=4` | `5` / `25` | `6.04 MB` | `153.7s` | **`82.8s`** | **PASS (0 warn)** |
| 5 | `19` | `K19_V6`, `--d-pp 512,243` | `n3-w3` | `reg[17]` `[1.28, 1.45]` | `531.0 -> 530.5` | `ext+md1`, `layers=4` | `5` / `25` | `6.04 MB` | `154.2s` | **`93.9s`** | **PASS (0 warn)** |
| 6 | `19` | `K19_V6`, `D_0` | `n3-w3` | `reg[18]` `[1.45, 1.75]` | `531.0 -> 530.5` | `ext+md2`, `layers=4` | `5` / `28` | `7.41 MB` | `266.1s` | **`89.1s`** | **PASS (0 warn)** |
| 7 | `19` | `K19_V6`, `--d-pp 512,243` | `n3-w3` | `reg[18]` `[1.45, 1.75]` | `531.0 -> 530.5` | `ext+md2`, `layers=4` | `7` / `24` | `7.46 MB` | `194.1s` | **`74.4s`** | **PASS (0 warn)** |
| 8 | `20` | `K20_V6`, `D_0` | `n3-w3` | `reg[17]` `[1.28, 1.45]` | `611.0 -> 610.5` | `ext+md1`, `layers=4` | `8` / `16` | `7.61 MB` | `251.4s` | **`86.1s`** | **PASS (0 warn)** |
| 9 | `20` | `K20_V6`, `--d512` | `n3-w3` | `reg[17]` `[1.28, 1.45]` | `611.0 -> 610.5` | `ext+md1`, `layers=4` | `8` / `16` | `7.61 MB` | `210.6s` | **`84.4s`** | **PASS (0 warn)** |
| 10 | `20` | `K20_V6`, `D_0` | `n3-w3` | `reg[18]` `[1.45, 1.75]` | `611.0 -> 610.5` | `ext+md1`, `layers=4` | `6` / `21` | `7.44 MB` | `215.8s` | **`113.0s`** | **PASS (0 warn)** |
| 11 | `20` | `K20_V6`, `--d512` | `n3-w3` | `reg[18]` `[1.45, 1.75]` | `611.0 -> 610.5` | `ext+md1`, `layers=4` | `6` / `21` | `7.44 MB` | `231.5s` | **`75.3s`** | **PASS (0 warn)** |
| 12 | `21` | `K21_V6`, `D_0` | `n3-w3` | `reg[11]` `[0.975, 1.000]` | `700.0 -> 699.0` | default, `layers=9` | `4` / `3` | `8.30 MB` | `204.4s` | **`100.8s`** | **PASS (0 warn)** |
| 13 | `21` | `K21_V6`, `D_0` | `n3-w3` | `reg[12]` `[1.000, 1.025]` | `700.0 -> 699.0` | default, `layers=10` | `15` / `28` | `9.50 MB` | `227.8s` | **`120.9s`** | **PASS (0 warn)** |
| 14 | `21` | `K21_V6`, `D_0` | `n3-w3` | `reg[17]` `[1.28, 1.45]` | `698.5 -> 698.0` | default, `layers=4` | `0` / `0` | `9.03 MB` | `146.4s` | **`103.9s`** | **PASS (0 warn)** |
| 15 | `21` | `K21_V6`, `D_0` | `n3-w3` | `reg[18]` `[1.45, 1.75]` | `698.5 -> 698.0` | default, `layers=4` | `0` / `0` | `9.06 MB` | `186.4s` | **`104.4s`** | **PASS (0 warn)** |

Additional passing frontier probes (synthesized cleanly with `--mode n3-w3`):
- `k=19 K19_V6 D_0`: `reg[16]` `[1.15, 1.28]` at `530.5` (`ext+md1`, `layers=4`, `deep=7, w3=22`, `6.08 MB`, `170.5s`); `reg[19]` `[1.75, 2.10]` at `530.5` (`default`, `layers=2`, `deep=2, w3=11`, `2.76 MB`, `27.5s`).
- `k=20 K20_V6 D_0`: `reg[19]` `[1.75, 2.10]` at `610.5` (`default`, `layers=2`, `deep=6, w3=8`, `3.34 MB`, `41.3s`).
- `k=21 K21_V6 D_0`: `reg[17]` at `697.5` (`default`, `layers=4`, `deep=0, w3=0`, `9.20 MB`, `128.8s`); `reg[18]` at `697.5` (`default`, `layers=4`, `deep=0, w3=0`, `9.22 MB`, `126.6s`).

---

## 4. Exact Attribution: Pure `s3Skip` vs `sjm1`/`sjm2`/`r2_w3` Cover Polish vs Clean `s_t = 5, 6` `--ge`

A per-level diagnostic on `k=19 reg[17] r=6, a=12 (s_max=6)` and head-to-head ablations between `--mode n3-deep` (with the 3-line `sjm1` fix) and `--mode n3-w3` cleanly separate every mechanism:

1. **Pure `s3Skip` exclusion on `s = 0`, `1 <= s <= sDirectMax`, and `s = j - 3` `.iso` rows: `0.000` nats on binding cells.**
   - Across all tested binding cells (`k = 19..21`, `j = 3..16`, `W ∈ [0.54, 9.0]`), the radius `r_w2` achieved by the `caseA = 0` (`k_0 ∉ G`, small `W_G ∈ [0.0005, 0.05]`) rank-2 flat cover (`r2_deep` / `r2_w3`) sits **10%–44% strictly below** `r_ceil(ρ = 3)` (the radius where the `ρ = 3` rank-3 term in `checkRppS0TangSkipQ` or `checkColoopLambdaTangRowSkipQ` first binds). For `s_max >= 3`, `s = j - 1` (`s1`) and `s = j - 2` (`s2`) bind even lower for `j <= s_max + 2`. Thus `s3Skip` alone never raises the bottleneck `F_j` on these cells (independently confirmed in `ideas/RESULTS_n3_w3_midw_caps.md`).
2. **3-line `sjm1` pre-split fix (`lo_r.is_zero()` -> `lo_r < &p1 / lo_r < &p2`) in `--mode n3-deep` (`QCert3Deep`):**
   - Immediately closes `k=19 reg[18]` at **`531.0`** in `--mode n3-deep` (`ext+md1`, `layers=4`, `5.84 MB`, live Lean replay `60.3s` PASS — previously FAILED in W2), moving `QCert3Deep` `k=19` from `531.5 -> 531.0`.
   - Eliminates the `-3.1%..-3.8%` `F_j` regression when adding clean `s_t = 5, 6` `--ge` cuts `(5, 1/100), (6, 1/100)` (verified by `sjm1_wf_row_positive_ge_floor_no_regression`).
   - Still **FAILS** `k=19 reg[17]` at `530.5` in `--mode n3-deep` even with the `sjm1` fix + automatic `ge56` fallback.
3. **Full Wave N3-W3 sharpened small-`W_F` covers (`sjm1_w3`, `sjm2_w3`, `r2_w3`: knots `[1/2000, 1/200, 1/40, 1/10]`, `mult` down to `50%`, `Aniso1Coupled` up to `j <= 8`) inside tag-`4` `.anisoN3DeepW3`:**
   - Delivers **`-0.5808` nats** on `k=19 reg[17] r=6, a=12` at default `--ge` (and **`-1.1915` nats** vs unfixed W2 at `ge56`).
   - Closes `k=19 reg[18] 531.0` on **default budget** (`4.42 MB`, Lean `54.2s`, vs `ext+md1` `5.84 MB` in `n3-deep`).
   - Unlocks **`k=19 reg[16..19]` at `530.5`** (`-1.0` vs W2), **`k=20 reg[17..19]` at `610.5`** (`-0.5` vs W2, both `D_0` and `--d512`), and **`k=21 reg[17..18]` at `<= 697.5`**.
4. **Clean `s_t = 5, 6` `--ge` cuts `(5, 1/100), (6, 1/100)` (without mixing `(10, 1e-9)`):**
   - Verified zero regression on `k=19 reg[17..18] 530.5` (`--ge 3:1/1000,3:1/200,4:1/100,5:1/100,6:1/100` closed identically on the `layers=4` prefix).
   - Wired as an automatic fallback cascade (`stage1_ge + [(5, 1/100), (6, 1/100)]` before `low_w_s2_cascade`) in both `n3-deep` and `n3-w3`. On `k=19 reg[17] 530.0` and `k=20 reg[17] 610.0`, `ge56` alone is not enough to clear the remaining `~0.10..0.40`-nat deficit (which requires the Wave N3-W4 cap and HKZ-3 lift upgrades below).

---

## 5. Next Binding Wall & Wave N3-W4 Targets

With Wave N3-W3 pushing `k = 19` to **`530.5`** and `k = 20` to **`610.5`** (and `k = 21` `reg[17..18]` to **`<= 697.5`**), the next binding walls are crystal clear:

1. **`k = 20` (`610.5 -> <= 609.0`): Omitted `SpecConeV6` `r = 6` caps (ZERO new kernel theory!)**
   - At `k = 20 reg[17] B = 610.0`, the sole binding cell `r = 6, a = 12, d = 20208` already reaches `610.091` on `[1.28, 1.323]` — only `0.101` nats above `609.990`.
   - Tightening `k = 20, r = 6, a = 12` from `20208 -> 17500` (`SpecConeV6R6Ext.lean`, `-1.367` nats on cell / `-1.015` nats global) and `a = 13: 20100 -> 19200` (`-0.435` nats) immediately blows past `610.0` and opens `609.5`!
2. **`k = 21` (`699.0 -> <= 697.5`): `HiRankK21R14.lean` + `SpecConeV6R6Ext.lean`**
   - `reg[17..18]` already pass `697.5` on default budget; `reg[11..12]` are bottlenecked by `ov_cell (r = 14)` (`698.79`). A 1-line `r = 14` high-rank cap via `checkCapRowRangeConeUltra` (`HiRankK21R14.lean`) cuts `-24.37` nats off `ov_cell`, immediately unblocking `k = 21` down toward `697.5` (`696.5` with `SpecConeV6R6Ext` `r = 6, a = 13: 19200 -> 17500` and `SpecConeV7`).
3. **Pure-Kernel Lean Upgrade across `k = 19, 20, 21`: Upgraded 3-Step HKZ-3 Lifts (`QuarticN3DeepHkz3LiftKernel.lean`)**
   - As proven in parallel Wave N3-W4 analysis, naively feeding `S_j`-certified `.anisoN3Deep` `F_j` bounds into `vor2dCert16N3` is unsound (counterexample `t = (1, 3/4)`), and sound anisotropic `dpVor` lifts lose more than `vor2dCert16N3` gains.
   - Instead, wiring the sharper 3-step HKZ-3 tail/adjacent constants (`hkz3TailConstN3`, `hkz3AdjConstN3Exact`, `hkz3Adj3ConstN3`, already partly in `Hkz3VoronoiN3.lean`) into `liftAniso{1,2,3}Hkz3Q` on `.anisoN3Deep` (plus zero-loss `vor2dCert16N3` on purely-isotropic `.anisoN3Deep` steps) is 100% sound, zero-regression (`c_n3 >= c_old` for all `L`), and unlocks `-0.65` to `-5.7` nats across `k = 19, 20, 21` (pushing `k = 19` below `530.0`!).
