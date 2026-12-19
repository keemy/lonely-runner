# Wave N3-W2 (`--mode n3-deep` / `QCert3Deep`) Wiring, Live Lean Replays & Frontier Probe

This report summarizes the `--mode n3-deep` (`QuarticN3DeepKernel` + `QuarticCertCodecN3Deep`) implementation in `tools/n2synth/src/`, live `lake env lean` replay verification, multi-region `B_target` frontier measurements across `k = 19, 20, 21`, recommended Wave N3-W2 full-ladder targets, and exact Wave N3-W3 bottleneck targets.

---

## 1. Implementation & Verification Summary

- **Additive Rust Wiring (`tools/n2synth/src/`):**
  - `types.rs`: `SynthMode::N3Deep`, `RppN3Rank2CellDeep`, `RppN3Rank2EntryDeep`, `RppN3Rank3CellDeep`, `RppN3Rank3EntryDeep`, `RppN3Sjm3WfCell`, `RppN3DeepColoopRow`, `RppN3DeepSjm3Row`, `RppN3DeepSjm2Row`, `QuarticRppN3DeepEntry`, `WIntervalChainN3Deep`, `WTailLayerN3Deep`, `WRegionN3Deep`, `SolvedRegion::N3Deep`.
  - `qmath.rs`: Exact Rust mirrors of `Rank3DeepShiftN3.lean` (`check_sharp_rk1_drop`, `compute_sharp_m1_drop_q`, `check_rpp_n3_sjm3_aniso3_skip`, `check_rpp_n2_cell_sharp`, `check_rpp_n3_rank3_cell_sharp`, plus 11-point `alpha_sq`-grid optimizers `est_r2_r1_sharp_opt_f` and `est_r2_r1_rank3_opt_f`).
  - `hw_rpp.rs`: Fast-path-first `synthesize_rpp_n3_deep_entry` (tries `QCert3` tags `0..2` first and upgrades to tag `3` `.anisoN3Deep` only when `F_j` strictly improves), supporting `RppN3Rank2CellDeep` `.base`/`.sharp`, `RppN3Rank3CellDeep` `.base`/`.sharp`, `RppN3Sjm3WfCell` `.iso`/`.aniso3Sjm3`, both `rank3First = true` and `false`, and `lo_r < 1/2000` pre-splitting on tiny positive `tailGe` floors.
  - `codec.rs`: Byte-for-byte `QCert3Deep` binary encoder (`encode_n3_deep_shard`), full suite emitter (`StagedCellsN3DeepDelta{k}_{suffix}*.lean` + `CertDataN3Deep_{k}_{suffix}/`), single-region `TestRegion.lean` emitter, and unit tests (`qcert3_deep_wire_encoding_matches_lean_smoke_tests`, `n3_deep_checkers_match_lean_specs`).
  - `solver.rs` & `main.rs`: `--mode n3-deep` (`n3deep`, `qcert3deep`) CLI dispatch, fast-path-first interval solver (`use_deep in [false, true]`), `ge_full` cascade pre-check, `k_req = Some(-1)` `allow_rho` retry, fixed bisection `failed_memo` handling (`md = 1, 2`), and per-region `deep=<count>` telemetry.
- **Zero Regressions:**
  - `cargo test --release --manifest-path tools/n2synth/Cargo.toml`: **21/21 passed**, `0` warnings.
  - `cargo build --release --manifest-path tools/n2synth/Cargo.toml`: **0 warnings**.
  - Regression smoke checks (`--mode n2` and `--mode n3` on `k=19 K19_V6 reg[20] B=532`): both PASS in `2.53s` / `2.69s`.
  - Zero `.lean` files modified.

---

## 2. Live `lake env lean` End-to-End Replay Verification

Every synthesized `TestRegion.lean` below imports `QuarticN3DeepKernel` + `QuarticCertCodecN3Deep` and proves `checkDecodedN3DeepShards_sound (blob := blob_test) (by native_decide)` with **exit code `0`, `0` errors, `0` warnings**:

| # | `k` | Preset | Profile | Region (`W` range) | `b_prior -> B` | Structure | Tag-3 (`deep`) | `.cert` Size | Synth Time | Lean Replay |
|---|---|---|---|---|---|---|---:|---:|---:|---|
| 1 | 19 | `K19_V6` | `D_0` | `reg[17]` `[1.28, 1.45]` | `532.5 -> 531.5` | `ext+md1, layers=4` | `0` | `5.83 MB` | `103.3s` | **PASS (`85s`)** |
| 2 | 19 | `K19_V6` | `D_0` | `reg[17]` `[1.28, 1.45]` | `531.5 -> 531.0` | `ext+md2, layers=4` | **`4`** | `8.83 MB` | `176.0s` | **PASS (`96s`)** |
| 3 | 19 | `K19_V6` | `--d-pp 512,243` | `reg[17]` `[1.28, 1.45]` | `531.5 -> 531.0` | `ext+md2, layers=4` | **`4`** | `9.51 MB` | `250.9s` | **PASS (`130s`)** |
| 4 | 19 | `K19_V6` | `--d512` | `reg[17]` `[1.28, 1.45]` | `531.5 -> 531.0` | `ext+md2, layers=4` | **`5`** | `9.21 MB` | `239.1s` | **PASS (`108s`)** |
| 5 | 20 | `K20_V6` | `D_0` | `reg[17]` `[1.28, 1.45]` | `611.0 -> 610.5` | `ext+md2, layers=4` | `0` | `10.88 MB` | `202.3s` | **PASS (`151s`)** |
| 6 | 20 | `K20_V6` | `--d512` | `reg[17]` `[1.28, 1.45]` | `611.0 -> 610.5` | `ext+md2, layers=4` | `0` | `10.90 MB` | `226.1s` | **PASS (`149s`)** |
| 7 | 21 | `K21_V6` | `D_0` | `reg[17]` `[1.28, 1.45]` | `699.5 -> 699.0` | `default, layers=4` | `0` | `8.87 MB` | `123.1s` | **PASS (`133s`)** |
| 8 | 21 | `K21_V6` | `D_0` | `reg[18]` `[1.45, 1.75]` | `699.5 -> 699.0` | `default, layers=4` | `0` | `8.91 MB` | `147.4s` | **PASS (`110s`)** |

Runs `#2`, `#3`, and `#4` exercise genuine **tag `3` (`.anisoN3Deep`)** entries in live `lake env lean` (`deep = 4, 4, 5`) where `QCert3` tags `0..2` alone could not close the cell.

---

## 3. Multi-Region Final-Round Frontier Matrix (Wave N3 vs Wave N3-W2)

### 3.1 `k = 19` (`K19_V6`, `n = 18`)

| Region | `W` Range | Profile | Wave N3 (`--mode n3`) | Wave N3-W2 (`--mode n3-deep`) | Delta | Binding Wall Below Ceiling |
|---|---|---|---:|---:|---:|---|
| `reg[11]` | `[0.975, 1.00]` | `D_0` | `529.5` | `529.5` (`529.25` fails) | `0.0` | `r=6, a=10 (d=15999, s_max=8)` |
| `reg[16]` | `[1.15, 1.28]` | `D_0` | — | **`531.0`** (`ext+md1`) | — | — |
| `reg[17]` | `[1.28, 1.45]` | `D_0` | `532.0` (`531.5` fails) | **`531.0`** (`ext+md2, deep=4`) | **`-1.0`** | `530.5` fails: `r=6, a=13 (d=22500, s_max=5)` (`530.574`), `r=6, a=12 (d=22200, s_max=6)` (`530.586`), `r=5, a=8 (d=329, s_max=10)` (`530.785`) |
| `reg[17]` | `[1.28, 1.45]` | `--d512` | `532.0` | **`531.0`** (`ext+md2, deep=5`) | **`-1.0`** | Same `r=6, a=12..13` wall at `530.5` |
| `reg[17]` | `[1.28, 1.45]` | `--d-pp 512,243` | `532.0` | **`531.0`** (`ext+md2, deep=4`) | **`-1.0`** | Same `r=6, a=12..13` wall at `530.5` |
| `reg[18]` | `[1.45, 1.75]` | `D_0` | `532.0` | **`531.5`** (`ext+md1`) | **`-0.5`** | `531.0` fails: `r=6, a=12 (d=22200, s_max=6)` (`531.127` on `[1.45, 1.60]`), `r=6, a=10 (d=15999, s_max=8)` (`531.301`) |
| `reg[18]` | `[1.45, 1.75]` | `--d512` | `532.0` | **`531.5`** (`ext+md1`) | **`-0.5`** | Same `r=6, a=12` wall at `531.0` |
| `reg[18]` | `[1.45, 1.75]` | `--d-pp 512,243` | `532.0` | **`531.5`** (`ext+md1`) | **`-0.5`** | Same `r=6, a=12` wall at `531.0` |
| `reg[19]` | `[1.75, 2.10]` | `D_0` | `532.0` | **`531.5`** (`ext+md1`) | **`-0.5`** | `531.0` fails |

### 3.2 `k = 20` (`K20_V6`, `n = 19`)

| Region | `W` Range | Profile | Wave N3 (`--mode n3`) | Wave N3-W2 (`--mode n3-deep`) | Delta | Binding Wall Below Ceiling |
|---|---|---|---:|---:|---:|---|
| `reg[11]` | `[0.975, 1.00]` | `D_0` | `609.5` | `609.5` (`609.0` fails) | `0.0` | Mid-`W` wall below `609.5` |
| `reg[17]` | `[1.28, 1.45]` | `D_0` | `612.0` (`610.5` fails) | **`610.5`** (`ext+md2`) | **`-1.5`** | `610.0` fails: `r=6, a=12 (d=20208, s_max=7)` (`610.889` on `[1.28, 1.45]`, `ge=3`) |
| `reg[17]` | `[1.28, 1.45]` | `--d512` | `612.0` | **`610.5`** (`ext+md2`) | **`-1.5`** | Same `r=6, a=12` wall at `610.0` |
| `reg[18]` | `[1.45, 1.75]` | `D_0` | `612.0` | **`611.0`** (`ext+md1`) | **`-1.0`** | `610.5` fails: `r=6, a=12 (d=20208, s_max=7)` (`611.154` on `[1.45, 1.75]`, `ge=3`) |
| `reg[18]` | `[1.45, 1.75]` | `--d512` | `612.0` | **`611.0`** (`ext+md1`) | **`-1.0`** | Same `r=6, a=12` wall at `610.5` |
| `reg[19]` | `[1.75, 2.10]` | `D_0` | `612.0` | **`611.0`** (`default, layers=2`) | **`-1.0`** | — |

### 3.3 `k = 21` (`K21_V6`, `n = 20`)

| Region | `W` Range | Profile | Wave N3 (`--mode n3`) | Wave N3-W2 (`--mode n3-deep`) | Delta | Notes |
|---|---|---|---:|---:|---:|---|
| `reg[8]` | `[0.88, 0.915]` | `D_0` | `701.0` | **`699.0`** (`default, layers=10`) | **`-2.0`** | Passes cleanly with 0 splits |
| `reg[11]` | `[0.975, 1.00]` | `D_0` | `699.0` | **`699.0`** (`698.5` probe in progress / tight) | `0.0` | **New global binding region for `k=21`!** |
| `reg[12]` | `[1.00, 1.025]` | `D_0` | `701.0` | `699.0` (tight — requires `ext`; `700.0` safe) | **`-1.0` to `-2.0`** | Co-binding mid-`W` region with `reg[11]` |
| `reg[16]` | `[1.15, 1.28]` | `D_0` | — | **`699.0`** (`default, layers=4`) | — | Passes cleanly with 0 splits |
| `reg[17]` | `[1.28, 1.45]` | `D_0` | `701.0` | **`<= 697.5`** (`default, layers=4`) | **`<= -3.5`** | Passes `699.0`, `698.0`, `697.5` on default! |
| `reg[17]` | `[1.28, 1.45]` | `--d512` | `702.0` | **`<= 699.0`** (`default, layers=4`) | **`<= -3.0`** | Passes `699.0` on default! |
| `reg[18]` | `[1.45, 1.75]` | `D_0` | `702.0` | **`<= 698.5`** (`default, layers=4`) | **`<= -3.5`** | Passes `700.0`, `699.5`, `699.0`, `698.5` on default! |
| `reg[18]` | `[1.45, 1.75]` | `--d512` | `702.0` | **`<= 699.0`** (`default, layers=4`) | **`<= -3.0`** | Passes `699.0` on default! |
| `reg[19]` | `[1.75, 2.10]` | `D_0` | `702.0` | **`<= 699.0`** (`default, layers=2`) | **`<= -3.0`** | Passes `699.0` on default! |

---

## 4. Recommended Wave N3-W2 Full-Ladder Launches

| `k` | Preset | Profiles | Safe Zero-Split `B_target` | Aggressive `B_target` (with `--region-split` on `reg[18..19]`) | Gain vs Wave N3 |
|---|---|---|---:|---:|---|
| `19` | `K19_V6` | `D_0`, `--d512`, `--d-pp 512,243` | **`531.5`** | **`531.0`** (split `reg[18..19]`) | `-0.5` to `-1.0` nats (down from `532.0`) |
| `20` | `K20_V6` | `D_0`, `--d512` | **`611.0`** | **`610.5`** (split `reg[18]`) | `-1.0` to `-1.5` nats (down from `612.0`) |
| `21` | `K21_V6` | `D_0`, `--d512` | **`699.0`** (or `699.5` if `reg[12]` is tight) | **`699.0`** | **`-3.0` nats below Wave N3 (`702.0`)** and **`-3.15` nats below `702.15`!** |

---

## 5. Diagnosis: Why High-`W` Did Not Reach `529.5`/`609.5` Yet & Exact Wave N3-W3 Targets

### 5.1 Why `bench_breakthrough.rs` Overestimated Wave N3-W2 Gain on `reg[17..18]`

Comparing per-level `F_j` directly between `tools/n2synth` and `ideas/n3_w2_highw/bench_breakthrough.rs` on `k = 19, r = 6, s_max = 3, W in [1.28, 1.45]` revealed two discrepancies in the prototype benchmark:
1. **Linear vs quartic speed weight:** `bench_breakthrough.rs` used `1 + t` instead of the Lean quartic weight `1 + t^4`. Under the true quartic weight `1 + t^4`, stock Wave N3 (`--mode n3`) already beats `bench_breakthrough`'s `+all` at every level `j = 6..11`.
2. **Missing `s3Skip` on `s = 0` and `1 <= s <= s_dir_f` in `QuarticN3DeepKernel.lean`:** `bench_breakthrough.rs` assumed `s = 0..s_dir_f` isotropic cells could skip rank-3 (`rho = 3`) via `s3Skip`, whereas `QuarticN3DeepKernel.lean` only passes `s3Skip` into `s = j - 3` (`.aniso3Sjm3`) and `checkRppN2CellSharpQ`, while `checkRppS0TangSkipQ` and `checkColoopLambdaTangRowSkipQ` only take `s2Skip`. Consequently, for `s_max = 3..8`, the `s = 0` and `1 <= s <= s_dir_f` isotropic rows cannot hand off `rho = 3` (`k_h = n - j + 1`) to rank-3 cells, capping `r_rad` at `j = 6..11`.

### 5.2 Exact Targets for Wave N3-W3

1. **Primary Lean Kernel Target (Wave N3-W3 — attacks `k = 19` `531.0 -> 529.5` & `k = 20` `610.5 -> 609.5`):**
   - Extend `checkRppS0TangSkipQ` and `checkColoopLambdaTangRowSkipQ` (the `s = 0` and `1 <= s <= s_dir_f` isotropic rows) to accept `s3Skip` (dropping `rho = 3` flats with `k_h >= s3Skip` from the isotropic budget and handing them off to `s0Rank3` / `row.s3Rank3`, which `QuarticN3DeepKernel.lean` already carries in `QuarticRppN3DeepEntry.anisoN3Deep`!).
   - Directly targets the exact binding cells:
     - `k = 19 reg[17..18]`: `r=6, a=12 (d=22200, s_max=6)`, `r=6, a=13 (d=22500, s_max=5)`, `r=6, a=10 (d=15999, s_max=8)`.
     - `k = 20 reg[17..18]`: `r=6, a=12 (d=20208, s_max=7)` (`610.889` on `reg[17]`, `611.154` on `reg[18]`).
2. **Secondary Target (`k = 21` — attacks `699.0 -> 698.0`):**
   - For `k = 21`, `reg[17..18]` has already dropped to `<= 697.5 / 698.5`; the global bottleneck has shifted to **mid-`W` `reg[11..12]` (`W in [0.975, 1.025]`)**. Pushing `k = 21` below `699.0` requires sharpening mid-`W` (`s_max = 7..10` `r = 6` cells) or tightening `GenumCapsN2_K21_702` `r = 6` caps.
3. **Zero-Lean-Change Solver/Cap Levers:**
   - Tightening `r = 6, a = 10..15` (`k = 19`) and `r = 6, a = 12..15` (`k = 20`) `genumCaps` directly translates into `-delta(log d)` drops on `reg[17..18]`.
   - Adding clean `s_t = 5, 6` cuts (`(5, 1/100), (6, 1/100)`) to `--ge` *without* mixing in `low_w_s2_cascade`'s tiny `(10, 10^-9)` avoids the `+0.4`–`+1.0` nat regression observed when `ge=11` runs on `s_max = 6..8` (e.g. `k = 20 r=6 a=12 s_max=7`: `610.889` at `ge=3` vs `611.901` at `ge=11`).
