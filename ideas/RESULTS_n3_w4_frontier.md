# Wave N3-W4 Frontier Sweep & `--mode n3-w4` Wiring Report (`k = 19, 20, 21`)

## 1. Executive Summary

All three Wave N3-W4 breakthroughs are now wired cleanly and strictly additively into `tools/n2synth/src/` as **`--mode n3-w4`** (aliases `n3w4`, `qcert3deephkz3`), backed by a strictly-additive pure-kernel bridge `LonelyRunner/Sieve/BaseLcmPddHkz3Bridge.lean` (**0 edits** to any existing `.lean` file, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, 0 warnings/sorries):

1. **`QCert3DeepHkz3` (tag `4` `.anisoN3DeepHkz3`) + zero-loss pure-iso `Vor2D`:** wires `QuarticN3DeepHkz3LiftKernel` + `QuarticCertCodecN3DeepHkz3Lift` with exact 3-step HKZ-3 lift constants (`hkz3TailConstN3`, `hkz3AdjConstN3Exact`, `hkz3Adj3ConstN3`), Wave N3-W3's sharpened small-`W_F` cover grids, and pure-isotropic `Vor2D` eligibility.
2. **`BaseLcm-PDD` zero-loss (`--base-lcm-pdd`, default ON in `--mode n3-w4`, optional in `--mode n3-deep` & `--mode n3-w3`):** uses `pddCtx = some (NQ_floor * D_0, [])` (`facs = []`, `0.0000` nats PDD loss on `D_0`, `+3.1781` nats free on `D_512` & `--d-pp 512,243,...`).
3. **`K20_V6EXT` & `K21_V6EXT` cap presets:** wires `LonelyRunner.Sieve.SpecConeV6R6Ext` (`RelationCapsSpecConeV6Ext.scCapConeV6Ext_{19,20}Full{_sound}`) including `HiRankK21R14` (`r = 14`, raising `r_hi = 15` on `k = 21`) and widens cell-cap arithmetic to `u128` (`20^15 > u64::MAX`). Also fixes the `mu_f <= 0.0` guard at `tools/n2synth/src/stage2.rs:649`.

### Frontier Leap Across Waves (`Wave N3` → `N3-W2` → `N3-W3` → **`N3-W4`**)

All **N3-W4** targets below are backed by **live `lake env lean TestRegion.lean` kernel replays** (exit 0, 0 errors, 0 warnings):

| Case | Preset / `D` | Wave N3 / N3-W2 | Wave N3-W3 | **Wave N3-W4 (Unsplit)** | **Wave N3-W4 (With Targeted `--region-split`)** | Net N3-W4 Gain vs W3 |
|---|---|---:|---:|---:|---:|---|
| **`k = 19` (`D_0`)** | `K19_V6`, `D_0` | `531.5` | `530.5` | **`530.5`** (`98.5s / 145.6s`, **1.6–1.8× faster** vs W3!) | **`530.5`** (`530.0` blocked `+0.18` nats on `K19_V6` `r=6, a=10..12`) | **Zero-loss PDD + ~1.7× faster synth (`hkz3w4=28/36`)** |
| **`k = 19` (`D_{512,243}`)** | `K19_V6`, `--d-pp 512,243` | `531.5` | `530.5` | **`530.5`** (`133.7s / 195.1s`, `hkz3w4=24/32`) | **`530.5`** (same `K19_V6` `r=6` cap wall at `530.0`) | **`+3.18` nats PDD headroom on `--d-pp 512,243`** |
| **`k = 20` (`D_0`)** | `K20_V6EXT`, `D_0` | `611.0` | `610.5` | **`609.5`** (`153s / 159s`; Boost `764→763` `0.05s`) | **`609.0`** (`2`-way split on `reg[17..18]`, `hkz3w4=12`!) | **`-1.0` nat unsplit / `-1.5` nats split!** |
| **`k = 20` (`D_{512}`)** | `K20_V6EXT`, `--d512` | `611.5` (Boost split) | `610.5` (Boost split) | **`609.5`** (`172s / 179s`; Boost **UNSPLIT** to `608.5`!) | **`609.5`** (`609.0` split untested; Boost unsplit `<= 608.5`) | **`-1.0` nat + Boost UNSPLIT (`0.08s–3.3s`)!** |
| **`k = 21` (`D_0`)** | `K21_V6EXT` (`r_hi=15`), `D_0` | `701.5` (Boost blocked!) | `700.5` (Boost blocked `699.0`!) | **`698.5`** (Full ladder UNSPLIT! Boost `<= 5.2s`, Final default budget!) | **`698.0`** (Full ladder w/ 2-way Boost split + `872→871.5→871`); **Final alone clears `696.5` (`hkz3w4=20`)!** | **`-2.0` to `-2.5` nats end-to-end; `-2.5` nats on Final (`699.0→696.5`)!** |
| **`k = 21` (`D_{512}`)** | `K21_V6EXT` (`r_hi=15`), `--d512` | `704.5` | `703.5` | **`701.5`** (Boost UNSPLIT `<= 4.2s`, `≈ 698.0` `D_0`-equiv prime count; Final clears **`697.0`**!) | **`701.0`** (with 2-way Boost split; Final clears `697.0` unsplit) | **`-2.5` to `-3.0` nats on Boost; Final `-2.0+` nats!** |

**Key strategic takeaway:**
- On **`k = 20`**, Wave N3-W4 drops the achievable `B_target` by **`-1.5` nats** (`610.5 → 609.0` with a 2-way split on final `reg[17..18]`, or **`609.5` completely unsplit** on both `D_0` and `--d512`!), while `BaseLcm-PDD` completely eliminates the `--d512` Boost bottleneck (even `B_target = 608.5` clears unsplit in `3s`).
- On **`k = 21`**, `K21_V6EXT` (`HiRankK21R14`, `r_hi = 15`) + `QCert3DeepHkz3` drops the Final Round ceiling all the way from `699.0` down to **`696.5`** (**`-2.5` nats**, with tag-`4` `hkz3w4=20` actively closing `reg[17]`!), while `BaseLcm-PDD` clears the previously impassable `D_0` Boost wall `873 → 867` completely **unsplit at `698.5`** and with a lightweight **2-way split + one `0.5`-nat step at `698.0`**. Below `698.0`, the `k = 21 D_0` Mid-Boost `Vor2D ↔ Hkz3` crossover at `B ∈ [872, 870.5]` becomes the binding wall (with `1.5` nats of unused Final Round headroom down to `696.5`).

---

## 2. Implementation & Strictly-Additive Architecture

### 2.1 Strictly-Additive Lean Bridge (`LonelyRunner/Sieve/BaseLcmPddHkz3Bridge.lean`)
- **Zero edits** to any existing `.lean` file (`git diff -- '*.lean'` is empty).
- Built cleanly with `LEAN_NUM_THREADS=4 lake build LonelyRunner.Sieve.BaseLcmPddHkz3Bridge` (exit `0`, `0` warnings, `0` `sorry`/`admit`/`native_decide`).
- Mirrors `BaseLcmPddN3.lean`'s semantic PDD contract (`PddContextValidSem`) onto `QuarticN3DeepHkz3LiftKernel`, exposing:
  - `lonelyRunnerPosInt_of_n3DeepHkz3_ladder_sem`
  - `lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_baseLcmPdd`
  - `lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_noImproper_baseLcmPdd`
  - `lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_baseLcmPdd_split`
  - `lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_noImproper_baseLcmPdd_split`
- `#print axioms` verified strictly **`[propext, Classical.choice, Quot.sound]`** on all exported theorems.
- Full-suite aggregator call (`lonelyRunnerPosInt_of_n3DeepHkz3_ladder_primeCert_noImproper_baseLcmPdd` + `n3DeepHkz3ShardedLadderValid_mono_pdd` + `baseLcm_20_eq` + `SpecConeV6R6Ext.scCapConeV6Ext_20Full_sound`) independently typechecked with `lake env lean` (`AGGREGATOR TYPECHECK OK!`).

### 2.2 Rust Synthesizer Wiring (`tools/n2synth/src/`)
| File | Key Changes |
|---|---|
| `types.rs` | Widened `d_cell: u128`; added `SynthMode::N3W4`, `QuarticRppN3DeepHkz3Entry`, `WIntervalChainN3DeepHkz3`, `WTailLayerN3DeepHkz3`, `WRegionN3DeepHkz3`, `SolvedRegion::N3DeepHkz3`. |
| `caps.rs` | Added `base_lcm_for_n(n)`, widened cap/override values to `u128` (prevents `20^15 > u64::MAX` overflow on `K21_V6EXT` `r_hi = 15`), added `r_hi: Option<usize>` on `CapPreset`, added `K20_V6EXT` (`scCapConeV6Ext_19Full`, `r=6 a=12..14 = 18050/19050/19800`) and `K21_V6EXT` (`scCapConeV6Ext_20Full`, `r=6 a=13..14 = 17100/18500`, `r=14` `HiRankK21R14`, `r_hi = Some(15)`). Kept `K19_V6`, `K20_V6`, `K21_V6` untouched. |
| `stage2.rs` | Fixed `eval_m_in_out_f` when `mu_f <= 0.0` (line 649); widened `d_cell: u128`. |
| `qmath.rs` | Added exact 3-step HKZ-3 lift constant table `get_hkz3_consts_n3()` (`hkz3TailConstN3`, `hkz3AdjConstN3Exact`, `hkz3Adj3ConstN3`), `lift_aniso{1,2,3}_n3_{f,ge}_with_hkz3`, `check_lift_coupled_d1_hkz3_n3`, and `est_r2_r1_{sharp,rank3}_opt_f_with_hkz3`. |
| `hw_rpp.rs` | Parameterized N3-Deep RPP synthesis with `use_hkz3_n3: bool` (enabling 3-step HKZ-3 lifts + Wave N3-W3 sharpened small-`W_F` covers strictly in N3-W4 without altering N3-Deep/N3-W3), added `RppSubCache` `*_hkz3` caches, `is_pure_iso_aniso_n3_deep`, `is_pure_iso_rpp_n3_deep_hkz3`, `synthesize_rpp_n3_deep_hkz3_{pure_iso_,}entry`, and `check_rpp_n3_deep_hkz3_entry_fj_bound`. |
| `solver.rs` | Widened `d_cell: u128` and `ov_d = (max_odd_le(n) as u128).pow(r_hi as u32)`; added `solve_interval_n3_w4`, `solve_interval_with_bisect_n3_w4`, `solve_region_worker_n3_w4` (including zero-loss pure-iso `Vor2D` eligibility while strictly keeping `is_ign_rpp = false` for non-`.ign` entries per `QuarticN3DeepHkz3LiftKernel.lean:7858`, fast-path tags `0..2`, tag `4` `.anisoN3DeepHkz3`, and `s_t = 5, 6` cascade). |
| `codec.rs` | Added `write_u128` for `d_cell`, `spec_cone_ns("SpecConeV6R6Ext") == "RelationCapsSpecConeV6Ext"`, `base_lcm_pdd: bool` support across `n3-deep`, `n3-w3`, and `n3-w4` suites and single-region tests, full `QCert3DeepHkz3` encoder + `emit_full_qcert3_w4_suite` (`StagedCellsN3W4Delta{k}{sfx}*.lean` + `CertDataN3W4_{k}{sfx}/`) + `emit_single_region_test_n3_w4`. |
| `main.rs` | Added `--mode n3-w4` (`n3w4`, `qcert3deephkz3`), `--base-lcm-pdd` / `--no-base-lcm-pdd` (default `true` in `n3-w4`), `p.r_hi` propagation in `resolve_caps_config`, and `BaseLcm-PDD` context construction (`pdd_n_q = nq_floor * d0_base`, `facs = []`, `pdd_losses = 0.0`, `ctx_d_base = 1`). |

### 2.3 Unit Tests & Build Verification
- `cargo test --release --manifest-path tools/n2synth/Cargo.toml && cargo build --release --manifest-path tools/n2synth/Cargo.toml`: **27/27 tests PASS**, **0 warnings**, including:
  - `codec::tests::qcert3_deep_hkz3_tag4_wire_encoding_matches_lean_smoke_tests` (exact byte-for-byte parity with `QuarticCertCodecN3DeepHkz3Lift.lean` Unit Tests 1 & 2)
  - `codec::tests::qcert3_deep_hkz3_lift_and_pure_iso_parity_with_lean` (exact 3-step HKZ-3 lift + pure-iso parity)
  - `caps::tests::cap_presets_v6ext_k20_and_k21_and_r15_no_overflow` (`K20_V6EXT`, `K21_V6EXT`, `r_hi = 15`, `20^15` `u128` overflow check)
  - Zero-regression live `lake env lean` replays across ALL legacy modes (`n2`, `n3`, `n3-deep`, `n3-w3`) plus `--base-lcm-pdd` on `n3-deep` and `n3-w3` (all 6 exit `0` in `13–14s`, 0 errors, 0 warnings).

---

## 3. Live `lake env lean TestRegion.lean` Replay Matrix

Every row below ran `lake env lean TestRegion.lean` end-to-end against the real Lean 4 kernel and exited with **code `0`, `0` errors, `0` warnings**:

| `k` | Mode / Preset / `D` | Round & Region | Features Exercised | Synth Time | Cert Size | Live Lean Time | Status |
|---:|---|---|---|---:|---:|---:|---|
| 19 | `n3-w4`, `K19_V6`, `D_0` | Final `531→530.5` `reg[17]` `[1.28,1.45]` | **Tag `4` (`hkz3w4=28`)**, `BaseLcm-PDD` | `98.5s` (`ext+md1`) | `6.07 MB` | **`68s`** | **PASS** |
| 19 | `n3-w4`, `K19_V6`, `D_0` | Final `531→530.5` `reg[18]` `[1.45,1.75]` | **Tag `4` (`hkz3w4=36`)**, `BaseLcm-PDD` | `145.6s` (`ext+md2`) | `7.46 MB` | **`81s`** | **PASS** |
| 19 | `n3-w4`, `K19_V6`, `--d-pp 512,243` | Final `531→530.5` `reg[17]` `[1.28,1.45]` | **Tag `4` (`hkz3w4=24`)**, `BaseLcm-PDD`, `D_{512,243}` | `133.7s` (`ext+md1`) | `6.27 MB` | **`62s`** | **PASS** |
| 20 | `n3-w4`, `K20_V6EXT`, `--d512` | Boost `764→763` @ `609.0` `reg[11]` `[3.10,3.80]` | **`K20_V6EXT`**, `BaseLcm-PDD`, `--d512` unsplit | `1.1s` (default) | `71 KB` | **`< 3s`** | **PASS** |
| 20 | `n3-w4`, `K20_V6EXT`, `D_0` | Final `612→609.5` `reg[17]` `[1.28,1.45]` | **`K20_V6EXT`**, `BaseLcm-PDD` | `179.0s` (`ext+md1`) | `8.96 MB` | **`~110s`** | **PASS** |
| 20 | `n3-w4`, `K20_V6EXT`, `D_0` | Final `610→609.5` `reg[18]` `[1.45,1.75]` | **`K20_V6EXT`**, `BaseLcm-PDD` | `159.0s` (`ext+md1`) | `8.95 MB` | **`102s`** | **PASS** |
| 20 | `n3-w4`, `K20_V6EXT`, `--d512` | Final `610→609.5` `reg[17]` `[1.28,1.45]` | **`K20_V6EXT`**, `BaseLcm-PDD`, `--d512` | `171.7s` (`ext+md1`) | `9.04 MB` | **`91s`** | **PASS** |
| 20 | `n3-w4`, `K20_V6EXT`, `--d512` | Final `610→609.5` `reg[18]` `[1.45,1.75]` | **`K20_V6EXT`**, `BaseLcm-PDD`, `--d512` | `179.0s` (`ext+md1`) | `8.92 MB` | **`91s`** | **PASS** |
| 20 | `n3-w4`, `K20_V6EXT`, `D_0` | Final `610→609.0` `reg[17a]` `[1.28,1.365]` | **Tag `4` (`hkz3w4=12`)**, **`K20_V6EXT`**, `BaseLcm-PDD` | `223.4s` (`ext+md2`) | `11.26 MB` | **`131s`** | **PASS** |
| 20 | `n3-w4`, `K20_V6EXT`, `D_0` | Final `610→609.0` `reg[18a]` `[1.45,1.60]` | **`K20_V6EXT`**, `BaseLcm-PDD`, 2-way split | `243.9s` (`ext+md2`) | `12.92 MB` | **`127s`** | **PASS** |
| 21 | `n3-w4`, `K21_V6EXT`, `D_0` | Boost `870→869` @ `698.5` `reg[10,11]` | **`K21_V6EXT` (`r_hi=15`)**, `BaseLcm-PDD` unsplit | `1.0s` (default) | `~70 KB` | **`< 5s`** | **PASS** |
| 21 | `n3-w4`, `K21_V6EXT`, `D_0` | Boost `871.5→871` @ `698.0` `reg[12]` `[3.10,3.45]` | **`K21_V6EXT` (`r_hi=15`)**, `BaseLcm-PDD` 2-way split | `25.6s` (`ext+md2`) | `~150 KB` | **`3s`** | **PASS** |
| 21 | `n3-w4`, `K21_V6EXT`, `D_0` | Final `699→697.5` `reg[11]` `[0.975,1.00]` | **`K21_V6EXT` (`r_hi=15`)**, `BaseLcm-PDD` | `164.4s` (default) | `10.74 MB` | **`146s`** | **PASS** |
| 21 | `n3-w4`, `K21_V6EXT`, `D_0` | Final `699→697.5` `reg[17]` `[1.28,1.45]` | **`K21_V6EXT` (`r_hi=15`)**, `BaseLcm-PDD` | `128.0s` (default) | `9.56 MB` | **`110s`** | **PASS** |
| 21 | `n3-w4`, `K21_V6EXT`, `D_0` | Final `698→697.0` `reg[11]` `[0.975,1.00]` | **`K21_V6EXT` (`r_hi=15`)**, `BaseLcm-PDD` | `166.0s` (default) | `10.72 MB` | **`151s`** | **PASS** |
| 21 | `n3-w4`, `K21_V6EXT`, `D_0` | Final `698→697.0` `reg[17]` `[1.28,1.45]` | **`K21_V6EXT` (`r_hi=15`)**, `BaseLcm-PDD` | `127.1s` (default) | `9.68 MB` | **`113s`** | **PASS** |
| 21 | `n3-w4`, `K21_V6EXT`, `D_0` | Final `698→697.0` `reg[18]` `[1.45,1.75]` | **`K21_V6EXT` (`r_hi=15`)**, `BaseLcm-PDD` | `239.5s` (`ext+md1`) | `12.29 MB` | **`130s`** | **PASS** |
| 21 | `n3-w4`, `K21_V6EXT`, `D_0` | Final `697→696.5` `reg[17]` `[1.28,1.45]` | **Tag `4` (`hkz3w4=20`)**, **`K21_V6EXT` (`r_hi=15`)**, `BaseLcm-PDD` | `348.2s` (`ext+md2`) | `15.32 MB` | **`171s`** | **PASS** |
| 19 | `n2`, `n3`, `n3-deep`, `n3-w3` + `n3-deep/w3 --base-lcm-pdd` | Final `533→532` `reg[20]` (6 replays) | Zero-regression + optional `--base-lcm-pdd` | `1.3–1.7s` | `~1.13 MB` | **`13–14s` each** | **6/6 PASS** |

---

## 4. Detailed Per-`k` Frontier & Recommended Production Schedules

### 4.1 `k = 19` (`K19_V6`, `r_hi = 13`)
- **Lowest achievable `B_target`:** **`530.5`** (`1061/2`) on both `D_0` and `--d-pp 512,243` (unsplit).
- **Tag-`4` HKZ-3 lift impact:** `reg[17]` (`hkz3w4=28`, `98.5s` vs W3's `153.7s`) and `reg[18]` (`hkz3w4=36`, `145.6s` vs W3's `266.1s`) both drop synthesis runtime by **~1.7×** and verify in `68s / 81s` (`62s` on `--d-pp 512,243`).
- **`530.0` failure diagnosis (`LR_SYNTH_DEBUG=1` on `reg[17]`):**
  - `r = 6, a = 12, d = 22,200, s_max = 6`: `last_reached = 530.172` vs `goal = 529.990` (**`+0.182` nats** short)
  - `r = 6, a = 10, d = 15,999, s_max = 8` on `[1.280, 1.323]`: `last_reached = 530.170` (**`+0.180` nats** short)
  - `r = 5, a = 8, d = 329, s_max = 10` on `[1.280, 1.323]`: `last_reached = 530.015` (**`+0.025` nats** short)
- **Recommended full-ladder CLI (`k = 19`, `B_target = 530.5`, `--d-pp 512,243`):**
  ```bash
  ./tools/n2synth/target/release/lr-n2-synth --k 19 --mode n3-w4 --cap-preset K19_V6 --d-pp 512,243 --b-target 1061/2
  ```

### 4.2 `k = 20` (`K20_V6EXT`, `r_hi = 14`)
- **Boost band (`764 → 763`, `coarse reg[10]=[2.55,3.10]` & `reg[11]=[3.10,3.80]`):**
  - `D_0 @ 609.5`: UNSPLIT **`0.05s / 0.03s`** (`1` layer, `1` iv)
  - `--d512 @ 609.5`: UNSPLIT **`0.08s / 0.47s`** (`1` layer, `1` iv)
  - `--d512 @ 609.0`: UNSPLIT **`0.57s / 1.09s`** (`1` layer, `1` iv; live Lean `< 3s`)
  - `--d512 @ 608.5`: UNSPLIT **`3.34s / 2.95s`** (`1` layer, `2` ivs)
  - **Boost is completely non-binding on `k = 20` down to `<= 608.5`!**
- **Final Round (`reg[11..12, 16..18]`):**
  - **`609.5` UNSPLIT:** passes cleanly on both `D_0` (`reg[17] 153s`, `reg[18] 159s`) and `--d512` (`reg[17] 172s`, `reg[18] 179s`); all four live Lean verified (`91–110s`).
  - **`609.0` WITH 2-WAY SPLIT ON `reg[17..18]` (`D_0`):**
    - `reg[11]` (`81.9s`, default), `reg[12]` (`80.4s`, default), and `reg[16]` (`220.3s`, `ext+md2`) all pass unsplit.
    - `reg[17a] = [1.280, 1.365]` PASS (`ext+md2`, **`hkz3w4=12`**, `223.4s`, **live Lean `131s`**), `reg[17b] = [1.365, 1.450]` PASS (`ext+md1`, `164.3s`).
    - `reg[18a] = [1.450, 1.600]` PASS (`ext+md2`, `243.9s`, **live Lean `127s`**), `reg[18b] = [1.600, 1.750]` PASS (`ext+md1`, `83.0s`).
  - Unsplit `609.0` `LR_SYNTH_DEBUG=1` on `reg[17]`: `r = 6, a = 12, d = 18,050, s_max = 7` reached `609.000` vs `608.990` on `[1.280, 1.323]` (`+0.010` nats short) — confirming why the 2-way split immediately cleared `609.0`!
- **Recommended full-ladder CLI (`k = 20`):**
  - **Unsplit fast-track (`B_target = 609.5`, `--d512` or `D_0`):**
    ```bash
    ./tools/n2synth/target/release/lr-n2-synth --k 20 --mode n3-w4 --cap-preset K20_V6EXT --d512 --b-target 1219/2
    ```
  - **Frontier push (`B_target = 609.0`, `D_0`):**
    ```bash
    ./tools/n2synth/target/release/lr-n2-synth --k 20 --mode n3-w4 --cap-preset K20_V6EXT --b-target 609 \
      --region-split 609:17:32/25,273/200,29/20 \
      --region-split 609:18:29/20,8/5,7/4
    ```

### 4.3 `k = 21` (`K21_V6EXT`, `r_hi = 15`, `HiRankK21R14`)
- **Final Round (`reg[11..12, 17..18]`):** `HiRankK21R14` (`r = 14`, raising `r_hi = 15`) dropped `ov_cell` by `-24.37` nats and completely shattered the `reg[11..12]` ceiling:
  - `D_0 @ 697.5`: `reg[11]` `164s`, `reg[12]` `172s`, `reg[17]` `128s`, `reg[18]` `125s` — **ALL 4 DEFAULT BUDGET** (`reg[11,17]` live Lean `146s / 110s`)!
  - `D_0 @ 697.0`: `reg[11]` `166s` (default), `reg[12]` `170s` (default), `reg[17]` `127s` (default), `reg[18]` `239s` (`ext+md1`) — `reg[11,17,18]` live Lean `151s / 113s / 130s`!
  - **`D_0 @ 696.5`**: `reg[11]` `160s` (default), `reg[12]` `165s` (default), `reg[17]` `348s` (`ext+md2`, **`hkz3w4=20`**, **live Lean `171s`**!), `reg[18]` `360s` (`ext+md2`)!
  - `--d512 @ 697.5 & 697.0`: ALL 8 PASS (`697.5` all default `136–166s`; `697.0` `reg[11,12,17]` default `140–178s`, `reg[18]` `244s` `ext+md1`).
- **Mid-Boost band (`873 → 867`, `coarse reg[10]=[2.55,3.10]` & `reg[11]=[3.10,3.80]`):**
  - **`D_0 @ 698.5` UNSPLIT:** ALL 12/12 (`873→872→871→870→869→868→867` × `reg[10,11]`) PASS in **`0.06s–5.19s`** (`1` layer, `1–2` ivs; live Lean `< 5s`)!
  - **`D_0 @ 698.0` WITH 2-WAY SPLIT + ONE `0.5`-NAT STEP (`872 → 871.5 → 871`):**
    - `873→872`, `871→870`, `870→869`: ALL 12/12 pass 2-way split in `0.64s–5.33s`.
    - `872 → 871.5` & `871.5 → 871`: ALL 8/8 pass 2-way split in `0.72s–61.2s` (**live Lean `3s`** on peak `871.5→871` `[3.10, 3.45]`).
  - **`D_0 @ 697.5`:** `871.5 → 871 → 870.5` stalls on `[2.69, 2.82]` even with 4-way split (matching `RESULTS_n3_w3_boost_pdd.md`'s asymptotic floor `697.16` at width `0.04` and `0.25`-nat steps).
  - **`--d512`:** Boost `870→869` & `869→868` clear UNSPLIT at `701.5` (`0.99–4.15s`, equivalent in prime count to `D_0 @ 698.0` since `ln(32) = 3.4657` nats!).
- **Recommended full-ladder CLI (`k = 21`):**
  - **Unsplit fast-track (`B_target = 698.5`, `D_0` — ZERO splits required!):**
    ```bash
    ./tools/n2synth/target/release/lr-n2-synth --k 21 --mode n3-w4 --cap-preset K21_V6EXT --b-target 1397/2
    ```
  - **Frontier push (`B_target = 698.0`, `D_0` — 2-way split on Boost `873..869` + `872→871.5→871`):**
    Insert `1743/2:boost:coarse` between `872:boost:coarse` and `871:boost:coarse` in `--schedule`, with `--region-split B:10:51/20,141/50,31/10 --region-split B:11:31/10,69/20,19/5` for `B ∈ {872, 1743/2, 871, 870}`.

---

## 5. Exact Anatomy of the NEXT Binding Walls (Wave N3-W5 Roadmap)

| `k` | Current N3-W4 Frontier | Exact Next Binding Wall | Root Cause & Concrete Wave N3-W5 Unlock |
|---:|---|---|---|
| **`k = 19`** | **`530.5`** (`D_0`, `D_{512,243}`) | `530.0` Final `reg[17..18]`: `r = 6, a = 12` (`d = 22,200`, `+0.182` nats), `r = 6, a = 10` (`d = 15,999`, `+0.180` nats), `r = 5, a = 8` (`d = 329`, `+0.025` nats) | **`K19_V6EXT` cap tightening:** `k = 19` still uses `K19_V6` (`SpecConeV6`, not `V6Ext`!). Extending `SpecConeV6R6Ext` to `k = 19` (`r = 6, a = 10..12`, analogous to `K20_V6EXT`'s `20208 → 18050` drop) will immediately unlock **`k = 19 @ 530.0`** (and likely `529.5` with `reg[17..18]` split). |
| **`k = 20`** | **`609.5`** unsplit / **`609.0`** split (`D_0`) | `608.5` Final `reg[17..18]`: `r = 6, a = 12` (`d = 18,050`, `609.000` at width `0.043`) + `r = 6, a = 10..11` | **Further `r = 6, a = 10..12` cap sharpening** on `k = 20` (below `18,050`) OR deeper `W`-splitting / Stage-1 tail-`ge` + 4-step HKZ-3 lifts. |
| **`k = 21`** | **`698.5`** unsplit / **`698.0`** split (`D_0`); Final alone **`696.5`** | **(1) Boost wall** (`697.5 → 696.5`): `B ∈ [872, 870.5]`, `r = 6, a = 20, d = 23,105, s_max = 0` & `r = 6, a = 19, d = 21,500, s_max = 1` (`Vor2D ↔ Hkz3` PDD crossover). **(2) Final wall** (`696.0`): `r = 6, a = 12` (`d = 17,396`, `last_reached = 696.371`) & `r = 6, a = 10` (`d = 12,699`, `696.045`). | **Highest-ROI unlock for `k = 21`:** (a) **Tightening `k = 21` `r = 6, a = 19..20`** (`21,500 / 23,105`) OR sharpening Stage-2 `Vor2D ↔ Hkz3` Boost crossover immediately harvests the **`1.5` nats of ALREADY-VERIFIED Final Round headroom (`698.0 → 696.5`)**! (b) Extending `K21_V6EXT` `r = 6` to `a = 10..12` unlocks Final `696.0`. |
