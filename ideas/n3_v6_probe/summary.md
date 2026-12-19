# Stage B1-B: `K19_V6` / `K20_V6` / `K21_V6` Presets & V6-Only Baseline Probe

## 1. Presets Added (`tools/n2synth/src/caps.rs`)

Added `K19_V6`, `K20_V6`, and `K21_V6` to `CapPreset::from_name`, combining `SpecConeV6R7`'s `scCapConeV6_{18,19,20}Full` (all **22** `r = 6` + **29** `r = 7` tightened caps) with `GenumCapsN2_K19_529`, `GenumCapsN2_K20_611`, and `GenumCapsN2_K21_702`:

| Preset | `k` (`n`) | `caps_mod` / `caps_ident` | `v5_mod` / `v5_def` / `v5_sound` | Overrides |
|---|---|---|---|---|
| `K19_V6` | `19` (`18`) | `GenumCapsN2_K19_529` / `genumCaps18_n2_529` | `SpecConeV6R7` / `scCapConeV6_18Full` / `scCapConeV6_18Full_sound` | 11 `r=5` + 1 `r=6` (`a=9`) + 7 `r=6` (`a=12..18`) + 8 `r=7` (`a=11..18`) = 27 |
| `K20_V6` | `20` (`19`) | `GenumCapsN2_K20_611` / `genumCaps19_n2_k20_611` | `SpecConeV6R7` / `scCapConeV6_19Full` / `scCapConeV6_19Full_sound` | 12 `r=5` + 1 `r=6` (`a=9`) + 7 `r=6` (`a=13..19`) + 10 `r=7` (`a=10..19`) = 30 |
| `K21_V6` | `21` (`20`) | `GenumCapsN2_K21_702` / `genumCaps20_n2_k21_702` | `SpecConeV6R7` / `scCapConeV6_20Full` / `scCapConeV6_20Full_sound` | 12 `r=5` + 2 `r=6` (`a=7,9`) + 8 `r=6` (`a=13..20`) + 11 `r=7` (`a=10..20`) = 33 |

Unit tests in `tools/n2synth/src/caps.rs` (`cap_presets_v6_k19_to_k21`) verify all preset fields, aliases, and `build_n2_caps` outputs against `LonelyRunner/Sieve`. `cargo test --release` passes (`16/16`, `0` warnings) and `cargo build --release` succeeds cleanly.

## 2. Stage B2 `codec.rs` Namespace Note (IMPORTANT)

`LonelyRunner/Sieve/SpecConeV6R6.lean` and `LonelyRunner/Sieve/SpecConeV6R7.lean` define `scCapConeV6_{18,19,20}Full` and `scCapConeV6_{18,19,20}Full_sound` inside `namespace LonelyRunner.RelationCapsSpecConeV6`.

However, `tools/n2synth/src/codec.rs` currently **hardcodes** the `RelationCapsSpecConeV5.` namespace prefix in two places:
1. `emit_full_qcert1_suite` (lines 999–1006): `RelationCapsSpecConeV5.{v5_def}` and `RelationCapsSpecConeV5.{v5_sound}`.
2. `emit_single_region_test` (lines 1454–1455): `RelationCapsSpecConeV5.{v5_def}`.

Therefore, no string in `v5_def` can qualify `RelationCapsSpecConeV6` without a small Stage B2 tweak in `codec.rs` (e.g., selecting `v5_ns = if cfg.v5_mod.starts_with("SpecConeV6") { "RelationCapsSpecConeV6" } else { "RelationCapsSpecConeV5" }` and opening/qualifying with `LonelyRunner.{v5_ns}.{v5_def}`).

## 3. Stock-N2 V6-Only `--single-region` Baseline Probes

All 74 probes were executed with `tools/n2synth/target/release/lr-n2-synth` (`--out-dir /tmp/v6_probe/<label>`), fine W-grid (`reg[11]=[0.975,1.000]`, `reg[12]=[1.000,1.025]`, `reg[17]=[1.280,1.450]`, `reg[18]=[1.450,1.750]`, `reg[19]=[1.750,2.100]`, `reg[20]=[2.100,2.550]`).

### 3.1 `k = 19` (`K19_V6`, `D_0` & `--d512`)

| Mode | Step (`b_prior -> b_round`) | `reg[11]` `[0.975,1]` | `reg[12]` `[1,1.025]` | `reg[17]` `[1.28,1.45]` | `reg[18]` `[1.45,1.75]` | `reg[19]` `[1.75,2.10]` | `reg[20]` `[2.10,2.55]` |
|---|---|---|---|---|---|---|---|
| `D_0` | `532 -> 531.0` | **PASS** (`16.53s`, `5.09 MB`) | **PASS** (`17.30s`, `5.17 MB`) | FAIL | FAIL | FAIL | FAIL |
| `--d512` | `532 -> 531.0` | **PASS** (`21.01s`, `5.53 MB`) | **PASS** (`22.00s`, `5.59 MB`) | FAIL | FAIL | FAIL | FAIL |
| `D_0` | `531 -> 530.0` | FAIL | FAIL | FAIL | FAIL | FAIL | FAIL |
| `--d512` | `531 -> 530.0` | FAIL | FAIL | FAIL | FAIL | FAIL | FAIL |
| `D_0` | `530 -> 529.45` | FAIL | FAIL | FAIL | FAIL | FAIL | FAIL |
| `--d512` | `530 -> 529.45` | FAIL | FAIL | FAIL | FAIL | FAIL | FAIL |

**Summary (`k = 19`)**: V6 caps alone close `reg[11..12]` at `531.0` cleanly (`~17–22s`, `~5.1–5.6 MB`) under both `D_0` and `--d512`, while `reg[17..20]` (`W in [1.28, 2.55]`) remains the primary wall at `531.0`, and both `reg[11..12]` and `reg[17..20]` fail at `530.0` and `529.45` under stock N2.

### 3.2 `k = 20` (`K20_V6`, `D_0`)

| Mode | Step (`b_prior -> b_round`) | `reg[11]` | `reg[12]` | `reg[17]` | `reg[18]` | `reg[19]` | `reg[20]` |
|---|---|---|---|---|---|---|---|
| `D_0` | `611 -> 610.0` | FAIL | FAIL | FAIL | FAIL | FAIL | FAIL |
| `D_0` | `610 -> 609.0` | FAIL | FAIL | FAIL | FAIL | FAIL | FAIL |
| `D_0` | `609 -> 608.0` | FAIL | FAIL | FAIL | FAIL | FAIL | FAIL |

**Summary (`k = 20`)**: Under stock N2 + `D_0`, V6 caps alone do not yet close `610.0`..`608.0` on `reg[11..12]` or `reg[17..20]`.

### 3.3 `k = 21` (`K21_V6`, `D_0`, `B_target = 702.15`)

| Round | `reg[11]` `[0.975,1]` | `reg[12]` `[1,1.025]` | `reg[17]` `[1.28,1.45]` | `reg[18]` `[1.45,1.75]` | `reg[19]` `[1.75,2.10]` | `reg[20]` `[2.10,2.55]` |
|---|---|---|---|---|---|---|
| `boost(920 -> 890)` | **PASS** (`1.51s`, `201 KB`) | **PASS** (`1.89s`, `214 KB`) | **PASS** (`1.78s`, `153 KB`) | **PASS** (`1.86s`, `158 KB`) | **PASS** (`1.84s`, `149 KB`) | **PASS** (`1.71s`, `128 KB`) |
| `boost(890 -> 860)` | **PASS** (`4.37s`, `444 KB`) | **PASS** (`4.10s`, `434 KB`) | **PASS** (`138.49s`, `5.38 MB`) | FAIL | FAIL | FAIL |
| `boost(876 -> 875)` | **PASS** (`0.084s`, `84 KB`) | **PASS** (`0.087s`, `86 KB`) | **PASS** (`2.97s`, `360 KB`) | FAIL | FAIL | FAIL |
| `final(703 -> 702.15)` | **PASS** (`80.35s`, `9.17 MB`) | **PASS** (`76.70s`, `9.19 MB`) | *(not probed)* | *(not probed)* | *(not probed)* | *(not probed)* |

**Summary (`k = 21`)**:
- Final N2 `703 -> 702.15` **already PASSES** `reg[11]` and `reg[12]` with stock N2 + `K21_V6` + `D_0` (`~77–80s`, `~9.18 MB` each)!
- `boost(920 -> 890)` **PASSES** all 6 tested regions (`< 2s`, `< 215 KB` each).
- `boost(876 -> 875)` (with `(20, 6, 19) <= 21500`) **PASSES** `reg[11..12]` (`< 0.1s`) and `reg[17]` (`2.97s`), while `reg[18..20]` (`W in [1.45, 2.55]`) remains the exact remaining boost wall (same for `boost(890 -> 860)`).
