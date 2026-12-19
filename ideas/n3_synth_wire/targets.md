# Stage B2 — Wave N3 (`--mode n3` / `QCert3`) Wiring & Feasible `B_target` Ceilings

This document records the live end-to-end Lean replay verification and multi-region `B_target` ceiling measurements for `tools/n2synth` with `--mode n3` (`QCert3` + `vor2dCert16N3` + `Rank3FlatShiftN3` `aniso3`/multi-level prefix coupling + `QuarticBoostN2Fusion` + `RelationCapsSpecConeV6` namespace dispatch).

## 1. Live End-to-End Lean Replay Verification (`lake env lean TestRegion.lean`)

All 8 `--mode n3 --single-region` runs below synthesized compact `QCert3` `.cert` blobs + `TestRegion.lean` targeting `QuarticN3Kernel` + `QuarticCertCodecN3` + `RelationCapsSpecConeV6`, and replayed in Lean with **`0` errors and `0` warnings**:

| # | `k` | Preset | Profile | Spec (`b_hi:b_lo:boost:ign:final:reg`) | Target `B` | Synth Time | `.cert` Size | Structure | Lean Replay |
|---|---|---|---|---|---:|---:|---:|---|---|
| 1 | 19 | `K19_V6` | `--d512` | `2939/5:2938/5:0:1:0:8` (early-N2 `587.8 -> 587.6`) | `531.5` | `1.25s` | `340,920 B` | `layers=1, ivs=1` | **PASS (0 err, 0 warn)** |
| 2 | 19 | `K19_V6` | `D_0` | `529:528:0:0:1:0` (final `< 529.45`) | `528.0` | `33.90s` | `5,324,954 B` | `layers=10` | **PASS (0 err, 0 warn)** |
| 3 | 19 | `K19_V6` | `D_0` | `531:1059/2:0:0:1:11` (final `531 -> 529.5`) | `529.5` | `32.64s` | `5,445,335 B` | `layers=4` | **PASS (0 err, 0 warn)** |
| 4 | 20 | `K20_V6` | `D_0` | `745:710:1:0:0:6` (Boost `745 -> 710`) | `609.5` | `47.01s` | `1,294,434 B` | `layers=1, ivs=1` | **PASS (0 err, 0 warn)** |
| 5 | 20 | `K20_V6` | `D_0` | `609:607:0:0:1:0` (final `< 609.0`) | `607.0` | `46.95s` | `6,288,899 B` | `layers=9` | **PASS (0 err, 0 warn)** |
| 6 | 20 | `K20_V6` | `D_0` | `611:1219/2:0:0:1:11` (final `611 -> 609.5`) | `609.5` | `73.42s` | `6,701,178 B` | `layers=4, ext` | **PASS (0 err, 0 warn)** |
| 7 | 21 | `K21_V6` | `D_0` | `920:860:1:0:0:6` (Boost `920 -> 860`) | `702.15` | `181.18s` | `2,410,415 B` | `layers=1, ivs=2` | **PASS (0 err, 0 warn)** |
| 8 | 21 | `K21_V6` | `D_0` | `702:700:0:0:1:11` (final `< 702.15`) | `700.0` | `94.52s` | `8,658,579 B` | `layers=9` | **PASS (0 err, 0 warn)** |

## 2. Multi-Region Final-Round `B_target` Ceiling Matrix

All probes use `--mode n3` on the `K19_V6`, `K20_V6`, `K21_V6` presets (`SpecConeV6` R7 caps) across the binding mid-`W` (`reg[8]`, `reg[11]`, `reg[12]`) and high-`W` (`reg[17..20]`) regions.

### 2.1 `k = 19` (`K19_V6`, `n = 18`)

| Region | `W` Range | Profile | Feasible `B` (PASS) | Synth Time | `.cert` Size | Infeasible Probe & Wall |
|---|---|---|---:|---:|---:|---|
| `reg[0]` | `[0.50, 0.56]` | `D_0` | **`528.0`** | `33.9s` | `5.32 MB` | — |
| `reg[8]` | `[0.88, 0.92]` | `D_0` | **`530.0`** | `34.5s` | `5.36 MB` | — |
| `reg[11]` | `[0.97, 1.00]` | `D_0` | **`529.5`** | `31.7s` | `5.45 MB` | `529.45` fails at `r=6, a=10 (d=15999, s_max=8)` (`529.472`, `+0.022` nats); stock N2 `K19_V6` fails at `530.0` |
| `reg[12]` | `[1.00, 1.025]` | `D_0` | **`530.0`** | `34.6s` | `5.25 MB` | — |
| `reg[17]` | `[1.28, 1.40]` | `D_0` | **`532.0`** | `31.9s` | `4.39 MB` | `531.5` fails at `r=6, a=15 (d=22600, s_max=3)` (`531.941`); `r=5` passes uncut at `530.825` |
| `reg[17]` | `[1.28, 1.40]` | `--d512` | **`532.0`** | `36.9s` | `4.66 MB` | Same `r=6, a=15` wall below `531.95` |
| `reg[18]` | `[1.40, 1.58]` | `D_0` | **`532.0`** | `35.1s` | `4.55 MB` | — |
| `reg[19]` | `[1.58, 1.90]` | `D_0` | **`532.0`** | `14.9s` | `2.65 MB` | — |
| `reg[20]` | `[1.90, 2.55]` | `D_0` | **`532.0`** | `1.2s` | `1.13 MB` | — |

### 2.2 `k = 20` (`K20_V6`, `n = 19`)

| Region | `W` Range | Profile | Feasible `B` (PASS) | Synth Time | `.cert` Size | Infeasible Probe & Wall |
|---|---|---|---:|---:|---:|---|
| `reg[0]` | `[0.50, 0.56]` | `D_0` | **`607.0`** | `47.0s` | `6.29 MB` | — |
| `reg[8]` | `[0.88, 0.92]` | `D_0` | **`610.0`** | `76.7s` | `6.66 MB` | — |
| `reg[11]` | `[0.97, 1.00]` | `D_0` | **`609.5`** | `73.6s` | `6.70 MB` | Stock N2 `K20_V6` fails at `610.0` |
| `reg[12]` | `[1.00, 1.025]` | `D_0` | **`610.0`** | `74.6s` | `6.59 MB` | — |
| `reg[17]` | `[1.28, 1.40]` | `D_0` | **`612.0`** | `39.9s` | `5.73 MB` | `610.5` fails at `r=6` low-`s_max` wall |
| `reg[17]` | `[1.28, 1.40]` | `--d512` | **`612.0`** | `44.7s` | `5.89 MB` | — |
| `reg[18]` | `[1.40, 1.58]` | `D_0` | **`612.0`** | `47.6s` | `5.67 MB` | — |
| `reg[19]` | `[1.58, 1.90]` | `D_0` | **`612.0`** | `18.5s` | `3.22 MB` | — |
| `reg[20]` | `[1.90, 2.55]` | `D_0` | **`612.0`** | `1.4s` | `1.33 MB` | — |

### 2.3 `k = 21` (`K21_V6`, `n = 20`)

| Region | `W` Range | Profile | Feasible `B` (PASS) | Synth Time | `.cert` Size | Infeasible Probe & Wall |
|---|---|---|---:|---:|---:|---|
| `reg[8]` | `[0.88, 0.92]` | `D_0` | **`701.0`** | `78.5s` | `7.22 MB` | — |
| `reg[11]` | `[0.97, 1.00]` | `D_0` | **`699.0`** | `95.0s` | `9.11 MB` | `698.0` fails; **`-3.15` nats below `702.15`!** (`700.0` also Lean-replayed) |
| `reg[12]` | `[1.00, 1.025]` | `D_0` | **`701.0`** | `82.2s` | `8.19 MB` | — |
| `reg[17]` | `[1.28, 1.40]` | `D_0` | **`701.0`** | `69.4s` | `8.85 MB` | Also passes `702.0` (`66.5s`, `8.49 MB`) |
| `reg[17]` | `[1.28, 1.40]` | `--d512` | **`702.0`** | `72.1s` | `8.67 MB` | — |
| `reg[18]` | `[1.40, 1.58]` | `D_0` | **`702.0`** | `61.0s` | `8.29 MB` | — |
| `reg[19]` | `[1.58, 1.90]` | `D_0` | **`702.0`** | `32.4s` | `4.66 MB` | — |
| `reg[20]` | `[1.90, 2.55]` | `D_0` | **`702.0`** | `2.0s` | `1.89 MB` | — |

## 3. Physics Shift Under Wave N3

1. **`r = 5` is no longer the binding wall:** `Rank3FlatShiftN3` `aniso3` (`s = j - 2, lam = 0`) + multi-level prefix coupling (`checkLiftJ2Hkz3CoupledQ`, `checkLiftCoupledD1Hkz3Q`, `checkLiftJ3D2CoupledQ`) drops `r = 5` by `5–9` nats. On `k = 19 reg[17]`, `r = 5` passes `531.0` uncut at `530.825`.
2. **New binding wall on `reg[17..18]`:** `r = 6` with small `s_max` (`s_max = 3..6`), where `aniso3` only applies up to `j = s_max + 2`. For `k = 19 reg[17]`, `r = 6, a = 15 (d = 22600, s_max = 3)` sits at `531.941`. Tighter `r = 6, a = 12..15` caps (or `--region-split` on `reg[17..18]`) directly unlock `529.5` for `k = 19` and `609.5` for `k = 20`.
3. **Boost & early-N2 completely unclogged:**
   - `k = 19 --d512` early-N2 (`587.8 -> 587.6`) closes in `1.25s` (`341 KB`, single interval) via `QuarticBoostN2Fusion` unconditional Edmonds + Sharp Branch A/B.
   - `k = 20` Boost (`745 -> 710 reg[6]`) closes in `47.0s` (`1.29 MB`, single interval).
   - `k = 21` Boost (`920 -> 860 reg[6]`) closes in `181.2s` (`2.41 MB`, 2 intervals).

## 4. Recommended Stage B3 Full-Ladder `B_target`s

| `k` | Preset | Profile | Recommended Safe Full-Ladder `B_target` (0 splits) | Aggressive `B_target` (with `--region-split` on `reg[17..18]`) | Notes |
|---|---|---|---|---|---|
| `19` | `K19_V6` | `D_0` & `--d512` | **`532.0`** | `531.5` (or `529.5` if `r=6` `a=12..15` caps tighten) | `--d512` early-N2 `587.8->587.6` is now unclogged (`1.25s`), unlocking full-ladder `k = 19 D_512`! |
| `20` | `K20_V6` | `D_0` & `--d512` | **`612.0`** | `611.5` | Boost `745->710` unclogged (`47.0s`); mid-`W` (`reg[11]`) reaches `609.5`. |
| `21` | `K21_V6` | `D_0` & `--d512` | **`702.0`** | **`701.0`** | **Immediate full-ladder win below `702.15`!** Every tested region (`reg[8,11,12,17..20]`) passes `702.0` cleanly with zero splits; `reg[11]` reaches `699.0` (`-3.15` nats). |
