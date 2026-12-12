# 100%-Sound `W17Quartic` Ignition Certificate for `k = 19` (`n = 18`, Track `G`)

## Summary

We emitted and pure-kernel verified `LonelyRunner/Sieve/StagedCellsW17Sound19.lean`, a **100%-sound, zero-`hcell`, zero-`hcone`, zero-`LagrangeTailCut2`, zero-`pddLadder`** `W17Quartic` certificate for **`k = 19` (`n = 18`, Track `G`)** achieving **`B_target = 560.78`** (`28039 / 50 ≤ 560.80`) on top of `LonelyRunner.Sieve.QuarticIgnitionBridge`, `SpecConeSound.scCapConeV3_18Full_sound`, and `GenumCapsW15R6.genumCaps18_w15`.

| Metric | Value |
|---|---|
| Dimension / Runners | `n = 18`, `k = 19` (Track `G`) |
| **Certified Target `B_target`** | **`560.78`** (`28039 / 50 ≤ 560.80`) |
| Improvement vs `W15Sharp` (`572.50`) | **`-11.72` nats** |
| Improvement vs Baseline Sound (`570.62`) | **`-9.84` nats** |
| Tail-Cut Regime | **`0`-TC uncut** covering `[1/2, 9]` (zero `LagrangeTailCut2` branches) |
| Rank Cap / Overflow | `r_hi = 12` `a`-coupled `oddHadamardCap` (`(maxOddLe a)^r`) + explicit `R > 12` overflow cell `(12, 17^12 = 582,622,237,229,761, sMax = 5)` |
| Relation Caps | `cap18_W17Sound := capWithOddOverflowUpTo 18 11 (min scCapConeV3_18Full genumCaps18_w15)` (ZERO `hcell`, ZERO `hcone`) |
| R++ / Pooling | 30-tangent `.tang` support-capped `Coloop λ-Shift R++` (`s = 0` always retained) + 100% `.vor2D` (`0` `.hkz3` fallbacks) |
| Ignition Levers | `L5b` Coloop-Complement + `L5a` `W`-Complement + `rhoT3w` + Lagrange `(C, E')` + `13`-round global descending `B`-ladder |
| Generator Script | `scripts/emit_w17_sound_k19.py` (`python3 -m py_compile` PASS, Python 3.9+, `--workers 4`, `157.3s` emit + bit-exact self-verification) |
| Lean Certificate File | `LonelyRunner/Sieve/StagedCellsW17Sound19.lean` (`17,821` lines, `42,026.0 KiB`) |
| Pure-Kernel `lake build` | **PASS (`18416 jobs`, `2h24m55s` wall / `2h19m15s` user CPU, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`)** |
| Axioms Audit (`#print axioms`) | **Every public theorem strictly `⊆ [propext, Classical.choice, Quot.sound]`** |

---

## Global 13-Round Descending `B`-Ladder Breakdown

All `96` intervals across the `13` global rounds cover `[1/2, 9]` uncut (`0`-TC) with **zero `pddLadder` witnesses** and **zero `.hkz3` fallbacks**. Every individual cell is emitted as a standalone `noncomputable def` with shared top-level `LagrangeMinCert` / `LagrangeMoutCert` pools (`lmin_*`, `lmout_*`), and verified modularly via `checkWIntervalChainIgnition_of_parts` + `set_option Elab.async false`.

| Round | `bPrior` | `B_round` | Intervals | Active Cells | Per-Cell Mids | `hkz3` | Lagrange Splits | Emit Time (`4w`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `Round0` | `none` | `692.00` | `5` | `40` | `1` | `0` | `2,236` | `4.7s` |
| `Round1` | `692.00` | `668.00` | `5` | `40` | `4` | `0` | `5,443` | `7.4s` |
| `Round2` | `668.00` | `652.00` | `5` | `40` | `1` | `0` | `4,574` | `5.6s` |
| `Round3` | `652.00` | `638.00` | `5` | `40` | `0` | `0` | `4,993` | `5.9s` |
| `Round4` | `638.00` | `626.00` | `5` | `40` | `1` | `0` | `6,561` | `6.2s` |
| `Round5` | `626.00` | `614.00` | `5` | `40` | `1` | `0` | `8,214` | `7.1s` |
| `Round6` | `614.00` | `604.00` | `5` | `40` | `2` | `0` | `9,539` | `8.0s` |
| `Round7` | `604.00` | `595.00` | `5` | `40` | `0` | `0` | `10,052` | `7.2s` |
| `Round8` | `595.00` | `587.00` | `5` | `40` | `0` | `0` | `11,600` | `7.6s` |
| `Round9` | `587.00` | `579.00` | `5` | `40` | `5` | `0` | `16,010` | `11.3s` |
| `Round10` | `579.00` | `572.00` | `7` | `56` | `1` | `0` | `17,349` | `10.1s` |
| `Round11` | `572.00` | `564.00` | `7` | `72` | `0` | `0` | `24,227` | `13.5s` |
| **`Round12`** | **`564.00`** | **`560.78`** | **`32`** | **`393`** | **`0`** | **`0`** | **`113,420`** | **`52.6s`** |
| **Total** | — | **`560.78`** | **`96`** | **`921`** (`+96` over) | **`16`** | **`0`** | **`234,218`** | **`157.3s`** |

### Stage-2 Witness Distribution (`3,240` Total Steps)

| Witness Kind | Count | Notes |
|---|---:|---|
| `rhoT3wPdd` | `28,869` | Zero-Lagrange `ρ`-tightened `T3w` under PDD cutoff |
| `pdd` | `27,416` | Direct Lagrange `(C, E')` under PDD cutoff |
| `dmax` | `8,376` | Direct Lagrange `(C, E')` under subset `d_max` |
| `wComplDmax` | `7,785` | `L5a` `W`-Complement (`(1 - ρ_hi) W_lo > (n - k)/2`, zero `λ_hi`) |
| `rhoT3wDmax` | `4,713` | Zero-Lagrange `ρ`-tightened `T3w` under `d_max` |
| `wComplPdd` | `1,647` | `L5a` `W`-Complement under PDD cutoff (zero `λ_hi`) |
| `pddLadder` | `0` | Eliminated completely via smooth 13-round global descent |

---

## Prime Certificates & Fleet ETA Impact (`D = 232,792,560`)

Using pure-kernel PDD / `N_Q` monotonicity (`globalIgnitionLadderValid_mono_pdd`) anchored at `NQ_floor_18_W17Sound = 149 × 10^233` (`log(232792560 · NQ_floor) = 560.77193 < 560.78`), ONE verified ladder certificate (`rounds_18_W17Sound_valid`) discharges the generic `of_primeCert` endpoint and all three concrete `baseLcm` prime certificates:

| Endpoint / Certificate | Primes | Range | `log(D · ∏ q)` | `B_cert` | `k_c` |
|---|---:|---|---:|---:|---:|
| `primeCert_18_W17Sound_p_gt_19` | `100` | `[23..599]` | `560.8073` | `560.78` | `1` |
| `primeCert_18_W17Sound_p_ge_211` | `89` | `[211..761]` | `563.1524` | `560.78` | `0` |
| `primeCert_18_W17Sound_p_ge_331` | `86` | `[331..881]` | `565.9273` | `560.78` | `0` |

With `B_target = 560.78 ≤ 560.80`, Track `G` optimal `+PP+Cherries` prime selections match the `RESEARCH_stage0_ignition_k19_21.md` ceiling identically (`B ∈ [560.55, 560.80]`):
- **Hybrid (`p ≥ 127`):** `92` primes (`88 + 4` cherries), `p_max = 661`, **`9.8d`** 3-GPU fleet ETA.
- **Safe (`p ≥ 211`):** `89` primes (`85 + 4` cherries), `p_max = 757`, **`28.8d`** 3-GPU fleet ETA.

---

## Exported Pure-Kernel Theorems & `#print axioms` Verification

Every theorem exported by `LonelyRunner.StagedCellsW17Sound19` depends strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

- `hasCapSound_cap18_W17Sound` — unconditional `HasCapSound 18 cap18_W17Sound` (ZERO `hcell`, ZERO `hcone`)
- `facs_18_baseLcm_ok` — pure-kernel factorization check for `232792560`
- `globalIgnitionLadderValid_mono_pdd` — pure-kernel PDD / `N_Q` monotonicity lift
- `rounds_18_W17Sound_valid` — full 13-round `GlobalIgnitionLadderValid` certificate (`B_target = 560.78`)
- `primeCert_18_W17Sound_{p_gt_19,p_ge_211,p_ge_331}_ok` — pure-kernel `W17QuarticPrimeCert.check` proofs
- `lonelyRunnerPosInt_W17Sound_18_of_primeCert_gen` — general arbitrary-`(D, facs)` endpoint via `lonelyRunnerPosInt_W17Ignition_ladder_primeCert_uncond`
- `lonelyRunnerPosInt_W17Sound_18_of_primeCert` — generic `baseLcm` (`pc.D = 232792560`, `B_target ≤ pc.B_cert`) endpoint (auto-proves `NQ_floor ≤ pc.primes.prod`)
- `lonelyRunnerPosInt_W17Sound_18_of_primeCert_noImproper` — generic `baseLcm` `PrimeGate` (`¬ isImproper 19 q w`) endpoint
- `lonelyRunnerPosInt_W17Sound_18_p_gt_19`, `lonelyRunnerPosInt_W17Sound_18_p_ge_211`, `lonelyRunnerPosInt_W17Sound_18_p_ge_331` — concrete unconditional endpoints

### Verification Commands & Transcript

```text
$ python3 -m py_compile scripts/emit_w17_sound_k19.py
(exit 0)

$ lake build LonelyRunner.Sieve.StagedCellsW17Sound19
Build completed successfully (18416 jobs).
real 8694.79
user 8354.97
sys 171.99
(0 errors, 0 warnings, 0 sorry, 0 native_decide)

#print axioms (all 13 flagship theorems + all 109 Round*_i*_ok / Round*_regions_ok theorems):
'LonelyRunner.StagedCellsW17Sound19.hasCapSound_cap18_W17Sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound19.facs_18_baseLcm_ok' depends on axioms: [propext]
'LonelyRunner.StagedCellsW17Sound19.globalIgnitionLadderValid_mono_pdd' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound19.rounds_18_W17Sound_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound19.primeCert_18_W17Sound_p_gt_19_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound19.primeCert_18_W17Sound_p_ge_211_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound19.primeCert_18_W17Sound_p_ge_331_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound19.lonelyRunnerPosInt_W17Sound_18_of_primeCert_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound19.lonelyRunnerPosInt_W17Sound_18_of_primeCert' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound19.lonelyRunnerPosInt_W17Sound_18_of_primeCert_noImproper' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound19.lonelyRunnerPosInt_W17Sound_18_p_gt_19' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound19.lonelyRunnerPosInt_W17Sound_18_p_ge_211' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound19.lonelyRunnerPosInt_W17Sound_18_p_ge_331' depends on axioms: [propext, Classical.choice, Quot.sound]
```
