# 100%-Sound Pure-Kernel `W17Quartic` Certificates for `k = 20, 21` (`n = 19, 20`, Track `G`, ZERO `hcell`, ZERO `hcone`)

## 1. Headline Results

Both flagship frontier `W17Quartic` certificates for **`k = 20`** (`n = 19`) and **`k = 21`** (`n = 20`) have been deterministically synthesized, exact-mirror verified, and pure-kernel checked in Lean `v4.37.0-rc1` with **ZERO `hcell`**, **ZERO `hcone`**, **ZERO `sorry`**, **ZERO `native_decide`**, and **`#print axioms` strictly `⊆ [propext, Classical.choice, Quot.sound]`** on every exported theorem.

| Runner Count `k` (`n`) | `B_scen` | **`B_target` (Sound)** | Target Spec | Δ vs `W15Sharp` (`658.41 / 751.61`) | Δ vs Baseline Sound `W17` (`670.85 / 780.63`) | `r_hi` | `LagrangeTailCut2` | Lean Build (`Elab.async false`) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| **`k = 20` (`n = 19`)** | `644.58` | **`644.60`** (`3223/5`) | `≤ 644.60` | **`-13.81` nats** | **`-26.25` nats** | `13` | Targeted `[17/20, 8/5]` (`s ≥ 4, 2, 0`) | `3h23m00s` (`18418 jobs`, `0` err / `0` warn) |
| **`k = 21` (`n = 20`)** | `738.08` | **`738.10`** (`7381/10`) | `≤ 738.10` | **`-13.51` nats** | **`-42.53` nats** | `14` | **0-TC UNCUT** across `[1/2, 10]` | `3h21m47s` (`18418 jobs`, `0` err / `0` warn) |

## 2. Owned Deliverables (4 Files)

1. `scripts/emit_w17_sound_k20_21.py` (`4,364` lines, `234.1 KB`, Python 3.9+ clean, `py_compile` PASS, `--workers ≤ 4` capped):
   - Full exact-rational synthesizer, bit-exact Python mirror of Lean's `QuarticIgnitionBridge` + `ExtDmax20PhaseA` checkers, binary-tree same-rank cell merger, minimum-`μ`/minimum-`kExp` Lagrange split optimizer (`avg_kExp = 3.9`), `lmin_*`/`lmout_*` certificate pooling, and `noncomputable def` Lean codegen.
   - Emission time (`--workers 4` / `3`): `411.7s` (`k = 20`), `699.0s` (`k = 21`).
2. `LonelyRunner/Sieve/StagedCellsW17Sound20.lean` (`22,034` lines, `65.9 MB`):
   - `module` + `public import` + `@[expose] public section` + `set_option Elab.async false`.
   - Targets unmodified `QuarticIgnitionBridge.lonelyRunnerPosInt_W17Ignition_ladder_primeCert_uncond` & `_noImproper_uncond`.
3. `LonelyRunner/Sieve/StagedCellsW17Sound21.lean` (`20,258` lines, `72.5 MB`):
   - `module` + `public import` + `@[expose] public section` + `set_option Elab.async false`.
   - Self-contained `ExtDmax20PhaseA` pure-kernel section (`subsetDmaxTable20Ext := [1, 1, 2, 4, 8, 24, 72, 1440, 46080]`, `checkSubsetDmaxTable20Ext_ok : decide +kernel`) for the 7 coarse Phase A warm-up rounds (`none → 900 → 886 → 868 → 832 → 795 → 768 → 750`), handing off to unmodified `QuarticIgnitionBridge.log_speedProd_lt_of_globalLadder_W17Ignition` on the flagship final 0-TC uncut round (`750 → 738.10`).
4. `ideas/RESULTS_w17_sound_k20_21.md` (this report).

## 3. Architecture & Soundness Highlights

- **Zero-`hcone` Sound Relation-Cell Caps (`§1`):**
  - `scOddCap_{19,20} := capWithOddOverflowUpTo n 11 RelationCapsSpecConeV3.scCapConeV3_{19,20}`, discharged purely by `hasCapSound_capWithOddOverflowUpTo_of_bounded SpecConeSound.scCapConeV3_{19,20}_sound_upTo`.
  - Combined with `GenumCapsW16HighR6.genumCaps{19,20}_w16` via `w17SoundCap_{19,20}` and `hasCapSound_w17SoundCap_{19,20}` (ZERO `hcell`, ZERO `hcone`, `a`-coupled `oddHadamardCap` on `r = 12..r_hi` + explicit `R > r_hi` overflow `(r_hi, 19^{r_hi})`).
- **Pure-Kernel `N_Q` Monotonicity (`§2 NQMonotonicity`):**
  - Each module verifies ONE global ladder at a single certified floor `NQ_min_{19,20}` (`272` / `313` decimal digits; `Staged.checkRatLogCert 2 (232792560 * NQ_min) B_target = true` by `decide +kernel`).
  - `globalIgnitionLadderValid_mono_NQ` (plus `intervalChainExt20_mono_NQ` for `k = 21`) lifts the verified ladder to ANY `W17QuarticPrimeCert` with `pc.D = 232792560` and `B_target ≤ pc.B_cert`, exporting both generic (`of_primeCert`, `of_primeCert_noImproper`) and concrete DP prime-set endpoints without duplicating the ladder.
- **`k = 21` Stage-0 Ignition Barrier Resolution (`ExtDmax20PhaseA`):**
  - Under true `B_target = 738.10` (`N_Q ≈ exp(738.10) / 232792560`), `QuarticSharpCore.subsetDmaxTable 20` stops at `e = 6` (`dmax = 72`), leaving a `+1.06`-nat Stage-0 ignition barrier on `r = 5, sMax = 9, d = 699` at `bPrior ∈ [889, 896]`.
  - Extending `subsetDmaxTable 20` with the trivial zero-DFS recurrence upper bounds `e = 7: (7·20·72)/(21-14) = 1440` and `e = 8: (8·20·1440)/(21-16) = 46080` (`checkSubsetDmaxTable 20 [1, 1, 2, 4, 8, 24, 72, 1440, 46080] = true` verified in `0.05s` via `QuarticSharpCore.gcd_le_subsetDmax_of_table`) shatters the `896` barrier cleanly and enables a 100% **0-TC UNCUT** `k = 21` proof down to `B_target = 738.10`.
- **Kernel-Speed Engineering:**
  - `noncomputable def` on all pure-data certificate structures (`calcCert_*`, `lmin_*`, `lmout_*`, `iv_*`, `round*`, `ladder_*`) eliminates C codegen and LCNF/IR compilation overhead while preserving `decide +kernel` and strictly standard axioms.
  - Binary-tree recursive cell merging (`r = 6` merged cleanly instead of exploding to 12–13 individual cells) + minimum-`μ`/minimum-`kExp` Lagrange split synthesis (`avg_kExp = 3.9`, `75.6%` of splits at `kExp ≤ 4`) cut kernel time by `~3–4×`.

## 4. Round-by-Round Certificate Breakdown

### `k = 20` (`n = 19`, `B_target = 644.60`, `8` Global Rounds, `10` Regions, `93` Intervals)

| Global Round | `bPrior → B_round` | Regions / Mode | Intervals | Cells (incl. overflow) | `rppTable` Entries | Lagrange Splits |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| `g0` | `none → 802` | `1` uncut (`[1/2, 19/2]`) | `7` | `70` | `91` | `4,605` |
| `g1` | `802 → 790` | `1` uncut | `7` | `70` | `91` | `3,596` |
| `g2` | `790 → 780` | `1` uncut | `11` | `125` | `203` | `16,269` |
| `g3` | `780 → 766` | `1` uncut | `7` | `73` | `103` | `9,507` |
| `g4` | `766 → 735` | `1` uncut | `7` | `70` | `91` | `21,183` |
| `g5` | `735 → 695` | `1` uncut | `7` | `70` | `91` | `50,953` |
| `g6` | `695 → 656` | `1` uncut | `7` | `70` | `91` | `73,447` |
| **`g7`** | **`656 → 644.60`** | **`3` (`[1/2, 17/20]` uncut + `[17/20, 8/5]` TC2 `s≥4,2,0` + `[8/5, 19/2]` uncut)** | **`40`** | **`576`** | **`1,555`** | **`207,901`** |
| **Total** | **`none → 644.60`** | **`10` regions** (`34` HKZ-3 cells, `6` inner cell rounds) | **`93`** | **`1,124`** | **`2,316`** | **`387,461`** |

- **Stage-2 Witness Distribution (`k = 20`):** `rhoT3wPdd: 37,018`, `pdd: 32,105`, `wComplDmax: 10,753`, `dmax: 9,768`, `rhoT3wDmax: 7,237`, `pddLadder: 3,324`, `wComplPdd: 1,599` (plus implicit `T3w` and `L5b` coloop-complement closures).

### `k = 21` (`n = 20`, `B_target = 738.10`, `8` Global Rounds, `8` Regions, `78` Intervals, 100% 0-TC UNCUT)

| Global Round | `bPrior → B_round` | Checker / Mode | Intervals | Cells (incl. overflow) | `rppTable` Entries | Lagrange Splits |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| `g0` | `none → 900` | `ExtDmax20` (`e ≤ 8`), 0-TC uncut | `6` | `66` | `84` | `7,304` |
| `g1` | `900 → 886` | `ExtDmax20` (`e ≤ 8`), 0-TC uncut | `6` | `69` | `93` | `6,899` |
| `g2` | `886 → 868` | `ExtDmax20` (`e ≤ 8`), 0-TC uncut | `6` | `72` | `102` | `11,341` |
| `g3` | `868 → 832` | `ExtDmax20` (`e ≤ 8`), 0-TC uncut | `6` | `69` | `93` | `25,074` |
| `g4` | `832 → 795` | `ExtDmax20` (`e ≤ 8`), 0-TC uncut | `6` | `66` | `84` | `46,459` |
| `g5` | `795 → 768` | `ExtDmax20` (`e ≤ 8`), 0-TC uncut | `6` | `69` | `93` | `60,569` |
| `g6` | `768 → 750` | `ExtDmax20` (`e ≤ 8`), 0-TC uncut | `6` | `76` | `122` | `63,665` |
| **`g7`** | **`750 → 738.10`** | **Standard `QuarticIgnitionBridge`, 0-TC uncut `[1/2, 10]`** | **`36`** | **`514`** | **`1,175`** | **`210,942`** |
| **Total** | **`none → 738.10`** | **`8` uncut regions** (`43` HKZ-3 cells, `8` inner cell rounds) | **`78`** | **`1,001`** | **`1,846`** | **`432,253`** |

- **Stage-2 Witness Distribution (`k = 21`):** `rhoT3wPdd: 37,152`, `pdd: 33,190`, `wComplDmax: 11,701`, `dmax: 11,343`, `rhoT3wDmax: 8,982`, `pddLadder: 3,731`, `wComplPdd: 1,886` (plus implicit `T3w` and `L5b` coloop-complement closures).

## 5. Exported Pure-Kernel Prime-Certificate Endpoints (`baseLcm D = 232,792,560`)

| Module | Endpoint Theorem | `B_target` | Primes | Range |
| --- | --- | ---: | ---: | --- |
| `StagedCellsW17Sound20` | `lonelyRunnerPosInt_W17Sound_19_of_primeCert` / `_of_primeCert_noImproper` | `644.60` | Any certified `pc` | `D = 232792560`, `644.60 ≤ pc.B_cert` |
| `StagedCellsW17Sound20` | `lonelyRunnerPosInt_W17Sound_19_p_gt_20` | `644.60` | **`113`p** | `[23..719]` |
| `StagedCellsW17Sound20` | `lonelyRunnerPosInt_W17Sound_19_p_ge_211` | `644.60` | **`101`p** | `[211..877]` |
| `StagedCellsW17Sound20` | `lonelyRunnerPosInt_W17Sound_19_p_ge_347` | `644.60` | **`98`p** | `[347..1019]` |
| `StagedCellsW17Sound21` | `lonelyRunnerPosInt_W17Sound_20_of_primeCert` / `_of_primeCert_noImproper` | `738.10` | Any certified `pc` | `D = 232792560`, `738.10 ≤ pc.B_cert` |
| `StagedCellsW17Sound21` | `lonelyRunnerPosInt_W17Sound_20_p_gt_21` | `738.10` | **`127`p** | `[23..797]` |
| `StagedCellsW17Sound21` | `lonelyRunnerPosInt_W17Sound_20_p_ge_211` | `738.10` | **`115`p** | `[211..983]` |
| `StagedCellsW17Sound21` | `lonelyRunnerPosInt_W17Sound_20_p_ge_401` | `738.10` | **`109`p** | `[401..1153]` |

## 6. Verification & `#print axioms` Audit

- **Python syntax:** `python3 -m py_compile scripts/emit_w17_sound_k20_21.py` — **PASS**.
- **Lean pure-kernel build:**
  - `lake build LonelyRunner.Sieve.StagedCellsW17Sound20` — **PASS** (`18418 jobs`, `3h23m00s` wall / `11834.2s` user, `0` errors, `0` warnings).
  - `lake build LonelyRunner.Sieve.StagedCellsW17Sound21` — **PASS** (`18418 jobs`, `3h21m47s` wall / `11901.5s` user, `0` errors, `0` warnings).
  - Combined `lake build LonelyRunner.Sieve.StagedCellsW17Sound20 LonelyRunner.Sieve.StagedCellsW17Sound21` — **PASS** (`18420 jobs`, `0` errors, `0` warnings).
- **Hygiene scan:** `0` `sorry`, `0` `native_decide`, `0` custom `axiom`, `0` privacy hits across all 4 owned files.
- **`#print axioms` audit (`31/31` exported theorems strictly `⊆ [propext, Classical.choice, Quot.sound]`):**
  - `StagedCellsW17Sound20` (`14/14`): `scOddCap_19_sound`, `hasCapSound_w17SoundCap_19`, `B_scen_le_target_19`, `baseLcmFacs_19_ok`, `NQ_min_19_ok`, `ladder_19_valid_min`, `primeCert_19_W17Sound_{p_gt_20,p_ge_211,p_ge_347}_ok`, `lonelyRunnerPosInt_W17Sound_19_{of_primeCert,of_primeCert_noImproper,p_gt_20,p_ge_211,p_ge_347}` → strictly `[propext, Classical.choice, Quot.sound]` (`baseLcmFacs_19_ok`: `[propext]`).
  - `StagedCellsW17Sound21` (`17/17`): `scOddCap_20_sound`, `hasCapSound_w17SoundCap_20`, `checkSubsetDmaxTable20Ext_ok`, `log_speedProd_lt_of_round_ext20`, `intervalChainExt20_mono_NQ`, `B_scen_le_target_20`, `baseLcmFacs_20_ok`, `NQ_min_20_ok`, `ladder_20_valid_min`, `primeCert_20_W17Sound_{p_gt_21,p_ge_211,p_ge_401}_ok`, `lonelyRunnerPosInt_W17Sound_20_{of_primeCert,of_primeCert_noImproper,p_gt_21,p_ge_211,p_ge_401}` → strictly `[propext, Classical.choice, Quot.sound]` (`baseLcmFacs_20_ok`: `[propext]`).

## 7. Reproducibility

```bash
python3 -m py_compile scripts/emit_w17_sound_k20_21.py
python3 scripts/emit_w17_sound_k20_21.py --k 20,21 --workers 4
lake build LonelyRunner.Sieve.StagedCellsW17Sound20 LonelyRunner.Sieve.StagedCellsW17Sound21
```
