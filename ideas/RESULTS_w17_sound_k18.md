# W17Sound `k = 18` (`n = 17`) Pure-Kernel Certificate Results

## Headline Result

- **Target:** 100%-sound, **zero-`hcell`**, **zero-`hcone`** `W17Quartic` certificate for **`k = 18`** (`n = 17`, Track `G`, `D = lcm(1..17) = 12,252,240`) targeting `LonelyRunner.Sieve.QuarticIgnitionBridge`, `SpecConeSound.scCapConeV3_17Full_sound`, and `GenumCapsW15R6.genumCaps17_w15`.
- **Certified Sound Bound:** **`B_scen = 483.29` (`48329/100`)**, **`B_target = 483.30` (`4833/10`)** (`≤ 483.30` exact sound ceiling in `ideas/AUDIT_sound_w17_bounds.md`, **`-13.5` nats** vs `W15Sharp` `496.80`, enabling Hybrid `p ≥ 131` in `< 1d` at `~23.5h`).
- **Verification Status:** `lake build LonelyRunner.Sieve.StagedCellsW17Sound18` **PASS** (`18416 jobs`, `2h10m45s` wall / `7634.48s` user CPU, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`).
- **Axioms Audit (`19/19` public theorems):** Every single exported theorem depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` — ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `hcell`, ZERO `hcone`, ZERO custom axioms.

## Strictly Owned Deliverables (3 Files)

1. `scripts/emit_w17_sound_k18.py` — Deterministic Python 3.9+ emitter (`python3 -m py_compile` PASS; `36.94s` wall emission with `--workers 4`).
2. `LonelyRunner/Sieve/StagedCellsW17Sound18.lean` — Pure-kernel Lean `v4.37.0-rc1` module (`module` + `public import` + `@[expose] public section`, `6,211` lines, `26,875,088` bytes / `26.2 MiB`, `2,273` `private def`s, `1,184` `private theorem`s).
3. `ideas/RESULTS_w17_sound_k18.md` — This verification report.

## Sound Engine Architecture (`QuarticIgnitionBridge`)

- **Relation Caps & Overflow (`r_hi = 12`):**
  - `capSound17 r a := capWithOddOverflowUpTo 17 11 (min scCapConeV3_17Full genumCaps17_w15) r a`, combining `SpecConeSound.scCapConeV3_17Full_sound` (`r = 5..11`) + `GenumCapsW15R6.genumCaps17_w15` + `a`-coupled `oddHadamardCap` at `r = 12` + explicit `R > 12` overflow cell `(r = 12, a = 13, dCell = 17^12, sMax = 4)`.
  - Discharged by `hasCapSound_capSound17` (ZERO `hcell`, ZERO `hcone`; requires only `GenumCaps.HasRelationCellCaps 17 GenumCapsW15R6.genumCaps17_w15`).
- **Stage-1 / Stage-2 Stack:**
  - `HKZ-3` (`mode := .hkz3`, `etaSq = 1`).
  - **30-tangent sound coloop-bounded `R++`** (`QuarticRppKindIgnition.tang`, `s ≤ min(j - 1, 17 - a)`, NEVER dropping `s = 0`) with geometric power-of-10 prefix knots near `wf = 0` so tangent `t0 = 1/50` activates immediately on Case B (`k0 ∈ S`) at `s = j - 1`.
  - **`L5b` Coloop-Complement** (`k_max = n - j - 1` when `sMax < j`, else `n - j`) + **`L5a` `W`-Complement** (`wComplDmax`, `wComplPdd`) + `rhoT3w` (`rhoT3wDmax`, `rhoT3wPdd`) + `Lagrange` (`dmax`, `pdd`) + `PddLadder` (`pddLadder`).
  - **Uncut `W`-cover (`0`-TC):** Covers `[1/2, 17/2]` continuously with `WRegionIgnition.uncut` (zero `LagrangeTailCut2`).
- **3-Round Global Descending-`B` Ladder (`GlobalIgnitionLadderValid`):**

| Round | `bPrior` | `B_scen` | `B_round` | `W`-Intervals | `W`-Grid |
|------:|---------:|---------:|----------:|--------------:|----------|
| 0 | `none` | `538` | `540` | `4` | `[0.5, 1.0, 2.0, 4.0, 8.5]` |
| 1 | `some 540` | `491` | `492` | `4` | `[0.5, 1.0, 2.0, 4.0, 8.5]` |
| 2 | `some 492` | **`483.29`** | **`483.30`** | `22` | `[0.5, 0.68, 0.78, 0.86, 0.90, 0.93, 0.96, 0.99, 1.015, 1.12, 1.24, 1.35, 1.41, 1.48, 1.55, 1.85, 2.28, 2.72, 3.22, 3.85, 4.75, 6.0, 8.5]` |

- **Pure-Kernel `N_Q`/PDD Monotonicity (`globalIgnitionLadderValid_mono_pdd`):**
  - The entire 3-round ladder is verified ONCE at `NQ_floor_17_W17Sound` (`203` digits, `ln(12252240 · NQ_floor) = 483.2980 < 483.3000`) with `facs_17_W17Sound` (`2^4 · 3^2 · 5 · 7 · 11 · 13 · 17 = 12,252,240`).
  - Pure-kernel monotonicity (`nqFloor_le_primes_prod_of_primeCert` + `globalIgnitionLadderValid_mono_pdd`) transfers this single verified ladder to ALL 4 concrete prime certificates and to the generic endpoints `lonelyRunnerPosInt_W17Sound_17_of_primeCert` (any `baseLcm` cert with `B_cert ≥ 483.30`) and `lonelyRunnerPosInt_W17Sound_17_of_primeCert_general` (arbitrary `+PP` / `+Cherry` bundles).

## Certificate Metrics

| Metric | Value |
|--------|------:|
| Total `W`-intervals (`R0 + R1 + R2`) | `4 + 4 + 22 = 30` |
| Shared `QuarticCalc{Neg,Pos}Cert` defs | `81` |
| `QuarticHWEntryIgnition` entries | `240` (`8` ranks `r = 5..12` × `30` intervals) |
| 30-tangent `QuarticRppEntryIgnition` entries | `533` |
| Active merged cells (`+` overflow cells) | `455` (`+ 30` overflow) |
| Inner rounds / Stage steps | `65` / `3,631` |
| Total Lagrange splits (`splitCerts`) | `160,638` |
| Witness breakdown | `rhoT3wPdd: 20,025`, `pdd: 18,469`, `dmax: 6,825`, `rhoT3wDmax: 4,091`, `wComplDmax: 3,126`, `wComplPdd: 512`, `pddLadder: 189` |
| Lean source size | `26,875,088` bytes (`26.2 MiB`), `6,211` lines |
| Emission wall time (`--workers 4`) | `36.94s` |
| `lake build` wall / CPU time (`Elab.async false`) | `2h10m45s` (`7634.48s` user, `154.89s` sys, `99%` CPU) |

> **Lean `v4.37.0-rc1` Build Hygiene Note:** Keeping `set_option Elab.async false` with one `private def` + one `private theorem` per cell avoids Lean 4.37's `task_manager` OS-thread mutex storm (which otherwise queues thousands of threads onto the sequential kernel environment lock) and yields steady `99%` single-core kernel reduction throughput at `~12–16 GiB` RSS.

## Certified Prime Regimes (`D = 12,252,240`, `B_target = 483.30`)

| Endpoint Theorem | Regime | Primes | Range | `ln(D · ∏q)` |
|------------------|--------|-------:|-------|-------------:|
| `lonelyRunnerPosInt_W17Sound_17_p_gt_18` | `p > 18` | `89` | `[19..503]` | `483.9531` |
| `lonelyRunnerPosInt_W17Sound_17_p_ge_163` | `p ≥ 163` | `79` | `[163..643]` | `483.5514` |
| `lonelyRunnerPosInt_W17Sound_17_p_ge_211` | `p ≥ 211` | `78` | `[211..683]` | `487.6881` |
| `lonelyRunnerPosInt_W17Sound_17_p_ge_257` | `p ≥ 257` | `76` | `[257..733]` | `483.5511` |
| `lonelyRunnerPosInt_W17Sound_17_of_primeCert` | Generic `baseLcm` | any `pc` | `pc.D = 12252240`, `pc.B_cert ≥ 483.30` | `≥ 483.30` |
| `lonelyRunnerPosInt_W17Sound_17_of_primeCert_general` | Generic `+PP/+Cherry` | any `(pc, facs)` | `pc.B_cert ≥ 483.30` + PDD dominance | `≥ 483.30` |

## Verification & `#print axioms` Transcript

- `python3 -m py_compile scripts/emit_w17_sound_k18.py`: **PASS**
- `lake build LonelyRunner.Sieve.StagedCellsW17Sound18`: **PASS** (`Build completed successfully (18416 jobs)`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`).
- `#print axioms` on ALL `19/19` public theorems in `LonelyRunner.StagedCellsW17Sound18`:

```text
'LonelyRunner.StagedCellsW17Sound18.hasCapSound_capSound17' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound18.checkWIntervalChainIgnition_mono_pdd' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound18.globalIgnitionLadderValid_mono_pdd' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound18.B0_scen_le_round_17_W17Sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound18.B1_scen_le_round_17_W17Sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound18.B_scen_le_target_17_W17Sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound18.facs_17_W17Sound_ok' depends on axioms: [propext]
'LonelyRunner.StagedCellsW17Sound18.nqFloorCert_17_W17Sound_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound18.nqFloor_le_primes_prod_of_primeCert' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound18.primeCert_17_W17Sound_p_gt_18_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound18.primeCert_17_W17Sound_p_ge_163_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound18.primeCert_17_W17Sound_p_ge_211_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound18.primeCert_17_W17Sound_p_ge_257_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound18.lonelyRunnerPosInt_W17Sound_17_of_primeCert_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound18.lonelyRunnerPosInt_W17Sound_17_of_primeCert' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound18.lonelyRunnerPosInt_W17Sound_17_p_gt_18' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound18.lonelyRunnerPosInt_W17Sound_17_p_ge_163' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound18.lonelyRunnerPosInt_W17Sound_17_p_ge_211' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.StagedCellsW17Sound18.lonelyRunnerPosInt_W17Sound_17_p_ge_257' depends on axioms: [propext, Classical.choice, Quot.sound]
```
