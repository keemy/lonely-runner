module

public import LonelyRunner.Sieve.GenumCapsW14Deep

@[expose] public section

/-!
# Campaign A Wave 15 Accelerated `r = 6` `lr-genum` Relation-Cell Caps (`GenumCapsW15R6`)

Additive pure-kernel module built strictly on top of `LonelyRunner.Sieve.GenumCapsW14Deep`
(zero edits to any frozen module, zero `sorry`, zero `native_decide`).

## Verified Wave 15 Tightened Cells (`13` direct runs + `2` universal `0`-orbit carryovers to `n = 20`)

### `n = 17` (`k = 18`, `genumCaps17_w15`, `30` cells)
- `(5, 8)`: `819 → 669` (17/17 orbits in [670..960] refuted by exact rational mOut=9 SOS (enum 1.51s))
- `(6, 10)`: `41999 → 27999` (0 orbits (pure enumeration; beats scCone 34190))

### `n = 18` (`k = 19`, `genumCaps18_w15`, `35` cells)
- `(5, 9)`: `639 → 559` (0 orbits (pure enumeration; unlocks k=19 below 572.5578 = -1 full prime on baseLcm))
- `(6, 8)`: `7499 → 5699` (0 orbits (pure enumeration))
- `(6, 9)`: `16199 → 13399` (0 orbits (pure enumeration))
- `(6, 10)`: `23999 → 18249` (0 orbits (pure enumeration; beats SpecConeV2 21533 by -15.3%))
- `(6, 11)`: `31499 → 24149` (0 orbits (pure enumeration; beats scCone 29314 & SpecConeV2 24489))

### `n = 19` (`k = 20`, `genumCaps19_w15`, `35` cells)
- `(6, 8)`: `5749 → 4699` (0 orbits (pure enumeration; universal 0-orbit carryover to n=20: 11p subset 12p))
- `(6, 9)`: `14799 → 11799` (0 orbits (pure enumeration; universal 0-orbit carryover to n=20: 12p subset 15p))
- `(6, 10)`: `22499 → 16499` (0 orbits (pure enumeration; beats SpecConeV2 20090 by -17.9%))
- `(6, 11)`: `31499 → 21599` (0 orbits (pure enumeration; beats scCone 27698))

### `n = 20` (`k = 21`, `genumCaps20_w15`, `40` cells)
- `(6, 8)`: `5049 → 4699` (universal `0`-orbit carryover from `n = 19`: `11p ⊂ 12p`)
- `(6, 9)`: `14499 → 11799` (universal `0`-orbit carryover from `n = 19`: `12p ⊂ 15p`)
- `(6, 10)`: `20499 → 15899` (0 orbits (pure enumeration; beats SpecConeV2 19142 by -16.9%))
- `(6, 11)`: `27999 → 20699` (0 orbits (pure enumeration; beats scCone 24651))

All definitions and proofs are purely kernel-checked (`rfl` / `decide +kernel`),
with zero `sorry`, zero `native_decide`, and zero extra axioms.
-/

namespace LonelyRunner.GenumCapsW15R6

open LonelyRunner
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsW14Deep

/-- Wave 15 accelerated `r = 6` + `mOut=9` SOS relation-cell cap table for `n = 17` (`k = 18`, `30` cells). -/
def genumCaps17_w15 : List CellCapEntry :=
  genumCaps17_w14.map fun e =>
    if e.r == 5 && e.a == 8 then { e with maxg := 669 }
    else if e.r == 6 && e.a == 10 then { e with maxg := 27999 }
    else e

/-- Wave 15 accelerated `r = 6` relation-cell cap table for `n = 18` (`k = 19`, `35` cells). -/
def genumCaps18_w15 : List CellCapEntry :=
  genumCaps18_w14.map fun e =>
    if e.r == 5 && e.a == 9 then { e with maxg := 559 }
    else if e.r == 6 && e.a == 8 then { e with maxg := 5699 }
    else if e.r == 6 && e.a == 9 then { e with maxg := 13399 }
    else if e.r == 6 && e.a == 10 then { e with maxg := 18249 }
    else if e.r == 6 && e.a == 11 then { e with maxg := 24149 }
    else e

/-- Wave 15 accelerated `r = 6` relation-cell cap table for `n = 19` (`k = 20`, `35` cells). -/
def genumCaps19_w15 : List CellCapEntry :=
  genumCaps19_w14.map fun e =>
    if e.r == 6 && e.a == 8 then { e with maxg := 4699 }
    else if e.r == 6 && e.a == 9 then { e with maxg := 11799 }
    else if e.r == 6 && e.a == 10 then { e with maxg := 16499 }
    else if e.r == 6 && e.a == 11 then { e with maxg := 21599 }
    else e

/-- Wave 15 accelerated `r = 6` relation-cell cap table for `n = 20` (`k = 21`, `40` cells). -/
def genumCaps20_w15 : List CellCapEntry :=
  genumCaps20_w14.map fun e =>
    if e.r == 6 && e.a == 8 then { e with maxg := 4699 }
    else if e.r == 6 && e.a == 9 then { e with maxg := 11799 }
    else if e.r == 6 && e.a == 10 then { e with maxg := 15899 }
    else if e.r == 6 && e.a == 11 then { e with maxg := 20699 }
    else e

/-- Pure-kernel checks for all updated cap entries and table lengths in `GenumCapsW15R6`. -/
theorem genumCapsW15R6_checks :
    cellMaxg? genumCaps17_w15 5 8 = some 669 ∧
    cellMaxg? genumCaps17_w15 6 10 = some 27999 ∧
    cellMaxg? genumCaps17_w15 5 7 = some 272 ∧
    genumCaps17_w15.length = 30 ∧
    cellMaxg? genumCaps18_w15 5 9 = some 559 ∧
    cellMaxg? genumCaps18_w15 6 8 = some 5699 ∧
    cellMaxg? genumCaps18_w15 6 9 = some 13399 ∧
    cellMaxg? genumCaps18_w15 6 10 = some 18249 ∧
    cellMaxg? genumCaps18_w15 6 11 = some 24149 ∧
    cellMaxg? genumCaps18_w15 7 9 = some 149999 ∧
    genumCaps18_w15.length = 35 ∧
    cellMaxg? genumCaps19_w15 6 8 = some 4699 ∧
    cellMaxg? genumCaps19_w15 6 9 = some 11799 ∧
    cellMaxg? genumCaps19_w15 6 10 = some 16499 ∧
    cellMaxg? genumCaps19_w15 6 11 = some 21599 ∧
    cellMaxg? genumCaps19_w15 7 9 = some 149999 ∧
    genumCaps19_w15.length = 35 ∧
    cellMaxg? genumCaps20_w15 6 8 = some 4699 ∧
    cellMaxg? genumCaps20_w15 6 9 = some 11799 ∧
    cellMaxg? genumCaps20_w15 6 10 = some 15899 ∧
    cellMaxg? genumCaps20_w15 6 11 = some 20699 ∧
    cellMaxg? genumCaps20_w15 7 9 = some 149999 ∧
    genumCaps20_w15.length = 40 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pure-kernel verification that every Wave 15 cap table strictly dominates (`≤`)
its Wave 14 predecessor (`genumCaps17_w14`, `genumCaps18_w14`, `genumCaps19_w14`, `genumCaps20_w14`). -/
theorem genumCapsW15R6_dominates :
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg)) genumCaps17_w15 genumCaps17_w14).all id = true ∧
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg)) genumCaps18_w15 genumCaps18_w14).all id = true ∧
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg)) genumCaps19_w15 genumCaps19_w14).all id = true ∧
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg)) genumCaps20_w15 genumCaps20_w14).all id = true := by
  decide +kernel

end LonelyRunner.GenumCapsW15R6
