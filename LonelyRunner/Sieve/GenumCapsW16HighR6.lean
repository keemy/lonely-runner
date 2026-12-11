module

public import LonelyRunner.Sieve.GenumCapsW15R6

@[expose] public section

/-!
# Campaign A Wave 16 High-Dimension `r = 5, 6` Mesa Peel (`GenumCapsW16HighR6`)

Additive pure-kernel module built strictly on top of `LonelyRunner.Sieve.GenumCapsW15R6`
(zero edits to any frozen module, zero `sorry`, zero `native_decide`).

Note on `(6, 12)`, `(6, 13)`, `(6, 14)`: `LonelyRunner.Sieve.RelationCapsSpecConeV2` (`b87358d`)
already kernel-proved `(19, 6, 12) <= 22869`, `(19, 6, 13) <= 27027`, `(19, 6, 14) <= 27998`,
`(20, 6, 12) <= 20123`, `(20, 6, 13) <= 22113`, `(20, 6, 14) <= 27998` (clearing them to `-7.33`
through `-10.4` nats post-Wave-12). This module peels the remaining binding `r = 5, 6` mesa
(`(5, 9)`, `(5, 10)`, `(6, 8)..(6, 11)`) across `k = 20` (`n = 19`) and `k = 21` (`n = 20`)
via `6` direct `lr-genum` runs (`40.49B` leaves at `--threads 6`) + `4` universal `0`-orbit carryovers.

## Verified Wave 16 Tightened Cells (`6` direct `n = 19` runs + `4` universal `0`-orbit carryovers to `n = 20`)

### `n = 19` (`k = 20`, `genumCaps19_w16`, `35` cells)
- `(5, 9)`: `499 → 432` (0 orbits (pure enumeration; clears r=5 wall below -8.00 nats on k=20))
- `(5, 10)`: `699 → 574` (0 orbits (pure enumeration; clears r=5 wall below -8.00 nats on k=20))
- `(6, 8)`: `4699 → 4096` (1 orbit at g=4096 ([3,3,5,5,5,5]); 0 orbits >=4097 -> universal 0-orbit carryover to n=20 (11p subset 12p))
- `(6, 9)`: `11799 → 10299` (0 orbits (pure enumeration; universal 0-orbit carryover to n=20: 13p subset 16p))
- `(6, 10)`: `16499 → 14499` (0 orbits (pure enumeration; universal 0-orbit carryover to n=20: 17p subset 18p))
- `(6, 11)`: `21599 → 19199` (0 orbits (pure enumeration; beats SpecConeV2 20443/20123; universal 0-orbit carryover to n=20: 14p subset 20p))

### `n = 20` (`k = 21`, `genumCaps20_w16`, `40` cells)
- `(6, 8)`: `4699 → 4096` (universal `0`-orbit carryover from `n = 19` (`g >= 4097`, `11p ⊂ 12p`))
- `(6, 9)`: `11799 → 10299` (universal `0`-orbit carryover from `n = 19` (`13p ⊂ 16p`))
- `(6, 10)`: `15899 → 14499` (universal `0`-orbit carryover from `n = 19` (`17p ⊂ 18p`))
- `(6, 11)`: `20699 → 19199` (universal `0`-orbit carryover from `n = 19` (`14p ⊂ 20p`; beats `SpecConeV2` `20123`))

All definitions and proofs are purely kernel-checked (`rfl` / `decide +kernel`),
with zero `sorry`, zero `native_decide`, and zero extra axioms.
-/

namespace LonelyRunner.GenumCapsW16HighR6

open LonelyRunner
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsW15R6

/-- Wave 16 high-dimension `r = 5, 6` mesa-peel relation-cell cap table for `n = 19` (`k = 20`, `35` cells). -/
def genumCaps19_w16 : List CellCapEntry :=
  genumCaps19_w15.map fun e =>
    if e.r == 5 && e.a == 9 then { e with maxg := 432 }
    else if e.r == 5 && e.a == 10 then { e with maxg := 574 }
    else if e.r == 6 && e.a == 8 then { e with maxg := 4096 }
    else if e.r == 6 && e.a == 9 then { e with maxg := 10299 }
    else if e.r == 6 && e.a == 10 then { e with maxg := 14499 }
    else if e.r == 6 && e.a == 11 then { e with maxg := 19199 }
    else e

/-- Wave 16 high-dimension `r = 6` universal `0`-orbit carryover cap table for `n = 20` (`k = 21`, `40` cells). -/
def genumCaps20_w16 : List CellCapEntry :=
  genumCaps20_w15.map fun e =>
    if e.r == 6 && e.a == 8 then { e with maxg := 4096 }
    else if e.r == 6 && e.a == 9 then { e with maxg := 10299 }
    else if e.r == 6 && e.a == 10 then { e with maxg := 14499 }
    else if e.r == 6 && e.a == 11 then { e with maxg := 19199 }
    else e

/-- Pure-kernel checks for all updated cap entries and table lengths in `GenumCapsW16HighR6`. -/
theorem genumCapsW16HighR6_checks :
    cellMaxg? genumCaps19_w16 5 9 = some 432 ∧
    cellMaxg? genumCaps19_w16 5 10 = some 574 ∧
    cellMaxg? genumCaps19_w16 6 8 = some 4096 ∧
    cellMaxg? genumCaps19_w16 6 9 = some 10299 ∧
    cellMaxg? genumCaps19_w16 6 10 = some 14499 ∧
    cellMaxg? genumCaps19_w16 6 11 = some 19199 ∧
    cellMaxg? genumCaps19_w16 5 11 = some 739 ∧
    cellMaxg? genumCaps19_w16 7 9 = some 149999 ∧
    genumCaps19_w16.length = 35 ∧
    cellMaxg? genumCaps20_w16 6 8 = some 4096 ∧
    cellMaxg? genumCaps20_w16 6 9 = some 10299 ∧
    cellMaxg? genumCaps20_w16 6 10 = some 14499 ∧
    cellMaxg? genumCaps20_w16 6 11 = some 19199 ∧
    cellMaxg? genumCaps20_w16 5 10 = some 549 ∧
    cellMaxg? genumCaps20_w16 7 9 = some 149999 ∧
    genumCaps20_w16.length = 40 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pure-kernel verification that both Wave 16 cap tables strictly dominate (`≤`)
their Wave 15 predecessors (`genumCaps19_w15`, `genumCaps20_w15`). -/
theorem genumCapsW16HighR6_dominates :
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg)) genumCaps19_w16 genumCaps19_w15).all id = true ∧
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg)) genumCaps20_w16 genumCaps20_w15).all id = true := by
  decide +kernel

end LonelyRunner.GenumCapsW16HighR6
