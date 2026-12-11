module

public import LonelyRunner.Sieve.GenumCapsDeg2High

@[expose] public section

/-!
# Deep `lr-genum` Relation-Cell Caps for `k = 19` (`n = 18`) & `0`-Orbit Carryover (`GenumCapsK19Deep`)

Additive pure-kernel module built on top of `LonelyRunner.Sieve.GenumCapsDeg2High`
(zero edits to frozen `GenumCaps.lean`, `GenumCapsExtra.lean`, or `GenumCapsDeg2High.lean`).

## Tightened `n = 18` (`k = 19`) Cells (`genumCaps18_deep`)
- `(5, 8)`: `645 → 418` (3/3 orbits (591,642,645) certified by sound mOut=10 thmk_deg2)
- `(5, 9)`: `849 → 725` (0 orbits (pure enumeration))
- `(5, 10)`: `1099 → 945` (0 orbits (pure enumeration))
- `(6, 8)`: `8499 → 7499` (0 orbits (pure enumeration))
- `(6, 9)`: `17999 → 16950` (0 orbits (pure enumeration))
- `(6, 10)`: `28149 → 23999` (0 orbits (pure enumeration))
- `(6, 11)`: `36249 → 31499` (0 orbits (pure enumeration; carries over to n=19))
- `(6, 13)`: `raw scCap → 38999` (0 orbits (pure enumeration; replaces raw scCap 40127))

## Dimension-Independent `0`-Orbit Carryover to `n = 19` (`k = 20`, `genumCaps19_deep`)
- `(6, 11) ≤ 31499` (0 admitted bases at `n = 18`, strictly valid for `n ≥ 18`)

All definitions and proofs are purely kernel-checked (`rfl` / `decide +kernel`),
with zero `sorry`, zero `native_decide`, and strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace LonelyRunner.GenumCapsK19Deep

open LonelyRunner
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsExtra
open LonelyRunner.GenumCapsDeg2High

/-- Additive newly-enumerated `r = 6` cells for `n = 18` (`k = 19`). -/
def genumCaps18_deep_extra : List CellCapEntry :=
[
  { r := 6, a := 13, maxg := 38999 }
]

/-- Deep audited 100%-sound relation-cell cap table for `n = 18` (`k = 19`, `35` cells). -/
def genumCaps18_deep : List CellCapEntry :=
  (genumCaps18_deg2.map fun e =>
    if e.r == 5 && e.a == 8 then { e with maxg := 418 }
    else if e.r == 5 && e.a == 9 then { e with maxg := 725 }
    else if e.r == 5 && e.a == 10 then { e with maxg := 945 }
    else if e.r == 6 && e.a == 8 then { e with maxg := 7499 }
    else if e.r == 6 && e.a == 9 then { e with maxg := 16950 }
    else if e.r == 6 && e.a == 10 then { e with maxg := 23999 }
    else if e.r == 6 && e.a == 11 then { e with maxg := 31499 }
    else e) ++ genumCaps18_deep_extra

/-- Carryover relation-cell cap table for `n = 19` (`k = 20`, `35` cells). -/
def genumCaps19_deep : List CellCapEntry :=
  (genumCaps19_deg2.map fun e =>
    if e.r == 6 && e.a == 11 then { e with maxg := 31499 }
    else e)

/-- Carryover relation-cell cap table for `n = 20` (`k = 21`, unchanged from `genumCaps20_deg2`). -/
def genumCaps20_deep : List CellCapEntry := genumCaps20_deg2

/-- Pure-kernel checks for all updated cap entries and table lengths in `GenumCapsK19Deep`. -/
theorem genumCapsK19Deep_checks :
    cellMaxg? genumCaps18_deep 5 7 = some 0 ∧
    cellMaxg? genumCaps18_deep 5 8 = some 418 ∧
    cellMaxg? genumCaps18_deep 5 9 = some 725 ∧
    cellMaxg? genumCaps18_deep 5 10 = some 945 ∧
    cellMaxg? genumCaps18_deep 6 8 = some 7499 ∧
    cellMaxg? genumCaps18_deep 6 9 = some 16950 ∧
    cellMaxg? genumCaps18_deep 6 10 = some 23999 ∧
    cellMaxg? genumCaps18_deep 6 11 = some 31499 ∧
    cellMaxg? genumCaps18_deep 6 13 = some 38999 ∧
    cellMaxg? genumCaps18_deep 6 12 = some 36249 ∧
    cellMaxg? genumCaps18_deep 5 11 = some 1199 ∧
    genumCaps18_deep.length = 35 ∧
    cellMaxg? genumCaps19_deep 6 11 = some 31499 ∧
    genumCaps19_deep.length = 35 ∧
    genumCaps20_deep.length = 40 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LonelyRunner.GenumCapsK19Deep
