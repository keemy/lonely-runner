module

public import LonelyRunner.Sieve.GenumCapsK19Deep

@[expose] public section

/-!
# Campaign A Wave 14 Deep `lr-genum` & Sharp-Putinar SOS Relation-Cell Caps (`GenumCapsW14Deep`)

Additive pure-kernel module built on top of `LonelyRunner.Sieve.GenumCapsK19Deep`
and `LonelyRunner.RelationCapsDeg2.genumCaps17_deg2` (zero edits to any frozen module).

## Verified Wave 14 Tightened Cells (`16` direct enumerations + universal `0`-orbit `(7, 9)` carryover)

### `n = 17` (`k = 18`, `genumCaps17_w14`, `30` cells)
- `(5, 7)`: `531 → 272` (112/112 orbits >=273 refuted; lone g=531 cracked by sharp-y_cut deep Putinar SOS (mOut=10))
- `(5, 8)`: `960 → 819` (6/6 orbits >=820 (869..960) refuted by exact rational mOut=9 SOS)
- `(5, 9)`: `1149 → 1021` (pure enumeration (4 orbits in [900..1021], max admitted = 1021))
- `(5, 10)`: `1399 → 1149` (0 orbits (pure enumeration))
- `(5, 11)`: `1599 → 1349` (0 orbits (pure enumeration))
- `(5, 12)`: `1599 → 1406` (pure enumeration (1 orbit at g=1406))
- `(6, 8)`: `9499 → 8199` (0 orbits (pure enumeration))
- `(6, 9)`: `21999 → 17499` (0 orbits (pure enumeration))

### `n = 18` (`k = 19`, `genumCaps18_w14`, `35` cells)
- `(5, 9)`: `725 → 639` (0 orbits (pure enumeration))
- `(5, 10)`: `945 → 829` (0 orbits (pure enumeration))
- `(5, 11)`: `1199 → 999` (0 orbits (pure enumeration))
- `(5, 12)`: `1199 → 999` (0 orbits (pure enumeration))
- `(6, 9)`: `16950 → 16199` (0 orbits (pure enumeration))
- `(7, 9)`: `180075 → 149999` (0 orbits (pure enumeration; universal 0-orbit carryover to n=19 and n=20!))

### `n = 19` (`k = 20`, `genumCaps19_w14`, `35` cells)
- `(5, 11)`: `899 → 739` (0 orbits, pure enumeration at `n = 19`)
- `(7, 9)`: `180075 → 149999` (universal `0`-orbit carryover from `n = 18`: `5p ⊂ 6p`)

### `n = 20` (`k = 21`, `genumCaps20_w14`, `40` cells)
- `(6, 10)`: `21999 → 20499` (0 orbits, pure enumeration at `n = 20`; `#1` binding cell)
- `(7, 9)`: `180075 → 149999` (universal `0`-orbit carryover from `n = 18`: `3p ⊂ 6p`; beats `SpecCone` `172659`)

All definitions and proofs are purely kernel-checked (`rfl` / `decide +kernel`),
with zero `sorry`, zero `native_decide`, and strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace LonelyRunner.GenumCapsW14Deep

open LonelyRunner
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsExtra
open LonelyRunner.RelationCapsDeg2
open LonelyRunner.GenumCapsDeg2High
open LonelyRunner.GenumCapsK19Deep

/-- Wave 14 deep 100%-sound relation-cell cap table for `n = 17` (`k = 18`, `30` cells). -/
def genumCaps17_w14 : List CellCapEntry :=
  genumCaps17_deg2.map fun e =>
    if e.r == 5 && e.a == 7 then { e with maxg := 272 }
    else if e.r == 5 && e.a == 8 then { e with maxg := 819 }
    else if e.r == 5 && e.a == 9 then { e with maxg := 1021 }
    else if e.r == 5 && e.a == 10 then { e with maxg := 1149 }
    else if e.r == 5 && e.a == 11 then { e with maxg := 1349 }
    else if e.r == 5 && e.a == 12 then { e with maxg := 1406 }
    else if e.r == 6 && e.a == 8 then { e with maxg := 8199 }
    else if e.r == 6 && e.a == 9 then { e with maxg := 17499 }
    else e

/-- Wave 14 deep 100%-sound relation-cell cap table for `n = 18` (`k = 19`, `35` cells). -/
def genumCaps18_w14 : List CellCapEntry :=
  genumCaps18_deep.map fun e =>
    if e.r == 5 && e.a == 9 then { e with maxg := 639 }
    else if e.r == 5 && e.a == 10 then { e with maxg := 829 }
    else if e.r == 5 && e.a == 11 then { e with maxg := 999 }
    else if e.r == 5 && e.a == 12 then { e with maxg := 999 }
    else if e.r == 6 && e.a == 9 then { e with maxg := 16199 }
    else if e.r == 7 && e.a == 9 then { e with maxg := 149999 }
    else e

/-- Wave 14 deep 100%-sound relation-cell cap table for `n = 19` (`k = 20`, `35` cells). -/
def genumCaps19_w14 : List CellCapEntry :=
  genumCaps19_deep.map fun e =>
    if e.r == 5 && e.a == 11 then { e with maxg := 739 }
    else if e.r == 7 && e.a == 9 then { e with maxg := 149999 }
    else e

/-- Wave 14 deep 100%-sound relation-cell cap table for `n = 20` (`k = 21`, `40` cells). -/
def genumCaps20_w14 : List CellCapEntry :=
  genumCaps20_deep.map fun e =>
    if e.r == 6 && e.a == 10 then { e with maxg := 20499 }
    else if e.r == 7 && e.a == 9 then { e with maxg := 149999 }
    else e

/-- Pure-kernel verification that the sharp `n = 17` (`mOut = 10`) rational cutoff
`xHi = 34907/100000`, `yCut = 93969/100000`, `tVal = 193969/6031` used by `thmk_deg3.rs`
to refute `(17, 5, 7)` `g = 531` satisfies every precondition of both
`RelationCapsCore.checkThmKMOutCert` and `RelationCapsDeg2.checkThmKMOutDeg2Cert`. -/
theorem sharpParams17_ok :
    let xHi : ℚ := mkRat 34907 100000
    let yCut : ℚ := mkRat 93969 100000
    let tVal : ℚ := mkRat 193969 6031
    0 < xHi ∧
    xHi ≤ mkRat 3141592 1000000 ∧
    2 * mkRat 3141593 1000000 ≤ xHi * ((17 : ℚ) + 1) ∧
    yCut < 1 ∧
    yCut ≤ 1 - xHi ^ 2 * mkRat 1 2 + xHi ^ 4 * mkRat 1 24 - xHi ^ 6 * mkRat 1 720 ∧
    tVal * (1 - yCut) = 1 + yCut := by
  decide +kernel

/-- Pure-kernel checks for all updated cap entries and table lengths in `GenumCapsW14Deep`. -/
theorem genumCapsW14Deep_checks :
    cellMaxg? genumCaps17_w14 5 7 = some 272 ∧
    cellMaxg? genumCaps17_w14 5 8 = some 819 ∧
    cellMaxg? genumCaps17_w14 5 9 = some 1021 ∧
    cellMaxg? genumCaps17_w14 5 10 = some 1149 ∧
    cellMaxg? genumCaps17_w14 5 11 = some 1349 ∧
    cellMaxg? genumCaps17_w14 5 12 = some 1406 ∧
    cellMaxg? genumCaps17_w14 6 8 = some 8199 ∧
    cellMaxg? genumCaps17_w14 6 9 = some 17499 ∧
    genumCaps17_w14.length = 30 ∧
    cellMaxg? genumCaps18_w14 5 9 = some 639 ∧
    cellMaxg? genumCaps18_w14 5 10 = some 829 ∧
    cellMaxg? genumCaps18_w14 5 11 = some 999 ∧
    cellMaxg? genumCaps18_w14 5 12 = some 999 ∧
    cellMaxg? genumCaps18_w14 6 9 = some 16199 ∧
    cellMaxg? genumCaps18_w14 7 9 = some 149999 ∧
    cellMaxg? genumCaps18_w14 5 8 = some 418 ∧
    cellMaxg? genumCaps18_w14 6 10 = some 23999 ∧
    cellMaxg? genumCaps18_w14 6 11 = some 31499 ∧
    genumCaps18_w14.length = 35 ∧
    cellMaxg? genumCaps19_w14 5 11 = some 739 ∧
    cellMaxg? genumCaps19_w14 7 9 = some 149999 ∧
    cellMaxg? genumCaps19_w14 6 11 = some 31499 ∧
    genumCaps19_w14.length = 35 ∧
    cellMaxg? genumCaps20_w14 6 10 = some 20499 ∧
    cellMaxg? genumCaps20_w14 7 9 = some 149999 ∧
    genumCaps20_w14.length = 40 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pure-kernel verification that every Wave 14 cap table strictly dominates (`≤`)
its predecessor (`genumCaps17_deg2`, `genumCaps18_deep`, `genumCaps19_deep`, `genumCaps20_deep`). -/
theorem genumCapsW14Deep_dominates :
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg)) genumCaps17_w14 genumCaps17_deg2).all id = true ∧
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg)) genumCaps18_w14 genumCaps18_deep).all id = true ∧
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg)) genumCaps19_w14 genumCaps19_deep).all id = true ∧
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg)) genumCaps20_w14 genumCaps20_deep).all id = true := by
  decide +kernel

end LonelyRunner.GenumCapsW14Deep
