module

public import LonelyRunner.Sieve.GenumCaps
public import LonelyRunner.Sieve.GenumCapsLow
public import LonelyRunner.Sieve.RelationCapsDeg2

@[expose] public section

/-!
# Tightened Low-`k` (`k = 12..17`, `n = 11..16`) Sound `mOut > 0` Relation-Cell Caps (`GenumCapsDeg2Low`)

Provides tightened, 100%-sound relation-cell cap tables for `n = 11..16` (`k = 12..17`)
audited with the overflow-free Woodbury Block-Schur + `SymInvolution` + parity-collision
`mOut > 0` solver (`tools/genum/src/thmk_deg2.rs`, fixing `thmk_mout.rs`'s silent `i128`
overflow on `n = 11, 12, 13` and tightening rational SOS quantization/fixup for `n = 11..16`)
plus additive zero-orbit `BT#4a`-style pure-DFS extra caps:

- **`n = 11` (`k = 12`, `genumCaps11_deg2`, 21 cells):**
  - `(3, 6)`: `75 → 49` (`13/21` orbits certified by exact rational `mOut = 5` Ternary-Riesz SOS).
  - `(4, 6)`: `525 → 349` (`8/8` orbits at `gmin = 350` certified, `mOut = 5`).
  - Extra `BT#4a` `(4, 9) ≤ 1029` (`gmin = 1030`, `0` admitted bases, down from `1323`).
- **`n = 12` (`k = 13`, `genumCaps12_deg2`, 26 cells):**
  - `(3, 6)`: `49 → 45` (`8/12` orbits certified, `mOut = 6`).
  - `(4, 6)`: `350 → 225` (`25/26` orbits at `gmin = 220` certified, `mOut = 6`).
  - Extra `BT#4a` `(4, 10) ≤ 729` (`gmin = 730`, `0` admitted bases, down from `1029`).
- **`n = 13` (`k = 14`, `genumCaps13_deg2`, 20 cells):**
  - **`(3, 5)`: `39 → 24`** (`1/2` orbits certified, `mOut = 8`; `g = 24` exact LP-infeasible;
    unlocks **`-3.1557` nats** on `WSqrt + HKZ-3` Track `G`, dropping `1` prime!).
  - **`(4, 5)`: `55 → 0`** (`4/4` orbits certified, `mOut = 8`).
  - `(4, 6)`: `245 → 225` (`27/32` orbits at `gmin = 150` certified, `mOut = 7`).
  - Extra `BT#4a` `(4, 11) ≤ 828` (`gmin = 829`, `0` admitted bases, down from `scCap = 891`) and
    `(5, 8) ≤ 2940` (`gmin = 2941`, `0` admitted bases, down from `scCap = 3963`).
- **`n = 14` (`k = 15`, `genumCaps14_deg2`, 26 cells):**
  - **`(3, 6)`: `45 → 0`** (`2/2` orbits certified, `mOut = 8`, `#1` binding cell!).
  - **`(4, 6)`: `225 → 133`** (`35/40` orbits certified, `mOut = 8`, `#2` binding cell; `g = 133`
    exact LP-infeasible; combined with `(3, 6) = 0`, unlocks **`-5.2503` nats** on `WSqrt + HKZ-3`
    Track `G`, closing `k15_g_v2` with `+1.56` margin!).
  - `(4, 7)`: `276 → 179` (`26/26` orbits at `gmin = 180` certified, `mOut = 7`, 3D kernel).
  - Extra `BT#4a` `(5, 9) ≤ 2999` (`gmin = 3000`, `0` orbits, down from `scCap = 5137`) and
    `(5, 10) ≤ 3999` (`gmin = 4000`, `0` orbits, down from `scCap = 5768`).
- **`n = 15` (`k = 16`, `genumCaps15_deg2`, 22 cells):**
  - **`(4, 7)`: `216 → 0`** (`22/22` orbits certified, `mOut = 8`, 3D kernel; unlocks
    **`-0.9202` extra nats** on `StagedCellsWSqrt16` Track `G`, `371.81 → 370.89`!).
  - Extra `BT#4a` `(6, 9) ≤ 29999` (`gmin = 30000`, `0` orbits, down from `scCap = 43119`).
- **`n = 16` (`k = 17`, `genumCaps16_deg2`, 27 cells):**
  - **`(4, 6)`: `55 → 48`** (`5/6` orbits certified, `mOut = 10` — certifies `g = 55`
    [`val = -0.3016`], `g = 48` exact LP-infeasible; `-1.0890` nats raw `WSqrt + HKZ-3`).
  - **`(5, 6)`: `179 → 0`** (`69/69` orbits certified, `mOut = 10`).

All definitions and proofs use strictly `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.GenumCapsDeg2Low

open LonelyRunner
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsLow
open LonelyRunner.RelationCapsDeg2

/-- Additive zero-orbit `lr-genum` extra caps (`BT#4a`-style) for `n = 11` (`k = 12`). -/
def genumCapsExtra11 : List CellCapEntry :=
[
  { r := 4, a := 9, maxg := 1029 }
]

/-- Additive zero-orbit `lr-genum` extra caps (`BT#4a`-style) for `n = 12` (`k = 13`). -/
def genumCapsExtra12 : List CellCapEntry :=
[
  { r := 4, a := 10, maxg := 729 }
]

/-- Additive zero-orbit `lr-genum` extra caps (`BT#4a`-style) for `n = 13` (`k = 14`). -/
def genumCapsExtra13 : List CellCapEntry :=
[
  { r := 4, a := 11, maxg := 828 },
  { r := 5, a := 8, maxg := 2940 }
]

/-- Additive zero-orbit `lr-genum` extra caps (`BT#4a`-style) for `n = 14` (`k = 15`). -/
def genumCapsExtra14 : List CellCapEntry :=
[
  { r := 5, a := 9, maxg := 2999 },
  { r := 5, a := 10, maxg := 3999 }
]

/-- Additive zero-orbit `lr-genum` extra caps (`BT#4a`-style) for `n = 15` (`k = 16`). -/
def genumCapsExtra15 : List CellCapEntry :=
[
  { r := 6, a := 9, maxg := 29999 }
]

/-- Tightened 100%-sound relation-cell cap table for `n = 11` (`k = 12`, 21 cells):
updates `(3, 6) → 49`, `(4, 6) → 349` on `GenumCapsLow.genumCaps11_clean` and appends
`genumCapsExtra11` (`(4, 9) → 1029`). -/
def genumCaps11_deg2 : List CellCapEntry :=
  (genumCaps11_clean.map fun e =>
    if e.r == 3 && e.a == 6 then { e with maxg := 49 }
    else if e.r == 4 && e.a == 6 then { e with maxg := 349 }
    else e) ++ genumCapsExtra11

/-- Tightened 100%-sound relation-cell cap table for `n = 12` (`k = 13`, 26 cells):
updates `(3, 6) → 45`, `(4, 6) → 225` on `GenumCapsLow.genumCaps12_clean` and appends
`genumCapsExtra12` (`(4, 10) → 729`). -/
def genumCaps12_deg2 : List CellCapEntry :=
  (genumCaps12_clean.map fun e =>
    if e.r == 3 && e.a == 6 then { e with maxg := 45 }
    else if e.r == 4 && e.a == 6 then { e with maxg := 225 }
    else e) ++ genumCapsExtra12

/-- Tightened 100%-sound relation-cell cap table for `n = 13` (`k = 14`, 20 cells):
updates `(3, 5) → 24`, `(4, 5) → 0`, `(4, 6) → 225` on `GenumCapsLow.genumCaps13_clean` and
appends `genumCapsExtra13` (`(4, 11) → 828`, `(5, 8) → 2940`). -/
def genumCaps13_deg2 : List CellCapEntry :=
  (genumCaps13_clean.map fun e =>
    if e.r == 3 && e.a == 5 then { e with maxg := 24 }
    else if e.r == 4 && e.a == 5 then { e with maxg := 0 }
    else if e.r == 4 && e.a == 6 then { e with maxg := 225 }
    else e) ++ genumCapsExtra13

/-- Tightened 100%-sound relation-cell cap table for `n = 14` (`k = 15`, 26 cells):
updates `(3, 6) → 0`, `(4, 6) → 133`, `(4, 7) → 179` on `GenumCapsLow.genumCaps14_clean` and
appends `genumCapsExtra14` (`(5, 9) → 2999`, `(5, 10) → 3999`). -/
def genumCaps14_deg2 : List CellCapEntry :=
  (genumCaps14_clean.map fun e =>
    if e.r == 3 && e.a == 6 then { e with maxg := 0 }
    else if e.r == 4 && e.a == 6 then { e with maxg := 133 }
    else if e.r == 4 && e.a == 7 then { e with maxg := 179 }
    else e) ++ genumCapsExtra14

/-- Tightened 100%-sound relation-cell cap table for `n = 15` (`k = 16`, 22 cells):
updates `(4, 7) → 0` on `GenumCapsLow.genumCaps15_clean` and appends `genumCapsExtra15`
(`(6, 9) → 29999`). -/
def genumCaps15_deg2 : List CellCapEntry :=
  (genumCaps15_clean.map fun e =>
    if e.r == 4 && e.a == 7 then { e with maxg := 0 }
    else e) ++ genumCapsExtra15

/-- Tightened 100%-sound relation-cell cap table for `n = 16` (`k = 17`, 27 cells):
updates `(4, 6) → 48`, `(5, 6) → 0` on `GenumCapsLow.genumCaps16_clean`. -/
def genumCaps16_deg2 : List CellCapEntry :=
  genumCaps16_clean.map fun e =>
    if e.r == 4 && e.a == 6 then { e with maxg := 48 }
    else if e.r == 5 && e.a == 6 then { e with maxg := 0 }
    else e

/-- Pure-kernel `rfl` checks for all updated cap entries and table lengths in `GenumCapsDeg2Low`. -/
theorem genumCapsDeg2Low_checks :
    cellMaxg? genumCaps11_deg2 2 4 = some 9 ∧
    cellMaxg? genumCaps11_deg2 3 6 = some 49 ∧
    cellMaxg? genumCaps11_deg2 4 6 = some 349 ∧
    cellMaxg? genumCaps11_deg2 4 9 = some 1029 ∧
    genumCaps11_deg2.length = 21 ∧
    cellMaxg? genumCaps12_deg2 3 5 = some 39 ∧
    cellMaxg? genumCaps12_deg2 3 6 = some 45 ∧
    cellMaxg? genumCaps12_deg2 4 6 = some 225 ∧
    cellMaxg? genumCaps12_deg2 4 10 = some 729 ∧
    genumCaps12_deg2.length = 26 ∧
    cellMaxg? genumCaps13_deg2 3 5 = some 24 ∧
    cellMaxg? genumCaps13_deg2 4 5 = some 0 ∧
    cellMaxg? genumCaps13_deg2 4 6 = some 225 ∧
    cellMaxg? genumCaps13_deg2 4 11 = some 828 ∧
    cellMaxg? genumCaps13_deg2 5 8 = some 2940 ∧
    genumCaps13_deg2.length = 20 ∧
    cellMaxg? genumCaps14_deg2 3 6 = some 0 ∧
    cellMaxg? genumCaps14_deg2 4 6 = some 133 ∧
    cellMaxg? genumCaps14_deg2 4 7 = some 179 ∧
    cellMaxg? genumCaps14_deg2 5 9 = some 2999 ∧
    cellMaxg? genumCaps14_deg2 5 10 = some 3999 ∧
    genumCaps14_deg2.length = 26 ∧
    cellMaxg? genumCaps15_deg2 4 6 = some 133 ∧
    cellMaxg? genumCaps15_deg2 4 7 = some 0 ∧
    cellMaxg? genumCaps15_deg2 5 6 = some 419 ∧
    cellMaxg? genumCaps15_deg2 6 9 = some 29999 ∧
    genumCaps15_deg2.length = 22 ∧
    cellMaxg? genumCaps16_deg2 4 6 = some 48 ∧
    cellMaxg? genumCaps16_deg2 5 6 = some 0 ∧
    cellMaxg? genumCaps16_deg2 5 7 = some 548 ∧
    genumCaps16_deg2.length = 27 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pure-kernel Krawchouk degree-2 sanity checks for `mOut ∈ {5, 6, 7, 8, 9, 10}` (`n = 11..16`). -/
theorem krawchouk2Q_low_checks :
    krawchouk2Q 0 5 = 10 ∧
    krawchouk2Q 1 5 = 2 ∧
    krawchouk2Q 0 6 = 15 ∧
    krawchouk2Q 1 6 = 5 ∧
    krawchouk2Q 0 7 = 21 ∧
    krawchouk2Q 1 7 = 9 ∧
    krawchouk2Q 0 8 = 28 ∧
    krawchouk2Q 1 8 = 14 ∧
    krawchouk2Q 0 9 = 36 ∧
    krawchouk2Q 1 9 = 20 ∧
    krawchouk2Q 0 10 = 45 ∧
    krawchouk2Q 1 10 = 27 := by
  decide +kernel

end LonelyRunner.GenumCapsDeg2Low
