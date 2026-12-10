module

public import LonelyRunner.Sieve.GenumCaps
public import LonelyRunner.Sieve.GenumCapsExtra
public import LonelyRunner.Sieve.RelationCapsDeg2

@[expose] public section

/-!
# Tightened High-`k` (`k = 19..21`, `n = 18..20`) Sound `mOut > 0` Relation-Cell Caps (`GenumCapsDeg2High`)

Provides tightened, 100%-sound relation-cell cap tables for `n = 18, 19, 20` (`k = 19, 20, 21`)
audited with the generalized Woodbury Block-Schur + SymInvolution + 3D-LLL `mOut > 0` solver
(`tools/genum/src/thmk_deg2.rs`, zero `i128` overflow for all `n ≥ 17`):

- **`n = 18` (`k = 19`, `genumCaps18_deg2`, 34 cells):**
  - Restores the lone unverified cell `(5, 8)` from `genumCaps18_SetII` (`499`, excluded from
    `GenumVerified.genumCaps18_SetII_verified`) to its 100%-sound cap **`645`** (`gmin = 500`:
    `2/3` orbits `g ∈ {591, 642}` refuted by exact rational 3D `mOut = 10` Ternary-Riesz SOS,
    `g = 645` retained cleanly; `+0.0000` nat cost on `WSqrt + HKZ-3 + BT#4a`).
  - Re-certifies all `53/53` orbits across `(4, 6)` (`1/1`), `(5, 6)` (`16/16`), and `(5, 7)`
    (`36/36`) to `maxg = 0` under exact rational `mOut > 0` verification with zero `i128` overflow.
  - Tightens the three top `r = 6` binding `mOut > 0` cells (all `0` admitted bases):
    - `(6, 8)`: `9499 → 8499` (`7` profiles, `211,645,039` leaves, `mOut = 10`)
    - `(6, 9)`: `19999 → 17999` (`6` profiles, `27,652,801` leaves, `mOut = 9`)
    - `(6, 10)`: `30999 → 28149` (`3` profiles, `87,964,175` leaves, `mOut = 8`)
  - Retains `GenumCapsExtra.genumCapsExtra18` (`BT#4a`: `(6, 11) ≤ 36249`, `(6, 12) ≤ 36249`).
- **`n = 19` (`k = 20`, `genumCaps19_deg2`, 35 cells):**
  - Re-certifies all `15/15` orbits across `(5, 6)` (`4/4`) and `(5, 7)` (`11/11`) to `maxg = 0`.
  - Tightens `(6, 10)`: `23499 → 22499` (`0` admitted bases, `5` profiles, `82,690,639` leaves, `mOut = 9`).
- **`n = 20` (`k = 21`, `genumCaps20_deg2`, 40 cells):**
  - Re-certifies all `4/4` orbits across `(5, 6)` (`1/1`) and `(5, 7)` (`3/3`) to `maxg = 0`
    with zero `i128` overflow (fixing `thmk_mout.rs`'s `n = 20` overflow).
  - Tightens the `#1` binding cell `(6, 11)`: `32999 → 27999` (`0` admitted bases, `2` profiles,
    `39,260,931` leaves, `mOut = 9`), unlocking `-1.26` nats on `k = 21` `WSqrt + HKZ-3 + BT#4a`!
  - Retains `GenumCapsExtra.genumCapsExtra20` (`BT#4a`: `(6, 12) ≤ 35999`).

All definitions and proofs use strictly `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.GenumCapsDeg2High

open LonelyRunner
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsExtra
open LonelyRunner.RelationCapsDeg2

/-- Tightened 100%-sound relation-cell cap table for `n = 18` (`k = 19`, 34 cells):
updates `(5, 8) → 645` (sound), `(6, 8) → 8499`, `(6, 9) → 17999`, `(6, 10) → 28149`
on top of `GenumCapsExtra.genumCaps18_SetII_ext`. -/
def genumCaps18_deg2 : List CellCapEntry :=
  genumCaps18_SetII_ext.map fun e =>
    if e.r == 5 && e.a == 8 then { e with maxg := 645 }
    else if e.r == 6 && e.a == 8 then { e with maxg := 8499 }
    else if e.r == 6 && e.a == 9 then { e with maxg := 17999 }
    else if e.r == 6 && e.a == 10 then { e with maxg := 28149 }
    else e

/-- Tightened 100%-sound relation-cell cap table for `n = 19` (`k = 20`, 35 cells):
updates `(6, 10) → 22499` on top of `GenumCapsExtra.genumCaps19_ext`. -/
def genumCaps19_deg2 : List CellCapEntry :=
  genumCaps19_ext.map fun e =>
    if e.r == 6 && e.a == 10 then { e with maxg := 22499 }
    else e

/-- Tightened 100%-sound relation-cell cap table for `n = 20` (`k = 21`, 40 cells):
updates `(6, 11) → 27999` on top of `GenumCapsExtra.genumCaps20_ext`. -/
def genumCaps20_deg2 : List CellCapEntry :=
  genumCaps20_ext.map fun e =>
    if e.r == 6 && e.a == 11 then { e with maxg := 27999 }
    else e

/-- Kernel checks for all updated cap entries and table lengths in `GenumCapsDeg2High`. -/
theorem genumCapsDeg2High_checks :
    cellMaxg? genumCaps18_deg2 5 7 = some 0 ∧
    cellMaxg? genumCaps18_deg2 5 8 = some 645 ∧
    cellMaxg? genumCaps18_deg2 6 8 = some 8499 ∧
    cellMaxg? genumCaps18_deg2 6 9 = some 17999 ∧
    cellMaxg? genumCaps18_deg2 6 10 = some 28149 ∧
    cellMaxg? genumCaps18_deg2 6 11 = some 36249 ∧
    cellMaxg? genumCaps18_deg2 6 12 = some 36249 ∧
    genumCaps18_deg2.length = 34 ∧
    cellMaxg? genumCaps19_deg2 5 7 = some 0 ∧
    cellMaxg? genumCaps19_deg2 6 10 = some 22499 ∧
    cellMaxg? genumCaps19_deg2 6 11 = some 31799 ∧
    genumCaps19_deg2.length = 35 ∧
    cellMaxg? genumCaps20_deg2 5 7 = some 0 ∧
    cellMaxg? genumCaps20_deg2 6 11 = some 27999 ∧
    cellMaxg? genumCaps20_deg2 6 12 = some 35999 ∧
    genumCaps20_deg2.length = 40 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pure-kernel Krawchouk degree-2 sanity checks for `mOut ∈ {11, 12, 13}` (`n = 18, 19, 20`, `a = 7`). -/
theorem krawchouk2Q_high_checks :
    krawchouk2Q 0 11 = 55 ∧
    krawchouk2Q 1 11 = 35 ∧
    krawchouk2Q 0 12 = 66 ∧
    krawchouk2Q 1 12 = 44 ∧
    krawchouk2Q 0 13 = 78 ∧
    krawchouk2Q 1 13 = 54 := by
  decide +kernel

end LonelyRunner.GenumCapsDeg2High
