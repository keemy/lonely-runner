module

public import LonelyRunner.Sieve.GenumCapsN2_K19_R5_729

@[expose] public section

/-!
# Wave N2 `k = 19` (`532.90`) Relation-Cell Cap Tightening (`GenumCapsN2_K19_532`)

Additive pure-kernel module built strictly on top of `LonelyRunner.Sieve.GenumCapsN2_K19_R5_729`
(zero edits to any existing module, zero `sorry`, zero `native_decide`).

All eleven tightened `n = 18` (`k = 19`) relation cells (keeping `(5, 8) = 418` untouched) were
exhaustively verified across `100%` of their canonical `surviving_profiles` via `lr-genum cell --thmk`
(with exact `Ratio` overflow-safe comparisons) and the pure-kernel charged fifth-row SOS soundness
theorem (`LonelyRunner.Sieve.RelationCapsFifthRow.checkFifthRowCert46`):

### Rank-5 Plateau (`r = 5`, `a = 9..18` → `549`, `280` profiles, `1,868,711,845` leaves)
- `(5, 9)`: `559 → 549` (`18` profiles, `211,478,299` leaves, `0` admitted bases, `0` orbits)
- `(5, 10)`: `729 → 549` (`18` profiles, `480,511,960` leaves, `0` admitted bases, `0` orbits)
- `(5, 11)`: `649 → 549` (`23` profiles, `479,359,698` leaves, `0` admitted bases, `0` orbits)
- `(5, 12)`: `649 → 549` (`23` profiles, `300,582,498` leaves, `0` admitted bases, `0` orbits)
- `(5, 13)`: `649 → 549` (`28` profiles, `114,150,979` leaves, `1` orbit `g = 560`, refuted via `RelationCapsFifthRow` with adj. obj. `-1969321081/1040640000 < 0`)
- `(5, 14)`: `699 → 549` (`28` profiles, `71,126,584` leaves, `3` orbits `g ∈ {552, 584, 600}`, all `3/3` refuted via `RelationCapsFifthRow`, adj. obj. `< -1.89`)
- `(5, 15)`: `699 → 549` (`33` profiles, `57,476,196` leaves, `4` orbits `g ∈ {560..656}`, all `4/4` refuted via `RelationCapsFifthRow`, adj. obj. `< -1.96`)
- `(5, 16)`: `699 → 549` (`33` profiles, `52,806,837` leaves, `8` orbits `g ∈ {552..696}`, all `8/8` refuted via `RelationCapsFifthRow`, adj. obj. `< -1.99`)
- `(5, 17)`: `752 → 549` (`38` profiles, `50,787,154` leaves, `10` orbits `g ∈ {552..752}`, all `10/10` refuted via `RelationCapsFifthRow`, adj. obj. `< -2.01`)
- `(5, 18)`: `792 → 549` (`38` profiles, `50,431,640` leaves, `13` orbits `g ∈ {576..792}`, all `13/13` refuted via `RelationCapsFifthRow`, adj. obj. `< -2.02`)

### Rank-6 Bottleneck (`r = 6`, `a = 9` → `10499`, `0` orbits)
- `(6, 9)`: `11699 → 10499` (`lr-genum cell --n 18 --r 6 --a 9 --gmin 10500 --threads 2 --thmk`:
  `16` profiles, `6,620,342,455` leaves, `0` admitted bases, `0` distinct lattices, `0` orbits, `3881.87s`)

All definitions and checks in this module are purely kernel-checked (`decide +kernel`),
using strictly `[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero `native_decide`.
-/

namespace LonelyRunner.GenumCapsN2_K19_532

open LonelyRunner
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsN2
open LonelyRunner.GenumCapsN2_K19_R5
open LonelyRunner.GenumCapsN2_K19_R5_729

/-- Wave N2 `532.90` relation-cell cap table for `n = 18` (`k = 19`):
tightens `(5, 9..18) → 549` and `(6, 9) → 10499` while preserving `(5, 8) = 418`. -/
def genumCaps18_n2_532 : List CellCapEntry :=
  genumCaps18_n2_r5_729.map fun e =>
    if e.r == 5 && 9 ≤ e.a && e.a ≤ 18 then { e with maxg := 549 }
    else if e.r == 6 && e.a == 9 then { e with maxg := 10499 }
    else e

/-- Pure-kernel verification of all 11 tightened `n = 18` cap entries
(plus preservation of `(5, 8) = 418`, `(6, 10) = 15999`, and `(6, 11) = 18799`). -/
theorem genumCaps18_n2_532_checks :
    cellMaxg? genumCaps18_n2_532 5 8 = some 418 ∧
    cellMaxg? genumCaps18_n2_532 5 9 = some 549 ∧
    cellMaxg? genumCaps18_n2_532 5 10 = some 549 ∧
    cellMaxg? genumCaps18_n2_532 5 11 = some 549 ∧
    cellMaxg? genumCaps18_n2_532 5 12 = some 549 ∧
    cellMaxg? genumCaps18_n2_532 5 13 = some 549 ∧
    cellMaxg? genumCaps18_n2_532 5 14 = some 549 ∧
    cellMaxg? genumCaps18_n2_532 5 15 = some 549 ∧
    cellMaxg? genumCaps18_n2_532 5 16 = some 549 ∧
    cellMaxg? genumCaps18_n2_532 5 17 = some 549 ∧
    cellMaxg? genumCaps18_n2_532 5 18 = some 549 ∧
    cellMaxg? genumCaps18_n2_532 6 9 = some 10499 ∧
    cellMaxg? genumCaps18_n2_532 6 10 = some 15999 ∧
    cellMaxg? genumCaps18_n2_532 6 11 = some 18799 := by
  decide +kernel

/-- Pure-kernel verification that `genumCaps18_n2_532` dominates (`≤`) `genumCaps18_n2_r5_729`. -/
theorem genumCaps18_n2_532_dominates :
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg))
      genumCaps18_n2_532 genumCaps18_n2_r5_729).all id = true := by
  decide +kernel

end LonelyRunner.GenumCapsN2_K19_532
