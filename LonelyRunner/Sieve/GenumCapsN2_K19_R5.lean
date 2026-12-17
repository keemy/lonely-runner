module

public import LonelyRunner.Sieve.GenumCapsN2

@[expose] public section

/-!
# Wave N2 `k = 19` Rank-5 Cap Tightening (`GenumCapsN2_K19_R5`)

Additive pure-kernel module built strictly on top of `LonelyRunner.Sieve.GenumCapsN2`
(zero edits to any existing module, zero `sorry`, zero `native_decide`).

All eight `n = 18` (`k = 19`), `r = 5`, `a = 11..18` relation cells were exhaustively verified
via `lr-genum cell --n 18 --r 5 --a <a> --gmin <gmin> --threads 4 --thmk` across `100%` of
their canonical `surviving_profiles` (`0` admitted bases, `0` orbits in every cell):

- `(5, 11)`: `839 → 649` (`22` profiles, `445,510,769` leaves, `0` orbits)
- `(5, 12)`: `999 → 649` (`22` profiles, `284,181,917` leaves, `0` orbits)
- `(5, 13)`: `1009 → 649` (`27` profiles, `108,207,172` leaves, `0` orbits)
- `(5, 14)`: `1009 → 699` (`26` profiles, `67,090,112` leaves, `0` orbits)
- `(5, 15)`: `1199 → 699` (`31` profiles, `55,833,133` leaves, `0` orbits)
- `(5, 16)`: `1199 → 699` (`31` profiles, `52,104,978` leaves, `0` orbits)
- `(5, 17)`: `1199 → 752` (`35` profiles, `50,193,122` leaves, `0` orbits)
- `(5, 18)`: `1199 → 792` (`35` profiles, `49,973,144` leaves, `0` orbits)

All definitions and checks are purely kernel-checked (`decide +kernel`),
with zero `sorry`, zero `native_decide`, and zero extra axioms.
-/

namespace LonelyRunner.GenumCapsN2_K19_R5

open LonelyRunner
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsN2

/-- Wave N2 + `r = 5` tightened relation-cell cap table for `n = 18` (`k = 19`). -/
def genumCaps18_n2_r5 : List CellCapEntry :=
  genumCaps18_n2.map fun e =>
    if e.r == 5 && (e.a == 11 || e.a == 12 || e.a == 13) then { e with maxg := 649 }
    else if e.r == 5 && (e.a == 14 || e.a == 15 || e.a == 16) then { e with maxg := 699 }
    else if e.r == 5 && e.a == 17 then { e with maxg := 752 }
    else if e.r == 5 && e.a == 18 then { e with maxg := 792 }
    else e

/-- Pure-kernel verification of all 8 tightened `n = 18, r = 5, a = 11..18` cap entries. -/
theorem genumCaps18_n2_r5_checks :
    cellMaxg? genumCaps18_n2_r5 5 11 = some 649 ∧
    cellMaxg? genumCaps18_n2_r5 5 12 = some 649 ∧
    cellMaxg? genumCaps18_n2_r5 5 13 = some 649 ∧
    cellMaxg? genumCaps18_n2_r5 5 14 = some 699 ∧
    cellMaxg? genumCaps18_n2_r5 5 15 = some 699 ∧
    cellMaxg? genumCaps18_n2_r5 5 16 = some 699 ∧
    cellMaxg? genumCaps18_n2_r5 5 17 = some 752 ∧
    cellMaxg? genumCaps18_n2_r5 5 18 = some 792 ∧
    cellMaxg? genumCaps18_n2_r5 6 9 = some 11699 ∧
    cellMaxg? genumCaps18_n2_r5 6 10 = some 15999 ∧
    cellMaxg? genumCaps18_n2_r5 6 11 = some 18799 := by
  decide +kernel

/-- Pure-kernel verification that `genumCaps18_n2_r5` dominates (`≤`) `genumCaps18_n2`. -/
theorem genumCaps18_n2_r5_dominates :
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg))
      genumCaps18_n2_r5 genumCaps18_n2).all id = true := by
  decide +kernel

end LonelyRunner.GenumCapsN2_K19_R5
