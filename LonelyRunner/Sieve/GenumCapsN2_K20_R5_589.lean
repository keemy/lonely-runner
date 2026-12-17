module

public import LonelyRunner.Sieve.GenumCapsN2_K20_R5

@[expose] public section

/-!
# Wave N2 `k = 20` Rank-5 Plateau Cap Tightening to `589` (`GenumCapsN2_K20_R5_589`)

Additive pure-kernel module built strictly on top of `LonelyRunner.Sieve.GenumCapsN2_K20_R5`
(zero edits to any existing module, zero `sorry`, zero `native_decide`).

All nine `n = 19` (`k = 20`), `r = 5`, `a = 11..19` relation cells were exhaustively verified
via `lr-genum cell --n 19 --r 5 --a <a> --gmin 590 --threads 4 --thmk` across `100%` of their
canonical `surviving_profiles` (`235` profiles, `874,080,077` leaves, `0` admitted bases,
`0` distinct lattices, `0` orbits in every cell, `150.57s` total):

- `(5, 11)`: `739 → 589` (`19` profiles, `359,552,638` leaves, `0` orbits)
- `(5, 12)`: `779 → 589` (`19` profiles, `173,456,542` leaves, `0` orbits)
- `(5, 13)`: `779 → 589` (`23` profiles, `70,246,133` leaves, `0` orbits)
- `(5, 14)`: `779 → 589` (`23` profiles, `50,723,779` leaves, `0` orbits)
- `(5, 15)`: `779 → 589` (`27` profiles, `45,314,535` leaves, `0` orbits)
- `(5, 16)`: `779 → 589` (`27` profiles, `44,099,020` leaves, `0` orbits)
- `(5, 17)`: `779 → 589` (`31` profiles, `43,602,722` leaves, `0` orbits)
- `(5, 18)`: `779 → 589` (`31` profiles, `43,587,154` leaves, `0` orbits)
- `(5, 19)`: `779 → 589` (`35` profiles, `43,497,554` leaves, `0` orbits)

All definitions and checks are purely kernel-checked (`decide +kernel`),
with zero `sorry`, zero `native_decide`, and zero extra axioms.
-/

namespace LonelyRunner.GenumCapsN2_K20_R5_589

open LonelyRunner
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsN2
open LonelyRunner.GenumCapsN2_K20_R5

/-- Wave N2 + `r = 5` `589`-plateau relation-cell cap table for `n = 19` (`k = 20`, `35` cells). -/
def genumCaps19_n2_r5_589 : List CellCapEntry :=
  genumCaps19_n2_r5.map fun e =>
    if e.r == 5 && 11 ≤ e.a && e.a ≤ 19 then { e with maxg := 589 }
    else e

/-- Pure-kernel verification of all 9 tightened `n = 19, r = 5, a = 11..19` cap entries
(plus table length and preservation of `(5, 10)`, `(6, 9)`, `(6, 10)`, and `(6, 11)`). -/
theorem genumCaps19_n2_r5_589_checks :
    cellMaxg? genumCaps19_n2_r5_589 5 10 = some 574 ∧
    cellMaxg? genumCaps19_n2_r5_589 5 11 = some 589 ∧
    cellMaxg? genumCaps19_n2_r5_589 5 12 = some 589 ∧
    cellMaxg? genumCaps19_n2_r5_589 5 13 = some 589 ∧
    cellMaxg? genumCaps19_n2_r5_589 5 14 = some 589 ∧
    cellMaxg? genumCaps19_n2_r5_589 5 15 = some 589 ∧
    cellMaxg? genumCaps19_n2_r5_589 5 16 = some 589 ∧
    cellMaxg? genumCaps19_n2_r5_589 5 17 = some 589 ∧
    cellMaxg? genumCaps19_n2_r5_589 5 18 = some 589 ∧
    cellMaxg? genumCaps19_n2_r5_589 5 19 = some 589 ∧
    cellMaxg? genumCaps19_n2_r5_589 6 9 = some 10299 ∧
    cellMaxg? genumCaps19_n2_r5_589 6 10 = some 12699 ∧
    cellMaxg? genumCaps19_n2_r5_589 6 11 = some 16299 ∧
    genumCaps19_n2_r5_589.length = 35 := by
  decide +kernel

/-- Pure-kernel verification that `genumCaps19_n2_r5_589` dominates (`≤`) `genumCaps19_n2_r5`. -/
theorem genumCaps19_n2_r5_589_dominates :
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg))
      genumCaps19_n2_r5_589 genumCaps19_n2_r5).all id = true := by
  decide +kernel

end LonelyRunner.GenumCapsN2_K20_R5_589
