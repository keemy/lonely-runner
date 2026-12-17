module

public import LonelyRunner.Sieve.GenumCapsN2_K20_R5_589

@[expose] public section

/-!
# Wave N2 `k = 20` Rank-5 Plateau Cap Tightening to `329` (`GenumCapsN2_K20_R5_329`)

Additive pure-kernel module built strictly on top of `LonelyRunner.Sieve.GenumCapsN2_K20_R5_589`
(zero edits to any existing module, zero `sorry`, zero `native_decide`).

All eleven `n = 19` (`k = 20`), `r = 5`, `a = 9..19` relation cells were exhaustively verified
via `lr-genum cell --n 19 --r 5 --a <a> --gmin 330 --threads 4 --thmk` across `100%` of their
canonical `surviving_profiles` (`285` profiles, `1,586,513,113` leaves, `0` admitted bases,
`0` distinct lattices, `0` orbits in every cell, `281.69s` total):

- `(5, 9)`: `432 → 329` (`17` profiles, `192,733,407` leaves, `0` orbits)
- `(5, 10)`: `574 → 329` (`17` profiles, `455,977,728` leaves, `0` orbits)
- `(5, 11)`: `589 → 329` (`21` profiles, `399,656,199` leaves, `0` orbits)
- `(5, 12)`: `589 → 329` (`21` profiles, `189,163,001` leaves, `0` orbits)
- `(5, 13)`: `589 → 329` (`25` profiles, `75,372,088` leaves, `0` orbits)
- `(5, 14)`: `589 → 329` (`25` profiles, `52,419,442` leaves, `0` orbits)
- `(5, 15)`: `589 → 329` (`29` profiles, `45,936,399` leaves, `0` orbits)
- `(5, 16)`: `589 → 329` (`29` profiles, `44,354,273` leaves, `0` orbits)
- `(5, 17)`: `589 → 329` (`33` profiles, `43,724,082` leaves, `0` orbits)
- `(5, 18)`: `589 → 329` (`32` profiles, `43,647,376` leaves, `0` orbits)
- `(5, 19)`: `589 → 329` (`36` profiles, `43,529,118` leaves, `0` orbits)

All definitions and checks are purely kernel-checked (`decide +kernel`),
with zero `sorry`, zero `native_decide`, and zero extra axioms.
-/

namespace LonelyRunner.GenumCapsN2_K20_R5_329

open LonelyRunner
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsN2
open LonelyRunner.GenumCapsN2_K20_R5
open LonelyRunner.GenumCapsN2_K20_R5_589

/-- Wave N2 + `r = 5` `329`-plateau relation-cell cap table for `n = 19` (`k = 20`, `35` cells). -/
def genumCaps19_n2_r5_329 : List CellCapEntry :=
  genumCaps19_n2_r5_589.map fun e =>
    if e.r == 5 && 9 ≤ e.a && e.a ≤ 19 then { e with maxg := 329 }
    else e

/-- Pure-kernel verification of all 11 tightened `n = 19, r = 5, a = 9..19` cap entries
(plus table length and preservation of `(5, 8)`, `(6, 9)`, `(6, 10)`, and `(6, 11)`). -/
theorem genumCaps19_n2_r5_329_checks :
    cellMaxg? genumCaps19_n2_r5_329 5 8 = cellMaxg? genumCaps19_n2_r5_589 5 8 ∧
    cellMaxg? genumCaps19_n2_r5_329 5 9 = some 329 ∧
    cellMaxg? genumCaps19_n2_r5_329 5 10 = some 329 ∧
    cellMaxg? genumCaps19_n2_r5_329 5 11 = some 329 ∧
    cellMaxg? genumCaps19_n2_r5_329 5 12 = some 329 ∧
    cellMaxg? genumCaps19_n2_r5_329 5 13 = some 329 ∧
    cellMaxg? genumCaps19_n2_r5_329 5 14 = some 329 ∧
    cellMaxg? genumCaps19_n2_r5_329 5 15 = some 329 ∧
    cellMaxg? genumCaps19_n2_r5_329 5 16 = some 329 ∧
    cellMaxg? genumCaps19_n2_r5_329 5 17 = some 329 ∧
    cellMaxg? genumCaps19_n2_r5_329 5 18 = some 329 ∧
    cellMaxg? genumCaps19_n2_r5_329 5 19 = some 329 ∧
    cellMaxg? genumCaps19_n2_r5_329 6 9 = some 10299 ∧
    cellMaxg? genumCaps19_n2_r5_329 6 10 = some 12699 ∧
    cellMaxg? genumCaps19_n2_r5_329 6 11 = some 16299 ∧
    genumCaps19_n2_r5_329.length = 35 := by
  decide +kernel

/-- Pure-kernel verification that `genumCaps19_n2_r5_329` dominates (`≤`) `genumCaps19_n2_r5_589`. -/
theorem genumCaps19_n2_r5_329_dominates :
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg))
      genumCaps19_n2_r5_329 genumCaps19_n2_r5_589).all id = true := by
  decide +kernel

end LonelyRunner.GenumCapsN2_K20_R5_329
