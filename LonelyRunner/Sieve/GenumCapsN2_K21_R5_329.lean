module

public import LonelyRunner.Sieve.GenumCapsN2_K21_R5

@[expose] public section

/-!
# Wave N2 `k = 21` Rank-5 Plateau Cap Tightening to `329` (`GenumCapsN2_K21_R5_329`)

Additive pure-kernel module built strictly on top of `LonelyRunner.Sieve.GenumCapsN2_K21_R5`
(zero edits to any existing module, zero `sorry`, zero `native_decide`).

All eleven `n = 20` (`k = 21`), `r = 5`, `a = 10..20` relation cells were exhaustively verified
via `lr-genum cell --n 20 --r 5 --a <a> --gmin 330 --threads 4 --thmk` across `100%` of their
canonical `surviving_profiles` (`280` profiles, `1,099,999,774` leaves, `0` admitted bases,
`0` distinct lattices, `0` orbits in every cell, `181.45s` total):

- `(5, 10)`: `494 → 329` (`15` profiles, `343,518,687` leaves, `0` orbits)
- `(5, 11)`: `539 → 329` (`19` profiles, `330,300,855` leaves, `0` orbits)
- `(5, 12)`: `539 → 329` (`19` profiles, `103,022,287` leaves, `0` orbits)
- `(5, 13)`: `539 → 329` (`23` profiles, `55,479,695` leaves, `0` orbits)
- `(5, 14)`: `539 → 329` (`23` profiles, `41,842,068` leaves, `0` orbits)
- `(5, 15)`: `539 → 329` (`27` profiles, `38,492,958` leaves, `0` orbits)
- `(5, 16)`: `539 → 329` (`27` profiles, `37,914,348` leaves, `0` orbits)
- `(5, 17)`: `539 → 329` (`31` profiles, `37,520,017` leaves, `0` orbits)
- `(5, 18)`: `539 → 329` (`30` profiles, `37,430,024` leaves, `0` orbits)
- `(5, 19)`: `539 → 329` (`34` profiles, `37,196,668` leaves, `0` orbits)
- `(5, 20)`: `539 → 329` (`32` profiles, `37,282,167` leaves, `0` orbits)

All definitions and checks are purely kernel-checked (`decide +kernel`),
with zero `sorry`, zero `native_decide`, and zero extra axioms.
-/

namespace LonelyRunner.GenumCapsN2_K21_R5_329

open LonelyRunner
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsN2
open LonelyRunner.GenumCapsN2_K21_R5

/-- Wave N2 + `r = 5` `329`-plateau relation-cell cap table for `n = 20` (`k = 21`). -/
def genumCaps20_n2_r5_329 : List CellCapEntry :=
  genumCaps20_n2_r5.map fun e =>
    if e.r == 5 && 10 ≤ e.a && e.a ≤ 20 then { e with maxg := 329 }
    else e

/-- Pure-kernel verification of all 11 tightened `n = 20, r = 5, a = 10..20` cap entries
(plus preservation of `(5, 9)`, `(6, 9)`, `(6, 10)`, and `(6, 11)`). -/
theorem genumCaps20_n2_r5_329_checks :
    cellMaxg? genumCaps20_n2_r5_329 5 9 = cellMaxg? genumCaps20_n2_r5 5 9 ∧
    cellMaxg? genumCaps20_n2_r5_329 5 10 = some 329 ∧
    cellMaxg? genumCaps20_n2_r5_329 5 11 = some 329 ∧
    cellMaxg? genumCaps20_n2_r5_329 5 12 = some 329 ∧
    cellMaxg? genumCaps20_n2_r5_329 5 13 = some 329 ∧
    cellMaxg? genumCaps20_n2_r5_329 5 14 = some 329 ∧
    cellMaxg? genumCaps20_n2_r5_329 5 15 = some 329 ∧
    cellMaxg? genumCaps20_n2_r5_329 5 16 = some 329 ∧
    cellMaxg? genumCaps20_n2_r5_329 5 17 = some 329 ∧
    cellMaxg? genumCaps20_n2_r5_329 5 18 = some 329 ∧
    cellMaxg? genumCaps20_n2_r5_329 5 19 = some 329 ∧
    cellMaxg? genumCaps20_n2_r5_329 5 20 = some 329 ∧
    cellMaxg? genumCaps20_n2_r5_329 6 9 = some 8999 ∧
    cellMaxg? genumCaps20_n2_r5_329 6 10 = some 12699 ∧
    cellMaxg? genumCaps20_n2_r5_329 6 11 = some 14999 := by
  decide +kernel

/-- Pure-kernel verification that `genumCaps20_n2_r5_329` dominates (`≤`) `genumCaps20_n2_r5`. -/
theorem genumCaps20_n2_r5_329_dominates :
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg))
      genumCaps20_n2_r5_329 genumCaps20_n2_r5).all id = true := by
  decide +kernel

end LonelyRunner.GenumCapsN2_K21_R5_329
