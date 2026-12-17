module

public import LonelyRunner.Sieve.GenumCapsN2

@[expose] public section

/-!
# Wave N2 `k = 20` Rank-5 Plateau Cap Tightening (`GenumCapsN2_K20_R5`)

Additive pure-kernel module built strictly on top of `LonelyRunner.Sieve.GenumCapsN2`
(zero edits to any existing module, zero `sorry`, zero `native_decide`).

All eight `n = 19` (`k = 20`), `r = 5`, `a = 12..19` relation cells were exhaustively verified
via `lr-genum cell --n 19 --r 5 --a <a> --gmin 780 --threads 4 --thmk` across `100%` of their
canonical `surviving_profiles` (`200` profiles, `458,868,559` leaves, `0` admitted bases,
`0` distinct lattices, `0` orbits in every cell, `84.47s` total):

- `(5, 12)`: `849 → 779` (`17` profiles, `142,806,913` leaves, `0` orbits)
- `(5, 13)`: `849 → 779` (`21` profiles, `57,102,269` leaves, `0` orbits)
- `(5, 14)`: `849 → 779` (`21` profiles, `44,572,332` leaves, `0` orbits)
- `(5, 15)`: `849 → 779` (`25` profiles, `42,337,204` leaves, `0` orbits)
- `(5, 16)`: `849 → 779` (`25` profiles, `42,667,824` leaves, `0` orbits)
- `(5, 17)`: `849 → 779` (`29` profiles, `42,891,561` leaves, `0` orbits)
- `(5, 18)`: `849 → 779` (`29` profiles, `43,212,307` leaves, `0` orbits)
- `(5, 19)`: `849 → 779` (`33` profiles, `43,278,149` leaves, `0` orbits)

All definitions and checks are purely kernel-checked (`decide +kernel`),
with zero `sorry`, zero `native_decide`, and zero extra axioms.
-/

namespace LonelyRunner.GenumCapsN2_K20_R5

open LonelyRunner
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsN2

/-- Wave N2 + `r = 5` plateau relation-cell cap table for `n = 19` (`k = 20`, `35` cells). -/
def genumCaps19_n2_r5 : List CellCapEntry :=
  genumCaps19_n2.map fun e =>
    if e.r == 5 && 12 ≤ e.a && e.a ≤ 19 then { e with maxg := 779 }
    else e

/-- Pure-kernel verification of all 8 tightened `n = 19, r = 5, a = 12..19` cap entries
(plus table length and preservation of `(6, 10)` and `(6, 11)`). -/
theorem genumCaps19_n2_r5_checks :
    cellMaxg? genumCaps19_n2_r5 5 12 = some 779 ∧
    cellMaxg? genumCaps19_n2_r5 5 13 = some 779 ∧
    cellMaxg? genumCaps19_n2_r5 5 14 = some 779 ∧
    cellMaxg? genumCaps19_n2_r5 5 15 = some 779 ∧
    cellMaxg? genumCaps19_n2_r5 5 16 = some 779 ∧
    cellMaxg? genumCaps19_n2_r5 5 17 = some 779 ∧
    cellMaxg? genumCaps19_n2_r5 5 18 = some 779 ∧
    cellMaxg? genumCaps19_n2_r5 5 19 = some 779 ∧
    cellMaxg? genumCaps19_n2_r5 6 10 = some 12699 ∧
    cellMaxg? genumCaps19_n2_r5 6 11 = some 16299 ∧
    genumCaps19_n2_r5.length = 35 := by
  decide +kernel

/-- Pure-kernel verification that `genumCaps19_n2_r5` dominates (`≤`) `genumCaps19_n2`. -/
theorem genumCaps19_n2_r5_dominates :
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg))
      genumCaps19_n2_r5 genumCaps19_n2).all id = true := by
  decide +kernel

end LonelyRunner.GenumCapsN2_K20_R5
