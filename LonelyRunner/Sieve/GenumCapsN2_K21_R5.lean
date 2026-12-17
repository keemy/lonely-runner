module

public import LonelyRunner.Sieve.GenumCapsN2

@[expose] public section

/-!
# Wave N2 `k = 21` Rank-5 Plateau Cap Tightening (`GenumCapsN2_K21_R5`)

Additive pure-kernel module built strictly on top of `LonelyRunner.Sieve.GenumCapsN2`
(zero edits to any existing module, zero `sorry`, zero `native_decide`).

All eleven `n = 20` (`k = 21`), `r = 5`, `a = 10..20` relation cells were exhaustively verified
via `lr-genum cell --n 20 --r 5 --a <a> --gmin <gmin> --threads 3 --thmk` across `100%` of their
canonical `surviving_profiles` (`272` profiles, `1,034,382,921` leaves, `0` admitted bases,
`0` distinct lattices, `0` orbits in every cell, `233.56s` total):

- `(5, 10)`: `549 → 494` (`14` profiles, `315,360,052` leaves, `0` orbits, `gmin = 495`)
- `(5, 11)`: `699 → 539` (`18` profiles, `305,806,698` leaves, `0` orbits, `gmin = 540`)
- `(5, 12)`: `699 → 539` (`18` profiles, `94,303,424` leaves, `0` orbits, `gmin = 540`)
- `(5, 13)`: `699 → 539` (`22` profiles, `52,674,910` leaves, `0` orbits, `gmin = 540`)
- `(5, 14)`: `699 → 539` (`22` profiles, `40,956,894` leaves, `0` orbits, `gmin = 540`)
- `(5, 15)`: `699 → 539` (`26` profiles, `38,181,954` leaves, `0` orbits, `gmin = 540`)
- `(5, 16)`: `699 → 539` (`26` profiles, `37,785,542` leaves, `0` orbits, `gmin = 540`)
- `(5, 17)`: `699 → 539` (`30` profiles, `37,459,619` leaves, `0` orbits, `gmin = 540`)
- `(5, 18)`: `699 → 539` (`30` profiles, `37,397,809` leaves, `0` orbits, `gmin = 540`)
- `(5, 19)`: `699 → 539` (`34` profiles, `37,179,891` leaves, `0` orbits, `gmin = 540`)
- `(5, 20)`: `699 → 539` (`32` profiles, `37,276,128` leaves, `0` orbits, `gmin = 540`)

All definitions and checks are purely kernel-checked (`decide +kernel`),
with zero `sorry`, zero `native_decide`, and zero extra axioms.
-/

namespace LonelyRunner.GenumCapsN2_K21_R5

open LonelyRunner
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsN2

/-- Wave N2 + `r = 5` plateau relation-cell cap table for `n = 20` (`k = 21`). -/
def genumCaps20_n2_r5 : List CellCapEntry :=
  genumCaps20_n2.map fun e =>
    if e.r == 5 && e.a == 10 then { e with maxg := 494 }
    else if e.r == 5 && 11 ≤ e.a && e.a ≤ 20 then { e with maxg := 539 }
    else e

/-- Pure-kernel verification of all 11 tightened `n = 20, r = 5, a = 10..20` cap entries
(plus preservation of `(6, 9)`, `(6, 10)`, and `(6, 11)`). -/
theorem genumCaps20_n2_r5_checks :
    cellMaxg? genumCaps20_n2_r5 5 10 = some 494 ∧
    cellMaxg? genumCaps20_n2_r5 5 11 = some 539 ∧
    cellMaxg? genumCaps20_n2_r5 5 12 = some 539 ∧
    cellMaxg? genumCaps20_n2_r5 5 13 = some 539 ∧
    cellMaxg? genumCaps20_n2_r5 5 14 = some 539 ∧
    cellMaxg? genumCaps20_n2_r5 5 15 = some 539 ∧
    cellMaxg? genumCaps20_n2_r5 5 16 = some 539 ∧
    cellMaxg? genumCaps20_n2_r5 5 17 = some 539 ∧
    cellMaxg? genumCaps20_n2_r5 5 18 = some 539 ∧
    cellMaxg? genumCaps20_n2_r5 5 19 = some 539 ∧
    cellMaxg? genumCaps20_n2_r5 5 20 = some 539 ∧
    cellMaxg? genumCaps20_n2_r5 6 9 = some 8999 ∧
    cellMaxg? genumCaps20_n2_r5 6 10 = some 12699 ∧
    cellMaxg? genumCaps20_n2_r5 6 11 = some 14999 := by
  decide +kernel

/-- Pure-kernel verification that `genumCaps20_n2_r5` dominates (`≤`) `genumCaps20_n2`. -/
theorem genumCaps20_n2_r5_dominates :
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg))
      genumCaps20_n2_r5 genumCaps20_n2).all id = true := by
  decide +kernel

end LonelyRunner.GenumCapsN2_K21_R5
