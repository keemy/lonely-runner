module

public import LonelyRunner.Sieve.GenumCapsN2_K21_R5_329

@[expose] public section

/-!
# Wave N2 `k = 21` Rank-5 Plateau Cap Tightening to `199` (`GenumCapsN2_K21_R5_199`)

Additive pure-kernel module built strictly on top of `LonelyRunner.Sieve.GenumCapsN2_K21_R5_329`
(zero edits to any existing module, zero `sorry`, zero `native_decide`).

All twelve `n = 20` (`k = 21`), `r = 5`, `a = 9..20` relation cells (plus `(5, 8)`, which already
has `maxg = 139 < 199` in `GenumCaps.lean`) were exhaustively verified via
`lr-genum cell --n 20 --r 5 --a <a> --gmin 200 --threads 4 --thmk` across `100%` of their
canonical `surviving_profiles` (`313` profiles across `a = 8..20`, `1,281,628,354` leaves,
`0` admitted bases, `0` distinct lattices, `0` orbits in every cell, `225.7s` total; `MAXG_FINAL = 199`).

All definitions and checks are purely kernel-checked (`decide +kernel`),
with zero `sorry`, zero `native_decide`, and zero extra axioms.
-/

namespace LonelyRunner.GenumCapsN2_K21_R5_199

open LonelyRunner
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsN2
open LonelyRunner.GenumCapsN2_K21_R5
open LonelyRunner.GenumCapsN2_K21_R5_329

/-- Wave N2 + `r = 5` `199`-plateau relation-cell cap table for `n = 20` (`k = 21`). -/
def genumCaps20_n2_r5_199 : List CellCapEntry :=
  genumCaps20_n2_r5_329.map fun e =>
    if e.r == 5 && 9 ≤ e.a && e.a ≤ 20 then { e with maxg := 199 }
    else e

/-- Pure-kernel verification of all 12 tightened `n = 20, r = 5, a = 9..20` cap entries
(plus preservation of `(5, 8) = 139`, `(6, 9)`, `(6, 10)`, and `(6, 11)`). -/
theorem genumCaps20_n2_r5_199_checks :
    cellMaxg? genumCaps20_n2_r5_199 5 8 = cellMaxg? genumCaps20_n2_r5_329 5 8 ∧
    cellMaxg? genumCaps20_n2_r5_199 5 9 = some 199 ∧
    cellMaxg? genumCaps20_n2_r5_199 5 10 = some 199 ∧
    cellMaxg? genumCaps20_n2_r5_199 5 11 = some 199 ∧
    cellMaxg? genumCaps20_n2_r5_199 5 12 = some 199 ∧
    cellMaxg? genumCaps20_n2_r5_199 5 13 = some 199 ∧
    cellMaxg? genumCaps20_n2_r5_199 5 14 = some 199 ∧
    cellMaxg? genumCaps20_n2_r5_199 5 15 = some 199 ∧
    cellMaxg? genumCaps20_n2_r5_199 5 16 = some 199 ∧
    cellMaxg? genumCaps20_n2_r5_199 5 17 = some 199 ∧
    cellMaxg? genumCaps20_n2_r5_199 5 18 = some 199 ∧
    cellMaxg? genumCaps20_n2_r5_199 5 19 = some 199 ∧
    cellMaxg? genumCaps20_n2_r5_199 5 20 = some 199 ∧
    cellMaxg? genumCaps20_n2_r5_199 6 9 = some 8999 ∧
    cellMaxg? genumCaps20_n2_r5_199 6 10 = some 12699 ∧
    cellMaxg? genumCaps20_n2_r5_199 6 11 = some 14999 := by
  decide +kernel

/-- Pure-kernel verification that `genumCaps20_n2_r5_199` dominates (`≤`) `genumCaps20_n2_r5_329`. -/
theorem genumCaps20_n2_r5_199_dominates :
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg))
      genumCaps20_n2_r5_199 genumCaps20_n2_r5_329).all id = true := by
  decide +kernel

end LonelyRunner.GenumCapsN2_K21_R5_199
