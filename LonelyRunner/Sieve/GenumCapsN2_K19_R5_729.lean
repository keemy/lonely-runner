module

public import LonelyRunner.Sieve.GenumCapsN2_K19_R5

@[expose] public section

/-!
# Wave N2 `k = 19` Rank-5 `(5, 10)` Cap Tightening (`GenumCapsN2_K19_R5_729`)

Additive pure-kernel module built strictly on top of `LonelyRunner.Sieve.GenumCapsN2_K19_R5`
(zero edits to any existing module, zero `sorry`, zero `native_decide`).

The `n = 18` (`k = 19`), `r = 5`, `a = 10` relation cell was exhaustively verified via
`lr-genum cell --n 18 --r 5 --a 10 --gmin 730 --threads 2 --thmk` across `100%` of its
canonical `surviving_profiles`:

- `(5, 10)`: `829 → 729` (`15` profiles, `397,221,930` leaves, `0` admitted bases, `0` orbits)

All definitions and checks are purely kernel-checked (`decide +kernel`),
with zero `sorry`, zero `native_decide`, and zero extra axioms.
-/

namespace LonelyRunner.GenumCapsN2_K19_R5_729

open LonelyRunner
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsN2_K19_R5

/-- Wave N2 + `r = 5` tightened relation-cell cap table for `n = 18` (`k = 19`)
with `(5, 10)` tightened from `829` to `729`. -/
def genumCaps18_n2_r5_729 : List CellCapEntry :=
  genumCaps18_n2_r5.map fun e =>
    if e.r == 5 && e.a == 10 then { e with maxg := 729 }
    else e

/-- Pure-kernel verification of `(5, 10) → 729` and neighboring `n = 18` cap entries. -/
theorem genumCaps18_n2_r5_729_checks :
    cellMaxg? genumCaps18_n2_r5 5 10 = some 829 ∧
    cellMaxg? genumCaps18_n2_r5_729 5 10 = some 729 ∧
    cellMaxg? genumCaps18_n2_r5_729 5 11 = some 649 ∧
    cellMaxg? genumCaps18_n2_r5_729 5 12 = some 649 ∧
    cellMaxg? genumCaps18_n2_r5_729 5 13 = some 649 ∧
    cellMaxg? genumCaps18_n2_r5_729 5 14 = some 699 ∧
    cellMaxg? genumCaps18_n2_r5_729 5 15 = some 699 ∧
    cellMaxg? genumCaps18_n2_r5_729 5 16 = some 699 ∧
    cellMaxg? genumCaps18_n2_r5_729 5 17 = some 752 ∧
    cellMaxg? genumCaps18_n2_r5_729 5 18 = some 792 ∧
    cellMaxg? genumCaps18_n2_r5_729 5 8 = some 418 ∧
    cellMaxg? genumCaps18_n2_r5_729 6 9 = some 11699 := by
  decide +kernel

/-- Pure-kernel verification that `genumCaps18_n2_r5_729` dominates (`≤`) `genumCaps18_n2_r5`. -/
theorem genumCaps18_n2_r5_729_dominates :
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg))
      genumCaps18_n2_r5_729 genumCaps18_n2_r5).all id = true := by
  decide +kernel

end LonelyRunner.GenumCapsN2_K19_R5_729
