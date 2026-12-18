module

public import LonelyRunner.Sieve.GenumCapsN2_K20_R5_199

@[expose] public section

/-!
# Wave N2 `k = 20` `611.50` Rank-6 Cap Tightening (`GenumCapsN2_K20_611`)

Additive pure-kernel module built strictly on top of `LonelyRunner.Sieve.GenumCapsN2_K20_R5_199`
(zero edits to any existing module, zero `sorry`, zero `native_decide`).

The sole terminal N2 binding cell `(n = 19, r = 6, a = 9)` for `k = 20` (`B_target = 611.50`,
retiring `p = 719` via `529 = 23^2`) was exhaustively verified via
`lr-genum cell --n 19 --r 6 --a 9 --gmin 7561 --threads 6 --thmk` across `100%` of its
canonical `surviving_profiles`:

- `(6, 9)`: `10299 → 7560` (`22/22` canonical profiles, `27,092,147,166` leaves,
  `0` admitted bases, `0` distinct lattices, `0` orbits — pure enumeration closure,
  `4202.85s`, `MAXG_FINAL = 7560`,
  `sha256 = d50f107720cadc220e4c1862c5f996e699e856f959b6b9d5866f06303c6d11eb`).

All definitions and checks are purely kernel-checked (`decide +kernel`),
with zero `sorry`, zero `native_decide`, and strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace LonelyRunner.GenumCapsN2_K20_611

open LonelyRunner
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsN2_K20_R5_199

/-- Wave N2 `k = 20` `611.50` relation-cell cap table for `n = 19` (`35` cells). -/
def genumCaps19_n2_k20_611 : List CellCapEntry :=
  genumCaps19_n2_r5_199.map fun e =>
    if e.r == 6 && e.a == 9 then { e with maxg := 7560 }
    else e

/-- Pure-kernel verification of `(6, 9) = 7560` plus preservation of the `r = 5` `199` plateau
and `(6, 10)`, `(6, 11)`, and table length `35`. -/
theorem genumCaps19_n2_k20_611_checks :
    cellMaxg? genumCaps19_n2_k20_611 6 9 = some 7560 ∧
    cellMaxg? genumCaps19_n2_k20_611 6 10 = some 12699 ∧
    cellMaxg? genumCaps19_n2_k20_611 6 11 = some 16299 ∧
    cellMaxg? genumCaps19_n2_k20_611 5 8 = some 199 ∧
    cellMaxg? genumCaps19_n2_k20_611 5 19 = some 199 ∧
    genumCaps19_n2_k20_611.length = 35 := by
  decide +kernel

/-- Pure-kernel verification that `genumCaps19_n2_k20_611` dominates (`≤`) `genumCaps19_n2_r5_199`. -/
theorem genumCaps19_n2_k20_611_dominates :
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg))
      genumCaps19_n2_k20_611 genumCaps19_n2_r5_199).all id = true := by
  decide +kernel

end LonelyRunner.GenumCapsN2_K20_611
