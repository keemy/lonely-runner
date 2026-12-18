module

public import LonelyRunner.Sieve.GenumCapsN2_K21_R5_199

@[expose] public section

/-!
# Wave 2 `k = 21` Low-Support Rank-6 Cap Tightening (`GenumCapsN2_K21_702`)

Additive pure-kernel module built strictly on top of `LonelyRunner.Sieve.GenumCapsN2_K21_R5_199`
(zero edits to any existing module, zero `sorry`, zero `native_decide`).

Tightens two `n = 20` (`k = 21`), `r = 6` relation cells via canonical `lr-genum cell --thmk`
across `100%` of their canonical `surviving_profiles`:
- `(6, 7)`: `3196 → 749` (`11/11` profiles, `163,578,335` leaves, `72,709` admitted bases,
  `10,411` distinct lattices, `180/180` orbits refuted by `mOut = 13` Theorem K, `15.29s`;
  `MAXG_FINAL = 749`).
- `(6, 9)`: `8999 → 8155` (`17/17` profiles, `15,460,230,090` leaves, `0` admitted bases,
  `0` distinct lattices, `0` orbits — pure enumeration closure, `3880.50s`;
  `MAXG_FINAL = 8155`).

All definitions and checks are purely kernel-checked (`decide +kernel`),
with zero `sorry`, zero `native_decide`, and zero extra axioms.
-/

namespace LonelyRunner.GenumCapsN2_K21_702

open LonelyRunner
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsN2
open LonelyRunner.GenumCapsN2_K21_R5
open LonelyRunner.GenumCapsN2_K21_R5_329
open LonelyRunner.GenumCapsN2_K21_R5_199

/-- Wave 2 `k = 21` (`n = 20`) relation-cell cap table (`(5, 9..20) = 199`, `(6, 7) = 749`, `(6, 9) = 8155`). -/
def genumCaps20_n2_k21_702 : List CellCapEntry :=
  genumCaps20_n2_r5_199.map fun e =>
    if e.r == 6 && e.a == 7 then { e with maxg := 749 }
    else if e.r == 6 && e.a == 9 then { e with maxg := 8155 }
    else e

/-- Pure-kernel verification of the tightened `(6, 7) = 749` and `(6, 9) = 8155` cap entries
(plus preservation of `(5, 8) = 139`, `(5, 9..20) = 199`, `(6, 10) = 12699`, and `(6, 11) = 14999`). -/
theorem genumCaps20_n2_k21_702_checks :
    cellMaxg? genumCaps20_n2_k21_702 5 8 = some 139 ∧
    cellMaxg? genumCaps20_n2_k21_702 5 9 = some 199 ∧
    cellMaxg? genumCaps20_n2_k21_702 5 20 = some 199 ∧
    cellMaxg? genumCaps20_n2_k21_702 6 7 = some 749 ∧
    cellMaxg? genumCaps20_n2_k21_702 6 9 = some 8155 ∧
    cellMaxg? genumCaps20_n2_k21_702 6 10 = some 12699 ∧
    cellMaxg? genumCaps20_n2_k21_702 6 11 = some 14999 := by
  decide +kernel

/-- Pure-kernel verification that `genumCaps20_n2_k21_702` dominates (`≤`) `genumCaps20_n2_r5_199`. -/
theorem genumCaps20_n2_k21_702_dominates :
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg))
      genumCaps20_n2_k21_702 genumCaps20_n2_r5_199).all id = true := by
  decide +kernel

end LonelyRunner.GenumCapsN2_K21_702
