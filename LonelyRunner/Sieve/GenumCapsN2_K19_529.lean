module

public import LonelyRunner.Sieve.GenumCapsN2_K19_532

@[expose] public section

/-!
# Wave N2 `k = 19` (`529.45`) Relation-Cell Cap Tightening (`GenumCapsN2_K19_529`)

Additive pure-kernel module built strictly on top of `LonelyRunner.Sieve.GenumCapsN2_K19_532`
(zero edits to any existing module, zero `sorry`, zero `native_decide`).

Tightens twelve `n = 18` (`k = 19`) relation cells exhaustively across `100%` of their
canonical `surviving_profiles` via `lr-genum cell --thmk`:

### Rank-5 Plateau (`r = 5`, `a = 8..18` → `329`)
- `(5, 8)`: `418 → 329` (`11` profiles, `39,840,016` leaves, `276` admitted bases,
  `188` distinct lattices, `8/8` orbits `g ∈ {331, 334, 355, 385, 418, 591, 642, 645}`
  refuted by `mOut = 10` Theorem K and independently replayed in stock Lean
  `checkTernaryRieszSOSCert 18 5 8`; Round 8 §1).
- `(5, 9..18)`: `549 → 329` (`289` profiles total, `2,017,702,513` leaves, `100/100`
  surviving orbits refuted via orbit-indexed `LonelyRunner.Sieve.RelationCapsFifthRow`
  and verified in Lean via `Charges.lean`, worst adjusted objective `-10143139/130080000 < 0`
  at `(5, 10), g = 408`; Round 8 §5):
  - `(5, 9)`: `19` profiles, `253,329,060` leaves, `4/4` orbits refuted
  - `(5, 10)`: `19` profiles, `535,634,056` leaves, `6/6` orbits refuted
  - `(5, 11)`: `24` profiles, `512,927,763` leaves, `6/6` orbits refuted
  - `(5, 12)`: `24` profiles, `313,494,844` leaves, `9/9` orbits refuted
  - `(5, 13)`: `29` profiles, `117,937,316` leaves, `12/12` orbits refuted
  - `(5, 14)`: `29` profiles, `72,247,465` leaves, `13/13` orbits refuted
  - `(5, 15)`: `34` profiles, `57,846,853` leaves, `12/12` orbits refuted
  - `(5, 16)`: `34` profiles, `52,956,584` leaves, `13/13` orbits refuted
  - `(5, 17)`: `39` profiles, `50,859,473` leaves, `12/12` orbits refuted
  - `(5, 18)`: `38` profiles, `50,469,099` leaves, `13/13` orbits refuted

### Rank-6 Bottleneck (`r = 6`, `a = 9` → `8366`, `0` orbits)
- `(6, 9)`: `10499 → 8366` (`lr-genum cell --n 18 --r 6 --a 9 --gmin 8367 --threads 4 --thmk`:
  `21/21` profiles, `22,403,890,968` leaves, `0` admitted bases, `0` distinct lattices,
  `0` orbits — pure enumeration closure, `4824.92s`,
  `sha256 = e548cbbb3665240000895edd38a5af6865d1951959dedb4fbc2d481933e10f91`).

All definitions and checks in this module are purely kernel-checked (`decide +kernel`),
using strictly `[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero `native_decide`.
-/

namespace LonelyRunner.GenumCapsN2_K19_529

open LonelyRunner
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsN2
open LonelyRunner.GenumCapsN2_K19_R5
open LonelyRunner.GenumCapsN2_K19_R5_729
open LonelyRunner.GenumCapsN2_K19_532

/-- Wave N2 `529.45` relation-cell cap table for `n = 18` (`k = 19`):
tightens `(5, 8..18) → 329` and `(6, 9) → 8366`. -/
def genumCaps18_n2_529 : List CellCapEntry :=
  genumCaps18_n2_532.map fun e =>
    if e.r == 5 && 8 ≤ e.a && e.a ≤ 18 then { e with maxg := 329 }
    else if e.r == 6 && e.a == 9 then { e with maxg := 8366 }
    else e

/-- Pure-kernel verification of all 12 tightened `n = 18` cap entries
(plus preservation of `(6, 10) = 15999` and `(6, 11) = 18799`). -/
theorem genumCaps18_n2_529_checks :
    cellMaxg? genumCaps18_n2_529 5 8 = some 329 ∧
    cellMaxg? genumCaps18_n2_529 5 9 = some 329 ∧
    cellMaxg? genumCaps18_n2_529 5 10 = some 329 ∧
    cellMaxg? genumCaps18_n2_529 5 11 = some 329 ∧
    cellMaxg? genumCaps18_n2_529 5 12 = some 329 ∧
    cellMaxg? genumCaps18_n2_529 5 13 = some 329 ∧
    cellMaxg? genumCaps18_n2_529 5 14 = some 329 ∧
    cellMaxg? genumCaps18_n2_529 5 15 = some 329 ∧
    cellMaxg? genumCaps18_n2_529 5 16 = some 329 ∧
    cellMaxg? genumCaps18_n2_529 5 17 = some 329 ∧
    cellMaxg? genumCaps18_n2_529 5 18 = some 329 ∧
    cellMaxg? genumCaps18_n2_529 6 9 = some 8366 ∧
    cellMaxg? genumCaps18_n2_529 6 10 = some 15999 ∧
    cellMaxg? genumCaps18_n2_529 6 11 = some 18799 := by
  decide +kernel

/-- Pure-kernel verification that `genumCaps18_n2_529` dominates (`≤`) `genumCaps18_n2_532`. -/
theorem genumCaps18_n2_529_dominates :
    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg))
      genumCaps18_n2_529 genumCaps18_n2_532).all id = true := by
  decide +kernel

end LonelyRunner.GenumCapsN2_K19_529
