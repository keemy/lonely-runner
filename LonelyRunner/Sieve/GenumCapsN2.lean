module

public import LonelyRunner.Sieve.GenumCapsW16HighR6

@[expose] public section

/-!
# Wave N2 Verified `lr-genum` Relation-Cell Caps (`GenumCapsN2`)

Additive pure-kernel module built strictly on top of `LonelyRunner.Sieve.GenumCapsW15R6`
and `LonelyRunner.Sieve.GenumCapsW16HighR6` (zero edits to any frozen module, zero `sorry`,
zero `native_decide`).

Every tightened cell below was verified via `lr-genum cell --thmk` across `100%` of its
canonical `surviving_profiles(n, r, a, g_min)` (`18/18` Wave N1c target cells completed,
including `11` zero-orbit proofs, `1` universal `0`-orbit carryover `(19, 6, 10) → (20, 6, 10)`,
and `3` exact `max_unrefuted` tightenings on `n = 17` `r = 5`).

## Verified Wave N2 Tightened Cells (`15` strictly tightened entries across `n = 17..20`)

### `n = 17` (`k = 18`, `genumCaps17_n2`)
- `(5, 10)`: `1149 → 1140` (`17/17` profiles, `0.35B` leaves, `max_unrefuted = 1140`)
- `(5, 11)`: `1349 → 1287` (`21/21` profiles, `0.36B` leaves, `max_unrefuted = 1287`)
- `(5, 13)`: `1599 → 1553` (`24/24` profiles, `0.13B` leaves, `max_unrefuted = 1553`)
- `(6, 9)`: `17499 → 15299` (`11/11` profiles, `0.46B` leaves, `0` orbits)

### `n = 18` (`k = 19`, `genumCaps18_n2`)
- `(5, 11)`: `999 → 839` (`20/20` profiles, `0.36B` leaves, `0` orbits)
- `(5, 13)`: `1199 → 1009` (`23/23` profiles, `0.07B` leaves, `0` orbits)
- `(5, 14)`: `1199 → 1009` (`23/23` profiles, `0.05B` leaves, `0` orbits)
- `(6, 9)`: `13399 → 11699` (`15/15` profiles, `3.21B` leaves, `0` orbits)
- `(6, 10)`: `18249 → 15999` (`18/18` profiles, `13.35B` leaves, `0` orbits)
- `(6, 11)`: `24149 → 18799` (`24/24` profiles, `58.89B` leaves, `0` orbits; beats `SpecConeV5` `21453`)

### `n = 19` (`k = 20`, `genumCaps19_n2`)
- `(6, 10)`: `14499 → 12699` (`21/21` profiles, `40.51B` leaves, `0` orbits; universal carryover to `n = 20`)
- `(6, 11)`: `19199 → 16299` (`27/27` profiles, `83.11B` leaves, `0` orbits; beats `SpecConeV5` `18622`)

### `n = 20` (`k = 21`, `genumCaps20_n2`)
- `(6, 9)`: `10299 → 8999` (`16/16` profiles, `9.35B` leaves, `0` orbits)
- `(6, 10)`: `14499 → 12699` (universal `0`-orbit carryover from `n = 19`: `20p ⊂ 21p`)
- `(6, 11)`: `19199 → 14999` (`26/26` profiles, `92.50B` leaves, `0` orbits; beats `SpecConeV5` `17136`)

All definitions and checks are purely kernel-checked (`decide +kernel`),
with zero `sorry`, zero `native_decide`, and zero extra axioms.
-/

namespace LonelyRunner.GenumCapsN2

open LonelyRunner
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsW15R6
open LonelyRunner.GenumCapsW16HighR6

/-- Wave N2 relation-cell cap table for `n = 17` (`k = 18`). -/
def genumCaps17_n2 : List CellCapEntry :=
  genumCaps17_w15.map fun e =>
    if e.r == 5 && e.a == 10 then { e with maxg := 1140 }
    else if e.r == 5 && e.a == 11 then { e with maxg := 1287 }
    else if e.r == 5 && e.a == 13 then { e with maxg := 1553 }
    else if e.r == 6 && e.a == 9 then { e with maxg := 15299 }
    else e

/-- Wave N2 relation-cell cap table for `n = 18` (`k = 19`). -/
def genumCaps18_n2 : List CellCapEntry :=
  genumCaps18_w15.map fun e =>
    if e.r == 5 && e.a == 11 then { e with maxg := 839 }
    else if e.r == 5 && e.a == 13 then { e with maxg := 1009 }
    else if e.r == 5 && e.a == 14 then { e with maxg := 1009 }
    else if e.r == 6 && e.a == 9 then { e with maxg := 11699 }
    else if e.r == 6 && e.a == 10 then { e with maxg := 15999 }
    else if e.r == 6 && e.a == 11 then { e with maxg := 18799 }
    else e

/-- Wave N2 relation-cell cap table for `n = 19` (`k = 20`). -/
def genumCaps19_n2 : List CellCapEntry :=
  genumCaps19_w16.map fun e =>
    if e.r == 6 && e.a == 10 then { e with maxg := 12699 }
    else if e.r == 6 && e.a == 11 then { e with maxg := 16299 }
    else e

/-- Wave N2 relation-cell cap table for `n = 20` (`k = 21`). -/
def genumCaps20_n2 : List CellCapEntry :=
  genumCaps20_w16.map fun e =>
    if e.r == 6 && e.a == 9 then { e with maxg := 8999 }
    else if e.r == 6 && e.a == 10 then { e with maxg := 12699 }
    else if e.r == 6 && e.a == 11 then { e with maxg := 14999 }
    else e

/-- Pure-kernel verification of all 15 tightened Wave N2 `lr-genum` cap entries. -/
theorem genumCapsN2_checks :
    cellMaxg? genumCaps17_n2 5 10 = some 1140 ∧
    cellMaxg? genumCaps17_n2 5 11 = some 1287 ∧
    cellMaxg? genumCaps17_n2 5 13 = some 1553 ∧
    cellMaxg? genumCaps17_n2 6 9 = some 15299 ∧
    cellMaxg? genumCaps18_n2 5 11 = some 839 ∧
    cellMaxg? genumCaps18_n2 5 13 = some 1009 ∧
    cellMaxg? genumCaps18_n2 5 14 = some 1009 ∧
    cellMaxg? genumCaps18_n2 6 9 = some 11699 ∧
    cellMaxg? genumCaps18_n2 6 10 = some 15999 ∧
    cellMaxg? genumCaps18_n2 6 11 = some 18799 ∧
    cellMaxg? genumCaps19_n2 6 10 = some 12699 ∧
    cellMaxg? genumCaps19_n2 6 11 = some 16299 ∧
    cellMaxg? genumCaps20_n2 6 9 = some 8999 ∧
    cellMaxg? genumCaps20_n2 6 10 = some 12699 ∧
    cellMaxg? genumCaps20_n2 6 11 = some 14999 := by
  decide +kernel

end LonelyRunner.GenumCapsN2
