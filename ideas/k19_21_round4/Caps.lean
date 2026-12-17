import LonelyRunner.Sieve.GenumCapsN2_K20_R5
namespace LonelyRunner.RoundFour
open LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2

/-- Candidate table. The separate HasRelationCellCaps premise remains necessary. -/
def candidate21 : List CellCapEntry :=
  genumCaps20_n2.map fun e =>
    if e.r == 5 && e.a == 10 then {e with maxg := 494}
    else if e.r == 5 && 11 ≤ e.a && e.a ≤ 20 then {e with maxg := 539} else e

theorem check21 :
    ((List.range 10).all fun t =>
      cellMaxg? genumCaps20_n2 5 (11 + t) == some 699 &&
      cellMaxg? candidate21 5 (11 + t) == some 539) = true ∧
    cellMaxg? genumCaps20_n2 5 10 = some 549 ∧
    cellMaxg? candidate21 5 10 = some 494 ∧
    cellMaxg? candidate21 6 9 = some 8999 := by decide +kernel

#print axioms check21

open LonelyRunner.GenumCapsN2_K20_R5

def candidate20 : List CellCapEntry :=
  genumCaps19_n2_r5.map fun e =>
    if e.r == 5 && 11 ≤ e.a && e.a ≤ 19 then {e with maxg := 589} else e

theorem check20 :
    ((List.range 9).all fun t =>
      cellMaxg? genumCaps19_n2_r5 5 (11 + t) == some (if t == 0 then 739 else 779) &&
      cellMaxg? candidate20 5 (11 + t) == some 589) = true ∧
    cellMaxg? candidate20 5 10 = some 574 ∧
    cellMaxg? candidate20 6 9 = some 10299 := by decide +kernel

#print axioms check20
end LonelyRunner.RoundFour
