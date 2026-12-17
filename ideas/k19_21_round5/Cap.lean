import LonelyRunner.Sieve.GenumCapsN2_K19_R5
open LonelyRunner LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2_K19_R5
namespace LonelyRunner.RoundFive
def table19 : List CellCapEntry :=
  genumCaps18_n2_r5.map fun e =>
    if e.r == 5 && e.a == 10 then { e with maxg := 729 } else e

theorem sanity :
    cellMaxg? genumCaps18_n2_r5 5 10 = some 829 ∧
    cellMaxg? table19 5 10 = some 729 ∧
    cellMaxg? table19 5 11 = some 649 ∧
    cellMaxg? table19 5 8 = some 418 ∧
    cellMaxg? table19 6 9 = some 11699 := by decide +kernel
#print axioms sanity
end LonelyRunner.RoundFive
