import LonelyRunner.Sieve.GenumCapsN2_K19_R5_729
open LonelyRunner LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2_K19_R5_729
namespace LonelyRunner.RoundSeven
def t19 : List CellCapEntry :=
  genumCaps18_n2_r5_729.map fun e =>
    if e.r == 5 && (9 <= e.a && e.a <= 18) then { e with maxg := 549 } else e
theorem check19 :
    cellMaxg? t19 5 18 = some 549 ∧ cellMaxg? t19 5 17 = some 549 ∧
    cellMaxg? t19 5 16 = some 549 ∧ cellMaxg? t19 5 10 = some 549 ∧
    cellMaxg? t19 5 9 = some 549 ∧ cellMaxg? t19 5 8 = some 418 := by decide +kernel
#print axioms check19
end LonelyRunner.RoundSeven
