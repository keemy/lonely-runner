import LonelyRunner.Sieve.GenumCapsN2_K19_R5_729
open LonelyRunner LonelyRunner.GenumCaps LonelyRunner.GenumCapsN2_K19_R5_729
namespace LonelyRunner.RoundSeven
def t19 : List CellCapEntry :=
  genumCaps18_n2_r5_729.map fun e =>
    if e.r == 5 && e.a == 8 then { e with maxg := 349 }
    else if e.r == 5 && 9 <= e.a && e.a <= 18 then { e with maxg := 368 } else e
theorem check19 :
    (List.range' 9 10).all (fun a => cellMaxg? t19 5 a == some 368) = true ∧
    cellMaxg? t19 5 8 = some 349 ∧ cellMaxg? t19 6 9 = some 11699 := by decide +kernel
#print axioms check19
end LonelyRunner.RoundSeven
