import LonelyRunner.Sieve.GenumCapsN2_K21_R5
import LonelyRunner.Sieve.GenumCapsN2_K20_R5_589

open LonelyRunner LonelyRunner.GenumCaps
namespace LonelyRunner.RoundSeven
def lower (lo hi : Nat) (l : List CellCapEntry) : List CellCapEntry :=
  l.map fun e =>
    if e.r == 5 && lo <= e.a && e.a <= hi then { e with maxg := 329 } else e

def t21 := lower 10 20 GenumCapsN2_K21_R5.genumCaps20_n2_r5
def t20 := lower 9 19 GenumCapsN2_K20_R5_589.genumCaps19_n2_r5_589

theorem sanity :
    (List.range' 10 11).all (fun a => cellMaxg? t21 5 a == some 329) = true ∧
    (List.range' 9 11).all (fun a => cellMaxg? t20 5 a == some 329) = true ∧
    cellMaxg? t21 5 9 = cellMaxg? GenumCapsN2_K21_R5.genumCaps20_n2_r5 5 9 ∧
    cellMaxg? t20 5 8 = cellMaxg? GenumCapsN2_K20_R5_589.genumCaps19_n2_r5_589 5 8 ∧
    cellMaxg? t21 6 9 = cellMaxg? GenumCapsN2_K21_R5.genumCaps20_n2_r5 6 9 := by decide +kernel
#print axioms sanity
end LonelyRunner.RoundSeven
