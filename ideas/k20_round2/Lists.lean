import LonelyRunner.Sieve.LinearMetricW
open LonelyRunner.LinearMetricW

namespace RoundTwoLists

def between (a b : ℕ) := ((List.range (b+1)).drop a).filter isPrimeFast

def k20 (ps : List ℕ) : Bool :=
  checkPrimeCert 232792560 (3131/5) ps 627 800 1 1000 (232792560 * ps.prod)

def fixed20 : List ℕ := [29, 37, 59, 73, 79]
def short20 (extra : List ℕ) (last : ℕ) : List ℕ :=
  extra ++ [37,59,73,79] ++
    ((between 127 last).filter (fun p => p != 701 && p != 727)) ++ [739,757]

example : k20 (fixed20 ++ between 127 727) = false := by native_decide
example : k20 (short20 [29] 733) = true := by native_decide
example : k20 (short20 [29] 727) = false := by native_decide
example : k20 (short20 [29,31] 727) = true := by native_decide
example : k20 (short20 [23,29] 727) = true := by native_decide
example : k20 (short20 [23,29,31] 719 |>.erase 739) = false := by native_decide

def k18 (ps : List ℕ) : Bool :=
  checkPrimeCert 12252240 (933/2) ps 467 500 1 1000 (12252240 * ps.prod)

def fixed18 := [29,31,53,67,71,179,197,211,227,233,251] ++ between 257 607
def end18 : List ℕ := [641,643,647,661,677,683]
example : k18 (23 :: fixed18 ++ end18) = false := by native_decide
example : k18 (23 :: fixed18 ++ [641,643,647,653,659,661,677,683]) = true := by native_decide
example : k18 (fixed18 ++ [613,617,619] ++ end18) = true := by native_decide
end RoundTwoLists
