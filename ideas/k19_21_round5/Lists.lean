import LonelyRunner.Sieve.PlannedCerts
open LonelyRunner.PlannedCerts LonelyRunner.LinearMetricW
namespace LonelyRunner.RoundFive

def passes (ps : List ℕ) (m u : ℕ) : Bool :=
  checkPrimeCert 232792560 ((m:ℚ) - (u:ℚ)/1000) ps m u 1 1000 (232792560 * ps.prod)

def keep19 := (((233 :: k19_planned_primes).erase 613).erase 659).mergeSort (· ≤ ·)
def keep20 := k20_planned_primes.erase 709
def keep21 := k21_base_primes.erase 827
def swap (xs : List ℕ) (drop add : ℕ) := (add :: xs.erase drop).mergeSort (· ≤ ·)

example : passes (swap keep19 607 229) 535 0 = true := by native_decide
example : passes (swap keep19 607 229) 536 980 = false := by native_decide
example : passes (swap keep19 599 229) 535 0 = true := by native_decide
example : passes (swap keep19 617 229) 535 0 = false := by native_decide
example : passes (swap keep19 683 229) 535 120 = true := by native_decide
example : passes (swap keep19 683 229) 535 100 = false := by native_decide
example : passes (swap keep19 683 139) 535 620 = true := by native_decide
example : passes (swap keep19 683 139) 535 600 = false := by native_decide
example : passes ((229 :: 139 :: keep19.erase 683).mergeSort (· ≤ ·)) 536 100 = true := by native_decide
example : passes (swap keep19 683 23) 533 420 = true := by native_decide
example : passes (keep19.erase 683) 530 550 = true := by native_decide
example : passes (keep19.erase 683) 530 500 = false := by native_decide
example : passes (keep20.erase 757) 615 0 = false := by native_decide
example : passes (keep20.erase 739) 615 0 = true := by native_decide
example : passes (swap keep20 757 23) 619 880 = true := by native_decide
example : passes (swap keep20 757 23) 619 860 = false := by native_decide
example : passes (keep21.erase 859) 709 120 = true := by native_decide
example : passes (keep21.erase 859) 709 100 = false := by native_decide
example : passes (swap keep21 859 23) 712 0 = true := by native_decide
example : passes (swap keep21 859 29) 712 0 = true := by native_decide
example : passes (swap keep21 859 23) 713 960 = false := by native_decide
example : passes (swap keep21 859 29) 713 960 = true := by native_decide
end LonelyRunner.RoundFive
