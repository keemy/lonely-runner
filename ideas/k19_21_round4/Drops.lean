import LonelyRunner.Sieve.PlannedCerts
open LonelyRunner.PlannedCerts LonelyRunner.LinearMetricW
namespace LonelyRunner.RoundFour

def passes (ps : List ℕ) (m u : ℕ) : Bool :=
  checkPrimeCert 232792560 ((m:ℚ) - (u:ℚ)/1000) ps m u 1 1000 (232792560 * ps.prod)

def keep19 := (((233 :: k19_planned_primes).erase 613).erase 659).mergeSort (· ≤ ·)
def keep20 := k20_planned_primes.erase 709
def keep21 := k21_base_primes.erase 827

example : passes keep19 536 100 = true := by native_decide
example : passes keep19 536 0 = false := by native_decide
example : passes keep20 622 500 = true := by native_decide
example : passes keep20 622 350 = false := by native_decide
example : passes keep21 716 500 = true := by native_decide
example : passes keep21 716 300 = false := by native_decide
example : passes (k21_base_primes.erase 859) 716 500 = true := by native_decide
end LonelyRunner.RoundFour
