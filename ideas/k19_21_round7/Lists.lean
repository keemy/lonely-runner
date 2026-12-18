import LonelyRunner.Sieve.PlannedCerts
open LonelyRunner.PlannedCerts LonelyRunner.LinearMetricW
namespace LonelyRunner.RoundSeven
def ok (ps : List ℕ) (m u : ℕ) : Bool :=
  checkPrimeCert 232792560 ((m : ℚ) - (u : ℚ)/1000) ps m u 1 1000 (232792560 * ps.prod)
def swap (xs : List ℕ) (old new : ℕ) := (new :: xs.erase old).mergeSort (· ≤ ·)
example : (653 ∉ k19_planned_primes ∧ 751 ∉ k20_planned_primes ∧ 857 ∉ k21_715_primes) := by native_decide
example : (k19_planned_primes.getLast? = some 661 ∧ k20_planned_primes.getLast? = some 739 ∧
           k21_715_primes.getLast? = some 839) := by native_decide
example : ok (k19_planned_primes.erase 661) 530 550 = true := by native_decide
example : ok (k19_planned_primes.erase 661) 530 500 = false := by native_decide
example : ok (k19_planned_primes.erase 641) 530 500 = false := by native_decide
example : ok (k19_planned_primes.erase 619) 530 500 = true := by native_decide
example : ok (k20_planned_primes.erase 739) 615 0 = false := by native_decide
example : ok (k20_planned_primes.erase 739) 615 50 = true := by native_decide
example : ok (k20_planned_primes.erase 709) 615 0 = false := by native_decide
example : ok (k20_planned_primes.erase 691) 615 0 = true := by native_decide
example : ok (swap k20_planned_primes 739 23) 619 910 = true := by native_decide
example : ok (swap k20_planned_primes 739 23) 619 900 = false := by native_decide
example : ok (k21_715_primes.erase 839) 709 120 = true := by native_decide
example : ok (k21_715_primes.erase 839) 709 110 = false := by native_decide
example : ok (swap k21_715_primes 839 23) 712 0 = true := by native_decide
example : ok (swap k21_715_primes 839 29) 712 0 = true := by native_decide
example : ok (swap k21_715_primes 839 23) 713 980 = false := by native_decide
example : ok (swap k21_715_primes 839 29) 713 980 = true := by native_decide
end LonelyRunner.RoundSeven
