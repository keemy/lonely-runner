import LonelyRunner.Sieve.PlannedCerts
open LonelyRunner.PlannedCerts LonelyRunner.LinearMetricW

namespace LonelyRunner.RoundThree

def ok (ps : List ℕ) (m u : ℕ) : Bool :=
  checkPrimeCert 232792560 ((m:ℚ) - (u:ℚ)/1000) ps m u 1 1000 (232792560 * ps.prod)

def k20plus (p : ℕ) := 23 :: k20_planned_primes.erase p
def k21plus (p : ℕ) := p :: k21_base_primes.erase 827

-- 624.75 requires an independent new factor.
example : ok (k20plus 683) 625 250 = true := by native_decide
example : ok (k20plus 709) 625 250 = true := by native_decide
example : ok (k20plus 739) 625 250 = false := by native_decide
example : ok (k20_planned_primes.erase 683) 625 250 = false := by native_decide
-- Distinct branches of the 667 disjunction at 718.75.
example : ok (k21plus 23) 719 250 = true := by native_decide
example : ok (k21plus 29) 719 250 = true := by native_decide
example : ok (k21plus 23) 719 0 = false := by native_decide
example : ok (k21plus 29) 719 0 = true := by native_decide
example : ok (k21plus 29) 720 0 = false := by native_decide
example : ok (k21plus 23) 720 0 = false := by native_decide
example : ok (23 :: k21plus 29) 720 0 = true := by native_decide
-- 718.79 is a genuine near miss for the smaller branch.
example : ok (k21plus 23) 719 210 = false := by native_decide
example : ok (k21plus 23) 719 220 = true := by native_decide

end LonelyRunner.RoundThree
