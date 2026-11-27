module

public import LonelyRunner.SevenRunners
public meta import LonelyRunner.Sieve.CoverChecker

@[expose] public section

/-!
# The Lonely Runner Conjecture for `k = 8` runners (`n = 7` moving, gap `1/8`)

Uses `lonelyRunnerPosInt_six` and the 12 ellipsoid primes with `coverChainSearch`
on `stepsSeven` (`ell = 8`) plus `flag_ellipsoid_threshold_seven` (`H₀ = 157`).
-/

namespace LonelyRunner

open scoped BigOperators

theorem posInt_lt_seven : ∀ m < 7, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) := by
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp (Nat.le_of_lt_succ hm) with hlt | rfl
  · exact posInt_lt_six m hlt
  · exact lonelyRunnerPosInt_six

theorem coverChainSearch_seven_47 : coverChainSearch 7 47 stepsSeven = true := by
  native_decide

theorem coverChainSearch_seven_71 : coverChainSearch 7 71 stepsSeven = true := by
  native_decide

theorem coverChainSearch_seven_79 : coverChainSearch 7 79 stepsSeven = true := by
  native_decide

theorem coverChainSearch_seven_97 : coverChainSearch 7 97 stepsSeven = true := by
  native_decide

theorem coverChainSearch_seven_101 : coverChainSearch 7 101 stepsSeven = true := by
  native_decide

theorem coverChainSearch_seven_103 : coverChainSearch 7 103 stepsSeven = true := by
  native_decide

theorem coverChainSearch_seven_107 : coverChainSearch 7 107 stepsSeven = true := by
  native_decide

theorem coverChainSearch_seven_127 : coverChainSearch 7 127 stepsSeven = true := by
  native_decide

theorem coverChainSearch_seven_131 : coverChainSearch 7 131 stepsSeven = true := by
  native_decide

theorem coverChainSearch_seven_137 : coverChainSearch 7 137 stepsSeven = true := by
  native_decide

theorem coverChainSearch_seven_139 : coverChainSearch 7 139 stepsSeven = true := by
  native_decide

theorem coverChainSearch_seven_149 : coverChainSearch 7 149 stepsSeven = true := by
  native_decide

theorem coverChainSearch_seven_of_mem {p : ℕ} (hp : p ∈ primesSeven) :
    coverChainSearch 7 p stepsSeven = true := by
  simp [primesSeven] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact coverChainSearch_seven_47
  · exact coverChainSearch_seven_71
  · exact coverChainSearch_seven_79
  · exact coverChainSearch_seven_97
  · exact coverChainSearch_seven_101
  · exact coverChainSearch_seven_103
  · exact coverChainSearch_seven_107
  · exact coverChainSearch_seven_127
  · exact coverChainSearch_seven_131
  · exact coverChainSearch_seven_137
  · exact coverChainSearch_seven_139
  · exact coverChainSearch_seven_149

/-- **Seven moving runners, integer speeds, gap `1/8`.** -/
theorem lonelyRunnerPosInt_seven : LonelyRunnerPosInt 7 ((1 : ℝ) / ((7 : ℕ) + 1)) :=
  posInt_seven_of_chain posInt_lt_seven fun _ hp => coverChainSearch_seven_of_mem hp

/-- **Lonely Runner Conjecture for `k = 8` runners (arbitrary real speeds).** -/
theorem lonelyRunnerConjecture_eight : LonelyRunnerConjecture 8 := by
  apply lonelyRunnerConjecture_of_posInt 7
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact posInt_lt_seven m hlt
  · exact lonelyRunnerPosInt_seven

theorem lonelyRunnerConjecture_le_eight {k : ℕ} (hk : k ≤ 8) :
    LonelyRunnerConjecture k := by
  rcases Nat.le_iff_lt_or_eq.mp hk with hlt | rfl
  · exact lonelyRunnerConjecture_le_seven (Nat.le_of_lt_succ hlt)
  · exact lonelyRunnerConjecture_eight

end LonelyRunner
