module

public import LonelyRunner.Sieve.Assembly
public import LonelyRunner.SixRunners
public meta import LonelyRunner.Sieve.CoverChecker

@[expose] public section

/-!
# The Lonely Runner Conjecture for `k = 7` runners (`n = 6` moving, gap `1/7`)

Assembles Block A–E: `PosInt` for `m < 6`, the 8 ellipsoid primes with
`coverChainSearch` on `stepsSix` (`ell = 56`), and `flag_ellipsoid_threshold_six`
(`H₀ = 101`).
-/

namespace LonelyRunner

open scoped BigOperators

theorem posInt_lt_six : ∀ m < 6, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) := by
  intro m hm
  have hcast_inj : ∀ {n : ℕ} {v : Fin n → ℕ}, Function.Injective v →
      Function.Injective (fun i => (v i : ℝ)) :=
    fun hv _ _ h => hv (Nat.cast_injective h)
  have hcast_pos : ∀ {n : ℕ} {v : Fin n → ℕ}, (∀ i, 0 < v i) →
      ∀ i, 0 < (v i : ℝ) := fun hv i => Nat.cast_pos.mpr (hv i)
  match m with
  | 0 => exact fun v hv hp => lonelyRunnerPosReal_zero _ (hcast_inj hv) (hcast_pos hp)
  | 1 => exact fun v hv hp => lonelyRunnerPosReal_one _ (hcast_inj hv) (hcast_pos hp)
  | 2 => exact fun v hv hp => lonelyRunnerPosReal_two _ (hcast_inj hv) (hcast_pos hp)
  | 3 => exact fun v hv hp => lonelyRunnerPosReal_three _ (hcast_inj hv) (hcast_pos hp)
  | 4 => exact lonelyRunnerPosInt_four
  | 5 => exact lonelyRunnerPosInt_five

theorem coverChainSearch_six_41 : coverChainSearch 6 41 stepsSix = true := by
  native_decide

theorem coverChainSearch_six_47 : coverChainSearch 6 47 stepsSix = true := by
  native_decide

theorem coverChainSearch_six_53 : coverChainSearch 6 53 stepsSix = true := by
  native_decide

theorem coverChainSearch_six_59 : coverChainSearch 6 59 stepsSix = true := by
  native_decide

theorem coverChainSearch_six_61 : coverChainSearch 6 61 stepsSix = true := by
  native_decide

theorem coverChainSearch_six_67 : coverChainSearch 6 67 stepsSix = true := by
  native_decide

theorem coverChainSearch_six_71 : coverChainSearch 6 71 stepsSix = true := by
  native_decide

theorem coverChainSearch_six_73 : coverChainSearch 6 73 stepsSix = true := by
  native_decide

theorem coverChainSearch_six_of_mem {p : ℕ} (hp : p ∈ primesSix) :
    coverChainSearch 6 p stepsSix = true := by
  simp [primesSix] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact coverChainSearch_six_41
  · exact coverChainSearch_six_47
  · exact coverChainSearch_six_53
  · exact coverChainSearch_six_59
  · exact coverChainSearch_six_61
  · exact coverChainSearch_six_67
  · exact coverChainSearch_six_71
  · exact coverChainSearch_six_73

/-- **Six moving runners, integer speeds, gap `1/7`.** -/
theorem lonelyRunnerPosInt_six : LonelyRunnerPosInt 6 ((1 : ℝ) / ((6 : ℕ) + 1)) :=
  posInt_six_of_chain posInt_lt_six fun _ hp => coverChainSearch_six_of_mem hp

/-- **Lonely Runner Conjecture for `k = 7` runners (arbitrary real speeds).** -/
theorem lonelyRunnerConjecture_seven : LonelyRunnerConjecture 7 := by
  apply lonelyRunnerConjecture_of_posInt 6
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact posInt_lt_six m hlt
  · exact lonelyRunnerPosInt_six

theorem lonelyRunnerConjecture_le_seven {k : ℕ} (hk : k ≤ 7) :
    LonelyRunnerConjecture k := by
  rcases Nat.le_iff_lt_or_eq.mp hk with hlt | rfl
  · exact lonelyRunnerConjecture_le_six (Nat.le_of_lt_succ hlt)
  · exact lonelyRunnerConjecture_seven

end LonelyRunner
