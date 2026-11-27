module

public import LonelyRunner.EightRunners
public import LonelyRunner.Sieve.ExtAssembly
public import LonelyRunner.Sieve.FastCertChecker
public import LonelyRunner.NineRunners.P053
public import LonelyRunner.NineRunners.P071
public import LonelyRunner.NineRunners.P089
public import LonelyRunner.NineRunners.P097
public import LonelyRunner.NineRunners.P101
public import LonelyRunner.NineRunners.P107
public import LonelyRunner.NineRunners.P113
public import LonelyRunner.NineRunners.P131
public import LonelyRunner.NineRunners.P137
public import LonelyRunner.NineRunners.P139
public import LonelyRunner.NineRunners.P149
public import LonelyRunner.NineRunners.P151
public import LonelyRunner.NineRunners.P157
public import LonelyRunner.NineRunners.P163
public import LonelyRunner.NineRunners.P167
public import LonelyRunner.NineRunners.P173
public import LonelyRunner.NineRunners.P179
public import LonelyRunner.NineRunners.P181

@[expose] public section

/-!
# The Lonely Runner Conjecture for `k = 9` runners (`n = 8` moving, gap `1/9`)

Uses `lonelyRunnerPosInt_seven` and the 18 uniform ellipsoid primes
`primesEightUniform` with sharded `fastCoverChainSearch` (`FastSieve` native) on
`[3, 3]` (`ell = 9`) plus `posInt_of_primeDivs` (`H₀ = 228`).
-/

namespace LonelyRunner

open scoped BigOperators

theorem posInt_lt_eight : ∀ m < 8, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) := by
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp (Nat.le_of_lt_succ hm) with hlt | rfl
  · exact posInt_lt_seven m hlt
  · exact lonelyRunnerPosInt_seven

theorem extSieveLcm_primesEightUniform :
    extSieveLcm 8 primesEightUniform = modulusEight := by
  unfold extSieveLcm primesEightUniform modulusEight
  rw [baseLcm_eight]
  decide

theorem flag_ellipsoid_threshold_eight_ext :
    1 ≤ ((extSieveLcm 8 primesEightUniform : ℚ) ^ 2) *
      (((228 : ℚ) * flagK 8) ^ 8) := by
  rw [extSieveLcm_primesEightUniform]
  simpa [modulusEight] using flag_ellipsoid_threshold_eight_uniform

set_option maxRecDepth 2048 in
theorem fastCover_eight_of_mem {p : ℕ} (hp : p ∈ primesEightUniform) :
    fastCoverChainSearch 8 p [(3, true), (3, true)] = true := by
  simp [primesEightUniform] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fastCover_eight_53
  · exact fastCover_eight_71
  · exact fastCover_eight_89
  · exact fastCover_eight_97
  · exact fastCover_eight_101
  · exact fastCover_eight_107
  · exact fastCover_eight_113
  · exact fastCover_eight_131
  · exact fastCover_eight_137
  · exact fastCover_eight_139
  · exact fastCover_eight_149
  · exact fastCover_eight_151
  · exact fastCover_eight_157
  · exact fastCover_eight_163
  · exact fastCover_eight_167
  · exact fastCover_eight_173
  · exact fastCover_eight_179
  · exact fastCover_eight_181

theorem dvd_speedProd_of_mem_primesEightUniform {p : ℕ} (hp : p ∈ primesEightUniform)
    (v : Fin 8 → ℕ) (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_no_extImproper_prev (n := 8) (ell := 9) (p := p)
    (by omega) (by omega) (Nat.Prime.pos (prime_of_mem_primesEightUniform hp))
    posInt_lt_eight
    (fastCoverChainSearch_sound_eight (prime_of_mem_primesEightUniform hp)
      (lt_three_of_mem_primesEightUniform hp) (fastCover_eight_of_mem hp))
    hinj hpos hce

/-- **Eight moving runners, integer speeds, gap `1/9`.** -/
theorem lonelyRunnerPosInt_eight : LonelyRunnerPosInt 8 ((1 : ℝ) / ((8 : ℕ) + 1)) :=
  posInt_of_primeDivs (n := 8) (H₀ := 228) (by omega)
    (flagC_pos_all (by omega)) (by norm_num) primesEightUniform
    (fun _ hp => dvd_speedProd_of_mem_primesEightUniform hp)
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_eight posInt_lt_eight hv_pos hprim hce)
    flag_ellipsoid_threshold_eight_ext

/-- **Lonely Runner Conjecture for `k = 9` runners (arbitrary real speeds).** -/
theorem lonelyRunnerConjecture_nine : LonelyRunnerConjecture 9 := by
  apply lonelyRunnerConjecture_of_posInt 8
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact posInt_lt_eight m hlt
  · exact lonelyRunnerPosInt_eight

theorem lonelyRunnerConjecture_le_nine {k : ℕ} (hk : k ≤ 9) :
    LonelyRunnerConjecture k := by
  rcases Nat.le_iff_lt_or_eq.mp hk with hlt | rfl
  · exact lonelyRunnerConjecture_le_eight (Nat.le_of_lt_succ hlt)
  · exact lonelyRunnerConjecture_nine

end LonelyRunner
