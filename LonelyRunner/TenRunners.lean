module

public import LonelyRunner.NineRunners
public import LonelyRunner.Sieve.ExtAssembly
public import LonelyRunner.Sieve.FastCertChecker
public import LonelyRunner.TenRunners.P019
public import LonelyRunner.TenRunners.P137
public import LonelyRunner.TenRunners.P139
public import LonelyRunner.TenRunners.P149
public import LonelyRunner.TenRunners.P157
public import LonelyRunner.TenRunners.P163
public import LonelyRunner.TenRunners.P167
public import LonelyRunner.TenRunners.P173
public import LonelyRunner.TenRunners.P179
public import LonelyRunner.TenRunners.P181
public import LonelyRunner.TenRunners.P191
public import LonelyRunner.TenRunners.P193
public import LonelyRunner.TenRunners.P197
public import LonelyRunner.TenRunners.P199
public import LonelyRunner.TenRunners.P211
public import LonelyRunner.TenRunners.P223
public import LonelyRunner.TenRunners.P227
public import LonelyRunner.TenRunners.P229
public import LonelyRunner.TenRunners.P233
public import LonelyRunner.TenRunners.P239
public import LonelyRunner.TenRunners.P241
public import LonelyRunner.TenRunners.P251
public import LonelyRunner.TenRunners.P257

@[expose] public section

/-!
# The Lonely Runner Conjecture for `k = 10` runners (`n = 9` moving, gap `1/10`)

Uses `lonelyRunnerPosInt_eight` and the 23 uniform `[5, 2]` (`ell = 10`) primes
`primesNineFast` with sharded `fastCoverChainSearch` (`FastSieve` native) plus
`posInt_nine_of_primeDivs_fast` (`H₀ = 316`).
-/

namespace LonelyRunner

open scoped BigOperators

theorem posInt_lt_nine : ∀ m < 9, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) := by
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp (Nat.le_of_lt_succ hm) with hlt | rfl
  · exact posInt_lt_eight m hlt
  · exact lonelyRunnerPosInt_eight

set_option maxRecDepth 2048 in
theorem prime_of_mem_primesNineFast {p : ℕ} (hp : p ∈ primesNineFast) : Nat.Prime p := by
  simp [primesNineFast] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

set_option maxRecDepth 2048 in
theorem lt_five_of_mem_primesNineFast {p : ℕ} (hp : p ∈ primesNineFast) : 5 < p := by
  simp [primesNineFast] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals omega

set_option maxRecDepth 2048 in
theorem fastCover_nine_of_mem {p : ℕ} (hp : p ∈ primesNineFast) :
    fastCoverChainSearch 9 p stepsNine = true := by
  simp [primesNineFast] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fastCover_nine_19
  · exact fastCover_nine_137
  · exact fastCover_nine_139
  · exact fastCover_nine_149
  · exact fastCover_nine_157
  · exact fastCover_nine_163
  · exact fastCover_nine_167
  · exact fastCover_nine_173
  · exact fastCover_nine_179
  · exact fastCover_nine_181
  · exact fastCover_nine_191
  · exact fastCover_nine_193
  · exact fastCover_nine_197
  · exact fastCover_nine_199
  · exact fastCover_nine_211
  · exact fastCover_nine_223
  · exact fastCover_nine_227
  · exact fastCover_nine_229
  · exact fastCover_nine_233
  · exact fastCover_nine_239
  · exact fastCover_nine_241
  · exact fastCover_nine_251
  · exact fastCover_nine_257

theorem dvd_speedProd_of_mem_primesNineFast {p : ℕ} (hp : p ∈ primesNineFast)
    (v : Fin 9 → ℕ) (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_no_extImproper_prev (n := 9) (ell := 10) (p := p)
    (by omega) (by omega) (Nat.Prime.pos (prime_of_mem_primesNineFast hp))
    posInt_lt_nine
    (fastCoverChainSearch_sound_nine (prime_of_mem_primesNineFast hp)
      (lt_five_of_mem_primesNineFast hp) (fastCover_nine_of_mem hp))
    hinj hpos hce

/-- **Nine moving runners, integer speeds, gap `1/10`.** -/
theorem lonelyRunnerPosInt_nine : LonelyRunnerPosInt 9 ((1 : ℝ) / ((9 : ℕ) + 1)) :=
  posInt_nine_of_primeDivs_fast posInt_lt_nine fun _ hp =>
    dvd_speedProd_of_mem_primesNineFast hp

/-- **Lonely Runner Conjecture for `k = 10` runners (arbitrary real speeds).** -/
theorem lonelyRunnerConjecture_ten : LonelyRunnerConjecture 10 := by
  apply lonelyRunnerConjecture_of_posInt 9
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact posInt_lt_nine m hlt
  · exact lonelyRunnerPosInt_nine

theorem lonelyRunnerConjecture_le_ten {k : ℕ} (hk : k ≤ 10) :
    LonelyRunnerConjecture k := by
  rcases Nat.le_iff_lt_or_eq.mp hk with hlt | rfl
  · exact lonelyRunnerConjecture_le_nine (Nat.le_of_lt_succ hlt)
  · exact lonelyRunnerConjecture_ten

end LonelyRunner
