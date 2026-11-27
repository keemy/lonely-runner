module

public import LonelyRunner.Sieve.BaseDiv
public import LonelyRunner.Sieve.CoverChecker
public import LonelyRunner.Sieve.PrimeGate
public import LonelyRunner.Sieve.ProductBound
public import LonelyRunner.Sieve.ProductBoundExt
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Sieve assembly

Glue for the Euclidean-flag / speed-adapted-ellipsoid sieve: if every prime in
`ps` has no `(n, ell, p)`-improper tuple and `lcm(baseLcm n, ps)` exceeds the
certified `H₀ * flagK n` threshold, then `LonelyRunnerPosInt n (1/(n+1))`.

Agent C's ellipsoid + `C1` cut (already in `ProductBound.lean`):
* `n = 6` (`k = 7`): **8 primes** `{41, 47, 53, 59, 61, 67, 71, 73}`,
  steps `[2, 2, 2, 7]`, target `ell = 56`, `H₀ = 101`
* `n = 7` (`k = 8`): **12 primes** `{47, 71, 79, 97, 101, 103, 107, 127, 131, 137, 139, 149}`,
  steps `[2, 2, 2]`, target `ell = 8`, `H₀ = 157`

The emptiness certificates are Agent C's `coverChainSearch` (Block E2):
`coverChainSearch_sound_six` / `_seven` turn a successful search into
`∀ u, ¬ isImproper ell p u`.
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### `sieveLcm` -/

/-- `lcm` of `baseLcm n` with a list of extra moduli. -/
def sieveLcm (n : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldl Nat.lcm (baseLcm n)

theorem foldl_lcm_dvd {init : ℕ} {ps : List ℕ} {m : ℕ}
    (hinit : init ∣ m) (hps : ∀ p ∈ ps, p ∣ m) :
    ps.foldl Nat.lcm init ∣ m := by
  induction ps generalizing init with
  | nil => simpa
  | cons p ps ih =>
    simp only [List.foldl_cons]
    refine ih (Nat.lcm_dvd hinit (hps p (by simp))) ?_
    intro q hq
    exact hps q (by simp [hq])

theorem sieveLcm_dvd {n : ℕ} {ps : List ℕ} {m : ℕ}
    (hbase : baseLcm n ∣ m) (hps : ∀ p ∈ ps, p ∣ m) :
    sieveLcm n ps ∣ m :=
  foldl_lcm_dvd hbase hps

/-! ### Ellipsoid sieve lists (8 / 12 primes; `flag_ellipsoid_threshold_*`) -/

/-- Strict-level-1 primes for `n = 6` (`k = 7`), ellipsoid `H₀ = 101`. -/
def primesSix : List ℕ :=
  [41, 47, 53, 59, 61, 67, 71, 73]

/-- Strict-level-1 primes for `n = 7` (`k = 8`), ellipsoid `H₀ = 157`. -/
def primesSeven : List ℕ :=
  [47, 71, 79, 97, 101, 103, 107, 127, 131, 137, 139, 149]

/-- `baseLcm 6 * ∏ primesSix`, matching `flag_ellipsoid_threshold_six`. -/
def modulusSix : ℕ :=
  420 * 41 * 47 * 53 * 59 * 61 * 67 * 71 * 73

/-- `baseLcm 7 * ∏ primesSeven`, matching `flag_ellipsoid_threshold_seven`. -/
def modulusSeven : ℕ :=
  840 * 47 * 71 * 79 * 97 * 101 * 103 * 107 * 127 * 131 * 137 * 139 * 149

theorem pos_of_mem_primesSix {p : ℕ} (hp : p ∈ primesSix) : 0 < p := by
  simp [primesSix] at hp
  omega

theorem pos_of_mem_primesSeven {p : ℕ} (hp : p ∈ primesSeven) : 0 < p := by
  simp [primesSeven] at hp
  omega

theorem prime_of_mem_primesSix {p : ℕ} (hp : p ∈ primesSix) : Nat.Prime p := by
  simp [primesSix] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem prime_of_mem_primesSeven {p : ℕ} (hp : p ∈ primesSeven) : Nat.Prime p := by
  simp [primesSeven] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem lt_seven_of_mem_primesSix {p : ℕ} (hp : p ∈ primesSix) : 7 < p := by
  simp [primesSix] at hp
  omega

theorem lt_two_of_mem_primesSeven {p : ℕ} (hp : p ∈ primesSeven) : 2 < p := by
  simp [primesSeven] at hp
  omega

theorem Icc_two_seven : Finset.Icc 2 7 = {2, 3, 4, 5, 6, 7} := by
  ext x
  simp [Finset.mem_Icc]
  omega

theorem Icc_two_eight : Finset.Icc 2 8 = {2, 3, 4, 5, 6, 7, 8} := by
  ext x
  simp [Finset.mem_Icc]
  omega

theorem lcm_Icc_two_seven : (Finset.Icc 2 7).lcm id = 420 := by
  rw [Icc_two_seven]
  simp [Finset.lcm_insert, Finset.lcm_singleton, id]
  decide

theorem lcm_Icc_two_eight : (Finset.Icc 2 8).lcm id = 840 := by
  rw [Icc_two_eight]
  simp [Finset.lcm_insert, Finset.lcm_singleton, id]
  decide

theorem baseLcm_six : baseLcm 6 = 420 := by
  unfold baseLcm
  simpa using lcm_Icc_two_seven

theorem baseLcm_seven : baseLcm 7 = 840 := by
  unfold baseLcm
  simpa using lcm_Icc_two_eight

theorem sieveLcm_primesSix : sieveLcm 6 primesSix = modulusSix := by
  unfold sieveLcm primesSix modulusSix
  rw [baseLcm_six]
  decide

theorem sieveLcm_primesSeven : sieveLcm 7 primesSeven = modulusSeven := by
  unfold sieveLcm primesSeven modulusSeven
  rw [baseLcm_seven]
  decide

theorem flag_threshold_sieve_six :
    1 ≤ ((sieveLcm 6 primesSix : ℚ) ^ 2) * (((101 : ℚ) * flagK 6) ^ 6) := by
  rw [sieveLcm_primesSix]
  simpa [modulusSix] using flag_ellipsoid_threshold_six

theorem flag_threshold_sieve_seven :
    1 ≤ ((sieveLcm 7 primesSeven : ℚ) ^ 2) * (((157 : ℚ) * flagK 7) ^ 7) := by
  rw [sieveLcm_primesSeven]
  simpa [modulusSeven] using flag_ellipsoid_threshold_seven

/-! ### Generic sieve contradiction -/

theorem lonelyRunnerPosInt_of_posReal {n : ℕ} {δ : ℝ}
    (H : LonelyRunnerPosReal n δ) : LonelyRunnerPosInt n δ :=
  fun v hv hp =>
    H (fun i => (v i : ℝ)) (fun _ _ h => hv (Nat.cast_injective h))
      (fun i => Nat.cast_pos.mpr (hp i))

/-- If smaller `PosInt` cases hold, every `p ∈ ps` has empty `I(n, ell, p)`,
and `sieveLcm n ps` exceeds the speed-adapted ellipsoid bound, then `PosInt n`. -/
theorem posInt_of_sieve {n ell : ℕ} {H₀ : ℚ} (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hc_pos : ∀ r : Fin (n - 1), 0 < flagC n r.1)
    (hell : 0 < ell) (hH₀ : 0 < H₀)
    (ps : List ℕ)
    (hps_pos : ∀ p ∈ ps, 0 < p)
    (hI : ∀ p ∈ ps, ∀ w : Fin n → ℕ, ¬ isImproper ell p w)
    (hbound : ∀ {v : Fin n → ℕ}, (∀ i, 0 < v i) → speedGcd v = 1 →
      ¬ HasLR v → ((speedProd v : ℚ) ^ 2) * ((H₀ * flagK n) ^ n) < 1)
    (hthresh : 1 ≤ ((sieveLcm n ps : ℚ) ^ 2) * ((H₀ * flagK n) ^ n)) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  rw [lonelyRunnerPosInt_iff_hasLR]
  intro v hinj hpos
  have hdpos : 0 < speedGcd v := speedGcd_pos hpos (by omega)
  let v' : Fin n → ℕ := fun i => v i / speedGcd v
  have hveq : v = fun i => speedGcd v * v' i :=
    funext fun i => (Nat.mul_div_cancel' (speedGcd_dvd v i)).symm
  rw [hveq, hasLR_mul_iff hdpos]
  have hinj' : Function.Injective v' := injective_div_speedGcd hinj hdpos
  have hpos' : ∀ i, 0 < v' i := fun i => div_speedGcd_pos (hpos i)
  have hprim : speedGcd v' = 1 := speedGcd_div hdpos
  by_cases hLR : HasLR v'
  · exact hLR
  · have Hprev : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n) := by
      have h1 : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / ((n - 1 : ℕ) + 1)) :=
        hprev (n - 1) (Nat.sub_lt (by omega) (by omega))
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        rw [← Nat.cast_add_one, Nat.cast_inj, Nat.sub_add_cancel (by omega)]
      have hδ : (1 : ℝ) / (((n - 1 : ℕ) : ℝ) + 1) = (1 : ℝ) / n := by
        rw [hcast]
      exact hδ ▸ h1
    have hbase : baseLcm n ∣ speedProd v' :=
      baseLcm_dvd_speedProd_of_not_hasLR hLR
    have hps : ∀ p ∈ ps, p ∣ speedProd v' := fun p hp =>
      dvd_speedProd_of_not_hasLR_of_no_improper hn hell (hps_pos p hp) Hprev
        (hI p hp) hinj' hpos' hLR
    have hdvd : sieveLcm n ps ∣ speedProd v' := sieveLcm_dvd hbase hps
    exact hasLR_of_dvd_speedProd_ellipsoid hH₀ hc_pos hpos'
      (fun hce => hbound hpos' hprim hce) hdvd hthresh

/-- `n = 6` from a successful `coverChainSearch` on the 8 ellipsoid primes. -/
theorem posInt_six_of_chain
    (hprev : ∀ m < 6, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgate : ∀ p ∈ primesSix, coverChainSearch 6 p stepsSix = true) :
    LonelyRunnerPosInt 6 ((1 : ℝ) / ((6 : ℕ) + 1)) := by
  refine posInt_of_sieve (n := 6) (ell := 56) (H₀ := 101) (by norm_num) hprev
    flagC_pos_six (by norm_num) (by norm_num) primesSix
    (fun p hp => pos_of_mem_primesSix hp) ?_ ?_ flag_threshold_sieve_six
  · intro p hp w hw
    exact coverChainSearch_sound_six (prime_of_mem_primesSix hp)
      (lt_seven_of_mem_primesSix hp) (hgate p hp) w hw
  · intro v hv_pos hprim hce
    exact ellipsoid_speed_product_bound_six hprev hv_pos hprim hce

/-- `n = 7` from a successful `coverChainSearch` on the 12 ellipsoid primes. -/
theorem posInt_seven_of_chain
    (hprev : ∀ m < 7, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgate : ∀ p ∈ primesSeven, coverChainSearch 7 p stepsSeven = true) :
    LonelyRunnerPosInt 7 ((1 : ℝ) / ((7 : ℕ) + 1)) := by
  refine posInt_of_sieve (n := 7) (ell := 8) (H₀ := 157) (by norm_num) hprev
    flagC_pos_seven (by norm_num) (by norm_num) primesSeven
    (fun p hp => pos_of_mem_primesSeven hp) ?_ ?_ flag_threshold_sieve_seven
  · intro p hp w hw
    exact coverChainSearch_sound_seven (prime_of_mem_primesSeven hp)
      (lt_two_of_mem_primesSeven hp) (hgate p hp) w hw
  · intro v hv_pos hprim hce
    exact ellipsoid_speed_product_bound_seven hprev hv_pos hprim hce

/-! ### `k = 9` (`n = 8`): uniform `ℓ = 9` chain `[3, 3]` -/

/-- Uniform lift chain for `k = 9` (`n = 8`, `ell = 9`): fixes `a 0 = 0` on both `×3` steps. -/
def stepsEight : List (ℕ × Bool) :=
  [(3, true), (3, true)]

theorem stepsProd_eight : stepsProd stepsEight = 9 := by decide

theorem validFixSteps_eight : validFixSteps (3 ^ 2) 1 stepsEight := by
  refine ⟨by decide, fun _ => by decide, ?_⟩
  refine ⟨by decide, fun _ => by decide, trivial⟩

theorem coverChainSearch_sound_eight {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p)
    (hcheck : coverChainSearch 8 p stepsEight = true) :
    ∀ u : Fin 8 → ℕ, ¬ isImproper 9 p u := by
  have hcop_9p : Nat.Coprime (3 ^ 2) p := by
    refine Nat.Coprime.pow_left 2 ?_
    exact (hp.coprime_iff_not_dvd.mpr fun h => by
      have hle := Nat.le_of_dvd (by omega) h; omega).symm
  have h := coverChainSearch_sound (n := 8) (p := p) (q := 3) (k := 2) (ell_rem := 1)
    (by omega) Nat.prime_three (by omega) hp (by omega) hcop_9p (Nat.coprime_one_left _)
    (by decide) validFixSteps_eight hcheck
  simpa [stepsProd_eight] using h

def modulusEight : ℕ :=
  2520 * 53 * 71 * 89 * 97 * 101 * 107 * 113 * 131 * 137 * 139 *
    149 * 151 * 157 * 163 * 167 * 173 * 179 * 181

theorem pos_of_mem_primesEightUniform {p : ℕ} (hp : p ∈ primesEightUniform) : 0 < p := by
  simp [primesEightUniform] at hp
  omega

set_option maxRecDepth 2048 in
theorem prime_of_mem_primesEightUniform {p : ℕ} (hp : p ∈ primesEightUniform) :
    Nat.Prime p := by
  simp [primesEightUniform] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem lt_three_of_mem_primesEightUniform {p : ℕ} (hp : p ∈ primesEightUniform) :
    3 < p := by
  simp [primesEightUniform] at hp
  omega

theorem sieveLcm_primesEightUniform :
    sieveLcm 8 primesEightUniform = modulusEight := by
  unfold sieveLcm primesEightUniform modulusEight
  rw [baseLcm_eight]
  decide

theorem flag_threshold_sieve_eight :
    1 ≤ ((sieveLcm 8 primesEightUniform : ℚ) ^ 2) *
      (((228 : ℚ) * flagK 8) ^ 8) := by
  rw [sieveLcm_primesEightUniform]
  simpa [modulusEight] using flag_ellipsoid_threshold_eight_uniform

/-- `n = 8` from a successful `[3, 3]` chain on the 18 uniform ellipsoid primes. -/
theorem posInt_eight_of_chain
    (hprev : ∀ m < 8, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgate : ∀ p ∈ primesEightUniform, coverChainSearch 8 p stepsEight = true) :
    LonelyRunnerPosInt 8 ((1 : ℝ) / ((8 : ℕ) + 1)) := by
  refine posInt_of_sieve (n := 8) (ell := 9) (H₀ := 228) (by norm_num) hprev
    flagC_pos_eight (by norm_num) (by norm_num) primesEightUniform
    (fun p hp => pos_of_mem_primesEightUniform hp) ?_ ?_ flag_threshold_sieve_eight
  · intro p hp w hw
    exact coverChainSearch_sound_eight (prime_of_mem_primesEightUniform hp)
      (lt_three_of_mem_primesEightUniform hp) (hgate p hp) w hw
  · intro v hv_pos hprim hce
    exact ellipsoid_speed_product_bound_eight hprev hv_pos hprim hce

end LonelyRunner
