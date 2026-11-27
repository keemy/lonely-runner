module

public import LonelyRunner.Sieve.BaseDiv
public import LonelyRunner.Sieve.CompositeElim
public import LonelyRunner.Sieve.PrimePowerGate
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
# Heterogeneous & Sharded Extended Sieve Assembly (`ExtAssembly`)

Generalizes `Assembly.posInt_of_sieve` for large-`k` (`k ≥ 10`) parallel verification:
* `posInt_of_primeDivs`: accepts arbitrary per-modulus divisibility proofs
  `∀ m ∈ ms, ... → m ∣ speedProd v`, so every prime (or prime power) in `ms` can:
  - use whichever elimination strategy is fastest for it (`CoverChecker`, `FastCertChecker`,
    `CertChecker`, CRT factoring, multiplicity, `fewExcept`, different `ell_p` per prime), and
  - live in its own independent shard module (e.g. `TenRunners/P019.lean`, `P137.lean`, …)
    so `lake build` compiles all `native_decide` gates in parallel across all CPU cores.
* `posInt_of_extSieve`: heterogeneous `(p, ell_p)` wrapper directly accepting per-prime
  `∀ u, ¬ isExtImproper ell_p p u` proofs via `CompositeElim.dvd_speedProd_of_not_hasLR_of_no_extImproper`.
* `primesNineFast` & `flag_ellipsoid_threshold_nine_fast`: certified 23-prime uniform
  `[5, 2]` (`ell = 10`) threshold for `k = 10` (`n = 9`, `H₀ = 316`), plus the 22-prime
  alternative `primesNineFast22` (`{139..269} \ {163}`).
* `primesTenFast` & `flag_ellipsoid_threshold_ten_fast`: 32-prime orbit-CRT list for
  `k = 11` (`n = 10`, `H₀ = 416`). Extra prime-power moduli live in `PrimePowerGate`.
  Thresholds / assemblers for `k = 12..19` live in `ExtAssemblyHigh`.
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### `extSieveLcm` -/

/-- `lcm` of `baseLcm n` with a list of extra moduli (primes or prime powers). -/
def extSieveLcm (n : ℕ) (ms : List ℕ) : ℕ :=
  ms.foldl Nat.lcm (baseLcm n)

theorem extFoldl_lcm_dvd {init : ℕ} {ms : List ℕ} {M : ℕ}
    (hinit : init ∣ M) (hms : ∀ m ∈ ms, m ∣ M) :
    ms.foldl Nat.lcm init ∣ M := by
  induction ms generalizing init with
  | nil => simpa
  | cons m rest ih =>
    simp only [List.foldl_cons]
    refine ih (Nat.lcm_dvd hinit (hms m (by simp))) ?_
    intro q hq
    exact hms q (by simp [hq])

theorem extSieveLcm_dvd {n : ℕ} {ms : List ℕ} {M : ℕ}
    (hbase : baseLcm n ∣ M) (hms : ∀ m ∈ ms, m ∣ M) :
    extSieveLcm n ms ∣ M :=
  extFoldl_lcm_dvd hbase hms

/-! ### Per-prime shard helper -/

/-- Unpack `LonelyRunnerPosInt (n - 1) (1 / n)` from `∀ m < n, LonelyRunnerPosInt m (1 / (m + 1))`. -/
theorem posInt_pred_of_lt {n : ℕ} (hn : 1 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1))) :
    LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n) := by
  have h1 : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / ((n - 1 : ℕ) + 1)) :=
    hprev (n - 1) (Nat.sub_lt (by omega) (by omega))
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [← Nat.cast_add_one, Nat.cast_inj, Nat.sub_add_cancel hn]
  have hδ : (1 : ℝ) / (((n - 1 : ℕ) : ℝ) + 1) = (1 : ℝ) / n := by
    rw [hcast]
  exact hδ ▸ h1

/-- Per-prime shard helper: turns `∀ u, ¬ isExtImproper ell p u` directly into
`p ∣ speedProd v` for any injective positive counterexample `v : Fin n → ℕ`. -/
theorem dvd_speedProd_of_no_extImproper_prev {n ell p : ℕ}
    (hn : 3 ≤ n) (hell : 0 < ell) (hp : 0 < p)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hI : ∀ u : Fin n → ℕ, ¬ isExtImproper ell p u)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    p ∣ speedProd v :=
  dvd_speedProd_of_not_hasLR_of_no_extImproper hn hell hp hprev hI hinj hpos hce

/-! ### Universal heterogeneous sieve assembly -/

/-- **Universal Heterogeneous Sieve Assembly (`posInt_of_primeDivs`):**
If every modulus `m ∈ ms` divides `speedProd v` for every injective positive counterexample `v`,
and `extSieveLcm n ms` exceeds the certified speed-adapted ellipsoid bound `H₀ * flagK n`,
then `LonelyRunnerPosInt n (1 / (n + 1))`.

Each `m ∈ ms` may come from an independent shard file and any sound elimination method
(`FastCertChecker`, `CertChecker`, `CoverChecker`, CRT factoring, `fewExcept`, prime powers). -/
theorem posInt_of_primeDivs {n : ℕ} {H₀ : ℚ} (hn : 1 ≤ n)
    (hc_pos : ∀ r : Fin (n - 1), 0 < flagC n r.1)
    (hH₀ : 0 < H₀)
    (ms : List ℕ)
    (hdiv : ∀ m ∈ ms, ∀ v : Fin n → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → m ∣ speedProd v)
    (hbound : ∀ {v : Fin n → ℕ}, (∀ i, 0 < v i) → speedGcd v = 1 →
      ¬ HasLR v → ((speedProd v : ℚ) ^ 2) * ((H₀ * flagK n) ^ n) < 1)
    (hthresh : 1 ≤ ((extSieveLcm n ms : ℚ) ^ 2) * ((H₀ * flagK n) ^ n)) :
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
  · have hbase : baseLcm n ∣ speedProd v' :=
      baseLcm_dvd_speedProd_of_not_hasLR hLR
    have hms : ∀ m ∈ ms, m ∣ speedProd v' := fun m hm =>
      hdiv m hm v' hinj' hpos' hLR
    have hdvd : extSieveLcm n ms ∣ speedProd v' := extSieveLcm_dvd hbase hms
    exact hasLR_of_dvd_speedProd_ellipsoid hH₀ hc_pos hpos'
      (fun hce => hbound hpos' hprim hce) hdvd hthresh

/-- **Heterogeneous Extended-Improper Sieve Assembly (`posInt_of_extSieve`):**
Accepts a list of `(p, ell_p)` pairs where each prime `p` may use its own lifting level `ell_p`
and extended properness (`isExtImproper`, including Allikvere Lemma 4.6 few-exception shifts). -/
theorem posInt_of_extSieve {n : ℕ} {H₀ : ℚ} (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hc_pos : ∀ r : Fin (n - 1), 0 < flagC n r.1)
    (hH₀ : 0 < H₀)
    (specs : List (ℕ × ℕ))
    (hpos_specs : ∀ s ∈ specs, 0 < s.1 ∧ 0 < s.2)
    (hI : ∀ s ∈ specs, ∀ u : Fin n → ℕ, ¬ isExtImproper s.2 s.1 u)
    (hbound : ∀ {v : Fin n → ℕ}, (∀ i, 0 < v i) → speedGcd v = 1 →
      ¬ HasLR v → ((speedProd v : ℚ) ^ 2) * ((H₀ * flagK n) ^ n) < 1)
    (hthresh : 1 ≤ ((extSieveLcm n (specs.map Prod.fst) : ℚ) ^ 2) * ((H₀ * flagK n) ^ n)) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  refine posInt_of_primeDivs (by omega) hc_pos hH₀ (specs.map Prod.fst) ?_ hbound hthresh
  intro p hp v hinj hpos hce
  obtain ⟨⟨p', ell⟩, hmem, rfl⟩ := List.mem_map.mp hp
  have ⟨hp_pos, hell_pos⟩ := hpos_specs (p', ell) hmem
  exact dvd_speedProd_of_no_extImproper_prev hn hell_pos hp_pos hprev (hI (p', ell) hmem)
    hinj hpos hce

/-! ### Certified `k = 10` (`n = 9`, `H₀ = 316`) fast uniform `[5, 2]` (`ell = 10`) prime sets -/

/-- Empirically optimal 23-prime uniform `[5, 2]` (`ell = 10`) list for `k = 10` (`n = 9`, `H₀ = 316`),
discovered via `lr-solver survey 9`: every prime closes in `< 1.1s` in Rust with ordinary
`I(9, 10, p) = ∅` (`~10.3s` total across all 23 primes). -/
def primesNineFast : List ℕ :=
  [19, 137, 139, 149, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251, 257]

/-- Exact modulus `baseLcm 9 * ∏ primesNineFast`. -/
def modulusNineFast : ℕ :=
  2520 * 19 * 137 * 139 * 149 * 157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 *
    197 * 199 * 211 * 223 * 227 * 229 * 233 * 239 * 241 * 251 * 257

theorem extSieveLcm_primesNineFast :
    extSieveLcm 9 primesNineFast = modulusNineFast := by
  unfold extSieveLcm primesNineFast modulusNineFast
  rw [baseLcm_nine]
  decide

/-- **23-Prime Uniform `[5, 2]` Threshold Certificate for `k = 10` (`n = 9`, `H₀ = 316`):**
`2520 * ∏_{p ∈ primesNineFast} p` exceeds the speed-adapted ellipsoid + `C1` bound. -/
theorem flag_ellipsoid_threshold_nine_fast :
    1 ≤ ((extSieveLcm 9 primesNineFast : ℚ) ^ 2) * (((316 : ℚ) * flagK 9) ^ 9) := by
  rw [extSieveLcm_primesNineFast]
  unfold modulusNineFast
  norm_num [flagK, Fin.prod_univ_succ, flagC, flagB]

/-- Minimum-lift 22-prime uniform `[5, 2]` (`ell = 10`) list for `k = 10` (`n = 9`, `H₀ = 316`),
dropping `137` (`8280` covers) and `163` (`9045` covers) in favor of `263` (`63` covers) and
`269` (`9` covers) — cutting total lifts by ~6.7 billion. -/
def primesNineFast22 : List ℕ :=
  [139, 149, 157, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269]

/-- Exact modulus `baseLcm 9 * ∏ primesNineFast22`. -/
def modulusNineFast22 : ℕ :=
  2520 * 139 * 149 * 157 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 *
    211 * 223 * 227 * 229 * 233 * 239 * 241 * 251 * 257 * 263 * 269

theorem extSieveLcm_primesNineFast22 :
    extSieveLcm 9 primesNineFast22 = modulusNineFast22 := by
  unfold extSieveLcm primesNineFast22 modulusNineFast22
  rw [baseLcm_nine]
  decide

/-- **22-Prime Minimum-Lift Uniform `[5, 2]` Threshold Certificate for `k = 10` (`n = 9`, `H₀ = 316`).** -/
theorem flag_ellipsoid_threshold_nine_fast22 :
    1 ≤ ((extSieveLcm 9 primesNineFast22 : ℚ) ^ 2) * (((316 : ℚ) * flagK 9) ^ 9) := by
  rw [extSieveLcm_primesNineFast22]
  unfold modulusNineFast22
  norm_num [flagK, Fin.prod_univ_succ, flagC, flagB]

/-- Ready-to-use `k = 10` (`n = 9`) sharded assembler for `primesNineFast` (23 primes). -/
theorem posInt_nine_of_primeDivs_fast
    (hprev : ∀ m < 9, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesNineFast, ∀ v : Fin 9 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 9 ((1 : ℝ) / ((9 : ℕ) + 1)) :=
  posInt_of_primeDivs (n := 9) (H₀ := 316) (by omega)
    (flagC_pos_all (by omega)) (by norm_num) primesNineFast hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_nine hprev hv_pos hprim hce)
    flag_ellipsoid_threshold_nine_fast

/-- Ready-to-use `k = 10` (`n = 9`) sharded assembler for `primesNineFast22` (22 primes). -/
theorem posInt_nine_of_primeDivs_fast22
    (hprev : ∀ m < 9, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesNineFast22, ∀ v : Fin 9 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 9 ((1 : ℝ) / ((9 : ℕ) + 1)) :=
  posInt_of_primeDivs (n := 9) (H₀ := 316) (by omega)
    (flagC_pos_all (by omega)) (by norm_num) primesNineFast22 hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_nine hprev hv_pos hprim hce)
    flag_ellipsoid_threshold_nine_fast22

/-! ### Certified `k = 11` (`n = 10`, `H₀ = 416`) orbit-CRT list `primesTenFast` -/

/-- Rust-empty 32-prime orbit-CRT list for `k = 11` (`n = 10`, `H₀ = 416`).
Stage 1 `[2,2,2,2]` (`ell₁ = 16`) plus `×11` (`ell = 176`, or `88` for `p ≥ 127`). -/
def primesTenFast : List ℕ :=
  [19, 31, 43, 53, 97, 103, 107, 109, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
    179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

/-- Exact modulus `baseLcm 10 * ∏ primesTenFast`. -/
def modulusTenFast : ℕ :=
  27720 * 19 * 31 * 43 * 53 * 97 * 103 * 107 * 109 * 127 * 131 * 137 * 139 * 149 * 151 *
    157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 *
    233 * 239 * 241 * 251

theorem extSieveLcm_primesTenFast :
    extSieveLcm 10 primesTenFast = modulusTenFast := by
  unfold extSieveLcm primesTenFast modulusTenFast
  rw [baseLcm_ten]
  decide

set_option maxHeartbeats 800000 in
/-- **32-Prime Threshold Certificate for `k = 11` (`n = 10` moving, `H₀ = 416`):**
`27720 * ∏_{p ∈ primesTenFast} p` exceeds the speed-adapted ellipsoid + `C1` bound. -/
theorem flag_ellipsoid_threshold_ten_fast :
    1 ≤ ((extSieveLcm 10 primesTenFast : ℚ) ^ 2) * (((416 : ℚ) * flagK 10) ^ 10) := by
  rw [extSieveLcm_primesTenFast]
  unfold modulusTenFast
  norm_num [flagK, Fin.prod_univ_succ, flagC, flagB]

/-- Ready-to-use `k = 11` (`n = 10`) sharded assembler for `primesTenFast` (32 primes). -/
theorem posInt_ten_of_primeDivs_fast
    (hprev : ∀ m < 10, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesTenFast, ∀ v : Fin 10 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 10 ((1 : ℝ) / ((10 : ℕ) + 1)) :=
  posInt_of_primeDivs (n := 10) (H₀ := 416) (by omega)
    (flagC_pos_all (by omega)) (by norm_num) primesTenFast hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_ten hprev hv_pos hprim hce)
    flag_ellipsoid_threshold_ten_fast

end LonelyRunner
