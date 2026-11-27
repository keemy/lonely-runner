module

public import LonelyRunner.Sieve.ZonotopeAssembly

@[expose] public section

/-!
# `k = 13` rust tight-only DualCap list (`primesTwelveTrust`)

`K = 13` is prime, so idea B applies for `p > 156`. Stage-1 `[2,2,2,2]`
(`ell = 16`, coprime to 13). Each `p` on this list has a completed
`lr-solver` search recorded in `rustTightLog` (tight-only). Greedy
`primesTwelve` / `primesTwelveDual` are **not** this list: small primes
(`17..163`, `173`) are nontight or survivors at `ell = 16`.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

namespace LonelyRunner

open scoped BigOperators

/-- Rust tight-only 46-prime DualCap list for `k = 13` (`n = 12`, `H₀ = 659`). -/
def primesTwelveTrust : List ℕ :=
  [167, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
    263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
    359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439]

/-- Exact modulus `baseLcm 12 * ∏ primesTwelveTrust`. -/
def modulusTwelveTrust : ℕ :=
  360360 * 167 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 * 233 *
    239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 * 311 * 313 *
    317 * 331 * 337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 * 397 * 401 *
    409 * 419 * 421 * 431 * 433 * 439

theorem extSieveLcm_primesTwelveTrust :
    extSieveLcm 12 primesTwelveTrust = modulusTwelveTrust := by
  unfold extSieveLcm primesTwelveTrust modulusTwelveTrust
  rw [baseLcm_twelve]
  decide

/-- DualCap+V2 threshold for `k = 13` (`n = 12`, `H₀ = 659`) on `primesTwelveTrust`. -/
theorem flag_dual_v2_threshold_twelve_trust :
    1 ≤ ((extSieveLcm 12 primesTwelveTrust : ℚ) ^ 2) *
      (((659 : ℚ) * flagKDual 12) ^ 12) := by
  rw [extSieveLcm_primesTwelveTrust]
  refine threshold_of_qpair
    (cQP := QPair.powNat (QPair.reduce (QPair.mul (QPair.ofNat 659) (flagKDualQP 12))) 12)
    (QPair.powNat_valid (QPair.reduce_valid (QPair.mul_valid (QPair.ofNat_valid 659)
      (flagKDualQP_valid (by omega)))) 12)
    ?_ (by decide)
  rw [QPair.toRat_powNat,
    QPair.toRat_reduce (QPair.mul_valid (QPair.ofNat_valid 659) (flagKDualQP_valid (by omega))),
    QPair.toRat_mul, QPair.toRat_ofNat, toRat_flagKDualQP (by omega)]; push_cast; rfl

/-- Ready-to-use `k = 13` (`n = 12`) DualCap assembler for `primesTwelveTrust`. -/
theorem posInt_twelve_of_primeDivs_trust
    (hprev : ∀ m < 12, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesTwelveTrust, ∀ v : Fin 12 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 12 ((1 : ℝ) / ((12 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 12) (C := ((659 : ℚ) * flagKDual 12) ^ 12) (by omega)
    (pow_nonneg (mul_nonneg (by norm_num)
      (le_of_lt (flagKDual_pos_of_check
        (checkDualV2Hyps_six_to_twentyone 12 (by omega) (by omega))))) 12)
    primesTwelveTrust hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_dual_v2_twelve hprev hv_pos hprim hce)
    flag_dual_v2_threshold_twelve_trust

end LonelyRunner
