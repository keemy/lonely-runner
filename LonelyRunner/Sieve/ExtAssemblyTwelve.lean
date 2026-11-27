module

public import LonelyRunner.Sieve.ExtAssembly
public meta import LonelyRunner.Sieve.ProductBound

@[expose] public section

/-!
# `k = 12` rust-empty list (`primesElevenTrust`)

`I_ext(11, 12, p) = ∅` for each `p` was printed `EMPTY` by `lr-solver solve 11 p 2,2,3`
and recorded in `RustTrustLog`. Greedy `primesEleven` is **not** this list: small
primes (`13..43`, `59`, `61`, `73`, `89`) are survivors at `ell = 12`.
-/

namespace LonelyRunner

open scoped BigOperators

/-- Rust-empty 42-prime list for `k = 12` (`n = 11`, `H₀ = 530`, chain `[2,2,3]`). -/
def primesElevenTrust : List ℕ :=
  [47, 53, 67, 71, 79, 83, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
    157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
    241, 251, 257, 263, 269, 271, 277, 281]

/-- Exact modulus `baseLcm 11 * ∏ primesElevenTrust`. -/
def modulusElevenTrust : ℕ :=
  27720 * 47 * 53 * 67 * 71 * 79 * 83 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 *
    137 * 139 * 149 * 151 * 157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 *
    211 * 223 * 227 * 229 * 233 * 239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281

theorem extSieveLcm_primesElevenTrust :
    extSieveLcm 11 primesElevenTrust = modulusElevenTrust := by
  unfold extSieveLcm primesElevenTrust modulusElevenTrust
  rw [baseLcm_eleven]
  native_decide

set_option maxHeartbeats 4000000 in
/-- Threshold for `k = 12` (`n = 11` moving, `H₀ = 530`) on `primesElevenTrust`. -/
theorem flag_ellipsoid_threshold_eleven_trust :
    1 ≤ ((extSieveLcm 11 primesElevenTrust : ℚ) ^ 2) *
      (((530 : ℚ) * flagK 11) ^ 11) := by
  rw [extSieveLcm_primesElevenTrust]
  unfold modulusElevenTrust
  native_decide

/-- Ready-to-use `k = 12` (`n = 11`) assembler for `primesElevenTrust`. -/
theorem posInt_eleven_of_primeDivs_trust
    (hprev : ∀ m < 11, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesElevenTrust, ∀ v : Fin 11 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 11 ((1 : ℝ) / ((11 : ℕ) + 1)) :=
  posInt_of_primeDivs (n := 11) (H₀ := 530) (by omega)
    (flagC_pos_all (by omega)) (by norm_num) primesElevenTrust hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_eleven hprev hv_pos hprim hce)
    flag_ellipsoid_threshold_eleven_trust

end LonelyRunner
