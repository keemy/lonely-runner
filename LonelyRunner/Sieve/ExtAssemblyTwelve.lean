module

public import LonelyRunner.Sieve.ZonotopeAssembly

@[expose] public section

/-!
# `k = 12` rust-empty DualCap+V2 list (`primesElevenTrust`)

Lift-hog-free `41`-prime list `[47..277] \ {53, 59, 61, 73}` (`ln D ≈ 216.73 > 215.23`,
margin `+1.51`), cleared uniformly at `[2,2,3]` (`ell = 12`) via `lr-solver` with
`LR_WSHIFT=1` (`LR_ORDERLY=4 + LEAF` above `8n`) and recorded in `RustTrustLog`.
Threshold proved strictly in pure kernel `decide` via `DualCap + 2D HKZ Voronoi`.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

namespace LonelyRunner

open scoped BigOperators

/-- Rust-empty 41-prime DualCap+V2 list `[47..277] \ {53, 59, 61, 73}` for `k = 12` (`H₀ = 530`). -/
def primesElevenTrust : List ℕ :=
  [47, 67, 71, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
    151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
    239, 241, 251, 257, 263, 269, 271, 277]

/-- Exact modulus `baseLcm 11 * ∏ primesElevenTrust`. -/
def modulusElevenTrust : ℕ :=
  27720 * 47 * 67 * 71 * 79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 *
    137 * 139 * 149 * 151 * 157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 *
    211 * 223 * 227 * 229 * 233 * 239 * 241 * 251 * 257 * 263 * 269 * 271 * 277

theorem extSieveLcm_primesElevenTrust :
    extSieveLcm 11 primesElevenTrust = modulusElevenTrust := by
  unfold extSieveLcm primesElevenTrust modulusElevenTrust
  rw [baseLcm_eleven]
  decide

/-- Pure-kernel DualCap+V2 threshold for `k = 12` (`n = 11`, `H₀ = 530`) on `primesElevenTrust`. -/
theorem flag_dual_v2_threshold_eleven_trust :
    1 ≤ ((extSieveLcm 11 primesElevenTrust : ℚ) ^ 2) *
      (((530 : ℚ) * flagKDual 11) ^ 11) := by
  rw [extSieveLcm_primesElevenTrust]
  refine threshold_of_qpair
    (cQP := QPair.powNat (QPair.reduce (QPair.mul (QPair.ofNat 530) (flagKDualQP 11))) 11)
    (QPair.powNat_valid (QPair.reduce_valid (QPair.mul_valid (QPair.ofNat_valid 530)
      (flagKDualQP_valid (by omega)))) 11)
    ?_ (by decide)
  rw [QPair.toRat_powNat,
    QPair.toRat_reduce (QPair.mul_valid (QPair.ofNat_valid 530) (flagKDualQP_valid (by omega))),
    QPair.toRat_mul, QPair.toRat_ofNat, toRat_flagKDualQP (by omega)]; push_cast; rfl

/-- Ready-to-use `k = 12` (`n = 11`) DualCap+V2 assembler for `primesElevenTrust`. -/
theorem posInt_eleven_of_primeDivs_trust
    (hprev : ∀ m < 11, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesElevenTrust, ∀ v : Fin 11 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 11 ((1 : ℝ) / ((11 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 11) (C := ((530 : ℚ) * flagKDual 11) ^ 11) (by omega)
    (pow_nonneg (mul_nonneg (by norm_num)
      (le_of_lt (flagKDual_pos_of_check
        (checkDualV2Hyps_six_to_twentyone 11 (by omega) (by omega))))) 11)
    primesElevenTrust hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_dual_v2_eleven hprev hv_pos hprim hce)
    flag_dual_v2_threshold_eleven_trust

end LonelyRunner
