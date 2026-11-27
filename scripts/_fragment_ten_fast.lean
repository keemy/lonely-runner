/-! ### Certified `k = 11` (`n = 10`, `H₀ = 416`) Rust-empty 32-prime orbit-CRT list for `k = 11` (`n = 10`, `H₀ = 416`) -/

/-- Rust-empty 32-prime orbit-CRT list for `k = 11` (`n = 10`, `H₀ = 416`) -/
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
/-- Threshold certificate for `k = 11` (`n = 10` moving, `H₀ = 416`). -/
theorem flag_ellipsoid_threshold_ten_fast :
    1 ≤ ((extSieveLcm 10 primesTenFast : ℚ) ^ 2) * (((416 : ℚ) * flagK 10) ^ 10) := by
  rw [extSieveLcm_primesTenFast]
  unfold modulusTenFast
  norm_num [flagK, Fin.prod_univ_succ, flagC, flagB]

/-- Ready-to-use `k = 11` (`n = 10`) sharded assembler for `primesTenFast`. -/
theorem posInt_ten_of_primeDivs_fast
    (hprev : ∀ m < 10, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesTenFast, ∀ v : Fin 10 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 10 ((1 : ℝ) / ((10 : ℕ) + 1)) :=
  posInt_of_primeDivs (n := 10) (H₀ := 416) (by omega)
    (flagC_pos_all (by omega)) (by norm_num) primesTenFast hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_ten hprev hv_pos hprim hce)
    flag_ellipsoid_threshold_ten_fast
