module

public import LonelyRunner.Sieve.ExtAssembly

@[expose] public section

/-!
# `k = 11` hybrid list (`primesTenB`)

`primesTenFast` with `19` replaced by `263` (already a finished idea-B shard).
Primes `≤ 109` use emptiness `[2,2,2,2,11]`; primes `> 110` reuse finished
`fastTightOrbitChainSearch` shards.
-/

namespace LonelyRunner

open scoped BigOperators

/-- Hybrid 32-prime list for `k = 11` (`n = 10`, `H₀ = 416`): `primesTenFast` minus `19` plus `263`. -/
def primesTenB : List ℕ :=
  [31, 43, 53, 97, 103, 107, 109, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
    179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 263]

/-- Exact modulus `baseLcm 10 * ∏ primesTenB`. -/
def modulusTenB : ℕ :=
  27720 * 31 * 43 * 53 * 97 * 103 * 107 * 109 * 127 * 131 * 137 * 139 * 149 * 151 *
    157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 *
    233 * 239 * 241 * 251 * 263

theorem extSieveLcm_primesTenB :
    extSieveLcm 10 primesTenB = modulusTenB := by
  unfold extSieveLcm primesTenB modulusTenB
  rw [baseLcm_ten]
  decide

set_option maxHeartbeats 800000 in
/-- **32-prime hybrid-list threshold for `k = 11` (`n = 10` moving, `H₀ = 416`). -/
theorem flag_ellipsoid_threshold_ten_b :
    1 ≤ ((extSieveLcm 10 primesTenB : ℚ) ^ 2) * (((416 : ℚ) * flagK 10) ^ 10) := by
  rw [extSieveLcm_primesTenB]
  unfold modulusTenB
  norm_num [flagK, Fin.prod_univ_succ, flagC, flagB]

/-- Ready-to-use `k = 11` (`n = 10`) sharded assembler for `primesTenB`. -/
theorem posInt_ten_of_primeDivs_b
    (hprev : ∀ m < 10, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesTenB, ∀ v : Fin 10 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 10 ((1 : ℝ) / ((10 : ℕ) + 1)) :=
  posInt_of_primeDivs (n := 10) (H₀ := 416) (by omega)
    (flagC_pos_all (by omega)) (by norm_num) primesTenB hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_ten hprev hv_pos hprim hce)
    flag_ellipsoid_threshold_ten_b

end LonelyRunner
