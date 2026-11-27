module

public import LonelyRunner.Sieve.ExtAssembly
public import LonelyRunner.Sieve.ProductBoundExtHigh
public meta import LonelyRunner.Sieve.ProductBound

@[expose] public section

/-!
# Thresholds & sharded assemblers for `k = 12..19`

Greedy `p > n+1` lists meeting `ln D ≥ log B` at the certified (or, for
`k ≥ 17`, one-below-numeric) ellipsoid + `C1` `H₀`. Emptiness of
`I_ext(n, ell, p)` is **not** proved here — these are the modulus lists the
verifier will shard, including through `k = 19` even if only `k = 16` or
`17` is run.

`k = 11` (`primesTenFast`) lives in `ExtAssembly`.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace LonelyRunner

open scoped BigOperators

/-! ### Certified `k = 12` (`n = 11`, `H₀ = 530`) greedy `p > n+1` threshold list for `k = 12` (`n = 11`, `H₀ = 530`); emptiness not yet certified -/

/-- greedy `p > n+1` threshold list for `k = 12` (`n = 11`, `H₀ = 530`); emptiness not yet certified -/
def primesEleven : List ℕ :=
  [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 
    103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 
    191, 193, 197, 199, 211, 223, 227, 229, 233]

/-- Exact modulus `baseLcm 11 * ∏ primesEleven`. -/
def modulusEleven : ℕ :=
  27720 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 *
    73 * 79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 *
    151 * 157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 *
    229 * 233

theorem extSieveLcm_primesEleven :
    extSieveLcm 11 primesEleven = modulusEleven := by
  unfold extSieveLcm primesEleven modulusEleven
  rw [baseLcm_eleven]
  native_decide

set_option maxHeartbeats 4000000 in
/-- Threshold certificate for `k = 12` (`n = 11` moving, `H₀ = 530`). -/
theorem flag_ellipsoid_threshold_eleven :
    1 ≤ ((extSieveLcm 11 primesEleven : ℚ) ^ 2) * (((530 : ℚ) * flagK 11) ^ 11) := by
  rw [extSieveLcm_primesEleven]
  unfold modulusEleven
  native_decide

/-- Ready-to-use `k = 12` (`n = 11`) sharded assembler for `primesEleven`. -/
theorem posInt_eleven_of_primeDivs
    (hprev : ∀ m < 11, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesEleven, ∀ v : Fin 11 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 11 ((1 : ℝ) / ((11 : ℕ) + 1)) :=
  posInt_of_primeDivs (n := 11) (H₀ := 530) (by omega)
    (flagC_pos_all (by omega)) (by norm_num) primesEleven hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_eleven hprev hv_pos hprim hce)
    flag_ellipsoid_threshold_eleven

/-! ### Certified `k = 13` (`n = 12`, `H₀ = 659`) greedy `p > n+1` threshold list for `k = 13` (`n = 12`, `H₀ = 659`); emptiness not yet certified -/

/-- greedy `p > n+1` threshold list for `k = 13` (`n = 12`, `H₀ = 659`); emptiness not yet certified -/
def primesTwelve : List ℕ :=
  [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 
    103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 
    191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 
    277, 281, 283, 293]

/-- Exact modulus `baseLcm 12 * ∏ primesTwelve`. -/
def modulusTwelve : ℕ :=
  360360 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 *
    79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 *
    151 * 157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 *
    229 * 233 * 239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293

theorem extSieveLcm_primesTwelve :
    extSieveLcm 12 primesTwelve = modulusTwelve := by
  unfold extSieveLcm primesTwelve modulusTwelve
  rw [baseLcm_twelve]
  native_decide

set_option maxHeartbeats 4000000 in
/-- Threshold certificate for `k = 13` (`n = 12` moving, `H₀ = 659`). -/
theorem flag_ellipsoid_threshold_twelve :
    1 ≤ ((extSieveLcm 12 primesTwelve : ℚ) ^ 2) * (((659 : ℚ) * flagK 12) ^ 12) := by
  rw [extSieveLcm_primesTwelve]
  unfold modulusTwelve
  native_decide

/-- Ready-to-use `k = 13` (`n = 12`) sharded assembler for `primesTwelve`. -/
theorem posInt_twelve_of_primeDivs
    (hprev : ∀ m < 12, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesTwelve, ∀ v : Fin 12 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 12 ((1 : ℝ) / ((12 : ℕ) + 1)) :=
  posInt_of_primeDivs (n := 12) (H₀ := 659) (by omega)
    (flagC_pos_all (by omega)) (by norm_num) primesTwelve hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_twelve hprev hv_pos hprim hce)
    flag_ellipsoid_threshold_twelve

/-! ### Certified `k = 14` (`n = 13`, `H₀ = 802`) greedy `p > n+1` threshold list for `k = 14` (`n = 13`, `H₀ = 802`); emptiness not yet certified -/

/-- greedy `p > n+1` threshold list for `k = 14` (`n = 13`, `H₀ = 802`); emptiness not yet certified -/
def primesThirteen : List ℕ :=
  [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 
    103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 
    191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 
    277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367]

/-- Exact modulus `baseLcm 13 * ∏ primesThirteen`. -/
def modulusThirteen : ℕ :=
  360360 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 *
    79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 *
    151 * 157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 *
    229 * 233 * 239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 *
    311 * 313 * 317 * 331 * 337 * 347 * 349 * 353 * 359 * 367

theorem extSieveLcm_primesThirteen :
    extSieveLcm 13 primesThirteen = modulusThirteen := by
  unfold extSieveLcm primesThirteen modulusThirteen
  rw [baseLcm_thirteen]
  native_decide

set_option maxHeartbeats 4000000 in
/-- Threshold certificate for `k = 14` (`n = 13` moving, `H₀ = 802`). -/
theorem flag_ellipsoid_threshold_thirteen :
    1 ≤ ((extSieveLcm 13 primesThirteen : ℚ) ^ 2) * (((802 : ℚ) * flagK 13) ^ 13) := by
  rw [extSieveLcm_primesThirteen]
  unfold modulusThirteen
  native_decide

/-- Ready-to-use `k = 14` (`n = 13`) sharded assembler for `primesThirteen`. -/
theorem posInt_thirteen_of_primeDivs
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesThirteen, ∀ v : Fin 13 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 13 ((1 : ℝ) / ((13 : ℕ) + 1)) :=
  posInt_of_primeDivs (n := 13) (H₀ := 802) (by omega)
    (flagC_pos_all (by omega)) (by norm_num) primesThirteen hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_thirteen hprev hv_pos hprim hce)
    flag_ellipsoid_threshold_thirteen

/-! ### Certified `k = 15` (`n = 14`, `H₀ = 961`) greedy `p > n+1` threshold list for `k = 15` (`n = 14`, `H₀ = 961`); emptiness not yet certified -/

/-- greedy `p > n+1` threshold list for `k = 15` (`n = 14`, `H₀ = 961`); emptiness not yet certified -/
def primesFourteen : List ℕ :=
  [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 
    103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 
    191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 
    277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 
    379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439]

/-- Exact modulus `baseLcm 14 * ∏ primesFourteen`. -/
def modulusFourteen : ℕ :=
  360360 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 *
    79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 *
    151 * 157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 *
    229 * 233 * 239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 *
    311 * 313 * 317 * 331 * 337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 *
    397 * 401 * 409 * 419 * 421 * 431 * 433 * 439

theorem extSieveLcm_primesFourteen :
    extSieveLcm 14 primesFourteen = modulusFourteen := by
  unfold extSieveLcm primesFourteen modulusFourteen
  rw [baseLcm_fourteen]
  native_decide

set_option maxHeartbeats 4000000 in
/-- Threshold certificate for `k = 15` (`n = 14` moving, `H₀ = 961`). -/
theorem flag_ellipsoid_threshold_fourteen :
    1 ≤ ((extSieveLcm 14 primesFourteen : ℚ) ^ 2) * (((961 : ℚ) * flagK 14) ^ 14) := by
  rw [extSieveLcm_primesFourteen]
  unfold modulusFourteen
  native_decide

/-- Ready-to-use `k = 15` (`n = 14`) sharded assembler for `primesFourteen`. -/
theorem posInt_fourteen_of_primeDivs
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesFourteen, ∀ v : Fin 14 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 14 ((1 : ℝ) / ((14 : ℕ) + 1)) :=
  posInt_of_primeDivs (n := 14) (H₀ := 961) (by omega)
    (flagC_pos_all (by omega)) (by norm_num) primesFourteen hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_fourteen hprev hv_pos hprim hce)
    flag_ellipsoid_threshold_fourteen

/-! ### Certified `k = 16` (`n = 15`, `H₀ = 1133`) greedy `p > n+1` threshold list for `k = 16` (`n = 15`, `H₀ = 1133`); emptiness not yet certified -/

/-- greedy `p > n+1` threshold list for `k = 16` (`n = 15`, `H₀ = 1133`); emptiness not yet certified -/
def primesFifteen : List ℕ :=
  [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 
    103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 
    191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 
    277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 
    379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 
    467, 479, 487, 491, 499, 503, 509, 521]

/-- Exact modulus `baseLcm 15 * ∏ primesFifteen`. -/
def modulusFifteen : ℕ :=
  720720 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 *
    79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 *
    151 * 157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 *
    229 * 233 * 239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 *
    311 * 313 * 317 * 331 * 337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 *
    397 * 401 * 409 * 419 * 421 * 431 * 433 * 439 * 443 * 449 * 457 * 461 * 463 * 467 *
    479 * 487 * 491 * 499 * 503 * 509 * 521

theorem extSieveLcm_primesFifteen :
    extSieveLcm 15 primesFifteen = modulusFifteen := by
  unfold extSieveLcm primesFifteen modulusFifteen
  rw [baseLcm_fifteen]
  native_decide

set_option maxHeartbeats 4000000 in
/-- Threshold certificate for `k = 16` (`n = 15` moving, `H₀ = 1133`). -/
theorem flag_ellipsoid_threshold_fifteen :
    1 ≤ ((extSieveLcm 15 primesFifteen : ℚ) ^ 2) * (((1133 : ℚ) * flagK 15) ^ 15) := by
  rw [extSieveLcm_primesFifteen]
  unfold modulusFifteen
  native_decide

/-- Ready-to-use `k = 16` (`n = 15`) sharded assembler for `primesFifteen`. -/
theorem posInt_fifteen_of_primeDivs
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesFifteen, ∀ v : Fin 15 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 15 ((1 : ℝ) / ((15 : ℕ) + 1)) :=
  posInt_of_primeDivs (n := 15) (H₀ := 1133) (by omega)
    (flagC_pos_all (by omega)) (by norm_num) primesFifteen hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_fifteen hprev hv_pos hprim hce)
    flag_ellipsoid_threshold_fifteen

/-! ### Certified `k = 17` (`n = 16`, `H₀ = 1320`) greedy `p > n+1` threshold list for `k = 17` (`n = 16`, `H₀ = 1320`); emptiness not yet certified -/

/-- greedy `p > n+1` threshold list for `k = 17` (`n = 16`, `H₀ = 1320`); emptiness not yet certified -/
def primesSixteen : List ℕ :=
  [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 
    107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 
    193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 
    281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 
    383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 
    479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 
    593, 599, 601, 607, 613, 617]

/-- Exact modulus `baseLcm 16 * ∏ primesSixteen`. -/
def modulusSixteen : ℕ :=
  12252240 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 *
    83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 * 151 *
    157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 *
    233 * 239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 * 311 *
    313 * 317 * 331 * 337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 * 397 *
    401 * 409 * 419 * 421 * 431 * 433 * 439 * 443 * 449 * 457 * 461 * 463 * 467 * 479 *
    487 * 491 * 499 * 503 * 509 * 521 * 523 * 541 * 547 * 557 * 563 * 569 * 571 * 577 *
    587 * 593 * 599 * 601 * 607 * 613 * 617

theorem extSieveLcm_primesSixteen :
    extSieveLcm 16 primesSixteen = modulusSixteen := by
  unfold extSieveLcm primesSixteen modulusSixteen
  rw [baseLcm_sixteen]
  native_decide

set_option maxHeartbeats 4000000 in
/-- Threshold certificate for `k = 17` (`n = 16` moving, `H₀ = 1320`). -/
theorem flag_ellipsoid_threshold_sixteen :
    1 ≤ ((extSieveLcm 16 primesSixteen : ℚ) ^ 2) * (((1320 : ℚ) * flagK 16) ^ 16) := by
  rw [extSieveLcm_primesSixteen]
  unfold modulusSixteen
  native_decide

/-- Ready-to-use `k = 17` (`n = 16`) sharded assembler for `primesSixteen`. -/
theorem posInt_sixteen_of_primeDivs
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesSixteen, ∀ v : Fin 16 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 16 ((1 : ℝ) / ((16 : ℕ) + 1)) :=
  posInt_of_primeDivs (n := 16) (H₀ := 1320) (by omega)
    (flagC_pos_all (by omega)) (by norm_num) primesSixteen hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_sixteen hprev hv_pos hprim hce)
    flag_ellipsoid_threshold_sixteen

/-! ### Certified `k = 18` (`n = 17`, `H₀ = 1522`) greedy `p > n+1` threshold list for `k = 18` (`n = 17`, `H₀ = 1522`); emptiness not yet certified -/

/-- greedy `p > n+1` threshold list for `k = 18` (`n = 17`, `H₀ = 1522`); emptiness not yet certified -/
def primesSeventeen : List ℕ :=
  [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 
    107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 
    193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 
    281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 
    383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 
    479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 
    593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 
    683, 691, 701, 709, 719]

/-- Exact modulus `baseLcm 17 * ∏ primesSeventeen`. -/
def modulusSeventeen : ℕ :=
  12252240 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 *
    83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 * 151 *
    157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 *
    233 * 239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 * 311 *
    313 * 317 * 331 * 337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 * 397 *
    401 * 409 * 419 * 421 * 431 * 433 * 439 * 443 * 449 * 457 * 461 * 463 * 467 * 479 *
    487 * 491 * 499 * 503 * 509 * 521 * 523 * 541 * 547 * 557 * 563 * 569 * 571 * 577 *
    587 * 593 * 599 * 601 * 607 * 613 * 617 * 619 * 631 * 641 * 643 * 647 * 653 * 659 *
    661 * 673 * 677 * 683 * 691 * 701 * 709 * 719

theorem extSieveLcm_primesSeventeen :
    extSieveLcm 17 primesSeventeen = modulusSeventeen := by
  unfold extSieveLcm primesSeventeen modulusSeventeen
  rw [baseLcm_seventeen]
  native_decide

set_option maxHeartbeats 4000000 in
/-- Threshold certificate for `k = 18` (`n = 17` moving, `H₀ = 1522`). -/
theorem flag_ellipsoid_threshold_seventeen :
    1 ≤ ((extSieveLcm 17 primesSeventeen : ℚ) ^ 2) * (((1522 : ℚ) * flagK 17) ^ 17) := by
  rw [extSieveLcm_primesSeventeen]
  unfold modulusSeventeen
  native_decide

/-- Ready-to-use `k = 18` (`n = 17`) sharded assembler for `primesSeventeen`. -/
theorem posInt_seventeen_of_primeDivs
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesSeventeen, ∀ v : Fin 17 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / ((17 : ℕ) + 1)) :=
  posInt_of_primeDivs (n := 17) (H₀ := 1522) (by omega)
    (flagC_pos_all (by omega)) (by norm_num) primesSeventeen hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_seventeen hprev hv_pos hprim hce)
    flag_ellipsoid_threshold_seventeen

/-! ### Certified `k = 19` (`n = 18`, `H₀ = 1739`) greedy `p > n+1` threshold list for `k = 19` (`n = 18`, `H₀ = 1739`); emptiness not yet certified -/

/-- greedy `p > n+1` threshold list for `k = 19` (`n = 18`, `H₀ = 1739`); emptiness not yet certified -/
def primesEighteen : List ℕ :=
  [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 
    109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 
    197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 
    389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 
    487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 
    599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 
    691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 
    811, 821, 823, 827]

/-- Exact modulus `baseLcm 18 * ∏ primesEighteen`. -/
def modulusEighteen : ℕ :=
  232792560 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 *
    89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 * 151 * 157 *
    163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 * 233 *
    239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 * 311 * 313 *
    317 * 331 * 337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 * 397 * 401 *
    409 * 419 * 421 * 431 * 433 * 439 * 443 * 449 * 457 * 461 * 463 * 467 * 479 * 487 *
    491 * 499 * 503 * 509 * 521 * 523 * 541 * 547 * 557 * 563 * 569 * 571 * 577 * 587 *
    593 * 599 * 601 * 607 * 613 * 617 * 619 * 631 * 641 * 643 * 647 * 653 * 659 * 661 *
    673 * 677 * 683 * 691 * 701 * 709 * 719 * 727 * 733 * 739 * 743 * 751 * 757 * 761 *
    769 * 773 * 787 * 797 * 809 * 811 * 821 * 823 * 827

theorem extSieveLcm_primesEighteen :
    extSieveLcm 18 primesEighteen = modulusEighteen := by
  unfold extSieveLcm primesEighteen modulusEighteen
  rw [baseLcm_eighteen]
  native_decide

set_option maxHeartbeats 4000000 in
/-- Threshold certificate for `k = 19` (`n = 18` moving, `H₀ = 1739`). -/
theorem flag_ellipsoid_threshold_eighteen :
    1 ≤ ((extSieveLcm 18 primesEighteen : ℚ) ^ 2) * (((1739 : ℚ) * flagK 18) ^ 18) := by
  rw [extSieveLcm_primesEighteen]
  unfold modulusEighteen
  native_decide

/-- Ready-to-use `k = 19` (`n = 18`) sharded assembler for `primesEighteen`.
For primes `p ≥ 331`, fill `hdiv` with `dvd_speedProd_nineteen_of_tight_stage`
(idea B: stage-1 survivors in the tight orbit ⇒ skip the `19^{17}` lift). -/
theorem posInt_eighteen_of_primeDivs
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesEighteen, ∀ v : Fin 18 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / ((18 : ℕ) + 1)) :=
  posInt_of_primeDivs (n := 18) (H₀ := 1739) (by omega)
    (flagC_pos_all (by omega)) (by norm_num) primesEighteen hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_eighteen hprev hv_pos hprim hce)
    flag_ellipsoid_threshold_eighteen

end LonelyRunner
