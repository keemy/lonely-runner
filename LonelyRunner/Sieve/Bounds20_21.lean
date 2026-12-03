module

public import LonelyRunner.Sieve.ExtAssembly
public import LonelyRunner.Sieve.ProductBoundExt
public import LonelyRunner.Sieve.ProductBoundExtHigh
public import LonelyRunner.Sieve.ZonotopeAssembly
public import LonelyRunner.Sieve.ZonotopeL4

@[expose] public section

/-!
# Speed-Product Bounds & Thresholds for `k = 20, 21` (`n = 19, 20`)

Extends the certified speed-adapted ellipsoid + `C1` bounds (`ProductBoundExtHigh`,
`ExtAssemblyHigh`) and unconditional `DualCap + 2D HKZ Voronoi` bounds (`ZonotopeAssembly`)
to `k = 20` (`n = 19`, `H₀ = 1971`) and `k = 21` (`n = 20`, `H₀ = 2217`) without modifying
any existing `.lean` file.

`flagC_ratio_le_21` (`ProductBoundExt`), `ellipsoid_speed_product_bound_dual_v2` and
`weighted_flag_bound_dual_v2_six_to_twentyone` (`ZonotopeL4`) already cover `n ≤ 21`.
All numerical certificates (`pair_hbox_of_nat`, `pair_hat1_of_nat`, `extSieveLcm_*`,
`flag_ellipsoid_threshold_*`, `flag_dual_v2_threshold_*`) use pure kernel `decide`
(zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

namespace LonelyRunner

open scoped BigOperators

/-! ### Section 1: `baseLcm` Evaluations & Pure-Kernel `flagKQP` Helper -/

theorem baseLcm_nineteen : baseLcm 19 = 232792560 := by
  unfold baseLcm
  have hset : Finset.Icc 2 20 =
      {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20} := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hset]; decide

theorem baseLcm_twenty : baseLcm 20 = 232792560 := by
  unfold baseLcm
  have hset : Finset.Icc 2 21 =
      {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21} := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hset]; decide

/-- Exact reduced `QPair` value of `flagK n = ∏ r : Fin (n - 1), flagC n r.1`. -/
def flagKQP (n : ℕ) : QPair :=
  let rec go (k : ℕ) (acc : QPair) : QPair :=
    match k with
    | 0 => acc
    | m + 1 => go m (QPair.reduce (QPair.mul acc (QPair.flagCQP n m)))
  go (n - 1) (QPair.ofNat 1)

theorem flagKQP_go_valid {n : ℕ} (k : ℕ) (hk : k ≤ n - 1) (hn : 1 ≤ n)
    {acc : QPair} (hacc : acc.valid) :
    (flagKQP.go n k acc).valid := by
  induction k generalizing acc with
  | zero => exact hacc
  | succ m ih =>
    unfold flagKQP.go
    exact ih (by omega) (QPair.reduce_valid (QPair.mul_valid hacc (QPair.flagCQP_valid (by omega))))

theorem toRat_flagKQP_go {n : ℕ} (k : ℕ) (hk : k ≤ n - 1) (hn : 1 ≤ n)
    {acc : QPair} (hacc : acc.valid) :
    (flagKQP.go n k acc).toRat = acc.toRat * ∏ i : Fin k, flagC n i.1 := by
  induction k generalizing acc with
  | zero => simp [flagKQP.go]
  | succ m ih =>
    unfold flagKQP.go
    have hstep := QPair.mul_valid hacc (QPair.flagCQP_valid (n := n) (r := m) (by omega))
    rw [ih (by omega) (QPair.reduce_valid hstep), QPair.toRat_reduce hstep,
      QPair.toRat_mul, QPair.toRat_flagCQP (n := n) (r := m) (by omega), Fin.prod_univ_castSucc]
    simp [mul_assoc, mul_comm, mul_left_comm]

theorem flagKQP_valid {n : ℕ} (hn : 1 ≤ n) : (flagKQP n).valid :=
  flagKQP_go_valid (n - 1) le_rfl hn (QPair.ofNat_valid 1)

theorem toRat_flagKQP {n : ℕ} (hn : 1 ≤ n) : (flagKQP n).toRat = flagK n := by
  unfold flagKQP flagK
  rw [toRat_flagKQP_go (n - 1) le_rfl hn (QPair.ofNat_valid 1), QPair.toRat_ofNat]; simp

/-! ### Section 2: Certified Bounds for `k = 20` (`n = 19`, `H₀ = 1971`) -/

theorem hmid_nineteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((23449921198539161225335842628111918 : ℚ) : ℝ) * x ^ (2 * 11 - 2 * 1) ≤
      (shapeQ x) ^ (19 * 11 - 1) := by
  exact mid_bound_of_brackets (A := 208) (B := 20) (r₁l := (47 / 831)) (r₁h := (25 / 442))
    (r₂l := (25 / 28)) (r₂h := (217 / 243)) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (47 / 831 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (47 / 831 : ℝ) ^ 2 := by norm_num
        suffices h : (47 / 831 : ℝ) ^ 2 *
            (-(2 * (208 : ℝ) - (20 : ℝ)) * x ^ 2 + 2 * ((208 : ℝ) - (20 : ℝ)) * x - (20 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (47 / 831 : ℝ) ^ 2 *
            (-(2 * (208 : ℝ) - (20 : ℝ)) * x ^ 2 + 2 * ((208 : ℝ) - (20 : ℝ)) * x - (20 : ℝ)) =
            -((20 : ℝ) * ((47 / 831 : ℝ) - x) ^ 2 +
              (15568 / 831 : ℝ) * x * ((47 / 831 : ℝ) - x) +
              (184 / 230187 : ℝ) * x ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (20 : ℝ) * ((47 / 831 : ℝ) - x) ^ 2 +
              (15568 / 831 : ℝ) * x * ((47 / 831 : ℝ) - x) +
              (184 / 230187 : ℝ) * x ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (25 / 442 : ℝ) := by linarith
        have hb : 0 ≤ (25 / 28 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((25 / 28 : ℝ) - (25 / 442 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((25 / 28 : ℝ) - (25 / 442 : ℝ)) ^ 2 *
            (-(2 * (208 : ℝ) - (20 : ℝ)) * x ^ 2 + 2 * ((208 : ℝ) - (20 : ℝ)) * x - (20 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((25 / 28 : ℝ) - (25 / 442 : ℝ)) ^ 2 *
            (-(2 * (208 : ℝ) - (20 : ℝ)) * x ^ 2 + 2 * ((208 : ℝ) - (20 : ℝ)) * x - (20 : ℝ)) =
            (5 / 48841 : ℝ) * ((25 / 28 : ℝ) - x) ^ 2 +
              (428495 / 1547 : ℝ) * (x - (25 / 442 : ℝ)) * ((25 / 28 : ℝ) - x) +
              (5 / 196 : ℝ) * (x - (25 / 442 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (217 / 243 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (217 / 243 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (217 / 243 : ℝ)) ^ 2 *
            (-(2 * (208 : ℝ) - (20 : ℝ)) * x ^ 2 + 2 * ((208 : ℝ) - (20 : ℝ)) * x - (20 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (217 / 243 : ℝ)) ^ 2 *
            (-(2 * (208 : ℝ) - (20 : ℝ)) * x ^ 2 + 2 * ((208 : ℝ) - (20 : ℝ)) * x - (20 : ℝ)) =
            -((152 / 6561 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (8624 / 243 : ℝ) * (x - (217 / 243 : ℝ)) * ((1 : ℝ) - x) +
              (40 : ℝ) * (x - (217 / 243 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (152 / 6561 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (8624 / 243 : ℝ) * (x - (217 / 243 : ℝ)) * ((1 : ℝ) - x) +
              (40 : ℝ) * (x - (217 / 243 : ℝ)) ^ 2 by positivity])
    (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

theorem hpair_nineteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((250082840629642487284285914985192934044704839838404907356025215560570520851743635 : ℚ) : ℝ) *
        x ^ (4 * 11 - 2 * 4) * ((19 : ℝ) - 2 * x) ^ (2 * 11 * (19 - 1)) ≤
      (shapeQ x) ^ (19 * 11 - 4) * ((19 : ℝ) ^ 2 - 2 * (19 : ℝ) * x - x ^ 2) ^ (19 * 11) := by
  exact pair_bound_of_brackets (n := 19) (M := 209) (Ap := 205) (Bp := 36) (Cp := 396)
    (z₁l := (44 / 391)) (z₁h := (79 / 702)) (z₂l := (536 / 591)) (z₂h := (39 / 43))
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (44 / 391 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (44 / 391 : ℝ) ^ 5 := by norm_num
        suffices h : (44 / 391 : ℝ) ^ 5 * pairDerivPoly 19 209 205 36 396 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (44 / 391 : ℝ) ^ 5 * pairDerivPoly 19 209 205 36 396 x =
            -((246924 : ℝ) * ((44 / 391 : ℝ) - x) ^ 5 +
              (372501460 / 391 : ℝ) * x * ((44 / 391 : ℝ) - x) ^ 4 +
              (12383985528 / 8993 : ℝ) * x ^ 2 * ((44 / 391 : ℝ) - x) ^ 3 +
              (52828766893480 / 59776471 : ℝ) * x ^ 3 * ((44 / 391 : ℝ) - x) ^ 2 +
              (4966020320750012 / 23372600161 : ℝ) * x ^ 4 * ((44 / 391 : ℝ) - x) +
              (38926420064580 / 9138686662951 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (246924 : ℝ) * ((44 / 391 : ℝ) - x) ^ 5 +
              (372501460 / 391 : ℝ) * x * ((44 / 391 : ℝ) - x) ^ 4 +
              (12383985528 / 8993 : ℝ) * x ^ 2 * ((44 / 391 : ℝ) - x) ^ 3 +
              (52828766893480 / 59776471 : ℝ) * x ^ 3 * ((44 / 391 : ℝ) - x) ^ 2 +
              (4966020320750012 / 23372600161 : ℝ) * x ^ 4 * ((44 / 391 : ℝ) - x) +
              (38926420064580 / 9138686662951 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (79 / 702 : ℝ) := by linarith
        have hb : 0 ≤ (536 / 591 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((536 / 591 : ℝ) - (79 / 702 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((536 / 591 : ℝ) - (79 / 702 : ℝ)) ^ 5 * pairDerivPoly 19 209 205 36 396 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((536 / 591 : ℝ) - (79 / 702 : ℝ)) ^ 5 * pairDerivPoly 19 209 205 36 396 x =
            (6200291062669 / 2367843878556 : ℝ) * ((536 / 591 : ℝ) - x) ^ 5 +
              (4484522540061711080 / 2990161820997 : ℝ) * (x - (79 / 702 : ℝ)) * ((536 / 591 : ℝ) - x) ^ 4 +
              (43381980967216861819 / 10069433824554 : ℝ) * (x - (79 / 702 : ℝ)) ^ 2 * ((536 / 591 : ℝ) - x) ^ 3 +
              (11633975252445714359 / 2825752796919 : ℝ) * (x - (79 / 702 : ℝ)) ^ 3 * ((536 / 591 : ℝ) - x) ^ 2 +
              (18682520407264990058 / 14273674384437 : ℝ) * (x - (79 / 702 : ℝ)) ^ 4 * ((536 / 591 : ℝ) - x) +
              (775551484150820 / 24033451741317 : ℝ) * (x - (79 / 702 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (39 / 43 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (39 / 43 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (39 / 43 : ℝ)) ^ 5 * pairDerivPoly 19 209 205 36 396 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (39 / 43 : ℝ)) ^ 5 * pairDerivPoly 19 209 205 36 396 x =
            -((4786476000 / 147008443 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (524528523776 / 3418801 : ℝ) * (x - (39 / 43 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (49986359872 / 79507 : ℝ) * (x - (39 / 43 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (1785364352 / 1849 : ℝ) * (x - (39 / 43 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (658592 : ℝ) * (x - (39 / 43 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (168320 : ℝ) * (x - (39 / 43 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (4786476000 / 147008443 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (524528523776 / 3418801 : ℝ) * (x - (39 / 43 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (49986359872 / 79507 : ℝ) * (x - (39 / 43 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (1785364352 / 1849 : ℝ) * (x - (39 / 43 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (658592 : ℝ) * (x - (39 / 43 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (168320 : ℝ) * (x - (39 / 43 : ℝ)) ^ 5 by positivity])
    (pair_hbox_of_nat 19 209 205 36 396
      250082840629642487284285914985192934044704839838404907356025215560570520851743635
      44 391 79 702 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (pair_hbox_of_nat 19 209 205 36 396
      250082840629642487284285914985192934044704839838404907356025215560570520851743635
      536 591 39 43 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (pair_hat1_of_nat (n := 19) (by omega) (by decide))

/-- **Sharp Speed-Adapted Ellipsoid + `C1` Bound for `n = 19` (`k = 20` runners, `H₀ = 1971`):**
`(speedProd v : ℚ) ^ 2 * (1971 * flagK 19) ^ 19 < 1`. -/
theorem ellipsoid_speed_product_bound_nineteen
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 19 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((1971 : ℚ) * flagK 19) ^ 19) < 1 := by
  refine ellipsoid_speed_product_bound (K := 11) (p₁ := 189) (p₂ := 4) (pm := 1)
    (Cm := 23449921198539161225335842628111918) (Cp := 250082840629642487284285914985192934044704839838404907356025215560570520851743635) (H₀ := 1971)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) hmid_nineteen hpair_nineteen (by norm_num)
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega)) hv_pos hprim hce

/-- **Unconditional `DualCap + 2D HKZ Voronoi` Bound for `n = 19` (`k = 20`, `H₀ = 1971`):**
`(speedProd v : ℚ) ^ 2 * (1971 * flagKDual 19) ^ 19 < 1`. -/
theorem ellipsoid_speed_product_bound_dual_v2_nineteen
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 19 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((1971 : ℚ) * flagKDual 19) ^ 19) < 1 := by
  refine ellipsoid_speed_product_bound_dual_v2 (by omega) (by omega) (K := 11) (p₁ := 189) (p₂ := 4) (pm := 1)
    (Cm := 23449921198539161225335842628111918) (Cp := 250082840629642487284285914985192934044704839838404907356025215560570520851743635) (H₀ := 1971)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) hmid_nineteen hpair_nineteen (by norm_num)
    hprev hv_pos hprim hce

/-- Greedy `p > n+1` threshold list for `k = 20` (`n = 19`, `H₀ = 1971`, Euclidean `log B = 910.72`):
`153` primes `[23..947]`, `ln D = 911.23`, margin `+0.52` nats. -/
def primesNineteen : List ℕ :=
  [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 
    109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 
    199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 
    307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 
    409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 
    509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 
    619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 
    739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 
    857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947]

/-- Exact modulus `baseLcm 19 * ∏ primesNineteen`. -/
def modulusNineteen : ℕ :=
  232792560 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 *
    89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 * 151 * 157 *
    163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 * 233 *
    239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 * 311 * 313 *
    317 * 331 * 337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 * 397 * 401 *
    409 * 419 * 421 * 431 * 433 * 439 * 443 * 449 * 457 * 461 * 463 * 467 * 479 * 487 *
    491 * 499 * 503 * 509 * 521 * 523 * 541 * 547 * 557 * 563 * 569 * 571 * 577 * 587 *
    593 * 599 * 601 * 607 * 613 * 617 * 619 * 631 * 641 * 643 * 647 * 653 * 659 * 661 *
    673 * 677 * 683 * 691 * 701 * 709 * 719 * 727 * 733 * 739 * 743 * 751 * 757 * 761 *
    769 * 773 * 787 * 797 * 809 * 811 * 821 * 823 * 827 * 829 * 839 * 853 * 857 * 859 *
    863 * 877 * 881 * 883 * 887 * 907 * 911 * 919 * 929 * 937 * 941 * 947

theorem extSieveLcm_primesNineteen :
    extSieveLcm 19 primesNineteen = modulusNineteen := by
  unfold extSieveLcm primesNineteen modulusNineteen
  rw [baseLcm_nineteen]
  decide

/-- Pure-kernel threshold certificate for `k = 20` (`n = 19` moving, `H₀ = 1971`, Euclidean). -/
theorem flag_ellipsoid_threshold_nineteen :
    1 ≤ ((extSieveLcm 19 primesNineteen : ℚ) ^ 2) * (((1971 : ℚ) * flagK 19) ^ 19) := by
  rw [extSieveLcm_primesNineteen]
  refine threshold_of_qpair
    (cQP := QPair.powNat (QPair.reduce (QPair.mul (QPair.ofNat 1971) (flagKQP 19))) 19)
    (QPair.powNat_valid (QPair.reduce_valid (QPair.mul_valid (QPair.ofNat_valid 1971) (flagKQP_valid (by omega)))) 19)
    ?_ (by decide)
  rw [QPair.toRat_powNat, QPair.toRat_reduce (QPair.mul_valid (QPair.ofNat_valid 1971) (flagKQP_valid (by omega))),
    QPair.toRat_mul, QPair.toRat_ofNat, toRat_flagKQP (by omega)]; push_cast; rfl

/-- Ready-to-use `k = 20` (`n = 19`) sharded assembler for `primesNineteen`. -/
theorem posInt_nineteen_of_primeDivs
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesNineteen, ∀ v : Fin 19 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / ((19 : ℕ) + 1)) :=
  posInt_of_primeDivs (n := 19) (H₀ := 1971) (by omega)
    (flagC_pos_all (by omega)) (by norm_num) primesNineteen hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_nineteen hprev hv_pos hprim hce)
    flag_ellipsoid_threshold_nineteen

/-- `DualCap + 2D-Voronoi` greedy list for `k = 20` (`n = 19`, `H₀ = 1971`, `log B = 907.94`):
same `153` primes `[23..947]` as `primesNineteen` (margin rises to `+3.30` nats). -/
abbrev primesNineteenDual : List ℕ := primesNineteen

theorem flag_dual_v2_threshold_nineteen :
    1 ≤ ((extSieveLcm 19 primesNineteenDual : ℚ) ^ 2) * (((1971 : ℚ) * flagKDual 19) ^ 19) := by
  change 1 ≤ ((extSieveLcm 19 primesNineteen : ℚ) ^ 2) * (((1971 : ℚ) * flagKDual 19) ^ 19)
  rw [extSieveLcm_primesNineteen]
  refine threshold_of_qpair
    (cQP := QPair.powNat (QPair.reduce (QPair.mul (QPair.ofNat 1971) (flagKDualQP 19))) 19)
    (QPair.powNat_valid (QPair.reduce_valid (QPair.mul_valid (QPair.ofNat_valid 1971) (flagKDualQP_valid (by omega)))) 19)
    ?_ (by decide)
  rw [QPair.toRat_powNat, QPair.toRat_reduce (QPair.mul_valid (QPair.ofNat_valid 1971) (flagKDualQP_valid (by omega))),
    QPair.toRat_mul, QPair.toRat_ofNat, toRat_flagKDualQP (by omega)]; push_cast; rfl

/-- Ready-to-use `k = 20` (`n = 19`) `DualCap + 2D-Voronoi` sharded assembler for `primesNineteenDual`. -/
theorem posInt_nineteen_dual_v2_of_primeDivs
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesNineteenDual, ∀ v : Fin 19 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / ((19 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 19) (C := ((1971 : ℚ) * flagKDual 19) ^ 19) (by omega)
    (pow_nonneg (mul_nonneg (by norm_num) (le_of_lt (flagKDual_pos_of_check (checkDualV2Hyps_six_to_twentyone 19 (by omega) (by omega))))) 19)
    primesNineteenDual hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_dual_v2_nineteen hprev hv_pos hprim hce)
    flag_dual_v2_threshold_nineteen

/-! ### Section 3: Certified Bounds for `k = 21` (`n = 20`, `H₀ = 2217`) -/

theorem hmid_twenty : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((71552146828456611214004828941703035 : ℚ) : ℝ) * x ^ (2 * 11 - 2 * 1) ≤
      (shapeQ x) ^ (20 * 11 - 1) := by
  exact mid_bound_of_brackets (A := 219) (B := 20) (r₁l := (33 / 620)) (r₁h := (47 / 883))
    (r₂l := (44 / 49)) (r₂h := (9 / 10)) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (33 / 620 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (33 / 620 : ℝ) ^ 2 := by norm_num
        suffices h : (33 / 620 : ℝ) ^ 2 *
            (-(2 * (219 : ℝ) - (20 : ℝ)) * x ^ 2 + 2 * ((219 : ℝ) - (20 : ℝ)) * x - (20 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (33 / 620 : ℝ) ^ 2 *
            (-(2 * (219 : ℝ) - (20 : ℝ)) * x ^ 2 + 2 * ((219 : ℝ) - (20 : ℝ)) * x - (20 : ℝ)) =
            -((20 : ℝ) * ((33 / 620 : ℝ) - x) ^ 2 +
              (5833 / 310 : ℝ) * x * ((33 / 620 : ℝ) - x) +
              (61 / 192200 : ℝ) * x ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (20 : ℝ) * ((33 / 620 : ℝ) - x) ^ 2 +
              (5833 / 310 : ℝ) * x * ((33 / 620 : ℝ) - x) +
              (61 / 192200 : ℝ) * x ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (47 / 883 : ℝ) := by linarith
        have hb : 0 ≤ (44 / 49 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((44 / 49 : ℝ) - (47 / 883 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((44 / 49 : ℝ) - (47 / 883 : ℝ)) ^ 2 *
            (-(2 * (219 : ℝ) - (20 : ℝ)) * x ^ 2 + 2 * ((219 : ℝ) - (20 : ℝ)) * x - (20 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((44 / 49 : ℝ) - (47 / 883 : ℝ)) ^ 2 *
            (-(2 * (219 : ℝ) - (20 : ℝ)) * x ^ 2 + 2 * ((219 : ℝ) - (20 : ℝ)) * x - (20 : ℝ)) =
            (256 / 779689 : ℝ) * ((44 / 49 : ℝ) - x) ^ 2 +
              (12920162 / 43267 : ℝ) * (x - (47 / 883 : ℝ)) * ((44 / 49 : ℝ) - x) +
              (820 / 2401 : ℝ) * (x - (47 / 883 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (9 / 10 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (9 / 10 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (9 / 10 : ℝ)) ^ 2 *
            (-(2 * (219 : ℝ) - (20 : ℝ)) * x ^ 2 + 2 * ((219 : ℝ) - (20 : ℝ)) * x - (20 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (9 / 10 : ℝ)) ^ 2 *
            (-(2 * (219 : ℝ) - (20 : ℝ)) * x ^ 2 + 2 * ((219 : ℝ) - (20 : ℝ)) * x - (20 : ℝ)) =
            -((19 / 50 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (181 / 5 : ℝ) * (x - (9 / 10 : ℝ)) * ((1 : ℝ) - x) +
              (40 : ℝ) * (x - (9 / 10 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (19 / 50 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (181 / 5 : ℝ) * (x - (9 / 10 : ℝ)) * ((1 : ℝ) - x) +
              (40 : ℝ) * (x - (9 / 10 : ℝ)) ^ 2 by positivity])
    (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

theorem hpair_twenty : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((6132045515325644423707348761115537129248306316993786485460746329663822420858234489 : ℚ) : ℝ) *
        x ^ (4 * 11 - 2 * 4) * ((20 : ℝ) - 2 * x) ^ (2 * 11 * (20 - 1)) ≤
      (shapeQ x) ^ (20 * 11 - 4) * ((20 : ℝ) ^ 2 - 2 * (20 : ℝ) * x - x ^ 2) ^ (20 * 11) := by
  exact pair_bound_of_brackets (n := 20) (M := 220) (Ap := 216) (Bp := 36) (Cp := 418)
    (z₁l := (89 / 846)) (z₁h := (91 / 865)) (z₂l := (21 / 23)) (z₂h := (53 / 58))
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (89 / 846 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (89 / 846 : ℝ) ^ 5 := by norm_num
        suffices h : (89 / 846 : ℝ) ^ 5 * pairDerivPoly 20 220 216 36 418 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (89 / 846 : ℝ) ^ 5 * pairDerivPoly 20 220 216 36 418 x =
            -((288000 : ℝ) * ((89 / 846 : ℝ) - x) ^ 5 +
              (52372000 / 47 : ℝ) * x * ((89 / 846 : ℝ) - x) ^ 4 +
              (289045079500 / 178929 : ℝ) * x ^ 2 * ((89 / 846 : ℝ) - x) ^ 3 +
              (52473519730021 / 50457978 : ℝ) * x ^ 3 * ((89 / 846 : ℝ) - x) ^ 2 +
              (16060811151095447 / 64031174082 : ℝ) * x ^ 4 * ((89 / 846 : ℝ) - x) +
              (315483129931057 / 108340746546744 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (288000 : ℝ) * ((89 / 846 : ℝ) - x) ^ 5 +
              (52372000 / 47 : ℝ) * x * ((89 / 846 : ℝ) - x) ^ 4 +
              (289045079500 / 178929 : ℝ) * x ^ 2 * ((89 / 846 : ℝ) - x) ^ 3 +
              (52473519730021 / 50457978 : ℝ) * x ^ 3 * ((89 / 846 : ℝ) - x) ^ 2 +
              (16060811151095447 / 64031174082 : ℝ) * x ^ 4 * ((89 / 846 : ℝ) - x) +
              (315483129931057 / 108340746546744 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (91 / 865 : ℝ) := by linarith
        have hb : 0 ≤ (21 / 23 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((21 / 23 : ℝ) - (91 / 865 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((21 / 23 : ℝ) - (91 / 865 : ℝ)) ^ 5 * pairDerivPoly 20 220 216 36 418 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((21 / 23 : ℝ) - (91 / 865 : ℝ)) ^ 5 * pairDerivPoly 20 220 216 36 418 x =
            (167551388342984 / 484262162790625 : ℝ) * ((21 / 23 : ℝ) - x) ^ 5 +
              (24799798013226344344 / 12876334964375 : ℝ) * (x - (91 / 865 : ℝ)) * ((21 / 23 : ℝ) - x) ^ 4 +
              (1897491555281939664 / 342376536625 : ℝ) * (x - (91 / 865 : ℝ)) ^ 2 * ((21 / 23 : ℝ) - x) ^ 3 +
              (48309598389821488 / 9103653575 : ℝ) * (x - (91 / 865 : ℝ)) ^ 3 * ((21 / 23 : ℝ) - x) ^ 2 +
              (81884809854408 / 48412493 : ℝ) * (x - (91 / 865 : ℝ)) ^ 4 * ((21 / 23 : ℝ) - x) +
              (3961340856 / 6436343 : ℝ) * (x - (91 / 865 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (53 / 58 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (53 / 58 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (53 / 58 : ℝ)) ^ 5 * pairDerivPoly 20 220 216 36 418 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (53 / 58 : ℝ)) ^ 5 * pairDerivPoly 20 220 216 36 418 x =
            -((156285224037 / 164089192 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (523996552175 / 2829124 : ℝ) * (x - (53 / 58 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (36479738245 / 48778 : ℝ) * (x - (53 / 58 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (960056855 / 841 : ℝ) * (x - (53 / 58 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (22492740 / 29 : ℝ) * (x - (53 / 58 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (197656 : ℝ) * (x - (53 / 58 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (156285224037 / 164089192 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (523996552175 / 2829124 : ℝ) * (x - (53 / 58 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (36479738245 / 48778 : ℝ) * (x - (53 / 58 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (960056855 / 841 : ℝ) * (x - (53 / 58 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (22492740 / 29 : ℝ) * (x - (53 / 58 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (197656 : ℝ) * (x - (53 / 58 : ℝ)) ^ 5 by positivity])
    (pair_hbox_of_nat 20 220 216 36 418
      6132045515325644423707348761115537129248306316993786485460746329663822420858234489
      89 846 91 865 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (pair_hbox_of_nat 20 220 216 36 418
      6132045515325644423707348761115537129248306316993786485460746329663822420858234489
      21 23 53 58 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (pair_hat1_of_nat (n := 20) (by omega) (by decide))

/-- **Sharp Speed-Adapted Ellipsoid + `C1` Bound for `n = 20` (`k = 21` runners, `H₀ = 2217`):**
`(speedProd v : ℚ) ^ 2 * (2217 * flagK 20) ^ 20 < 1`. -/
theorem ellipsoid_speed_product_bound_twenty
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 20 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((2217 : ℚ) * flagK 20) ^ 20) < 1 := by
  refine ellipsoid_speed_product_bound (K := 11) (p₁ := 199) (p₂ := 4) (pm := 1)
    (Cm := 71552146828456611214004828941703035) (Cp := 6132045515325644423707348761115537129248306316993786485460746329663822420858234489) (H₀ := 2217)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) hmid_twenty hpair_twenty (by norm_num)
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega)) hv_pos hprim hce

/-- **Unconditional `DualCap + 2D HKZ Voronoi` Bound for `n = 20` (`k = 21`, `H₀ = 2217`):**
`(speedProd v : ℚ) ^ 2 * (2217 * flagKDual 20) ^ 20 < 1`. -/
theorem ellipsoid_speed_product_bound_dual_v2_twenty
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 20 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((2217 : ℚ) * flagKDual 20) ^ 20) < 1 := by
  refine ellipsoid_speed_product_bound_dual_v2 (by omega) (by omega) (K := 11) (p₁ := 199) (p₂ := 4) (pm := 1)
    (Cm := 71552146828456611214004828941703035) (Cp := 6132045515325644423707348761115537129248306316993786485460746329663822420858234489) (H₀ := 2217)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) hmid_twenty hpair_twenty (by norm_num)
    hprev hv_pos hprim hce

/-- Greedy `p > n+1` threshold list for `k = 21` (`n = 20`, `H₀ = 2217`, Euclidean `log B = 1037.36`):
`172` primes `[23..1069]`, `ln D = 1042.76`, margin `+5.40` nats. -/
def primesTwenty : List ℕ :=
  [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 
    109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 
    199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 
    307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 
    409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 
    509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 
    619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 
    739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 
    857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 
    977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 
    1069]

/-- Exact modulus `baseLcm 20 * ∏ primesTwenty`. -/
def modulusTwenty : ℕ :=
  232792560 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 *
    89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 * 151 * 157 *
    163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 * 233 *
    239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 * 311 * 313 *
    317 * 331 * 337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 * 397 * 401 *
    409 * 419 * 421 * 431 * 433 * 439 * 443 * 449 * 457 * 461 * 463 * 467 * 479 * 487 *
    491 * 499 * 503 * 509 * 521 * 523 * 541 * 547 * 557 * 563 * 569 * 571 * 577 * 587 *
    593 * 599 * 601 * 607 * 613 * 617 * 619 * 631 * 641 * 643 * 647 * 653 * 659 * 661 *
    673 * 677 * 683 * 691 * 701 * 709 * 719 * 727 * 733 * 739 * 743 * 751 * 757 * 761 *
    769 * 773 * 787 * 797 * 809 * 811 * 821 * 823 * 827 * 829 * 839 * 853 * 857 * 859 *
    863 * 877 * 881 * 883 * 887 * 907 * 911 * 919 * 929 * 937 * 941 * 947 * 953 * 967 *
    971 * 977 * 983 * 991 * 997 * 1009 * 1013 * 1019 * 1021 * 1031 * 1033 * 1039 * 1049 *
    1051 * 1061 * 1063 * 1069

theorem extSieveLcm_primesTwenty :
    extSieveLcm 20 primesTwenty = modulusTwenty := by
  unfold extSieveLcm primesTwenty modulusTwenty
  rw [baseLcm_twenty]
  decide

/-- Pure-kernel threshold certificate for `k = 21` (`n = 20` moving, `H₀ = 2217`, Euclidean). -/
theorem flag_ellipsoid_threshold_twenty :
    1 ≤ ((extSieveLcm 20 primesTwenty : ℚ) ^ 2) * (((2217 : ℚ) * flagK 20) ^ 20) := by
  rw [extSieveLcm_primesTwenty]
  refine threshold_of_qpair
    (cQP := QPair.powNat (QPair.reduce (QPair.mul (QPair.ofNat 2217) (flagKQP 20))) 20)
    (QPair.powNat_valid (QPair.reduce_valid (QPair.mul_valid (QPair.ofNat_valid 2217) (flagKQP_valid (by omega)))) 20)
    ?_ (by decide)
  rw [QPair.toRat_powNat, QPair.toRat_reduce (QPair.mul_valid (QPair.ofNat_valid 2217) (flagKQP_valid (by omega))),
    QPair.toRat_mul, QPair.toRat_ofNat, toRat_flagKQP (by omega)]; push_cast; rfl

/-- Ready-to-use `k = 21` (`n = 20`) sharded assembler for `primesTwenty`. -/
theorem posInt_twenty_of_primeDivs
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesTwenty, ∀ v : Fin 20 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / ((20 : ℕ) + 1)) :=
  posInt_of_primeDivs (n := 20) (H₀ := 2217) (by omega)
    (flagC_pos_all (by omega)) (by norm_num) primesTwenty hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_twenty hprev hv_pos hprim hce)
    flag_ellipsoid_threshold_twenty

/-- Tightened `171`-prime greedy list for `k = 21` (`n = 20`, `H₀ = 2217`, `flagKDual 20`):
**drops `p = 1069`** (`log B: 1037.36 → 1034.45`, margin `+1.34` nats). -/
def primesTwentyDual : List ℕ :=
  [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 
    109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 
    199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 
    307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 
    409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 
    509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 
    619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 
    739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 
    857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 
    977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063]

/-- Exact modulus `baseLcm 20 * ∏ primesTwentyDual`. -/
def modulusTwentyDual : ℕ :=
  232792560 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 *
    89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 * 151 * 157 *
    163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 * 233 *
    239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 * 311 * 313 *
    317 * 331 * 337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 * 397 * 401 *
    409 * 419 * 421 * 431 * 433 * 439 * 443 * 449 * 457 * 461 * 463 * 467 * 479 * 487 *
    491 * 499 * 503 * 509 * 521 * 523 * 541 * 547 * 557 * 563 * 569 * 571 * 577 * 587 *
    593 * 599 * 601 * 607 * 613 * 617 * 619 * 631 * 641 * 643 * 647 * 653 * 659 * 661 *
    673 * 677 * 683 * 691 * 701 * 709 * 719 * 727 * 733 * 739 * 743 * 751 * 757 * 761 *
    769 * 773 * 787 * 797 * 809 * 811 * 821 * 823 * 827 * 829 * 839 * 853 * 857 * 859 *
    863 * 877 * 881 * 883 * 887 * 907 * 911 * 919 * 929 * 937 * 941 * 947 * 953 * 967 *
    971 * 977 * 983 * 991 * 997 * 1009 * 1013 * 1019 * 1021 * 1031 * 1033 * 1039 * 1049 *
    1051 * 1061 * 1063

theorem extSieveLcm_primesTwentyDual :
    extSieveLcm 20 primesTwentyDual = modulusTwentyDual := by
  unfold extSieveLcm primesTwentyDual modulusTwentyDual
  rw [baseLcm_twenty]
  decide

/-- Pure-kernel `DualCap + 2D-Voronoi` threshold certificate for `k = 21` (`n = 20`, `H₀ = 2217`). -/
theorem flag_dual_v2_threshold_twenty :
    1 ≤ ((extSieveLcm 20 primesTwentyDual : ℚ) ^ 2) * (((2217 : ℚ) * flagKDual 20) ^ 20) := by
  rw [extSieveLcm_primesTwentyDual]
  refine threshold_of_qpair
    (cQP := QPair.powNat (QPair.reduce (QPair.mul (QPair.ofNat 2217) (flagKDualQP 20))) 20)
    (QPair.powNat_valid (QPair.reduce_valid (QPair.mul_valid (QPair.ofNat_valid 2217) (flagKDualQP_valid (by omega)))) 20)
    ?_ (by decide)
  rw [QPair.toRat_powNat, QPair.toRat_reduce (QPair.mul_valid (QPair.ofNat_valid 2217) (flagKDualQP_valid (by omega))),
    QPair.toRat_mul, QPair.toRat_ofNat, toRat_flagKDualQP (by omega)]; push_cast; rfl

/-- Ready-to-use `k = 21` (`n = 20`) `DualCap + 2D-Voronoi` sharded assembler for `primesTwentyDual` (`171` primes, drops `1069`). -/
theorem posInt_twenty_dual_v2_of_primeDivs
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesTwentyDual, ∀ v : Fin 20 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / ((20 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 20) (C := ((2217 : ℚ) * flagKDual 20) ^ 20) (by omega)
    (pow_nonneg (mul_nonneg (by norm_num) (le_of_lt (flagKDual_pos_of_check (checkDualV2Hyps_six_to_twentyone 20 (by omega) (by omega))))) 20)
    primesTwentyDual hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_dual_v2_twenty hprev hv_pos hprim hce)
    flag_dual_v2_threshold_twenty

end LonelyRunner
