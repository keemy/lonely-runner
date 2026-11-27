module

public import LonelyRunner.Sieve.BaseDiv
public import LonelyRunner.Sieve.ProductBound

@[expose] public section

/-!
# Higher-`k` Speed-Product Bounds & Generic Flag Theory (`k = 9..19`)

Extends `LonelyRunner.Sieve.ProductBound` (without modifying it) with:
1. **Universal symbolic positivity** `flagC_pos_all`: `0 < flagC n r.1` for all `n ≥ 2`.
2. **Universal symbolic ratio bound** `flagC_ratio_le_21`: `(4/3) * flagC n r.1 ≤ flagC n (r.1 + 1)`
   for every `n ≤ 21` (`k ≤ 22` runners), proved in a single degree-6 simplex Bernstein identity
   (note: `4/3` first fails at `n = 26`).
3. **Certified speed-adapted ellipsoid + `C1` bounds** for `k = 10..14` runners:
   * `ellipsoid_speed_product_bound_nine` (`n = 9`, `k = 10`, `H₀ = 316`)
   * `ellipsoid_speed_product_bound_ten` (`n = 10`, `k = 11`, `H₀ = 416`)
   * `ellipsoid_speed_product_bound_eleven` (`n = 11`, `k = 12`, `H₀ = 530`)
   * `ellipsoid_speed_product_bound_twelve` (`n = 12`, `k = 13`, `H₀ = 659`)
   * `ellipsoid_speed_product_bound_thirteen` (`n = 13`, `k = 14`, `H₀ = 802`)
4. **`baseLcm` values for `n = 8..18` and certified prime thresholds**
   (`flag_ellipsoid_threshold_eight`: 18 primes `{17, 53, …, 179}`;
   `flag_ellipsoid_threshold_eight_uniform`: 18 primes `{53, …, 181}` for uniform `ℓ = 9`;
   `flag_ellipsoid_threshold_nine`: 26 primes `{53, …, 179}` for `k = 10`, `H₀ = 316`).
   Speed-adapted ellipsoid + `C1` bounds for `k = 15..19` live in `ProductBoundExtHigh`.
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Section 1: Universal Symbolic Positivity & Ratio Bounds for `flagC` -/

/-- Universal positivity: `0 < flagC n r.1` for every `n ≥ 2` and `r : Fin (n - 1)`. -/
theorem flagC_pos_all {n : ℕ} (hn : 2 ≤ n) (r : Fin (n - 1)) :
    0 < flagC n r.1 := by
  have hr_lt : r.1 < n - 1 := r.isLt
  unfold flagC flagB
  have hnq : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have hd1 : (0 : ℚ) < (n : ℚ) + 1 - ((r.1 : ℚ) + 1) := by
    have : (r.1 : ℚ) + 1 < (n : ℚ) := by exact_mod_cast (show r.1 + 1 < n by omega)
    linarith
  have hd0 : (0 : ℚ) < (n : ℚ) + 1 - (r.1 : ℚ) := by linarith
  have hlt : (2 * (r.1 : ℚ)) / (((n : ℚ) + 1) * ((n : ℚ) + 1 - (r.1 : ℚ))) <
      (2 * ((r.1 + 1 : ℕ) : ℚ)) / (((n : ℚ) + 1) * ((n : ℚ) + 1 - ((r.1 + 1 : ℕ) : ℚ))) := by
    push_cast
    rw [div_lt_div_iff₀ (mul_pos hnq hd0) (mul_pos hnq hd1)]
    have hnn : (0 : ℚ) < (n : ℚ) + 1 := hnq
    nlinarith
  have hnn0 : (0 : ℚ) ≤ (2 * (r.1 : ℚ)) / (((n : ℚ) + 1) * ((n : ℚ) + 1 - (r.1 : ℚ))) :=
    div_nonneg (by positivity) (le_of_lt (mul_pos hnq hd0))
  nlinarith

/-- Universal ratio bound for all `n ≤ 21` (`k ≤ 22` runners):
`(4 / 3) * flagC n r.1 ≤ flagC n (r.1 + 1)` whenever `r.1 + 1 < n - 1`.
Proved symbolically in one shot via a degree-6 positive simplex Bernstein identity on
`d + r + s = 18` where `d = n - 3 - r`. -/
theorem flagC_ratio_le_21 {n : ℕ} (hn : n ≤ 21) (r : Fin (n - 1))
    (hr : r.1 + 1 < n - 1) :
    (4 : ℚ) / 3 * flagC n r.1 ≤ flagC n (r.1 + 1) := by
  have hn3 : 3 ≤ n := by omega
  have ha_ge2 : 2 ≤ n - 1 - r.1 := by omega
  let d : ℚ := ((n - 3 - r.1 : ℕ) : ℚ)
  let rq : ℚ := (r.1 : ℚ)
  let s : ℚ := ((21 - n : ℕ) : ℚ)
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  have hr_nn : 0 ≤ rq := Nat.cast_nonneg _
  have hs_nn : 0 ≤ s := Nat.cast_nonneg _
  have hsum : d + rq + s = 18 := by
    dsimp only [d, rq, s]
    have hnat : (n - 3 - r.1) + r.1 + (21 - n) = 18 := by omega
    exact_mod_cast hnat
  have hn_eq : (n : ℚ) = d + rq + 3 := by
    dsimp only [d, rq]
    have hnat : n = (n - 3 - r.1) + r.1 + 3 := by omega
    exact_mod_cast hnat
  have ha_pos : (0 : ℚ) < d + 2 := by linarith
  have ha1_pos : (0 : ℚ) < d + 3 := by linarith
  have ha2_pos : (0 : ℚ) < d + 4 := by linarith
  have hn1_pos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  -- Clear denominators into `3 * (flagC n (r+1)) - 4 * (flagC n r) ≥ 0`.
  suffices hP : (0 : ℚ) ≤
      3 * (rq + 2) ^ 2 * (d + 3) ^ 2 * (d + 4) ^ 2 -
      7 * (rq + 1) ^ 2 * (d + 2) ^ 2 * (d + 4) ^ 2 +
      4 * rq ^ 2 * (d + 2) ^ 2 * (d + 3) ^ 2 by
    unfold flagC flagB
    push_cast
    have heq0 : (n : ℚ) + 1 - rq = d + 4 := by linarith
    have heq1 : (n : ℚ) + 1 - (rq + 1) = d + 3 := by linarith
    have heq2 : (n : ℚ) + 1 - (rq + 1 + 1) = d + 2 := by linarith
    change (4 : ℚ) / 3 *
        (((2 * (rq + 1)) / (((n : ℚ) + 1) * ((n : ℚ) + 1 - (rq + 1)))) ^ 2 -
         ((2 * rq) / (((n : ℚ) + 1) * ((n : ℚ) + 1 - rq))) ^ 2) ≤
      ((2 * (rq + 1 + 1)) / (((n : ℚ) + 1) * ((n : ℚ) + 1 - (rq + 1 + 1)))) ^ 2 -
      ((2 * (rq + 1)) / (((n : ℚ) + 1) * ((n : ℚ) + 1 - (rq + 1)))) ^ 2
    rw [heq0, heq1, heq2]
    have hden_pos : (0 : ℚ) < 3 * ((n : ℚ) + 1) ^ 2 * (d + 2) ^ 2 * (d + 3) ^ 2 * (d + 4) ^ 2 := by
      positivity
    suffices hdiff : 0 ≤
        (((2 * (rq + 1 + 1)) / (((n : ℚ) + 1) * (d + 2))) ^ 2 -
         ((2 * (rq + 1)) / (((n : ℚ) + 1) * (d + 3))) ^ 2) -
        (4 : ℚ) / 3 *
        (((2 * (rq + 1)) / (((n : ℚ) + 1) * (d + 3))) ^ 2 -
         ((2 * rq) / (((n : ℚ) + 1) * (d + 4))) ^ 2) by linarith
    have hfrac :
        (((2 * (rq + 1 + 1)) / (((n : ℚ) + 1) * (d + 2))) ^ 2 -
         ((2 * (rq + 1)) / (((n : ℚ) + 1) * (d + 3))) ^ 2) -
        (4 : ℚ) / 3 *
        (((2 * (rq + 1)) / (((n : ℚ) + 1) * (d + 3))) ^ 2 -
         ((2 * rq) / (((n : ℚ) + 1) * (d + 4))) ^ 2) =
        (4 * (3 * (rq + 2) ^ 2 * (d + 3) ^ 2 * (d + 4) ^ 2 -
              7 * (rq + 1) ^ 2 * (d + 2) ^ 2 * (d + 4) ^ 2 +
              4 * rq ^ 2 * (d + 2) ^ 2 * (d + 3) ^ 2)) /
        (3 * ((n : ℚ) + 1) ^ 2 * (d + 2) ^ 2 * (d + 3) ^ 2 * (d + 4) ^ 2) := by
      field_simp [ne_of_gt hn1_pos, ne_of_gt ha_pos, ne_of_gt ha1_pos, ne_of_gt ha2_pos]
      ring
    rw [hfrac]
    exact div_nonneg (by linarith) (le_of_lt hden_pos)
  -- Positive degree-6 simplex Bernstein identity on `d + rq + s = 18`:
  have h18_pos : (0 : ℚ) < (18 : ℚ) ^ 6 := by norm_num
  suffices hbig : (0 : ℚ) ≤ (18 : ℚ) ^ 6 *
      (3 * (rq + 2) ^ 2 * (d + 3) ^ 2 * (d + 4) ^ 2 -
       7 * (rq + 1) ^ 2 * (d + 2) ^ 2 * (d + 4) ^ 2 +
       4 * rq ^ 2 * (d + 2) ^ 2 * (d + 3) ^ 2) from
    nonneg_of_mul_nonneg_right hbig h18_pos
  have hid : (18 : ℚ) ^ 6 *
      (3 * (rq + 2) ^ 2 * (d + 3) ^ 2 * (d + 4) ^ 2 -
       7 * (rq + 1) ^ 2 * (d + 2) ^ 2 * (d + 4) ^ 2 +
       4 * rq ^ 2 * (d + 2) ^ 2 * (d + 3) ^ 2) =
      (1280 : ℚ) * s ^ 6 +
      (22656 : ℚ) * rq * s ^ 5 +
      (135552 : ℚ) * rq ^ 2 * s ^ 4 +
      (341248 : ℚ) * rq ^ 3 * s ^ 3 +
      (417792 : ℚ) * rq ^ 4 * s ^ 2 +
      (248448 : ℚ) * rq ^ 5 * s +
      (57728 : ℚ) * rq ^ 6 +
      (31872 : ℚ) * d * s ^ 5 +
      (451968 : ℚ) * d * rq * s ^ 4 +
      (2074944 : ℚ) * d * rq ^ 2 * s ^ 3 +
      (3831744 : ℚ) * d * rq ^ 3 * s ^ 2 +
      (3087168 : ℚ) * d * rq ^ 4 * s +
      (910272 : ℚ) * d * rq ^ 5 +
      (306048 : ℚ) * d ^ 2 * s ^ 4 +
      (3108000 : ℚ) * d ^ 2 * rq * s ^ 3 +
      (9311184 : ℚ) * d ^ 2 * rq ^ 2 * s ^ 2 +
      (10522560 : ℚ) * d ^ 2 * rq ^ 3 * s +
      (4013328 : ℚ) * d ^ 2 * rq ^ 4 +
      (1420960 : ℚ) * d ^ 3 * s ^ 3 +
      (8308416 : ℚ) * d ^ 3 * rq * s ^ 2 +
      (10630272 : ℚ) * d ^ 3 * rq ^ 2 * s +
      (3742816 : ℚ) * d ^ 3 * rq ^ 3 +
      (3250992 : ℚ) * d ^ 4 * s ^ 2 +
      (6258048 : ℚ) * d ^ 4 * rq * s +
      (4224 : ℚ) * d ^ 4 * rq ^ 2 +
      (3311616 : ℚ) * d ^ 5 * s +
      (628320 : ℚ) * d ^ 5 * rq +
      (1206128 : ℚ) * d ^ 6 := by
    calc (18 : ℚ) ^ 6 *
            (3 * (rq + 2) ^ 2 * (d + 3) ^ 2 * (d + 4) ^ 2 -
             7 * (rq + 1) ^ 2 * (d + 2) ^ 2 * (d + 4) ^ 2 +
             4 * rq ^ 2 * (d + 2) ^ 2 * (d + 3) ^ 2)
        = 3 * (18 * rq + 2 * 18) ^ 2 * (18 * d + 3 * 18) ^ 2 * (18 * d + 4 * 18) ^ 2 -
          7 * (18 * rq + 18) ^ 2 * (18 * d + 2 * 18) ^ 2 * (18 * d + 4 * 18) ^ 2 +
          4 * (18 * rq) ^ 2 * (18 * d + 2 * 18) ^ 2 * (18 * d + 3 * 18) ^ 2 := by ring
      _ = 3 * (18 * rq + 2 * (d + rq + s)) ^ 2 * (18 * d + 3 * (d + rq + s)) ^ 2 *
              (18 * d + 4 * (d + rq + s)) ^ 2 -
          7 * (18 * rq + (d + rq + s)) ^ 2 * (18 * d + 2 * (d + rq + s)) ^ 2 *
              (18 * d + 4 * (d + rq + s)) ^ 2 +
          4 * (18 * rq) ^ 2 * (18 * d + 2 * (d + rq + s)) ^ 2 *
              (18 * d + 3 * (d + rq + s)) ^ 2 := by rw [← hsum]
      _ = (1280 : ℚ) * s ^ 6 +
      (22656 : ℚ) * rq * s ^ 5 +
      (135552 : ℚ) * rq ^ 2 * s ^ 4 +
      (341248 : ℚ) * rq ^ 3 * s ^ 3 +
      (417792 : ℚ) * rq ^ 4 * s ^ 2 +
      (248448 : ℚ) * rq ^ 5 * s +
      (57728 : ℚ) * rq ^ 6 +
      (31872 : ℚ) * d * s ^ 5 +
      (451968 : ℚ) * d * rq * s ^ 4 +
      (2074944 : ℚ) * d * rq ^ 2 * s ^ 3 +
      (3831744 : ℚ) * d * rq ^ 3 * s ^ 2 +
      (3087168 : ℚ) * d * rq ^ 4 * s +
      (910272 : ℚ) * d * rq ^ 5 +
      (306048 : ℚ) * d ^ 2 * s ^ 4 +
      (3108000 : ℚ) * d ^ 2 * rq * s ^ 3 +
      (9311184 : ℚ) * d ^ 2 * rq ^ 2 * s ^ 2 +
      (10522560 : ℚ) * d ^ 2 * rq ^ 3 * s +
      (4013328 : ℚ) * d ^ 2 * rq ^ 4 +
      (1420960 : ℚ) * d ^ 3 * s ^ 3 +
      (8308416 : ℚ) * d ^ 3 * rq * s ^ 2 +
      (10630272 : ℚ) * d ^ 3 * rq ^ 2 * s +
      (3742816 : ℚ) * d ^ 3 * rq ^ 3 +
      (3250992 : ℚ) * d ^ 4 * s ^ 2 +
      (6258048 : ℚ) * d ^ 4 * rq * s +
      (4224 : ℚ) * d ^ 4 * rq ^ 2 +
      (3311616 : ℚ) * d ^ 5 * s +
      (628320 : ℚ) * d ^ 5 * rq +
      (1206128 : ℚ) * d ^ 6 := by ring
  rw [hid]
  positivity

/-! ### Section 2: Certified Speed-Adapted Ellipsoid + `C1` Bounds for `k = 10..14` -/

/-- **Sharp Speed-Adapted Ellipsoid + `C1` Bound for `n = 9` (`k = 10` runners, `H₀ = 316`):**
`(speedProd v : ℚ) ^ 2 * (316 * flagK 9) ^ 9 < 1`. -/
theorem ellipsoid_speed_product_bound_nine
    (hprev : ∀ m < 9, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 9 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((316 : ℚ) * flagK 9) ^ 9) < 1 := by
  refine ellipsoid_speed_product_bound (K := 5) (p₁ := 36) (p₂ := 3) (pm := 1)
    (Cm := 175414543670) (Cp := 25135868799348572611125782) (H₀ := 316)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega)) hv_pos hprim hce
  · -- Middle factor: `A = 44`, `B = 8`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 44) (B := 8) (r₁l := (17 / 131)) (r₁h := (10 / 77))
      (r₂l := (10 / 13)) (r₂h := (37 / 48)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (17 / 131 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (17 / 131 : ℝ) ^ 2 := by norm_num
        suffices h : (17 / 131 : ℝ) ^ 2 *
            (-(2 * (44 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((44 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (17 / 131 : ℝ) ^ 2 *
            (-(2 * (44 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((44 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) =
            -((8 : ℝ) * ((17 / 131 : ℝ) - x) ^ 2 +
              (872 / 131 : ℝ) * x * ((17 / 131 : ℝ) - x) +
              (64 / 17161 : ℝ) * x ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (8 : ℝ) * ((17 / 131 : ℝ) - x) ^ 2 +
              (872 / 131 : ℝ) * x * ((17 / 131 : ℝ) - x) +
              (64 / 17161 : ℝ) * x ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (10 / 77 : ℝ) := by linarith
        have hb : 0 ≤ (10 / 13 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((10 / 13 : ℝ) - (10 / 77 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((10 / 13 : ℝ) - (10 / 77 : ℝ)) ^ 2 *
            (-(2 * (44 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((44 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((10 / 13 : ℝ) - (10 / 77 : ℝ)) ^ 2 *
            (-(2 * (44 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((44 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) =
            (8 / 5929 : ℝ) * ((10 / 13 : ℝ) - x) ^ 2 +
              (32784 / 1001 : ℝ) * (x - (10 / 77 : ℝ)) * ((10 / 13 : ℝ) - x) +
              (8 / 169 : ℝ) * (x - (10 / 77 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (37 / 48 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (37 / 48 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (37 / 48 : ℝ)) ^ 2 *
            (-(2 * (44 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((44 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (37 / 48 : ℝ)) ^ 2 *
            (-(2 * (44 : ℝ) - (8 : ℝ)) * x ^ 2 + 2 * ((44 : ℝ) - (8 : ℝ)) * x - (8 : ℝ)) =
            -((5 / 144 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (71 / 6 : ℝ) * (x - (37 / 48 : ℝ)) * ((1 : ℝ) - x) +
              (16 : ℝ) * (x - (37 / 48 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (5 / 144 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (71 / 6 : ℝ) * (x - (37 / 48 : ℝ)) * ((1 : ℝ) - x) +
              (16 : ℝ) * (x - (37 / 48 : ℝ)) ^ 2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 45`, `Ap = 42`, `Bp = 14`, `Cp = 80`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 9) (M := 45) (Ap := 42) (Bp := 14) (Cp := 80)
      (z₁l := (8 / 27)) (z₁h := (59 / 199)) (z₂l := (33 / 43)) (z₂h := (10 / 13))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (8 / 27 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (8 / 27 : ℝ) ^ 5 := by norm_num
        suffices h : (8 / 27 : ℝ) ^ 5 * pairDerivPoly 9 45 42 14 80 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (8 / 27 : ℝ) ^ 5 * pairDerivPoly 9 45 42 14 80 x =
            -((10206 : ℝ) * ((8 / 27 : ℝ) - x) ^ 5 +
              (35910 : ℝ) * x * ((8 / 27 : ℝ) - x) ^ 4 +
              (3796652 / 81 : ℝ) * x ^ 2 * ((8 / 27 : ℝ) - x) ^ 3 +
              (528347620 / 19683 : ℝ) * x ^ 3 * ((8 / 27 : ℝ) - x) ^ 2 +
              (3016661302 / 531441 : ℝ) * x ^ 4 * ((8 / 27 : ℝ) - x) +
              (30889370 / 14348907 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (10206 : ℝ) * ((8 / 27 : ℝ) - x) ^ 5 +
              (35910 : ℝ) * x * ((8 / 27 : ℝ) - x) ^ 4 +
              (3796652 / 81 : ℝ) * x ^ 2 * ((8 / 27 : ℝ) - x) ^ 3 +
              (528347620 / 19683 : ℝ) * x ^ 3 * ((8 / 27 : ℝ) - x) ^ 2 +
              (3016661302 / 531441 : ℝ) * x ^ 4 * ((8 / 27 : ℝ) - x) +
              (30889370 / 14348907 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (59 / 199 : ℝ) := by linarith
        have hb : 0 ≤ (33 / 43 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((33 / 43 : ℝ) - (59 / 199 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((33 / 43 : ℝ) - (59 / 199 : ℝ)) ^ 5 * pairDerivPoly 9 45 42 14 80 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((33 / 43 : ℝ) - (59 / 199 : ℝ)) ^ 5 * pairDerivPoly 9 45 42 14 80 x =
            (438294073472 / 312079600999 : ℝ) * ((33 / 43 : ℝ) - x) ^ 5 +
              (607188353751240 / 67434285643 : ℝ) * (x - (59 / 199 : ℝ)) * ((33 / 43 : ℝ) - x) ^ 4 +
              (371524832056640 / 14571227551 : ℝ) * (x - (59 / 199 : ℝ)) ^ 2 * ((33 / 43 : ℝ) - x) ^ 3 +
              (75592311099840 / 3148556707 : ℝ) * (x - (59 / 199 : ℝ)) ^ 3 * ((33 / 43 : ℝ) - x) ^ 2 +
              (5129703021600 / 680341399 : ℝ) * (x - (59 / 199 : ℝ)) ^ 4 * ((33 / 43 : ℝ) - x) +
              (3239803224 / 147008443 : ℝ) * (x - (59 / 199 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (10 / 13 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (10 / 13 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (10 / 13 : ℝ)) ^ 5 * pairDerivPoly 9 45 42 14 80 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (10 / 13 : ℝ)) ^ 5 * pairDerivPoly 9 45 42 14 80 x =
            -((2327458 / 371293 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (8115560 / 2197 : ℝ) * (x - (10 / 13 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (35443834 / 2197 : ℝ) * (x - (10 / 13 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (4414288 / 169 : ℝ) * (x - (10 / 13 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (241628 / 13 : ℝ) * (x - (10 / 13 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (4912 : ℝ) * (x - (10 / 13 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (2327458 / 371293 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (8115560 / 2197 : ℝ) * (x - (10 / 13 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (35443834 / 2197 : ℝ) * (x - (10 / 13 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (4414288 / 169 : ℝ) * (x - (10 / 13 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (241628 / 13 : ℝ) * (x - (10 / 13 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (4912 : ℝ) * (x - (10 / 13 : ℝ)) ^ 5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-- **Sharp Speed-Adapted Ellipsoid + `C1` Bound for `n = 10` (`k = 11` runners, `H₀ = 416`):**
`(speedProd v : ℚ) ^ 2 * (416 * flagK 10) ^ 10 < 1`. -/
theorem ellipsoid_speed_product_bound_ten
    (hprev : ∀ m < 10, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 10 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((416 : ℚ) * flagK 10) ^ 10) < 1 := by
  refine ellipsoid_speed_product_bound (K := 6) (p₁ := 49) (p₂ := 4) (pm := 1)
    (Cm := 261390836140674) (Cp := 30259953549100625316467060568011) (H₀ := 416)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega)) hv_pos hprim hce
  · -- Middle factor: `A = 59`, `B = 10`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 59) (B := 10) (r₁l := (13 / 111)) (r₁h := (15 / 128))
      (r₂l := (15 / 19)) (r₂h := (34 / 43)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (13 / 111 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (13 / 111 : ℝ) ^ 2 := by norm_num
        suffices h : (13 / 111 : ℝ) ^ 2 *
            (-(2 * (59 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((59 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (13 / 111 : ℝ) ^ 2 *
            (-(2 * (59 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((59 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) =
            -((10 : ℝ) * ((13 / 111 : ℝ) - x) ^ 2 +
              (946 / 111 : ℝ) * x * ((13 / 111 : ℝ) - x) +
              (16 / 4107 : ℝ) * x ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (10 : ℝ) * ((13 / 111 : ℝ) - x) ^ 2 +
              (946 / 111 : ℝ) * x * ((13 / 111 : ℝ) - x) +
              (16 / 4107 : ℝ) * x ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (15 / 128 : ℝ) := by linarith
        have hb : 0 ≤ (15 / 19 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((15 / 19 : ℝ) - (15 / 128 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((15 / 19 : ℝ) - (15 / 128 : ℝ)) ^ 2 *
            (-(2 * (59 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((59 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((15 / 19 : ℝ) - (15 / 128 : ℝ)) ^ 2 *
            (-(2 * (59 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((59 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) =
            (5 / 4096 : ℝ) * ((15 / 19 : ℝ) - x) ^ 2 +
              (59425 / 1216 : ℝ) * (x - (15 / 128 : ℝ)) * ((15 / 19 : ℝ) - x) +
              (20 / 361 : ℝ) * (x - (15 / 128 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (34 / 43 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (34 / 43 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (34 / 43 : ℝ)) ^ 2 *
            (-(2 * (59 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((59 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (34 / 43 : ℝ)) ^ 2 *
            (-(2 * (59 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((59 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) =
            -((62 / 1849 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (658 / 43 : ℝ) * (x - (34 / 43 : ℝ)) * ((1 : ℝ) - x) +
              (20 : ℝ) * (x - (34 / 43 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (62 / 1849 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (658 / 43 : ℝ) * (x - (34 / 43 : ℝ)) * ((1 : ℝ) - x) +
              (20 : ℝ) * (x - (34 / 43 : ℝ)) ^ 2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 60`, `Ap = 56`, `Bp = 16`, `Cp = 108`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 10) (M := 60) (Ap := 56) (Bp := 16) (Cp := 108)
      (z₁l := (21 / 95)) (z₁h := (44 / 199)) (z₂l := (11 / 13)) (z₂h := (39 / 46))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (21 / 95 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (21 / 95 : ℝ) ^ 5 := by norm_num
        suffices h : (21 / 95 : ℝ) ^ 5 * pairDerivPoly 10 60 56 16 108 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (21 / 95 : ℝ) ^ 5 * pairDerivPoly 10 60 56 16 108 x =
            -((16000 : ℝ) * ((21 / 95 : ℝ) - x) ^ 5 +
              (1116800 / 19 : ℝ) * x * ((21 / 95 : ℝ) - x) ^ 4 +
              (29099536 / 361 : ℝ) * x ^ 2 * ((21 / 95 : ℝ) - x) ^ 3 +
              (41909513528 / 857375 : ℝ) * x ^ 3 * ((21 / 95 : ℝ) - x) ^ 2 +
              (900250012832 / 81450625 : ℝ) * x ^ 4 * ((21 / 95 : ℝ) - x) +
              (6300744656 / 7737809375 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (16000 : ℝ) * ((21 / 95 : ℝ) - x) ^ 5 +
              (1116800 / 19 : ℝ) * x * ((21 / 95 : ℝ) - x) ^ 4 +
              (29099536 / 361 : ℝ) * x ^ 2 * ((21 / 95 : ℝ) - x) ^ 3 +
              (41909513528 / 857375 : ℝ) * x ^ 3 * ((21 / 95 : ℝ) - x) ^ 2 +
              (900250012832 / 81450625 : ℝ) * x ^ 4 * ((21 / 95 : ℝ) - x) +
              (6300744656 / 7737809375 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (44 / 199 : ℝ) := by linarith
        have hb : 0 ≤ (11 / 13 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((11 / 13 : ℝ) - (44 / 199 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((11 / 13 : ℝ) - (44 / 199 : ℝ)) ^ 5 * pairDerivPoly 10 60 56 16 108 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((11 / 13 : ℝ) - (44 / 199 : ℝ)) ^ 5 * pairDerivPoly 10 60 56 16 108 x =
            (570886920576 / 312079600999 : ℝ) * ((11 / 13 : ℝ) - x) ^ 5 +
              (636973558833024 / 20387109613 : ℝ) * (x - (44 / 199 : ℝ)) * ((11 / 13 : ℝ) - x) ^ 4 +
              (116604805501296 / 1331821231 : ℝ) * (x - (44 / 199 : ℝ)) ^ 2 * ((11 / 13 : ℝ) - x) ^ 3 +
              (7080122476728 / 87003397 : ℝ) * (x - (44 / 199 : ℝ)) ^ 3 * ((11 / 13 : ℝ) - x) ^ 2 +
              (142630498080 / 5683639 : ℝ) * (x - (44 / 199 : ℝ)) ^ 4 * ((11 / 13 : ℝ) - x) +
              (2809296 / 371293 : ℝ) * (x - (44 / 199 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (39 / 46 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (39 / 46 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (39 / 46 : ℝ)) ^ 5 * pairDerivPoly 10 60 56 16 108 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (39 / 46 : ℝ)) ^ 5 * pairDerivPoly 10 60 56 16 108 x =
            -((1534586681 / 25745372 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (3594860599 / 559682 : ℝ) * (x - (39 / 46 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (318958245 / 12167 : ℝ) * (x - (39 / 46 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (21485382 / 529 : ℝ) * (x - (39 / 46 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (643528 / 23 : ℝ) * (x - (39 / 46 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (7216 : ℝ) * (x - (39 / 46 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (1534586681 / 25745372 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (3594860599 / 559682 : ℝ) * (x - (39 / 46 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (318958245 / 12167 : ℝ) * (x - (39 / 46 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (21485382 / 529 : ℝ) * (x - (39 / 46 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (643528 / 23 : ℝ) * (x - (39 / 46 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (7216 : ℝ) * (x - (39 / 46 : ℝ)) ^ 5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-- **Sharp Speed-Adapted Ellipsoid + `C1` Bound for `n = 11` (`k = 12` runners, `H₀ = 530`):**
`(speedProd v : ℚ) ^ 2 * (530 * flagK 11) ^ 11 < 1`. -/
theorem ellipsoid_speed_product_bound_eleven
    (hprev : ∀ m < 11, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 11 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((530 : ℚ) * flagK 11) ^ 11) < 1 := by
  refine ellipsoid_speed_product_bound (K := 6) (p₁ := 55) (p₂ := 3) (pm := 1)
    (Cm := 805215363890811) (Cp := 20736362762714914415117895230746116) (H₀ := 530)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega)) hv_pos hprim hce
  · -- Middle factor: `A = 65`, `B = 10`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 65) (B := 10) (r₁l := (9 / 88)) (r₁h := (13 / 127))
      (r₂l := (35 / 43)) (r₂h := (22 / 27)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (9 / 88 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (9 / 88 : ℝ) ^ 2 := by norm_num
        suffices h : (9 / 88 : ℝ) ^ 2 *
            (-(2 * (65 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((65 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (9 / 88 : ℝ) ^ 2 *
            (-(2 * (65 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((65 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) =
            -((10 : ℝ) * ((9 / 88 : ℝ) - x) ^ 2 +
              (35 / 4 : ℝ) * x * ((9 / 88 : ℝ) - x) +
              (5 / 968 : ℝ) * x ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (10 : ℝ) * ((9 / 88 : ℝ) - x) ^ 2 +
              (35 / 4 : ℝ) * x * ((9 / 88 : ℝ) - x) +
              (5 / 968 : ℝ) * x ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (13 / 127 : ℝ) := by linarith
        have hb : 0 ≤ (35 / 43 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((35 / 43 : ℝ) - (13 / 127 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((35 / 43 : ℝ) - (13 / 127 : ℝ)) ^ 2 *
            (-(2 * (65 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((65 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((35 / 43 : ℝ) - (13 / 127 : ℝ)) ^ 2 *
            (-(2 * (65 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((65 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) =
            (40 / 16129 : ℝ) * ((35 / 43 : ℝ) - x) ^ 2 +
              (332020 / 5461 : ℝ) * (x - (13 / 127 : ℝ)) * ((35 / 43 : ℝ) - x) +
              (60 / 1849 : ℝ) * (x - (13 / 127 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (22 / 27 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (22 / 27 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (22 / 27 : ℝ)) ^ 2 *
            (-(2 * (65 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((65 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (22 / 27 : ℝ)) ^ 2 *
            (-(2 * (65 : ℝ) - (10 : ℝ)) * x ^ 2 + 2 * ((65 : ℝ) - (10 : ℝ)) * x - (10 : ℝ)) =
            -((10 / 243 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (430 / 27 : ℝ) * (x - (22 / 27 : ℝ)) * ((1 : ℝ) - x) +
              (20 : ℝ) * (x - (22 / 27 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (10 / 243 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (430 / 27 : ℝ) * (x - (22 / 27 : ℝ)) * ((1 : ℝ) - x) +
              (20 : ℝ) * (x - (22 / 27 : ℝ)) ^ 2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 66`, `Ap = 63`, `Bp = 18`, `Cp = 120`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 11) (M := 66) (Ap := 63) (Bp := 18) (Cp := 120)
      (z₁l := (31 / 137)) (z₁h := (43 / 190)) (z₂l := (9 / 11)) (z₂h := (41 / 50))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (31 / 137 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (31 / 137 : ℝ) ^ 5 := by norm_num
        suffices h : (31 / 137 : ℝ) ^ 5 * pairDerivPoly 11 66 63 18 120 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (31 / 137 : ℝ) ^ 5 * pairDerivPoly 11 66 63 18 120 x =
            -((23958 : ℝ) * ((31 / 137 : ℝ) - x) ^ 5 +
              (12022560 / 137 : ℝ) * x * ((31 / 137 : ℝ) - x) ^ 4 +
              (2250821694 / 18769 : ℝ) * x ^ 2 * ((31 / 137 : ℝ) - x) ^ 3 +
              (186195927888 / 2571353 : ℝ) * x ^ 3 * ((31 / 137 : ℝ) - x) ^ 2 +
              (5738130145452 / 352275361 : ℝ) * x ^ 4 * ((31 / 137 : ℝ) - x) +
              (79176121920 / 48261724457 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (23958 : ℝ) * ((31 / 137 : ℝ) - x) ^ 5 +
              (12022560 / 137 : ℝ) * x * ((31 / 137 : ℝ) - x) ^ 4 +
              (2250821694 / 18769 : ℝ) * x ^ 2 * ((31 / 137 : ℝ) - x) ^ 3 +
              (186195927888 / 2571353 : ℝ) * x ^ 3 * ((31 / 137 : ℝ) - x) ^ 2 +
              (5738130145452 / 352275361 : ℝ) * x ^ 4 * ((31 / 137 : ℝ) - x) +
              (79176121920 / 48261724457 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (43 / 190 : ℝ) := by linarith
        have hb : 0 ≤ (9 / 11 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((9 / 11 : ℝ) - (43 / 190 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((9 / 11 : ℝ) - (43 / 190 : ℝ)) ^ 5 * pairDerivPoly 11 66 63 18 120 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((9 / 11 : ℝ) - (43 / 190 : ℝ)) ^ 5 * pairDerivPoly 11 66 63 18 120 x =
            (1738430646 / 1547561875 : ℝ) * ((9 / 11 : ℝ) - x) ^ 5 +
              (152612516628183 / 3583827500 : ℝ) * (x - (43 / 190 : ℝ)) * ((9 / 11 : ℝ) - x) ^ 4 +
              (50030819630973 / 414969500 : ℝ) * (x - (43 / 190 : ℝ)) ^ 2 * ((9 / 11 : ℝ) - x) ^ 3 +
              (272499683226 / 2402455 : ℝ) * (x - (43 / 190 : ℝ)) ^ 3 * ((9 / 11 : ℝ) - x) ^ 2 +
              (49393409562 / 1390895 : ℝ) * (x - (43 / 190 : ℝ)) ^ 4 * ((9 / 11 : ℝ) - x) +
              (8298864 / 161051 : ℝ) * (x - (43 / 190 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (41 / 50 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (41 / 50 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (41 / 50 : ℝ)) ^ 5 * pairDerivPoly 11 66 63 18 120 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (41 / 50 : ℝ)) ^ 5 * pairDerivPoly 11 66 63 18 120 x =
            -((111396579 / 1953125 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (17280117447 / 1562500 : ℝ) * (x - (41 / 50 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (2891268273 / 62500 : ℝ) * (x - (41 / 50 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (45496461 / 625 : ℝ) * (x - (41 / 50 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (1269006 / 25 : ℝ) * (x - (41 / 50 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (13224 : ℝ) * (x - (41 / 50 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (111396579 / 1953125 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (17280117447 / 1562500 : ℝ) * (x - (41 / 50 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (2891268273 / 62500 : ℝ) * (x - (41 / 50 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (45496461 / 625 : ℝ) * (x - (41 / 50 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (1269006 / 25 : ℝ) * (x - (41 / 50 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (13224 : ℝ) * (x - (41 / 50 : ℝ)) ^ 5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-- **Sharp Speed-Adapted Ellipsoid + `C1` Bound for `n = 12` (`k = 13` runners, `H₀ = 659`):**
`(speedProd v : ℚ) ^ 2 * (659 * flagK 12) ^ 12 < 1`. -/
theorem ellipsoid_speed_product_bound_twelve
    (hprev : ∀ m < 12, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 12 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((659 : ℚ) * flagK 12) ^ 12) < 1 := by
  refine ellipsoid_speed_product_bound (K := 7) (p₁ := 71) (p₂ := 4) (pm := 1)
    (Cm := 1809479559609218286) (Cp := 58090504171036274652029867816479001659815) (H₀ := 659)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega)) hv_pos hprim hce
  · -- Middle factor: `A = 83`, `B = 12`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 83) (B := 12) (r₁l := (11 / 117)) (r₁h := (8 / 85))
      (r₂l := (24 / 29)) (r₂h := (29 / 35)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (11 / 117 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (11 / 117 : ℝ) ^ 2 := by norm_num
        suffices h : (11 / 117 : ℝ) ^ 2 *
            (-(2 * (83 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((83 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (11 / 117 : ℝ) ^ 2 *
            (-(2 * (83 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((83 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) =
            -((12 : ℝ) * ((11 / 117 : ℝ) - x) ^ 2 +
              (1246 / 117 : ℝ) * x * ((11 / 117 : ℝ) - x) +
              (148 / 13689 : ℝ) * x ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (12 : ℝ) * ((11 / 117 : ℝ) - x) ^ 2 +
              (1246 / 117 : ℝ) * x * ((11 / 117 : ℝ) - x) +
              (148 / 13689 : ℝ) * x ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (8 / 85 : ℝ) := by linarith
        have hb : 0 ≤ (24 / 29 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((24 / 29 : ℝ) - (8 / 85 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((24 / 29 : ℝ) - (8 / 85 : ℝ)) ^ 2 *
            (-(2 * (83 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((83 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((24 / 29 : ℝ) - (8 / 85 : ℝ)) ^ 2 *
            (-(2 * (83 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((83 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) =
            (4 / 7225 : ℝ) * ((24 / 29 : ℝ) - x) ^ 2 +
              (204328 / 2465 : ℝ) * (x - (8 / 85 : ℝ)) * ((24 / 29 : ℝ) - x) +
              (36 / 841 : ℝ) * (x - (8 / 85 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (29 / 35 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (29 / 35 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (29 / 35 : ℝ)) ^ 2 *
            (-(2 * (83 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((83 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (29 / 35 : ℝ)) ^ 2 *
            (-(2 * (83 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((83 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) =
            -((12 / 175 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (684 / 35 : ℝ) * (x - (29 / 35 : ℝ)) * ((1 : ℝ) - x) +
              (24 : ℝ) * (x - (29 / 35 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (12 / 175 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (684 / 35 : ℝ) * (x - (29 / 35 : ℝ)) * ((1 : ℝ) - x) +
              (24 : ℝ) * (x - (29 / 35 : ℝ)) ^ 2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 84`, `Ap = 80`, `Bp = 20`, `Cp = 154`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 12) (M := 84) (Ap := 80) (Bp := 20) (Cp := 154)
      (z₁l := (31 / 171)) (z₁h := (33 / 182)) (z₂l := (13 / 15)) (z₂h := (33 / 38))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (31 / 171 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (31 / 171 : ℝ) ^ 5 := by norm_num
        suffices h : (31 / 171 : ℝ) ^ 5 * pairDerivPoly 12 84 80 20 154 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (31 / 171 : ℝ) ^ 5 * pairDerivPoly 12 84 80 20 154 x =
            -((34560 : ℝ) * ((31 / 171 : ℝ) - x) ^ 5 +
              (2459840 / 19 : ℝ) * x * ((31 / 171 : ℝ) - x) ^ 4 +
              (1767701872 / 9747 : ℝ) * x ^ 2 * ((31 / 171 : ℝ) - x) ^ 3 +
              (3291429932 / 29241 : ℝ) * x ^ 3 * ((31 / 171 : ℝ) - x) ^ 2 +
              (22324137813424 / 855036081 : ℝ) * x ^ 4 * ((31 / 171 : ℝ) - x) +
              (29716110536 / 146211169851 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (34560 : ℝ) * ((31 / 171 : ℝ) - x) ^ 5 +
              (2459840 / 19 : ℝ) * x * ((31 / 171 : ℝ) - x) ^ 4 +
              (1767701872 / 9747 : ℝ) * x ^ 2 * ((31 / 171 : ℝ) - x) ^ 3 +
              (3291429932 / 29241 : ℝ) * x ^ 3 * ((31 / 171 : ℝ) - x) ^ 2 +
              (22324137813424 / 855036081 : ℝ) * x ^ 4 * ((31 / 171 : ℝ) - x) +
              (29716110536 / 146211169851 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (33 / 182 : ℝ) := by linarith
        have hb : 0 ≤ (13 / 15 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((13 / 15 : ℝ) - (33 / 182 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((13 / 15 : ℝ) - (33 / 182 : ℝ)) ^ 5 * pairDerivPoly 12 84 80 20 154 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((13 / 15 : ℝ) - (33 / 182 : ℝ)) ^ 5 * pairDerivPoly 12 84 80 20 154 x =
            (4507231851 / 1018827992 : ℝ) * ((13 / 15 : ℝ) - x) ^ 5 +
              (135382917640983 / 1371499220 : ℝ) * (x - (33 / 182 : ℝ)) * ((13 / 15 : ℝ) - x) ^ 4 +
              (31495942740193 / 113035650 : ℝ) * (x - (33 / 182 : ℝ)) ^ 2 * ((13 / 15 : ℝ) - x) ^ 3 +
              (2433333489107 / 9316125 : ℝ) * (x - (33 / 182 : ℝ)) ^ 3 * ((13 / 15 : ℝ) - x) ^ 2 +
              (53559675956 / 658125 : ℝ) * (x - (33 / 182 : ℝ)) ^ 4 * ((13 / 15 : ℝ) - x) +
              (53019736 / 759375 : ℝ) * (x - (33 / 182 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (33 / 38 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (33 / 38 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (33 / 38 : ℝ)) ^ 5 * pairDerivPoly 12 84 80 20 154 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (33 / 38 : ℝ)) ^ 5 * pairDerivPoly 12 84 80 20 154 x =
            -((2734184997 / 19808792 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (8502171435 / 521284 : ℝ) * (x - (33 / 38 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (908139525 / 13718 : ℝ) * (x - (33 / 38 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (36821595 / 361 : ℝ) * (x - (33 / 38 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (1328980 / 19 : ℝ) * (x - (33 / 38 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (17976 : ℝ) * (x - (33 / 38 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (2734184997 / 19808792 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (8502171435 / 521284 : ℝ) * (x - (33 / 38 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (908139525 / 13718 : ℝ) * (x - (33 / 38 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (36821595 / 361 : ℝ) * (x - (33 / 38 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (1328980 / 19 : ℝ) * (x - (33 / 38 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (17976 : ℝ) * (x - (33 / 38 : ℝ)) ^ 5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-- **Sharp Speed-Adapted Ellipsoid + `C1` Bound for `n = 13` (`k = 14` runners, `H₀ = 802`):**
`(speedProd v : ℚ) ^ 2 * (802 * flagK 13) ^ 13 < 1`. -/
theorem ellipsoid_speed_product_bound_thirteen
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 13 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((802 : ℚ) * flagK 13) ^ 13) < 1 := by
  refine ellipsoid_speed_product_bound (K := 7) (p₁ := 78) (p₂ := 3) (pm := 1)
    (Cm := 5483296813179954606) (Cp := 54232392848202301334818096811495115956887216) (H₀ := 802)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega)) hv_pos hprim hce
  · -- Middle factor: `A = 90`, `B = 12`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 90) (B := 12) (r₁l := (11 / 130)) (r₁h := (16 / 189))
      (r₂l := (27 / 32)) (r₂h := (38 / 45)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (11 / 130 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (11 / 130 : ℝ) ^ 2 := by norm_num
        suffices h : (11 / 130 : ℝ) ^ 2 *
            (-(2 * (90 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((90 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (11 / 130 : ℝ) ^ 2 *
            (-(2 * (90 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((90 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) =
            -((12 : ℝ) * ((11 / 130 : ℝ) - x) ^ 2 +
              (54 / 5 : ℝ) * x * ((11 / 130 : ℝ) - x) +
              (12 / 4225 : ℝ) * x ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (12 : ℝ) * ((11 / 130 : ℝ) - x) ^ 2 +
              (54 / 5 : ℝ) * x * ((11 / 130 : ℝ) - x) +
              (12 / 4225 : ℝ) * x ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (16 / 189 : ℝ) := by linarith
        have hb : 0 ≤ (27 / 32 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((27 / 32 : ℝ) - (16 / 189 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((27 / 32 : ℝ) - (16 / 189 : ℝ)) ^ 2 *
            (-(2 * (90 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((90 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((27 / 32 : ℝ) - (16 / 189 : ℝ)) ^ 2 *
            (-(2 * (90 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((90 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) =
            (4 / 1701 : ℝ) * ((27 / 32 : ℝ) - x) ^ 2 +
              (48803 / 504 : ℝ) * (x - (16 / 189 : ℝ)) * ((27 / 32 : ℝ) - x) +
              (3 / 128 : ℝ) * (x - (16 / 189 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (38 / 45 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (38 / 45 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (38 / 45 : ℝ)) ^ 2 *
            (-(2 * (90 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((90 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (38 / 45 : ℝ)) ^ 2 *
            (-(2 * (90 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((90 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) =
            -((44 / 675 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (20 : ℝ) * (x - (38 / 45 : ℝ)) * ((1 : ℝ) - x) +
              (24 : ℝ) * (x - (38 / 45 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (44 / 675 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (20 : ℝ) * (x - (38 / 45 : ℝ)) * ((1 : ℝ) - x) +
              (24 : ℝ) * (x - (38 / 45 : ℝ)) ^ 2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 91`, `Ap = 88`, `Bp = 22`, `Cp = 168`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 13) (M := 91) (Ap := 88) (Bp := 22) (Cp := 168)
      (z₁l := (25 / 136)) (z₁h := (16 / 87)) (z₂l := (28 / 33)) (z₂h := (17 / 20))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (25 / 136 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (25 / 136 : ℝ) ^ 5 := by norm_num
        suffices h : (25 / 136 : ℝ) ^ 5 * pairDerivPoly 13 91 88 22 168 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (25 / 136 : ℝ) ^ 5 * pairDerivPoly 13 91 88 22 168 x =
            -((48334 : ℝ) * ((25 / 136 : ℝ) - x) ^ 5 +
              (12297285 / 68 : ℝ) * x * ((25 / 136 : ℝ) - x) ^ 4 +
              (2339402845 / 9248 : ℝ) * x ^ 2 * ((25 / 136 : ℝ) - x) ^ 3 +
              (197132565245 / 1257728 : ℝ) * x ^ 3 * ((25 / 136 : ℝ) - x) ^ 2 +
              (3103179667005 / 85525504 : ℝ) * x ^ 4 * ((25 / 136 : ℝ) - x) +
              (4039691999 / 2907867136 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (48334 : ℝ) * ((25 / 136 : ℝ) - x) ^ 5 +
              (12297285 / 68 : ℝ) * x * ((25 / 136 : ℝ) - x) ^ 4 +
              (2339402845 / 9248 : ℝ) * x ^ 2 * ((25 / 136 : ℝ) - x) ^ 3 +
              (197132565245 / 1257728 : ℝ) * x ^ 3 * ((25 / 136 : ℝ) - x) ^ 2 +
              (3103179667005 / 85525504 : ℝ) * x ^ 4 * ((25 / 136 : ℝ) - x) +
              (4039691999 / 2907867136 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (16 / 87 : ℝ) := by linarith
        have hb : 0 ≤ (28 / 33 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((28 / 33 : ℝ) - (16 / 87 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((28 / 33 : ℝ) - (16 / 87 : ℝ)) ^ 5 * pairDerivPoly 13 91 88 22 168 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((28 / 33 : ℝ) - (16 / 87 : ℝ)) ^ 5 * pairDerivPoly 13 91 88 22 168 x =
            (25398320906 / 1661403069 : ℝ) * ((28 / 33 : ℝ) - x) ^ 5 +
              (82673652066934 / 630187371 : ℝ) * (x - (16 / 87 : ℝ)) * ((28 / 33 : ℝ) - x) ^ 4 +
              (89108669487524 / 239036589 : ℝ) * (x - (16 / 87 : ℝ)) ^ 2 * ((28 / 33 : ℝ) - x) ^ 3 +
              (31930475589740 / 90669051 : ℝ) * (x - (16 / 87 : ℝ)) ^ 3 * ((28 / 33 : ℝ) - x) ^ 2 +
              (3808375417138 / 34391709 : ℝ) * (x - (16 / 87 : ℝ)) ^ 4 * ((28 / 33 : ℝ) - x) +
              (1767015230 / 13045131 : ℝ) * (x - (16 / 87 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (17 / 20 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (17 / 20 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (17 / 20 : ℝ)) ^ 5 * pairDerivPoly 13 91 88 22 168 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (17 / 20 : ℝ)) ^ 5 * pairDerivPoly 13 91 88 22 168 x =
            -((362278 / 3125 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (1020500989 / 40000 : ℝ) * (x - (17 / 20 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (421756361 / 4000 : ℝ) * (x - (17 / 20 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (4104098 / 25 : ℝ) * (x - (17 / 20 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (567407 / 5 : ℝ) * (x - (17 / 20 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (29360 : ℝ) * (x - (17 / 20 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (362278 / 3125 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (1020500989 / 40000 : ℝ) * (x - (17 / 20 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (421756361 / 4000 : ℝ) * (x - (17 / 20 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (4104098 / 25 : ℝ) * (x - (17 / 20 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (567407 / 5 : ℝ) * (x - (17 / 20 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (29360 : ℝ) * (x - (17 / 20 : ℝ)) ^ 5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-! ### Section 3: `baseLcm` Evaluations & `k = 9` (`n = 8`) Threshold Certificates -/

theorem baseLcm_eight : baseLcm 8 = 2520 := by
  unfold baseLcm
  have hset : Finset.Icc 2 9 = {2, 3, 4, 5, 6, 7, 8, 9} := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hset]; decide

theorem baseLcm_nine : baseLcm 9 = 2520 := by
  unfold baseLcm
  have hset : Finset.Icc 2 10 = {2, 3, 4, 5, 6, 7, 8, 9, 10} := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hset]; decide

theorem baseLcm_ten : baseLcm 10 = 27720 := by
  unfold baseLcm
  have hset : Finset.Icc 2 11 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hset]; decide

theorem baseLcm_eleven : baseLcm 11 = 27720 := by
  unfold baseLcm
  have hset : Finset.Icc 2 12 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hset]; decide

theorem baseLcm_twelve : baseLcm 12 = 360360 := by
  unfold baseLcm
  have hset : Finset.Icc 2 13 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hset]; decide

theorem baseLcm_thirteen : baseLcm 13 = 360360 := by
  unfold baseLcm
  have hset : Finset.Icc 2 14 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hset]; decide

theorem baseLcm_fourteen : baseLcm 14 = 360360 := by
  unfold baseLcm
  have hset : Finset.Icc 2 15 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hset]; decide

theorem baseLcm_fifteen : baseLcm 15 = 720720 := by
  unfold baseLcm
  have hset : Finset.Icc 2 16 =
      {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16} := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hset]; decide

theorem baseLcm_sixteen : baseLcm 16 = 12252240 := by
  unfold baseLcm
  have hset : Finset.Icc 2 17 =
      {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17} := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hset]; decide

theorem baseLcm_seventeen : baseLcm 17 = 12252240 := by
  unfold baseLcm
  have hset : Finset.Icc 2 18 =
      {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18} := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hset]; decide

theorem baseLcm_eighteen : baseLcm 18 = 232792560 := by
  unfold baseLcm
  have hset : Finset.Icc 2 19 =
      {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19} := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hset]; decide

/-- Strict-level-1 prime list for `k = 9` (`n = 8`, `H₀ = 228`):
18 primes `{17, 53, …, 179}` (`p = 17` closes at `ℓ = 36`, `[2, 2, 3, 3]`; remaining
primes close at `ℓ = 9`, `[3, 3]`). -/
def primesEight : List ℕ :=
  [17, 53, 71, 89, 97, 101, 107, 113, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179]

/-- Alternative strict-level-1 prime list for `k = 9` (`n = 8`, `H₀ = 228`) dropping `17`
in favor of `181` so every prime can use the uniform `ℓ = 9` (`[3, 3]`) chain. -/
def primesEightUniform : List ℕ :=
  [53, 71, 89, 97, 101, 107, 113, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181]

/-- **18-Prime Threshold Certificate for `k = 9` (`n = 8` moving, `H₀ = 228`):**
`2520 * ∏_{p ∈ primesEight} p` exceeds the speed-adapted ellipsoid + `C1` bound. -/
theorem flag_ellipsoid_threshold_eight :
    1 ≤ (((2520 * 17 * 53 * 71 * 89 * 97 * 101 * 107 * 113 * 131 * 137 * 139 *
          149 * 151 * 157 * 163 * 167 * 173 * 179 : ℕ) : ℚ) ^ 2) *
      (((228 : ℚ) * flagK 8) ^ 8) := by
  norm_num [flagK, Fin.prod_univ_succ, flagC, flagB]

/-- **18-Prime Uniform-Level Threshold Certificate for `k = 9` (`n = 8`, `H₀ = 228`, `ℓ = 9`):**
`2520 * ∏_{p ∈ primesEightUniform} p` exceeds the speed-adapted ellipsoid + `C1` bound. -/
theorem flag_ellipsoid_threshold_eight_uniform :
    1 ≤ (((2520 * 53 * 71 * 89 * 97 * 101 * 107 * 113 * 131 * 137 * 139 *
          149 * 151 * 157 * 163 * 167 * 173 * 179 * 181 : ℕ) : ℚ) ^ 2) *
      (((228 : ℚ) * flagK 8) ^ 8) := by
  norm_num [flagK, Fin.prod_univ_succ, flagC, flagB]

/-! ### `k = 10` (`n = 9`, `H₀ = 316`) threshold -/

/-- Greedy smallest-prime list for `k = 10` (`n = 9`, `H₀ = 316`) starting at `53`
(same floor as the uniform `k = 9` list). 26 primes `{53, …, 179}`; `baseLcm 9 = 2520`.
This is only the product-bound certificate — emptiness of `I(9, ell, p)` is separate. -/
def primesNine : List ℕ :=
  [53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
    149, 151, 157, 163, 167, 173, 179]

/-- **26-Prime Threshold Certificate for `k = 10` (`n = 9` moving, `H₀ = 316`):**
`2520 * ∏_{p ∈ primesNine} p` exceeds the speed-adapted ellipsoid + `C1` bound. -/
theorem flag_ellipsoid_threshold_nine :
    1 ≤ (((2520 * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 * 89 * 97 * 101 * 103 *
          107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 * 151 * 157 * 163 * 167 *
          173 * 179 : ℕ) : ℚ) ^ 2) *
      (((316 : ℚ) * flagK 9) ^ 9) := by
  norm_num [flagK, Fin.prod_univ_succ, flagC, flagB]

end LonelyRunner
