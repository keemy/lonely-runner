module

public import LonelyRunner.Sieve.ProductBoundExt

@[expose] public section

/-!
# Higher-`k` speed-product bounds (`k = 15..19`, `n = 14..18`)

Bernstein-certified speed-adapted ellipsoid + `C1` bounds, extending
`ProductBoundExt` without modifying the published `k ≤ 14` `H₀` values.
`flagC_pos_all` / `flagC_ratio_le_21` already cover `n ≤ 21`.
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace LonelyRunner

open scoped BigOperators

/-- Pair endpoint box `C * (n-2)^Cp ≤ 2^Ap * (n²-2n-1)^M`, cleared to `ℕ`.
`norm_num` on `ℝ`/`ℚ` times out once `Cp = 2 K (n-1)` hits ~270; `native_decide`
evaluates `Nat.pow` in the interpreter. -/
theorem pair_hat1_of_nat {n M Ap Cp C : ℕ} (hn : 3 ≤ n)
    (h : C * (n - 2) ^ Cp ≤ 2 ^ Ap * (n * n - 2 * n - 1) ^ M) :
    (C : ℝ) * ((n : ℝ) - 2) ^ Cp ≤
      (2 : ℝ) ^ Ap * ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 1) ^ M := by
  have h2 : 2 ≤ n := by omega
  have hnn : 2 * n ≤ n * n := Nat.mul_le_mul_right n h2
  have h1 : 1 ≤ n * n - 2 * n := by
    have hmul : n * n - 2 * n = n * (n - 2) := by
      rw [mul_comm 2 n, ← Nat.mul_sub_left_distrib]
    rw [hmul]
    exact Nat.mul_le_mul (by omega : 1 ≤ n) (by omega : 1 ≤ n - 2)
  have hn2 : (n : ℝ) - 2 = ((n - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub h2, Nat.cast_two]
  have hR : (n : ℝ) ^ 2 - 2 * (n : ℝ) - 1 = ((n * n - 2 * n - 1 : ℕ) : ℝ) := by
    have hinner : ((n * n - 2 * n : ℕ) : ℝ) = (n : ℝ) ^ 2 - 2 * n := by
      rw [Nat.cast_sub hnn, Nat.cast_mul, Nat.cast_mul, Nat.cast_two, pow_two]
    have houter : ((n * n - 2 * n - 1 : ℕ) : ℝ) =
        ((n * n - 2 * n : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [houter, hinner]
  rw [hn2, hR]
  exact_mod_cast h

/-- Pair interior box, cleared to `ℕ`. `zl = zl_n / zl_d`, `zh = zh_n / zh_d`. -/
theorem pair_hbox_of_nat
    (n M Ap Bp Cp C zl_n zl_d zh_n zh_d : ℕ)
    (hzld : 0 < zl_d) (hzhd : 0 < zh_d)
    (hzl : zl_n ≤ zl_d) (_hzh : zh_n ≤ zh_d)
    (hL : 2 * zl_n < n * zl_d)
    (hR : zh_n * zh_n + 2 * n * zh_n * zh_d < n * n * zh_d * zh_d)
    (h : C * zh_n ^ Bp * (n * zl_d - 2 * zl_n) ^ Cp *
           (zl_d ^ 2) ^ Ap * (zh_d ^ 2) ^ M
         ≤ zh_d ^ Bp * zl_d ^ Cp *
           (zl_d * zl_d + 2 * zl_n * zl_d - zl_n * zl_n) ^ Ap *
           (n * n * zh_d * zh_d - 2 * n * zh_n * zh_d - zh_n * zh_n) ^ M) :
    (C : ℝ) * (((zh_n : ℝ) / zh_d) ^ Bp) *
        (((n : ℝ) - 2 * ((zl_n : ℝ) / zl_d)) ^ Cp) ≤
      shapeQ ((zl_n : ℝ) / zl_d) ^ Ap *
        (((n : ℝ) ^ 2 - 2 * (n : ℝ) * ((zh_n : ℝ) / zh_d) -
          ((zh_n : ℝ) / zh_d) ^ 2) ^ M) := by
  unfold shapeQ
  have hzlR : (0 : ℝ) < zl_d := Nat.cast_pos.mpr hzld
  have hzhR : (0 : ℝ) < zh_d := Nat.cast_pos.mpr hzhd
  have hLle : 2 * zl_n ≤ n * zl_d := Nat.le_of_lt hL
  have hQle : zl_n * zl_n ≤ zl_d * zl_d + 2 * zl_n * zl_d :=
    le_trans (Nat.mul_le_mul hzl hzl) (Nat.le_add_right _ _)
  have hRle : zh_n * zh_n + 2 * n * zh_n * zh_d ≤ n * n * zh_d * zh_d :=
    Nat.le_of_lt hR
  have hLcast : (n : ℝ) - 2 * ((zl_n : ℝ) / zl_d) =
      ((n * zl_d - 2 * zl_n : ℕ) : ℝ) / zl_d := by
    rw [Nat.cast_sub hLle]; push_cast; field_simp
  have hQcast : (1 : ℝ) + 2 * ((zl_n : ℝ) / zl_d) - ((zl_n : ℝ) / zl_d) ^ 2 =
      ((zl_d * zl_d + 2 * zl_n * zl_d - zl_n * zl_n : ℕ) : ℝ) / (zl_d : ℝ) ^ 2 := by
    rw [Nat.cast_sub hQle]; push_cast; field_simp
  have hRcast :
      (n : ℝ) ^ 2 - 2 * (n : ℝ) * ((zh_n : ℝ) / zh_d) - ((zh_n : ℝ) / zh_d) ^ 2 =
        ((n * n * zh_d * zh_d - 2 * n * zh_n * zh_d - zh_n * zh_n : ℕ) : ℝ) /
          (zh_d : ℝ) ^ 2 := by
    have hform : n * n * zh_d * zh_d - 2 * n * zh_n * zh_d - zh_n * zh_n =
        n * n * zh_d * zh_d - (2 * n * zh_n * zh_d + zh_n * zh_n) :=
      Nat.sub_sub _ _ _
    have hsumle : 2 * n * zh_n * zh_d + zh_n * zh_n ≤ n * n * zh_d * zh_d := by
      simpa [add_comm] using hRle
    rw [hform, Nat.cast_sub hsumle]; push_cast; field_simp; ring
  rw [div_pow, hLcast, div_pow, hQcast, div_pow, hRcast, div_pow]
  field_simp
  exact_mod_cast h


/-- **Sharp Speed-Adapted Ellipsoid + `C1` Bound for `n = 14` (`k = 15` runners, `H₀ = 961`):**
`(speedProd v : ℚ) ^ 2 * (961 * flagK 14) ^ 14 < 1`. -/
theorem ellipsoid_speed_product_bound_fourteen
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 14 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((961 : ℚ) * flagK 14) ^ 14) < 1 := by
  refine ellipsoid_speed_product_bound (K := 8) (p₁ := 97) (p₂ := 4) (pm := 1)
    (Cm := 17489277510041964508320) (Cp := 311435653638956381476654015410674192105462334221693) (H₀ := 961)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega)) hv_pos hprim hce
  · -- Middle factor: `A = 111`, `B = 14`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 111) (B := 14) (r₁l := (16 / 203)) (r₁h := (19 / 241))
      (r₂l := (111 / 130)) (r₂h := (187 / 219)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (16 / 203 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (16 / 203 : ℝ) ^ 2 := by norm_num
        suffices h : (16 / 203 : ℝ) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (16 / 203 : ℝ) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) =
            -((14 : ℝ) * ((16 / 203 : ℝ) - x) ^2 +
              (2580 / 203 : ℝ) * ((16 / 203 : ℝ) - x) * x +
              (62 / 41209 : ℝ) * x ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (14 : ℝ) * ((16 / 203 : ℝ) - x) ^2 +
              (2580 / 203 : ℝ) * ((16 / 203 : ℝ) - x) * x +
              (62 / 41209 : ℝ) * x ^2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (19 / 241 : ℝ) := by linarith
        have hb : 0 ≤ (111 / 130 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((111 / 130 : ℝ) - (19 / 241 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((111 / 130 : ℝ) - (19 / 241 : ℝ)) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((111 / 130 : ℝ) - (19 / 241 : ℝ)) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) =
            (104 / 58081 : ℝ) * ((111 / 130 : ℝ) - x) ^2 +
              (391429 / 3133 : ℝ) * ((111 / 130 : ℝ) - x) * (x - (19 / 241 : ℝ)) +
              (1 / 325 : ℝ) * (x - (19 / 241 : ℝ)) ^2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (187 / 219 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (187 / 219 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (187 / 219 : ℝ)) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (187 / 219 : ℝ)) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) =
            -((124 / 47961 : ℝ) * ((1 : ℝ) - x) ^2 +
              (1720 / 73 : ℝ) * ((1 : ℝ) - x) * (x - (187 / 219 : ℝ)) +
              (28 : ℝ) * (x - (187 / 219 : ℝ)) ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (124 / 47961 : ℝ) * ((1 : ℝ) - x) ^2 +
              (1720 / 73 : ℝ) * ((1 : ℝ) - x) * (x - (187 / 219 : ℝ)) +
              (28 : ℝ) * (x - (187 / 219 : ℝ)) ^2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 112`, `Ap = 108`, `Bp = 24`, `Cp = 208`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 14) (M := 112) (Ap := 108) (Bp := 24) (Cp := 208)
      (z₁l := (41 / 267)) (z₁h := (43 / 280)) (z₂l := (98 / 111)) (z₂h := (181 / 205))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (41 / 267 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (41 / 267 : ℝ) ^ 5 := by norm_num
        suffices h : (41 / 267 : ℝ) ^ 5 * pairDerivPoly 14 112 108 24 208 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (41 / 267 : ℝ) ^ 5 * pairDerivPoly 14 112 108 24 208 x =
            -((65856 : ℝ) * ((41 / 267 : ℝ) - x) ^5 +
              (22234240 / 89 : ℝ) * ((41 / 267 : ℝ) - x) ^4 * x +
              (25286944816 / 71289 : ℝ) * ((41 / 267 : ℝ) - x) ^3 * x ^2 +
              (1417289049488 / 6344721 : ℝ) * ((41 / 267 : ℝ) - x) ^2 * x ^3 +
              (267532439729536 / 5082121521 : ℝ) * ((41 / 267 : ℝ) - x) * x ^4 +
              (6101070450112 / 1356926446107 : ℝ) * x ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (65856 : ℝ) * ((41 / 267 : ℝ) - x) ^5 +
              (22234240 / 89 : ℝ) * ((41 / 267 : ℝ) - x) ^4 * x +
              (25286944816 / 71289 : ℝ) * ((41 / 267 : ℝ) - x) ^3 * x ^2 +
              (1417289049488 / 6344721 : ℝ) * ((41 / 267 : ℝ) - x) ^2 * x ^3 +
              (267532439729536 / 5082121521 : ℝ) * ((41 / 267 : ℝ) - x) * x ^4 +
              (6101070450112 / 1356926446107 : ℝ) * x ^5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (43 / 280 : ℝ) := by linarith
        have hb : 0 ≤ (98 / 111 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((98 / 111 : ℝ) - (43 / 280 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((98 / 111 : ℝ) - (43 / 280 : ℝ)) ^ 5 * pairDerivPoly 14 112 108 24 208 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((98 / 111 : ℝ) - (43 / 280 : ℝ)) ^ 5 * pairDerivPoly 14 112 108 24 208 x =
            (4691510461 / 53782400000 : ℝ) * ((98 / 111 : ℝ) - x) ^5 +
              (10656233419038343 / 42641760000 : ℝ) * ((98 / 111 : ℝ) - x) ^4 * (x - (43 / 280 : ℝ)) +
              (41648428235777 / 58695875 : ℝ) * ((98 / 111 : ℝ) - x) ^3 * (x - (43 / 280 : ℝ)) ^2 +
              (71201489489477 / 106371300 : ℝ) * ((98 / 111 : ℝ) - x) ^2 * (x - (43 / 280 : ℝ)) ^3 +
              (4303937068928 / 20514465 : ℝ) * ((98 / 111 : ℝ) - x) * (x - (43 / 280 : ℝ)) ^4 +
              (145786788224 / 16850581551 : ℝ) * (x - (43 / 280 : ℝ)) ^5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (181 / 205 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (181 / 205 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (181 / 205 : ℝ)) ^ 5 * pairDerivPoly 14 112 108 24 208 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (181 / 205 : ℝ)) ^ 5 * pairDerivPoly 14 112 108 24 208 x =
            -((1443957477376 / 362050628125 : ℝ) * ((1 : ℝ) - x) ^5 +
              (59508007227392 / 1766100625 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (181 / 205 : ℝ)) +
              (1198470132736 / 8615125 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (181 / 205 : ℝ)) ^2 +
              (9037253632 / 42025 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (181 / 205 : ℝ)) ^3 +
              (30239744 / 205 : ℝ) * ((1 : ℝ) - x) * (x - (181 / 205 : ℝ)) ^4 +
              (37888 : ℝ) * (x - (181 / 205 : ℝ)) ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (1443957477376 / 362050628125 : ℝ) * ((1 : ℝ) - x) ^5 +
              (59508007227392 / 1766100625 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (181 / 205 : ℝ)) +
              (1198470132736 / 8615125 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (181 / 205 : ℝ)) ^2 +
              (9037253632 / 42025 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (181 / 205 : ℝ)) ^3 +
              (30239744 / 205 : ℝ) * ((1 : ℝ) - x) * (x - (181 / 205 : ℝ)) ^4 +
              (37888 : ℝ) * (x - (181 / 205 : ℝ)) ^5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-- **Sharp Speed-Adapted Ellipsoid + `C1` Bound for `n = 15` (`k = 16` runners, `H₀ = 1133`):**
`(speedProd v : ℚ) ^ 2 * (1133 * flagK 15) ^ 15 < 1`. -/
theorem ellipsoid_speed_product_bound_fifteen
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 15 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((1133 : ℚ) * flagK 15) ^ 15) < 1 := by
  refine ellipsoid_speed_product_bound (K := 9) (p₁ := 119) (p₂ := 4) (pm := 1)
    (Cm := 70031722633168980542037331) (Cp := 154307806531156616568690494074802067540112106731255770572774) (H₀ := 1133)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega)) hv_pos hprim hce
  · -- Middle factor: `A = 134`, `B = 16`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 134) (B := 16) (r₁l := (27 / 367)) (r₁h := (22 / 299))
      (r₂l := (277 / 321)) (r₂h := (170 / 197)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (27 / 367 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (27 / 367 : ℝ) ^ 2 := by norm_num
        suffices h : (27 / 367 : ℝ) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (27 / 367 : ℝ) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            -((16 : ℝ) * ((27 / 367 : ℝ) - x) ^2 +
              (5372 / 367 : ℝ) * ((27 / 367 : ℝ) - x) * x +
              (208 / 134689 : ℝ) * x ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (16 : ℝ) * ((27 / 367 : ℝ) - x) ^2 +
              (5372 / 367 : ℝ) * ((27 / 367 : ℝ) - x) * x +
              (208 / 134689 : ℝ) * x ^2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (22 / 299 : ℝ) := by linarith
        have hb : 0 ≤ (277 / 321 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((277 / 321 : ℝ) - (22 / 299 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((277 / 321 : ℝ) - (22 / 299 : ℝ)) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((277 / 321 : ℝ) - (22 / 299 : ℝ)) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            (24 / 89401 : ℝ) * ((277 / 321 : ℝ) - x) ^2 +
              (15070156 / 95979 : ℝ) * ((277 / 321 : ℝ) - x) * (x - (22 / 299 : ℝ)) +
              (16 / 34347 : ℝ) * (x - (22 / 299 : ℝ)) ^2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (170 / 197 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (170 / 197 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (170 / 197 : ℝ)) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (170 / 197 : ℝ)) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            -((104 / 38809 : ℝ) * ((1 : ℝ) - x) ^2 +
              (5372 / 197 : ℝ) * ((1 : ℝ) - x) * (x - (170 / 197 : ℝ)) +
              (32 : ℝ) * (x - (170 / 197 : ℝ)) ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (104 / 38809 : ℝ) * ((1 : ℝ) - x) ^2 +
              (5372 / 197 : ℝ) * ((1 : ℝ) - x) * (x - (170 / 197 : ℝ)) +
              (32 : ℝ) * (x - (170 / 197 : ℝ)) ^2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 135`, `Ap = 131`, `Bp = 28`, `Cp = 252`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 15) (M := 135) (Ap := 131) (Bp := 28) (Cp := 252)
      (z₁l := (27 / 185)) (z₁h := (47 / 322)) (z₂l := (84 / 95)) (z₂h := (275 / 311))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (27 / 185 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (27 / 185 : ℝ) ^ 5 := by norm_num
        suffices h : (27 / 185 : ℝ) ^ 5 * pairDerivPoly 15 135 131 28 252 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (27 / 185 : ℝ) ^ 5 * pairDerivPoly 15 135 131 28 252 x =
            -((94500 : ℝ) * ((27 / 185 : ℝ) - x) ^5 +
              (13307760 / 37 : ℝ) * ((27 / 185 : ℝ) - x) ^4 * x +
              (3507839244 / 6845 : ℝ) * ((27 / 185 : ℝ) - x) ^3 * x ^2 +
              (410208346224 / 1266325 : ℝ) * ((27 / 185 : ℝ) - x) ^2 * x ^3 +
              (89779672317816 / 1171350625 : ℝ) * ((27 / 185 : ℝ) - x) * x ^4 +
              (1828964333088 / 216699865625 : ℝ) * x ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (94500 : ℝ) * ((27 / 185 : ℝ) - x) ^5 +
              (13307760 / 37 : ℝ) * ((27 / 185 : ℝ) - x) ^4 * x +
              (3507839244 / 6845 : ℝ) * ((27 / 185 : ℝ) - x) ^3 * x ^2 +
              (410208346224 / 1266325 : ℝ) * ((27 / 185 : ℝ) - x) ^2 * x ^3 +
              (89779672317816 / 1171350625 : ℝ) * ((27 / 185 : ℝ) - x) * x ^4 +
              (1828964333088 / 216699865625 : ℝ) * x ^5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (47 / 322 : ℝ) := by linarith
        have hb : 0 ≤ (84 / 95 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((84 / 95 : ℝ) - (47 / 322 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((84 / 95 : ℝ) - (47 / 322 : ℝ)) ^ 5 * pairDerivPoly 15 135 131 28 252 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((84 / 95 : ℝ) - (47 / 322 : ℝ)) ^ 5 * pairDerivPoly 15 135 131 28 252 x =
            (22922871975 / 61814638172 : ℝ) * ((84 / 95 : ℝ) - x) ^5 +
              (24732526876482454 / 63830332895 : ℝ) * ((84 / 95 : ℝ) - x) ^4 * (x - (47 / 322 : ℝ)) +
              (83144718261377273 / 75327722050 : ℝ) * ((84 / 95 : ℝ) - x) ^3 * (x - (47 / 322 : ℝ)) ^2 +
              (23225167688459949 / 22224017375 : ℝ) * ((84 / 95 : ℝ) - x) ^2 * (x - (47 / 322 : ℝ)) ^3 +
              (4312542882998214 / 13113550625 : ℝ) * ((84 / 95 : ℝ) - x) * (x - (47 / 322 : ℝ)) ^4 +
              (27256588884 / 7737809375 : ℝ) * (x - (47 / 322 : ℝ)) ^5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (275 / 311 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (275 / 311 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (275 / 311 : ℝ)) ^ 5 * pairDerivPoly 15 135 131 28 252 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (275 / 311 : ℝ)) ^ 5 * pairDerivPoly 15 135 131 28 252 x =
            -((33617009042000 / 2909390022551 : ℝ) * ((1 : ℝ) - x) ^5 +
              (482936933704400 / 9354951841 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (275 / 311 : ℝ)) +
              (6407869851680 / 30080231 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (275 / 311 : ℝ)) ^2 +
              (31843154080 / 96721 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (275 / 311 : ℝ)) ^3 +
              (70227856 / 311 : ℝ) * ((1 : ℝ) - x) * (x - (275 / 311 : ℝ)) ^4 +
              (58000 : ℝ) * (x - (275 / 311 : ℝ)) ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (33617009042000 / 2909390022551 : ℝ) * ((1 : ℝ) - x) ^5 +
              (482936933704400 / 9354951841 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (275 / 311 : ℝ)) +
              (6407869851680 / 30080231 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (275 / 311 : ℝ)) ^2 +
              (31843154080 / 96721 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (275 / 311 : ℝ)) ^3 +
              (70227856 / 311 : ℝ) * ((1 : ℝ) - x) * (x - (275 / 311 : ℝ)) ^4 +
              (58000 : ℝ) * (x - (275 / 311 : ℝ)) ^5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-- **Sharp Speed-Adapted Ellipsoid + `C1` Bound for `n = 16` (`k = 17` runners, `H₀ = 1320`):**
`(speedProd v : ℚ) ^ 2 * (1320 * flagK 16) ^ 16 < 1`. -/
theorem ellipsoid_speed_product_bound_sixteen
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((1320 : ℚ) * flagK 16) ^ 16) < 1 := by
  refine ellipsoid_speed_product_bound (K := 9) (p₁ := 127) (p₂ := 4) (pm := 1)
    (Cm := 220798552032138245004479671) (Cp := 3871327305132546708101277280948640813810843034618190713463998) (H₀ := 1320)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega)) hv_pos hprim hce
  · -- Middle factor: `A = 143`, `B = 16`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 143) (B := 16) (r₁l := (26 / 383)) (r₁h := (11 / 162))
      (r₂l := (151 / 173)) (r₂h := (254 / 291)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (26 / 383 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (26 / 383 : ℝ) ^ 2 := by norm_num
        suffices h : (26 / 383 : ℝ) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (26 / 383 : ℝ) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            -((16 : ℝ) * ((26 / 383 : ℝ) - x) ^2 +
              (5652 / 383 : ℝ) * ((26 / 383 : ℝ) - x) * x +
              (212 / 146689 : ℝ) * x ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (16 : ℝ) * ((26 / 383 : ℝ) - x) ^2 +
              (5652 / 383 : ℝ) * ((26 / 383 : ℝ) - x) * x +
              (212 / 146689 : ℝ) * x ^2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (11 / 162 : ℝ) := by linarith
        have hb : 0 ≤ (151 / 173 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((151 / 173 : ℝ) - (11 / 162 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((151 / 173 : ℝ) - (11 / 162 : ℝ)) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((151 / 173 : ℝ) - (11 / 162 : ℝ)) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            (1 / 486 : ℝ) * ((151 / 173 : ℝ) - x) ^2 +
              (2451469 / 14013 : ℝ) * ((151 / 173 : ℝ) - x) * (x - (11 / 162 : ℝ)) +
              (108 / 29929 : ℝ) * (x - (11 / 162 : ℝ)) ^2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (254 / 291 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (254 / 291 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (254 / 291 : ℝ)) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (254 / 291 : ℝ)) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            -((20 / 28227 : ℝ) * ((1 : ℝ) - x) ^2 +
              (8042 / 291 : ℝ) * ((1 : ℝ) - x) * (x - (254 / 291 : ℝ)) +
              (32 : ℝ) * (x - (254 / 291 : ℝ)) ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (20 / 28227 : ℝ) * ((1 : ℝ) - x) ^2 +
              (8042 / 291 : ℝ) * ((1 : ℝ) - x) * (x - (254 / 291 : ℝ)) +
              (32 : ℝ) * (x - (254 / 291 : ℝ)) ^2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 144`, `Ap = 140`, `Bp = 28`, `Cp = 270`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 16) (M := 144) (Ap := 140) (Bp := 28) (Cp := 270)
      (z₁l := (53 / 398)) (z₁h := (2 / 15)) (z₂l := (205 / 229)) (z₂h := (299 / 334))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (53 / 398 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (53 / 398 : ℝ) ^ 5 := by norm_num
        suffices h : (53 / 398 : ℝ) ^ 5 * pairDerivPoly 16 144 140 28 270 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (53 / 398 : ℝ) ^ 5 * pairDerivPoly 16 144 140 28 270 x =
            -((114688 : ℝ) * ((53 / 398 : ℝ) - x) ^5 +
              (87331328 / 199 : ℝ) * ((53 / 398 : ℝ) - x) ^4 * x +
              (24903313968 / 39601 : ℝ) * ((53 / 398 : ℝ) - x) ^3 * x ^2 +
              (6303205181409 / 15761198 : ℝ) * ((53 / 398 : ℝ) - x) ^2 * x ^3 +
              (298700996525173 / 3136478402 : ℝ) * ((53 / 398 : ℝ) - x) * x ^4 +
              (20371232847755 / 2496636807992 : ℝ) * x ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (114688 : ℝ) * ((53 / 398 : ℝ) - x) ^5 +
              (87331328 / 199 : ℝ) * ((53 / 398 : ℝ) - x) ^4 * x +
              (24903313968 / 39601 : ℝ) * ((53 / 398 : ℝ) - x) ^3 * x ^2 +
              (6303205181409 / 15761198 : ℝ) * ((53 / 398 : ℝ) - x) ^2 * x ^3 +
              (298700996525173 / 3136478402 : ℝ) * ((53 / 398 : ℝ) - x) * x ^4 +
              (20371232847755 / 2496636807992 : ℝ) * x ^5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (2 / 15 : ℝ) := by linarith
        have hb : 0 ≤ (205 / 229 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((205 / 229 : ℝ) - (2 / 15 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((205 / 229 : ℝ) - (2 / 15 : ℝ)) ^ 5 * pairDerivPoly 16 144 140 28 270 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((205 / 229 : ℝ) - (2 / 15 : ℝ)) ^ 5 * pairDerivPoly 16 144 140 28 270 x =
            (5647264 / 50625 : ℝ) * ((205 / 229 : ℝ) - x) ^5 +
              (6317116959184 / 11593125 : ℝ) * ((205 / 229 : ℝ) - x) ^4 * (x - (2 / 15 : ℝ)) +
              (275144414525512 / 176988375 : ℝ) * ((205 / 229 : ℝ) - x) ^3 * (x - (2 / 15 : ℝ)) ^2 +
              (796995557528204 / 540404505 : ℝ) * ((205 / 229 : ℝ) - x) ^2 * (x - (2 / 15 : ℝ)) ^3 +
              (6395991370821552 / 13750292405 : ℝ) * ((205 / 229 : ℝ) - x) * (x - (2 / 15 : ℝ)) ^4 +
              (909984372728 / 629763392149 : ℝ) * (x - (2 / 15 : ℝ)) ^5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (299 / 334 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (299 / 334 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (299 / 334 : ℝ)) ^ 5 * pairDerivPoly 16 144 140 28 270 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (299 / 334 : ℝ)) ^ 5 * pairDerivPoly 16 144 140 28 270 x =
            -((6793342510365 / 1039135884856 : ℝ) * ((1 : ℝ) - x) ^5 +
              (199156207943985 / 3111185284 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (299 / 334 : ℝ)) +
              (2452479752585 / 9314926 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (299 / 334 : ℝ)) ^2 +
              (11312809185 / 27889 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (299 / 334 : ℝ)) ^3 +
              (46332220 / 167 : ℝ) * ((1 : ℝ) - x) * (x - (299 / 334 : ℝ)) ^4 +
              (71080 : ℝ) * (x - (299 / 334 : ℝ)) ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (6793342510365 / 1039135884856 : ℝ) * ((1 : ℝ) - x) ^5 +
              (199156207943985 / 3111185284 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (299 / 334 : ℝ)) +
              (2452479752585 / 9314926 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (299 / 334 : ℝ)) ^2 +
              (11312809185 / 27889 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (299 / 334 : ℝ)) ^3 +
              (46332220 / 167 : ℝ) * ((1 : ℝ) - x) * (x - (299 / 334 : ℝ)) ^4 +
              (71080 : ℝ) * (x - (299 / 334 : ℝ)) ^5 by positivity])
      (pair_hbox_of_nat 16 144 140 28 270
        3871327305132546708101277280948640813810843034618190713463998
        53 398 2 15 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by native_decide))
      (pair_hbox_of_nat 16 144 140 28 270
        3871327305132546708101277280948640813810843034618190713463998
        205 229 299 334 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by native_decide))
      (pair_hat1_of_nat (n := 16) (by omega) (by native_decide))

/-- **Sharp Speed-Adapted Ellipsoid + `C1` Bound for `n = 17` (`k = 18` runners, `H₀ = 1522`):**
`(speedProd v : ℚ) ^ 2 * (1522 * flagK 17) ^ 17 < 1`. -/
theorem ellipsoid_speed_product_bound_seventeen
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((1522 : ℚ) * flagK 17) ^ 17) < 1 := by
  refine ellipsoid_speed_product_bound (K := 10) (p₁ := 152) (p₂ := 4) (pm := 1)
    (Cm := 1149652945331041548834299576318) (Cp := 4428803573224240697880918971843438674702040887928905083734048564124027) (H₀ := 1522)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega)) hv_pos hprim hce
  · -- Middle factor: `A = 169`, `B = 18`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 169) (B := 18) (r₁l := (14 / 219)) (r₁h := (25 / 391))
      (r₂l := (183 / 208)) (r₂h := (205 / 233)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (14 / 219 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (14 / 219 : ℝ) ^ 2 := by norm_num
        suffices h : (14 / 219 : ℝ) ^ 2 *
            (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (14 / 219 : ℝ) ^ 2 *
            (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
            -((18 : ℝ) * ((14 / 219 : ℝ) - x) ^2 +
              (3656 / 219 : ℝ) * ((14 / 219 : ℝ) - x) * x +
              (86 / 47961 : ℝ) * x ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (18 : ℝ) * ((14 / 219 : ℝ) - x) ^2 +
              (3656 / 219 : ℝ) * ((14 / 219 : ℝ) - x) * x +
              (86 / 47961 : ℝ) * x ^2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (25 / 391 : ℝ) := by linarith
        have hb : 0 ≤ (183 / 208 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((183 / 208 : ℝ) - (25 / 391 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((183 / 208 : ℝ) - (25 / 391 : ℝ)) ^ 2 *
            (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((183 / 208 : ℝ) - (25 / 391 : ℝ)) ^ 2 *
            (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
            (192 / 152881 : ℝ) * ((183 / 208 : ℝ) - x) ^2 +
              (8661799 / 40664 : ℝ) * ((183 / 208 : ℝ) - x) * (x - (25 / 391 : ℝ)) +
              (3 / 1352 : ℝ) * (x - (25 / 391 : ℝ)) ^2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (205 / 233 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (205 / 233 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (205 / 233 : ℝ)) ^ 2 *
            (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (205 / 233 : ℝ)) ^ 2 *
            (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
            -((172 / 54289 : ℝ) * ((1 : ℝ) - x) ^2 +
              (7312 / 233 : ℝ) * ((1 : ℝ) - x) * (x - (205 / 233 : ℝ)) +
              (36 : ℝ) * (x - (205 / 233 : ℝ)) ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (172 / 54289 : ℝ) * ((1 : ℝ) - x) ^2 +
              (7312 / 233 : ℝ) * ((1 : ℝ) - x) * (x - (205 / 233 : ℝ)) +
              (36 : ℝ) * (x - (205 / 233 : ℝ)) ^2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 170`, `Ap = 166`, `Bp = 32`, `Cp = 320`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 17) (M := 170) (Ap := 166) (Bp := 32) (Cp := 320)
      (z₁l := (39 / 307)) (z₁h := (31 / 244)) (z₂l := (87 / 97)) (z₂h := (235 / 262))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (39 / 307 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (39 / 307 : ℝ) ^ 5 := by norm_num
        suffices h : (39 / 307 : ℝ) ^ 5 * pairDerivPoly 17 170 166 32 320 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (39 / 307 : ℝ) ^ 5 * pairDerivPoly 17 170 166 32 320 x =
            -((157216 : ℝ) * ((39 / 307 : ℝ) - x) ^5 +
              (185151896 / 307 : ℝ) * ((39 / 307 : ℝ) - x) ^4 * x +
              (81668086768 / 94249 : ℝ) * ((39 / 307 : ℝ) - x) ^3 * x ^2 +
              (15989253158488 / 28934443 : ℝ) * ((39 / 307 : ℝ) - x) ^2 * x ^3 +
              (1172410241610032 / 8882874001 : ℝ) * ((39 / 307 : ℝ) - x) * x ^4 +
              (33204391879312 / 2727042318307 : ℝ) * x ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (157216 : ℝ) * ((39 / 307 : ℝ) - x) ^5 +
              (185151896 / 307 : ℝ) * ((39 / 307 : ℝ) - x) ^4 * x +
              (81668086768 / 94249 : ℝ) * ((39 / 307 : ℝ) - x) ^3 * x ^2 +
              (15989253158488 / 28934443 : ℝ) * ((39 / 307 : ℝ) - x) ^2 * x ^3 +
              (1172410241610032 / 8882874001 : ℝ) * ((39 / 307 : ℝ) - x) * x ^4 +
              (33204391879312 / 2727042318307 : ℝ) * x ^5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (31 / 244 : ℝ) := by linarith
        have hb : 0 ≤ (87 / 97 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((87 / 97 : ℝ) - (31 / 244 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((87 / 97 : ℝ) - (31 / 244 : ℝ)) ^ 5 * pairDerivPoly 17 170 166 32 320 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((87 / 97 : ℝ) - (31 / 244 : ℝ)) ^ 5 * pairDerivPoly 17 170 166 32 320 x =
            (22800090265 / 13513540816 : ℝ) * ((87 / 97 : ℝ) - x) ^5 +
              (17179425665076261 / 21488745232 : ℝ) * ((87 / 97 : ℝ) - x) ^4 * (x - (31 / 244 : ℝ)) +
              (39085676712760121 / 17085313832 : ℝ) * ((87 / 97 : ℝ) - x) ^3 * (x - (31 / 244 : ℝ)) ^2 +
              (14785428844748061 / 6792112466 : ℝ) * ((87 / 97 : ℝ) - x) ^2 * (x - (31 / 244 : ℝ)) ^3 +
              (3719853438588416 / 5400286141 : ℝ) * ((87 / 97 : ℝ) - x) * (x - (31 / 244 : ℝ)) ^4 +
              (140591849840 / 8587340257 : ℝ) * (x - (31 / 244 : ℝ)) ^5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (235 / 262 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (235 / 262 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (235 / 262 : ℝ)) ^ 5 * pairDerivPoly 17 170 166 32 320 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (235 / 262 : ℝ)) ^ 5 * pairDerivPoly 17 170 166 32 320 x =
            -((726530561836 / 38579489651 : ℝ) * ((1 : ℝ) - x) ^5 +
              (27181599456139 / 294499921 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (235 / 262 : ℝ)) +
              (852843266551 / 2248091 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (235 / 262 : ℝ)) ^2 +
              (10025959970 / 17161 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (235 / 262 : ℝ)) ^3 +
              (52329872 / 131 : ℝ) * ((1 : ℝ) - x) * (x - (235 / 262 : ℝ)) ^4 +
              (102320 : ℝ) * (x - (235 / 262 : ℝ)) ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (726530561836 / 38579489651 : ℝ) * ((1 : ℝ) - x) ^5 +
              (27181599456139 / 294499921 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (235 / 262 : ℝ)) +
              (852843266551 / 2248091 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (235 / 262 : ℝ)) ^2 +
              (10025959970 / 17161 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (235 / 262 : ℝ)) ^3 +
              (52329872 / 131 : ℝ) * ((1 : ℝ) - x) * (x - (235 / 262 : ℝ)) ^4 +
              (102320 : ℝ) * (x - (235 / 262 : ℝ)) ^5 by positivity])
      (pair_hbox_of_nat 17 170 166 32 320
        4428803573224240697880918971843438674702040887928905083734048564124027
        39 307 31 244 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by native_decide))
      (pair_hbox_of_nat 17 170 166 32 320
        4428803573224240697880918971843438674702040887928905083734048564124027
        87 97 235 262 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by native_decide))
      (pair_hat1_of_nat (n := 17) (by omega) (by native_decide))

/-- **Sharp Speed-Adapted Ellipsoid + `C1` Bound for `n = 18` (`k = 19` runners, `H₀ = 1739`):**
`(speedProd v : ℚ) ^ 2 * (1739 * flagK 18) ^ 18 < 1`. -/
theorem ellipsoid_speed_product_bound_eighteen
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 18 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((1739 : ℚ) * flagK 18) ^ 18) < 1 := by
  refine ellipsoid_speed_product_bound (K := 10) (p₁ := 161) (p₂ := 4) (pm := 1)
    (Cm := 3561345109903368910473506112174) (Cp := 107011264384096327318489881511242064342466764335255251990498810068309815) (H₀ := 1739)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega)) hv_pos hprim hce
  · -- Middle factor: `A = 179`, `B = 18`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 179) (B := 18) (r₁l := (17 / 285)) (r₁h := (21 / 352))
      (r₂l := (197 / 222)) (r₂h := (134 / 151)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (17 / 285 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (17 / 285 : ℝ) ^ 2 := by norm_num
        suffices h : (17 / 285 : ℝ) ^ 2 *
            (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (17 / 285 : ℝ) ^ 2 *
            (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
            -((18 : ℝ) * ((17 / 285 : ℝ) - x) ^2 +
              (4786 / 285 : ℝ) * ((17 / 285 : ℝ) - x) * x +
              (44 / 16245 : ℝ) * x ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (18 : ℝ) * ((17 / 285 : ℝ) - x) ^2 +
              (4786 / 285 : ℝ) * ((17 / 285 : ℝ) - x) * x +
              (44 / 16245 : ℝ) * x ^2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (21 / 352 : ℝ) := by linarith
        have hb : 0 ≤ (197 / 222 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((197 / 222 : ℝ) - (21 / 352 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((197 / 222 : ℝ) - (21 / 352 : ℝ)) ^ 2 *
            (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((197 / 222 : ℝ) - (21 / 352 : ℝ)) ^ 2 *
            (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
            (3 / 30976 : ℝ) * ((197 / 222 : ℝ) - x) ^2 +
              (4550897 / 19536 : ℝ) * ((197 / 222 : ℝ) - x) * (x - (21 / 352 : ℝ)) +
              (44 / 12321 : ℝ) * (x - (21 / 352 : ℝ)) ^2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (134 / 151 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (134 / 151 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (134 / 151 : ℝ)) ^ 2 *
            (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (134 / 151 : ℝ)) ^ 2 *
            (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
            -((110 / 22801 : ℝ) * ((1 : ℝ) - x) ^2 +
              (4786 / 151 : ℝ) * ((1 : ℝ) - x) * (x - (134 / 151 : ℝ)) +
              (36 : ℝ) * (x - (134 / 151 : ℝ)) ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (110 / 22801 : ℝ) * ((1 : ℝ) - x) ^2 +
              (4786 / 151 : ℝ) * ((1 : ℝ) - x) * (x - (134 / 151 : ℝ)) +
              (36 : ℝ) * (x - (134 / 151 : ℝ)) ^2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 180`, `Ap = 176`, `Bp = 32`, `Cp = 340`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 18) (M := 180) (Ap := 176) (Bp := 32) (Cp := 340)
      (z₁l := (47 / 400)) (z₁h := (2 / 17)) (z₂l := (353 / 390)) (z₂h := (229 / 253))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (47 / 400 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (47 / 400 : ℝ) ^ 5 := by norm_num
        suffices h : (47 / 400 : ℝ) ^ 5 * pairDerivPoly 18 180 176 32 340 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (47 / 400 : ℝ) ^ 5 * pairDerivPoly 18 180 176 32 340 x =
            -((186624 : ℝ) * ((47 / 400 : ℝ) - x) ^5 +
              (17967744 / 25 : ℝ) * ((47 / 400 : ℝ) - x) ^4 * x +
              (10369274769 / 10000 : ℝ) * ((47 / 400 : ℝ) - x) ^3 * x ^2 +
              (5314340010417 / 8000000 : ℝ) * ((47 / 400 : ℝ) - x) ^2 * x ^3 +
              (127617079697117 / 800000000 : ℝ) * ((47 / 400 : ℝ) - x) * x ^4 +
              (18068594998559 / 256000000000 : ℝ) * x ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (186624 : ℝ) * ((47 / 400 : ℝ) - x) ^5 +
              (17967744 / 25 : ℝ) * ((47 / 400 : ℝ) - x) ^4 * x +
              (10369274769 / 10000 : ℝ) * ((47 / 400 : ℝ) - x) ^3 * x ^2 +
              (5314340010417 / 8000000 : ℝ) * ((47 / 400 : ℝ) - x) ^2 * x ^3 +
              (127617079697117 / 800000000 : ℝ) * ((47 / 400 : ℝ) - x) * x ^4 +
              (18068594998559 / 256000000000 : ℝ) * x ^5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (2 / 17 : ℝ) := by linarith
        have hb : 0 ≤ (353 / 390 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((353 / 390 : ℝ) - (2 / 17 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((353 / 390 : ℝ) - (2 / 17 : ℝ)) ^ 5 * pairDerivPoly 18 180 176 32 340 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((353 / 390 : ℝ) - (2 / 17 : ℝ)) ^ 5 * pairDerivPoly 18 180 176 32 340 x =
            (10739712 / 83521 : ℝ) * ((353 / 390 : ℝ) - x) ^5 +
              (17376708526096 / 16286595 : ℝ) * ((353 / 390 : ℝ) - x) ^4 * (x - (2 / 17 : ℝ)) +
              (571229157286952 / 186816825 : ℝ) * ((353 / 390 : ℝ) - x) ^3 * (x - (2 / 17 : ℝ)) ^2 +
              (231349111808151 / 79366625 : ℝ) * ((353 / 390 : ℝ) - x) ^2 * (x - (2 / 17 : ℝ)) ^3 +
              (22718587836557747 / 24580310625 : ℝ) * ((353 / 390 : ℝ) - x) * (x - (2 / 17 : ℝ)) ^4 +
              (160817480671 / 45112099500 : ℝ) * (x - (2 / 17 : ℝ)) ^5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (229 / 253 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (229 / 253 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (229 / 253 : ℝ)) ^ 5 * pairDerivPoly 18 180 176 32 340 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (229 / 253 : ℝ)) ^ 5 * pairDerivPoly 18 180 176 32 340 x =
            -((8634887903376 / 1036579476493 : ℝ) * ((1 : ℝ) - x) ^5 +
              (1803722007504 / 16194277 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (229 / 253 : ℝ)) +
              (7397319796896 / 16194277 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (229 / 253 : ℝ)) ^2 +
              (44928726048 / 64009 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (229 / 253 : ℝ)) ^3 +
              (121173456 / 253 : ℝ) * ((1 : ℝ) - x) * (x - (229 / 253 : ℝ)) ^4 +
              (122448 : ℝ) * (x - (229 / 253 : ℝ)) ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (8634887903376 / 1036579476493 : ℝ) * ((1 : ℝ) - x) ^5 +
              (1803722007504 / 16194277 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (229 / 253 : ℝ)) +
              (7397319796896 / 16194277 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (229 / 253 : ℝ)) ^2 +
              (44928726048 / 64009 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (229 / 253 : ℝ)) ^3 +
              (121173456 / 253 : ℝ) * ((1 : ℝ) - x) * (x - (229 / 253 : ℝ)) ^4 +
              (122448 : ℝ) * (x - (229 / 253 : ℝ)) ^5 by positivity])
      (pair_hbox_of_nat 18 180 176 32 340
        107011264384096327318489881511242064342466764335255251990498810068309815
        47 400 2 17 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by native_decide))
      (pair_hbox_of_nat 18 180 176 32 340
        107011264384096327318489881511242064342466764335255251990498810068309815
        353 390 229 253 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by native_decide))
      (pair_hat1_of_nat (n := 18) (by omega) (by native_decide))

end LonelyRunner
