module

public import LonelyRunner.Sieve.ExtAssemblyHigh
public import LonelyRunner.Sieve.RelationRank

@[expose] public section

/-!
# Tier A Relation-Rank Bounds for Lower Dimensions (`k = 6..16`, `n = 5..15`)

Companion module to `LonelyRunner.Sieve.RelationRank` (`k = 17, 18, 19`), covering the
remaining dimensions `k = 6..16` (`n = 5..15`), using strictly standard axioms
`[propext, Classical.choice, Quot.sound]`, zero `sorry`, and zero `native_decide`.

## Complete Classification for `k = 6..16` (`n = 5..15`)
1. **`k = 6..9` (`n = 5..8`):** `rieszDelta n < 0` (`rieszDelta_five_lt_zero` through
   `rieszDelta_eight_lt_zero`), so the discrete Riesz product is vacuous (satisfied by
   `T = {0}`, zero relations).
2. **`k = 10..13` (`n = 9..12`):** `0 < rieszDelta n < 3` (`0.236, 0.799, 1.464, 2.230`);
   a single weight-3 relation (`k = 10, 11`, `δ < 1`) or two disjoint weight-3 relations
   (`k = 12, 13`, `δ < 3`) already satisfy the Riesz inequality, so `r ≥ 3` does not close
   and rank-1/2 bounds sit above Euclidean.
3. **`k = 14` (`n = 13`, `δ ≥ 3.097`):** `checkOddDP` closes unconditionally (`D₃ = 81`),
   proving `relation_rank_speed_product_bound_thirteen` (`log B = 341.51`, `+1.72` vs Euc).
4. **`k = 15` (`n = 14`, `δ ≥ 4.066`):** `checkOddDP` closes unconditionally (`D₃ = 45`,
   exact theoretical `[3,3,5]` wall), proving `relation_rank_speed_product_bound_fourteen`
   (**`log B = 411.30`, `−2.05` nats vs Euclidean `413.35`**).
5. **`k = 16` (`n = 15`, `δ ≥ 5.137`):** Adding elementary `[3, 3, 5]` rigidity
   (`exists_e4_of_3355`, `riesz_335_V3_bound`, `checkSeq335_sound`, `checkOddDP335`)
   shatters the `D₃ = 45` wall and proves `relation_rank_speed_product_bound_fifteen`
   (**`log B = 487.46`, `−7.84` vs Euclidean `495.30`, `−5.04` vs `L₄` `492.50`**),
   **unconditionally dropping `p = 521`** (`primesFifteenRR`, 91 primes, `p ≤ 509`,
   `ln D = 490.19`, margin `+2.72`, all primes inside `BitSet4`'s `p ≤ 509` limit).
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### Section 1: Negative-Delta Barrier (`k = 6..9`) & Lower Bounds (`k = 14, 15, 16`) -/

section LowRieszDelta

private theorem nonneg_of_deriv_nonneg_Ici_low {f f' : ℝ → ℝ}
    (hd : ∀ u, HasDerivAt f (f' u) u) (hnn : ∀ u, 0 ≤ u → 0 ≤ f' u) (h0 : f 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [interior_Ici] at hu
        rw [(hd u).deriv]
        exact hnn u (le_of_lt hu))
  have hle := hm (Set.self_mem_Ici (a := (0 : ℝ))) ht ht
  linarith

/-- Degree-4 Taylor upper bound `cos x ≤ 1 - x²/2 + x⁴/24` for `x ≥ 0`. -/
theorem cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h1 : ∀ t, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht =>
    nonneg_of_deriv_nonneg_Ici_low
      (f := fun u => u - Real.sin u) (f' := fun u => 1 - Real.cos u)
      (fun u => (hasDerivAt_id u).sub (Real.hasDerivAt_sin u))
      (fun u _ => by linarith [Real.cos_le_one u]) (by simp) ht
  have h2 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht =>
    nonneg_of_deriv_nonneg_Ici_low
      (f := fun u => Real.cos u - (1 - u ^ 2 / 2)) (f' := fun u => u - Real.sin u)
      (fun u => by
        have h := (Real.hasDerivAt_cos u).sub ((hasDerivAt_const u (1 : ℝ)).sub
          ((hasDerivAt_pow 2 u).div_const 2))
        convert h using 1; norm_num; ring)
      h1 (by simp) ht
  have h3 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht =>
    nonneg_of_deriv_nonneg_Ici_low
      (f := fun u => Real.sin u - (u - u ^ 3 / 6)) (f' := fun u => Real.cos u - (1 - u ^ 2 / 2))
      (fun u => by
        have h : HasDerivAt (fun z => Real.sin z - (z - z ^ 3 / 6))
            (Real.cos u - (1 - (3 : ℕ) * u ^ (3 - 1) / 6)) u :=
          (Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))
        convert h using 1; norm_num; ring)
      h2 (by simp) ht
  have h4 : 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x :=
    nonneg_of_deriv_nonneg_Ici_low
      (f := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
      (f' := fun u => Real.sin u - (u - u ^ 3 / 6))
      (fun u => by
        have h : HasDerivAt (fun z => (1 - z ^ 2 / 2 + z ^ 4 / 24) - Real.cos z)
            ((0 - (2 : ℕ) * u ^ (2 - 1) / 2 + (4 : ℕ) * u ^ (4 - 1) / 24) - (-Real.sin u)) u :=
          (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
            ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)
        convert h using 1; norm_num; ring)
      h3 (by simp) hx
  linarith

/-- Helper: rational certificate that `rieszDelta n < 0` (discrete Riesz product vacuous). -/
theorem rieszDelta_lt_zero_of_lo {n : ℕ} (hn : 2 ≤ n) {x_lo : ℚ}
    (hx_pos : (0 : ℝ) < (x_lo : ℝ))
    (hx_le : (x_lo : ℝ) ≤ 2 * Real.pi / ((n : ℝ) + 1))
    (hx_le2 : 2 * Real.pi / ((n : ℝ) + 1) ≤ 2)
    (hcheck : (2 : ℚ) < ((n : ℚ) + 1) * (x_lo ^ 2 / 2 - x_lo ^ 4 / 24)) :
    rieszDelta n < 0 := by
  let x : ℝ := 2 * Real.pi / ((n : ℝ) + 1)
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have htay : x ^ 2 / 2 - x ^ 4 / 24 ≤ rieszEps n := by
    unfold rieszEps
    have := cos_le_taylor4 hx0
    linarith
  have hg_mono : (x_lo : ℝ) ^ 2 / 2 - (x_lo : ℝ) ^ 4 / 24 ≤ x ^ 2 / 2 - x ^ 4 / 24 := by
    have hm : MonotoneOn (fun t : ℝ => t ^ 2 / 2 - t ^ 4 / 24) (Set.Icc 0 2) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
        (fun t _ => by fun_prop)
        (fun t _ => by fun_prop)
        (fun t ht => by
          rw [interior_Icc] at ht
          have ht0 : 0 ≤ t := le_of_lt ht.1
          have ht2 : t ≤ 2 := le_of_lt ht.2
          have hd : HasDerivAt (fun u : ℝ => u ^ 2 / 2 - u ^ 4 / 24)
              (t * (1 - t ^ 2 / 6)) t := by
            have := ((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 4 t).div_const 24)
            convert this using 1; norm_num; ring
          rw [hd.deriv]
          have hsq : t ^ 2 ≤ 4 := by nlinarith
          nlinarith)
    exact hm ⟨le_of_lt hx_pos, le_trans hx_le hx_le2⟩ ⟨hx0, hx_le2⟩ hx_le
  have heps_ge : (x_lo : ℝ) ^ 2 / 2 - (x_lo : ℝ) ^ 4 / 24 ≤ rieszEps n := le_trans hg_mono htay
  have hcheckR : (2 : ℝ) < ((n : ℝ) + 1) * ((x_lo : ℝ) ^ 2 / 2 - (x_lo : ℝ) ^ 4 / 24) := by
    have h := Rat.cast_lt (K := ℝ).mpr hcheck
    simpa [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_pow] using h
  have hgt2 : (2 : ℝ) < ((n : ℝ) + 1) * rieszEps n := by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    nlinarith
  have heps_pos : 0 < rieszEps n := rieszEps_pos hn
  have hdiv : 1 / rieszEps n < ((n : ℝ) + 1) / 2 := by
    rw [div_lt_div_iff₀ heps_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  unfold rieszDelta
  linarith

theorem rieszDelta_five_lt_zero : rieszDelta 5 < 0 := by
  refine rieszDelta_lt_zero_of_lo (n := 5) (x_lo := 6283184 / 6000000) (by omega)
    (by norm_num) ?_ ?_ (by norm_num)
  · have hpi := Real.pi_gt_d6; push_cast; linarith
  · have hpi := Real.pi_lt_d6; push_cast; linarith

theorem rieszDelta_six_lt_zero : rieszDelta 6 < 0 := by
  refine rieszDelta_lt_zero_of_lo (n := 6) (x_lo := 6283184 / 7000000) (by omega)
    (by norm_num) ?_ ?_ (by norm_num)
  · have hpi := Real.pi_gt_d6; push_cast; linarith
  · have hpi := Real.pi_lt_d6; push_cast; linarith

theorem rieszDelta_seven_lt_zero : rieszDelta 7 < 0 := by
  refine rieszDelta_lt_zero_of_lo (n := 7) (x_lo := 6283184 / 8000000) (by omega)
    (by norm_num) ?_ ?_ (by norm_num)
  · have hpi := Real.pi_gt_d6; push_cast; linarith
  · have hpi := Real.pi_lt_d6; push_cast; linarith

theorem rieszDelta_eight_lt_zero : rieszDelta 8 < 0 := by
  refine rieszDelta_lt_zero_of_lo (n := 8) (x_lo := 6283184 / 9000000) (by omega)
    (by norm_num) ?_ ?_ (by norm_num)
  · have hpi := Real.pi_gt_d6; push_cast; linarith
  · have hpi := Real.pi_lt_d6; push_cast; linarith

theorem rieszDelta_thirteen_ge : (((3097 / 1000 : ℚ)) : ℝ) ≤ rieszDelta 13 := by
  refine rieszDelta_ge_of_hi (n := 13) (x_hi := 6283186 / 14000000) (d_lo := 3097 / 1000) (by omega)
    (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
  have hpi := Real.pi_lt_d6
  push_cast; linarith

theorem rieszDelta_fourteen_ge : (((4066 / 1000 : ℚ)) : ℝ) ≤ rieszDelta 14 := by
  refine rieszDelta_ge_of_hi (n := 14) (x_hi := 6283186 / 15000000) (d_lo := 4066 / 1000) (by omega)
    (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
  have hpi := Real.pi_lt_d6
  push_cast; linarith

theorem rieszDelta_fifteen_ge : (((5137 / 1000 : ℚ)) : ℝ) ≤ rieszDelta 15 := by
  refine rieszDelta_ge_of_hi (n := 15) (x_hi := 6283186 / 16000000) (d_lo := 5137 / 1000) (by omega)
    (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
  have hpi := Real.pi_lt_d6
  push_cast; linarith

end LowRieszDelta

/-! ### Section 2: Certified `K = 10` Middle & Pair Bounds for `n = 13, 14, 15`, `r = 3..8` -/

section LowDualEllipsoidCerts

theorem hmid_k10_thirteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    (5113994831379050207588613440 : ℝ) * x ^ 18 ≤ (shapeQ x) ^ 129 := by
  exact mid_bound_of_brackets (A := 129) (B := 18)
    (r₁l := (4489 / 50000 : ℝ)) (r₁h := (449 / 5000 : ℝ))
    (r₂l := (522 / 625 : ℝ)) (r₂h := (4177 / 5000 : ℝ))
    (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := le_of_lt hx0
      have hb : 0 ≤ (4489 / 50000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (4489 / 50000 : ℝ) ^ 2 := by norm_num
      suffices h : (4489 / 50000 : ℝ) ^ 2 * (-(2 * (129 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((129 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
        simpa using nonpos_of_mul_nonpos_right h hpos
      have hid : (4489 / 50000 : ℝ) ^ 2 * (-(2 * (129 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((129 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
          -((18 : ℝ) * ((4489 / 50000 : ℝ) - x) ^ 2 + (401721 / 25000 : ℝ) * ((4489 / 50000 : ℝ) - x) * x + (104613 / 31250000 : ℝ) * x ^ 2) := by ring
      rw [hid]; have hnn : 0 ≤ (18 : ℝ) * ((4489 / 50000 : ℝ) - x) ^ 2 + (401721 / 25000 : ℝ) * ((4489 / 50000 : ℝ) - x) * x + (104613 / 31250000 : ℝ) * x ^ 2 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (449 / 5000 : ℝ) := by linarith
      have hb : 0 ≤ (522 / 625 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (3727 / 5000 : ℝ) ^ 2 := by norm_num
      suffices h : 0 ≤ (3727 / 5000 : ℝ) ^ 2 * (-(2 * (129 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((129 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) by
        exact nonneg_of_mul_nonneg_right h hpos
      have hid : (3727 / 5000 : ℝ) ^ 2 * (-(2 * (129 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((129 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
          (18 / 78125 : ℝ) * ((522 / 625 : ℝ) - x) ^ 2 + (41671731 / 312500 : ℝ) * ((522 / 625 : ℝ) - x) * (x - (449 / 5000 : ℝ)) + (18 / 78125 : ℝ) * (x - (449 / 5000 : ℝ)) ^ 2 := by ring
      rw [hid]; positivity)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (4177 / 5000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (823 / 5000 : ℝ) ^ 2 := by norm_num
      suffices h : (823 / 5000 : ℝ) ^ 2 * (-(2 * (129 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((129 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
        simpa using nonpos_of_mul_nonpos_right h hpos
      have hid : (823 / 5000 : ℝ) ^ 2 * (-(2 * (129 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((129 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
          -((2778 / 78125 : ℝ) * ((1 : ℝ) - x) ^ 2 + (73833 / 2500 : ℝ) * ((1 : ℝ) - x) * (x - (4177 / 5000 : ℝ)) + (36 : ℝ) * (x - (4177 / 5000 : ℝ)) ^ 2) := by ring
      rw [hid]; have hnn : 0 ≤ (2778 / 78125 : ℝ) * ((1 : ℝ) - x) ^ 2 + (73833 / 2500 : ℝ) * ((1 : ℝ) - x) * (x - (4177 / 5000 : ℝ)) + (36 : ℝ) * (x - (4177 / 5000 : ℝ)) ^ 2 := by positivity
      linarith)
    (mid_hbox_of_nat 129 18 5113994831379050207588613440 4489 50000 449 5000
      (by omega) (by omega) (by omega) (by decide))
    (mid_hbox_of_nat 129 18 5113994831379050207588613440 522 625 4177 5000
      (by omega) (by omega) (by omega) (by decide))
    (by exact_mod_cast (by decide : 5113994831379050207588613440 ≤ 2 ^ 129))

theorem hpair_u2_thirteen_r3 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((74333 / 1000 : ℚ) : ℝ) * (shapeQ x) ^ 3 * ((13 : ℝ) - 2 * x) ^ 24 ≤
      ((13 : ℝ) ^ 2 - 2 * (13 : ℝ) * x - x ^ 2) ^ 13 := by
  have h := pair_u2_bound_of_bracket (n := 13) (r := 3) (C := (74333 / 1000 : ℚ))
    (zl := (197 / 400 : ℝ)) (zh := (493 / 1000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (197 / 400 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (197 / 400 : ℝ) ^ 4 := by norm_num
      suffices hs : (197 / 400 : ℝ) ^ 4 * pairU2DerivPoly 13 3 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (197 / 400 : ℝ) ^ 4 * pairU2DerivPoly 13 3 x =
          -((4732 : ℝ) * ((197 / 400 : ℝ) - x) ^ 4 + (2615223 / 200 : ℝ) * ((197 / 400 : ℝ) - x) ^ 3 * x + (120277813 / 10000 : ℝ) * ((197 / 400 : ℝ) - x) ^ 2 * x ^ 2 + (23597606379 / 6400000 : ℝ) * ((197 / 400 : ℝ) - x) * x ^ 3 + (20635920519 / 6400000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (4732 : ℝ) * ((197 / 400 : ℝ) - x) ^ 4 + (2615223 / 200 : ℝ) * ((197 / 400 : ℝ) - x) ^ 3 * x + (120277813 / 10000 : ℝ) * ((197 / 400 : ℝ) - x) ^ 2 * x ^ 2 + (23597606379 / 6400000 : ℝ) * ((197 / 400 : ℝ) - x) * x ^ 3 + (20635920519 / 6400000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (493 / 1000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (507 / 1000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (507 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 13 3 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (507 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 13 3 x =
          (126200688901 / 250000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (1891181392001 / 500000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (493 / 1000 : ℝ)) + (5149817139 / 500000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (493 / 1000 : ℝ)) ^ 2 + (1166189 / 125 : ℝ) * ((1 : ℝ) - x) * (x - (493 / 1000 : ℝ)) ^ 3 + (2812 : ℝ) * (x - (493 / 1000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 13 3 74333 1000 197 400 493 1000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_thirteen_r3
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 13 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 3 → Fin 13 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 3, ∑ i : Fin 13, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((207 : ℚ) * flagKSub 13 3 / D) ^ 13) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 13) (r := 3) (K := 10) (p₁ := 91) (pm := 1)
    (Cm := 5113994831379050207588613440) (Cp' := 74333 / 1000) (H₀r := 207)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_thirteen hpair_u2_thirteen_r3
    (hH_k10_of_nat 13 3 10 91 1 5113994831379050207588613440 74333 1000 207 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_thirteen_r4 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((10353 / 250 : ℚ) : ℝ) * (shapeQ x) ^ 4 * ((13 : ℝ) - 2 * x) ^ 24 ≤
      ((13 : ℝ) ^ 2 - 2 * (13 : ℝ) * x - x ^ 2) ^ 13 := by
  have h := pair_u2_bound_of_bracket (n := 13) (r := 4) (C := (10353 / 250 : ℚ))
    (zl := (1193 / 2000 : ℝ)) (zh := (597 / 1000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (1193 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (1193 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (1193 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 13 4 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (1193 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 13 4 x =
          -((6929 : ℝ) * ((1193 / 2000 : ℝ) - x) ^ 4 + (7565857 / 400 : ℝ) * ((1193 / 2000 : ℝ) - x) ^ 3 * x + (68688332123 / 4000000 : ℝ) * ((1193 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (41499261305401 / 8000000000 : ℝ) * ((1193 / 2000 : ℝ) - x) * x ^ 3 + (1660146252997 / 8000000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (6929 : ℝ) * ((1193 / 2000 : ℝ) - x) ^ 4 + (7565857 / 400 : ℝ) * ((1193 / 2000 : ℝ) - x) ^ 3 * x + (68688332123 / 4000000 : ℝ) * ((1193 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (41499261305401 / 8000000000 : ℝ) * ((1193 / 2000 : ℝ) - x) * x ^ 3 + (1660146252997 / 8000000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (597 / 1000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (403 / 1000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (403 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 13 4 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (403 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 13 4 x =
          (2069429131343 / 500000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (3518822668163 / 1000000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (597 / 1000 : ℝ)) + (979640407 / 100000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (597 / 1000 : ℝ)) ^ 2 + (4546781 / 500 : ℝ) * ((1 : ℝ) - x) * (x - (597 / 1000 : ℝ)) ^ 3 + (2812 : ℝ) * (x - (597 / 1000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 13 4 10353 250 1193 2000 597 1000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_thirteen_r4
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 13 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 4 → Fin 13 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 4, ∑ i : Fin 13, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((155 : ℚ) * flagKSub 13 4 / D) ^ 13) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 13) (r := 4) (K := 10) (p₁ := 82) (pm := 1)
    (Cm := 5113994831379050207588613440) (Cp' := 10353 / 250) (H₀r := 155)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_thirteen hpair_u2_thirteen_r4
    (hH_k10_of_nat 13 4 10 82 1 5113994831379050207588613440 10353 250 155 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_thirteen_r5 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((111 / 5 : ℚ) : ℝ) * (shapeQ x) ^ 5 * ((13 : ℝ) - 2 * x) ^ 24 ≤
      ((13 : ℝ) ^ 2 - 2 * (13 : ℝ) * x - x ^ 2) ^ 13 := by
  have h := pair_u2_bound_of_bracket (n := 13) (r := 5) (C := (111 / 5 : ℚ))
    (zl := (1333 / 2000 : ℝ)) (zh := (667 / 1000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (1333 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (1333 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (1333 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 13 5 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (1333 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 13 5 x =
          -((9126 : ℝ) * ((1333 / 2000 : ℝ) - x) ^ 4 + (12377469 / 500 : ℝ) * ((1333 / 2000 : ℝ) - x) ^ 3 * x + (44652143019 / 2000000 : ℝ) * ((1333 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (13401314559043 / 2000000000 : ℝ) * ((1333 / 2000 : ℝ) - x) * x ^ 3 + (3890205524679 / 2000000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (9126 : ℝ) * ((1333 / 2000 : ℝ) - x) ^ 4 + (12377469 / 500 : ℝ) * ((1333 / 2000 : ℝ) - x) ^ 3 * x + (44652143019 / 2000000 : ℝ) * ((1333 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (13401314559043 / 2000000000 : ℝ) * ((1333 / 2000 : ℝ) - x) * x ^ 3 + (3890205524679 / 2000000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (667 / 1000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (333 / 1000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (333 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 13 5 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (333 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 13 5 x =
          (384318993821 / 125000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (838637590747 / 250000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (667 / 1000 : ℝ)) + (4743605091 / 500000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (667 / 1000 : ℝ)) ^ 2 + (2236909 / 250 : ℝ) * ((1 : ℝ) - x) * (x - (667 / 1000 : ℝ)) ^ 3 + (2812 : ℝ) * (x - (667 / 1000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 13 5 111 5 1333 2000 667 1000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_thirteen_r5
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 13 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 5 → Fin 13 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 5, ∑ i : Fin 13, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((115 : ℚ) * flagKSub 13 5 / D) ^ 13) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 13) (r := 5) (K := 10) (p₁ := 73) (pm := 1)
    (Cm := 5113994831379050207588613440) (Cp' := 111 / 5) (H₀r := 115)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_thirteen hpair_u2_thirteen_r5
    (hH_k10_of_nat 13 5 10 73 1 5113994831379050207588613440 111 5 115 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_thirteen_r6 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((11649 / 1000 : ℚ) : ℝ) * (shapeQ x) ^ 6 * ((13 : ℝ) - 2 * x) ^ 24 ≤
      ((13 : ℝ) ^ 2 - 2 * (13 : ℝ) * x - x ^ 2) ^ 13 := by
  have h := pair_u2_bound_of_bracket (n := 13) (r := 6) (C := (11649 / 1000 : ℚ))
    (zl := (1433 / 2000 : ℝ)) (zh := (717 / 1000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (1433 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (1433 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (1433 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 13 6 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (1433 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 13 6 x =
          -((11323 : ℝ) * ((1433 / 2000 : ℝ) - x) ^ 4 + (61206067 / 2000 : ℝ) * ((1433 / 2000 : ℝ) - x) ^ 3 * x + (109975873873 / 4000000 : ℝ) * ((1433 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (65762747021103 / 8000000000 : ℝ) * ((1433 / 2000 : ℝ) - x) * x ^ 3 + (6036637947479 / 1600000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (11323 : ℝ) * ((1433 / 2000 : ℝ) - x) ^ 4 + (61206067 / 2000 : ℝ) * ((1433 / 2000 : ℝ) - x) ^ 3 * x + (109975873873 / 4000000 : ℝ) * ((1433 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (65762747021103 / 8000000000 : ℝ) * ((1433 / 2000 : ℝ) - x) * x ^ 3 + (6036637947479 / 1600000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (717 / 1000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (283 / 1000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (283 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 13 6 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (283 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 13 6 x =
          (195163665221 / 100000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (3247106588173 / 1000000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (717 / 1000 : ℝ)) + (4642104547 / 500000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (717 / 1000 : ℝ)) ^ 2 + (885099 / 100 : ℝ) * ((1 : ℝ) - x) * (x - (717 / 1000 : ℝ)) ^ 3 + (2812 : ℝ) * (x - (717 / 1000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 13 6 11649 1000 1433 2000 717 1000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_thirteen_r6
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 13 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 6 → Fin 13 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 6, ∑ i : Fin 13, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((85 : ℚ) * flagKSub 13 6 / D) ^ 13) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 13) (r := 6) (K := 10) (p₁ := 64) (pm := 1)
    (Cm := 5113994831379050207588613440) (Cp' := 11649 / 1000) (H₀r := 85)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_thirteen hpair_u2_thirteen_r6
    (hH_k10_of_nat 13 6 10 64 1 5113994831379050207588613440 11649 1000 85 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_thirteen_r7 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((3017 / 500 : ℚ) : ℝ) * (shapeQ x) ^ 7 * ((13 : ℝ) - 2 * x) ^ 24 ≤
      ((13 : ℝ) ^ 2 - 2 * (13 : ℝ) * x - x ^ 2) ^ 13 := by
  have h := pair_u2_bound_of_bracket (n := 13) (r := 7) (C := (3017 / 500 : ℚ))
    (zl := (377 / 500 : ℝ)) (zh := (1509 / 2000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (377 / 500 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (377 / 500 : ℝ) ^ 4 := by norm_num
      suffices hs : (377 / 500 : ℝ) ^ 4 * pairU2DerivPoly 13 7 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (377 / 500 : ℝ) ^ 4 * pairU2DerivPoly 13 7 x =
          -((13520 : ℝ) * ((377 / 500 : ℝ) - x) ^ 4 + (9114001 / 250 : ℝ) * ((377 / 500 : ℝ) - x) ^ 3 * x + (2041657397 / 62500 : ℝ) * ((377 / 500 : ℝ) - x) ^ 2 * x ^ 2 + (608577878753 / 62500000 : ℝ) * ((377 / 500 : ℝ) - x) * x ^ 3 + (44580980327 / 15625000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (13520 : ℝ) * ((377 / 500 : ℝ) - x) ^ 4 + (9114001 / 250 : ℝ) * ((377 / 500 : ℝ) - x) ^ 3 * x + (2041657397 / 62500 : ℝ) * ((377 / 500 : ℝ) - x) ^ 2 * x ^ 2 + (608577878753 / 62500000 : ℝ) * ((377 / 500 : ℝ) - x) * x ^ 3 + (44580980327 / 15625000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (1509 / 2000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (491 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (491 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 13 7 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (491 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 13 7 x =
          (14379128852683 / 4000000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (12718321542707 / 4000000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (1509 / 2000 : ℝ)) + (18298346387 / 2000000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (1509 / 2000 : ℝ)) ^ 2 + (1098143 / 125 : ℝ) * ((1 : ℝ) - x) * (x - (1509 / 2000 : ℝ)) ^ 3 + (2812 : ℝ) * (x - (1509 / 2000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 13 7 3017 500 377 500 1509 2000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_thirteen_r7
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 13 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 7 → Fin 13 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 7, ∑ i : Fin 13, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((61 : ℚ) * flagKSub 13 7 / D) ^ 13) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 13) (r := 7) (K := 10) (p₁ := 55) (pm := 1)
    (Cm := 5113994831379050207588613440) (Cp' := 3017 / 500) (H₀r := 61)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_thirteen hpair_u2_thirteen_r7
    (hH_k10_of_nat 13 7 10 55 1 5113994831379050207588613440 3017 500 61 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_thirteen_r8 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((31 / 10 : ℚ) : ℝ) * (shapeQ x) ^ 8 * ((13 : ℝ) - 2 * x) ^ 24 ≤
      ((13 : ℝ) ^ 2 - 2 * (13 : ℝ) * x - x ^ 2) ^ 13 := by
  have h := pair_u2_bound_of_bracket (n := 13) (r := 8) (C := (31 / 10 : ℚ))
    (zl := (783 / 1000 : ℝ)) (zh := (1567 / 2000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (783 / 1000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (783 / 1000 : ℝ) ^ 4 := by norm_num
      suffices hs : (783 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 13 8 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (783 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 13 8 x =
          -((15717 : ℝ) * ((783 / 1000 : ℝ) - x) ^ 4 + (42316599 / 1000 : ℝ) * ((783 / 1000 : ℝ) - x) ^ 3 * x + (37851083343 / 1000000 : ℝ) * ((783 / 1000 : ℝ) - x) ^ 2 * x ^ 2 + (2251586585463 / 200000000 : ℝ) * ((783 / 1000 : ℝ) - x) * x ^ 3 + (593145304053 / 500000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (15717 : ℝ) * ((783 / 1000 : ℝ) - x) ^ 4 + (42316599 / 1000 : ℝ) * ((783 / 1000 : ℝ) - x) ^ 3 * x + (37851083343 / 1000000 : ℝ) * ((783 / 1000 : ℝ) - x) ^ 2 * x ^ 2 + (2251586585463 / 200000000 : ℝ) * ((783 / 1000 : ℝ) - x) * x ^ 3 + (593145304053 / 500000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (1567 / 2000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (433 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (433 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 13 8 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (433 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 13 8 x =
          (47983901168847 / 8000000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (25072506872293 / 8000000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (1567 / 2000 : ℝ)) + (18107990259 / 2000000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (1567 / 2000 : ℝ)) ^ 2 + (8737899 / 1000 : ℝ) * ((1 : ℝ) - x) * (x - (1567 / 2000 : ℝ)) ^ 3 + (2812 : ℝ) * (x - (1567 / 2000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 13 8 31 10 783 1000 1567 2000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_thirteen_r8
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 13 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 8 → Fin 13 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 8, ∑ i : Fin 13, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((44 : ℚ) * flagKSub 13 8 / D) ^ 13) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 13) (r := 8) (K := 10) (p₁ := 46) (pm := 1)
    (Cm := 5113994831379050207588613440) (Cp' := 31 / 10) (H₀r := 44)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_thirteen hpair_u2_thirteen_r8
    (hH_k10_of_nat 13 8 10 46 1 5113994831379050207588613440 31 10 44 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hmid_k10_fourteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    (23284282742487354137486148395 : ℝ) * x ^ 18 ≤ (shapeQ x) ^ 139 := by
  exact mid_bound_of_brackets (A := 139) (B := 18)
    (r₁l := (163 / 2000 : ℝ)) (r₁h := (1019 / 12500 : ℝ))
    (r₂l := (2123 / 2500 : ℝ)) (r₂h := (4247 / 5000 : ℝ))
    (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := le_of_lt hx0
      have hb : 0 ≤ (163 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (163 / 2000 : ℝ) ^ 2 := by norm_num
      suffices h : (163 / 2000 : ℝ) ^ 2 * (-(2 * (139 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((139 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
        simpa using nonpos_of_mul_nonpos_right h hpos
      have hid : (163 / 2000 : ℝ) ^ 2 * (-(2 * (139 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((139 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
          -((18 : ℝ) * ((163 / 2000 : ℝ) - x) ^ 2 + (16277 / 1000 : ℝ) * ((163 / 2000 : ℝ) - x) * x + (797 / 200000 : ℝ) * x ^ 2) := by ring
      rw [hid]; have hnn : 0 ≤ (18 : ℝ) * ((163 / 2000 : ℝ) - x) ^ 2 + (16277 / 1000 : ℝ) * ((163 / 2000 : ℝ) - x) * x + (797 / 200000 : ℝ) * x ^ 2 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (1019 / 12500 : ℝ) := by linarith
      have hb : 0 ≤ (2123 / 2500 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (2399 / 3125 : ℝ) ^ 2 := by norm_num
      suffices h : 0 ≤ (2399 / 3125 : ℝ) ^ 2 * (-(2 * (139 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((139 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) by
        exact nonneg_of_mul_nonneg_right h hpos
      have hid : (2399 / 3125 : ℝ) ^ 2 * (-(2 * (139 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((139 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
          (57 / 7812500 : ℝ) * ((2123 / 2500 : ℝ) - x) ^ 2 + (119715869 / 781250 : ℝ) * ((2123 / 2500 : ℝ) - x) * (x - (1019 / 12500 : ℝ)) + (3073 / 312500 : ℝ) * (x - (1019 / 12500 : ℝ)) ^ 2 := by ring
      rw [hid]; positivity)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (4247 / 5000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (753 / 5000 : ℝ) ^ 2 := by norm_num
      suffices h : (753 / 5000 : ℝ) ^ 2 * (-(2 * (139 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((139 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
        simpa using nonpos_of_mul_nonpos_right h hpos
      have hid : (753 / 5000 : ℝ) ^ 2 * (-(2 * (139 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((139 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
          -((37617 / 1250000 : ℝ) * ((1 : ℝ) - x) ^ 2 + (75333 / 2500 : ℝ) * ((1 : ℝ) - x) * (x - (4247 / 5000 : ℝ)) + (36 : ℝ) * (x - (4247 / 5000 : ℝ)) ^ 2) := by ring
      rw [hid]; have hnn : 0 ≤ (37617 / 1250000 : ℝ) * ((1 : ℝ) - x) ^ 2 + (75333 / 2500 : ℝ) * ((1 : ℝ) - x) * (x - (4247 / 5000 : ℝ)) + (36 : ℝ) * (x - (4247 / 5000 : ℝ)) ^ 2 := by positivity
      linarith)
    (mid_hbox_of_nat 139 18 23284282742487354137486148395 163 2000 1019 12500
      (by omega) (by omega) (by omega) (by decide))
    (mid_hbox_of_nat 139 18 23284282742487354137486148395 2123 2500 4247 5000
      (by omega) (by omega) (by omega) (by decide))
    (by exact_mod_cast (by decide : 23284282742487354137486148395 ≤ 2 ^ 139))

theorem hpair_u2_fourteen_r3 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((87097 / 1000 : ℚ) : ℝ) * (shapeQ x) ^ 3 * ((14 : ℝ) - 2 * x) ^ 26 ≤
      ((14 : ℝ) ^ 2 - 2 * (14 : ℝ) * x - x ^ 2) ^ 14 := by
  have h := pair_u2_bound_of_bracket (n := 14) (r := 3) (C := (87097 / 1000 : ℚ))
    (zl := (977 / 2000 : ℝ)) (zh := (489 / 1000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (977 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (977 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (977 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 14 3 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (977 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 14 3 x =
          -((5880 : ℝ) * ((977 / 2000 : ℝ) - x) ^ 4 + (8155847 / 500 : ℝ) * ((977 / 2000 : ℝ) - x) ^ 3 * x + (15061103217 / 1000000 : ℝ) * ((977 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (2315326648847 / 500000000 : ℝ) * ((977 / 2000 : ℝ) - x) * x ^ 3 + (4065197164159 / 4000000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (5880 : ℝ) * ((977 / 2000 : ℝ) - x) ^ 4 + (8155847 / 500 : ℝ) * ((977 / 2000 : ℝ) - x) ^ 3 * x + (15061103217 / 1000000 : ℝ) * ((977 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (2315326648847 / 500000000 : ℝ) * ((977 / 2000 : ℝ) - x) * x ^ 3 + (4065197164159 / 4000000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (489 / 1000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (511 / 1000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (511 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 14 3 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (511 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 14 3 x =
          (929493568641 / 250000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (151626291799 / 31250000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (489 / 1000 : ℝ)) + (132480801 / 10000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (489 / 1000 : ℝ)) ^ 2 + (3010871 / 250 : ℝ) * ((1 : ℝ) - x) * (x - (489 / 1000 : ℝ)) ^ 3 + (3644 : ℝ) * (x - (489 / 1000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 14 3 87097 1000 977 2000 489 1000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_fourteen_r3
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 14 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 3 → Fin 14 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 3, ∑ i : Fin 14, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((257 : ℚ) * flagKSub 14 3 / D) ^ 14) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 14) (r := 3) (K := 10) (p₁ := 100) (pm := 1)
    (Cm := 23284282742487354137486148395) (Cp' := 87097 / 1000) (H₀r := 257)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_fourteen hpair_u2_fourteen_r3
    (hH_k10_of_nat 14 3 10 100 1 23284282742487354137486148395 87097 1000 257 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_fourteen_r4 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((24311 / 500 : ℚ) : ℝ) * (shapeQ x) ^ 4 * ((14 : ℝ) - 2 * x) ^ 26 ≤
      ((14 : ℝ) ^ 2 - 2 * (14 : ℝ) * x - x ^ 2) ^ 14 := by
  have h := pair_u2_bound_of_bracket (n := 14) (r := 4) (C := (24311 / 500 : ℚ))
    (zl := (237 / 400 : ℝ)) (zh := (593 / 1000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (237 / 400 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (237 / 400 : ℝ) ^ 4 := by norm_num
      suffices hs : (237 / 400 : ℝ) ^ 4 * pairU2DerivPoly 14 4 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (237 / 400 : ℝ) ^ 4 * pairU2DerivPoly 14 4 x =
          -((8624 : ℝ) * ((237 / 400 : ℝ) - x) ^ 4 + (2366273 / 100 : ℝ) * ((237 / 400 : ℝ) - x) ^ 3 * x + (1728206871 / 80000 : ℝ) * ((237 / 400 : ℝ) - x) ^ 2 * x ^ 2 + (52545705589 / 8000000 : ℝ) * ((237 / 400 : ℝ) - x) * x ^ 3 + (46308712717 / 12800000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (8624 : ℝ) * ((237 / 400 : ℝ) - x) ^ 4 + (2366273 / 100 : ℝ) * ((237 / 400 : ℝ) - x) ^ 3 * x + (1728206871 / 80000 : ℝ) * ((237 / 400 : ℝ) - x) ^ 2 * x ^ 2 + (52545705589 / 8000000 : ℝ) * ((237 / 400 : ℝ) - x) * x ^ 3 + (46308712717 / 12800000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (593 / 1000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (407 / 1000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (407 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 14 4 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (407 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 14 4 x =
          (955674293603 / 500000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (56341440063 / 12500000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (593 / 1000 : ℝ)) + (6302424247 / 500000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (593 / 1000 : ℝ)) ^ 2 + (293582 / 25 : ℝ) * ((1 : ℝ) - x) * (x - (593 / 1000 : ℝ)) ^ 3 + (3644 : ℝ) * (x - (593 / 1000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 14 4 24311 500 237 400 593 1000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_fourteen_r4
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 14 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 4 → Fin 14 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 4, ∑ i : Fin 14, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((196 : ℚ) * flagKSub 14 4 / D) ^ 14) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 14) (r := 4) (K := 10) (p₁ := 91) (pm := 1)
    (Cm := 23284282742487354137486148395) (Cp' := 24311 / 500) (H₀r := 196)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_fourteen hpair_u2_fourteen_r4
    (hH_k10_of_nat 14 4 10 91 1 23284282742487354137486148395 24311 500 196 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_fourteen_r5 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((261 / 10 : ℚ) : ℝ) * (shapeQ x) ^ 5 * ((14 : ℝ) - 2 * x) ^ 26 ≤
      ((14 : ℝ) ^ 2 - 2 * (14 : ℝ) * x - x ^ 2) ^ 14 := by
  have h := pair_u2_bound_of_bracket (n := 14) (r := 5) (C := (261 / 10 : ℚ))
    (zl := (1327 / 2000 : ℝ)) (zh := (83 / 125 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (1327 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (1327 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (1327 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 14 5 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (1327 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 14 5 x =
          -((11368 : ℝ) * ((1327 / 2000 : ℝ) - x) ^ 4 + (15499869 / 500 : ℝ) * ((1327 / 2000 : ℝ) - x) ^ 3 * x + (14056163047 / 500000 : ℝ) * ((1327 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (2120614232991 / 250000000 : ℝ) * ((1327 / 2000 : ℝ) - x) * x ^ 3 + (636804984959 / 2000000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (11368 : ℝ) * ((1327 / 2000 : ℝ) - x) ^ 4 + (15499869 / 500 : ℝ) * ((1327 / 2000 : ℝ) - x) ^ 3 * x + (14056163047 / 500000 : ℝ) * ((1327 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (2120614232991 / 250000000 : ℝ) * ((1327 / 2000 : ℝ) - x) * x ^ 3 + (636804984959 / 2000000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (83 / 125 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (42 / 125 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (42 / 125 : ℝ) ^ 4 * pairU2DerivPoly 14 5 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (42 / 125 : ℝ) ^ 4 * pairU2DerivPoly 14 5 x =
          (1482258068 / 244140625 : ℝ) * ((1 : ℝ) - x) ^ 4 + (8431967416 / 1953125 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (83 / 125 : ℝ)) + (191113968 / 15625 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (83 / 125 : ℝ)) ^ 2 + (1445512 / 125 : ℝ) * ((1 : ℝ) - x) * (x - (83 / 125 : ℝ)) ^ 3 + (3644 : ℝ) * (x - (83 / 125 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 14 5 261 10 1327 2000 83 125
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_fourteen_r5
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 14 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 5 → Fin 14 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 5, ∑ i : Fin 14, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((148 : ℚ) * flagKSub 14 5 / D) ^ 14) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 14) (r := 5) (K := 10) (p₁ := 82) (pm := 1)
    (Cm := 23284282742487354137486148395) (Cp' := 261 / 10) (H₀r := 148)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_fourteen hpair_u2_fourteen_r5
    (hH_k10_of_nat 14 5 10 82 1 23284282742487354137486148395 261 10 148 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_fourteen_r6 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((13709 / 1000 : ℚ) : ℝ) * (shapeQ x) ^ 6 * ((14 : ℝ) - 2 * x) ^ 26 ≤
      ((14 : ℝ) ^ 2 - 2 * (14 : ℝ) * x - x ^ 2) ^ 14 := by
  have h := pair_u2_bound_of_bracket (n := 14) (r := 6) (C := (13709 / 1000 : ℚ))
    (zl := (357 / 500 : ℝ)) (zh := (1429 / 2000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (357 / 500 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (357 / 500 : ℝ) ^ 4 := by norm_num
      suffices hs : (357 / 500 : ℝ) ^ 4 * pairU2DerivPoly 14 6 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (357 / 500 : ℝ) ^ 4 * pairU2DerivPoly 14 6 x =
          -((14112 : ℝ) * ((357 / 500 : ℝ) - x) ^ 4 + (958881 / 25 : ℝ) * ((357 / 500 : ℝ) - x) ^ 3 * x + (866517813 / 25000 : ℝ) * ((357 / 500 : ℝ) - x) ^ 2 * x ^ 2 + (162831959829 / 15625000 : ℝ) * ((357 / 500 : ℝ) - x) * x ^ 3 + (7337433999 / 6250000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (14112 : ℝ) * ((357 / 500 : ℝ) - x) ^ 4 + (958881 / 25 : ℝ) * ((357 / 500 : ℝ) - x) ^ 3 * x + (866517813 / 25000 : ℝ) * ((357 / 500 : ℝ) - x) ^ 2 * x ^ 2 + (162831959829 / 15625000 : ℝ) * ((357 / 500 : ℝ) - x) * x ^ 3 + (7337433999 / 6250000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (1429 / 2000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (571 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (571 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 14 6 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (571 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 14 6 x =
          (9790150058481 / 1600000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (2093865044539 / 500000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (1429 / 2000 : ℝ)) + (23964627369 / 2000000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (1429 / 2000 : ℝ)) ^ 2 + (2861159 / 250 : ℝ) * ((1 : ℝ) - x) * (x - (1429 / 2000 : ℝ)) ^ 3 + (3644 : ℝ) * (x - (1429 / 2000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 14 6 13709 1000 357 500 1429 2000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_fourteen_r6
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 14 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 6 → Fin 14 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 6, ∑ i : Fin 14, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((111 : ℚ) * flagKSub 14 6 / D) ^ 14) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 14) (r := 6) (K := 10) (p₁ := 73) (pm := 1)
    (Cm := 23284282742487354137486148395) (Cp' := 13709 / 1000) (H₀r := 111)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_fourteen hpair_u2_fourteen_r6
    (hH_k10_of_nat 14 6 10 73 1 23284282742487354137486148395 13709 1000 111 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_fourteen_r7 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((7107 / 1000 : ℚ) : ℝ) * (shapeQ x) ^ 7 * ((14 : ℝ) - 2 * x) ^ 26 ≤
      ((14 : ℝ) ^ 2 - 2 * (14 : ℝ) * x - x ^ 2) ^ 14 := by
  have h := pair_u2_bound_of_bracket (n := 14) (r := 7) (C := (7107 / 1000 : ℚ))
    (zl := (1503 / 2000 : ℝ)) (zh := (94 / 125 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (1503 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (1503 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (1503 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 14 7 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (1503 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 14 7 x =
          -((16856 : ℝ) * ((1503 / 2000 : ℝ) - x) ^ 4 + (22864849 / 500 : ℝ) * ((1503 / 2000 : ℝ) - x) ^ 3 * x + (41246555691 / 1000000 : ℝ) * ((1503 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (6190848874123 / 500000000 : ℝ) * ((1503 / 2000 : ℝ) - x) * x ^ 3 + (20050863997757 / 4000000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (16856 : ℝ) * ((1503 / 2000 : ℝ) - x) ^ 4 + (22864849 / 500 : ℝ) * ((1503 / 2000 : ℝ) - x) ^ 3 * x + (41246555691 / 1000000 : ℝ) * ((1503 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (6190848874123 / 500000000 : ℝ) * ((1503 / 2000 : ℝ) - x) * x ^ 3 + (20050863997757 / 4000000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (94 / 125 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (31 / 125 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (31 / 125 : ℝ) ^ 4 * pairU2DerivPoly 14 7 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (31 / 125 : ℝ) ^ 4 * pairU2DerivPoly 14 7 x =
          (783716752 / 244140625 : ℝ) * ((1 : ℝ) - x) ^ 4 + (7989164076 / 1953125 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (94 / 125 : ℝ)) + (184409864 / 15625 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (94 / 125 : ℝ)) ^ 2 + (1419868 / 125 : ℝ) * ((1 : ℝ) - x) * (x - (94 / 125 : ℝ)) ^ 3 + (3644 : ℝ) * (x - (94 / 125 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 14 7 7107 1000 1503 2000 94 125
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_fourteen_r7
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 14 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 7 → Fin 14 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 7, ∑ i : Fin 14, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((82 : ℚ) * flagKSub 14 7 / D) ^ 14) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 14) (r := 7) (K := 10) (p₁ := 64) (pm := 1)
    (Cm := 23284282742487354137486148395) (Cp' := 7107 / 1000) (H₀r := 82)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_fourteen hpair_u2_fourteen_r7
    (hH_k10_of_nat 14 7 10 64 1 23284282742487354137486148395 7107 1000 82 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_fourteen_r8 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((913 / 250 : ℚ) : ℝ) * (shapeQ x) ^ 8 * ((14 : ℝ) - 2 * x) ^ 26 ≤
      ((14 : ℝ) ^ 2 - 2 * (14 : ℝ) * x - x ^ 2) ^ 14 := by
  have h := pair_u2_bound_of_bracket (n := 14) (r := 8) (C := (913 / 250 : ℚ))
    (zl := (1561 / 2000 : ℝ)) (zh := (781 / 1000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (1561 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (1561 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (1561 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 14 8 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (1561 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 14 8 x =
          -((19600 : ℝ) * ((1561 / 2000 : ℝ) - x) ^ 4 + (26557461 / 500 : ℝ) * ((1561 / 2000 : ℝ) - x) ^ 3 * x + (95699940931 / 2000000 : ℝ) * ((1561 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (14348176732533 / 1000000000 : ℝ) * ((1561 / 2000 : ℝ) - x) * x ^ 3 + (63462871641113 / 8000000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (19600 : ℝ) * ((1561 / 2000 : ℝ) - x) ^ 4 + (26557461 / 500 : ℝ) * ((1561 / 2000 : ℝ) - x) ^ 3 * x + (95699940931 / 2000000 : ℝ) * ((1561 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (14348176732533 / 1000000000 : ℝ) * ((1561 / 2000 : ℝ) - x) * x ^ 3 + (63462871641113 / 8000000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (781 / 1000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (219 / 1000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (219 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 14 8 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (219 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 14 8 x =
          (618239498647 / 500000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (251265231587 / 62500000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (781 / 1000 : ℝ)) + (1167129543 / 100000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (781 / 1000 : ℝ)) ^ 2 + (1412032 / 125 : ℝ) * ((1 : ℝ) - x) * (x - (781 / 1000 : ℝ)) ^ 3 + (3644 : ℝ) * (x - (781 / 1000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 14 8 913 250 1561 2000 781 1000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_fourteen_r8
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 14 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 8 → Fin 14 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 8, ∑ i : Fin 14, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((60 : ℚ) * flagKSub 14 8 / D) ^ 14) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 14) (r := 8) (K := 10) (p₁ := 55) (pm := 1)
    (Cm := 23284282742487354137486148395) (Cp' := 913 / 250) (H₀r := 60)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_fourteen hpair_u2_fourteen_r8
    (hH_k10_of_nat 14 8 10 55 1 23284282742487354137486148395 913 250 60 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hmid_k10_fifteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    (94064160663126002980847740291 : ℝ) * x ^ 18 ≤ (shapeQ x) ^ 149 := by
  exact mid_bound_of_brackets (A := 149) (B := 18)
    (r₁l := (933 / 12500 : ℝ)) (r₁h := (3733 / 50000 : ℝ))
    (r₂l := (861 / 1000 : ℝ)) (r₂h := (2153 / 2500 : ℝ))
    (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := le_of_lt hx0
      have hb : 0 ≤ (933 / 12500 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (933 / 12500 : ℝ) ^ 2 := by norm_num
      suffices h : (933 / 12500 : ℝ) ^ 2 * (-(2 * (149 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((149 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
        simpa using nonpos_of_mul_nonpos_right h hpos
      have hid : (933 / 12500 : ℝ) ^ 2 * (-(2 * (149 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((149 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
          -((18 : ℝ) * ((933 / 12500 : ℝ) - x) ^ 2 + (102777 / 6250 : ℝ) * ((933 / 12500 : ℝ) - x) * x + (8274 / 1953125 : ℝ) * x ^ 2) := by ring
      rw [hid]; have hnn : 0 ≤ (18 : ℝ) * ((933 / 12500 : ℝ) - x) ^ 2 + (102777 / 6250 : ℝ) * ((933 / 12500 : ℝ) - x) * x + (8274 / 1953125 : ℝ) * x ^ 2 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (3733 / 50000 : ℝ) := by linarith
      have hb : 0 ≤ (861 / 1000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (39317 / 50000 : ℝ) ^ 2 := by norm_num
      suffices h : 0 ≤ (39317 / 50000 : ℝ) ^ 2 * (-(2 * (149 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((149 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) by
        exact nonneg_of_mul_nonneg_right h hpos
      have hid : (39317 / 50000 : ℝ) ^ 2 * (-(2 * (149 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((149 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
          (10477 / 62500000 : ℝ) * ((861 / 1000 : ℝ) - x) ^ 2 + (54107767 / 312500 : ℝ) * ((861 / 1000 : ℝ) - x) * (x - (3733 / 50000 : ℝ)) + (303 / 25000 : ℝ) * (x - (3733 / 50000 : ℝ)) ^ 2 := by ring
      rw [hid]; positivity)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (2153 / 2500 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (347 / 2500 : ℝ) ^ 2 := by norm_num
      suffices h : (347 / 2500 : ℝ) ^ 2 * (-(2 * (149 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((149 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
        simpa using nonpos_of_mul_nonpos_right h hpos
      have hid : (347 / 2500 : ℝ) ^ 2 * (-(2 * (149 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((149 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
          -((2494 / 78125 : ℝ) * ((1 : ℝ) - x) ^ 2 + (38297 / 1250 : ℝ) * ((1 : ℝ) - x) * (x - (2153 / 2500 : ℝ)) + (36 : ℝ) * (x - (2153 / 2500 : ℝ)) ^ 2) := by ring
      rw [hid]; have hnn : 0 ≤ (2494 / 78125 : ℝ) * ((1 : ℝ) - x) ^ 2 + (38297 / 1250 : ℝ) * ((1 : ℝ) - x) * (x - (2153 / 2500 : ℝ)) + (36 : ℝ) * (x - (2153 / 2500 : ℝ)) ^ 2 := by positivity
      linarith)
    (mid_hbox_of_nat 149 18 94064160663126002980847740291 933 12500 3733 50000
      (by omega) (by omega) (by omega) (by decide))
    (mid_hbox_of_nat 149 18 94064160663126002980847740291 861 1000 2153 2500
      (by omega) (by omega) (by omega) (by decide))
    (by exact_mod_cast (by decide : 94064160663126002980847740291 ≤ 2 ^ 149))

theorem hpair_u2_fifteen_r3 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((12608 / 125 : ℚ) : ℝ) * (shapeQ x) ^ 3 * ((15 : ℝ) - 2 * x) ^ 28 ≤
      ((15 : ℝ) ^ 2 - 2 * (15 : ℝ) * x - x ^ 2) ^ 15 := by
  have h := pair_u2_bound_of_bracket (n := 15) (r := 3) (C := (12608 / 125 : ℚ))
    (zl := (969 / 2000 : ℝ)) (zh := (97 / 200 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (969 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (969 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (969 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 15 3 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (969 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 15 3 x =
          -((7200 : ℝ) * ((969 / 2000 : ℝ) - x) ^ 4 + (2004993 / 100 : ℝ) * ((969 / 2000 : ℝ) - x) ^ 3 * x + (18590154867 / 1000000 : ℝ) * ((969 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (11490896917917 / 2000000000 : ℝ) * ((969 / 2000 : ℝ) - x) * x ^ 3 + (20012720074479 / 4000000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (7200 : ℝ) * ((969 / 2000 : ℝ) - x) ^ 4 + (2004993 / 100 : ℝ) * ((969 / 2000 : ℝ) - x) ^ 3 * x + (18590154867 / 1000000 : ℝ) * ((969 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (11490896917917 / 2000000000 : ℝ) * ((969 / 2000 : ℝ) - x) * x ^ 3 + (20012720074479 / 4000000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (97 / 200 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (103 / 200 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (103 / 200 : ℝ) ^ 4 * pairU2DerivPoly 15 3 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (103 / 200 : ℝ) ^ 4 * pairU2DerivPoly 15 3 x =
          (361579481 / 400000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (12172881143 / 2000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (97 / 200 : ℝ)) + (8345329 / 500 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (97 / 200 : ℝ)) ^ 2 + (380721 / 25 : ℝ) * ((1 : ℝ) - x) * (x - (97 / 200 : ℝ)) ^ 3 + (4624 : ℝ) * (x - (97 / 200 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 15 3 12608 125 969 2000 97 200
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_fifteen_r3
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 15 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 3 → Fin 15 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 3, ∑ i : Fin 15, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((312 : ℚ) * flagKSub 15 3 / D) ^ 15) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 15) (r := 3) (K := 10) (p₁ := 109) (pm := 1)
    (Cm := 94064160663126002980847740291) (Cp' := 12608 / 125) (H₀r := 312)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_fifteen hpair_u2_fifteen_r3
    (hH_k10_of_nat 15 3 10 109 1 94064160663126002980847740291 12608 125 312 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_fifteen_r4 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((28203 / 500 : ℚ) : ℝ) * (shapeQ x) ^ 4 * ((15 : ℝ) - 2 * x) ^ 28 ≤
      ((15 : ℝ) ^ 2 - 2 * (15 : ℝ) * x - x ^ 2) ^ 15 := by
  have h := pair_u2_bound_of_bracket (n := 15) (r := 4) (C := (28203 / 500 : ℚ))
    (zl := (1179 / 2000 : ℝ)) (zh := (59 / 100 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (1179 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (1179 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (1179 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 15 4 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (1179 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 15 4 x =
          -((10575 : ℝ) * ((1179 / 2000 : ℝ) - x) ^ 4 + (11653407 / 400 : ℝ) * ((1179 / 2000 : ℝ) - x) ^ 3 * x + (106829405253 / 4000000 : ℝ) * ((1179 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (65216864065851 / 8000000000 : ℝ) * ((1179 / 2000 : ℝ) - x) * x ^ 3 + (20396917905957 / 8000000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (10575 : ℝ) * ((1179 / 2000 : ℝ) - x) ^ 4 + (11653407 / 400 : ℝ) * ((1179 / 2000 : ℝ) - x) ^ 3 * x + (106829405253 / 4000000 : ℝ) * ((1179 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (65216864065851 / 8000000000 : ℝ) * ((1179 / 2000 : ℝ) - x) * x ^ 3 + (20396917905957 / 8000000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (59 / 100 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (41 / 100 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (41 / 100 : ℝ) ^ 4 * pairU2DerivPoly 15 4 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (41 / 100 : ℝ) ^ 4 * pairU2DerivPoly 15 4 x =
          (217726533 / 50000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (1135496117 / 200000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (59 / 100 : ℝ)) + (39775589 / 2500 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (59 / 100 : ℝ)) ^ 2 + (743047 / 50 : ℝ) * ((1 : ℝ) - x) * (x - (59 / 100 : ℝ)) ^ 3 + (4624 : ℝ) * (x - (59 / 100 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 15 4 28203 500 1179 2000 59 100
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_fifteen_r4
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 15 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 4 → Fin 15 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 4, ∑ i : Fin 15, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((241 : ℚ) * flagKSub 15 4 / D) ^ 15) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 15) (r := 4) (K := 10) (p₁ := 100) (pm := 1)
    (Cm := 94064160663126002980847740291) (Cp' := 28203 / 500) (H₀r := 241)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_fifteen hpair_u2_fifteen_r4
    (hH_k10_of_nat 15 4 10 100 1 94064160663126002980847740291 28203 500 241 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_fifteen_r5 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((15157 / 500 : ℚ) : ℝ) * (shapeQ x) ^ 5 * ((15 : ℝ) - 2 * x) ^ 28 ≤
      ((15 : ℝ) ^ 2 - 2 * (15 : ℝ) * x - x ^ 2) ^ 15 := by
  have h := pair_u2_bound_of_bracket (n := 15) (r := 5) (C := (15157 / 500 : ℚ))
    (zl := (1321 / 2000 : ℝ)) (zh := (661 / 1000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (1321 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (1321 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (1321 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 15 5 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (1321 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 15 5 x =
          -((13950 : ℝ) * ((1321 / 2000 : ℝ) - x) ^ 4 + (7644819 / 200 : ℝ) * ((1321 / 2000 : ℝ) - x) ^ 3 * x + (69690806999 / 2000000 : ℝ) * ((1321 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (42312819945863 / 4000000000 : ℝ) * ((1321 / 2000 : ℝ) - x) * x ^ 3 + (10747805839819 / 2000000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (13950 : ℝ) * ((1321 / 2000 : ℝ) - x) ^ 4 + (7644819 / 200 : ℝ) * ((1321 / 2000 : ℝ) - x) ^ 3 * x + (69690806999 / 2000000 : ℝ) * ((1321 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (42312819945863 / 4000000000 : ℝ) * ((1321 / 2000 : ℝ) - x) * x ^ 3 + (10747805839819 / 2000000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (661 / 1000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (339 / 1000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (339 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 15 5 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (339 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 15 5 x =
          (326968629491 / 125000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (2713113003173 / 500000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (661 / 1000 : ℝ)) + (1929397989 / 125000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (661 / 1000 : ℝ)) ^ 2 + (3658867 / 250 : ℝ) * ((1 : ℝ) - x) * (x - (661 / 1000 : ℝ)) ^ 3 + (4624 : ℝ) * (x - (661 / 1000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 15 5 15157 500 1321 2000 661 1000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_fifteen_r5
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 15 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 5 → Fin 15 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 5, ∑ i : Fin 15, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((185 : ℚ) * flagKSub 15 5 / D) ^ 15) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 15) (r := 5) (K := 10) (p₁ := 91) (pm := 1)
    (Cm := 94064160663126002980847740291) (Cp' := 15157 / 500) (H₀r := 185)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_fifteen hpair_u2_fifteen_r5
    (hH_k10_of_nat 15 5 10 91 1 94064160663126002980847740291 15157 500 185 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_fifteen_r6 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((1992 / 125 : ℚ) : ℝ) * (shapeQ x) ^ 6 * ((15 : ℝ) - 2 * x) ^ 28 ≤
      ((15 : ℝ) ^ 2 - 2 * (15 : ℝ) * x - x ^ 2) ^ 15 := by
  have h := pair_u2_bound_of_bracket (n := 15) (r := 6) (C := (1992 / 125 : ℚ))
    (zl := (1423 / 2000 : ℝ)) (zh := (89 / 125 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (1423 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (1423 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (1423 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 15 6 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (1423 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 15 6 x =
          -((17325 : ℝ) * ((1423 / 2000 : ℝ) - x) ^ 4 + (18930129 / 400 : ℝ) * ((1423 / 2000 : ℝ) - x) ^ 3 * x + (171994747567 / 4000000 : ℝ) * ((1423 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (104044197598941 / 8000000000 : ℝ) * ((1423 / 2000 : ℝ) - x) * x ^ 3 + (7356155533159 / 1600000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (17325 : ℝ) * ((1423 / 2000 : ℝ) - x) ^ 4 + (18930129 / 400 : ℝ) * ((1423 / 2000 : ℝ) - x) ^ 3 * x + (171994747567 / 4000000 : ℝ) * ((1423 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (104044197598941 / 8000000000 : ℝ) * ((1423 / 2000 : ℝ) - x) * x ^ 3 + (7356155533159 / 1600000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (89 / 125 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (36 / 125 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (36 / 125 : ℝ) ^ 4 * pairU2DerivPoly 15 6 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (36 / 125 : ℝ) ^ 4 * pairU2DerivPoly 15 6 x =
          (221045432 / 48828125 : ℝ) * ((1 : ℝ) - x) ^ 4 + (10298323448 / 1953125 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (89 / 125 : ℝ)) + (236471928 / 15625 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (89 / 125 : ℝ)) ^ 2 + (362248 / 25 : ℝ) * ((1 : ℝ) - x) * (x - (89 / 125 : ℝ)) ^ 3 + (4624 : ℝ) * (x - (89 / 125 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 15 6 1992 125 1423 2000 89 125
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_fifteen_r6
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 15 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 6 → Fin 15 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 6, ∑ i : Fin 15, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((141 : ℚ) * flagKSub 15 6 / D) ^ 15) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 15) (r := 6) (K := 10) (p₁ := 82) (pm := 1)
    (Cm := 94064160663126002980847740291) (Cp' := 1992 / 125) (H₀r := 141)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_fifteen hpair_u2_fifteen_r6
    (hH_k10_of_nat 15 6 10 82 1 94064160663126002980847740291 1992 125 141 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_fifteen_r7 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((4133 / 500 : ℚ) : ℝ) * (shapeQ x) ^ 7 * ((15 : ℝ) - 2 * x) ^ 28 ≤
      ((15 : ℝ) ^ 2 - 2 * (15 : ℝ) * x - x ^ 2) ^ 15 := by
  have h := pair_u2_bound_of_bracket (n := 15) (r := 7) (C := (4133 / 500 : ℚ))
    (zl := (1499 / 2000 : ℝ)) (zh := (3 / 4 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (1499 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (1499 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (1499 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 15 7 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (1499 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 15 7 x =
          -((20700 : ℝ) * ((1499 / 2000 : ℝ) - x) ^ 4 + (2822379 / 50 : ℝ) * ((1499 / 2000 : ℝ) - x) ^ 3 * x + (12797916673 / 250000 : ℝ) * ((1499 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (3090648823323 / 200000000 : ℝ) * ((1499 / 2000 : ℝ) - x) * x ^ 3 + (21482657977997 / 4000000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (20700 : ℝ) * ((1499 / 2000 : ℝ) - x) ^ 4 + (2822379 / 50 : ℝ) * ((1499 / 2000 : ℝ) - x) ^ 3 * x + (12797916673 / 250000 : ℝ) * ((1499 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (3090648823323 / 200000000 : ℝ) * ((1499 / 2000 : ℝ) - x) * x ^ 3 + (21482657977997 / 4000000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (3 / 4 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (1 / 4 : ℝ) ^ 4 * pairU2DerivPoly 15 7 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (1 / 4 : ℝ) ^ 4 * pairU2DerivPoly 15 7 x =
          (315 / 64 : ℝ) * ((1 : ℝ) - x) ^ 4 + (41319 / 8 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (3 / 4 : ℝ)) + (14924 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (3 / 4 : ℝ)) ^ 2 + (14388 : ℝ) * ((1 : ℝ) - x) * (x - (3 / 4 : ℝ)) ^ 3 + (4624 : ℝ) * (x - (3 / 4 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 15 7 4133 500 1499 2000 3 4
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_fifteen_r7
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 15 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 7 → Fin 15 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 7, ∑ i : Fin 15, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((106 : ℚ) * flagKSub 15 7 / D) ^ 15) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 15) (r := 7) (K := 10) (p₁ := 73) (pm := 1)
    (Cm := 94064160663126002980847740291) (Cp' := 4133 / 500) (H₀r := 106)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_fifteen hpair_u2_fifteen_r7
    (hH_k10_of_nat 15 7 10 73 1 94064160663126002980847740291 4133 500 106 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_fifteen_r8 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((17 / 4 : ℚ) : ℝ) * (shapeQ x) ^ 8 * ((15 : ℝ) - 2 * x) ^ 28 ≤
      ((15 : ℝ) ^ 2 - 2 * (15 : ℝ) * x - x ^ 2) ^ 15 := by
  have h := pair_u2_bound_of_bracket (n := 15) (r := 8) (C := (17 / 4 : ℚ))
    (zl := (779 / 1000 : ℝ)) (zh := (1559 / 2000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (779 / 1000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (779 / 1000 : ℝ) ^ 4 := by norm_num
      suffices hs : (779 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 15 8 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (779 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 15 8 x =
          -((24075 : ℝ) * ((779 / 1000 : ℝ) - x) ^ 4 + (13116027 / 200 : ℝ) * ((779 / 1000 : ℝ) - x) ^ 3 * x + (59398333633 / 1000000 : ℝ) * ((779 / 1000 : ℝ) - x) ^ 2 * x ^ 2 + (17901024105143 / 1000000000 : ℝ) * ((779 / 1000 : ℝ) - x) * x ^ 3 + (1334944076533 / 500000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (24075 : ℝ) * ((779 / 1000 : ℝ) - x) ^ 4 + (13116027 / 200 : ℝ) * ((779 / 1000 : ℝ) - x) ^ 3 * x + (59398333633 / 1000000 : ℝ) * ((779 / 1000 : ℝ) - x) ^ 2 * x ^ 2 + (17901024105143 / 1000000000 : ℝ) * ((779 / 1000 : ℝ) - x) * x ^ 3 + (1334944076533 / 500000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (1559 / 2000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (441 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (441 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 15 8 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (441 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 15 8 x =
          (70485202716527 / 8000000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (40776980562701 / 8000000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (1559 / 2000 : ℝ)) + (2956197603 / 200000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (1559 / 2000 : ℝ)) ^ 2 + (14316643 / 1000 : ℝ) * ((1 : ℝ) - x) * (x - (1559 / 2000 : ℝ)) ^ 3 + (4624 : ℝ) * (x - (1559 / 2000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 15 8 17 4 779 1000 1559 2000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_fifteen_r8
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 15 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 8 → Fin 15 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 8, ∑ i : Fin 15, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((80 : ℚ) * flagKSub 15 8 / D) ^ 15) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 15) (r := 8) (K := 10) (p₁ := 64) (pm := 1)
    (Cm := 94064160663126002980847740291) (Cp' := 17 / 4) (H₀r := 80)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_fifteen hpair_u2_fifteen_r8
    (hH_k10_of_nat 15 8 10 64 1 94064160663126002980847740291 17 4 80 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

end LowDualEllipsoidCerts

/-! ### Section 3: Elementary `[3, 3, 5]` Rigidity & `checkOddDP335` (`k = 16`, `n = 15`) -/

section Rigidity335

/-- Helper: `(δ + k) / 2^k` is antitone in `k` for `k ≥ 3` and `δ ≥ 0`. -/
theorem riesz_weight_anti {δ : ℝ} (hδ : 0 ≤ δ) {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    (δ + (b : ℝ)) / (2 : ℝ) ^ b ≤ (δ + (a : ℝ)) / (2 : ℝ) ^ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ m ih =>
    have hstep : (δ + ((a + (m + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ (a + (m + 1)) ≤
        (δ + ((a + m : ℕ) : ℝ)) / (2 : ℝ) ^ (a + m) := by
      have hpow : (2 : ℝ) ^ (a + (m + 1)) = (2 : ℝ) ^ (a + m) * 2 := by
        rw [show a + (m + 1) = (a + m) + 1 by omega, pow_succ]
      rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
      have ham : (3 : ℝ) ≤ ((a + m : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ a + m by omega)
      have hcast : ((a + (m + 1) : ℕ) : ℝ) = ((a + m : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (a + m) := by positivity
      nlinarith
    exact le_trans hstep ih

private theorem ternary_eq_pm_one_of_ne_zero {x : ℤ}
    (hx : x = -1 ∨ x = 0 ∨ x = 1) (hne : x ≠ 0) : x = -1 ∨ x = 1 := by
  rcases hx with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd rfl hne
  · exact Or.inr rfl

private theorem ternary_rat_mul_pm_one {α : ℚ} {x y : ℤ}
    (hx : x = -1 ∨ x = 1) (hy : y = -1 ∨ y = 1)
    (heq : α * (x : ℚ) = (y : ℚ)) : α = -1 ∨ α = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num at heq ⊢
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Helper: integer combination `a • x + b • y` with `a, b ∈ {-1, 1}` is in `ternaryRels v`
and `span_ℚ(vecQ ∘ h3)` whenever it stays in `{-1, 0, 1}`. -/
private theorem comb_mem_E4 {n : ℕ} {v : Fin n → ℕ} {h3 : Fin 3 → Fin n → ℤ}
    {x y : Fin n → ℤ} (hx : x ∈ ternaryRels v) (hy : y ∈ ternaryRels v)
    (hxV : vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h3 a)))
    (hyV : vecQ y ∈ Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h3 a)))
    (a b : ℤ)
    (hbox : ∀ i : Fin n, a * x i + b * y i = -1 ∨ a * x i + b * y i = 0 ∨ a * x i + b * y i = 1)
    (hwt4 : (Finset.univ.filter fun i : Fin n => a * x i + b * y i ≠ 0).card = 4) :
    ∃ e ∈ ternaryRels v, vecQ e ∈ Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h3 a)) ∧
      e ≠ 0 ∧ l1Weight e = 4 := by
  let z : Fin n → ℤ := fun i => a * x i + b * y i
  have hz_orth : ∑ i : Fin n, z i * (v i : ℤ) = 0 := by
    have hx_o := (mem_ternaryRels.mp hx).2
    have hy_o := (mem_ternaryRels.mp hy).2
    calc ∑ i : Fin n, (a * x i + b * y i) * (v i : ℤ)
        = a * (∑ i : Fin n, x i * (v i : ℤ)) + b * (∑ i : Fin n, y i * (v i : ℤ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hx_o, hy_o]; ring
  have hz_rels : z ∈ ternaryRels v := mem_ternaryRels.mpr ⟨hbox, hz_orth⟩
  have hz_V : vecQ z ∈ Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h3 a)) := by
    have hq : vecQ z = (a : ℚ) • vecQ x + (b : ℚ) • vecQ y := by
      funext i; dsimp [vecQ, z]; push_cast; ring
    rw [hq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hxV) (Submodule.smul_mem _ _ hyV)
  have hz_wt : l1Weight z = 4 := by
    rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr hbox)]
    exact hwt4
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, l1Weight_zero] at hz_wt; omega
  exact ⟨z, hz_rels, hz_V, hz_ne, hz_wt⟩

private theorem exists_e4_of_3355_sym {n : ℕ} {v : Fin n → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h3 : Fin 3 → Fin n → ℤ}
    {h2 : Fin n → ℤ} (h2r : h2 ∈ ternaryRels v)
    (h2V : vecQ h2 ∈ Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h3 a)))
    (hc2 : (supp h2).card = 5)
    {cZ : ℤ} (hcZ_pm : cZ = -1 ∨ cZ = 1)
    {jStar jZero : Fin n} (hj_ne : jStar ≠ jZero) (hjS_in2 : jStar ∈ supp h2)
    (gA gB : Fin n → ℤ) (hgA_r : gA ∈ ternaryRels v) (hgB_r : gB ∈ ternaryRels v)
    (hgA_V : vecQ gA ∈ Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h3 a)))
    (hgB_V : vecQ gB ∈ Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h3 a)))
    (sA sB : ℤ) (hsA : sA = -1 ∨ sA = 1) (hsB : sB = -1 ∨ sB = 1)
    (iA iB : Fin n)
    (hiA_in2 : iA ∈ supp h2) (hiB_not2 : iB ∉ supp h2)
    (hsuppA : supp gA = {jStar, jZero, iA}) (hsuppB : supp gB = {jStar, jZero, iB})
    (hjS_neA : jStar ≠ iA) (hjZ_neA : jZero ≠ iA)
    (hjS_neB : jStar ≠ iB) (hjZ_neB : jZero ≠ iB)
    (h2_jS : cZ * h2 jStar = -(sA * gA jStar))
    (hAB_jS : sA * gA jStar = sB * gB jStar)
    (hAB_jZ : sA * gA jZero = -(sB * gB jZero))
    (h2_iA : cZ * h2 iA = -(sA * gA iA)) :
    ∃ e ∈ ternaryRels v, vecQ e ∈ Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h3 a)) ∧
      e ≠ 0 ∧ l1Weight e = 4 := by
  classical
  have h2b := (mem_ternaryRels.mp h2r).1
  have hgAb := (mem_ternaryRels.mp hgA_r).1
  have hgBb := (mem_ternaryRels.mp hgB_r).1
  have hmem_supp : ∀ {y : Fin n → ℤ} {i : Fin n}, i ∈ supp y ↔ y i ≠ 0 := fun {_ _} => by
    simp [supp]
  have hjZ_inA : jZero ∈ supp gA := by rw [hsuppA]; simp
  have hiB_inB : iB ∈ supp gB := by rw [hsuppB]; simp
  have hcase_jZ : cZ * h2 jZero = 0 ∨ cZ * h2 jZero = -(sA * gA jZero) ∨ cZ * h2 jZero = sA * gA jZero := by
    have h1 : cZ * h2 jZero = -1 ∨ cZ * h2 jZero = 0 ∨ cZ * h2 jZero = 1 := by
      rcases h2b jZero with hv | hv | hv <;> rcases hcZ_pm with rfl | rfl <;> simp [hv]
    have h2 : sA * gA jZero = -1 ∨ sA * gA jZero = 1 := by
      rcases ternary_eq_pm_one_of_ne_zero (hgAb jZero) (hmem_supp.mp hjZ_inA) with gv | gv <;>
        rcases hsA with rfl | rfl <;> simp [gv]
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  rcases hcase_jZ with hZ0 | hZneg | hZpos
  · -- `h2 jZero = 0` ⇒ `sA • gA + cZ • h2 ∈ E4 ∩ V3`!
    have hjZ_not2 : jZero ∉ supp h2 := by
      rw [hmem_supp]; push Not; rcases hcZ_pm with rfl | rfl <;> omega
    have hbox_z : ∀ i : Fin n, sA * gA i + cZ * h2 i = -1 ∨ sA * gA i + cZ * h2 i = 0 ∨ sA * gA i + cZ * h2 i = 1 := by
      intro i
      by_cases h1i : i = jStar
      · subst h1i; exact Or.inr (Or.inl (by omega))
      · by_cases h2i : i = iA
        · subst h2i; exact Or.inr (Or.inl (by omega))
        · by_cases h3i : i = jZero
          · subst h3i; rw [hZ0, add_zero]
            rcases hgAb i with gv | gv | gv <;> rcases hsA with rfl | rfl <;> simp [gv]
          · have hAz : gA i = 0 := by by_contra h; have hm := hmem_supp.mpr h; rw [hsuppA] at hm; simp [h1i, h2i, h3i] at hm
            rcases h2b i with hv | hv | hv <;> rcases hcZ_pm with rfl | rfl <;> simp [hAz, hv]
    have hsupp_z : (Finset.univ.filter fun i : Fin n => sA * gA i + cZ * h2 i ≠ 0) =
        insert jZero (supp h2 \ {jStar, iA}) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_sdiff, Finset.mem_singleton, hmem_supp]
      by_cases h1i : i = jStar
      · subst h1i; simp [show sA * gA i + cZ * h2 i = 0 by omega, hj_ne]
      · by_cases h2i : i = iA
        · subst h2i; simp [show sA * gA i + cZ * h2 i = 0 by omega, hjZ_neA.symm]
        · by_cases h3i : i = jZero
          · subst h3i; rw [hZ0, add_zero]
            have hgn := hmem_supp.mp hjZ_inA
            rcases hsA with rfl | rfl <;> simp [hgn]
          · have hAz : gA i = 0 := by by_contra h; have hm := hmem_supp.mpr h; rw [hsuppA] at hm; simp [h1i, h2i, h3i] at hm
            rcases hcZ_pm with rfl | rfl <;> simp [hAz, h1i, h2i, h3i]
    have hwt4 : (Finset.univ.filter fun i : Fin n => sA * gA i + cZ * h2 i ≠ 0).card = 4 := by
      rw [hsupp_z, Finset.card_insert_of_notMem (fun h => hjZ_not2 (Finset.mem_sdiff.mp h).1),
        Finset.card_sdiff, Finset.inter_eq_left.mpr (by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl; exact hjS_in2; exact hiA_in2),
        Finset.card_pair hjS_neA, hc2]
    exact comb_mem_E4 hgA_r h2r hgA_V h2V sA cZ hbox_z hwt4
  · -- `cZ * h2 jZero = -(sA * gA jZero)` ⇒ `sA • gA + cZ • h2` has weight `2`, contradiction!
    exfalso
    have hjZ_in2 : jZero ∈ supp h2 := by
      rw [hmem_supp]; intro h2z; rw [h2z, mul_zero] at hZneg
      have hgn := hmem_supp.mp hjZ_inA; rcases hsA with rfl | rfl <;> omega
    let z : Fin n → ℤ := fun i => sA * gA i + cZ * h2 i
    have hbox_z : ∀ i : Fin n, z i = -1 ∨ z i = 0 ∨ z i = 1 := fun i => by
      by_cases h1i : i = jStar
      · subst h1i; exact Or.inr (Or.inl (by dsimp [z]; omega))
      · by_cases h2i : i = iA
        · subst h2i; exact Or.inr (Or.inl (by dsimp [z]; omega))
        · by_cases h3i : i = jZero
          · subst h3i; exact Or.inr (Or.inl (by dsimp [z]; omega))
          · have hAz : gA i = 0 := by by_contra h; have hm := hmem_supp.mpr h; rw [hsuppA] at hm; simp [h1i, h2i, h3i] at hm
            rcases h2b i with hv | hv | hv <;> rcases hcZ_pm with rfl | rfl <;> simp [z, hAz, hv]
    have hz_orth : ∑ i : Fin n, z i * (v i : ℤ) = 0 := by
      calc ∑ i : Fin n, (sA * gA i + cZ * h2 i) * (v i : ℤ)
          = sA * (∑ i : Fin n, gA i * (v i : ℤ)) + cZ * (∑ i : Fin n, h2 i * (v i : ℤ)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [(mem_ternaryRels.mp hgA_r).2, (mem_ternaryRels.mp h2r).2]; ring
    have hsupp_z : supp z = supp h2 \ {jStar, jZero, iA} := by
      ext i; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1i : i = jStar
      · subst h1i; simp [z, show sA * gA i + cZ * h2 i = 0 by omega]
      · by_cases h2i : i = jZero
        · subst h2i; simp [z, show sA * gA i + cZ * h2 i = 0 by omega]
        · by_cases h3i : i = iA
          · subst h3i; simp [z, show sA * gA i + cZ * h2 i = 0 by omega]
          · have hAz : gA i = 0 := by by_contra h; have hm := hmem_supp.mpr h; rw [hsuppA] at hm; simp [h1i, h2i, h3i] at hm
            rcases hcZ_pm with rfl | rfl <;> simp [z, hAz, h1i, h2i, h3i]
    have h3card : ({jStar, jZero, iA} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hj_ne, hjS_neA]), Finset.card_pair hjZ_neA]
    have hz_wt : l1Weight z = 2 := by
      rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr hbox_z), hsupp_z, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl; exact hjS_in2; exact hjZ_in2; exact hiA_in2),
        h3card, hc2]
    have hz_ne : z ≠ 0 := by intro h0; rw [h0, l1Weight_zero] at hz_wt; omega
    have := l1Weight_ge_three_of_ne_zero hv_inj hv_pos (mem_ternaryRels.mpr ⟨hbox_z, hz_orth⟩) hz_ne
    omega
  · -- `cZ * h2 jZero = sA * gA jZero = -(sB * gB jZero)` ⇒ `sB • gB + cZ • h2 ∈ E4 ∩ V3`!
    have hjZ_in2 : jZero ∈ supp h2 := by
      rw [hmem_supp]; intro h2z; rw [h2z, mul_zero] at hZpos
      have hgn := hmem_supp.mp hjZ_inA; rcases hsA with rfl | rfl <;> omega
    have hbox_z : ∀ i : Fin n, sB * gB i + cZ * h2 i = -1 ∨ sB * gB i + cZ * h2 i = 0 ∨ sB * gB i + cZ * h2 i = 1 := by
      intro i
      by_cases h1i : i = jStar
      · subst h1i; exact Or.inr (Or.inl (by omega))
      · by_cases h2i : i = jZero
        · subst h2i; exact Or.inr (Or.inl (by omega))
        · by_cases h3i : i = iB
          · subst h3i
            have h2z : h2 i = 0 := by by_contra h; exact hiB_not2 (hmem_supp.mpr h)
            rcases hgBb i with gv | gv | gv <;> rcases hsB with rfl | rfl <;> simp [h2z, gv]
          · have hBz : gB i = 0 := by by_contra h; have hm := hmem_supp.mpr h; rw [hsuppB] at hm; simp [h1i, h2i, h3i] at hm
            rcases h2b i with hv | hv | hv <;> rcases hcZ_pm with rfl | rfl <;> simp [hBz, hv]
    have hsupp_z : (Finset.univ.filter fun i : Fin n => sB * gB i + cZ * h2 i ≠ 0) =
        insert iB (supp h2 \ {jStar, jZero}) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_sdiff, Finset.mem_singleton, hmem_supp]
      by_cases h1i : i = jStar
      · subst h1i; simp [show sB * gB i + cZ * h2 i = 0 by omega, hjS_neB]
      · by_cases h2i : i = jZero
        · subst h2i; simp [show sB * gB i + cZ * h2 i = 0 by omega, hjZ_neB]
        · by_cases h3i : i = iB
          · subst h3i
            have h2z : h2 i = 0 := by by_contra h; exact hiB_not2 (hmem_supp.mpr h)
            have hgn := hmem_supp.mp hiB_inB
            rcases hsB with rfl | rfl <;> simp [h2z, hgn]
          · have hBz : gB i = 0 := by by_contra h; have hm := hmem_supp.mpr h; rw [hsuppB] at hm; simp [h1i, h2i, h3i] at hm
            rcases hcZ_pm with rfl | rfl <;> simp [hBz, h1i, h2i, h3i]
    have hwt4 : (Finset.univ.filter fun i : Fin n => sB * gB i + cZ * h2 i ≠ 0).card = 4 := by
      rw [hsupp_z, Finset.card_insert_of_notMem (fun h => hiB_not2 (Finset.mem_sdiff.mp h).1),
        Finset.card_sdiff, Finset.inter_eq_left.mpr (by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl; exact hjS_in2; exact hjZ_in2),
        Finset.card_pair hj_ne, hc2]
    exact comb_mem_E4 hgB_r h2r hgB_V h2V sB cZ hbox_z hwt4

/-- **Elementary `[3, 3, 5, 5]` Rigidity (`exists_e4_of_3355`):**
If `h0, h1, h2` are `ℚ`-LI ternary relations of weights `3, 3, 5` and `h3 ∈ span_ℚ(h0, h1, h2)`
is a ternary relation of weight `5` in the 4th odd coset `suppVec h0 + suppVec h1 + suppVec h2`,
then `E_4 ∩ span_ℚ(h0, h1, h2)` is nonempty! -/
theorem exists_e4_of_3355 {n : ℕ} {v : Fin n → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h3 : Fin 3 → Fin n → ℤ}
    (hh3_rels : ∀ a : Fin 3, h3 a ∈ ternaryRels v)
    (hh3_wt : l1Weight (h3 0) = 3 ∧ l1Weight (h3 1) = 3 ∧ l1Weight (h3 2) = 5)
    (hh3_li : LinearIndependent ℚ (fun a : Fin 3 => vecQ (h3 a)))
    {x : Fin n → ℤ} (hx_rels : x ∈ ternaryRels v)
    (hx_V : vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h3 a)))
    (hx_wt : l1Weight x = 5)
    (hx_supp : suppVec x = suppVec (h3 0) + suppVec (h3 1) + suppVec (h3 2)) :
    ∃ e ∈ ternaryRels v, vecQ e ∈ Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h3 a)) ∧
      e ≠ 0 ∧ l1Weight e = 4 := by
  classical
  let V3 := Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h3 a))
  let h0 := h3 0; let h1 := h3 1; let h2 := h3 2
  have h0r : h0 ∈ ternaryRels v := hh3_rels 0
  have h1r : h1 ∈ ternaryRels v := hh3_rels 1
  have h2r : h2 ∈ ternaryRels v := hh3_rels 2
  have h0b := (mem_ternaryRels.mp h0r).1
  have h1b := (mem_ternaryRels.mp h1r).1
  have h2b := (mem_ternaryRels.mp h2r).1
  have hxb := (mem_ternaryRels.mp hx_rels).1
  have h0V : vecQ h0 ∈ V3 := Submodule.subset_span ⟨0, rfl⟩
  have h1V : vecQ h1 ∈ V3 := Submodule.subset_span ⟨1, rfl⟩
  have h2V : vecQ h2 ∈ V3 := Submodule.subset_span ⟨2, rfl⟩
  have hc0 : (supp h0).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr h0b)]; exact hh3_wt.1
  have hc1 : (supp h1).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr h1b)]; exact hh3_wt.2.1
  have hc2 : (supp h2).card = 5 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr h2b)]; exact hh3_wt.2.2
  have hcx : (supp x).card = 5 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr hxb)]; exact hx_wt
  have hmem_supp : ∀ {y : Fin n → ℤ} {i : Fin n}, i ∈ supp y ↔ y i ≠ 0 := fun {_ _} => by
    simp [supp]
  have hsupp_zmod : ∀ {y : Fin n → ℤ} (hy : ∀ i, y i = -1 ∨ y i = 0 ∨ y i = 1) (i : Fin n),
      suppVec y i = if i ∈ supp y then 1 else 0 := fun hy i => by
    rcases hy i with h | h | h <;> simp [supp, suppVec, h]
  -- Express `vecQ x = α • vecQ h0 + β • vecQ h1 + γ • vecQ h2`
  have hx_V' := hx_V
  rw [Submodule.mem_span_range_iff_exists_fun] at hx_V'
  obtain ⟨c, hc⟩ := hx_V'
  let α : ℚ := c 0; let β : ℚ := c 1; let γ : ℚ := c 2
  have hlin : ∀ i : Fin n, (x i : ℚ) = α * (h0 i : ℚ) + β * (h1 i : ℚ) + γ * (h2 i : ℚ) := by
    intro i
    have hi := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, vecQ] at hi
    exact hi.symm
  -- Analyze `I01 = supp h0 ∩ supp h1` (`|I01| ∈ {0, 1, 2, 3}`)
  let I01 := supp h0 ∩ supp h1
  have hI01_le : I01.card ≤ 3 := le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
  have hI01_ne3 : I01.card ≠ 3 := by
    intro h3c
    have hsub0 : supp h0 ⊆ supp h1 := by
      have heq : I01 = supp h0 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      rw [← heq]; exact Finset.inter_subset_right
    have heq_supp : supp h0 = supp h1 := Finset.eq_of_subset_of_card_le hsub0 (by omega)
    have hsupp_eq : suppVec h1 = suppVec h0 := by
      funext i; rw [hsupp_zmod h1b i, hsupp_zmod h0b i, heq_supp]
    have hprops := halfSum_halfDiff_props h0r h1r hsupp_eq
    have hs_or_d : halfSum h0 h1 = 0 ∨ halfDiff h0 h1 = 0 := by
      by_contra hboth; push Not at hboth
      have hw1 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hprops.1 hboth.1
      have hw2 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hprops.2.1 hboth.2
      have hsum := hprops.2.2.1
      have hw0 : l1Weight h0 = 3 := hh3_wt.1
      omega
    have hdep : vecQ h1 = vecQ h0 ∨ vecQ h1 = -vecQ h0 := by
      rcases hs_or_d with hs0 | hd0
      · have hneg := hprops.2.2.2.1.mp hs0
        exact Or.inr (by funext i; simp [vecQ, hneg])
      · have hpos := hprops.2.2.2.2.1.mp hd0
        exact Or.inl (by funext i; simp [vecQ, hpos])
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have hdep' : LinearIndependent ℚ (fun a : Fin 3 => vecQ (h3 a)) → False := fun hli => by
      have hcard := Fintype.linearIndependent_iff.mp hli
      rcases hdep with heq | hneg
      · have h := hcard (fun a => if a = 0 then (1 : ℚ) else if a = 1 then -1 else 0) (by
          simp only [Fin.sum_univ_three, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
            show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, one_smul, neg_smul, zero_smul, add_zero]
          change vecQ h0 + -vecQ h1 = 0; rw [heq]; abel) 0
        norm_num at h
      · have h := hcard (fun a => if a = 0 then (1 : ℚ) else if a = 1 then 1 else 0) (by
          simp only [Fin.sum_univ_three, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
            show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, one_smul, zero_smul, add_zero]
          change vecQ h0 + vecQ h1 = 0; rw [hneg]; abel) 0
        norm_num at h
    exact hdep' hh3_li
  by_cases hI01_1 : I01.card = 1
  · -- Case `|I01| = 1`: `h0 - s • h1 ∈ E4 ∩ V3`!
    obtain ⟨i0, hi0_eq⟩ := Finset.card_eq_one.mp hI01_1
    have hi0_mem : i0 ∈ I01 := by rw [hi0_eq]; exact Finset.mem_singleton_self i0
    have hi0_0 : h0 i0 ≠ 0 := hmem_supp.mp (Finset.mem_inter.mp hi0_mem).1
    have hi0_1 : h1 i0 ≠ 0 := hmem_supp.mp (Finset.mem_inter.mp hi0_mem).2
    let s : ℤ := -(h0 i0 * h1 i0)
    have hs_pm : s = -1 ∨ s = 1 := by
      rcases ternary_eq_pm_one_of_ne_zero (h0b i0) hi0_0 with h0v | h0v <;>
        rcases ternary_eq_pm_one_of_ne_zero (h1b i0) hi0_1 with h1v | h1v <;>
        simp [s, h0v, h1v]
    have hbox_z : ∀ i : Fin n, 1 * h0 i + s * h1 i = -1 ∨ 1 * h0 i + s * h1 i = 0 ∨ 1 * h0 i + s * h1 i = 1 := by
      intro i
      by_cases hi : i = i0
      · subst hi
        rcases ternary_eq_pm_one_of_ne_zero (h0b i) hi0_0 with h0v | h0v <;>
          rcases ternary_eq_pm_one_of_ne_zero (h1b i) hi0_1 with h1v | h1v <;>
          simp [s, h0v, h1v]
      · have hnot : i ∉ I01 := by rw [hi0_eq]; simpa using hi
        have hdisj : h0 i = 0 ∨ h1 i = 0 := by
          by_contra hboth; push Not at hboth
          exact hnot (Finset.mem_inter.mpr ⟨hmem_supp.mpr hboth.1, hmem_supp.mpr hboth.2⟩)
        rcases hdisj with h0z | h1z
        · rcases h1b i with h1v | h1v | h1v <;> rcases hs_pm with hsv | hsv <;> simp [h0z, h1v, hsv]
        · rcases h0b i with h0v | h0v | h0v <;> simp [h1z, h0v]
    have hsupp_z : (Finset.univ.filter fun i : Fin n => 1 * h0 i + s * h1 i ≠ 0) =
        (supp h0 \ {i0}) ∪ (supp h1 \ {i0}) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_sdiff, Finset.mem_singleton, hmem_supp]
      by_cases hi : i = i0
      · subst hi
        have hzero : 1 * h0 i + s * h1 i = 0 := by
          rcases ternary_eq_pm_one_of_ne_zero (h0b i) hi0_0 with h0v | h0v <;>
            rcases ternary_eq_pm_one_of_ne_zero (h1b i) hi0_1 with h1v | h1v <;>
            simp [s, h0v, h1v]
        rw [hzero]; simp
      · have hnot : i ∉ I01 := by rw [hi0_eq]; simpa using hi
        have hdisj : h0 i = 0 ∨ h1 i = 0 := by
          by_contra hboth; push Not at hboth
          exact hnot (Finset.mem_inter.mpr ⟨hmem_supp.mpr hboth.1, hmem_supp.mpr hboth.2⟩)
        rcases hdisj with h0z | h1z
        · rcases hs_pm with hsv | hsv <;> simp [hi, h0z, hsv]
        · simp [hi, h1z]
    have hdisj_s : Disjoint (supp h0 \ {i0}) (supp h1 \ {i0}) := by
      rw [Finset.disjoint_left]; intro i ha hb
      have hiI : i ∈ I01 := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp hb).1⟩
      rw [hi0_eq, Finset.mem_singleton] at hiI
      exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_singleton.mpr hiI)
    have hwt4 : (Finset.univ.filter fun i : Fin n => 1 * h0 i + s * h1 i ≠ 0).card = 4 := by
      rw [hsupp_z, Finset.card_union_of_disjoint hdisj_s,
        Finset.card_sdiff, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hi0_mem).1),
        Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hi0_mem).2)]
      simp [hc0, hc1]
    exact comb_mem_E4 h0r h1r h0V h1V 1 s hbox_z hwt4
  by_cases hI01_0 : I01.card = 0
  · -- Case `|I01| = 0` (`supp h0` and `supp h1` disjoint!)
    have hdisj01 : Disjoint (supp h0) (supp h1) := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hI01_0)
    let U := supp h0 ∪ supp h1
    have hU_card : U.card = 6 := by rw [Finset.card_union_of_disjoint hdisj01, hc0, hc1]
    -- On `U`, `supp x ∩ U` and `supp h2 ∩ U` partition `U`; outside `U`, `supp x \ U = supp h2 \ U`!
    have h_out : supp x \ U = supp h2 \ U := by
      ext i; simp only [U, Finset.mem_sdiff, Finset.mem_union, not_or]
      constructor
      · rintro ⟨hxi, hn0, hn1⟩
        refine ⟨?_, hn0, hn1⟩
        have hs : suppVec x i = suppVec h0 i + suppVec h1 i + suppVec h2 i := congrFun hx_supp i
        rw [hsupp_zmod hxb i, hsupp_zmod h0b i, hsupp_zmod h1b i, hsupp_zmod h2b i] at hs
        simp [hxi, hn0, hn1] at hs
        by_contra hn2; simp [hn2] at hs
      · rintro ⟨h2i, hn0, hn1⟩
        refine ⟨?_, hn0, hn1⟩
        have hs : suppVec x i = suppVec h0 i + suppVec h1 i + suppVec h2 i := congrFun hx_supp i
        rw [hsupp_zmod hxb i, hsupp_zmod h0b i, hsupp_zmod h1b i, hsupp_zmod h2b i] at hs
        simp [h2i, hn0, hn1] at hs
        by_contra hnx; simp [hnx] at hs
    have h_in_disj : Disjoint (supp x ∩ U) (supp h2 ∩ U) := by
      rw [Finset.disjoint_left]; intro i hxi h2i
      have hiU : i ∈ U := (Finset.mem_inter.mp hxi).2
      have h01_sum : suppVec h0 i + suppVec h1 i = 1 := by
        rcases Finset.mem_union.mp hiU with hi0 | hi1
        · have hn1 : i ∉ supp h1 := Finset.disjoint_left.mp hdisj01 hi0
          simp [hsupp_zmod h0b i, hsupp_zmod h1b i, hi0, hn1]
        · have hn0 : i ∉ supp h0 := Finset.disjoint_right.mp hdisj01 hi1
          simp [hsupp_zmod h0b i, hsupp_zmod h1b i, hi1, hn0]
      have hs := congrFun hx_supp i
      simp only [Pi.add_apply] at hs
      rw [h01_sum, hsupp_zmod hxb i, hsupp_zmod h2b i] at hs
      simp [(Finset.mem_inter.mp hxi).1, (Finset.mem_inter.mp h2i).1] at hs
    have h_in_union : (supp x ∩ U) ∪ (supp h2 ∩ U) = U := by
      ext i; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨_, hiU⟩ | ⟨_, hiU⟩) <;> exact hiU
      · intro hiU
        have h01_sum : suppVec h0 i + suppVec h1 i = 1 := by
          rcases Finset.mem_union.mp hiU with hi0 | hi1
          · have hn1 : i ∉ supp h1 := Finset.disjoint_left.mp hdisj01 hi0
            simp [hsupp_zmod h0b i, hsupp_zmod h1b i, hi0, hn1]
          · have hn0 : i ∉ supp h0 := Finset.disjoint_right.mp hdisj01 hi1
            simp [hsupp_zmod h0b i, hsupp_zmod h1b i, hi1, hn0]
        have hs := congrFun hx_supp i
        simp only [Pi.add_apply] at hs
        rw [h01_sum, hsupp_zmod hxb i, hsupp_zmod h2b i] at hs
        by_cases h2i : i ∈ supp h2
        · exact Or.inr ⟨h2i, hiU⟩
        · simp [h2i] at hs
          refine Or.inl ⟨?_, hiU⟩
          by_contra hnx; simp [hnx] at hs
    have hsum_in : (supp x ∩ U).card + (supp h2 ∩ U).card = 6 := by
      rw [← Finset.card_union_of_disjoint h_in_disj, h_in_union, hU_card]
    have hcard_split_x : (supp x ∩ U).card + (supp x \ U).card = 5 := by
      rw [Finset.card_inter_add_card_sdiff, hcx]
    have hcard_split_2 : (supp h2 ∩ U).card + (supp h2 \ U).card = 5 := by
      rw [Finset.card_inter_add_card_sdiff, hc2]
    have h2in_card : (supp h2 ∩ U).card = 3 := by rw [h_out] at hcard_split_x; omega
    have h2out_card : (supp h2 \ U).card = 2 := by omega
    -- Deduce `γ ∈ {-1, 1}`, `α ∈ {-1, 1}`, `β ∈ {-1, 1}`!
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (supp h2 \ U).card)
    have hk2 : h2 k ≠ 0 := hmem_supp.mp (Finset.mem_sdiff.mp hk).1
    have hkx : x k ≠ 0 := hmem_supp.mp (Finset.mem_sdiff.mp (h_out ▸ hk)).1
    have hk0 : h0 k = 0 := by by_contra h; exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_union_left _ (hmem_supp.mpr h))
    have hk1 : h1 k = 0 := by by_contra h; exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_union_right _ (hmem_supp.mpr h))
    have hγ_pm : γ = -1 ∨ γ = 1 := by
      have hl := hlin k; rw [hk0, hk1] at hl; simp at hl
      exact ternary_rat_mul_pm_one (ternary_eq_pm_one_of_ne_zero (h2b k) hk2)
        (ternary_eq_pm_one_of_ne_zero (hxb k) hkx) hl.symm
    obtain ⟨cZ, hcZ_pm, hcZ_eq⟩ : ∃ cZ : ℤ, (cZ = -1 ∨ cZ = 1) ∧ γ = (cZ : ℚ) := by
      rcases hγ_pm with h | h
      · exact ⟨-1, Or.inl rfl, by simpa using h⟩
      · exact ⟨1, Or.inr rfl, by simpa using h⟩
    -- Helper: for any `i ∈ supp h0` (or `supp h1`), `x i - cZ * h2 i ∈ {-1, 1}`!
    have hdiff_pm_U : ∀ i ∈ U, x i - cZ * h2 i = -1 ∨ x i - cZ * h2 i = 1 := by
      intro i hiU
      have hmem_u : i ∈ (supp x ∩ U) ∪ (supp h2 ∩ U) := by rw [h_in_union]; exact hiU
      rcases Finset.mem_union.mp hmem_u with hxi | h2i
      · have hn2 : i ∉ supp h2 := fun h2m =>
          Finset.disjoint_left.mp h_in_disj hxi (Finset.mem_inter.mpr ⟨h2m, hiU⟩)
        have h2z : h2 i = 0 := by by_contra h; exact hn2 (hmem_supp.mpr h)
        have hxn : x i ≠ 0 := hmem_supp.mp (Finset.mem_inter.mp hxi).1
        rcases ternary_eq_pm_one_of_ne_zero (hxb i) hxn with hv | hv <;> simp [h2z, hv]
      · have hnx : i ∉ supp x := fun hxm =>
          Finset.disjoint_right.mp h_in_disj h2i (Finset.mem_inter.mpr ⟨hxm, hiU⟩)
        have hxz : x i = 0 := by by_contra h; exact hnx (hmem_supp.mpr h)
        have h2n : h2 i ≠ 0 := hmem_supp.mp (Finset.mem_inter.mp h2i).1
        rcases ternary_eq_pm_one_of_ne_zero (h2b i) h2n with hv | hv <;> rcases hcZ_pm with hcv | hcv <;> simp [hxz, hv, hcv]
    obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < (supp h0).card)
    have hα_pm : α = -1 ∨ α = 1 := by
      have hi0_n1 : h1 i0 = 0 := by by_contra h; exact Finset.disjoint_left.mp hdisj01 hi0 (hmem_supp.mpr h)
      have hl := hlin i0; rw [hi0_n1, hcZ_eq] at hl; simp at hl
      have heq : α * (h0 i0 : ℚ) = ((x i0 - cZ * h2 i0 : ℤ) : ℚ) := by push_cast; linarith
      exact ternary_rat_mul_pm_one (ternary_eq_pm_one_of_ne_zero (h0b i0) (hmem_supp.mp hi0))
        (hdiff_pm_U i0 (Finset.mem_union_left _ hi0)) heq
    obtain ⟨i1, hi1⟩ := Finset.card_pos.mp (by omega : 0 < (supp h1).card)
    have hβ_pm : β = -1 ∨ β = 1 := by
      have hi1_n0 : h0 i1 = 0 := by by_contra h; exact Finset.disjoint_right.mp hdisj01 hi1 (hmem_supp.mpr h)
      have hl := hlin i1; rw [hi1_n0, hcZ_eq] at hl; simp at hl
      have heq : β * (h1 i1 : ℚ) = ((x i1 - cZ * h2 i1 : ℤ) : ℚ) := by push_cast; linarith
      exact ternary_rat_mul_pm_one (ternary_eq_pm_one_of_ne_zero (h1b i1) (hmem_supp.mp hi1))
        (hdiff_pm_U i1 (Finset.mem_union_right _ hi1)) heq
    obtain ⟨aZ, haZ_pm, haZ_eq⟩ : ∃ aZ : ℤ, (aZ = -1 ∨ aZ = 1) ∧ α = (aZ : ℚ) := by
      rcases hα_pm with h | h; exact ⟨-1, Or.inl rfl, by simpa using h⟩; exact ⟨1, Or.inr rfl, by simpa using h⟩
    obtain ⟨bZ, hbZ_pm, hbZ_eq⟩ : ∃ bZ : ℤ, (bZ = -1 ∨ bZ = 1) ∧ β = (bZ : ℚ) := by
      rcases hβ_pm with h | h; exact ⟨-1, Or.inl rfl, by simpa using h⟩; exact ⟨1, Or.inr rfl, by simpa using h⟩
    have hlinZ : ∀ i : Fin n, x i = aZ * h0 i + bZ * h1 i + cZ * h2 i := fun i => by
      have hl := hlin i; rw [haZ_eq, hbZ_eq, hcZ_eq] at hl; exact_mod_cast hl
    -- Pigeonhole: `|(supp h0 ∩ supp h2)| + |(supp h1 ∩ supp h2)| = 3` ⇒ one is `≥ 2`!
    have hpart_h2U : (supp h0 ∩ supp h2).card + (supp h1 ∩ supp h2).card = 3 := by
      rw [← Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj01),
        ← Finset.union_inter_distrib_right, Finset.inter_comm, h2in_card]
    -- Helper: if `g ∈ {h0, h1}` has coefficient `sZ ∈ {±1}` and `|(supp g ∩ supp h2)| ≥ 2`
    -- with the other vanishing on `supp g`, then `sZ • g + cZ • h2 ∈ E4 ∩ V3`!
    have hfinish : ∀ (g : Fin n → ℤ) (hg_r : g ∈ ternaryRels v) (hg_V : vecQ g ∈ V3)
        (hg_c : (supp g).card = 3) (sZ : ℤ) (hsZ : sZ = -1 ∨ sZ = 1)
        (hg_eq : ∀ i ∈ supp g, x i = sZ * g i + cZ * h2 i)
        (hg_subU : supp g ⊆ U)
        (hge2 : 2 ≤ (supp g ∩ supp h2).card),
        ∃ e ∈ ternaryRels v, vecQ e ∈ V3 ∧ e ≠ 0 ∧ l1Weight e = 4 := by
      intro g hg_r hg_V hg_c sZ hsZ hg_eq hg_subU hge2
      have hgb := (mem_ternaryRels.mp hg_r).1
      -- On `i ∈ supp g ∩ supp h2`, `x i = 0`, so `sZ * g i + cZ * h2 i = 0`!
      have hcancel : ∀ i ∈ supp g ∩ supp h2, sZ * g i + cZ * h2 i = 0 := by
        intro i hi
        have hiU : i ∈ U := hg_subU (Finset.mem_inter.mp hi).1
        have hi2U : i ∈ supp h2 ∩ U := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).2, hiU⟩
        have hnx : i ∉ supp x := fun hxm =>
          Finset.disjoint_right.mp h_in_disj hi2U (Finset.mem_inter.mpr ⟨hxm, hiU⟩)
        have hxz : x i = 0 := by by_contra h; exact hnx (hmem_supp.mpr h)
        have := hg_eq i (Finset.mem_inter.mp hi).1
        omega
      have hbox_z : ∀ i : Fin n, sZ * g i + cZ * h2 i = -1 ∨ sZ * g i + cZ * h2 i = 0 ∨ sZ * g i + cZ * h2 i = 1 := by
        intro i
        by_cases hig : i ∈ supp g
        · by_cases hi2 : i ∈ supp h2
          · exact Or.inr (Or.inl (hcancel i (Finset.mem_inter.mpr ⟨hig, hi2⟩)))
          · have h2z : h2 i = 0 := by by_contra h; exact hi2 (hmem_supp.mpr h)
            rcases hgb i with gv | gv | gv <;> rcases hsZ with sv | sv <;> simp [h2z, gv, sv]
        · have hgz : g i = 0 := by by_contra h; exact hig (hmem_supp.mpr h)
          rcases h2b i with h2v | h2v | h2v <;> rcases hcZ_pm with cv | cv <;> simp [hgz, h2v, cv]
      have hsupp_z : (Finset.univ.filter fun i : Fin n => sZ * g i + cZ * h2 i ≠ 0) =
          (supp g \ supp h2) ∪ (supp h2 \ supp g) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff, hmem_supp]
        by_cases hig : g i = 0
        · rcases hcZ_pm with cv | cv <;> simp [hig, cv]
        · by_cases hi2 : h2 i = 0
          · rcases hsZ with sv | sv <;> simp [hig, hi2, sv]
          · have hc := hcancel i (Finset.mem_inter.mpr ⟨hmem_supp.mpr hig, hmem_supp.mpr hi2⟩)
            simp [hig, hi2, hc]
      have hdisj_sd : Disjoint (supp g \ supp h2) (supp h2 \ supp g) := by
        rw [Finset.disjoint_left]; intro i ha hb; exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
      have hcard_z : (Finset.univ.filter fun i : Fin n => sZ * g i + cZ * h2 i ≠ 0).card =
          8 - 2 * (supp g ∩ supp h2).card := by
        rw [hsupp_z, Finset.card_union_of_disjoint hdisj_sd, Finset.card_sdiff, Finset.card_sdiff,
          Finset.inter_comm (supp h2) (supp g)]
        have hle3 : (supp g ∩ supp h2).card ≤ 3 := le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
        omega
      have hle3 : (supp g ∩ supp h2).card ≤ 3 := le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
      by_cases h3i : (supp g ∩ supp h2).card = 3
      · exfalso
        let z : Fin n → ℤ := fun i => sZ * g i + cZ * h2 i
        have hz_orth : ∑ i : Fin n, z i * (v i : ℤ) = 0 := by
          calc ∑ i : Fin n, (sZ * g i + cZ * h2 i) * (v i : ℤ)
              = sZ * (∑ i : Fin n, g i * (v i : ℤ)) + cZ * (∑ i : Fin n, h2 i * (v i : ℤ)) := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
            _ = 0 := by rw [(mem_ternaryRels.mp hg_r).2, (mem_ternaryRels.mp h2r).2]; ring
        have hz_rels : z ∈ ternaryRels v := mem_ternaryRels.mpr ⟨hbox_z, hz_orth⟩
        have hz_wt : l1Weight z = 2 := by
          rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr hbox_z)]
          change (Finset.univ.filter fun i : Fin n => sZ * g i + cZ * h2 i ≠ 0).card = 2
          rw [hcard_z, h3i]
        have hz_ne : z ≠ 0 := by intro h0; rw [h0, l1Weight_zero] at hz_wt; omega
        have := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hz_rels hz_ne
        omega
      · have hwt4 : (Finset.univ.filter fun i : Fin n => sZ * g i + cZ * h2 i ≠ 0).card = 4 := by
          rw [hcard_z]; omega
        exact comb_mem_E4 hg_r h2r hg_V h2V sZ cZ hbox_z hwt4
    by_cases h0ge2 : 2 ≤ (supp h0 ∩ supp h2).card
    · exact hfinish h0 h0r h0V hc0 aZ haZ_pm (fun i hi => by
        have h1z : h1 i = 0 := by by_contra h; exact Finset.disjoint_left.mp hdisj01 hi (hmem_supp.mpr h)
        have := hlinZ i; rw [h1z] at this; simpa using this) Finset.subset_union_left h0ge2
    · exact hfinish h1 h1r h1V hc1 bZ hbZ_pm (fun i hi => by
        have h0z : h0 i = 0 := by by_contra h; exact Finset.disjoint_right.mp hdisj01 hi (hmem_supp.mpr h)
        have := hlinZ i; rw [h0z] at this; simpa using this) Finset.subset_union_right (by omega)
  · -- Case `|I01| = 2`:
    have hI01_2 : I01.card = 2 := by omega
    obtain ⟨j1, j2, hj12, hI01_eq⟩ := Finset.card_eq_two.mp hI01_2
    have hsd0_card : (supp h0 \ supp h1).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_comm]; change (supp h0).card - I01.card = 1; omega
    have hsd1_card : (supp h1 \ supp h0).card = 1 := by
      rw [Finset.card_sdiff]; change (supp h1).card - I01.card = 1; omega
    obtain ⟨i3, hi3_eq⟩ := Finset.card_eq_one.mp hsd0_card
    obtain ⟨i4, hi4_eq⟩ := Finset.card_eq_one.mp hsd1_card
    have hi3_0 : i3 ∈ supp h0 := (Finset.mem_sdiff.mp (hi3_eq ▸ Finset.mem_singleton_self i3)).1
    have hi3_n1 : i3 ∉ supp h1 := (Finset.mem_sdiff.mp (hi3_eq ▸ Finset.mem_singleton_self i3)).2
    have hi4_1 : i4 ∈ supp h1 := (Finset.mem_sdiff.mp (hi4_eq ▸ Finset.mem_singleton_self i4)).1
    have hi4_n0 : i4 ∉ supp h0 := (Finset.mem_sdiff.mp (hi4_eq ▸ Finset.mem_singleton_self i4)).2
    have hi34 : i3 ≠ i4 := fun heq => hi3_n1 (heq ▸ hi4_1)
    have hj1_I : j1 ∈ I01 := hI01_eq ▸ Finset.mem_insert_self j1 {j2}
    have hj2_I : j2 ∈ I01 := hI01_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j2)
    have hj1_0 : j1 ∈ supp h0 := (Finset.mem_inter.mp hj1_I).1
    have hj1_1 : j1 ∈ supp h1 := (Finset.mem_inter.mp hj1_I).2
    have hj2_0 : j2 ∈ supp h0 := (Finset.mem_inter.mp hj2_I).1
    have hj2_1 : j2 ∈ supp h1 := (Finset.mem_inter.mp hj2_I).2
    have hj1_ne_i3 : j1 ≠ i3 := fun heq => hi3_n1 (heq ▸ hj1_1)
    have hj2_ne_i3 : j2 ≠ i3 := fun heq => hi3_n1 (heq ▸ hj2_1)
    have hj1_ne_i4 : j1 ≠ i4 := fun heq => hi4_n0 (heq ▸ hj1_0)
    have hj2_ne_i4 : j2 ≠ i4 := fun heq => hi4_n0 (heq ▸ hj2_0)
    have hsupp0_eq : supp h0 = {j1, j2, i3} := by
      ext i; constructor
      · intro hi
        by_cases hi1 : i ∈ supp h1
        · have : i ∈ I01 := Finset.mem_inter.mpr ⟨hi, hi1⟩
          rw [hI01_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
        · have : i ∈ supp h0 \ supp h1 := Finset.mem_sdiff.mpr ⟨hi, hi1⟩
          rw [hi3_eq, Finset.mem_singleton] at this; simp [this]
      · intro hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption
    have hsupp1_eq : supp h1 = {j1, j2, i4} := by
      ext i; constructor
      · intro hi
        by_cases hi0 : i ∈ supp h0
        · have : i ∈ I01 := Finset.mem_inter.mpr ⟨hi0, hi⟩
          rw [hI01_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
        · have : i ∈ supp h1 \ supp h0 := Finset.mem_sdiff.mpr ⟨hi, hi0⟩
          rw [hi4_eq, Finset.mem_singleton] at this; simp [this]
      · intro hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption
    -- On `{j1, j2}`, `h0 j1 * h1 j1 = -(h0 j2 * h1 j2)` (else `h0 + s • h1` has weight 2!)
    have hopp : h0 j1 * h1 j1 = -(h0 j2 * h1 j2) := by
      have hbad : ∀ s : ℤ, (s = -1 ∨ s = 1) → h0 j1 + s * h1 j1 = 0 → h0 j2 + s * h1 j2 = 0 → False := by
        intro s hs_pm hzero1 hzero2
        let z : Fin n → ℤ := fun i => h0 i + s * h1 i
        have hz_box : ∀ i : Fin n, z i = -1 ∨ z i = 0 ∨ z i = 1 := fun i => by
          by_cases h1i : i = j1
          · subst h1i; exact Or.inr (Or.inl hzero1)
          · by_cases h2i : i = j2
            · subst h2i; exact Or.inr (Or.inl hzero2)
            · by_cases h3i : i = i3
              · subst h3i
                have : h1 i = 0 := by by_contra h; exact hi3_n1 (hmem_supp.mpr h)
                rcases h0b i with hv | hv | hv <;> simp [z, this, hv]
              · by_cases h4i : i = i4
                · subst h4i
                  have : h0 i = 0 := by by_contra h; exact hi4_n0 (hmem_supp.mpr h)
                  rcases h1b i with hv | hv | hv <;> rcases hs_pm with rfl | rfl <;> simp [z, this, hv]
                · have h0z : h0 i = 0 := by by_contra h; have hm := hmem_supp.mpr h; rw [hsupp0_eq] at hm; simp [h1i, h2i, h3i] at hm
                  have h1z : h1 i = 0 := by by_contra h; have hm := hmem_supp.mpr h; rw [hsupp1_eq] at hm; simp [h1i, h2i, h4i] at hm
                  simp [z, h0z, h1z]
        have hz_orth : ∑ i : Fin n, z i * (v i : ℤ) = 0 := by
          calc ∑ i : Fin n, (h0 i + s * h1 i) * (v i : ℤ)
              = (∑ i : Fin n, h0 i * (v i : ℤ)) + s * (∑ i : Fin n, h1 i * (v i : ℤ)) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
            _ = 0 := by rw [(mem_ternaryRels.mp h0r).2, (mem_ternaryRels.mp h1r).2]; ring
        have hz_supp : supp z = {i3, i4} := by
          ext i; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          by_cases h1i : i = j1
          · subst h1i; simp [z, hzero1, hj1_ne_i3, hj1_ne_i4]
          · by_cases h2i : i = j2
            · subst h2i; simp [z, hzero2, hj2_ne_i3, hj2_ne_i4]
            · by_cases h3i : i = i3
              · subst h3i
                have : h1 i = 0 := by by_contra h; exact hi3_n1 (hmem_supp.mpr h)
                simp [z, this, hmem_supp.mp hi3_0]
              · by_cases h4i : i = i4
                · subst h4i
                  have : h0 i = 0 := by by_contra h; exact hi4_n0 (hmem_supp.mpr h)
                  have h1n := hmem_supp.mp hi4_1
                  rcases hs_pm with rfl | rfl <;> simp [z, this, h1n]
                · have h0z : h0 i = 0 := by by_contra h; have hm := hmem_supp.mpr h; rw [hsupp0_eq] at hm; simp [h1i, h2i, h3i] at hm
                  have h1z : h1 i = 0 := by by_contra h; have hm := hmem_supp.mpr h; rw [hsupp1_eq] at hm; simp [h1i, h2i, h4i] at hm
                  simp [z, h0z, h1z, h3i, h4i]
        have hz_wt : l1Weight z = 2 := by
          rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr hz_box), hz_supp, Finset.card_pair hi34]
        have hz_ne : z ≠ 0 := by intro h0; rw [h0, l1Weight_zero] at hz_wt; omega
        have := l1Weight_ge_three_of_ne_zero hv_inj hv_pos (mem_ternaryRels.mpr ⟨hz_box, hz_orth⟩) hz_ne
        omega
      rcases ternary_eq_pm_one_of_ne_zero (h0b j1) (hmem_supp.mp hj1_0) with h01v | h01v <;>
        rcases ternary_eq_pm_one_of_ne_zero (h1b j1) (hmem_supp.mp hj1_1) with h11v | h11v <;>
        rcases ternary_eq_pm_one_of_ne_zero (h0b j2) (hmem_supp.mp hj2_0) with h02v | h02v <;>
        rcases ternary_eq_pm_one_of_ne_zero (h1b j2) (hmem_supp.mp hj2_1) with h12v | h12v <;>
        first
        | (simp [h01v, h11v, h02v, h12v]; done)
        | exact absurd (hbad (-1) (Or.inl rfl) (by omega) (by omega)) id
        | exact absurd (hbad 1 (Or.inr rfl) (by omega) (by omega)) id
    -- `suppVec h0 + suppVec h1 = 1_{i3, i4}`, so `supp x \ {i3, i4} = supp h2 \ {i3, i4}`!
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h01_zmod : ∀ i : Fin n, suppVec h0 i + suppVec h1 i = if i = i3 ∨ i = i4 then 1 else 0 := by
      intro i; rw [hsupp_zmod h0b i, hsupp_zmod h1b i, hsupp0_eq, hsupp1_eq]
      by_cases h1i : i = j1
      · subst h1i; simp [hj1_ne_i3, hj1_ne_i4, h11]
      · by_cases h2i : i = j2
        · subst h2i; simp [hj2_ne_i3, hj2_ne_i4, h11]
        · by_cases h3i : i = i3
          · subst h3i; simp [hi34, hj1_ne_i3.symm, hj2_ne_i3.symm]
          · by_cases h4i : i = i4
            · subst h4i; simp [hi34.symm, hj1_ne_i4.symm, hj2_ne_i4.symm]
            · simp [h1i, h2i, h3i, h4i]
    let D34 : Finset (Fin n) := {i3, i4}
    have h_out34 : supp x \ D34 = supp h2 \ D34 := by
      ext i; simp only [D34, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      have h01z := h01_zmod i
      constructor
      · rintro ⟨hxi, hn3, hn4⟩
        refine ⟨?_, hn3, hn4⟩
        have hs := congrFun hx_supp i
        simp only [Pi.add_apply] at hs
        rw [h01z, hsupp_zmod hxb i, hsupp_zmod h2b i] at hs
        simp [hxi, hn3, hn4] at hs
        by_contra hn2; simp [hn2] at hs
      · rintro ⟨h2i, hn3, hn4⟩
        refine ⟨?_, hn3, hn4⟩
        have hs := congrFun hx_supp i
        simp only [Pi.add_apply] at hs
        rw [h01z, hsupp_zmod hxb i, hsupp_zmod h2b i] at hs
        simp [h2i, hn3, hn4] at hs
        by_contra hnx; simp [hnx] at hs
    have h_in34_iff : ∀ i ∈ D34, (i ∈ supp x ↔ i ∉ supp h2) := by
      intro i hi
      have h01z := h01_zmod i
      have hor : i = i3 ∨ i = i4 := by simpa [D34] using hi
      have hs := congrFun hx_supp i
      simp only [Pi.add_apply] at hs
      rw [h01z, hsupp_zmod hxb i, hsupp_zmod h2b i] at hs
      simp [hor] at hs
      by_cases h2i : i ∈ supp h2
      · simp [h2i, h11] at hs
        constructor
        · intro hxi; exfalso; simp [hxi] at hs
        · intro hn; exact absurd h2i hn
      · simp [h2i] at hs; constructor <;> intro h; exact h2i
        by_contra hnx; simp [hnx] at hs
    have h34_sum : (supp x ∩ D34).card + (supp h2 ∩ D34).card = 2 := by
      have hdisj : Disjoint (supp x ∩ D34) (supp h2 ∩ D34) := by
        rw [Finset.disjoint_left]; intro i ha hb
        exact (h_in34_iff i (Finset.mem_inter.mp ha).2).mp (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1
      have hunion : (supp x ∩ D34) ∪ (supp h2 ∩ D34) = D34 := by
        ext i; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨_, hi⟩ | ⟨_, hi⟩) <;> exact hi
        · intro hi; by_cases h2i : i ∈ supp h2
          · exact Or.inr ⟨h2i, hi⟩
          · exact Or.inl ⟨(h_in34_iff i hi).mpr h2i, hi⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_pair hi34]
    have hx_split34 : (supp x ∩ D34).card + (supp x \ D34).card = 5 := by
      rw [Finset.card_inter_add_card_sdiff, hcx]
    have h2_split34 : (supp h2 ∩ D34).card + (supp h2 \ D34).card = 5 := by
      rw [Finset.card_inter_add_card_sdiff, hc2]
    have h2_in34_card : (supp h2 ∩ D34).card = 1 := by rw [h_out34] at hx_split34; omega
    -- Deduce `γ ∈ {-1, 1}` from `supp h2 \ (supp h0 ∪ supp h1)` nonempty!
    let U := supp h0 ∪ supp h1
    have hU_le : U.card ≤ 4 := by
      have hsub : U ⊆ ({j1, j2, i3, i4} : Finset (Fin n)) := by
        intro i hi; rcases Finset.mem_union.mp hi with hi0 | hi1
        · rw [hsupp0_eq] at hi0; simp only [Finset.mem_insert, Finset.mem_singleton] at hi0 ⊢; tauto
        · rw [hsupp1_eq] at hi1; simp only [Finset.mem_insert, Finset.mem_singleton] at hi1 ⊢; tauto
      exact le_trans (Finset.card_le_card hsub) (by
        refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
        refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
        exact le_trans (Finset.card_insert_le _ _) (by simp))
    have h2outU_pos : 0 < (supp h2 \ U).card := by
      have hsub : supp h2 ∩ U ⊆ U := Finset.inter_subset_right
      have hle4 : (supp h2 ∩ U).card ≤ 4 := le_trans (Finset.card_le_card hsub) hU_le
      have hsp := Finset.card_inter_add_card_sdiff (supp h2) U
      omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp h2outU_pos
    have hk2 : h2 k ≠ 0 := hmem_supp.mp (Finset.mem_sdiff.mp hk).1
    have hk0 : h0 k = 0 := by by_contra h; exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_union_left _ (hmem_supp.mpr h))
    have hk1 : h1 k = 0 := by by_contra h; exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_union_right _ (hmem_supp.mpr h))
    have hk_notD : k ∉ D34 := by
      intro hm; simp only [D34, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_union_left _ hi3_0)
      · exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_union_right _ hi4_1)
    have hkx : x k ≠ 0 := hmem_supp.mp (Finset.mem_sdiff.mp (h_out34 ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hk).1, hk_notD⟩)).1
    have hγ_pm : γ = -1 ∨ γ = 1 := by
      have hl := hlin k; rw [hk0, hk1] at hl; simp at hl
      exact ternary_rat_mul_pm_one (ternary_eq_pm_one_of_ne_zero (h2b k) hk2)
        (ternary_eq_pm_one_of_ne_zero (hxb k) hkx) hl.symm
    obtain ⟨cZ, hcZ_pm, hcZ_eq⟩ : ∃ cZ : ℤ, (cZ = -1 ∨ cZ = 1) ∧ γ = (cZ : ℚ) := by
      rcases hγ_pm with h | h; exact ⟨-1, Or.inl rfl, by simpa using h⟩; exact ⟨1, Or.inr rfl, by simpa using h⟩
    have hdiff_pm_D34 : ∀ i ∈ D34, x i - cZ * h2 i = -1 ∨ x i - cZ * h2 i = 1 := by
      intro i hi
      by_cases h2i : i ∈ supp h2
      · have hnx : i ∉ supp x := fun hxm => (h_in34_iff i hi).mp hxm h2i
        have hxz : x i = 0 := by by_contra h; exact hnx (hmem_supp.mpr h)
        rcases ternary_eq_pm_one_of_ne_zero (h2b i) (hmem_supp.mp h2i) with hv | hv <;>
          rcases hcZ_pm with cv | cv <;> simp [hxz, hv, cv]
      · have hxi : i ∈ supp x := (h_in34_iff i hi).mpr h2i
        have h2z : h2 i = 0 := by by_contra h; exact h2i (hmem_supp.mpr h)
        rcases ternary_eq_pm_one_of_ne_zero (hxb i) (hmem_supp.mp hxi) with hv | hv <;> simp [h2z, hv]
    have hα_pm : α = -1 ∨ α = 1 := by
      have h1z : h1 i3 = 0 := by by_contra h; exact hi3_n1 (hmem_supp.mpr h)
      have hl := hlin i3; rw [h1z, hcZ_eq] at hl; simp at hl
      have heq : α * (h0 i3 : ℚ) = ((x i3 - cZ * h2 i3 : ℤ) : ℚ) := by push_cast; linarith
      exact ternary_rat_mul_pm_one (ternary_eq_pm_one_of_ne_zero (h0b i3) (hmem_supp.mp hi3_0))
        (hdiff_pm_D34 i3 (Finset.mem_insert_self i3 {i4})) heq
    have hβ_pm : β = -1 ∨ β = 1 := by
      have h0z : h0 i4 = 0 := by by_contra h; exact hi4_n0 (hmem_supp.mpr h)
      have hl := hlin i4; rw [h0z, hcZ_eq] at hl; simp at hl
      have heq : β * (h1 i4 : ℚ) = ((x i4 - cZ * h2 i4 : ℤ) : ℚ) := by push_cast; linarith
      exact ternary_rat_mul_pm_one (ternary_eq_pm_one_of_ne_zero (h1b i4) (hmem_supp.mp hi4_1))
        (hdiff_pm_D34 i4 (Finset.mem_insert_of_mem (Finset.mem_singleton_self i4))) heq
    obtain ⟨aZ, haZ_pm, haZ_eq⟩ : ∃ aZ : ℤ, (aZ = -1 ∨ aZ = 1) ∧ α = (aZ : ℚ) := by
      rcases hα_pm with h | h; exact ⟨-1, Or.inl rfl, by simpa using h⟩; exact ⟨1, Or.inr rfl, by simpa using h⟩
    obtain ⟨bZ, hbZ_pm, hbZ_eq⟩ : ∃ bZ : ℤ, (bZ = -1 ∨ bZ = 1) ∧ β = (bZ : ℚ) := by
      rcases hβ_pm with h | h; exact ⟨-1, Or.inl rfl, by simpa using h⟩; exact ⟨1, Or.inr rfl, by simpa using h⟩
    have hlinZ : ∀ i : Fin n, x i = aZ * h0 i + bZ * h1 i + cZ * h2 i := fun i => by
      have hl := hlin i; rw [haZ_eq, hbZ_eq, hcZ_eq] at hl; exact_mod_cast hl
    -- Pick `jStar, jZero` among `{j1, j2}` so `aZ * h0 jStar = bZ * h1 jStar` and `aZ * h0 jZero = -(bZ * h1 jZero)`!
    have hpm_mul : ∀ p q : ℤ, (p = -1 ∨ p = 1) → (q = -1 ∨ q = 1) →
        (p = q ↔ p * q = 1) ∧ (p = -q ↔ p * q = -1) ∧ (p * q = -1 ∨ p * q = 1) := by
      intro p q hp hq; rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide
    have hpm_a0 : ∀ j ∈ supp h0, aZ * h0 j = -1 ∨ aZ * h0 j = 1 := fun j hj =>
      (hpm_mul aZ (h0 j) haZ_pm (ternary_eq_pm_one_of_ne_zero (h0b j) (hmem_supp.mp hj))).2.2
    have hpm_b1 : ∀ j ∈ supp h1, bZ * h1 j = -1 ∨ bZ * h1 j = 1 := fun j hj =>
      (hpm_mul bZ (h1 j) hbZ_pm (ternary_eq_pm_one_of_ne_zero (h1b j) (hmem_supp.mp hj))).2.2
    have hprod_opp : (aZ * h0 j1) * (bZ * h1 j1) = -((aZ * h0 j2) * (bZ * h1 j2)) := by
      calc (aZ * h0 j1) * (bZ * h1 j1) = (aZ * bZ) * (h0 j1 * h1 j1) := by ring
        _ = (aZ * bZ) * (-(h0 j2 * h1 j2)) := by rw [hopp]
        _ = -((aZ * h0 j2) * (bZ * h1 j2)) := by ring
    obtain ⟨jStar, jZero, hj_ne, hj_pair, hjStar_eq, hjZero_eq⟩ :
        ∃ jStar jZero : Fin n, jStar ≠ jZero ∧ ({jStar, jZero} : Finset (Fin n)) = {j1, j2} ∧
          aZ * h0 jStar = bZ * h1 jStar ∧ aZ * h0 jZero = -(bZ * h1 jZero) := by
      have hp1 := hpm_mul (aZ * h0 j1) (bZ * h1 j1) (hpm_a0 j1 hj1_0) (hpm_b1 j1 hj1_1)
      have hp2 := hpm_mul (aZ * h0 j2) (bZ * h1 j2) (hpm_a0 j2 hj2_0) (hpm_b1 j2 hj2_1)
      rcases hp1.2.2 with hneg1 | hpos1
      · refine ⟨j2, j1, hj12.symm, Finset.pair_comm j2 j1, hp2.1.mpr (by omega), hp1.2.1.mpr hneg1⟩
      · refine ⟨j1, j2, hj12, rfl, hp1.1.mpr hpos1, hp2.2.1.mpr (by omega)⟩
    -- Transfer `jStar, jZero` memberships from `{j1, j2}`!
    have hjS_in : jStar ∈ ({j1, j2} : Finset (Fin n)) := hj_pair ▸ Finset.mem_insert_self jStar {jZero}
    have hjZ_in : jZero ∈ ({j1, j2} : Finset (Fin n)) := hj_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self jZero)
    have hjS_0 : jStar ∈ supp h0 := by
      rcases Finset.mem_insert.mp hjS_in with rfl | h; exact hj1_0; rw [Finset.mem_singleton.mp h]; exact hj2_0
    have hjZ_0 : jZero ∈ supp h0 := by
      rcases Finset.mem_insert.mp hjZ_in with rfl | h; exact hj1_0; rw [Finset.mem_singleton.mp h]; exact hj2_0
    have hjS_1 : jStar ∈ supp h1 := by
      rcases Finset.mem_insert.mp hjS_in with rfl | h; exact hj1_1; rw [Finset.mem_singleton.mp h]; exact hj2_1
    have hjZ_1 : jZero ∈ supp h1 := by
      rcases Finset.mem_insert.mp hjZ_in with rfl | h; exact hj1_1; rw [Finset.mem_singleton.mp h]; exact hj2_1
    have hsupp0_SZ : supp h0 = {jStar, jZero, i3} := by
      rw [hsupp0_eq]; ext i; simp only [Finset.mem_insert, Finset.mem_singleton]
      have h : i ∈ ({j1, j2} : Finset (Fin n)) ↔ i ∈ ({jStar, jZero} : Finset (Fin n)) := by rw [hj_pair]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      constructor
      · rintro (rfl | rfl | rfl)
        · rcases h.mp (Or.inl rfl) with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        · rcases h.mp (Or.inr rfl) with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · rcases h.mpr (Or.inl rfl) with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        · rcases h.mpr (Or.inr rfl) with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    have hsupp1_SZ : supp h1 = {jStar, jZero, i4} := by
      rw [hsupp1_eq]; ext i; simp only [Finset.mem_insert, Finset.mem_singleton]
      have h : i ∈ ({j1, j2} : Finset (Fin n)) ↔ i ∈ ({jStar, jZero} : Finset (Fin n)) := by rw [hj_pair]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      constructor
      · rintro (rfl | rfl | rfl)
        · rcases h.mp (Or.inl rfl) with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        · rcases h.mp (Or.inr rfl) with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · rcases h.mpr (Or.inl rfl) with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        · rcases h.mpr (Or.inr rfl) with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    have hjS_ne3 : jStar ≠ i3 := fun h => hi3_n1 (h ▸ hjS_1)
    have hjZ_ne3 : jZero ≠ i3 := fun h => hi3_n1 (h ▸ hjZ_1)
    have hjS_ne4 : jStar ≠ i4 := fun h => hi4_n0 (h ▸ hjS_0)
    have hjZ_ne4 : jZero ≠ i4 := fun h => hi4_n0 (h ▸ hjZ_0)
    -- At `jStar`: `x jStar = 2*(aZ*h0 jStar) + cZ*h2 jStar` forces `cZ * h2 jStar = -(aZ * h0 jStar)`!
    have h2_jStar : cZ * h2 jStar = -(aZ * h0 jStar) := by
      have hl := hlinZ jStar; rw [← hjStar_eq] at hl
      have hx_le : -1 ≤ x jStar ∧ x jStar ≤ 1 := by rcases hxb jStar with h | h | h <;> omega
      have h2_le : -1 ≤ cZ * h2 jStar ∧ cZ * h2 jStar ≤ 1 := by
        rcases hcZ_pm with rfl | rfl <;> rcases h2b jStar with h | h | h <;> omega
      rcases hpm_a0 jStar hjS_0 with h0v | h0v <;> omega
    have hjS_in2 : jStar ∈ supp h2 := by
      rw [hmem_supp]; intro h2z; rw [h2z, mul_zero] at h2_jStar
      have h0n := hmem_supp.mp hjS_0
      rcases haZ_pm with rfl | rfl <;> omega
    -- Dispatch on whether `i3 ∈ supp h2` or `i4 ∈ supp h2` (since `|(supp h2 ∩ {i3, i4})| = 1`)!
    by_cases hi3_in2 : i3 ∈ supp h2
    · have hi4_not2 : i4 ∉ supp h2 := by
        intro hi4_in2
        have hsub : D34 ⊆ supp h2 ∩ D34 := by
          intro y hy; simp only [D34, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hi3_in2, Finset.mem_insert_self _ _⟩
          · exact Finset.mem_inter.mpr ⟨hi4_in2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hi34] at this; omega
      have h2_i3 : cZ * h2 i3 = -(aZ * h0 i3) := by
        have hnx : i3 ∉ supp x := fun hxm => (h_in34_iff i3 (Finset.mem_insert_self _ _)).mp hxm hi3_in2
        have hxz : x i3 = 0 := by by_contra h; exact hnx (hmem_supp.mpr h)
        have h1z : h1 i3 = 0 := by by_contra h; exact hi3_n1 (hmem_supp.mpr h)
        have hl := hlinZ i3; rw [hxz, h1z] at hl; omega
      exact exists_e4_of_3355_sym hv_pos hv_inj h2r h2V hc2 hcZ_pm hj_ne hjS_in2
        h0 h1 h0r h1r h0V h1V aZ bZ haZ_pm hbZ_pm i3 i4 hi3_in2 hi4_not2
        hsupp0_SZ hsupp1_SZ hjS_ne3 hjZ_ne3 hjS_ne4 hjZ_ne4 h2_jStar hjStar_eq hjZero_eq h2_i3
    · have hi4_in2 : i4 ∈ supp h2 := by
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (supp h2 ∩ D34).card)
        have hyD := (Finset.mem_inter.mp hy).2
        simp only [D34, Finset.mem_insert, Finset.mem_singleton] at hyD
        rcases hyD with rfl | rfl
        · exact absurd (Finset.mem_inter.mp hy).1 hi3_in2
        · exact (Finset.mem_inter.mp hy).1
      have h2_i4 : cZ * h2 i4 = -(bZ * h1 i4) := by
        have hnx : i4 ∉ supp x := fun hxm => (h_in34_iff i4 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).mp hxm hi4_in2
        have hxz : x i4 = 0 := by by_contra h; exact hnx (hmem_supp.mpr h)
        have h0z : h0 i4 = 0 := by by_contra h; exact hi4_n0 (hmem_supp.mpr h)
        have hl := hlinZ i4; rw [hxz, h0z] at hl; omega
      exact exists_e4_of_3355_sym hv_pos hv_inj h2r h2V hc2 hcZ_pm hj_ne hjS_in2
        h1 h0 h1r h0r h1V h0V bZ aZ hbZ_pm haZ_pm i4 i3 hi4_in2 hi3_in2
        hsupp1_SZ hsupp0_SZ hjS_ne4 hjZ_ne4 hjS_ne3 hjZ_ne3 (by omega) hjStar_eq.symm (by omega) h2_i4

open scoped Classical in
/-- **Rank-3 `[3, 3, 5]` Subspace Bound (`riesz_335_V3_bound`):**
For any greedy `[3, 3, 5]` triple `(h0, h1, h2)` (`h0, h1` weight 3, `h2` weight 5, and no odd
vector in `V_3 \ span(h0, h1)` of weight `< 5`), let `O3 = O ∩ V3` and `E3_4 = E_4 ∩ V3`:
- If `E3_4 = ∅`: `∑_{x ∈ O3} wfn (l1Weight x) ≤ (37/64) δ + 125/64`.
- If `E3_4 ≠ ∅`: `∑_{x ∈ O3} wfn (l1Weight x) ≤ (40/64) δ + 144/64` and `2 ≤ E3_4.card`. -/
theorem riesz_335_V3_bound {n : ℕ} (hn3 : 3 ≤ n) {v : Fin n → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h3 : Fin 3 → Fin n → ℤ}
    (hh3_rels : ∀ a : Fin 3, h3 a ∈ ternaryRels v)
    (hh3_wt : l1Weight (h3 0) = 3 ∧ l1Weight (h3 1) = 3 ∧ l1Weight (h3 2) = 5)
    (hh3_li : LinearIndependent ℚ (fun a : Fin 3 => vecQ (h3 a)))
    (hh3_greedy2 : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin 2 => vecQ (h3 ⟨a.1, by omega⟩)) →
      5 ≤ l1Weight x)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let V3 := Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h3 a))
    let T3 := (ternaryRels v).filter fun x => vecQ x ∈ V3
    let O3 := T3.filter fun x => Odd (l1Weight x)
    let E3_4 := T3.filter fun x => x ≠ 0 ∧ l1Weight x = 4
    let wfn : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
    (E3_4 = ∅ → ∑ x ∈ O3, wfn (l1Weight x) ≤ (37 / 64 : ℝ) * δ + 125 / 64) ∧
    (E3_4 ≠ ∅ → (∑ x ∈ O3, wfn (l1Weight x) ≤ (40 / 64 : ℝ) * δ + 144 / 64) ∧ 2 ≤ E3_4.card) := by
  intro V3 T3 O3 E3_4 wfn
  have hT3_mem : ∀ x, x ∈ T3 ↔ x ∈ ternaryRels v ∧ vecQ x ∈ V3 := fun x => by
    dsimp only [T3]; exact Finset.mem_filter
  have hwfn_nn : ∀ k, 0 ≤ wfn k := fun k => by dsimp only [wfn]; positivity
  let L3 := oddCosets h3
  let u0 := suppVec (h3 0); let u1 := suppVec (h3 1); let u2 := suppVec (h3 2)
  let u3 := u0 + u1 + u2
  let wt : (Fin n → ZMod 2) → ℕ := fun u => (Finset.univ.filter fun i : Fin n => u i ≠ 0).card
  have hwt_eq_l1 : ∀ x ∈ ternaryRels v, wt (suppVec x) = l1Weight x := fun x hx => by
    have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp hx).1
    rw [← supp_card_eq_l1Weight hbox]
    dsimp only [wt]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact suppVec_ne_zero_iff_mem_supp hbox i
  have hwt_u0 : wt u0 = 3 := by rw [hwt_eq_l1 _ (hh3_rels 0)]; exact hh3_wt.1
  have hwt_u1 : wt u1 = 3 := by rw [hwt_eq_l1 _ (hh3_rels 1)]; exact hh3_wt.2.1
  have hwt_u2 : wt u2 = 5 := by rw [hwt_eq_l1 _ (hh3_rels 2)]; exact hh3_wt.2.2
  have hu01 : u0 ≠ u1 := by
    intro heq
    have hprops := halfSum_halfDiff_props (hh3_rels 0) (hh3_rels 1) heq.symm
    have h0or : halfSum (h3 0) (h3 1) = 0 ∨ halfDiff (h3 0) (h3 1) = 0 := by
      by_contra hb; push Not at hb
      have w1 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hprops.1 hb.1
      have w2 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hprops.2.1 hb.2
      have ws := hprops.2.2.1; omega
    have hcard := Fintype.linearIndependent_iff.mp hh3_li
    rcases h0or with hs0 | hd0
    · have hneg := hprops.2.2.2.1.mp hs0
      have h := hcard (fun a => if a = 0 then (1 : ℚ) else if a = 1 then 1 else 0) (by
        simp only [Fin.sum_univ_three, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, one_smul, zero_smul, add_zero]
        funext i; simp [vecQ, hneg]) 0
      norm_num at h
    · have hpos := hprops.2.2.2.2.1.mp hd0
      have h := hcard (fun a => if a = 0 then (1 : ℚ) else if a = 1 then -1 else 0) (by
        simp only [Fin.sum_univ_three, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, one_smul, neg_smul, zero_smul, add_zero]
        funext i; simp [vecQ, hpos]) 0
      norm_num at h
  have hu02 : u0 ≠ u2 := fun h => by rw [h] at hwt_u0; omega
  have hu12 : u1 ≠ u2 := fun h => by rw [h] at hwt_u1; omega
  have hzmod_add_self : ∀ (a : Fin n → ZMod 2), a + a = 0 := fun a => by
    funext i; simp only [Pi.add_apply, Pi.zero_apply]; exact CharTwo.add_self_eq_zero (a i)
  have hu3_ne0 : u3 ≠ u0 := fun h => by
    have : u1 + u2 = 0 := by
      have h1 := congrArg (fun z => u0 + z) h
      dsimp only [u3] at h1
      rw [← add_assoc, ← add_assoc, hzmod_add_self, zero_add] at h1
      exact h1
    apply hu12
    have h2 := congrArg (fun z => z + u2) this
    rw [add_assoc, hzmod_add_self, add_zero, zero_add] at h2
    exact h2
  have hu3_ne1 : u3 ≠ u1 := fun h => by
    have : u0 + u2 = 0 := by
      have h1 := congrArg (fun z => u1 + z) h
      dsimp only [u3] at h1
      rw [show u1 + (u0 + u1 + u2) = (u1 + u1) + (u0 + u2) by abel, hzmod_add_self, zero_add] at h1
      exact h1
    apply hu02
    have h2 := congrArg (fun z => z + u2) this
    rw [add_assoc, hzmod_add_self, add_zero, zero_add] at h2
    exact h2
  have hu3_ne2 : u3 ≠ u2 := fun h => by
    have : u0 + u1 = 0 := by
      have h1 := congrArg (fun z => z + u2) h
      dsimp only [u3] at h1
      rw [add_assoc, hzmod_add_self, add_zero] at h1
      exact h1
    apply hu01
    have h2 := congrArg (fun z => z + u1) this
    rw [add_assoc, hzmod_add_self, add_zero, zero_add] at h2
    exact h2
  have hmem_L3 : ∀ a : Fin 3, suppVec (h3 a) ∈ L3 := fun a => by
    have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels a)).1
    have hodd : Odd (l1Weight (h3 a)) := by
      fin_cases a
      · dsimp; rw [hh3_wt.1]; decide
      · dsimp; rw [hh3_wt.2.1]; decide
      · dsimp; rw [hh3_wt.2.2]; decide
    exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨h3 a, Submodule.subset_span ⟨a, rfl⟩, rfl⟩,
      (mod2Parity_eq_one_iff_odd hbox).mpr hodd⟩
  have hu3_mem : u3 ∈ L3 := by
    have hsumV : vecQ (h3 0 + h3 1 + h3 2) ∈ V3 := by
      have hq : vecQ (h3 0 + h3 1 + h3 2) = vecQ (h3 0) + vecQ (h3 1) + vecQ (h3 2) := by
        funext i; simp [vecQ]
      rw [hq]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.subset_span ⟨1, rfl⟩)) (Submodule.subset_span ⟨2, rfl⟩)
    have hsp : suppVec (h3 0 + h3 1 + h3 2) = u3 := by rw [suppVec_add, suppVec_add]
    have hpar : mod2Parity u3 = 1 := by
      unfold mod2Parity u3
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      have p0 := (mem_oddCosets.mp (hmem_L3 0)).2
      have p1 := (mem_oddCosets.mp (hmem_L3 1)).2
      have p2 := (mem_oddCosets.mp (hmem_L3 2)).2
      unfold mod2Parity at p0 p1 p2
      rw [p0, p1, p2]; decide
    exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨h3 0 + h3 1 + h3 2, hsumV, hsp⟩, hpar⟩
  have hL3_card : L3.card = 4 := by
    have h0_mem : vecQ (h3 0) ∈ V3 := Submodule.subset_span ⟨0, rfl⟩
    have h0_par := (mem_oddCosets.mp (hmem_L3 0)).2
    simpa [L3] using card_oddCosets_eq (by omega : 1 ≤ 3) hn3 hh3_li h0_mem h0_par
  have hL3_eq : L3 = {u0, u1, u2, u3} := by
    have hsub : ({u0, u1, u2, u3} : Finset (Fin n → ZMod 2)) ⊆ L3 := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hmem_L3 0
      · exact hmem_L3 1
      · exact hmem_L3 2
      · exact hu3_mem
    have hc4 : ({u0, u1, u2, u3} : Finset (Fin n → ZMod 2)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hu01, hu02, hu3_ne0.symm]),
        Finset.card_insert_of_notMem (by simp [hu12, hu3_ne1.symm]),
        Finset.card_pair hu3_ne2.symm]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  -- Partition `O3` across the 4 cosets `u0, u1, u2, u3`!
  let H : (Fin n → ZMod 2) → Finset (Fin n → ℤ) := fun u => O3.filter fun x => suppVec x = u
  have hO3_part : ∑ x ∈ O3, wfn (l1Weight x) =
      (∑ x ∈ H u0, wfn (l1Weight x)) + (∑ x ∈ H u1, wfn (l1Weight x)) +
      (∑ x ∈ H u2, wfn (l1Weight x)) + (∑ x ∈ H u3, wfn (l1Weight x)) := by
    have hbi : O3 = L3.biUnion H := by
      ext x; simp only [H, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hx
        have hxT := (Finset.mem_filter.mp hx).1
        have hxR := ((hT3_mem x).mp hxT).1
        have hxV := ((hT3_mem x).mp hxT).2
        have hxO := (Finset.mem_filter.mp hx).2
        have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp hxR).1
        exact ⟨suppVec x, mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hxV, rfl⟩,
          (mod2Parity_eq_one_iff_odd hbox).mpr hxO⟩, hx, rfl⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    have hdisj : Set.PairwiseDisjoint (L3 : Set (Fin n → ZMod 2)) H := by
      intro a _ b _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x ha hb
      exact hne ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
    rw [hbi, Finset.sum_biUnion hdisj, hL3_eq,
      Finset.sum_insert (by simp [hu01, hu02, hu3_ne0.symm]),
      Finset.sum_insert (by simp [hu12, hu3_ne1.symm]),
      Finset.sum_pair hu3_ne2.symm]
    ring
  -- Bound `H u0`, `H u1`, `H u2` via `card_H_S_le_two_of_le_five`!
  have hH_le_fixed : ∀ (u : Fin n → ZMod 2) (s : ℕ), wt u = s → s ≤ 5 →
      ∑ x ∈ H u, wfn (l1Weight x) ≤ 2 * wfn s := by
    intro u s hws hs5
    have hwt_each : ∀ x ∈ H u, l1Weight x = s := fun x hx => by
      have hxR := ((hT3_mem x).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
      rw [← hwt_eq_l1 x hxR, (Finset.mem_filter.mp hx).2, hws]
    have hcard : (H u).card ≤ 2 :=
      card_H_S_le_two_of_le_five hv_pos hv_inj u (H u)
        (fun x hx => ((hT3_mem x).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)
        (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun x hx => by rw [hwt_each x hx]; exact hs5)
    calc ∑ x ∈ H u, wfn (l1Weight x)
        = ∑ _x ∈ H u, wfn s := Finset.sum_congr rfl fun x hx => by rw [hwt_each x hx]
      _ = ((H u).card : ℝ) * wfn s := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) * wfn s := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hwfn_nn s)
  have h0_le : ∑ x ∈ H u0, wfn (l1Weight x) ≤ 2 * wfn 3 := hH_le_fixed u0 3 hwt_u0 (by omega)
  have h1_le : ∑ x ∈ H u1, wfn (l1Weight x) ≤ 2 * wfn 3 := hH_le_fixed u1 3 hwt_u1 (by omega)
  have h2_le : ∑ x ∈ H u2, wfn (l1Weight x) ≤ 2 * wfn 5 := hH_le_fixed u2 5 hwt_u2 (by omega)
  -- Helper: any `x ∈ H u3` has `5 ≤ l1Weight x` (by `hh3_greedy2`, since `u3 ∉ oddCosets (h0, h1)`)!
  have hHu3_ge5 : ∀ x ∈ H u3, 5 ≤ l1Weight x := by
    intro x hx
    have hxO3 := (Finset.mem_filter.mp hx).1
    have hxR := ((hT3_mem x).mp (Finset.mem_filter.mp hxO3).1).1
    have hxO := (Finset.mem_filter.mp hxO3).2
    refine hh3_greedy2 x (Finset.mem_filter.mpr ⟨hxR, hxO⟩) ?_
    intro hV2
    -- `oddCosets (h3 0, h3 1)` has card 2 = `{u0, u1}`, so `u3 ∈ {u0, u1}`, contradiction!
    let h2' : Fin 2 → Fin n → ℤ := fun a => h3 ⟨a.1, by omega⟩
    have h2'_li : LinearIndependent ℚ (fun a : Fin 2 => vecQ (h2' a)) :=
      hh3_li.comp (fun a : Fin 2 => (⟨a.1, by omega⟩ : Fin 3))
        (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    have hL2_card : (oddCosets h2').card = 2 :=
      card_oddCosets_eq (by omega : 1 ≤ 2) (by omega) h2'_li
        (Submodule.subset_span ⟨0, rfl⟩) (mem_oddCosets.mp (hmem_L3 0)).2
    have hsub2 : ({u0, u1} : Finset (Fin n → ZMod 2)) ⊆ oddCosets h2' := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨h2' 0, Submodule.subset_span ⟨0, rfl⟩, rfl⟩,
          (mem_oddCosets.mp (hmem_L3 0)).2⟩
      · exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨h2' 1, Submodule.subset_span ⟨1, rfl⟩, rfl⟩,
          (mem_oddCosets.mp (hmem_L3 1)).2⟩
    have hL2_eq : oddCosets h2' = {u0, u1} :=
      (Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hu01, hL2_card])).symm
    have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp hxR).1
    have hu3_in2 : u3 ∈ oddCosets h2' := by
      rw [← (Finset.mem_filter.mp hx).2]
      exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hV2, rfl⟩, (mod2Parity_eq_one_iff_odd hbox).mpr hxO⟩
    rw [hL2_eq] at hu3_in2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu3_in2
    rcases hu3_in2 with h | h
    · exact hu3_ne0 h
    · exact hu3_ne1 h
  -- General pivot bound on `H u3`: `(H u3).card ≤ 8`!
  have hHu3_card_le8 : (H u3).card ≤ 8 := by
    have h := card_H_S_le_two_pow (fun a : Fin 3 => vecQ (h3 a)) u3 (H u3)
      (fun x hx => mem_ternaryBox.mpr (mem_ternaryRels.mp ((hT3_mem x).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).1)
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hx => ((hT3_mem x).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2)
    simpa using h
  -- Prove the two claims!
  have hbase_arith : 2 * wfn 3 + 2 * wfn 3 + 2 * wfn 5 = (36 / 64 : ℝ) * δ + 116 / 64 := by
    dsimp only [wfn]; norm_num; ring
  constructor
  · -- Case 1: `E3_4 = ∅` ⇒ `∑_{x ∈ H u3} wfn ≤ (1/64) δ + 9/64`!
    intro hE_emp
    have hHu3_le : ∑ x ∈ H u3, wfn (l1Weight x) ≤ (1 / 64 : ℝ) * δ + 9 / 64 := by
      by_cases hne : (H u3).Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0O3 := (Finset.mem_filter.mp hx0).1
        have hx0R := ((hT3_mem x0).mp (Finset.mem_filter.mp hx0O3).1).1
        have hx0V := ((hT3_mem x0).mp (Finset.mem_filter.mp hx0O3).1).2
        have hx0Odd := (Finset.mem_filter.mp hx0O3).2
        have hx0u := (Finset.mem_filter.mp hx0).2
        have hwt_u3 : wt u3 = l1Weight x0 := by rw [← hx0u, hwt_eq_l1 x0 hx0R]
        have hw5 : 5 ≤ wt u3 := hwt_u3 ▸ hHu3_ge5 x0 hx0
        have hw_odd : Odd (wt u3) := hwt_u3 ▸ hx0Odd
        have hwt_each : ∀ x ∈ H u3, l1Weight x = wt u3 := fun x hx => by
          have hxR := ((hT3_mem x).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
          rw [← hwt_eq_l1 x hxR, (Finset.mem_filter.mp hx).2]
        have hne5 : wt u3 ≠ 5 := by
          intro h5
          obtain ⟨e, heR, heV, hene, hew4⟩ := exists_e4_of_3355 hv_pos hv_inj hh3_rels hh3_wt hh3_li
            hx0R hx0V (by omega) hx0u
          have : e ∈ E3_4 := Finset.mem_filter.mpr ⟨(hT3_mem e).mpr ⟨heR, heV⟩, hene, hew4⟩
          rw [hE_emp] at this; exact Finset.notMem_empty e this
        by_cases h7 : wt u3 = 7
        · -- `wt u3 = 7` and `E3_4 = ∅` ⇒ `(H u3).card ≤ 2` via `halfSum_halfDiff_props`!
          have hcard2 : (H u3).card ≤ 2 := by
            have hsub : H u3 ⊆ ({x0, -x0} : Finset (Fin n → ℤ)) := by
              intro y hy
              by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              have hyR := ((hT3_mem y).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).1
              have hyV := ((hT3_mem y).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).2
              have hprops := halfSum_halfDiff_props hx0R hyR (by rw [(Finset.mem_filter.mp hy).2, hx0u])
              have hs_ne : halfSum x0 y ≠ 0 := mt hprops.2.2.2.1.mp hnot.2
              have hd_ne : halfDiff x0 y ≠ 0 := mt hprops.2.2.2.2.1.mp hnot.1
              have hws3 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hprops.1 hs_ne
              have hwd3 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hprops.2.1 hd_ne
              have hsum7 : l1Weight (halfSum x0 y) + l1Weight (halfDiff x0 y) = 7 := by
                rw [hprops.2.2.1, ← hwt_u3, h7]
              have hsV : vecQ (halfSum x0 y) ∈ V3 := by
                have h2q : vecQ (halfSum x0 y) = (1 / 2 : ℚ) • (vecQ x0 + vecQ y) := by
                  funext i; have heq := congrFun hprops.2.2.2.2.2.2.2.1 i
                  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, vecQ] at heq ⊢
                  have hq : (y i : ℚ) = 2 * (halfSum x0 y i : ℚ) - (x0 i : ℚ) := by exact_mod_cast heq
                  linarith
                rw [h2q]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ hx0V hyV)
              have hdV : vecQ (halfDiff x0 y) ∈ V3 := by
                have h2q : vecQ (halfDiff x0 y) = (1 / 2 : ℚ) • (vecQ x0 - vecQ y) := by
                  funext i; have heq := congrFun hprops.2.2.2.2.2.2.2.2 i
                  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecQ] at heq ⊢
                  have hq : (y i : ℚ) = (x0 i : ℚ) - 2 * (halfDiff x0 y i : ℚ) := by exact_mod_cast heq
                  linarith
                rw [h2q]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hx0V hyV)
              have h4 : l1Weight (halfSum x0 y) = 4 ∨ l1Weight (halfDiff x0 y) = 4 := by omega
              rcases h4 with hs4 | hd4
              · have : halfSum x0 y ∈ E3_4 := Finset.mem_filter.mpr ⟨(hT3_mem _).mpr ⟨hprops.1, hsV⟩, hs_ne, hs4⟩
                rw [hE_emp] at this; exact Finset.notMem_empty _ this
              · have : halfDiff x0 y ∈ E3_4 := Finset.mem_filter.mpr ⟨(hT3_mem _).mpr ⟨hprops.2.1, hdV⟩, hd_ne, hd4⟩
                rw [hE_emp] at this; exact Finset.notMem_empty _ this
            exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
          have hsum_eq : ∑ x ∈ H u3, wfn (l1Weight x) = ((H u3).card : ℝ) * wfn 7 := by
            rw [Finset.sum_congr rfl fun x hx => by rw [hwt_each x hx, h7], Finset.sum_const, nsmul_eq_mul]
          rw [hsum_eq]
          have h1 : ((H u3).card : ℝ) * wfn 7 ≤ 2 * wfn 7 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) (hwfn_nn 7)
          have h2 : 2 * wfn 7 ≤ (1 / 64 : ℝ) * δ + 9 / 64 := by dsimp only [wfn]; norm_num; linarith
          linarith only [h1, h2]
        · -- `wt u3 ≥ 9` ⇒ `(H u3).card * wfn (wt u3) ≤ 8 * wfn 9 = (1/64) δ + 9/64`!
          have hge9 : 9 ≤ wt u3 := by rcases hw_odd with ⟨m, hm⟩; omega
          have hsum_eq : ∑ x ∈ H u3, wfn (l1Weight x) = ((H u3).card : ℝ) * wfn (wt u3) := by
            rw [Finset.sum_congr rfl fun x hx => by rw [hwt_each x hx], Finset.sum_const, nsmul_eq_mul]
          rw [hsum_eq]
          have h1 : ((H u3).card : ℝ) * wfn (wt u3) ≤ 8 * wfn (wt u3) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hHu3_card_le8) (hwfn_nn _)
          have h2 : wfn (wt u3) ≤ wfn 9 := riesz_weight_anti hδ (by omega) hge9
          have h3 : 8 * wfn 9 = (1 / 64 : ℝ) * δ + 9 / 64 := by dsimp only [wfn]; norm_num; ring
          linarith only [h1, h2, h3]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.sum_empty]; positivity
    rw [hO3_part]; linarith only [h0_le, h1_le, h2_le, hbase_arith, hHu3_le]
  · -- Case 2: `E3_4 ≠ ∅` ⇒ `2 ≤ E3_4.card` and `∑_{x ∈ H u3} wfn ≤ (4/64) δ + 28/64`!
    intro hE_ne
    have hE_card2 : 2 ≤ E3_4.card := by
      obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hE_ne
      have heT3 := (Finset.mem_filter.mp he).1
      have heR := ((hT3_mem e).mp heT3).1
      have heV := ((hT3_mem e).mp heT3).2
      have he_ne := (Finset.mem_filter.mp he).2.1
      have he_w4 := (Finset.mem_filter.mp he).2.2
      have hneg_R : -e ∈ ternaryRels v := by
        rw [mem_ternaryRels] at heR ⊢
        refine ⟨fun i => ?_, ?_⟩
        · rcases heR.1 i with h | h | h <;> simp [h]
        · calc ∑ i : Fin n, (-e) i * (v i : ℤ)
              = -(∑ i : Fin n, e i * (v i : ℤ)) := by rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by simp
            _ = 0 := by rw [heR.2]; simp
      have hneg_V : vecQ (-e) ∈ V3 := by
        have : vecQ (-e) = -vecQ e := by funext i; simp [vecQ]
        rw [this]; exact Submodule.neg_mem _ heV
      have hneg_w4 : l1Weight (-e) = 4 := by
        rw [← he_w4]; unfold l1Weight; refine Finset.sum_congr rfl fun i _ => by simp
      have hneg_ne : -e ≠ 0 := neg_ne_zero.mpr he_ne
      have hneg_mem : -e ∈ E3_4 := Finset.mem_filter.mpr ⟨(hT3_mem _).mpr ⟨hneg_R, hneg_V⟩, hneg_ne, hneg_w4⟩
      have he_ne_neg : e ≠ -e := by
        intro h; apply he_ne; funext i; have := congrFun h i; simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢; omega
      have hsub : ({e, -e} : Finset (Fin n → ℤ)) ⊆ E3_4 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact he; exact hneg_mem
      simpa [Finset.card_pair he_ne_neg] using Finset.card_le_card hsub
    have hHu3_le : ∑ x ∈ H u3, wfn (l1Weight x) ≤ (4 / 64 : ℝ) * δ + 28 / 64 := by
      by_cases hne : (H u3).Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0O3 := (Finset.mem_filter.mp hx0).1
        have hx0R := ((hT3_mem x0).mp (Finset.mem_filter.mp hx0O3).1).1
        have hx0Odd := (Finset.mem_filter.mp hx0O3).2
        have hwt_u3 : wt u3 = l1Weight x0 := by rw [← (Finset.mem_filter.mp hx0).2, hwt_eq_l1 x0 hx0R]
        have hw5 : 5 ≤ wt u3 := hwt_u3 ▸ hHu3_ge5 x0 hx0
        have hw_odd : Odd (wt u3) := hwt_u3 ▸ hx0Odd
        have hwt_each : ∀ x ∈ H u3, l1Weight x = wt u3 := fun x hx => by
          have hxR := ((hT3_mem x).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
          rw [← hwt_eq_l1 x hxR, (Finset.mem_filter.mp hx).2]
        by_cases h5 : wt u3 = 5
        · have h1 := hH_le_fixed u3 5 h5 (by omega)
          have h2 : 2 * wfn 5 ≤ (4 / 64 : ℝ) * δ + 28 / 64 := by dsimp only [wfn]; norm_num; linarith
          linarith only [h1, h2]
        · have hge7 : 7 ≤ wt u3 := by rcases hw_odd with ⟨m, hm⟩; omega
          have hsum_eq : ∑ x ∈ H u3, wfn (l1Weight x) = ((H u3).card : ℝ) * wfn (wt u3) := by
            rw [Finset.sum_congr rfl fun x hx => by rw [hwt_each x hx], Finset.sum_const, nsmul_eq_mul]
          rw [hsum_eq]
          have h1 : ((H u3).card : ℝ) * wfn (wt u3) ≤ 8 * wfn (wt u3) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hHu3_card_le8) (hwfn_nn _)
          have h2 : wfn (wt u3) ≤ wfn 7 := riesz_weight_anti hδ (by omega) hge7
          have h3 : 8 * wfn 7 = (4 / 64 : ℝ) * δ + 28 / 64 := by dsimp only [wfn]; norm_num; ring
          linarith only [h1, h2, h3]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.sum_empty]; positivity
    refine ⟨?_, hE_card2⟩
    rw [hO3_part]; linarith only [h0_le, h1_le, h2_le, hbase_arith, hHu3_le]

/-- Pure-kernel `[3, 3, 5]` sequence checker (`R = 3` or `R ≥ 4` with `12 ≤ seq[3]`). -/
def checkSeq335 (n : ℕ) (seq : List ℕ) (d_num d_den : ℕ) : Bool :=
  if Nat.beq seq.length 3 then
    lfPasses (37 * 2048) (125 * 2048) d_num d_den
  else if Nat.ble (listGetD seq 3 0) 11 then
    false
  else
    let nOdd := buildNOdd seq n
    let gSet := (evenList (n - 3)).filter fun j =>
      let (aa, ab) := aCoeff333 seq n j
      lfLeDlo aa ab (wScaledA j) (wScaledB j) d_num d_den
    if memNat gSet 4 then
      let (a4, b4) := aCoeff333 seq n 4
      if lfLeDlo a4 b4 (5 * 2048) (13 * 2048) d_num d_den then
        let tbl := buildCosetTable seq nOdd n 3 gSet
        let (totA, totB) := sumTail333 tbl seq 1 (37 * 2048) (125 * 2048)
        lfPasses totA totB d_num d_den
      else false
    else false

/-- Soundness of `checkSeq335` (`Riesz(T) ≤ δ`). -/
theorem checkSeq335_sound {R n : ℕ} (hn7 : 7 ≤ n) (hn18 : n ≤ 18) (hR3 : 3 ≤ R) (hR8 : R ≤ 8) (hRn : R ≤ n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin R → Fin n → ℤ}
    (hh_O : ∀ a : Fin R, h a ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    (hh_mono : ∀ a b : Fin R, a ≤ b → l1Weight (h a) ≤ l1Weight (h b))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin R => vecQ (h a)))
    (hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (h335 : l1Weight (h ⟨0, by omega⟩) = 3 ∧ l1Weight (h ⟨1, by omega⟩) = 3 ∧ l1Weight (h ⟨2, by omega⟩) = 5)
    {d_num d_den : ℕ} {δ : ℝ} (hden : 0 < d_den) (hδ_nn : 0 ≤ δ)
    (hδ_ge : (d_num : ℝ) / (d_den : ℝ) ≤ δ)
    (hchk : checkSeq335 n (List.ofFn fun a : Fin R => l1Weight (h a)) d_num d_den = true) :
    (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
    (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) ≤ δ := by
  classical
  let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
  let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
  let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
  let wfn : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
  have hwfn_nn : ∀ k, 0 ≤ wfn k := fun k => by dsimp only [wfn]; positivity
  let h3 : Fin 3 → Fin n → ℤ := fun a => h ⟨a.1, by omega⟩
  have hh3_rels : ∀ a : Fin 3, h3 a ∈ ternaryRels v := fun a => (Finset.mem_filter.mp (hh_O ⟨a.1, by omega⟩)).1
  have hh3_li : LinearIndependent ℚ (fun a : Fin 3 => vecQ (h3 a)) :=
    hh_li.comp (fun a : Fin 3 => (⟨a.1, by omega⟩ : Fin R))
      (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
  have hh3_greedy2 : ∀ x ∈ O,
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin 2 => vecQ (h3 ⟨a.1, by omega⟩)) →
      5 ≤ l1Weight x := fun x hx hnot => by
    have hg := hh_greedy ⟨2, by omega⟩ x hx (by convert hnot using 2)
    rw [h335.2.2] at hg; exact hg
  have hT3 := riesz_335_V3_bound (by omega) hv_pos hv_inj hh3_rels h335 hh3_li hh3_greedy2 hδ_nn
  dsimp only at hT3
  let V3 := Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h3 a))
  let T3 := (ternaryRels v).filter fun x => vecQ x ∈ V3
  let O3 := T3.filter fun x => Odd (l1Weight x)
  let E3 := T3.filter fun x => x ≠ 0 ∧ Even (l1Weight x)
  let E3_4 := T3.filter fun x => x ≠ 0 ∧ l1Weight x = 4
  have hO3_sub : O3 ⊆ O := fun x hx =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
  have hE3_sub : E3 ⊆ E := fun x hx =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
  have hE3_4_sub : E3_4 ⊆ E3 := fun x hx =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1,
      by rw [(Finset.mem_filter.mp hx).2.2]; decide⟩
  have hlenR : seq.length = R := by simp [seq]
  unfold checkSeq335 at hchk
  change (if Nat.beq seq.length 3 then _ else _) = true at hchk
  rw [hlenR] at hchk
  by_cases hR_eq3 : R = 3
  · have hbeq : Nat.beq R 3 = true := (beq_iff R 3).mpr hR_eq3
    rw [hbeq] at hchk; simp only [↓reduceIte] at hchk
    have hO_eq : O = O3 := by
      refine Finset.Subset.antisymm (fun x hx => ?_) hO3_sub
      have hxsp := hh_span x hx
      have hxV3 : vecQ x ∈ V3 := by
        convert hxsp using 2; ext y; simp only [Set.mem_range]
        exact ⟨fun ⟨a, ha⟩ => ⟨⟨a.1, by omega⟩, ha⟩, fun ⟨a, ha⟩ => ⟨⟨a.1, by omega⟩, ha⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hxV3⟩,
        (Finset.mem_filter.mp hx).2⟩
    have hpass := lfPasses_sound hden hδ_ge hchk
    have hid : (((37 * 2048 : ℕ) : ℝ) * δ + ((125 * 2048 : ℕ) : ℝ)) / (dpScale : ℝ) =
        (37 / 64 : ℝ) * δ + 125 / 64 := by norm_num [dpScale]; ring
    rw [hid] at hpass
    change (∑ x ∈ O, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) ≤ δ
    rw [hO_eq]
    by_cases hE4 : E3_4 = ∅
    · have hO3_le : ∑ x ∈ O3, wfn (l1Weight x) ≤ (37 / 64 : ℝ) * δ + 125 / 64 := hT3.1 hE4
      have hE_nn : 0 ≤ ∑ x ∈ E, wfn (l1Weight x) := Finset.sum_nonneg fun _ _ => hwfn_nn _
      linarith only [hO3_le, hE_nn, hpass]
    · obtain ⟨hO3_le', hcard2⟩ := hT3.2 hE4
      have hO3_le : ∑ x ∈ O3, wfn (l1Weight x) ≤ (40 / 64 : ℝ) * δ + 144 / 64 := hO3_le'
      have hE_lb : 2 * wfn 4 ≤ ∑ x ∈ E, wfn (l1Weight x) := by
        have hsub := Finset.Subset.trans hE3_4_sub hE3_sub
        calc 2 * wfn 4
            ≤ (E3_4.card : ℝ) * wfn 4 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) (hwfn_nn 4)
          _ = ∑ x ∈ E3_4, wfn (l1Weight x) := by
              rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2.2], Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ E, wfn (l1Weight x) := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hwfn_nn _
      have hw4 : 2 * wfn 4 = (8 / 64 : ℝ) * δ + 32 / 64 := by dsimp only [wfn]; norm_num; ring
      linarith only [hO3_le, hE_lb, hw4, hpass, hδ_nn]
  · have hR4 : 4 ≤ R := by omega
    have hbeq : Nat.beq R 3 = false := by cases hb : Nat.beq R 3; rfl; have := (beq_iff R 3).mp hb; omega
    rw [hbeq] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hs3_get : listGetD seq 3 0 = l1Weight (h ⟨3, by omega⟩) := listGetD_ofFn _ (by omega)
    change (if Nat.ble (listGetD seq 3 0) 11 then false else _) = true at hchk
    cases hble11 : Nat.ble (listGetD seq 3 0) 11
    · rw [hble11] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hs3_ge12 : 12 ≤ l1Weight (h ⟨3, by omega⟩) := by
        rw [hs3_get] at hble11
        have hnot := (ble_iff (l1Weight (h ⟨3, by omega⟩)) 11).not.mp (by rw [hble11]; decide)
        omega
      let nOdd := buildNOdd seq n
      let gSet := (evenList (n - 3)).filter fun j =>
        let (aa, ab) := aCoeff333 seq n j
        lfLeDlo aa ab (wScaledA j) (wScaledB j) d_num d_den
      change (if memNat gSet 4 then _ else false) = true at hchk
      cases hmem4 : memNat gSet 4
      · simp [hmem4] at hchk
      · simp only [hmem4, ↓reduceIte] at hchk
        have h4_gSet : 4 ∈ gSet := (memNat_iff gSet 4).mp hmem4
        change (if lfLeDlo (aCoeff333 seq n 4).1 (aCoeff333 seq n 4).2 (5 * 2048) (13 * 2048) d_num d_den then _ else false) = true at hchk
        cases ha4 : lfLeDlo (aCoeff333 seq n 4).1 (aCoeff333 seq n 4).2 (5 * 2048) (13 * 2048) d_num d_den
        · rw [ha4] at hchk; cases hchk
        · rw [ha4] at hchk; simp only [↓reduceIte] at hchk
          -- Split `O = O3 ∪ (O \ O3)` and `E = E3 ∪ (E \ E3)`!
          have hO_split : ∑ x ∈ O, wfn (l1Weight x) = (∑ x ∈ O3, wfn (l1Weight x)) + ∑ x ∈ O \ O3, wfn (l1Weight x) := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hO3_sub]
          have hE_split : ∑ x ∈ E, wfn (l1Weight x) = (∑ x ∈ E3, wfn (l1Weight x)) + ∑ x ∈ E \ E3, wfn (l1Weight x) := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hE3_sub]
          let LR := oddCosets h
          let L3 := oddCosets h3
          let wt : (Fin n → ZMod 2) → ℕ := fun u => (Finset.univ.filter fun i : Fin n => u i ≠ 0).card
          have hwt_eq_l1 : ∀ x ∈ O, wt (suppVec x) = l1Weight x := fun x hx => by
            have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1
            rw [← supp_card_eq_l1Weight hbox]
            dsimp only [wt]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact suppVec_ne_zero_iff_mem_supp hbox i
          have hL3_wt_le11 : ∀ u ∈ L3, wt u ≤ 11 := by
            intro u hu
            obtain ⟨z, hzV, rfl⟩ := mem_mod2Lattice.mp (mem_oddCosets.mp hu).1
            have hsub : (Finset.univ.filter fun i : Fin n => suppVec z i ≠ 0) ⊆ supp (h3 0) ∪ supp (h3 1) ∪ supp (h3 2) := by
              intro i hi
              have hzi_ne : z i ≠ 0 := by intro h0; have := (Finset.mem_filter.mp hi).2; simp [suppVec, h0] at this
              rw [Submodule.mem_span_range_iff_exists_fun] at hzV
              obtain ⟨c, hc⟩ := hzV
              have hqi : vecQ z i ≠ 0 := by dsimp [vecQ]; exact_mod_cast hzi_ne
              rw [← congrFun hc i] at hqi
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Fin.sum_univ_three] at hqi
              by_contra hnot
              simp only [Finset.mem_union, not_or, supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
              rw [hnot.1.1, hnot.1.2, hnot.2] at hqi; simp at hqi
            have hc0 : (supp (h3 0)).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels 0)).1)]; exact h335.1
            have hc1 : (supp (h3 1)).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels 1)).1)]; exact h335.2.1
            have hc2 : (supp (h3 2)).card = 5 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels 2)).1)]; exact h335.2.2
            calc wt (suppVec z) ≤ (supp (h3 0) ∪ supp (h3 1) ∪ supp (h3 2)).card := Finset.card_le_card hsub
              _ ≤ (supp (h3 0) ∪ supp (h3 1)).card + (supp (h3 2)).card := Finset.card_union_le _ _
              _ ≤ (supp (h3 0)).card + (supp (h3 1)).card + (supp (h3 2)).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
              _ = 11 := by omega
          have hOrem_supp : ∀ x ∈ O \ O3, suppVec x ∈ LR \ L3 := by
            intro x hx
            have hxO := (Finset.mem_sdiff.mp hx).1
            have hx_not3 := (Finset.mem_sdiff.mp hx).2
            have hx_notV3 : vecQ x ∉ V3 := fun hv3 =>
              hx_not3 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxO).1, hv3⟩,
                (Finset.mem_filter.mp hxO).2⟩)
            have hwt12 : 12 ≤ l1Weight x := le_trans hs3_ge12 (hh_greedy ⟨3, by omega⟩ x hxO hx_notV3)
            have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
            refine Finset.mem_sdiff.mpr ⟨mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hh_span x hxO, rfl⟩,
              (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩, fun hL3 => ?_⟩
            have hle11 := hL3_wt_le11 (suppVec x) hL3
            rw [hwt_eq_l1 x hxO] at hle11; omega
          have hHu_eq : ∀ u ∈ LR \ L3, (O \ O3).filter (fun x => suppVec x = u) = O.filter (fun x => suppVec x = u) := by
            intro u hu; ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · rintro ⟨⟨hxO, _⟩, hxu⟩; exact ⟨hxO, hxu⟩
            · rintro ⟨hxO, hxu⟩
              refine ⟨⟨hxO, fun hx3 => ?_⟩, hxu⟩
              have hxV3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx3).1).2
              have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
              exact (Finset.mem_sdiff.mp hu).2 (mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hxV3, hxu⟩,
                hxu ▸ (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩)
          let tbl := buildCosetTable seq nOdd n 3 gSet
          let E_wt : ℕ → Finset (Fin n → ℤ) := fun j => (ternaryRels v).filter fun x => x ≠ 0 ∧ l1Weight x = j
          let E3_wt : ℕ → Finset (Fin n → ℤ) := fun j => E3.filter fun x => l1Weight x = j
          let Erem_wt : ℕ → Finset (Fin n → ℤ) := fun j => (E \ E3).filter fun x => l1Weight x = j
          have hEwt_split : ∀ j, Even j → (E_wt j).card = (E3_wt j).card + (Erem_wt j).card := fun j hj => by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext x; simp only [E_wt, E3_wt, Erem_wt, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
              constructor
              · rintro ⟨hxR, hx0, hxw⟩
                have hxE : x ∈ E := Finset.mem_filter.mpr ⟨hxR, hx0, hxw.symm ▸ hj⟩
                by_cases hx3 : x ∈ E3
                · exact Or.inl ⟨hx3, hxw⟩
                · exact Or.inr ⟨⟨hxE, hx3⟩, hxw⟩
              · rintro (⟨hx3, hxw⟩ | ⟨⟨hxE, _⟩, hxw⟩)
                · exact ⟨(Finset.mem_filter.mp (hE3_sub hx3)).1, (Finset.mem_filter.mp (hE3_sub hx3)).2.1, hxw⟩
                · exact ⟨(Finset.mem_filter.mp hxE).1, (Finset.mem_filter.mp hxE).2.1, hxw⟩
            · rw [Finset.disjoint_left]; intro x h1 h2
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
          let Une := (LR \ L3).filter (fun u => (O.filter fun x => suppVec x = u).Nonempty)
          have hOrem_part : ∑ x ∈ O \ O3, wfn (l1Weight x) =
              ∑ u ∈ Une, ∑ x ∈ O.filter (fun x => suppVec x = u), wfn (l1Weight x) := by
            rw [← Finset.sum_biUnion]
            · congr 1; ext x; simp only [Une, Finset.mem_biUnion, Finset.mem_filter]
              constructor
              · intro hx
                have hxO := (Finset.mem_sdiff.mp hx).1
                exact ⟨suppVec x, ⟨hOrem_supp x hx, ⟨x, Finset.mem_filter.mpr ⟨hxO, rfl⟩⟩⟩, hxO, rfl⟩
              · rintro ⟨u, ⟨hu, _⟩, hxO, hxu⟩
                have hx' := (hHu_eq u hu).symm ▸ Finset.mem_filter.mpr ⟨hxO, hxu⟩
                exact (Finset.mem_filter.mp hx').1
            · intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
              intro x h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          have hcoset_all : ∀ u ∈ Une,
              ∑ x ∈ O.filter (fun x => suppVec x = u), wfn (l1Weight x) ≤
                (((cosetEntry seq nOdd 3 gSet (wt u)).1 : ℝ) * δ +
                 ((cosetEntry seq nOdd 3 gSet (wt u)).2 : ℝ)) / (dpScale : ℝ) +
                ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ wt u ∧ j ∈ gSet),
                  ((E_wt j).card : ℝ) * wfn (wt u) := by
            intro u hu
            obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp hu).2
            have hx₀O := (Finset.mem_filter.mp hx₀).1
            have hwt_u : wt u = l1Weight x₀ := by rw [← (Finset.mem_filter.mp hx₀).2, hwt_eq_l1 x₀ hx₀O]
            have hs_odd : Odd (wt u) := hwt_u ▸ (Finset.mem_filter.mp hx₀O).2
            have hs3 : 3 ≤ wt u := by
              rw [hwt_u]
              have hne0 : x₀ ≠ 0 := by
                rintro rfl; have ho := (Finset.mem_filter.mp hx₀O).2; rw [l1Weight_zero] at ho; exact Nat.not_odd_zero ho
              exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos (Finset.mem_filter.mp hx₀O).1 hne0
            have hsn : wt u ≤ n := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
            have hcs := cosetEntry_sound hn18 hR8 hRn hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy
              (by omega) gSet hδ_nn u (wt u) hs_odd hs3 hsn (O.filter fun x => suppVec x = u)
              (fun x hx => (Finset.mem_filter.mp hx).1) (fun x hx => (Finset.mem_filter.mp hx).2)
              (fun x hx => by rw [← hwt_eq_l1 x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2])
            dsimp only at hcs; rw [h335.1] at hcs; exact hcs
          let Gfin : Finset ℕ := (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j ∈ gSet)
          have hG_cancel : ∀ j ∈ Gfin,
              ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) ≤ wfn j ∧
              ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), 2 * wfn (wt u) ≤
                (((aCoeff333 seq n j).1 : ℝ) * δ + ((aCoeff333 seq n j).2 : ℝ)) / (dpScale : ℝ) := by
            intro j hj
            rcases (Finset.mem_filter.mp hj).2 with ⟨_, hj4, hjg⟩
            have hj_mem := List.mem_filter.mp hjg
            have hj_le : j ≤ n - 3 := ((mem_evenList (by omega : n - 3 ≤ 18) j).mp hj_mem.1).2.2
            have hlf := lfLeDlo_sound hden hδ_ge hj_mem.2
            have ha333 := aCoeff333_sound hn18 hR8 hRn hv_pos hv_inj hh_O hh_li hh_greedy hR3 hδ_nn j hj4
            dsimp only at ha333
            have hset_eq : Une.filter (fun u => j + 3 ≤ wt u) =
                (LR \ L3).filter (fun u => (O.filter fun x => suppVec x = u).Nonempty ∧ j + 3 ≤ wt u) := by
              ext u; simp [Une, and_assoc]
            rw [hset_eq]
            have h2le : ∑ u ∈ (LR \ L3).filter (fun u => (O.filter fun x => suppVec x = u).Nonempty ∧ j + 3 ≤ wt u),
                2 * wfn (wt u) ≤ 2 * wfn j := by
              have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
              have hdiv := div_le_div_of_nonneg_right hlf (le_of_lt hS)
              rw [wScaled_eq (by omega) (by omega) δ] at hdiv
              exact le_trans ha333 hdiv
            refine ⟨?_, ha333⟩
            rw [← Finset.mul_sum] at h2le; linarith only [h2le]
          -- Lower bound `E` by `Gfin` split into `E3_wt` + `Erem_wt`!
          have hE_lb_all : ∀ (S : Finset (Fin n → ℤ)) (Swt : ℕ → Finset (Fin n → ℤ)),
              (∀ j, Swt j = S.filter fun x => l1Weight x = j) →
              ∑ j ∈ Gfin, ((Swt j).card : ℝ) * wfn j ≤ ∑ x ∈ S, wfn (l1Weight x) := by
            intro S Swt hdef
            have hsub : Gfin.biUnion Swt ⊆ S := by
              intro x hx; obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx; rw [hdef] at hxj; exact (Finset.mem_filter.mp hxj).1
            have hdisj : Set.PairwiseDisjoint (Gfin : Set ℕ) Swt := by
              intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
              intro x h1 h2; rw [hdef] at h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            calc ∑ j ∈ Gfin, ((Swt j).card : ℝ) * wfn j
                = ∑ j ∈ Gfin, ∑ x ∈ Swt j, wfn (l1Weight x) := Finset.sum_congr rfl fun j _ => by
                  symm
                  calc ∑ x ∈ Swt j, wfn (l1Weight x)
                      = ∑ _x ∈ Swt j, wfn j := Finset.sum_congr rfl fun x hx => by
                        rw [hdef] at hx; rw [(Finset.mem_filter.mp hx).2]
                    _ = ((Swt j).card : ℝ) * wfn j := by rw [Finset.sum_const, nsmul_eq_mul]
              _ = ∑ x ∈ Gfin.biUnion Swt, wfn (l1Weight x) := (Finset.sum_biUnion hdisj).symm
              _ ≤ ∑ x ∈ S, wfn (l1Weight x) := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hwfn_nn _
          have hErem_lb := hE_lb_all (E \ E3) Erem_wt (fun _ => rfl)
          have hE3_lb := hE_lb_all E3 E3_wt (fun _ => rfl)
          have hswap : ∑ u ∈ Une, ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ wt u ∧ j ∈ gSet),
                ((E_wt j).card : ℝ) * wfn (wt u) =
              ∑ j ∈ Gfin, ((E_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) := by
            have h1 : ∀ u ∈ Une,
                ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ wt u ∧ j ∈ gSet),
                  ((E_wt j).card : ℝ) * wfn (wt u) =
                ∑ j ∈ Gfin, if j + 3 ≤ wt u then ((E_wt j).card : ℝ) * wfn (wt u) else 0 := fun u _ => by
              rw [← Finset.sum_filter]; congr 1; ext j; simp [Gfin]; tauto
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum, ← Finset.sum_filter]
          -- Key cancellation: `∑_{x ∈ O3} wfn - ∑_{x ∈ E3} wfn + ∑_{j ∈ Gfin} |E3_wt j| * B_j ≤ (37/64) δ + 125/64`!
          have hV3_net :
              (∑ x ∈ O3, wfn (l1Weight x)) +
              (∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) -
              (∑ x ∈ E3, wfn (l1Weight x)) ≤ (37 / 64 : ℝ) * δ + 125 / 64 := by
            have hdiff_le :
                (∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) -
                (∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * wfn j) =
                ∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * ((∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) - wfn j) := by
              rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
            have h4_Gfin : 4 ∈ Gfin := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide, by omega, h4_gSet⟩
            have hE3_4_eq : E3_wt 4 = E3_4 := by
              ext x; simp only [E3_wt, E3_4, E3, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hxT, hx0, _⟩, hw4⟩; exact ⟨hxT, hx0, hw4⟩
              · rintro ⟨hxT, hx0, hw4⟩; exact ⟨⟨hxT, hx0, by rw [hw4]; decide⟩, hw4⟩
            have hterm_nonpos : ∀ j ∈ Gfin,
                ((E3_wt j).card : ℝ) * ((∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) - wfn j) ≤ 0 := fun j hj =>
              mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr (hG_cancel j hj).1)
            by_cases hE4 : E3_4 = ∅
            · have hsum_nonpos : ∑ j ∈ Gfin, ((E3_wt j).card : ℝ) *
                  ((∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) - wfn j) ≤ 0 :=
                Finset.sum_nonpos hterm_nonpos
              have hO3_le := hT3.1 hE4
              linarith only [hO3_le, hE3_lb, hdiff_le, hsum_nonpos]
            · obtain ⟨hO3_le, hcard2⟩ := hT3.2 hE4
              have hsum_le4 : ∑ j ∈ Gfin, ((E3_wt j).card : ℝ) *
                  ((∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) - wfn j) ≤
                  ((E3_wt 4).card : ℝ) * ((∑ u ∈ Une.filter (fun u => 4 + 3 ≤ wt u), wfn (wt u)) - wfn 4) := by
                rw [← Finset.add_sum_erase _ _ h4_Gfin]
                have her : ∑ j ∈ Gfin.erase 4, ((E3_wt j).card : ℝ) *
                    ((∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) - wfn j) ≤ 0 :=
                  Finset.sum_nonpos fun j hj => hterm_nonpos j (Finset.mem_of_mem_erase hj)
                linarith only [her]
              have h4_le2 : ((E3_wt 4).card : ℝ) * ((∑ u ∈ Une.filter (fun u => 4 + 3 ≤ wt u), wfn (wt u)) - wfn 4) ≤
                  2 * ((∑ u ∈ Une.filter (fun u => 4 + 3 ≤ wt u), wfn (wt u)) - wfn 4) := by
                have hneg := sub_nonpos.mpr (hG_cancel 4 h4_Gfin).1
                have hc2R : (2 : ℝ) ≤ ((E3_wt 4).card : ℝ) := by rw [hE3_4_eq]; exact_mod_cast hcard2
                nlinarith only [hneg, hc2R]
              have hA4_le : 2 * (∑ u ∈ Une.filter (fun u => 4 + 3 ≤ wt u), wfn (wt u)) ≤
                  (5 / 64 : ℝ) * δ + 13 / 64 := by
                have h1 := (hG_cancel 4 h4_Gfin).2
                rw [← Finset.mul_sum] at h1
                have hlf := lfLeDlo_sound hden hδ_ge ha4
                have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
                have h2 := div_le_div_of_nonneg_right hlf (le_of_lt hS)
                have h3 : (((5 * 2048 : ℕ) : ℝ) * δ + ((13 * 2048 : ℕ) : ℝ)) / (dpScale : ℝ) =
                    (5 / 64 : ℝ) * δ + 13 / 64 := by norm_num [dpScale]; ring
                linarith only [h1, h2, h3]
              have hw4 : 2 * wfn 4 = (8 / 64 : ℝ) * δ + 32 / 64 := by dsimp only [wfn]; norm_num; ring
              linarith only [hO3_le, hE3_lb, hdiff_le, hsum_le4, h4_le2, hA4_le, hw4]
          -- Bound `∑_{u ∈ Une} cosetEntry(wt u)` by `sumTail333 tbl seq 1 0 0` (identical to `checkSeq333_sound`)!
          let Lsub : ∀ k, k ≤ R → Finset (Fin n → ZMod 2) := fun k hk =>
            oddCosets (fun a : Fin k => h ⟨a.1, by omega⟩)
          have hLsub_eq : ∀ {k₁ k₂} (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ = k₂ → Lsub k₁ h1 = Lsub k₂ h2 := by
            rintro _ _ _ _ rfl; rfl
          have hLsub_mono : ∀ k₁ k₂ (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ ≤ k₂ → Lsub k₁ h1 ⊆ Lsub k₂ h2 := by
            intro k₁ k₂ h1 h2 hle u hu
            rw [mem_oddCosets, mem_mod2Lattice] at hu ⊢
            rcases hu with ⟨⟨z, hz, rfl⟩, hp⟩
            refine ⟨⟨z, Submodule.span_mono ?_ hz, rfl⟩, hp⟩
            rintro _ ⟨a, rfl⟩; exact ⟨⟨a.1, by omega⟩, rfl⟩
          have hLsub_card : ∀ k (hk1 : 1 ≤ k) (hkR : k ≤ R), (Lsub k hkR).card = 2 ^ (k - 1) := by
            intro k hk1 hkR
            have hli_k : LinearIndependent ℚ (fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
              hh_li.comp (fun a : Fin k => (⟨a.1, by omega⟩ : Fin R))
                (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
            have h0_mem : vecQ (h ⟨0, by omega⟩) ∈ Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
              Submodule.subset_span ⟨⟨0, hk1⟩, rfl⟩
            have h0_box := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).1).1
            exact card_oddCosets_eq hk1 (by omega) hli_k h0_mem
              ((mod2Parity_eq_one_iff_odd h0_box).mpr (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).2)
          let Ulay : Fin R → Finset (Fin n → ZMod 2) := fun a =>
            Une ∩ (Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega))
          have hUne_cover : Une = (Finset.univ.filter (fun a : Fin R => 3 ≤ a.1)).biUnion Ulay := by
            ext u; simp only [Ulay, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_inter, Finset.mem_sdiff]
            constructor
            · intro hu
              have huR : u ∈ Lsub R le_rfl := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
              have hu_not3 : u ∉ Lsub 3 hR3 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2
              have hex : ∃ k : ℕ, ∃ hk : k ≤ R, u ∈ Lsub k hk := ⟨R, le_rfl, huR⟩
              set kmin := Nat.find hex
              obtain ⟨hkmin_le, hu_in⟩ := Nat.find_spec hex
              have hkmin_gt : 3 < kmin := by
                by_contra hle; push Not at hle; exact hu_not3 (hLsub_mono kmin 3 hkmin_le hR3 hle hu_in)
              have hnot_prev : u ∉ Lsub (kmin - 1) (by omega) := fun hp =>
                Nat.find_min hex (show kmin - 1 < kmin by omega) ⟨by omega, hp⟩
              refine ⟨⟨kmin - 1, by omega⟩, by dsimp; omega, hu, ?_, hnot_prev⟩
              rw [hLsub_eq (by dsimp; omega) hkmin_le (by dsimp; omega)]
              exact hu_in
            · rintro ⟨_, _, hu, _, _⟩; exact hu
          have hdisj_lay : Set.PairwiseDisjoint
              (Finset.univ.filter (fun a : Fin R => 3 ≤ a.1) : Set (Fin R)) Ulay := by
            intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]; intro u hua hub
            have ha' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hua).2
            have hb' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hub).2
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
            · exact hb'.2 (hLsub_mono (a.1 + 1) b.1 (by omega) (by omega) (by omega) ha'.1)
            · exact ha'.2 (hLsub_mono (b.1 + 1) a.1 (by omega) (by omega) (by omega) hb'.1)
          have htail_le : ∑ u ∈ Une,
              (((cosetEntry seq nOdd 3 gSet (wt u)).1 : ℝ) * δ + ((cosetEntry seq nOdd 3 gSet (wt u)).2 : ℝ)) / (dpScale : ℝ) ≤
              (((sumTail333 tbl seq 1 0 0).1 : ℝ) * δ + ((sumTail333 tbl seq 1 0 0).2 : ℝ)) / (dpScale : ℝ) := by
            rw [hUne_cover, Finset.sum_biUnion hdisj_lay]
            have hlay : ∀ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
                ∑ u ∈ Ulay a,
                  (((cosetEntry seq nOdd 3 gSet (wt u)).1 : ℝ) * δ + ((cosetEntry seq nOdd 3 gSet (wt u)).2 : ℝ)) / (dpScale : ℝ) ≤
                (((pow2 (a.1 - 1) * (bestCosetFromTable tbl (l1Weight (h a))).1 : ℕ) : ℝ) * δ +
                 ((pow2 (a.1 - 1) * (bestCosetFromTable tbl (l1Weight (h a))).2 : ℕ) : ℝ)) / (dpScale : ℝ) := by
              intro a ha
              have ha3 : 3 ≤ a.1 := (Finset.mem_filter.mp ha).2
              have hcard : (Ulay a).card ≤ pow2 (a.1 - 1) := by
                have hc := Finset.card_le_card (Finset.inter_subset_right : Ulay a ⊆ Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega))
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hLsub_mono a.1 (a.1 + 1) (by omega) (by omega) (by omega)),
                  hLsub_card (a.1 + 1) (by omega) (by omega), hLsub_card a.1 (by omega) (by omega)] at hc
                rw [pow2_eq (by omega : a.1 - 1 ≤ 8)]
                simp only [Nat.add_sub_cancel] at hc
                have h2a : 2 ^ a.1 = 2 * 2 ^ (a.1 - 1) := by
                  have : a.1 = (a.1 - 1) + 1 := by omega
                  conv_lhs => rw [this, pow_succ, mul_comm]
                dsimp only [Ulay]; omega
              have hterm : ∀ u ∈ Ulay a,
                  (((cosetEntry seq nOdd 3 gSet (wt u)).1 : ℝ) * δ + ((cosetEntry seq nOdd 3 gSet (wt u)).2 : ℝ)) / (dpScale : ℝ) ≤
                  (((bestCosetFromTable tbl (l1Weight (h a))).1 : ℝ) * δ +
                   ((bestCosetFromTable tbl (l1Weight (h a))).2 : ℝ)) / (dpScale : ℝ) := by
                intro u hu
                have huUne := (Finset.mem_inter.mp hu).1
                have hnot := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).2
                obtain ⟨x, hx⟩ := (Finset.mem_filter.mp huUne).2
                have hxO := (Finset.mem_filter.mp hx).1
                have hxu := (Finset.mem_filter.mp hx).2
                have hx_notV : vecQ x ∉ Submodule.span ℚ (Set.range fun i : Fin a.1 => vecQ (h ⟨i.1, by omega⟩)) := by
                  intro hin; apply hnot
                  have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
                  exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hin, hxu⟩,
                    hxu ▸ (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩
                have hwt_ge : l1Weight (h a) ≤ wt u := by rw [← hxu, hwt_eq_l1 x hxO]; exact hh_greedy a x hxO hx_notV
                have hwt_odd : Odd (wt u) := by rw [← hxu, hwt_eq_l1 x hxO]; exact (Finset.mem_filter.mp hxO).2
                have hwt3 : 3 ≤ wt u := by
                  rw [← hxu, hwt_eq_l1 x hxO]
                  have hne0 : x ≠ 0 := by
                    rintro rfl; have ho := (Finset.mem_filter.mp hxO).2; rw [l1Weight_zero] at ho; exact Nat.not_odd_zero ho
                  exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos (Finset.mem_filter.mp hxO).1 hne0
                have hwt_n : wt u ≤ n := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
                have hmem_tbl : (wt u, (cosetEntry seq nOdd 3 gSet (wt u)).1, (cosetEntry seq nOdd 3 gSet (wt u)).2) ∈ tbl :=
                  List.mem_map.mpr ⟨wt u, (mem_oddList hn18 (wt u)).mpr ⟨hwt_odd, hwt3, hwt_n⟩, rfl⟩
                have ⟨hA, hB⟩ := bestCosetGo_mem_le (l1Weight (h a)) tbl 0 0 hmem_tbl hwt_ge
                have hAR : ((cosetEntry seq nOdd 3 gSet (wt u)).1 : ℝ) ≤ ((bestCosetFromTable tbl (l1Weight (h a))).1 : ℝ) := by exact_mod_cast hA
                have hBR : ((cosetEntry seq nOdd 3 gSet (wt u)).2 : ℝ) ≤ ((bestCosetFromTable tbl (l1Weight (h a))).2 : ℝ) := by exact_mod_cast hB
                have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
                exact div_le_div_of_nonneg_right (by nlinarith only [hAR, hBR, hδ_nn]) (le_of_lt hS)
              calc ∑ u ∈ Ulay a, _
                  ≤ ((Ulay a).card : ℝ) * ((((bestCosetFromTable tbl (l1Weight (h a))).1 : ℝ) * δ +
                      ((bestCosetFromTable tbl (l1Weight (h a))).2 : ℝ)) / (dpScale : ℝ)) := by
                    rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm
                _ ≤ ((pow2 (a.1 - 1) : ℕ) : ℝ) * _ := by
                    refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ?_
                    have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
                    positivity
                _ = _ := by push_cast; ring
            have hst := sumTail333_ofFn tbl (fun a : Fin R => l1Weight (h a))
            calc ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1), ∑ u ∈ Ulay a, _
                ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
                    (((pow2 (a.1 - 1) * (bestCosetFromTable tbl (l1Weight (h a))).1 : ℕ) : ℝ) * δ +
                     ((pow2 (a.1 - 1) * (bestCosetFromTable tbl (l1Weight (h a))).2 : ℕ) : ℝ)) / (dpScale : ℝ) :=
                  Finset.sum_le_sum hlay
              _ = (((∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
                      pow2 (a.1 - 1) * (bestCosetFromTable tbl (l1Weight (h a))).1 : ℕ) : ℝ) * δ +
                   ((∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
                      pow2 (a.1 - 1) * (bestCosetFromTable tbl (l1Weight (h a))).2 : ℕ) : ℝ)) / (dpScale : ℝ) := by
                  simp only [div_eq_mul_inv]
                  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
                  simp only [Nat.cast_sum]
              _ = (((sumTail333 tbl seq 1 0 0).1 : ℝ) * δ + ((sumTail333 tbl seq 1 0 0).2 : ℝ)) / (dpScale : ℝ) := by
                  dsimp only [seq]; rw [hst.1, hst.2]
          -- Assemble all pieces!
          have hOrem_sum : ∑ x ∈ O \ O3, wfn (l1Weight x) ≤
              (∑ u ∈ Une, (((cosetEntry seq nOdd 3 gSet (wt u)).1 : ℝ) * δ +
                ((cosetEntry seq nOdd 3 gSet (wt u)).2 : ℝ)) / (dpScale : ℝ)) +
              (∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) +
              (∑ j ∈ Gfin, ((Erem_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) := by
            rw [hOrem_part]
            have h1 := Finset.sum_le_sum hcoset_all
            rw [Finset.sum_add_distrib, hswap] at h1
            have h2 : ∑ j ∈ Gfin, ((E_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) =
                (∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) +
                (∑ j ∈ Gfin, ((Erem_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [hEwt_split j (Finset.mem_filter.mp hj).2.1]; push_cast; ring
            linarith only [h1, h2]
          have hErem_cancel :
              ∑ j ∈ Gfin, ((Erem_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) ≤
              ∑ j ∈ Gfin, ((Erem_wt j).card : ℝ) * wfn j :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hG_cancel j hj).1 (Nat.cast_nonneg _)
          have hst_add := sumTail333_add tbl seq 1 (37 * 2048) (125 * 2048)
          have hpass := lfPasses_sound hden hδ_ge hchk
          have htot_eq :
              (37 / 64 : ℝ) * δ + 125 / 64 +
              (((sumTail333 tbl seq 1 0 0).1 : ℝ) * δ + ((sumTail333 tbl seq 1 0 0).2 : ℝ)) / (dpScale : ℝ) =
              (((sumTail333 tbl seq 1 (37 * 2048) (125 * 2048)).1 : ℝ) * δ +
               ((sumTail333 tbl seq 1 (37 * 2048) (125 * 2048)).2 : ℝ)) / (dpScale : ℝ) := by
            rw [hst_add]
            have hbase : (37 / 64 : ℝ) * δ + 125 / 64 =
                (((37 * 2048 : ℕ) : ℝ) * δ + ((125 * 2048 : ℕ) : ℝ)) / (dpScale : ℝ) := by
              norm_num [dpScale]; ring
            rw [hbase]; push_cast; ring
          change (∑ x ∈ O, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) ≤ δ
          rw [hO_split, hE_split]
          linarith only [hOrem_sum, hErem_cancel, hErem_lb, hV3_net, htail_le, htot_eq, hpass]
    · simp [hble11] at hchk

/-- Extended sequence checker dispatching `[3,3,3] → checkSeq333` and `[3,3,5] → checkSeq335 || checkSeqGen`. -/
def checkSeqExt (n : ℕ) (seq : List ℕ) (Dmax : ℕ → ℕ) (d_num d_den : ℕ) : Bool :=
  match seq with
  | [] => true
  | 3 :: 3 :: 3 :: _ => checkSeq333 n seq d_num d_den
  | 3 :: 3 :: 5 :: _ => checkSeq335 n seq d_num d_den || checkSeqGen n seq Dmax d_num d_den
  | _ => checkSeqGen n seq Dmax d_num d_den

def checkOddDP335Aux (n : ℕ) (Dmax : ℕ → ℕ) (d_num d_den : ℕ)
    (seq : List ℕ) (r prodSoFar start : ℕ) : ℕ → Bool
  | 0 => checkSeqExt n seq Dmax d_num d_den
  | rem + 1 =>
    if checkSeqExt n seq Dmax d_num d_den then
      let nr := r + 1
      allOddFrom n start (fun s =>
        let np := prodSoFar * s
        if Nat.ble 3 nr && Nat.ble np (Dmax nr) then true
        else checkOddDP335Aux n Dmax d_num d_den (seq ++ [s]) nr np s rem) 9
    else false

def checkOddDP335 (n maxR : ℕ) (Dmax : ℕ → ℕ) (d_num d_den : ℕ) : Bool :=
  checkOddDP335Aux n Dmax d_num d_den [] 0 1 3 maxR

/-- Master DP soundness theorem with `[3, 3, 5]` rigidity (`exists_low_det_of_checkOddDP335`). -/
theorem exists_low_det_of_checkOddDP335 {n maxR : ℕ} (hn7 : 7 ≤ n) (hn18 : n ≤ 18)
    (hmaxR2 : 2 ≤ maxR) (hmaxR7 : maxR ≤ 7)
    (Dmax : ℕ → ℕ)
    (hmaxR_prune : ∀ s, Odd s → s ≤ n → s ^ (maxR + 1) ≤ Dmax (maxR + 1))
    {d_num d_den : ℕ} (hden : 0 < d_den) (hd_pos : 0 < d_num)
    (hδ_ge : (d_num : ℝ) / (d_den : ℝ) ≤ rieszDelta n)
    (hdp : checkOddDP335 n maxR Dmax d_num d_den = true)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (hce : ¬ HasLR v) :
    ∃ r : ℕ, 3 ≤ r ∧ r ≤ 8 ∧
      ∃ h' : Fin r → Fin n → ℤ,
        (∀ a : Fin r, h' a ∈ ternaryRels v) ∧
        LinearIndependent ℝ (fun a i => (h' a i : ℝ)) ∧
        (gramMat (fun a i => (h' a i : ℝ))).det ≤ (Dmax r : ℝ) := by
  classical
  by_contra hno
  push Not at hno
  have hno_det : ∀ (r : ℕ), 3 ≤ r → r ≤ 8 →
      ∀ (g : Fin r → Fin n → ℤ), (∀ a, g a ∈ ternaryRels v) →
        LinearIndependent ℝ (fun a => vecR (g a)) →
        (Dmax r : ℝ) < (gramMat (fun a => vecR (g a))).det := fun r hr3 hr8 g hg hli =>
    hno r hr3 hr8 g hg hli
  obtain ⟨R, h, hRn, hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ := exists_greedy_odd_basis v
  let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
  let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
  have hh_wt_le : ∀ a : Fin R, l1Weight (h a) ≤ n := fun a => by
    have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O a)).1).1
    rw [← supp_card_eq_l1Weight hbox]
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
  have hh_wt_ge3 : ∀ a : Fin R, 3 ≤ l1Weight (h a) := fun a => by
    have hr := (Finset.mem_filter.mp (hh_O a)).1
    have ho := (Finset.mem_filter.mp (hh_O a)).2
    have hne : h a ≠ 0 := by rintro h0'; rw [h0', l1Weight_zero] at ho; exact Nat.not_odd_zero ho
    exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos hr hne
  have hpref_gt : ∀ (r : ℕ) (_hr3 : 3 ≤ r) (hrR : r ≤ R) (_hr8 : r ≤ 8),
      Dmax r < ∏ a : Fin r, l1Weight (h ⟨a.1, by omega⟩) := by
    intro r hr3 hrR hr8
    let g : Fin r → Fin n → ℤ := fun a => h ⟨a.1, by omega⟩
    have hg_rels : ∀ a : Fin r, g a ∈ ternaryRels v := fun a => (Finset.mem_filter.mp (hh_O ⟨a.1, by omega⟩)).1
    have hg_liQ : LinearIndependent ℚ (fun a => vecQ (g a)) :=
      hh_li.comp (fun a : Fin r => (⟨a.1, by omega⟩ : Fin R))
        (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    have hg_liR : LinearIndependent ℝ (fun a => vecR (g a)) := linearIndependent_real_of_rat hg_liQ
    have hgt := hno_det r hr3 hr8 g hg_rels hg_liR
    have hhad := gramMat_det_le_prod_normSq (fun a => vecR (g a))
    have hprod_eq : ∏ a : Fin r, normSq (vecR (g a)) = ((∏ a : Fin r, l1Weight (h ⟨a.1, by omega⟩) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun a _ =>
        normSq_vecR_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hg_rels a)).1)
    rw [hprod_eq] at hhad
    have hltR : (Dmax r : ℝ) < ((∏ a : Fin r, l1Weight (h ⟨a.1, by omega⟩) : ℕ) : ℝ) := lt_of_lt_of_le hgt hhad
    exact_mod_cast hltR
  have hR_le : R ≤ maxR := by
    by_contra hgt; push Not at hgt
    have hp := hpref_gt (maxR + 1) (by omega) (by omega) (by omega)
    let smax := l1Weight (h ⟨maxR, by omega⟩)
    have hsmax_odd : Odd smax := (Finset.mem_filter.mp (hh_O ⟨maxR, by omega⟩)).2
    have hsmax_le : smax ≤ n := hh_wt_le ⟨maxR, by omega⟩
    have hprod_le : ∏ a : Fin (maxR + 1), l1Weight (h ⟨a.1, by omega⟩) ≤ smax ^ (maxR + 1) := by
      calc ∏ a : Fin (maxR + 1), l1Weight (h ⟨a.1, by omega⟩)
          ≤ ∏ _a : Fin (maxR + 1), smax := Finset.prod_le_prod fun a _ =>
            hh_mono ⟨a.1, by omega⟩ ⟨maxR, by omega⟩ (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
        _ = smax ^ (maxR + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpr := hmaxR_prune smax hsmax_odd hsmax_le
    omega
  let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
  have hwalk : ∀ k (hk : k ≤ R),
      checkOddDP335Aux n Dmax d_num d_den (seq.take k) k
        (∏ a : Fin k, l1Weight (h ⟨a.1, by omega⟩))
        (if hk0 : k = 0 then 3 else l1Weight (h ⟨k - 1, by omega⟩))
        (maxR - k) = true := by
    intro k
    induction k with
    | zero => intro _; simpa [checkOddDP335] using hdp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hrem_eq : maxR - k = (maxR - (k + 1)) + 1 := by omega
      rw [hrem_eq] at hprev
      unfold checkOddDP335Aux at hprev
      cases hcs : checkSeqExt n (seq.take k) Dmax d_num d_den
      · simp [hcs] at hprev
      · simp only [hcs, ↓reduceIte] at hprev
        let start := if hk0 : k = 0 then 3 else l1Weight (h ⟨k - 1, by omega⟩)
        let sk := l1Weight (h ⟨k, by omega⟩)
        have hstart_odd : start % 2 = 1 := by
          dsimp only [start]; split_ifs with hk0
          · rfl
          · exact Nat.odd_iff.mp (Finset.mem_filter.mp (hh_O ⟨k - 1, by omega⟩)).2
        have hstart_ge3 : 3 ≤ start := by
          dsimp only [start]; split_ifs with hk0
          · exact le_rfl
          · exact hh_wt_ge3 ⟨k - 1, by omega⟩
        have hsk_ge : start ≤ sk := by
          dsimp only [start, sk]; split_ifs with hk0
          · exact hh_wt_ge3 ⟨k, by omega⟩
          · exact hh_mono ⟨k - 1, by omega⟩ ⟨k, by omega⟩ (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
        have hsk_le : sk ≤ n := hh_wt_le ⟨k, by omega⟩
        have hsk_odd : sk % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp (hh_O ⟨k, by omega⟩)).2
        have hstep := allOddFrom_spec n start _ 9 hprev sk hsk_ge hsk_le (by omega) (by omega)
        have hprod_succ : (∏ a : Fin k, l1Weight (h ⟨a.1, by omega⟩)) * sk =
            ∏ a : Fin (k + 1), l1Weight (h ⟨a.1, by omega⟩) := by
          rw [Fin.prod_univ_castSucc]; rfl
        have hnot_prune : (Nat.ble 3 (k + 1) && Nat.ble ((∏ a : Fin k, l1Weight (h ⟨a.1, by omega⟩)) * sk) (Dmax (k + 1))) = false := by
          cases hb : (Nat.ble 3 (k + 1) && Nat.ble ((∏ a : Fin k, l1Weight (h ⟨a.1, by omega⟩)) * sk) (Dmax (k + 1)))
          · rfl
          · exfalso
            rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hb
            have hgt := hpref_gt (k + 1) hb.1 hk (by omega)
            rw [hprod_succ] at hb; omega
        simp only [hnot_prune, Bool.false_eq_true, ↓reduceIte] at hstep
        have htake_succ : seq.take k ++ [sk] = seq.take (k + 1) := by
          apply List.ext_getElem
          · simp [seq]; omega
          · intro i h1 h2
            by_cases hik : i < k
            · rw [List.getElem_append_left (by simp [seq]; omega)]; simp [seq]
            · have hik_eq : i = k := by simp [seq] at h1; omega
              subst i
              rw [List.getElem_append_right (by simp [seq, Nat.min_eq_left (show k ≤ R by omega)])]
              simp [seq, sk, Nat.min_eq_left (show k ≤ R by omega)]
        rw [htake_succ, hprod_succ] at hstep
        simpa [sk] using hstep
  have hdp_R := hwalk R le_rfl
  have htake_R : seq.take R = seq := List.take_of_length_le (by simp [seq])
  rw [htake_R] at hdp_R
  have hcheckSeq_true : checkSeqExt n seq Dmax d_num d_den = true := by
    cases hrem : maxR - R with
    | zero => rw [hrem] at hdp_R; exact hdp_R
    | succ rem =>
      rw [hrem] at hdp_R; unfold checkOddDP335Aux at hdp_R
      cases hc : checkSeqExt n seq Dmax d_num d_den
      · simp [hc] at hdp_R
      · rfl
  have hδ_pos : 0 < rieszDelta n := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hd_pos) (Nat.cast_pos.mpr hden)) hδ_ge
  have hδ_nn : 0 ≤ rieszDelta n := le_of_lt hδ_pos
  have hriesz_le :
      (∑ x ∈ O, (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ E, (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) ≤ rieszDelta n := by
    by_cases hR0 : R = 0
    · have hO_emp : O = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        have hsp := hh_span x hx
        have hbot : Submodule.span ℚ (Set.range fun a : Fin R => vecQ (h a)) = ⊥ := by
          rw [Set.range_eq_empty_iff.mpr ⟨fun a => Fin.elim0 (hR0 ▸ a)⟩, Submodule.span_empty]
        rw [hbot] at hsp
        have hx0 : x = 0 := by funext i; have := congrFun hsp i; dsimp [vecQ] at this; exact_mod_cast this
        have hodd0 := (Finset.mem_filter.mp hx).2; rw [hx0, l1Weight_zero] at hodd0; exact Nat.not_odd_zero hodd0
      rw [hO_emp, Finset.sum_empty, zero_sub]
      have hE_nn : 0 ≤ ∑ x ∈ E, (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x :=
        Finset.sum_nonneg fun x _ => by positivity
      linarith only [hE_nn, hδ_nn]
    · have hR1 : 1 ≤ R := by omega
      unfold checkSeqExt at hcheckSeq_true
      cases hseq : seq with
      | nil =>
        have h1 : seq.length = 0 := by rw [hseq]; rfl
        have h2 : seq.length = R := by simp [seq]
        omega
      | cons a0 rest0 =>
        cases rest0 with
        | nil =>
          rw [hseq] at hcheckSeq_true
          have hchk' : checkSeqGen n seq Dmax d_num d_den = true := by
            rw [hseq]; rcases a0 with _ | _ | _ | _ | _ <;> exact hcheckSeq_true
          exact checkSeqGen_sound hn18 hR1 (by omega) hRn hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy
            Dmax hno_det hden hδ_nn hδ_ge hchk'
        | cons a1 rest1 =>
          cases rest1 with
          | nil =>
            rw [hseq] at hcheckSeq_true
            have hchk' : checkSeqGen n seq Dmax d_num d_den = true := by
              rw [hseq]; rcases a0 with _ | _ | _ | _ | _ <;> rcases a1 with _ | _ | _ | _ | _ <;> exact hcheckSeq_true
            exact checkSeqGen_sound hn18 hR1 (by omega) hRn hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy
              Dmax hno_det hden hδ_nn hδ_ge hchk'
          | cons a2 rest2 =>
            by_cases h333 : a0 = 3 ∧ a1 = 3 ∧ a2 = 3
            · obtain ⟨rfl, rfl, rfl⟩ := h333
              rw [hseq] at hcheckSeq_true
              have hR3 : 3 ≤ R := by
                have h1 : seq.length = R := by simp [seq]
                rw [hseq] at h1; simp at h1; omega
              have hwt0 : l1Weight (h ⟨0, by omega⟩) = 3 := by
                have := listGetD_ofFn (d := 0) (fun a : Fin R => l1Weight (h a)) (by omega : 0 < R)
                change listGetD seq 0 0 = _ at this; rw [hseq] at this; simpa [listGetD] using this.symm
              have hwt1 : l1Weight (h ⟨1, by omega⟩) = 3 := by
                have := listGetD_ofFn (d := 0) (fun a : Fin R => l1Weight (h a)) (by omega : 1 < R)
                change listGetD seq 1 0 = _ at this; rw [hseq] at this; simpa [listGetD] using this.symm
              have hwt2 : l1Weight (h ⟨2, by omega⟩) = 3 := by
                have := listGetD_ofFn (d := 0) (fun a : Fin R => l1Weight (h a)) (by omega : 2 < R)
                change listGetD seq 2 0 = _ at this; rw [hseq] at this; simpa [listGetD] using this.symm
              have hchk3 : checkSeq333 n (List.ofFn fun a : Fin R => l1Weight (h a)) d_num d_den = true := by
                change checkSeq333 n seq d_num d_den = true; rw [hseq]; exact hcheckSeq_true
              exact checkSeq333_sound (by omega) hn18 hR3 (by omega) hRn hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy
                ⟨hwt0, hwt1, hwt2⟩ hden hδ_nn hδ_ge hchk3
            · by_cases h335 : a0 = 3 ∧ a1 = 3 ∧ a2 = 5
              · obtain ⟨rfl, rfl, rfl⟩ := h335
                rw [hseq] at hcheckSeq_true
                have hR3 : 3 ≤ R := by
                  have h1 : seq.length = R := by simp [seq]
                  rw [hseq] at h1; simp at h1; omega
                have hwt0 : l1Weight (h ⟨0, by omega⟩) = 3 := by
                  have := listGetD_ofFn (d := 0) (fun a : Fin R => l1Weight (h a)) (by omega : 0 < R)
                  change listGetD seq 0 0 = _ at this; rw [hseq] at this; simpa [listGetD] using this.symm
                have hwt1 : l1Weight (h ⟨1, by omega⟩) = 3 := by
                  have := listGetD_ofFn (d := 0) (fun a : Fin R => l1Weight (h a)) (by omega : 1 < R)
                  change listGetD seq 1 0 = _ at this; rw [hseq] at this; simpa [listGetD] using this.symm
                have hwt2 : l1Weight (h ⟨2, by omega⟩) = 5 := by
                  have := listGetD_ofFn (d := 0) (fun a : Fin R => l1Weight (h a)) (by omega : 2 < R)
                  change listGetD seq 2 0 = _ at this; rw [hseq] at this; simpa [listGetD] using this.symm
                rcases Bool.or_eq_true_iff.mp hcheckSeq_true with h35 | hgen
                · have hchk35 : checkSeq335 n (List.ofFn fun a : Fin R => l1Weight (h a)) d_num d_den = true := by
                    change checkSeq335 n seq d_num d_den = true; rw [hseq]; exact h35
                  exact checkSeq335_sound hn7 hn18 hR3 (by omega) hRn hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy
                    ⟨hwt0, hwt1, hwt2⟩ hden hδ_nn hδ_ge hchk35
                · have hchk' : checkSeqGen n seq Dmax d_num d_den = true := by rw [hseq]; exact hgen
                  exact checkSeqGen_sound hn18 hR1 (by omega) hRn hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy
                    Dmax hno_det hden hδ_nn hδ_ge hchk'
              · have hchk' : checkSeqGen n seq Dmax d_num d_den = true := by
                  rw [hseq] at hcheckSeq_true ⊢
                  match a0, a1, a2, h333, h335, hcheckSeq_true with
                  | 3, 3, 3, hnot, _, _ => exact absurd ⟨rfl, rfl, rfl⟩ hnot
                  | 3, 3, 5, _, hnot, _ => exact absurd ⟨rfl, rfl, rfl⟩ hnot
                  | 3, 3, 0, _, _, hc => exact hc
                  | 3, 3, 1, _, _, hc => exact hc
                  | 3, 3, 2, _, _, hc => exact hc
                  | 3, 3, 4, _, _, hc => exact hc
                  | 3, 3, _ + 6, _, _, hc => exact hc
                  | 3, 0, _, _, _, hc => exact hc
                  | 3, 1, _, _, _, hc => exact hc
                  | 3, 2, _, _, _, hc => exact hc
                  | 3, _ + 4, _, _, _, hc => exact hc
                  | 0, _, _, _, _, hc => exact hc
                  | 1, _, _, _, _, hc => exact hc
                  | 2, _, _, _, _, hc => exact hc
                  | _ + 4, _, _, _, _, hc => exact hc
                exact checkSeqGen_sound hn18 hR1 (by omega) hRn hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy
                  Dmax hno_det hden hδ_nn hδ_ge hchk'
  have hgt := riesz_odd_sub_even_gt_delta (by omega) hv_pos hce
  linarith only [hriesz_le, hgt]

end Rigidity335

/-! ### Section 4: Unconditional Tier A Bounds, Thresholds & Assemblers (`k = 14, 15, 16`) -/

section LowUnconditionalRRInstances

set_option maxRecDepth 16384

/-! #### Tier A Unconditional Bound, Threshold & Assembler for `k = 14` (`n = 13`, `log B = 341.51`) -/

def dmax13 : ℕ → ℕ
  | 3 => 81 | 4 => 2032 | 5 => 95002 | 6 => 7864567 | 7 => 1089409013 | 8 => 259040946234 | _ => 0

theorem checkOddDP_thirteen : checkOddDP 13 7 dmax13 3097 1000 = true := by decide

def cRR13 : ℚ := (207 : ℚ) * flagKSub 13 3 / 81
def effPowRR13 : ℚ := cRR13 ^ 13
def cRR13QP : QPair := rrConstQP 13 3 207 81
def effPowRR13QP : QPair := QPair.powNat cRR13QP 13

theorem cRR13_nonneg : 0 ≤ cRR13 := by
  unfold cRR13; have := le_of_lt (flagKSub_pos (n := 13) (r := 3) (by omega)); positivity

theorem effPowRR13_nonneg : 0 ≤ effPowRR13 := pow_nonneg cRR13_nonneg 13

theorem effPowRR13QP_valid : effPowRR13QP.valid :=
  QPair.powNat_valid (rrConstQP_valid (by omega) (by omega)) 13

theorem toRat_effPowRR13QP : effPowRR13QP.toRat = effPowRR13 := by
  unfold effPowRR13QP effPowRR13 cRR13QP cRR13
  rw [QPair.toRat_powNat, toRat_rrConstQP (by omega) (by omega)]; push_cast; rfl

/-- **UNCONDITIONAL Tier A Relation-Rank Speed-Product Bound for `k = 14` (`n = 13`):**
`log B = 341.51` (`+1.72` above Euclidean `339.79`; pure kernel `decide`, zero `native_decide`). -/
theorem relation_rank_speed_product_bound_thirteen
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 13 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * effPowRR13 < 1 := by
  have hv_inj := injective_of_not_hasLR hprev hv_pos hce
  obtain ⟨r, hr3, hr8, h', hh'_rels, hh'_li, hh'_det⟩ :=
    exists_low_det_of_checkOddDP (n := 13) (maxR := 7) (by omega) (by omega) (by omega) (by omega)
      dmax13 (fun s _ hle => by
        calc s ^ 8 ≤ 13 ^ 8 := Nat.pow_le_pow_left hle 8
          _ ≤ dmax13 8 := by decide)
      (by omega) (by omega) (by have h := rieszDelta_thirteen_ge; push_cast at h; exact h)
      checkOddDP_thirteen hv_pos hv_inj hce
  have hh'_orth : ∀ a : Fin r, ∑ i : Fin 13, h' a i * (v i : ℤ) = 0 := fun a => (mem_ternaryRels.mp (hh'_rels a)).2
  have hc_le : ∀ (r' H0r D : ℕ), 0 < D →
      QPair.leB cRR13QP (rrConstQP 13 r' H0r D) = true →
      effPowRR13 ≤ ((H0r : ℚ) * flagKSub 13 r' / (D : ℚ)) ^ 13 := fun r' H0r D hD hchk =>
    pow_le_pow_of_c_le cRR13_nonneg (le_of_qpair_le (rrConstQP_valid (by omega) (by omega))
      (rrConstQP_valid (by omega) hD) (by simpa [cRR13QP, cRR13] using toRat_rrConstQP (n := 13) (r := 3) (H0r := 207) (D := 81) (by omega) (by omega))
      (toRat_rrConstQP (by omega) hD) hchk)
  interval_cases r
  · exact bound_mono_const (hc_le 3 207 81 (by omega) (by decide))
      (ellipsoid_bound_dual_thirteen_r3 hprev hv_pos hprim hce hh'_li hh'_orth (D := 81) (by norm_num) (by simpa [dmax13] using hh'_det))
  · exact bound_mono_const (hc_le 4 155 2032 (by omega) (by decide))
      (ellipsoid_bound_dual_thirteen_r4 hprev hv_pos hprim hce hh'_li hh'_orth (D := 2032) (by norm_num) (by simpa [dmax13] using hh'_det))
  · exact bound_mono_const (hc_le 5 115 95002 (by omega) (by decide))
      (ellipsoid_bound_dual_thirteen_r5 hprev hv_pos hprim hce hh'_li hh'_orth (D := 95002) (by norm_num) (by simpa [dmax13] using hh'_det))
  · exact bound_mono_const (hc_le 6 85 7864567 (by omega) (by decide))
      (ellipsoid_bound_dual_thirteen_r6 hprev hv_pos hprim hce hh'_li hh'_orth (D := 7864567) (by norm_num) (by simpa [dmax13] using hh'_det))
  · exact bound_mono_const (hc_le 7 61 1089409013 (by omega) (by decide))
      (ellipsoid_bound_dual_thirteen_r7 hprev hv_pos hprim hce hh'_li hh'_orth (D := 1089409013) (by norm_num) (by simpa [dmax13] using hh'_det))
  · exact bound_mono_const (hc_le 8 44 259040946234 (by omega) (by decide))
      (ellipsoid_bound_dual_thirteen_r8 hprev hv_pos hprim hce hh'_li hh'_orth (D := 259040946234) (by norm_num) (by simpa [dmax13] using hh'_det))

theorem extSieveLcm_primesThirteen_pure :
    extSieveLcm 13 primesThirteen = modulusThirteen := by
  unfold extSieveLcm primesThirteen modulusThirteen
  rw [baseLcm_thirteen]
  decide

theorem flag_rr_threshold_thirteen :
    1 ≤ ((extSieveLcm 13 primesThirteen : ℚ) ^ 2) * effPowRR13 := by
  rw [extSieveLcm_primesThirteen_pure]
  exact threshold_of_qpair effPowRR13QP_valid toRat_effPowRR13QP (by decide)

theorem posInt_thirteen_rr_of_primeDivs
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesThirteen, ∀ v : Fin 13 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 13 ((1 : ℝ) / ((13 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 13) (C := effPowRR13) (by omega) effPowRR13_nonneg
    primesThirteen hdiv
    (fun hv_pos hprim hce => relation_rank_speed_product_bound_thirteen hprev hv_pos hprim hce)
    flag_rr_threshold_thirteen

/-! #### Tier A Unconditional Bound, Threshold & Assembler for `k = 15` (`n = 14`, `log B = 411.30`, `−2.05` vs Euc) -/

def dmax14 : ℕ → ℕ
  | 3 => 45 | 4 => 1103 | 5 => 49640 | 6 => 3874561 | 7 => 501287356 | 8 => 106108734813 | _ => 0

theorem checkOddDP_fourteen : checkOddDP 14 7 dmax14 4066 1000 = true := by decide

def cRR14 : ℚ := (257 : ℚ) * flagKSub 14 3 / 45
def effPowRR14 : ℚ := cRR14 ^ 14
def cRR14QP : QPair := rrConstQP 14 3 257 45
def effPowRR14QP : QPair := QPair.powNat cRR14QP 14

theorem cRR14_nonneg : 0 ≤ cRR14 := by
  unfold cRR14; have := le_of_lt (flagKSub_pos (n := 14) (r := 3) (by omega)); positivity

theorem effPowRR14_nonneg : 0 ≤ effPowRR14 := pow_nonneg cRR14_nonneg 14

theorem effPowRR14QP_valid : effPowRR14QP.valid :=
  QPair.powNat_valid (rrConstQP_valid (by omega) (by omega)) 14

theorem toRat_effPowRR14QP : effPowRR14QP.toRat = effPowRR14 := by
  unfold effPowRR14QP effPowRR14 cRR14QP cRR14
  rw [QPair.toRat_powNat, toRat_rrConstQP (by omega) (by omega)]; push_cast; rfl

/-- **UNCONDITIONAL Tier A Relation-Rank Speed-Product Bound for `k = 15` (`n = 14`):**
`log B = 411.30` (`−2.05` nats over Euclidean `413.35`, exact `[3,3,5]` theoretical wall;
pure kernel `decide`, zero `native_decide`). -/
theorem relation_rank_speed_product_bound_fourteen
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 14 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * effPowRR14 < 1 := by
  have hv_inj := injective_of_not_hasLR hprev hv_pos hce
  obtain ⟨r, hr3, hr8, h', hh'_rels, hh'_li, hh'_det⟩ :=
    exists_low_det_of_checkOddDP (n := 14) (maxR := 7) (by omega) (by omega) (by omega) (by omega)
      dmax14 (fun s hs hle => by
        have hs13 : s ≤ 13 := by rcases hs with ⟨m, hm⟩; omega
        calc s ^ 8 ≤ 13 ^ 8 := Nat.pow_le_pow_left hs13 8
          _ ≤ dmax14 8 := by decide)
      (by omega) (by omega) (by have h := rieszDelta_fourteen_ge; push_cast at h; exact h)
      checkOddDP_fourteen hv_pos hv_inj hce
  have hh'_orth : ∀ a : Fin r, ∑ i : Fin 14, h' a i * (v i : ℤ) = 0 := fun a => (mem_ternaryRels.mp (hh'_rels a)).2
  have hc_le : ∀ (r' H0r D : ℕ), 0 < D →
      QPair.leB cRR14QP (rrConstQP 14 r' H0r D) = true →
      effPowRR14 ≤ ((H0r : ℚ) * flagKSub 14 r' / (D : ℚ)) ^ 14 := fun r' H0r D hD hchk =>
    pow_le_pow_of_c_le cRR14_nonneg (le_of_qpair_le (rrConstQP_valid (by omega) (by omega))
      (rrConstQP_valid (by omega) hD) (by simpa [cRR14QP, cRR14] using toRat_rrConstQP (n := 14) (r := 3) (H0r := 257) (D := 45) (by omega) (by omega))
      (toRat_rrConstQP (by omega) hD) hchk)
  interval_cases r
  · exact bound_mono_const (hc_le 3 257 45 (by omega) (by decide))
      (ellipsoid_bound_dual_fourteen_r3 hprev hv_pos hprim hce hh'_li hh'_orth (D := 45) (by norm_num) (by simpa [dmax14] using hh'_det))
  · exact bound_mono_const (hc_le 4 196 1103 (by omega) (by decide))
      (ellipsoid_bound_dual_fourteen_r4 hprev hv_pos hprim hce hh'_li hh'_orth (D := 1103) (by norm_num) (by simpa [dmax14] using hh'_det))
  · exact bound_mono_const (hc_le 5 148 49640 (by omega) (by decide))
      (ellipsoid_bound_dual_fourteen_r5 hprev hv_pos hprim hce hh'_li hh'_orth (D := 49640) (by norm_num) (by simpa [dmax14] using hh'_det))
  · exact bound_mono_const (hc_le 6 111 3874561 (by omega) (by decide))
      (ellipsoid_bound_dual_fourteen_r6 hprev hv_pos hprim hce hh'_li hh'_orth (D := 3874561) (by norm_num) (by simpa [dmax14] using hh'_det))
  · exact bound_mono_const (hc_le 7 82 501287356 (by omega) (by decide))
      (ellipsoid_bound_dual_fourteen_r7 hprev hv_pos hprim hce hh'_li hh'_orth (D := 501287356) (by norm_num) (by simpa [dmax14] using hh'_det))
  · exact bound_mono_const (hc_le 8 60 106108734813 (by omega) (by decide))
      (ellipsoid_bound_dual_fourteen_r8 hprev hv_pos hprim hce hh'_li hh'_orth (D := 106108734813) (by norm_num) (by simpa [dmax14] using hh'_det))

theorem flag_rr_threshold_fourteen :
    1 ≤ ((extSieveLcm 14 primesFourteen : ℚ) ^ 2) * effPowRR14 := by
  rw [extSieveLcm_primesFourteen_pure]
  exact threshold_of_qpair effPowRR14QP_valid toRat_effPowRR14QP (by decide)

theorem posInt_fourteen_rr_of_primeDivs
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesFourteen, ∀ v : Fin 14 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 14 ((1 : ℝ) / ((14 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 14) (C := effPowRR14) (by omega) effPowRR14_nonneg
    primesFourteen hdiv
    (fun hv_pos hprim hce => relation_rank_speed_product_bound_fourteen hprev hv_pos hprim hce)
    flag_rr_threshold_fourteen

/-! #### Tier A Unconditional Bound, Tightened Prime List & Assembler for `k = 16` (`n = 15`, `log B = 487.46`, drops `521`) -/

def dmax15 : ℕ → ℕ
  | 3 => 20 | 4 => 495 | 5 => 21622 | 6 => 1614991 | 7 => 196685343 | 8 => 38786397643 | _ => 0

theorem checkOddDP335_fifteen : checkOddDP335 15 7 dmax15 5137 1000 = true := by decide

def cRR15 : ℚ := (241 : ℚ) * flagKSub 15 4 / 495
def effPowRR15 : ℚ := cRR15 ^ 15
def cRR15QP : QPair := rrConstQP 15 4 241 495
def effPowRR15QP : QPair := QPair.powNat cRR15QP 15

theorem cRR15_nonneg : 0 ≤ cRR15 := by
  unfold cRR15; have := le_of_lt (flagKSub_pos (n := 15) (r := 4) (by omega)); positivity

theorem effPowRR15_nonneg : 0 ≤ effPowRR15 := pow_nonneg cRR15_nonneg 15

theorem effPowRR15QP_valid : effPowRR15QP.valid :=
  QPair.powNat_valid (rrConstQP_valid (by omega) (by omega)) 15

theorem toRat_effPowRR15QP : effPowRR15QP.toRat = effPowRR15 := by
  unfold effPowRR15QP effPowRR15 cRR15QP cRR15
  rw [QPair.toRat_powNat, toRat_rrConstQP (by omega) (by omega)]; push_cast; rfl

/-- **UNCONDITIONAL Tier A Relation-Rank Speed-Product Bound for `k = 16` (`n = 15`):**
`log B = 487.46` (`−7.84` nats over Euclidean `495.30`, `−5.04` nats over `L₄` `492.50`),
unconditionally dropping `p = 521` (`primesFifteenRR`, 91 primes, `p ≤ 509`), using strictly
`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`. -/
theorem relation_rank_speed_product_bound_fifteen
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 15 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * effPowRR15 < 1 := by
  have hv_inj := injective_of_not_hasLR hprev hv_pos hce
  obtain ⟨r, hr3, hr8, h', hh'_rels, hh'_li, hh'_det⟩ :=
    exists_low_det_of_checkOddDP335 (n := 15) (maxR := 7) (by omega) (by omega) (by omega) (by omega)
      dmax15 (fun s _ hle => by
        calc s ^ 8 ≤ 15 ^ 8 := Nat.pow_le_pow_left hle 8
          _ ≤ dmax15 8 := by decide)
      (by omega) (by omega) (by have h := rieszDelta_fifteen_ge; push_cast at h; exact h)
      checkOddDP335_fifteen hv_pos hv_inj hce
  have hh'_orth : ∀ a : Fin r, ∑ i : Fin 15, h' a i * (v i : ℤ) = 0 := fun a => (mem_ternaryRels.mp (hh'_rels a)).2
  have hc_le : ∀ (r' H0r D : ℕ), 0 < D →
      QPair.leB cRR15QP (rrConstQP 15 r' H0r D) = true →
      effPowRR15 ≤ ((H0r : ℚ) * flagKSub 15 r' / (D : ℚ)) ^ 15 := fun r' H0r D hD hchk =>
    pow_le_pow_of_c_le cRR15_nonneg (le_of_qpair_le (rrConstQP_valid (by omega) (by omega))
      (rrConstQP_valid (by omega) hD) (by simpa [cRR15QP, cRR15] using toRat_rrConstQP (n := 15) (r := 4) (H0r := 241) (D := 495) (by omega) (by omega))
      (toRat_rrConstQP (by omega) hD) hchk)
  interval_cases r
  · exact bound_mono_const (hc_le 3 312 20 (by omega) (by decide))
      (ellipsoid_bound_dual_fifteen_r3 hprev hv_pos hprim hce hh'_li hh'_orth (D := 20) (by norm_num) (by simpa [dmax15] using hh'_det))
  · exact bound_mono_const (hc_le 4 241 495 (by omega) (by decide))
      (ellipsoid_bound_dual_fifteen_r4 hprev hv_pos hprim hce hh'_li hh'_orth (D := 495) (by norm_num) (by simpa [dmax15] using hh'_det))
  · exact bound_mono_const (hc_le 5 185 21622 (by omega) (by decide))
      (ellipsoid_bound_dual_fifteen_r5 hprev hv_pos hprim hce hh'_li hh'_orth (D := 21622) (by norm_num) (by simpa [dmax15] using hh'_det))
  · exact bound_mono_const (hc_le 6 141 1614991 (by omega) (by decide))
      (ellipsoid_bound_dual_fifteen_r6 hprev hv_pos hprim hce hh'_li hh'_orth (D := 1614991) (by norm_num) (by simpa [dmax15] using hh'_det))
  · exact bound_mono_const (hc_le 7 106 196685343 (by omega) (by decide))
      (ellipsoid_bound_dual_fifteen_r7 hprev hv_pos hprim hce hh'_li hh'_orth (D := 196685343) (by norm_num) (by simpa [dmax15] using hh'_det))
  · exact bound_mono_const (hc_le 8 80 38786397643 (by omega) (by decide))
      (ellipsoid_bound_dual_fifteen_r8 hprev hv_pos hprim hce hh'_li hh'_orth (D := 38786397643) (by norm_num) (by simpa [dmax15] using hh'_det))

def primesFifteenRR : List ℕ :=
  [
    17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
    83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
    167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
    257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
    353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443,
    449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]

def modulusFifteenRR : ℕ :=
    720720 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 *
    73 * 79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 *
    151 * 157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 *
    233 * 239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 * 311 * 313 *
    317 * 331 * 337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 * 397 * 401 * 409 *
    419 * 421 * 431 * 433 * 439 * 443 * 449 * 457 * 461 * 463 * 467 * 479 * 487 * 491 * 499 *
    503 * 509

theorem extSieveLcm_primesFifteenRR :
    extSieveLcm 15 primesFifteenRR = modulusFifteenRR := by
  unfold extSieveLcm primesFifteenRR modulusFifteenRR
  rw [baseLcm_fifteen]
  decide

theorem flag_rr_threshold_fifteen :
    1 ≤ ((extSieveLcm 15 primesFifteenRR : ℚ) ^ 2) * effPowRR15 := by
  rw [extSieveLcm_primesFifteenRR]
  exact threshold_of_qpair effPowRR15QP_valid toRat_effPowRR15QP (by decide)

theorem posInt_fifteen_rr_of_primeDivs
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesFifteenRR, ∀ v : Fin 15 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 15 ((1 : ℝ) / ((15 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 15) (C := effPowRR15) (by omega) effPowRR15_nonneg
    primesFifteenRR hdiv
    (fun hv_pos hprim hce => relation_rank_speed_product_bound_fifteen hprev hv_pos hprim hce)
    flag_rr_threshold_fifteen

end LowUnconditionalRRInstances

end LonelyRunner
