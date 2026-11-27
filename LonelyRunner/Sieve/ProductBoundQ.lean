module

public import LonelyRunner.Sieve.ProductBound
public import LonelyRunner.Sieve.ProductBoundExt
public import LonelyRunner.Sieve.ZonotopeQ
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Q-scaled two-scale splice (`ρ = 4/5`, freeze `r < 3`)

Delayed-outlier star on the C1 two-scale spike, with Euclidean prefixes
of length `≤ 3` and `flagB / ρ²` afterwards (`ρ = 4/5`).

`flagCRho` is positive and satisfies the `4/3` ratio at `n = 12`, so
`prod_gt_of_strict_prefix_and_ratio` applies. Combined with the explicit
delayed-star GS lengths this yields `∏ t⋆ > flagKRho 12` at the C1
minimizer (`t = 5/48`, `ε = 5/566`).

`flagBRho` / `flagKRho` live in `ProductBound.lean`. This file does not
recertify `H₀` (delayed star is not a unimodular basis of `π(ℤⁿ)`).
-/

set_option maxHeartbeats 800000

namespace LonelyRunner

open scoped BigOperators
open Finset

theorem flagCRho_pos_twelve (r : Fin 11) : 0 < flagCRho 12 r.1 := by
  fin_cases r <;> (dsimp [flagCRho, flagBRho, flagB]; norm_num)

/-- `4/3` holds for `flagCRho 12` (freeze 3, `ρ = 4/5`). -/
theorem flagCRho_ratio_twelve (r : Fin 10) :
    (4 : ℚ) / 3 * flagCRho 12 r.1 ≤ flagCRho 12 (r.1 + 1) := by
  fin_cases r <;> (dsimp [flagCRho, flagBRho, flagB]; norm_num)

theorem flagCRho_pos_twelve' (r : Fin (12 - 1)) : 0 < flagCRho 12 r.1 :=
  flagCRho_pos_twelve r

theorem flagCRho_ratio_twelve' (r : Fin (12 - 1))
    (hr : r.1 + 1 < 12 - 1) :
    (4 : ℚ) / 3 * flagCRho 12 r.1 ≤ flagCRho 12 (r.1 + 1) := by
  have hlt : r.1 < 10 := by omega
  have := flagCRho_ratio_twelve ⟨r.1, hlt⟩
  simpa using this

theorem prefSum_flagCRho_twelve (r : Fin 11) :
    prefSum (fun j : Fin 11 => (flagCRho 12 j.1 : ℝ)) r.1 =
      (flagBRho 12 (r.1 + 1) : ℝ) := by
  have haux : ∀ m : ℕ, ∀ hm : m < 11,
      prefSum (fun j : Fin 11 => (flagCRho 12 j.1 : ℝ)) m =
        (flagBRho 12 (m + 1) : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro hm
      rw [prefSum_zero (by omega)]
      have h0 : flagBRho 12 0 = 0 := by simp [flagBRho, flagB]
      dsimp [flagCRho]
      rw [h0, sub_zero]
    | succ m ih =>
      intro hm
      rw [prefSum_succ _ hm, ih (by omega)]
      dsimp only [flagCRho]
      push_cast
      ring
  exact haux r.1 r.isLt

/-- Rational prefix comparison: `flagBRho 12 (r+1) ≤` two-scale star energy
at the C1 minimizer, `r = 3`. -/
theorem twoScale_flagBRho_le_energy_twelve_three :
    flagBRho 12 4 ≤
      twoScaleT0Q 12 c1TwelveT c1TwelveE +
        starTsum 11 3 / shapeQQ c1TwelveT := by
  dsimp [flagBRho, flagB, twoScaleT0Q, twoScaleNQ, shapeQQ,
    c1TwelveT, c1TwelveE, starTsum, harmQ]
  norm_num

theorem twoScale_flagBRho_le_energy_twelve_four :
    flagBRho 12 5 ≤
      twoScaleT0Q 12 c1TwelveT c1TwelveE +
        starTsum 11 4 / shapeQQ c1TwelveT := by
  dsimp [flagBRho, flagB, twoScaleT0Q, twoScaleNQ, shapeQQ,
    c1TwelveT, c1TwelveE, starTsum, harmQ]
  norm_num

/-- Triangle `ρ ≤ 4/5` implies `4 D² ≤ (16/25) energy`. -/
theorem twoScaleRho80_d_sq_le {n r : ℕ} {t ε : ℚ}
    (h : twoScaleRho80SqLe n r t ε) :
    ((starAlpha (n - 1) r + t) / 2) ^ 2 ≤
      (4 / 25 : ℚ) *
        (twoScaleT0Q n t ε + starTsum (n - 1) r / shapeQQ t) := by
  have h4 : ((starAlpha (n - 1) r + t) / 2) ^ 2 =
      (starAlpha (n - 1) r + t) ^ 2 / 4 := by ring
  have hE :
      (starAlpha (n - 1) r + t) ^ 2 / 4 ≤
        ((16 / 25 : ℚ) *
          (twoScaleT0Q n t ε + starTsum (n - 1) r / shapeQQ t)) / 4 :=
    div_le_div_of_nonneg_right h (by norm_num)
  have h25 : ((16 / 25 : ℚ) *
        (twoScaleT0Q n t ε + starTsum (n - 1) r / shapeQQ t)) / 4 =
      (4 / 25 : ℚ) *
        (twoScaleT0Q n t ε + starTsum (n - 1) r / shapeQQ t) := by ring
  rw [h4]
  rwa [h25] at hE

/-- If a length-`11` GS sequence is Lovász and strictly beats `flagCRho 12`
on every prefix, its product exceeds `flagKRho 12`. -/
theorem flagKRho_lt_of_prefix_twelve {t : Fin 11 → ℝ}
    (ht_pos : ∀ j : Fin 11, 0 < t j)
    (ht_ratio : ∀ j : Fin 11, ∀ hj : j.1 + 1 < 11,
      (3 : ℝ) / 4 * t j ≤ t ⟨j.1 + 1, hj⟩)
    (hpref : ∀ r : Fin 11,
      prefSum (fun j : Fin 11 => (flagCRho 12 j.1 : ℝ)) r.1 < prefSum t r.1) :
    (flagKRho 12 : ℝ) < ∏ j : Fin 11, t j := by
  have hc_pos : ∀ j : Fin 11, 0 < (flagCRho 12 j.1 : ℝ) := fun j => by
    exact_mod_cast flagCRho_pos_twelve j
  have hc_ratio : ∀ j : Fin 11, ∀ hj : j.1 + 1 < 11,
      (4 : ℝ) / 3 * (flagCRho 12 j.1 : ℝ) ≤ (flagCRho 12 (j.1 + 1) : ℝ) :=
    fun j hj => by
      have h := flagCRho_ratio_twelve' j (by omega)
      have hR : (((4 : ℚ) / 3 * flagCRho 12 j.1 : ℚ) : ℝ) ≤
          ((flagCRho 12 (j.1 + 1) : ℚ) : ℝ) := Rat.cast_le.mpr h
      simpa using hR
  have hK : (flagKRho 12 : ℝ) = ∏ j : Fin 11, (flagCRho 12 j.1 : ℝ) := by
    dsimp [flagKRho]
    rw [Rat.cast_prod]
  rw [hK]
  exact prod_gt_of_strict_prefix_and_ratio (by omega) hc_pos hc_ratio
    ht_pos ht_ratio hpref

/-- Delayed-outlier star GS lengths at the `n = 12` C1 minimizer:
`g₀`, nine equal-mid A-stars (`m = 10,…,2`), then extra-slow. -/
def twoScaleStarLenTwelve (j : Fin 11) : ℚ :=
  if j.val = 0 then
    twoScaleT0Q 12 c1TwelveT c1TwelveE
  else if j.val < 10 then
    twoScaleMidLenQ c1TwelveT (11 - j.val)
  else
    twoScaleSlowLenQ 12 c1TwelveT c1TwelveE

/-- Reduced values of `twoScaleStarLenTwelve` (for kernel `norm_num`). -/
def twoScaleStarLenTwelveVal : Fin 11 → ℚ :=
  ![81566725 / 1062542619, 10368 / 13795, 2048 / 2759, 2016 / 2759,
    13824 / 19313, 1920 / 2759, 9216 / 13795, 1728 / 2759, 1536 / 2759,
    1152 / 2759, 1044040204 / 1062542619]

theorem twoScaleStarLenTwelve_eq_val (j : Fin 11) :
    twoScaleStarLenTwelve j = twoScaleStarLenTwelveVal j := by
  fin_cases j <;>
    (dsimp [twoScaleStarLenTwelve, twoScaleStarLenTwelveVal, twoScaleT0Q,
      twoScaleNQ, twoScaleMidLenQ, twoScaleSlowLenQ, shapeQQ, c1TwelveT,
      c1TwelveE];
     norm_num)

theorem twoScaleStarLenTwelve_pos (j : Fin 11) :
    0 < twoScaleStarLenTwelve j := by
  rw [twoScaleStarLenTwelve_eq_val]
  fin_cases j <;> (dsimp [twoScaleStarLenTwelveVal]; norm_num)

theorem twoScaleStarLenTwelve_lovasz10 (j : Fin 10) :
    (3 / 4 : ℚ) * twoScaleStarLenTwelve j.castSucc ≤
      twoScaleStarLenTwelve j.succ := by
  rw [twoScaleStarLenTwelve_eq_val, twoScaleStarLenTwelve_eq_val]
  fin_cases j <;> (dsimp [twoScaleStarLenTwelveVal]; norm_num)

theorem twoScaleStarLenTwelve_lovasz (j : Fin 11) (hj : j.val + 1 < 11) :
    (3 / 4 : ℚ) * twoScaleStarLenTwelve j ≤
      twoScaleStarLenTwelve ⟨j.val + 1, hj⟩ := by
  let j10 : Fin 10 := ⟨j.val, by omega⟩
  have hcast : j10.castSucc = j := Fin.ext rfl
  have hsucc : j10.succ = ⟨j.val + 1, hj⟩ := Fin.ext rfl
  have h := twoScaleStarLenTwelve_lovasz10 j10
  rw [hcast, hsucc] at h
  exact h

def twoScaleStarPrefTwelve (r : ℕ) : ℚ :=
  ∑ j : Fin 11, if j.val ≤ r then twoScaleStarLenTwelveVal j else 0

theorem twoScaleStarPrefTwelve_unroll (r : ℕ) :
    twoScaleStarPrefTwelve r =
      (if 0 ≤ r then twoScaleStarLenTwelveVal ⟨0, by decide⟩ else 0) +
      (if 1 ≤ r then twoScaleStarLenTwelveVal ⟨1, by decide⟩ else 0) +
      (if 2 ≤ r then twoScaleStarLenTwelveVal ⟨2, by decide⟩ else 0) +
      (if 3 ≤ r then twoScaleStarLenTwelveVal ⟨3, by decide⟩ else 0) +
      (if 4 ≤ r then twoScaleStarLenTwelveVal ⟨4, by decide⟩ else 0) +
      (if 5 ≤ r then twoScaleStarLenTwelveVal ⟨5, by decide⟩ else 0) +
      (if 6 ≤ r then twoScaleStarLenTwelveVal ⟨6, by decide⟩ else 0) +
      (if 7 ≤ r then twoScaleStarLenTwelveVal ⟨7, by decide⟩ else 0) +
      (if 8 ≤ r then twoScaleStarLenTwelveVal ⟨8, by decide⟩ else 0) +
      (if 9 ≤ r then twoScaleStarLenTwelveVal ⟨9, by decide⟩ else 0) +
      (if 10 ≤ r then twoScaleStarLenTwelveVal ⟨10, by decide⟩ else 0) := by
  unfold twoScaleStarPrefTwelve
  repeat rw [Fin.sum_univ_succ]
  simp
  ring

theorem twoScaleStarPref_gt_flagBRho_twelve (r : Fin 11) :
    flagBRho 12 (r.val + 1) < twoScaleStarPrefTwelve r.val := by
  rw [twoScaleStarPrefTwelve_unroll]
  fin_cases r <;>
    (dsimp [twoScaleStarLenTwelveVal, flagBRho, flagB]; norm_num)

theorem prefSum_twoScaleStarLenTwelve (r : Fin 11) :
    prefSum (fun j : Fin 11 => (twoScaleStarLenTwelve j : ℝ)) r.val =
      (twoScaleStarPrefTwelve r.val : ℝ) := by
  dsimp [prefSum, twoScaleStarPrefTwelve]
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · simp [twoScaleStarLenTwelve_eq_val]
  · simp

/-- Delayed-star GS product beats `flagKRho` at the `n = 12` C1 minimizer. -/
theorem twoScaleStar_prod_gt_flagKRho_twelve :
    (flagKRho 12 : ℝ) < ∏ j : Fin 11, (twoScaleStarLenTwelve j : ℝ) := by
  refine flagKRho_lt_of_prefix_twelve ?_ ?_ ?_
  · intro j
    exact Rat.cast_pos.mpr (twoScaleStarLenTwelve_pos j)
  · intro j hj
    have h := twoScaleStarLenTwelve_lovasz j hj
    have hR : (((3 : ℚ) / 4 * twoScaleStarLenTwelve j : ℚ) : ℝ) ≤
        ((twoScaleStarLenTwelve ⟨j.val + 1, hj⟩ : ℚ) : ℝ) := Rat.cast_le.mpr h
    simpa using hR
  · intro r
    rw [prefSum_flagCRho_twelve, prefSum_twoScaleStarLenTwelve]
    exact Rat.cast_lt.mpr (twoScaleStarPref_gt_flagBRho_twelve r)

/-! ### Freeze-6 flag (`s ≤ 6` Euclidean, then `ρ = 4/5`) at `n = 12` -/

theorem flagCRho6_pos_twelve (r : Fin 11) : 0 < flagCRho6 12 r.1 := by
  fin_cases r <;> (dsimp [flagCRho6, flagBRho6, flagB]; norm_num)

theorem flagCRho6_ratio_twelve (r : Fin 10) :
    (4 : ℚ) / 3 * flagCRho6 12 r.1 ≤ flagCRho6 12 (r.1 + 1) := by
  fin_cases r <;> (dsimp [flagCRho6, flagBRho6, flagB]; norm_num)

theorem flagCRho6_pos_twelve' (r : Fin (12 - 1)) : 0 < flagCRho6 12 r.1 :=
  flagCRho6_pos_twelve r

theorem flagCRho6_ratio_twelve' (r : Fin (12 - 1))
    (hr : r.1 + 1 < 12 - 1) :
    (4 : ℚ) / 3 * flagCRho6 12 r.1 ≤ flagCRho6 12 (r.1 + 1) := by
  have hlt : r.1 < 10 := by omega
  have := flagCRho6_ratio_twelve ⟨r.1, hlt⟩
  simpa using this

theorem prefSum_flagCRho6_twelve (r : Fin 11) :
    prefSum (fun j : Fin 11 => (flagCRho6 12 j.1 : ℝ)) r.1 =
      (flagBRho6 12 (r.1 + 1) : ℝ) := by
  have h := prefSum_flagCRho6 12 ⟨r.1, by omega⟩
  simpa using h

/-- If a length-`11` GS sequence is Lovász and strictly beats `flagCRho6 12`
on every prefix, its product exceeds `flagKRho6 12`. -/
theorem flagKRho6_lt_of_prefix_twelve {t : Fin 11 → ℝ}
    (ht_pos : ∀ j : Fin 11, 0 < t j)
    (ht_ratio : ∀ j : Fin 11, ∀ hj : j.1 + 1 < 11,
      (3 : ℝ) / 4 * t j ≤ t ⟨j.1 + 1, hj⟩)
    (hpref : ∀ r : Fin 11,
      prefSum (fun j : Fin 11 => (flagCRho6 12 j.1 : ℝ)) r.1 < prefSum t r.1) :
    (flagKRho6 12 : ℝ) < ∏ j : Fin 11, t j := by
  have hc_pos : ∀ j : Fin 11, 0 < (flagCRho6 12 j.1 : ℝ) := fun j => by
    exact_mod_cast flagCRho6_pos_twelve j
  have hc_ratio : ∀ j : Fin 11, ∀ hj : j.1 + 1 < 11,
      (4 : ℝ) / 3 * (flagCRho6 12 j.1 : ℝ) ≤ (flagCRho6 12 (j.1 + 1) : ℝ) :=
    fun j hj => by
      have h := flagCRho6_ratio_twelve' j (by omega)
      have hR : (((4 : ℚ) / 3 * flagCRho6 12 j.1 : ℚ) : ℝ) ≤
          ((flagCRho6 12 (j.1 + 1) : ℚ) : ℝ) := Rat.cast_le.mpr h
      simpa using hR
  have hK : (flagKRho6 12 : ℝ) = ∏ j : Fin 11, (flagCRho6 12 j.1 : ℝ) := by
    dsimp [flagKRho6]
    rw [Rat.cast_prod]
  rw [hK]
  exact prod_gt_of_strict_prefix_and_ratio (by omega) hc_pos hc_ratio
    ht_pos ht_ratio hpref

end LonelyRunner
