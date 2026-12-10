module

public import Mathlib
public import LonelyRunner.Sieve.WeightedRounding
public import LonelyRunner.Sieve.TorusRppClosure
public import LonelyRunner.Sieve.FlagGeometry
public import LonelyRunner.Sieve.RppWSlice
public import LonelyRunner.Sieve.SchurShapeW
public import LonelyRunner.Sieve.PddWaste
public import LonelyRunner.Sieve.GcdShiftGen
public import LonelyRunner.Sieve.StagedClosure

@[expose] public section

/-!
# Breakthrough #2: Pure-Kernel Linear Metric `Mix(.70, 1.0)` Pipeline

Formalizes the complete pure-kernel `Mix(.70, 1.0)` linear speed-weight metric
`q_lin(u) = 1 + (3/7) u` (`c = 3/7`, `Q_max = 10/7`, `w_max = 7/10`, zero `Real.sqrt`):

1. **§1 Linear Metric & Exact Analytic Identities:**
   - `speedWeightLin u = 1 + (3/7) u ≤ WeightedRounding.speedWeight u` on `[0, 1]`,
     inheriting the 2-coordinate avoidance inequality (`two_coord_speedWeightLin_ineq`).
   - Strict concavity of `w ↦ q_lin(t_lin(w))` on `[0, 7/10]` via the exact tangent identity
     `q_lin(t₀) + m(t₀)(w_lin(t) - w_lin(t₀)) - q_lin(t) = (3/7)(t - t₀)² / (t₀(2 + (3/7)t₀)(1 + (3/7)t)) ≥ 0`.
   - Global convexity of `u²` in `w_lin(u)` (`sq_ge_jensen_tangent_lin`) for ALL `u₀ ∈ [0, 1]`.
   - Exact rational `M_n` bound `u² / q_lin(u)^n ≤ 196 (n - 2)^(n - 2) / (9 n^n)` for `n ≥ 3`
     via 2-term weighted AM-GM (`speedSq_div_speedWeightLin_pow_le`).
2. **§2 `Q_max = 10/7` Sliced Lemma R++ with `W_lo`/`u₀ = 1` Split:**
   - `rppGWLin`, `phiCellWLinQ`, `phiUpWLinQ`, `rppRadWLinQ`, `RppAllOKWLinQ`.
   - Pure-`ℕ` evaluator `rppPassTableFastWLinQ` and soundness `rppPassTableFastWLinQ_sound`.
   - Unconditional bridges to `TorusRpp.sum_leverageScore_projOff_subset_le` and
     `WeightedRounding.flagMargin`.
3. **§3 Two-Sided (`λ ≥ 0` and `λ < 0`) `H_W` Dual:**
   - `LinGridPt`, `checkBotGridOkLinPos`, `checkBotGridOkLinNeg` and soundness.
   - Concavity endpoint bound `W · D^{-(W - 7/10)} ≥ min(W_lo D^{-(W_lo - 7/10)}, W_hi D^{-(W_hi - 7/10)})`.
   - `direct_W_lin_pos_of_grid`, `direct_W_lin_neg_of_grid`,
     `schur_W_jensen_lin_pos_of_grid`, `schur_W_jensen_lin_neg_of_grid`.
   - Direct-W & Schur-W `SectionBoundHolds` bridges reusing `FlagGeometry.projected_covol_sq_eq_bordered`.
4. **§4 `Q_max = 10/7` Cell-Coupled `Dmax`, `PddWaste`, and `W`-Sliced Closure:**
   - `rankPrefPowNLin`, `t3wOkLinQ`, `checkDmaxWitnessCellRowLinQ`, `PddWitnessLin`,
     `checkPddWitnessRowLinQ`.
   - `prod_u_sq_div_q_W_le_cell_sharp_lin`, `prod_u_sq_div_q_W_le_cell_amgm_lin`,
     `log_prod_le_cell_sharp_lin`, `log_prod_le_cell_amgm_lin`.
   - `heavy_class_closed_Dmax_lin`, `heavy_class_closed_Pdd_lin`.
   - `checkWCoverLin`, `exists_mem_of_checkWCoverLin`, `WIntervalCellsLin`,
     `lonelyRunnerPosInt_of_wlin_tables`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.LinearMetricW

open scoped BigOperators Matrix
open LonelyRunner
open LonelyRunner.WeightedRounding
open LonelyRunner.TorusRpp
open LonelyRunner.FlagGeometry
open LonelyRunner.Staged
open LonelyRunner.PddWaste
open LonelyRunner.SchurShapeW

/-! ## §1  Linear Metric `q_lin(u) = 1 + (3/7)u`, Concavity, Jensen & Sharp `M_n` -/

section LinearMetricCore

/-- Linear speed weight `q_lin(u) = 1 + (3/7) u` (`Mix(.70, 1.0)`, `Q_max = 10/7`). -/
noncomputable def speedWeightLin (u : ℝ) : ℝ := 1 + (3 / 7 : ℝ) * u

/-- Exact rational counterpart of `speedWeightLin`. -/
def speedWeightLinQ (u : ℚ) : ℚ := 1 + (3 / 7 : ℚ) * u

/-- Linear-metric coordinate weight `w_lin(t) = t² / q_lin(t)`. -/
noncomputable def rppWLin (t : ℝ) : ℝ := t ^ 2 / speedWeightLin t

/-- Exact rational coordinate weight `w_lin(t) = t² / q_lin(t)`. -/
def rppWLinQ (t : ℚ) : ℚ := t ^ 2 / speedWeightLinQ t

/-- Total normalized weight `W_lin(u) = ∑ i, w_lin(u i)`. -/
noncomputable def totalWLin {n : ℕ} (u : Fin n → ℝ) : ℝ := ∑ i : Fin n, rppWLin (u i)

/-- Inverse of `w_lin` on `[0, 7/10]`: `t_lin(w) = (3w + √(9w² + 196w)) / 14`. -/
noncomputable def rppTLin (w : ℝ) : ℝ := (3 * w + Real.sqrt (9 * w ^ 2 + 196 * w)) / 14

/-- Concave reparametrization `q_lin(t_lin(w))` on `[0, 7/10]`. -/
noncomputable def rppQOfWLin (w : ℝ) : ℝ := speedWeightLin (rppTLin w)

/-- Tangent slope `dq/dw` at `t₀ > 0`. -/
noncomputable def qOfWLinSlope (t₀ : ℝ) : ℝ :=
  (3 / 7 : ℝ) * (1 + (3 / 7 : ℝ) * t₀) ^ 2 / (t₀ * (2 + (3 / 7 : ℝ) * t₀))

/-- Linear-metric parallel-class weight share `ρ_lin(C) = (∑_{i ∈ C} w_lin(u i)) / totalWLin u`. -/
noncomputable def classWeightShareLin {n : ℕ} (u : Fin n → ℝ) (C : Finset (Fin n)) : ℝ :=
  (∑ i ∈ C, rppWLin (u i)) / totalWLin u

theorem speedWeightLinQ_cast (u : ℚ) :
    ((speedWeightLinQ u : ℚ) : ℝ) = speedWeightLin (u : ℝ) := by
  unfold speedWeightLinQ speedWeightLin
  push_cast
  ring

theorem rppWLinQ_cast (u : ℚ) :
    ((rppWLinQ u : ℚ) : ℝ) = rppWLin (u : ℝ) := by
  unfold rppWLinQ rppWLin
  rw [Rat.cast_div, Rat.cast_pow, speedWeightLinQ_cast]

theorem speedWeightLin_pos {u : ℝ} (hu0 : 0 ≤ u) : 0 < speedWeightLin u := by
  unfold speedWeightLin; linarith

theorem one_le_speedWeightLin {u : ℝ} (hu0 : 0 ≤ u) : 1 ≤ speedWeightLin u := by
  unfold speedWeightLin; linarith

theorem speedWeightLin_le_qMax {u : ℝ} (hu1 : u ≤ 1) : speedWeightLin u ≤ 10 / 7 := by
  unfold speedWeightLin; linarith

theorem speedWeightLin_one : speedWeightLin 1 = 10 / 7 := by
  unfold speedWeightLin; norm_num

theorem speedWeightLin_mono {a b : ℝ} (hab : a ≤ b) :
    speedWeightLin a ≤ speedWeightLin b := by
  unfold speedWeightLin; linarith

/-- Key dominance: `q_lin(u) = 1 + (3/7)u ≤ 1 + 2u - u² = speedWeight(u)` on `[0, 1]`. -/
theorem speedWeightLin_le_speedWeight {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    speedWeightLin u ≤ WeightedRounding.speedWeight u := by
  unfold speedWeightLin WeightedRounding.speedWeight
  nlinarith

/-- Inherited 2-coordinate avoidance inequality for `q_lin(u)`:
since `q_lin(u) ≤ speedWeight(u)`, the weighted ellipsoid is strictly tighter than Allikvere's! -/
theorem two_coord_speedWeightLin_ineq {u_a u_b : ℝ}
    (ha0 : 0 < u_a) (ha1 : u_a ≤ 1) (hb0 : 0 < u_b) (hb1 : u_b ≤ 1) :
    u_a ^ 2 / speedWeightLin u_a + u_b ^ 2 / speedWeightLin u_b ≥
      u_a ^ 2 / WeightedRounding.speedWeight u_a + u_b ^ 2 / WeightedRounding.speedWeight u_b := by
  have ha := div_le_div_of_nonneg_left (sq_nonneg u_a)
    (speedWeightLin_pos ha0.le) (speedWeightLin_le_speedWeight ha0.le ha1)
  have hb := div_le_div_of_nonneg_left (sq_nonneg u_b)
    (speedWeightLin_pos hb0.le) (speedWeightLin_le_speedWeight hb0.le hb1)
  linarith

theorem rppWLin_zero : rppWLin 0 = 0 := by
  unfold rppWLin speedWeightLin; norm_num

theorem rppWLin_one : rppWLin 1 = 7 / 10 := by
  unfold rppWLin speedWeightLin; norm_num

theorem rppWLin_nonneg {t : ℝ} (ht0 : 0 ≤ t) : 0 ≤ rppWLin t :=
  div_nonneg (sq_nonneg t) (speedWeightLin_pos ht0).le

theorem rppWLin_pos {t : ℝ} (ht0 : 0 < t) : 0 < rppWLin t :=
  div_pos (sq_pos_of_pos ht0) (speedWeightLin_pos ht0.le)

theorem rppWLin_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) :
    rppWLin a ≤ rppWLin b := by
  have hb0 : 0 ≤ b := le_trans ha0 hab
  have hqa : 0 < speedWeightLin a := speedWeightLin_pos ha0
  have hqb : 0 < speedWeightLin b := speedWeightLin_pos hb0
  unfold rppWLin
  rw [div_le_div_iff₀ hqa hqb]
  unfold speedWeightLin
  have hdiff : b ^ 2 * (1 + 3 / 7 * a) - a ^ 2 * (1 + 3 / 7 * b) =
      (b - a) * (a + b + 3 / 7 * a * b) := by ring
  nlinarith [mul_nonneg ha0 hb0]

theorem rppWLin_strictMono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) :
    rppWLin a < rppWLin b := by
  have hb0 : 0 ≤ b := le_trans ha0 hab.le
  have hqa : 0 < speedWeightLin a := speedWeightLin_pos ha0
  have hqb : 0 < speedWeightLin b := speedWeightLin_pos hb0
  unfold rppWLin
  rw [div_lt_div_iff₀ hqa hqb]
  unfold speedWeightLin
  have hdiff : b ^ 2 * (1 + 3 / 7 * a) - a ^ 2 * (1 + 3 / 7 * b) =
      (b - a) * (a + b + 3 / 7 * a * b) := by ring
  have hpos : 0 < a + b + 3 / 7 * a * b := by nlinarith [mul_nonneg ha0 hb0]
  nlinarith

theorem rppWLin_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ rppWLin t ∧ rppWLin t ≤ 7 / 10 :=
  ⟨rppWLin_nonneg ht0, (rppWLin_mono ht0 ht1).trans_eq rppWLin_one⟩

theorem totalWLin_bounds {n : ℕ} {u : Fin n → ℝ}
    (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (k₀ : Fin n) (hk₀ : u k₀ = 1) :
    (7 / 10 : ℝ) ≤ totalWLin u ∧ totalWLin u ≤ (7 / 10 : ℝ) * (n : ℝ) := by
  constructor
  · have hsingle : rppWLin (u k₀) ≤ ∑ i : Fin n, rppWLin (u i) :=
      Finset.single_le_sum (fun i _ => rppWLin_nonneg (hu i).1.le) (Finset.mem_univ k₀)
    simpa [totalWLin, hk₀, rppWLin_one] using hsingle
  · calc totalWLin u = ∑ i : Fin n, rppWLin (u i) := rfl
      _ ≤ ∑ _i : Fin n, (7 / 10 : ℝ) :=
          Finset.sum_le_sum fun i _ => (rppWLin_bounds (hu i).1.le (hu i).2).2
      _ = (7 / 10 : ℝ) * (n : ℝ) := by simp [mul_comm]

theorem rppTLin_nonneg {w : ℝ} (hw0 : 0 ≤ w) : 0 ≤ rppTLin w := by
  unfold rppTLin
  have hsqrt : 0 ≤ Real.sqrt (9 * w ^ 2 + 196 * w) := Real.sqrt_nonneg _
  linarith

theorem rppTLin_pos {w : ℝ} (hw0 : 0 < w) : 0 < rppTLin w := by
  unfold rppTLin
  have hsqrt : 0 ≤ Real.sqrt (9 * w ^ 2 + 196 * w) := Real.sqrt_nonneg _
  linarith

theorem rppTLin_le_one {w : ℝ} (_hw0 : 0 ≤ w) (hw1 : w ≤ 7 / 10) : rppTLin w ≤ 1 := by
  unfold rppTLin
  have hsq : 9 * w ^ 2 + 196 * w ≤ (14 - 3 * w) ^ 2 := by nlinarith
  have h14 : 0 ≤ 14 - 3 * w := by linarith
  have hsqrt : Real.sqrt (9 * w ^ 2 + 196 * w) ≤ 14 - 3 * w :=
    (Real.sqrt_le_iff).mpr ⟨h14, hsq⟩
  linarith

theorem rppWLin_rppTLin {w : ℝ} (hw0 : 0 ≤ w) : rppWLin (rppTLin w) = w := by
  set t := rppTLin w
  have ht0 : 0 ≤ t := rppTLin_nonneg hw0
  have hq_pos : 0 < speedWeightLin t := speedWeightLin_pos ht0
  have hrad_nn : 0 ≤ 9 * w ^ 2 + 196 * w := by positivity
  have hsq : Real.sqrt (9 * w ^ 2 + 196 * w) ^ 2 = 9 * w ^ 2 + 196 * w :=
    Real.sq_sqrt hrad_nn
  have hquad : t ^ 2 = w * speedWeightLin t := by
    have ht_eq : 14 * t - 3 * w = Real.sqrt (9 * w ^ 2 + 196 * w) := by
      dsimp only [t, rppTLin]; ring
    have hsq2 : (14 * t - 3 * w) ^ 2 = 9 * w ^ 2 + 196 * w := by
      rw [ht_eq, hsq]
    unfold speedWeightLin
    linarith
  unfold rppWLin
  rw [hquad, mul_div_cancel_right₀ w hq_pos.ne']

theorem rppTLin_rppWLin {t : ℝ} (ht0 : 0 ≤ t) : rppTLin (rppWLin t) = t := by
  have hw0 : 0 ≤ rppWLin t := rppWLin_nonneg ht0
  have ht'0 : 0 ≤ rppTLin (rppWLin t) := rppTLin_nonneg hw0
  have heq : rppWLin (rppTLin (rppWLin t)) = rppWLin t := rppWLin_rppTLin hw0
  rcases lt_trichotomy (rppTLin (rppWLin t)) t with hlt | heq' | hgt
  · exact absurd heq (ne_of_lt (rppWLin_strictMono ht'0 hlt))
  · exact heq'
  · exact absurd heq (ne_of_gt (rppWLin_strictMono ht0 hgt))

theorem rppQOfWLin_rppWLin {t : ℝ} (ht0 : 0 ≤ t) :
    rppQOfWLin (rppWLin t) = speedWeightLin t := by
  unfold rppQOfWLin
  rw [rppTLin_rppWLin ht0]

theorem rppQOfWLin_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) :
    rppQOfWLin a ≤ rppQOfWLin b := by
  unfold rppQOfWLin rppTLin
  apply speedWeightLin_mono
  have hrad : 9 * a ^ 2 + 196 * a ≤ 9 * b ^ 2 + 196 * b := by nlinarith
  have hsqrt := Real.sqrt_le_sqrt hrad
  linarith

/-- **Exact Tangent Identity (Concavity of `q_lin(t_lin(w))`):**
For every `t₀ > 0` and `t ≥ 0`, the tangent line at `w_lin(t₀)` dominates `q_lin(t)` with exact
nonnegative quadratic residual `(3/7)(t - t₀)² / (t₀(2 + (3/7)t₀)(1 + (3/7)t))`. -/
theorem speedWeightLin_le_tangent {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 ≤ t) :
    speedWeightLin t ≤ speedWeightLin t₀ + qOfWLinSlope t₀ * (rppWLin t - rppWLin t₀) := by
  have hq0 : 0 < 1 + (3 / 7 : ℝ) * t₀ := by linarith
  have hq : 0 < 1 + (3 / 7 : ℝ) * t := by linarith
  have h2 : 0 < 2 + (3 / 7 : ℝ) * t₀ := by linarith
  have hid :
      speedWeightLin t₀ + qOfWLinSlope t₀ * (rppWLin t - rppWLin t₀) - speedWeightLin t =
        (3 / 7 : ℝ) * (t - t₀) ^ 2 / (t₀ * (2 + (3 / 7 : ℝ) * t₀) * (1 + (3 / 7 : ℝ) * t)) := by
    unfold rppWLin speedWeightLin qOfWLinSlope
    field_simp
    ring
  have hnn : 0 ≤ (3 / 7 : ℝ) * (t - t₀) ^ 2 /
      (t₀ * (2 + (3 / 7 : ℝ) * t₀) * (1 + (3 / 7 : ℝ) * t)) := by positivity
  linarith

/-- **Global Concavity of `rppQOfWLin` on `[0, 7/10]` (`rppQOfWLin_concaveOn`):**
Direct 10-line corollary of `speedWeightLin_le_tangent` at `w₀ = a * x + b * y`. -/
theorem rppQOfWLin_concaveOn : ConcaveOn ℝ (Set.Icc (0 : ℝ) (7 / 10)) rppQOfWLin := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  set w₀ : ℝ := a * x + b * y
  have hw₀_nn : 0 ≤ w₀ := by nlinarith [hx.1, hy.1]
  by_cases hw₀_zero : w₀ = 0
  · have hax : a * x = 0 := by nlinarith [hx.1, hy.1]
    have hby : b * y = 0 := by nlinarith [hx.1, hy.1]
    have hval : a * rppQOfWLin x + b * rppQOfWLin y = 1 := by
      have h1 : a * rppQOfWLin x = a * 1 := by
        rcases mul_eq_zero.mp hax with rfl | rfl
        · ring
        · unfold rppQOfWLin rppTLin speedWeightLin; norm_num
      have h2 : b * rppQOfWLin y = b * 1 := by
        rcases mul_eq_zero.mp hby with rfl | rfl
        · ring
        · unfold rppQOfWLin rppTLin speedWeightLin; norm_num
      linarith
    have h0 : rppQOfWLin w₀ = 1 := by
      rw [hw₀_zero]; unfold rppQOfWLin rppTLin speedWeightLin; norm_num
    simp only [smul_eq_mul]
    linarith
  · have hw₀_pos : 0 < w₀ := lt_of_le_of_ne hw₀_nn (Ne.symm hw₀_zero)
    set t₀ := rppTLin w₀
    have ht₀_pos : 0 < t₀ := rppTLin_pos hw₀_pos
    have hwx : rppWLin (rppTLin x) = x := rppWLin_rppTLin hx.1
    have hwy : rppWLin (rppTLin y) = y := rppWLin_rppTLin hy.1
    have hw0_eq : rppWLin t₀ = w₀ := rppWLin_rppTLin hw₀_nn
    have htx := speedWeightLin_le_tangent ht₀_pos (rppTLin_nonneg hx.1)
    have hty := speedWeightLin_le_tangent ht₀_pos (rppTLin_nonneg hy.1)
    rw [hwx, hw0_eq] at htx
    rw [hwy, hw0_eq] at hty
    simp only [smul_eq_mul, rppQOfWLin] at htx hty ⊢
    change a * speedWeightLin (rppTLin x) + b * speedWeightLin (rppTLin y) ≤ speedWeightLin t₀
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left htx ha) (mul_le_mul_of_nonneg_left hty hb)
    have hlin : a * (speedWeightLin t₀ + qOfWLinSlope t₀ * (x - w₀)) +
        b * (speedWeightLin t₀ + qOfWLinSlope t₀ * (y - w₀)) = speedWeightLin t₀ := by
      have : a * x + b * y = w₀ := rfl
      calc a * (speedWeightLin t₀ + qOfWLinSlope t₀ * (x - w₀)) +
            b * (speedWeightLin t₀ + qOfWLinSlope t₀ * (y - w₀))
          = (a + b) * speedWeightLin t₀ + qOfWLinSlope t₀ * ((a * x + b * y) - (a + b) * w₀) := by ring
        _ = 1 * speedWeightLin t₀ + qOfWLinSlope t₀ * (w₀ - 1 * w₀) := by rw [hab, this]
        _ = speedWeightLin t₀ := by ring
    linarith

/-- Jensen's inequality for `q_lin`: `∑_{i ∈ F} q_lin(u i) ≤ |F| · q_lin(t_lin((∑_{i ∈ F} w_lin(u i)) / |F|))`. -/
theorem sum_speedWeightLin_le_card_mul {ι : Type*} (F : Finset ι) (hF : F.Nonempty)
    (u : ι → ℝ) (hu : ∀ i ∈ F, 0 ≤ u i ∧ u i ≤ 1) :
    ∑ i ∈ F, speedWeightLin (u i) ≤
      (F.card : ℝ) * rppQOfWLin ((∑ i ∈ F, rppWLin (u i)) / (F.card : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hj := rppQOfWLin_concaveOn.le_map_sum
    (t := F) (w := fun _ => (1 : ℝ) / (F.card : ℝ)) (p := fun i => rppWLin (u i))
    (fun _ _ => by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, hcard_pos.ne'])
    (fun i hi => rppWLin_bounds (hu i hi).1 (hu i hi).2)
  have hlhs : ∑ i ∈ F, ((1 : ℝ) / (F.card : ℝ)) • rppQOfWLin (rppWLin (u i)) =
      (∑ i ∈ F, speedWeightLin (u i)) / (F.card : ℝ) := by
    simp only [smul_eq_mul, one_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [rppQOfWLin_rppWLin (hu i hi).1, inv_mul_eq_div]
  have hrhs : ∑ i ∈ F, ((1 : ℝ) / (F.card : ℝ)) • rppWLin (u i) =
      (∑ i ∈ F, rppWLin (u i)) / (F.card : ℝ) := by
    simp only [smul_eq_mul, one_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => inv_mul_eq_div _ _
  rw [hlhs, hrhs] at hj
  exact (div_le_iff₀ hcard_pos).mp hj |>.trans_eq (mul_comm _ _)

/-- **Global Convexity of `u²` in `w_lin(u)` (`sq_ge_jensen_tangent_lin`):**
Holds for ALL `u₀ ∈ [0, 1]` and ALL `u ≥ 0` (unlike Allikvere which needed `3 u₀² ≤ 1`!). -/
theorem sq_ge_jensen_tangent_lin {u₀ u : ℝ} (hu₀ : 0 ≤ u₀) (hu : 0 ≤ u) :
    (2 * (1 + (3 / 7 : ℝ) * u₀) ^ 2 / (2 + (3 / 7 : ℝ) * u₀)) * rppWLin u -
      (3 / 7 : ℝ) * u₀ ^ 3 / (2 + (3 / 7 : ℝ) * u₀) ≤ u ^ 2 := by
  have h2 : 0 < 2 + (3 / 7 : ℝ) * u₀ := by linarith
  have hq : 0 < 1 + (3 / 7 : ℝ) * u := by linarith
  have hid :
      u ^ 2 - ((2 * (1 + (3 / 7 : ℝ) * u₀) ^ 2 / (2 + (3 / 7 : ℝ) * u₀)) * rppWLin u -
        (3 / 7 : ℝ) * u₀ ^ 3 / (2 + (3 / 7 : ℝ) * u₀)) =
        (3 / 7 : ℝ) * (u - u₀) ^ 2 * ((2 + (3 / 7 : ℝ) * u₀) * u + u₀) /
          ((2 + (3 / 7 : ℝ) * u₀) * (1 + (3 / 7 : ℝ) * u)) := by
    unfold rppWLin speedWeightLin
    field_simp [h2.ne', hq.ne']
    ring
  have hnn : 0 ≤ (3 / 7 : ℝ) * (u - u₀) ^ 2 * ((2 + (3 / 7 : ℝ) * u₀) * u + u₀) /
      ((2 + (3 / 7 : ℝ) * u₀) * (1 + (3 / 7 : ℝ) * u)) := by positivity
  linarith

/-- **Exact Rational Sharp `M_n` Bound (`speedSq_div_speedWeightLin_pow_le`):**
For every `n ≥ 3` and `u ∈ (0, 1]`,
`u² / (1 + (3/7)u)^n ≤ 196 (n - 2)^(n - 2) / (9 n^n)` (8-line weighted AM-GM proof). -/
theorem speedSq_div_speedWeightLin_pow_le {n : ℕ} (hn : 3 ≤ n) {u : ℝ}
    (hu0 : 0 < u) (_hu1 : u ≤ 1) :
    u ^ 2 / (speedWeightLin u) ^ n ≤
      (196 : ℝ) * ((n : ℝ) - 2) ^ (n - 2) / (9 * (n : ℝ) ^ n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hq_pos : 0 < speedWeightLin u := speedWeightLin_pos hu0.le
  set w1 : ℝ := ((n : ℝ) - 2) / (n : ℝ)
  set w2 : ℝ := (2 : ℝ) / (n : ℝ)
  set a : ℝ := (n : ℝ) / ((n : ℝ) - 2)
  set b : ℝ := (n : ℝ) * (3 / 7 : ℝ) * u / 2
  have hw1 : 0 ≤ w1 := by positivity
  have hw2 : 0 ≤ w2 := by positivity
  have hw12 : w1 + w2 = 1 := by
    dsimp [w1, w2]; field_simp [hn_pos.ne']; ring
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha_pos.le hb_pos.le hw12
  have hrhs_eq : w1 * a + w2 * b = speedWeightLin u := by
    dsimp [w1, w2, a, b]; unfold speedWeightLin
    field_simp [hn_pos.ne', hn2_pos.ne']
  rw [hrhs_eq] at hamgm
  have hpow := pow_le_pow_left₀ (by positivity) hamgm n
  rw [mul_pow, ← Real.rpow_natCast (a ^ w1) n, ← Real.rpow_mul ha_pos.le,
      ← Real.rpow_natCast (b ^ w2) n, ← Real.rpow_mul hb_pos.le] at hpow
  have hwn1 : w1 * (n : ℝ) = ((n - 2 : ℕ) : ℝ) := by
    dsimp [w1]
    rw [div_mul_cancel₀ _ hn_pos.ne', Nat.cast_sub (by omega : 2 ≤ n)]
    norm_num
  have hwn2 : w2 * (n : ℝ) = (2 : ℝ) := by
    dsimp [w2]; exact div_mul_cancel₀ _ hn_pos.ne'
  rw [hwn1, hwn2, Real.rpow_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
  have hsimp : a ^ (n - 2) * b ^ 2 =
      (9 * (n : ℝ) ^ n) / (196 * ((n : ℝ) - 2) ^ (n - 2)) * u ^ 2 := by
    dsimp [a, b]
    rw [div_pow, div_pow, mul_pow, mul_pow]
    have hsplit : (n : ℝ) ^ (n - 2) * (n : ℝ) ^ 2 = (n : ℝ) ^ n := by
      rw [← pow_add]; congr 1; omega
    have hden_ne : ((n : ℝ) - 2) ^ (n - 2) ≠ 0 := (pow_pos hn2_pos _).ne'
    field_simp [hden_ne]
    nlinarith [hsplit]
  rw [hsimp] at hpow
  rw [div_le_div_iff₀ (pow_pos hq_pos n) (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 196 * ((n : ℝ) - 2) ^ (n - 2) by positivity)
  have hden_ne : (196 : ℝ) * ((n : ℝ) - 2) ^ (n - 2) ≠ 0 := by positivity
  have hcancel : (196 * ((n : ℝ) - 2) ^ (n - 2)) *
      ((9 * (n : ℝ) ^ n) / (196 * ((n : ℝ) - 2) ^ (n - 2)) * u ^ 2) =
      u ^ 2 * (9 * (n : ℝ) ^ n) := by
    field_simp [hden_ne]
  rw [hcancel] at hmul
  linarith

end LinearMetricCore

/-! ## §2  `Q_max = 10/7` Sliced Lemma R++ with `W_lo`/`u₀ = 1` Split & Pure-`ℕ` Checker -/

section RppWLinSlice

/-- Sliced trace-subtraction fraction for `q_lin(u)`: `wF / min W_hi (wF + (n - k) * (7/10))`. -/
noncomputable def rppGWLin (n k : ℕ) (W_hi wF : ℝ) : ℝ :=
  if W_hi ≤ 0 then 0
  else wF / min W_hi (wF + ((n : ℝ) - (k : ℝ)) * (7 / 10 : ℝ))

/-- Exact rational counterpart of `rppGWLin` (using `((n - k : ℕ) : ℚ)` so it agrees with `ℕ` subtraction). -/
def rppGWLinQ (n k : ℕ) (W_hi wF : ℚ) : ℚ :=
  if W_hi ≤ 0 then 0
  else wF / min W_hi (wF + ((n - k : ℕ) : ℚ) * (7 / 10 : ℚ))

theorem rppGWLinQ_cast {n k : ℕ} (hkn : k ≤ n) (W_hi wF : ℚ) :
    ((rppGWLinQ n k W_hi wF : ℚ) : ℝ) = rppGWLin n k (W_hi : ℝ) (wF : ℝ) := by
  unfold rppGWLinQ rppGWLin
  split_ifs with h1 h2 h2
  · simp
  · exfalso; exact h2 (by exact_mod_cast h1)
  · exfalso; exact h1 (by exact_mod_cast h2)
  · push_cast [Nat.cast_sub hkn]; rfl

theorem rppGWLin_mono_wF {n k : ℕ} (hkn : k < n) {W_hi a b : ℝ}
    (hW : 0 < W_hi) (ha0 : 0 ≤ a) (hab : a ≤ b) :
    rppGWLin n k W_hi a ≤ rppGWLin n k W_hi b := by
  unfold rppGWLin
  simp only [not_le.mpr hW, ↓reduceIte]
  have hnk : (0 : ℝ) < ((n : ℝ) - (k : ℝ)) * (7 / 10 : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  have hda : 0 < min W_hi (a + ((n : ℝ) - (k : ℝ)) * (7 / 10 : ℝ)) := lt_min hW (by linarith)
  have hdb : 0 < min W_hi (b + ((n : ℝ) - (k : ℝ)) * (7 / 10 : ℝ)) := lt_min hW (by linarith)
  rw [div_le_div_iff₀ hda hdb]
  by_cases h1 : W_hi ≤ a + ((n : ℝ) - (k : ℝ)) * (7 / 10 : ℝ)
  · have h2 : W_hi ≤ b + ((n : ℝ) - (k : ℝ)) * (7 / 10 : ℝ) := by linarith
    rw [min_eq_left h1, min_eq_left h2]
    nlinarith
  · push Not at h1
    rw [min_eq_right h1.le]
    by_cases h2 : W_hi ≤ b + ((n : ℝ) - (k : ℝ)) * (7 / 10 : ℝ)
    · rw [min_eq_left h2]
      have hsub : a * W_hi ≤ a * (b + ((n : ℝ) - (k : ℝ)) * (7 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 ha0
      nlinarith
    · push Not at h2
      rw [min_eq_right h2.le]
      nlinarith

/-- Lower bound on `wF / W` when `W ≤ W_hi`, `W ≤ wF + (n - k) * (7/10)`, and `wF_lo ≤ wF`. -/
theorem weightShareLin_ge_rppGWLin {n k : ℕ} (hkn : k < n) {W W_hi wF wF_lo : ℝ}
    (hW_pos : 0 < W) (hW_le : W ≤ W_hi)
    (hW_tail : W ≤ wF + ((n : ℝ) - (k : ℝ)) * (7 / 10 : ℝ))
    (hw0 : 0 ≤ wF_lo) (hw_le : wF_lo ≤ wF) :
    rppGWLin n k W_hi wF_lo ≤ wF / W := by
  have hWhi_pos : 0 < W_hi := lt_of_lt_of_le hW_pos hW_le
  have h1 := rppGWLin_mono_wF hkn hWhi_pos hw0 hw_le
  have h2 : rppGWLin n k W_hi wF ≤ wF / W := by
    unfold rppGWLin
    simp only [not_le.mpr hWhi_pos, ↓reduceIte]
    exact div_le_div_of_nonneg_left (le_trans hw0 hw_le) hW_pos (le_min hW_le hW_tail)
  exact h1.trans h2

/-- Case-A/B cell evaluation for `q_lin(u) = 1 + (3/7)u` (`M` uniform grid intervals on `[0, 1]`).
Returns the upper bound `qF_hi * (ρ - gW)` (or `qF_hi * j` when `isJPlus1 = true`) on a single cell,
returning `0` if the cell is infeasible on `[W_lo, W_hi]`. -/
def phiCellWLinQ (n k ρ j M : ℕ) (W_lo W_hi : ℚ) (isCaseA : Bool) (m : ℕ) : ℚ :=
  let a : ℚ := (m : ℚ) / (M : ℚ)
  let b : ℚ := ((m + 1 : ℕ) : ℚ) / (M : ℚ)
  let wa : ℚ := rppWLinQ a
  let wb : ℚ := rppWLinQ b
  let qb : ℚ := speedWeightLinQ b
  let wMax : ℚ := 7 / 10
  let qMax : ℚ := 10 / 7
  let nkW : ℚ := ((n - k : ℕ) : ℚ) * wMax
  if isCaseA then
    if k = 1 then
      if wMax ≤ W_hi ∧ W_lo ≤ (n : ℚ) * wMax then
        let gW := rppGWLinQ n 1 W_hi wMax
        if ρ = j + 1 then qMax * (j : ℚ) else qMax * ((ρ : ℚ) - gW)
      else 0
    else
      let wfa := wMax + ((k - 1 : ℕ) : ℚ) * wa
      let wfb := wMax + ((k - 1 : ℕ) : ℚ) * wb
      let qfb := qMax + ((k - 1 : ℕ) : ℚ) * qb
      if wfa ≤ W_hi ∧ W_lo ≤ wfb + nkW then
        let gW := rppGWLinQ n k W_hi wfa
        if ρ = j + 1 then qfb * (j : ℚ) else qfb * ((ρ : ℚ) - gW)
      else 0
  else
    let wfa := (k : ℚ) * wa
    let wfb := (k : ℚ) * wb
    let qfb := (k : ℚ) * qb
    if wfa + wMax ≤ W_hi ∧ W_lo ≤ wfb + nkW then
      let gW := rppGWLinQ n k W_hi wfa
      if ρ = j + 1 then qfb * (j : ℚ) else qfb * ((ρ : ℚ) - gW)
    else 0

/-- Maximum over all `m ∈ {0, ..., M - 1}` and both Case A (`k₀ ∈ F`) and Case B (`k₀ ∉ F`). -/
def phiUpWLinQ (n k ρ j M : ℕ) (W_lo W_hi : ℚ) : ℚ :=
  let maxA :=
    if k = 1 then phiCellWLinQ n 1 ρ j M W_lo W_hi true 0
    else (List.range M).foldl (fun acc m => max acc (phiCellWLinQ n k ρ j M W_lo W_hi true m)) 0
  let maxB :=
    (List.range M).foldl (fun acc m => max acc (phiCellWLinQ n k ρ j M W_lo W_hi false m)) 0
  max maxA maxB

/-- Exact rational `W`-sliced radical bound for `q_lin(u)` (`Q_max = 10/7`). -/
def rppRadWLinQ (n j k ρ M : ℕ) (W_lo W_hi : ℚ) : ℚ :=
  let cap : ℚ := (10 / 7 : ℚ) * (k : ℚ) * (min ρ j : ℚ)
  if k = n then cap
  else min cap (phiUpWLinQ n k ρ j M W_lo W_hi)

/-- `withinRppWLinQ`: `4 * R_Q² * rad ≤ (ρ - 2k/(n+1))²` and `2k ≤ ρ(n+1)`. -/
def withinRppWLinQ (Q n j k ρ a M : ℕ) (W_lo W_hi : ℚ) : Prop :=
  2 * k ≤ ρ * (n + 1) ∧
  4 * (Staged.RqQ Q n j a) ^ 2 * rppRadWLinQ n j k ρ M W_lo W_hi ≤
    ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2

/-- Full `W`-sliced (`[W_lo, W_hi]`) Lemma R++ certificate predicate for `q_lin(u) = 1 + (3/7)u`. -/
def RppAllOKWLinQ (Q ρmin n j s a M : ℕ) (W_lo W_hi : ℚ) : Prop :=
  0 < Q ∧ 0 < M ∧
  2 < Staged.denQ Q n j a ∧
  (∀ ρ : ℕ, ρmin ≤ ρ → ρ ≤ j - s + 1 →
    ∀ k : ℕ, 1 ≤ k → k + j + 2 ≤ n + ρ →
      withinRppWLinQ Q n j k ρ a M W_lo W_hi) ∧
  withinRppWLinQ Q n j (n - s) (j - s + 1) a M W_lo W_hi ∧
  (1 ≤ s → (10 / 7 : ℚ) * (Staged.RqQ Q n j a) ^ 2 ≤ (1 / 2 - 1 / ((n : ℚ) + 1)) ^ 2)

/-! ### Pure-`ℕ` Fast Checker for `RppAllOKWLinQ` (`rppPassTableFastWLinQ`) -/

/-- Exact rational cross-multiplied `ℚ` block checker on grid block `[lo, hi)` using pure `ℕ` arithmetic.
For `lo ≤ m` and `m + 1 ≤ hi`, monotonicity of `w_lin`, `q_lin`, and `rppGWLin` guarantees that if the
block `[lo, hi)` is infeasible or satisfies the cross-multiplied bound, then every leaf cell `m ∈ [lo, hi)`
satisfies `4 * R_Q² * phiCellWLinQ ... m ≤ (ρ - 2k/(n+1))²`. -/
def checkCellBlockWLin (n k ρ j M wlNum wlDen whNum whDen rNum dNum : ℕ)
    (isCaseA : Bool) (lo hi : ℕ) : Bool :=
  let n1 := n + 1
  let rhs1 := ρ * n1 - 2 * k
  let rhsSq := rhs1 * rhs1 * dNum * dNum
  let lhs0 := 4 * rNum * rNum
  let qDen := 7 * M
  let qaDen := 7 * M + 3 * lo
  let qbNum := 7 * M + 3 * hi
  let waNum := 7 * lo * lo
  let waDen := M * qaDen
  let wbNum := 7 * hi * hi
  let wbDen := M * qbNum
  let (feas, wfaNum, wfaDen, qfbNum, qfbDen) :=
    if isCaseA then
      if k == 1 then
        (decide (7 * whDen ≤ 10 * whNum ∧ 10 * wlNum ≤ 7 * n * wlDen),
          7, 10, 10, 7)
      else
        let wfaN := 7 * waDen + 10 * (k - 1) * waNum
        let wfaD := 10 * waDen
        let wfbN := 7 * wbDen + 10 * (k - 1) * wbNum
        let wfbD := 10 * wbDen
        let tbN := wfbN + 7 * (n - k) * wbDen
        let qfbN := 10 * M + (k - 1) * qbNum
        (decide (wfaN * whDen ≤ whNum * wfaD ∧ wlNum * wfbD ≤ tbN * wlDen),
          wfaN, wfaD, qfbN, qDen)
    else
      let wfaN := k * waNum
      let wfaD := waDen
      let wfaP := 10 * wfaN + 7 * wfaD
      let wfaPD := 10 * wfaD
      let tbN := 10 * k * wbNum + 7 * (n - k) * wbDen
      let tbD := 10 * wbDen
      (decide (wfaP * whDen ≤ whNum * wfaPD ∧ wlNum * tbD ≤ tbN * wlDen),
        wfaN, wfaD, k * qbNum, qDen)
  if !feas then true
  else if ρ == j + 1 then
    decide (lhs0 * qfbNum * j ≤ rhsSq * qfbDen)
  else
    let tailN := 10 * wfaNum + 7 * (n - k) * wfaDen
    let tailD := 10 * wfaDen
    let (denN, denD) :=
      if whNum * tailD ≤ tailN * whDen then (whNum, whDen) else (tailN, tailD)
    let gNum := wfaNum * denD
    let gDen := wfaDen * denN
    if ρ * gDen ≤ gNum then true
    else
      let diffN := ρ * gDen - gNum
      decide (lhs0 * qfbNum * diffN ≤ rhsSq * qfbDen * gDen)

/-- Dyadic coarse-to-fine pure-`ℕ` block verifier covering all leaves `m ∈ [lo, hi)`. -/
def checkCellDyadicWLin (n k ρ j M wlNum wlDen whNum whDen rNum dNum : ℕ)
    (isCaseA : Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if hi ≤ lo then true
    else if checkCellBlockWLin n k ρ j M wlNum wlDen whNum whDen rNum dNum isCaseA lo hi then true
    else if hi ≤ lo + 1 then false
    else
      let mid := (lo + hi) / 2
      checkCellDyadicWLin n k ρ j M wlNum wlDen whNum whDen rNum dNum isCaseA fuel lo mid &&
        checkCellDyadicWLin n k ρ j M wlNum wlDen whNum whDen rNum dNum isCaseA fuel mid hi

/-- Check one `(k, ρ)` pair via fast-path cap OR dyadic coarse-to-fine subdivision over `[0, M)`. -/
def checkWithinNatWLin (Q n j k ρ a M wlNum wlDen whNum whDen : ℕ) : Bool :=
  let rNum := Q * j + a
  let n1 := n + 1
  if 2 * k > ρ * n1 then false
  else if rNum + 2 * Q ≥ Q * n1 then false
  else
    let dNum := Q * n1 - rNum
    let rhs1 := ρ * n1 - 2 * k
    let rhsSq := rhs1 * rhs1 * dNum * dNum
    let lhs0 := 4 * rNum * rNum
    let rmin := min ρ j
    if lhs0 * 10 * k * rmin ≤ 7 * rhsSq then true
    else if k == n then false
    else
      let okA :=
        if k == 1 then
          checkCellBlockWLin n 1 ρ j M wlNum wlDen whNum whDen rNum dNum true 0 1
        else
          checkCellDyadicWLin n k ρ j M wlNum wlDen whNum whDen rNum dNum true 12 0 M
      if !okA then false
      else
        checkCellDyadicWLin n k ρ j M wlNum wlDen whNum whDen rNum dNum false 12 0 M

/-- Pure-`ℕ` checker for a single row `(n, j, s, a)` of `RppAllOKWLinQ`. -/
def rppAllOKWLinNat (Q ρmin n j s a M wlNum wlDen whNum whDen : ℕ) : Bool :=
  let rNum := Q * j + a
  let n1 := n + 1
  if Q == 0 || M == 0 || wlDen == 0 || whDen == 0 || whNum == 0 then false
  else if rNum + 2 * Q ≥ Q * n1 then false
  else
    let dNum := Q * n1 - rNum
    let okRho := (List.range (j - s + 2 - ρmin)).all fun dr =>
      let ρ := ρmin + dr
      let kHi := (n + ρ) - (j + 2)
      (List.range kHi).all fun dk =>
        let k := dk + 1
        if k + j + 2 ≤ n + ρ then
          checkWithinNatWLin Q n j k ρ a M wlNum wlDen whNum whDen
        else true
    let okEdge := checkWithinNatWLin Q n j (n - s) (j - s + 1) a M wlNum wlDen whNum whDen
    let okS :=
      if 1 ≤ s then
        decide (40 * rNum * rNum ≤ 7 * (n - 1) * (n - 1) * dNum * dNum)
      else true
    okRho && okEdge && okS

/-- `(s, a)`-compressed pure-`ℕ` auxiliary table checker: when `(n, j)` matches the previous anchor
`(pn, pj, ps, pa)` with `ps ≤ s` and `a ≤ pa`, all interior `(ρ, k)` pairs are inherited by monotonicity
and only the single edge pair `(n - s, j - s + 1)` and coloop check are verified. -/
def rppPassTableFastWLinQAux (Q ρmin M wlNum wlDen whNum whDen : ℕ) :
    Option (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | none, (n, j, s, a) :: rest =>
    rppAllOKWLinNat Q ρmin n j s a M wlNum wlDen whNum whDen &&
      rppPassTableFastWLinQAux Q ρmin M wlNum wlDen whNum whDen (some (n, j, s, a)) rest
  | some (pn, pj, ps, pa), (n, j, s, a) :: rest =>
    if n == pn && j == pj && ps ≤ s && a ≤ pa then
      let rNum := Q * j + a
      let n1 := n + 1
      if rNum + 2 * Q ≥ Q * n1 then false
      else
        let dNum := Q * n1 - rNum
        let okEdge := checkWithinNatWLin Q n j (n - s) (j - s + 1) a M wlNum wlDen whNum whDen
        let okS :=
          if 1 ≤ s then
            decide (40 * rNum * rNum ≤ 7 * (n - 1) * (n - 1) * dNum * dNum)
          else true
        okEdge && okS &&
          rppPassTableFastWLinQAux Q ρmin M wlNum wlDen whNum whDen (some (pn, pj, ps, pa)) rest
    else
      rppAllOKWLinNat Q ρmin n j s a M wlNum wlDen whNum whDen &&
        rppPassTableFastWLinQAux Q ρmin M wlNum wlDen whNum whDen (some (n, j, s, a)) rest

/-- Pure-`ℕ` dyadic + `(s, a)`-compressed table checker for `BudgetTablesWLin18..20.lean`. -/
def rppPassTableFastWLinQ (Q ρmin M wlNum wlDen whNum whDen : ℕ)
    (rows : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  rppPassTableFastWLinQAux Q ρmin M wlNum wlDen whNum whDen none rows

private theorem rQ_eq_nat_div {Q n j a : ℕ} (hQ : 0 < Q) (hden : Q * j + a + 2 * Q < Q * (n + 1)) :
    Staged.RqQ Q n j a =
      ((Q * j + a : ℕ) : ℚ) / (((n + 1 : ℕ) : ℚ) * ((Q * (n + 1) - (Q * j + a) : ℕ) : ℚ)) := by
  have hQ0 : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hden_pos : (0 : ℚ) < ((Q * (n + 1) - (Q * j + a) : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hsub : ((Q * (n + 1) - (Q * j + a) : ℕ) : ℚ) =
      (Q : ℚ) * ((n : ℚ) + 1) - ((Q : ℚ) * (j : ℚ) + (a : ℚ)) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hden_ne : (Q : ℚ) * ((n : ℚ) + 1) - ((Q : ℚ) * (j : ℚ) + (a : ℚ)) ≠ 0 := by
    rw [← hsub]; exact hden_pos.ne'
  unfold Staged.RqQ Staged.deltaqQ Staged.gq Staged.denQ
  rw [hsub]
  push_cast
  have hden_eq : (n : ℚ) + 1 - (j : ℚ) - (a : ℚ) / (Q : ℚ) =
      ((Q : ℚ) * ((n : ℚ) + 1) - ((Q : ℚ) * (j : ℚ) + (a : ℚ))) / (Q : ℚ) := by
    field_simp [hQ0]; ring
  rw [hden_eq]
  field_simp [hQ0, hden_ne]
  ring

private theorem denQ_gt_two_of_nat {Q n j a : ℕ} (hQ : 0 < Q)
    (hden : Q * j + a + 2 * Q < Q * (n + 1)) :
    (2 : ℚ) < Staged.denQ Q n j a := by
  unfold Staged.denQ
  have hQpos : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr hQ
  have hcast : ((Q * j + a + 2 * Q : ℕ) : ℚ) < ((Q * (n + 1) : ℕ) : ℚ) := by exact_mod_cast hden
  push_cast at hcast
  rw [lt_sub_iff_add_lt, lt_sub_iff_add_lt]
  have hdiv : ((j : ℚ) + (a : ℚ) / (Q : ℚ)) + 2 < (n : ℚ) + 1 := by
    have := (div_lt_div_iff_of_pos_right hQpos).mpr hcast
    field_simp [hQpos.ne'] at this ⊢
    linarith
  linarith

private theorem rppWLinQ_grid_eq (M m : ℕ) (hM : 0 < M) :
    rppWLinQ ((m : ℚ) / (M : ℚ)) =
      ((7 * m * m : ℕ) : ℚ) / ((M * (7 * M + 3 * m) : ℕ) : ℚ) := by
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hden0 : (7 * (M : ℚ) + 3 * (m : ℚ)) ≠ 0 := by positivity
  unfold rppWLinQ speedWeightLinQ
  push_cast
  field_simp [hM0, hden0]

private theorem speedWeightLinQ_grid_eq (M m : ℕ) (hM : 0 < M) :
    speedWeightLinQ ((m : ℚ) / (M : ℚ)) =
      ((7 * M + 3 * m : ℕ) : ℚ) / ((7 * M : ℕ) : ℚ) := by
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  unfold speedWeightLinQ
  push_cast
  field_simp [hM0]

private def phiBlockWLinQ (n k ρ j M : ℕ) (W_lo W_hi : ℚ) (isCaseA : Bool) (lo hi : ℕ) : ℚ :=
  let aQ : ℚ := (lo : ℚ) / (M : ℚ)
  let bQ : ℚ := (hi : ℚ) / (M : ℚ)
  let wa : ℚ := rppWLinQ aQ
  let wb : ℚ := rppWLinQ bQ
  let qb : ℚ := speedWeightLinQ bQ
  if isCaseA then
    if k = 1 then
      if (7 / 10 : ℚ) ≤ W_hi ∧ W_lo ≤ (n : ℚ) * (7 / 10 : ℚ) then
        if ρ = j + 1 then (10 / 7 : ℚ) * (j : ℚ)
        else (10 / 7 : ℚ) * ((ρ : ℚ) - rppGWLinQ n 1 W_hi (7 / 10 : ℚ))
      else 0
    else
      let wfa : ℚ := 7 / 10 + ((k - 1 : ℕ) : ℚ) * wa
      let wfb : ℚ := 7 / 10 + ((k - 1 : ℕ) : ℚ) * wb
      let qfb : ℚ := 10 / 7 + ((k - 1 : ℕ) : ℚ) * qb
      if wfa ≤ W_hi ∧ W_lo ≤ wfb + ((n - k : ℕ) : ℚ) * (7 / 10 : ℚ) then
        if ρ = j + 1 then qfb * (j : ℚ)
        else qfb * ((ρ : ℚ) - rppGWLinQ n k W_hi wfa)
      else 0
  else
    let wfa : ℚ := (k : ℚ) * wa
    let wfb : ℚ := (k : ℚ) * wb
    let qfb : ℚ := (k : ℚ) * qb
    if wfa + 7 / 10 ≤ W_hi ∧ W_lo ≤ wfb + ((n - k : ℕ) : ℚ) * (7 / 10 : ℚ) then
      if ρ = j + 1 then qfb * (j : ℚ)
      else qfb * ((ρ : ℚ) - rppGWLinQ n k W_hi wfa)
    else 0

private theorem rppWLinQ_mono_nat {a b : ℚ} (ha0 : 0 ≤ a) (hab : a ≤ b) :
    rppWLinQ a ≤ rppWLinQ b := by
  have hR := rppWLin_mono (a := (a : ℝ)) (b := (b : ℝ)) (by exact_mod_cast ha0) (by exact_mod_cast hab)
  rw [← rppWLinQ_cast, ← rppWLinQ_cast] at hR
  exact_mod_cast hR

private theorem speedWeightLinQ_mono_rat {a b : ℚ} (hab : a ≤ b) :
    speedWeightLinQ a ≤ speedWeightLinQ b := by
  unfold speedWeightLinQ; linarith

private theorem rppGWLinQ_mono_wF {n k : ℕ} (hkn : k < n) {W_hi a b : ℚ}
    (hW : 0 < W_hi) (ha0 : 0 ≤ a) (hab : a ≤ b) :
    rppGWLinQ n k W_hi a ≤ rppGWLinQ n k W_hi b := by
  have hR := rppGWLin_mono_wF hkn (W_hi := (W_hi : ℝ)) (a := (a : ℝ)) (b := (b : ℝ))
    (by exact_mod_cast hW) (by exact_mod_cast ha0) (by exact_mod_cast hab)
  rw [← rppGWLinQ_cast hkn.le, ← rppGWLinQ_cast hkn.le] at hR
  exact_mod_cast hR

private theorem phiCellWLinQ_le_phiBlockWLinQ {n k ρ j M lo hi m : ℕ}
    (hM : 0 < M) (hkn : k < n) {W_lo W_hi : ℚ} (hW : 0 < W_hi)
    (hlo : lo ≤ m) (hhi : m + 1 ≤ hi) (isCaseA : Bool) :
    phiCellWLinQ n k ρ j M W_lo W_hi isCaseA m ≤
      max 0 (phiBlockWLinQ n k ρ j M W_lo W_hi isCaseA lo hi) := by
  have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have hloQ : (lo : ℚ) / (M : ℚ) ≤ (m : ℚ) / (M : ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlo) hM_pos.le
  have hhiQ : ((m + 1 : ℕ) : ℚ) / (M : ℚ) ≤ (hi : ℚ) / (M : ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hhi) hM_pos.le
  have hwa_nn : (0 : ℚ) ≤ rppWLinQ ((lo : ℚ) / (M : ℚ)) := by
    unfold rppWLinQ speedWeightLinQ; positivity
  have hwa_le : rppWLinQ ((lo : ℚ) / (M : ℚ)) ≤ rppWLinQ ((m : ℚ) / (M : ℚ)) :=
    rppWLinQ_mono_nat (by positivity) hloQ
  have hwb_le : rppWLinQ (((m + 1 : ℕ) : ℚ) / (M : ℚ)) ≤ rppWLinQ ((hi : ℚ) / (M : ℚ)) :=
    rppWLinQ_mono_nat (by positivity) hhiQ
  have hqb_nn : (0 : ℚ) ≤ speedWeightLinQ (((m + 1 : ℕ) : ℚ) / (M : ℚ)) := by
    unfold speedWeightLinQ; positivity
  have hqb_le : speedWeightLinQ (((m + 1 : ℕ) : ℚ) / (M : ℚ)) ≤ speedWeightLinQ ((hi : ℚ) / (M : ℚ)) :=
    speedWeightLinQ_mono_rat hhiQ
  have hval_le : ∀ (q1 q2 w1 w2 : ℚ), 0 ≤ q1 → q1 ≤ q2 → 0 ≤ w1 → w1 ≤ w2 →
      (if ρ = j + 1 then q1 * (j : ℚ) else q1 * ((ρ : ℚ) - rppGWLinQ n k W_hi w2)) ≤
        max 0 (if ρ = j + 1 then q2 * (j : ℚ) else q2 * ((ρ : ℚ) - rppGWLinQ n k W_hi w1)) := by
    intro q1 q2 w1 w2 hq1 hq12 hw1 hw12
    by_cases hρj : ρ = j + 1
    · simp only [hρj, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_right hq12 (Nat.cast_nonneg j)).trans (le_max_right _ _)
    · simp only [hρj, ↓reduceIte]
      have hg := rppGWLinQ_mono_wF hkn hW hw1 hw12
      by_cases hd : (ρ : ℚ) - rppGWLinQ n k W_hi w2 ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos hq1 hd).trans (le_max_left _ _)
      · push Not at hd
        have hd1 : (ρ : ℚ) - rppGWLinQ n k W_hi w2 ≤ (ρ : ℚ) - rppGWLinQ n k W_hi w1 := by linarith
        exact (mul_le_mul hq12 hd1 hd.le (le_trans hq1 hq12)).trans (le_max_right _ _)
  unfold phiCellWLinQ phiBlockWLinQ
  cases isCaseA
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (k : ℚ) * rppWLinQ ((m : ℚ) / (M : ℚ)) + 7 / 10 ≤ W_hi ∧
        W_lo ≤ (k : ℚ) * rppWLinQ (((m + 1 : ℕ) : ℚ) / (M : ℚ)) + ((n - k : ℕ) : ℚ) * (7 / 10 : ℚ)
    · have h2 : (k : ℚ) * rppWLinQ ((lo : ℚ) / (M : ℚ)) + 7 / 10 ≤ W_hi ∧
          W_lo ≤ (k : ℚ) * rppWLinQ ((hi : ℚ) / (M : ℚ)) + ((n - k : ℕ) : ℚ) * (7 / 10 : ℚ) :=
        ⟨by nlinarith [Nat.cast_nonneg (α := ℚ) k], by nlinarith [Nat.cast_nonneg (α := ℚ) k]⟩
      simp only [h1, h2, and_self, ↓reduceIte]
      exact hval_le _ _ _ _ (by positivity) (mul_le_mul_of_nonneg_left hqb_le (Nat.cast_nonneg k))
        (by positivity) (mul_le_mul_of_nonneg_left hwa_le (Nat.cast_nonneg k))
    · simp only [h1, ↓reduceIte]
      exact le_max_left _ _
  · simp only [↓reduceIte]
    by_cases hk1 : k = 1
    · subst hk1; simp only [↓reduceIte]; exact le_max_right _ _
    · simp only [hk1, ↓reduceIte]
      by_cases h1 : (7 / 10 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWLinQ ((m : ℚ) / (M : ℚ)) ≤ W_hi ∧
          W_lo ≤ (7 / 10 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWLinQ (((m + 1 : ℕ) : ℚ) / (M : ℚ)) +
            ((n - k : ℕ) : ℚ) * (7 / 10 : ℚ)
      · have h2 : (7 / 10 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWLinQ ((lo : ℚ) / (M : ℚ)) ≤ W_hi ∧
            W_lo ≤ (7 / 10 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWLinQ ((hi : ℚ) / (M : ℚ)) +
              ((n - k : ℕ) : ℚ) * (7 / 10 : ℚ) :=
          ⟨by nlinarith [Nat.cast_nonneg (α := ℚ) (k - 1)],
            by nlinarith [Nat.cast_nonneg (α := ℚ) (k - 1)]⟩
        simp only [h1, h2, and_self, ↓reduceIte]
        exact hval_le _ _ _ _ (by positivity)
          (by nlinarith [Nat.cast_nonneg (α := ℚ) (k - 1)])
          (by positivity)
          (by nlinarith [Nat.cast_nonneg (α := ℚ) (k - 1)])
      · simp only [h1, ↓reduceIte]
        exact le_max_left _ _

private theorem checkCellBlockWLin_sound {Q n j k ρ a M wlNum wlDen whNum whDen lo hi : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hwlDen : 0 < wlDen) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum)
    (hkn : k < n) (hden : Q * j + a + 2 * Q < Q * (n + 1)) (h2k : 2 * k ≤ ρ * (n + 1))
    (isCaseA : Bool)
    (hchk : checkCellBlockWLin n k ρ j M wlNum wlDen whNum whDen
      (Q * j + a) (Q * (n + 1) - (Q * j + a)) isCaseA lo hi = true) :
    4 * (Staged.RqQ Q n j a) ^ 2 *
      max 0 (phiBlockWLinQ n k ρ j M ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) isCaseA lo hi) ≤
      ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := by
  suffices hraw : 4 * (Staged.RqQ Q n j a) ^ 2 *
      phiBlockWLinQ n k ρ j M ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) isCaseA lo hi ≤
      ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 by
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
    exact max_le (sq_nonneg _) hraw
  set W_lo : ℚ := (wlNum : ℚ) / (wlDen : ℚ)
  set W_hi : ℚ := (whNum : ℚ) / (whDen : ℚ)
  set rNum : ℕ := Q * j + a
  set dNum : ℕ := Q * (n + 1) - rNum
  have hdNum_pos : 0 < dNum := by omega
  have hW_hi_pos : (0 : ℚ) < W_hi := div_pos (Nat.cast_pos.mpr hwhPos) (Nat.cast_pos.mpr hwhDen)
  have hrQ_eq : Staged.RqQ Q n j a = (rNum : ℚ) / (((n + 1 : ℕ) : ℚ) * (dNum : ℚ)) :=
    rQ_eq_nat_div hQ hden
  have hrhs_eq : ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 =
      (((ρ * (n + 1) - 2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ)) ^ 2 := by
    have hn1_ne : ((n : ℚ) + 1) ≠ 0 := by positivity
    rw [Nat.cast_sub h2k]
    push_cast
    field_simp [hn1_ne]
  have hrhs_nn : (0 : ℚ) ≤ ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := sq_nonneg _
  have hwa : rppWLinQ ((lo : ℚ) / (M : ℚ)) = ((7 * lo * lo : ℕ) : ℚ) / ((M * (7 * M + 3 * lo) : ℕ) : ℚ) :=
    rppWLinQ_grid_eq M lo hM
  have hwb : rppWLinQ ((hi : ℚ) / (M : ℚ)) =
      ((7 * hi * hi : ℕ) : ℚ) / ((M * (7 * M + 3 * hi) : ℕ) : ℚ) :=
    rppWLinQ_grid_eq M hi hM
  have hqb : speedWeightLinQ ((hi : ℚ) / (M : ℚ)) =
      ((7 * M + 3 * hi : ℕ) : ℚ) / ((7 * M : ℕ) : ℚ) :=
    speedWeightLinQ_grid_eq M hi hM
  -- Helper: from cross-multiplied Nat inequality on `lhs0 * qfbN * mult ≤ rhsSq * qfbD * multD`
  -- deduce `4 * rQ^2 * ((qfbN / qfbD) * (mult / multD)) ≤ rhs^2`.
  have finish_rat : ∀ (qN qD mN mD : ℕ), 0 < qD → 0 < mD →
      (4 * rNum * rNum) * qN * mN ≤
        ((ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) * dNum * dNum) * qD * mD →
      4 * (Staged.RqQ Q n j a) ^ 2 * (((qN : ℚ) / (qD : ℚ)) * ((mN : ℚ) / (mD : ℚ))) ≤
        ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := by
    intro qN qD mN mD hqD hmD hnat
    rw [hrQ_eq, hrhs_eq]
    have hq : ((4 * rNum * rNum * qN * mN : ℕ) : ℚ) ≤
        (((ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) * dNum * dNum * qD * mD : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_right hq (sq_nonneg ((n + 1 : ℕ) : ℚ))
    have hden1 : (0 : ℚ) < (((n + 1 : ℕ) : ℚ) * (dNum : ℚ)) ^ 2 * (qD : ℚ) * (mD : ℚ) := by positivity
    have hden2 : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) ^ 2 := by positivity
    rw [div_pow, div_pow]
    have hrew : 4 * ((rNum : ℚ) ^ 2 / (((n + 1 : ℕ) : ℚ) * (dNum : ℚ)) ^ 2) *
          (((qN : ℚ) / (qD : ℚ)) * ((mN : ℚ) / (mD : ℚ))) =
        (4 * (rNum : ℚ) ^ 2 * (qN : ℚ) * (mN : ℚ)) /
          ((((n + 1 : ℕ) : ℚ) * (dNum : ℚ)) ^ 2 * (qD : ℚ) * (mD : ℚ)) := by ring
    rw [hrew, div_le_div_iff₀ hden1 hden2]
    have hL : 4 * (rNum : ℚ) ^ 2 * (qN : ℚ) * (mN : ℚ) * ((n + 1 : ℕ) : ℚ) ^ 2 =
        ((4 * rNum * rNum * qN * mN : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) ^ 2 := by
      push_cast; ring
    have hR : ((ρ * (n + 1) - 2 * k : ℕ) : ℚ) ^ 2 *
          ((((n + 1 : ℕ) : ℚ) * (dNum : ℚ)) ^ 2 * (qD : ℚ) * (mD : ℚ)) =
        (((ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) * dNum * dNum * qD * mD : ℕ) : ℚ) *
          ((n + 1 : ℕ) : ℚ) ^ 2 := by
      push_cast; ring
    rw [hL, hR]
    exact hmul
  -- Helper: from `checkCellNatWLin` branch when `(feas, wfaN, wfaD, qfbN, qfbD)` matches `phiCellWLinQ`
  have finish_branch : ∀ (wfaN wfaD qfbN qfbD : ℕ), 0 < wfaD → 0 < qfbD →
      (if (ρ == j + 1) = true then
        decide ((4 * rNum * rNum) * qfbN * j ≤
          ((ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) * dNum * dNum) * qfbD)
      else
        let tailN := 10 * wfaN + 7 * (n - k) * wfaD
        let tailD := 10 * wfaD
        let (denN, denD) :=
          if whNum * tailD ≤ tailN * whDen then (whNum, whDen) else (tailN, tailD)
        let gNum := wfaN * denD
        let gDen := wfaD * denN
        if ρ * gDen ≤ gNum then true
        else
          decide ((4 * rNum * rNum) * qfbN * (ρ * gDen - gNum) ≤
            ((ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) * dNum * dNum) * qfbD * gDen)) = true →
      4 * (Staged.RqQ Q n j a) ^ 2 *
        (if ρ = j + 1 then ((qfbN : ℚ) / (qfbD : ℚ)) * (j : ℚ)
         else ((qfbN : ℚ) / (qfbD : ℚ)) *
           ((ρ : ℚ) - rppGWLinQ n k W_hi ((wfaN : ℚ) / (wfaD : ℚ)))) ≤
        ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := by
    intro wfaN wfaD qfbN qfbD hwfaD hqfbD hb
    by_cases hρj : ρ = j + 1
    · simp only [hρj, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hb ⊢
      have h1 := finish_rat qfbN qfbD j 1 hqfbD one_pos (by simpa [hρj, mul_one] using hb)
      simpa [hρj] using h1
    · have hbeq : (ρ == j + 1) = false := beq_false_of_ne hρj
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hρj] at hb ⊢
      set tailN := 10 * wfaN + 7 * (n - k) * wfaD
      set tailD := 10 * wfaD
      have htailD_pos : 0 < tailD := by positivity
      have htailQ : ((wfaN : ℚ) / (wfaD : ℚ)) + ((n - k : ℕ) : ℚ) * (7 / 10 : ℚ) =
          (tailN : ℚ) / (tailD : ℚ) := by
        dsimp [tailN, tailD]
        have hw0 : (wfaD : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hwfaD.ne'
        push_cast
        field_simp [hw0]
      have hmin_eq : min W_hi (((wfaN : ℚ) / (wfaD : ℚ)) + ((n - k : ℕ) : ℚ) * (7 / 10 : ℚ)) =
          ((if whNum * tailD ≤ tailN * whDen then whNum else tailN : ℕ) : ℚ) /
            ((if whNum * tailD ≤ tailN * whDen then whDen else tailD : ℕ) : ℚ) := by
        rw [htailQ]
        by_cases hcmp : whNum * tailD ≤ tailN * whDen
        · simp only [hcmp, ↓reduceIte]
          apply min_eq_left
          dsimp [W_hi]
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hwhDen) (Nat.cast_pos.mpr htailD_pos)]
          exact_mod_cast hcmp
        · simp only [hcmp, ↓reduceIte]
          apply min_eq_right
          dsimp [W_hi]
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr htailD_pos) (Nat.cast_pos.mpr hwhDen)]
          have hlt : tailN * whDen < whNum * tailD := Nat.lt_of_not_ge hcmp
          exact_mod_cast hlt.le
      set denN := if whNum * tailD ≤ tailN * whDen then whNum else tailN
      set denD := if whNum * tailD ≤ tailN * whDen then whDen else tailD
      have hdenN_pos : 0 < denN := by
        dsimp [denN]
        split_ifs with hcmp
        · exact hwhPos
        · have hnk_pos : 0 < n - k := Nat.sub_pos_of_lt hkn
          have h7_pos : 0 < 7 * (n - k) * wfaD := by positivity
          dsimp [tailN]; omega
      have hdenD_pos : 0 < denD := by
        dsimp [denD]; split_ifs <;> assumption
      have hgW_eq : rppGWLinQ n k W_hi ((wfaN : ℚ) / (wfaD : ℚ)) =
          ((wfaN * denD : ℕ) : ℚ) / ((wfaD * denN : ℕ) : ℚ) := by
        unfold rppGWLinQ
        simp only [not_le.mpr hW_hi_pos, ↓reduceIte]
        rw [hmin_eq]
        have h1 : (wfaD : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hwfaD.ne'
        have h2 : (denN : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdenN_pos.ne'
        have h3 : (denD : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdenD_pos.ne'
        push_cast
        field_simp [h1, h2, h3]
      set gNum := wfaN * denD
      set gDen := wfaD * denN
      have hgDen_pos : 0 < gDen := Nat.mul_pos hwfaD hdenN_pos
      rw [hgW_eq]
      by_cases hneg : ρ * gDen ≤ gNum
      · have hdiff_le : (ρ : ℚ) - (gNum : ℚ) / (gDen : ℚ) ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ (Nat.cast_pos.mpr hgDen_pos)]
          exact_mod_cast hneg
        have hlhs_le : 4 * (Staged.RqQ Q n j a) ^ 2 *
            (((qfbN : ℚ) / (qfbD : ℚ)) * ((ρ : ℚ) - (gNum : ℚ) / (gDen : ℚ))) ≤ 0 := by
          have h1 : 0 ≤ 4 * (Staged.RqQ Q n j a) ^ 2 * ((qfbN : ℚ) / (qfbD : ℚ)) := by positivity
          have h2 : 4 * (Staged.RqQ Q n j a) ^ 2 *
              (((qfbN : ℚ) / (qfbD : ℚ)) * ((ρ : ℚ) - (gNum : ℚ) / (gDen : ℚ))) =
              (4 * (Staged.RqQ Q n j a) ^ 2 * ((qfbN : ℚ) / (qfbD : ℚ))) *
                ((ρ : ℚ) - (gNum : ℚ) / (gDen : ℚ)) := by ring
          rw [h2]
          exact mul_nonpos_of_nonneg_of_nonpos h1 hdiff_le
        exact hlhs_le.trans hrhs_nn
      · have hb' : (4 * rNum * rNum) * qfbN * (ρ * gDen - gNum) ≤
            ((ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) * dNum * dNum) * qfbD * gDen := by
          by_cases hcmp : whNum * tailD ≤ tailN * whDen
          · simp only [hcmp, ↓reduceIte] at hb
            have hdn : denN = whNum := by simp [denN, hcmp]
            have hdd : denD = whDen := by simp [denD, hcmp]
            have hneg' : ¬ ρ * (wfaD * whNum) ≤ wfaN * whDen := by simpa [gNum, gDen, hdn, hdd] using hneg
            simp only [hneg', ↓reduceIte, decide_eq_true_eq] at hb
            simpa [gNum, gDen, hdn, hdd] using hb
          · simp only [hcmp, ↓reduceIte] at hb
            have hdn : denN = tailN := by simp [denN, hcmp]
            have hdd : denD = tailD := by simp [denD, hcmp]
            have hneg' : ¬ ρ * (wfaD * tailN) ≤ wfaN * tailD := by simpa [gNum, gDen, hdn, hdd] using hneg
            simp only [hneg', ↓reduceIte, decide_eq_true_eq] at hb
            simpa [gNum, gDen, hdn, hdd] using hb
        have hdiff_eq : (ρ : ℚ) - (gNum : ℚ) / (gDen : ℚ) =
            ((ρ * gDen - gNum : ℕ) : ℚ) / (gDen : ℚ) := by
          have hle : gNum ≤ ρ * gDen := Nat.le_of_not_ge hneg
          rw [Nat.cast_sub hle]
          push_cast
          field_simp [(Nat.cast_pos.mpr hgDen_pos).ne']
        rw [hdiff_eq]
        exact finish_rat qfbN qfbD (ρ * gDen - gNum) gDen hqfbD hgDen_pos hb'
  -- Now dispatch Case A (k = 1, k ≠ 1) and Case B directly!
  unfold checkCellBlockWLin at hchk
  unfold phiBlockWLinQ
  dsimp only [rNum, dNum] at hchk ⊢
  cases isCaseA
  · -- Case B (`isCaseA = false`)
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk ⊢
    set waN := 7 * lo * lo
    set waD := M * (7 * M + 3 * lo)
    set wbN := 7 * hi * hi
    set wbD := M * (7 * M + 3 * hi)
    set qbN := 7 * M + 3 * hi
    have hwaD_pos : 0 < waD := by positivity
    have hwbD_pos : 0 < wbD := by positivity
    have hqD_pos : 0 < 7 * M := by positivity
    have hwfa_eq : (k : ℚ) * rppWLinQ ((lo : ℚ) / (M : ℚ)) = ((k * waN : ℕ) : ℚ) / (waD : ℚ) := by
      rw [hwa]; push_cast; ring
    have hwfb_eq : (k : ℚ) * rppWLinQ ((hi : ℚ) / (M : ℚ)) =
        ((k * wbN : ℕ) : ℚ) / (wbD : ℚ) := by
      rw [hwb]; push_cast; ring
    have hqfb_eq : (k : ℚ) * speedWeightLinQ ((hi : ℚ) / (M : ℚ)) =
        ((k * qbN : ℕ) : ℚ) / ((7 * M : ℕ) : ℚ) := by
      rw [hqb]; push_cast; ring
    have hfeas_iff :
        ((10 * (k * waN) + 7 * waD) * whDen ≤ whNum * (10 * waD) ∧
          wlNum * (10 * wbD) ≤ (10 * k * wbN + 7 * (n - k) * wbD) * wlDen) ↔
        ((k : ℚ) * rppWLinQ ((lo : ℚ) / (M : ℚ)) + 7 / 10 ≤ W_hi ∧
          W_lo ≤ (k : ℚ) * rppWLinQ ((hi : ℚ) / (M : ℚ)) + ((n - k : ℕ) : ℚ) * (7 / 10 : ℚ)) := by
      rw [hwfa_eq, hwfb_eq]
      dsimp [W_lo, W_hi]
      have hL1 : ((k * waN : ℕ) : ℚ) / (waD : ℚ) + 7 / 10 =
          ((10 * (k * waN) + 7 * waD : ℕ) : ℚ) / ((10 * waD : ℕ) : ℚ) := by
        push_cast; field_simp [(Nat.cast_pos.mpr hwaD_pos).ne']
      have hL2 : ((k * wbN : ℕ) : ℚ) / (wbD : ℚ) + ((n - k : ℕ) : ℚ) * (7 / 10 : ℚ) =
          ((10 * k * wbN + 7 * (n - k) * wbD : ℕ) : ℚ) / ((10 * wbD : ℕ) : ℚ) := by
        push_cast; field_simp [(Nat.cast_pos.mpr hwbD_pos).ne']
      rw [hL1, hL2, div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hwhDen),
          div_le_div_iff₀ (Nat.cast_pos.mpr hwlDen) (by positivity)]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      · intro ⟨h1, h2⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    by_cases hfeas :
        (k : ℚ) * rppWLinQ ((lo : ℚ) / (M : ℚ)) + 7 / 10 ≤ W_hi ∧
        W_lo ≤ (k : ℚ) * rppWLinQ ((hi : ℚ) / (M : ℚ)) + ((n - k : ℕ) : ℚ) * (7 / 10 : ℚ)
    · have hfnat := hfeas_iff.mpr hfeas
      simp only [hfeas]
      rw [hwfa_eq, hqfb_eq]
      have hchk' : (if (ρ == j + 1) = true then
          decide (4 * rNum * rNum * (k * qbN) * j ≤
            (ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) * dNum * dNum * (7 * M))
        else
          let tailN := 10 * (k * waN) + 7 * (n - k) * waD
          let tailD := 10 * waD
          let (denN, denD) :=
            if whNum * tailD ≤ tailN * whDen then (whNum, whDen) else (tailN, tailD)
          let gNum := (k * waN) * denD
          let gDen := waD * denN
          if ρ * gDen ≤ gNum then true
          else
            decide (4 * rNum * rNum * (k * qbN) * (ρ * gDen - gNum) ≤
              (ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) * dNum * dNum * (7 * M) * gDen)) = true := by
        simpa [waN, waD, wbN, wbD, qbN, hfnat.1, hfnat.2] using hchk
      exact finish_branch (k * waN) waD (k * qbN) (7 * M) hwaD_pos hqD_pos hchk'
    · simp only [hfeas, ↓reduceIte, mul_zero]; exact hrhs_nn
  · -- Case A (`isCaseA = true`)
    simp only [↓reduceIte] at hchk ⊢
    by_cases hk1 : k = 1
    · subst hk1
      simp only [beq_self_eq_true, ↓reduceIte] at hchk ⊢
      have hfeas_iff :
          (7 * whDen ≤ 10 * whNum ∧ 10 * wlNum ≤ 7 * n * wlDen) ↔
          ((7 / 10 : ℚ) ≤ W_hi ∧ W_lo ≤ (n : ℚ) * (7 / 10 : ℚ)) := by
        dsimp [W_lo, W_hi]
        have h1 : (7 / 10 : ℚ) ≤ (whNum : ℚ) / (whDen : ℚ) ↔ 7 * whDen ≤ 10 * whNum := by
          rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hwhDen)]
          constructor
          · intro h
            have h' : ((7 * whDen : ℕ) : ℚ) ≤ ((10 * whNum : ℕ) : ℚ) := by push_cast; linarith
            exact_mod_cast h'
          · intro h
            have h' : ((7 * whDen : ℕ) : ℚ) ≤ ((10 * whNum : ℕ) : ℚ) := by exact_mod_cast h
            push_cast at h'; linarith
        have h2 : (wlNum : ℚ) / (wlDen : ℚ) ≤ (n : ℚ) * (7 / 10 : ℚ) ↔ 10 * wlNum ≤ 7 * n * wlDen := by
          rw [show (n : ℚ) * (7 / 10 : ℚ) = ((7 * n : ℕ) : ℚ) / (10 : ℚ) by push_cast; ring,
              div_le_div_iff₀ (Nat.cast_pos.mpr hwlDen) (by norm_num)]
          constructor
          · intro h
            have h' : ((10 * wlNum : ℕ) : ℚ) ≤ ((7 * n * wlDen : ℕ) : ℚ) := by push_cast at h ⊢; linarith
            exact_mod_cast h'
          · intro h
            have h' : ((10 * wlNum : ℕ) : ℚ) ≤ ((7 * n * wlDen : ℕ) : ℚ) := by exact_mod_cast h
            push_cast at h' ⊢; linarith
        exact ⟨fun ⟨a, b⟩ => ⟨h1.mpr a, h2.mpr b⟩, fun ⟨a, b⟩ => ⟨h1.mp a, h2.mp b⟩⟩
      by_cases hfeas : (7 / 10 : ℚ) ≤ W_hi ∧ W_lo ≤ (n : ℚ) * (7 / 10 : ℚ)
      · have hfnat := hfeas_iff.mpr hfeas
        simp only [hfeas]
        have hchk' : (if (ρ == j + 1) = true then
            decide (4 * rNum * rNum * 10 * j ≤
              (ρ * (n + 1) - 2 * 1) * (ρ * (n + 1) - 2 * 1) * dNum * dNum * 7)
          else
            let tailN := 10 * 7 + 7 * (n - 1) * 10
            let tailD := 10 * 10
            let (denN, denD) :=
              if whNum * tailD ≤ tailN * whDen then (whNum, whDen) else (tailN, tailD)
            let gNum := 7 * denD
            let gDen := 10 * denN
            if ρ * gDen ≤ gNum then true
            else
              decide (4 * rNum * rNum * 10 * (ρ * gDen - gNum) ≤
                (ρ * (n + 1) - 2 * 1) * (ρ * (n + 1) - 2 * 1) * dNum * dNum * 7 * gDen)) = true := by
          simpa [hfnat.1, hfnat.2] using hchk
        have hfb := finish_branch 7 10 10 7 (by norm_num) (by norm_num) hchk'
        simpa using hfb
      · simp only [hfeas, ↓reduceIte, mul_zero]; exact hrhs_nn
    · have hk1b : (k == 1) = false := beq_false_of_ne hk1
      simp only [hk1, hk1b, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
      set waN := 7 * lo * lo
      set waD := M * (7 * M + 3 * lo)
      set wbN := 7 * hi * hi
      set wbD := M * (7 * M + 3 * hi)
      set qbN := 7 * M + 3 * hi
      set wfaN := 7 * waD + 10 * (k - 1) * waN
      set wfaD := 10 * waD
      set wfbN := 7 * wbD + 10 * (k - 1) * wbN
      set wfbD := 10 * wbD
      set tbN := wfbN + 7 * (n - k) * wbD
      set qfbN := 10 * M + (k - 1) * qbN
      have hwaD_pos : 0 < waD := by positivity
      have hwbD_pos : 0 < wbD := by positivity
      have hwfaD_pos : 0 < wfaD := by positivity
      have hwfbD_pos : 0 < wfbD := by positivity
      have hqD_pos : 0 < 7 * M := by positivity
      have hwfa_eq : (7 / 10 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWLinQ ((lo : ℚ) / (M : ℚ)) =
          (wfaN : ℚ) / (wfaD : ℚ) := by
        rw [hwa]; dsimp [wfaN, wfaD]; push_cast
        field_simp [(Nat.cast_pos.mpr hwaD_pos).ne']
      have htb_eq : (7 / 10 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWLinQ ((hi : ℚ) / (M : ℚ)) +
          ((n - k : ℕ) : ℚ) * (7 / 10 : ℚ) = (tbN : ℚ) / (wfbD : ℚ) := by
        rw [hwb]; dsimp [tbN, wfbN, wfbD]; push_cast
        field_simp [(Nat.cast_pos.mpr hwbD_pos).ne']
      have hqfb_eq : (10 / 7 : ℚ) + ((k - 1 : ℕ) : ℚ) * speedWeightLinQ ((hi : ℚ) / (M : ℚ)) =
          (qfbN : ℚ) / ((7 * M : ℕ) : ℚ) := by
        rw [hqb]; dsimp [qfbN]; push_cast
        field_simp [(Nat.cast_pos.mpr hM).ne']
      have hfeas_iff :
          (wfaN * whDen ≤ whNum * wfaD ∧ wlNum * wfbD ≤ tbN * wlDen) ↔
          ((7 / 10 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWLinQ ((lo : ℚ) / (M : ℚ)) ≤ W_hi ∧
            W_lo ≤ (7 / 10 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWLinQ ((hi : ℚ) / (M : ℚ)) +
              ((n - k : ℕ) : ℚ) * (7 / 10 : ℚ)) := by
        rw [hwfa_eq, htb_eq]
        dsimp [W_lo, W_hi]
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hwfaD_pos) (Nat.cast_pos.mpr hwhDen),
            div_le_div_iff₀ (Nat.cast_pos.mpr hwlDen) (Nat.cast_pos.mpr hwfbD_pos)]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        · intro ⟨h1, h2⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      by_cases hfeas :
          (7 / 10 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWLinQ ((lo : ℚ) / (M : ℚ)) ≤ W_hi ∧
          W_lo ≤ (7 / 10 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWLinQ ((hi : ℚ) / (M : ℚ)) +
            ((n - k : ℕ) : ℚ) * (7 / 10 : ℚ)
      · have hfnat := hfeas_iff.mpr hfeas
        simp only [hfeas]
        rw [hwfa_eq, hqfb_eq]
        have hchk' : (if (ρ == j + 1) = true then
            decide (4 * rNum * rNum * qfbN * j ≤
              (ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) * dNum * dNum * (7 * M))
          else
            let tailN := 10 * wfaN + 7 * (n - k) * wfaD
            let tailD := 10 * wfaD
            let (denN, denD) :=
              if whNum * tailD ≤ tailN * whDen then (whNum, whDen) else (tailN, tailD)
            let gNum := wfaN * denD
            let gDen := wfaD * denN
            if ρ * gDen ≤ gNum then true
            else
              decide (4 * rNum * rNum * qfbN * (ρ * gDen - gNum) ≤
                (ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) * dNum * dNum * (7 * M) * gDen)) = true := by
          simpa [waN, waD, wbN, wbD, qbN, wfaN, wfaD, wfbN, wfbD, tbN, qfbN, hfnat.1, hfnat.2] using hchk
        exact finish_branch wfaN wfaD qfbN (7 * M) hwfaD_pos hqD_pos hchk'
      · simp only [hfeas, ↓reduceIte, mul_zero]; exact hrhs_nn

private theorem checkCellDyadicWLin_sound {Q n j k ρ a M wlNum wlDen whNum whDen : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hwlDen : 0 < wlDen) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum)
    (hkn : k < n) (hden : Q * j + a + 2 * Q < Q * (n + 1)) (h2k : 2 * k ≤ ρ * (n + 1))
    (isCaseA : Bool) (fuel lo hi : ℕ)
    (hchk : checkCellDyadicWLin n k ρ j M wlNum wlDen whNum whDen
      (Q * j + a) (Q * (n + 1) - (Q * j + a)) isCaseA fuel lo hi = true) :
    ∀ m, lo ≤ m → m < hi →
      4 * (Staged.RqQ Q n j a) ^ 2 *
        phiCellWLinQ n k ρ j M ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) isCaseA m ≤
        ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := by
  have hWhi_pos : (0 : ℚ) < (whNum : ℚ) / (whDen : ℚ) :=
    div_pos (Nat.cast_pos.mpr hwhPos) (Nat.cast_pos.mpr hwhDen)
  revert hchk
  induction fuel generalizing lo hi with
  | zero => intro hchk; simp [checkCellDyadicWLin] at hchk
  | succ fuel ih =>
    intro hchk m hlo hm_hi
    unfold checkCellDyadicWLin at hchk
    have hnot : ¬ hi ≤ lo := by omega
    simp only [hnot, ↓reduceIte] at hchk
    by_cases hblk : checkCellBlockWLin n k ρ j M wlNum wlDen whNum whDen
        (Q * j + a) (Q * (n + 1) - (Q * j + a)) isCaseA lo hi = true
    · have hb := checkCellBlockWLin_sound hQ hM hwlDen hwhDen hwhPos hkn hden h2k isCaseA hblk
      have hcell := phiCellWLinQ_le_phiBlockWLinQ (ρ := ρ) (j := j) (hi := hi) (W_lo := (wlNum : ℚ) / (wlDen : ℚ))
        hM hkn hWhi_pos hlo (by omega) isCaseA
      exact (mul_le_mul_of_nonneg_left hcell (by positivity)).trans hb
    · have hblk_f : checkCellBlockWLin n k ρ j M wlNum wlDen whNum whDen
          (Q * j + a) (Q * (n + 1) - (Q * j + a)) isCaseA lo hi = false := Bool.eq_false_iff.mpr hblk
      simp only [hblk_f, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hunit : hi ≤ lo + 1
      · simp only [hunit, ↓reduceIte] at hchk; cases hchk
      · simp only [hunit, ↓reduceIte, Bool.and_eq_true] at hchk
        set mid := (lo + hi) / 2
        by_cases hlt : m < mid
        · exact ih lo mid hchk.1 m hlo hlt
        · exact ih mid hi hchk.2 m (Nat.le_of_not_lt hlt) hm_hi

private theorem foldl_max_le {α : Type*} (l : List α) (f : α → ℚ) (init B : ℚ)
    (hinit : init ≤ B) (hmem : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun acc x => max acc (f x)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (max init (f x)) (max_le hinit (hmem x List.mem_cons_self))
      (fun y hy => hmem y (List.mem_cons_of_mem x hy))

private theorem checkWithinNatWLin_sound {Q n j k ρ a M wlNum wlDen whNum whDen : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hwlDen : 0 < wlDen) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum)
    (hkn_le : k ≤ n)
    (hchk : checkWithinNatWLin Q n j k ρ a M wlNum wlDen whNum whDen = true) :
    withinRppWLinQ Q n j k ρ a M ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) := by
  unfold checkWithinNatWLin at hchk
  set rNum := Q * j + a
  set n1 := n + 1
  by_cases h2k : 2 * k > ρ * n1
  · simp [n1, h2k] at hchk
  · have h2k_le : 2 * k ≤ ρ * (n + 1) := Nat.le_of_not_lt h2k
    by_cases hden : rNum + 2 * Q ≥ Q * n1
    · simp [rNum, n1, h2k, hden] at hchk
    · have hden_lt : Q * j + a + 2 * Q < Q * (n + 1) := Nat.lt_of_not_ge hden
      simp only [h2k, hden, ↓reduceIte] at hchk
      refine ⟨h2k_le, ?_⟩
      set dNum := Q * n1 - rNum
      set rhs1 := ρ * n1 - 2 * k
      set rhsSq := rhs1 * rhs1 * dNum * dNum
      set lhs0 := 4 * rNum * rNum
      set rmin := min ρ j
      have hdNum_pos : 0 < dNum := by omega
      have hrQ_eq := rQ_eq_nat_div hQ hden_lt
      have hrhs_eq : ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 =
          (((ρ * (n + 1) - 2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ)) ^ 2 := by
        have hn1_ne : ((n : ℚ) + 1) ≠ 0 := by positivity
        rw [Nat.cast_sub h2k_le]; push_cast; field_simp [hn1_ne]
      have hcap_le : lhs0 * 10 * k * rmin ≤ 7 * rhsSq →
          4 * (Staged.RqQ Q n j a) ^ 2 * ((10 / 7 : ℚ) * (k : ℚ) * (min ρ j : ℚ)) ≤
            ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := by
        intro h
        rw [hrQ_eq, hrhs_eq]
        dsimp [lhs0, rhsSq, rhs1, dNum, n1, rNum, rmin] at h
        have h1 : 4 * ((Q * j + a : ℕ) / (((n + 1 : ℕ) : ℚ) * ((Q * (n + 1) - (Q * j + a) : ℕ) : ℚ))) ^ 2 *
            ((10 / 7 : ℚ) * (k : ℚ) * ((min ρ j : ℕ) : ℚ)) =
            ((4 * (Q * j + a) * (Q * j + a) * 10 * k * min ρ j : ℕ) : ℚ) /
              (7 * (((n + 1 : ℕ) : ℚ) ^ 2 *
                ((Q * (n + 1) - (Q * j + a) : ℕ) : ℚ) ^ 2)) := by
          push_cast; field_simp
        rw [show (min ρ j : ℚ) = ((min ρ j : ℕ) : ℚ) by exact (Nat.cast_min ρ j).symm,
            h1, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hq : ((4 * (Q * j + a) * (Q * j + a) * 10 * k * min ρ j : ℕ) : ℚ) ≤
            ((7 * ((ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) *
              (Q * (n + 1) - (Q * j + a)) * (Q * (n + 1) - (Q * j + a))) : ℕ) : ℚ) := by
          exact_mod_cast h
        have hmul := mul_le_mul_of_nonneg_right hq (sq_nonneg ((n + 1 : ℕ) : ℚ))
        have hR_eq : ((ρ * (n + 1) - 2 * k : ℕ) : ℚ) ^ 2 *
              (7 * (((n + 1 : ℕ) : ℚ) ^ 2 * ((Q * (n + 1) - (Q * j + a) : ℕ) : ℚ) ^ 2)) =
            ((7 * ((ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) *
              (Q * (n + 1) - (Q * j + a)) * (Q * (n + 1) - (Q * j + a))) : ℕ) : ℚ) *
              ((n + 1 : ℕ) : ℚ) ^ 2 := by
          push_cast; ring
        rw [hR_eq]
        exact hmul
      by_cases hfast : lhs0 * 10 * k * rmin ≤ 7 * rhsSq
      · have hc := hcap_le hfast
        unfold rppRadWLinQ
        split_ifs
        · exact hc
        · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans hc
      · simp only [hfast, ↓reduceIte] at hchk
        by_cases hkn : k = n
        · simp [hkn] at hchk
        · have hknb : (k == n) = false := beq_false_of_ne hkn
          simp only [hknb, Bool.false_eq_true, ↓reduceIte] at hchk
          set okA := if (k == 1) = true then
            checkCellBlockWLin n 1 ρ j M wlNum wlDen whNum whDen rNum dNum true 0 1
          else checkCellDyadicWLin n k ρ j M wlNum wlDen whNum whDen rNum dNum true 12 0 M
          have hokA : okA = true := by
            by_contra h0
            have h0' : okA = false := Bool.eq_false_iff.mpr h0
            simp [okA, h0'] at hchk
          have hokB : checkCellDyadicWLin n k ρ j M wlNum wlDen whNum whDen rNum dNum false 12 0 M = true := by
            simpa [okA, hokA] using hchk
          unfold rppRadWLinQ
          simp only [hkn, ↓reduceIte]
          refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
          set W_lo : ℚ := (wlNum : ℚ) / (wlDen : ℚ)
          set W_hi : ℚ := (whNum : ℚ) / (whDen : ℚ)
          set R_sq : ℚ := 4 * (Staged.RqQ Q n j a) ^ 2
          set RHS : ℚ := ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2
          by_cases hR0 : R_sq = 0
          · rw [hR0, zero_mul]; exact sq_nonneg _
          · have hR_pos : 0 < R_sq := lt_of_le_of_ne (by positivity) (Ne.symm hR0)
            rw [mul_comm R_sq, ← le_div_iff₀ hR_pos]
            unfold phiUpWLinQ
            apply max_le
            · by_cases hk1 : k = 1
              · subst hk1
                simp only [↓reduceIte]
                simp only [okA, beq_self_eq_true, ↓reduceIte] at hokA
                have hWhi_pos : (0 : ℚ) < W_hi := div_pos (Nat.cast_pos.mpr hwhPos) (Nat.cast_pos.mpr hwhDen)
                have hb := checkCellBlockWLin_sound hQ hM hwlDen hwhDen hwhPos (by omega) hden_lt h2k_le true hokA
                have hcell := phiCellWLinQ_le_phiBlockWLinQ (ρ := ρ) (j := j) (W_lo := W_lo)
                  hM (by omega : 1 < n) hWhi_pos (le_refl 0) (le_refl 1) true
                have hc := (mul_le_mul_of_nonneg_left hcell (by positivity)).trans hb
                exact (le_div_iff₀ hR_pos).mpr (by simpa [R_sq, RHS, mul_comm] using hc)
              · simp only [hk1, ↓reduceIte]
                have hk1b : (k == 1) = false := beq_false_of_ne hk1
                simp only [okA, hk1b, Bool.false_eq_true, ↓reduceIte] at hokA
                refine foldl_max_le (List.range M) _ 0 (RHS / R_sq) (by positivity) fun m hm => ?_
                have hc := checkCellDyadicWLin_sound hQ hM hwlDen hwhDen hwhPos (by omega) hden_lt h2k_le true 12 0 M hokA m (Nat.zero_le m) (List.mem_range.mp hm)
                exact (le_div_iff₀ hR_pos).mpr (by simpa [R_sq, RHS, mul_comm] using hc)
            · refine foldl_max_le (List.range M) _ 0 (RHS / R_sq) (by positivity) fun m hm => ?_
              have hc := checkCellDyadicWLin_sound hQ hM hwlDen hwhDen hwhPos (by omega) hden_lt h2k_le false 12 0 M hokB m (Nat.zero_le m) (List.mem_range.mp hm)
              exact (le_div_iff₀ hR_pos).mpr (by simpa [R_sq, RHS, mul_comm] using hc)

private theorem withinRppWLinQ_mono_a {Q n j k ρ a₁ a₂ M : ℕ} {W_lo W_hi : ℚ}
    (hQ : 0 < Q) (hden2 : 2 < Staged.denQ Q n j a₂) (ha : a₁ ≤ a₂)
    (hw : withinRppWLinQ Q n j k ρ a₂ M W_lo W_hi) :
    withinRppWLinQ Q n j k ρ a₁ M W_lo W_hi := by
  refine ⟨hw.1, ?_⟩
  have hQ_pos : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr hQ
  have hden_ge : Staged.denQ Q n j a₂ ≤ Staged.denQ Q n j a₁ := by
    unfold Staged.denQ
    have : (a₁ : ℚ) / (Q : ℚ) ≤ (a₂ : ℚ) / (Q : ℚ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast ha) hQ_pos.le
    linarith
  have hden2_pos : 0 < Staged.denQ Q n j a₂ := by linarith
  have hden1_pos : 0 < Staged.denQ Q n j a₁ := lt_of_lt_of_le hden2_pos hden_ge
  have hR_le : Staged.RqQ Q n j a₁ ≤ Staged.RqQ Q n j a₂ := by
    unfold Staged.RqQ Staged.deltaqQ
    have : 1 / Staged.denQ Q n j a₁ ≤ 1 / Staged.denQ Q n j a₂ :=
      one_div_le_one_div_of_le hden2_pos hden_ge
    linarith
  have hR1_nn : 0 ≤ Staged.RqQ Q n j a₁ := by
    unfold Staged.RqQ Staged.deltaqQ Staged.gq Staged.denQ
    have hle : (n : ℚ) + 1 - (j : ℚ) - (a₁ : ℚ) / (Q : ℚ) ≤ (n : ℚ) + 1 := by
      have : (0 : ℚ) ≤ (j : ℚ) + (a₁ : ℚ) / (Q : ℚ) := by positivity
      linarith
    have := one_div_le_one_div_of_le hden1_pos hle
    unfold Staged.denQ at this
    linarith
  have hRsq : (Staged.RqQ Q n j a₁) ^ 2 ≤ (Staged.RqQ Q n j a₂) ^ 2 :=
    pow_le_pow_left₀ hR1_nn hR_le 2
  have hrad_nn : 0 ≤ rppRadWLinQ n j k ρ M W_lo W_hi := by
    unfold rppRadWLinQ
    split_ifs
    · positivity
    · refine le_min (by positivity) ?_
      unfold phiUpWLinQ
      exact le_trans (by
        have hmono : ∀ (l : List ℕ) (acc : ℚ), acc ≤ l.foldl (fun x y => max x (phiCellWLinQ n k ρ j M W_lo W_hi false y)) acc := by
          intro l; induction l with
          | nil => intro acc; exact le_rfl
          | cons x xs ih => intro acc; simp only [List.foldl_cons]; exact (le_max_left acc _).trans (ih _)
        exact hmono (List.range M) 0) (le_max_right _ _)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRsq (by norm_num)) hrad_nn).trans hw.2

private theorem coloop_ok_of_nat {Q n j a : ℕ} (hQ : 0 < Q)
    (hden_lt : Q * j + a + 2 * Q < Q * (n + 1))
    (hokS : 40 * (Q * j + a) * (Q * j + a) ≤
      7 * (n - 1) * (n - 1) * (Q * (n + 1) - (Q * j + a)) * (Q * (n + 1) - (Q * j + a))) :
    (10 / 7 : ℚ) * (Staged.RqQ Q n j a) ^ 2 ≤ (1 / 2 - 1 / ((n : ℚ) + 1)) ^ 2 := by
  rw [rQ_eq_nat_div hQ hden_lt]
  have hn_ge1 : 1 ≤ n := by nlinarith
  have hsub1 : (1 / 2 : ℚ) - 1 / ((n : ℚ) + 1) = ((n - 1 : ℕ) : ℚ) / (2 * ((n + 1 : ℕ) : ℚ)) := by
    rw [Nat.cast_sub hn_ge1]; push_cast; field_simp; ring
  rw [hsub1, div_pow, div_pow]
  set rN := Q * j + a
  set dN := Q * (n + 1) - rN
  have hdN_pos : 0 < dN := by omega
  have hq : ((40 * rN * rN : ℕ) : ℚ) ≤ ((7 * (n - 1) * (n - 1) * dN * dN : ℕ) : ℚ) := by
    exact_mod_cast hokS
  push_cast at hq
  have hden1 : (0 : ℚ) < 7 * (((n + 1 : ℕ) : ℚ) * (dN : ℚ)) ^ 2 := by positivity
  have hden2 : (0 : ℚ) < (2 * ((n + 1 : ℕ) : ℚ)) ^ 2 := by positivity
  rw [show (10 / 7 : ℚ) * ((rN : ℚ) ^ 2 / (((n + 1 : ℕ) : ℚ) * (dN : ℚ)) ^ 2) =
      (10 * (rN : ℚ) ^ 2) / (7 * (((n + 1 : ℕ) : ℚ) * (dN : ℚ)) ^ 2) by ring,
      div_le_div_iff₀ hden1 hden2]
  nlinarith [sq_nonneg ((n + 1 : ℕ) : ℚ)]

private theorem rppAllOKWLinNat_sound {Q ρmin n j s a M wlNum wlDen whNum whDen : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hwlDen : 0 < wlDen) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum)
    (hr : rppAllOKWLinNat Q ρmin n j s a M wlNum wlDen whNum whDen = true) :
    RppAllOKWLinQ Q ρmin n j s a M ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) := by
  unfold rppAllOKWLinNat at hr
  have hguards : (Q == 0 || M == 0 || wlDen == 0 || whDen == 0 || whNum == 0) = false := by
    have h1 : (Q == 0) = false := beq_false_of_ne hQ.ne'
    have h2 : (M == 0) = false := beq_false_of_ne hM.ne'
    have h3 : (wlDen == 0) = false := beq_false_of_ne hwlDen.ne'
    have h4 : (whDen == 0) = false := beq_false_of_ne hwhDen.ne'
    have h5 : (whNum == 0) = false := beq_false_of_ne hwhPos.ne'
    simp [h1, h2, h3, h4, h5]
  simp only [hguards, Bool.false_eq_true, ↓reduceIte] at hr
  by_cases hden : Q * j + a + 2 * Q ≥ Q * (n + 1)
  · simp [hden] at hr
  · have hden_lt : Q * j + a + 2 * Q < Q * (n + 1) := Nat.lt_of_not_ge hden
    simp only [hden, ↓reduceIte, Bool.and_eq_true] at hr
    rcases hr with ⟨⟨hokRho, hokEdge⟩, hokS⟩
    refine ⟨hQ, hM, denQ_gt_two_of_nat hQ hden_lt, ?_, ?_, ?_⟩
    · intro ρ hρlo hρhi k hk1 hkj
      rw [List.all_eq_true] at hokRho
      have hdr_mem : ρ - ρmin ∈ List.range (j - s + 2 - ρmin) := List.mem_range.mpr (by omega)
      have hρ_row := hokRho (ρ - ρmin) hdr_mem
      rw [List.all_eq_true] at hρ_row
      have hρ_eq : ρmin + (ρ - ρmin) = ρ := by omega
      have hdk_mem : k - 1 ∈ List.range (n + (ρmin + (ρ - ρmin)) - (j + 2)) :=
        List.mem_range.mpr (by omega)
      have hk_row := hρ_row (k - 1) hdk_mem
      have hk_eq : k - 1 + 1 = k := by omega
      simp only [hρ_eq, hk_eq, hkj, ↓reduceIte] at hk_row
      exact checkWithinNatWLin_sound hQ hM hwlDen hwhDen hwhPos (by omega) hk_row
    · exact checkWithinNatWLin_sound hQ hM hwlDen hwhDen hwhPos (Nat.sub_le n s) hokEdge
    · intro hs1
      simp only [hs1, ↓reduceIte, decide_eq_true_eq] at hokS
      exact coloop_ok_of_nat hQ hden_lt hokS

private theorem rppPassTableFastWLinQAux_sound (Q ρmin M wlNum wlDen whNum whDen : ℕ)
    (hQ : 0 < Q) (hM : 0 < M) (hwlDen : 0 < wlDen) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum) :
    ∀ (prev : Option (ℕ × ℕ × ℕ × ℕ)) (rows : List (ℕ × ℕ × ℕ × ℕ)),
      (∀ p, prev = some p → RppAllOKWLinQ Q ρmin p.1 p.2.1 p.2.2.1 p.2.2.2 M
        ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ))) →
      rppPassTableFastWLinQAux Q ρmin M wlNum wlDen whNum whDen prev rows = true →
      ∀ e ∈ rows, RppAllOKWLinQ Q ρmin e.1 e.2.1 e.2.2.1 e.2.2.2 M
        ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) := by
  intro prev rows
  induction rows generalizing prev with
  | nil => intro _ _ e he; cases he
  | cons row rest ih =>
    rcases row with ⟨n, j, s, a⟩
    intro hprev hchk e he
    cases prev with
    | none =>
      unfold rppPassTableFastWLinQAux at hchk
      simp only [Bool.and_eq_true] at hchk
      have hrow := rppAllOKWLinNat_sound hQ hM hwlDen hwhDen hwhPos hchk.1
      rcases List.mem_cons.mp he with rfl | hrest
      · exact hrow
      · exact ih (some (n, j, s, a)) (fun p hp => by cases hp; exact hrow) hchk.2 e hrest
    | some p =>
      rcases p with ⟨pn, pj, ps, pa⟩
      unfold rppPassTableFastWLinQAux at hchk
      by_cases hcomp : (n == pn && j == pj && decide (ps ≤ s) && decide (a ≤ pa)) = true
      · simp only [hcomp, ↓reduceIte] at hchk
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcomp
        rcases hcomp with ⟨⟨⟨rfl, rfl⟩, hps⟩, hpa⟩
        by_cases hden : Q * j + a + 2 * Q ≥ Q * (n + 1)
        · simp [hden] at hchk
        · have hden_lt : Q * j + a + 2 * Q < Q * (n + 1) := Nat.lt_of_not_ge hden
          simp only [hden, ↓reduceIte, Bool.and_eq_true] at hchk
          rcases hchk with ⟨⟨hokEdge, hokS⟩, hrest_chk⟩
          have hp_ok := hprev (n, j, ps, pa) rfl
          dsimp only at hp_ok
          have hrow : RppAllOKWLinQ Q ρmin n j s a M
              ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) := by
            refine ⟨hQ, hM, denQ_gt_two_of_nat hQ hden_lt, ?_, ?_, ?_⟩
            · intro ρ hρlo hρhi k hk1 hkj
              exact withinRppWLinQ_mono_a hQ hp_ok.2.2.1 hpa
                (hp_ok.2.2.2.1 ρ hρlo (by omega) k hk1 hkj)
            · exact checkWithinNatWLin_sound hQ hM hwlDen hwhDen hwhPos (Nat.sub_le n s) hokEdge
            · intro hs1
              simp only [hs1, ↓reduceIte, decide_eq_true_eq] at hokS
              exact coloop_ok_of_nat hQ hden_lt hokS
          rcases List.mem_cons.mp he with rfl | hrest
          · exact hrow
          · exact ih (some (n, j, ps, pa)) hprev hrest_chk e hrest
      · simp only [hcomp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
        have hrow := rppAllOKWLinNat_sound hQ hM hwlDen hwhDen hwhPos hchk.1
        rcases List.mem_cons.mp he with rfl | hrest
        · exact hrow
        · exact ih (some (n, j, s, a)) (fun q hq => by cases hq; exact hrow) hchk.2 e hrest

/-- **Soundness of `rppPassTableFastWLinQ` (`rppPassTableFastWLinQ_sound`):**
Pure-`ℕ` dyadic + `(s, a)`-compressed `decide +kernel` verification implies `RppAllOKWLinQ` for every row. -/
theorem rppPassTableFastWLinQ_sound (Q ρmin M wlNum wlDen whNum whDen : ℕ)
    (hQ : 0 < Q) (hM : 0 < M) (hwlDen : 0 < wlDen) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum)
    (rows : List (ℕ × ℕ × ℕ × ℕ))
    (h : rppPassTableFastWLinQ Q ρmin M wlNum wlDen whNum whDen rows = true) :
    ∀ e ∈ rows, RppAllOKWLinQ Q ρmin e.1 e.2.1 e.2.2.1 e.2.2.2 M
      ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) :=
  rppPassTableFastWLinQAux_sound Q ρmin M wlNum wlDen whNum whDen hQ hM hwlDen hwhDen hwhPos
    none rows (fun _ hp => by cases hp) h

/-- Continuous-to-discrete dominance for `phiUpWLinQ` (with `W_lo`/`u₀ = 1` split!):
For any `u : Fin n → ℝ` with `u k₀ = 1`, `W_lo ≤ totalWLin u ≤ W_hi`, and any nonempty `F : Finset (Fin n)`
with `F.card = k < n`, `1 ≤ ρ ≤ j + 1`, the subset leverage cost is bounded by `phiUpWLinQ`. -/
theorem rpp_continuous_le_phiUpWLinQ {n k ρ j M : ℕ} (hM : 0 < M)
    (hk1 : 1 ≤ k) (hkn : k < n) (hρ1 : 1 ≤ ρ) (_hρj : ρ ≤ j + 1)
    {W_lo W_hi : ℚ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (k₀ : Fin n) (hk₀ : u k₀ = 1)
    (hW_lo : (W_lo : ℝ) ≤ totalWLin u) (hW_hi : totalWLin u ≤ (W_hi : ℝ))
    (F : Finset (Fin n)) (hF_card : F.card = k) :
    (∑ i ∈ F, speedWeightLin (u i)) *
        min ((ρ : ℝ) - (∑ i ∈ F, rppWLin (u i)) / totalWLin u) (j : ℝ) ≤
      (phiUpWLinQ n k ρ j M W_lo W_hi : ℝ) := by
  have hW_pos : 0 < totalWLin u :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7 / 10) (totalWLin_bounds hu k₀ hk₀).1
  have hWhi_pos : (0 : ℝ) < (W_hi : ℝ) := lt_of_lt_of_le hW_pos hW_hi
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hW_F_le_W : ∑ i ∈ F, rppWLin (u i) ≤ totalWLin u :=
    Finset.sum_le_univ_sum_of_nonneg fun i => rppWLin_nonneg (hu i).1.le
  have hW_tail : totalWLin u ≤ (∑ i ∈ F, rppWLin (u i)) + ((n : ℝ) - (k : ℝ)) * (7 / 10 : ℝ) := by
    have hsplit : totalWLin u = (∑ i ∈ F, rppWLin (u i)) + ∑ i ∈ Fᶜ, rppWLin (u i) := by
      unfold totalWLin; rw [add_comm]; exact (Finset.sum_compl_add_sum F (fun i => rppWLin (u i))).symm
    have hc_le : ∑ i ∈ Fᶜ, rppWLin (u i) ≤ ((n : ℝ) - (k : ℝ)) * (7 / 10 : ℝ) := by
      calc ∑ i ∈ Fᶜ, rppWLin (u i)
          ≤ ∑ _i ∈ Fᶜ, (7 / 10 : ℝ) :=
            Finset.sum_le_sum fun i _ => (rppWLin_bounds (hu i).1.le (hu i).2).2
        _ = (Fᶜ.card : ℝ) * (7 / 10 : ℝ) := by simp
        _ = ((n : ℝ) - (k : ℝ)) * (7 / 10 : ℝ) := by
            rw [Finset.card_compl, Fintype.card_fin, hF_card, Nat.cast_sub hkn.le]
    linarith
  have exists_cell : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ m < M, (((m : ℚ) / (M : ℚ) : ℚ) : ℝ) ≤ t ∧ t ≤ ((((m + 1 : ℕ) : ℚ) / (M : ℚ) : ℚ) : ℝ) := by
    intro t ht0 ht1
    by_cases ht_eq : t = 1
    · refine ⟨M - 1, Nat.sub_lt hM one_pos, ?_, ?_⟩
      · rw [ht_eq, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_le_one hM_posR]
        exact_mod_cast Nat.sub_le M 1
      · rw [ht_eq, show M - 1 + 1 = M by omega, Rat.cast_div, Rat.cast_natCast,
            div_self hM_posR.ne']
    · have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht_eq
      set m : ℕ := Nat.floor (t * (M : ℝ))
      have hm_lt : m < M := by
        rw [Nat.floor_lt (mul_nonneg ht0 hM_posR.le)]
        calc t * (M : ℝ) < 1 * (M : ℝ) := mul_lt_mul_of_pos_right ht_lt hM_posR
          _ = (M : ℝ) := one_mul _
      refine ⟨m, hm_lt, ?_, ?_⟩
      · rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_le_iff₀ hM_posR]
        exact Nat.floor_le (mul_nonneg ht0 hM_posR.le)
      · rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, le_div_iff₀ hM_posR]
        have := (Nat.lt_floor_add_one (t * (M : ℝ))).le
        push_cast at this ⊢; linarith
  have foldl_ge_mem : ∀ (l : List ℕ) (f : ℕ → ℚ) (init : ℚ) (m : ℕ),
      m ∈ l → f m ≤ l.foldl (fun acc x => max acc (f x)) init := by
    intro l f init m hm
    induction l generalizing init with
    | nil => cases hm
    | cons x xs ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hxs
      · have hmono : ∀ (ys : List ℕ) (a : ℚ), a ≤ ys.foldl (fun acc y => max acc (f y)) a := by
          intro ys; induction ys with
          | nil => intro a; exact le_rfl
          | cons y ys' ih' => intro a; simp only [List.foldl_cons]; exact (le_max_left a _).trans (ih' _)
        exact (le_max_right init (f m)).trans (hmono xs _)
      · exact ih (max init (f x)) hxs
  have hfactor_le : ∀ (qSum qB wF wF_lo : ℝ) (wF_loQ : ℚ),
      0 ≤ qSum → qSum ≤ qB → 0 ≤ wF_lo → wF_lo = (wF_loQ : ℝ) → wF_lo ≤ wF → wF ≤ totalWLin u →
      totalWLin u ≤ wF + ((n : ℝ) - (k : ℝ)) * (7 / 10 : ℝ) →
      qSum * min ((ρ : ℝ) - wF / totalWLin u) (j : ℝ) ≤
        if ρ = j + 1 then qB * (j : ℝ) else qB * ((ρ : ℝ) - (rppGWLinQ n k W_hi wF_loQ : ℝ)) := by
    intro qSum qB wF wF_lo wF_loQ hq0 hqle hw0 hweq hwle hwf_le_W hwf_tail
    have hg := weightShareLin_ge_rppGWLin hkn hW_pos hW_hi hwf_tail hw0 hwle
    rw [hweq, ← rppGWLinQ_cast hkn.le W_hi wF_loQ] at hg
    by_cases hρj : ρ = j + 1
    · simp only [hρj, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hq0).trans
        (mul_le_mul_of_nonneg_right hqle (Nat.cast_nonneg j))
    · simp only [hρj, ↓reduceIte]
      have h1 : min ((ρ : ℝ) - wF / totalWLin u) (j : ℝ) ≤ (ρ : ℝ) - (rppGWLinQ n k W_hi wF_loQ : ℝ) :=
        (min_le_left _ _).trans (by linarith)
      have h2 : 0 ≤ (ρ : ℝ) - (rppGWLinQ n k W_hi wF_loQ : ℝ) := by
        have hdiv_le : wF / totalWLin u ≤ 1 := (div_le_one hW_pos).mpr hwf_le_W
        have hρ_ge1 : (1 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ1
        linarith
      exact (mul_le_mul_of_nonneg_left h1 hq0).trans (mul_le_mul_of_nonneg_right hqle h2)
  set wF : ℝ := ∑ i ∈ F, rppWLin (u i)
  set qF : ℝ := ∑ i ∈ F, speedWeightLin (u i)
  have hqF_nn : 0 ≤ qF := Finset.sum_nonneg fun i _ => (speedWeightLin_pos (hu i).1.le).le
  by_cases hk0_in : k₀ ∈ F
  · -- Case A: `k₀ ∈ F`
    by_cases hk1_eq : k = 1
    · have hF_sing : F = {k₀} := Finset.card_eq_one.mp (hF_card.trans hk1_eq) |>.elim fun x hx => by
        rw [hx] at hk0_in
        have hkx : x = k₀ := (Finset.mem_singleton.mp hk0_in).symm
        rw [hkx] at hx; exact hx
      have hwF_eq : wF = 7 / 10 := by dsimp [wF]; rw [hF_sing, Finset.sum_singleton, hk₀, rppWLin_one]
      have hqF_eq : qF = 10 / 7 := by dsimp [qF]; rw [hF_sing, Finset.sum_singleton, hk₀, speedWeightLin_one]
      have hfeas_Q : (7 / 10 : ℚ) ≤ W_hi ∧ W_lo ≤ (n : ℚ) * (7 / 10 : ℚ) := by
        have h1 : (((7 / 10 : ℚ) : ℚ) : ℝ) ≤ (W_hi : ℝ) := by
          push_cast; linarith [(totalWLin_bounds hu k₀ hk₀).1]
        have h2 : (W_lo : ℝ) ≤ (((n : ℚ) * (7 / 10 : ℚ) : ℚ) : ℝ) := by
          push_cast; linarith [(totalWLin_bounds hu k₀ hk₀).2]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      have hcell_eq : (phiCellWLinQ n 1 ρ j M W_lo W_hi true 0 : ℝ) =
          if ρ = j + 1 then (10 / 7 : ℝ) * (j : ℝ)
          else (10 / 7 : ℝ) * ((ρ : ℝ) - (rppGWLinQ n 1 W_hi (7 / 10 : ℚ) : ℝ)) := by
        unfold phiCellWLinQ
        simp only [↓reduceIte, hfeas_Q, and_self]
        split_ifs <;> push_cast <;> rfl
      have hup_ge : phiCellWLinQ n 1 ρ j M W_lo W_hi true 0 ≤ phiUpWLinQ n 1 ρ j M W_lo W_hi := by
        unfold phiUpWLinQ; simp only [↓reduceIte]; exact le_max_left _ _
      subst hk1_eq
      have hfac := hfactor_le qF (10 / 7) wF (7 / 10) (7 / 10 : ℚ) hqF_nn (by linarith)
        (by norm_num) (by norm_num) (by linarith) hW_F_le_W hW_tail
      rw [← hcell_eq] at hfac
      exact hfac.trans (by exact_mod_cast hup_ge)
    · -- Case A with `k ≥ 2`
      set F' : Finset (Fin n) := F.erase k₀
      have hF'_card : F'.card = k - 1 := by rw [Finset.card_erase_of_mem hk0_in, hF_card]
      have hF'_ne : F'.Nonempty := Finset.card_pos.mp (by omega)
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      set wbar : ℝ := (∑ i ∈ F', rppWLin (u i)) / ((k - 1 : ℕ) : ℝ)
      have hwbar_bounds : 0 ≤ wbar ∧ wbar ≤ 7 / 10 := by
        constructor
        · exact div_nonneg (Finset.sum_nonneg fun i _ => rppWLin_nonneg (hu i).1.le) hk1_pos.le
        · rw [div_le_iff₀ hk1_pos]
          calc ∑ i ∈ F', rppWLin (u i) ≤ ∑ _i ∈ F', (7 / 10 : ℝ) :=
                Finset.sum_le_sum fun i _ => (rppWLin_bounds (hu i).1.le (hu i).2).2
            _ = (F'.card : ℝ) * (7 / 10 : ℝ) := by simp
            _ = (7 / 10 : ℝ) * ((k - 1 : ℕ) : ℝ) := by rw [hF'_card, mul_comm]
      set tbar : ℝ := rppTLin wbar
      have htbar_bounds : 0 ≤ tbar ∧ tbar ≤ 1 :=
        ⟨rppTLin_nonneg hwbar_bounds.1, rppTLin_le_one hwbar_bounds.1 hwbar_bounds.2⟩
      rcases exists_cell tbar htbar_bounds.1 htbar_bounds.2 with ⟨m, hm_lt, hma, hmb⟩
      set aQ : ℚ := (m : ℚ) / (M : ℚ)
      set bQ : ℚ := ((m + 1 : ℕ) : ℚ) / (M : ℚ)
      have haQ_nn : (0 : ℝ) ≤ (aQ : ℝ) := by positivity
      have hw_a_le : rppWLin (aQ : ℝ) ≤ wbar := by
        rw [← rppWLin_rppTLin hwbar_bounds.1]; exact rppWLin_mono haQ_nn hma
      have hw_le_b : wbar ≤ rppWLin (bQ : ℝ) := by
        rw [← rppWLin_rppTLin hwbar_bounds.1]; exact rppWLin_mono htbar_bounds.1 hmb
      have hq_le_b : rppQOfWLin wbar ≤ speedWeightLin (bQ : ℝ) := by
        unfold rppQOfWLin; exact speedWeightLin_mono hmb
      have hwF_split : wF = 7 / 10 + ((k - 1 : ℕ) : ℝ) * wbar := by
        dsimp [wF, wbar]
        rw [← Finset.add_sum_erase F (fun i => rppWLin (u i)) hk0_in, hk₀, rppWLin_one,
            mul_div_cancel₀ _ hk1_pos.ne']
      have hqF_le : qF ≤ 10 / 7 + ((k - 1 : ℕ) : ℝ) * speedWeightLin (bQ : ℝ) := by
        have hj := sum_speedWeightLin_le_card_mul F' hF'_ne u (fun i _ => ⟨(hu i).1.le, (hu i).2⟩)
        rw [hF'_card] at hj
        dsimp [qF]
        rw [← Finset.add_sum_erase F (fun i => speedWeightLin (u i)) hk0_in, hk₀, speedWeightLin_one]
        have h2 : ((k - 1 : ℕ) : ℝ) * rppQOfWLin wbar ≤ ((k - 1 : ℕ) : ℝ) * speedWeightLin (bQ : ℝ) :=
          mul_le_mul_of_nonneg_left hq_le_b hk1_pos.le
        linarith
      set wfaQ : ℚ := 7 / 10 + ((k - 1 : ℕ) : ℚ) * rppWLinQ aQ
      set wfbQ : ℚ := 7 / 10 + ((k - 1 : ℕ) : ℚ) * rppWLinQ bQ
      set qfbQ : ℚ := 10 / 7 + ((k - 1 : ℕ) : ℚ) * speedWeightLinQ bQ
      have hwfa_le_wF : (wfaQ : ℝ) ≤ wF := by
        rw [hwF_split]; dsimp [wfaQ]; push_cast [rppWLinQ_cast]
        nlinarith
      have hwF_le_wfb : wF ≤ (wfbQ : ℝ) := by
        rw [hwF_split]; dsimp [wfbQ]; push_cast [rppWLinQ_cast]
        nlinarith
      have hfeas_Q : wfaQ ≤ W_hi ∧ W_lo ≤ wfbQ + ((n - k : ℕ) : ℚ) * (7 / 10 : ℚ) := by
        have h1 : (wfaQ : ℝ) ≤ (W_hi : ℝ) := by linarith
        have h2 : (W_lo : ℝ) ≤ ((wfbQ + ((n - k : ℕ) : ℚ) * (7 / 10 : ℚ) : ℚ) : ℝ) := by
          push_cast [Nat.cast_sub hkn.le]; linarith
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      have hcell_eq : (phiCellWLinQ n k ρ j M W_lo W_hi true m : ℝ) =
          if ρ = j + 1 then (qfbQ : ℝ) * (j : ℝ)
          else (qfbQ : ℝ) * ((ρ : ℝ) - (rppGWLinQ n k W_hi wfaQ : ℝ)) := by
        have hq_eq : phiCellWLinQ n k ρ j M W_lo W_hi true m =
            if ρ = j + 1 then qfbQ * (j : ℚ) else qfbQ * ((ρ : ℚ) - rppGWLinQ n k W_hi wfaQ) := by
          unfold phiCellWLinQ
          simp only [hk1_eq, ↓reduceIte]
          split_ifs <;> rfl
        rw [hq_eq]
        split_ifs <;> push_cast <;> rfl
      have hup_ge : phiCellWLinQ n k ρ j M W_lo W_hi true m ≤ phiUpWLinQ n k ρ j M W_lo W_hi := by
        unfold phiUpWLinQ
        simp only [hk1_eq, ↓reduceIte]
        exact (foldl_ge_mem (List.range M) _ 0 m (List.mem_range.mpr hm_lt)).trans (le_max_left _ _)
      have hwfa_nn : (0 : ℝ) ≤ (wfaQ : ℝ) := by
        dsimp [wfaQ]; push_cast [rppWLinQ_cast]
        have := rppWLin_nonneg haQ_nn; positivity
      have hqF_le' : qF ≤ (qfbQ : ℝ) := by
        dsimp [qfbQ]; push_cast [speedWeightLinQ_cast]; exact hqF_le
      have hfac := hfactor_le qF (qfbQ : ℝ) wF (wfaQ : ℝ) wfaQ hqF_nn hqF_le' hwfa_nn rfl hwfa_le_wF hW_F_le_W hW_tail
      rw [← hcell_eq] at hfac
      exact hfac.trans (by exact_mod_cast hup_ge)
  · -- Case B: `k₀ ∉ F` (so `k₀ ∈ Fᶜ`, giving `wF + 7/10 ≤ totalWLin u ≤ W_hi`!)
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    set wbar : ℝ := wF / (k : ℝ)
    have hwbar_bounds : 0 ≤ wbar ∧ wbar ≤ 7 / 10 := by
      constructor
      · exact div_nonneg (Finset.sum_nonneg fun i _ => rppWLin_nonneg (hu i).1.le) hk_pos.le
      · rw [div_le_iff₀ hk_pos]
        calc wF ≤ ∑ _i ∈ F, (7 / 10 : ℝ) :=
              Finset.sum_le_sum fun i _ => (rppWLin_bounds (hu i).1.le (hu i).2).2
          _ = (F.card : ℝ) * (7 / 10 : ℝ) := by simp
          _ = (7 / 10 : ℝ) * (k : ℝ) := by rw [hF_card, mul_comm]
    set tbar : ℝ := rppTLin wbar
    have htbar_bounds : 0 ≤ tbar ∧ tbar ≤ 1 :=
      ⟨rppTLin_nonneg hwbar_bounds.1, rppTLin_le_one hwbar_bounds.1 hwbar_bounds.2⟩
    rcases exists_cell tbar htbar_bounds.1 htbar_bounds.2 with ⟨m, hm_lt, hma, hmb⟩
    set aQ : ℚ := (m : ℚ) / (M : ℚ)
    set bQ : ℚ := ((m + 1 : ℕ) : ℚ) / (M : ℚ)
    have haQ_nn : (0 : ℝ) ≤ (aQ : ℝ) := by positivity
    have hw_a_le : rppWLin (aQ : ℝ) ≤ wbar := by
      rw [← rppWLin_rppTLin hwbar_bounds.1]; exact rppWLin_mono haQ_nn hma
    have hw_le_b : wbar ≤ rppWLin (bQ : ℝ) := by
      rw [← rppWLin_rppTLin hwbar_bounds.1]; exact rppWLin_mono htbar_bounds.1 hmb
    have hq_le_b : rppQOfWLin wbar ≤ speedWeightLin (bQ : ℝ) := by
      unfold rppQOfWLin; exact speedWeightLin_mono hmb
    have hwF_eq : wF = (k : ℝ) * wbar := by dsimp [wbar]; exact (mul_div_cancel₀ _ hk_pos.ne').symm
    have hwF_plus_w0 : wF + 7 / 10 ≤ totalWLin u := by
      have hk0_c : k₀ ∈ Fᶜ := Finset.mem_compl.mpr hk0_in
      have hsingle : rppWLin (u k₀) ≤ ∑ i ∈ Fᶜ, rppWLin (u i) :=
        Finset.single_le_sum (fun i _ => rppWLin_nonneg (hu i).1.le) hk0_c
      have hsplit : totalWLin u = wF + ∑ i ∈ Fᶜ, rppWLin (u i) := by
        unfold totalWLin; rw [add_comm]; exact (Finset.sum_compl_add_sum F (fun i => rppWLin (u i))).symm
      rw [hk₀, rppWLin_one] at hsingle
      linarith
    have hqF_le : qF ≤ (k : ℝ) * speedWeightLin (bQ : ℝ) := by
      have hj := sum_speedWeightLin_le_card_mul F hF_ne u (fun i _ => ⟨(hu i).1.le, (hu i).2⟩)
      rw [hF_card] at hj
      exact hj.trans (mul_le_mul_of_nonneg_left hq_le_b hk_pos.le)
    set wfaQ : ℚ := (k : ℚ) * rppWLinQ aQ
    set wfbQ : ℚ := (k : ℚ) * rppWLinQ bQ
    set qfbQ : ℚ := (k : ℚ) * speedWeightLinQ bQ
    have hwfa_le_wF : (wfaQ : ℝ) ≤ wF := by
      rw [hwF_eq]; dsimp [wfaQ]; push_cast [rppWLinQ_cast]; nlinarith
    have hwF_le_wfb : wF ≤ (wfbQ : ℝ) := by
      rw [hwF_eq]; dsimp [wfbQ]; push_cast [rppWLinQ_cast]; nlinarith
    have hfeas_Q : wfaQ + 7 / 10 ≤ W_hi ∧ W_lo ≤ wfbQ + ((n - k : ℕ) : ℚ) * (7 / 10 : ℚ) := by
      have h1 : ((wfaQ + 7 / 10 : ℚ) : ℝ) ≤ (W_hi : ℝ) := by push_cast; linarith
      have h2 : (W_lo : ℝ) ≤ ((wfbQ + ((n - k : ℕ) : ℚ) * (7 / 10 : ℚ) : ℚ) : ℝ) := by
        push_cast [Nat.cast_sub hkn.le]; linarith
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hcell_eq : (phiCellWLinQ n k ρ j M W_lo W_hi false m : ℝ) =
        if ρ = j + 1 then (qfbQ : ℝ) * (j : ℝ)
        else (qfbQ : ℝ) * ((ρ : ℝ) - (rppGWLinQ n k W_hi wfaQ : ℝ)) := by
      have hq_eq : phiCellWLinQ n k ρ j M W_lo W_hi false m =
          if ρ = j + 1 then qfbQ * (j : ℚ) else qfbQ * ((ρ : ℚ) - rppGWLinQ n k W_hi wfaQ) := by
        unfold phiCellWLinQ
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> rfl
      rw [hq_eq]
      split_ifs <;> push_cast <;> rfl
    have hup_ge : phiCellWLinQ n k ρ j M W_lo W_hi false m ≤ phiUpWLinQ n k ρ j M W_lo W_hi := by
      unfold phiUpWLinQ
      exact (foldl_ge_mem (List.range M) _ 0 m (List.mem_range.mpr hm_lt)).trans (le_max_right _ _)
    have hwfa_nn : (0 : ℝ) ≤ (wfaQ : ℝ) := by
      dsimp [wfaQ]; push_cast [rppWLinQ_cast]; have := rppWLin_nonneg haQ_nn; positivity
    have hqF_le' : qF ≤ (qfbQ : ℝ) := by
      dsimp [qfbQ]; push_cast [speedWeightLinQ_cast]; exact hqF_le
    have hfac := hfactor_le qF (qfbQ : ℝ) wF (wfaQ : ℝ) wfaQ hqF_nn hqF_le' hwfa_nn rfl hwfa_le_wF hW_F_le_W hW_tail
    rw [← hcell_eq] at hfac
    exact hfac.trans (by exact_mod_cast hup_ge)

/-- **Subset Leverage-Cost Bound (`sum_sqrt_cost_sq_le_rppWLin`):**
Combines `TorusRpp.sum_leverageScore_projOff_subset_le` (reused verbatim for `q_lin`!) with
Cauchy-Schwarz and `rpp_continuous_le_phiUpWLinQ` to prove
`(∑_{i ∈ F} √(q_lin(u i) h_i(L)))² ≤ rppRadWLinQ n j k ρ M W_lo W_hi`! -/
theorem sum_sqrt_cost_sq_le_rppWLin {n j k ρ M : ℕ} (hM : 0 < M)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hρ1 : 1 ≤ ρ) (hρj : ρ ≤ j + 1)
    {W_lo W_hi : ℚ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (k₀ : Fin n) (hk₀ : u k₀ = 1)
    (hW_lo : (W_lo : ℝ) ≤ totalWLin u) (hW_hi : totalWLin u ≤ (W_hi : ℝ))
    (V : Submodule ℝ (Fin n → ℝ)) (huV : u ∈ V)
    (hL_rank : Module.finrank ℝ ↥(V ⊓ wOrthogonal (fun i => speedWeightLin (u i)) u) ≤ j)
    (F : Finset (Fin n)) (hF_card : F.card = k)
    (hF_rank : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ) :
    let q : Fin n → ℝ := fun i => speedWeightLin (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeightLin_pos (hu i).1.le
    let L := V ⊓ wOrthogonal q u
    (∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i)) ^ 2 ≤
      (rppRadWLinQ n j k ρ M W_lo W_hi : ℝ) := by
  intro q hq L
  have hu0 : u ≠ 0 := fun h0 => by
    have := congrFun h0 k₀; rw [hk₀] at this; norm_num at this
  have hCS : (∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i)) ^ 2 ≤
      (∑ i ∈ F, q i) * (∑ i ∈ F, leverageScore q hq L i) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq F
      (fun i => Real.sqrt (q i)) (fun i => Real.sqrt (leverageScore q hq L i))
    have hL_eq : ∑ i ∈ F, Real.sqrt (q i) * Real.sqrt (leverageScore q hq L i) =
        ∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i) :=
      Finset.sum_congr rfl fun i _ => (Real.sqrt_mul (hq i).le _).symm
    have hR1 : ∑ i ∈ F, Real.sqrt (q i) ^ 2 = ∑ i ∈ F, q i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hq i).le
    have hR2 : ∑ i ∈ F, Real.sqrt (leverageScore q hq L i) ^ 2 =
        ∑ i ∈ F, leverageScore q hq L i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (leverageScore_nonneg q hq L i)
    rw [hL_eq, hR1, hR2] at h1; exact h1
  have hlev_sub := TorusRpp.sum_leverageScore_projOff_subset_le q hq V huV hu0 F
  have hlev_le_ρ : ∑ i ∈ F, leverageScore q hq L i ≤
      (ρ : ℝ) - (∑ i ∈ F, rppWLin (u i)) / totalWLin u := by
    have hrankR : (Module.finrank ℝ (V.map (restrictToF F)) : ℝ) ≤ (ρ : ℝ) := by
      exact_mod_cast hF_rank
    simpa [L, rppWLin, totalWLin, q] using hlev_sub.trans (by linarith)
  have hlev_le_j : ∑ i ∈ F, leverageScore q hq L i ≤ (j : ℝ) := by
    have htot := sum_leverageScore q hq L
    have hsub_all : ∑ i ∈ F, leverageScore q hq L i ≤
        ∑ i : Fin n, leverageScore q hq L i :=
      Finset.sum_le_univ_sum_of_nonneg fun i => leverageScore_nonneg q hq L i
    have hL_dimR : (Module.finrank ℝ L : ℝ) ≤ (j : ℝ) := by exact_mod_cast hL_rank
    linarith
  have hlev_min : ∑ i ∈ F, leverageScore q hq L i ≤
      min ((ρ : ℝ) - (∑ i ∈ F, rppWLin (u i)) / totalWLin u) (j : ℝ) :=
    le_min hlev_le_ρ hlev_le_j
  have hq_nn : 0 ≤ ∑ i ∈ F, q i := Finset.sum_nonneg fun i _ => (hq i).le
  have hcap_bound : (∑ i ∈ F, q i) * (∑ i ∈ F, leverageScore q hq L i) ≤
      (10 / 7 : ℝ) * (k : ℝ) * ((min ρ j : ℕ) : ℝ) := by
    have hq_le : ∑ i ∈ F, q i ≤ (10 / 7 : ℝ) * (k : ℝ) := by
      calc ∑ i ∈ F, q i ≤ ∑ _i ∈ F, (10 / 7 : ℝ) :=
            Finset.sum_le_sum fun i _ => speedWeightLin_le_qMax (hu i).2
        _ = (F.card : ℝ) * (10 / 7 : ℝ) := by simp
        _ = (10 / 7 : ℝ) * (k : ℝ) := by rw [hF_card, mul_comm]
    have hlev_le_min : ∑ i ∈ F, leverageScore q hq L i ≤ ((min ρ j : ℕ) : ℝ) := by
      have h1 : ∑ i ∈ F, leverageScore q hq L i ≤ (ρ : ℝ) := by
        have hws_nn : 0 ≤ (∑ i ∈ F, rppWLin (u i)) / totalWLin u :=
          div_nonneg (Finset.sum_nonneg fun i _ => rppWLin_nonneg (hu i).1.le)
            (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7 / 10) (totalWLin_bounds hu k₀ hk₀).1).le
        linarith
      rw [Nat.cast_min]
      exact le_min h1 hlev_le_j
    have hlev_nn : 0 ≤ ∑ i ∈ F, leverageScore q hq L i :=
      Finset.sum_nonneg fun i _ => leverageScore_nonneg q hq L i
    exact mul_le_mul hq_le hlev_le_min hlev_nn (by positivity)
  unfold rppRadWLinQ
  rw [Nat.cast_min] at hcap_bound
  by_cases hkeq : k = n
  · simp only [hkeq, ↓reduceIte]; push_cast; rw [hkeq] at hcap_bound; exact hCS.trans hcap_bound
  · simp only [hkeq, ↓reduceIte, Rat.cast_min]
    have hlt : k < n := lt_of_le_of_ne hkn hkeq
    refine hCS.trans (le_min (by push_cast; exact hcap_bound) ?_)
    have hcont := rpp_continuous_le_phiUpWLinQ hM hk1 hlt hρ1 hρj hu k₀ hk₀ hW_lo hW_hi F hF_card
    exact (mul_le_mul_of_nonneg_left hlev_min hq_nn).trans hcont

end RppWLinSlice

/-! ## §3  Two-Sided (`λ ≥ 0` and `λ < 0`) `H_W` Dual & `SectionBoundHolds` Bridges -/

section TwoSidedSchurWLin

/-- Rational grid point `a = aNum/aDen`, weight bracket `w = wNum/wDen`, exp bracket `r = rNum/rDen`. -/
structure LinGridPt where
  aNum : ℕ
  aDen : ℕ
  wNum : ℕ
  wDen : ℕ
  rNum : ℕ
  rDen : ℕ
  deriving DecidableEq, Repr

/-- Per-point check for `λ ≥ 0` (`C = cNum / cDen ≥ 1`):
`w_lin(a) ≤ wNum/wDen` and `C^(wNum/wDen) ≤ rNum/rDen`. -/
def checkLinGridPtPos (cNum cDen : ℕ) (g : LinGridPt) : Bool :=
  decide (0 < g.aNum ∧ g.aNum ≤ g.aDen ∧ 0 < g.wDen ∧ 0 < g.rNum ∧ 0 < g.rDen ∧
    7 * g.aNum * g.aNum * g.wDen ≤ g.wNum * g.aDen * (7 * g.aDen + 3 * g.aNum) ∧
    cNum ^ g.wNum * g.rDen ^ g.wDen ≤ g.rNum ^ g.wDen * cDen ^ g.wNum)

/-- Per-point check for `λ < 0` (`D = dNum / dDen ≥ 1`, `C = 1 / D`):
`wNum/wDen ≤ w_lin(a)` and `rNum/rDen ≤ D^(wNum/wDen)`. -/
def checkLinGridPtNeg (dNum dDen : ℕ) (g : LinGridPt) : Bool :=
  decide (0 < g.aNum ∧ g.aNum ≤ g.aDen ∧ 0 < g.wDen ∧ 0 < g.rNum ∧ 0 < g.rDen ∧
    g.wNum * g.aDen * (7 * g.aDen + 3 * g.aNum) ≤ 7 * g.aNum * g.aNum * g.wDen ∧
    g.rNum ^ g.wDen * dDen ^ g.wNum ≤ dNum ^ g.wNum * g.rDen ^ g.wDen)

def checkLinGridChainPos (n cbNum cbDen : ℕ) : List LinGridPt → Bool
  | [] => false
  | [g] => decide (g.aNum = g.aDen)
  | g1 :: g2 :: rest =>
    -- Strict monotonicity `a1 < a2` and `cb^n * a2^2 * r2^n ≤ q_lin(a1)^n`
    -- Since `q_lin(a1) = (7*a1.aDen + 3*a1.aNum) / (7*a1.aDen)`:
    let q1N := 7 * g1.aDen + 3 * g1.aNum
    let q1D := 7 * g1.aDen
    decide (g1.aNum * g2.aDen < g2.aNum * g1.aDen ∧
      cbNum ^ n * g2.aNum ^ 2 * g2.rNum ^ n * q1D ^ n ≤
        cbDen ^ n * g2.aDen ^ 2 * g2.rDen ^ n * q1N ^ n) &&
    checkLinGridChainPos n cbNum cbDen (g2 :: rest)

def checkLinGridChainNeg (n cbNum cbDen ciNum ciDen : ℕ) : List LinGridPt → Bool
  | [] => false
  | [g] => decide (g.aNum = g.aDen)
  | g1 :: g2 :: rest =>
    let q1N := 7 * g1.aDen + 3 * g1.aNum
    let q1D := 7 * g1.aDen
    decide (g1.aNum * g2.aDen < g2.aNum * g1.aDen ∧
      cbNum ^ n * g2.aNum ^ 2 * g1.rDen ^ n * q1D ^ n ≤
        cbDen ^ n * g2.aDen ^ 2 * g1.rNum ^ n * q1N ^ n ∧
      ciNum ^ n * g2.aNum ^ 2 * g1.rDen ^ n ≤
        ciDen ^ n * g2.aDen ^ 2 * g1.rNum ^ n) &&
    checkLinGridChainNeg n cbNum cbDen ciNum ciDen (g2 :: rest)

/-- Full grid checker for `λ ≥ 0` (`C = cNum/cDen ≥ 1`, `C_out = cbNum/cbDen`, `C_in = ciNum/ciDen`). -/
def checkBotGridOkLinPos (n cNum cDen cbNum cbDen ciNum ciDen : ℕ) (grid : List LinGridPt) : Bool :=
  match grid with
  | [] => false
  | g0 :: _ =>
    decide (0 < cDen ∧ cDen ≤ cNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen ∧
      ciNum ^ 10 * cNum ^ 7 ≤ ciDen ^ 10 * cDen ^ 7 ∧
      cbNum ^ n * g0.aNum ^ 2 * g0.rNum ^ n ≤ cbDen ^ n * g0.aDen ^ 2 * g0.rDen ^ n) &&
    grid.all (checkLinGridPtPos cNum cDen) &&
    checkLinGridChainPos n cbNum cbDen grid

/-- Full grid checker for `λ < 0` (`D = dNum/dDen ≥ 1`, `C = 1/D`, `C_out = cbNum/cbDen`, `C_in = ciNum/ciDen`). -/
def checkBotGridOkLinNeg (n dNum dDen cbNum cbDen ciNum ciDen : ℕ) (grid : List LinGridPt) : Bool :=
  match grid with
  | [] => false
  | g0 :: _ =>
    decide (0 < dDen ∧ dDen ≤ dNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen ∧
      cbNum ^ n * g0.aNum ^ 2 ≤ cbDen ^ n * g0.aDen ^ 2 ∧
      ciNum ^ n * g0.aNum ^ 2 ≤ ciDen ^ n * g0.aDen ^ 2) &&
    grid.all (checkLinGridPtNeg dNum dDen) &&
    checkLinGridChainNeg n cbNum cbDen ciNum ciDen grid

/-- Check `rNum/rDen ≤ (bNum/bDen)^(exp)` for nonnegative rational `exp`. -/
def checkRatLePowNat (rNum rDen bNum bDen : ℕ) (exp : ℚ) : Bool :=
  decide (0 < rNum ∧ 0 < rDen ∧ 0 ≤ exp ∧
    rNum ^ exp.den * bDen ^ exp.num.toNat ≤ bNum ^ exp.num.toNat * rDen ^ exp.den)

/-- Check `eNum/eDen ≤ wEnd * (dNum/dDen)^(-exp)` for positive `wEnd` and nonnegative `exp`. -/
def checkRatLeWDivPowNat (eNum eDen dNum dDen : ℕ) (wEnd exp : ℚ) : Bool :=
  decide (0 < eNum ∧ 0 < eDen ∧ 0 < wEnd ∧ 0 ≤ exp ∧
    eNum ^ exp.den * dNum ^ exp.num.toNat * wEnd.den ^ exp.den ≤
      wEnd.num.toNat ^ exp.den * eDen ^ exp.den * dDen ^ exp.num.toNat)

/-- Tail checker for `DirectW` with `λ ≥ 0`. -/
def checkDirectWLinPosTail (n r : ℕ) (W_lo H_val : ℚ)
    (cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen : ℕ) : Bool :=
  let dLo : ℚ := W_lo - 7 / 10
  let rhs : ℚ := W_lo * ((R_lo_num : ℚ) / (R_lo_den : ℚ)) *
    ((cbNum : ℚ) / (cbDen : ℚ)) ^ (n - r) * ((ciNum : ℚ) / (ciDen : ℚ)) ^ (r - 1)
  decide (3 ≤ n ∧ 1 ≤ r ∧ r < n ∧ (7 / 10 : ℚ) ≤ W_lo ∧ 0 < H_val ∧ H_val ≤ rhs) &&
  checkRatLePowNat R_lo_num R_lo_den cNum cDen dLo

/-- Tail checker for `DirectW` with `λ < 0` (`e_min ≤ min(W_lo D^{-(W_lo-7/10)}, W_hi D^{-(W_hi-7/10)})`). -/
def checkDirectWLinNegTail (n r : ℕ) (W_lo W_hi H_val : ℚ)
    (dNum dDen e_min_num e_min_den cbNum cbDen ciNum ciDen : ℕ) : Bool :=
  let dLo : ℚ := W_lo - 7 / 10
  let dHi : ℚ := W_hi - 7 / 10
  let rhs : ℚ := ((e_min_num : ℚ) / (e_min_den : ℚ)) *
    ((cbNum : ℚ) / (cbDen : ℚ)) ^ (n - r) * ((ciNum : ℚ) / (ciDen : ℚ)) ^ (r - 1)
  decide (3 ≤ n ∧ 1 ≤ r ∧ r < n ∧ (7 / 10 : ℚ) ≤ W_lo ∧ W_lo ≤ W_hi ∧ 0 < H_val ∧ H_val ≤ rhs) &&
  checkRatLeWDivPowNat e_min_num e_min_den dNum dDen W_lo dLo &&
  checkRatLeWDivPowNat e_min_num e_min_den dNum dDen W_hi dHi

/-- Linear-metric Jensen parameters `α(u₀), β(u₀)` for `u² ≥ α w_lin(u) - β`. -/
def jensenAlphaLinQ (u0 : ℚ) : ℚ := 2 * (1 + (3 / 7 : ℚ) * u0) ^ 2 / (2 + (3 / 7 : ℚ) * u0)
def jensenBetaLinQ (u0 : ℚ) : ℚ := (3 / 7 : ℚ) * u0 ^ 3 / (2 + (3 / 7 : ℚ) * u0)

/-- Tail checker for `SchurWJensen` with `λ ≥ 0`. -/
def checkSchurWJensenLinPosTail (n r : ℕ) (W_lo H_val : ℚ)
    (u0Num u0Den s2_lo_num s2_lo_den cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen : ℕ) : Bool :=
  let dLo : ℚ := W_lo - 7 / 10
  let u0 : ℚ := (u0Num : ℚ) / (u0Den : ℚ)
  let s2_lo : ℚ := (s2_lo_num : ℚ) / (s2_lo_den : ℚ)
  let s2_max : ℚ := 1 + jensenAlphaLinQ u0 * dLo - ((n - 1 : ℕ) : ℚ) * jensenBetaLinQ u0
  let rhs : ℚ := s2_lo * ((R_lo_num : ℚ) / (R_lo_den : ℚ)) *
    ((cbNum : ℚ) / (cbDen : ℚ)) ^ (n - 1 - r) * ((ciNum : ℚ) / (ciDen : ℚ)) ^ r
  decide (3 ≤ n ∧ 1 ≤ r ∧ r < n ∧ (7 / 10 : ℚ) ≤ W_lo ∧ 0 < H_val ∧
    0 < u0Den ∧ u0Num ≤ u0Den ∧ 0 < s2_lo_num ∧ 0 < s2_lo_den ∧
    s2_lo ≤ s2_max ∧ H_val ≤ rhs) &&
  checkRatLePowNat R_lo_num R_lo_den cNum cDen dLo

/-- Tail checker for `SchurWJensen` with `λ < 0`. -/
def checkSchurWJensenLinNegTail (n r : ℕ) (W_lo W_hi H_val : ℚ)
    (u0Num u0Den s2_lo_num s2_lo_den dNum dDen R_hi_num R_hi_den cbNum cbDen ciNum ciDen : ℕ) : Bool :=
  let dLo : ℚ := W_lo - 7 / 10
  let dHi : ℚ := W_hi - 7 / 10
  let u0 : ℚ := (u0Num : ℚ) / (u0Den : ℚ)
  let s2_lo : ℚ := (s2_lo_num : ℚ) / (s2_lo_den : ℚ)
  let s2_max : ℚ := 1 + jensenAlphaLinQ u0 * dLo - ((n - 1 : ℕ) : ℚ) * jensenBetaLinQ u0
  let rhs : ℚ := s2_lo * ((R_hi_num : ℚ) / (R_hi_den : ℚ)) *
    ((cbNum : ℚ) / (cbDen : ℚ)) ^ (n - 1 - r) * ((ciNum : ℚ) / (ciDen : ℚ)) ^ r
  decide (3 ≤ n ∧ 1 ≤ r ∧ r < n ∧ (7 / 10 : ℚ) ≤ W_lo ∧ W_lo ≤ W_hi ∧ 0 < H_val ∧
    0 < u0Den ∧ u0Num ≤ u0Den ∧ 0 < s2_lo_num ∧ 0 < s2_lo_den ∧
    s2_lo ≤ s2_max ∧ H_val ≤ rhs) &&
  checkRatLeWDivPowNat R_hi_num R_hi_den dNum dDen 1 dHi

/-! ### Real-Valued Soundness of Two-Sided Grids & Endpoint Concavity -/

private theorem rat_le_rpow_of_nat {rNum rDen bNum bDen : ℕ} {exp : ℚ}
    (hbPos : 0 < bDen) (hbGe : bDen ≤ bNum)
    (hchk : checkRatLePowNat rNum rDen bNum bDen exp = true) :
    ((rNum : ℝ) / (rDen : ℝ)) ≤ ((bNum : ℝ) / (bDen : ℝ)) ^ (exp : ℝ) := by
  unfold checkRatLePowNat at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨hrN, hrD, hexp0, hineq⟩
  have hB_pos : (0 : ℝ) < (bNum : ℝ) / (bDen : ℝ) := by
    have : 0 < bNum := lt_of_lt_of_le hbPos hbGe; positivity
  have hR_pos : (0 : ℝ) < (rNum : ℝ) / (rDen : ℝ) := by positivity
  have hed_pos : 0 < exp.den := exp.pos
  have hexp_eq : (exp : ℝ) = ((exp.num.toNat : ℕ) : ℝ) / (exp.den : ℝ) := by
    rw [Rat.cast_def]
    have hnum_nn : 0 ≤ exp.num := Rat.num_nonneg.mpr hexp0
    have hcast : ((exp.num.toNat : ℕ) : ℝ) = (exp.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_nn
    rw [hcast]
  have hpow : (((rNum : ℝ) / (rDen : ℝ)) ^ exp.den) ≤
      (((bNum : ℝ) / (bDen : ℝ)) ^ (exp : ℝ)) ^ exp.den := by
    rw [← Real.rpow_natCast (((bNum : ℝ) / (bDen : ℝ)) ^ (exp : ℝ)) exp.den,
        ← Real.rpow_mul hB_pos.le, hexp_eq, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hed_pos.ne'),
        Real.rpow_natCast, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hineq
  have hle := le_of_pow_le_pow_left₀ hed_pos.ne' (Real.rpow_nonneg hB_pos.le _) hpow
  exact hle

private theorem rat_le_w_mul_inv_rpow_of_nat {eNum eDen dNum dDen : ℕ} {wEnd exp : ℚ}
    (hdPos : 0 < dDen) (hdGe : dDen ≤ dNum)
    (hchk : checkRatLeWDivPowNat eNum eDen dNum dDen wEnd exp = true) :
    ((eNum : ℝ) / (eDen : ℝ)) ≤ (wEnd : ℝ) * ((dNum : ℝ) / (dDen : ℝ)) ^ (-(exp : ℝ)) := by
  unfold checkRatLeWDivPowNat at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨heN, heD, hwPos, hexp0, hineq⟩
  have hD_pos : (0 : ℝ) < (dNum : ℝ) / (dDen : ℝ) := by
    have : 0 < dNum := lt_of_lt_of_le hdPos hdGe; positivity
  have hW_pos : (0 : ℝ) < (wEnd : ℝ) := Rat.cast_pos.mpr hwPos
  have hed_pos : 0 < exp.den := exp.pos
  have hexp_eq : (exp : ℝ) = ((exp.num.toNat : ℕ) : ℝ) / (exp.den : ℝ) := by
    rw [Rat.cast_def]
    have hnum_nn : 0 ≤ exp.num := Rat.num_nonneg.mpr hexp0
    have hcast : ((exp.num.toNat : ℕ) : ℝ) = (exp.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_nn
    rw [hcast]
  have hw_eq : (wEnd : ℝ) = ((wEnd.num.toNat : ℕ) : ℝ) / (wEnd.den : ℝ) := by
    rw [Rat.cast_def]
    have hwn : 0 ≤ wEnd.num := Rat.num_nonneg.mpr hwPos.le
    have hcast : ((wEnd.num.toNat : ℕ) : ℝ) = (wEnd.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hwn
    rw [hcast]
  have hmul_le : ((eNum : ℝ) / (eDen : ℝ)) * ((dNum : ℝ) / (dDen : ℝ)) ^ (exp : ℝ) ≤ (wEnd : ℝ) := by
    have hpow : (((eNum : ℝ) / (eDen : ℝ)) * ((dNum : ℝ) / (dDen : ℝ)) ^ (exp : ℝ)) ^ exp.den ≤
        (wEnd : ℝ) ^ exp.den := by
      rw [mul_pow, ← Real.rpow_natCast (((dNum : ℝ) / (dDen : ℝ)) ^ (exp : ℝ)) exp.den,
          ← Real.rpow_mul hD_pos.le, hexp_eq, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hed_pos.ne'),
          Real.rpow_natCast, hw_eq, div_pow, div_pow, div_pow, div_mul_div_comm,
          div_le_div_iff₀ (by positivity) (by positivity)]
      have hcast : ((eNum ^ exp.den * dNum ^ exp.num.toNat * wEnd.den ^ exp.den : ℕ) : ℝ) ≤
          ((wEnd.num.toNat ^ exp.den * eDen ^ exp.den * dDen ^ exp.num.toNat : ℕ) : ℝ) := by
        exact_mod_cast hineq
      push_cast at hcast
      linarith
    exact le_of_pow_le_pow_left₀ hed_pos.ne' hW_pos.le hpow
  rw [Real.rpow_neg hD_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hD_pos _)]
  exact hmul_le

/-- **Endpoint Concavity Lemma for `W · D^{-(W - 7/10)}` on `[W_lo, W_hi]`:**
Because `W ↦ log W - (W - 7/10) log D` is concave on `(0, ∞)`, its minimum on `[W_lo, W_hi]`
is attained at an endpoint `{W_lo, W_hi}`! -/
theorem w_mul_inv_rpow_ge_min_endpoints {D W W_lo W_hi e_min : ℝ}
    (hD_pos : 0 < D) (hWlo_pos : 0 < W_lo) (hW_lo : W_lo ≤ W) (hW_hi : W ≤ W_hi)
    (he_pos : 0 < e_min)
    (h_lo : e_min ≤ W_lo * D ^ (-(W_lo - 7 / 10)))
    (h_hi : e_min ≤ W_hi * D ^ (-(W_hi - 7 / 10))) :
    e_min ≤ W * D ^ (-(W - 7 / 10)) := by
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo_pos hW_lo
  have hWhi_pos : 0 < W_hi := lt_of_lt_of_le hW_pos hW_hi
  by_cases heq : W_lo = W_hi
  · have hW_eq : W = W_lo := le_antisymm (by linarith) hW_lo
    rw [hW_eq]; exact h_lo
  · have hlt : W_lo < W_hi := lt_of_le_of_ne (le_trans hW_lo hW_hi) heq
    set t : ℝ := (W - W_lo) / (W_hi - W_lo)
    have hdiff_pos : 0 < W_hi - W_lo := sub_pos.mpr hlt
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hW_lo) hdiff_pos.le
    have ht1 : 0 ≤ 1 - t := by
      dsimp [t]; rw [sub_nonneg, div_le_one hdiff_pos]; linarith
    have htsum : (1 - t) + t = 1 := by ring
    have hW_comb : (1 - t) * W_lo + t * W_hi = W := by
      dsimp [t]; field_simp [hdiff_pos.ne']; ring
    have hlog_conc : (1 - t) * Real.log W_lo + t * Real.log W_hi ≤ Real.log W := by
      have hgm := Real.geom_mean_le_arith_mean2_weighted ht1 ht0 hWlo_pos.le hWhi_pos.le htsum
      rw [hW_comb] at hgm
      have hgm_pos : 0 < W_lo ^ (1 - t) * W_hi ^ t :=
        mul_pos (Real.rpow_pos_of_pos hWlo_pos _) (Real.rpow_pos_of_pos hWhi_pos _)
      have hlog := Real.log_le_log hgm_pos hgm
      rw [Real.log_mul (Real.rpow_pos_of_pos hWlo_pos _).ne' (Real.rpow_pos_of_pos hWhi_pos _).ne',
          Real.log_rpow hWlo_pos, Real.log_rpow hWhi_pos] at hlog
      exact hlog
    have hlog_lo : Real.log e_min ≤ Real.log W_lo - (W_lo - 7 / 10) * Real.log D := by
      have h1 := Real.log_le_log he_pos h_lo
      rw [Real.log_mul hWlo_pos.ne' (Real.rpow_pos_of_pos hD_pos _).ne', Real.log_rpow hD_pos] at h1
      linarith
    have hlog_hi : Real.log e_min ≤ Real.log W_hi - (W_hi - 7 / 10) * Real.log D := by
      have h1 := Real.log_le_log he_pos h_hi
      rw [Real.log_mul hWhi_pos.ne' (Real.rpow_pos_of_pos hD_pos _).ne', Real.log_rpow hD_pos] at h1
      linarith
    have hcomb_log : Real.log e_min ≤ Real.log W - (W - 7 / 10) * Real.log D := by
      have h1 := add_le_add (mul_le_mul_of_nonneg_left hlog_lo ht1) (mul_le_mul_of_nonneg_left hlog_hi ht0)
      have hlin1 : (1 - t) * Real.log e_min + t * Real.log e_min = Real.log e_min := by ring
      have hlin2 : (1 - t) * (Real.log W_lo - (W_lo - 7 / 10) * Real.log D) +
            t * (Real.log W_hi - (W_hi - 7 / 10) * Real.log D) =
          ((1 - t) * Real.log W_lo + t * Real.log W_hi) -
            ((1 - t) * W_lo + t * W_hi - 7 / 10) * Real.log D := by ring
      rw [hlin1, hlin2, hW_comb] at h1
      linarith
    have hlog_target : Real.log (W * D ^ (-(W - 7 / 10))) = Real.log W - (W - 7 / 10) * Real.log D := by
      rw [Real.log_mul hW_pos.ne' (Real.rpow_pos_of_pos hD_pos _).ne', Real.log_rpow hD_pos]
      ring
    rw [← hlog_target] at hcomb_log
    exact (Real.log_le_log_iff he_pos (mul_pos hW_pos (Real.rpow_pos_of_pos hD_pos _))).mp hcomb_log

private theorem linGridPtPos_sound {cNum cDen : ℕ} (hcD : 0 < cDen) (hcGe : cDen ≤ cNum)
    {g : LinGridPt} (hpt : checkLinGridPtPos cNum cDen g = true) :
    0 < (g.aNum : ℝ) / (g.aDen : ℝ) ∧ (g.aNum : ℝ) / (g.aDen : ℝ) ≤ 1 ∧
    0 < (g.rNum : ℝ) / (g.rDen : ℝ) ∧
    ((cNum : ℝ) / (cDen : ℝ)) ^ rppWLin ((g.aNum : ℝ) / (g.aDen : ℝ)) ≤
      (g.rNum : ℝ) / (g.rDen : ℝ) ∧
    0 < g.aDen ∧ 0 < g.rDen := by
  unfold checkLinGridPtPos at hpt
  simp only [decide_eq_true_eq] at hpt
  rcases hpt with ⟨haN, haLe, hwD, hrN, hrD, hwIneq, hrIneq⟩
  have haD : 0 < g.aDen := lt_of_lt_of_le haN haLe
  have haPos : (0 : ℝ) < (g.aNum : ℝ) / (g.aDen : ℝ) := by positivity
  have haLe1 : (g.aNum : ℝ) / (g.aDen : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr haD)).mpr (by exact_mod_cast haLe)
  have hrPos : (0 : ℝ) < (g.rNum : ℝ) / (g.rDen : ℝ) := by positivity
  have hC_ge1 : (1 : ℝ) ≤ (cNum : ℝ) / (cDen : ℝ) :=
    (one_le_div (Nat.cast_pos.mpr hcD)).mpr (by exact_mod_cast hcGe)
  have hC_pos : (0 : ℝ) < (cNum : ℝ) / (cDen : ℝ) := lt_of_lt_of_le one_pos hC_ge1
  have hw_le : rppWLin ((g.aNum : ℝ) / (g.aDen : ℝ)) ≤ (g.wNum : ℝ) / (g.wDen : ℝ) := by
    unfold rppWLin speedWeightLin
    have haD_ne : (g.aDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr haD.ne'
    have hq_eq : 1 + (3 / 7 : ℝ) * ((g.aNum : ℝ) / (g.aDen : ℝ)) =
        (7 * (g.aDen : ℝ) + 3 * (g.aNum : ℝ)) / (7 * (g.aDen : ℝ)) := by field_simp [haD_ne]
    rw [hq_eq, div_pow, div_div_div_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcast : ((7 * g.aNum * g.aNum * g.wDen : ℕ) : ℝ) ≤
        ((g.wNum * g.aDen * (7 * g.aDen + 3 * g.aNum) : ℕ) : ℝ) := by exact_mod_cast hwIneq
    push_cast at hcast
    nlinarith [Nat.cast_pos (α := ℝ).mpr haD]
  have hpow1 := Real.rpow_le_rpow_of_exponent_le hC_ge1 hw_le
  have hpow2 : ((cNum : ℝ) / (cDen : ℝ)) ^ ((g.wNum : ℝ) / (g.wDen : ℝ)) ≤
      (g.rNum : ℝ) / (g.rDen : ℝ) := by
    have hpw : (((cNum : ℝ) / (cDen : ℝ)) ^ ((g.wNum : ℝ) / (g.wDen : ℝ))) ^ g.wDen ≤
        ((g.rNum : ℝ) / (g.rDen : ℝ)) ^ g.wDen := by
      rw [← Real.rpow_natCast _ g.wDen, ← Real.rpow_mul hC_pos.le,
          div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hwD.ne'), Real.rpow_natCast,
          div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast hrIneq
    exact le_of_pow_le_pow_left₀ hwD.ne' hrPos.le hpw
  exact ⟨haPos, haLe1, hrPos, hpow1.trans hpow2, haD, hrD⟩

private theorem linGridPtNeg_sound {dNum dDen : ℕ} (hdD : 0 < dDen) (hdGe : dDen ≤ dNum)
    {g : LinGridPt} (hpt : checkLinGridPtNeg dNum dDen g = true) :
    0 < (g.aNum : ℝ) / (g.aDen : ℝ) ∧ (g.aNum : ℝ) / (g.aDen : ℝ) ≤ 1 ∧
    0 < (g.rNum : ℝ) / (g.rDen : ℝ) ∧
    (g.rNum : ℝ) / (g.rDen : ℝ) ≤
      ((dNum : ℝ) / (dDen : ℝ)) ^ rppWLin ((g.aNum : ℝ) / (g.aDen : ℝ)) ∧
    0 < g.aDen ∧ 0 < g.rDen := by
  unfold checkLinGridPtNeg at hpt
  simp only [decide_eq_true_eq] at hpt
  rcases hpt with ⟨haN, haLe, hwD, hrN, hrD, hwIneq, hrIneq⟩
  have haD : 0 < g.aDen := lt_of_lt_of_le haN haLe
  have haPos : (0 : ℝ) < (g.aNum : ℝ) / (g.aDen : ℝ) := by positivity
  have haLe1 : (g.aNum : ℝ) / (g.aDen : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr haD)).mpr (by exact_mod_cast haLe)
  have hrPos : (0 : ℝ) < (g.rNum : ℝ) / (g.rDen : ℝ) := by positivity
  have hD_ge1 : (1 : ℝ) ≤ (dNum : ℝ) / (dDen : ℝ) :=
    (one_le_div (Nat.cast_pos.mpr hdD)).mpr (by exact_mod_cast hdGe)
  have hD_pos : (0 : ℝ) < (dNum : ℝ) / (dDen : ℝ) := lt_of_lt_of_le one_pos hD_ge1
  have hw_ge : (g.wNum : ℝ) / (g.wDen : ℝ) ≤ rppWLin ((g.aNum : ℝ) / (g.aDen : ℝ)) := by
    unfold rppWLin speedWeightLin
    have haD_ne : (g.aDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr haD.ne'
    have hq_eq : 1 + (3 / 7 : ℝ) * ((g.aNum : ℝ) / (g.aDen : ℝ)) =
        (7 * (g.aDen : ℝ) + 3 * (g.aNum : ℝ)) / (7 * (g.aDen : ℝ)) := by field_simp [haD_ne]
    rw [hq_eq, div_pow, div_div_div_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcast : ((g.wNum * g.aDen * (7 * g.aDen + 3 * g.aNum) : ℕ) : ℝ) ≤
        ((7 * g.aNum * g.aNum * g.wDen : ℕ) : ℝ) := by exact_mod_cast hwIneq
    push_cast at hcast
    nlinarith [Nat.cast_pos (α := ℝ).mpr haD]
  have hpow1 := Real.rpow_le_rpow_of_exponent_le hD_ge1 hw_ge
  have hpow2 : (g.rNum : ℝ) / (g.rDen : ℝ) ≤
      ((dNum : ℝ) / (dDen : ℝ)) ^ ((g.wNum : ℝ) / (g.wDen : ℝ)) := by
    have hpw : ((g.rNum : ℝ) / (g.rDen : ℝ)) ^ g.wDen ≤
        (((dNum : ℝ) / (dDen : ℝ)) ^ ((g.wNum : ℝ) / (g.wDen : ℝ))) ^ g.wDen := by
      rw [← Real.rpow_natCast (((dNum : ℝ) / (dDen : ℝ)) ^ ((g.wNum : ℝ) / (g.wDen : ℝ))) g.wDen,
          ← Real.rpow_mul hD_pos.le,
          div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hwD.ne'), Real.rpow_natCast,
          div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast hrIneq
    exact le_of_pow_le_pow_left₀ hwD.ne' (Real.rpow_nonneg hD_pos.le _) hpw
  exact ⟨haPos, haLe1, hrPos, hpow2.trans hpow1, haD, hrD⟩

/-- Pointwise coordinate bounds for `λ ≥ 0` (`checkBotGridOkLinPos`):
for every `u ∈ (0, 1]`,
1. `C_out * u^(2/n) * C^(w_lin u) ≤ speedWeightLin u`,
2. `C_in * u^(2/n) * C^(w_lin u) ≤ 1`. -/
theorem botCoordLinPos_ge {n cNum cDen cbNum cbDen ciNum ciDen : ℕ} (hn : 0 < n)
    {grid : List LinGridPt}
    (hgrid : checkBotGridOkLinPos n cNum cDen cbNum cbDen ciNum ciDen grid = true)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ((cbNum : ℝ) / (cbDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) *
        ((cNum : ℝ) / (cDen : ℝ)) ^ rppWLin u ≤ speedWeightLin u ∧
    ((ciNum : ℝ) / (ciDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) *
        ((cNum : ℝ) / (cDen : ℝ)) ^ rppWLin u ≤ 1 := by
  cases grid with
  | nil => simp [checkBotGridOkLinPos] at hgrid
  | cons g0 rest =>
    unfold checkBotGridOkLinPos at hgrid
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hgrid
    rcases hgrid with ⟨⟨⟨hcD, hcGe, hcbN, hcbD, hciN, hciD, hciPow, hg0Ineq⟩, hpts⟩, hchain⟩
    have hC_ge1 : (1 : ℝ) ≤ (cNum : ℝ) / (cDen : ℝ) :=
      (one_le_div (Nat.cast_pos.mpr hcD)).mpr (by exact_mod_cast hcGe)
    have hC_pos : (0 : ℝ) < (cNum : ℝ) / (cDen : ℝ) := lt_of_lt_of_le one_pos hC_ge1
    have hcb_pos : (0 : ℝ) < (cbNum : ℝ) / (cbDen : ℝ) := by positivity
    have hci_pos : (0 : ℝ) < (ciNum : ℝ) / (ciDen : ℝ) := by positivity
    constructor
    · -- Walk the grid to find which subinterval contains `u`
      have hwalk : ∀ (g : LinGridPt) (l : List LinGridPt),
          (∀ p ∈ g :: l, checkLinGridPtPos cNum cDen p = true) →
          checkLinGridChainPos n cbNum cbDen (g :: l) = true →
          (g.aNum : ℝ) / (g.aDen : ℝ) < u →
          ((cbNum : ℝ) / (cbDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) *
              ((cNum : ℝ) / (cDen : ℝ)) ^ rppWLin u ≤ speedWeightLin u := by
        intro g l
        induction l generalizing g with
        | nil =>
          intro hps hch hgt
          unfold checkLinGridChainPos at hch
          have heq : g.aNum = g.aDen := decide_eq_true_eq.mp hch
          have hpt := linGridPtPos_sound hcD hcGe (hps g List.mem_cons_self)
          have haD_ne : (g.aDen : ℝ) ≠ 0 := by
            have := hpt.1; intro h0; rw [h0, div_zero] at this; linarith
          have ha1 : (g.aNum : ℝ) / (g.aDen : ℝ) = 1 := by rw [heq, div_self haD_ne]
          linarith
        | cons g2 rs ih =>
          intro hps hch hgt
          unfold checkLinGridChainPos at hch
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hch
          rcases hch with ⟨⟨_, hstep⟩, hch_rest⟩
          by_cases hle2 : u ≤ (g2.aNum : ℝ) / (g2.aDen : ℝ)
          · have hpt1 := linGridPtPos_sound hcD hcGe (hps g List.mem_cons_self)
            have hpt2 := linGridPtPos_sound hcD hcGe (hps g2 (List.mem_cons_of_mem _ List.mem_cons_self))
            have hgaD : 0 < g.aDen := hpt1.2.2.2.2.1
            have hg2aD : 0 < g2.aDen := hpt2.2.2.2.2.1
            have hg2rD : 0 < g2.rDen := hpt2.2.2.2.2.2
            have hq1_le : speedWeightLin ((g.aNum : ℝ) / (g.aDen : ℝ)) ≤ speedWeightLin u :=
              speedWeightLin_mono hgt.le
            have hCw_le : ((cNum : ℝ) / (cDen : ℝ)) ^ rppWLin u ≤ (g2.rNum : ℝ) / (g2.rDen : ℝ) :=
              (Real.rpow_le_rpow_of_exponent_le hC_ge1 (rppWLin_mono hu0.le hle2)).trans hpt2.2.2.2.1
            have hu_rpow : u ^ ((2 : ℝ) / (n : ℝ)) ≤ ((g2.aNum : ℝ) / (g2.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) :=
              Real.rpow_le_rpow hu0.le hle2 (by positivity)
            have hprod_le :
                ((cbNum : ℝ) / (cbDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) * ((cNum : ℝ) / (cDen : ℝ)) ^ rppWLin u ≤
                  ((cbNum : ℝ) / (cbDen : ℝ)) * ((g2.aNum : ℝ) / (g2.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
                    ((g2.rNum : ℝ) / (g2.rDen : ℝ)) := by
              have h1 := mul_le_mul_of_nonneg_left hu_rpow hcb_pos.le
              exact mul_le_mul h1 hCw_le (Real.rpow_nonneg hC_pos.le _) (by positivity)
            have hmain_le :
                ((cbNum : ℝ) / (cbDen : ℝ)) * ((g2.aNum : ℝ) / (g2.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
                    ((g2.rNum : ℝ) / (g2.rDen : ℝ)) ≤ speedWeightLin ((g.aNum : ℝ) / (g.aDen : ℝ)) := by
              have hq1_pos : 0 < speedWeightLin ((g.aNum : ℝ) / (g.aDen : ℝ)) :=
                speedWeightLin_pos hpt1.1.le
              have hpow :
                  (((cbNum : ℝ) / (cbDen : ℝ)) * ((g2.aNum : ℝ) / (g2.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
                    ((g2.rNum : ℝ) / (g2.rDen : ℝ))) ^ n ≤
                  (speedWeightLin ((g.aNum : ℝ) / (g.aDen : ℝ))) ^ n := by
                rw [mul_pow, mul_pow,
                    ← Real.rpow_natCast (((g2.aNum : ℝ) / (g2.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) n,
                    ← Real.rpow_mul hpt2.1.le,
                    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
                    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                have hq1_eq : speedWeightLin ((g.aNum : ℝ) / (g.aDen : ℝ)) =
                    ((7 * g.aDen + 3 * g.aNum : ℕ) : ℝ) / ((7 * g.aDen : ℕ) : ℝ) := by
                  unfold speedWeightLin
                  have haD_ne : (g.aDen : ℝ) ≠ 0 := by
                    intro h0; have := hpt1.1; rw [h0, div_zero] at this; linarith
                  push_cast; field_simp [haD_ne]
                rw [hq1_eq, div_pow, div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm,
                    div_le_div_iff₀ (by positivity) (by positivity)]
                have hcast :
                    ((cbNum ^ n * g2.aNum ^ 2 * g2.rNum ^ n * (7 * g.aDen) ^ n : ℕ) : ℝ) ≤
                    ((cbDen ^ n * g2.aDen ^ 2 * g2.rDen ^ n * (7 * g.aDen + 3 * g.aNum) ^ n : ℕ) : ℝ) := by
                  exact_mod_cast hstep
                have hL_eq : (cbNum : ℝ) ^ n * (g2.aNum : ℝ) ^ 2 * (g2.rNum : ℝ) ^ n * ((7 * g.aDen : ℕ) : ℝ) ^ n =
                    ((cbNum ^ n * g2.aNum ^ 2 * g2.rNum ^ n * (7 * g.aDen) ^ n : ℕ) : ℝ) := by push_cast; ring
                have hR_eq : ((7 * g.aDen + 3 * g.aNum : ℕ) : ℝ) ^ n *
                      ((cbDen : ℝ) ^ n * (g2.aDen : ℝ) ^ 2 * (g2.rDen : ℝ) ^ n) =
                    ((cbDen ^ n * g2.aDen ^ 2 * g2.rDen ^ n * (7 * g.aDen + 3 * g.aNum) ^ n : ℕ) : ℝ) := by push_cast; ring
                rw [hL_eq, hR_eq]; exact hcast
              exact le_of_pow_le_pow_left₀ hn.ne' hq1_pos.le hpow
            exact hprod_le.trans (hmain_le.trans hq1_le)
          · exact ih g2 (fun p hp => hps p (List.mem_cons_of_mem _ hp)) hch_rest (lt_of_not_ge hle2)
      -- First check `u ≤ g0.a`; otherwise enter `hwalk`!
      by_cases hle0 : u ≤ (g0.aNum : ℝ) / (g0.aDen : ℝ)
      · have hpt0 := linGridPtPos_sound hcD hcGe (hpts g0 List.mem_cons_self)
        have hg0aD : 0 < g0.aDen := hpt0.2.2.2.2.1
        have hg0rD : 0 < g0.rDen := hpt0.2.2.2.2.2
        have hCw_le : ((cNum : ℝ) / (cDen : ℝ)) ^ rppWLin u ≤ (g0.rNum : ℝ) / (g0.rDen : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hC_ge1 (rppWLin_mono hu0.le hle0)).trans hpt0.2.2.2.1
        have hu_rpow : u ^ ((2 : ℝ) / (n : ℝ)) ≤ ((g0.aNum : ℝ) / (g0.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) :=
          Real.rpow_le_rpow hu0.le hle0 (by positivity)
        have hprod_le :
            ((cbNum : ℝ) / (cbDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) * ((cNum : ℝ) / (cDen : ℝ)) ^ rppWLin u ≤
              ((cbNum : ℝ) / (cbDen : ℝ)) * ((g0.aNum : ℝ) / (g0.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
                ((g0.rNum : ℝ) / (g0.rDen : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu_rpow hcb_pos.le) hCw_le
            (Real.rpow_nonneg hC_pos.le _) (by positivity)
        have hle1 : ((cbNum : ℝ) / (cbDen : ℝ)) * ((g0.aNum : ℝ) / (g0.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
            ((g0.rNum : ℝ) / (g0.rDen : ℝ)) ≤ 1 := by
          have hpow : (((cbNum : ℝ) / (cbDen : ℝ)) * ((g0.aNum : ℝ) / (g0.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
              ((g0.rNum : ℝ) / (g0.rDen : ℝ))) ^ n ≤ (1 : ℝ) ^ n := by
            rw [one_pow, mul_pow, mul_pow,
                ← Real.rpow_natCast (((g0.aNum : ℝ) / (g0.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) n,
                ← Real.rpow_mul hpt0.1.le,
                div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
                show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm,
                div_le_one (by positivity)]
            have hcast : ((cbNum ^ n * g0.aNum ^ 2 * g0.rNum ^ n : ℕ) : ℝ) ≤
                ((cbDen ^ n * g0.aDen ^ 2 * g0.rDen ^ n : ℕ) : ℝ) := by exact_mod_cast hg0Ineq
            push_cast at hcast; linarith
          exact le_of_pow_le_pow_left₀ hn.ne' zero_le_one hpow
        exact hprod_le.trans (hle1.trans (one_le_speedWeightLin hu0.le))
      · exact hwalk g0 rest hpts hchain (lt_of_not_ge hle0)
    · -- Second bound: `C_in * u^(2/n) * C^(w_lin u) ≤ 1` using `u ≤ 1`, `w_lin u ≤ 7/10`, `ci^10 * c^7 ≤ 1`
      have hu_rpow : u ^ ((2 : ℝ) / (n : ℝ)) ≤ 1 := Real.rpow_le_one hu0.le hu1 (by positivity)
      have hCw_le : ((cNum : ℝ) / (cDen : ℝ)) ^ rppWLin u ≤ ((cNum : ℝ) / (cDen : ℝ)) ^ (7 / 10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hC_ge1 (rppWLin_bounds hu0.le hu1).2
      have hci_le : ((ciNum : ℝ) / (ciDen : ℝ)) * ((cNum : ℝ) / (cDen : ℝ)) ^ (7 / 10 : ℝ) ≤ 1 := by
        have hpow : (((ciNum : ℝ) / (ciDen : ℝ)) * ((cNum : ℝ) / (cDen : ℝ)) ^ (7 / 10 : ℝ)) ^ 10 ≤
            (1 : ℝ) ^ 10 := by
          rw [one_pow, mul_pow,
              ← Real.rpow_natCast (((cNum : ℝ) / (cDen : ℝ)) ^ (7 / 10 : ℝ)) 10,
              ← Real.rpow_mul hC_pos.le,
              show (7 / 10 : ℝ) * (10 : ℕ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              div_pow, div_pow, div_mul_div_comm, div_le_one (by positivity)]
          have hcast : ((ciNum ^ 10 * cNum ^ 7 : ℕ) : ℝ) ≤ ((ciDen ^ 10 * cDen ^ 7 : ℕ) : ℝ) := by
            exact_mod_cast hciPow
          push_cast at hcast; linarith
        exact le_of_pow_le_pow_left₀ (by norm_num) zero_le_one hpow
      calc ((ciNum : ℝ) / (ciDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) * ((cNum : ℝ) / (cDen : ℝ)) ^ rppWLin u
          ≤ ((ciNum : ℝ) / (ciDen : ℝ)) * 1 * ((cNum : ℝ) / (cDen : ℝ)) ^ (7 / 10 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hu_rpow hci_pos.le) hCw_le
              (Real.rpow_nonneg hC_pos.le _) (by positivity)
        _ = ((ciNum : ℝ) / (ciDen : ℝ)) * ((cNum : ℝ) / (cDen : ℝ)) ^ (7 / 10 : ℝ) := by ring
        _ ≤ 1 := hci_le

/-- Pointwise coordinate bounds for `λ < 0` (`checkBotGridOkLinNeg`, `D = dNum / dDen ≥ 1`):
for every `u ∈ (0, 1]`,
1. `C_out * u^(2/n) ≤ speedWeightLin u * D^(w_lin u)`,
2. `C_in * u^(2/n) ≤ D^(w_lin u)`. -/
theorem botCoordLinNeg_ge {n dNum dDen cbNum cbDen ciNum ciDen : ℕ} (hn : 0 < n)
    {grid : List LinGridPt}
    (hgrid : checkBotGridOkLinNeg n dNum dDen cbNum cbDen ciNum ciDen grid = true)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ((cbNum : ℝ) / (cbDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) ≤
        speedWeightLin u * ((dNum : ℝ) / (dDen : ℝ)) ^ rppWLin u ∧
    ((ciNum : ℝ) / (ciDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) ≤
        ((dNum : ℝ) / (dDen : ℝ)) ^ rppWLin u := by
  cases grid with
  | nil => simp [checkBotGridOkLinNeg] at hgrid
  | cons g0 rest =>
    unfold checkBotGridOkLinNeg at hgrid
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hgrid
    rcases hgrid with ⟨⟨⟨hdD, hdGe, hcbN, hcbD, hciN, hciD, hg0b, hg0i⟩, hpts⟩, hchain⟩
    have hD_ge1 : (1 : ℝ) ≤ (dNum : ℝ) / (dDen : ℝ) :=
      (one_le_div (Nat.cast_pos.mpr hdD)).mpr (by exact_mod_cast hdGe)
    have hD_pos : (0 : ℝ) < (dNum : ℝ) / (dDen : ℝ) := lt_of_lt_of_le one_pos hD_ge1
    have hcb_pos : (0 : ℝ) < (cbNum : ℝ) / (cbDen : ℝ) := by positivity
    have hci_pos : (0 : ℝ) < (ciNum : ℝ) / (ciDen : ℝ) := by positivity
    have hDw_ge1 : (1 : ℝ) ≤ ((dNum : ℝ) / (dDen : ℝ)) ^ rppWLin u :=
      Real.one_le_rpow hD_ge1 (rppWLin_nonneg hu0.le)
    have hwalk : ∀ (g : LinGridPt) (l : List LinGridPt),
        (∀ p ∈ g :: l, checkLinGridPtNeg dNum dDen p = true) →
        checkLinGridChainNeg n cbNum cbDen ciNum ciDen (g :: l) = true →
        (g.aNum : ℝ) / (g.aDen : ℝ) < u →
        ((cbNum : ℝ) / (cbDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) ≤
          speedWeightLin u * ((dNum : ℝ) / (dDen : ℝ)) ^ rppWLin u ∧
        ((ciNum : ℝ) / (ciDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) ≤
          ((dNum : ℝ) / (dDen : ℝ)) ^ rppWLin u := by
      intro g l
      induction l generalizing g with
      | nil =>
        intro hps hch hgt
        unfold checkLinGridChainNeg at hch
        have heq : g.aNum = g.aDen := decide_eq_true_eq.mp hch
        have hpt := linGridPtNeg_sound hdD hdGe (hps g List.mem_cons_self)
        have haD_ne : (g.aDen : ℝ) ≠ 0 := by
          have := hpt.1; intro h0; rw [h0, div_zero] at this; linarith
        have ha1 : (g.aNum : ℝ) / (g.aDen : ℝ) = 1 := by rw [heq, div_self haD_ne]
        linarith
      | cons g2 rs ih =>
        intro hps hch hgt
        unfold checkLinGridChainNeg at hch
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hch
        rcases hch with ⟨⟨_, hstepB, hstepI⟩, hch_rest⟩
        by_cases hle2 : u ≤ (g2.aNum : ℝ) / (g2.aDen : ℝ)
        · have hpt1 := linGridPtNeg_sound hdD hdGe (hps g List.mem_cons_self)
          have hpt2 := linGridPtNeg_sound hdD hdGe (hps g2 (List.mem_cons_of_mem _ List.mem_cons_self))
          have hgaD : 0 < g.aDen := hpt1.2.2.2.2.1
          have hgrD : 0 < g.rDen := hpt1.2.2.2.2.2
          have hg2aD : 0 < g2.aDen := hpt2.2.2.2.2.1
          have hq1_le : speedWeightLin ((g.aNum : ℝ) / (g.aDen : ℝ)) ≤ speedWeightLin u :=
            speedWeightLin_mono hgt.le
          have hr1_le : (g.rNum : ℝ) / (g.rDen : ℝ) ≤ ((dNum : ℝ) / (dDen : ℝ)) ^ rppWLin u :=
            hpt1.2.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le hD_ge1 (rppWLin_mono hpt1.1.le hgt.le))
          have hu_rpow : u ^ ((2 : ℝ) / (n : ℝ)) ≤ ((g2.aNum : ℝ) / (g2.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) :=
            Real.rpow_le_rpow hu0.le hle2 (by positivity)
          constructor
          · have hmainB :
                ((cbNum : ℝ) / (cbDen : ℝ)) * ((g2.aNum : ℝ) / (g2.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
                  speedWeightLin ((g.aNum : ℝ) / (g.aDen : ℝ)) * ((g.rNum : ℝ) / (g.rDen : ℝ)) := by
              have hq1_pos : 0 < speedWeightLin ((g.aNum : ℝ) / (g.aDen : ℝ)) :=
                speedWeightLin_pos hpt1.1.le
              have hpow :
                  (((cbNum : ℝ) / (cbDen : ℝ)) * ((g2.aNum : ℝ) / (g2.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) ^ n ≤
                  (speedWeightLin ((g.aNum : ℝ) / (g.aDen : ℝ)) * ((g.rNum : ℝ) / (g.rDen : ℝ))) ^ n := by
                rw [mul_pow, mul_pow,
                    ← Real.rpow_natCast (((g2.aNum : ℝ) / (g2.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) n,
                    ← Real.rpow_mul hpt2.1.le,
                    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
                    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                have hq1_eq : speedWeightLin ((g.aNum : ℝ) / (g.aDen : ℝ)) =
                    ((7 * g.aDen + 3 * g.aNum : ℕ) : ℝ) / ((7 * g.aDen : ℕ) : ℝ) := by
                  unfold speedWeightLin
                  have haD_ne : (g.aDen : ℝ) ≠ 0 := by
                    intro h0; have := hpt1.1; rw [h0, div_zero] at this; linarith
                  push_cast; field_simp [haD_ne]
                rw [hq1_eq, div_pow, div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm,
                    div_le_div_iff₀ (by positivity) (by positivity)]
                have hcast :
                    ((cbNum ^ n * g2.aNum ^ 2 * g.rDen ^ n * (7 * g.aDen) ^ n : ℕ) : ℝ) ≤
                    ((cbDen ^ n * g2.aDen ^ 2 * g.rNum ^ n * (7 * g.aDen + 3 * g.aNum) ^ n : ℕ) : ℝ) := by
                  exact_mod_cast hstepB
                have hL_eq : (cbNum : ℝ) ^ n * (g2.aNum : ℝ) ^ 2 * (((7 * g.aDen : ℕ) : ℝ) ^ n * (g.rDen : ℝ) ^ n) =
                    ((cbNum ^ n * g2.aNum ^ 2 * g.rDen ^ n * (7 * g.aDen) ^ n : ℕ) : ℝ) := by push_cast; ring
                have hR_eq : ((7 * g.aDen + 3 * g.aNum : ℕ) : ℝ) ^ n * (g.rNum : ℝ) ^ n *
                      ((cbDen : ℝ) ^ n * (g2.aDen : ℝ) ^ 2) =
                    ((cbDen ^ n * g2.aDen ^ 2 * g.rNum ^ n * (7 * g.aDen + 3 * g.aNum) ^ n : ℕ) : ℝ) := by push_cast; ring
                rw [hL_eq, hR_eq]; exact hcast
              exact le_of_pow_le_pow_left₀ hn.ne' (mul_pos hq1_pos hpt1.2.2.1).le hpow
            exact (mul_le_mul_of_nonneg_left hu_rpow hcb_pos.le).trans
              (hmainB.trans (mul_le_mul hq1_le hr1_le hpt1.2.2.1.le (speedWeightLin_pos hu0.le).le))
          · have hmainI :
                ((ciNum : ℝ) / (ciDen : ℝ)) * ((g2.aNum : ℝ) / (g2.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
                  (g.rNum : ℝ) / (g.rDen : ℝ) := by
              have hpow :
                  (((ciNum : ℝ) / (ciDen : ℝ)) * ((g2.aNum : ℝ) / (g2.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) ^ n ≤
                  ((g.rNum : ℝ) / (g.rDen : ℝ)) ^ n := by
                rw [mul_pow,
                    ← Real.rpow_natCast (((g2.aNum : ℝ) / (g2.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) n,
                    ← Real.rpow_mul hpt2.1.le,
                    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
                    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                    div_pow, div_pow, div_pow, div_mul_div_comm,
                    div_le_div_iff₀ (by positivity) (by positivity)]
                have hcast : ((ciNum ^ n * g2.aNum ^ 2 * g.rDen ^ n : ℕ) : ℝ) ≤
                    ((ciDen ^ n * g2.aDen ^ 2 * g.rNum ^ n : ℕ) : ℝ) := by exact_mod_cast hstepI
                push_cast at hcast; linarith
              exact le_of_pow_le_pow_left₀ hn.ne' hpt1.2.2.1.le hpow
            exact (mul_le_mul_of_nonneg_left hu_rpow hci_pos.le).trans (hmainI.trans hr1_le)
        · exact ih g2 (fun p hp => hps p (List.mem_cons_of_mem _ hp)) hch_rest (lt_of_not_ge hle2)
    by_cases hle0 : u ≤ (g0.aNum : ℝ) / (g0.aDen : ℝ)
    · have hpt0 := linGridPtNeg_sound hdD hdGe (hpts g0 List.mem_cons_self)
      have hg0aD : 0 < g0.aDen := hpt0.2.2.2.2.1
      have hu_rpow : u ^ ((2 : ℝ) / (n : ℝ)) ≤ ((g0.aNum : ℝ) / (g0.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) :=
        Real.rpow_le_rpow hu0.le hle0 (by positivity)
      constructor
      · have hle1 : ((cbNum : ℝ) / (cbDen : ℝ)) * ((g0.aNum : ℝ) / (g0.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤ 1 := by
          have hpow : (((cbNum : ℝ) / (cbDen : ℝ)) * ((g0.aNum : ℝ) / (g0.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) ^ n ≤
              (1 : ℝ) ^ n := by
            rw [one_pow, mul_pow,
                ← Real.rpow_natCast (((g0.aNum : ℝ) / (g0.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) n,
                ← Real.rpow_mul hpt0.1.le,
                div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
                show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                div_pow, div_pow, div_mul_div_comm, div_le_one (by positivity)]
            have hcast : ((cbNum ^ n * g0.aNum ^ 2 : ℕ) : ℝ) ≤ ((cbDen ^ n * g0.aDen ^ 2 : ℕ) : ℝ) := by
              exact_mod_cast hg0b
            push_cast at hcast; linarith
          exact le_of_pow_le_pow_left₀ hn.ne' zero_le_one hpow
        have h1_le : (1 : ℝ) ≤ speedWeightLin u * ((dNum : ℝ) / (dDen : ℝ)) ^ rppWLin u := by
          nlinarith [one_le_speedWeightLin hu0.le, hDw_ge1]
        exact (mul_le_mul_of_nonneg_left hu_rpow hcb_pos.le).trans (hle1.trans h1_le)
      · have hle1 : ((ciNum : ℝ) / (ciDen : ℝ)) * ((g0.aNum : ℝ) / (g0.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤ 1 := by
          have hpow : (((ciNum : ℝ) / (ciDen : ℝ)) * ((g0.aNum : ℝ) / (g0.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) ^ n ≤
              (1 : ℝ) ^ n := by
            rw [one_pow, mul_pow,
                ← Real.rpow_natCast (((g0.aNum : ℝ) / (g0.aDen : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) n,
                ← Real.rpow_mul hpt0.1.le,
                div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
                show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                div_pow, div_pow, div_mul_div_comm, div_le_one (by positivity)]
            have hcast : ((ciNum ^ n * g0.aNum ^ 2 : ℕ) : ℝ) ≤ ((ciDen ^ n * g0.aDen ^ 2 : ℕ) : ℝ) := by
              exact_mod_cast hg0i
            push_cast at hcast; linarith
          exact le_of_pow_le_pow_left₀ hn.ne' zero_le_one hpow
        exact (mul_le_mul_of_nonneg_left hu_rpow hci_pos.le).trans (hle1.trans hDw_ge1)
    · exact hwalk g0 rest hpts hchain (lt_of_not_ge hle0)

private theorem fin_prod_split2_lin {n a b : ℕ} (hab : a + b = n) (f : Fin n → ℝ) :
    (∏ i : Fin n, f i) =
      (∏ i : Fin a, f ⟨i.1, by omega⟩) * (∏ j : Fin b, f ⟨a + j.1, by omega⟩) := by
  have heq : n = a + b := hab.symm
  have h1 := Fin.prod_univ_add (a := a) (b := b) (fun k : Fin (a + b) => f ⟨k.1, by omega⟩)
  have hL : (∏ i : Fin n, f i) = ∏ k : Fin (a + b), f ⟨k.1, by omega⟩ :=
    Fintype.prod_equiv (finCongr heq) _ _ (fun i => by simp)
  rw [hL, h1]; rfl

/-- Split `∏ i : Fin n, f i = f 0 * (∏ i : Fin (r - 1), f (1 + i)) * (∏ j : Fin (n - r), f (r + j))`. -/
private theorem fin_prod_split_direct {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) (f : Fin n → ℝ) :
    (∏ i : Fin n, f i) =
      f ⟨0, by omega⟩ *
      (∏ i : Fin (r - 1), f ⟨1 + i.1, by omega⟩) *
      (∏ j : Fin (n - r), f ⟨r + j.1, by omega⟩) := by
  have h1 := fin_prod_split2_lin (a := r) (b := n - r) (by omega) f
  have h2 := fin_prod_split2_lin (a := 1) (b := r - 1) (by omega)
    (fun i : Fin r => f ⟨i.1, by omega⟩)
  simp only [Fin.prod_univ_one] at h2
  simpa [h2] using h1

/-- Split `∏ i : Fin n, f i = f 0 * (∏ i : Fin r, f (1 + i)) * (∏ j : Fin (n - 1 - r), f (r + 1 + j))`
for `SchurWJensen` (indices `0` has `u 0 = 1`, `1..r` are `r` inside coords, `r+1..n-1` are `n - 1 - r` outside coords!). -/
private theorem fin_prod_split_schur {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) (f : Fin n → ℝ) :
    (∏ i : Fin n, f i) =
      f ⟨0, by omega⟩ *
      (∏ i : Fin r, f ⟨1 + i.1, by omega⟩) *
      (∏ j : Fin (n - 1 - r), f ⟨r + 1 + j.1, by omega⟩) := by
  have h1 := fin_prod_split2_lin (a := r + 1) (b := n - 1 - r) (by omega) f
  have h2 := fin_prod_split2_lin (a := 1) (b := r) (by omega)
    (fun i : Fin (r + 1) => f ⟨i.1, by omega⟩)
  simp only [Fin.prod_univ_one] at h2
  simpa [h2] using h1

private theorem fin_sum_split_direct {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) =
      f ⟨0, by omega⟩ +
      (∑ i : Fin (r - 1), f ⟨1 + i.1, by omega⟩) +
      (∑ j : Fin (n - r), f ⟨r + j.1, by omega⟩) := by
  have h1 : (∑ i : Fin n, f i) =
      (∑ i : Fin r, f ⟨i.1, by omega⟩) + (∑ j : Fin (n - r), f ⟨r + j.1, by omega⟩) := by
    have heq : n = r + (n - r) := (Nat.add_sub_of_le hrn.le).symm
    have := Fin.sum_univ_add (a := r) (b := n - r) (fun k : Fin (r + (n - r)) => f ⟨k.1, by omega⟩)
    have hL : (∑ i : Fin n, f i) = ∑ k : Fin (r + (n - r)), f ⟨k.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr heq) _ _ (fun i => by simp)
    rw [hL, this]; rfl
  have h2 : (∑ i : Fin r, f ⟨i.1, by omega⟩) =
      f ⟨0, by omega⟩ + ∑ i : Fin (r - 1), f ⟨1 + i.1, by omega⟩ := by
    have heq : r = 1 + (r - 1) := (Nat.add_sub_of_le hr).symm
    have := Fin.sum_univ_add (a := 1) (b := r - 1) (fun k : Fin (1 + (r - 1)) => f ⟨k.1, by omega⟩)
    have hL : (∑ i : Fin r, f ⟨i.1, by omega⟩) = ∑ k : Fin (1 + (r - 1)), f ⟨k.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr heq) _ _ (fun i => by simp)
    rw [hL, this, Fin.sum_univ_one]; rfl
  rw [h1, h2]

private theorem fin_sum_split_schur {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) =
      f ⟨0, by omega⟩ +
      (∑ i : Fin r, f ⟨1 + i.1, by omega⟩) +
      (∑ j : Fin (n - 1 - r), f ⟨r + 1 + j.1, by omega⟩) := by
  have h1 : (∑ i : Fin n, f i) =
      (∑ i : Fin (r + 1), f ⟨i.1, by omega⟩) + (∑ j : Fin (n - 1 - r), f ⟨r + 1 + j.1, by omega⟩) := by
    have heq : n = (r + 1) + (n - 1 - r) := by omega
    have := Fin.sum_univ_add (a := r + 1) (b := n - 1 - r)
      (fun k : Fin ((r + 1) + (n - 1 - r)) => f ⟨k.1, by omega⟩)
    have hL : (∑ i : Fin n, f i) = ∑ k : Fin ((r + 1) + (n - 1 - r)), f ⟨k.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr heq) _ _ (fun i => by simp)
    rw [hL, this]; rfl
  have h2 : (∑ i : Fin (r + 1), f ⟨i.1, by omega⟩) =
      f ⟨0, by omega⟩ + ∑ i : Fin r, f ⟨1 + i.1, by omega⟩ := by
    have heq : r + 1 = 1 + r := by omega
    have := Fin.sum_univ_add (a := 1) (b := r) (fun k : Fin (1 + r) => f ⟨k.1, by omega⟩)
    have hL : (∑ i : Fin (r + 1), f ⟨i.1, by omega⟩) = ∑ k : Fin (1 + r), f ⟨k.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr heq) _ _ (fun i => by simp)
    rw [hL, this, Fin.sum_univ_one]; rfl
  rw [h1, h2]

private theorem rpow_prod_eq_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a t))
          (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem rpow_sum_eq_prod_rpow {ι : Type*} (s : Finset ι) (b : ℝ) (hb : 0 < b) (f : ι → ℝ) :
    b ^ (∑ i ∈ s, f i) = ∏ i ∈ s, b ^ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Real.rpow_add hb, ih]

/-- **Direct-W `λ ≥ 0` Certificate Theorem (`direct_W_lin_pos_of_grid`):** -/
theorem direct_W_lin_pos_of_grid {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hrn : r < n)
    {W_lo H_val : ℚ} {cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen : ℕ}
    {grid : List LinGridPt}
    (hgrid : checkBotGridOkLinPos n cNum cDen cbNum cbDen ciNum ciDen grid = true)
    (htail : checkDirectWLinPosTail n r W_lo H_val cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hWlo : (W_lo : ℝ) ≤ totalWLin u) :
    (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) ≤
      totalWLin u * ∏ j : Fin (n - r), speedWeightLin (u ⟨r + j.1, by omega⟩) := by
  have hgrid_pars : 0 < cDen ∧ cDen ≤ cNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen := by
    cases grid with
    | nil => simp [checkBotGridOkLinPos] at hgrid
    | cons g0 rest =>
      unfold checkBotGridOkLinPos at hgrid
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgrid
      exact ⟨hgrid.1.1.1, hgrid.1.1.2.1, hgrid.1.1.2.2.1, hgrid.1.1.2.2.2.1,
        hgrid.1.1.2.2.2.2.1, hgrid.1.1.2.2.2.2.2.1⟩
  rcases hgrid_pars with ⟨hcD, hcGe, hcbN, hcbD, hciN, hciD⟩
  unfold checkDirectWLinPosTail at htail
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
  rcases htail with ⟨⟨_, _, _, hWlo_7, hHpos, hHle⟩, hRlo_chk⟩
  set C : ℝ := (cNum : ℝ) / (cDen : ℝ)
  set cb : ℝ := (cbNum : ℝ) / (cbDen : ℝ)
  set ci : ℝ := (ciNum : ℝ) / (ciDen : ℝ)
  set R_lo : ℝ := (R_lo_num : ℝ) / (R_lo_den : ℝ)
  have hC_ge1 : 1 ≤ C := (one_le_div (Nat.cast_pos.mpr hcD)).mpr (by exact_mod_cast hcGe)
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos hC_ge1
  have hRlo_le : R_lo ≤ C ^ ((W_lo : ℝ) - 7 / 10) := by
    have h1 := rat_le_rpow_of_nat hcD hcGe hRlo_chk
    simpa [R_lo, C] using h1
  have hC_mono : C ^ ((W_lo : ℝ) - 7 / 10) ≤ C ^ (totalWLin u - 7 / 10) :=
    Real.rpow_le_rpow_of_exponent_le hC_ge1 (by linarith)
  have hW_rest : totalWLin u - 7 / 10 =
      (∑ i : Fin (r - 1), rppWLin (u ⟨1 + i.1, by omega⟩)) +
      (∑ j : Fin (n - r), rppWLin (u ⟨r + j.1, by omega⟩)) := by
    have hs := fin_sum_split_direct hr hrn (fun i => rppWLin (u i))
    change (∑ i : Fin n, rppWLin (u i)) - 7 / 10 = _
    rw [hs, hu0, rppWLin_one]; ring
  have hpow_split : C ^ (totalWLin u - 7 / 10) =
      (∏ i : Fin (r - 1), C ^ rppWLin (u ⟨1 + i.1, by omega⟩)) *
      (∏ j : Fin (n - r), C ^ rppWLin (u ⟨r + j.1, by omega⟩)) := by
    rw [hW_rest, Real.rpow_add hC_pos, rpow_sum_eq_prod_rpow _ C hC_pos,
        rpow_sum_eq_prod_rpow _ C hC_pos]
  have hu_prod_split : (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) =
      (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
      (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) := by
    rw [rpow_prod_eq_prod_rpow _ _ (fun i _ => (hu i).1.le),
        fin_prod_split_direct hr hrn (fun i => (u i) ^ ((2 : ℝ) / (n : ℝ))),
        hu0, Real.one_rpow, one_mul]
  have hprod_in :
      ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
        (∏ i : Fin (r - 1), C ^ rppWLin (u ⟨1 + i.1, by omega⟩)) ≤ 1 := by
    have hpow : ci ^ (r - 1) = ∏ _i : Fin (r - 1), ci := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_one₀ (fun i _ => ?_) (fun i _ => ?_)
    · exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
        (Real.rpow_nonneg hC_pos.le _)
    · exact (botCoordLinPos_ge (by omega) hgrid (hu _).1 (hu _).2).2
  have hprod_out :
      cb ^ (n - r) * (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
        (∏ j : Fin (n - r), C ^ rppWLin (u ⟨r + j.1, by omega⟩)) ≤
      ∏ j : Fin (n - r), speedWeightLin (u ⟨r + j.1, by omega⟩) := by
    have hpow : cb ^ (n - r) = ∏ _j : Fin (n - r), cb := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
    · exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
        (Real.rpow_nonneg hC_pos.le _)
    · exact (botCoordLinPos_ge (by omega) hgrid (hu _).1 (hu _).2).1
  have hH_leR : (H_val : ℝ) ≤ (W_lo : ℝ) * R_lo * cb ^ (n - r) * ci ^ (r - 1) := by
    have hcast : ((H_val : ℚ) : ℝ) ≤
        ((W_lo * ((R_lo_num : ℚ) / (R_lo_den : ℚ)) * ((cbNum : ℚ) / (cbDen : ℚ)) ^ (n - r) *
          ((ciNum : ℚ) / (ciDen : ℚ)) ^ (r - 1) : ℚ) : ℝ) := Rat.cast_le.mpr hHle
    simpa [R_lo, cb, ci] using hcast
  have hWlo_pos : (0 : ℝ) < (W_lo : ℝ) := by
    have h7 : (((7 / 10 : ℚ) : ℚ) : ℝ) ≤ (W_lo : ℝ) := Rat.cast_le.mpr hWlo_7
    push_cast at h7; linarith
  have hRlo_pos : 0 < R_lo := by
    unfold checkRatLePowNat at hRlo_chk; simp only [decide_eq_true_eq] at hRlo_chk
    rcases hRlo_chk with ⟨hRN, hRD, _, _⟩
    dsimp [R_lo]; positivity
  have hprod_out_nn : 0 ≤ cb ^ (n - r) *
      (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
      (∏ j : Fin (n - r), C ^ rppWLin (u ⟨r + j.1, by omega⟩)) := by
    refine mul_nonneg (mul_nonneg (by positivity) ?_) ?_
    · exact Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hu _).1.le _
    · exact Finset.prod_nonneg fun j _ => Real.rpow_nonneg hC_pos.le _
  calc (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
      ≤ ((W_lo : ℝ) * R_lo * cb ^ (n - r) * ci ^ (r - 1)) *
          (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hH_leR (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ ≤ (totalWLin u * C ^ (totalWLin u - 7 / 10) * cb ^ (n - r) * ci ^ (r - 1)) *
          (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) := by
        have hWR : (W_lo : ℝ) * R_lo ≤ totalWLin u * C ^ (totalWLin u - 7 / 10) :=
          mul_le_mul hWlo (hRlo_le.trans hC_mono) hRlo_pos.le (by linarith)
        have h1 : (W_lo : ℝ) * R_lo * cb ^ (n - r) * ci ^ (r - 1) ≤
            totalWLin u * C ^ (totalWLin u - 7 / 10) * cb ^ (n - r) * ci ^ (r - 1) := by
          have : 0 ≤ cb ^ (n - r) * ci ^ (r - 1) := by positivity
          nlinarith
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ = totalWLin u *
          (ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
            (∏ i : Fin (r - 1), C ^ rppWLin (u ⟨1 + i.1, by omega⟩))) *
          (cb ^ (n - r) * (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
            (∏ j : Fin (n - r), C ^ rppWLin (u ⟨r + j.1, by omega⟩))) := by
        rw [hpow_split, hu_prod_split]; ring
    _ ≤ totalWLin u * 1 * ∏ j : Fin (n - r), speedWeightLin (u ⟨r + j.1, by omega⟩) := by
        have h1 : totalWLin u *
            (ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
              (∏ i : Fin (r - 1), C ^ rppWLin (u ⟨1 + i.1, by omega⟩))) ≤ totalWLin u * 1 :=
          mul_le_mul_of_nonneg_left hprod_in (by linarith)
        exact mul_le_mul h1 hprod_out hprod_out_nn (by linarith)
    _ = totalWLin u * ∏ j : Fin (n - r), speedWeightLin (u ⟨r + j.1, by omega⟩) := by ring

/-- **Direct-W `λ < 0` Certificate Theorem (`direct_W_lin_neg_of_grid`):**
Uses `w_mul_inv_rpow_ge_min_endpoints` and `botCoordLinNeg_ge` (`D = dNum/dDen ≥ 1`). -/
theorem direct_W_lin_neg_of_grid {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hrn : r < n)
    {W_lo W_hi H_val : ℚ} {dNum dDen e_min_num e_min_den cbNum cbDen ciNum ciDen : ℕ}
    {grid : List LinGridPt}
    (hgrid : checkBotGridOkLinNeg n dNum dDen cbNum cbDen ciNum ciDen grid = true)
    (htail : checkDirectWLinNegTail n r W_lo W_hi H_val dNum dDen e_min_num e_min_den cbNum cbDen ciNum ciDen = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hWlo : (W_lo : ℝ) ≤ totalWLin u) (hWhi : totalWLin u ≤ (W_hi : ℝ)) :
    (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) ≤
      totalWLin u * ∏ j : Fin (n - r), speedWeightLin (u ⟨r + j.1, by omega⟩) := by
  have hgrid_pars : 0 < dDen ∧ dDen ≤ dNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen := by
    cases grid with
    | nil => simp [checkBotGridOkLinNeg] at hgrid
    | cons g0 rest =>
      unfold checkBotGridOkLinNeg at hgrid
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgrid
      exact ⟨hgrid.1.1.1, hgrid.1.1.2.1, hgrid.1.1.2.2.1, hgrid.1.1.2.2.2.1,
        hgrid.1.1.2.2.2.2.1, hgrid.1.1.2.2.2.2.2.1⟩
  rcases hgrid_pars with ⟨hdD, hdGe, hcbN, hcbD, hciN, hciD⟩
  unfold checkDirectWLinNegTail at htail
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
  rcases htail with ⟨⟨⟨_, _, _, hWlo_7, _, hHpos, hHle⟩, hElo⟩, hEhi⟩
  set D : ℝ := (dNum : ℝ) / (dDen : ℝ)
  set cb : ℝ := (cbNum : ℝ) / (cbDen : ℝ)
  set ci : ℝ := (ciNum : ℝ) / (ciDen : ℝ)
  set e_min : ℝ := (e_min_num : ℝ) / (e_min_den : ℝ)
  have hD_ge1 : 1 ≤ D := (one_le_div (Nat.cast_pos.mpr hdD)).mpr (by exact_mod_cast hdGe)
  have hD_pos : 0 < D := lt_of_lt_of_le one_pos hD_ge1
  have he_pos : 0 < e_min := by
    unfold checkRatLeWDivPowNat at hElo; simp only [decide_eq_true_eq] at hElo
    rcases hElo with ⟨heN, heD, _, _, _⟩
    dsimp [e_min]; positivity
  have hWlo_pos : (0 : ℝ) < (W_lo : ℝ) := by
    have h7 : (((7 / 10 : ℚ) : ℚ) : ℝ) ≤ (W_lo : ℝ) := Rat.cast_le.mpr hWlo_7
    push_cast at h7; linarith
  have h_lo_r : e_min ≤ (W_lo : ℝ) * D ^ (-((W_lo : ℝ) - 7 / 10)) := by
    simpa [e_min, D] using rat_le_w_mul_inv_rpow_of_nat hdD hdGe hElo
  have h_hi_r : e_min ≤ (W_hi : ℝ) * D ^ (-((W_hi : ℝ) - 7 / 10)) := by
    simpa [e_min, D] using rat_le_w_mul_inv_rpow_of_nat hdD hdGe hEhi
  have hE_conc : e_min ≤ totalWLin u * D ^ (-(totalWLin u - 7 / 10)) :=
    w_mul_inv_rpow_ge_min_endpoints hD_pos hWlo_pos hWlo hWhi he_pos h_lo_r h_hi_r
  have hW_rest : totalWLin u - 7 / 10 =
      (∑ i : Fin (r - 1), rppWLin (u ⟨1 + i.1, by omega⟩)) +
      (∑ j : Fin (n - r), rppWLin (u ⟨r + j.1, by omega⟩)) := by
    have hs := fin_sum_split_direct hr hrn (fun i => rppWLin (u i))
    change (∑ i : Fin n, rppWLin (u i)) - 7 / 10 = _
    rw [hs, hu0, rppWLin_one]; ring
  have hDpow_split : D ^ (totalWLin u - 7 / 10) =
      (∏ i : Fin (r - 1), D ^ rppWLin (u ⟨1 + i.1, by omega⟩)) *
      (∏ j : Fin (n - r), D ^ rppWLin (u ⟨r + j.1, by omega⟩)) := by
    rw [hW_rest, Real.rpow_add hD_pos, rpow_sum_eq_prod_rpow _ D hD_pos,
        rpow_sum_eq_prod_rpow _ D hD_pos]
  have hu_prod_split : (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) =
      (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
      (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) := by
    rw [rpow_prod_eq_prod_rpow _ _ (fun i _ => (hu i).1.le),
        fin_prod_split_direct hr hrn (fun i => (u i) ^ ((2 : ℝ) / (n : ℝ))),
        hu0, Real.one_rpow, one_mul]
  have hprod_in :
      ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) ≤
        ∏ i : Fin (r - 1), D ^ rppWLin (u ⟨1 + i.1, by omega⟩) := by
    have hpow : ci ^ (r - 1) = ∏ _i : Fin (r - 1), ci := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
      (fun i _ => (botCoordLinNeg_ge (by omega) hgrid (hu _).1 (hu _).2).2)
  have hprod_out :
      cb ^ (n - r) * (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) ≤
        (∏ j : Fin (n - r), speedWeightLin (u ⟨r + j.1, by omega⟩)) *
          (∏ j : Fin (n - r), D ^ rppWLin (u ⟨r + j.1, by omega⟩)) := by
    have hpow : cb ^ (n - r) = ∏ _j : Fin (n - r), cb := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
      (fun j _ => (botCoordLinNeg_ge (by omega) hgrid (hu _).1 (hu _).2).1)
  have hprod_out_nn : 0 ≤ cb ^ (n - r) *
      (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hu _).1.le _)
  have hprod_in_nn : 0 ≤ ci ^ (r - 1) *
      (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hu _).1.le _)
  have hH_leR : (H_val : ℝ) ≤ e_min * cb ^ (n - r) * ci ^ (r - 1) := by
    have hcast : ((H_val : ℚ) : ℝ) ≤
        ((((e_min_num : ℚ) / (e_min_den : ℚ)) * ((cbNum : ℚ) / (cbDen : ℚ)) ^ (n - r) *
          ((ciNum : ℚ) / (ciDen : ℚ)) ^ (r - 1) : ℚ) : ℝ) := Rat.cast_le.mpr hHle
    simpa [e_min, cb, ci] using hcast
  have hDinv_mul : D ^ (-(totalWLin u - 7 / 10)) * D ^ (totalWLin u - 7 / 10) = 1 := by
    rw [← Real.rpow_add hD_pos]; simp
  calc (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
      ≤ (e_min * cb ^ (n - r) * ci ^ (r - 1)) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hH_leR (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ ≤ (totalWLin u * D ^ (-(totalWLin u - 7 / 10))) *
          (ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) *
          (cb ^ (n - r) * (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) := by
        rw [hu_prod_split]
        have h1 : (e_min * cb ^ (n - r) * ci ^ (r - 1)) *
            ((∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
              (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) =
            e_min * (ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) *
              (cb ^ (n - r) * (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) := by ring
        rw [h1]
        have hnn : 0 ≤ (ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) *
            (cb ^ (n - r) * (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) :=
          mul_nonneg hprod_in_nn hprod_out_nn
        nlinarith [hE_conc]
    _ ≤ (totalWLin u * D ^ (-(totalWLin u - 7 / 10))) *
          (∏ i : Fin (r - 1), D ^ rppWLin (u ⟨1 + i.1, by omega⟩)) *
          ((∏ j : Fin (n - r), speedWeightLin (u ⟨r + j.1, by omega⟩)) *
            (∏ j : Fin (n - r), D ^ rppWLin (u ⟨r + j.1, by omega⟩))) := by
        have h1 : (totalWLin u * D ^ (-(totalWLin u - 7 / 10))) *
            (ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) ≤
            (totalWLin u * D ^ (-(totalWLin u - 7 / 10))) *
              (∏ i : Fin (r - 1), D ^ rppWLin (u ⟨1 + i.1, by omega⟩)) :=
          mul_le_mul_of_nonneg_left hprod_in (mul_nonneg (by linarith) (Real.rpow_nonneg hD_pos.le _))
        exact mul_le_mul h1 hprod_out hprod_out_nn
          (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hD_pos.le _))
            (Finset.prod_nonneg fun i _ => Real.rpow_nonneg hD_pos.le _))
    _ = totalWLin u * (D ^ (-(totalWLin u - 7 / 10)) * D ^ (totalWLin u - 7 / 10)) *
          ∏ j : Fin (n - r), speedWeightLin (u ⟨r + j.1, by omega⟩) := by
        rw [hDpow_split]; ring
    _ = totalWLin u * ∏ j : Fin (n - r), speedWeightLin (u ⟨r + j.1, by omega⟩) := by
        rw [hDinv_mul, mul_one]

/-- Jensen lower bound on `∑ u_i²` from `W_lo ≤ totalWLin u` and `u 0 = 1`. -/
private theorem sum_sq_ge_jensen_lin {n : ℕ} (hn : 1 ≤ n) {u0 : ℚ} (hu0_nn : 0 ≤ u0)
    {W_lo : ℚ} {u : Fin n → ℝ} (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hWlo : (W_lo : ℝ) ≤ totalWLin u) :
    (1 + (jensenAlphaLinQ u0 : ℝ) * ((W_lo : ℝ) - 7 / 10) -
      ((n - 1 : ℕ) : ℝ) * (jensenBetaLinQ u0 : ℝ)) ≤ ∑ i : Fin n, u i ^ 2 := by
  have hα_eq : (jensenAlphaLinQ u0 : ℝ) =
      2 * (1 + (3 / 7 : ℝ) * (u0 : ℝ)) ^ 2 / (2 + (3 / 7 : ℝ) * (u0 : ℝ)) := by
    unfold jensenAlphaLinQ; push_cast; rfl
  have hβ_eq : (jensenBetaLinQ u0 : ℝ) =
      (3 / 7 : ℝ) * (u0 : ℝ) ^ 3 / (2 + (3 / 7 : ℝ) * (u0 : ℝ)) := by
    unfold jensenBetaLinQ; push_cast; rfl
  have hα_nn : 0 ≤ (jensenAlphaLinQ u0 : ℝ) := by
    rw [hα_eq]; have : (0 : ℝ) ≤ (u0 : ℝ) := by exact_mod_cast hu0_nn
    positivity
  have hsplit_sq : ∑ i : Fin n, u i ^ 2 =
      1 + ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), u i ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => u i ^ 2) (Finset.mem_univ ⟨0, by omega⟩), hu0]
    norm_num
  have hsplit_W : totalWLin u - 7 / 10 =
      ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), rppWLin (u i) := by
    unfold totalWLin
    rw [← Finset.add_sum_erase Finset.univ (fun i => rppWLin (u i)) (Finset.mem_univ ⟨0, by omega⟩),
        hu0, rppWLin_one]
    ring
  have hcard : (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsum_tang :
      (jensenAlphaLinQ u0 : ℝ) * (totalWLin u - 7 / 10) -
        ((n - 1 : ℕ) : ℝ) * (jensenBetaLinQ u0 : ℝ) ≤
      ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), u i ^ 2 := by
    rw [hsplit_W, Finset.mul_sum]
    have hconst : ((n - 1 : ℕ) : ℝ) * (jensenBetaLinQ u0 : ℝ) =
        ∑ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (jensenBetaLinQ u0 : ℝ) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [hconst, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hα_eq, hβ_eq]
    exact sq_ge_jensen_tangent_lin (by exact_mod_cast hu0_nn) (hu i).1.le
  rw [hsplit_sq]
  have hmono : (jensenAlphaLinQ u0 : ℝ) * ((W_lo : ℝ) - 7 / 10) ≤
      (jensenAlphaLinQ u0 : ℝ) * (totalWLin u - 7 / 10) :=
    mul_le_mul_of_nonneg_left (by linarith) hα_nn
  linarith

/-- **Schur-W Jensen `λ ≥ 0` Certificate Theorem (`schur_W_jensen_lin_pos_of_grid`):** -/
theorem schur_W_jensen_lin_pos_of_grid {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hrn : r < n)
    {W_lo H_val : ℚ}
    {u0Num u0Den s2_lo_num s2_lo_den cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen : ℕ}
    {grid : List LinGridPt}
    (hgrid : checkBotGridOkLinPos n cNum cDen cbNum cbDen ciNum ciDen grid = true)
    (htail : checkSchurWJensenLinPosTail n r W_lo H_val u0Num u0Den s2_lo_num s2_lo_den
      cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hWlo : (W_lo : ℝ) ≤ totalWLin u) :
    (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) ≤
      (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), speedWeightLin (u ⟨r + 1 + j.1, by omega⟩) := by
  have hgrid_pars : 0 < cDen ∧ cDen ≤ cNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen := by
    cases grid with
    | nil => simp [checkBotGridOkLinPos] at hgrid
    | cons g0 rest =>
      unfold checkBotGridOkLinPos at hgrid
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgrid
      exact ⟨hgrid.1.1.1, hgrid.1.1.2.1, hgrid.1.1.2.2.1, hgrid.1.1.2.2.2.1,
        hgrid.1.1.2.2.2.2.1, hgrid.1.1.2.2.2.2.2.1⟩
  rcases hgrid_pars with ⟨hcD, hcGe, hcbN, hcbD, hciN, hciD⟩
  unfold checkSchurWJensenLinPosTail at htail
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
  rcases htail with ⟨⟨_, _, _, hWlo_7, _, hu0D, _, hs2N, hs2D, hs2_le, hHle⟩, hRlo_chk⟩
  set C : ℝ := (cNum : ℝ) / (cDen : ℝ)
  set cb : ℝ := (cbNum : ℝ) / (cbDen : ℝ)
  set ci : ℝ := (ciNum : ℝ) / (ciDen : ℝ)
  set R_lo : ℝ := (R_lo_num : ℝ) / (R_lo_den : ℝ)
  set s2_lo : ℝ := (s2_lo_num : ℝ) / (s2_lo_den : ℝ)
  set u0Q : ℚ := (u0Num : ℚ) / (u0Den : ℚ)
  have hC_ge1 : 1 ≤ C := (one_le_div (Nat.cast_pos.mpr hcD)).mpr (by exact_mod_cast hcGe)
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos hC_ge1
  have hs2_pos : 0 < s2_lo := by dsimp [s2_lo]; positivity
  have hRlo_pos : 0 < R_lo := by
    unfold checkRatLePowNat at hRlo_chk; simp only [decide_eq_true_eq] at hRlo_chk
    rcases hRlo_chk with ⟨hRN, hRD, _, _⟩
    dsimp [R_lo]; positivity
  have hs2_ge : s2_lo ≤ ∑ i : Fin n, u i ^ 2 := by
    have h1 := sum_sq_ge_jensen_lin (by omega) (show (0 : ℚ) ≤ u0Q by dsimp [u0Q]; positivity) hu0 hu hWlo
    have h2 : s2_lo ≤ 1 + (jensenAlphaLinQ u0Q : ℝ) * ((W_lo : ℝ) - 7 / 10) -
        ((n - 1 : ℕ) : ℝ) * (jensenBetaLinQ u0Q : ℝ) := by
      have hcast := Rat.cast_le (K := ℝ).mpr hs2_le
      simpa [s2_lo, u0Q] using hcast
    exact h2.trans h1
  have hRlo_le : R_lo ≤ C ^ (totalWLin u - 7 / 10) := by
    have h1 : R_lo ≤ C ^ ((W_lo : ℝ) - 7 / 10) := by
      simpa [R_lo, C] using rat_le_rpow_of_nat hcD hcGe hRlo_chk
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hC_ge1 (by linarith))
  have hW_rest : totalWLin u - 7 / 10 =
      (∑ i : Fin r, rppWLin (u ⟨1 + i.1, by omega⟩)) +
      (∑ j : Fin (n - 1 - r), rppWLin (u ⟨r + 1 + j.1, by omega⟩)) := by
    have hs := fin_sum_split_schur hr hrn (fun i => rppWLin (u i))
    change (∑ i : Fin n, rppWLin (u i)) - 7 / 10 = _
    rw [hs, hu0, rppWLin_one]; ring
  have hpow_split : C ^ (totalWLin u - 7 / 10) =
      (∏ i : Fin r, C ^ rppWLin (u ⟨1 + i.1, by omega⟩)) *
      (∏ j : Fin (n - 1 - r), C ^ rppWLin (u ⟨r + 1 + j.1, by omega⟩)) := by
    rw [hW_rest, Real.rpow_add hC_pos, rpow_sum_eq_prod_rpow _ C hC_pos,
        rpow_sum_eq_prod_rpow _ C hC_pos]
  have hu_prod_split : (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) =
      (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
      (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) := by
    rw [rpow_prod_eq_prod_rpow _ _ (fun i _ => (hu i).1.le),
        fin_prod_split_schur hr hrn (fun i => (u i) ^ ((2 : ℝ) / (n : ℝ))),
        hu0, Real.one_rpow, one_mul]
  have hprod_in :
      ci ^ r * (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
        (∏ i : Fin r, C ^ rppWLin (u ⟨1 + i.1, by omega⟩)) ≤ 1 := by
    have hpow : ci ^ r = ∏ _i : Fin r, ci := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_one₀
      (fun i _ => mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
        (Real.rpow_nonneg hC_pos.le _))
      (fun i _ => (botCoordLinPos_ge (by omega) hgrid (hu _).1 (hu _).2).2)
  have hprod_out :
      cb ^ (n - 1 - r) * (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
        (∏ j : Fin (n - 1 - r), C ^ rppWLin (u ⟨r + 1 + j.1, by omega⟩)) ≤
      ∏ j : Fin (n - 1 - r), speedWeightLin (u ⟨r + 1 + j.1, by omega⟩) := by
    have hpow : cb ^ (n - 1 - r) = ∏ _j : Fin (n - 1 - r), cb := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀
      (fun j _ => mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
        (Real.rpow_nonneg hC_pos.le _))
      (fun j _ => (botCoordLinPos_ge (by omega) hgrid (hu _).1 (hu _).2).1)
  have hprod_out_nn : 0 ≤ cb ^ (n - 1 - r) *
      (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
      (∏ j : Fin (n - 1 - r), C ^ rppWLin (u ⟨r + 1 + j.1, by omega⟩)) :=
    mul_nonneg (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hu _).1.le _))
      (Finset.prod_nonneg fun j _ => Real.rpow_nonneg hC_pos.le _)
  have hH_leR : (H_val : ℝ) ≤ s2_lo * R_lo * cb ^ (n - 1 - r) * ci ^ r := by
    have hcast := Rat.cast_le (K := ℝ).mpr hHle
    simpa [s2_lo, R_lo, cb, ci] using hcast
  have hS2_pos : 0 < ∑ i : Fin n, u i ^ 2 := lt_of_lt_of_le hs2_pos hs2_ge
  calc (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
      ≤ (s2_lo * R_lo * cb ^ (n - 1 - r) * ci ^ r) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hH_leR (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ ≤ ((∑ i : Fin n, u i ^ 2) * C ^ (totalWLin u - 7 / 10) * cb ^ (n - 1 - r) * ci ^ r) *
          (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) := by
        have hSR : s2_lo * R_lo ≤ (∑ i : Fin n, u i ^ 2) * C ^ (totalWLin u - 7 / 10) :=
          mul_le_mul hs2_ge hRlo_le hRlo_pos.le hS2_pos.le
        have h1 : s2_lo * R_lo * cb ^ (n - 1 - r) * ci ^ r ≤
            (∑ i : Fin n, u i ^ 2) * C ^ (totalWLin u - 7 / 10) * cb ^ (n - 1 - r) * ci ^ r := by
          have : 0 ≤ cb ^ (n - 1 - r) * ci ^ r := by positivity
          nlinarith
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ = (∑ i : Fin n, u i ^ 2) *
          (ci ^ r * (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
            (∏ i : Fin r, C ^ rppWLin (u ⟨1 + i.1, by omega⟩))) *
          (cb ^ (n - 1 - r) * (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
            (∏ j : Fin (n - 1 - r), C ^ rppWLin (u ⟨r + 1 + j.1, by omega⟩))) := by
        rw [hpow_split, hu_prod_split]; ring
    _ ≤ (∑ i : Fin n, u i ^ 2) * 1 * ∏ j : Fin (n - 1 - r), speedWeightLin (u ⟨r + 1 + j.1, by omega⟩) := by
        have h1 : (∑ i : Fin n, u i ^ 2) *
            (ci ^ r * (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
              (∏ i : Fin r, C ^ rppWLin (u ⟨1 + i.1, by omega⟩))) ≤ (∑ i : Fin n, u i ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hprod_in hS2_pos.le
        exact mul_le_mul h1 hprod_out hprod_out_nn (mul_nonneg hS2_pos.le zero_le_one)
    _ = (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), speedWeightLin (u ⟨r + 1 + j.1, by omega⟩) := by ring

/-- **Schur-W Jensen `λ < 0` Certificate Theorem (`schur_W_jensen_lin_neg_of_grid`):** -/
theorem schur_W_jensen_lin_neg_of_grid {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hrn : r < n)
    {W_lo W_hi H_val : ℚ}
    {u0Num u0Den s2_lo_num s2_lo_den dNum dDen R_hi_num R_hi_den cbNum cbDen ciNum ciDen : ℕ}
    {grid : List LinGridPt}
    (hgrid : checkBotGridOkLinNeg n dNum dDen cbNum cbDen ciNum ciDen grid = true)
    (htail : checkSchurWJensenLinNegTail n r W_lo W_hi H_val u0Num u0Den s2_lo_num s2_lo_den
      dNum dDen R_hi_num R_hi_den cbNum cbDen ciNum ciDen = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hWlo : (W_lo : ℝ) ≤ totalWLin u) (hWhi : totalWLin u ≤ (W_hi : ℝ)) :
    (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) ≤
      (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), speedWeightLin (u ⟨r + 1 + j.1, by omega⟩) := by
  have hgrid_pars : 0 < dDen ∧ dDen ≤ dNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen := by
    cases grid with
    | nil => simp [checkBotGridOkLinNeg] at hgrid
    | cons g0 rest =>
      unfold checkBotGridOkLinNeg at hgrid
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgrid
      exact ⟨hgrid.1.1.1, hgrid.1.1.2.1, hgrid.1.1.2.2.1, hgrid.1.1.2.2.2.1,
        hgrid.1.1.2.2.2.2.1, hgrid.1.1.2.2.2.2.2.1⟩
  rcases hgrid_pars with ⟨hdD, hdGe, hcbN, hcbD, hciN, hciD⟩
  unfold checkSchurWJensenLinNegTail at htail
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
  rcases htail with ⟨⟨_, _, _, _, _, _, hu0D, _, hs2N, hs2D, hs2_le, hHle⟩, hRhi_chk⟩
  set D : ℝ := (dNum : ℝ) / (dDen : ℝ)
  set cb : ℝ := (cbNum : ℝ) / (cbDen : ℝ)
  set ci : ℝ := (ciNum : ℝ) / (ciDen : ℝ)
  set R_hi : ℝ := (R_hi_num : ℝ) / (R_hi_den : ℝ)
  set s2_lo : ℝ := (s2_lo_num : ℝ) / (s2_lo_den : ℝ)
  set u0Q : ℚ := (u0Num : ℚ) / (u0Den : ℚ)
  have hD_ge1 : 1 ≤ D := (one_le_div (Nat.cast_pos.mpr hdD)).mpr (by exact_mod_cast hdGe)
  have hD_pos : 0 < D := lt_of_lt_of_le one_pos hD_ge1
  have hs2_pos : 0 < s2_lo := by dsimp [s2_lo]; positivity
  have hRhi_pos : 0 < R_hi := by
    unfold checkRatLeWDivPowNat at hRhi_chk; simp only [decide_eq_true_eq] at hRhi_chk
    rcases hRhi_chk with ⟨hRN, hRD, _, _, _⟩
    dsimp [R_hi]; positivity
  have hs2_ge : s2_lo ≤ ∑ i : Fin n, u i ^ 2 := by
    have h1 := sum_sq_ge_jensen_lin (by omega) (show (0 : ℚ) ≤ u0Q by dsimp [u0Q]; positivity) hu0 hu hWlo
    have h2 : s2_lo ≤ 1 + (jensenAlphaLinQ u0Q : ℝ) * ((W_lo : ℝ) - 7 / 10) -
        ((n - 1 : ℕ) : ℝ) * (jensenBetaLinQ u0Q : ℝ) := by
      have hcast := Rat.cast_le (K := ℝ).mpr hs2_le
      simpa [s2_lo, u0Q] using hcast
    exact h2.trans h1
  have hRhi_le : R_hi ≤ D ^ (-(totalWLin u - 7 / 10)) := by
    have h1 : R_hi ≤ D ^ (-((W_hi : ℝ) - 7 / 10)) := by
      simpa [R_hi, D] using rat_le_w_mul_inv_rpow_of_nat hdD hdGe hRhi_chk
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hD_ge1 (by linarith))
  have hW_rest : totalWLin u - 7 / 10 =
      (∑ i : Fin r, rppWLin (u ⟨1 + i.1, by omega⟩)) +
      (∑ j : Fin (n - 1 - r), rppWLin (u ⟨r + 1 + j.1, by omega⟩)) := by
    have hs := fin_sum_split_schur hr hrn (fun i => rppWLin (u i))
    change (∑ i : Fin n, rppWLin (u i)) - 7 / 10 = _
    rw [hs, hu0, rppWLin_one]; ring
  have hDpow_split : D ^ (totalWLin u - 7 / 10) =
      (∏ i : Fin r, D ^ rppWLin (u ⟨1 + i.1, by omega⟩)) *
      (∏ j : Fin (n - 1 - r), D ^ rppWLin (u ⟨r + 1 + j.1, by omega⟩)) := by
    rw [hW_rest, Real.rpow_add hD_pos, rpow_sum_eq_prod_rpow _ D hD_pos,
        rpow_sum_eq_prod_rpow _ D hD_pos]
  have hu_prod_split : (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) =
      (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
      (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) := by
    rw [rpow_prod_eq_prod_rpow _ _ (fun i _ => (hu i).1.le),
        fin_prod_split_schur hr hrn (fun i => (u i) ^ ((2 : ℝ) / (n : ℝ))),
        hu0, Real.one_rpow, one_mul]
  have hprod_in :
      ci ^ r * (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) ≤
        ∏ i : Fin r, D ^ rppWLin (u ⟨1 + i.1, by omega⟩) := by
    have hpow : ci ^ r = ∏ _i : Fin r, ci := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
      (fun i _ => (botCoordLinNeg_ge (by omega) hgrid (hu _).1 (hu _).2).2)
  have hprod_out :
      cb ^ (n - 1 - r) * (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) ≤
        (∏ j : Fin (n - 1 - r), speedWeightLin (u ⟨r + 1 + j.1, by omega⟩)) *
          (∏ j : Fin (n - 1 - r), D ^ rppWLin (u ⟨r + 1 + j.1, by omega⟩)) := by
    have hpow : cb ^ (n - 1 - r) = ∏ _j : Fin (n - 1 - r), cb := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
      (fun j _ => (botCoordLinNeg_ge (by omega) hgrid (hu _).1 (hu _).2).1)
  have hprod_in_nn : 0 ≤ ci ^ r *
      (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hu _).1.le _)
  have hprod_out_nn : 0 ≤ cb ^ (n - 1 - r) *
      (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hu _).1.le _)
  have hH_leR : (H_val : ℝ) ≤ s2_lo * R_hi * cb ^ (n - 1 - r) * ci ^ r := by
    have hcast := Rat.cast_le (K := ℝ).mpr hHle
    simpa [s2_lo, R_hi, cb, ci] using hcast
  have hS2_pos : 0 < ∑ i : Fin n, u i ^ 2 := lt_of_lt_of_le hs2_pos hs2_ge
  have hDinv_mul : D ^ (-(totalWLin u - 7 / 10)) * D ^ (totalWLin u - 7 / 10) = 1 := by
    rw [← Real.rpow_add hD_pos]; simp
  calc (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
      ≤ (s2_lo * R_hi * cb ^ (n - 1 - r) * ci ^ r) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hH_leR (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ ≤ ((∑ i : Fin n, u i ^ 2) * D ^ (-(totalWLin u - 7 / 10))) *
          (ci ^ r * (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) *
          (cb ^ (n - 1 - r) * (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) := by
        rw [hu_prod_split]
        have hSR : s2_lo * R_hi ≤ (∑ i : Fin n, u i ^ 2) * D ^ (-(totalWLin u - 7 / 10)) :=
          mul_le_mul hs2_ge hRhi_le hRhi_pos.le hS2_pos.le
        have h1 : (s2_lo * R_hi * cb ^ (n - 1 - r) * ci ^ r) *
            ((∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
              (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) =
            (s2_lo * R_hi) * (ci ^ r * (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) *
              (cb ^ (n - 1 - r) * (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) := by ring
        rw [h1]
        have hnn : 0 ≤ (ci ^ r * (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) *
            (cb ^ (n - 1 - r) * (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) :=
          mul_nonneg hprod_in_nn hprod_out_nn
        have hmul := mul_le_mul_of_nonneg_right hSR hnn
        linarith
    _ ≤ ((∑ i : Fin n, u i ^ 2) * D ^ (-(totalWLin u - 7 / 10))) *
          (∏ i : Fin r, D ^ rppWLin (u ⟨1 + i.1, by omega⟩)) *
          ((∏ j : Fin (n - 1 - r), speedWeightLin (u ⟨r + 1 + j.1, by omega⟩)) *
            (∏ j : Fin (n - 1 - r), D ^ rppWLin (u ⟨r + 1 + j.1, by omega⟩))) := by
        have h1 := mul_le_mul_of_nonneg_left hprod_in
          (mul_nonneg hS2_pos.le (Real.rpow_nonneg hD_pos.le (-(totalWLin u - 7 / 10))))
        exact mul_le_mul h1 hprod_out hprod_out_nn
          (mul_nonneg (mul_nonneg hS2_pos.le (Real.rpow_nonneg hD_pos.le (-(totalWLin u - 7 / 10))))
            (Finset.prod_nonneg fun i _ => Real.rpow_nonneg hD_pos.le _))
    _ = (∑ i : Fin n, u i ^ 2) * (D ^ (-(totalWLin u - 7 / 10)) * D ^ (totalWLin u - 7 / 10)) *
          ∏ j : Fin (n - 1 - r), speedWeightLin (u ⟨r + 1 + j.1, by omega⟩) := by
        rw [hDpow_split]; ring
    _ = (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), speedWeightLin (u ⟨r + 1 + j.1, by omega⟩) := by
        rw [hDinv_mul, mul_one]

/-- **Linear-Metric Direct-W `SectionBoundHolds` Bridge:**
Connects `projected_covol_sq_eq_bordered`, `one_le_dual_gram_mul_tail_prod`, `det_gram_weighted_le`,
and a linear-metric `DirectW` shape bound directly into `Staged.SectionBoundHolds v r m X tSum`! -/
theorem sectionBoundHolds_of_projected_covol_directWLin {n r m : ℕ} (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => speedWeightLin ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => speedWeightLin ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightLin ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq (fun s => speedWeightLin ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => speedWeightLin ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (tSum : Fin m → ℝ)
    (htSum : ∀ j : Fin m,
      tSum j ≤ ∑ i ∈ Finset.Iic j,
        wNormSq (fun s => speedWeightLin ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, h a k * (v k : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0)
    {X : ℚ} {H_directW D_cell twoR_sq : ℝ}
    (hX_pos : 0 < (X : ℝ)) (hH_pos : 0 < H_directW) (hD_nn : 0 ≤ D_cell)
    (htwoR_le : 4 * (n : ℝ) ^ 2 / H_directW ≤ twoR_sq)
    (hX_le : twoR_sq * D_cell ≤ (X : ℝ))
    (hH_directW : ∀ u' : Fin n → ℝ, u' ⟨0, hn⟩ = 1 → (∀ i, 0 < u' i ∧ u' i ≤ 1) → Antitone u' →
      H_directW * (∏ i : Fin n, u' i) ^ ((2 : ℝ) / (n : ℝ)) ≤
        totalWLin u' * ∏ j : Fin (n - r), speedWeightLin (u' ⟨r + j.1, by omega⟩))
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Aᵀ).det ≤ D_cell) :
    Staged.SectionBoundHolds v r m X tSum := by
  classical
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => -(v i : ℤ))
  have hσ_anti : ∀ i j : Fin n, i ≤ j → v (σ j) ≤ v (σ i) := by
    intro i j hij
    have hm := Tuple.monotone_sort (fun k : Fin n => -(v k : ℤ)) hij
    dsimp [σ] at hm ⊢; omega
  let i0 : Fin n := ⟨0, hn⟩
  have hv_max_eq : v (σ i0) = v k₀ := by
    apply le_antisymm (hmax (σ i0))
    simpa using hσ_anti i0 (σ.symm k₀) (Fin.mk_le_mk.mpr (Nat.zero_le _))
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv k₀)
  let u_orig : Fin n → ℝ := fun k => (v k : ℝ) / M
  let q_orig : Fin n → ℝ := fun k => speedWeightLin (u_orig k)
  let u : Fin n → ℝ := fun i => u_orig (σ i)
  let q : Fin n → ℝ := fun i => speedWeightLin (u i)
  have hu0 : u i0 = 1 := by dsimp only [u, u_orig]; rw [hv_max_eq]; exact div_self hM_pos.ne'
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv (σ i))) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax (σ i)))⟩
  have hu_anti : Antitone u := fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hσ_anti i j hij)) hM_pos.le
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i => speedWeightLin_pos (hu_bounds i).1.le
  have hq_orig_pos : ∀ k : Fin n, 0 < q_orig k := fun k =>
    speedWeightLin_pos (div_nonneg (Nat.cast_nonneg _) hM_pos.le)
  have hq_anti : ∀ i j : Fin n, i ≤ j → q j ≤ q i := fun i j hij =>
    speedWeightLin_mono (hu_anti hij)
  let A_orig : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
  let Hperm : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a (σ i) : ℝ)
  have hHperm_det : (Hperm * Hpermᵀ).det = (A_orig * A_origᵀ).det := by
    congr 1; ext a b
    simp only [Hperm, A_orig, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
    exact Equiv.sum_comp σ (fun k => (h a k : ℝ) * (h b k : ℝ))
  have hHperm_Qdet : ((Hperm * Matrix.diagonal q) * Hpermᵀ).det =
      ((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det := by
    congr 1; ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : ∀ i : Fin n, (Hperm * Matrix.diagonal q) a i * Hpermᵀ i b =
        (h a (σ i) : ℝ) * q_orig (σ i) * (h b (σ i) : ℝ) := fun i => by
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]; rfl
    have hR : ∀ k : Fin n, (A_orig * Matrix.diagonal q_orig) a k * A_origᵀ k b =
        (h a k : ℝ) * q_orig k * (h b k : ℝ) := fun k => by
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]; rfl
    simp_rw [hL, hR]
    exact Equiv.sum_comp σ (fun k => (h a k : ℝ) * q_orig k * (h b k : ℝ))
  let Qmax : ℝ := ∏ i : Fin r, q ⟨i.1, by omega⟩
  have hQmax : ∀ I : Finset (Fin n), I.card = r → (∏ j ∈ I, q j) ≤ Qmax := by
    intro I hIcard
    let emb := I.orderEmbOfFin hIcard
    have hprod_I : (∏ j ∈ I, q j) = ∏ a : Fin r, q (emb a) := by
      rw [← Finset.prod_attach I]
      refine Finset.prod_bij (fun (x : {y // y ∈ I}) _ => (I.orderIsoOfFin hIcard).symm x)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => (I.orderIsoOfFin hIcard).symm.injective h)
        (fun a _ => ⟨I.orderIsoOfFin hIcard a, Finset.mem_univ _, by simp⟩)
        (fun x _ => by
          change q x.1 = q (((I.orderIsoOfFin hIcard) ((I.orderIsoOfFin hIcard).symm x)).1)
          simp)
    rw [hprod_I]; dsimp only [Qmax]
    refine Finset.prod_le_prod₀ (fun a _ => (hq_pos _).le) fun a _ => ?_
    have ha_le : (⟨a.1, by omega⟩ : Fin n) ≤ emb a := by
      have hmono : ∀ k : ℕ, ∀ hk : k < r, k ≤ (emb ⟨k, hk⟩).1 := by
        intro k; induction k with
        | zero => intro _; omega
        | succ k' ih =>
          intro hk
          have hlt := emb.strictMono (show (⟨k', by omega⟩ : Fin r) < ⟨k' + 1, hk⟩ from
            Fin.mk_lt_mk.mpr (Nat.lt_succ_self k'))
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt)
      exact hmono a.1 a.2
    exact hq_anti _ _ ha_le
  have hCB := FlagGeometry.det_gram_weighted_le Hperm q (fun i => (hq_pos i).le) Qmax hQmax
  have hq_prod_split : (∏ i : Fin n, q i) = Qmax * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ :=
    fin_prod_split2_lin (a := r) (b := n - r) (by omega) q
  have hh_vR : ∀ a : Fin r, ∑ k : Fin n, (h a k : ℝ) * (v k : ℝ) = 0 := fun a => by
    have hZ : ((∑ k : Fin n, h a k * (v k : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hh_v a
    simpa [Int.cast_sum, Int.cast_mul] using hZ
  have htail := one_le_dual_gram_mul_tail_prod hn hmr q_orig hq_orig_pos (fun k => (v k : ℝ))
    z hdet bStar horth hgs h hh_li hh_vR hh_z
  have hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq q_orig (bStar i) :=
    wNormSq_bStar_pos_of_projected_covol hn q_orig hq_orig_pos (fun k => (v k : ℝ))
      z hdet bStar horth hgs
  let t_tail : Fin r → ℝ := fun l => wNormSq q_orig (bStar ⟨m + l.1, by omega⟩)
  have htail_pos : 0 < ∏ l : Fin r, t_tail l := Finset.prod_pos fun l _ => hb_pos ⟨m + l.1, by omega⟩
  have hQmax_pos : 0 < Qmax := Finset.prod_pos fun i _ => hq_pos _
  have hAQA_le : ((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det ≤ Qmax * D_cell := by
    rw [← hHperm_Qdet]
    exact hCB.trans (mul_le_mul_of_nonneg_left (hHperm_det.symm ▸ hdetH_le) hQmax_pos.le)
  have h1_le_QDt : 1 ≤ Qmax * D_cell * ∏ l : Fin r, t_tail l :=
    htail.trans (mul_le_mul_of_nonneg_right hAQA_le htail_pos.le)
  have hu_perm_prod : (∏ i : Fin n, u i) = ∏ k : Fin n, u_orig k := Equiv.prod_comp σ u_orig
  have hq_perm_prod : (∏ i : Fin n, q i) = ∏ k : Fin n, q_orig k := Equiv.prod_comp σ q_orig
  have hW_perm : totalWLin u = ∑ k : Fin n, u_orig k ^ 2 / q_orig k := by
    unfold totalWLin rppWLin; exact Equiv.sum_comp σ (fun k => u_orig k ^ 2 / q_orig k)
  have hH_cert := hH_directW u hu0 hu_bounds hu_anti
  have hq_tail_nn : 0 ≤ totalWLin u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ :=
    mul_nonneg (Finset.sum_nonneg fun i _ => rppWLin_nonneg (hu_bounds i).1.le)
      (Finset.prod_nonneg fun j _ => (hq_pos _).le)
  have hmain :
      H_directW * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
    rw [← hu_perm_prod]
    calc H_directW * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
        ≤ totalWLin u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ := hH_cert
      _ ≤ (totalWLin u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩) *
            (Qmax * D_cell * ∏ l : Fin r, t_tail l) := le_mul_of_one_le_right hq_tail_nn h1_le_QDt
      _ = D_cell * ((Qmax * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩) * totalWLin u *
            ∏ l : Fin r, t_tail l) := by ring
      _ = D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) := by rw [← hq_prod_split, hq_perm_prod, hW_perm]
  -- Finish via `projected_covol_sq_eq_bordered` (matching `FlagGeometry.sectionBoundHolds_of_projected_covol`)
  have hcov := projected_covol_sq_eq_bordered hn q_orig hq_orig_pos (fun k => (v k : ℝ)) z hdet bStar horth hgs
  have hprod_split : (∏ i : Fin (n - 1), wNormSq q_orig (bStar i)) =
      (∏ i : Fin m, wNormSq q_orig (bStar ⟨i.1, by omega⟩)) * (∏ l : Fin r, t_tail l) :=
    fin_prod_split2_lin (a := m) (b := r) (by omega)
      (fun i : Fin (n - 1) => wNormSq q_orig (bStar i))
  have hw_v_eq : wNormSq q_orig (fun k => (v k : ℝ)) = M ^ 2 * ∑ k : Fin n, u_orig k ^ 2 / q_orig k := by
    unfold wNormSq wInner; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by dsimp [u_orig]; field_simp [hM_pos.ne']
  have hv_prod_eq : (∏ k : Fin n, (v k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) =
      M ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) := by
    have hvu : (∏ k : Fin n, (v k : ℝ)) = M ^ n * ∏ k : Fin n, u_orig k := by
      have : M ^ n = ∏ _k : Fin n, M := by simp
      rw [this, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => by dsimp [u_orig]; field_simp [hM_pos.ne']
    rw [hvu, Real.mul_rpow (pow_nonneg hM_pos.le n) (Finset.prod_nonneg fun k _ => by positivity),
        ← Real.rpow_natCast M n, ← Real.rpow_mul hM_pos.le,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have htwoR_nn : 0 ≤ twoR_sq := le_trans (div_nonneg (by positivity) hH_pos.le) htwoR_le
  have hrhs_nn : 0 ≤ D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
      ∏ l : Fin r, t_tail l) := by
    refine mul_nonneg hD_nn (mul_nonneg (mul_nonneg ?_ ?_) htail_pos.le)
    · exact Finset.prod_nonneg fun k _ => (hq_orig_pos k).le
    · exact Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hq_orig_pos k).le
  have hbound :
      4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        (X : ℝ) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
    have hmul := mul_le_mul_of_nonneg_left hmain (div_nonneg (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2) hH_pos.le)
    have hlhs : (4 * (n : ℝ) ^ 2 / H_directW) *
        (H_directW * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))) =
        4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) := by field_simp [hH_pos.ne']
    rw [hlhs] at hmul
    have h1 := hmul.trans (mul_le_mul_of_nonneg_right htwoR_le hrhs_nn)
    have h2 : twoR_sq * (D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
        ∏ l : Fin r, t_tail l)) ≤
        (X : ℝ) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
      have hnn2 : 0 ≤ (∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l := by
        refine mul_nonneg (mul_nonneg ?_ ?_) htail_pos.le
        · exact Finset.prod_nonneg fun k _ => (hq_orig_pos k).le
        · exact Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hq_orig_pos k).le
      nlinarith
    exact h1.trans h2
  have hcov_mul :
      (∏ i : Fin m, wNormSq q_orig (bStar ⟨i.1, by omega⟩)) *
        (M ^ 2 * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l)) = 1 := by
    rw [hprod_split, hw_v_eq] at hcov; linarith
  have hhead_pos : 0 < ∏ i : Fin m, wNormSq q_orig (bStar ⟨i.1, by omega⟩) :=
    Finset.prod_pos fun i _ => hb_pos ⟨i.1, by omega⟩
  have hcovol_bound :
      (∏ k : Fin n, (v k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
        twoR_sq * D_cell / (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, wNormSq q_orig (bStar ⟨i.1, by omega⟩)) := by
    rw [le_div_iff₀ (mul_pos (by positivity) hhead_pos), hv_prod_eq]
    have hmul_div := mul_le_mul_of_nonneg_left hmain
      (div_nonneg (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2) hH_pos.le)
    have hlhs : (4 * (n : ℝ) ^ 2 / H_directW) *
        (H_directW * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))) =
        4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) := by field_simp [hH_pos.ne']
    rw [hlhs] at hmul_div
    have h1 := hmul_div.trans (mul_le_mul_of_nonneg_right htwoR_le hrhs_nn)
    have hmul_M2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg M)
    have hmul_head := mul_le_mul_of_nonneg_left hmul_M2 hhead_pos.le
    calc M ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) *
          (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, wNormSq q_orig (bStar ⟨i.1, by omega⟩))
        = (∏ i : Fin m, wNormSq q_orig (bStar ⟨i.1, by omega⟩)) *
            (M ^ 2 * (4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)))) := by ring
      _ ≤ (∏ i : Fin m, wNormSq q_orig (bStar ⟨i.1, by omega⟩)) *
            (M ^ 2 * (twoR_sq * (D_cell * ((∏ k : Fin n, q_orig k) *
              (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * ∏ l : Fin r, t_tail l)))) := hmul_head
      _ = (twoR_sq * D_cell) * ((∏ i : Fin m, wNormSq q_orig (bStar ⟨i.1, by omega⟩)) *
            (M ^ 2 * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
              ∏ l : Fin r, t_tail l))) := by ring
      _ = twoR_sq * D_cell := by rw [hcov_mul, mul_one]
  exact Staged.sectionBoundHolds_of_section_bound_R2 hn hmr v hv
    (fun i => wNormSq q_orig (bStar ⟨i.1, by omega⟩))
    (fun i => hb_pos ⟨i.1, by omega⟩) ht_kz tSum htSum
    hX_pos htwoR_nn hD_nn hX_le hcovol_bound

end TwoSidedSchurWLin

/-! ## §3.5  Self-Contained Prime-List, `CellRow`, and Batch Checkers -/

section SelfContainedCellInfra

theorem log_rat_gt_of_cert_sub_lin (m k c d Nnum Nden : ℕ) (B : ℚ)
    (hd : 0 < d) (hNnum : 0 < Nnum) (hNden : 0 < Nden)
    (hB : B + ((k * c : ℕ) : ℚ) / (d : ℚ) ≤ (m : ℚ))
    (hpow : 13591409143 ^ m * d ^ k * Nden < Nnum * 5000000000 ^ m * (c + d) ^ k) :
    (B : ℝ) < Real.log ((Nnum : ℝ) / (Nden : ℝ)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hNnumR : (0 : ℝ) < (Nnum : ℝ) := Nat.cast_pos.mpr hNnum
  have hNdenR : (0 : ℝ) < (Nden : ℝ) := Nat.cast_pos.mpr hNden
  have hcdR : (0 : ℝ) < (c : ℝ) + (d : ℝ) := by positivity
  have he_lt : Real.exp 1 < (13591409143 : ℝ) / 5000000000 :=
    lt_of_lt_of_eq Real.exp_one_lt_d9 (by norm_num)
  have hm_le : Real.exp (m : ℝ) ≤ ((13591409143 : ℝ) / 5000000000) ^ m := by
    calc
      Real.exp (m : ℝ) = (Real.exp 1) ^ m := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ ((13591409143 : ℝ) / 5000000000) ^ m :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he_lt.le m
  have h1c_le : ((c : ℝ) + (d : ℝ)) / (d : ℝ) ≤ Real.exp ((c : ℝ) / (d : ℝ)) := by
    have hadd := Real.add_one_le_exp ((c : ℝ) / (d : ℝ))
    have heq : (c : ℝ) / (d : ℝ) + 1 = ((c : ℝ) + (d : ℝ)) / (d : ℝ) := by
      field_simp [hdR.ne']
    linarith
  have hcdk_le :
      ((c : ℝ) + (d : ℝ)) ^ k ≤ (d : ℝ) ^ k * Real.exp ((k : ℝ) * ((c : ℝ) / (d : ℝ))) := by
    have hpow_le : (((c : ℝ) + (d : ℝ)) / (d : ℝ)) ^ k ≤ (Real.exp ((c : ℝ) / (d : ℝ))) ^ k :=
      pow_le_pow_left₀ (div_nonneg hcdR.le hdR.le) h1c_le k
    rw [div_pow, ← Real.exp_natCast_mul, div_le_iff₀ (pow_pos hdR k), mul_comm] at hpow_le
    exact hpow_le
  have hBR : (B : ℝ) + (k : ℝ) * ((c : ℝ) / (d : ℝ)) ≤ (m : ℝ) := by
    have hq := Rat.cast_le (K := ℝ).mpr hB
    push_cast at hq
    rw [← mul_div_assoc]
    exact hq
  have hpowR : (13591409143 : ℝ) ^ m * (d : ℝ) ^ k * (Nden : ℝ) <
      (Nnum : ℝ) * (5000000000 : ℝ) ^ m * ((c : ℝ) + (d : ℝ)) ^ k := by
    exact_mod_cast hpow
  have h5_pos : (0 : ℝ) < (5000000000 : ℝ) ^ m := by positivity
  have hchain :
      Real.exp (B : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k * (Nden : ℝ) <
        (Nnum : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k := by
    have hstep1 :
        Real.exp (B : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k ≤
          (d : ℝ) ^ k * ((13591409143 : ℝ) / 5000000000) ^ m := by
      calc
        Real.exp (B : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k
            ≤ Real.exp (B : ℝ) * ((d : ℝ) ^ k * Real.exp ((k : ℝ) * ((c : ℝ) / (d : ℝ)))) :=
              mul_le_mul_of_nonneg_left hcdk_le (Real.exp_pos _).le
        _ = (d : ℝ) ^ k * Real.exp ((B : ℝ) + (k : ℝ) * ((c : ℝ) / (d : ℝ))) := by
              rw [Real.exp_add]; ring
        _ ≤ (d : ℝ) ^ k * Real.exp (m : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hBR) (pow_nonneg hdR.le k)
        _ ≤ (d : ℝ) ^ k * ((13591409143 : ℝ) / 5000000000) ^ m :=
              mul_le_mul_of_nonneg_left hm_le (pow_nonneg hdR.le k)
    have hstep2 :
        (d : ℝ) ^ k * ((13591409143 : ℝ) / 5000000000) ^ m * (Nden : ℝ) <
          (Nnum : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k := by
      calc
        (d : ℝ) ^ k * ((13591409143 : ℝ) / 5000000000) ^ m * (Nden : ℝ)
            = ((13591409143 : ℝ) ^ m * (d : ℝ) ^ k * (Nden : ℝ)) / (5000000000 : ℝ) ^ m := by
                rw [div_pow]; ring
        _ < ((Nnum : ℝ) * (5000000000 : ℝ) ^ m * ((c : ℝ) + (d : ℝ)) ^ k) /
              (5000000000 : ℝ) ^ m :=
            div_lt_div_of_pos_right hpowR h5_pos
        _ = (Nnum : ℝ) * ((c : ℝ) + (d : ℝ)) ^ k := by
            field_simp [h5_pos.ne']
    have hstep1' := mul_le_mul_of_nonneg_right hstep1 hNdenR.le
    exact lt_of_le_of_lt hstep1' hstep2
  have hexp_lt : Real.exp (B : ℝ) < (Nnum : ℝ) / (Nden : ℝ) := by
    have hpos_ck : (0 : ℝ) < ((c : ℝ) + (d : ℝ)) ^ k := pow_pos hcdR k
    rw [lt_div_iff₀ hNdenR]
    nlinarith
  exact (Real.lt_log_iff_exp_lt (div_pos hNnumR hNdenR)).mpr hexp_lt

/-- `O(L)` strict-increasing check for `List ℕ`. -/
def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictSorted (b :: t)

theorem isStrictSorted_head_lt {a : ℕ} {t : List ℕ}
    (h : isStrictSorted (a :: t) = true) : ∀ x ∈ t, a < x := by
  induction t generalizing a with
  | nil => intro x hx; simp at hx
  | cons b t ih =>
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact lt_trans h.1 (ih h.2 x hxt)

theorem isStrictSorted_nodup {xs : List ℕ} (h : isStrictSorted xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    refine List.nodup_cons.mpr ⟨fun ha => ?_, ih ?_⟩
    · exact Nat.lt_irrefl a (isStrictSorted_head_lt h a ha)
    · cases t with
      | nil => rfl
      | cons b t' =>
        simp only [isStrictSorted, Bool.and_eq_true] at h
        exact h.2

/-- Structural bounded odd trial division for fast pure-kernel primality verification. -/
def primeOddLoop (q d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if q < d * d then true
    else if q % d == 0 then false
    else primeOddLoop q (d + 2) fuel

/-- Fast structural primality check in `ℕ`. -/
def isPrimeFast (q : ℕ) : Bool :=
  if q = 2 then true
  else if q < 2 ∨ q % 2 = 0 then false
  else primeOddLoop q 3 q

theorem primeOddLoop_sound {q d fuel : ℕ} (hq : 3 ≤ q) (hodd : q % 2 ≠ 0) (hd_odd : d % 2 = 1)
    (hinv : ∀ m, 2 ≤ m → m < d → ¬ m ∣ q)
    (h : primeOddLoop q d fuel = true) : Nat.Prime q := by
  induction fuel generalizing d with
  | zero => simp [primeOddLoop] at h
  | succ fuel ih =>
    unfold primeOddLoop at h
    split_ifs at h with hlt hdiv
    · rw [Nat.prime_def_lt']
      refine ⟨by omega, fun m hm2 hmq => ?_⟩
      by_contra hdvd
      obtain ⟨k, hqk⟩ := hdvd
      have hk2 : 2 ≤ k := by nlinarith
      by_cases hmd : m < d
      · exact hinv m hm2 hmd ⟨k, hqk⟩
      · by_cases hkd : k < d
        · exact hinv k hk2 hkd ⟨m, by rw [hqk, mul_comm]⟩
        · have hm_ge : d ≤ m := Nat.le_of_not_lt hmd
          have hk_ge : d ≤ k := Nat.le_of_not_lt hkd
          have hsq : d * d ≤ m * k := Nat.mul_le_mul hm_ge hk_ge
          omega
    · refine ih (by omega) ?_ h
      intro m hm2 hm_lt hdvd
      by_cases hmd : m < d
      · exact hinv m hm2 hmd hdvd
      · have hmod : q % d ≠ 0 := by simpa [beq_iff_eq] using hdiv
        have hd_ndvd : ¬ d ∣ q := fun hd' => hmod (Nat.mod_eq_zero_of_dvd hd')
        have hd1_ndvd : ¬ (d + 1) ∣ q := by
          intro h2
          have htwo : 2 ∣ d + 1 := ⟨(d + 1) / 2, by omega⟩
          exact hodd (Nat.mod_eq_zero_of_dvd (htwo.trans h2))
        have hm_cases : m = d ∨ m = d + 1 := by omega
        rcases hm_cases with rfl | rfl
        · exact hd_ndvd hdvd
        · exact hd1_ndvd hdvd

theorem isPrimeFast_sound {q : ℕ} (h : isPrimeFast q = true) : Nat.Prime q := by
  unfold isPrimeFast at h
  split_ifs at h with h2 hbad
  · subst h2; exact Nat.prime_two
  · have hge3 : 3 ≤ q := by omega
    have hmod2 : q % 2 ≠ 0 := by omega
    exact primeOddLoop_sound hge3 hmod2 (by decide) (fun m hm2 hm3 => by
      have hm_eq : m = 2 := by omega
      subst hm_eq
      exact Nat.dvd_iff_mod_eq_zero.not.mpr hmod2) h

/-- Fast pure-kernel check for a prime-list threshold certificate `(D, B, primes, m, k, c, d, N)`. -/
def checkPrimeCert (D : ℕ) (B : ℚ) (primes : List ℕ) (m k c d N : ℕ) : Bool :=
  decide (0 < D ∧ 0 < d ∧ 0 < N) &&
  isStrictSorted primes &&
  primes.all (fun q => isPrimeFast q && decide (¬ q ∣ D)) &&
  decide (D * primes.prod = N) &&
  decide (B + ((k * c : ℕ) : ℚ) / (d : ℚ) ≤ (m : ℚ)) &&
  decide (13591409143 ^ m * d ^ k < N * 5000000000 ^ m * (c + d) ^ k)

theorem checkPrimeCert_sound (D : ℕ) (B : ℚ) (primes : List ℕ) (m k c d N : ℕ)
    (h : checkPrimeCert D B primes m k c d N = true) :
    primes.Nodup ∧
    (∀ q ∈ primes.toFinset, Nat.Prime q ∧ ¬ q ∣ D) ∧
    D * ∏ q ∈ primes.toFinset, q = N ∧
    (B : ℝ) < Real.log ((D * ∏ q ∈ primes.toFinset, q : ℕ) : ℝ) := by
  unfold checkPrimeCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨_, hd, hN⟩, hsort⟩, hall⟩, hprod⟩, hB⟩, hpow⟩
  rw [List.all_eq_true] at hall
  have hnodup : primes.Nodup := isStrictSorted_nodup hsort
  have hP : ∀ q ∈ primes.toFinset, Nat.Prime q ∧ ¬ q ∣ D := by
    intro q hq
    have hmem : q ∈ primes := List.mem_toFinset.mp hq
    have hq' := hall q hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq'
    exact ⟨isPrimeFast_sound hq'.1, hq'.2⟩
  have hfinprod : (∏ q ∈ primes.toFinset, q) = primes.prod := by
    simpa using List.prod_toFinset id hnodup
  have hNeq : D * ∏ q ∈ primes.toFinset, q = N := by rw [hfinprod]; exact hprod
  refine ⟨hnodup, hP, hNeq, ?_⟩
  rw [hNeq]
  have hlog := log_rat_gt_of_cert_sub_lin m k c d N 1 B hd hN one_pos hB (by simpa using hpow)
  simpa using hlog

/-- Compact staged cell row matching `Staged.checkCellFinal` and cell-coupled rank-`r` bounds. -/
structure CellRow where
  r : ℕ
  m : ℕ
  Dcell : ℕ
  X : ℚ
  Fs : List ℚ
  ds : List ℚ
  B' : ℚ
  cert : RatLogCert
  deriving DecidableEq, Repr

/-- Index `List ℚ` as `Fin m → ℚ`. -/
def listToFin (m : ℕ) (xs : List ℚ) : Fin m → ℚ :=
  fun i => xs.getD i.1 0

/-- Computable row checker wrapping `Staged.checkCellFinal`. -/
def checkCellRow (n : ℕ) (B : ℚ) (row : CellRow) : Bool :=
  decide (row.Fs.length = row.m ∧ row.ds.length = row.m) &&
  Staged.checkCellFinal n row.r row.m row.X
    (listToFin row.m row.Fs) (listToFin row.m row.ds) row.B' B row.cert

/-- Split helper keeping individual `decide +kernel` cell-list checks fast. -/
theorem list_all_of_split {α : Type*} (k : ℕ) (xs : List α) (p : α → Bool)
    (h1 : (xs.take k).all p = true) (h2 : (xs.drop k).all p = true) :
    xs.all p = true := by
  rw [← List.take_append_drop k xs, List.all_append, Bool.and_eq_true]
  exact ⟨h1, h2⟩

/-- Computable product of a list of rationals. -/
def listProd : List ℚ → ℚ := fun xs => xs.foldl (· * ·) 1

/-- Verify `Dcell`, `ds` length, and `(Dcell / ∏ ds) ≤ lam` against a per-rank table `lamList`. -/
def checkCellRowLam (lamList : List (ℕ × ℚ)) (row : CellRow) : Bool :=
  decide ((row.r = 0 → row.Dcell = 1) ∧ 0 < row.Dcell ∧ row.ds.length = row.m) &&
  lamList.any (fun p => decide (p.1 = row.r ∧ (row.Dcell : ℚ) / listProd row.ds ≤ p.2))

end SelfContainedCellInfra

/-! ## §4  `Q_max = 10/7` Cell-Coupled `Dmax`, `PddWaste`, `checkWCoverLin` & Closure -/

section Stage2ClosureLin

/-- Generalized `Q_max = 10/7` rank prefactor `rankPrefPowNLin` (replacing `2` with `10/7`). -/
def rankPrefPowNLin (n k : ℕ) (Mn : ℚ) (isSharp : Bool) (r : ℕ) (lam : ℚ) : ℚ :=
  let e : ℕ := n - k
  let qMax : ℚ := 10 / 7
  let am : ℚ :=
    if r = 0 then lam ^ n / (qMax ^ (n - 1) * (e : ℚ) ^ n)
    else lam ^ n * qMax ^ r / (e : ℚ) ^ n
  if !isSharp then am
  else
    let sh : ℚ :=
      if r = 0 then lam ^ n * Mn ^ (e - 1) / (qMax ^ k * (e : ℚ) ^ k)
      else
        let a := min r e
        lam ^ n * qMax ^ (e + r - a) * Mn ^ (e - a) / (e : ℚ) ^ k
    min sh am

/-- Max of `rankPrefPowNLin` over a cell-table `(r, lam)` list. -/
def maxCellPrefPowNLin (n k : ℕ) (Mn : ℚ) (isSharp : Bool) (lamList : List (ℕ × ℚ)) : ℚ :=
  lamList.foldl (fun acc p => max acc (rankPrefPowNLin n k Mn isSharp p.1 p.2)) 0

/-- Linear-metric (`Q_max = 10/7`) unconditional `T3w` check. -/
def t3wOkLinQ (Q n j k a : ℕ) : Bool :=
  if k ≥ n then false
  else
    let d := Staged.denQ Q n j a
    if d ≤ 2 then false
    else
      let r := Staged.RqQ Q n j a
      let rhs : ℚ := 1 / ((k : ℚ) + 1) - 1 / ((n : ℚ) + 1)
      decide ((10 / 7 : ℚ) * r ^ 2 ≤ rhs ^ 2)

/-- Linear-metric (`Q_max = 10/7`) cell-coupled `DmaxWitness` checker (`σ = a / Q`). -/
def checkDmaxWitnessCellSharpLin (n j k Dmax : ℕ) (Mn Fj etaSq B_tgt : ℚ)
    (lamList : List (ℕ × ℚ)) (uCert : RatLogCert) : Bool :=
  if !(1 ≤ j && 1 ≤ k && k < n && 1 ≤ Dmax && 0 < Fj && 0 < etaSq && 0 < Mn) then false
  else if Mn * (10 / 7 : ℚ) > 1 || lamList.isEmpty then false
  else
    let qMax : ℚ := 10 / 7
    let th2 : ℚ := qMax ^ j * (Fj / (j : ℚ)) ^ j / etaSq
    let d2th2 : ℚ := ((Dmax : ℚ) ^ 2) * th2
    if d2th2 ≥ 1 then false
    else
      let isSharp : Bool := decide (d2th2 < 1 / (n : ℚ))
      let inner : ℚ := ((n - k : ℕ) : ℚ) * d2th2 / ((k : ℚ) * (1 - d2th2))
      let pref : ℚ := maxCellPrefPowNLin n k Mn isSharp lamList
      if pref ≤ 0 || inner ≤ 0 then false
      else
        let xU : ℚ := pref * inner ^ k
        Staged.checkRatLogCert 1 xU B_tgt uCert

/-- General-shift (`σ = a / Q`) `DmaxWitness` row checker for `q_lin` (`Q_max = 10/7`). -/
def checkDmaxWitnessCellRowLinQ (Q_den n : ℕ) (tab : List ℕ) (Mn B_tgt : ℚ)
    (lamList : List (ℕ × ℚ)) (w : GcdShiftGen.DmaxWitness) : Bool :=
  decide (n - w.k < tab.length ∧ w.Dmax = tab.getD (n - w.k) 1 ∧
    w.F = Staged.flagFdeltaQ Q_den n w.j w.a ∧ w.etaSq = 1) &&
  checkDmaxWitnessCellSharpLin n w.j w.k w.Dmax Mn w.F w.etaSq B_tgt lamList w.uCert

/-- Linear-metric PDD witness record for `StagedCellsWLin19..21`. -/
structure PddWitnessLin where
  j : ℕ
  k : ℕ
  a : ℕ
  Gp : ℚ
  uCert : RatLogCert
  mPd : ℕ
  kPd : ℕ
  cPd : ℕ
  dPd : ℕ
  deriving DecidableEq, Repr

/-- Linear-metric (`Q_max = 10/7`) cell-coupled PDD-sharp PD witness checker (`σ = a / Q`). -/
def checkPddWitnessRowLinQ (Q_den n : ℕ) (B0 Mn : ℚ) (lamList : List (ℕ × ℚ))
    (N_Q : ℕ) (facs : List (ℕ × ℕ)) (w : PddWitnessLin) : Bool :=
  let Fj := Staged.flagFdeltaQ Q_den n w.j w.a
  if !(1 ≤ w.j && 2 ≤ w.k && w.k < n && 0 < Fj && 0 < Mn && 0 < w.Gp) then false
  else if Mn * (10 / 7 : ℚ) > 1 || lamList.isEmpty then false
  else
    let qMax : ℚ := 10 / 7
    let th2 : ℚ := qMax ^ w.j * (Fj / (w.j : ℚ)) ^ w.j
    let gp2th2 : ℚ := w.Gp ^ 2 * th2
    if gp2th2 ≥ 1 then false
    else
      let isSharp : Bool := decide (gp2th2 < 1 / (n : ℚ))
      let inner : ℚ := ((n - w.k : ℕ) : ℚ) * gp2th2 / ((w.k : ℚ) * (1 - gp2th2))
      let pref : ℚ := maxCellPrefPowNLin n w.k Mn isSharp lamList
      if pref ≤ 0 || inner ≤ 0 then false
      else
        let xU : ℚ := pref * inner ^ w.k
        let nEff : ℕ := N_Q * PddWaste.pddBonusList facs w.k
        let targetQ : ℚ := (nEff : ℚ) * w.Gp ^ (w.k - 1)
        Staged.checkRatLogCert 1 xU B0 w.uCert &&
        decide (w.mPd ≥ B0 ∧ 0 < w.dPd ∧
          (w.cPd : ℚ) / (w.dPd : ℚ) ≤ ((w.mPd : ℚ) - B0) / (max w.kPd 1 : ℚ) ∧
          ((13591409143 : ℚ) ^ w.mPd) * ((w.dPd : ℚ) ^ w.kPd) <
            targetQ * ((5000000000 : ℚ) ^ w.mPd) * (((w.cPd + w.dPd : ℕ) : ℚ) ^ w.kPd))

/-- Linear-metric cell-coupled fallback AM-GM inequality (`Q_max = 10/7`). -/
theorem prod_u_sq_div_q_W_le_cell_amgm_lin {n k r : ℕ} (u : Fin n → ℝ)
    (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (k₀ : Fin n) (_hk₀ : u k₀ = 1)
    (C J : Finset (Fin n)) (hk_eq : C.card = k) (hr_eq : J.card = r)
    (hk : 0 < k) (hkn : k < n) {ρ_hi : ℝ}
    (hρ_le : classWeightShareLin u C ≤ ρ_hi) (hρ_lt : ρ_hi < 1) :
    let q : Fin n → ℝ := fun i => speedWeightLin (u i)
    let W : ℝ := totalWLin u
    let e : ℕ := n - k
    (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) ≤
      ((10 / 7 : ℝ) ^ r / (e : ℝ) ^ n) * (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k := by
  intro q W e
  have hC_pos : 0 < C.card := hk_eq ▸ hk
  rcases Finset.card_pos.mp hC_pos with ⟨iC, hiC⟩
  have hCc_card : Cᶜ.card = e := by rw [Finset.card_compl, Fintype.card_fin, hk_eq]
  have hCc_pos : 0 < Cᶜ.card := by rw [hCc_card]; dsimp [e]; omega
  rcases Finset.card_pos.mp hCc_pos with ⟨iCc, hiCc⟩
  have hq_ge1 : ∀ i, 1 ≤ q i := fun i => one_le_speedWeightLin (hu i).1.le
  have hq_leQ : ∀ i, q i ≤ 10 / 7 := fun i => speedWeightLin_le_qMax (hu i).2
  have hq_pos : ∀ i, 0 < q i := fun i => speedWeightLin_pos (hu i).1.le
  let w : Fin n → ℝ := fun i => rppWLin (u i)
  have hw_pos : ∀ i, 0 < w i := fun i => rppWLin_pos (hu i).1
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ => hw_pos i) ⟨k₀, Finset.mem_univ k₀⟩
  set ρ_C : ℝ := classWeightShareLin u C
  have hρC_pos : 0 < ρ_C := div_pos (Finset.sum_pos (fun i _ => hw_pos i) ⟨iC, hiC⟩) hW_pos
  have hX_eq : ∑ i ∈ C, w i = ρ_C * W := by
    change (∑ i ∈ C, w i) = ((∑ i ∈ C, w i) / W) * W; rw [div_mul_cancel₀ _ hW_pos.ne']
  have hY_eq : ∑ i ∈ Cᶜ, w i = (1 - ρ_C) * W := by
    have htot := (Finset.sum_compl_add_sum C w).symm
    have : W = ∑ i ∈ Cᶜ, w i + ρ_C * W := by rw [← hX_eq]; exact htot
    linarith
  have hρC_lt1 : ρ_C < 1 := by
    have hY_pos : 0 < ∑ i ∈ Cᶜ, w i := Finset.sum_pos (fun i _ => hw_pos i) ⟨iCc, hiCc⟩
    rw [hY_eq] at hY_pos
    have : 0 < 1 - ρ_C := pos_of_mul_pos_left hY_pos hW_pos.le
    linarith
  have prod_le_avg : ∀ (s : Finset (Fin n)), s.Nonempty →
      ∏ i ∈ s, w i ≤ ((∑ i ∈ s, w i) / (s.card : ℝ)) ^ s.card := by
    intro s hs
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have h1 := Real.geom_mean_le_arith_mean_weighted s (fun _ => (1 : ℝ) / (s.card : ℝ)) w
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, hcard_pos.ne'])
      (fun i _ => (hw_pos i).le)
    have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hw_pos i).le _) h1 s.card
    rw [← Real.rpow_natCast (∏ i ∈ s, (w i) ^ ((1 : ℝ) / (s.card : ℝ))) s.card,
        rpow_prod_eq_prod_rpow s _ (fun i _ => Real.rpow_nonneg (hw_pos i).le _)] at hpow
    have hL : ∏ i ∈ s, ((w i) ^ ((1 : ℝ) / (s.card : ℝ))) ^ (s.card : ℝ) = ∏ i ∈ s, w i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_mul (hw_pos i).le, one_div_mul_cancel hcard_pos.ne', Real.rpow_one]
    have hR : ∑ i ∈ s, (1 : ℝ) / (s.card : ℝ) * w i = (∑ i ∈ s, w i) / (s.card : ℝ) := by
      rw [← Finset.mul_sum, one_div_mul_eq_div]
    rw [hL, hR] at hpow; exact hpow
  have ham_C : ∏ i ∈ C, w i ≤ (ρ_C * W / (k : ℝ)) ^ k := by
    have h1 := prod_le_avg C ⟨iC, hiC⟩; rw [hk_eq, hX_eq] at h1; exact h1
  have ham_Cc : ∏ i ∈ Cᶜ, w i ≤ ((1 - ρ_C) * W / (e : ℝ)) ^ e := by
    have h1 := prod_le_avg Cᶜ ⟨iCc, hiCc⟩; rw [hCc_card, hY_eq] at h1; exact h1
  have hw_prod_le : ∏ i : Fin n, w i ≤ ((1 - ρ_C) * W / (e : ℝ)) ^ e * (ρ_C * W / (k : ℝ)) ^ k := by
    rw [(Finset.prod_compl_mul_prod C w).symm]
    exact mul_le_mul ham_Cc ham_C (Finset.prod_nonneg fun i _ => (hw_pos i).le) (by
      have : 0 ≤ 1 - ρ_C := by linarith
      positivity)
  have hqJ_le : ∏ j ∈ J, q j ≤ (10 / 7 : ℝ) ^ r := by
    rw [← hr_eq]
    calc ∏ j ∈ J, q j ≤ ∏ _j ∈ J, (10 / 7 : ℝ) :=
          Finset.prod_le_prod₀ (fun j _ => (hq_pos j).le) (fun j _ => hq_leQ j)
      _ = (10 / 7 : ℝ) ^ J.card := Finset.prod_const _
  have hn_pos : 0 < n := by omega
  let rOut : Fin n → ℝ := fun i => (u i) ^ 2 / (q i) ^ n
  have hcancel_q :
      (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) =
        ((∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, rOut i)) / W ^ n := by
    have hu_split : (∏ i : Fin n, (u i) ^ 2) = (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, (u i) ^ 2) := by
      rw [mul_comm]; exact (Finset.prod_compl_mul_prod J (fun i => (u i) ^ 2)).symm
    have hq_split : (∏ i : Fin n, q i) ^ n = (∏ i ∈ J, (q i) ^ n) * (∏ i ∈ Jᶜ, (q i) ^ n) := by
      have h1 : (∏ i : Fin n, q i) = (∏ i ∈ J, q i) * (∏ i ∈ Jᶜ, q i) := by
        rw [mul_comm]; exact (Finset.prod_compl_mul_prod J q).symm
      rw [h1, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
    have hrOut_eq : ∏ i ∈ Jᶜ, rOut i = (∏ i ∈ Jᶜ, (u i) ^ 2) / (∏ i ∈ Jᶜ, (q i) ^ n) := by
      dsimp [rOut]; rw [Finset.prod_div_distrib]
    have hqJ_eq : (∏ j ∈ J, q j) ^ n = ∏ i ∈ J, (q i) ^ n := (Finset.prod_pow J n q).symm
    have hqJ_ne : (∏ i ∈ J, (q i) ^ n) ≠ 0 := (Finset.prod_pos fun i _ => pow_pos (hq_pos i) n).ne'
    have hqJc_ne : (∏ i ∈ Jᶜ, (q i) ^ n) ≠ 0 := (Finset.prod_pos fun i _ => pow_pos (hq_pos i) n).ne'
    have hW_ne : W ^ n ≠ 0 := (pow_pos hW_pos n).ne'
    rw [hu_split, hq_split, hrOut_eq, hqJ_eq]
    field_simp [hqJ_ne, hqJc_ne, hW_ne]
  have hnum_le_w : (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, rOut i) ≤ (10 / 7 : ℝ) ^ r * ∏ i : Fin n, w i := by
    have h1 : ∏ i ∈ J, (u i) ^ 2 ≤ (10 / 7 : ℝ) ^ r * ∏ i ∈ J, w i := by
      have ha : ∏ i ∈ J, (u i) ^ 2 = ∏ i ∈ J, (q i * w i) :=
        Finset.prod_congr rfl fun i _ => by
          change (u i) ^ 2 = speedWeightLin (u i) * ((u i) ^ 2 / speedWeightLin (u i))
          exact (mul_div_cancel₀ ((u i) ^ 2) (hq_pos i).ne').symm
      rw [ha, Finset.prod_mul_distrib]
      exact mul_le_mul_of_nonneg_right hqJ_le (Finset.prod_nonneg fun i _ => (hw_pos i).le)
    have h2 : ∏ i ∈ Jᶜ, rOut i ≤ ∏ i ∈ Jᶜ, w i := by
      refine Finset.prod_le_prod₀ (fun i _ => div_nonneg (sq_nonneg _) (pow_pos (hq_pos i) n).le) fun i _ => ?_
      dsimp [rOut, w, rppWLin, q]
      have hqn1 : 1 ≤ (q i) ^ (n - 1) := one_le_pow₀ (hq_ge1 i)
      have hsp : (q i) ^ n = q i * (q i) ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      rw [hsp, ← div_div]
      exact div_le_self (div_pos (sq_pos_of_pos (hu i).1) (hq_pos i)).le hqn1
    calc (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, rOut i)
        ≤ ((10 / 7 : ℝ) ^ r * ∏ i ∈ J, w i) * ∏ i ∈ Jᶜ, w i :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => div_nonneg (sq_nonneg _) (pow_pos (hq_pos i) n).le)
            (mul_nonneg (pow_nonneg (by norm_num) r) (Finset.prod_nonneg fun i _ => (hw_pos i).le))
      _ = (10 / 7 : ℝ) ^ r * ((∏ i ∈ Jᶜ, w i) * ∏ i ∈ J, w i) := by ring
      _ = (10 / 7 : ℝ) ^ r * ∏ i : Fin n, w i := by rw [(Finset.prod_compl_mul_prod J w).symm]
  have he_pos : (0 : ℝ) < (e : ℝ) := by dsimp [e]; exact Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1ρ_pos : 0 < 1 - ρ_C := sub_pos.mpr hρC_lt1
  have h1ρhi_pos : 0 < 1 - ρ_hi := sub_pos.mpr hρ_lt
  have he_pow_add : (e : ℝ) ^ n = (e : ℝ) ^ e * (e : ℝ) ^ k := by rw [← pow_add]; congr 1; dsimp [e]; omega
  have hW_pow_add : W ^ n = W ^ e * W ^ k := by rw [← pow_add]; congr 1; dsimp [e]; omega
  have hstep1 :
      ((∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, rOut i)) / W ^ n ≤
        ((10 / 7 : ℝ) ^ r * (((1 - ρ_C) * W / (e : ℝ)) ^ e * (ρ_C * W / (k : ℝ)) ^ k)) / W ^ n :=
    div_le_div_of_nonneg_right
      (hnum_le_w.trans (mul_le_mul_of_nonneg_left hw_prod_le (pow_nonneg (by norm_num) r)))
      (pow_pos hW_pos n).le
  have hstep2 :
      ((10 / 7 : ℝ) ^ r * (((1 - ρ_C) * W / (e : ℝ)) ^ e * (ρ_C * W / (k : ℝ)) ^ k)) / W ^ n =
        ((10 / 7 : ℝ) ^ r / (e : ℝ) ^ n) * ((1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k) := by
    simp only [div_pow, mul_pow]; rw [hW_pow_add, he_pow_add]; field_simp [he_pos.ne', hk_pos.ne', hW_pos.ne']
  have hratio_mono : ρ_C / (1 - ρ_C) ≤ ρ_hi / (1 - ρ_hi) :=
    Staged.div_one_sub_mono hρC_pos.le hρ_le hρ_lt
  have hk_term_le :
      (1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k ≤
        (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k := by
    have h1 : (1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k ≤ 1 * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ h1ρ_pos.le (by linarith)) (by positivity)
    have h2 : ((e : ℝ) * ρ_C / (k : ℝ)) ^ k ≤ ((e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C))) ^ k := by
      have hdiv_eq : (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C)) = ((e : ℝ) * ρ_C / (k : ℝ)) / (1 - ρ_C) := by
        field_simp [hk_pos.ne', h1ρ_pos.ne']
      refine pow_le_pow_left₀ (div_nonneg (mul_nonneg he_pos.le hρC_pos.le) hk_pos.le) ?_ k
      rw [hdiv_eq, le_div_iff₀ h1ρ_pos]
      exact mul_le_of_le_one_right (div_nonneg (mul_nonneg he_pos.le hρC_pos.le) hk_pos.le) (by linarith)
    have h3 : ((e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C))) ^ k ≤ (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k := by
      refine pow_le_pow_left₀ (by positivity) ?_ k
      rw [show (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C)) = ((e : ℝ) / (k : ℝ)) * (ρ_C / (1 - ρ_C)) by
            field_simp [hk_pos.ne', h1ρ_pos.ne'],
          show (e : ℝ) * ρ_hi / ((k : ℝ) * (1 - ρ_hi)) = ((e : ℝ) / (k : ℝ)) * (ρ_hi / (1 - ρ_hi)) by
            field_simp [hk_pos.ne', h1ρhi_pos.ne']]
      exact mul_le_mul_of_nonneg_left hratio_mono (div_pos he_pos hk_pos).le
    linarith
  rw [hcancel_q]
  exact (hstep1.trans_eq hstep2).trans (mul_le_mul_of_nonneg_left hk_term_le
    (div_nonneg (pow_nonneg (by norm_num) r) (pow_nonneg he_pos.le n)))

/-! ### `W`-Cover Checker (`[7/10, 7n/10]`) & End-to-End `LonelyRunnerPosInt` Closure -/

/-- Auxiliary chain check for `checkWCoverLin`: intervals chain and reach `≥ 7n / 10`. -/
def checkWCoverLinAux (n : ℕ) (prevHi : ℚ) : List (ℚ × ℚ) → Bool
  | [] => decide ((7 : ℚ) * (n : ℚ) / 10 ≤ prevHi)
  | I :: rest => decide (I.1 ≤ prevHi) && checkWCoverLinAux n I.2 rest

/-- Checks that `intervals` covers `[7/10, 7n/10]` (the exact range of `totalWLin u`). -/
def checkWCoverLin (n : ℕ) : List (ℚ × ℚ) → Bool
  | [] => false
  | I :: rest => decide (I.1 ≤ 7 / 10) && checkWCoverLinAux n I.2 rest

private theorem exists_mem_of_checkWCoverLinAux {n : ℕ} :
    ∀ (rest : List (ℚ × ℚ)) (I : ℚ × ℚ) {W : ℝ},
      (I.1 : ℝ) ≤ W → W ≤ (7 / 10 : ℝ) * (n : ℝ) →
      checkWCoverLinAux n I.2 rest = true →
      ∃ J ∈ I :: rest, (J.1 : ℝ) ≤ W ∧ W ≤ (J.2 : ℝ)
  | [], I, W, hlo, hhi, hchk => by
    unfold checkWCoverLinAux at hchk
    have hlast : (((7 : ℚ) * (n : ℚ) / 10 : ℚ) : ℝ) ≤ (I.2 : ℝ) := by
      exact_mod_cast decide_eq_true_eq.mp hchk
    push_cast at hlast
    exact ⟨I, List.mem_cons_self, hlo, hhi.trans (by linarith)⟩
  | K :: rest, I, W, hlo, hhi, hchk => by
    unfold checkWCoverLinAux at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    by_cases hWI : W ≤ (I.2 : ℝ)
    · exact ⟨I, List.mem_cons_self, hlo, hWI⟩
    · push Not at hWI
      have hKlo : (K.1 : ℝ) ≤ W := by
        have h1 : (K.1 : ℝ) ≤ (I.2 : ℝ) := by exact_mod_cast hchk.1
        linarith
      rcases exists_mem_of_checkWCoverLinAux rest K hKlo hhi hchk.2 with ⟨J, hJ, hJlo, hJhi⟩
      exact ⟨J, List.mem_cons_of_mem I hJ, hJlo, hJhi⟩

/-- Soundness of `checkWCoverLin`: any `W ∈ [7/10, 7n/10]` lies in some interval `I ∈ intervals`. -/
theorem exists_mem_of_checkWCoverLin {n : ℕ} {intervals : List (ℚ × ℚ)}
    (hcover : checkWCoverLin n intervals = true) {W : ℝ}
    (hW_lo : (7 / 10 : ℝ) ≤ W) (hW_hi : W ≤ (7 / 10 : ℝ) * (n : ℝ)) :
    ∃ I ∈ intervals, (I.1 : ℝ) ≤ W ∧ W ≤ (I.2 : ℝ) := by
  cases intervals with
  | nil => simp [checkWCoverLin] at hcover
  | cons I rest =>
    unfold checkWCoverLin at hcover
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcover
    have hIlo : (I.1 : ℝ) ≤ W := by
      have h1 : (I.1 : ℝ) ≤ ((7 / 10 : ℚ) : ℝ) := by exact_mod_cast hcover.1
      push_cast at h1; linarith
    exact exists_mem_of_checkWCoverLinAux rest I hIlo hW_hi hcover.2

/-- Tagged `W_lin`-interval cell table `[lo, hi]` for `StagedCellsWLin19..21`. -/
structure WIntervalCellsLin where
  lo : ℚ
  hi : ℚ
  rows : List CellRow
  deriving DecidableEq, Repr

/-- **End-to-End `LonelyRunnerPosInt n (1 / (n + 1))` Deduction from `W_lin`-Sliced Tables:**
Pure-kernel closure matching `StagedCellsWLin19..21`! -/
theorem lonelyRunnerPosInt_of_wlin_tables {n : ℕ} (hn : 0 < n)
    (tables₂ : List WIntervalCellsLin)
    (B_target B_scen : ℚ) (D : ℕ) (B_cert : ℚ) (primes : List ℕ)
    (m_c k_c c_c d_c modulus : ℕ)
    (hprime : checkPrimeCert D B_cert primes m_c k_c c_c d_c modulus = true)
    (hB_cert : B_target ≤ B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverLin n (tables₂.map fun t => (t.lo, t.hi)) = true)
    (htables₂_ok : ∀ t ∈ tables₂, t.rows.all (checkCellRow n B_scen) = true)
    (hD : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes.toFinset, q ∣ speedProd v)
    (S₂ : WIntervalCellsLin → ℕ)
    (F₂_stage : ∀ t : WIntervalCellsLin, ℕ → ∀ c : { c : CellRow // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables₂, ∀ v : Fin n → ℕ, ∀ k₀ : Fin n, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalWLin (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalWLin (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      (∀ q ∈ primes.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRow // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        Staged.SectionBoundHolds v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound D B_cert primes m_c k_c c_c d_c modulus hprime
  have hlog_gt : (B_target : ℝ) < Real.log ((D * ∏ q ∈ primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  refine lonelyRunnerPosInt_of_lrc (lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / M
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hk₀_max i (Finset.mem_univ i)))⟩
  have hk₀_eq : u k₀ = 1 := div_self hM_pos.ne'
  have hW_bounds := totalWLin_bounds hu_bounds k₀ hk₀_eq
  rcases exists_mem_of_checkWCoverLin hcover hW_bounds.1 hW_bounds.2 with ⟨I, hI_map, hI_lo, hI_hi⟩
  rcases List.mem_map.mp hI_map with ⟨t, ht_mem, rfl⟩
  have hdiv_all : (D * ∏ q ∈ primes.toFinset, q) ∣ speedProd v :=
    TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (hD v hv hprim) (hq v hv hprim)
  have hsp_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv.1 i
  have hmod_le : (D * ∏ q ∈ primes.toFinset, q : ℕ) ≤ speedProd v :=
    Nat.le_of_dvd hsp_pos hdiv_all
  have hmod_pos : (0 : ℝ) < ((D * ∏ q ∈ primes.toFinset, q : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hdiv_all hsp_pos
  have hlog_ge : (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) := by
    have hlog_le : Real.log ((D * ∏ q ∈ primes.toFinset, q : ℕ) : ℝ) ≤ Real.log (speedProd v : ℝ) :=
      Real.log_le_log hmod_pos (by exact_mod_cast hmod_le)
    linarith
  rcases hcell₂ t ht_mem v k₀ (fun i => hk₀_max i (Finset.mem_univ i)) hv hprim hI_lo hI_hi
    (hq v hv hprim) with ⟨c, tSum, hsec, hinit, hstep⟩
  have hfinal_sat : ∀ j : Fin c.1.m, (F₂_stage t (S₂ t) c j : ℝ) ≤ tSum j := by
    have hind : ∀ s ≤ S₂ t, ∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j := by
      intro s
      induction s with
      | zero => intro _; exact hinit
      | succ s' ih =>
        intro hs
        exact hstep s' (by omega) hlog_ge (ih (by omega))
    exact hind (S₂ t) le_rfl
  rw [hF₂_end t c] at hfinal_sat
  have hrow_ok : checkCellRow n B_scen c.1 = true :=
    (List.all_eq_true.mp (htables₂_ok t ht_mem)) c.1 c.2
  have hchk_fin : Staged.checkCellFinal n c.1.r c.1.m c.1.X (listToFin c.1.m c.1.Fs)
      (listToFin c.1.m c.1.ds) c.1.B' B_scen c.1.cert = true := by
    unfold checkCellRow at hrow_ok
    simp only [Bool.and_eq_true] at hrow_ok
    exact hrow_ok.2
  have hlt_scen : Real.log (speedProd v : ℝ) < (B_scen : ℝ) :=
    (Staged.log_speedProd_lt_of_checkCellFinal v hsec hfinal_sat hchk_fin).2
  have hscen_le : (B_scen : ℝ) ≤ (B_target : ℝ) := Rat.cast_le.mpr hB_scen
  linarith

end Stage2ClosureLin

end LonelyRunner.LinearMetricW


