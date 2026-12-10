module

public import Mathlib
public import LonelyRunner.Sieve.LinearMetricW
public import LonelyRunner.Sieve.Hkz3Pooling
public import LonelyRunner.Sieve.GenumCapsExtra

@[expose] public section

/-!
# Wave 12 Lever B: Universal (`∀ n`) Pure-Kernel Cube-Root Speed-Weight Metric `Mix(.60, 1/3)`

Formalizes the complete universal (`∀ n`) pure-kernel `Mix(.60, 1/3)` cube-root speed-weight metric
`q_cube(u) = 1 + (2/3) u^{1/3}` (`c = 2/3`, `Q_max = 5/3`, `w_max = 3/5`) via exact rational
`t = u^{1/3} ∈ [0, 1]` reparametrization (`u = t³`, `u² = t⁶`, `q_cube(t³) = 1 + (2/3) t`,
`w_cube(t³) = t⁶ / (1 + (2/3) t)`) and rational outer-envelope certificates on `u^{1/3}`:

1. **§1 `Mix(.60, 1/3)` Core Analytic Identities & Rational Outer-Envelope Certificates:**
   - `cbrtPos u = (max 0 u)^(1/3)`, `speedWeightCube u = 1 + (2/3) cbrtPos u`,
     `rppWCube u = u² / speedWeightCube u`, `speedWeightCubeT t = 1 + (2/3) t`,
     `rppWCubeT t = t⁶ / (1 + (2/3) t)`, `rppWCubeTQ t = t⁶ / (1 + (2/3) t)`.
   - Rational outer-envelope brackets on `u^{1/3}` (`cbrt_between_of_cube_bracket`,
     `speedWeightCube_bracket_of_rat_cube`, `rppWCube_bracket_of_rat_cube`).
   - Exact algebraic concavity (`qOfWCubeSlope_antitone` for `d²q/dw² ≤ 0`, plus exact tangent
     dominance `speedWeightCubeT_le_tangent` with strictly positive polynomial residual).
   - IVT existence `exists_rppWCubeT_eq` and Jensen inequality `sum_speedWeightCube_le_card_mul_of_avg`.
   - Global convexity of `u² = t⁶` in `w_cube(u)` (`sq_ge_jensen_tangent_cube`) for ALL `t₀ ≥ 0`
     with exact positive polynomial residual.
   - Exact rational `M_n` bound `u² / q_cube(u)^n ≤ 531441 (n - 6)^(n - 6) / n^n` for `n ≥ 7`
     via 2-term weighted AM-GM (`speedSq_div_speedWeightCube_pow_le`, exact at `n = 18`: `64 / 531441`).
2. **§2 `Q_max = 5/3` Sliced Lemma R++ with `W_lo`/`u₀ = 1` Split (`t = m / M` Grid):**
   - `rppGWCube`, `rppGWCubeQ`, `phiCellWCubeQ`, `phiUpWCubeQ`, `rppRadWCubeQ`,
     `withinRppWCubeQ`, `RppAllOKWCubeQ`.
   - Pure-`ℕ` dyadic coarse-to-fine + `(s, a)`-compressed evaluator `rppPassTableFastWCubeQ`
     and soundness `rppPassTableFastWCubeQ_sound`.
   - Unconditional bridges `rpp_continuous_le_phiUpWCubeQ` and `sum_sqrt_cost_sq_le_rppWCube`
     to `TorusRpp.sum_leverageScore_projOff_subset_le`.
3. **§3 Two-Sided (`λ ≥ 0` and `λ < 0`) `H_W` Dual (`t = u^{1/3}` Exact-Rational Grids):**
   - `CubeGridPt`, `checkBotGridOkCubePos`, `checkBotGridOkCubeNeg`,
     `checkDirectWCubePosTail`, `checkDirectWCubeNegTail`,
     `checkSchurWJensenCubePosTail`, `checkSchurWJensenCubeNegTail`.
   - `botCoordCubePos_ge`, `botCoordCubeNeg_ge`,
     `direct_W_cube_pos_of_grid`, `direct_W_cube_neg_of_grid`,
     `schur_W_jensen_cube_pos_of_grid`, `schur_W_jensen_cube_neg_of_grid`.
   - Direct-W `SectionBoundHoldsHkz3` bridge (`sectionBoundHoldsHkz3_of_projected_covol_directWCube`).
4. **§4 `Q_max = 5/3` Cell-Coupled `Dmax`, `PddWaste`, `checkWCoverCube` & Stacked `HKZ-3` Closure:**
   - `rankPrefPowNCube`, `maxCellPrefPowNCube`, `t3wOkCubeQ`,
     `checkDmaxWitnessCellRowCubeQ`, `checkPddWitnessRowCubeQ`.
   - `prod_u_sq_div_q_W_le_cell_amgm_cube`, `checkWCoverCube`, `exists_mem_of_checkWCoverCube`.
   - `lonelyRunnerPosInt_of_wcube_hkz3_tables` reusing `LinearMetricW.checkPrimeCert` and
     `GenumCapsExtra.checkCellRowHkz3`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.CubeRootMetricW

open scoped BigOperators Matrix
open LonelyRunner
open LonelyRunner.WeightedRounding
open LonelyRunner.TorusRpp
open LonelyRunner.FlagGeometry
open LonelyRunner.Staged
open LonelyRunner.PddWaste
open LonelyRunner.LinearMetricW
open LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCapsExtra

/-! ## §1  `Mix(.60, 1/3)` Metric `q_cube(u) = 1 + (2/3)u^{1/3}`, Outer Envelopes, Concavity, Jensen & Sharp `M_n` -/

section CubeRootMetricCore

/-- Nonnegative cube root `(max 0 u)^(1/3)` (equals `u^(1/3)` for all `u ≥ 0`, nonnegative for all `u : ℝ`). -/
noncomputable def cbrtPos (u : ℝ) : ℝ := (max 0 u) ^ ((1 : ℝ) / 3)

/-- `t`-reparametrized speed weight `q_T(t) = 1 + (2/3) t`. -/
noncomputable def speedWeightCubeT (t : ℝ) : ℝ := 1 + (2 / 3 : ℝ) * t

/-- Exact rational counterpart of `speedWeightCubeT`: `1 + (2/3) t`. -/
def speedWeightCubeTQ (t : ℚ) : ℚ := 1 + (2 / 3 : ℚ) * t

/-- `Mix(.60, 1/3)` speed weight `q_cube(u) = 1 + (2/3) u^{1/3}` (`Q_max = 5/3`, `w_max = 3/5`). -/
noncomputable def speedWeightCube (u : ℝ) : ℝ := 1 + (2 / 3 : ℝ) * cbrtPos u

/-- `Mix(.60, 1/3)` coordinate weight `w_cube(u) = u² / q_cube(u)`. -/
noncomputable def rppWCube (u : ℝ) : ℝ := u ^ 2 / speedWeightCube u

/-- `t = u^{1/3}` reparametrization of `w_cube(u)`: `w_T(t) = t⁶ / (1 + (2/3) t)`. -/
noncomputable def rppWCubeT (t : ℝ) : ℝ := t ^ 6 / speedWeightCubeT t

/-- Exact rational counterpart of `rppWCubeT`: `t⁶ / (1 + (2/3) t)`. -/
def rppWCubeTQ (t : ℚ) : ℚ := t ^ 6 / speedWeightCubeTQ t

/-- Total normalized weight `W_cube(u) = ∑ i, w_cube(u i)`. -/
noncomputable def totalWCube {n : ℕ} (u : Fin n → ℝ) : ℝ := ∑ i : Fin n, rppWCube (u i)

/-- Tangent slope `dq/dw` at `t₀ = u₀^{1/3} > 0`. -/
noncomputable def qOfWCubeSlope (t₀ : ℝ) : ℝ :=
  (2 / 3 : ℝ) * (1 + (2 / 3 : ℝ) * t₀) ^ 2 / (t₀ ^ 5 * (6 + (10 / 3 : ℝ) * t₀))

/-- `Mix(.60, 1/3)` parallel-class weight share `ρ_cube(C) = (∑_{i ∈ C} w_cube(u i)) / totalWCube u`. -/
noncomputable def classWeightShareCube {n : ℕ} (u : Fin n → ℝ) (C : Finset (Fin n)) : ℝ :=
  (∑ i ∈ C, rppWCube (u i)) / totalWCube u

theorem cbrtPos_nonneg (u : ℝ) : 0 ≤ cbrtPos u :=
  Real.rpow_nonneg (le_max_left 0 u) _

theorem cbrtPos_zero : cbrtPos 0 = 0 := by
  unfold cbrtPos; norm_num

theorem cbrtPos_one : cbrtPos 1 = 1 := by
  unfold cbrtPos; norm_num

theorem cbrtPos_pos {u : ℝ} (hu : 0 < u) : 0 < cbrtPos u := by
  unfold cbrtPos
  rw [max_eq_right hu.le]
  exact Real.rpow_pos_of_pos hu _

theorem cbrtPos_mono {a b : ℝ} (hab : a ≤ b) : cbrtPos a ≤ cbrtPos b :=
  Real.rpow_le_rpow (le_max_left 0 a) (max_le_max_left 0 hab) (by norm_num)

theorem cbrtPos_cube {t : ℝ} (ht0 : 0 ≤ t) : cbrtPos (t ^ 3) = t := by
  unfold cbrtPos
  rw [max_eq_right (pow_nonneg ht0 3), ← Real.rpow_natCast t 3, ← Real.rpow_mul ht0]
  norm_num

theorem cube_cbrtPos {u : ℝ} (hu0 : 0 ≤ u) : (cbrtPos u) ^ 3 = u := by
  unfold cbrtPos
  rw [max_eq_right hu0, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hu0]
  norm_num

theorem speedWeightCubeTQ_cast (t : ℚ) :
    ((speedWeightCubeTQ t : ℚ) : ℝ) = speedWeightCubeT (t : ℝ) := by
  unfold speedWeightCubeTQ speedWeightCubeT; push_cast; rfl

theorem rppWCubeTQ_cast (t : ℚ) :
    ((rppWCubeTQ t : ℚ) : ℝ) = rppWCubeT (t : ℝ) := by
  unfold rppWCubeTQ rppWCubeT
  rw [Rat.cast_div, Rat.cast_pow, speedWeightCubeTQ_cast]

theorem speedWeightCubeT_pos {t : ℝ} (ht0 : 0 ≤ t) : 0 < speedWeightCubeT t := by
  unfold speedWeightCubeT; linarith

theorem one_le_speedWeightCubeT {t : ℝ} (ht0 : 0 ≤ t) : 1 ≤ speedWeightCubeT t := by
  unfold speedWeightCubeT; linarith

theorem speedWeightCubeT_mono {a b : ℝ} (hab : a ≤ b) :
    speedWeightCubeT a ≤ speedWeightCubeT b := by
  unfold speedWeightCubeT; linarith

theorem speedWeightCube_eq_T_cbrt (u : ℝ) :
    speedWeightCube u = speedWeightCubeT (cbrtPos u) := rfl

theorem speedWeightCube_cube {t : ℝ} (ht0 : 0 ≤ t) :
    speedWeightCube (t ^ 3) = speedWeightCubeT t := by
  unfold speedWeightCube speedWeightCubeT
  rw [cbrtPos_cube ht0]

theorem rppWCube_eq_rppWCubeT {u : ℝ} (hu0 : 0 ≤ u) :
    rppWCube u = rppWCubeT (cbrtPos u) := by
  unfold rppWCube rppWCubeT speedWeightCube speedWeightCubeT
  have hc : (cbrtPos u) ^ 3 = u := cube_cbrtPos hu0
  have h6 : (cbrtPos u) ^ 6 = u ^ 2 := by
    calc (cbrtPos u) ^ 6 = ((cbrtPos u) ^ 3) ^ 2 := by ring
      _ = u ^ 2 := by rw [hc]
  rw [h6]

theorem rppWCube_cube {t : ℝ} (ht0 : 0 ≤ t) :
    rppWCube (t ^ 3) = rppWCubeT t := by
  rw [rppWCube_eq_rppWCubeT (pow_nonneg ht0 3), cbrtPos_cube ht0]

theorem speedWeightCube_pos (u : ℝ) : 0 < speedWeightCube u := by
  unfold speedWeightCube
  have h : 0 ≤ cbrtPos u := cbrtPos_nonneg u
  linarith

theorem one_le_speedWeightCube (u : ℝ) : 1 ≤ speedWeightCube u := by
  unfold speedWeightCube
  have h : 0 ≤ cbrtPos u := cbrtPos_nonneg u
  linarith

theorem speedWeightCube_le_qMax {u : ℝ} (hu1 : u ≤ 1) : speedWeightCube u ≤ 5 / 3 := by
  unfold speedWeightCube
  have h : cbrtPos u ≤ 1 := by
    calc cbrtPos u ≤ cbrtPos 1 := cbrtPos_mono hu1
      _ = 1 := cbrtPos_one
  linarith

theorem speedWeightCube_one : speedWeightCube 1 = 5 / 3 := by
  unfold speedWeightCube
  rw [cbrtPos_one]
  norm_num

theorem speedWeightCube_mono {a b : ℝ} (hab : a ≤ b) :
    speedWeightCube a ≤ speedWeightCube b := by
  unfold speedWeightCube
  have h := cbrtPos_mono hab
  linarith

/-! ### Rational Outer-Envelope Certificates on `u^{1/3}` -/

/-- Exact rational outer-envelope bracket on `u^{1/3}`: if `0 ≤ sLo`, `0 ≤ sHi`, and
`sLo³ ≤ u ≤ sHi³`, then `sLo ≤ cbrtPos u ≤ sHi`. -/
theorem cbrt_between_of_cube_bracket {u : ℝ} {sLo sHi : ℚ}
    (hlo0 : 0 ≤ sLo) (hhi0 : 0 ≤ sHi)
    (hlo : ((sLo : ℝ)) ^ 3 ≤ u) (hhi : u ≤ ((sHi : ℝ)) ^ 3) :
    (sLo : ℝ) ≤ cbrtPos u ∧ cbrtPos u ≤ (sHi : ℝ) := by
  have hloR : (0 : ℝ) ≤ (sLo : ℝ) := by exact_mod_cast hlo0
  have hhiR : (0 : ℝ) ≤ (sHi : ℝ) := by exact_mod_cast hhi0
  constructor
  · rw [← cbrtPos_cube hloR]
    exact cbrtPos_mono hlo
  · rw [← cbrtPos_cube hhiR]
    exact cbrtPos_mono hhi

/-- Rational outer-envelope bracket on `speedWeightCube u = 1 + (2/3) u^{1/3}`. -/
theorem speedWeightCube_bracket_of_rat_cube {u : ℝ} {sLo sHi : ℚ}
    (hlo0 : 0 ≤ sLo) (hhi0 : 0 ≤ sHi)
    (hlo : ((sLo : ℝ)) ^ 3 ≤ u) (hhi : u ≤ ((sHi : ℝ)) ^ 3) :
    (speedWeightCubeTQ sLo : ℝ) ≤ speedWeightCube u ∧
      speedWeightCube u ≤ (speedWeightCubeTQ sHi : ℝ) := by
  rcases cbrt_between_of_cube_bracket hlo0 hhi0 hlo hhi with ⟨h1, h2⟩
  rw [speedWeightCubeTQ_cast, speedWeightCubeTQ_cast, speedWeightCube_eq_T_cbrt]
  exact ⟨speedWeightCubeT_mono h1, speedWeightCubeT_mono h2⟩

/-- Rational outer-envelope bracket on `rppWCube u = u² / speedWeightCube u`. -/
theorem rppWCube_bracket_of_rat_cube {u : ℝ} (_hu0 : 0 ≤ u) {uQ sLo sHi : ℚ}
    (hu_eq : u = (uQ : ℝ)) (hlo0 : 0 ≤ sLo) (hhi0 : 0 ≤ sHi)
    (hlo : ((sLo : ℝ)) ^ 3 ≤ u) (hhi : u ≤ ((sHi : ℝ)) ^ 3) :
    ((uQ ^ 2 / speedWeightCubeTQ sHi : ℚ) : ℝ) ≤ rppWCube u ∧
      rppWCube u ≤ ((uQ ^ 2 / speedWeightCubeTQ sLo : ℚ) : ℝ) := by
  rcases speedWeightCube_bracket_of_rat_cube hlo0 hhi0 hlo hhi with ⟨hq1, hq2⟩
  have hqLo_pos : (0 : ℝ) < (speedWeightCubeTQ sLo : ℝ) := by
    rw [speedWeightCubeTQ_cast]; exact speedWeightCubeT_pos (by exact_mod_cast hlo0)
  have hq_pos : 0 < speedWeightCube u := speedWeightCube_pos u
  unfold rppWCube
  rw [hu_eq] at hq1 hq2 hq_pos ⊢
  push_cast
  exact ⟨div_le_div_of_nonneg_left (sq_nonneg _) hq_pos hq2,
    div_le_div_of_nonneg_left (sq_nonneg _) hqLo_pos hq1⟩

theorem rppWCubeT_zero : rppWCubeT 0 = 0 := by
  unfold rppWCubeT speedWeightCubeT; norm_num

theorem rppWCubeT_one : rppWCubeT 1 = 3 / 5 := by
  unfold rppWCubeT speedWeightCubeT; norm_num

theorem rppWCube_zero : rppWCube 0 = 0 := by
  unfold rppWCube speedWeightCube; norm_num

theorem rppWCube_one : rppWCube 1 = 3 / 5 := by
  unfold rppWCube; rw [speedWeightCube_one]; norm_num

theorem rppWCubeT_nonneg {t : ℝ} (ht0 : 0 ≤ t) : 0 ≤ rppWCubeT t :=
  div_nonneg (by positivity) (speedWeightCubeT_pos ht0).le

theorem rppWCube_nonneg (u : ℝ) : 0 ≤ rppWCube u :=
  div_nonneg (sq_nonneg u) (speedWeightCube_pos u).le

theorem rppWCube_pos {u : ℝ} (hu0 : 0 < u) : 0 < rppWCube u :=
  div_pos (sq_pos_of_pos hu0) (speedWeightCube_pos u)

theorem rppWCubeT_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) :
    rppWCubeT a ≤ rppWCubeT b := by
  have hb0 : 0 ≤ b := le_trans ha0 hab
  have hqa : 0 < speedWeightCubeT a := speedWeightCubeT_pos ha0
  have hqb : 0 < speedWeightCubeT b := speedWeightCubeT_pos hb0
  unfold rppWCubeT
  rw [div_le_div_iff₀ hqa hqb]
  unfold speedWeightCubeT
  have hdiff : b ^ 6 * (1 + 2 / 3 * a) - a ^ 6 * (1 + 2 / 3 * b) =
      (b - a) * ((b ^ 5 + b ^ 4 * a + b ^ 3 * a ^ 2 + b ^ 2 * a ^ 3 + b * a ^ 4 + a ^ 5) +
        2 / 3 * a * b * (b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4)) := by ring
  have hfac : 0 ≤ (b ^ 5 + b ^ 4 * a + b ^ 3 * a ^ 2 + b ^ 2 * a ^ 3 + b * a ^ 4 + a ^ 5) +
      2 / 3 * a * b * (b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4) := by positivity
  have hprod : 0 ≤ (b - a) *
      ((b ^ 5 + b ^ 4 * a + b ^ 3 * a ^ 2 + b ^ 2 * a ^ 3 + b * a ^ 4 + a ^ 5) +
        2 / 3 * a * b * (b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4)) :=
    mul_nonneg (sub_nonneg.mpr hab) hfac
  linarith

theorem rppWCubeT_strictMono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) :
    rppWCubeT a < rppWCubeT b := by
  have hb0 : 0 < b := lt_of_le_of_lt ha0 hab
  have hqa : 0 < speedWeightCubeT a := speedWeightCubeT_pos ha0
  have hqb : 0 < speedWeightCubeT b := speedWeightCubeT_pos hb0.le
  unfold rppWCubeT
  rw [div_lt_div_iff₀ hqa hqb]
  unfold speedWeightCubeT
  have hdiff : b ^ 6 * (1 + 2 / 3 * a) - a ^ 6 * (1 + 2 / 3 * b) =
      (b - a) * ((b ^ 5 + b ^ 4 * a + b ^ 3 * a ^ 2 + b ^ 2 * a ^ 3 + b * a ^ 4 + a ^ 5) +
        2 / 3 * a * b * (b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4)) := by ring
  have hpos1 : 0 < b ^ 5 := by positivity
  have hpos2 : 0 ≤ b ^ 4 * a + b ^ 3 * a ^ 2 + b ^ 2 * a ^ 3 + b * a ^ 4 + a ^ 5 +
      2 / 3 * a * b * (b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4) := by positivity
  have hprod : 0 < (b - a) *
      ((b ^ 5 + b ^ 4 * a + b ^ 3 * a ^ 2 + b ^ 2 * a ^ 3 + b * a ^ 4 + a ^ 5) +
        2 / 3 * a * b * (b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4)) :=
    mul_pos (sub_pos.mpr hab) (by linarith)
  linarith

theorem rppWCube_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) :
    rppWCube a ≤ rppWCube b := by
  have hb0 : 0 ≤ b := le_trans ha0 hab
  rw [rppWCube_eq_rppWCubeT ha0, rppWCube_eq_rppWCubeT hb0]
  exact rppWCubeT_mono (cbrtPos_nonneg a) (cbrtPos_mono hab)

theorem rppWCube_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ rppWCube u ∧ rppWCube u ≤ 3 / 5 :=
  ⟨rppWCube_nonneg u, (rppWCube_mono hu0 hu1).trans_eq rppWCube_one⟩

theorem totalWCube_bounds {n : ℕ} {u : Fin n → ℝ}
    (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (k₀ : Fin n) (hk₀ : u k₀ = 1) :
    (3 / 5 : ℝ) ≤ totalWCube u ∧ totalWCube u ≤ (3 / 5 : ℝ) * (n : ℝ) := by
  constructor
  · have hsingle : rppWCube (u k₀) ≤ ∑ i : Fin n, rppWCube (u i) :=
      Finset.single_le_sum (fun i _ => rppWCube_nonneg (u i)) (Finset.mem_univ k₀)
    simpa [totalWCube, hk₀, rppWCube_one] using hsingle
  · calc totalWCube u = ∑ i : Fin n, rppWCube (u i) := rfl
      _ ≤ ∑ _i : Fin n, (3 / 5 : ℝ) :=
          Finset.sum_le_sum fun i _ => (rppWCube_bounds (hu i).1.le (hu i).2).2
      _ = (3 / 5 : ℝ) * (n : ℝ) := by simp [mul_comm]

/-- **Algebraic Concavity (`d²q/dw² ≤ 0`):** the slope `dq/dw(t)` is strictly decreasing on `(0, ∞)`. -/
theorem qOfWCubeSlope_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    qOfWCubeSlope b ≤ qOfWCubeSlope a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hrew : ∀ t : ℝ, 0 < t →
      qOfWCubeSlope t = (2 / 3 : ℝ) * (1 / t + 2 / 3) ^ 2 / (t ^ 3 * (6 + (10 / 3 : ℝ) * t)) := by
    intro t ht
    unfold qOfWCubeSlope
    have h6 : (6 + (10 / 3 : ℝ) * t) ≠ 0 := by linarith
    field_simp [ht.ne', h6]
  rw [hrew a ha, hrew b hb]
  have hnum : (2 / 3 : ℝ) * (1 / b + 2 / 3) ^ 2 ≤ (2 / 3 : ℝ) * (1 / a + 2 / 3) ^ 2 := by
    have hinv : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha hab
    have hsq : (1 / b + 2 / 3) ^ 2 ≤ (1 / a + 2 / 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith
  have hden : a ^ 3 * (6 + (10 / 3 : ℝ) * a) ≤ b ^ 3 * (6 + (10 / 3 : ℝ) * b) :=
    mul_le_mul (pow_le_pow_left₀ ha.le hab 3) (by linarith) (by positivity) (by positivity)
  exact div_le_div₀ (by positivity) hnum (by positivity) hden

/-- **Exact Tangent Concavity Identity for `Mix(.60, 1/3)` (`speedWeightCubeT_le_tangent`):**
For every `t₀ > 0` and `t ≥ 0`, the tangent line in `w = t⁶ / (1 + (2/3) t)` at `t₀` dominates
`1 + (2/3) t` with an explicitly nonnegative polynomial residual. -/
theorem speedWeightCubeT_le_tangent {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 ≤ t) :
    speedWeightCubeT t ≤ speedWeightCubeT t₀ + qOfWCubeSlope t₀ * (rppWCubeT t - rppWCubeT t₀) := by
  have hq0 : 0 < 1 + (2 / 3 : ℝ) * t₀ := by linarith
  have hq : 0 < 1 + (2 / 3 : ℝ) * t := by linarith
  have h6 : 0 < 6 + (10 / 3 : ℝ) * t₀ := by linarith
  have hid :
      speedWeightCubeT t₀ + qOfWCubeSlope t₀ * (rppWCubeT t - rppWCubeT t₀) - speedWeightCubeT t =
        (2 / 3 : ℝ) * (t - t₀) ^ 2 *
          ((1 + (2 / 3 : ℝ) * t₀) ^ 2 *
              (t ^ 4 + 2 * t ^ 3 * t₀ + 3 * t ^ 2 * t₀ ^ 2 + 4 * t * t₀ ^ 3) +
            t₀ ^ 4 * (5 + (8 / 3 : ℝ) * t₀)) /
          (t₀ ^ 5 * (6 + (10 / 3 : ℝ) * t₀) * (1 + (2 / 3 : ℝ) * t)) := by
    unfold rppWCubeT speedWeightCubeT qOfWCubeSlope
    field_simp [ht₀.ne', h6.ne', hq0.ne', hq.ne']
    ring
  have hnn : 0 ≤ (2 / 3 : ℝ) * (t - t₀) ^ 2 *
      ((1 + (2 / 3 : ℝ) * t₀) ^ 2 *
          (t ^ 4 + 2 * t ^ 3 * t₀ + 3 * t ^ 2 * t₀ ^ 2 + 4 * t * t₀ ^ 3) +
        t₀ ^ 4 * (5 + (8 / 3 : ℝ) * t₀)) /
      (t₀ ^ 5 * (6 + (10 / 3 : ℝ) * t₀) * (1 + (2 / 3 : ℝ) * t)) := by positivity
  linarith

/-- IVT existence of `t ∈ [0, 1]` satisfying `rppWCubeT t = w` for every `w ∈ [0, 3/5]`. -/
theorem exists_rppWCubeT_eq {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 3 / 5) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ rppWCubeT t = w := by
  have hcont : ContinuousOn rppWCubeT (Set.Icc (0 : ℝ) 1) := by
    unfold rppWCubeT speedWeightCubeT
    refine ContinuousOn.div (continuous_pow 6).continuousOn
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn) ?_
    intro x hx
    have : 0 ≤ x := hx.1
    linarith
  have hmem : w ∈ Set.Icc (rppWCubeT 0) (rppWCubeT 1) := by
    rw [rppWCubeT_zero, rppWCubeT_one]; exact ⟨hw0, hw1⟩
  rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem with ⟨t, ht, hteq⟩
  exact ⟨t, ht.1, ht.2, hteq⟩

/-- **Jensen's Inequality for `Mix(.60, 1/3)` (`sum_speedWeightCube_le_card_mul_of_avg`):**
If `t₀ ∈ [0, 1]` satisfies `rppWCubeT t₀ = (∑ i ∈ F, rppWCube (u i)) / |F|`, then
`∑ i ∈ F, speedWeightCube (u i) ≤ |F| * speedWeightCubeT t₀`. -/
theorem sum_speedWeightCube_le_card_mul_of_avg {ι : Type*} (F : Finset ι) (hF : F.Nonempty)
    (u : ι → ℝ) (hu : ∀ i ∈ F, 0 ≤ u i ∧ u i ≤ 1)
    {t₀ : ℝ} (ht₀0 : 0 ≤ t₀)
    (havg : rppWCubeT t₀ = (∑ i ∈ F, rppWCube (u i)) / (F.card : ℝ)) :
    ∑ i ∈ F, speedWeightCube (u i) ≤ (F.card : ℝ) * speedWeightCubeT t₀ := by
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hsum_w : ∑ i ∈ F, rppWCube (u i) = (F.card : ℝ) * rppWCubeT t₀ := by
    rw [havg, mul_div_cancel₀ _ hcard_pos.ne']
  by_cases ht₀_zero : t₀ = 0
  · subst ht₀_zero
    rw [rppWCubeT_zero, mul_zero] at hsum_w
    have hall0 : ∀ i ∈ F, rppWCube (u i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => rppWCube_nonneg (u i)).mp hsum_w
    have hu0 : ∀ i ∈ F, u i = 0 := fun i hi => by
      have hw0 := hall0 i hi
      unfold rppWCube at hw0
      have hq := (speedWeightCube_pos (u i)).ne'
      have hsq : (u i) ^ 2 = 0 := (div_eq_zero_iff.mp hw0).resolve_right hq
      exact sq_eq_zero_iff.mp hsq
    calc ∑ i ∈ F, speedWeightCube (u i)
        = ∑ _i ∈ F, speedWeightCubeT 0 := Finset.sum_congr rfl fun i hi => by
            rw [hu0 i hi]; unfold speedWeightCube speedWeightCubeT; rw [cbrtPos_zero]
      _ ≤ (F.card : ℝ) * speedWeightCubeT 0 := by simp
  · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀0 (Ne.symm ht₀_zero)
    have hpt : ∀ i ∈ F, speedWeightCube (u i) ≤
        speedWeightCubeT t₀ + qOfWCubeSlope t₀ * (rppWCube (u i) - rppWCubeT t₀) := fun i hi => by
      rw [speedWeightCube_eq_T_cbrt, rppWCube_eq_rppWCubeT (hu i hi).1]
      exact speedWeightCubeT_le_tangent ht₀_pos (cbrtPos_nonneg (u i))
    calc ∑ i ∈ F, speedWeightCube (u i)
        ≤ ∑ i ∈ F, (speedWeightCubeT t₀ + qOfWCubeSlope t₀ * (rppWCube (u i) - rppWCubeT t₀)) :=
          Finset.sum_le_sum hpt
      _ = (F.card : ℝ) * speedWeightCubeT t₀ +
            qOfWCubeSlope t₀ * ((∑ i ∈ F, rppWCube (u i)) - (F.card : ℝ) * rppWCubeT t₀) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
              Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (F.card : ℝ) * speedWeightCubeT t₀ := by rw [hsum_w]; ring

/-- **Global Convexity of `u² = t⁶` in `w_cube(u)` (`sq_ge_jensen_tangent_cube`):**
Holds for ALL `t₀ ≥ 0` and ALL `u ≥ 0`. -/
theorem sq_ge_jensen_tangent_cube {t₀ u : ℝ} (ht₀ : 0 ≤ t₀) (hu : 0 ≤ u) :
    (6 * (1 + (2 / 3 : ℝ) * t₀) ^ 2 / (6 + (10 / 3 : ℝ) * t₀)) * rppWCube u -
      (2 / 3 : ℝ) * t₀ ^ 7 / (6 + (10 / 3 : ℝ) * t₀) ≤ u ^ 2 := by
  set t : ℝ := cbrtPos u
  have ht : 0 ≤ t := cbrtPos_nonneg u
  have hu_eq : u = t ^ 3 := (cube_cbrtPos hu).symm
  have h6 : 0 < 6 + (10 / 3 : ℝ) * t₀ := by linarith
  have hq : 0 < 1 + (2 / 3 : ℝ) * t := by linarith
  have hw_eq : rppWCube u = t ^ 6 / (1 + (2 / 3 : ℝ) * t) := by
    rw [rppWCube_eq_rppWCubeT hu]; rfl
  have hid :
      t ^ 6 - ((6 * (1 + (2 / 3 : ℝ) * t₀) ^ 2 / (6 + (10 / 3 : ℝ) * t₀)) *
          (t ^ 6 / (1 + (2 / 3 : ℝ) * t)) -
        (2 / 3 : ℝ) * t₀ ^ 7 / (6 + (10 / 3 : ℝ) * t₀)) =
        (2 / 3 : ℝ) * (t - t₀) ^ 2 *
          ((6 + (10 / 3 : ℝ) * t₀) * t ^ 5 +
            (5 + (8 / 3 : ℝ) * t₀) * t₀ * t ^ 4 +
            (4 + 2 * t₀) * t₀ ^ 2 * t ^ 3 +
            (3 + (4 / 3 : ℝ) * t₀) * t₀ ^ 3 * t ^ 2 +
            (2 + (2 / 3 : ℝ) * t₀) * t₀ ^ 4 * t +
            t₀ ^ 5) /
          ((6 + (10 / 3 : ℝ) * t₀) * (1 + (2 / 3 : ℝ) * t)) := by
    field_simp [h6.ne', hq.ne']
    ring
  have hnn : 0 ≤ (2 / 3 : ℝ) * (t - t₀) ^ 2 *
      ((6 + (10 / 3 : ℝ) * t₀) * t ^ 5 +
        (5 + (8 / 3 : ℝ) * t₀) * t₀ * t ^ 4 +
        (4 + 2 * t₀) * t₀ ^ 2 * t ^ 3 +
        (3 + (4 / 3 : ℝ) * t₀) * t₀ ^ 3 * t ^ 2 +
        (2 + (2 / 3 : ℝ) * t₀) * t₀ ^ 4 * t +
        t₀ ^ 5) /
      ((6 + (10 / 3 : ℝ) * t₀) * (1 + (2 / 3 : ℝ) * t)) := by positivity
  rw [hw_eq]
  have hu2 : u ^ 2 = t ^ 6 := by rw [hu_eq]; ring
  rw [hu2]
  linarith

/-- **Exact Rational Sharp `M_n` Bound for `Mix(.60, 1/3)` (`speedSq_div_speedWeightCube_pow_le`):**
For every `n ≥ 7` and `u ∈ (0, 1]`,
`u² / (1 + (2/3) u^{1/3})^n ≤ 531441 (n - 6)^(n - 6) / n^n` (2-term weighted AM-GM proof).
At `n = 18` this attains the exact global maximum `64 / 531441` at `t* = 3/4`. -/
theorem speedSq_div_speedWeightCube_pow_le {n : ℕ} (hn : 7 ≤ n) {u : ℝ}
    (hu0 : 0 < u) (_hu1 : u ≤ 1) :
    u ^ 2 / (speedWeightCube u) ^ n ≤
      (531441 : ℝ) * ((n : ℝ) - 6) ^ (n - 6) / (n : ℝ) ^ n := by
  set t : ℝ := cbrtPos u
  have ht0 : 0 < t := cbrtPos_pos hu0
  have hu2_eq : u ^ 2 = t ^ 6 := by
    have hc : t ^ 3 = u := cube_cbrtPos hu0.le
    calc u ^ 2 = (t ^ 3) ^ 2 := by rw [hc]
      _ = t ^ 6 := by ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn6_pos : (0 : ℝ) < (n : ℝ) - 6 := by
    have : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hq_pos : 0 < speedWeightCube u := speedWeightCube_pos u
  set w1 : ℝ := ((n : ℝ) - 6) / (n : ℝ)
  set w2 : ℝ := (6 : ℝ) / (n : ℝ)
  set a : ℝ := (n : ℝ) / ((n : ℝ) - 6)
  set b : ℝ := (n : ℝ) * t / 9
  have hw1 : 0 ≤ w1 := by positivity
  have hw2 : 0 ≤ w2 := by positivity
  have hw12 : w1 + w2 = 1 := by
    dsimp [w1, w2]; field_simp [hn_pos.ne']; ring
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha_pos.le hb_pos.le hw12
  have hrhs_eq : w1 * a + w2 * b = speedWeightCube u := by
    dsimp [w1, w2, a, b, t]; unfold speedWeightCube
    field_simp [hn_pos.ne', hn6_pos.ne']
    ring
  rw [hrhs_eq] at hamgm
  have hpow := pow_le_pow_left₀ (by positivity) hamgm n
  rw [mul_pow, ← Real.rpow_natCast (a ^ w1) n, ← Real.rpow_mul ha_pos.le,
      ← Real.rpow_natCast (b ^ w2) n, ← Real.rpow_mul hb_pos.le] at hpow
  have hwn1 : w1 * (n : ℝ) = ((n - 6 : ℕ) : ℝ) := by
    dsimp [w1]
    rw [div_mul_cancel₀ _ hn_pos.ne', Nat.cast_sub (by omega : 6 ≤ n)]
    norm_num
  have hwn2 : w2 * (n : ℝ) = (6 : ℝ) := by
    dsimp [w2]; exact div_mul_cancel₀ _ hn_pos.ne'
  rw [hwn1, hwn2, Real.rpow_natCast, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
  have hsimp : a ^ (n - 6) * b ^ 6 =
      ((n : ℝ) ^ n) / (531441 * ((n : ℝ) - 6) ^ (n - 6)) * u ^ 2 := by
    rw [hu2_eq]
    dsimp [a, b]
    rw [div_pow, div_pow, mul_pow]
    have hsplit : (n : ℝ) ^ (n - 6) * (n : ℝ) ^ 6 = (n : ℝ) ^ n := by
      rw [← pow_add]; congr 1; omega
    have hden_ne : ((n : ℝ) - 6) ^ (n - 6) ≠ 0 := (pow_pos hn6_pos _).ne'
    field_simp [hden_ne]
    nlinarith [hsplit]
  rw [hsimp] at hpow
  rw [div_le_div_iff₀ (pow_pos hq_pos n) (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ 531441 * ((n : ℝ) - 6) ^ (n - 6) by positivity)
  have hden_ne : (531441 : ℝ) * ((n : ℝ) - 6) ^ (n - 6) ≠ 0 := by positivity
  have hcancel : (531441 * ((n : ℝ) - 6) ^ (n - 6)) *
      ((n : ℝ) ^ n / (531441 * ((n : ℝ) - 6) ^ (n - 6)) * u ^ 2) =
      u ^ 2 * (n : ℝ) ^ n := by
    field_simp [hden_ne]
  rw [hcancel] at hmul
  linarith

end CubeRootMetricCore

/-! ## §2  `Q_max = 5/3` Sliced Lemma R++ for `Mix(.60, 1/3)` (`t = m / M` Grid & Pure-`ℕ` Checker) -/

section RppWCubeSlice

/-- Sliced trace-subtraction fraction for `q_cube(u)` (`w_max = 3/5`):
`wF / min W_hi (wF + (n - k) * (3/5))`. -/
noncomputable def rppGWCube (n k : ℕ) (W_hi wF : ℝ) : ℝ :=
  if W_hi ≤ 0 then 0
  else wF / min W_hi (wF + ((n : ℝ) - (k : ℝ)) * (3 / 5 : ℝ))

/-- Exact rational counterpart of `rppGWCube`. -/
def rppGWCubeQ (n k : ℕ) (W_hi wF : ℚ) : ℚ :=
  if W_hi ≤ 0 then 0
  else wF / min W_hi (wF + ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ))

theorem rppGWCubeQ_cast {n k : ℕ} (hkn : k ≤ n) (W_hi wF : ℚ) :
    ((rppGWCubeQ n k W_hi wF : ℚ) : ℝ) = rppGWCube n k (W_hi : ℝ) (wF : ℝ) := by
  unfold rppGWCubeQ rppGWCube
  split_ifs with h1 h2 h2
  · simp
  · exfalso; exact h2 (by exact_mod_cast h1)
  · exfalso; exact h1 (by exact_mod_cast h2)
  · push_cast [Nat.cast_sub hkn]; rfl

theorem rppGWCube_mono_wF {n k : ℕ} (hkn : k < n) {W_hi a b : ℝ}
    (hW : 0 < W_hi) (ha0 : 0 ≤ a) (hab : a ≤ b) :
    rppGWCube n k W_hi a ≤ rppGWCube n k W_hi b := by
  unfold rppGWCube
  simp only [not_le.mpr hW, ↓reduceIte]
  have hnk : (0 : ℝ) < ((n : ℝ) - (k : ℝ)) * (3 / 5 : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  have hda : 0 < min W_hi (a + ((n : ℝ) - (k : ℝ)) * (3 / 5 : ℝ)) := lt_min hW (by linarith)
  have hdb : 0 < min W_hi (b + ((n : ℝ) - (k : ℝ)) * (3 / 5 : ℝ)) := lt_min hW (by linarith)
  rw [div_le_div_iff₀ hda hdb]
  by_cases h1 : W_hi ≤ a + ((n : ℝ) - (k : ℝ)) * (3 / 5 : ℝ)
  · have h2 : W_hi ≤ b + ((n : ℝ) - (k : ℝ)) * (3 / 5 : ℝ) := by linarith
    rw [min_eq_left h1, min_eq_left h2]
    nlinarith
  · push Not at h1
    rw [min_eq_right h1.le]
    by_cases h2 : W_hi ≤ b + ((n : ℝ) - (k : ℝ)) * (3 / 5 : ℝ)
    · rw [min_eq_left h2]
      have hsub : a * W_hi ≤ a * (b + ((n : ℝ) - (k : ℝ)) * (3 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 ha0
      nlinarith
    · push Not at h2
      rw [min_eq_right h2.le]
      nlinarith

/-- Lower bound on `wF / W` when `W ≤ W_hi`, `W ≤ wF + (n - k) * (3/5)`, and `wF_lo ≤ wF`. -/
theorem weightShareCube_ge_rppGWCube {n k : ℕ} (hkn : k < n) {W W_hi wF wF_lo : ℝ}
    (hW_pos : 0 < W) (hW_le : W ≤ W_hi)
    (hW_tail : W ≤ wF + ((n : ℝ) - (k : ℝ)) * (3 / 5 : ℝ))
    (hw0 : 0 ≤ wF_lo) (hw_le : wF_lo ≤ wF) :
    rppGWCube n k W_hi wF_lo ≤ wF / W := by
  have hWhi_pos : 0 < W_hi := lt_of_lt_of_le hW_pos hW_le
  have h1 := rppGWCube_mono_wF hkn hWhi_pos hw0 hw_le
  have h2 : rppGWCube n k W_hi wF ≤ wF / W := by
    unfold rppGWCube
    simp only [not_le.mpr hWhi_pos, ↓reduceIte]
    exact div_le_div_of_nonneg_left (le_trans hw0 hw_le) hW_pos (le_min hW_le hW_tail)
  exact h1.trans h2

/-- Case-A/B cell evaluation for `q_cube(u) = 1 + (2/3) u^{1/3}` on `M` uniform `t = u^{1/3}`
intervals `[m/M, (m+1)/M]`. Because `t = m/M` is rational, `q_cube(t³) = 1 + (2/3) t` and
`w_cube(t³) = t⁶ / (1 + (2/3) t)` are exact rationals. -/
def phiCellWCubeQ (n k ρ j M : ℕ) (W_lo W_hi : ℚ) (isCaseA : Bool) (m : ℕ) : ℚ :=
  let a : ℚ := (m : ℚ) / (M : ℚ)
  let b : ℚ := ((m + 1 : ℕ) : ℚ) / (M : ℚ)
  let wa : ℚ := rppWCubeTQ a
  let wb : ℚ := rppWCubeTQ b
  let qb : ℚ := speedWeightCubeTQ b
  let wMax : ℚ := 3 / 5
  let qMax : ℚ := 5 / 3
  let nkW : ℚ := ((n - k : ℕ) : ℚ) * wMax
  if isCaseA then
    if k = 1 then
      if wMax ≤ W_hi ∧ W_lo ≤ (n : ℚ) * wMax then
        let gW := rppGWCubeQ n 1 W_hi wMax
        if ρ = j + 1 then qMax * (j : ℚ) else qMax * ((ρ : ℚ) - gW)
      else 0
    else
      let wfa := wMax + ((k - 1 : ℕ) : ℚ) * wa
      let wfb := wMax + ((k - 1 : ℕ) : ℚ) * wb
      let qfb := qMax + ((k - 1 : ℕ) : ℚ) * qb
      if wfa ≤ W_hi ∧ W_lo ≤ wfb + nkW then
        let gW := rppGWCubeQ n k W_hi wfa
        if ρ = j + 1 then qfb * (j : ℚ) else qfb * ((ρ : ℚ) - gW)
      else 0
  else
    let wfa := (k : ℚ) * wa
    let wfb := (k : ℚ) * wb
    let qfb := (k : ℚ) * qb
    if wfa + wMax ≤ W_hi ∧ W_lo ≤ wfb + nkW then
      let gW := rppGWCubeQ n k W_hi wfa
      if ρ = j + 1 then qfb * (j : ℚ) else qfb * ((ρ : ℚ) - gW)
    else 0

/-- Maximum over all `m ∈ {0, ..., M - 1}` and both Case A (`k₀ ∈ F`) and Case B (`k₀ ∉ F`). -/
def phiUpWCubeQ (n k ρ j M : ℕ) (W_lo W_hi : ℚ) : ℚ :=
  let maxA :=
    if k = 1 then phiCellWCubeQ n 1 ρ j M W_lo W_hi true 0
    else (List.range M).foldl (fun acc m => max acc (phiCellWCubeQ n k ρ j M W_lo W_hi true m)) 0
  let maxB :=
    (List.range M).foldl (fun acc m => max acc (phiCellWCubeQ n k ρ j M W_lo W_hi false m)) 0
  max maxA maxB

/-- Exact rational `W`-sliced radical bound for `q_cube(u)` (`Q_max = 5/3`). -/
def rppRadWCubeQ (n j k ρ M : ℕ) (W_lo W_hi : ℚ) : ℚ :=
  let cap : ℚ := (5 / 3 : ℚ) * (k : ℚ) * (min ρ j : ℚ)
  if k = n then cap
  else min cap (phiUpWCubeQ n k ρ j M W_lo W_hi)

/-- `withinRppWCubeQ`: `4 * R_Q² * rad ≤ (ρ - 2k/(n+1))²` and `2k ≤ ρ(n+1)`. -/
def withinRppWCubeQ (Q n j k ρ a M : ℕ) (W_lo W_hi : ℚ) : Prop :=
  2 * k ≤ ρ * (n + 1) ∧
  4 * (Staged.RqQ Q n j a) ^ 2 * rppRadWCubeQ n j k ρ M W_lo W_hi ≤
    ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2

/-- Full `W`-sliced (`[W_lo, W_hi]`) Lemma R++ certificate predicate for `q_cube(u) = 1 + (2/3) u^{1/3}`. -/
def RppAllOKWCubeQ (Q ρmin n j s a M : ℕ) (W_lo W_hi : ℚ) : Prop :=
  0 < Q ∧ 0 < M ∧
  2 < Staged.denQ Q n j a ∧
  (∀ ρ : ℕ, ρmin ≤ ρ → ρ ≤ j - s + 1 →
    ∀ k : ℕ, 1 ≤ k → k + j + 2 ≤ n + ρ →
      withinRppWCubeQ Q n j k ρ a M W_lo W_hi) ∧
  withinRppWCubeQ Q n j (n - s) (j - s + 1) a M W_lo W_hi ∧
  (1 ≤ s → (5 / 3 : ℚ) * (Staged.RqQ Q n j a) ^ 2 ≤ (1 / 2 - 1 / ((n : ℚ) + 1)) ^ 2)

/-! ### Pure-`ℕ` Fast Checker for `RppAllOKWCubeQ` (`rppPassTableFastWCubeQ`) -/

/-- Exact pure-`ℕ` block checker on `t = u^{1/3}` grid block `[lo, hi)`
(where `w_T(lo/M) = 3 lo⁶ / (M⁵ (3M + 2 lo))`). -/
def checkCellBlockWCube (n k ρ j M wlNum wlDen whNum whDen rNum dNum : ℕ)
    (isCaseA : Bool) (lo hi : ℕ) : Bool :=
  let n1 := n + 1
  let rhs1 := ρ * n1 - 2 * k
  let rhsSq := rhs1 * rhs1 * dNum * dNum
  let lhs0 := 4 * rNum * rNum
  let qDen := 3 * M
  let m2 := M * M
  let m5 := m2 * m2 * M
  let qaDen := 3 * M + 2 * lo
  let qbNum := 3 * M + 2 * hi
  let lo3 := lo * lo * lo
  let hi3 := hi * hi * hi
  let waNum := 3 * lo3 * lo3
  let waDen := m5 * qaDen
  let wbNum := 3 * hi3 * hi3
  let wbDen := m5 * qbNum
  let (feas, wfaNum, wfaDen, qfbNum, qfbDen) :=
    if isCaseA then
      if k == 1 then
        (decide (3 * whDen ≤ 5 * whNum ∧ 5 * wlNum ≤ 3 * n * wlDen),
          3, 5, 5, 3)
      else
        let wfaN := 3 * waDen + 5 * (k - 1) * waNum
        let wfaD := 5 * waDen
        let wfbN := 3 * wbDen + 5 * (k - 1) * wbNum
        let wfbD := 5 * wbDen
        let tbN := wfbN + 3 * (n - k) * wbDen
        let qfbN := 5 * M + (k - 1) * qbNum
        (decide (wfaN * whDen ≤ whNum * wfaD ∧ wlNum * wfbD ≤ tbN * wlDen),
          wfaN, wfaD, qfbN, qDen)
    else
      let wfaN := k * waNum
      let wfaD := waDen
      let wfaP := 5 * wfaN + 3 * wfaD
      let wfaPD := 5 * wfaD
      let tbN := 5 * k * wbNum + 3 * (n - k) * wbDen
      let tbD := 5 * wbDen
      (decide (wfaP * whDen ≤ whNum * wfaPD ∧ wlNum * tbD ≤ tbN * wlDen),
        wfaN, wfaD, k * qbNum, qDen)
  if !feas then true
  else if ρ == j + 1 then
    decide (lhs0 * qfbNum * j ≤ rhsSq * qfbDen)
  else
    let tailN := 5 * wfaNum + 3 * (n - k) * wfaDen
    let tailD := 5 * wfaDen
    let (denN, denD) :=
      if whNum * tailD ≤ tailN * whDen then (whNum, whDen) else (tailN, tailD)
    let gNum := wfaNum * denD
    let gDen := wfaDen * denN
    if ρ * gDen ≤ gNum then true
    else
      let diffN := ρ * gDen - gNum
      decide (lhs0 * qfbNum * diffN ≤ rhsSq * qfbDen * gDen)

/-- Dyadic coarse-to-fine pure-`ℕ` block verifier covering all leaves `m ∈ [lo, hi)`. -/
def checkCellDyadicWCube (n k ρ j M wlNum wlDen whNum whDen rNum dNum : ℕ)
    (isCaseA : Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if hi ≤ lo then true
    else if checkCellBlockWCube n k ρ j M wlNum wlDen whNum whDen rNum dNum isCaseA lo hi then true
    else if hi ≤ lo + 1 then false
    else
      let mid := (lo + hi) / 2
      checkCellDyadicWCube n k ρ j M wlNum wlDen whNum whDen rNum dNum isCaseA fuel lo mid &&
        checkCellDyadicWCube n k ρ j M wlNum wlDen whNum whDen rNum dNum isCaseA fuel mid hi

/-- Check one `(k, ρ)` pair via fast-path cap OR dyadic coarse-to-fine subdivision over `[0, M)`. -/
def checkWithinNatWCube (Q n j k ρ a M wlNum wlDen whNum whDen : ℕ) : Bool :=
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
    if lhs0 * 5 * k * rmin ≤ 3 * rhsSq then true
    else if k == n then false
    else
      let okA :=
        if k == 1 then
          checkCellBlockWCube n 1 ρ j M wlNum wlDen whNum whDen rNum dNum true 0 1
        else
          checkCellDyadicWCube n k ρ j M wlNum wlDen whNum whDen rNum dNum true 12 0 M
      if !okA then false
      else
        checkCellDyadicWCube n k ρ j M wlNum wlDen whNum whDen rNum dNum false 12 0 M

/-- Pure-`ℕ` checker for a single row `(n, j, s, a)` of `RppAllOKWCubeQ`. -/
def rppAllOKWCubeNat (Q ρmin n j s a M wlNum wlDen whNum whDen : ℕ) : Bool :=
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
          checkWithinNatWCube Q n j k ρ a M wlNum wlDen whNum whDen
        else true
    let okEdge := checkWithinNatWCube Q n j (n - s) (j - s + 1) a M wlNum wlDen whNum whDen
    let okS :=
      if 1 ≤ s then
        decide (20 * rNum * rNum ≤ 3 * (n - 1) * (n - 1) * dNum * dNum)
      else true
    okRho && okEdge && okS

/-- `(s, a)`-compressed pure-`ℕ` auxiliary table checker for `RppAllOKWCubeQ`. -/
def rppPassTableFastWCubeQAux (Q ρmin M wlNum wlDen whNum whDen : ℕ) :
    Option (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | none, (n, j, s, a) :: rest =>
    rppAllOKWCubeNat Q ρmin n j s a M wlNum wlDen whNum whDen &&
      rppPassTableFastWCubeQAux Q ρmin M wlNum wlDen whNum whDen (some (n, j, s, a)) rest
  | some (pn, pj, ps, pa), (n, j, s, a) :: rest =>
    if n == pn && j == pj && ps ≤ s && a ≤ pa then
      let rNum := Q * j + a
      let n1 := n + 1
      if rNum + 2 * Q ≥ Q * n1 then false
      else
        let dNum := Q * n1 - rNum
        let okEdge := checkWithinNatWCube Q n j (n - s) (j - s + 1) a M wlNum wlDen whNum whDen
        let okS :=
          if 1 ≤ s then
            decide (20 * rNum * rNum ≤ 3 * (n - 1) * (n - 1) * dNum * dNum)
          else true
        okEdge && okS &&
          rppPassTableFastWCubeQAux Q ρmin M wlNum wlDen whNum whDen (some (pn, pj, ps, pa)) rest
    else
      rppAllOKWCubeNat Q ρmin n j s a M wlNum wlDen whNum whDen &&
        rppPassTableFastWCubeQAux Q ρmin M wlNum wlDen whNum whDen (some (n, j, s, a)) rest

/-- Pure-`ℕ` dyadic + `(s, a)`-compressed table checker for `StagedCellsWCube19..21`. -/
def rppPassTableFastWCubeQ (Q ρmin M wlNum wlDen whNum whDen : ℕ)
    (rows : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  rppPassTableFastWCubeQAux Q ρmin M wlNum wlDen whNum whDen none rows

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

private theorem rppWCubeTQ_grid_eq (M m : ℕ) (hM : 0 < M) :
    rppWCubeTQ ((m : ℚ) / (M : ℚ)) =
      ((3 * (m * m * m) * (m * m * m) : ℕ) : ℚ) /
        ((((M * M) * (M * M) * M) * (3 * M + 2 * m) : ℕ) : ℚ) := by
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hden0 : (3 * (M : ℚ) + 2 * (m : ℚ)) ≠ 0 := by positivity
  unfold rppWCubeTQ speedWeightCubeTQ
  push_cast
  field_simp [hM0, hden0]

private theorem speedWeightCubeTQ_grid_eq (M m : ℕ) (hM : 0 < M) :
    speedWeightCubeTQ ((m : ℚ) / (M : ℚ)) =
      ((3 * M + 2 * m : ℕ) : ℚ) / ((3 * M : ℕ) : ℚ) := by
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  unfold speedWeightCubeTQ
  push_cast
  field_simp [hM0]

private def phiBlockWCubeQ (n k ρ j M : ℕ) (W_lo W_hi : ℚ) (isCaseA : Bool) (lo hi : ℕ) : ℚ :=
  let aQ : ℚ := (lo : ℚ) / (M : ℚ)
  let bQ : ℚ := (hi : ℚ) / (M : ℚ)
  let wa : ℚ := rppWCubeTQ aQ
  let wb : ℚ := rppWCubeTQ bQ
  let qb : ℚ := speedWeightCubeTQ bQ
  if isCaseA then
    if k = 1 then
      if (3 / 5 : ℚ) ≤ W_hi ∧ W_lo ≤ (n : ℚ) * (3 / 5 : ℚ) then
        if ρ = j + 1 then (5 / 3 : ℚ) * (j : ℚ)
        else (5 / 3 : ℚ) * ((ρ : ℚ) - rppGWCubeQ n 1 W_hi (3 / 5 : ℚ))
      else 0
    else
      let wfa : ℚ := 3 / 5 + ((k - 1 : ℕ) : ℚ) * wa
      let wfb : ℚ := 3 / 5 + ((k - 1 : ℕ) : ℚ) * wb
      let qfb : ℚ := 5 / 3 + ((k - 1 : ℕ) : ℚ) * qb
      if wfa ≤ W_hi ∧ W_lo ≤ wfb + ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ) then
        if ρ = j + 1 then qfb * (j : ℚ)
        else qfb * ((ρ : ℚ) - rppGWCubeQ n k W_hi wfa)
      else 0
  else
    let wfa : ℚ := (k : ℚ) * wa
    let wfb : ℚ := (k : ℚ) * wb
    let qfb : ℚ := (k : ℚ) * qb
    if wfa + 3 / 5 ≤ W_hi ∧ W_lo ≤ wfb + ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ) then
      if ρ = j + 1 then qfb * (j : ℚ)
      else qfb * ((ρ : ℚ) - rppGWCubeQ n k W_hi wfa)
    else 0

private theorem rppWCubeTQ_mono_rat {a b : ℚ} (ha0 : 0 ≤ a) (hab : a ≤ b) :
    rppWCubeTQ a ≤ rppWCubeTQ b := by
  have hR := rppWCubeT_mono (a := (a : ℝ)) (b := (b : ℝ)) (by exact_mod_cast ha0) (by exact_mod_cast hab)
  rw [← rppWCubeTQ_cast, ← rppWCubeTQ_cast] at hR
  exact_mod_cast hR

private theorem speedWeightCubeTQ_mono_rat {a b : ℚ} (hab : a ≤ b) :
    speedWeightCubeTQ a ≤ speedWeightCubeTQ b := by
  unfold speedWeightCubeTQ; linarith

private theorem rppGWCubeQ_mono_wF {n k : ℕ} (hkn : k < n) {W_hi a b : ℚ}
    (hW : 0 < W_hi) (ha0 : 0 ≤ a) (hab : a ≤ b) :
    rppGWCubeQ n k W_hi a ≤ rppGWCubeQ n k W_hi b := by
  have hR := rppGWCube_mono_wF hkn (W_hi := (W_hi : ℝ)) (a := (a : ℝ)) (b := (b : ℝ))
    (by exact_mod_cast hW) (by exact_mod_cast ha0) (by exact_mod_cast hab)
  rw [← rppGWCubeQ_cast hkn.le, ← rppGWCubeQ_cast hkn.le] at hR
  exact_mod_cast hR

private theorem phiCellWCubeQ_le_phiBlockWCubeQ {n k ρ j M lo hi m : ℕ}
    (hM : 0 < M) (hkn : k < n) {W_lo W_hi : ℚ} (hW : 0 < W_hi)
    (hlo : lo ≤ m) (hhi : m + 1 ≤ hi) (isCaseA : Bool) :
    phiCellWCubeQ n k ρ j M W_lo W_hi isCaseA m ≤
      max 0 (phiBlockWCubeQ n k ρ j M W_lo W_hi isCaseA lo hi) := by
  have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have hloQ : (lo : ℚ) / (M : ℚ) ≤ (m : ℚ) / (M : ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlo) hM_pos.le
  have hhiQ : ((m + 1 : ℕ) : ℚ) / (M : ℚ) ≤ (hi : ℚ) / (M : ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hhi) hM_pos.le
  have hwa_le : rppWCubeTQ ((lo : ℚ) / (M : ℚ)) ≤ rppWCubeTQ ((m : ℚ) / (M : ℚ)) :=
    rppWCubeTQ_mono_rat (by positivity) hloQ
  have hwb_le : rppWCubeTQ (((m + 1 : ℕ) : ℚ) / (M : ℚ)) ≤ rppWCubeTQ ((hi : ℚ) / (M : ℚ)) :=
    rppWCubeTQ_mono_rat (by positivity) hhiQ
  have hqb_le : speedWeightCubeTQ (((m + 1 : ℕ) : ℚ) / (M : ℚ)) ≤ speedWeightCubeTQ ((hi : ℚ) / (M : ℚ)) :=
    speedWeightCubeTQ_mono_rat hhiQ
  have hval_le : ∀ (q1 q2 w1 w2 : ℚ), 0 ≤ q1 → q1 ≤ q2 → 0 ≤ w1 → w1 ≤ w2 →
      (if ρ = j + 1 then q1 * (j : ℚ) else q1 * ((ρ : ℚ) - rppGWCubeQ n k W_hi w2)) ≤
        max 0 (if ρ = j + 1 then q2 * (j : ℚ) else q2 * ((ρ : ℚ) - rppGWCubeQ n k W_hi w1)) := by
    intro q1 q2 w1 w2 hq1 hq12 hw1 hw12
    by_cases hρj : ρ = j + 1
    · simp only [hρj, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_right hq12 (Nat.cast_nonneg j)).trans (le_max_right _ _)
    · simp only [hρj, ↓reduceIte]
      have hg := rppGWCubeQ_mono_wF hkn hW hw1 hw12
      by_cases hd : (ρ : ℚ) - rppGWCubeQ n k W_hi w2 ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos hq1 hd).trans (le_max_left _ _)
      · push Not at hd
        have hd1 : (ρ : ℚ) - rppGWCubeQ n k W_hi w2 ≤ (ρ : ℚ) - rppGWCubeQ n k W_hi w1 := by linarith
        exact (mul_le_mul hq12 hd1 hd.le (le_trans hq1 hq12)).trans (le_max_right _ _)
  have hwa_nn : (0 : ℚ) ≤ rppWCubeTQ ((lo : ℚ) / (M : ℚ)) := by
    unfold rppWCubeTQ speedWeightCubeTQ; positivity
  have hqb_nn : (0 : ℚ) ≤ speedWeightCubeTQ (((m + 1 : ℕ) : ℚ) / (M : ℚ)) := by
    unfold speedWeightCubeTQ; positivity
  unfold phiCellWCubeQ phiBlockWCubeQ
  cases isCaseA
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (k : ℚ) * rppWCubeTQ ((m : ℚ) / (M : ℚ)) + 3 / 5 ≤ W_hi ∧
        W_lo ≤ (k : ℚ) * rppWCubeTQ (((m + 1 : ℕ) : ℚ) / (M : ℚ)) + ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ)
    · have h2 : (k : ℚ) * rppWCubeTQ ((lo : ℚ) / (M : ℚ)) + 3 / 5 ≤ W_hi ∧
          W_lo ≤ (k : ℚ) * rppWCubeTQ ((hi : ℚ) / (M : ℚ)) + ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ) :=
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
      by_cases h1 : (3 / 5 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWCubeTQ ((m : ℚ) / (M : ℚ)) ≤ W_hi ∧
          W_lo ≤ (3 / 5 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWCubeTQ (((m + 1 : ℕ) : ℚ) / (M : ℚ)) +
            ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ)
      · have h2 : (3 / 5 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWCubeTQ ((lo : ℚ) / (M : ℚ)) ≤ W_hi ∧
            W_lo ≤ (3 / 5 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWCubeTQ ((hi : ℚ) / (M : ℚ)) +
              ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ) :=
          ⟨by nlinarith [Nat.cast_nonneg (α := ℚ) (k - 1)],
            by nlinarith [Nat.cast_nonneg (α := ℚ) (k - 1)]⟩
        simp only [h1, h2, and_self, ↓reduceIte]
        exact hval_le _ _ _ _ (by positivity)
          (by nlinarith [Nat.cast_nonneg (α := ℚ) (k - 1)])
          (by positivity)
          (by nlinarith [Nat.cast_nonneg (α := ℚ) (k - 1)])
      · simp only [h1, ↓reduceIte]
        exact le_max_left _ _

private theorem checkCellBlockWCube_sound {Q n j k ρ a M wlNum wlDen whNum whDen lo hi : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hwlDen : 0 < wlDen) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum)
    (hkn : k < n) (hden : Q * j + a + 2 * Q < Q * (n + 1)) (h2k : 2 * k ≤ ρ * (n + 1))
    (isCaseA : Bool)
    (hchk : checkCellBlockWCube n k ρ j M wlNum wlDen whNum whDen
      (Q * j + a) (Q * (n + 1) - (Q * j + a)) isCaseA lo hi = true) :
    4 * (Staged.RqQ Q n j a) ^ 2 *
      max 0 (phiBlockWCubeQ n k ρ j M ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) isCaseA lo hi) ≤
      ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := by
  suffices hraw : 4 * (Staged.RqQ Q n j a) ^ 2 *
      phiBlockWCubeQ n k ρ j M ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) isCaseA lo hi ≤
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
    rw [Nat.cast_sub h2k]; push_cast; field_simp [hn1_ne]
  have hrhs_nn : (0 : ℚ) ≤ ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := sq_nonneg _
  have hwa : rppWCubeTQ ((lo : ℚ) / (M : ℚ)) =
      ((3 * (lo * lo * lo) * (lo * lo * lo) : ℕ) : ℚ) /
        ((((M * M) * (M * M) * M) * (3 * M + 2 * lo) : ℕ) : ℚ) :=
    rppWCubeTQ_grid_eq M lo hM
  have hwb : rppWCubeTQ ((hi : ℚ) / (M : ℚ)) =
      ((3 * (hi * hi * hi) * (hi * hi * hi) : ℕ) : ℚ) /
        ((((M * M) * (M * M) * M) * (3 * M + 2 * hi) : ℕ) : ℚ) :=
    rppWCubeTQ_grid_eq M hi hM
  have hqb : speedWeightCubeTQ ((hi : ℚ) / (M : ℚ)) =
      ((3 * M + 2 * hi : ℕ) : ℚ) / ((3 * M : ℕ) : ℚ) :=
    speedWeightCubeTQ_grid_eq M hi hM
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
        ((4 * rNum * rNum * qN * mN : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) ^ 2 := by push_cast; ring
    have hR : ((ρ * (n + 1) - 2 * k : ℕ) : ℚ) ^ 2 *
          ((((n + 1 : ℕ) : ℚ) * (dNum : ℚ)) ^ 2 * (qD : ℚ) * (mD : ℚ)) =
        (((ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) * dNum * dNum * qD * mD : ℕ) : ℚ) *
          ((n + 1 : ℕ) : ℚ) ^ 2 := by push_cast; ring
    rw [hL, hR]
    exact hmul
  have finish_branch : ∀ (wfaN wfaD qfbN qfbD : ℕ), 0 < wfaD → 0 < qfbD →
      (if (ρ == j + 1) = true then
        decide ((4 * rNum * rNum) * qfbN * j ≤
          ((ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) * dNum * dNum) * qfbD)
      else
        let tailN := 5 * wfaN + 3 * (n - k) * wfaD
        let tailD := 5 * wfaD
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
           ((ρ : ℚ) - rppGWCubeQ n k W_hi ((wfaN : ℚ) / (wfaD : ℚ)))) ≤
        ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := by
    intro wfaN wfaD qfbN qfbD hwfaD hqfbD hb
    by_cases hρj : ρ = j + 1
    · simp only [hρj, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hb ⊢
      have h1 := finish_rat qfbN qfbD j 1 hqfbD one_pos (by simpa [hρj, mul_one] using hb)
      simpa [hρj] using h1
    · have hbeq : (ρ == j + 1) = false := beq_false_of_ne hρj
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hρj] at hb ⊢
      set tailN := 5 * wfaN + 3 * (n - k) * wfaD
      set tailD := 5 * wfaD
      have htailD_pos : 0 < tailD := by positivity
      have htailQ : ((wfaN : ℚ) / (wfaD : ℚ)) + ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ) =
          (tailN : ℚ) / (tailD : ℚ) := by
        dsimp [tailN, tailD]
        have hw0 : (wfaD : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hwfaD.ne'
        push_cast; field_simp [hw0]
      have hmin_eq : min W_hi (((wfaN : ℚ) / (wfaD : ℚ)) + ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ)) =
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
          exact_mod_cast (Nat.lt_of_not_ge hcmp).le
      set denN := if whNum * tailD ≤ tailN * whDen then whNum else tailN
      set denD := if whNum * tailD ≤ tailN * whDen then whDen else tailD
      have hdenN_pos : 0 < denN := by
        dsimp [denN]
        split_ifs with hcmp
        · exact hwhPos
        · have hnk_pos : 0 < n - k := Nat.sub_pos_of_lt hkn
          have h3_pos : 0 < 3 * (n - k) * wfaD := by positivity
          dsimp [tailN]; omega
      have hdenD_pos : 0 < denD := by dsimp [denD]; split_ifs <;> assumption
      have hgW_eq : rppGWCubeQ n k W_hi ((wfaN : ℚ) / (wfaD : ℚ)) =
          ((wfaN * denD : ℕ) : ℚ) / ((wfaD * denN : ℕ) : ℚ) := by
        unfold rppGWCubeQ
        simp only [not_le.mpr hW_hi_pos, ↓reduceIte]
        rw [hmin_eq]
        have h1 : (wfaD : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hwfaD.ne'
        have h2 : (denN : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdenN_pos.ne'
        have h3 : (denD : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdenD_pos.ne'
        push_cast; field_simp [h1, h2, h3]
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
          rw [Nat.cast_sub hle]; push_cast; field_simp [(Nat.cast_pos.mpr hgDen_pos).ne']
        rw [hdiff_eq]
        exact finish_rat qfbN qfbD (ρ * gDen - gNum) gDen hqfbD hgDen_pos hb'
  unfold checkCellBlockWCube at hchk
  unfold phiBlockWCubeQ
  dsimp only [rNum, dNum] at hchk ⊢
  cases isCaseA
  · simp only [Bool.false_eq_true, ↓reduceIte] at hchk ⊢
    set waN := 3 * (lo * lo * lo) * (lo * lo * lo)
    set waD := ((M * M) * (M * M) * M) * (3 * M + 2 * lo)
    set wbN := 3 * (hi * hi * hi) * (hi * hi * hi)
    set wbD := ((M * M) * (M * M) * M) * (3 * M + 2 * hi)
    set qbN := 3 * M + 2 * hi
    have hwaD_pos : 0 < waD := by positivity
    have hwbD_pos : 0 < wbD := by positivity
    have hqD_pos : 0 < 3 * M := by positivity
    have hwfa_eq : (k : ℚ) * rppWCubeTQ ((lo : ℚ) / (M : ℚ)) = ((k * waN : ℕ) : ℚ) / (waD : ℚ) := by
      rw [hwa]; push_cast; ring
    have hwfb_eq : (k : ℚ) * rppWCubeTQ ((hi : ℚ) / (M : ℚ)) = ((k * wbN : ℕ) : ℚ) / (wbD : ℚ) := by
      rw [hwb]; push_cast; ring
    have hqfb_eq : (k : ℚ) * speedWeightCubeTQ ((hi : ℚ) / (M : ℚ)) =
        ((k * qbN : ℕ) : ℚ) / ((3 * M : ℕ) : ℚ) := by
      rw [hqb]; push_cast; ring
    have hfeas_iff :
        ((5 * (k * waN) + 3 * waD) * whDen ≤ whNum * (5 * waD) ∧
          wlNum * (5 * wbD) ≤ (5 * k * wbN + 3 * (n - k) * wbD) * wlDen) ↔
        ((k : ℚ) * rppWCubeTQ ((lo : ℚ) / (M : ℚ)) + 3 / 5 ≤ W_hi ∧
          W_lo ≤ (k : ℚ) * rppWCubeTQ ((hi : ℚ) / (M : ℚ)) + ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ)) := by
      rw [hwfa_eq, hwfb_eq]; dsimp [W_lo, W_hi]
      have hL1 : ((k * waN : ℕ) : ℚ) / (waD : ℚ) + 3 / 5 =
          ((5 * (k * waN) + 3 * waD : ℕ) : ℚ) / ((5 * waD : ℕ) : ℚ) := by
        push_cast; field_simp [(Nat.cast_pos.mpr hwaD_pos).ne']
      have hL2 : ((k * wbN : ℕ) : ℚ) / (wbD : ℚ) + ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ) =
          ((5 * k * wbN + 3 * (n - k) * wbD : ℕ) : ℚ) / ((5 * wbD : ℕ) : ℚ) := by
        push_cast; field_simp [(Nat.cast_pos.mpr hwbD_pos).ne']
      rw [hL1, hL2, div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hwhDen),
          div_le_div_iff₀ (Nat.cast_pos.mpr hwlDen) (by positivity)]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
             fun ⟨h1, h2⟩ => ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩
    by_cases hfeas :
        (k : ℚ) * rppWCubeTQ ((lo : ℚ) / (M : ℚ)) + 3 / 5 ≤ W_hi ∧
        W_lo ≤ (k : ℚ) * rppWCubeTQ ((hi : ℚ) / (M : ℚ)) + ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ)
    · have hfnat := hfeas_iff.mpr hfeas
      simp only [hfeas]
      rw [hwfa_eq, hqfb_eq]
      have hchk' : (if (ρ == j + 1) = true then
          decide (4 * rNum * rNum * (k * qbN) * j ≤
            (ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) * dNum * dNum * (3 * M))
        else
          let tailN := 5 * (k * waN) + 3 * (n - k) * waD
          let tailD := 5 * waD
          let (denN, denD) :=
            if whNum * tailD ≤ tailN * whDen then (whNum, whDen) else (tailN, tailD)
          let gNum := (k * waN) * denD
          let gDen := waD * denN
          if ρ * gDen ≤ gNum then true
          else
            decide (4 * rNum * rNum * (k * qbN) * (ρ * gDen - gNum) ≤
              (ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) * dNum * dNum * (3 * M) * gDen)) = true := by
        simpa [waN, waD, wbN, wbD, qbN, hfnat.1, hfnat.2] using hchk
      exact finish_branch (k * waN) waD (k * qbN) (3 * M) hwaD_pos hqD_pos hchk'
    · simp only [hfeas, ↓reduceIte, mul_zero]; exact hrhs_nn
  · simp only [↓reduceIte] at hchk ⊢
    by_cases hk1 : k = 1
    · subst hk1
      simp only [beq_self_eq_true, ↓reduceIte] at hchk ⊢
      have hfeas_iff :
          (3 * whDen ≤ 5 * whNum ∧ 5 * wlNum ≤ 3 * n * wlDen) ↔
          ((3 / 5 : ℚ) ≤ W_hi ∧ W_lo ≤ (n : ℚ) * (3 / 5 : ℚ)) := by
        dsimp [W_lo, W_hi]
        have h1 : (3 / 5 : ℚ) ≤ (whNum : ℚ) / (whDen : ℚ) ↔ 3 * whDen ≤ 5 * whNum := by
          rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hwhDen)]
          constructor
          · intro h
            have h' : ((3 * whDen : ℕ) : ℚ) ≤ ((5 * whNum : ℕ) : ℚ) := by push_cast; linarith
            exact_mod_cast h'
          · intro h
            have h' : ((3 * whDen : ℕ) : ℚ) ≤ ((5 * whNum : ℕ) : ℚ) := by exact_mod_cast h
            push_cast at h'; linarith
        have h2 : (wlNum : ℚ) / (wlDen : ℚ) ≤ (n : ℚ) * (3 / 5 : ℚ) ↔ 5 * wlNum ≤ 3 * n * wlDen := by
          rw [show (n : ℚ) * (3 / 5 : ℚ) = ((3 * n : ℕ) : ℚ) / (5 : ℚ) by push_cast; ring,
              div_le_div_iff₀ (Nat.cast_pos.mpr hwlDen) (by norm_num)]
          constructor
          · intro h
            have h' : ((5 * wlNum : ℕ) : ℚ) ≤ ((3 * n * wlDen : ℕ) : ℚ) := by push_cast at h ⊢; linarith
            exact_mod_cast h'
          · intro h
            have h' : ((5 * wlNum : ℕ) : ℚ) ≤ ((3 * n * wlDen : ℕ) : ℚ) := by exact_mod_cast h
            push_cast at h' ⊢; linarith
        exact ⟨fun ⟨a, b⟩ => ⟨h1.mpr a, h2.mpr b⟩, fun ⟨a, b⟩ => ⟨h1.mp a, h2.mp b⟩⟩
      by_cases hfeas : (3 / 5 : ℚ) ≤ W_hi ∧ W_lo ≤ (n : ℚ) * (3 / 5 : ℚ)
      · have hfnat := hfeas_iff.mpr hfeas
        simp only [hfeas]
        have hchk' : (if (ρ == j + 1) = true then
            decide (4 * rNum * rNum * 5 * j ≤
              (ρ * (n + 1) - 2 * 1) * (ρ * (n + 1) - 2 * 1) * dNum * dNum * 3)
          else
            let tailN := 5 * 3 + 3 * (n - 1) * 5
            let tailD := 5 * 5
            let (denN, denD) :=
              if whNum * tailD ≤ tailN * whDen then (whNum, whDen) else (tailN, tailD)
            let gNum := 3 * denD
            let gDen := 5 * denN
            if ρ * gDen ≤ gNum then true
            else
              decide (4 * rNum * rNum * 5 * (ρ * gDen - gNum) ≤
                (ρ * (n + 1) - 2 * 1) * (ρ * (n + 1) - 2 * 1) * dNum * dNum * 3 * gDen)) = true := by
          simpa [hfnat.1, hfnat.2] using hchk
        have hfb := finish_branch 3 5 5 3 (by norm_num) (by norm_num) hchk'
        simpa using hfb
      · simp only [hfeas, ↓reduceIte, mul_zero]; exact hrhs_nn
    · have hk1b : (k == 1) = false := beq_false_of_ne hk1
      simp only [hk1, hk1b, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
      set waN := 3 * (lo * lo * lo) * (lo * lo * lo)
      set waD := ((M * M) * (M * M) * M) * (3 * M + 2 * lo)
      set wbN := 3 * (hi * hi * hi) * (hi * hi * hi)
      set wbD := ((M * M) * (M * M) * M) * (3 * M + 2 * hi)
      set qbN := 3 * M + 2 * hi
      set wfaN := 3 * waD + 5 * (k - 1) * waN
      set wfaD := 5 * waD
      set wfbN := 3 * wbD + 5 * (k - 1) * wbN
      set wfbD := 5 * wbD
      set tbN := wfbN + 3 * (n - k) * wbD
      set qfbN := 5 * M + (k - 1) * qbN
      have hwaD_pos : 0 < waD := by positivity
      have hwbD_pos : 0 < wbD := by positivity
      have hwfaD_pos : 0 < wfaD := by positivity
      have hwfbD_pos : 0 < wfbD := by positivity
      have hqD_pos : 0 < 3 * M := by positivity
      have hwfa_eq : (3 / 5 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWCubeTQ ((lo : ℚ) / (M : ℚ)) =
          (wfaN : ℚ) / (wfaD : ℚ) := by
        rw [hwa]; dsimp [wfaN, wfaD]; push_cast
        field_simp [(Nat.cast_pos.mpr hwaD_pos).ne']
      have htb_eq : (3 / 5 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWCubeTQ ((hi : ℚ) / (M : ℚ)) +
          ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ) = (tbN : ℚ) / (wfbD : ℚ) := by
        rw [hwb]; dsimp [tbN, wfbN, wfbD]; push_cast
        field_simp [(Nat.cast_pos.mpr hwbD_pos).ne']
      have hqfb_eq : (5 / 3 : ℚ) + ((k - 1 : ℕ) : ℚ) * speedWeightCubeTQ ((hi : ℚ) / (M : ℚ)) =
          (qfbN : ℚ) / ((3 * M : ℕ) : ℚ) := by
        rw [hqb]; dsimp [qfbN]; push_cast
        field_simp [(Nat.cast_pos.mpr hM).ne']
      have hfeas_iff :
          (wfaN * whDen ≤ whNum * wfaD ∧ wlNum * wfbD ≤ tbN * wlDen) ↔
          ((3 / 5 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWCubeTQ ((lo : ℚ) / (M : ℚ)) ≤ W_hi ∧
            W_lo ≤ (3 / 5 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWCubeTQ ((hi : ℚ) / (M : ℚ)) +
              ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ)) := by
        rw [hwfa_eq, htb_eq]; dsimp [W_lo, W_hi]
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hwfaD_pos) (Nat.cast_pos.mpr hwhDen),
            div_le_div_iff₀ (Nat.cast_pos.mpr hwlDen) (Nat.cast_pos.mpr hwfbD_pos)]
        exact ⟨fun ⟨h1, h2⟩ => ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
               fun ⟨h1, h2⟩ => ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩
      by_cases hfeas :
          (3 / 5 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWCubeTQ ((lo : ℚ) / (M : ℚ)) ≤ W_hi ∧
          W_lo ≤ (3 / 5 : ℚ) + ((k - 1 : ℕ) : ℚ) * rppWCubeTQ ((hi : ℚ) / (M : ℚ)) +
            ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ)
      · have hfnat := hfeas_iff.mpr hfeas
        simp only [hfeas]
        rw [hwfa_eq, hqfb_eq]
        have hchk' : (if (ρ == j + 1) = true then
            decide (4 * rNum * rNum * qfbN * j ≤
              (ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) * dNum * dNum * (3 * M))
          else
            let tailN := 5 * wfaN + 3 * (n - k) * wfaD
            let tailD := 5 * wfaD
            let (denN, denD) :=
              if whNum * tailD ≤ tailN * whDen then (whNum, whDen) else (tailN, tailD)
            let gNum := wfaN * denD
            let gDen := wfaD * denN
            if ρ * gDen ≤ gNum then true
            else
              decide (4 * rNum * rNum * qfbN * (ρ * gDen - gNum) ≤
                (ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) * dNum * dNum * (3 * M) * gDen)) = true := by
          simpa [waN, waD, wbN, wbD, qbN, wfaN, wfaD, wfbN, wfbD, tbN, qfbN, hfnat.1, hfnat.2] using hchk
        exact finish_branch wfaN wfaD qfbN (3 * M) hwfaD_pos hqD_pos hchk'
      · simp only [hfeas, ↓reduceIte, mul_zero]; exact hrhs_nn

private theorem checkCellDyadicWCube_sound {Q n j k ρ a M wlNum wlDen whNum whDen : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hwlDen : 0 < wlDen) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum)
    (hkn : k < n) (hden : Q * j + a + 2 * Q < Q * (n + 1)) (h2k : 2 * k ≤ ρ * (n + 1))
    (isCaseA : Bool) (fuel lo hi : ℕ)
    (hchk : checkCellDyadicWCube n k ρ j M wlNum wlDen whNum whDen
      (Q * j + a) (Q * (n + 1) - (Q * j + a)) isCaseA fuel lo hi = true) :
    ∀ m, lo ≤ m → m < hi →
      4 * (Staged.RqQ Q n j a) ^ 2 *
        phiCellWCubeQ n k ρ j M ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) isCaseA m ≤
        ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := by
  have hWhi_pos : (0 : ℚ) < (whNum : ℚ) / (whDen : ℚ) :=
    div_pos (Nat.cast_pos.mpr hwhPos) (Nat.cast_pos.mpr hwhDen)
  revert hchk
  induction fuel generalizing lo hi with
  | zero => intro hchk; simp [checkCellDyadicWCube] at hchk
  | succ fuel ih =>
    intro hchk m hlo hm_hi
    unfold checkCellDyadicWCube at hchk
    have hnot : ¬ hi ≤ lo := by omega
    simp only [hnot, ↓reduceIte] at hchk
    by_cases hblk : checkCellBlockWCube n k ρ j M wlNum wlDen whNum whDen
        (Q * j + a) (Q * (n + 1) - (Q * j + a)) isCaseA lo hi = true
    · have hb := checkCellBlockWCube_sound hQ hM hwlDen hwhDen hwhPos hkn hden h2k isCaseA hblk
      have hcell := phiCellWCubeQ_le_phiBlockWCubeQ (ρ := ρ) (j := j) (hi := hi)
        (W_lo := (wlNum : ℚ) / (wlDen : ℚ)) hM hkn hWhi_pos hlo (by omega) isCaseA
      exact (mul_le_mul_of_nonneg_left hcell (by positivity)).trans hb
    · have hblk_f : checkCellBlockWCube n k ρ j M wlNum wlDen whNum whDen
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

private theorem checkWithinNatWCube_sound {Q n j k ρ a M wlNum wlDen whNum whDen : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hwlDen : 0 < wlDen) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum)
    (hkn_le : k ≤ n)
    (hchk : checkWithinNatWCube Q n j k ρ a M wlNum wlDen whNum whDen = true) :
    withinRppWCubeQ Q n j k ρ a M ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) := by
  unfold checkWithinNatWCube at hchk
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
      have hcap_le : lhs0 * 5 * k * rmin ≤ 3 * rhsSq →
          4 * (Staged.RqQ Q n j a) ^ 2 * ((5 / 3 : ℚ) * (k : ℚ) * (min ρ j : ℚ)) ≤
            ((ρ : ℚ) - 2 * (k : ℚ) / ((n : ℚ) + 1)) ^ 2 := by
        intro h
        rw [hrQ_eq, hrhs_eq]
        dsimp [lhs0, rhsSq, rhs1, dNum, n1, rNum, rmin] at h
        have h1 : 4 * ((Q * j + a : ℕ) / (((n + 1 : ℕ) : ℚ) * ((Q * (n + 1) - (Q * j + a) : ℕ) : ℚ))) ^ 2 *
            ((5 / 3 : ℚ) * (k : ℚ) * ((min ρ j : ℕ) : ℚ)) =
            ((4 * (Q * j + a) * (Q * j + a) * 5 * k * min ρ j : ℕ) : ℚ) /
              (3 * (((n + 1 : ℕ) : ℚ) ^ 2 *
                ((Q * (n + 1) - (Q * j + a) : ℕ) : ℚ) ^ 2)) := by
          push_cast; field_simp
        rw [show (min ρ j : ℚ) = ((min ρ j : ℕ) : ℚ) by exact (Nat.cast_min ρ j).symm,
            h1, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hq : ((4 * (Q * j + a) * (Q * j + a) * 5 * k * min ρ j : ℕ) : ℚ) ≤
            ((3 * ((ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) *
              (Q * (n + 1) - (Q * j + a)) * (Q * (n + 1) - (Q * j + a))) : ℕ) : ℚ) := by
          exact_mod_cast h
        have hmul := mul_le_mul_of_nonneg_right hq (sq_nonneg ((n + 1 : ℕ) : ℚ))
        have hR_eq : ((ρ * (n + 1) - 2 * k : ℕ) : ℚ) ^ 2 *
              (3 * (((n + 1 : ℕ) : ℚ) ^ 2 * ((Q * (n + 1) - (Q * j + a) : ℕ) : ℚ) ^ 2)) =
            ((3 * ((ρ * (n + 1) - 2 * k) * (ρ * (n + 1) - 2 * k) *
              (Q * (n + 1) - (Q * j + a)) * (Q * (n + 1) - (Q * j + a))) : ℕ) : ℚ) *
              ((n + 1 : ℕ) : ℚ) ^ 2 := by push_cast; ring
        rw [hR_eq]
        exact hmul
      by_cases hfast : lhs0 * 5 * k * rmin ≤ 3 * rhsSq
      · have hc := hcap_le hfast
        unfold rppRadWCubeQ
        split_ifs
        · exact hc
        · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans hc
      · simp only [hfast, ↓reduceIte] at hchk
        by_cases hkn : k = n
        · simp [hkn] at hchk
        · have hknb : (k == n) = false := beq_false_of_ne hkn
          simp only [hknb, Bool.false_eq_true, ↓reduceIte] at hchk
          set okA := if (k == 1) = true then
            checkCellBlockWCube n 1 ρ j M wlNum wlDen whNum whDen rNum dNum true 0 1
          else checkCellDyadicWCube n k ρ j M wlNum wlDen whNum whDen rNum dNum true 12 0 M
          have hokA : okA = true := by
            by_contra h0
            have h0' : okA = false := Bool.eq_false_iff.mpr h0
            simp [okA, h0'] at hchk
          have hokB : checkCellDyadicWCube n k ρ j M wlNum wlDen whNum whDen rNum dNum false 12 0 M = true := by
            simpa [okA, hokA] using hchk
          unfold rppRadWCubeQ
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
            unfold phiUpWCubeQ
            apply max_le
            · by_cases hk1 : k = 1
              · subst hk1
                simp only [↓reduceIte]
                simp only [okA, beq_self_eq_true, ↓reduceIte] at hokA
                have hWhi_pos : (0 : ℚ) < W_hi := div_pos (Nat.cast_pos.mpr hwhPos) (Nat.cast_pos.mpr hwhDen)
                have hb := checkCellBlockWCube_sound hQ hM hwlDen hwhDen hwhPos (by omega) hden_lt h2k_le true hokA
                have hcell := phiCellWCubeQ_le_phiBlockWCubeQ (ρ := ρ) (j := j) (W_lo := W_lo)
                  hM (by omega : 1 < n) hWhi_pos (le_refl 0) (le_refl 1) true
                have hc := (mul_le_mul_of_nonneg_left hcell (by positivity)).trans hb
                exact (le_div_iff₀ hR_pos).mpr (by simpa [R_sq, RHS, mul_comm] using hc)
              · simp only [hk1, ↓reduceIte]
                have hk1b : (k == 1) = false := beq_false_of_ne hk1
                simp only [okA, hk1b, Bool.false_eq_true, ↓reduceIte] at hokA
                refine foldl_max_le (List.range M) _ 0 (RHS / R_sq) (by positivity) fun m hm => ?_
                have hc := checkCellDyadicWCube_sound hQ hM hwlDen hwhDen hwhPos (by omega) hden_lt h2k_le true 12 0 M hokA m (Nat.zero_le m) (List.mem_range.mp hm)
                exact (le_div_iff₀ hR_pos).mpr (by simpa [R_sq, RHS, mul_comm] using hc)
            · refine foldl_max_le (List.range M) _ 0 (RHS / R_sq) (by positivity) fun m hm => ?_
              have hc := checkCellDyadicWCube_sound hQ hM hwlDen hwhDen hwhPos (by omega) hden_lt h2k_le false 12 0 M hokB m (Nat.zero_le m) (List.mem_range.mp hm)
              exact (le_div_iff₀ hR_pos).mpr (by simpa [R_sq, RHS, mul_comm] using hc)

private theorem withinRppWCubeQ_mono_a {Q n j k ρ a₁ a₂ M : ℕ} {W_lo W_hi : ℚ}
    (hQ : 0 < Q) (hden2 : 2 < Staged.denQ Q n j a₂) (ha : a₁ ≤ a₂)
    (hw : withinRppWCubeQ Q n j k ρ a₂ M W_lo W_hi) :
    withinRppWCubeQ Q n j k ρ a₁ M W_lo W_hi := by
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
  have hrad_nn : 0 ≤ rppRadWCubeQ n j k ρ M W_lo W_hi := by
    unfold rppRadWCubeQ
    split_ifs
    · positivity
    · refine le_min (by positivity) ?_
      unfold phiUpWCubeQ
      exact le_trans (by
        have hmono : ∀ (l : List ℕ) (acc : ℚ),
            acc ≤ l.foldl (fun x y => max x (phiCellWCubeQ n k ρ j M W_lo W_hi false y)) acc := by
          intro l; induction l with
          | nil => intro acc; exact le_rfl
          | cons x xs ih => intro acc; simp only [List.foldl_cons]; exact (le_max_left acc _).trans (ih _)
        exact hmono (List.range M) 0) (le_max_right _ _)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRsq (by norm_num)) hrad_nn).trans hw.2

private theorem coloop_ok_of_nat {Q n j a : ℕ} (hQ : 0 < Q)
    (hden_lt : Q * j + a + 2 * Q < Q * (n + 1))
    (hokS : 20 * (Q * j + a) * (Q * j + a) ≤
      3 * (n - 1) * (n - 1) * (Q * (n + 1) - (Q * j + a)) * (Q * (n + 1) - (Q * j + a))) :
    (5 / 3 : ℚ) * (Staged.RqQ Q n j a) ^ 2 ≤ (1 / 2 - 1 / ((n : ℚ) + 1)) ^ 2 := by
  rw [rQ_eq_nat_div hQ hden_lt]
  have hn_ge1 : 1 ≤ n := by nlinarith
  have hsub1 : (1 / 2 : ℚ) - 1 / ((n : ℚ) + 1) = ((n - 1 : ℕ) : ℚ) / (2 * ((n + 1 : ℕ) : ℚ)) := by
    rw [Nat.cast_sub hn_ge1]; push_cast; field_simp; ring
  rw [hsub1, div_pow, div_pow]
  set rN := Q * j + a
  set dN := Q * (n + 1) - rN
  have hdN_pos : 0 < dN := by omega
  have hq : ((20 * rN * rN : ℕ) : ℚ) ≤ ((3 * (n - 1) * (n - 1) * dN * dN : ℕ) : ℚ) := by
    exact_mod_cast hokS
  push_cast at hq
  have hden1 : (0 : ℚ) < 3 * (((n + 1 : ℕ) : ℚ) * (dN : ℚ)) ^ 2 := by positivity
  have hden2 : (0 : ℚ) < (2 * ((n + 1 : ℕ) : ℚ)) ^ 2 := by positivity
  rw [show (5 / 3 : ℚ) * ((rN : ℚ) ^ 2 / (((n + 1 : ℕ) : ℚ) * (dN : ℚ)) ^ 2) =
      (5 * (rN : ℚ) ^ 2) / (3 * (((n + 1 : ℕ) : ℚ) * (dN : ℚ)) ^ 2) by ring,
      div_le_div_iff₀ hden1 hden2]
  nlinarith [sq_nonneg ((n + 1 : ℕ) : ℚ)]

private theorem rppAllOKWCubeNat_sound {Q ρmin n j s a M wlNum wlDen whNum whDen : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hwlDen : 0 < wlDen) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum)
    (hr : rppAllOKWCubeNat Q ρmin n j s a M wlNum wlDen whNum whDen = true) :
    RppAllOKWCubeQ Q ρmin n j s a M ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) := by
  unfold rppAllOKWCubeNat at hr
  have hguards : (Q == 0 || M == 0 || wlDen == 0 || whDen == 0 || whNum == 0) = false := by
    simp [beq_false_of_ne hQ.ne', beq_false_of_ne hM.ne', beq_false_of_ne hwlDen.ne',
          beq_false_of_ne hwhDen.ne', beq_false_of_ne hwhPos.ne']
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
      exact checkWithinNatWCube_sound hQ hM hwlDen hwhDen hwhPos (by omega) hk_row
    · exact checkWithinNatWCube_sound hQ hM hwlDen hwhDen hwhPos (Nat.sub_le n s) hokEdge
    · intro hs1
      simp only [hs1, ↓reduceIte, decide_eq_true_eq] at hokS
      exact coloop_ok_of_nat hQ hden_lt hokS

private theorem rppPassTableFastWCubeQAux_sound (Q ρmin M wlNum wlDen whNum whDen : ℕ)
    (hQ : 0 < Q) (hM : 0 < M) (hwlDen : 0 < wlDen) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum) :
    ∀ (prev : Option (ℕ × ℕ × ℕ × ℕ)) (rows : List (ℕ × ℕ × ℕ × ℕ)),
      (∀ p, prev = some p → RppAllOKWCubeQ Q ρmin p.1 p.2.1 p.2.2.1 p.2.2.2 M
        ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ))) →
      rppPassTableFastWCubeQAux Q ρmin M wlNum wlDen whNum whDen prev rows = true →
      ∀ e ∈ rows, RppAllOKWCubeQ Q ρmin e.1 e.2.1 e.2.2.1 e.2.2.2 M
        ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) := by
  intro prev rows
  induction rows generalizing prev with
  | nil => intro _ _ e he; cases he
  | cons row rest ih =>
    rcases row with ⟨n, j, s, a⟩
    intro hprev hchk e he
    cases prev with
    | none =>
      unfold rppPassTableFastWCubeQAux at hchk
      simp only [Bool.and_eq_true] at hchk
      have hrow := rppAllOKWCubeNat_sound hQ hM hwlDen hwhDen hwhPos hchk.1
      rcases List.mem_cons.mp he with rfl | hrest
      · exact hrow
      · exact ih (some (n, j, s, a)) (fun p hp => by cases hp; exact hrow) hchk.2 e hrest
    | some p =>
      rcases p with ⟨pn, pj, ps, pa⟩
      unfold rppPassTableFastWCubeQAux at hchk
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
          have hrow : RppAllOKWCubeQ Q ρmin n j s a M
              ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) := by
            refine ⟨hQ, hM, denQ_gt_two_of_nat hQ hden_lt, ?_, ?_, ?_⟩
            · intro ρ hρlo hρhi k hk1 hkj
              exact withinRppWCubeQ_mono_a hQ hp_ok.2.2.1 hpa
                (hp_ok.2.2.2.1 ρ hρlo (by omega) k hk1 hkj)
            · exact checkWithinNatWCube_sound hQ hM hwlDen hwhDen hwhPos (Nat.sub_le n s) hokEdge
            · intro hs1
              simp only [hs1, ↓reduceIte, decide_eq_true_eq] at hokS
              exact coloop_ok_of_nat hQ hden_lt hokS
          rcases List.mem_cons.mp he with rfl | hrest
          · exact hrow
          · exact ih (some (n, j, ps, pa)) hprev hrest_chk e hrest
      · simp only [hcomp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
        have hrow := rppAllOKWCubeNat_sound hQ hM hwlDen hwhDen hwhPos hchk.1
        rcases List.mem_cons.mp he with rfl | hrest
        · exact hrow
        · exact ih (some (n, j, s, a)) (fun q hq => by cases hq; exact hrow) hchk.2 e hrest

/-- **Soundness of `rppPassTableFastWCubeQ` (`rppPassTableFastWCubeQ_sound`):**
Pure-`ℕ` dyadic + `(s, a)`-compressed `decide +kernel` verification implies `RppAllOKWCubeQ` for every row. -/
theorem rppPassTableFastWCubeQ_sound (Q ρmin M wlNum wlDen whNum whDen : ℕ)
    (hQ : 0 < Q) (hM : 0 < M) (hwlDen : 0 < wlDen) (hwhDen : 0 < whDen) (hwhPos : 0 < whNum)
    (rows : List (ℕ × ℕ × ℕ × ℕ))
    (h : rppPassTableFastWCubeQ Q ρmin M wlNum wlDen whNum whDen rows = true) :
    ∀ e ∈ rows, RppAllOKWCubeQ Q ρmin e.1 e.2.1 e.2.2.1 e.2.2.2 M
      ((wlNum : ℚ) / (wlDen : ℚ)) ((whNum : ℚ) / (whDen : ℚ)) :=
  rppPassTableFastWCubeQAux_sound Q ρmin M wlNum wlDen whNum whDen hQ hM hwlDen hwhDen hwhPos
    none rows (fun _ hp => by cases hp) h

/-- Continuous-to-discrete dominance for `phiUpWCubeQ` (with `W_lo`/`u₀ = 1` split on the `t = u^{1/3}` grid). -/
theorem rpp_continuous_le_phiUpWCubeQ {n k ρ j M : ℕ} (hM : 0 < M)
    (hk1 : 1 ≤ k) (hkn : k < n) (hρ1 : 1 ≤ ρ) (_hρj : ρ ≤ j + 1)
    {W_lo W_hi : ℚ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (k₀ : Fin n) (hk₀ : u k₀ = 1)
    (hW_lo : (W_lo : ℝ) ≤ totalWCube u) (hW_hi : totalWCube u ≤ (W_hi : ℝ))
    (F : Finset (Fin n)) (hF_card : F.card = k) :
    (∑ i ∈ F, speedWeightCube (u i)) *
        min ((ρ : ℝ) - (∑ i ∈ F, rppWCube (u i)) / totalWCube u) (j : ℝ) ≤
      (phiUpWCubeQ n k ρ j M W_lo W_hi : ℝ) := by
  have hW_pos : 0 < totalWCube u :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 5) (totalWCube_bounds hu k₀ hk₀).1
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hW_F_le_W : ∑ i ∈ F, rppWCube (u i) ≤ totalWCube u :=
    Finset.sum_le_univ_sum_of_nonneg fun i => rppWCube_nonneg (u i)
  have hW_tail : totalWCube u ≤ (∑ i ∈ F, rppWCube (u i)) + ((n : ℝ) - (k : ℝ)) * (3 / 5 : ℝ) := by
    have hsplit : totalWCube u = (∑ i ∈ F, rppWCube (u i)) + ∑ i ∈ Fᶜ, rppWCube (u i) := by
      unfold totalWCube; rw [add_comm]; exact (Finset.sum_compl_add_sum F (fun i => rppWCube (u i))).symm
    have hc_le : ∑ i ∈ Fᶜ, rppWCube (u i) ≤ ((n : ℝ) - (k : ℝ)) * (3 / 5 : ℝ) := by
      calc ∑ i ∈ Fᶜ, rppWCube (u i)
          ≤ ∑ _i ∈ Fᶜ, (3 / 5 : ℝ) :=
            Finset.sum_le_sum fun i _ => (rppWCube_bounds (hu i).1.le (hu i).2).2
        _ = (Fᶜ.card : ℝ) * (3 / 5 : ℝ) := by simp
        _ = ((n : ℝ) - (k : ℝ)) * (3 / 5 : ℝ) := by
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
      0 ≤ qSum → qSum ≤ qB → 0 ≤ wF_lo → wF_lo = (wF_loQ : ℝ) → wF_lo ≤ wF → wF ≤ totalWCube u →
      totalWCube u ≤ wF + ((n : ℝ) - (k : ℝ)) * (3 / 5 : ℝ) →
      qSum * min ((ρ : ℝ) - wF / totalWCube u) (j : ℝ) ≤
        if ρ = j + 1 then qB * (j : ℝ) else qB * ((ρ : ℝ) - (rppGWCubeQ n k W_hi wF_loQ : ℝ)) := by
    intro qSum qB wF wF_lo wF_loQ hq0 hqle hw0 hweq hwle hwf_le_W hwf_tail
    have hg := weightShareCube_ge_rppGWCube hkn hW_pos hW_hi hwf_tail hw0 hwle
    rw [hweq, ← rppGWCubeQ_cast hkn.le W_hi wF_loQ] at hg
    by_cases hρj : ρ = j + 1
    · simp only [hρj, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hq0).trans
        (mul_le_mul_of_nonneg_right hqle (Nat.cast_nonneg j))
    · simp only [hρj, ↓reduceIte]
      have h1 : min ((ρ : ℝ) - wF / totalWCube u) (j : ℝ) ≤ (ρ : ℝ) - (rppGWCubeQ n k W_hi wF_loQ : ℝ) :=
        (min_le_left _ _).trans (by linarith)
      have h2 : 0 ≤ (ρ : ℝ) - (rppGWCubeQ n k W_hi wF_loQ : ℝ) := by
        have hdiv_le : wF / totalWCube u ≤ 1 := (div_le_one hW_pos).mpr hwf_le_W
        have hρ_ge1 : (1 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ1
        linarith
      exact (mul_le_mul_of_nonneg_left h1 hq0).trans (mul_le_mul_of_nonneg_right hqle h2)
  set wF : ℝ := ∑ i ∈ F, rppWCube (u i)
  set qF : ℝ := ∑ i ∈ F, speedWeightCube (u i)
  have hqF_nn : 0 ≤ qF := Finset.sum_nonneg fun i _ => (speedWeightCube_pos (u i)).le
  by_cases hk0_in : k₀ ∈ F
  · -- Case A: `k₀ ∈ F`
    by_cases hk1_eq : k = 1
    · have hF_sing : F = {k₀} := Finset.card_eq_one.mp (hF_card.trans hk1_eq) |>.elim fun x hx => by
        rw [hx] at hk0_in
        have hkx : x = k₀ := (Finset.mem_singleton.mp hk0_in).symm
        rw [hkx] at hx; exact hx
      have hwF_eq : wF = 3 / 5 := by dsimp [wF]; rw [hF_sing, Finset.sum_singleton, hk₀, rppWCube_one]
      have hqF_eq : qF = 5 / 3 := by dsimp [qF]; rw [hF_sing, Finset.sum_singleton, hk₀, speedWeightCube_one]
      have hfeas_Q : (3 / 5 : ℚ) ≤ W_hi ∧ W_lo ≤ (n : ℚ) * (3 / 5 : ℚ) := by
        have h1 : (((3 / 5 : ℚ) : ℚ) : ℝ) ≤ (W_hi : ℝ) := by
          push_cast; linarith [(totalWCube_bounds hu k₀ hk₀).1]
        have h2 : (W_lo : ℝ) ≤ (((n : ℚ) * (3 / 5 : ℚ) : ℚ) : ℝ) := by
          push_cast; linarith [(totalWCube_bounds hu k₀ hk₀).2]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      have hcell_eq : (phiCellWCubeQ n 1 ρ j M W_lo W_hi true 0 : ℝ) =
          if ρ = j + 1 then (5 / 3 : ℝ) * (j : ℝ)
          else (5 / 3 : ℝ) * ((ρ : ℝ) - (rppGWCubeQ n 1 W_hi (3 / 5 : ℚ) : ℝ)) := by
        unfold phiCellWCubeQ
        simp only [↓reduceIte, hfeas_Q, and_self]
        split_ifs <;> push_cast <;> rfl
      have hup_ge : phiCellWCubeQ n 1 ρ j M W_lo W_hi true 0 ≤ phiUpWCubeQ n 1 ρ j M W_lo W_hi := by
        unfold phiUpWCubeQ; simp only [↓reduceIte]; exact le_max_left _ _
      subst hk1_eq
      have hfac := hfactor_le qF (5 / 3) wF (3 / 5) (3 / 5 : ℚ) hqF_nn (by linarith)
        (by norm_num) (by norm_num) (by linarith) hW_F_le_W hW_tail
      rw [← hcell_eq] at hfac
      exact hfac.trans (by exact_mod_cast hup_ge)
    · -- Case A with `k ≥ 2`
      set F' : Finset (Fin n) := F.erase k₀
      have hF'_card : F'.card = k - 1 := by rw [Finset.card_erase_of_mem hk0_in, hF_card]
      have hF'_ne : F'.Nonempty := Finset.card_pos.mp (by omega)
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      set wbar : ℝ := (∑ i ∈ F', rppWCube (u i)) / ((k - 1 : ℕ) : ℝ)
      have hwbar_bounds : 0 ≤ wbar ∧ wbar ≤ 3 / 5 := by
        constructor
        · exact div_nonneg (Finset.sum_nonneg fun i _ => rppWCube_nonneg (u i)) hk1_pos.le
        · rw [div_le_iff₀ hk1_pos]
          calc ∑ i ∈ F', rppWCube (u i) ≤ ∑ _i ∈ F', (3 / 5 : ℝ) :=
                Finset.sum_le_sum fun i _ => (rppWCube_bounds (hu i).1.le (hu i).2).2
            _ = (F'.card : ℝ) * (3 / 5 : ℝ) := by simp
            _ = (3 / 5 : ℝ) * ((k - 1 : ℕ) : ℝ) := by rw [hF'_card, mul_comm]
      rcases exists_rppWCubeT_eq hwbar_bounds.1 hwbar_bounds.2 with ⟨tbar, htbar0, htbar1, htbar_eq⟩
      rcases exists_cell tbar htbar0 htbar1 with ⟨m, hm_lt, hma, hmb⟩
      set aQ : ℚ := (m : ℚ) / (M : ℚ)
      set bQ : ℚ := ((m + 1 : ℕ) : ℚ) / (M : ℚ)
      have haQ_nn : (0 : ℝ) ≤ (aQ : ℝ) := by positivity
      have hw_a_le : rppWCubeT (aQ : ℝ) ≤ wbar := by
        rw [← htbar_eq]; exact rppWCubeT_mono haQ_nn hma
      have hw_le_b : wbar ≤ rppWCubeT (bQ : ℝ) := by
        rw [← htbar_eq]; exact rppWCubeT_mono htbar0 hmb
      have hq_le_b : speedWeightCubeT tbar ≤ speedWeightCubeT (bQ : ℝ) := speedWeightCubeT_mono hmb
      have hwF_split : wF = 3 / 5 + ((k - 1 : ℕ) : ℝ) * wbar := by
        dsimp [wF, wbar]
        rw [← Finset.add_sum_erase F (fun i => rppWCube (u i)) hk0_in, hk₀, rppWCube_one,
            mul_div_cancel₀ _ hk1_pos.ne']
      have hqF_le : qF ≤ 5 / 3 + ((k - 1 : ℕ) : ℝ) * speedWeightCubeT (bQ : ℝ) := by
        have hj := sum_speedWeightCube_le_card_mul_of_avg F' hF'_ne u
          (fun i _ => ⟨(hu i).1.le, (hu i).2⟩) htbar0 (by simpa [hF'_card, wbar] using htbar_eq)
        rw [hF'_card] at hj
        dsimp [qF]
        rw [← Finset.add_sum_erase F (fun i => speedWeightCube (u i)) hk0_in, hk₀, speedWeightCube_one]
        have h2 : ((k - 1 : ℕ) : ℝ) * speedWeightCubeT tbar ≤ ((k - 1 : ℕ) : ℝ) * speedWeightCubeT (bQ : ℝ) :=
          mul_le_mul_of_nonneg_left hq_le_b hk1_pos.le
        linarith
      set wfaQ : ℚ := 3 / 5 + ((k - 1 : ℕ) : ℚ) * rppWCubeTQ aQ
      set wfbQ : ℚ := 3 / 5 + ((k - 1 : ℕ) : ℚ) * rppWCubeTQ bQ
      set qfbQ : ℚ := 5 / 3 + ((k - 1 : ℕ) : ℚ) * speedWeightCubeTQ bQ
      have hwfa_le_wF : (wfaQ : ℝ) ≤ wF := by
        rw [hwF_split]; dsimp [wfaQ]; push_cast [rppWCubeTQ_cast]; nlinarith
      have hwF_le_wfb : wF ≤ (wfbQ : ℝ) := by
        rw [hwF_split]; dsimp [wfbQ]; push_cast [rppWCubeTQ_cast]; nlinarith
      have hfeas_Q : wfaQ ≤ W_hi ∧ W_lo ≤ wfbQ + ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ) := by
        have h1 : (wfaQ : ℝ) ≤ (W_hi : ℝ) := by linarith
        have h2 : (W_lo : ℝ) ≤ ((wfbQ + ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ) : ℚ) : ℝ) := by
          push_cast [Nat.cast_sub hkn.le]; linarith
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      have hcell_eq : (phiCellWCubeQ n k ρ j M W_lo W_hi true m : ℝ) =
          if ρ = j + 1 then (qfbQ : ℝ) * (j : ℝ)
          else (qfbQ : ℝ) * ((ρ : ℝ) - (rppGWCubeQ n k W_hi wfaQ : ℝ)) := by
        have hq_eq : phiCellWCubeQ n k ρ j M W_lo W_hi true m =
            if ρ = j + 1 then qfbQ * (j : ℚ) else qfbQ * ((ρ : ℚ) - rppGWCubeQ n k W_hi wfaQ) := by
          unfold phiCellWCubeQ
          simp only [hk1_eq, ↓reduceIte]
          split_ifs <;> rfl
        rw [hq_eq]
        split_ifs <;> push_cast <;> rfl
      have hup_ge : phiCellWCubeQ n k ρ j M W_lo W_hi true m ≤ phiUpWCubeQ n k ρ j M W_lo W_hi := by
        unfold phiUpWCubeQ
        simp only [hk1_eq, ↓reduceIte]
        exact (foldl_ge_mem (List.range M) _ 0 m (List.mem_range.mpr hm_lt)).trans (le_max_left _ _)
      have hwfa_nn : (0 : ℝ) ≤ (wfaQ : ℝ) := by
        dsimp [wfaQ]; push_cast [rppWCubeTQ_cast]
        have := rppWCubeT_nonneg haQ_nn; positivity
      have hqF_le' : qF ≤ (qfbQ : ℝ) := by
        dsimp [qfbQ]; push_cast [speedWeightCubeTQ_cast]; exact hqF_le
      have hfac := hfactor_le qF (qfbQ : ℝ) wF (wfaQ : ℝ) wfaQ hqF_nn hqF_le' hwfa_nn rfl hwfa_le_wF hW_F_le_W hW_tail
      rw [← hcell_eq] at hfac
      exact hfac.trans (by exact_mod_cast hup_ge)
  · -- Case B: `k₀ ∉ F`
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    set wbar : ℝ := wF / (k : ℝ)
    have hwbar_bounds : 0 ≤ wbar ∧ wbar ≤ 3 / 5 := by
      constructor
      · exact div_nonneg (Finset.sum_nonneg fun i _ => rppWCube_nonneg (u i)) hk_pos.le
      · rw [div_le_iff₀ hk_pos]
        calc wF ≤ ∑ _i ∈ F, (3 / 5 : ℝ) :=
              Finset.sum_le_sum fun i _ => (rppWCube_bounds (hu i).1.le (hu i).2).2
          _ = (F.card : ℝ) * (3 / 5 : ℝ) := by simp
          _ = (3 / 5 : ℝ) * (k : ℝ) := by rw [hF_card, mul_comm]
    rcases exists_rppWCubeT_eq hwbar_bounds.1 hwbar_bounds.2 with ⟨tbar, htbar0, htbar1, htbar_eq⟩
    rcases exists_cell tbar htbar0 htbar1 with ⟨m, hm_lt, hma, hmb⟩
    set aQ : ℚ := (m : ℚ) / (M : ℚ)
    set bQ : ℚ := ((m + 1 : ℕ) : ℚ) / (M : ℚ)
    have haQ_nn : (0 : ℝ) ≤ (aQ : ℝ) := by positivity
    have hw_a_le : rppWCubeT (aQ : ℝ) ≤ wbar := by
      rw [← htbar_eq]; exact rppWCubeT_mono haQ_nn hma
    have hw_le_b : wbar ≤ rppWCubeT (bQ : ℝ) := by
      rw [← htbar_eq]; exact rppWCubeT_mono htbar0 hmb
    have hq_le_b : speedWeightCubeT tbar ≤ speedWeightCubeT (bQ : ℝ) := speedWeightCubeT_mono hmb
    have hwF_eq : wF = (k : ℝ) * wbar := by dsimp [wbar]; exact (mul_div_cancel₀ _ hk_pos.ne').symm
    have hwF_plus_w0 : wF + 3 / 5 ≤ totalWCube u := by
      have hk0_c : k₀ ∈ Fᶜ := Finset.mem_compl.mpr hk0_in
      have hsingle : rppWCube (u k₀) ≤ ∑ i ∈ Fᶜ, rppWCube (u i) :=
        Finset.single_le_sum (fun i _ => rppWCube_nonneg (u i)) hk0_c
      have hsplit : totalWCube u = wF + ∑ i ∈ Fᶜ, rppWCube (u i) := by
        unfold totalWCube; rw [add_comm]; exact (Finset.sum_compl_add_sum F (fun i => rppWCube (u i))).symm
      rw [hk₀, rppWCube_one] at hsingle
      linarith
    have hqF_le : qF ≤ (k : ℝ) * speedWeightCubeT (bQ : ℝ) := by
      have hj := sum_speedWeightCube_le_card_mul_of_avg F hF_ne u
        (fun i _ => ⟨(hu i).1.le, (hu i).2⟩) htbar0 (by simpa [hF_card, wbar] using htbar_eq)
      rw [hF_card] at hj
      exact hj.trans (mul_le_mul_of_nonneg_left hq_le_b hk_pos.le)
    set wfaQ : ℚ := (k : ℚ) * rppWCubeTQ aQ
    set wfbQ : ℚ := (k : ℚ) * rppWCubeTQ bQ
    set qfbQ : ℚ := (k : ℚ) * speedWeightCubeTQ bQ
    have hwfa_le_wF : (wfaQ : ℝ) ≤ wF := by
      rw [hwF_eq]; dsimp [wfaQ]; push_cast [rppWCubeTQ_cast]; nlinarith
    have hwF_le_wfb : wF ≤ (wfbQ : ℝ) := by
      rw [hwF_eq]; dsimp [wfbQ]; push_cast [rppWCubeTQ_cast]; nlinarith
    have hfeas_Q : wfaQ + 3 / 5 ≤ W_hi ∧ W_lo ≤ wfbQ + ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ) := by
      have h1 : ((wfaQ + 3 / 5 : ℚ) : ℝ) ≤ (W_hi : ℝ) := by push_cast; linarith
      have h2 : (W_lo : ℝ) ≤ ((wfbQ + ((n - k : ℕ) : ℚ) * (3 / 5 : ℚ) : ℚ) : ℝ) := by
        push_cast [Nat.cast_sub hkn.le]; linarith
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hcell_eq : (phiCellWCubeQ n k ρ j M W_lo W_hi false m : ℝ) =
        if ρ = j + 1 then (qfbQ : ℝ) * (j : ℝ)
        else (qfbQ : ℝ) * ((ρ : ℝ) - (rppGWCubeQ n k W_hi wfaQ : ℝ)) := by
      have hq_eq : phiCellWCubeQ n k ρ j M W_lo W_hi false m =
          if ρ = j + 1 then qfbQ * (j : ℚ) else qfbQ * ((ρ : ℚ) - rppGWCubeQ n k W_hi wfaQ) := by
        unfold phiCellWCubeQ
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> rfl
      rw [hq_eq]
      split_ifs <;> push_cast <;> rfl
    have hup_ge : phiCellWCubeQ n k ρ j M W_lo W_hi false m ≤ phiUpWCubeQ n k ρ j M W_lo W_hi := by
      unfold phiUpWCubeQ
      exact (foldl_ge_mem (List.range M) _ 0 m (List.mem_range.mpr hm_lt)).trans (le_max_right _ _)
    have hwfa_nn : (0 : ℝ) ≤ (wfaQ : ℝ) := by
      dsimp [wfaQ]; push_cast [rppWCubeTQ_cast]; have := rppWCubeT_nonneg haQ_nn; positivity
    have hqF_le' : qF ≤ (qfbQ : ℝ) := by
      dsimp [qfbQ]; push_cast [speedWeightCubeTQ_cast]; exact hqF_le
    have hfac := hfactor_le qF (qfbQ : ℝ) wF (wfaQ : ℝ) wfaQ hqF_nn hqF_le' hwfa_nn rfl hwfa_le_wF hW_F_le_W hW_tail
    rw [← hcell_eq] at hfac
    exact hfac.trans (by exact_mod_cast hup_ge)

/-- **Subset Leverage-Cost Bound (`sum_sqrt_cost_sq_le_rppWCube`):**
Combines `TorusRpp.sum_leverageScore_projOff_subset_le` with Cauchy-Schwarz and
`rpp_continuous_le_phiUpWCubeQ` for `q_cube(u) = 1 + (2/3) u^{1/3}`. -/
theorem sum_sqrt_cost_sq_le_rppWCube {n j k ρ M : ℕ} (hM : 0 < M)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hρ1 : 1 ≤ ρ) (hρj : ρ ≤ j + 1)
    {W_lo W_hi : ℚ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (k₀ : Fin n) (hk₀ : u k₀ = 1)
    (hW_lo : (W_lo : ℝ) ≤ totalWCube u) (hW_hi : totalWCube u ≤ (W_hi : ℝ))
    (V : Submodule ℝ (Fin n → ℝ)) (huV : u ∈ V)
    (hL_rank : Module.finrank ℝ ↥(V ⊓ wOrthogonal (fun i => speedWeightCube (u i)) u) ≤ j)
    (F : Finset (Fin n)) (hF_card : F.card = k)
    (hF_rank : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ) :
    let q : Fin n → ℝ := fun i => speedWeightCube (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeightCube_pos (u i)
    let L := V ⊓ wOrthogonal q u
    (∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i)) ^ 2 ≤
      (rppRadWCubeQ n j k ρ M W_lo W_hi : ℝ) := by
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
      (ρ : ℝ) - (∑ i ∈ F, rppWCube (u i)) / totalWCube u := by
    have hrankR : (Module.finrank ℝ (V.map (restrictToF F)) : ℝ) ≤ (ρ : ℝ) := by
      exact_mod_cast hF_rank
    simpa [L, rppWCube, totalWCube, q] using hlev_sub.trans (by linarith)
  have hlev_le_j : ∑ i ∈ F, leverageScore q hq L i ≤ (j : ℝ) := by
    have htot := sum_leverageScore q hq L
    have hsub_all : ∑ i ∈ F, leverageScore q hq L i ≤
        ∑ i : Fin n, leverageScore q hq L i :=
      Finset.sum_le_univ_sum_of_nonneg fun i => leverageScore_nonneg q hq L i
    have hL_dimR : (Module.finrank ℝ L : ℝ) ≤ (j : ℝ) := by exact_mod_cast hL_rank
    linarith
  have hlev_min : ∑ i ∈ F, leverageScore q hq L i ≤
      min ((ρ : ℝ) - (∑ i ∈ F, rppWCube (u i)) / totalWCube u) (j : ℝ) :=
    le_min hlev_le_ρ hlev_le_j
  have hq_nn : 0 ≤ ∑ i ∈ F, q i := Finset.sum_nonneg fun i _ => (hq i).le
  have hcap_bound : (∑ i ∈ F, q i) * (∑ i ∈ F, leverageScore q hq L i) ≤
      (5 / 3 : ℝ) * (k : ℝ) * ((min ρ j : ℕ) : ℝ) := by
    have hq_le : ∑ i ∈ F, q i ≤ (5 / 3 : ℝ) * (k : ℝ) := by
      calc ∑ i ∈ F, q i ≤ ∑ _i ∈ F, (5 / 3 : ℝ) :=
            Finset.sum_le_sum fun i _ => speedWeightCube_le_qMax (hu i).2
        _ = (F.card : ℝ) * (5 / 3 : ℝ) := by simp
        _ = (5 / 3 : ℝ) * (k : ℝ) := by rw [hF_card, mul_comm]
    have hlev_le_min : ∑ i ∈ F, leverageScore q hq L i ≤ ((min ρ j : ℕ) : ℝ) := by
      have h1 : ∑ i ∈ F, leverageScore q hq L i ≤ (ρ : ℝ) := by
        have hws_nn : 0 ≤ (∑ i ∈ F, rppWCube (u i)) / totalWCube u :=
          div_nonneg (Finset.sum_nonneg fun i _ => rppWCube_nonneg (u i))
            (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 5) (totalWCube_bounds hu k₀ hk₀).1).le
        linarith
      rw [Nat.cast_min]
      exact le_min h1 hlev_le_j
    have hlev_nn : 0 ≤ ∑ i ∈ F, leverageScore q hq L i :=
      Finset.sum_nonneg fun i _ => leverageScore_nonneg q hq L i
    exact mul_le_mul hq_le hlev_le_min hlev_nn (by positivity)
  unfold rppRadWCubeQ
  rw [Nat.cast_min] at hcap_bound
  by_cases hkeq : k = n
  · simp only [hkeq, ↓reduceIte]; push_cast; rw [hkeq] at hcap_bound; exact hCS.trans hcap_bound
  · simp only [hkeq, ↓reduceIte, Rat.cast_min]
    have hlt : k < n := lt_of_le_of_ne hkn hkeq
    refine hCS.trans (le_min (by push_cast; exact hcap_bound) ?_)
    have hcont := rpp_continuous_le_phiUpWCubeQ hM hk1 hlt hρ1 hρj hu k₀ hk₀ hW_lo hW_hi F hF_card
    exact (mul_le_mul_of_nonneg_left hlev_min hq_nn).trans hcont

end RppWCubeSlice

/-! ## §3  Two-Sided (`λ ≥ 0` and `λ < 0`) `H_W` Dual (`t = u^{1/3}` Exact-Rational Grids) & Bridges -/

section TwoSidedSchurWCube

/-- Exact-rational `t = u^{1/3}` grid point `t = tNum/tDen ∈ (0, 1]`, weight bracket `w = wNum/wDen`,
and exp bracket `r = rNum/rDen`. Because `u = t³`, every check is exact pure-`ℕ` arithmetic. -/
structure CubeGridPt where
  tNum : ℕ
  tDen : ℕ
  wNum : ℕ
  wDen : ℕ
  rNum : ℕ
  rDen : ℕ
  deriving DecidableEq, Repr

/-- Per-point check for `λ ≥ 0` (`C = cNum / cDen ≥ 1`):
`w_cube(t³) ≤ wNum/wDen` and `C^(wNum/wDen) ≤ rNum/rDen`. -/
def checkCubeGridPtPos (cNum cDen : ℕ) (g : CubeGridPt) : Bool :=
  let t3 := g.tNum * g.tNum * g.tNum
  let d2 := g.tDen * g.tDen
  let d5 := d2 * d2 * g.tDen
  decide (0 < g.tNum ∧ g.tNum ≤ g.tDen ∧ 0 < g.wDen ∧ 0 < g.rNum ∧ 0 < g.rDen ∧
    3 * t3 * t3 * g.wDen ≤ g.wNum * d5 * (3 * g.tDen + 2 * g.tNum) ∧
    cNum ^ g.wNum * g.rDen ^ g.wDen ≤ g.rNum ^ g.wDen * cDen ^ g.wNum)

/-- Per-point check for `λ < 0` (`D = dNum / dDen ≥ 1`, `C = 1 / D`):
`wNum/wDen ≤ w_cube(t³)` and `rNum/rDen ≤ D^(wNum/wDen)`. -/
def checkCubeGridPtNeg (dNum dDen : ℕ) (g : CubeGridPt) : Bool :=
  let t3 := g.tNum * g.tNum * g.tNum
  let d2 := g.tDen * g.tDen
  let d5 := d2 * d2 * g.tDen
  decide (0 < g.tNum ∧ g.tNum ≤ g.tDen ∧ 0 < g.wDen ∧ 0 < g.rNum ∧ 0 < g.rDen ∧
    g.wNum * d5 * (3 * g.tDen + 2 * g.tNum) ≤ 3 * t3 * t3 * g.wDen ∧
    g.rNum ^ g.wDen * dDen ^ g.wNum ≤ dNum ^ g.wNum * g.rDen ^ g.wDen)

def checkCubeGridChainPos (n cbNum cbDen : ℕ) : List CubeGridPt → Bool
  | [] => false
  | [g] => decide (g.tNum = g.tDen)
  | g1 :: g2 :: rest =>
    -- Strict monotonicity `t1 < t2` and `cb^n * t2^6 * r2^n ≤ q_cube(t1³)^n`
    let q1N := 3 * g1.tDen + 2 * g1.tNum
    let q1D := 3 * g1.tDen
    decide (g1.tNum * g2.tDen < g2.tNum * g1.tDen ∧
      cbNum ^ n * g2.tNum ^ 6 * g2.rNum ^ n * q1D ^ n ≤
        cbDen ^ n * g2.tDen ^ 6 * g2.rDen ^ n * q1N ^ n) &&
    checkCubeGridChainPos n cbNum cbDen (g2 :: rest)

def checkCubeGridChainNeg (n cbNum cbDen ciNum ciDen : ℕ) : List CubeGridPt → Bool
  | [] => false
  | [g] => decide (g.tNum = g.tDen)
  | g1 :: g2 :: rest =>
    let q1N := 3 * g1.tDen + 2 * g1.tNum
    let q1D := 3 * g1.tDen
    decide (g1.tNum * g2.tDen < g2.tNum * g1.tDen ∧
      cbNum ^ n * g2.tNum ^ 6 * g1.rDen ^ n * q1D ^ n ≤
        cbDen ^ n * g2.tDen ^ 6 * g1.rNum ^ n * q1N ^ n ∧
      ciNum ^ n * g2.tNum ^ 6 * g1.rDen ^ n ≤
        ciDen ^ n * g2.tDen ^ 6 * g1.rNum ^ n) &&
    checkCubeGridChainNeg n cbNum cbDen ciNum ciDen (g2 :: rest)

/-- Full grid checker for `λ ≥ 0` (`C = cNum/cDen ≥ 1`, `C_out = cbNum/cbDen`, `C_in = ciNum/ciDen`). -/
def checkBotGridOkCubePos (n cNum cDen cbNum cbDen ciNum ciDen : ℕ) (grid : List CubeGridPt) : Bool :=
  match grid with
  | [] => false
  | g0 :: _ =>
    decide (0 < cDen ∧ cDen ≤ cNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen ∧
      ciNum ^ 5 * cNum ^ 3 ≤ ciDen ^ 5 * cDen ^ 3 ∧
      cbNum ^ n * g0.tNum ^ 6 * g0.rNum ^ n ≤ cbDen ^ n * g0.tDen ^ 6 * g0.rDen ^ n) &&
    grid.all (checkCubeGridPtPos cNum cDen) &&
    checkCubeGridChainPos n cbNum cbDen grid

/-- Full grid checker for `λ < 0` (`D = dNum/dDen ≥ 1`, `C = 1/D`, `C_out = cbNum/cbDen`, `C_in = ciNum/ciDen`). -/
def checkBotGridOkCubeNeg (n dNum dDen cbNum cbDen ciNum ciDen : ℕ) (grid : List CubeGridPt) : Bool :=
  match grid with
  | [] => false
  | g0 :: _ =>
    decide (0 < dDen ∧ dDen ≤ dNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen ∧
      cbNum ^ n * g0.tNum ^ 6 ≤ cbDen ^ n * g0.tDen ^ 6 ∧
      ciNum ^ n * g0.tNum ^ 6 ≤ ciDen ^ n * g0.tDen ^ 6) &&
    grid.all (checkCubeGridPtNeg dNum dDen) &&
    checkCubeGridChainNeg n cbNum cbDen ciNum ciDen grid

/-- Tail checker for `DirectW` (`Mix(.60, 1/3)`) with `λ ≥ 0`. -/
def checkDirectWCubePosTail (n r : ℕ) (W_lo H_val : ℚ)
    (cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen : ℕ) : Bool :=
  let dLo : ℚ := W_lo - 3 / 5
  let rhs : ℚ := W_lo * ((R_lo_num : ℚ) / (R_lo_den : ℚ)) *
    ((cbNum : ℚ) / (cbDen : ℚ)) ^ (n - r) * ((ciNum : ℚ) / (ciDen : ℚ)) ^ (r - 1)
  decide (3 ≤ n ∧ 1 ≤ r ∧ r < n ∧ (3 / 5 : ℚ) ≤ W_lo ∧ 0 < H_val ∧ H_val ≤ rhs) &&
  checkRatLePowNat R_lo_num R_lo_den cNum cDen dLo

/-- Tail checker for `DirectW` (`Mix(.60, 1/3)`) with `λ < 0`. -/
def checkDirectWCubeNegTail (n r : ℕ) (W_lo W_hi H_val : ℚ)
    (dNum dDen e_min_num e_min_den cbNum cbDen ciNum ciDen : ℕ) : Bool :=
  let dLo : ℚ := W_lo - 3 / 5
  let dHi : ℚ := W_hi - 3 / 5
  let rhs : ℚ := ((e_min_num : ℚ) / (e_min_den : ℚ)) *
    ((cbNum : ℚ) / (cbDen : ℚ)) ^ (n - r) * ((ciNum : ℚ) / (ciDen : ℚ)) ^ (r - 1)
  decide (3 ≤ n ∧ 1 ≤ r ∧ r < n ∧ (3 / 5 : ℚ) ≤ W_lo ∧ W_lo ≤ W_hi ∧ 0 < H_val ∧ H_val ≤ rhs) &&
  checkRatLeWDivPowNat e_min_num e_min_den dNum dDen W_lo dLo &&
  checkRatLeWDivPowNat e_min_num e_min_den dNum dDen W_hi dHi

/-- `Mix(.60, 1/3)` Jensen parameters `α(t₀), β(t₀)` for `u² ≥ α w_cube(u) - β` (`t₀ = u₀^{1/3}`). -/
def jensenAlphaCubeQ (t0 : ℚ) : ℚ := 6 * (1 + (2 / 3 : ℚ) * t0) ^ 2 / (6 + (10 / 3 : ℚ) * t0)
def jensenBetaCubeQ (t0 : ℚ) : ℚ := (2 / 3 : ℚ) * t0 ^ 7 / (6 + (10 / 3 : ℚ) * t0)

/-- Tail checker for `SchurWJensen` (`Mix(.60, 1/3)`) with `λ ≥ 0`. -/
def checkSchurWJensenCubePosTail (n r : ℕ) (W_lo H_val : ℚ)
    (t0Num t0Den s2_lo_num s2_lo_den cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen : ℕ) : Bool :=
  let dLo : ℚ := W_lo - 3 / 5
  let t0 : ℚ := (t0Num : ℚ) / (t0Den : ℚ)
  let s2_lo : ℚ := (s2_lo_num : ℚ) / (s2_lo_den : ℚ)
  let s2_max : ℚ := 1 + jensenAlphaCubeQ t0 * dLo - ((n - 1 : ℕ) : ℚ) * jensenBetaCubeQ t0
  let rhs : ℚ := s2_lo * ((R_lo_num : ℚ) / (R_lo_den : ℚ)) *
    ((cbNum : ℚ) / (cbDen : ℚ)) ^ (n - 1 - r) * ((ciNum : ℚ) / (ciDen : ℚ)) ^ r
  decide (3 ≤ n ∧ 1 ≤ r ∧ r < n ∧ (3 / 5 : ℚ) ≤ W_lo ∧ 0 < H_val ∧
    0 < t0Den ∧ t0Num ≤ t0Den ∧ 0 < s2_lo_num ∧ 0 < s2_lo_den ∧
    s2_lo ≤ s2_max ∧ H_val ≤ rhs) &&
  checkRatLePowNat R_lo_num R_lo_den cNum cDen dLo

/-- Tail checker for `SchurWJensen` (`Mix(.60, 1/3)`) with `λ < 0`. -/
def checkSchurWJensenCubeNegTail (n r : ℕ) (W_lo W_hi H_val : ℚ)
    (t0Num t0Den s2_lo_num s2_lo_den dNum dDen R_hi_num R_hi_den cbNum cbDen ciNum ciDen : ℕ) : Bool :=
  let dLo : ℚ := W_lo - 3 / 5
  let dHi : ℚ := W_hi - 3 / 5
  let t0 : ℚ := (t0Num : ℚ) / (t0Den : ℚ)
  let s2_lo : ℚ := (s2_lo_num : ℚ) / (s2_lo_den : ℚ)
  let s2_max : ℚ := 1 + jensenAlphaCubeQ t0 * dLo - ((n - 1 : ℕ) : ℚ) * jensenBetaCubeQ t0
  let rhs : ℚ := s2_lo * ((R_hi_num : ℚ) / (R_hi_den : ℚ)) *
    ((cbNum : ℚ) / (cbDen : ℚ)) ^ (n - 1 - r) * ((ciNum : ℚ) / (ciDen : ℚ)) ^ r
  decide (3 ≤ n ∧ 1 ≤ r ∧ r < n ∧ (3 / 5 : ℚ) ≤ W_lo ∧ W_lo ≤ W_hi ∧ 0 < H_val ∧
    0 < t0Den ∧ t0Num ≤ t0Den ∧ 0 < s2_lo_num ∧ 0 < s2_lo_den ∧
    s2_lo ≤ s2_max ∧ H_val ≤ rhs) &&
  checkRatLeWDivPowNat R_hi_num R_hi_den dNum dDen 1 dHi

private theorem rat_le_rpow_of_nat {rNum rDen bNum bDen : ℕ} {exp : ℚ}
    (hbPos : 0 < bDen) (hbGe : bDen ≤ bNum)
    (hchk : checkRatLePowNat rNum rDen bNum bDen exp = true) :
    ((rNum : ℝ) / (rDen : ℝ)) ≤ ((bNum : ℝ) / (bDen : ℝ)) ^ (exp : ℝ) := by
  unfold checkRatLePowNat at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨hrN, hrD, hexp0, hineq⟩
  have hB_pos : (0 : ℝ) < (bNum : ℝ) / (bDen : ℝ) := by
    have : 0 < bNum := lt_of_lt_of_le hbPos hbGe; positivity
  have hed_pos : 0 < exp.den := exp.pos
  have hexp_eq : (exp : ℝ) = ((exp.num.toNat : ℕ) : ℝ) / (exp.den : ℝ) := by
    rw [Rat.cast_def]
    have hcast : ((exp.num.toNat : ℕ) : ℝ) = (exp.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hexp0)
    rw [hcast]
  have hpow : (((rNum : ℝ) / (rDen : ℝ)) ^ exp.den) ≤
      (((bNum : ℝ) / (bDen : ℝ)) ^ (exp : ℝ)) ^ exp.den := by
    rw [← Real.rpow_natCast (((bNum : ℝ) / (bDen : ℝ)) ^ (exp : ℝ)) exp.den,
        ← Real.rpow_mul hB_pos.le, hexp_eq, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hed_pos.ne'),
        Real.rpow_natCast, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hineq
  exact le_of_pow_le_pow_left₀ hed_pos.ne' (Real.rpow_nonneg hB_pos.le _) hpow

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
    have hcast : ((exp.num.toNat : ℕ) : ℝ) = (exp.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hexp0)
    rw [hcast]
  have hw_eq : (wEnd : ℝ) = ((wEnd.num.toNat : ℕ) : ℝ) / (wEnd.den : ℝ) := by
    rw [Rat.cast_def]
    have hcast : ((wEnd.num.toNat : ℕ) : ℝ) = (wEnd.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hwPos.le)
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
      push_cast at hcast; linarith
    exact le_of_pow_le_pow_left₀ hed_pos.ne' hW_pos.le hpow
  rw [Real.rpow_neg hD_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hD_pos _)]
  exact hmul_le

private theorem cubeGridPtPos_sound {cNum cDen : ℕ} (hcD : 0 < cDen) (hcGe : cDen ≤ cNum)
    {g : CubeGridPt} (hpt : checkCubeGridPtPos cNum cDen g = true) :
    0 < (g.tNum : ℝ) / (g.tDen : ℝ) ∧ (g.tNum : ℝ) / (g.tDen : ℝ) ≤ 1 ∧
    0 < (g.rNum : ℝ) / (g.rDen : ℝ) ∧
    ((cNum : ℝ) / (cDen : ℝ)) ^ rppWCubeT ((g.tNum : ℝ) / (g.tDen : ℝ)) ≤
      (g.rNum : ℝ) / (g.rDen : ℝ) ∧
    0 < g.tDen ∧ 0 < g.rDen := by
  unfold checkCubeGridPtPos at hpt
  simp only [decide_eq_true_eq] at hpt
  rcases hpt with ⟨htN, htLe, hwD, hrN, hrD, hwIneq, hrIneq⟩
  have htD : 0 < g.tDen := lt_of_lt_of_le htN htLe
  have htPos : (0 : ℝ) < (g.tNum : ℝ) / (g.tDen : ℝ) := by positivity
  have htLe1 : (g.tNum : ℝ) / (g.tDen : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr htD)).mpr (by exact_mod_cast htLe)
  have hrPos : (0 : ℝ) < (g.rNum : ℝ) / (g.rDen : ℝ) := by positivity
  have hC_ge1 : (1 : ℝ) ≤ (cNum : ℝ) / (cDen : ℝ) :=
    (one_le_div (Nat.cast_pos.mpr hcD)).mpr (by exact_mod_cast hcGe)
  have hC_pos : (0 : ℝ) < (cNum : ℝ) / (cDen : ℝ) := lt_of_lt_of_le one_pos hC_ge1
  have hw_le : rppWCubeT ((g.tNum : ℝ) / (g.tDen : ℝ)) ≤ (g.wNum : ℝ) / (g.wDen : ℝ) := by
    unfold rppWCubeT speedWeightCubeT
    have htD_ne : (g.tDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htD.ne'
    have hq_eq : 1 + (2 / 3 : ℝ) * ((g.tNum : ℝ) / (g.tDen : ℝ)) =
        (3 * (g.tDen : ℝ) + 2 * (g.tNum : ℝ)) / (3 * (g.tDen : ℝ)) := by field_simp [htD_ne]
    rw [hq_eq, div_pow, div_div_div_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcast : ((3 * (g.tNum * g.tNum * g.tNum) * (g.tNum * g.tNum * g.tNum) * g.wDen : ℕ) : ℝ) ≤
        ((g.wNum * ((g.tDen * g.tDen) * (g.tDen * g.tDen) * g.tDen) * (3 * g.tDen + 2 * g.tNum) : ℕ) : ℝ) := by
      exact_mod_cast hwIneq
    push_cast at hcast
    nlinarith [Nat.cast_pos (α := ℝ).mpr htD]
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
  exact ⟨htPos, htLe1, hrPos, hpow1.trans hpow2, htD, hrD⟩

private theorem cubeGridPtNeg_sound {dNum dDen : ℕ} (hdD : 0 < dDen) (hdGe : dDen ≤ dNum)
    {g : CubeGridPt} (hpt : checkCubeGridPtNeg dNum dDen g = true) :
    0 < (g.tNum : ℝ) / (g.tDen : ℝ) ∧ (g.tNum : ℝ) / (g.tDen : ℝ) ≤ 1 ∧
    0 < (g.rNum : ℝ) / (g.rDen : ℝ) ∧
    (g.rNum : ℝ) / (g.rDen : ℝ) ≤
      ((dNum : ℝ) / (dDen : ℝ)) ^ rppWCubeT ((g.tNum : ℝ) / (g.tDen : ℝ)) ∧
    0 < g.tDen ∧ 0 < g.rDen := by
  unfold checkCubeGridPtNeg at hpt
  simp only [decide_eq_true_eq] at hpt
  rcases hpt with ⟨htN, htLe, hwD, hrN, hrD, hwIneq, hrIneq⟩
  have htD : 0 < g.tDen := lt_of_lt_of_le htN htLe
  have htPos : (0 : ℝ) < (g.tNum : ℝ) / (g.tDen : ℝ) := by positivity
  have htLe1 : (g.tNum : ℝ) / (g.tDen : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr htD)).mpr (by exact_mod_cast htLe)
  have hrPos : (0 : ℝ) < (g.rNum : ℝ) / (g.rDen : ℝ) := by positivity
  have hD_ge1 : (1 : ℝ) ≤ (dNum : ℝ) / (dDen : ℝ) :=
    (one_le_div (Nat.cast_pos.mpr hdD)).mpr (by exact_mod_cast hdGe)
  have hD_pos : (0 : ℝ) < (dNum : ℝ) / (dDen : ℝ) := lt_of_lt_of_le one_pos hD_ge1
  have hw_ge : (g.wNum : ℝ) / (g.wDen : ℝ) ≤ rppWCubeT ((g.tNum : ℝ) / (g.tDen : ℝ)) := by
    unfold rppWCubeT speedWeightCubeT
    have htD_ne : (g.tDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htD.ne'
    have hq_eq : 1 + (2 / 3 : ℝ) * ((g.tNum : ℝ) / (g.tDen : ℝ)) =
        (3 * (g.tDen : ℝ) + 2 * (g.tNum : ℝ)) / (3 * (g.tDen : ℝ)) := by field_simp [htD_ne]
    rw [hq_eq, div_pow, div_div_div_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcast : ((g.wNum * ((g.tDen * g.tDen) * (g.tDen * g.tDen) * g.tDen) * (3 * g.tDen + 2 * g.tNum) : ℕ) : ℝ) ≤
        ((3 * (g.tNum * g.tNum * g.tNum) * (g.tNum * g.tNum * g.tNum) * g.wDen : ℕ) : ℝ) := by
      exact_mod_cast hwIneq
    push_cast at hcast
    nlinarith [Nat.cast_pos (α := ℝ).mpr htD]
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
  exact ⟨htPos, htLe1, hrPos, hpow2.trans hpow1, htD, hrD⟩

private theorem u_rpow_eq_cbrt_rpow {n : ℕ} {u : ℝ} (hu0 : 0 < u) :
    u ^ ((2 : ℝ) / (n : ℝ)) = (cbrtPos u) ^ ((6 : ℝ) / (n : ℝ)) := by
  have ht0 : 0 < cbrtPos u := cbrtPos_pos hu0
  conv_lhs => rw [← cube_cbrtPos hu0.le]
  rw [← Real.rpow_natCast (cbrtPos u) 3, ← Real.rpow_mul ht0.le]
  congr 1; ring

/-- Pointwise coordinate bounds for `λ ≥ 0` (`checkBotGridOkCubePos`). -/
theorem botCoordCubePos_ge {n cNum cDen cbNum cbDen ciNum ciDen : ℕ} (hn : 0 < n)
    {grid : List CubeGridPt}
    (hgrid : checkBotGridOkCubePos n cNum cDen cbNum cbDen ciNum ciDen grid = true)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ((cbNum : ℝ) / (cbDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) *
        ((cNum : ℝ) / (cDen : ℝ)) ^ rppWCube u ≤ speedWeightCube u ∧
    ((ciNum : ℝ) / (ciDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) *
        ((cNum : ℝ) / (cDen : ℝ)) ^ rppWCube u ≤ 1 := by
  set t : ℝ := cbrtPos u
  have ht0 : 0 < t := cbrtPos_pos hu0
  have ht1 : t ≤ 1 := by
    calc t ≤ cbrtPos 1 := cbrtPos_mono hu1
      _ = 1 := cbrtPos_one
  rw [u_rpow_eq_cbrt_rpow hu0, rppWCube_eq_rppWCubeT hu0.le, speedWeightCube_eq_T_cbrt]
  change ((cbNum : ℝ) / (cbDen : ℝ)) * t ^ ((6 : ℝ) / (n : ℝ)) *
        ((cNum : ℝ) / (cDen : ℝ)) ^ rppWCubeT t ≤ speedWeightCubeT t ∧
    ((ciNum : ℝ) / (ciDen : ℝ)) * t ^ ((6 : ℝ) / (n : ℝ)) *
        ((cNum : ℝ) / (cDen : ℝ)) ^ rppWCubeT t ≤ 1
  cases grid with
  | nil => simp [checkBotGridOkCubePos] at hgrid
  | cons g0 rest =>
    unfold checkBotGridOkCubePos at hgrid
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hgrid
    rcases hgrid with ⟨⟨⟨hcD, hcGe, hcbN, hcbD, hciN, hciD, hciPow, hg0Ineq⟩, hpts⟩, hchain⟩
    have hC_ge1 : (1 : ℝ) ≤ (cNum : ℝ) / (cDen : ℝ) :=
      (one_le_div (Nat.cast_pos.mpr hcD)).mpr (by exact_mod_cast hcGe)
    have hC_pos : (0 : ℝ) < (cNum : ℝ) / (cDen : ℝ) := lt_of_lt_of_le one_pos hC_ge1
    have hcb_pos : (0 : ℝ) < (cbNum : ℝ) / (cbDen : ℝ) := by positivity
    have hci_pos : (0 : ℝ) < (ciNum : ℝ) / (ciDen : ℝ) := by positivity
    constructor
    · have hwalk : ∀ (g : CubeGridPt) (l : List CubeGridPt),
          (∀ p ∈ g :: l, checkCubeGridPtPos cNum cDen p = true) →
          checkCubeGridChainPos n cbNum cbDen (g :: l) = true →
          (g.tNum : ℝ) / (g.tDen : ℝ) < t →
          ((cbNum : ℝ) / (cbDen : ℝ)) * t ^ ((6 : ℝ) / (n : ℝ)) *
              ((cNum : ℝ) / (cDen : ℝ)) ^ rppWCubeT t ≤ speedWeightCubeT t := by
        intro g l
        induction l generalizing g with
        | nil =>
          intro hps hch hgt
          unfold checkCubeGridChainPos at hch
          have heq : g.tNum = g.tDen := decide_eq_true_eq.mp hch
          have hpt := cubeGridPtPos_sound hcD hcGe (hps g List.mem_cons_self)
          have htD_ne : (g.tDen : ℝ) ≠ 0 := by
            have := hpt.1; intro h0; rw [h0, div_zero] at this; linarith
          have ht1' : (g.tNum : ℝ) / (g.tDen : ℝ) = 1 := by rw [heq, div_self htD_ne]
          linarith
        | cons g2 rs ih =>
          intro hps hch hgt
          unfold checkCubeGridChainPos at hch
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hch
          rcases hch with ⟨⟨_, hstep⟩, hch_rest⟩
          by_cases hle2 : t ≤ (g2.tNum : ℝ) / (g2.tDen : ℝ)
          · have hpt1 := cubeGridPtPos_sound hcD hcGe (hps g List.mem_cons_self)
            have hpt2 := cubeGridPtPos_sound hcD hcGe (hps g2 (List.mem_cons_of_mem _ List.mem_cons_self))
            have hgtD : 0 < g.tDen := hpt1.2.2.2.2.1
            have hg2tD : 0 < g2.tDen := hpt2.2.2.2.2.1
            have hg2rD : 0 < g2.rDen := hpt2.2.2.2.2.2
            have hq1_le : speedWeightCubeT ((g.tNum : ℝ) / (g.tDen : ℝ)) ≤ speedWeightCubeT t :=
              speedWeightCubeT_mono hgt.le
            have hCw_le : ((cNum : ℝ) / (cDen : ℝ)) ^ rppWCubeT t ≤ (g2.rNum : ℝ) / (g2.rDen : ℝ) :=
              (Real.rpow_le_rpow_of_exponent_le hC_ge1 (rppWCubeT_mono ht0.le hle2)).trans hpt2.2.2.2.1
            have ht_rpow : t ^ ((6 : ℝ) / (n : ℝ)) ≤ ((g2.tNum : ℝ) / (g2.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ)) :=
              Real.rpow_le_rpow ht0.le hle2 (by positivity)
            have hprod_le :
                ((cbNum : ℝ) / (cbDen : ℝ)) * t ^ ((6 : ℝ) / (n : ℝ)) * ((cNum : ℝ) / (cDen : ℝ)) ^ rppWCubeT t ≤
                  ((cbNum : ℝ) / (cbDen : ℝ)) * ((g2.tNum : ℝ) / (g2.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ)) *
                    ((g2.rNum : ℝ) / (g2.rDen : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left ht_rpow hcb_pos.le) hCw_le
                (Real.rpow_nonneg hC_pos.le _) (by positivity)
            have hmain_le :
                ((cbNum : ℝ) / (cbDen : ℝ)) * ((g2.tNum : ℝ) / (g2.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ)) *
                    ((g2.rNum : ℝ) / (g2.rDen : ℝ)) ≤ speedWeightCubeT ((g.tNum : ℝ) / (g.tDen : ℝ)) := by
              have hq1_pos : 0 < speedWeightCubeT ((g.tNum : ℝ) / (g.tDen : ℝ)) :=
                speedWeightCubeT_pos hpt1.1.le
              have hpow :
                  (((cbNum : ℝ) / (cbDen : ℝ)) * ((g2.tNum : ℝ) / (g2.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ)) *
                    ((g2.rNum : ℝ) / (g2.rDen : ℝ))) ^ n ≤
                  (speedWeightCubeT ((g.tNum : ℝ) / (g.tDen : ℝ))) ^ n := by
                rw [mul_pow, mul_pow,
                    ← Real.rpow_natCast (((g2.tNum : ℝ) / (g2.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ))) n,
                    ← Real.rpow_mul hpt2.1.le,
                    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
                    show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                have hq1_eq : speedWeightCubeT ((g.tNum : ℝ) / (g.tDen : ℝ)) =
                    ((3 * g.tDen + 2 * g.tNum : ℕ) : ℝ) / ((3 * g.tDen : ℕ) : ℝ) := by
                  unfold speedWeightCubeT
                  have htD_ne : (g.tDen : ℝ) ≠ 0 := by
                    intro h0; have := hpt1.1; rw [h0, div_zero] at this; linarith
                  push_cast; field_simp [htD_ne]
                rw [hq1_eq, div_pow, div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm,
                    div_le_div_iff₀ (by positivity) (by positivity)]
                have hcast :
                    ((cbNum ^ n * g2.tNum ^ 6 * g2.rNum ^ n * (3 * g.tDen) ^ n : ℕ) : ℝ) ≤
                    ((cbDen ^ n * g2.tDen ^ 6 * g2.rDen ^ n * (3 * g.tDen + 2 * g.tNum) ^ n : ℕ) : ℝ) := by
                  exact_mod_cast hstep
                have hL_eq : (cbNum : ℝ) ^ n * (g2.tNum : ℝ) ^ 6 * (g2.rNum : ℝ) ^ n * ((3 * g.tDen : ℕ) : ℝ) ^ n =
                    ((cbNum ^ n * g2.tNum ^ 6 * g2.rNum ^ n * (3 * g.tDen) ^ n : ℕ) : ℝ) := by push_cast; ring
                have hR_eq : ((3 * g.tDen + 2 * g.tNum : ℕ) : ℝ) ^ n *
                      ((cbDen : ℝ) ^ n * (g2.tDen : ℝ) ^ 6 * (g2.rDen : ℝ) ^ n) =
                    ((cbDen ^ n * g2.tDen ^ 6 * g2.rDen ^ n * (3 * g.tDen + 2 * g.tNum) ^ n : ℕ) : ℝ) := by push_cast; ring
                rw [hL_eq, hR_eq]; exact hcast
              exact le_of_pow_le_pow_left₀ hn.ne' hq1_pos.le hpow
            exact hprod_le.trans (hmain_le.trans hq1_le)
          · exact ih g2 (fun p hp => hps p (List.mem_cons_of_mem _ hp)) hch_rest (lt_of_not_ge hle2)
      by_cases hle0 : t ≤ (g0.tNum : ℝ) / (g0.tDen : ℝ)
      · have hpt0 := cubeGridPtPos_sound hcD hcGe (hpts g0 List.mem_cons_self)
        have hg0tD : 0 < g0.tDen := hpt0.2.2.2.2.1
        have hg0rD : 0 < g0.rDen := hpt0.2.2.2.2.2
        have hCw_le : ((cNum : ℝ) / (cDen : ℝ)) ^ rppWCubeT t ≤ (g0.rNum : ℝ) / (g0.rDen : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hC_ge1 (rppWCubeT_mono ht0.le hle0)).trans hpt0.2.2.2.1
        have ht_rpow : t ^ ((6 : ℝ) / (n : ℝ)) ≤ ((g0.tNum : ℝ) / (g0.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ)) :=
          Real.rpow_le_rpow ht0.le hle0 (by positivity)
        have hprod_le :
            ((cbNum : ℝ) / (cbDen : ℝ)) * t ^ ((6 : ℝ) / (n : ℝ)) * ((cNum : ℝ) / (cDen : ℝ)) ^ rppWCubeT t ≤
              ((cbNum : ℝ) / (cbDen : ℝ)) * ((g0.tNum : ℝ) / (g0.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ)) *
                ((g0.rNum : ℝ) / (g0.rDen : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht_rpow hcb_pos.le) hCw_le
            (Real.rpow_nonneg hC_pos.le _) (by positivity)
        have hle1 : ((cbNum : ℝ) / (cbDen : ℝ)) * ((g0.tNum : ℝ) / (g0.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ)) *
            ((g0.rNum : ℝ) / (g0.rDen : ℝ)) ≤ 1 := by
          have hpow : (((cbNum : ℝ) / (cbDen : ℝ)) * ((g0.tNum : ℝ) / (g0.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ)) *
              ((g0.rNum : ℝ) / (g0.rDen : ℝ))) ^ n ≤ (1 : ℝ) ^ n := by
            rw [one_pow, mul_pow, mul_pow,
                ← Real.rpow_natCast (((g0.tNum : ℝ) / (g0.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ))) n,
                ← Real.rpow_mul hpt0.1.le,
                div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
                show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm,
                div_le_one (by positivity)]
            have hcast : ((cbNum ^ n * g0.tNum ^ 6 * g0.rNum ^ n : ℕ) : ℝ) ≤
                ((cbDen ^ n * g0.tDen ^ 6 * g0.rDen ^ n : ℕ) : ℝ) := by exact_mod_cast hg0Ineq
            push_cast at hcast; linarith
          exact le_of_pow_le_pow_left₀ hn.ne' zero_le_one hpow
        exact hprod_le.trans (hle1.trans (one_le_speedWeightCubeT ht0.le))
      · exact hwalk g0 rest hpts hchain (lt_of_not_ge hle0)
    · have ht_rpow : t ^ ((6 : ℝ) / (n : ℝ)) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by positivity)
      have hw_le3 : rppWCubeT t ≤ 3 / 5 := (rppWCubeT_mono ht0.le ht1).trans_eq rppWCubeT_one
      have hCw_le : ((cNum : ℝ) / (cDen : ℝ)) ^ rppWCubeT t ≤ ((cNum : ℝ) / (cDen : ℝ)) ^ (3 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hC_ge1 hw_le3
      have hci_le : ((ciNum : ℝ) / (ciDen : ℝ)) * ((cNum : ℝ) / (cDen : ℝ)) ^ (3 / 5 : ℝ) ≤ 1 := by
        have hpow : (((ciNum : ℝ) / (ciDen : ℝ)) * ((cNum : ℝ) / (cDen : ℝ)) ^ (3 / 5 : ℝ)) ^ 5 ≤
            (1 : ℝ) ^ 5 := by
          rw [one_pow, mul_pow,
              ← Real.rpow_natCast (((cNum : ℝ) / (cDen : ℝ)) ^ (3 / 5 : ℝ)) 5,
              ← Real.rpow_mul hC_pos.le,
              show (3 / 5 : ℝ) * (5 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              div_pow, div_pow, div_mul_div_comm, div_le_one (by positivity)]
          have hcast : ((ciNum ^ 5 * cNum ^ 3 : ℕ) : ℝ) ≤ ((ciDen ^ 5 * cDen ^ 3 : ℕ) : ℝ) := by
            exact_mod_cast hciPow
          push_cast at hcast; linarith
        exact le_of_pow_le_pow_left₀ (by norm_num) zero_le_one hpow
      calc ((ciNum : ℝ) / (ciDen : ℝ)) * t ^ ((6 : ℝ) / (n : ℝ)) * ((cNum : ℝ) / (cDen : ℝ)) ^ rppWCubeT t
          ≤ ((ciNum : ℝ) / (ciDen : ℝ)) * 1 * ((cNum : ℝ) / (cDen : ℝ)) ^ (3 / 5 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ht_rpow hci_pos.le) hCw_le
              (Real.rpow_nonneg hC_pos.le _) (by positivity)
        _ = ((ciNum : ℝ) / (ciDen : ℝ)) * ((cNum : ℝ) / (cDen : ℝ)) ^ (3 / 5 : ℝ) := by ring
        _ ≤ 1 := hci_le

/-- Pointwise coordinate bounds for `λ < 0` (`checkBotGridOkCubeNeg`, `D = dNum / dDen ≥ 1`). -/
theorem botCoordCubeNeg_ge {n dNum dDen cbNum cbDen ciNum ciDen : ℕ} (hn : 0 < n)
    {grid : List CubeGridPt}
    (hgrid : checkBotGridOkCubeNeg n dNum dDen cbNum cbDen ciNum ciDen grid = true)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ((cbNum : ℝ) / (cbDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) ≤
        speedWeightCube u * ((dNum : ℝ) / (dDen : ℝ)) ^ rppWCube u ∧
    ((ciNum : ℝ) / (ciDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) ≤
        ((dNum : ℝ) / (dDen : ℝ)) ^ rppWCube u := by
  set t : ℝ := cbrtPos u
  have ht0 : 0 < t := cbrtPos_pos hu0
  have ht1 : t ≤ 1 := by
    calc t ≤ cbrtPos 1 := cbrtPos_mono hu1
      _ = 1 := cbrtPos_one
  rw [u_rpow_eq_cbrt_rpow hu0, rppWCube_eq_rppWCubeT hu0.le, speedWeightCube_eq_T_cbrt]
  change ((cbNum : ℝ) / (cbDen : ℝ)) * t ^ ((6 : ℝ) / (n : ℝ)) ≤
        speedWeightCubeT t * ((dNum : ℝ) / (dDen : ℝ)) ^ rppWCubeT t ∧
    ((ciNum : ℝ) / (ciDen : ℝ)) * t ^ ((6 : ℝ) / (n : ℝ)) ≤
        ((dNum : ℝ) / (dDen : ℝ)) ^ rppWCubeT t
  cases grid with
  | nil => simp [checkBotGridOkCubeNeg] at hgrid
  | cons g0 rest =>
    unfold checkBotGridOkCubeNeg at hgrid
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hgrid
    rcases hgrid with ⟨⟨⟨hdD, hdGe, hcbN, hcbD, hciN, hciD, hg0b, hg0i⟩, hpts⟩, hchain⟩
    have hD_ge1 : (1 : ℝ) ≤ (dNum : ℝ) / (dDen : ℝ) :=
      (one_le_div (Nat.cast_pos.mpr hdD)).mpr (by exact_mod_cast hdGe)
    have hD_pos : (0 : ℝ) < (dNum : ℝ) / (dDen : ℝ) := lt_of_lt_of_le one_pos hD_ge1
    have hcb_pos : (0 : ℝ) < (cbNum : ℝ) / (cbDen : ℝ) := by positivity
    have hci_pos : (0 : ℝ) < (ciNum : ℝ) / (ciDen : ℝ) := by positivity
    have hDw_ge1 : (1 : ℝ) ≤ ((dNum : ℝ) / (dDen : ℝ)) ^ rppWCubeT t :=
      Real.one_le_rpow hD_ge1 (rppWCubeT_nonneg ht0.le)
    have hwalk : ∀ (g : CubeGridPt) (l : List CubeGridPt),
        (∀ p ∈ g :: l, checkCubeGridPtNeg dNum dDen p = true) →
        checkCubeGridChainNeg n cbNum cbDen ciNum ciDen (g :: l) = true →
        (g.tNum : ℝ) / (g.tDen : ℝ) < t →
        ((cbNum : ℝ) / (cbDen : ℝ)) * t ^ ((6 : ℝ) / (n : ℝ)) ≤
          speedWeightCubeT t * ((dNum : ℝ) / (dDen : ℝ)) ^ rppWCubeT t ∧
        ((ciNum : ℝ) / (ciDen : ℝ)) * t ^ ((6 : ℝ) / (n : ℝ)) ≤
          ((dNum : ℝ) / (dDen : ℝ)) ^ rppWCubeT t := by
      intro g l
      induction l generalizing g with
      | nil =>
        intro hps hch hgt
        unfold checkCubeGridChainNeg at hch
        have heq : g.tNum = g.tDen := decide_eq_true_eq.mp hch
        have hpt := cubeGridPtNeg_sound hdD hdGe (hps g List.mem_cons_self)
        have htD_ne : (g.tDen : ℝ) ≠ 0 := by
          have := hpt.1; intro h0; rw [h0, div_zero] at this; linarith
        have ht1' : (g.tNum : ℝ) / (g.tDen : ℝ) = 1 := by rw [heq, div_self htD_ne]
        linarith
      | cons g2 rs ih =>
        intro hps hch hgt
        unfold checkCubeGridChainNeg at hch
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hch
        rcases hch with ⟨⟨_, hstepB, hstepI⟩, hch_rest⟩
        by_cases hle2 : t ≤ (g2.tNum : ℝ) / (g2.tDen : ℝ)
        · have hpt1 := cubeGridPtNeg_sound hdD hdGe (hps g List.mem_cons_self)
          have hpt2 := cubeGridPtNeg_sound hdD hdGe (hps g2 (List.mem_cons_of_mem _ List.mem_cons_self))
          have hgtD : 0 < g.tDen := hpt1.2.2.2.2.1
          have hgrD : 0 < g.rDen := hpt1.2.2.2.2.2
          have hg2tD : 0 < g2.tDen := hpt2.2.2.2.2.1
          have hq1_le : speedWeightCubeT ((g.tNum : ℝ) / (g.tDen : ℝ)) ≤ speedWeightCubeT t :=
            speedWeightCubeT_mono hgt.le
          have hr1_le : (g.rNum : ℝ) / (g.rDen : ℝ) ≤ ((dNum : ℝ) / (dDen : ℝ)) ^ rppWCubeT t :=
            hpt1.2.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le hD_ge1 (rppWCubeT_mono hpt1.1.le hgt.le))
          have ht_rpow : t ^ ((6 : ℝ) / (n : ℝ)) ≤ ((g2.tNum : ℝ) / (g2.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ)) :=
            Real.rpow_le_rpow ht0.le hle2 (by positivity)
          constructor
          · have hmainB :
                ((cbNum : ℝ) / (cbDen : ℝ)) * ((g2.tNum : ℝ) / (g2.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ)) ≤
                  speedWeightCubeT ((g.tNum : ℝ) / (g.tDen : ℝ)) * ((g.rNum : ℝ) / (g.rDen : ℝ)) := by
              have hq1_pos : 0 < speedWeightCubeT ((g.tNum : ℝ) / (g.tDen : ℝ)) :=
                speedWeightCubeT_pos hpt1.1.le
              have hpow :
                  (((cbNum : ℝ) / (cbDen : ℝ)) * ((g2.tNum : ℝ) / (g2.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ))) ^ n ≤
                  (speedWeightCubeT ((g.tNum : ℝ) / (g.tDen : ℝ)) * ((g.rNum : ℝ) / (g.rDen : ℝ))) ^ n := by
                rw [mul_pow, mul_pow,
                    ← Real.rpow_natCast (((g2.tNum : ℝ) / (g2.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ))) n,
                    ← Real.rpow_mul hpt2.1.le,
                    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
                    show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                have hq1_eq : speedWeightCubeT ((g.tNum : ℝ) / (g.tDen : ℝ)) =
                    ((3 * g.tDen + 2 * g.tNum : ℕ) : ℝ) / ((3 * g.tDen : ℕ) : ℝ) := by
                  unfold speedWeightCubeT
                  have htD_ne : (g.tDen : ℝ) ≠ 0 := by
                    intro h0; have := hpt1.1; rw [h0, div_zero] at this; linarith
                  push_cast; field_simp [htD_ne]
                rw [hq1_eq, div_pow, div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm,
                    div_le_div_iff₀ (by positivity) (by positivity)]
                have hcast :
                    ((cbNum ^ n * g2.tNum ^ 6 * g.rDen ^ n * (3 * g.tDen) ^ n : ℕ) : ℝ) ≤
                    ((cbDen ^ n * g2.tDen ^ 6 * g.rNum ^ n * (3 * g.tDen + 2 * g.tNum) ^ n : ℕ) : ℝ) := by
                  exact_mod_cast hstepB
                have hL_eq : (cbNum : ℝ) ^ n * (g2.tNum : ℝ) ^ 6 * (((3 * g.tDen : ℕ) : ℝ) ^ n * (g.rDen : ℝ) ^ n) =
                    ((cbNum ^ n * g2.tNum ^ 6 * g.rDen ^ n * (3 * g.tDen) ^ n : ℕ) : ℝ) := by push_cast; ring
                have hR_eq : ((3 * g.tDen + 2 * g.tNum : ℕ) : ℝ) ^ n * (g.rNum : ℝ) ^ n *
                      ((cbDen : ℝ) ^ n * (g2.tDen : ℝ) ^ 6) =
                    ((cbDen ^ n * g2.tDen ^ 6 * g.rNum ^ n * (3 * g.tDen + 2 * g.tNum) ^ n : ℕ) : ℝ) := by push_cast; ring
                rw [hL_eq, hR_eq]; exact hcast
              exact le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg hq1_pos.le hpt1.2.2.1.le) hpow
            exact (mul_le_mul_of_nonneg_left ht_rpow hcb_pos.le).trans
              (hmainB.trans (mul_le_mul hq1_le hr1_le hpt1.2.2.1.le (speedWeightCubeT_pos ht0.le).le))
          · have hmainI :
                ((ciNum : ℝ) / (ciDen : ℝ)) * ((g2.tNum : ℝ) / (g2.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ)) ≤
                  (g.rNum : ℝ) / (g.rDen : ℝ) := by
              have hpow :
                  (((ciNum : ℝ) / (ciDen : ℝ)) * ((g2.tNum : ℝ) / (g2.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ))) ^ n ≤
                  ((g.rNum : ℝ) / (g.rDen : ℝ)) ^ n := by
                rw [mul_pow,
                    ← Real.rpow_natCast (((g2.tNum : ℝ) / (g2.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ))) n,
                    ← Real.rpow_mul hpt2.1.le,
                    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
                    show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                    div_pow, div_pow, div_pow, div_mul_div_comm,
                    div_le_div_iff₀ (by positivity) (by positivity)]
                have hcast :
                    ((ciNum ^ n * g2.tNum ^ 6 * g.rDen ^ n : ℕ) : ℝ) ≤
                    ((ciDen ^ n * g2.tDen ^ 6 * g.rNum ^ n : ℕ) : ℝ) := by exact_mod_cast hstepI
                have hL_eq : (ciNum : ℝ) ^ n * (g2.tNum : ℝ) ^ 6 * (g.rDen : ℝ) ^ n =
                    ((ciNum ^ n * g2.tNum ^ 6 * g.rDen ^ n : ℕ) : ℝ) := by push_cast; ring
                have hR_eq : (g.rNum : ℝ) ^ n * ((ciDen : ℝ) ^ n * (g2.tDen : ℝ) ^ 6) =
                    ((ciDen ^ n * g2.tDen ^ 6 * g.rNum ^ n : ℕ) : ℝ) := by push_cast; ring
                rw [hL_eq, hR_eq]; exact hcast
              exact le_of_pow_le_pow_left₀ hn.ne' hpt1.2.2.1.le hpow
            exact (mul_le_mul_of_nonneg_left ht_rpow hci_pos.le).trans (hmainI.trans hr1_le)
        · exact ih g2 (fun p hp => hps p (List.mem_cons_of_mem _ hp)) hch_rest (lt_of_not_ge hle2)
    by_cases hle0 : t ≤ (g0.tNum : ℝ) / (g0.tDen : ℝ)
    · have hpt0 := cubeGridPtNeg_sound hdD hdGe (hpts g0 List.mem_cons_self)
      have hg0tD : 0 < g0.tDen := hpt0.2.2.2.2.1
      have ht_rpow : t ^ ((6 : ℝ) / (n : ℝ)) ≤ ((g0.tNum : ℝ) / (g0.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ)) :=
        Real.rpow_le_rpow ht0.le hle0 (by positivity)
      have hcb_le1 : ((cbNum : ℝ) / (cbDen : ℝ)) * ((g0.tNum : ℝ) / (g0.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ)) ≤ 1 := by
        have hpow : (((cbNum : ℝ) / (cbDen : ℝ)) * ((g0.tNum : ℝ) / (g0.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ))) ^ n ≤ (1 : ℝ) ^ n := by
          rw [one_pow, mul_pow,
              ← Real.rpow_natCast (((g0.tNum : ℝ) / (g0.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ))) n,
              ← Real.rpow_mul hpt0.1.le,
              div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
              show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              div_pow, div_pow, div_mul_div_comm, div_le_one (by positivity)]
          have hcast : ((cbNum ^ n * g0.tNum ^ 6 : ℕ) : ℝ) ≤ ((cbDen ^ n * g0.tDen ^ 6 : ℕ) : ℝ) := by
            exact_mod_cast hg0b
          push_cast at hcast; linarith
        exact le_of_pow_le_pow_left₀ hn.ne' zero_le_one hpow
      have hci_le1 : ((ciNum : ℝ) / (ciDen : ℝ)) * ((g0.tNum : ℝ) / (g0.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ)) ≤ 1 := by
        have hpow : (((ciNum : ℝ) / (ciDen : ℝ)) * ((g0.tNum : ℝ) / (g0.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ))) ^ n ≤ (1 : ℝ) ^ n := by
          rw [one_pow, mul_pow,
              ← Real.rpow_natCast (((g0.tNum : ℝ) / (g0.tDen : ℝ)) ^ ((6 : ℝ) / (n : ℝ))) n,
              ← Real.rpow_mul hpt0.1.le,
              div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
              show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              div_pow, div_pow, div_mul_div_comm, div_le_one (by positivity)]
          have hcast : ((ciNum ^ n * g0.tNum ^ 6 : ℕ) : ℝ) ≤ ((ciDen ^ n * g0.tDen ^ 6 : ℕ) : ℝ) := by
            exact_mod_cast hg0i
          push_cast at hcast; linarith
        exact le_of_pow_le_pow_left₀ hn.ne' zero_le_one hpow
      constructor
      · have hqD : (1 : ℝ) ≤ speedWeightCubeT t * ((dNum : ℝ) / (dDen : ℝ)) ^ rppWCubeT t := by
          have := one_le_speedWeightCubeT ht0.le; nlinarith
        exact (mul_le_mul_of_nonneg_left ht_rpow hcb_pos.le).trans (hcb_le1.trans hqD)
      · exact (mul_le_mul_of_nonneg_left ht_rpow hci_pos.le).trans (hci_le1.trans hDw_ge1)
    · exact hwalk g0 rest hpts hchain (lt_of_not_ge hle0)

private theorem fin_prod_split2 {n a b : ℕ} (hab : a + b = n) (f : Fin n → ℝ) :
    (∏ i : Fin n, f i) =
      (∏ i : Fin a, f ⟨i.1, by omega⟩) * (∏ j : Fin b, f ⟨a + j.1, by omega⟩) := by
  have heq : n = a + b := hab.symm
  have h1 : (∏ i : Fin n, f i) = ∏ k : Fin (a + b), f ⟨k.1, by omega⟩ :=
    Fintype.prod_equiv (finCongr heq) _ _ (fun i => by simp)
  rw [h1, Fin.prod_univ_add]; rfl

private theorem fin_prod_split_direct {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) (f : Fin n → ℝ) :
    (∏ i : Fin n, f i) =
      f ⟨0, by omega⟩ *
      (∏ i : Fin (r - 1), f ⟨1 + i.1, by omega⟩) *
      (∏ j : Fin (n - r), f ⟨r + j.1, by omega⟩) := by
  have h1 := fin_prod_split2 (a := r) (b := n - r) (by omega) f
  have h2 := fin_prod_split2 (a := 1) (b := r - 1) (by omega) (fun i : Fin r => f ⟨i.1, by omega⟩)
  simp only [Fin.prod_univ_one] at h2
  simpa [h2] using h1

private theorem fin_prod_split_schur {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) (f : Fin n → ℝ) :
    (∏ i : Fin n, f i) =
      f ⟨0, by omega⟩ *
      (∏ i : Fin r, f ⟨1 + i.1, by omega⟩) *
      (∏ j : Fin (n - 1 - r), f ⟨r + 1 + j.1, by omega⟩) := by
  have h1 := fin_prod_split2 (a := r + 1) (b := n - 1 - r) (by omega) f
  have h2 := fin_prod_split2 (a := 1) (b := r) (by omega) (fun i : Fin (r + 1) => f ⟨i.1, by omega⟩)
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

/-- **Direct-W `λ ≥ 0` Certificate Theorem (`direct_W_cube_pos_of_grid`):** -/
theorem direct_W_cube_pos_of_grid {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hrn : r < n)
    {W_lo H_val : ℚ} {cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen : ℕ}
    {grid : List CubeGridPt}
    (hgrid : checkBotGridOkCubePos n cNum cDen cbNum cbDen ciNum ciDen grid = true)
    (htail : checkDirectWCubePosTail n r W_lo H_val cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hWlo : (W_lo : ℝ) ≤ totalWCube u) :
    (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) ≤
      totalWCube u * ∏ j : Fin (n - r), speedWeightCube (u ⟨r + j.1, by omega⟩) := by
  have hgrid_pars : 0 < cDen ∧ cDen ≤ cNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen := by
    cases grid with
    | nil => simp [checkBotGridOkCubePos] at hgrid
    | cons g0 rest =>
      unfold checkBotGridOkCubePos at hgrid
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgrid
      exact ⟨hgrid.1.1.1, hgrid.1.1.2.1, hgrid.1.1.2.2.1, hgrid.1.1.2.2.2.1,
        hgrid.1.1.2.2.2.2.1, hgrid.1.1.2.2.2.2.2.1⟩
  rcases hgrid_pars with ⟨hcD, hcGe, hcbN, hcbD, hciN, hciD⟩
  unfold checkDirectWCubePosTail at htail
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
  rcases htail with ⟨⟨_, _, _, hWlo_3, hHpos, hHle⟩, hRlo_chk⟩
  set C : ℝ := (cNum : ℝ) / (cDen : ℝ)
  set cb : ℝ := (cbNum : ℝ) / (cbDen : ℝ)
  set ci : ℝ := (ciNum : ℝ) / (ciDen : ℝ)
  set R_lo : ℝ := (R_lo_num : ℝ) / (R_lo_den : ℝ)
  have hC_ge1 : 1 ≤ C := (one_le_div (Nat.cast_pos.mpr hcD)).mpr (by exact_mod_cast hcGe)
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos hC_ge1
  have hRlo_le : R_lo ≤ C ^ ((W_lo : ℝ) - 3 / 5) := by
    simpa [R_lo, C] using rat_le_rpow_of_nat hcD hcGe hRlo_chk
  have hC_mono : C ^ ((W_lo : ℝ) - 3 / 5) ≤ C ^ (totalWCube u - 3 / 5) :=
    Real.rpow_le_rpow_of_exponent_le hC_ge1 (by linarith)
  have hW_rest : totalWCube u - 3 / 5 =
      (∑ i : Fin (r - 1), rppWCube (u ⟨1 + i.1, by omega⟩)) +
      (∑ j : Fin (n - r), rppWCube (u ⟨r + j.1, by omega⟩)) := by
    have hs := fin_sum_split_direct hr hrn (fun i => rppWCube (u i))
    change (∑ i : Fin n, rppWCube (u i)) - 3 / 5 = _
    rw [hs, hu0, rppWCube_one]; ring
  have hpow_split : C ^ (totalWCube u - 3 / 5) =
      (∏ i : Fin (r - 1), C ^ rppWCube (u ⟨1 + i.1, by omega⟩)) *
      (∏ j : Fin (n - r), C ^ rppWCube (u ⟨r + j.1, by omega⟩)) := by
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
        (∏ i : Fin (r - 1), C ^ rppWCube (u ⟨1 + i.1, by omega⟩)) ≤ 1 := by
    have hpow : ci ^ (r - 1) = ∏ _i : Fin (r - 1), ci := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_one₀ (fun i _ => ?_) (fun i _ => ?_)
    · exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
        (Real.rpow_nonneg hC_pos.le _)
    · exact (botCoordCubePos_ge (by omega) hgrid (hu _).1 (hu _).2).2
  have hprod_out :
      cb ^ (n - r) * (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
        (∏ j : Fin (n - r), C ^ rppWCube (u ⟨r + j.1, by omega⟩)) ≤
      ∏ j : Fin (n - r), speedWeightCube (u ⟨r + j.1, by omega⟩) := by
    have hpow : cb ^ (n - r) = ∏ _j : Fin (n - r), cb := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
    · exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
        (Real.rpow_nonneg hC_pos.le _)
    · exact (botCoordCubePos_ge (by omega) hgrid (hu _).1 (hu _).2).1
  have hH_leR : (H_val : ℝ) ≤ (W_lo : ℝ) * R_lo * cb ^ (n - r) * ci ^ (r - 1) := by
    have hcast : ((H_val : ℚ) : ℝ) ≤
        ((W_lo * ((R_lo_num : ℚ) / (R_lo_den : ℚ)) * ((cbNum : ℚ) / (cbDen : ℚ)) ^ (n - r) *
          ((ciNum : ℚ) / (ciDen : ℚ)) ^ (r - 1) : ℚ) : ℝ) := Rat.cast_le.mpr hHle
    simpa [R_lo, cb, ci] using hcast
  have hWlo_pos : (0 : ℝ) < (W_lo : ℝ) := by
    have h3 : (((3 / 5 : ℚ) : ℚ) : ℝ) ≤ (W_lo : ℝ) := Rat.cast_le.mpr hWlo_3
    push_cast at h3; linarith
  have hRlo_pos : 0 < R_lo := by
    unfold checkRatLePowNat at hRlo_chk; simp only [decide_eq_true_eq] at hRlo_chk
    rcases hRlo_chk with ⟨hRN, hRD, _, _⟩
    dsimp [R_lo]; positivity
  have hprod_out_nn : 0 ≤ cb ^ (n - r) *
      (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
      (∏ j : Fin (n - r), C ^ rppWCube (u ⟨r + j.1, by omega⟩)) := by
    refine mul_nonneg (mul_nonneg (by positivity) ?_) ?_
    · exact Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hu _).1.le _
    · exact Finset.prod_nonneg fun j _ => Real.rpow_nonneg hC_pos.le _
  calc (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
      ≤ ((W_lo : ℝ) * R_lo * cb ^ (n - r) * ci ^ (r - 1)) *
          (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hH_leR (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ ≤ (totalWCube u * C ^ (totalWCube u - 3 / 5) * cb ^ (n - r) * ci ^ (r - 1)) *
          (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) := by
        have hWR : (W_lo : ℝ) * R_lo ≤ totalWCube u * C ^ (totalWCube u - 3 / 5) :=
          mul_le_mul hWlo (hRlo_le.trans hC_mono) hRlo_pos.le (by linarith)
        have h1 : (W_lo : ℝ) * R_lo * cb ^ (n - r) * ci ^ (r - 1) ≤
            totalWCube u * C ^ (totalWCube u - 3 / 5) * cb ^ (n - r) * ci ^ (r - 1) := by
          have : 0 ≤ cb ^ (n - r) * ci ^ (r - 1) := by positivity
          nlinarith
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ = totalWCube u *
          (ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
            (∏ i : Fin (r - 1), C ^ rppWCube (u ⟨1 + i.1, by omega⟩))) *
          (cb ^ (n - r) * (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
            (∏ j : Fin (n - r), C ^ rppWCube (u ⟨r + j.1, by omega⟩))) := by
        rw [hpow_split, hu_prod_split]; ring
    _ ≤ totalWCube u * 1 * ∏ j : Fin (n - r), speedWeightCube (u ⟨r + j.1, by omega⟩) := by
        have h1 : totalWCube u *
            (ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
              (∏ i : Fin (r - 1), C ^ rppWCube (u ⟨1 + i.1, by omega⟩))) ≤ totalWCube u * 1 :=
          mul_le_mul_of_nonneg_left hprod_in (by linarith)
        exact mul_le_mul h1 hprod_out hprod_out_nn (by linarith)
    _ = totalWCube u * ∏ j : Fin (n - r), speedWeightCube (u ⟨r + j.1, by omega⟩) := by ring

/-- **Direct-W `λ < 0` Certificate Theorem (`direct_W_cube_neg_of_grid`):** -/
theorem direct_W_cube_neg_of_grid {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hrn : r < n)
    {W_lo W_hi H_val : ℚ} {dNum dDen e_min_num e_min_den cbNum cbDen ciNum ciDen : ℕ}
    {grid : List CubeGridPt}
    (hgrid : checkBotGridOkCubeNeg n dNum dDen cbNum cbDen ciNum ciDen grid = true)
    (htail : checkDirectWCubeNegTail n r W_lo W_hi H_val dNum dDen e_min_num e_min_den cbNum cbDen ciNum ciDen = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hWlo : (W_lo : ℝ) ≤ totalWCube u) (hWhi : totalWCube u ≤ (W_hi : ℝ)) :
    (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) ≤
      totalWCube u * ∏ j : Fin (n - r), speedWeightCube (u ⟨r + j.1, by omega⟩) := by
  have hgrid_pars : 0 < dDen ∧ dDen ≤ dNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen := by
    cases grid with
    | nil => simp [checkBotGridOkCubeNeg] at hgrid
    | cons g0 rest =>
      unfold checkBotGridOkCubeNeg at hgrid
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgrid
      exact ⟨hgrid.1.1.1, hgrid.1.1.2.1, hgrid.1.1.2.2.1, hgrid.1.1.2.2.2.1,
        hgrid.1.1.2.2.2.2.1, hgrid.1.1.2.2.2.2.2.1⟩
  rcases hgrid_pars with ⟨hdD, hdGe, hcbN, hcbD, hciN, hciD⟩
  unfold checkDirectWCubeNegTail at htail
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
  rcases htail with ⟨⟨⟨_, _, _, hWlo_3, _, hHpos, hHle⟩, hElo⟩, hEhi⟩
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
    have h3 : (((3 / 5 : ℚ) : ℚ) : ℝ) ≤ (W_lo : ℝ) := Rat.cast_le.mpr hWlo_3
    push_cast at h3; linarith
  have h_lo_r : e_min ≤ (W_lo : ℝ) * D ^ (-((W_lo : ℝ) - 3 / 5)) := by
    simpa [e_min, D] using rat_le_w_mul_inv_rpow_of_nat hdD hdGe hElo
  have h_hi_r : e_min ≤ (W_hi : ℝ) * D ^ (-((W_hi : ℝ) - 3 / 5)) := by
    simpa [e_min, D] using rat_le_w_mul_inv_rpow_of_nat hdD hdGe hEhi
  have hE_conc : e_min ≤ totalWCube u * D ^ (-(totalWCube u - 3 / 5)) := by
    have hshift : ∀ x : ℝ, D ^ (-(x - 7 / 10)) = D ^ (-(x - 3 / 5)) * D ^ ((1 : ℝ) / 10) := fun x => by
      rw [← Real.rpow_add hD_pos]; congr 1; ring
    have hD10_pos : 0 < D ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hD_pos _
    have h_lo_7 : e_min * D ^ ((1 : ℝ) / 10) ≤ (W_lo : ℝ) * D ^ (-((W_lo : ℝ) - 7 / 10)) := by
      rw [hshift, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h_lo_r hD10_pos.le
    have h_hi_7 : e_min * D ^ ((1 : ℝ) / 10) ≤ (W_hi : ℝ) * D ^ (-((W_hi : ℝ) - 7 / 10)) := by
      rw [hshift, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h_hi_r hD10_pos.le
    have h7 := w_mul_inv_rpow_ge_min_endpoints hD_pos hWlo_pos hWlo hWhi (mul_pos he_pos hD10_pos) h_lo_7 h_hi_7
    rw [hshift, ← mul_assoc] at h7
    exact le_of_mul_le_mul_right h7 hD10_pos
  have hW_rest : totalWCube u - 3 / 5 =
      (∑ i : Fin (r - 1), rppWCube (u ⟨1 + i.1, by omega⟩)) +
      (∑ j : Fin (n - r), rppWCube (u ⟨r + j.1, by omega⟩)) := by
    have hs := fin_sum_split_direct hr hrn (fun i => rppWCube (u i))
    change (∑ i : Fin n, rppWCube (u i)) - 3 / 5 = _
    rw [hs, hu0, rppWCube_one]; ring
  have hDpow_split : D ^ (totalWCube u - 3 / 5) =
      (∏ i : Fin (r - 1), D ^ rppWCube (u ⟨1 + i.1, by omega⟩)) *
      (∏ j : Fin (n - r), D ^ rppWCube (u ⟨r + j.1, by omega⟩)) := by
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
        ∏ i : Fin (r - 1), D ^ rppWCube (u ⟨1 + i.1, by omega⟩) := by
    have hpow : ci ^ (r - 1) = ∏ _i : Fin (r - 1), ci := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
      (fun i _ => (botCoordCubeNeg_ge (by omega) hgrid (hu _).1 (hu _).2).2)
  have hprod_out :
      cb ^ (n - r) * (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) ≤
        (∏ j : Fin (n - r), speedWeightCube (u ⟨r + j.1, by omega⟩)) *
          (∏ j : Fin (n - r), D ^ rppWCube (u ⟨r + j.1, by omega⟩)) := by
    have hpow : cb ^ (n - r) = ∏ _j : Fin (n - r), cb := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
      (fun j _ => (botCoordCubeNeg_ge (by omega) hgrid (hu _).1 (hu _).2).1)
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
  have hDinv_mul : D ^ (-(totalWCube u - 3 / 5)) * D ^ (totalWCube u - 3 / 5) = 1 := by
    rw [← Real.rpow_add hD_pos]; simp
  calc (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
      ≤ (e_min * cb ^ (n - r) * ci ^ (r - 1)) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hH_leR (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ ≤ (totalWCube u * D ^ (-(totalWCube u - 3 / 5))) *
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
    _ ≤ (totalWCube u * D ^ (-(totalWCube u - 3 / 5))) *
          (∏ i : Fin (r - 1), D ^ rppWCube (u ⟨1 + i.1, by omega⟩)) *
          ((∏ j : Fin (n - r), speedWeightCube (u ⟨r + j.1, by omega⟩)) *
            (∏ j : Fin (n - r), D ^ rppWCube (u ⟨r + j.1, by omega⟩))) := by
        have h1 : (totalWCube u * D ^ (-(totalWCube u - 3 / 5))) *
            (ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) ≤
            (totalWCube u * D ^ (-(totalWCube u - 3 / 5))) *
              (∏ i : Fin (r - 1), D ^ rppWCube (u ⟨1 + i.1, by omega⟩)) :=
          mul_le_mul_of_nonneg_left hprod_in (mul_nonneg (by linarith) (Real.rpow_nonneg hD_pos.le _))
        exact mul_le_mul h1 hprod_out hprod_out_nn
          (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hD_pos.le _))
            (Finset.prod_nonneg fun i _ => Real.rpow_nonneg hD_pos.le _))
    _ = totalWCube u * (D ^ (-(totalWCube u - 3 / 5)) * D ^ (totalWCube u - 3 / 5)) *
          ∏ j : Fin (n - r), speedWeightCube (u ⟨r + j.1, by omega⟩) := by
        rw [hDpow_split]; ring
    _ = totalWCube u * ∏ j : Fin (n - r), speedWeightCube (u ⟨r + j.1, by omega⟩) := by
        rw [hDinv_mul, mul_one]

/-- Jensen lower bound on `∑ u_i²` from `W_lo ≤ totalWCube u` and `u 0 = 1`. -/
private theorem sum_sq_ge_jensen_cube {n : ℕ} (hn : 1 ≤ n) {t0 : ℚ} (ht0_nn : 0 ≤ t0)
    {W_lo : ℚ} {u : Fin n → ℝ} (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hWlo : (W_lo : ℝ) ≤ totalWCube u) :
    (1 + (jensenAlphaCubeQ t0 : ℝ) * ((W_lo : ℝ) - 3 / 5) -
      ((n - 1 : ℕ) : ℝ) * (jensenBetaCubeQ t0 : ℝ)) ≤ ∑ i : Fin n, u i ^ 2 := by
  have hα_eq : (jensenAlphaCubeQ t0 : ℝ) =
      6 * (1 + (2 / 3 : ℝ) * (t0 : ℝ)) ^ 2 / (6 + (10 / 3 : ℝ) * (t0 : ℝ)) := by
    unfold jensenAlphaCubeQ; push_cast; rfl
  have hβ_eq : (jensenBetaCubeQ t0 : ℝ) =
      (2 / 3 : ℝ) * (t0 : ℝ) ^ 7 / (6 + (10 / 3 : ℝ) * (t0 : ℝ)) := by
    unfold jensenBetaCubeQ; push_cast; rfl
  have hα_nn : 0 ≤ (jensenAlphaCubeQ t0 : ℝ) := by
    rw [hα_eq]; have : (0 : ℝ) ≤ (t0 : ℝ) := by exact_mod_cast ht0_nn
    positivity
  have hsplit_sq : ∑ i : Fin n, u i ^ 2 =
      1 + ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), u i ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => u i ^ 2) (Finset.mem_univ ⟨0, by omega⟩), hu0]
    norm_num
  have hsplit_W : totalWCube u - 3 / 5 =
      ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), rppWCube (u i) := by
    unfold totalWCube
    rw [← Finset.add_sum_erase Finset.univ (fun i => rppWCube (u i)) (Finset.mem_univ ⟨0, by omega⟩),
        hu0, rppWCube_one]
    ring
  have hcard : (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsum_tang :
      (jensenAlphaCubeQ t0 : ℝ) * (totalWCube u - 3 / 5) -
        ((n - 1 : ℕ) : ℝ) * (jensenBetaCubeQ t0 : ℝ) ≤
      ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), u i ^ 2 := by
    rw [hsplit_W, Finset.mul_sum]
    have hconst : ((n - 1 : ℕ) : ℝ) * (jensenBetaCubeQ t0 : ℝ) =
        ∑ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (jensenBetaCubeQ t0 : ℝ) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [hconst, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hα_eq, hβ_eq]
    exact sq_ge_jensen_tangent_cube (by exact_mod_cast ht0_nn) (hu i).1.le
  rw [hsplit_sq]
  have hmono : (jensenAlphaCubeQ t0 : ℝ) * ((W_lo : ℝ) - 3 / 5) ≤
      (jensenAlphaCubeQ t0 : ℝ) * (totalWCube u - 3 / 5) :=
    mul_le_mul_of_nonneg_left (by linarith) hα_nn
  linarith

/-- **Schur-W Jensen `λ ≥ 0` Certificate Theorem (`schur_W_jensen_cube_pos_of_grid`):** -/
theorem schur_W_jensen_cube_pos_of_grid {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hrn : r < n)
    {W_lo H_val : ℚ}
    {t0Num t0Den s2_lo_num s2_lo_den cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen : ℕ}
    {grid : List CubeGridPt}
    (hgrid : checkBotGridOkCubePos n cNum cDen cbNum cbDen ciNum ciDen grid = true)
    (htail : checkSchurWJensenCubePosTail n r W_lo H_val t0Num t0Den s2_lo_num s2_lo_den
      cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hWlo : (W_lo : ℝ) ≤ totalWCube u) :
    (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) ≤
      (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), speedWeightCube (u ⟨r + 1 + j.1, by omega⟩) := by
  have hgrid_pars : 0 < cDen ∧ cDen ≤ cNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen := by
    cases grid with
    | nil => simp [checkBotGridOkCubePos] at hgrid
    | cons g0 rest =>
      unfold checkBotGridOkCubePos at hgrid
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgrid
      exact ⟨hgrid.1.1.1, hgrid.1.1.2.1, hgrid.1.1.2.2.1, hgrid.1.1.2.2.2.1,
        hgrid.1.1.2.2.2.2.1, hgrid.1.1.2.2.2.2.2.1⟩
  rcases hgrid_pars with ⟨hcD, hcGe, hcbN, hcbD, hciN, hciD⟩
  unfold checkSchurWJensenCubePosTail at htail
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
  rcases htail with ⟨⟨_, _, _, _, _, ht0D, _, hs2N, hs2D, hs2_le, hHle⟩, hRlo_chk⟩
  set C : ℝ := (cNum : ℝ) / (cDen : ℝ)
  set cb : ℝ := (cbNum : ℝ) / (cbDen : ℝ)
  set ci : ℝ := (ciNum : ℝ) / (ciDen : ℝ)
  set R_lo : ℝ := (R_lo_num : ℝ) / (R_lo_den : ℝ)
  set s2_lo : ℝ := (s2_lo_num : ℝ) / (s2_lo_den : ℝ)
  set t0Q : ℚ := (t0Num : ℚ) / (t0Den : ℚ)
  have hC_ge1 : 1 ≤ C := (one_le_div (Nat.cast_pos.mpr hcD)).mpr (by exact_mod_cast hcGe)
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos hC_ge1
  have hs2_pos : 0 < s2_lo := by dsimp [s2_lo]; positivity
  have hRlo_pos : 0 < R_lo := by
    unfold checkRatLePowNat at hRlo_chk; simp only [decide_eq_true_eq] at hRlo_chk
    rcases hRlo_chk with ⟨hRN, hRD, _, _⟩
    dsimp [R_lo]; positivity
  have hs2_ge : s2_lo ≤ ∑ i : Fin n, u i ^ 2 := by
    have h1 := sum_sq_ge_jensen_cube (by omega) (show (0 : ℚ) ≤ t0Q by dsimp [t0Q]; positivity) hu0 hu hWlo
    have h2 : s2_lo ≤ 1 + (jensenAlphaCubeQ t0Q : ℝ) * ((W_lo : ℝ) - 3 / 5) -
        ((n - 1 : ℕ) : ℝ) * (jensenBetaCubeQ t0Q : ℝ) := by
      have hcast := Rat.cast_le (K := ℝ).mpr hs2_le
      simpa [s2_lo, t0Q] using hcast
    exact h2.trans h1
  have hRlo_le : R_lo ≤ C ^ (totalWCube u - 3 / 5) := by
    have h1 : R_lo ≤ C ^ ((W_lo : ℝ) - 3 / 5) := by
      simpa [R_lo, C] using rat_le_rpow_of_nat hcD hcGe hRlo_chk
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hC_ge1 (by linarith))
  have hW_rest : totalWCube u - 3 / 5 =
      (∑ i : Fin r, rppWCube (u ⟨1 + i.1, by omega⟩)) +
      (∑ j : Fin (n - 1 - r), rppWCube (u ⟨r + 1 + j.1, by omega⟩)) := by
    have hs := fin_sum_split_schur hr hrn (fun i => rppWCube (u i))
    change (∑ i : Fin n, rppWCube (u i)) - 3 / 5 = _
    rw [hs, hu0, rppWCube_one]; ring
  have hpow_split : C ^ (totalWCube u - 3 / 5) =
      (∏ i : Fin r, C ^ rppWCube (u ⟨1 + i.1, by omega⟩)) *
      (∏ j : Fin (n - 1 - r), C ^ rppWCube (u ⟨r + 1 + j.1, by omega⟩)) := by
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
        (∏ i : Fin r, C ^ rppWCube (u ⟨1 + i.1, by omega⟩)) ≤ 1 := by
    have hpow : ci ^ r = ∏ _i : Fin r, ci := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_one₀
      (fun i _ => mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
        (Real.rpow_nonneg hC_pos.le _))
      (fun i _ => (botCoordCubePos_ge (by omega) hgrid (hu _).1 (hu _).2).2)
  have hprod_out :
      cb ^ (n - 1 - r) * (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
        (∏ j : Fin (n - 1 - r), C ^ rppWCube (u ⟨r + 1 + j.1, by omega⟩)) ≤
      ∏ j : Fin (n - 1 - r), speedWeightCube (u ⟨r + 1 + j.1, by omega⟩) := by
    have hpow : cb ^ (n - 1 - r) = ∏ _j : Fin (n - 1 - r), cb := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀
      (fun j _ => mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
        (Real.rpow_nonneg hC_pos.le _))
      (fun j _ => (botCoordCubePos_ge (by omega) hgrid (hu _).1 (hu _).2).1)
  have hprod_out_nn : 0 ≤ cb ^ (n - 1 - r) *
      (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
      (∏ j : Fin (n - 1 - r), C ^ rppWCube (u ⟨r + 1 + j.1, by omega⟩)) :=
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
    _ ≤ ((∑ i : Fin n, u i ^ 2) * C ^ (totalWCube u - 3 / 5) * cb ^ (n - 1 - r) * ci ^ r) *
          (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) := by
        have hSR : s2_lo * R_lo ≤ (∑ i : Fin n, u i ^ 2) * C ^ (totalWCube u - 3 / 5) :=
          mul_le_mul hs2_ge hRlo_le hRlo_pos.le hS2_pos.le
        have h1 : s2_lo * R_lo * cb ^ (n - 1 - r) * ci ^ r ≤
            (∑ i : Fin n, u i ^ 2) * C ^ (totalWCube u - 3 / 5) * cb ^ (n - 1 - r) * ci ^ r := by
          have : 0 ≤ cb ^ (n - 1 - r) * ci ^ r := by positivity
          nlinarith
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ = (∑ i : Fin n, u i ^ 2) *
          (ci ^ r * (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
            (∏ i : Fin r, C ^ rppWCube (u ⟨1 + i.1, by omega⟩))) *
          (cb ^ (n - 1 - r) * (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
            (∏ j : Fin (n - 1 - r), C ^ rppWCube (u ⟨r + 1 + j.1, by omega⟩))) := by
        rw [hpow_split, hu_prod_split]; ring
    _ ≤ (∑ i : Fin n, u i ^ 2) * 1 * ∏ j : Fin (n - 1 - r), speedWeightCube (u ⟨r + 1 + j.1, by omega⟩) := by
        have h1 : (∑ i : Fin n, u i ^ 2) *
            (ci ^ r * (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
              (∏ i : Fin r, C ^ rppWCube (u ⟨1 + i.1, by omega⟩))) ≤ (∑ i : Fin n, u i ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hprod_in hS2_pos.le
        exact mul_le_mul h1 hprod_out hprod_out_nn (mul_nonneg hS2_pos.le zero_le_one)
    _ = (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), speedWeightCube (u ⟨r + 1 + j.1, by omega⟩) := by ring

/-- **Schur-W Jensen `λ < 0` Certificate Theorem (`schur_W_jensen_cube_neg_of_grid`):** -/
theorem schur_W_jensen_cube_neg_of_grid {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hrn : r < n)
    {W_lo W_hi H_val : ℚ}
    {t0Num t0Den s2_lo_num s2_lo_den dNum dDen R_hi_num R_hi_den cbNum cbDen ciNum ciDen : ℕ}
    {grid : List CubeGridPt}
    (hgrid : checkBotGridOkCubeNeg n dNum dDen cbNum cbDen ciNum ciDen grid = true)
    (htail : checkSchurWJensenCubeNegTail n r W_lo W_hi H_val t0Num t0Den s2_lo_num s2_lo_den
      dNum dDen R_hi_num R_hi_den cbNum cbDen ciNum ciDen = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hWlo : (W_lo : ℝ) ≤ totalWCube u) (hWhi : totalWCube u ≤ (W_hi : ℝ)) :
    (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) ≤
      (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), speedWeightCube (u ⟨r + 1 + j.1, by omega⟩) := by
  have hgrid_pars : 0 < dDen ∧ dDen ≤ dNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen := by
    cases grid with
    | nil => simp [checkBotGridOkCubeNeg] at hgrid
    | cons g0 rest =>
      unfold checkBotGridOkCubeNeg at hgrid
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgrid
      exact ⟨hgrid.1.1.1, hgrid.1.1.2.1, hgrid.1.1.2.2.1, hgrid.1.1.2.2.2.1,
        hgrid.1.1.2.2.2.2.1, hgrid.1.1.2.2.2.2.2.1⟩
  rcases hgrid_pars with ⟨hdD, hdGe, hcbN, hcbD, hciN, hciD⟩
  unfold checkSchurWJensenCubeNegTail at htail
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
  rcases htail with ⟨⟨_, _, _, _, _, _, ht0D, _, hs2N, hs2D, hs2_le, hHle⟩, hRhi_chk⟩
  set D : ℝ := (dNum : ℝ) / (dDen : ℝ)
  set cb : ℝ := (cbNum : ℝ) / (cbDen : ℝ)
  set ci : ℝ := (ciNum : ℝ) / (ciDen : ℝ)
  set R_hi : ℝ := (R_hi_num : ℝ) / (R_hi_den : ℝ)
  set s2_lo : ℝ := (s2_lo_num : ℝ) / (s2_lo_den : ℝ)
  set t0Q : ℚ := (t0Num : ℚ) / (t0Den : ℚ)
  have hD_ge1 : 1 ≤ D := (one_le_div (Nat.cast_pos.mpr hdD)).mpr (by exact_mod_cast hdGe)
  have hD_pos : 0 < D := lt_of_lt_of_le one_pos hD_ge1
  have hs2_pos : 0 < s2_lo := by dsimp [s2_lo]; positivity
  have hRhi_pos : 0 < R_hi := by
    unfold checkRatLeWDivPowNat at hRhi_chk; simp only [decide_eq_true_eq] at hRhi_chk
    rcases hRhi_chk with ⟨hRN, hRD, _, _, _⟩
    dsimp [R_hi]; positivity
  have hs2_ge : s2_lo ≤ ∑ i : Fin n, u i ^ 2 := by
    have h1 := sum_sq_ge_jensen_cube (by omega) (show (0 : ℚ) ≤ t0Q by dsimp [t0Q]; positivity) hu0 hu hWlo
    have h2 : s2_lo ≤ 1 + (jensenAlphaCubeQ t0Q : ℝ) * ((W_lo : ℝ) - 3 / 5) -
        ((n - 1 : ℕ) : ℝ) * (jensenBetaCubeQ t0Q : ℝ) := by
      have hcast := Rat.cast_le (K := ℝ).mpr hs2_le
      simpa [s2_lo, t0Q] using hcast
    exact h2.trans h1
  have hRhi_le : R_hi ≤ D ^ (-(totalWCube u - 3 / 5)) := by
    have h1 : R_hi ≤ D ^ (-((W_hi : ℝ) - 3 / 5)) := by
      simpa [R_hi, D] using rat_le_w_mul_inv_rpow_of_nat hdD hdGe hRhi_chk
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hD_ge1 (by linarith))
  have hW_rest : totalWCube u - 3 / 5 =
      (∑ i : Fin r, rppWCube (u ⟨1 + i.1, by omega⟩)) +
      (∑ j : Fin (n - 1 - r), rppWCube (u ⟨r + 1 + j.1, by omega⟩)) := by
    have hs := fin_sum_split_schur hr hrn (fun i => rppWCube (u i))
    change (∑ i : Fin n, rppWCube (u i)) - 3 / 5 = _
    rw [hs, hu0, rppWCube_one]; ring
  have hDpow_split : D ^ (totalWCube u - 3 / 5) =
      (∏ i : Fin r, D ^ rppWCube (u ⟨1 + i.1, by omega⟩)) *
      (∏ j : Fin (n - 1 - r), D ^ rppWCube (u ⟨r + 1 + j.1, by omega⟩)) := by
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
        ∏ i : Fin r, D ^ rppWCube (u ⟨1 + i.1, by omega⟩) := by
    have hpow : ci ^ r = ∏ _i : Fin r, ci := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
      (fun i _ => (botCoordCubeNeg_ge (by omega) hgrid (hu _).1 (hu _).2).2)
  have hprod_out :
      cb ^ (n - 1 - r) * (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) ≤
        (∏ j : Fin (n - 1 - r), speedWeightCube (u ⟨r + 1 + j.1, by omega⟩)) *
          (∏ j : Fin (n - 1 - r), D ^ rppWCube (u ⟨r + 1 + j.1, by omega⟩)) := by
    have hpow : cb ^ (n - 1 - r) = ∏ _j : Fin (n - 1 - r), cb := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
      (fun j _ => (botCoordCubeNeg_ge (by omega) hgrid (hu _).1 (hu _).2).1)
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
  have hDinv_mul : D ^ (-(totalWCube u - 3 / 5)) * D ^ (totalWCube u - 3 / 5) = 1 := by
    rw [← Real.rpow_add hD_pos]; simp
  calc (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
      ≤ (s2_lo * R_hi * cb ^ (n - 1 - r) * ci ^ r) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hH_leR (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ ≤ ((∑ i : Fin n, u i ^ 2) * D ^ (-(totalWCube u - 3 / 5))) *
          (ci ^ r * (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) *
          (cb ^ (n - 1 - r) * (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) := by
        rw [hu_prod_split]
        have hSR : s2_lo * R_hi ≤ (∑ i : Fin n, u i ^ 2) * D ^ (-(totalWCube u - 3 / 5)) :=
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
    _ ≤ ((∑ i : Fin n, u i ^ 2) * D ^ (-(totalWCube u - 3 / 5))) *
          (∏ i : Fin r, D ^ rppWCube (u ⟨1 + i.1, by omega⟩)) *
          ((∏ j : Fin (n - 1 - r), speedWeightCube (u ⟨r + 1 + j.1, by omega⟩)) *
            (∏ j : Fin (n - 1 - r), D ^ rppWCube (u ⟨r + 1 + j.1, by omega⟩))) := by
        have h1 := mul_le_mul_of_nonneg_left hprod_in
          (mul_nonneg hS2_pos.le (Real.rpow_nonneg hD_pos.le (-(totalWCube u - 3 / 5))))
        exact mul_le_mul h1 hprod_out hprod_out_nn
          (mul_nonneg (mul_nonneg hS2_pos.le (Real.rpow_nonneg hD_pos.le (-(totalWCube u - 3 / 5))))
            (Finset.prod_nonneg fun i _ => Real.rpow_nonneg hD_pos.le _))
    _ = (∑ i : Fin n, u i ^ 2) * (D ^ (-(totalWCube u - 3 / 5)) * D ^ (totalWCube u - 3 / 5)) *
          ∏ j : Fin (n - 1 - r), speedWeightCube (u ⟨r + 1 + j.1, by omega⟩) := by
        rw [hDpow_split]; ring
    _ = (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), speedWeightCube (u ⟨r + 1 + j.1, by omega⟩) := by
        rw [hDinv_mul, mul_one]

/-- **`Mix(.60, 1/3)` Direct-W `SectionBoundHoldsHkz3` Bridge:**
Connects `projected_covol_sq_eq_bordered`, `one_le_dual_gram_mul_tail_prod`, `det_gram_weighted_le`,
`Hkz3Pooling` (`3 t_i ≤ 4 t_{i+1}` and `t_i² ≤ 2 t_{i+1} t_{i+2}`), and a `Mix(.60, 1/3)` `DirectW`
shape bound directly into `GenumCapsExtra.SectionBoundHoldsHkz3 v r m X tSum`. -/
theorem sectionBoundHoldsHkz3_of_projected_covol_directWCube {n r m : ℕ} (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (ht_hkz3 : ∀ (i : Fin m) (h : i.val + 2 < m),
      (wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, by omega⟩))
    (tSum : Fin m → ℝ)
    (htSum : ∀ j : Fin m,
      tSum j ≤ ∑ i ∈ Finset.Iic j,
        wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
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
        totalWCube u' * ∏ j : Fin (n - r), speedWeightCube (u' ⟨r + j.1, by omega⟩))
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Aᵀ).det ≤ D_cell) :
    SectionBoundHoldsHkz3 v r m X tSum := by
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
  let q_orig : Fin n → ℝ := fun k => speedWeightCube (u_orig k)
  let u : Fin n → ℝ := fun i => u_orig (σ i)
  let q : Fin n → ℝ := fun i => speedWeightCube (u i)
  have hu0 : u i0 = 1 := by dsimp only [u, u_orig]; rw [hv_max_eq]; exact div_self hM_pos.ne'
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv (σ i))) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax (σ i)))⟩
  have hu_anti : Antitone u := fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hσ_anti i j hij)) hM_pos.le
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i => speedWeightCube_pos (u i)
  have hq_orig_pos : ∀ k : Fin n, 0 < q_orig k := fun k => speedWeightCube_pos (u_orig k)
  have hq_anti : ∀ i j : Fin n, i ≤ j → q j ≤ q i := fun i j hij =>
    speedWeightCube_mono (hu_anti hij)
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
    fin_prod_split2 (a := r) (b := n - r) (by omega) q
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
  have hW_perm : totalWCube u = ∑ k : Fin n, u_orig k ^ 2 / q_orig k := by
    unfold totalWCube rppWCube; exact Equiv.sum_comp σ (fun k => u_orig k ^ 2 / q_orig k)
  have hH_cert := hH_directW u hu0 hu_bounds hu_anti
  have hq_tail_nn : 0 ≤ totalWCube u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ :=
    mul_nonneg (Finset.sum_nonneg fun i _ => rppWCube_nonneg (u i))
      (Finset.prod_nonneg fun j _ => (hq_pos _).le)
  have hmain :
      H_directW * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
    rw [← hu_perm_prod]
    calc H_directW * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
        ≤ totalWCube u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ := hH_cert
      _ ≤ (totalWCube u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩) *
            (Qmax * D_cell * ∏ l : Fin r, t_tail l) := le_mul_of_one_le_right hq_tail_nn h1_le_QDt
      _ = D_cell * ((Qmax * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩) * totalWCube u *
            ∏ l : Fin r, t_tail l) := by ring
      _ = D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) := by rw [← hq_prod_split, hq_perm_prod, hW_perm]
  have hcov := projected_covol_sq_eq_bordered hn q_orig hq_orig_pos (fun k => (v k : ℝ)) z hdet bStar horth hgs
  have hprod_split : (∏ i : Fin (n - 1), wNormSq q_orig (bStar i)) =
      (∏ i : Fin m, wNormSq q_orig (bStar ⟨i.1, by omega⟩)) * (∏ l : Fin r, t_tail l) :=
    fin_prod_split2 (a := m) (b := r) (by omega) (fun i : Fin (n - 1) => wNormSq q_orig (bStar i))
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
      have hsub : 0 ≤ (∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * ∏ l : Fin r, t_tail l :=
        mul_nonneg (mul_nonneg (Finset.prod_nonneg fun k _ => (hq_orig_pos k).le)
          (Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hq_orig_pos k).le)) htail_pos.le
      have : twoR_sq * (D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l)) =
          (twoR_sq * D_cell) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hX_le hsub
    exact h1.trans h2
  have hcovol :
      (∏ k : Fin n, (v k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
        (X : ℝ) * 1 / (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, wNormSq q_orig (bStar ⟨i.1, by omega⟩)) := by
    have ht_head_pos : 0 < ∏ i : Fin m, wNormSq q_orig (bStar ⟨i.1, by omega⟩) :=
      Finset.prod_pos fun i _ => hb_pos ⟨i.1, by omega⟩
    have hden_pos : 0 < 4 * (n : ℝ) ^ 2 * ∏ i : Fin m, wNormSq q_orig (bStar ⟨i.1, by omega⟩) := by positivity
    rw [le_div_iff₀ hden_pos, mul_one, hv_prod_eq]
    have hcov' :
        M ^ 2 * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * ∏ l : Fin r, t_tail l) *
          (∏ i : Fin m, wNormSq q_orig (bStar ⟨i.1, by omega⟩)) = 1 := by
      have h1 : (∏ i : Fin (n - 1), wNormSq q_orig (bStar i)) * (wNormSq q_orig (fun k => (v k : ℝ)) *
          ∏ k : Fin n, q_orig k) = 1 := by
        linarith [hcov]
      rw [hprod_split, hw_v_eq] at h1
      linarith
    have hmul_b := mul_le_mul_of_nonneg_left hbound (sq_nonneg M)
    have hmul_c := mul_le_mul_of_nonneg_right hmul_b ht_head_pos.le
    calc M ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) *
            (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, wNormSq q_orig (bStar ⟨i.1, by omega⟩))
        = M ^ 2 * (4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))) *
            (∏ i : Fin m, wNormSq q_orig (bStar ⟨i.1, by omega⟩)) := by ring
      _ ≤ M ^ 2 * ((X : ℝ) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l)) * (∏ i : Fin m, wNormSq q_orig (bStar ⟨i.1, by omega⟩)) := hmul_c
      _ = (X : ℝ) * (M ^ 2 * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) * (∏ i : Fin m, wNormSq q_orig (bStar ⟨i.1, by omega⟩))) := by ring
      _ = (X : ℝ) := by rw [hcov', mul_one]
  exact sectionBoundHoldsHkz3_of_covol hn hmr v hv
    (fun i : Fin m => wNormSq q_orig (bStar ⟨i.1, by omega⟩))
    (fun i => hb_pos ⟨i.1, by omega⟩) ht_kz ht_hkz3 tSum htSum hX_pos (by linarith) hcovol

end TwoSidedSchurWCube

/-! ## §4  `Q_max = 5/3` Cell-Coupled `Dmax`, `PddWaste`, `checkWCoverCube` & Stacked `HKZ-3` Closure -/

section Stage2ClosureCube

/-- Generalized `Q_max = 5/3` rank prefactor `rankPrefPowNCube` (replacing `10/7` with `5/3`). -/
def rankPrefPowNCube (n k : ℕ) (Mn : ℚ) (isSharp : Bool) (r : ℕ) (lam : ℚ) : ℚ :=
  let e : ℕ := n - k
  let qMax : ℚ := 5 / 3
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

/-- Max of `rankPrefPowNCube` over a cell-table `(r, lam)` list. -/
def maxCellPrefPowNCube (n k : ℕ) (Mn : ℚ) (isSharp : Bool) (lamList : List (ℕ × ℚ)) : ℚ :=
  lamList.foldl (fun acc p => max acc (rankPrefPowNCube n k Mn isSharp p.1 p.2)) 0

/-- Cube-root metric (`Q_max = 5/3`) unconditional `T3w` check. -/
def t3wOkCubeQ (Q n j k a : ℕ) : Bool :=
  if k ≥ n then false
  else
    let d := Staged.denQ Q n j a
    if d ≤ 2 then false
    else
      let r := Staged.RqQ Q n j a
      let rhs : ℚ := 1 / ((k : ℚ) + 1) - 1 / ((n : ℚ) + 1)
      decide ((5 / 3 : ℚ) * r ^ 2 ≤ rhs ^ 2)

/-- Cube-root metric (`Q_max = 5/3`) cell-coupled `DmaxWitness` checker (`σ = a / Q`). -/
def checkDmaxWitnessCellSharpCube (n j k Dmax : ℕ) (Mn Fj etaSq B_tgt : ℚ)
    (lamList : List (ℕ × ℚ)) (uCert : RatLogCert) : Bool :=
  if !(1 ≤ j && 1 ≤ k && k < n && 1 ≤ Dmax && 0 < Fj && 0 < etaSq && 0 < Mn) then false
  else if Mn * (5 / 3 : ℚ) > 1 || lamList.isEmpty then false
  else
    let qMax : ℚ := 5 / 3
    let th2 : ℚ := qMax ^ j * (Fj / (j : ℚ)) ^ j / etaSq
    let d2th2 : ℚ := ((Dmax : ℚ) ^ 2) * th2
    if d2th2 ≥ 1 then false
    else
      let isSharp : Bool := decide (d2th2 < 1 / (n : ℚ))
      let inner : ℚ := ((n - k : ℕ) : ℚ) * d2th2 / ((k : ℚ) * (1 - d2th2))
      let pref : ℚ := maxCellPrefPowNCube n k Mn isSharp lamList
      if pref ≤ 0 || inner ≤ 0 then false
      else
        let xU : ℚ := pref * inner ^ k
        Staged.checkRatLogCert 1 xU B_tgt uCert

/-- General-shift (`σ = a / Q`) `DmaxWitness` row checker for `q_cube` (`Q_max = 5/3`). -/
def checkDmaxWitnessCellRowCubeQ (Q_den n : ℕ) (tab : List ℕ) (Mn B_tgt : ℚ)
    (lamList : List (ℕ × ℚ)) (w : GcdShiftGen.DmaxWitness) : Bool :=
  decide (n - w.k < tab.length ∧ w.Dmax = tab.getD (n - w.k) 1 ∧
    w.F = Staged.flagFdeltaQ Q_den n w.j w.a ∧ w.etaSq = 1) &&
  checkDmaxWitnessCellSharpCube n w.j w.k w.Dmax Mn w.F w.etaSq B_tgt lamList w.uCert

/-- Cube-root metric (`Q_max = 5/3`) cell-coupled PDD-sharp PD witness checker (`σ = a / Q`). -/
def checkPddWitnessRowCubeQ (Q_den n : ℕ) (B0 Mn : ℚ) (lamList : List (ℕ × ℚ))
    (N_Q : ℕ) (facs : List (ℕ × ℕ)) (w : PddWitnessLin) : Bool :=
  let Fj := Staged.flagFdeltaQ Q_den n w.j w.a
  if !(1 ≤ w.j && 2 ≤ w.k && w.k < n && 0 < Fj && 0 < Mn && 0 < w.Gp) then false
  else if Mn * (5 / 3 : ℚ) > 1 || lamList.isEmpty then false
  else
    let qMax : ℚ := 5 / 3
    let th2 : ℚ := qMax ^ w.j * (Fj / (w.j : ℚ)) ^ w.j
    let gp2th2 : ℚ := w.Gp ^ 2 * th2
    if gp2th2 ≥ 1 then false
    else
      let isSharp : Bool := decide (gp2th2 < 1 / (n : ℚ))
      let inner : ℚ := ((n - w.k : ℕ) : ℚ) * gp2th2 / ((w.k : ℚ) * (1 - gp2th2))
      let pref : ℚ := maxCellPrefPowNCube n w.k Mn isSharp lamList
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

/-- `Mix(.60, 1/3)` cell-coupled fallback AM-GM inequality (`Q_max = 5/3`). -/
theorem prod_u_sq_div_q_W_le_cell_amgm_cube {n k r : ℕ} (u : Fin n → ℝ)
    (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (k₀ : Fin n) (_hk₀ : u k₀ = 1)
    (C J : Finset (Fin n)) (hk_eq : C.card = k) (hr_eq : J.card = r)
    (hk : 0 < k) (hkn : k < n) {ρ_hi : ℝ}
    (hρ_le : classWeightShareCube u C ≤ ρ_hi) (hρ_lt : ρ_hi < 1) :
    let q : Fin n → ℝ := fun i => speedWeightCube (u i)
    let W : ℝ := totalWCube u
    let e : ℕ := n - k
    (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) ≤
      ((5 / 3 : ℝ) ^ r / (e : ℝ) ^ n) * (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k := by
  intro q W e
  have hC_pos : 0 < C.card := hk_eq ▸ hk
  rcases Finset.card_pos.mp hC_pos with ⟨iC, hiC⟩
  have hCc_card : Cᶜ.card = e := by rw [Finset.card_compl, Fintype.card_fin, hk_eq]
  have hCc_pos : 0 < Cᶜ.card := by rw [hCc_card]; dsimp [e]; omega
  rcases Finset.card_pos.mp hCc_pos with ⟨iCc, hiCc⟩
  have hq_ge1 : ∀ i, 1 ≤ q i := fun i => one_le_speedWeightCube (u i)
  have hq_leQ : ∀ i, q i ≤ 5 / 3 := fun i => speedWeightCube_le_qMax (hu i).2
  have hq_pos : ∀ i, 0 < q i := fun i => speedWeightCube_pos (u i)
  let w : Fin n → ℝ := fun i => rppWCube (u i)
  have hw_pos : ∀ i, 0 < w i := fun i => rppWCube_pos (hu i).1
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ => hw_pos i) ⟨k₀, Finset.mem_univ k₀⟩
  set ρ_C : ℝ := classWeightShareCube u C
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
  have hqJ_le : ∏ j ∈ J, q j ≤ (5 / 3 : ℝ) ^ r := by
    rw [← hr_eq]
    calc ∏ j ∈ J, q j ≤ ∏ _j ∈ J, (5 / 3 : ℝ) :=
          Finset.prod_le_prod₀ (fun j _ => (hq_pos j).le) (fun j _ => hq_leQ j)
      _ = (5 / 3 : ℝ) ^ J.card := Finset.prod_const _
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
  have hnum_le_w : (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, rOut i) ≤ (5 / 3 : ℝ) ^ r * ∏ i : Fin n, w i := by
    have h1 : ∏ i ∈ J, (u i) ^ 2 ≤ (5 / 3 : ℝ) ^ r * ∏ i ∈ J, w i := by
      have ha : ∏ i ∈ J, (u i) ^ 2 = ∏ i ∈ J, (q i * w i) :=
        Finset.prod_congr rfl fun i _ => by
          change (u i) ^ 2 = speedWeightCube (u i) * ((u i) ^ 2 / speedWeightCube (u i))
          exact (mul_div_cancel₀ ((u i) ^ 2) (hq_pos i).ne').symm
      rw [ha, Finset.prod_mul_distrib]
      exact mul_le_mul_of_nonneg_right hqJ_le (Finset.prod_nonneg fun i _ => (hw_pos i).le)
    have h2 : ∏ i ∈ Jᶜ, rOut i ≤ ∏ i ∈ Jᶜ, w i := by
      refine Finset.prod_le_prod₀ (fun i _ => div_nonneg (sq_nonneg _) (pow_pos (hq_pos i) n).le) fun i _ => ?_
      dsimp [rOut, w, rppWCube, q]
      have hqn1 : 1 ≤ (q i) ^ (n - 1) := one_le_pow₀ (hq_ge1 i)
      have hsp : (q i) ^ n = q i * (q i) ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      rw [hsp, ← div_div]
      exact div_le_self (div_pos (sq_pos_of_pos (hu i).1) (hq_pos i)).le hqn1
    calc (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, rOut i)
        ≤ ((5 / 3 : ℝ) ^ r * ∏ i ∈ J, w i) * ∏ i ∈ Jᶜ, w i :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => div_nonneg (sq_nonneg _) (pow_pos (hq_pos i) n).le)
            (mul_nonneg (pow_nonneg (by norm_num) r) (Finset.prod_nonneg fun i _ => (hw_pos i).le))
      _ = (5 / 3 : ℝ) ^ r * ((∏ i ∈ Jᶜ, w i) * ∏ i ∈ J, w i) := by ring
      _ = (5 / 3 : ℝ) ^ r * ∏ i : Fin n, w i := by rw [(Finset.prod_compl_mul_prod J w).symm]
  have he_pos : (0 : ℝ) < (e : ℝ) := by dsimp [e]; exact Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1ρ_pos : 0 < 1 - ρ_C := sub_pos.mpr hρC_lt1
  have h1ρhi_pos : 0 < 1 - ρ_hi := sub_pos.mpr hρ_lt
  have he_pow_add : (e : ℝ) ^ n = (e : ℝ) ^ e * (e : ℝ) ^ k := by rw [← pow_add]; congr 1; dsimp [e]; omega
  have hW_pow_add : W ^ n = W ^ e * W ^ k := by rw [← pow_add]; congr 1; dsimp [e]; omega
  have hstep1 :
      ((∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, rOut i)) / W ^ n ≤
        ((5 / 3 : ℝ) ^ r * (((1 - ρ_C) * W / (e : ℝ)) ^ e * (ρ_C * W / (k : ℝ)) ^ k)) / W ^ n :=
    div_le_div_of_nonneg_right
      (hnum_le_w.trans (mul_le_mul_of_nonneg_left hw_prod_le (pow_nonneg (by norm_num) r)))
      (pow_pos hW_pos n).le
  have hstep2 :
      ((5 / 3 : ℝ) ^ r * (((1 - ρ_C) * W / (e : ℝ)) ^ e * (ρ_C * W / (k : ℝ)) ^ k)) / W ^ n =
        ((5 / 3 : ℝ) ^ r / (e : ℝ) ^ n) * ((1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k) := by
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

/-! ### `W`-Cover Checker (`[3/5, 3n/5]`) & End-to-End `LonelyRunnerPosInt` Closure -/

/-- Auxiliary chain check for `checkWCoverCube`: intervals chain and reach `≥ 3n / 5`. -/
def checkWCoverCubeAux (n : ℕ) (prevHi : ℚ) : List (ℚ × ℚ) → Bool
  | [] => decide ((3 : ℚ) * (n : ℚ) / 5 ≤ prevHi)
  | I :: rest => decide (I.1 ≤ prevHi) && checkWCoverCubeAux n I.2 rest

/-- Checks that `intervals` covers `[3/5, 3n/5]` (the exact range of `totalWCube u`). -/
def checkWCoverCube (n : ℕ) : List (ℚ × ℚ) → Bool
  | [] => false
  | I :: rest => decide (I.1 ≤ 3 / 5) && checkWCoverCubeAux n I.2 rest

private theorem exists_mem_of_checkWCoverCubeAux {n : ℕ} :
    ∀ (rest : List (ℚ × ℚ)) (I : ℚ × ℚ) {W : ℝ},
      (I.1 : ℝ) ≤ W → W ≤ (3 / 5 : ℝ) * (n : ℝ) →
      checkWCoverCubeAux n I.2 rest = true →
      ∃ J ∈ I :: rest, (J.1 : ℝ) ≤ W ∧ W ≤ (J.2 : ℝ)
  | [], I, W, hlo, hhi, hchk => by
    unfold checkWCoverCubeAux at hchk
    have hlast : (((3 : ℚ) * (n : ℚ) / 5 : ℚ) : ℝ) ≤ (I.2 : ℝ) := by
      exact_mod_cast decide_eq_true_eq.mp hchk
    push_cast at hlast
    exact ⟨I, List.mem_cons_self, hlo, hhi.trans (by linarith)⟩
  | K :: rest, I, W, hlo, hhi, hchk => by
    unfold checkWCoverCubeAux at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    by_cases hWI : W ≤ (I.2 : ℝ)
    · exact ⟨I, List.mem_cons_self, hlo, hWI⟩
    · push Not at hWI
      have hKlo : (K.1 : ℝ) ≤ W := by
        have h1 : (K.1 : ℝ) ≤ (I.2 : ℝ) := by exact_mod_cast hchk.1
        linarith
      rcases exists_mem_of_checkWCoverCubeAux rest K hKlo hhi hchk.2 with ⟨J, hJ, hJlo, hJhi⟩
      exact ⟨J, List.mem_cons_of_mem I hJ, hJlo, hJhi⟩

/-- Soundness of `checkWCoverCube`: any `W ∈ [3/5, 3n/5]` lies in some interval `I ∈ intervals`. -/
theorem exists_mem_of_checkWCoverCube {n : ℕ} {intervals : List (ℚ × ℚ)}
    (hcover : checkWCoverCube n intervals = true) {W : ℝ}
    (hW_lo : (3 / 5 : ℝ) ≤ W) (hW_hi : W ≤ (3 / 5 : ℝ) * (n : ℝ)) :
    ∃ I ∈ intervals, (I.1 : ℝ) ≤ W ∧ W ≤ (I.2 : ℝ) := by
  cases intervals with
  | nil => simp [checkWCoverCube] at hcover
  | cons I rest =>
    unfold checkWCoverCube at hcover
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcover
    have hIlo : (I.1 : ℝ) ≤ W := by
      have h1 : (I.1 : ℝ) ≤ ((3 / 5 : ℚ) : ℝ) := by exact_mod_cast hcover.1
      push_cast at h1; linarith
    exact exists_mem_of_checkWCoverCubeAux rest I hIlo hW_hi hcover.2

/-- **End-to-End `LonelyRunnerPosInt n (1 / (n + 1))` Deduction from Stacked `Mix(.60, 1/3) + HKZ-3` Tables:**
Pure-kernel closure matching `StagedCellsWCube19`. -/
theorem lonelyRunnerPosInt_of_wcube_hkz3_tables {n : ℕ} (hn : 0 < n)
    (tables₂ : List WIntervalCellsLinHkz3)
    (B_target B_scen : ℚ) (D : ℕ) (B_cert : ℚ) (primes : List ℕ)
    (m_c k_c c_c d_c modulus : ℕ)
    (hprime : checkPrimeCert D B_cert primes m_c k_c c_c d_c modulus = true)
    (hB_cert : B_target ≤ B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverCube n (tables₂.map fun t => (t.lo, t.hi)) = true)
    (htables₂_ok : ∀ t ∈ tables₂, t.rows.all (checkCellRowHkz3 n B_scen) = true)
    (hD : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes.toFinset, q ∣ speedProd v)
    (S₂ : WIntervalCellsLinHkz3 → ℕ)
    (F₂_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : { c : CellRowHkz3 // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables₂, ∀ v : Fin n → ℕ, ∀ k₀ : Fin n, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalWCube (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalWCube (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      (∀ q ∈ primes.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRowHkz3 // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),
        SectionBoundHoldsHkz3 v c.1.r c.1.m c.1.X tSum ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ t, (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound D B_cert primes m_c k_c c_c d_c modulus hprime
  have hlog_gt : (B_target : ℝ) < Real.log ((D * ∏ q ∈ primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  refine TorusRpp.lonelyRunnerPosInt_of_lrc (TorusRpp.lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / M
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hk₀_max i (Finset.mem_univ i)))⟩
  have hk₀_eq : u k₀ = 1 := div_self hM_pos.ne'
  have hW_bounds := totalWCube_bounds hu_bounds k₀ hk₀_eq
  rcases exists_mem_of_checkWCoverCube hcover hW_bounds.1 hW_bounds.2 with ⟨I, hI_map, hI_lo, hI_hi⟩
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
  have hrow_ok : checkCellRowHkz3 n B_scen c.1 = true :=
    (List.all_eq_true.mp (htables₂_ok t ht_mem)) c.1 c.2
  have hlt_scen : Real.log (speedProd v : ℝ) < (B_scen : ℝ) :=
    log_speedProd_lt_of_checkCellRowHkz3 hn v hsec hfinal_sat hrow_ok
  have hscen_le : (B_scen : ℝ) ≤ (B_target : ℝ) := Rat.cast_le.mpr hB_scen
  linarith

end Stage2ClosureCube

end LonelyRunner.CubeRootMetricW
