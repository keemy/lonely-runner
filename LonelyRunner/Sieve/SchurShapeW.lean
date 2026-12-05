module

public import LonelyRunner.Sieve.FlagGeometry
public import LonelyRunner.Sieve.RelationRankSchur
public import LonelyRunner.Sieve.StagedClosure
public import LonelyRunner.Sieve.TorusRppClosure

@[expose] public section

/-!
# W-Parameterized Schur-Shape Certificates & W-Sliced Closure Combinators

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24822932`), integrated with `LonelyRunner.FlagGeometry`,
`LonelyRunner.RelationRankSchur`, `LonelyRunner.Staged`, and `LonelyRunner.TorusRpp`.

Contains:
* **§1 Normalized Energy `totalW` & Monotonicity Helpers:**
  `totalW u = ∑ i, u_i^2 / speedWeight (u_i)` and `half_le_totalW_and_le_half_n` (`1/2 ≤ totalW u ≤ n/2`).
* **§2 Jensen Tangent Lower Bound:**
  `sq_ge_jensen_tangent`: certified rational tangent line `u^2 ≥ α * w(u) - β` on `[0, 1]`
  for `0 ≤ u0` with `3 * u0^2 ≤ 1`.
* **§3 Pure-Kernel 1D Exponential Grid & Bottom-Coordinate Verifier:**
  `GridPt`, `checkExpGrid`, `checkBotGrid`, `checkBotGridOk`, and unconditional lower bound
  `botCoord_ge_of_checkBotGridOk` on `speedWeight u * u^(-2/n) * C^(-w(u))` for all `u ∈ (0, 1]`.
* **§4 Direct-W Certificate (`DirectWCert`, `checkDirectWCert`, `direct_W_cert`):**
  Proves `H_val * (∏ u_i)^(2/n) ≤ totalW u * ∏_{j < n - r} shapeQ (u_{r + j})` when `W_lo ≤ totalW u`.
* **§5 Schur-W Jensen Certificate (`SchurWJensenCert`, `checkSchurWJensenCert`, `schur_W_jensen_cert`):**
  Proves `H_val * (∏ u_i)^(2/n) ≤ (∑ u_i^2) * ∏_{j < n - 1 - r} shapeQ (u_{r + 1 + j})` when `W_lo ≤ totalW u`.
* **§6 Direct-W `SectionBoundHolds` Bridge (`sectionBoundHolds_of_projected_covol_directW`):**
  Combines `FlagGeometry.projected_covol_sq_eq`, `one_le_dual_gram_mul_tail_prod`,
  `det_gram_weighted_le` on `r`-subsets (no Schur augmentation step needed), and `direct_W_cert`
  to deduce `Staged.SectionBoundHolds`.
* **§7 W-Sliced Multi-Stage Closure Combinators:**
  `checkWCover`, `staged_cells_w_sliced_log_prod_lt`, `staged_cells_w_sliced_pb_pd_closure`,
  `staged_cells_w_sliced_pb_pd_contradiction`, and `lonelyRunnerPosInt_of_staged_cells_w_sliced_pb_pd`.

All proofs use standard Lean axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`,
and zero `native_decide`.
-/

namespace LonelyRunner.SchurShapeW

open scoped BigOperators Matrix
open LonelyRunner
open LonelyRunner.WeightedRounding
open LonelyRunner.Staged
open LonelyRunner.TorusRpp
open LonelyRunner.FlagGeometry

/-! ## §1  Normalized Energy `totalW` & Monotonicity Helpers -/

section EnergyAndShape

/-- Normalized speed-weight energy `W(u) = ∑ i, u_i^2 / speedWeight (u_i)`. -/
noncomputable def totalW {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i ^ 2 / Staged.speedWeight (u i)

/-- `shapeQ` and `Staged.speedWeight` are definitionally equal. -/
theorem shapeQ_eq_speedWeight (x : ℝ) : shapeQ x = Staged.speedWeight x := rfl

/-- When `0 < n`, `u 0 = 1`, and `∀ i, 0 < u i ≤ 1`, `1 / 2 ≤ totalW u ≤ n / 2`. -/
theorem half_le_totalW_and_le_half_n {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ)
    (hu0 : u ⟨0, hn⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1) :
    (1 : ℝ) / 2 ≤ totalW u ∧ totalW u ≤ (n : ℝ) / 2 := by
  have hterm_nn : ∀ i : Fin n, 0 ≤ u i ^ 2 / Staged.speedWeight (u i) := fun i =>
    div_nonneg (sq_nonneg (u i)) (Staged.speedWeight_pos (hu i).1 (hu i).2).le
  have h0_eq : u ⟨0, hn⟩ ^ 2 / Staged.speedWeight (u ⟨0, hn⟩) = 1 / 2 := by
    rw [hu0]
    unfold Staged.speedWeight
    norm_num
  have hlo : (1 : ℝ) / 2 ≤ totalW u := by
    rw [← h0_eq]
    exact Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  have hhi : totalW u ≤ (n : ℝ) / 2 := by
    calc totalW u
        ≤ ∑ _i : Fin n, (1 : ℝ) / 2 :=
          Finset.sum_le_sum fun i _ => Staged.sq_div_speedWeight_le_half (hu i).1.le (hu i).2
      _ = (n : ℝ) / 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  exact ⟨hlo, hhi⟩

/-- `Staged.speedWeight` is monotone on `[0, 1]`. -/
theorem speedWeight_mono_Icc {x y : ℝ} (_hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    Staged.speedWeight x ≤ Staged.speedWeight y := by
  unfold Staged.speedWeight
  nlinarith

/-- `w(x) = x^2 / speedWeight x` is monotone on `[0, 1]`. -/
theorem w_mono_Icc {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    x ^ 2 / Staged.speedWeight x ≤ y ^ 2 / Staged.speedWeight y := by
  have hy0 : 0 ≤ y := hx0.trans hxy
  have hx1 : x ≤ 1 := hxy.trans hy1
  have hqx : 0 < Staged.speedWeight x := Staged.speedWeight_pos_of_nonneg hx0 hx1
  have hqy : 0 < Staged.speedWeight y := Staged.speedWeight_pos_of_nonneg hy0 hy1
  rw [div_le_div_iff₀ hqx hqy]
  unfold Staged.speedWeight
  have hdiff : y ^ 2 * (1 + 2 * x - x ^ 2) - x ^ 2 * (1 + 2 * y - y ^ 2) =
      (y - x) * (y + x + 2 * x * y) := by ring
  have hpos : 0 ≤ (y - x) * (y + x + 2 * x * y) :=
    mul_nonneg (sub_nonneg.mpr hxy) (by nlinarith)
  linarith

end EnergyAndShape

/-! ## §2  Jensen Tangent Lower Bound `u^2 ≥ α * w(u) - β` -/

section JensenTangent

/-- Rational slope `α(u₀) = (1 + 2u₀ - u₀^2)^2 / (1 + u₀)`. -/
def jensenAlpha (u0 : ℚ) : ℚ :=
  (1 + 2 * u0 - u0 ^ 2) ^ 2 / (1 + u0)

/-- Rational intercept `β(u₀) = u₀^3 * (1 - u₀) / (1 + u₀)`. -/
def jensenBeta (u0 : ℚ) : ℚ :=
  u0 ^ 3 * (1 - u0) / (1 + u0)

/-- Certified tangent inequality `u^2 ≥ α(u₀) * w(u) - β(u₀)` for all `u ∈ [0, 1]`
whenever `0 ≤ u₀` and `3 * u₀^2 ≤ 1`. -/
theorem sq_ge_jensen_tangent {u u0 : ℝ} (hu0_nn : 0 ≤ u0) (hu0_3 : 3 * u0 ^ 2 ≤ 1)
    (hu_nn : 0 ≤ u) (hu_1 : u ≤ 1) :
    ((1 + 2 * u0 - u0 ^ 2) ^ 2 / (1 + u0)) * (u ^ 2 / Staged.speedWeight u) -
        (u0 ^ 3 * (1 - u0) / (1 + u0)) ≤ u ^ 2 := by
  have hu0_sq_lt : u0 ^ 2 ≤ 1 / 3 := by linarith
  have hu0_le1 : u0 ≤ 1 := by nlinarith
  have h1u0_pos : 0 < 1 + u0 := by linarith
  have hq_pos : 0 < Staged.speedWeight u := Staged.speedWeight_pos_of_nonneg hu_nn hu_1
  have hden_pos : 0 < (1 + u0) * Staged.speedWeight u := mul_pos h1u0_pos hq_pos
  have hpoly_nn :
      0 ≤ (1 + u0) * (u ^ 2 * Staged.speedWeight u) -
        (1 + 2 * u0 - u0 ^ 2) ^ 2 * u ^ 2 + u0 ^ 3 * (1 - u0) * Staged.speedWeight u := by
    have hid :
        (1 + u0) * (u ^ 2 * Staged.speedWeight u) -
          (1 + 2 * u0 - u0 ^ 2) ^ 2 * u ^ 2 + u0 ^ 3 * (1 - u0) * Staged.speedWeight u =
        (u - u0) ^ 2 * ((1 - u) * (u0 * (1 - u0)) + u * (1 - 3 * u0 ^ 2) +
          (1 + u0) * u * (1 - u)) := by
      unfold Staged.speedWeight
      ring
    rw [hid]
    have h1 : 0 ≤ (1 - u) * (u0 * (1 - u0)) :=
      mul_nonneg (sub_nonneg.mpr hu_1) (mul_nonneg hu0_nn (sub_nonneg.mpr hu0_le1))
    have h2 : 0 ≤ u * (1 - 3 * u0 ^ 2) :=
      mul_nonneg hu_nn (sub_nonneg.mpr hu0_3)
    have h3 : 0 ≤ (1 + u0) * u * (1 - u) :=
      mul_nonneg (mul_nonneg h1u0_pos.le hu_nn) (sub_nonneg.mpr hu_1)
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hrew :
      ((1 + 2 * u0 - u0 ^ 2) ^ 2 / (1 + u0)) * (u ^ 2 / Staged.speedWeight u) -
        (u0 ^ 3 * (1 - u0) / (1 + u0)) =
      ((1 + 2 * u0 - u0 ^ 2) ^ 2 * u ^ 2 - u0 ^ 3 * (1 - u0) * Staged.speedWeight u) /
        ((1 + u0) * Staged.speedWeight u) := by
    field_simp [h1u0_pos.ne', hq_pos.ne']
  rw [hrew, div_le_iff₀ hden_pos]
  linarith

end JensenTangent

/-! ## §3  Pure-Kernel 1D Exponential Grid & Bottom-Coordinate Verifier -/

section ExpGrid

/-- A rational grid point `(a, wHi, rHi)` where `a = aNum / aDen ∈ (0, 1]`,
`wHi = wNum / wDen ≥ w(a)`, and `rHi = rNum / rDen ≥ C^wHi`. -/
structure GridPt where
  aNum : ℕ
  aDen : ℕ
  wNum : ℕ
  wDen : ℕ
  rNum : ℕ
  rDen : ℕ
  deriving DecidableEq, Repr

/-- Numerator of `speedWeight (aNum / aDen) = qNum / aDen^2` when `aNum ≤ aDen`. -/
def GridPt.qNum (g : GridPt) : ℕ :=
  g.aDen ^ 2 + 2 * g.aNum * g.aDen - g.aNum ^ 2

theorem GridPt.qNum_cast_eq (g : GridPt) (ha_le : g.aNum ≤ g.aDen) (ha_den : 0 < g.aDen) :
    ((g.qNum : ℝ) / (g.aDen : ℝ) ^ 2) = Staged.speedWeight ((g.aNum : ℝ) / (g.aDen : ℝ)) := by
  have ha_sq : g.aNum ^ 2 ≤ g.aDen ^ 2 := Nat.pow_le_pow_left ha_le 2
  have hsub : g.aNum ^ 2 ≤ g.aDen ^ 2 + 2 * g.aNum * g.aDen :=
    ha_sq.trans (Nat.le_add_right _ _)
  unfold GridPt.qNum Staged.speedWeight
  rw [Nat.cast_sub hsub]
  have hdenR : (0 : ℝ) < (g.aDen : ℝ) := Nat.cast_pos.mpr ha_den
  push_cast
  field_simp [hdenR.ne']

/-- Checks one grid point `(a, wHi, rHi)`: `0 < a ≤ 1`, `w(a) ≤ wHi`, and `C^wHi ≤ rHi`. -/
def checkGridPtExp (cNum cDen : ℕ) (g : GridPt) : Bool :=
  decide (0 < g.aNum ∧ 0 < g.aDen ∧ g.aNum ≤ g.aDen ∧
    0 < g.wDen ∧ 0 < g.rNum ∧ 0 < g.rDen ∧
    g.aNum ^ 2 * g.wDen + g.wNum * g.aNum ^ 2 ≤ g.wNum * (g.aDen ^ 2 + 2 * g.aNum * g.aDen) ∧
    cNum ^ g.wNum * g.rDen ^ g.wDen ≤ g.rNum ^ g.wDen * cDen ^ g.wNum)

/-- Auxiliary chain check: strictly increasing `a` and final point `a = 1`. -/
def checkGridChainAux (prev : GridPt) : List GridPt → Bool
  | [] => decide (prev.aNum = prev.aDen)
  | g :: rest => decide (prev.aNum * g.aDen < g.aNum * prev.aDen) && checkGridChainAux g rest

/-- Checks that `grid` is nonempty, strictly increasing, and ends at `1`. -/
def checkGridChain : List GridPt → Bool
  | [] => false
  | g :: rest => checkGridChainAux g rest

/-- Checks all exponential grid upper bounds and strict monotonicity up to `1`. -/
def checkExpGrid (cNum cDen : ℕ) (grid : List GridPt) : Bool :=
  grid.all (checkGridPtExp cNum cDen) && checkGridChain grid

/-- Auxiliary chain check for bottom coordinates on `[a_k, a_{k+1}]`:
`C_bot^n * a_{k+1}^2 * r_{k+1}^n ≤ q(a_k)^n`. -/
def checkBotChainAux (n C_bot_num C_bot_den : ℕ) (prev : GridPt) : List GridPt → Bool
  | [] => true
  | g :: rest =>
      decide (C_bot_num ^ n * g.aNum ^ 2 * g.rNum ^ n * (prev.aDen ^ 2) ^ n ≤
        C_bot_den ^ n * g.aDen ^ 2 * g.rDen ^ n * (prev.qNum) ^ n) &&
      checkBotChainAux n C_bot_num C_bot_den g rest

/-- Checks `(0, a_0]` and all `[a_k, a_{k+1}]` for bottom coordinates. -/
def checkBotGrid (n C_bot_num C_bot_den : ℕ) : List GridPt → Bool
  | [] => false
  | g :: rest =>
      decide (C_bot_num ^ n * g.aNum ^ 2 * g.rNum ^ n ≤
        C_bot_den ^ n * g.aDen ^ 2 * g.rDen ^ n) &&
      checkBotChainAux n C_bot_num C_bot_den g rest

/-- Combined grid validity and bottom-coordinate check (depends only on `n, C, C_bot, grid`). -/
def checkBotGridOk (n cNum cDen C_bot_num C_bot_den : ℕ) (grid : List GridPt) : Bool :=
  decide (0 < cDen ∧ cDen ≤ cNum ∧ 0 < C_bot_num ∧ 0 < C_bot_den) &&
    checkExpGrid cNum cDen grid && checkBotGrid n C_bot_num C_bot_den grid

private theorem rpow_le_of_nat_pow_le {cNum cDen wNum wDen rNum rDen : ℕ}
    (hcDen : 0 < cDen) (hwDen : 0 < wDen) (hrNum : 0 < rNum) (hrDen : 0 < rDen)
    (hpow : cNum ^ wNum * rDen ^ wDen ≤ rNum ^ wDen * cDen ^ wNum) :
    ((cNum : ℝ) / (cDen : ℝ)) ^ ((wNum : ℝ) / (wDen : ℝ)) ≤ (rNum : ℝ) / (rDen : ℝ) := by
  have hcDenR : (0 : ℝ) < (cDen : ℝ) := Nat.cast_pos.mpr hcDen
  have hwDenR : (0 : ℝ) < (wDen : ℝ) := Nat.cast_pos.mpr hwDen
  have hrNumR : (0 : ℝ) < (rNum : ℝ) := Nat.cast_pos.mpr hrNum
  have hrDenR : (0 : ℝ) < (rDen : ℝ) := Nat.cast_pos.mpr hrDen
  have hC_nn : (0 : ℝ) ≤ (cNum : ℝ) / (cDen : ℝ) := div_nonneg (Nat.cast_nonneg _) hcDenR.le
  have hr_pos : (0 : ℝ) < (rNum : ℝ) / (rDen : ℝ) := div_pos hrNumR hrDenR
  have hpowR : (cNum : ℝ) ^ wNum * (rDen : ℝ) ^ wDen ≤ (rNum : ℝ) ^ wDen * (cDen : ℝ) ^ wNum := by
    exact_mod_cast hpow
  have hdiv : ((cNum : ℝ) / (cDen : ℝ)) ^ wNum ≤ ((rNum : ℝ) / (rDen : ℝ)) ^ wDen := by
    rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hcDenR wNum) (pow_pos hrDenR wDen)]
    exact hpowR
  have hrpow :
      (((cNum : ℝ) / (cDen : ℝ)) ^ ((wNum : ℝ) / (wDen : ℝ))) ^ wDen ≤
        ((rNum : ℝ) / (rDen : ℝ)) ^ wDen := by
    rw [← Real.rpow_natCast (((cNum : ℝ) / (cDen : ℝ)) ^ ((wNum : ℝ) / (wDen : ℝ))) wDen,
      ← Real.rpow_mul hC_nn]
    have hexp : ((wNum : ℝ) / (wDen : ℝ)) * (wDen : ℝ) = (wNum : ℝ) := by
      field_simp [hwDenR.ne']
    rw [hexp, Real.rpow_natCast]
    exact hdiv
  exact le_of_pow_le_pow_left₀ hwDen.ne' hr_pos.le hrpow

private theorem gridPt_exp_sound {cNum cDen : ℕ} (hcDen : 0 < cDen) (hcLe : cDen ≤ cNum)
    {g : GridPt} (hg : checkGridPtExp cNum cDen g = true) :
    0 < (g.aNum : ℝ) / (g.aDen : ℝ) ∧
    (g.aNum : ℝ) / (g.aDen : ℝ) ≤ 1 ∧
    0 < (g.rNum : ℝ) / (g.rDen : ℝ) ∧
    ((cNum : ℝ) / (cDen : ℝ)) ^ (((g.aNum : ℝ) / (g.aDen : ℝ)) ^ 2 /
      Staged.speedWeight ((g.aNum : ℝ) / (g.aDen : ℝ))) ≤ (g.rNum : ℝ) / (g.rDen : ℝ) := by
  unfold checkGridPtExp at hg
  rcases decide_eq_true_eq.mp hg with ⟨ha0, haDen, ha1, hwDen, hrNum, hrDen, hw_le, hpow⟩
  have haDenR : (0 : ℝ) < (g.aDen : ℝ) := Nat.cast_pos.mpr haDen
  have haNumR : (0 : ℝ) < (g.aNum : ℝ) := Nat.cast_pos.mpr ha0
  have ha_pos : 0 < (g.aNum : ℝ) / (g.aDen : ℝ) := div_pos haNumR haDenR
  have ha_le1 : (g.aNum : ℝ) / (g.aDen : ℝ) ≤ 1 := by
    rw [div_le_one haDenR]; exact_mod_cast ha1
  have hr_pos : 0 < (g.rNum : ℝ) / (g.rDen : ℝ) :=
    div_pos (Nat.cast_pos.mpr hrNum) (Nat.cast_pos.mpr hrDen)
  have hq_pos : 0 < Staged.speedWeight ((g.aNum : ℝ) / (g.aDen : ℝ)) :=
    Staged.speedWeight_pos ha_pos ha_le1
  have hwDenR : (0 : ℝ) < (g.wDen : ℝ) := Nat.cast_pos.mpr hwDen
  have hw_leR : (g.aNum : ℝ) ^ 2 * (g.wDen : ℝ) + (g.wNum : ℝ) * (g.aNum : ℝ) ^ 2 ≤
      (g.wNum : ℝ) * ((g.aDen : ℝ) ^ 2 + 2 * (g.aNum : ℝ) * (g.aDen : ℝ)) := by
    exact_mod_cast hw_le
  have hw_rat :
      ((g.aNum : ℝ) / (g.aDen : ℝ)) ^ 2 / Staged.speedWeight ((g.aNum : ℝ) / (g.aDen : ℝ)) ≤
        (g.wNum : ℝ) / (g.wDen : ℝ) := by
    rw [div_le_div_iff₀ hq_pos hwDenR]
    unfold Staged.speedWeight
    have hmul :
        ((g.aNum : ℝ) / (g.aDen : ℝ)) ^ 2 * (g.wDen : ℝ) * (g.aDen : ℝ) ^ 2 =
          (g.aNum : ℝ) ^ 2 * (g.wDen : ℝ) := by
      field_simp [haDenR.ne']
    have hmul2 :
        (g.wNum : ℝ) * (1 + 2 * ((g.aNum : ℝ) / (g.aDen : ℝ)) - ((g.aNum : ℝ) / (g.aDen : ℝ)) ^ 2) *
          (g.aDen : ℝ) ^ 2 =
          (g.wNum : ℝ) * ((g.aDen : ℝ) ^ 2 + 2 * (g.aNum : ℝ) * (g.aDen : ℝ)) -
            (g.wNum : ℝ) * (g.aNum : ℝ) ^ 2 := by
      field_simp [haDenR.ne']
    have hstep :
        ((g.aNum : ℝ) / (g.aDen : ℝ)) ^ 2 * (g.wDen : ℝ) * (g.aDen : ℝ) ^ 2 ≤
          (g.wNum : ℝ) * (1 + 2 * ((g.aNum : ℝ) / (g.aDen : ℝ)) - ((g.aNum : ℝ) / (g.aDen : ℝ)) ^ 2) *
            (g.aDen : ℝ) ^ 2 := by
      rw [hmul, hmul2]; linarith
    exact le_of_mul_le_mul_right hstep (pow_pos haDenR 2)
  have hC1 : (1 : ℝ) ≤ (cNum : ℝ) / (cDen : ℝ) := by
    rw [one_le_div (Nat.cast_pos.mpr hcDen)]
    exact_mod_cast hcLe
  have hC_w := Real.rpow_le_rpow_of_exponent_le hC1 hw_rat
  have hC_r := rpow_le_of_nat_pow_le hcDen hwDen hrNum hrDen hpow
  exact ⟨ha_pos, ha_le1, hr_pos, hC_w.trans hC_r⟩

private theorem bot_first_sound {n cNum cDen C_bot_num C_bot_den : ℕ}
    (hn : 0 < n) (hcDen : 0 < cDen) (hcLe : cDen ≤ cNum)
    (hCbNum : 0 < C_bot_num) (hCbDen : 0 < C_bot_den)
    {g0 : GridPt} (hg0 : checkGridPtExp cNum cDen g0 = true)
    (hbot0 : C_bot_num ^ n * g0.aNum ^ 2 * g0.rNum ^ n ≤
      C_bot_den ^ n * g0.aDen ^ 2 * g0.rDen ^ n)
    {u : ℝ} (hu0 : 0 < u) (hu_le : u ≤ (g0.aNum : ℝ) / (g0.aDen : ℝ)) :
    (C_bot_num : ℝ) / (C_bot_den : ℝ) ≤
      Staged.speedWeight u * u ^ (-(2 : ℝ) / n) *
        ((cNum : ℝ) / (cDen : ℝ)) ^ (-(u ^ 2 / Staged.speedWeight u)) := by
  rcases gridPt_exp_sound hcDen hcLe hg0 with ⟨_, ha_le1, _, hCr⟩
  have hu1 : u ≤ 1 := hu_le.trans ha_le1
  have hC1 : (1 : ℝ) ≤ (cNum : ℝ) / (cDen : ℝ) := by
    rw [one_le_div (Nat.cast_pos.mpr hcDen)]; exact_mod_cast hcLe
  have hC_pos : 0 < (cNum : ℝ) / (cDen : ℝ) := lt_of_lt_of_le zero_lt_one hC1
  have hw_mono : u ^ 2 / Staged.speedWeight u ≤
      ((g0.aNum : ℝ) / (g0.aDen : ℝ)) ^ 2 / Staged.speedWeight ((g0.aNum : ℝ) / (g0.aDen : ℝ)) :=
    w_mono_Icc hu0.le hu_le ha_le1
  have hCu_le : ((cNum : ℝ) / (cDen : ℝ)) ^ (u ^ 2 / Staged.speedWeight u) ≤
      (g0.rNum : ℝ) / (g0.rDen : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hC1 hw_mono).trans hCr
  have hCbDenR : (0 : ℝ) < (C_bot_den : ℝ) := Nat.cast_pos.mpr hCbDen
  have haDenR : (0 : ℝ) < (g0.aDen : ℝ) := by
    unfold checkGridPtExp at hg0
    exact Nat.cast_pos.mpr (decide_eq_true_eq.mp hg0).2.1
  have hrDenR : (0 : ℝ) < (g0.rDen : ℝ) := by
    unfold checkGridPtExp at hg0
    exact Nat.cast_pos.mpr (decide_eq_true_eq.mp hg0).2.2.2.2.2.1
  have hbotR :
      ((C_bot_num : ℝ) / (C_bot_den : ℝ)) ^ n * ((g0.aNum : ℝ) / (g0.aDen : ℝ)) ^ 2 *
        ((g0.rNum : ℝ) / (g0.rDen : ℝ)) ^ n ≤ 1 := by
    have hnat : (C_bot_num : ℝ) ^ n * (g0.aNum : ℝ) ^ 2 * (g0.rNum : ℝ) ^ n ≤
        (C_bot_den : ℝ) ^ n * (g0.aDen : ℝ) ^ 2 * (g0.rDen : ℝ) ^ n := by
      exact_mod_cast hbot0
    rw [div_pow, div_pow, div_pow]
    have hden_pos : 0 < (C_bot_den : ℝ) ^ n * (g0.aDen : ℝ) ^ 2 * (g0.rDen : ℝ) ^ n := by
      positivity
    calc (C_bot_num : ℝ) ^ n / (C_bot_den : ℝ) ^ n * ((g0.aNum : ℝ) ^ 2 / (g0.aDen : ℝ) ^ 2) *
          ((g0.rNum : ℝ) ^ n / (g0.rDen : ℝ) ^ n)
        = ((C_bot_num : ℝ) ^ n * (g0.aNum : ℝ) ^ 2 * (g0.rNum : ℝ) ^ n) /
            ((C_bot_den : ℝ) ^ n * (g0.aDen : ℝ) ^ 2 * (g0.rDen : ℝ) ^ n) := by ring
      _ ≤ 1 := (div_le_one hden_pos).mpr hnat
  have hCb_pos : 0 < (C_bot_num : ℝ) / (C_bot_den : ℝ) :=
    div_pos (Nat.cast_pos.mpr hCbNum) hCbDenR
  have hq_ge1 : (1 : ℝ) ≤ Staged.speedWeight u := Staged.one_le_speedWeight hu0.le hu1
  have hCu_pos : 0 < ((cNum : ℝ) / (cDen : ℝ)) ^ (u ^ 2 / Staged.speedWeight u) :=
    Real.rpow_pos_of_pos hC_pos _
  have hu_pow_le : u ^ 2 ≤ ((g0.aNum : ℝ) / (g0.aDen : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hu0.le hu_le 2
  have hCu_pow_le :
      (((cNum : ℝ) / (cDen : ℝ)) ^ (u ^ 2 / Staged.speedWeight u)) ^ n ≤
        ((g0.rNum : ℝ) / (g0.rDen : ℝ)) ^ n :=
    pow_le_pow_left₀ hCu_pos.le hCu_le n
  have hprod_pow :
      ((C_bot_num : ℝ) / (C_bot_den : ℝ) * u ^ ((2 : ℝ) / n) *
        ((cNum : ℝ) / (cDen : ℝ)) ^ (u ^ 2 / Staged.speedWeight u)) ^ n ≤
      (Staged.speedWeight u) ^ n := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hurpow : (u ^ ((2 : ℝ) / n)) ^ n = u ^ 2 := by
      rw [← Real.rpow_natCast (u ^ ((2 : ℝ) / n)) n, ← Real.rpow_mul hu0.le]
      have hexp : ((2 : ℝ) / (n : ℝ)) * (n : ℝ) = 2 := by field_simp [hn_pos.ne']
      rw [hexp, Real.rpow_two]
    rw [mul_pow, mul_pow, hurpow]
    have h1 :
        ((C_bot_num : ℝ) / (C_bot_den : ℝ)) ^ n * u ^ 2 *
          (((cNum : ℝ) / (cDen : ℝ)) ^ (u ^ 2 / Staged.speedWeight u)) ^ n ≤
        ((C_bot_num : ℝ) / (C_bot_den : ℝ)) ^ n * ((g0.aNum : ℝ) / (g0.aDen : ℝ)) ^ 2 *
          ((g0.rNum : ℝ) / (g0.rDen : ℝ)) ^ n := by
      have ha1 : ((C_bot_num : ℝ) / (C_bot_den : ℝ)) ^ n * u ^ 2 ≤
          ((C_bot_num : ℝ) / (C_bot_den : ℝ)) ^ n * ((g0.aNum : ℝ) / (g0.aDen : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hu_pow_le (pow_nonneg hCb_pos.le n)
      exact mul_le_mul ha1 hCu_pow_le (pow_nonneg hCu_pos.le n) (by positivity)
    exact h1.trans (hbotR.trans (one_le_pow₀ hq_ge1))
  have hroot :
      (C_bot_num : ℝ) / (C_bot_den : ℝ) * u ^ ((2 : ℝ) / n) *
        ((cNum : ℝ) / (cDen : ℝ)) ^ (u ^ 2 / Staged.speedWeight u) ≤ Staged.speedWeight u :=
    le_of_pow_le_pow_left₀ hn.ne' (zero_le_one.trans hq_ge1) hprod_pow
  have hu2n_pos : 0 < u ^ ((2 : ℝ) / n) := Real.rpow_pos_of_pos hu0 _
  rw [show -(2 : ℝ) / n = -((2 : ℝ) / n) by ring, Real.rpow_neg hu0.le, Real.rpow_neg hC_pos.le]
  calc (C_bot_num : ℝ) / (C_bot_den : ℝ)
      = ((C_bot_num : ℝ) / (C_bot_den : ℝ) * u ^ ((2 : ℝ) / n) *
          ((cNum : ℝ) / (cDen : ℝ)) ^ (u ^ 2 / Staged.speedWeight u)) *
          (u ^ ((2 : ℝ) / n))⁻¹ *
          (((cNum : ℝ) / (cDen : ℝ)) ^ (u ^ 2 / Staged.speedWeight u))⁻¹ := by
          field_simp [hu2n_pos.ne', hCu_pos.ne']
    _ ≤ Staged.speedWeight u * (u ^ ((2 : ℝ) / n))⁻¹ *
          (((cNum : ℝ) / (cDen : ℝ)) ^ (u ^ 2 / Staged.speedWeight u))⁻¹ := by
          gcongr

private theorem bot_seg_sound {n cNum cDen C_bot_num C_bot_den : ℕ}
    (hn : 0 < n) (hcDen : 0 < cDen) (hcLe : cDen ≤ cNum)
    (hCbNum : 0 < C_bot_num) (hCbDen : 0 < C_bot_den)
    {gk gk1 : GridPt}
    (hgk : checkGridPtExp cNum cDen gk = true)
    (hgk1 : checkGridPtExp cNum cDen gk1 = true)
    (hbot_seg : C_bot_num ^ n * gk1.aNum ^ 2 * gk1.rNum ^ n * (gk.aDen ^ 2) ^ n ≤
      C_bot_den ^ n * gk1.aDen ^ 2 * gk1.rDen ^ n * (gk.qNum) ^ n)
    {u : ℝ} (hu_ge : (gk.aNum : ℝ) / (gk.aDen : ℝ) ≤ u)
    (hu_le : u ≤ (gk1.aNum : ℝ) / (gk1.aDen : ℝ)) :
    (C_bot_num : ℝ) / (C_bot_den : ℝ) ≤
      Staged.speedWeight u * u ^ (-(2 : ℝ) / n) *
        ((cNum : ℝ) / (cDen : ℝ)) ^ (-(u ^ 2 / Staged.speedWeight u)) := by
  rcases gridPt_exp_sound hcDen hcLe hgk with ⟨hak_pos, hak_le1, _, _⟩
  rcases gridPt_exp_sound hcDen hcLe hgk1 with ⟨_, hak1_le1, _, hCr1⟩
  have hu0 : 0 < u := lt_of_lt_of_le hak_pos hu_ge
  have hu1 : u ≤ 1 := hu_le.trans hak1_le1
  have hC1 : (1 : ℝ) ≤ (cNum : ℝ) / (cDen : ℝ) := by
    rw [one_le_div (Nat.cast_pos.mpr hcDen)]; exact_mod_cast hcLe
  have hC_pos : 0 < (cNum : ℝ) / (cDen : ℝ) := lt_of_lt_of_le zero_lt_one hC1
  have hw_mono : u ^ 2 / Staged.speedWeight u ≤
      ((gk1.aNum : ℝ) / (gk1.aDen : ℝ)) ^ 2 / Staged.speedWeight ((gk1.aNum : ℝ) / (gk1.aDen : ℝ)) :=
    w_mono_Icc hu0.le hu_le hak1_le1
  have hCu_le : ((cNum : ℝ) / (cDen : ℝ)) ^ (u ^ 2 / Staged.speedWeight u) ≤
      (gk1.rNum : ℝ) / (gk1.rDen : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hC1 hw_mono).trans hCr1
  have hq_mono : Staged.speedWeight ((gk.aNum : ℝ) / (gk.aDen : ℝ)) ≤ Staged.speedWeight u :=
    speedWeight_mono_Icc hak_pos.le hu_ge hu1
  have hqk_pos : 0 < Staged.speedWeight ((gk.aNum : ℝ) / (gk.aDen : ℝ)) :=
    Staged.speedWeight_pos hak_pos hak_le1
  have hak_le_nat : gk.aNum ≤ gk.aDen := by
    unfold checkGridPtExp at hgk
    exact (decide_eq_true_eq.mp hgk).2.2.1
  have hakDen : 0 < gk.aDen := by
    unfold checkGridPtExp at hgk
    exact (decide_eq_true_eq.mp hgk).2.1
  have hak1Den : 0 < gk1.aDen := by
    unfold checkGridPtExp at hgk1
    exact (decide_eq_true_eq.mp hgk1).2.1
  have hr1Den : 0 < gk1.rDen := by
    unfold checkGridPtExp at hgk1
    exact (decide_eq_true_eq.mp hgk1).2.2.2.2.2.1
  have hCbDenR : (0 : ℝ) < (C_bot_den : ℝ) := Nat.cast_pos.mpr hCbDen
  have hakDenR : (0 : ℝ) < (gk.aDen : ℝ) := Nat.cast_pos.mpr hakDen
  have hak1DenR : (0 : ℝ) < (gk1.aDen : ℝ) := Nat.cast_pos.mpr hak1Den
  have hr1DenR : (0 : ℝ) < (gk1.rDen : ℝ) := Nat.cast_pos.mpr hr1Den
  have hbotR :
      ((C_bot_num : ℝ) / (C_bot_den : ℝ)) ^ n * ((gk1.aNum : ℝ) / (gk1.aDen : ℝ)) ^ 2 *
        ((gk1.rNum : ℝ) / (gk1.rDen : ℝ)) ^ n ≤
      (Staged.speedWeight ((gk.aNum : ℝ) / (gk.aDen : ℝ))) ^ n := by
    rw [← GridPt.qNum_cast_eq gk hak_le_nat hakDen, div_pow, div_pow, div_pow, div_pow]
    have hnat : (C_bot_num : ℝ) ^ n * (gk1.aNum : ℝ) ^ 2 * (gk1.rNum : ℝ) ^ n *
        ((gk.aDen : ℝ) ^ 2) ^ n ≤
        (C_bot_den : ℝ) ^ n * (gk1.aDen : ℝ) ^ 2 * (gk1.rDen : ℝ) ^ n * (gk.qNum : ℝ) ^ n := by
      exact_mod_cast hbot_seg
    have hq_num_pos : (0 : ℝ) < (gk.qNum : ℝ) := by
      have hq_eq : ((gk.qNum : ℝ) / (gk.aDen : ℝ) ^ 2) = Staged.speedWeight ((gk.aNum : ℝ) / (gk.aDen : ℝ)) :=
        GridPt.qNum_cast_eq gk hak_le_nat hakDen
      have hmul : (gk.qNum : ℝ) = Staged.speedWeight ((gk.aNum : ℝ) / (gk.aDen : ℝ)) * (gk.aDen : ℝ) ^ 2 := by
        rw [← hq_eq]; field_simp [hakDenR.ne']
      rw [hmul]
      exact mul_pos hqk_pos (pow_pos hakDenR 2)
    have hden1_pos : 0 < (C_bot_den : ℝ) ^ n * (gk1.aDen : ℝ) ^ 2 * (gk1.rDen : ℝ) ^ n := by
      exact mul_pos (mul_pos (pow_pos hCbDenR n) (pow_pos hak1DenR 2)) (pow_pos hr1DenR n)
    have hden2_pos : 0 < ((gk.aDen : ℝ) ^ 2) ^ n := pow_pos (pow_pos hakDenR 2) n
    rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ hden1_pos hden2_pos]
    nlinarith [hnat]
  have hCb_pos : 0 < (C_bot_num : ℝ) / (C_bot_den : ℝ) :=
    div_pos (Nat.cast_pos.mpr hCbNum) hCbDenR
  have hCu_pos : 0 < ((cNum : ℝ) / (cDen : ℝ)) ^ (u ^ 2 / Staged.speedWeight u) :=
    Real.rpow_pos_of_pos hC_pos _
  have hu_pow_le : u ^ 2 ≤ ((gk1.aNum : ℝ) / (gk1.aDen : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hu0.le hu_le 2
  have hCu_pow_le :
      (((cNum : ℝ) / (cDen : ℝ)) ^ (u ^ 2 / Staged.speedWeight u)) ^ n ≤
        ((gk1.rNum : ℝ) / (gk1.rDen : ℝ)) ^ n :=
    pow_le_pow_left₀ hCu_pos.le hCu_le n
  have hq_pow_le : (Staged.speedWeight ((gk.aNum : ℝ) / (gk.aDen : ℝ))) ^ n ≤
      (Staged.speedWeight u) ^ n :=
    pow_le_pow_left₀ hqk_pos.le hq_mono n
  have hprod_pow :
      ((C_bot_num : ℝ) / (C_bot_den : ℝ) * u ^ ((2 : ℝ) / n) *
        ((cNum : ℝ) / (cDen : ℝ)) ^ (u ^ 2 / Staged.speedWeight u)) ^ n ≤
      (Staged.speedWeight u) ^ n := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hurpow : (u ^ ((2 : ℝ) / n)) ^ n = u ^ 2 := by
      rw [← Real.rpow_natCast (u ^ ((2 : ℝ) / n)) n, ← Real.rpow_mul hu0.le]
      have hexp : ((2 : ℝ) / (n : ℝ)) * (n : ℝ) = 2 := by field_simp [hn_pos.ne']
      rw [hexp, Real.rpow_two]
    rw [mul_pow, mul_pow, hurpow]
    have h1 :
        ((C_bot_num : ℝ) / (C_bot_den : ℝ)) ^ n * u ^ 2 *
          (((cNum : ℝ) / (cDen : ℝ)) ^ (u ^ 2 / Staged.speedWeight u)) ^ n ≤
        ((C_bot_num : ℝ) / (C_bot_den : ℝ)) ^ n * ((gk1.aNum : ℝ) / (gk1.aDen : ℝ)) ^ 2 *
          ((gk1.rNum : ℝ) / (gk1.rDen : ℝ)) ^ n := by
      have ha1 : ((C_bot_num : ℝ) / (C_bot_den : ℝ)) ^ n * u ^ 2 ≤
          ((C_bot_num : ℝ) / (C_bot_den : ℝ)) ^ n * ((gk1.aNum : ℝ) / (gk1.aDen : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hu_pow_le (pow_nonneg hCb_pos.le n)
      exact mul_le_mul ha1 hCu_pow_le (pow_nonneg hCu_pos.le n) (by positivity)
    exact h1.trans (hbotR.trans hq_pow_le)
  have hroot :
      (C_bot_num : ℝ) / (C_bot_den : ℝ) * u ^ ((2 : ℝ) / n) *
        ((cNum : ℝ) / (cDen : ℝ)) ^ (u ^ 2 / Staged.speedWeight u) ≤ Staged.speedWeight u :=
    le_of_pow_le_pow_left₀ hn.ne' (hqk_pos.le.trans hq_mono) hprod_pow
  have hu2n_pos : 0 < u ^ ((2 : ℝ) / n) := Real.rpow_pos_of_pos hu0 _
  rw [show -(2 : ℝ) / n = -((2 : ℝ) / n) by ring, Real.rpow_neg hu0.le, Real.rpow_neg hC_pos.le]
  calc (C_bot_num : ℝ) / (C_bot_den : ℝ)
      = ((C_bot_num : ℝ) / (C_bot_den : ℝ) * u ^ ((2 : ℝ) / n) *
          ((cNum : ℝ) / (cDen : ℝ)) ^ (u ^ 2 / Staged.speedWeight u)) *
          (u ^ ((2 : ℝ) / n))⁻¹ *
          (((cNum : ℝ) / (cDen : ℝ)) ^ (u ^ 2 / Staged.speedWeight u))⁻¹ := by
          field_simp [hu2n_pos.ne', hCu_pos.ne']
    _ ≤ Staged.speedWeight u * (u ^ ((2 : ℝ) / n))⁻¹ *
          (((cNum : ℝ) / (cDen : ℝ)) ^ (u ^ 2 / Staged.speedWeight u))⁻¹ := by
          gcongr

private theorem bot_chain_ge_gt {n cNum cDen C_bot_num C_bot_den : ℕ}
    (hn : 0 < n) (hcDen : 0 < cDen) (hcLe : cDen ≤ cNum)
    (hCbNum : 0 < C_bot_num) (hCbDen : 0 < C_bot_den) :
    ∀ (rest : List GridPt) (prev : GridPt),
      checkGridPtExp cNum cDen prev = true →
      rest.all (checkGridPtExp cNum cDen) = true →
      checkGridChainAux prev rest = true →
      checkBotChainAux n C_bot_num C_bot_den prev rest = true →
      ∀ {u : ℝ}, (prev.aNum : ℝ) / (prev.aDen : ℝ) < u → u ≤ 1 →
        (C_bot_num : ℝ) / (C_bot_den : ℝ) ≤
          Staged.speedWeight u * u ^ (-(2 : ℝ) / n) *
            ((cNum : ℝ) / (cDen : ℝ)) ^ (-(u ^ 2 / Staged.speedWeight u))
  | [], prev, hprev, _, hchain, _, u, hpu, hu1 => by
    unfold checkGridChainAux at hchain
    have heq : prev.aNum = prev.aDen := decide_eq_true_eq.mp hchain
    have haDen : 0 < prev.aDen := by
      unfold checkGridPtExp at hprev
      exact (decide_eq_true_eq.mp hprev).2.1
    have hp1 : (prev.aNum : ℝ) / (prev.aDen : ℝ) = 1 := by
      rw [heq]; exact div_self (Nat.cast_pos.mpr haDen).ne'
    exfalso; linarith
  | g :: rest, prev, hprev, hall, hchain, hbot, u, hpu, hu1 => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    unfold checkGridChainAux at hchain
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchain
    unfold checkBotChainAux at hbot
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbot
    by_cases hug : u ≤ (g.aNum : ℝ) / (g.aDen : ℝ)
    · exact bot_seg_sound hn hcDen hcLe hCbNum hCbDen hprev hall.1 hbot.1 hpu.le hug
    · push Not at hug
      exact bot_chain_ge_gt hn hcDen hcLe hCbNum hCbDen rest g hall.1 hall.2 hchain.2 hbot.2 hug hu1

/-- Soundness of `checkBotGridOk`: for every `u ∈ (0, 1]`,
`C_bot ≤ speedWeight u * u^(-2/n) * C^(-w(u))`. -/
theorem botCoord_ge_of_checkBotGridOk {n cNum cDen C_bot_num C_bot_den : ℕ}
    (hn : 0 < n) {grid : List GridPt}
    (hok : checkBotGridOk n cNum cDen C_bot_num C_bot_den grid = true)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    (C_bot_num : ℝ) / (C_bot_den : ℝ) ≤
      Staged.speedWeight u * u ^ (-(2 : ℝ) / n) *
        ((cNum : ℝ) / (cDen : ℝ)) ^ (-(u ^ 2 / Staged.speedWeight u)) := by
  unfold checkBotGridOk checkExpGrid at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨hcDen, hcLe, hCbNum, hCbDen⟩, ⟨hall, hchain⟩⟩, hbot⟩
  cases grid with
  | nil => simp [checkGridChain] at hchain
  | cons g0 rest =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    unfold checkGridChain at hchain
    unfold checkBotGrid at hbot
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbot
    by_cases hug0 : u ≤ (g0.aNum : ℝ) / (g0.aDen : ℝ)
    · exact bot_first_sound hn hcDen hcLe hCbNum hCbDen hall.1 hbot.1 hu0 hug0
    · push Not at hug0
      exact bot_chain_ge_gt hn hcDen hcLe hCbNum hCbDen rest g0 hall.1 hall.2 hchain hbot.2 hug0 hu1

end ExpGrid

/-! ## §4  Shared Tail Product & Direct-W Certificate (`DirectWCert`, `direct_W_cert`) -/

section DirectWCertSection

/-- Checks `R_lo ≤ C ^ (W_lo - 1 / 2)` in pure `ℕ` arithmetic when `1 / 2 ≤ W_lo`. -/
def checkRLoBound (cNum cDen R_lo_num R_lo_den : ℕ) (W_lo : ℚ) : Bool :=
  let wDiff : ℚ := W_lo - 1 / 2
  let wdNum : ℕ := wDiff.num.natAbs
  let wdDen : ℕ := wDiff.den
  decide (0 < R_lo_num ∧ 0 < R_lo_den ∧ (1 : ℚ) / 2 ≤ W_lo) &&
    decide (R_lo_num ^ wdDen * cDen ^ wdNum ≤ cNum ^ wdNum * R_lo_den ^ wdDen)

private theorem rpow_ge_of_nat_pow_le {cNum cDen wNum wDen rNum rDen : ℕ}
    (hcNum : 0 < cNum) (hcDen : 0 < cDen) (hwDen : 0 < wDen) (hrDen : 0 < rDen)
    (hpow : rNum ^ wDen * cDen ^ wNum ≤ cNum ^ wNum * rDen ^ wDen) :
    (rNum : ℝ) / (rDen : ℝ) ≤ ((cNum : ℝ) / (cDen : ℝ)) ^ ((wNum : ℝ) / (wDen : ℝ)) := by
  have hcNumR : (0 : ℝ) < (cNum : ℝ) := Nat.cast_pos.mpr hcNum
  have hcDenR : (0 : ℝ) < (cDen : ℝ) := Nat.cast_pos.mpr hcDen
  have hwDenR : (0 : ℝ) < (wDen : ℝ) := Nat.cast_pos.mpr hwDen
  have hrDenR : (0 : ℝ) < (rDen : ℝ) := Nat.cast_pos.mpr hrDen
  have hC_pos : (0 : ℝ) < (cNum : ℝ) / (cDen : ℝ) := div_pos hcNumR hcDenR
  have hpowR : (rNum : ℝ) ^ wDen * (cDen : ℝ) ^ wNum ≤ (cNum : ℝ) ^ wNum * (rDen : ℝ) ^ wDen := by
    exact_mod_cast hpow
  have hdiv : ((rNum : ℝ) / (rDen : ℝ)) ^ wDen ≤ ((cNum : ℝ) / (cDen : ℝ)) ^ wNum := by
    rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hrDenR wDen) (pow_pos hcDenR wNum)]
    exact hpowR
  have hrpow :
      ((rNum : ℝ) / (rDen : ℝ)) ^ wDen ≤
        (((cNum : ℝ) / (cDen : ℝ)) ^ ((wNum : ℝ) / (wDen : ℝ))) ^ wDen := by
    rw [← Real.rpow_natCast (((cNum : ℝ) / (cDen : ℝ)) ^ ((wNum : ℝ) / (wDen : ℝ))) wDen,
      ← Real.rpow_mul hC_pos.le]
    have hexp : ((wNum : ℝ) / (wDen : ℝ)) * (wDen : ℝ) = (wNum : ℝ) := by
      field_simp [hwDenR.ne']
    rw [hexp, Real.rpow_natCast]
    exact hdiv
  exact le_of_pow_le_pow_left₀ hwDen.ne' (Real.rpow_pos_of_pos hC_pos _).le hrpow

private theorem rat_natAbs_div_den {x : ℚ} (hx : 0 ≤ x) :
    ((x.num.natAbs : ℝ) / (x.den : ℝ)) = (x : ℝ) := by
  have h1 : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx)
  have h2 : ((x.num.natAbs : ℤ) : ℝ) = (x.num : ℝ) := congrArg (Int.cast : ℤ → ℝ) h1
  have h3 : (x.num.natAbs : ℝ) = (x.num : ℝ) := by simpa using h2
  rw [h3, ← Rat.cast_intCast, ← Rat.cast_natCast x.den, ← Rat.cast_div, Rat.num_div_den]

private theorem rLo_le_rpow_of_checkRLoBound {cNum cDen R_lo_num R_lo_den : ℕ} {W_lo : ℚ}
    (hcNum : 0 < cNum) (hcDen : 0 < cDen)
    (h : checkRLoBound cNum cDen R_lo_num R_lo_den W_lo = true) :
    0 < (R_lo_num : ℝ) / (R_lo_den : ℝ) ∧
    (R_lo_num : ℝ) / (R_lo_den : ℝ) ≤
      ((cNum : ℝ) / (cDen : ℝ)) ^ ((W_lo : ℝ) - 1 / 2) := by
  unfold checkRLoBound at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hRnum, hRden, hW⟩, hpow⟩
  have hR_pos : 0 < (R_lo_num : ℝ) / (R_lo_den : ℝ) :=
    div_pos (Nat.cast_pos.mpr hRnum) (Nat.cast_pos.mpr hRden)
  set wDiff : ℚ := W_lo - 1 / 2
  have hwDiff_nn : 0 ≤ wDiff := sub_nonneg.mpr hW
  have hwDiff_eq : ((wDiff.num.natAbs : ℝ) / (wDiff.den : ℝ)) = (W_lo : ℝ) - 1 / 2 := by
    rw [rat_natAbs_div_den hwDiff_nn]
    dsimp only [wDiff]
    push_cast
    rfl
  have hpow' : R_lo_num ^ wDiff.den * cDen ^ wDiff.num.natAbs ≤
      cNum ^ wDiff.num.natAbs * R_lo_den ^ wDiff.den := hpow
  have hle := rpow_ge_of_nat_pow_le hcNum hcDen wDiff.pos hRden hpow'
  rw [hwDiff_eq] at hle
  exact ⟨hR_pos, hle⟩

private theorem topCoord_ge_rpow_neg_half {n : ℕ} (hn : 0 < n) {C u : ℝ}
    (hC1 : 1 ≤ C) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    C ^ (-(1 : ℝ) / 2) ≤ u ^ (-(2 : ℝ) / n) * C ^ (-(u ^ 2 / Staged.speedWeight u)) := by
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hu2n_le1 : u ^ ((2 : ℝ) / n) ≤ 1 :=
    Real.rpow_le_one hu0.le hu1 (by positivity)
  have hu2n_pos : 0 < u ^ ((2 : ℝ) / n) := Real.rpow_pos_of_pos hu0 _
  have hu_neg_ge1 : 1 ≤ u ^ (-(2 : ℝ) / n) := by
    rw [show -(2 : ℝ) / n = -((2 : ℝ) / n) by ring, Real.rpow_neg hu0.le]
    exact (one_le_inv₀ hu2n_pos).mpr hu2n_le1
  have hw_le : u ^ 2 / Staged.speedWeight u ≤ 1 / 2 :=
    Staged.sq_div_speedWeight_le_half hu0.le hu1
  have hCw_le : C ^ (u ^ 2 / Staged.speedWeight u) ≤ C ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hC1 hw_le
  have hCw_pos : 0 < C ^ (u ^ 2 / Staged.speedWeight u) := Real.rpow_pos_of_pos hC_pos _
  have hCneg_ge : C ^ (-(1 : ℝ) / 2) ≤ C ^ (-(u ^ 2 / Staged.speedWeight u)) := by
    rw [show (-(1 : ℝ) / 2 : ℝ) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hC_pos.le,
      Real.rpow_neg hC_pos.le]
    exact inv_anti₀ hCw_pos hCw_le
  have hCneg_nn : 0 ≤ C ^ (-(1 : ℝ) / 2) := (Real.rpow_pos_of_pos hC_pos _).le
  calc C ^ (-(1 : ℝ) / 2)
      = 1 * C ^ (-(1 : ℝ) / 2) := (one_mul _).symm
    _ ≤ u ^ (-(2 : ℝ) / n) * C ^ (-(u ^ 2 / Staged.speedWeight u)) :=
        mul_le_mul hu_neg_ge1 hCneg_ge hCneg_nn (by positivity)

private theorem fin_prod_split2 {a b n : ℕ} (hab : a + b = n) (f : Fin n → ℝ) :
    (∏ i : Fin n, f i) =
      (∏ i : Fin a, f ⟨i.1, by omega⟩) * (∏ j : Fin b, f ⟨a + j.1, by omega⟩) := by
  subst hab
  rw [Fin.prod_univ_add]
  rfl

private theorem fin_sum_split2 {a b n : ℕ} (hab : a + b = n) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) =
      (∑ i : Fin a, f ⟨i.1, by omega⟩) + (∑ j : Fin b, f ⟨a + j.1, by omega⟩) := by
  subst hab
  rw [Fin.sum_univ_add]
  rfl

private theorem fin_prod_split3 {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (f : Fin n → ℝ) :
    (∏ i : Fin n, f i) =
      f ⟨0, by omega⟩ * (∏ j : Fin (k - 1), f ⟨1 + j.1, by omega⟩) *
        (∏ j : Fin (n - k), f ⟨k + j.1, by omega⟩) := by
  have h1 := fin_prod_split2 (a := 1) (b := n - 1) (by omega) f
  have h2 := fin_prod_split2 (a := k - 1) (b := n - k) (by omega)
    (fun j : Fin (n - 1) => f ⟨1 + j.1, by omega⟩)
  rw [h1, Fin.prod_univ_one]
  change f ⟨0, by omega⟩ * (∏ j : Fin (n - 1), f ⟨1 + j.1, by omega⟩) = _
  rw [h2, mul_assoc]
  congr 1
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have heq : 1 + (k - 1 + j.1) = k + j.1 := by omega
  simp [heq]

private theorem fin_sum_split3 {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) =
      f ⟨0, by omega⟩ + (∑ j : Fin (k - 1), f ⟨1 + j.1, by omega⟩) +
        (∑ j : Fin (n - k), f ⟨k + j.1, by omega⟩) := by
  have h1 := fin_sum_split2 (a := 1) (b := n - 1) (by omega) f
  have h2 := fin_sum_split2 (a := k - 1) (b := n - k) (by omega)
    (fun j : Fin (n - 1) => f ⟨1 + j.1, by omega⟩)
  rw [h1, Fin.sum_univ_one]
  change f ⟨0, by omega⟩ + (∑ j : Fin (n - 1), f ⟨1 + j.1, by omega⟩) = _
  rw [h2, add_assoc]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have heq : 1 + (k - 1 + j.1) = k + j.1 := by omega
  simp [heq]

private theorem rpow_sum_fin {ι : Type*} (s : Finset ι) {C : ℝ} (hC : 0 < C) (f : ι → ℝ) :
    C ^ (∑ i ∈ s, f i) = ∏ i ∈ s, C ^ (f i) := by
  rw [Real.rpow_def_of_pos hC, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_def_of_pos hC]

private theorem finset_prod_rpow_nn {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_nn := hf a (Finset.mem_insert_self a t)
    have ha_le := hfg a (Finset.mem_insert_self a t)
    have ht_nn : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha_g_nn : 0 ≤ g a := ha_nn.trans ha_le
    exact mul_le_mul ha_le (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) ht_nn ha_g_nn

/-- Shared tail-product lower bound for `k ∈ [1, n]`:
`R_lo * C^(-(k-1)/2) * C_bot^(n-k) * (∏ u_i)^(2/n) ≤ ∏_{j < n - k} speedWeight (u_{k+j})`. -/
private theorem tail_prod_ge_of_botGridOk {n k : ℕ} (hn : 0 < n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {cNum cDen R_lo_num R_lo_den C_bot_num C_bot_den : ℕ} {W_lo : ℚ} {grid : List GridPt}
    (hok : checkBotGridOk n cNum cDen C_bot_num C_bot_den grid = true)
    (hRLo : checkRLoBound cNum cDen R_lo_num R_lo_den W_lo = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, hn⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hW : (W_lo : ℝ) ≤ totalW u) :
    ((R_lo_num : ℝ) / (R_lo_den : ℝ)) *
        ((cNum : ℝ) / (cDen : ℝ)) ^ (-((k - 1 : ℕ) : ℝ) / 2) *
        ((C_bot_num : ℝ) / (C_bot_den : ℝ)) ^ (n - k) *
        (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) ≤
      ∏ j : Fin (n - k), Staged.speedWeight (u ⟨k + j.1, by omega⟩) := by
  have hok_cp := hok
  unfold checkBotGridOk checkExpGrid at hok_cp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_cp
  rcases hok_cp with ⟨⟨⟨hcDen, hcLe, hCbNum, hCbDen⟩, _⟩, _⟩
  let C : ℝ := (cNum : ℝ) / (cDen : ℝ)
  let R_lo : ℝ := (R_lo_num : ℝ) / (R_lo_den : ℝ)
  let C_bot : ℝ := (C_bot_num : ℝ) / (C_bot_den : ℝ)
  have hC1 : 1 ≤ C := by dsimp [C]; rw [one_le_div (Nat.cast_pos.mpr hcDen)]; exact_mod_cast hcLe
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hCb_pos : 0 < C_bot := div_pos (Nat.cast_pos.mpr hCbNum) (Nat.cast_pos.mpr hCbDen)
  rcases rLo_le_rpow_of_checkRLoBound (lt_of_lt_of_le hcDen hcLe) hcDen hRLo with ⟨hRLo_pos, hRLo_pow⟩
  let w : Fin n → ℝ := fun i => u i ^ 2 / Staged.speedWeight (u i)
  have hw0 : w ⟨0, hn⟩ = 1 / 2 := by
    dsimp [w]; rw [hu0]; unfold Staged.speedWeight; norm_num
  have hW_split := fin_sum_split3 hk1 hkn w
  have hW_eq : totalW u = 1 / 2 +
      ((∑ j : Fin (k - 1), w ⟨1 + j.1, by omega⟩) +
       (∑ j : Fin (n - k), w ⟨k + j.1, by omega⟩)) := by
    change ∑ i : Fin n, w i = _
    rw [hW_split]
    have h0' : w ⟨0, by omega⟩ = w ⟨0, hn⟩ := rfl
    rw [h0', hw0, add_assoc]
  have hw_tail_ge : (W_lo : ℝ) - 1 / 2 ≤
      (∑ j : Fin (k - 1), w ⟨1 + j.1, by omega⟩) +
      (∑ j : Fin (n - k), w ⟨k + j.1, by omega⟩) := by linarith
  have hC_tail_ge :
      R_lo ≤ (∏ j : Fin (k - 1), C ^ w ⟨1 + j.1, by omega⟩) *
             (∏ j : Fin (n - k), C ^ w ⟨k + j.1, by omega⟩) := by
    calc R_lo
        ≤ C ^ ((W_lo : ℝ) - 1 / 2) := hRLo_pow
      _ ≤ C ^ ((∑ j : Fin (k - 1), w ⟨1 + j.1, by omega⟩) +
               (∑ j : Fin (n - k), w ⟨k + j.1, by omega⟩)) :=
          Real.rpow_le_rpow_of_exponent_le hC1 hw_tail_ge
      _ = C ^ (∑ j : Fin (k - 1), w ⟨1 + j.1, by omega⟩) *
          C ^ (∑ j : Fin (n - k), w ⟨k + j.1, by omega⟩) :=
          Real.rpow_add hC_pos _ _
      _ = (∏ j : Fin (k - 1), C ^ w ⟨1 + j.1, by omega⟩) *
          (∏ j : Fin (n - k), C ^ w ⟨k + j.1, by omega⟩) := by
          rw [rpow_sum_fin _ hC_pos, rpow_sum_fin _ hC_pos]
  have htop_single : ∀ j : Fin (k - 1),
      C ^ (-(1 : ℝ) / 2) ≤
        u ⟨1 + j.1, by omega⟩ ^ (-(2 : ℝ) / n) * C ^ (-w ⟨1 + j.1, by omega⟩) := fun j =>
    topCoord_ge_rpow_neg_half hn hC1 (hu _).1 (hu _).2
  have htop_prod :
      C ^ (-((k - 1 : ℕ) : ℝ) / 2) ≤
        (∏ j : Fin (k - 1), u ⟨1 + j.1, by omega⟩ ^ (-(2 : ℝ) / n)) *
        (∏ j : Fin (k - 1), C ^ (-w ⟨1 + j.1, by omega⟩)) := by
    have hpow_eq : C ^ (-((k - 1 : ℕ) : ℝ) / 2) = ∏ _j : Fin (k - 1), C ^ (-(1 : ℝ) / 2) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul hC_pos.le]
      congr 1
      ring
    rw [hpow_eq, ← Finset.prod_mul_distrib]
    have hCneg_nn : (0 : ℝ) ≤ C ^ (-(1 : ℝ) / 2) := (Real.rpow_pos_of_pos hC_pos _).le
    exact prod_le_prod_nn Finset.univ _ _ (fun _ _ => hCneg_nn) fun j _ => htop_single j
  have hbot_single : ∀ j : Fin (n - k),
      C_bot ≤ Staged.speedWeight (u ⟨k + j.1, by omega⟩) *
        u ⟨k + j.1, by omega⟩ ^ (-(2 : ℝ) / n) * C ^ (-w ⟨k + j.1, by omega⟩) := fun j =>
    botCoord_ge_of_checkBotGridOk hn hok (hu _).1 (hu _).2
  have hbot_prod :
      C_bot ^ (n - k) ≤
        (∏ j : Fin (n - k), Staged.speedWeight (u ⟨k + j.1, by omega⟩)) *
        (∏ j : Fin (n - k), u ⟨k + j.1, by omega⟩ ^ (-(2 : ℝ) / n)) *
        (∏ j : Fin (n - k), C ^ (-w ⟨k + j.1, by omega⟩)) := by
    have hpow_eq : C_bot ^ (n - k) = ∏ _j : Fin (n - k), C_bot := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow_eq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact prod_le_prod_nn Finset.univ _ _ (fun _ _ => hCb_pos.le) fun j _ => hbot_single j
  have hC_cancel1 : ∀ j : Fin (k - 1),
      C ^ w ⟨1 + j.1, by omega⟩ * C ^ (-w ⟨1 + j.1, by omega⟩) = 1 := fun j => by
    rw [← Real.rpow_add hC_pos, add_neg_cancel, Real.rpow_zero]
  have hC_cancel2 : ∀ j : Fin (n - k),
      C ^ w ⟨k + j.1, by omega⟩ * C ^ (-w ⟨k + j.1, by omega⟩) = 1 := fun j => by
    rw [← Real.rpow_add hC_pos, add_neg_cancel, Real.rpow_zero]
  have hC_prod_cancel1 :
      (∏ j : Fin (k - 1), C ^ w ⟨1 + j.1, by omega⟩) *
      (∏ j : Fin (k - 1), C ^ (-w ⟨1 + j.1, by omega⟩)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => hC_cancel1 j
  have hC_prod_cancel2 :
      (∏ j : Fin (n - k), C ^ w ⟨k + j.1, by omega⟩) *
      (∏ j : Fin (n - k), C ^ (-w ⟨k + j.1, by omega⟩)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => hC_cancel2 j
  have hu_rpow_split :
      (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) =
        (∏ j : Fin (k - 1), u ⟨1 + j.1, by omega⟩ ^ ((2 : ℝ) / n)) *
        (∏ j : Fin (n - k), u ⟨k + j.1, by omega⟩ ^ ((2 : ℝ) / n)) := by
    have hu_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ u i := fun i _ => (hu i).1.le
    rw [finset_prod_rpow_nn Finset.univ u ((2 : ℝ) / n) hu_nn]
    rw [fin_prod_split3 hk1 hkn (fun i => u i ^ ((2 : ℝ) / n))]
    have h0rpow : u ⟨0, by omega⟩ ^ ((2 : ℝ) / n) = 1 := by
      have : u ⟨0, by omega⟩ = u ⟨0, hn⟩ := rfl
      rw [this, hu0, Real.one_rpow]
    rw [h0rpow, one_mul]
  have hu_cancel1 :
      (∏ j : Fin (k - 1), u ⟨1 + j.1, by omega⟩ ^ (-(2 : ℝ) / n)) *
      (∏ j : Fin (k - 1), u ⟨1 + j.1, by omega⟩ ^ ((2 : ℝ) / n)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [← Real.rpow_add (hu _).1, show -(2 : ℝ) / n + (2 : ℝ) / n = 0 by ring, Real.rpow_zero]
  have hu_cancel2 :
      (∏ j : Fin (n - k), u ⟨k + j.1, by omega⟩ ^ (-(2 : ℝ) / n)) *
      (∏ j : Fin (n - k), u ⟨k + j.1, by omega⟩ ^ ((2 : ℝ) / n)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [← Real.rpow_add (hu _).1, show -(2 : ℝ) / n + (2 : ℝ) / n = 0 by ring, Real.rpow_zero]
  have h12 :
      R_lo * C ^ (-((k - 1 : ℕ) : ℝ) / 2) * C_bot ^ (n - k) ≤
        ((∏ j : Fin (k - 1), C ^ w ⟨1 + j.1, by omega⟩) *
         (∏ j : Fin (n - k), C ^ w ⟨k + j.1, by omega⟩)) *
        ((∏ j : Fin (k - 1), u ⟨1 + j.1, by omega⟩ ^ (-(2 : ℝ) / n)) *
         (∏ j : Fin (k - 1), C ^ (-w ⟨1 + j.1, by omega⟩))) *
        ((∏ j : Fin (n - k), Staged.speedWeight (u ⟨k + j.1, by omega⟩)) *
         (∏ j : Fin (n - k), u ⟨k + j.1, by omega⟩ ^ (-(2 : ℝ) / n)) *
         (∏ j : Fin (n - k), C ^ (-w ⟨k + j.1, by omega⟩))) := by
    have hbot_rhs_nn : 0 ≤
        (∏ j : Fin (n - k), Staged.speedWeight (u ⟨k + j.1, by omega⟩)) *
        (∏ j : Fin (n - k), u ⟨k + j.1, by omega⟩ ^ (-(2 : ℝ) / n)) *
        (∏ j : Fin (n - k), C ^ (-w ⟨k + j.1, by omega⟩)) :=
      (pow_nonneg hCb_pos.le _).trans hbot_prod
    have htop_rhs_nn : 0 ≤
        (∏ j : Fin (k - 1), u ⟨1 + j.1, by omega⟩ ^ (-(2 : ℝ) / n)) *
        (∏ j : Fin (k - 1), C ^ (-w ⟨1 + j.1, by omega⟩)) :=
      (Real.rpow_pos_of_pos hC_pos _).le.trans htop_prod
    have h12a := mul_le_mul hC_tail_ge htop_prod (Real.rpow_pos_of_pos hC_pos _).le
      (mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.rpow_pos_of_pos hC_pos _).le)
        (Finset.prod_nonneg fun _ _ => (Real.rpow_pos_of_pos hC_pos _).le))
    exact mul_le_mul h12a hbot_prod (pow_nonneg hCb_pos.le _) (mul_nonneg (hRLo_pos.le.trans hC_tail_ge) htop_rhs_nn)
  have hu_prod_nn : 0 ≤ (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) :=
    Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _
  have h12m := mul_le_mul_of_nonneg_right h12 hu_prod_nn
  refine h12m.trans_eq ?_
  rw [hu_rpow_split]
  calc
    ((∏ j : Fin (k - 1), C ^ w ⟨1 + j.1, by omega⟩) *
       (∏ j : Fin (n - k), C ^ w ⟨k + j.1, by omega⟩)) *
      ((∏ j : Fin (k - 1), u ⟨1 + j.1, by omega⟩ ^ (-(2 : ℝ) / n)) *
       (∏ j : Fin (k - 1), C ^ (-w ⟨1 + j.1, by omega⟩))) *
      ((∏ j : Fin (n - k), Staged.speedWeight (u ⟨k + j.1, by omega⟩)) *
       (∏ j : Fin (n - k), u ⟨k + j.1, by omega⟩ ^ (-(2 : ℝ) / n)) *
       (∏ j : Fin (n - k), C ^ (-w ⟨k + j.1, by omega⟩))) *
      ((∏ j : Fin (k - 1), u ⟨1 + j.1, by omega⟩ ^ ((2 : ℝ) / n)) *
       (∏ j : Fin (n - k), u ⟨k + j.1, by omega⟩ ^ ((2 : ℝ) / n)))
      = (∏ j : Fin (n - k), Staged.speedWeight (u ⟨k + j.1, by omega⟩)) *
          ((∏ j : Fin (k - 1), C ^ w ⟨1 + j.1, by omega⟩) *
           (∏ j : Fin (k - 1), C ^ (-w ⟨1 + j.1, by omega⟩))) *
          ((∏ j : Fin (n - k), C ^ w ⟨k + j.1, by omega⟩) *
           (∏ j : Fin (n - k), C ^ (-w ⟨k + j.1, by omega⟩))) *
          ((∏ j : Fin (k - 1), u ⟨1 + j.1, by omega⟩ ^ (-(2 : ℝ) / n)) *
           (∏ j : Fin (k - 1), u ⟨1 + j.1, by omega⟩ ^ ((2 : ℝ) / n))) *
          ((∏ j : Fin (n - k), u ⟨k + j.1, by omega⟩ ^ (-(2 : ℝ) / n)) *
           (∏ j : Fin (n - k), u ⟨k + j.1, by omega⟩ ^ ((2 : ℝ) / n))) := by ring
    _ = ∏ j : Fin (n - k), Staged.speedWeight (u ⟨k + j.1, by omega⟩) := by
          rw [hC_prod_cancel1, hC_prod_cancel2, hu_cancel1, hu_cancel2]
          ring

private theorem h_le_of_sq_mul_pow_le {H A C B : ℝ} {e : ℕ}
    (hH : 0 < H) (hA : 0 < A) (hC : 0 < C) (hB : 0 < B)
    (hsq : H ^ 2 * C ^ e ≤ (A * B) ^ 2) :
    H ≤ A * (C ^ (-(e : ℝ) / 2) * B) := by
  have hC_half_pos : 0 < C ^ ((e : ℝ) / 2) := Real.rpow_pos_of_pos hC _
  have hsq' : (H * C ^ ((e : ℝ) / 2)) ^ 2 ≤ (A * B) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (C ^ ((e : ℝ) / 2)) 2, ← Real.rpow_mul hC.le]
    have hexp : ((e : ℝ) / 2) * ((2 : ℕ) : ℝ) = (e : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
    exact hsq
  have hroot : H * C ^ ((e : ℝ) / 2) ≤ A * B :=
    le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hA.le hB.le) hsq'
  have hneg : C ^ (-(e : ℝ) / 2) = (C ^ ((e : ℝ) / 2))⁻¹ := by
    rw [show (-(e : ℝ) / 2 : ℝ) = -((e : ℝ) / 2) by ring, Real.rpow_neg hC.le]
  rw [hneg]
  calc H = (H * C ^ ((e : ℝ) / 2)) * (C ^ ((e : ℝ) / 2))⁻¹ := by
        field_simp [hC_half_pos.ne']
    _ ≤ (A * B) * (C ^ ((e : ℝ) / 2))⁻¹ := by gcongr
    _ = A * ((C ^ ((e : ℝ) / 2))⁻¹ * B) := by ring

/-- Certificate payload for `direct_W_cert`. -/
structure DirectWCert where
  cNum : ℕ
  cDen : ℕ
  R_lo_num : ℕ
  R_lo_den : ℕ
  C_bot_num : ℕ
  C_bot_den : ℕ
  grid : List GridPt
  deriving DecidableEq, Repr

/-- Pure-kernel tail check for `DirectWCert` (assuming `checkBotGridOk` holds for the grid). -/
def checkDirectWTail (n r : ℕ) (W_lo H_val : ℚ)
    (cNum cDen R_lo_num R_lo_den C_bot_num C_bot_den : ℕ) : Bool :=
  let hNum := H_val.num.natAbs
  let hDen := H_val.den
  let wLoNum := W_lo.num.natAbs
  let wLoDen := W_lo.den
  decide (3 ≤ n ∧ 1 ≤ r ∧ r < n ∧ (1 : ℚ) / 2 ≤ W_lo ∧ 0 < H_val ∧
    0 < cDen ∧ cDen ≤ cNum ∧ 0 < C_bot_num ∧ 0 < C_bot_den) &&
  checkRLoBound cNum cDen R_lo_num R_lo_den W_lo &&
  decide (hNum ^ 2 * cNum ^ (r - 1) * (wLoDen ^ 2 * R_lo_den ^ 2 * C_bot_den ^ (2 * (n - r))) ≤
    (wLoNum ^ 2 * R_lo_num ^ 2 * C_bot_num ^ (2 * (n - r))) * (hDen ^ 2 * cDen ^ (r - 1)))

/-- Complete pure-kernel boolean verifier for `direct_W_cert`. -/
def checkDirectWCert (n r : ℕ) (W_lo H_val : ℚ) (cert : DirectWCert) : Bool :=
  checkBotGridOk n cert.cNum cert.cDen cert.C_bot_num cert.C_bot_den cert.grid &&
  checkDirectWTail n r W_lo H_val cert.cNum cert.cDen cert.R_lo_num cert.R_lo_den
    cert.C_bot_num cert.C_bot_den

/-- **Direct-W Schur-Shape Certificate (`direct_W_cert`):**
Proves unconditionally for all `u : Fin n → ℝ` with `u 0 = 1`, `0 < u_i ≤ 1`, and `W_lo ≤ totalW u`:
`H_val * (∏ i, u_i)^(2/n) ≤ totalW u * ∏ j : Fin (n - r), shapeQ (u_{r + j})`. -/
theorem direct_W_cert {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) (hrn : r < n)
    {W_lo H_val : ℚ} {cert : DirectWCert}
    (hcert : checkDirectWCert n r W_lo H_val cert = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, hn⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hW : (W_lo : ℝ) ≤ totalW u) :
    (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) ≤
      totalW u * ∏ j : Fin (n - r), shapeQ (u ⟨r + j.1, by omega⟩) := by
  unfold checkDirectWCert checkDirectWTail at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨hok, ⟨⟨⟨_, _, _, hW_half, hH_pos, hcDen, hcLe, hCbNum, hCbDen⟩, hRLo⟩, hfinal⟩⟩
  have htail := tail_prod_ge_of_botGridOk hn hr hrn.le hok hRLo u hu0 hu hW
  have hW_pos : (0 : ℝ) < (W_lo : ℝ) := by
    have : (0 : ℚ) < W_lo := lt_of_lt_of_le (by norm_num) hW_half
    exact_mod_cast this
  have hH_posR : (0 : ℝ) < (H_val : ℝ) := by exact_mod_cast hH_pos
  have hcDenR : (0 : ℝ) < (cert.cDen : ℝ) := Nat.cast_pos.mpr hcDen
  have hC_pos : 0 < (cert.cNum : ℝ) / (cert.cDen : ℝ) :=
    div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hcDen hcLe)) hcDenR
  have hCb_pos : 0 < (cert.C_bot_num : ℝ) / (cert.C_bot_den : ℝ) :=
    div_pos (Nat.cast_pos.mpr hCbNum) (Nat.cast_pos.mpr hCbDen)
  have hRLo_pos : 0 < (cert.R_lo_num : ℝ) / (cert.R_lo_den : ℝ) :=
    (rLo_le_rpow_of_checkRLoBound (lt_of_lt_of_le hcDen hcLe) hcDen hRLo).1
  have hH_rat : ((H_val.num.natAbs : ℝ) / (H_val.den : ℝ)) = (H_val : ℝ) :=
    rat_natAbs_div_den hH_pos.le
  have hW_rat : ((W_lo.num.natAbs : ℝ) / (W_lo.den : ℝ)) = (W_lo : ℝ) :=
    rat_natAbs_div_den (le_trans (by norm_num) hW_half)
  have hfinalR :
      (H_val.num.natAbs : ℝ) ^ 2 * (cert.cNum : ℝ) ^ (r - 1) *
          ((W_lo.den : ℝ) ^ 2 * (cert.R_lo_den : ℝ) ^ 2 * (cert.C_bot_den : ℝ) ^ (2 * (n - r))) ≤
        ((W_lo.num.natAbs : ℝ) ^ 2 * (cert.R_lo_num : ℝ) ^ 2 * (cert.C_bot_num : ℝ) ^ (2 * (n - r))) *
          ((H_val.den : ℝ) ^ 2 * (cert.cDen : ℝ) ^ (r - 1)) := by
    exact_mod_cast hfinal
  have hsq_R :
      (H_val : ℝ) ^ 2 * ((cert.cNum : ℝ) / (cert.cDen : ℝ)) ^ (r - 1) ≤
        ((W_lo : ℝ) * (((cert.R_lo_num : ℝ) / (cert.R_lo_den : ℝ)) *
          ((cert.C_bot_num : ℝ) / (cert.C_bot_den : ℝ)) ^ (n - r))) ^ 2 := by
    rw [← hH_rat, ← hW_rat, mul_pow, mul_pow, ← pow_mul ((cert.C_bot_num : ℝ) / (cert.C_bot_den : ℝ)) (n - r) 2,
      mul_comm (n - r) 2, div_pow, div_pow, div_pow, div_pow, div_pow]
    have hHden_pos : (0 : ℝ) < (H_val.den : ℝ) := Nat.cast_pos.mpr H_val.pos
    have hWden_pos : (0 : ℝ) < (W_lo.den : ℝ) := Nat.cast_pos.mpr W_lo.pos
    have hRden_pos : (0 : ℝ) < (cert.R_lo_den : ℝ) := by
      unfold checkRLoBound at hRLo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hRLo
      exact Nat.cast_pos.mpr hRLo.1.2.1
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [hfinalR]
  have hH_le := h_le_of_sq_mul_pow_le hH_posR hW_pos hC_pos
    (mul_pos hRLo_pos (pow_pos hCb_pos _)) hsq_R
  have hu_prod_nn : 0 ≤ (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) :=
    Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _
  have hcomb :
      (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) ≤
        totalW u * (((cert.R_lo_num : ℝ) / (cert.R_lo_den : ℝ)) *
          ((cert.cNum : ℝ) / (cert.cDen : ℝ)) ^ (-((r - 1 : ℕ) : ℝ) / 2) *
          ((cert.C_bot_num : ℝ) / (cert.C_bot_den : ℝ)) ^ (n - r) *
          (∏ i : Fin n, u i) ^ ((2 : ℝ) / n)) := by
    have h1 : (H_val : ℝ) ≤ totalW u *
        (((cert.cNum : ℝ) / (cert.cDen : ℝ)) ^ (-((r - 1 : ℕ) : ℝ) / 2) *
          (((cert.R_lo_num : ℝ) / (cert.R_lo_den : ℝ)) *
            ((cert.C_bot_num : ℝ) / (cert.C_bot_den : ℝ)) ^ (n - r))) :=
      hH_le.trans (mul_le_mul_of_nonneg_right hW (by positivity))
    calc (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n)
        ≤ (totalW u *
            (((cert.cNum : ℝ) / (cert.cDen : ℝ)) ^ (-((r - 1 : ℕ) : ℝ) / 2) *
              (((cert.R_lo_num : ℝ) / (cert.R_lo_den : ℝ)) *
                ((cert.C_bot_num : ℝ) / (cert.C_bot_den : ℝ)) ^ (n - r)))) *
            (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) :=
          mul_le_mul_of_nonneg_right h1 hu_prod_nn
      _ = totalW u * (((cert.R_lo_num : ℝ) / (cert.R_lo_den : ℝ)) *
            ((cert.cNum : ℝ) / (cert.cDen : ℝ)) ^ (-((r - 1 : ℕ) : ℝ) / 2) *
            ((cert.C_bot_num : ℝ) / (cert.C_bot_den : ℝ)) ^ (n - r) *
            (∏ i : Fin n, u i) ^ ((2 : ℝ) / n)) := by ring
  have hW_nn : 0 ≤ totalW u := le_trans (by positivity) hW
  exact hcomb.trans (mul_le_mul_of_nonneg_left htail hW_nn)

/-- Pre-verified-grid wrapper for `direct_W_cert` (avoids re-checking `checkBotGridOk`). -/
theorem direct_W_cert_of_grid {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) (hrn : r < n)
    {W_lo H_val : ℚ} {cNum cDen R_lo_num R_lo_den C_bot_num C_bot_den : ℕ}
    {grid : List GridPt}
    (hgrid : checkBotGridOk n cNum cDen C_bot_num C_bot_den grid = true)
    (htail : checkDirectWTail n r W_lo H_val cNum cDen R_lo_num R_lo_den C_bot_num C_bot_den = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, hn⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hW : (W_lo : ℝ) ≤ totalW u) :
    (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) ≤
      totalW u * ∏ j : Fin (n - r), shapeQ (u ⟨r + j.1, by omega⟩) :=
  direct_W_cert hn hr hrn
    (cert := ⟨cNum, cDen, R_lo_num, R_lo_den, C_bot_num, C_bot_den, grid⟩)
    (Bool.and_eq_true _ _ |>.mpr ⟨hgrid, htail⟩) u hu0 hu hW

/-- Lift an `r = 1` direct `W`-bound to `r = 0` using `shapeQ (u 0) = shapeQ 1 = 2`. -/
theorem direct_W_r0_of_r1 {n : ℕ} (hn : 0 < n) (H_val : ℝ)
    (u : Fin n → ℝ) (hu0 : u ⟨0, hn⟩ = 1)
    (h1 : H_val * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) ≤
      totalW u * ∏ j : Fin (n - 1), shapeQ (u ⟨1 + j.1, by omega⟩)) :
    (2 * H_val) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) ≤
      totalW u * ∏ i : Fin n, shapeQ (u i) := by
  have hsplit := fin_prod_split2 (a := 1) (b := n - 1) (by omega) (fun i => shapeQ (u i))
  have hhead : (∏ i : Fin 1, shapeQ (u ⟨i.1, by omega⟩)) = 2 := by
    rw [Fin.prod_univ_one]
    change shapeQ (u ⟨0, hn⟩) = 2
    rw [hu0, shapeQ_eq_speedWeight]
    unfold Staged.speedWeight
    norm_num
  have hprod : (∏ i : Fin n, shapeQ (u i)) =
      2 * ∏ j : Fin (n - 1), shapeQ (u ⟨1 + j.1, by omega⟩) := by
    rw [hsplit, hhead]
  rw [hprod]
  nlinarith

end DirectWCertSection

/-! ## §5  Schur-W Jensen Certificate (`SchurWJensenCert`, `schur_W_jensen_cert`) -/

section SchurWJensenSection

/-- Certificate payload for `schur_W_jensen_cert`. -/
structure SchurWJensenCert where
  cNum : ℕ
  cDen : ℕ
  u0Num : ℕ
  u0Den : ℕ
  s2_lo_num : ℕ
  s2_lo_den : ℕ
  R_lo_num : ℕ
  R_lo_den : ℕ
  C_bot_num : ℕ
  C_bot_den : ℕ
  grid : List GridPt
  deriving DecidableEq, Repr

/-- Pure-kernel tail check for `SchurWJensenCert` (assuming `checkBotGridOk` holds for the grid). -/
def checkSchurWJensenTail (n r : ℕ) (W_lo H_val : ℚ)
    (u0Num u0Den s2_lo_num s2_lo_den cNum cDen R_lo_num R_lo_den C_bot_num C_bot_den : ℕ) : Bool :=
  let hNum := H_val.num.natAbs
  let hDen := H_val.den
  let u0 : ℚ := (u0Num : ℚ) / u0Den
  let s2_lo : ℚ := (s2_lo_num : ℚ) / s2_lo_den
  decide (3 ≤ n ∧ 1 ≤ r ∧ r < n ∧ (1 : ℚ) / 2 ≤ W_lo ∧ 0 < H_val ∧
    0 < cDen ∧ cDen ≤ cNum ∧ 0 < u0Den ∧ 3 * u0Num ^ 2 ≤ u0Den ^ 2 ∧
    0 < s2_lo_num ∧ 0 < s2_lo_den ∧ 0 < C_bot_num ∧ 0 < C_bot_den ∧
    s2_lo ≤ 1 + jensenAlpha u0 * (W_lo - 1 / 2) - ((n - 1 : ℕ) : ℚ) * jensenBeta u0) &&
  checkRLoBound cNum cDen R_lo_num R_lo_den W_lo &&
  decide (hNum ^ 2 * cNum ^ r * (s2_lo_den ^ 2 * R_lo_den ^ 2 * C_bot_den ^ (2 * (n - 1 - r))) ≤
    (s2_lo_num ^ 2 * R_lo_num ^ 2 * C_bot_num ^ (2 * (n - 1 - r))) * (hDen ^ 2 * cDen ^ r))

/-- Complete pure-kernel boolean verifier for `schur_W_jensen_cert`. -/
def checkSchurWJensenCert (n r : ℕ) (W_lo H_val : ℚ) (cert : SchurWJensenCert) : Bool :=
  checkBotGridOk n cert.cNum cert.cDen cert.C_bot_num cert.C_bot_den cert.grid &&
  checkSchurWJensenTail n r W_lo H_val cert.u0Num cert.u0Den cert.s2_lo_num cert.s2_lo_den
    cert.cNum cert.cDen cert.R_lo_num cert.R_lo_den cert.C_bot_num cert.C_bot_den

/-- **Schur-W Jensen Certificate (`schur_W_jensen_cert`):**
Proves unconditionally for all `u : Fin n → ℝ` with `u 0 = 1`, `0 < u_i ≤ 1`, and `W_lo ≤ totalW u`:
`H_val * (∏ i, u_i)^(2/n) ≤ (∑ i, u_i^2) * ∏ j : Fin (n - 1 - r), shapeQ (u_{r + 1 + j})`. -/
theorem schur_W_jensen_cert {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) (hrn : r < n)
    {W_lo H_val : ℚ} {cert : SchurWJensenCert}
    (hcert : checkSchurWJensenCert n r W_lo H_val cert = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, hn⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hW : (W_lo : ℝ) ≤ totalW u) :
    (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) ≤
      (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), shapeQ (u ⟨r + 1 + j.1, by omega⟩) := by
  unfold checkSchurWJensenCert checkSchurWJensenTail at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨hok, ⟨⟨⟨_, _, _, hW_half, hH_pos, hcDen, hcLe, hu0Den, hu0_3,
    hs2Num, hs2Den, hCbNum, hCbDen, hs2_le⟩, hRLo⟩, hfinal⟩⟩
  have hk1 : 1 ≤ r + 1 := by omega
  have hkn : r + 1 ≤ n := by omega
  have htail := tail_prod_ge_of_botGridOk hn hk1 hkn hok hRLo u hu0 hu hW
  have htail' :
      ((cert.R_lo_num : ℝ) / (cert.R_lo_den : ℝ)) *
          ((cert.cNum : ℝ) / (cert.cDen : ℝ)) ^ (-(r : ℝ) / 2) *
          ((cert.C_bot_num : ℝ) / (cert.C_bot_den : ℝ)) ^ (n - 1 - r) *
          (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) ≤
        ∏ j : Fin (n - 1 - r), shapeQ (u ⟨r + 1 + j.1, by omega⟩) := by
    have h1 : n - (r + 1) = n - 1 - r := by omega
    have h2 : r + 1 - 1 = r := by omega
    rw [h2] at htail
    have hpow_eq : ((cert.C_bot_num : ℝ) / (cert.C_bot_den : ℝ)) ^ (n - (r + 1)) =
        ((cert.C_bot_num : ℝ) / (cert.C_bot_den : ℝ)) ^ (n - 1 - r) := by rw [h1]
    have hprod_eq :
        (∏ j : Fin (n - (r + 1)), Staged.speedWeight (u ⟨r + 1 + j.1, by omega⟩)) =
          ∏ j : Fin (n - 1 - r), shapeQ (u ⟨r + 1 + j.1, by omega⟩) := by
      let e : Fin (n - (r + 1)) ≃ Fin (n - 1 - r) :=
        ⟨fun j => ⟨j.1, by omega⟩, fun j => ⟨j.1, by omega⟩,
          fun j => Fin.ext rfl, fun j => Fin.ext rfl⟩
      refine Finset.prod_bij (fun j _ => e j) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => e.injective h)
        (fun j _ => ⟨e.symm j, Finset.mem_univ _, e.apply_symm_apply j⟩)
        (fun j _ => rfl)
    rw [hpow_eq, hprod_eq] at htail
    exact htail
  -- Step 1: Lower-bound `∑ u_i^2 ≥ s2_lo`.
  let u0 : ℝ := (cert.u0Num : ℝ) / (cert.u0Den : ℝ)
  have hu0_nn : 0 ≤ u0 := by dsimp [u0]; positivity
  have hu0_3R : 3 * u0 ^ 2 ≤ 1 := by
    have hu0DenR : (0 : ℝ) < (cert.u0Den : ℝ) := Nat.cast_pos.mpr hu0Den
    dsimp [u0]; rw [div_pow, mul_div_assoc', div_le_one (pow_pos hu0DenR 2)]
    exact_mod_cast hu0_3
  have hu0_le1 : u0 ≤ 1 := by nlinarith
  have h1u0_pos : 0 < 1 + u0 := by linarith
  let α : ℝ := (1 + 2 * u0 - u0 ^ 2) ^ 2 / (1 + u0)
  let β : ℝ := u0 ^ 3 * (1 - u0) / (1 + u0)
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hS2_split := fin_sum_split2 (a := 1) (b := n - 1) (by omega) (fun i => u i ^ 2)
  have hW_split := fin_sum_split2 (a := 1) (b := n - 1) (by omega)
    (fun i => u i ^ 2 / Staged.speedWeight (u i))
  have hw0_eq : u ⟨0, by omega⟩ ^ 2 / Staged.speedWeight (u ⟨0, by omega⟩) = 1 / 2 := by
    have : u ⟨0, by omega⟩ = u ⟨0, hn⟩ := rfl
    rw [this, hu0]; unfold Staged.speedWeight; norm_num
  have hW_rem : (W_lo : ℝ) - 1 / 2 ≤
      ∑ j : Fin (n - 1), u ⟨1 + j.1, by omega⟩ ^ 2 / Staged.speedWeight (u ⟨1 + j.1, by omega⟩) := by
    have heq : totalW u = 1 / 2 +
        ∑ j : Fin (n - 1), u ⟨1 + j.1, by omega⟩ ^ 2 / Staged.speedWeight (u ⟨1 + j.1, by omega⟩) := by
      change ∑ i : Fin n, u i ^ 2 / Staged.speedWeight (u i) = _
      rw [hW_split, Fin.sum_univ_one]
      simp only [Fin.val_zero]
      rw [hw0_eq]
    linarith
  have hS2_rem :
      α * ((W_lo : ℝ) - 1 / 2) - ((n - 1 : ℕ) : ℝ) * β ≤
        ∑ j : Fin (n - 1), u ⟨1 + j.1, by omega⟩ ^ 2 := by
    have htan : ∀ j : Fin (n - 1),
        α * (u ⟨1 + j.1, by omega⟩ ^ 2 / Staged.speedWeight (u ⟨1 + j.1, by omega⟩)) - β ≤
          u ⟨1 + j.1, by omega⟩ ^ 2 := fun j =>
      sq_ge_jensen_tangent hu0_nn hu0_3R (hu _).1.le (hu _).2
    calc α * ((W_lo : ℝ) - 1 / 2) - ((n - 1 : ℕ) : ℝ) * β
        ≤ α * (∑ j : Fin (n - 1),
            u ⟨1 + j.1, by omega⟩ ^ 2 / Staged.speedWeight (u ⟨1 + j.1, by omega⟩)) -
            ((n - 1 : ℕ) : ℝ) * β := by
          gcongr
      _ = ∑ j : Fin (n - 1),
            (α * (u ⟨1 + j.1, by omega⟩ ^ 2 / Staged.speedWeight (u ⟨1 + j.1, by omega⟩)) - β) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin (n - 1), u ⟨1 + j.1, by omega⟩ ^ 2 :=
          Finset.sum_le_sum fun j _ => htan j
  have hs2_lo_le : ((cert.s2_lo_num : ℝ) / (cert.s2_lo_den : ℝ)) ≤ ∑ i : Fin n, u i ^ 2 := by
    have hs2_rat : ((cert.s2_lo_num : ℝ) / (cert.s2_lo_den : ℝ)) ≤
        1 + α * ((W_lo : ℝ) - 1 / 2) - ((n - 1 : ℕ) : ℝ) * β := by
      have hqR : (((cert.s2_lo_num : ℚ) / cert.s2_lo_den : ℚ) : ℝ) ≤
          ((1 + jensenAlpha ((cert.u0Num : ℚ) / cert.u0Den) * (W_lo - 1 / 2) -
            ((n - 1 : ℕ) : ℚ) * jensenBeta ((cert.u0Num : ℚ) / cert.u0Den) : ℚ) : ℝ) :=
        Rat.cast_le.mpr hs2_le
      unfold jensenAlpha jensenBeta at hqR
      push_cast at hqR
      exact hqR
    have h0sq : u ⟨0, by omega⟩ ^ 2 = 1 := by
      have : u ⟨0, by omega⟩ = u ⟨0, hn⟩ := rfl
      rw [this, hu0, one_pow]
    have hS2_eq : ∑ i : Fin n, u i ^ 2 =
        1 + ∑ j : Fin (n - 1), u ⟨1 + j.1, by omega⟩ ^ 2 := by
      rw [hS2_split, Fin.sum_univ_one]
      simp only [Fin.val_zero]
      rw [h0sq]
    linarith
  -- Step 2: Combine `s2_lo` with `tail_prod_ge_of_botGridOk` and `hfinal`.
  let s2_lo : ℝ := (cert.s2_lo_num : ℝ) / (cert.s2_lo_den : ℝ)
  have hs2_pos : 0 < s2_lo := div_pos (Nat.cast_pos.mpr hs2Num) (Nat.cast_pos.mpr hs2Den)
  have hH_posR : (0 : ℝ) < (H_val : ℝ) := by exact_mod_cast hH_pos
  have hcDenR : (0 : ℝ) < (cert.cDen : ℝ) := Nat.cast_pos.mpr hcDen
  have hC_pos : 0 < (cert.cNum : ℝ) / (cert.cDen : ℝ) :=
    div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hcDen hcLe)) hcDenR
  have hCb_pos : 0 < (cert.C_bot_num : ℝ) / (cert.C_bot_den : ℝ) :=
    div_pos (Nat.cast_pos.mpr hCbNum) (Nat.cast_pos.mpr hCbDen)
  have hRLo_pos : 0 < (cert.R_lo_num : ℝ) / (cert.R_lo_den : ℝ) :=
    (rLo_le_rpow_of_checkRLoBound (lt_of_lt_of_le hcDen hcLe) hcDen hRLo).1
  have hH_rat : ((H_val.num.natAbs : ℝ) / (H_val.den : ℝ)) = (H_val : ℝ) :=
    rat_natAbs_div_den hH_pos.le
  have hfinalR :
      (H_val.num.natAbs : ℝ) ^ 2 * (cert.cNum : ℝ) ^ r *
          ((cert.s2_lo_den : ℝ) ^ 2 * (cert.R_lo_den : ℝ) ^ 2 *
            (cert.C_bot_den : ℝ) ^ (2 * (n - 1 - r))) ≤
        ((cert.s2_lo_num : ℝ) ^ 2 * (cert.R_lo_num : ℝ) ^ 2 *
            (cert.C_bot_num : ℝ) ^ (2 * (n - 1 - r))) *
          ((H_val.den : ℝ) ^ 2 * (cert.cDen : ℝ) ^ r) := by
    exact_mod_cast hfinal
  have hsq_R :
      (H_val : ℝ) ^ 2 * ((cert.cNum : ℝ) / (cert.cDen : ℝ)) ^ r ≤
        (s2_lo * (((cert.R_lo_num : ℝ) / (cert.R_lo_den : ℝ)) *
          ((cert.C_bot_num : ℝ) / (cert.C_bot_den : ℝ)) ^ (n - 1 - r))) ^ 2 := by
    dsimp [s2_lo]
    rw [← hH_rat, mul_pow, mul_pow,
      ← pow_mul ((cert.C_bot_num : ℝ) / (cert.C_bot_den : ℝ)) (n - 1 - r) 2,
      mul_comm (n - 1 - r) 2, div_pow, div_pow, div_pow, div_pow, div_pow]
    have hHden_pos : (0 : ℝ) < (H_val.den : ℝ) := Nat.cast_pos.mpr H_val.pos
    have hs2den_pos : (0 : ℝ) < (cert.s2_lo_den : ℝ) := Nat.cast_pos.mpr hs2Den
    have hRden_pos : (0 : ℝ) < (cert.R_lo_den : ℝ) := by
      unfold checkRLoBound at hRLo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hRLo
      exact Nat.cast_pos.mpr hRLo.1.2.1
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [hfinalR]
  have hH_le := h_le_of_sq_mul_pow_le hH_posR hs2_pos hC_pos
    (mul_pos hRLo_pos (pow_pos hCb_pos _)) hsq_R
  have hu_prod_nn : 0 ≤ (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) :=
    Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _
  have hS2_nn : 0 ≤ ∑ i : Fin n, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (u i)
  have hcomb :
      (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) ≤
        (∑ i : Fin n, u i ^ 2) * (((cert.R_lo_num : ℝ) / (cert.R_lo_den : ℝ)) *
          ((cert.cNum : ℝ) / (cert.cDen : ℝ)) ^ (-(r : ℝ) / 2) *
          ((cert.C_bot_num : ℝ) / (cert.C_bot_den : ℝ)) ^ (n - 1 - r) *
          (∏ i : Fin n, u i) ^ ((2 : ℝ) / n)) := by
    have h1 : (H_val : ℝ) ≤ (∑ i : Fin n, u i ^ 2) *
        (((cert.cNum : ℝ) / (cert.cDen : ℝ)) ^ (-(r : ℝ) / 2) *
          (((cert.R_lo_num : ℝ) / (cert.R_lo_den : ℝ)) *
            ((cert.C_bot_num : ℝ) / (cert.C_bot_den : ℝ)) ^ (n - 1 - r))) :=
      hH_le.trans (mul_le_mul_of_nonneg_right hs2_lo_le (by positivity))
    calc (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n)
        ≤ ((∑ i : Fin n, u i ^ 2) *
            (((cert.cNum : ℝ) / (cert.cDen : ℝ)) ^ (-(r : ℝ) / 2) *
              (((cert.R_lo_num : ℝ) / (cert.R_lo_den : ℝ)) *
                ((cert.C_bot_num : ℝ) / (cert.C_bot_den : ℝ)) ^ (n - 1 - r)))) *
            (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) :=
          mul_le_mul_of_nonneg_right h1 hu_prod_nn
      _ = (∑ i : Fin n, u i ^ 2) * (((cert.R_lo_num : ℝ) / (cert.R_lo_den : ℝ)) *
            ((cert.cNum : ℝ) / (cert.cDen : ℝ)) ^ (-(r : ℝ) / 2) *
            ((cert.C_bot_num : ℝ) / (cert.C_bot_den : ℝ)) ^ (n - 1 - r) *
            (∏ i : Fin n, u i) ^ ((2 : ℝ) / n)) := by ring
  exact hcomb.trans (mul_le_mul_of_nonneg_left htail' hS2_nn)

/-- Pre-verified-grid wrapper for `schur_W_jensen_cert` (avoids re-checking `checkBotGridOk`). -/
theorem schur_W_jensen_cert_of_grid {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) (hrn : r < n)
    {W_lo H_val : ℚ} {u0Num u0Den s2_lo_num s2_lo_den cNum cDen R_lo_num R_lo_den C_bot_num C_bot_den : ℕ}
    {grid : List GridPt}
    (hgrid : checkBotGridOk n cNum cDen C_bot_num C_bot_den grid = true)
    (htail : checkSchurWJensenTail n r W_lo H_val u0Num u0Den s2_lo_num s2_lo_den
      cNum cDen R_lo_num R_lo_den C_bot_num C_bot_den = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, hn⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hW : (W_lo : ℝ) ≤ totalW u) :
    (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) ≤
      (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), shapeQ (u ⟨r + 1 + j.1, by omega⟩) :=
  schur_W_jensen_cert hn hr hrn
    (cert := ⟨cNum, cDen, u0Num, u0Den, s2_lo_num, s2_lo_den,
      R_lo_num, R_lo_den, C_bot_num, C_bot_den, grid⟩)
    (Bool.and_eq_true _ _ |>.mpr ⟨hgrid, htail⟩) u hu0 hu hW

end SchurWJensenSection

/-! ## §6  Direct-W `SectionBoundHolds` Bridge (`sectionBoundHolds_of_projected_covol_directW`) -/

section DirectWSectionBound

/-- **Direct-W SectionBound Bridge (`sectionBoundHolds_of_projected_covol_directW`):**
Combines `FlagGeometry.projected_covol_sq_eq_bordered`, `one_le_dual_gram_mul_tail_prod`,
`det_gram_weighted_le` on `r`-subsets (without any Schur augmentation step!), and a
direct-W shape bound `H_directW * (∏ u_i)^(2/n) ≤ totalW u * ∏_{j < n - r} speedWeight (u_{r + j})`
to deduce `Staged.SectionBoundHolds v r m X tSum`. -/
theorem sectionBoundHolds_of_projected_covol_directW {n r m : ℕ} (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (tSum : Fin m → ℝ)
    (htSum : ∀ j : Fin m,
      tSum j ≤ ∑ i ∈ Finset.Iic j,
        wNormSq (fun s => Staged.speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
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
        totalW u' * ∏ j : Fin (n - r), Staged.speedWeight (u' ⟨r + j.1, by omega⟩))
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Aᵀ).det ≤ D_cell) :
    Staged.SectionBoundHolds v r m X tSum := by
  classical
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => -(v i : ℤ))
  have hσ_anti : ∀ i j : Fin n, i ≤ j → v (σ j) ≤ v (σ i) := by
    intro i j hij
    have hm := Tuple.monotone_sort (fun k : Fin n => -(v k : ℤ)) hij
    dsimp [σ] at hm ⊢
    omega
  let i0 : Fin n := ⟨0, hn⟩
  have hv_max_eq : v (σ i0) = v k₀ := by
    apply le_antisymm (hmax (σ i0))
    have h1 := hσ_anti i0 (σ.symm k₀) (Fin.mk_le_mk.mpr (Nat.zero_le _))
    simpa using h1
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv k₀)
  let u_orig : Fin n → ℝ := fun k => (v k : ℝ) / M
  let q_orig : Fin n → ℝ := fun k => Staged.speedWeight (u_orig k)
  let u : Fin n → ℝ := fun i => u_orig (σ i)
  let q : Fin n → ℝ := fun i => Staged.speedWeight (u i)
  have hq_eq : ∀ i, q_orig (σ i) = q i := fun _ => rfl
  have hu0 : u i0 = 1 := by
    dsimp only [u, u_orig]
    rw [hv_max_eq]
    exact div_self hM_pos.ne'
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv (σ i))) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax (σ i)))⟩
  have hu_anti : Antitone u := fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hσ_anti i j hij)) hM_pos.le
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i => Staged.speedWeight_pos (hu_bounds i).1 (hu_bounds i).2
  have hq_orig_pos : ∀ k : Fin n, 0 < q_orig k := fun k => by
    have h1 := hq_pos (σ.symm k)
    rw [← hq_eq (σ.symm k), Equiv.apply_symm_apply] at h1
    exact h1
  have hq_anti : ∀ i j : Fin n, i ≤ j → q j ≤ q i := fun i j hij => by
    dsimp [q]; unfold Staged.speedWeight
    have := hu_anti hij
    nlinarith [(hu_bounds i).1, (hu_bounds i).2, (hu_bounds j).1, (hu_bounds j).2]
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
          have : emb ((I.orderIsoOfFin hIcard).symm x) = x.1 := by
            change ((I.orderIsoOfFin hIcard) ((I.orderIsoOfFin hIcard).symm x)).1 = x.1
            simp
          rw [this])
    rw [hprod_I]
    dsimp only [Qmax]
    gcongr with a _
    · exact fun _ _ => (hq_pos _).le
    have ha_le : (⟨a.1, by omega⟩ : Fin n) ≤ emb a := by
      have hmono : ∀ k : ℕ, ∀ hk : k < r, k ≤ (emb ⟨k, hk⟩).1 := by
        intro k
        induction k with
        | zero => intro _; omega
        | succ k' ih =>
          intro hk
          have hlt := emb.strictMono (show (⟨k', by omega⟩ : Fin r) < ⟨k' + 1, hk⟩ by
            exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self k'))
          have hprev := ih (by omega)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt hprev hlt)
      exact hmono a.1 a.2
    exact hq_anti _ _ ha_le
  have hCB : ((Hperm * Matrix.diagonal q) * Hpermᵀ).det ≤ Qmax * (Hperm * Hpermᵀ).det :=
    FlagGeometry.det_gram_weighted_le Hperm q (fun i => (hq_pos i).le) Qmax hQmax
  have hq_prod_split : (∏ i : Fin n, q i) =
      Qmax * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ :=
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
  have htail_pos : 0 < ∏ l : Fin r, t_tail l :=
    Finset.prod_pos fun l _ => hb_pos ⟨m + l.1, by omega⟩
  have hQmax_pos : 0 < Qmax := Finset.prod_pos fun i _ => hq_pos _
  have hAQA_le : ((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det ≤ Qmax * D_cell := by
    rw [← hHperm_Qdet]
    exact hCB.trans (mul_le_mul_of_nonneg_left (hHperm_det.symm ▸ hdetH_le) hQmax_pos.le)
  have h1_le_QDt : 1 ≤ Qmax * D_cell * ∏ l : Fin r, t_tail l := by
    have h1 : 1 ≤ (A_orig * Matrix.diagonal q_orig * A_origᵀ).det * ∏ l : Fin r, t_tail l := htail
    have h2 : (A_orig * Matrix.diagonal q_orig * A_origᵀ).det * ∏ l : Fin r, t_tail l ≤
        (Qmax * D_cell) * ∏ l : Fin r, t_tail l :=
      mul_le_mul_of_nonneg_right hAQA_le htail_pos.le
    exact h1.trans h2
  have hu_perm_prod : (∏ i : Fin n, u i) = ∏ k : Fin n, u_orig k := Equiv.prod_comp σ u_orig
  have hq_perm_prod : (∏ i : Fin n, q i) = ∏ k : Fin n, q_orig k := Equiv.prod_comp σ q_orig
  have hW_perm : totalW u = ∑ k : Fin n, u_orig k ^ 2 / q_orig k := by
    unfold totalW
    exact Equiv.sum_comp σ (fun k => u_orig k ^ 2 / q_orig k)
  have hH_cert := hH_directW u hu0 hu_bounds hu_anti
  have hq_tail_nn : 0 ≤ totalW u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ :=
    mul_nonneg (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hq_pos i).le)
      (Finset.prod_nonneg fun j _ => (hq_pos _).le)
  have hmain :
      H_directW * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
    rw [← hu_perm_prod]
    calc H_directW * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
        ≤ totalW u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ := hH_cert
      _ ≤ (totalW u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩) *
            (Qmax * D_cell * ∏ l : Fin r, t_tail l) :=
          le_mul_of_one_le_right hq_tail_nn h1_le_QDt
      _ = D_cell * ((Qmax * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩) * totalW u *
            ∏ l : Fin r, t_tail l) := by ring
      _ = D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) := by
          rw [← hq_prod_split, hq_perm_prod, hW_perm]
  have htwoR_nn : 0 ≤ twoR_sq :=
    le_trans (div_nonneg (by positivity) hH_pos.le) htwoR_le
  have hrhs_nn : 0 ≤ D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
      ∏ l : Fin r, t_tail l) := by
    refine mul_nonneg hD_nn (mul_nonneg (mul_nonneg ?_ ?_) htail_pos.le)
    · exact Finset.prod_nonneg fun k _ => (hq_orig_pos k).le
    · exact Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hq_orig_pos k).le
  have hbound :
      4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        twoR_sq * D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
    have hmul := mul_le_mul_of_nonneg_left hmain
      (div_nonneg (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2) hH_pos.le)
    have hlhs : (4 * (n : ℝ) ^ 2 / H_directW) *
        (H_directW * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))) =
        4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) := by
      field_simp [hH_pos.ne']
    rw [hlhs] at hmul
    calc 4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))
        ≤ (4 * (n : ℝ) ^ 2 / H_directW) *
            (D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
              ∏ l : Fin r, t_tail l)) := hmul
      _ ≤ twoR_sq * (D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l)) := mul_le_mul_of_nonneg_right htwoR_le hrhs_nn
      _ = twoR_sq * D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) := by ring
  exact sectionBoundHolds_of_projected_covol hn hmr v hv k₀ hmax z hdet bStar horth hgs
    ht_kz tSum htSum hX_pos htwoR_nn hD_nn hX_le hbound

end DirectWSectionBound

/-! ## §7  W-Sliced Multi-Stage Closure Combinators -/

section WSlicedClosure

/-- Auxiliary chain check for `checkWCover`: each interval starts at `≤ prevHi`, and the last
interval ends at `≥ n / 2`. -/
def checkWCoverAux (n : ℕ) (prevHi : ℚ) : List (ℚ × ℚ) → Bool
  | [] => decide ((n : ℚ) / 2 ≤ prevHi)
  | I :: rest => decide (I.1 ≤ prevHi) && checkWCoverAux n I.2 rest

/-- Checks that `intervals` is nonempty, starts at `≤ 1 / 2`, chains `I_{t+1}.1 ≤ I_t.2`,
and ends at `≥ n / 2`. -/
def checkWCover (n : ℕ) : List (ℚ × ℚ) → Bool
  | [] => false
  | I :: rest => decide (I.1 ≤ 1 / 2) && checkWCoverAux n I.2 rest

private theorem exists_mem_of_checkWCoverAux {n : ℕ} :
    ∀ (rest : List (ℚ × ℚ)) (I : ℚ × ℚ) {W : ℝ},
      (I.1 : ℝ) ≤ W → W ≤ (n : ℝ) / 2 →
      checkWCoverAux n I.2 rest = true →
      ∃ J ∈ I :: rest, (J.1 : ℝ) ≤ W ∧ W ≤ (J.2 : ℝ)
  | [], I, W, hlo, hhi, hchk => by
    unfold checkWCoverAux at hchk
    have hlast : (((n : ℚ) / 2 : ℚ) : ℝ) ≤ (I.2 : ℝ) := by exact_mod_cast decide_eq_true_eq.mp hchk
    push_cast at hlast
    exact ⟨I, List.mem_cons_self, hlo, hhi.trans hlast⟩
  | K :: rest, I, W, hlo, hhi, hchk => by
    unfold checkWCoverAux at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    by_cases hWI : W ≤ (I.2 : ℝ)
    · exact ⟨I, List.mem_cons_self, hlo, hWI⟩
    · push Not at hWI
      have hKlo : (K.1 : ℝ) ≤ W := by
        have h1 : (K.1 : ℝ) ≤ (I.2 : ℝ) := by exact_mod_cast hchk.1
        linarith
      rcases exists_mem_of_checkWCoverAux rest K hKlo hhi hchk.2 with ⟨J, hJ, hJlo, hJhi⟩
      exact ⟨J, List.mem_cons_of_mem I hJ, hJlo, hJhi⟩

/-- Soundness of `checkWCover`: any `W ∈ [1/2, n/2]` lies in some interval `I ∈ intervals`. -/
theorem exists_mem_of_checkWCover {n : ℕ} {intervals : List (ℚ × ℚ)}
    (hcover : checkWCover n intervals = true) {W : ℝ}
    (hW_lo : (1 : ℝ) / 2 ≤ W) (hW_hi : W ≤ (n : ℝ) / 2) :
    ∃ I ∈ intervals, (I.1 : ℝ) ≤ W ∧ W ≤ (I.2 : ℝ) := by
  cases intervals with
  | nil => simp [checkWCover] at hcover
  | cons I rest =>
    unfold checkWCover at hcover
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcover
    have hIlo : (I.1 : ℝ) ≤ W := by
      have h1 : (I.1 : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hcover.1
      push_cast at h1
      linarith
    exact exists_mem_of_checkWCoverAux rest I hIlo hW_hi hcover.2

/-- **W-Sliced Multi-Stage Cell-Table Closure (`staged_cells_w_sliced_log_prod_lt`):**
If `intervals` covers `[1/2, n/2]` (`checkWCover n intervals = true`), `W ∈ [1/2, n/2]`, and for
every interval `I ∈ intervals` whose `[I.1, I.2]` contains `W`, its staged cells close at `B`,
then unconditionally `Real.log (speedProd v : ℝ) < (B : ℝ)`. -/
theorem staged_cells_w_sliced_log_prod_lt
    {n : ℕ} (v : Fin n → ℕ) (W : ℝ)
    (hW : (1 : ℝ) / 2 ≤ W ∧ W ≤ (n : ℝ) / 2)
    (intervals : List (ℚ × ℚ))
    (hcover : checkWCover n intervals = true)
    (B : ℚ)
    (Cell : (ℚ × ℚ) → Type*) (S : (ℚ × ℚ) → ℕ)
    (rank m : ∀ I, Cell I → ℕ) (X : ∀ I, Cell I → ℚ)
    (F_stage : ∀ I, ℕ → ∀ c : Cell I, Fin (m I c) → ℚ)
    (ds : ∀ I, ∀ c : Cell I, Fin (m I c) → ℚ)
    (B' : ∀ I, Cell I → ℚ) (cert : ∀ I, Cell I → Staged.RatLogCert)
    (hcell : ∀ I ∈ intervals, (I.1 : ℝ) ≤ W → W ≤ (I.2 : ℝ) →
      ∃ (c : Cell I) (tSum : Fin (m I c) → ℝ),
        Staged.SectionBoundHolds v (rank I c) (m I c) (X I c) tSum ∧
        (∀ j : Fin (m I c), (F_stage I 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S I, (B : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin (m I c), (F_stage I s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m I c), (F_stage I (s + 1) c j : ℝ) ≤ tSum j)))
    (hfinal : ∀ I ∈ intervals, ∀ c : Cell I,
      Staged.checkCellFinal n (rank I c) (m I c) (X I c)
        (F_stage I (S I) c) (ds I c) (B' I c) B (cert I c) = true) :
    Real.log (speedProd v : ℝ) < (B : ℝ) := by
  rcases exists_mem_of_checkWCover hcover hW.1 hW.2 with ⟨I, hI_mem, hI_lo, hI_hi⟩
  exact Staged.staged_cells_speedProd_log_prod_lt v (rank I) (m I) (X I) (F_stage I) (ds I)
    (B' I) B (cert I) (hcell I hI_mem hI_lo hI_hi) (hfinal I hI_mem)

/-- **W-Sliced Two-Stage `PB → PD` Closure (`staged_cells_w_sliced_pb_pd_closure`):**
Mirrors `TorusRpp.staged_cells_pb_pd_closure` with W-sliced Stage-2 PD cell tables over a
covering interval list `intervals` (`checkWCover n intervals = true`). -/
theorem staged_cells_w_sliced_pb_pd_closure {Cell₁ : Type*} {n S₁ : ℕ}
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (W : ℝ) (hW : (1 : ℝ) / 2 ≤ W ∧ W ≤ (n : ℝ) / 2)
    (D : ℕ) (P : Finset ℕ) (hdvd : (D * ∏ q ∈ P, q) ∣ ∏ i : Fin n, v i)
    (rank₁ m₁ : Cell₁ → ℕ) (X₁ : Cell₁ → ℚ)
    (F₁_stage : ℕ → ∀ c : Cell₁, Fin (m₁ c) → ℚ)
    (ds₁ : ∀ c : Cell₁, Fin (m₁ c) → ℚ)
    (B'₁ : Cell₁ → ℚ) (B_PB : ℚ) (cert₁ : Cell₁ → Staged.RatLogCert)
    (B_prior : ℝ) (hprior : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior)
    (hcell₁ : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior →
      ∃ (c : Cell₁) (tSum : Fin (m₁ c) → ℝ),
        Staged.SectionBoundHolds v (rank₁ c) (m₁ c) (X₁ c) tSum ∧
        (∀ j : Fin (m₁ c), (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (B_PB : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
          (∀ j : Fin (m₁ c), (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m₁ c), (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (hfinal₁ : ∀ c : Cell₁,
      Staged.checkCellFinal n (rank₁ c) (m₁ c) (X₁ c) (F₁_stage S₁ c)
        (ds₁ c) (B'₁ c) B_PB (cert₁ c) = true)
    (intervals : List (ℚ × ℚ)) (hcover : checkWCover n intervals = true)
    (Cell₂ : (ℚ × ℚ) → Type*) (S₂ : (ℚ × ℚ) → ℕ)
    (rank₂ m₂ : ∀ I, Cell₂ I → ℕ) (X₂ : ∀ I, Cell₂ I → ℚ)
    (F₂_stage : ∀ I, ℕ → ∀ c : Cell₂ I, Fin (m₂ I c) → ℚ)
    (ds₂ : ∀ I, ∀ c : Cell₂ I, Fin (m₂ I c) → ℚ)
    (B'₂ : ∀ I, Cell₂ I → ℚ) (B_target B_scen : ℚ) (cert₂ : ∀ I, Cell₂ I → Staged.RatLogCert)
    (hB_target : (B_target : ℝ) ≤ Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ))
    (hcell₂ : ∀ I ∈ intervals, (I.1 : ℝ) ≤ W → W ≤ (I.2 : ℝ) →
      Real.log (∏ i : Fin n, (v i : ℝ)) < (B_PB : ℝ) →
      (∀ q ∈ P, q ∣ ∏ i : Fin n, v i) →
      ∃ (c : Cell₂ I) (tSum : Fin (m₂ I c) → ℝ),
        Staged.SectionBoundHolds v (rank₂ I c) (m₂ I c) (X₂ I c) tSum ∧
        (∀ j : Fin (m₂ I c), (F₂_stage I 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ I, (B_target : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
          (∀ j : Fin (m₂ I c), (F₂_stage I s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m₂ I c), (F₂_stage I (s + 1) c j : ℝ) ≤ tSum j)))
    (hfinal₂ : ∀ I ∈ intervals, ∀ c : Cell₂ I,
      Staged.checkCellFinal n (rank₂ I c) (m₂ I c) (X₂ I c) (F₂_stage I (S₂ I) c)
        (ds₂ I c) (B'₂ I c) B_scen (cert₂ I c) = true) :
    Real.log (∏ i : Fin n, (v i : ℝ)) < (B_PB : ℝ) ∧
      Real.log (∏ i : Fin n, (v i : ℝ)) < max (B_scen : ℝ) (B_target : ℝ) := by
  rcases exists_mem_of_checkWCover hcover hW.1 hW.2 with ⟨I, hI_mem, hI_lo, hI_hi⟩
  exact TorusRpp.staged_cells_pb_pd_closure v hv D P hdvd
    rank₁ m₁ X₁ F₁_stage ds₁ B'₁ B_PB cert₁ B_prior hprior hcell₁ hfinal₁
    (rank₂ I) (m₂ I) (X₂ I) (F₂_stage I) (ds₂ I) (B'₂ I) B_target B_scen (cert₂ I)
    hB_target (hcell₂ I hI_mem hI_lo hI_hi) (hfinal₂ I hI_mem)

/-- Direct contradiction form of `staged_cells_w_sliced_pb_pd_closure` when
`max B_scen B_target < Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ)`. -/
theorem staged_cells_w_sliced_pb_pd_contradiction {Cell₁ : Type*} {n S₁ : ℕ}
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (W : ℝ) (hW : (1 : ℝ) / 2 ≤ W ∧ W ≤ (n : ℝ) / 2)
    (D : ℕ) (P : Finset ℕ) (hdvd : (D * ∏ q ∈ P, q) ∣ ∏ i : Fin n, v i)
    (rank₁ m₁ : Cell₁ → ℕ) (X₁ : Cell₁ → ℚ)
    (F₁_stage : ℕ → ∀ c : Cell₁, Fin (m₁ c) → ℚ)
    (ds₁ : ∀ c : Cell₁, Fin (m₁ c) → ℚ)
    (B'₁ : Cell₁ → ℚ) (B_PB : ℚ) (cert₁ : Cell₁ → Staged.RatLogCert)
    (B_prior : ℝ) (hprior : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior)
    (hcell₁ : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior →
      ∃ (c : Cell₁) (tSum : Fin (m₁ c) → ℝ),
        Staged.SectionBoundHolds v (rank₁ c) (m₁ c) (X₁ c) tSum ∧
        (∀ j : Fin (m₁ c), (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (B_PB : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
          (∀ j : Fin (m₁ c), (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m₁ c), (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (hfinal₁ : ∀ c : Cell₁,
      Staged.checkCellFinal n (rank₁ c) (m₁ c) (X₁ c) (F₁_stage S₁ c)
        (ds₁ c) (B'₁ c) B_PB (cert₁ c) = true)
    (intervals : List (ℚ × ℚ)) (hcover : checkWCover n intervals = true)
    (Cell₂ : (ℚ × ℚ) → Type*) (S₂ : (ℚ × ℚ) → ℕ)
    (rank₂ m₂ : ∀ I, Cell₂ I → ℕ) (X₂ : ∀ I, Cell₂ I → ℚ)
    (F₂_stage : ∀ I, ℕ → ∀ c : Cell₂ I, Fin (m₂ I c) → ℚ)
    (ds₂ : ∀ I, ∀ c : Cell₂ I, Fin (m₂ I c) → ℚ)
    (B'₂ : ∀ I, Cell₂ I → ℚ) (B_target B_scen : ℚ) (cert₂ : ∀ I, Cell₂ I → Staged.RatLogCert)
    (hcell₂ : ∀ I ∈ intervals, (I.1 : ℝ) ≤ W → W ≤ (I.2 : ℝ) →
      Real.log (∏ i : Fin n, (v i : ℝ)) < (B_PB : ℝ) →
      (∀ q ∈ P, q ∣ ∏ i : Fin n, v i) →
      ∃ (c : Cell₂ I) (tSum : Fin (m₂ I c) → ℝ),
        Staged.SectionBoundHolds v (rank₂ I c) (m₂ I c) (X₂ I c) tSum ∧
        (∀ j : Fin (m₂ I c), (F₂_stage I 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ I, (B_target : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
          (∀ j : Fin (m₂ I c), (F₂_stage I s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m₂ I c), (F₂_stage I (s + 1) c j : ℝ) ≤ tSum j)))
    (hfinal₂ : ∀ I ∈ intervals, ∀ c : Cell₂ I,
      Staged.checkCellFinal n (rank₂ I c) (m₂ I c) (X₂ I c) (F₂_stage I (S₂ I) c)
        (ds₂ I c) (B'₂ I c) B_scen (cert₂ I c) = true)
    (hnum : max (B_scen : ℝ) (B_target : ℝ) < Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ)) :
    False := by
  rcases exists_mem_of_checkWCover hcover hW.1 hW.2 with ⟨I, hI_mem, hI_lo, hI_hi⟩
  exact TorusRpp.staged_cells_pb_pd_contradiction v hv D P hdvd
    rank₁ m₁ X₁ F₁_stage ds₁ B'₁ B_PB cert₁ B_prior hprior hcell₁ hfinal₁
    (rank₂ I) (m₂ I) (X₂ I) (F₂_stage I) (ds₂ I) (B'₂ I) B_target B_scen (cert₂ I)
    (hcell₂ I hI_mem hI_lo hI_hi) (hfinal₂ I hI_mem) hnum

/-- End-to-end `LonelyRunner.LonelyRunnerPosInt n (1 / (n + 1))` deduction from W-sliced
two-stage cell-table `PB → PD` closure. -/
theorem lonelyRunnerPosInt_of_staged_cells_w_sliced_pb_pd {Cell₁ : Type*} {n S₁ : ℕ}
    (hn : 0 < n)
    (D : ℕ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ ¬ q ∣ D)
    (hD : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ P, q ∣ speedProd v)
    (rank₁ m₁ : Cell₁ → ℕ) (X₁ : Cell₁ → ℚ)
    (F₁_stage : ℕ → ∀ c : Cell₁, Fin (m₁ c) → ℚ)
    (ds₁ : ∀ c : Cell₁, Fin (m₁ c) → ℚ)
    (B'₁ : Cell₁ → ℚ) (B_PB : ℚ) (cert₁ : Cell₁ → Staged.RatLogCert)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : Cell₁) (tSum : Fin (m₁ c) → ℝ),
        Staged.SectionBoundHolds v (rank₁ c) (m₁ c) (X₁ c) tSum ∧
        (∀ j : Fin (m₁ c), (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (B_PB : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin (m₁ c), (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m₁ c), (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (hfinal₁ : ∀ c : Cell₁,
      Staged.checkCellFinal n (rank₁ c) (m₁ c) (X₁ c) (F₁_stage S₁ c)
        (ds₁ c) (B'₁ c) B_PB (cert₁ c) = true)
    (intervals : List (ℚ × ℚ)) (hcover : checkWCover n intervals = true)
    (Cell₂ : (ℚ × ℚ) → Type*) (S₂ : (ℚ × ℚ) → ℕ)
    (rank₂ m₂ : ∀ I, Cell₂ I → ℕ) (X₂ : ∀ I, Cell₂ I → ℚ)
    (F₂_stage : ∀ I, ℕ → ∀ c : Cell₂ I, Fin (m₂ I c) → ℚ)
    (ds₂ : ∀ I, ∀ c : Cell₂ I, Fin (m₂ I c) → ℚ)
    (B'₂ : ∀ I, Cell₂ I → ℚ) (B_target B_scen : ℚ) (cert₂ : ∀ I, Cell₂ I → Staged.RatLogCert)
    (hcell₂ : ∀ I ∈ intervals, ∀ v : Fin n → ℕ, ∀ k₀ : Fin n, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (I.1 : ℝ) ≤ totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalW (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (I.2 : ℝ) →
      Real.log (speedProd v : ℝ) < (B_PB : ℝ) →
      (∀ q ∈ P, q ∣ speedProd v) →
      ∃ (c : Cell₂ I) (tSum : Fin (m₂ I c) → ℝ),
        Staged.SectionBoundHolds v (rank₂ I c) (m₂ I c) (X₂ I c) tSum ∧
        (∀ j : Fin (m₂ I c), (F₂_stage I 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ I, (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin (m₂ I c), (F₂_stage I s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m₂ I c), (F₂_stage I (s + 1) c j : ℝ) ≤ tSum j)))
    (hfinal₂ : ∀ I ∈ intervals, ∀ c : Cell₂ I,
      Staged.checkCellFinal n (rank₂ I c) (m₂ I c) (X₂ I c) (F₂_stage I (S₂ I) c)
        (ds₂ I c) (B'₂ I c) B_scen (cert₂ I c) = true)
    (hnum : max (B_scen : ℝ) (B_target : ℝ) < Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ)) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  refine lonelyRunnerPosInt_of_lrc (lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / M
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hk₀_max i (Finset.mem_univ i)))⟩
  have hW_bounds : (1 : ℝ) / 2 ≤ totalW u ∧ totalW u ≤ (n : ℝ) / 2 := by
    have hterm_nn : ∀ i : Fin n, 0 ≤ u i ^ 2 / Staged.speedWeight (u i) := fun i =>
      div_nonneg (sq_nonneg _) (Staged.speedWeight_pos (hu_bounds i).1 (hu_bounds i).2).le
    have hk0_eq : u k₀ ^ 2 / Staged.speedWeight (u k₀) = 1 / 2 := by
      have huk0 : u k₀ = 1 := div_self hM_pos.ne'
      rw [huk0]; unfold Staged.speedWeight; norm_num
    refine ⟨?_, ?_⟩
    · rw [← hk0_eq]
      exact Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ k₀)
    · calc totalW u
          ≤ ∑ _i : Fin n, (1 : ℝ) / 2 :=
            Finset.sum_le_sum fun i _ =>
              Staged.sq_div_speedWeight_le_half (hu_bounds i).1.le (hu_bounds i).2
        _ = (n : ℝ) / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hdvd : (D * ∏ q ∈ P, q) ∣ ∏ i : Fin n, v i :=
    mul_prod_dvd_of_dvd_coprime hP
      (by simpa [Staged.speedProd_eq_prod] using hD v hv hprim)
      (fun q hqP => by simpa [Staged.speedProd_eq_prod] using hq v hv hprim q hqP)
  have hpr : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior := by
    simpa [Staged.cast_speedProd_eq_prod] using hprior v hv hprim
  have hc₁ : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior →
      ∃ (c : Cell₁) (tSum : Fin (m₁ c) → ℝ),
        Staged.SectionBoundHolds v (rank₁ c) (m₁ c) (X₁ c) tSum ∧
        (∀ j : Fin (m₁ c), (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (B_PB : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
          (∀ j : Fin (m₁ c), (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m₁ c), (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)) := by
    intro h
    simpa [Staged.cast_speedProd_eq_prod] using
      hcell₁ v hv hprim (by simpa [Staged.cast_speedProd_eq_prod] using h)
  have hc₂ : ∀ I ∈ intervals, (I.1 : ℝ) ≤ totalW u → totalW u ≤ (I.2 : ℝ) →
      Real.log (∏ i : Fin n, (v i : ℝ)) < (B_PB : ℝ) →
      (∀ q ∈ P, q ∣ ∏ i : Fin n, v i) →
      ∃ (c : Cell₂ I) (tSum : Fin (m₂ I c) → ℝ),
        Staged.SectionBoundHolds v (rank₂ I c) (m₂ I c) (X₂ I c) tSum ∧
        (∀ j : Fin (m₂ I c), (F₂_stage I 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂ I, (B_target : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
          (∀ j : Fin (m₂ I c), (F₂_stage I s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m₂ I c), (F₂_stage I (s + 1) c j : ℝ) ≤ tSum j)) := by
    intro I hI hIlo hIhi hPB hPq
    simpa [Staged.cast_speedProd_eq_prod] using
      hcell₂ I hI v k₀ (fun i => hk₀_max i (Finset.mem_univ i)) hv hprim hIlo hIhi
        (by simpa [Staged.cast_speedProd_eq_prod] using hPB)
        (fun q hqP => by simpa [Staged.speedProd_eq_prod] using hPq q hqP)
  exact staged_cells_w_sliced_pb_pd_contradiction v hv.1 (totalW u) hW_bounds D P hdvd
    rank₁ m₁ X₁ F₁_stage ds₁ B'₁ B_PB cert₁ B_prior hpr hc₁ hfinal₁
    intervals hcover Cell₂ S₂ rank₂ m₂ X₂ F₂_stage ds₂ B'₂ B_target B_scen cert₂
    hc₂ hfinal₂ hnum

end WSlicedClosure

end LonelyRunner.SchurShapeW
