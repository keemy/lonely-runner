module

public import Mathlib
public import LonelyRunner.Sieve.CubeSharpCore
public import LonelyRunner.Sieve.GcdShiftGen

@[expose] public section

/-!
# Breakthrough #2: Universal (`∀ n`) Quartic Metric `Mix(.50, 1/4)`, Stage-2 `Lagrange-(C, E')`, Inductive Subset-GCD `Dmax` & `W`-Coupled `th2`

Additive pure-kernel Lean `v4.37.0-rc1` module formalizing all four components of Campaign D
Breakthrough #2:

1. **§1  `Mix(.50, 1/4)` Quartic Speed-Weight Metric (`q(u) = 1 + u^{1/4}`, `Q_max = 2`, `w_max = 1/2`):**
   - Rational reparametrization `t = u^{1/4} ∈ (0, 1]`, `u = t⁴`, `q(t) = 1 + t`,
     `w(t) = t⁸ / (1 + t)`, preserving `RelationRankTierB`'s `w_max = 1/2` threshold.
   - Strict concavity of `q(w)` via `w'(t) = t⁷(8 + 7t)/(1 + t)² > 0` and
     `w''(t) = t⁶(56 + 96t + 42t²)/(1 + t)³ > 0` (`positivity`), exact tangent dominance,
     Jensen's inequality `sum_speedWeightQuartic_le_card_mul_of_avg`, and global convexity of
     `u² = t⁸` in `w(t)` (`sq_ge_jensen_tangent_quartic`).
   - Exact sharp `M_n = 2⁻ⁿ` (`n ≤ 15`) and `8⁸ (n - 8)^{n-8} / nⁿ` (`n ≥ 16`)
     (`speedSq_div_speedWeightQuartic_pow_le`).
   - Binary-search rational ceiling `qQuarticOfWUpQ` and `W`-coupled `q`-product bounds
     `prod_qQuartic_subset_not_mem_le_of_totalW`, `prod_qQuartic_subset_le_of_totalW`.
2. **§2  Exact 1-Variable Calculus `H_W` Certifiers (`QuarticCalcNegCert`, `QuarticCalcPosCert`):**
   - Pure-rational `O(1)` unimodal stationary-point certifiers `checkQuarticBotCalculusNeg` /
     `checkQuarticBotCalculusPos`, pointwise soundness `botCoordQuarticCalcNeg_ge` /
     `botCoordQuarticCalcPos_ge`, and Direct-W / Schur-W Jensen theorems
     (`direct_W_quartic_pos_of_calc`, `direct_W_quartic_neg_of_calc`,
     `schur_W_jensen_quartic_pos_of_calc`, `schur_W_jensen_quartic_neg_of_calc`).
3. **§3  Stage-2 `Lagrange-(C, E')` Theorem (Theorem 4.1) & Unimodal Rational Bracket Certifiers:**
   - Endpoint convexity `exp_linear_div_pow_le_max_endpoints` (`f''(W) = m / W² ≥ 0`).
   - General and sharp (`k₀ ∉ C`, `E' = Cᶜ \ {k₀}`) decoupled exponential-multiplier bounds
     `stage2_lagrange_general_quartic` and `stage2_lagrange_sharp_quartic`.
   - Zero-`Real.sqrt`, `decide +kernel`-checkable unimodal 1-variable rational bracket certifiers
     for `M_in(μ)`, `M_out(μ)`, and endpoint exponentials (`checkLagrangeMinCert`,
     `checkLagrangeMoutCert`, `checkExpEndpointCert`, `checkStage2LagrangeSplitCert`).
4. **§4  Inductive Subset-GCD `Dmax` & Kernel-Checked Tables (`n = 11..20`):**
   - Sound subset-GCD recurrence `gcd_le_subsetDmax_of_table` enforcing
     `S.gcd (fun j => gcd d (v j)) ≤ Dmax(n, e - |S|)` over all nonempty `S ⊆ Cᶜ`.
   - `decide +kernel`-verified sharpened tables `subsetDmaxTable` for `n = 11..20`, including
     `[1, 1, 2, 4, 8, 24, 80]` (`n = 17, 18`) and `[1, 1, 2, 4, 8, 24, 72]` (`n = 19, 20`).
5. **§5  `W`-Coupled `th2` Tightening Helper:**
   - 3-line `Q_max^j → qProdCapWQuartic M W_hi j` Stage-2 tightening lemma
     `inv_prod_qQuartic_subset_ge_of_totalW` and `classWeightShareQuartic_le_th2_W`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.QuarticSharpCore

open scoped BigOperators Matrix
open LonelyRunner
open LonelyRunner.LinearMetricW
open LonelyRunner.CubeSharpCore
open LonelyRunner.GcdShiftGen

set_option exponentiation.threshold 8192

/-! ## §1  `Mix(.50, 1/4)` Quartic Speed-Weight Metric (`q(u) = 1 + u^{1/4}`) -/

section QuarticMetricCore

/-- Nonnegative fourth root `(max 0 u)^(1/4)` (equals `u^(1/4)` for all `u ≥ 0`). -/
noncomputable def qdrtPos (u : ℝ) : ℝ := (max 0 u) ^ ((1 : ℝ) / 4)

/-- `t`-reparametrized quartic speed weight `q_T(t) = 1 + t` (linear!). -/
noncomputable def speedWeightQuarticT (t : ℝ) : ℝ := 1 + t

/-- Exact rational counterpart of `speedWeightQuarticT`: `1 + t`. -/
def speedWeightQuarticTQ (t : ℚ) : ℚ := 1 + t

/-- `Mix(.50, 1/4)` speed weight `q_quartic(u) = 1 + u^{1/4}` (`Q_max = 2`, `w_max = 1/2`). -/
noncomputable def speedWeightQuartic (u : ℝ) : ℝ := 1 + qdrtPos u

/-- `Mix(.50, 1/4)` coordinate weight `w_quartic(u) = u² / q_quartic(u)`. -/
noncomputable def rppWQuartic (u : ℝ) : ℝ := u ^ 2 / speedWeightQuartic u

/-- `t = u^{1/4}` reparametrization of `w_quartic(u)`: `w_T(t) = t⁸ / (1 + t)`. -/
noncomputable def rppWQuarticT (t : ℝ) : ℝ := t ^ 8 / speedWeightQuarticT t

/-- Exact rational counterpart of `rppWQuarticT`: `t⁸ / (1 + t)`. -/
def rppWQuarticTQ (t : ℚ) : ℚ := t ^ 8 / speedWeightQuarticTQ t

/-- Total normalized weight `W_quartic(u) = ∑ i, w_quartic(u i)`. -/
noncomputable def totalWQuartic {n : ℕ} (u : Fin n → ℝ) : ℝ := ∑ i : Fin n, rppWQuartic (u i)

/-- Parallel-class weight share `ρ_quartic(C) = (∑_{i ∈ C} w_quartic(u i)) / totalWQuartic u`. -/
noncomputable def classWeightShareQuartic {n : ℕ} (u : Fin n → ℝ) (C : Finset (Fin n)) : ℝ :=
  (∑ i ∈ C, rppWQuartic (u i)) / totalWQuartic u

/-- First derivative `w'(t) = t⁷ (8 + 7 t) / (1 + t)²` of `rppWQuarticT`. -/
noncomputable def rppWQuarticTDeriv (t : ℝ) : ℝ := t ^ 7 * (8 + 7 * t) / (1 + t) ^ 2

/-- Second derivative `w''(t) = t⁶ (56 + 96 t + 42 t²) / (1 + t)³` of `rppWQuarticT`. -/
noncomputable def rppWQuarticTDeriv2 (t : ℝ) : ℝ :=
  t ^ 6 * (56 + 96 * t + 42 * t ^ 2) / (1 + t) ^ 3

/-- Tangent slope `dq/dw = (w'(t₀))⁻¹ = (1 + t₀)² / (t₀⁷ (8 + 7 t₀))` at `t₀ > 0`. -/
noncomputable def qOfWQuarticSlope (t₀ : ℝ) : ℝ := (rppWQuarticTDeriv t₀)⁻¹

theorem qdrtPos_nonneg (u : ℝ) : 0 ≤ qdrtPos u :=
  Real.rpow_nonneg (le_max_left 0 u) _

theorem qdrtPos_zero : qdrtPos 0 = 0 := by
  unfold qdrtPos; norm_num

theorem qdrtPos_one : qdrtPos 1 = 1 := by
  unfold qdrtPos; norm_num

theorem qdrtPos_pos {u : ℝ} (hu : 0 < u) : 0 < qdrtPos u := by
  unfold qdrtPos
  rw [max_eq_right hu.le]
  exact Real.rpow_pos_of_pos hu _

theorem qdrtPos_mono {a b : ℝ} (hab : a ≤ b) : qdrtPos a ≤ qdrtPos b :=
  Real.rpow_le_rpow (le_max_left 0 a) (max_le_max_left 0 hab) (by norm_num)

theorem qdrtPos_pow_four {t : ℝ} (ht0 : 0 ≤ t) : qdrtPos (t ^ 4) = t := by
  unfold qdrtPos
  rw [max_eq_right (pow_nonneg ht0 4), ← Real.rpow_natCast t 4, ← Real.rpow_mul ht0]
  norm_num

theorem pow_four_qdrtPos {u : ℝ} (hu0 : 0 ≤ u) : (qdrtPos u) ^ 4 = u := by
  unfold qdrtPos
  rw [max_eq_right hu0, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hu0]
  norm_num

theorem speedWeightQuarticTQ_cast (t : ℚ) :
    ((speedWeightQuarticTQ t : ℚ) : ℝ) = speedWeightQuarticT (t : ℝ) := by
  unfold speedWeightQuarticTQ speedWeightQuarticT; push_cast; rfl

theorem rppWQuarticTQ_cast (t : ℚ) :
    ((rppWQuarticTQ t : ℚ) : ℝ) = rppWQuarticT (t : ℝ) := by
  unfold rppWQuarticTQ rppWQuarticT
  rw [Rat.cast_div, Rat.cast_pow, speedWeightQuarticTQ_cast]

theorem speedWeightQuarticT_pos {t : ℝ} (ht0 : 0 ≤ t) : 0 < speedWeightQuarticT t := by
  unfold speedWeightQuarticT; linarith

theorem one_le_speedWeightQuarticT {t : ℝ} (ht0 : 0 ≤ t) : 1 ≤ speedWeightQuarticT t := by
  unfold speedWeightQuarticT; linarith

theorem speedWeightQuarticT_mono {a b : ℝ} (hab : a ≤ b) :
    speedWeightQuarticT a ≤ speedWeightQuarticT b := by
  unfold speedWeightQuarticT; linarith

theorem speedWeightQuartic_eq_T_qdrt (u : ℝ) :
    speedWeightQuartic u = speedWeightQuarticT (qdrtPos u) := rfl

theorem speedWeightQuartic_pow_four {t : ℝ} (ht0 : 0 ≤ t) :
    speedWeightQuartic (t ^ 4) = speedWeightQuarticT t := by
  unfold speedWeightQuartic speedWeightQuarticT
  rw [qdrtPos_pow_four ht0]

theorem rppWQuartic_eq_rppWQuarticT {u : ℝ} (hu0 : 0 ≤ u) :
    rppWQuartic u = rppWQuarticT (qdrtPos u) := by
  unfold rppWQuartic rppWQuarticT speedWeightQuartic speedWeightQuarticT
  have h4 : (qdrtPos u) ^ 4 = u := pow_four_qdrtPos hu0
  have h8 : (qdrtPos u) ^ 8 = u ^ 2 := by
    calc (qdrtPos u) ^ 8 = ((qdrtPos u) ^ 4) ^ 2 := by ring
      _ = u ^ 2 := by rw [h4]
  rw [h8]

theorem rppWQuartic_pow_four {t : ℝ} (ht0 : 0 ≤ t) :
    rppWQuartic (t ^ 4) = rppWQuarticT t := by
  rw [rppWQuartic_eq_rppWQuarticT (pow_nonneg ht0 4), qdrtPos_pow_four ht0]

theorem speedWeightQuartic_pos (u : ℝ) : 0 < speedWeightQuartic u := by
  unfold speedWeightQuartic
  have h : 0 ≤ qdrtPos u := qdrtPos_nonneg u
  linarith

theorem one_le_speedWeightQuartic (u : ℝ) : 1 ≤ speedWeightQuartic u := by
  unfold speedWeightQuartic
  have h : 0 ≤ qdrtPos u := qdrtPos_nonneg u
  linarith

theorem speedWeightQuartic_le_qMax {u : ℝ} (hu1 : u ≤ 1) : speedWeightQuartic u ≤ 2 := by
  unfold speedWeightQuartic
  have h : qdrtPos u ≤ 1 := (qdrtPos_mono hu1).trans_eq qdrtPos_one
  linarith

theorem speedWeightQuartic_one : speedWeightQuartic 1 = 2 := by
  unfold speedWeightQuartic
  rw [qdrtPos_one]
  norm_num

theorem speedWeightQuartic_mono {a b : ℝ} (hab : a ≤ b) :
    speedWeightQuartic a ≤ speedWeightQuartic b := by
  unfold speedWeightQuartic
  have h := qdrtPos_mono hab
  linarith

theorem rppWQuarticT_zero : rppWQuarticT 0 = 0 := by
  unfold rppWQuarticT speedWeightQuarticT; norm_num

theorem rppWQuarticT_one : rppWQuarticT 1 = 1 / 2 := by
  unfold rppWQuarticT speedWeightQuarticT; norm_num

theorem rppWQuartic_zero : rppWQuartic 0 = 0 := by
  unfold rppWQuartic speedWeightQuartic; norm_num

theorem rppWQuartic_one : rppWQuartic 1 = 1 / 2 := by
  unfold rppWQuartic; rw [speedWeightQuartic_one]; norm_num

theorem rppWQuarticT_nonneg {t : ℝ} (ht0 : 0 ≤ t) : 0 ≤ rppWQuarticT t :=
  div_nonneg (by positivity) (speedWeightQuarticT_pos ht0).le

theorem rppWQuartic_nonneg (u : ℝ) : 0 ≤ rppWQuartic u :=
  div_nonneg (sq_nonneg u) (speedWeightQuartic_pos u).le

theorem rppWQuartic_pos {u : ℝ} (hu0 : 0 < u) : 0 < rppWQuartic u :=
  div_pos (sq_pos_of_pos hu0) (speedWeightQuartic_pos u)

/-! ### Exact Derivatives & Strict Concavity of `q(w)` via `positivity` -/

/-- Exact first derivative `w'(t) = t⁷ (8 + 7 t) / (1 + t)²` on `[0, ∞)`. -/
theorem hasDerivAt_rppWQuarticT {t : ℝ} (ht0 : 0 ≤ t) :
    HasDerivAt rppWQuarticT (rppWQuarticTDeriv t) t := by
  have hq : 1 + t ≠ 0 := by linarith
  unfold rppWQuarticT speedWeightQuarticT rppWQuarticTDeriv
  have hd_num : HasDerivAt (fun x : ℝ => x ^ 8) (8 * t ^ 7) t := by
    simpa using hasDerivAt_pow 8 t
  have hd_den : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
  refine (hd_num.div hd_den hq).congr_deriv ?_
  field_simp [hq]; ring

/-- Exact second derivative `w''(t) = t⁶ (56 + 96 t + 42 t²) / (1 + t)³` on `[0, ∞)`. -/
theorem hasDerivAt_rppWQuarticTDeriv {t : ℝ} (ht0 : 0 ≤ t) :
    HasDerivAt rppWQuarticTDeriv (rppWQuarticTDeriv2 t) t := by
  have hq : 1 + t ≠ 0 := by linarith
  have hq2 : (1 + t) ^ 2 ≠ 0 := pow_ne_zero 2 hq
  unfold rppWQuarticTDeriv rppWQuarticTDeriv2
  have hd_num : HasDerivAt (fun x : ℝ => x ^ 7 * (8 + 7 * x)) (56 * t ^ 6 + 56 * t ^ 7) t := by
    have h1 : HasDerivAt (fun x : ℝ => 8 * x ^ 7 + 7 * x ^ 8)
        (8 * (7 * t ^ 6) + 7 * (8 * t ^ 7)) t :=
      ((hasDerivAt_pow 7 t).const_mul 8).add ((hasDerivAt_pow 8 t).const_mul 7)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)).congr_deriv ?_
    ring
  have hd_den : HasDerivAt (fun x : ℝ => (1 + x) ^ 2) (2 * (1 + t)) t := by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    exact (h1.pow 2).congr_deriv (by ring)
  refine (hd_num.div hd_den hq2).congr_deriv ?_
  field_simp [hq]; ring

/-- `w'(t) > 0` on `(0, ∞)` — literally `by positivity`! -/
theorem rppWQuarticTDeriv_pos {t : ℝ} (ht : 0 < t) : 0 < rppWQuarticTDeriv t := by
  unfold rppWQuarticTDeriv; positivity

/-- `w''(t) > 0` on `(0, ∞)` — literally `by positivity`! -/
theorem rppWQuarticTDeriv2_pos {t : ℝ} (ht : 0 < t) : 0 < rppWQuarticTDeriv2 t := by
  unfold rppWQuarticTDeriv2; positivity

/-- `w(t) = t⁸ / (1 + t)` is strictly increasing on `[0, ∞)`. -/
theorem rppWQuarticT_strictMonoOn : StrictMonoOn rppWQuarticT (Set.Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun t ht => (hasDerivAt_rppWQuarticT ht).continuousAt.continuousWithinAt)
    (fun t ht => by
      have ht' : 0 < t := by simpa [interior_Ici] using ht
      rw [(hasDerivAt_rppWQuarticT ht'.le).deriv]
      exact rppWQuarticTDeriv_pos ht')

theorem rppWQuarticT_strictMono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) :
    rppWQuarticT a < rppWQuarticT b :=
  rppWQuarticT_strictMonoOn ha0 (ha0.trans hab.le) hab

theorem rppWQuarticT_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) :
    rppWQuarticT a ≤ rppWQuarticT b :=
  rppWQuarticT_strictMonoOn.monotoneOn ha0 (ha0.trans hab) hab

theorem rppWQuartic_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) :
    rppWQuartic a ≤ rppWQuartic b := by
  have hb0 : 0 ≤ b := le_trans ha0 hab
  rw [rppWQuartic_eq_rppWQuarticT ha0, rppWQuartic_eq_rppWQuarticT hb0]
  exact rppWQuarticT_mono (qdrtPos_nonneg a) (qdrtPos_mono hab)

theorem rppWQuartic_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ rppWQuartic u ∧ rppWQuartic u ≤ 1 / 2 :=
  ⟨rppWQuartic_nonneg u, (rppWQuartic_mono hu0 hu1).trans_eq rppWQuartic_one⟩

/-- `w_max = 1/2` gives `1/2 ≤ totalWQuartic u ≤ n / 2` (exact `RelationRankTierB` compatibility). -/
theorem totalWQuartic_bounds {n : ℕ} {u : Fin n → ℝ}
    (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (k₀ : Fin n) (hk₀ : u k₀ = 1) :
    (1 / 2 : ℝ) ≤ totalWQuartic u ∧ totalWQuartic u ≤ (1 / 2 : ℝ) * (n : ℝ) := by
  constructor
  · have hsingle : rppWQuartic (u k₀) ≤ ∑ i : Fin n, rppWQuartic (u i) :=
      Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) (Finset.mem_univ k₀)
    simpa [totalWQuartic, hk₀, rppWQuartic_one] using hsingle
  · calc totalWQuartic u = ∑ i : Fin n, rppWQuartic (u i) := rfl
      _ ≤ ∑ _i : Fin n, (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
      _ = (1 / 2 : ℝ) * (n : ℝ) := by simp [mul_comm]

/-- `w'(t)` is strictly increasing on `[0, ∞)` (since `w''(t) > 0` on `(0, ∞)`). -/
theorem rppWQuarticTDeriv_strictMonoOn : StrictMonoOn rppWQuarticTDeriv (Set.Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun t ht => (hasDerivAt_rppWQuarticTDeriv ht).continuousAt.continuousWithinAt)
    (fun t ht => by
      have ht' : 0 < t := by simpa [interior_Ici] using ht
      rw [(hasDerivAt_rppWQuarticTDeriv ht'.le).deriv]
      exact rppWQuarticTDeriv2_pos ht')

/-- **Strict Concavity of `q(w)` (`qOfWQuarticSlope_strictAntiOn`):**
Since `q(t) = 1 + t` is linear, `dq/dw = (w'(t))⁻¹` is strictly decreasing on `(0, ∞)`. -/
theorem qOfWQuarticSlope_strictAntiOn : StrictAntiOn qOfWQuarticSlope (Set.Ioi 0) := by
  intro a ha b hb hab
  unfold qOfWQuarticSlope
  exact inv_strictAnti₀ (rppWQuarticTDeriv_pos ha)
    (rppWQuarticTDeriv_strictMonoOn (le_of_lt ha) (le_of_lt hb) hab)

/-- **Strict Convexity of `w(t)` (`rppWQuarticT_ge_tangent`):**
For every `t₀ ≥ 0` and `t ≥ 0`, `w(t₀) + w'(t₀) (t - t₀) ≤ w(t)` (with strict inequality for `t ≠ t₀`). -/
theorem rppWQuarticT_ge_tangent {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : 0 ≤ t) :
    rppWQuarticT t₀ + rppWQuarticTDeriv t₀ * (t - t₀) ≤ rppWQuarticT t := by
  let g : ℝ → ℝ := fun x => rppWQuarticT x - rppWQuarticT t₀ - rppWQuarticTDeriv t₀ * (x - t₀)
  have hg_deriv : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt g (rppWQuarticTDeriv x - rppWQuarticTDeriv t₀) x := fun x hx => by
    dsimp [g]
    have h1 := (hasDerivAt_rppWQuarticT hx).sub (hasDerivAt_const x (rppWQuarticT t₀))
    have h2 : HasDerivAt (fun y => rppWQuarticTDeriv t₀ * (y - t₀)) (rppWQuarticTDeriv t₀) x := by
      simpa using ((hasDerivAt_id x).sub (hasDerivAt_const x t₀)).const_mul (rppWQuarticTDeriv t₀)
    exact (h1.sub h2).congr_deriv (by ring)
  have hg0 : g t₀ = 0 := by dsimp [g]; ring
  rcases le_total t₀ t with hle | hle
  · have hmono : MonotoneOn g (Set.Icc t₀ t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc t₀ t)
        (fun x hx => (hg_deriv x (ht₀.trans hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => (hg_deriv x (ht₀.trans (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hx' := interior_subset hx
          rw [(hg_deriv x (ht₀.trans hx'.1)).deriv]
          exact sub_nonneg.mpr (rppWQuarticTDeriv_strictMonoOn.monotoneOn ht₀ (ht₀.trans hx'.1) hx'.1))
    have h := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    rw [hg0] at h; dsimp [g] at h; linarith
  · have hanti : AntitoneOn g (Set.Icc t t₀) :=
      antitoneOn_of_deriv_nonpos (convex_Icc t t₀)
        (fun x hx => (hg_deriv x (ht.trans hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => (hg_deriv x (ht.trans (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hx' := interior_subset hx
          rw [(hg_deriv x (ht.trans hx'.1)).deriv]
          exact sub_nonpos.mpr (rppWQuarticTDeriv_strictMonoOn.monotoneOn (ht.trans hx'.1) ht₀ hx'.2))
    have h := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    rw [hg0] at h; dsimp [g] at h; linarith

/-- **Exact Tangent Concavity Inequality (`speedWeightQuarticT_le_tangent`):**
For every `t₀ > 0` and `t ≥ 0`, `q(t) ≤ q(t₀) + (dq/dw)(t₀) * (w(t) - w(t₀))`. -/
theorem speedWeightQuarticT_le_tangent {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 ≤ t) :
    speedWeightQuarticT t ≤
      speedWeightQuarticT t₀ + qOfWQuarticSlope t₀ * (rppWQuarticT t - rppWQuarticT t₀) := by
  have hwd_pos : 0 < rppWQuarticTDeriv t₀ := rppWQuarticTDeriv_pos ht₀
  have htan := rppWQuarticT_ge_tangent ht₀.le ht
  have h1 : rppWQuarticTDeriv t₀ * (t - t₀) ≤ rppWQuarticT t - rppWQuarticT t₀ := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hwd_pos).le
  rw [← mul_assoc, inv_mul_cancel₀ hwd_pos.ne', one_mul] at h2
  unfold speedWeightQuarticT qOfWQuarticSlope
  linarith

/-- IVT existence of `t ∈ [0, 1]` satisfying `rppWQuarticT t = w` for every `w ∈ [0, 1/2]`. -/
theorem exists_rppWQuarticT_eq {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ rppWQuarticT t = w := by
  have hcont : ContinuousOn rppWQuarticT (Set.Icc (0 : ℝ) 1) :=
    fun x hx => (hasDerivAt_rppWQuarticT hx.1).continuousAt.continuousWithinAt
  have hmem : w ∈ Set.Icc (rppWQuarticT 0) (rppWQuarticT 1) := by
    rw [rppWQuarticT_zero, rppWQuarticT_one]; exact ⟨hw0, hw1⟩
  rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem with ⟨t, ht, hteq⟩
  exact ⟨t, ht.1, ht.2, hteq⟩

/-- **Jensen's Inequality for `Mix(.50, 1/4)` (`sum_speedWeightQuartic_le_card_mul_of_avg`):**
If `t₀ ∈ [0, 1]` satisfies `rppWQuarticT t₀ = (∑ i ∈ F, rppWQuartic (u i)) / |F|`, then
`∑ i ∈ F, speedWeightQuartic (u i) ≤ |F| * speedWeightQuarticT t₀`. -/
theorem sum_speedWeightQuartic_le_card_mul_of_avg {ι : Type*} (F : Finset ι) (hF : F.Nonempty)
    (u : ι → ℝ) (hu : ∀ i ∈ F, 0 ≤ u i ∧ u i ≤ 1)
    {t₀ : ℝ} (ht₀0 : 0 ≤ t₀)
    (havg : rppWQuarticT t₀ = (∑ i ∈ F, rppWQuartic (u i)) / (F.card : ℝ)) :
    ∑ i ∈ F, speedWeightQuartic (u i) ≤ (F.card : ℝ) * speedWeightQuarticT t₀ := by
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hsum_w : ∑ i ∈ F, rppWQuartic (u i) = (F.card : ℝ) * rppWQuarticT t₀ := by
    rw [havg, mul_div_cancel₀ _ hcard_pos.ne']
  by_cases ht₀_zero : t₀ = 0
  · subst ht₀_zero
    rw [rppWQuarticT_zero, mul_zero] at hsum_w
    have hall0 : ∀ i ∈ F, rppWQuartic (u i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => rppWQuartic_nonneg (u i)).mp hsum_w
    have hu0 : ∀ i ∈ F, u i = 0 := fun i hi => by
      have hw0 := hall0 i hi
      unfold rppWQuartic at hw0
      have hsq : (u i) ^ 2 = 0 := (div_eq_zero_iff.mp hw0).resolve_right (speedWeightQuartic_pos (u i)).ne'
      exact sq_eq_zero_iff.mp hsq
    calc ∑ i ∈ F, speedWeightQuartic (u i)
        = ∑ _i ∈ F, speedWeightQuarticT 0 := Finset.sum_congr rfl fun i hi => by
            rw [hu0 i hi]; unfold speedWeightQuartic speedWeightQuarticT; rw [qdrtPos_zero]
      _ ≤ (F.card : ℝ) * speedWeightQuarticT 0 := by simp
  · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀0 (Ne.symm ht₀_zero)
    have hpt : ∀ i ∈ F, speedWeightQuartic (u i) ≤
        speedWeightQuarticT t₀ + qOfWQuarticSlope t₀ * (rppWQuartic (u i) - rppWQuarticT t₀) :=
      fun i hi => by
        rw [speedWeightQuartic_eq_T_qdrt, rppWQuartic_eq_rppWQuarticT (hu i hi).1]
        exact speedWeightQuarticT_le_tangent ht₀_pos (qdrtPos_nonneg (u i))
    calc ∑ i ∈ F, speedWeightQuartic (u i)
        ≤ ∑ i ∈ F, (speedWeightQuarticT t₀ + qOfWQuarticSlope t₀ * (rppWQuartic (u i) - rppWQuarticT t₀)) :=
          Finset.sum_le_sum hpt
      _ = (F.card : ℝ) * speedWeightQuarticT t₀ +
            qOfWQuarticSlope t₀ * ((∑ i ∈ F, rppWQuartic (u i)) - (F.card : ℝ) * rppWQuarticT t₀) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
              Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (F.card : ℝ) * speedWeightQuarticT t₀ := by rw [hsum_w]; ring

/-- `Mix(.50, 1/4)` Schur-W Jensen parameters `α(t₀), β(t₀)` for `u² ≥ α w_quartic(u) - β`. -/
def jensenAlphaQuarticQ (t0 : ℚ) : ℚ := 8 * (1 + t0) ^ 2 / (8 + 7 * t0)
def jensenBetaQuarticQ (t0 : ℚ) : ℚ := t0 ^ 9 / (8 + 7 * t0)

private noncomputable def jensenAlphaQuarticR (t0 : ℝ) : ℝ := 8 * (1 + t0) ^ 2 / (8 + 7 * t0)

private theorem jensenAlphaQuarticR_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    jensenAlphaQuarticR a ≤ jensenAlphaQuarticR b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold jensenAlphaQuarticR
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hdiff : 8 * (1 + b) ^ 2 * (8 + 7 * a) - 8 * (1 + a) ^ 2 * (8 + 7 * b) =
      8 * (b - a) * (9 + 8 * a + 8 * b + 7 * a * b) := by ring
  have hnn : 0 ≤ 8 * (b - a) * (9 + 8 * a + 8 * b + 7 * a * b) := by
    have : 0 ≤ b - a := sub_nonneg.mpr hab
    positivity
  linarith

/-- **Global Convexity of `u² = t⁸` in `w_quartic(u)` (`sq_ge_jensen_tangent_quartic`):**
Holds for ALL `t₀ ≥ 0` and ALL `u ≥ 0`. -/
theorem sq_ge_jensen_tangent_quartic {t₀ u : ℝ} (ht₀ : 0 ≤ t₀) (hu : 0 ≤ u) :
    (8 * (1 + t₀) ^ 2 / (8 + 7 * t₀)) * rppWQuartic u - t₀ ^ 9 / (8 + 7 * t₀) ≤ u ^ 2 := by
  set t : ℝ := qdrtPos u
  have ht : 0 ≤ t := qdrtPos_nonneg u
  have hu2 : u ^ 2 = t ^ 8 := by
    have h4 : t ^ 4 = u := pow_four_qdrtPos hu
    calc u ^ 2 = (t ^ 4) ^ 2 := by rw [h4]
      _ = t ^ 8 := by ring
  rw [hu2, rppWQuartic_eq_rppWQuarticT hu]
  let g : ℝ → ℝ := fun x => x ^ 8 - jensenAlphaQuarticR t₀ * rppWQuarticT x + t₀ ^ 9 / (8 + 7 * t₀)
  have hg_deriv : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt g (rppWQuarticTDeriv x * (jensenAlphaQuarticR x - jensenAlphaQuarticR t₀)) x := by
    intro x hx
    dsimp [g]
    have hd1 : HasDerivAt (fun y : ℝ => y ^ 8) (8 * x ^ 7) x := by simpa using hasDerivAt_pow 8 x
    have hd2 := (hasDerivAt_rppWQuarticT hx).const_mul (jensenAlphaQuarticR t₀)
    refine ((hd1.sub hd2).add (hasDerivAt_const x _)).congr_deriv ?_
    unfold rppWQuarticTDeriv jensenAlphaQuarticR
    have h1x : 1 + x ≠ 0 := by linarith
    have h8x : 8 + 7 * x ≠ 0 := by linarith
    have h80 : 8 + 7 * t₀ ≠ 0 := by linarith
    field_simp [h1x, h8x, h80]; ring
  have hg0 : g t₀ = 0 := by
    dsimp [g]; unfold jensenAlphaQuarticR rppWQuarticT speedWeightQuarticT
    have h10 : 1 + t₀ ≠ 0 := by linarith
    have h80 : 8 + 7 * t₀ ≠ 0 := by linarith
    field_simp [h10, h80]; ring
  have hg_nn : 0 ≤ g t := by
    rcases le_total t₀ t with hle | hle
    · have hmono : MonotoneOn g (Set.Icc t₀ t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc t₀ t)
          (fun x hx => (hg_deriv x (ht₀.trans hx.1)).continuousAt.continuousWithinAt)
          (fun x hx => (hg_deriv x (ht₀.trans (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            have hx' := interior_subset hx
            have hx0 : 0 ≤ x := ht₀.trans hx'.1
            rw [(hg_deriv x hx0).deriv]
            have hwd_nn : 0 ≤ rppWQuarticTDeriv x := by unfold rppWQuarticTDeriv; positivity
            exact mul_nonneg hwd_nn (sub_nonneg.mpr (jensenAlphaQuarticR_mono ht₀ hx'.1)))
      simpa [hg0] using hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    · have hanti : AntitoneOn g (Set.Icc t t₀) :=
        antitoneOn_of_deriv_nonpos (convex_Icc t t₀)
          (fun x hx => (hg_deriv x (ht.trans hx.1)).continuousAt.continuousWithinAt)
          (fun x hx => (hg_deriv x (ht.trans (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            have hx' := interior_subset hx
            have hx0 : 0 ≤ x := ht.trans hx'.1
            rw [(hg_deriv x hx0).deriv]
            have hwd_nn : 0 ≤ rppWQuarticTDeriv x := by unfold rppWQuarticTDeriv; positivity
            exact mul_nonpos_of_nonneg_of_nonpos hwd_nn (sub_nonpos.mpr (jensenAlphaQuarticR_mono hx0 hx'.2)))
      simpa [hg0] using hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  dsimp [g] at hg_nn; unfold jensenAlphaQuarticR at hg_nn; linarith

/-! ### Exact Sharp `M_n` Bound (`2⁻ⁿ` for `n ≤ 15`, `8⁸(n - 8)^{n-8}/nⁿ` for `n ≥ 16`) -/

/-- Exact sharp `M_n = sup_{u ∈ (0, 1]} u² / (1 + u^{1/4})ⁿ` for `Mix(.50, 1/4)`:
- `2⁻ⁿ` for `n ≤ 15` (attained at `u = 1`),
- `8⁸ (n - 8)^{n - 8} / nⁿ` for `n ≥ 16` (attained at `t_* = 8 / (n - 8) ∈ (0, 1]`). -/
def sharpMQuarticQ (n : ℕ) : ℚ :=
  if n ≤ 15 then (1 / 2 : ℚ) ^ n
  else ((8 : ℚ) ^ 8 * ((n - 8 : ℕ) : ℚ) ^ (n - 8)) / ((n : ℚ) ^ n)

theorem sharpMQuarticQ_pos (n : ℕ) : (0 : ℚ) < sharpMQuarticQ n := by
  unfold sharpMQuarticQ
  split_ifs with h
  · positivity
  · have hn : 16 ≤ n := by omega
    have h1 : (0 : ℚ) < ((n - 8 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
    positivity

/-- Exact `M_n = 2⁻ⁿ` for `n ≤ 15`: `u² / (1 + u^{1/4})ⁿ ≤ 2⁻ⁿ` on `(0, 1]`. -/
theorem speedSq_div_speedWeightQuartic_pow_le_small {n : ℕ} (hn : n ≤ 15) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u ^ 2 / (speedWeightQuartic u) ^ n ≤ (1 / 2 : ℝ) ^ n := by
  set t : ℝ := qdrtPos u
  have ht0 : 0 < t := qdrtPos_pos hu0
  have ht1 : t ≤ 1 := (qdrtPos_mono hu1).trans_eq qdrtPos_one
  have hu2 : u ^ 2 = t ^ 8 := by
    have h4 : t ^ 4 = u := pow_four_qdrtPos hu0.le
    calc u ^ 2 = (t ^ 4) ^ 2 := by rw [h4]
      _ = t ^ 8 := by ring
  rw [hu2, speedWeightQuartic_eq_T_qdrt]
  unfold speedWeightQuarticT
  have h1t : 0 < 1 + t := by linarith
  let f : ℝ → ℝ := fun x => 8 * Real.log x - (n : ℝ) * Real.log (1 + x)
  have hf_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt f ((8 - ((n : ℝ) - 8) * x) / (x * (1 + x))) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hd1 := (Real.hasDerivAt_log hx.ne').const_mul 8
    have hd2 : HasDerivAt (fun y : ℝ => (n : ℝ) * Real.log (1 + y)) ((n : ℝ) * (1 + x)⁻¹) x := by
      have hadd : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
      exact ((hadd.log h1x).const_mul (n : ℝ)).congr_deriv (by ring)
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [hx.ne', h1x]; ring
  have hmono : MonotoneOn f (Set.Ioc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
      (fun x hx => (hf_deriv x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hf_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' := interior_subset hx
        rw [(hf_deriv x hx'.1).deriv]
        have hnR : (n : ℝ) ≤ 15 := by exact_mod_cast hn
        have hnum : 0 ≤ 8 - ((n : ℝ) - 8) * x := by nlinarith [hx'.1, hx'.2]
        exact div_nonneg hnum (by have := hx'.1; positivity))
  have hfle := hmono ⟨ht0, ht1⟩ ⟨one_pos, le_rfl⟩ ht1
  have hft : f t = Real.log (t ^ 8 / (1 + t) ^ n) := by
    rw [Real.log_div (pow_pos ht0 8).ne' (pow_pos h1t n).ne', Real.log_pow, Real.log_pow]
    dsimp [f]
  have hf1 : f 1 = Real.log ((1 / 2 : ℝ) ^ n) := by
    dsimp [f]
    rw [Real.log_one, mul_zero, zero_sub, Real.log_pow, Real.log_div one_ne_zero two_ne_zero, Real.log_one]
    norm_num
  rw [hft, hf1] at hfle
  exact (Real.log_le_log_iff (div_pos (pow_pos ht0 8) (pow_pos h1t n)) (by positivity)).mp hfle

/-- Exact `M_n = 8⁸ (n - 8)^{n - 8} / nⁿ` for `n ≥ 9` (exact maximum on `(0, 1]` for `n ≥ 16`)
via 2-term weighted AM-GM. -/
theorem speedSq_div_speedWeightQuartic_pow_le_large {n : ℕ} (hn : 9 ≤ n) {u : ℝ}
    (hu0 : 0 < u) (_hu1 : u ≤ 1) :
    u ^ 2 / (speedWeightQuartic u) ^ n ≤
      (8 : ℝ) ^ 8 * ((n - 8 : ℕ) : ℝ) ^ (n - 8) / (n : ℝ) ^ n := by
  set t : ℝ := qdrtPos u
  have ht0 : 0 < t := qdrtPos_pos hu0
  have hu2_eq : u ^ 2 = t ^ 8 := by
    have h4 : t ^ 4 = u := pow_four_qdrtPos hu0.le
    calc u ^ 2 = (t ^ 4) ^ 2 := by rw [h4]
      _ = t ^ 8 := by ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn8_pos : (0 : ℝ) < ((n - 8 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn8_sub : ((n - 8 : ℕ) : ℝ) = (n : ℝ) - 8 := by
    rw [Nat.cast_sub (by omega : 8 ≤ n)]; norm_num
  have hq_pos : 0 < speedWeightQuartic u := speedWeightQuartic_pos u
  set w1 : ℝ := ((n - 8 : ℕ) : ℝ) / (n : ℝ)
  set w2 : ℝ := (8 : ℝ) / (n : ℝ)
  set a : ℝ := (n : ℝ) / ((n - 8 : ℕ) : ℝ)
  set b : ℝ := (n : ℝ) * t / 8
  have hw1 : 0 ≤ w1 := by positivity
  have hw2 : 0 ≤ w2 := by positivity
  have hw12 : w1 + w2 = 1 := by
    dsimp [w1, w2]; rw [hn8_sub]; field_simp [hn_pos.ne']; ring
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha_pos.le hb_pos.le hw12
  have hrhs_eq : w1 * a + w2 * b = speedWeightQuartic u := by
    dsimp [w1, w2, a, b, t]; unfold speedWeightQuartic
    field_simp [hn_pos.ne', hn8_pos.ne']
  rw [hrhs_eq] at hamgm
  have hpow := pow_le_pow_left₀ (by positivity) hamgm n
  rw [mul_pow, ← Real.rpow_natCast (a ^ w1) n, ← Real.rpow_mul ha_pos.le,
      ← Real.rpow_natCast (b ^ w2) n, ← Real.rpow_mul hb_pos.le] at hpow
  have hwn1 : w1 * (n : ℝ) = ((n - 8 : ℕ) : ℝ) := by dsimp [w1]; exact div_mul_cancel₀ _ hn_pos.ne'
  have hwn2 : w2 * (n : ℝ) = (8 : ℝ) := by dsimp [w2]; exact div_mul_cancel₀ _ hn_pos.ne'
  rw [hwn1, hwn2, Real.rpow_natCast, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
  have hsimp : a ^ (n - 8) * b ^ 8 =
      ((n : ℝ) ^ n) / ((8 : ℝ) ^ 8 * ((n - 8 : ℕ) : ℝ) ^ (n - 8)) * u ^ 2 := by
    rw [hu2_eq]
    dsimp [a, b]
    rw [div_pow, div_pow, mul_pow]
    have hsplit : (n : ℝ) ^ (n - 8) * (n : ℝ) ^ 8 = (n : ℝ) ^ n := by
      rw [← pow_add]; congr 1; omega
    have hden_ne : ((n - 8 : ℕ) : ℝ) ^ (n - 8) ≠ 0 := (pow_pos hn8_pos _).ne'
    field_simp [hden_ne]
    nlinarith [hsplit]
  rw [hsimp] at hpow
  rw [div_le_div_iff₀ (pow_pos hq_pos n) (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ (8 : ℝ) ^ 8 * ((n - 8 : ℕ) : ℝ) ^ (n - 8) by positivity)
  have hden_ne : (8 : ℝ) ^ 8 * ((n - 8 : ℕ) : ℝ) ^ (n - 8) ≠ 0 := by positivity
  have hcancel : ((8 : ℝ) ^ 8 * ((n - 8 : ℕ) : ℝ) ^ (n - 8)) *
      ((n : ℝ) ^ n / ((8 : ℝ) ^ 8 * ((n - 8 : ℕ) : ℝ) ^ (n - 8)) * u ^ 2) =
      u ^ 2 * (n : ℝ) ^ n := by
    field_simp [hden_ne]
  rw [hcancel] at hmul
  linarith

/-- **Unified Exact Sharp `M_n` Theorem (`speedSq_div_speedWeightQuartic_pow_le`):**
For ALL `n : ℕ` and `u ∈ (0, 1]`, `u² / (1 + u^{1/4})ⁿ ≤ sharpMQuarticQ n`. -/
theorem speedSq_div_speedWeightQuartic_pow_le (n : ℕ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u ^ 2 / (speedWeightQuartic u) ^ n ≤ (sharpMQuarticQ n : ℝ) := by
  unfold sharpMQuarticQ
  split_ifs with h
  · simpa using speedSq_div_speedWeightQuartic_pow_le_small h hu0 hu1
  · push_cast
    exact speedSq_div_speedWeightQuartic_pow_le_large (by omega) hu0 hu1

/-! ### Binary-Search Rational Ceiling `qQuarticOfWUpQ` & `W`-Coupled `q`-Product Bounds -/

/-- Pure-`ℕ` binary search for the smallest `m ∈ [lo, hi]` with
`wNum / wDen ≤ rppWQuarticTQ (m / M) = m⁸ / (M⁷ (M + m))`. -/
def findTCeilWQuarticAux (M wNum wDen : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if hi ≤ lo then hi
    else
      let mid := (lo + hi) / 2
      let m2 := M * M
      let m4 := m2 * m2
      let m7 := m4 * m2 * M
      let mid2 := mid * mid
      let mid4 := mid2 * mid2
      if wNum * m7 * (M + mid) ≤ mid4 * mid4 * wDen then
        findTCeilWQuarticAux M wNum wDen fuel lo mid
      else
        findTCeilWQuarticAux M wNum wDen fuel (mid + 1) hi

/-- Pure-`ℕ` grid ceiling `m ≤ M` (fuel `15`, exact for `M ≤ 32768`) with
`wNum / wDen ≤ rppWQuarticTQ (m / M)` (or `m = M` when `wNum / wDen ≥ 1/2`). -/
def findTCeilWQuartic (M wNum wDen : ℕ) : ℕ :=
  if wDen ≤ 2 * wNum then M
  else findTCeilWQuarticAux M wNum wDen 15 0 M

/-- Computable rational upper bound on `q_quartic(w_quartic⁻¹(wTarget))` on the `t = m / M` grid. -/
def qQuarticOfWUpQ (M : ℕ) (wTarget : ℚ) : ℚ :=
  if M = 0 then 2
  else if wTarget ≤ 0 then 1
  else
    let m := findTCeilWQuartic M wTarget.num.toNat wTarget.den
    speedWeightQuarticTQ ((m : ℚ) / (M : ℚ))

private theorem rppWQuarticTQ_grid_eq (M m : ℕ) (hM : 0 < M) :
    rppWQuarticTQ ((m : ℚ) / (M : ℚ)) =
      (((m * m) * (m * m) * ((m * m) * (m * m)) : ℕ) : ℚ) /
        (((((M * M) * (M * M) * (M * M) * M) * (M + m) : ℕ) : ℚ)) := by
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hden0 : ((M : ℚ) + (m : ℚ)) ≠ 0 := by positivity
  unfold rppWQuarticTQ speedWeightQuarticTQ
  push_cast
  field_simp [hM0, hden0]

private theorem findTCeilWQuarticAux_spec {M wNum wDen : ℕ} (hM : 0 < M) (hwD : 0 < wDen) :
    ∀ fuel lo hi,
      hi ≤ M →
      (hi = M ∨ (wNum : ℚ) / (wDen : ℚ) ≤ rppWQuarticTQ ((hi : ℚ) / (M : ℚ))) →
      let res := findTCeilWQuarticAux M wNum wDen fuel lo hi
      res ≤ M ∧ (res = M ∨ (wNum : ℚ) / (wDen : ℚ) ≤ rppWQuarticTQ ((res : ℚ) / (M : ℚ))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hhiM hinv; exact ⟨hhiM, hinv⟩
  | succ fuel ih =>
    intro lo hi hhiM hinv
    unfold findTCeilWQuarticAux
    by_cases hle : hi ≤ lo
    · simp only [hle, ↓reduceIte]; exact ⟨hhiM, hinv⟩
    · simp only [hle, ↓reduceIte]
      set mid := (lo + hi) / 2
      have hmid_le : mid ≤ M := by omega
      by_cases hchk : wNum * (M * M * (M * M) * (M * M) * M) * (M + mid) ≤
          mid * mid * (mid * mid) * (mid * mid * (mid * mid)) * wDen
      · simp only [hchk, ↓reduceIte]
        refine ih lo mid hmid_le (Or.inr ?_)
        rw [rppWQuarticTQ_grid_eq M mid hM]
        have hden_pos : (0 : ℚ) < ((((M * M) * (M * M) * (M * M) * M) * (M + mid) : ℕ) : ℚ) := by
          positivity
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hwD) hden_pos]
        have hnat : wNum * ((M * M) * (M * M) * (M * M) * M * (M + mid)) ≤
            ((mid * mid) * (mid * mid) * ((mid * mid) * (mid * mid))) * wDen := by
          simpa [Nat.mul_assoc] using hchk
        exact_mod_cast hnat
      · simp only [hchk, ↓reduceIte]
        exact ih (mid + 1) hi hhiM hinv

theorem findTCeilWQuartic_spec {M wNum wDen : ℕ} (hM : 0 < M) (hwD : 0 < wDen) :
    let m := findTCeilWQuartic M wNum wDen
    m ≤ M ∧ (m = M ∨ (wNum : ℚ) / (wDen : ℚ) ≤ rppWQuarticTQ ((m : ℚ) / (M : ℚ))) := by
  unfold findTCeilWQuartic
  split_ifs with h
  · exact ⟨le_rfl, Or.inl rfl⟩
  · exact findTCeilWQuarticAux_spec hM hwD 15 0 M le_rfl (Or.inl rfl)

/-- Unconditional soundness of `qQuarticOfWUpQ`: for any `t₀ ∈ [0, 1]` with
`rppWQuarticT t₀ ≤ wTarget`, `speedWeightQuarticT t₀ ≤ qQuarticOfWUpQ M wTarget`. -/
theorem speedWeightQuarticT_le_qQuarticOfWUpQ {M : ℕ} (hM : 0 < M) {wTarget : ℚ} {t₀ : ℝ}
    (ht₀0 : 0 ≤ t₀) (ht₀1 : t₀ ≤ 1) (hw : rppWQuarticT t₀ ≤ (wTarget : ℝ)) :
    speedWeightQuarticT t₀ ≤ (qQuarticOfWUpQ M wTarget : ℝ) := by
  unfold qQuarticOfWUpQ
  simp only [hM.ne', ↓reduceIte]
  by_cases hw0 : wTarget ≤ 0
  · simp only [hw0, ↓reduceIte, Rat.cast_one]
    have hwR : (wTarget : ℝ) ≤ 0 := by exact_mod_cast hw0
    have hzero : rppWQuarticT t₀ = 0 := le_antisymm (hw.trans hwR) (rppWQuarticT_nonneg ht₀0)
    unfold rppWQuarticT at hzero
    have hpow0 : t₀ ^ 8 = 0 := (div_eq_zero_iff.mp hzero).resolve_right (speedWeightQuarticT_pos ht₀0).ne'
    have ht0 : t₀ = 0 := (pow_eq_zero_iff (by norm_num : 8 ≠ 0)).mp hpow0
    rw [ht0]; unfold speedWeightQuarticT; norm_num
  · simp only [hw0, ↓reduceIte]
    push Not at hw0
    have hrat_eq : ((wTarget.num.toNat : ℚ) / (wTarget.den : ℚ)) = wTarget := by
      have hnum : (wTarget.num.toNat : ℤ) = wTarget.num :=
        Int.toNat_of_nonneg (Rat.num_nonneg.mpr hw0.le)
      conv_rhs => rw [← Rat.num_div_den wTarget, ← hnum, Int.cast_natCast]
    set m := findTCeilWQuartic M wTarget.num.toNat wTarget.den
    rcases findTCeilWQuartic_spec hM wTarget.pos with ⟨_, hm_case⟩
    rw [speedWeightQuarticTQ_cast]
    have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have ht_le_m : t₀ ≤ (((m : ℚ) / (M : ℚ) : ℚ) : ℝ) := by
      rcases hm_case with hm_eq | hwm
      · have hm_eq' : m = M := hm_eq
        rw [hm_eq', Rat.cast_div, Rat.cast_natCast, div_self hMposR.ne']
        exact ht₀1
      · rw [hrat_eq] at hwm
        have hwmR : (wTarget : ℝ) ≤ rppWQuarticT (((m : ℚ) / (M : ℚ) : ℚ) : ℝ) := by
          rw [← rppWQuarticTQ_cast]; exact_mod_cast hwm
        by_contra hlt
        push Not at hlt
        have hm_nn : (0 : ℝ) ≤ (((m : ℚ) / (M : ℚ) : ℚ) : ℝ) := by positivity
        have hstrict := rppWQuarticT_strictMono hm_nn hlt
        linarith
    exact speedWeightQuarticT_mono ht_le_m

theorem one_le_qQuarticOfWUpQ (M : ℕ) (wTarget : ℚ) : (1 : ℚ) ≤ qQuarticOfWUpQ M wTarget := by
  unfold qQuarticOfWUpQ
  split_ifs
  · norm_num
  · exact le_rfl
  · unfold speedWeightQuarticTQ
    have : (0 : ℚ) ≤ ((findTCeilWQuartic M wTarget.num.toNat wTarget.den : ℚ) / (M : ℚ)) := by positivity
    linarith

theorem qQuarticOfWUpQ_le_two (M : ℕ) (wTarget : ℚ) : qQuarticOfWUpQ M wTarget ≤ (2 : ℚ) := by
  unfold qQuarticOfWUpQ
  split_ifs with hM hw
  · exact le_rfl
  · norm_num
  · unfold speedWeightQuarticTQ
    have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    have hmle := (findTCeilWQuartic_spec (wNum := wTarget.num.toNat) hMpos wTarget.pos).1
    have hdiv : ((findTCeilWQuartic M wTarget.num.toNat wTarget.den : ℚ) / (M : ℚ)) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr hMpos)]; exact_mod_cast hmle
    linarith

theorem qQuarticOfWUpQ_pos (M : ℕ) (wTarget : ℚ) : (0 : ℚ) < qQuarticOfWUpQ M wTarget :=
  lt_of_lt_of_le zero_lt_one (one_le_qQuarticOfWUpQ M wTarget)

/-- `W`-coupled `q`-product cap for any `s`-subset `S ⊆ Fin n` disjoint from `k₀`:
`∏_{i ∈ S} q_quartic(u_i) ≤ qQuarticOfWUpQ M (min(1/2, (W_hi - 1/2)/s)) ^ s`. -/
def qProdNoK0CapWQuartic (M : ℕ) (W_hi : ℚ) (s : ℕ) : ℚ :=
  if s = 0 then 1
  else
    let wAvg : ℚ := max 0 (min (1 / 2 : ℚ) ((W_hi - 1 / 2 : ℚ) / (s : ℚ)))
    (qQuarticOfWUpQ M wAvg) ^ s

/-- `W`-coupled `q`-product cap for any `r`-subset `J ⊆ Fin n`:
`∏_{i ∈ J} q_quartic(u_i) ≤ 2 * qQuarticOfWUpQ M (min(1/2, (W_hi - 1/2)/(r - 1))) ^ (r - 1)` (`r ≥ 2`). -/
def qProdCapWQuartic (M : ℕ) (W_hi : ℚ) (r : ℕ) : ℚ :=
  if r = 0 then 1
  else if r = 1 then 2
  else (2 : ℚ) * qProdNoK0CapWQuartic M W_hi (r - 1)

theorem qProdNoK0CapWQuartic_pos (M : ℕ) (W_hi : ℚ) (s : ℕ) :
    (0 : ℚ) < qProdNoK0CapWQuartic M W_hi s := by
  unfold qProdNoK0CapWQuartic
  split_ifs
  · exact one_pos
  · exact pow_pos (qQuarticOfWUpQ_pos M _) s

theorem qProdCapWQuartic_pos (M : ℕ) (W_hi : ℚ) (r : ℕ) :
    (0 : ℚ) < qProdCapWQuartic M W_hi r := by
  unfold qProdCapWQuartic
  split_ifs
  · exact one_pos
  · norm_num
  · exact mul_pos (by norm_num) (qProdNoK0CapWQuartic_pos M W_hi (r - 1))

theorem qProdNoK0CapWQuartic_le_pow_two (M : ℕ) (W_hi : ℚ) (s : ℕ) :
    qProdNoK0CapWQuartic M W_hi s ≤ (2 : ℚ) ^ s := by
  unfold qProdNoK0CapWQuartic
  split_ifs with hs
  · subst hs; norm_num
  · exact pow_le_pow_left₀ (qQuarticOfWUpQ_pos M _).le (qQuarticOfWUpQ_le_two M _) s

theorem qProdCapWQuartic_le_pow_two (M : ℕ) (W_hi : ℚ) (r : ℕ) :
    qProdCapWQuartic M W_hi r ≤ (2 : ℚ) ^ r := by
  unfold qProdCapWQuartic
  split_ifs with hr0 hr1
  · subst hr0; norm_num
  · subst hr1; norm_num
  · have h := qProdNoK0CapWQuartic_le_pow_two M W_hi (r - 1)
    have hmul : (2 : ℚ) * qProdNoK0CapWQuartic M W_hi (r - 1) ≤ (2 : ℚ) * (2 : ℚ) ^ (r - 1) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    have hpow : (2 : ℚ) * (2 : ℚ) ^ (r - 1) = (2 : ℚ) ^ r := by
      rw [← pow_succ']; congr 1; omega
    exact hmul.trans_eq hpow

private theorem rpow_prod_eq_prod_rpow_q {ι : Type*} (s : Finset ι) (f : ι → ℝ)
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

private theorem prod_le_avg_pow_q {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / (s.card : ℝ)) ^ s.card := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have h1 := Real.geom_mean_le_arith_mean_weighted s (fun _ => (1 : ℝ) / (s.card : ℝ)) f
    (fun _ _ => by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, hcard_pos.ne'])
    hf
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hf i hi) _) h1 s.card
  rw [← Real.rpow_natCast (∏ i ∈ s, (f i) ^ ((1 : ℝ) / (s.card : ℝ))) s.card,
      rpow_prod_eq_prod_rpow_q s _ (fun i hi => Real.rpow_nonneg (hf i hi) _)] at hpow
  have hL : ∏ i ∈ s, ((f i) ^ ((1 : ℝ) / (s.card : ℝ))) ^ (s.card : ℝ) = ∏ i ∈ s, f i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Real.rpow_mul (hf i hi), one_div_mul_cancel hcard_pos.ne', Real.rpow_one]
  have hR : ∑ i ∈ s, (1 : ℝ) / (s.card : ℝ) * f i = (∑ i ∈ s, f i) / (s.card : ℝ) := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
  rw [hL, hR] at hpow; exact hpow

/-- **`W`-Coupled Quartic `q`-Product Cap Disjoint from `k₀` (`prod_qQuartic_subset_not_mem_le_of_totalW`):**
For any `s`-subset `S ⊆ Fin n` with `k₀ ∉ S`, `u k₀ = 1`, and `totalWQuartic u ≤ W_hi`,
`∏ i ∈ S, speedWeightQuartic (u i) ≤ qProdNoK0CapWQuartic M W_hi s`. -/
theorem prod_qQuartic_subset_not_mem_le_of_totalW {n s M : ℕ} (hM : 0 < M)
    {W_hi : ℚ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (k₀ : Fin n) (hk₀ : u k₀ = 1) (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    (S : Finset (Fin n)) (hS_card : S.card = s) (hk0_not : k₀ ∉ S) :
    ∏ i ∈ S, speedWeightQuartic (u i) ≤ (qProdNoK0CapWQuartic M W_hi s : ℝ) := by
  unfold qProdNoK0CapWQuartic
  by_cases hs0 : s = 0
  · subst hs0
    have hS_emp : S = ∅ := Finset.card_eq_zero.mp hS_card
    simp [hS_emp]
  · simp only [hs0, ↓reduceIte, Rat.cast_pow]
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
    have hsum_w_le : ∑ i ∈ S, rppWQuartic (u i) ≤ (W_hi : ℝ) - 1 / 2 := by
      have hsub : S ⊆ Finset.univ.erase k₀ := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hk0_not (h ▸ hx), Finset.mem_univ x⟩
      have h1 : ∑ i ∈ S, rppWQuartic (u i) ≤ ∑ i ∈ Finset.univ.erase k₀, rppWQuartic (u i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
      have h2 : ∑ i ∈ Finset.univ.erase k₀, rppWQuartic (u i) = totalWQuartic u - 1 / 2 := by
        unfold totalWQuartic
        rw [← Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀),
            hk₀, rppWQuartic_one]
        ring
      linarith
    set wbar : ℝ := (∑ i ∈ S, rppWQuartic (u i)) / (s : ℝ)
    have hwbar_bounds : 0 ≤ wbar ∧ wbar ≤ 1 / 2 := by
      constructor
      · exact div_nonneg (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hs_pos.le
      · rw [div_le_iff₀ hs_pos]
        calc ∑ i ∈ S, rppWQuartic (u i) ≤ ∑ _i ∈ S, (1 / 2 : ℝ) :=
              Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = (S.card : ℝ) * (1 / 2 : ℝ) := by simp
          _ = (1 / 2 : ℝ) * (s : ℝ) := by rw [hS_card, mul_comm]
    set wAvgQ : ℚ := max 0 (min (1 / 2 : ℚ) ((W_hi - 1 / 2 : ℚ) / (s : ℚ)))
    have hwbar_le : wbar ≤ (wAvgQ : ℝ) := by
      dsimp [wAvgQ]; push_cast
      exact le_max_of_le_right (le_min hwbar_bounds.2 (div_le_div_of_nonneg_right hsum_w_le hs_pos.le))
    rcases exists_rppWQuarticT_eq hwbar_bounds.1 hwbar_bounds.2 with ⟨tbar, htbar0, htbar1, htbar_eq⟩
    have hj := sum_speedWeightQuartic_le_card_mul_of_avg S hS_ne u
      (fun i _ => ⟨(hu i).1.le, (hu i).2⟩) htbar0 (by simpa [hS_card, wbar] using htbar_eq)
    rw [hS_card] at hj
    have hceil := speedWeightQuarticT_le_qQuarticOfWUpQ hM htbar0 htbar1 (htbar_eq.le.trans hwbar_le)
    have havg_q : (∑ i ∈ S, speedWeightQuartic (u i)) / (s : ℝ) ≤ (qQuarticOfWUpQ M wAvgQ : ℝ) := by
      rw [div_le_iff₀ hs_pos]
      exact hj.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hceil hs_pos.le)
    have hamgm := prod_le_avg_pow_q S hS_ne (fun i => speedWeightQuartic (u i))
      (fun i _ => (speedWeightQuartic_pos (u i)).le)
    rw [hS_card] at hamgm
    exact hamgm.trans (pow_le_pow_left₀
      (div_nonneg (Finset.sum_nonneg fun i _ => (speedWeightQuartic_pos (u i)).le) hs_pos.le) havg_q s)

/-- **Unified `W`-Coupled Quartic `r`-Subset Lemma (`prod_qQuartic_subset_le_of_totalW`):**
For ANY `r`-subset `J ⊆ Fin n` (whether `k₀ ∈ J` or `k₀ ∉ J`), `u k₀ = 1`, and `totalWQuartic u ≤ W_hi`,
`∏ i ∈ J, speedWeightQuartic (u i) ≤ qProdCapWQuartic M W_hi r`. -/
theorem prod_qQuartic_subset_le_of_totalW {n r M : ℕ} (hM : 0 < M)
    {W_hi : ℚ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (k₀ : Fin n) (hk₀ : u k₀ = 1) (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    (J : Finset (Fin n)) (hJ_card : J.card = r) :
    ∏ i ∈ J, speedWeightQuartic (u i) ≤ (qProdCapWQuartic M W_hi r : ℝ) := by
  unfold qProdCapWQuartic
  by_cases hr0 : r = 0
  · subst hr0; have hJ : J = ∅ := Finset.card_eq_zero.mp hJ_card; simp [hJ]
  · simp only [hr0, ↓reduceIte]
    by_cases hr1 : r = 1
    · subst hr1
      simp only [↓reduceIte, Rat.cast_ofNat]
      rcases Finset.card_eq_one.mp hJ_card with ⟨x, rfl⟩
      simpa using speedWeightQuartic_le_qMax (hu x).2
    · simp only [hr1, ↓reduceIte, Rat.cast_mul, Rat.cast_ofNat]
      have hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
      have hex : ∃ i0 ∈ J, k₀ ∉ J.erase i0 := by
        by_cases hk : k₀ ∈ J
        · exact ⟨k₀, hk, Finset.notMem_erase k₀ J⟩
        · rcases hJ_ne with ⟨x, hx⟩
          exact ⟨x, hx, fun hm => hk (Finset.mem_of_mem_erase hm)⟩
      rcases hex with ⟨i0, hi0, hk0_not⟩
      have hJ'_card : (J.erase i0).card = r - 1 := by rw [Finset.card_erase_of_mem hi0, hJ_card]
      have h1 : speedWeightQuartic (u i0) ≤ 2 := speedWeightQuartic_le_qMax (hu i0).2
      have h2 := prod_qQuartic_subset_not_mem_le_of_totalW hM hu k₀ hk₀ hW_hi (J.erase i0) hJ'_card hk0_not
      rw [← Finset.mul_prod_erase J (fun i => speedWeightQuartic (u i)) hi0]
      exact mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => (speedWeightQuartic_pos (u i)).le) (by norm_num)

end QuarticMetricCore

/-! ## §2  Exact 1-Variable Calculus `H_W` Certifiers (`QuarticCalcPosCert` / `QuarticCalcNegCert`) -/

section ExactCalculusHWQuartic

/-- Monotone helper `h_i(t) = t * w'(t) = t⁸ (8 + 7 t) / (1 + t)²` (strictly increasing on `(0, ∞)`). -/
def hiQuarticQ (t : ℚ) : ℚ := t ^ 8 * (8 + 7 * t) / (1 + t) ^ 2
noncomputable def hiQuarticR (t : ℝ) : ℝ := t ^ 8 * (8 + 7 * t) / (1 + t) ^ 2

/-- Monotone helper `ψ(t) = t⁷ (64 + 111 t + 49 t²) / (1 + t)` (strictly increasing on `(0, ∞)`). -/
def psiQuarticQ (t : ℚ) : ℚ := t ^ 7 * (64 + 111 * t + 49 * t ^ 2) / (1 + t)
noncomputable def psiQuarticR (t : ℝ) : ℝ := t ^ 7 * (64 + 111 * t + 49 * t ^ 2) / (1 + t)

/-- Exact 1-variable calculus certificate for `λ < 0` (`D = dNum / dDen ≥ 1`, `μ = ln D ≥ 0`). -/
structure QuarticCalcNegCert where
  muLo : ℚ
  muHi : ℚ
  kMu : ℕ
  tbL : ℚ
  tbR : ℚ
  kB : ℕ
  tiL : ℚ
  tiR : ℚ
  kI : ℕ
  deriving DecidableEq, Repr

/-- Exact 1-variable calculus certificate for `λ ≥ 0` (`C = cNum / cDen ≥ 1`, `λ = ln C ≥ 0`). -/
structure QuarticCalcPosCert where
  lamLo : ℚ
  lamHi : ℚ
  kLam : ℕ
  isMonoDec : Bool
  tL : ℚ
  tR : ℚ
  kB : ℕ
  deriving DecidableEq, Repr

/-- Pure-rational `O(1)` calculus verifier for `λ < 0` (`D = dNum / dDen ≥ 1`):
certifies `cb * u^{2/n} ≤ q_quartic(u) * D^{w_quartic(u)}` and `ci * u^{2/n} ≤ D^{w_quartic(u)}`
for all `u ∈ (0, 1]` via unique stationary-point brackets `[tbL, tbR]` and `[tiL, tiR]`. -/
def checkQuarticBotCalculusNeg (n dNum dDen cbNum cbDen ciNum ciDen : ℕ)
    (cert : QuarticCalcNegCert) : Bool :=
  let D : ℚ := (dNum : ℚ) / (dDen : ℚ)
  let cb : ℚ := (cbNum : ℚ) / (cbDen : ℚ)
  let ci : ℚ := (ciNum : ℚ) / (ciDen : ℚ)
  let stepMu : ℚ := taylorExpNegLoStepQ (cert.muLo / (cert.kMu : ℚ))
  let hbL : ℚ := (n : ℚ) * cert.tbL / (1 + cert.tbL) + (n : ℚ) * cert.muHi * hiQuarticQ cert.tbL
  let hbR : ℚ := (n : ℚ) * cert.tbR / (1 + cert.tbR) + (n : ℚ) * cert.muLo * hiQuarticQ cert.tbR
  let hiL : ℚ := (n : ℚ) * cert.muHi * hiQuarticQ cert.tiL
  let hiR : ℚ := (n : ℚ) * cert.muLo * hiQuarticQ cert.tiR
  let expB : ℚ := taylorExpLoQ cert.kB (cert.muLo * rppWQuarticTQ cert.tbL)
  let expI : ℚ := taylorExpLoQ cert.kI (cert.muLo * rppWQuarticTQ cert.tiL)
  decide (
    0 < n ∧ 0 < dDen ∧ dDen ≤ dNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen ∧
    0 < cert.kMu ∧ 0 < cert.kB ∧ 0 < cert.kI ∧
    0 ≤ cert.muLo ∧ cert.muLo ≤ cert.muHi ∧
    0 < stepMu ∧ 1 ≤ D * stepMu ^ cert.kMu ∧ D ≤ taylorExpLoQ cert.kMu cert.muHi ∧
    0 < cert.tbL ∧ cert.tbL ≤ cert.tbR ∧ cert.tbR ≤ 1 ∧
    hbL ≤ 8 ∧ (cert.tbR = 1 ∨ 8 ≤ hbR) ∧
    cb ^ n * cert.tbR ^ 8 ≤ (speedWeightQuarticTQ cert.tbL) ^ n * expB ^ n ∧
    0 < cert.tiL ∧ cert.tiL ≤ cert.tiR ∧ cert.tiR ≤ 1 ∧
    hiL ≤ 8 ∧ (cert.tiR = 1 ∨ 8 ≤ hiR) ∧
    ci ^ n * cert.tiR ^ 8 ≤ expI ^ n)

/-- Pure-rational `O(1)` calculus verifier for `λ ≥ 0` (`C = cNum / cDen ≥ 1`):
certifies `cb * u^{2/n} * C^{w_quartic(u)} ≤ q_quartic(u)` and `ci * u^{2/n} * C^{w_quartic(u)} ≤ 1`
for all `u ∈ (0, 1]` via exact unimodality of `Φ(t) = n t f'_{pos}(t)`. -/
def checkQuarticBotCalculusPos (n cNum cDen cbNum cbDen ciNum ciDen : ℕ)
    (cert : QuarticCalcPosCert) : Bool :=
  let C : ℚ := (cNum : ℚ) / (cDen : ℚ)
  let cb : ℚ := (cbNum : ℚ) / (cbDen : ℚ)
  let stepLam : ℚ := taylorExpNegLoStepQ (cert.lamLo / (cert.kLam : ℚ))
  let baseOk : Bool :=
    decide (
      0 < n ∧ 0 < cDen ∧ cDen ≤ cNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen ∧
      0 < cert.kLam ∧ 0 < cert.kB ∧
      0 ≤ cert.lamLo ∧ cert.lamLo ≤ cert.lamHi ∧
      0 < stepLam ∧ 1 ≤ C * stepLam ^ cert.kLam ∧ C ≤ taylorExpLoQ cert.kLam cert.lamHi ∧
      ciNum ^ 2 * cNum ≤ ciDen ^ 2 * cDen ∧
      cbNum ^ 2 * cNum ≤ 4 * cbDen ^ 2 * cDen ∧
      0 < cert.tL ∧ cert.tL ≤ cert.tR ∧ cert.tR ≤ 1)
  if !baseOk then false
  else if cert.isMonoDec then
    decide (
      cert.lamHi * psiQuarticQ cert.tL ≤ 1 ∧
      (cert.tR = 1 ∨ 1 ≤ cert.lamLo * psiQuarticQ cert.tR) ∧
      (n : ℚ) * cert.tR / (1 + cert.tR) - 8 - (n : ℚ) * cert.lamLo * hiQuarticQ cert.tL ≤ 0)
  else
    let stepB : ℚ := taylorExpNegLoStepQ (cert.lamHi * rppWQuarticTQ cert.tR / (cert.kB : ℚ))
    decide (
      cert.lamHi * psiQuarticQ cert.tL ≤ 1 ∧
      (n : ℚ) * cert.tL / (1 + cert.tL) - 8 - (n : ℚ) * cert.lamLo * hiQuarticQ cert.tL ≤ 0 ∧
      (cert.tR = 1 ∨ 0 ≤ (n : ℚ) * cert.tR / (1 + cert.tR) - 8 - (n : ℚ) * cert.lamHi * hiQuarticQ cert.tR) ∧
      0 < stepB ∧
      cb ^ n * cert.tR ^ 8 ≤ (speedWeightQuarticTQ cert.tL) ^ n * (stepB ^ cert.kB) ^ n)

private theorem log_bracket_of_taylor_q {B : ℚ} {lo hi : ℚ} {K : ℕ}
    (hB : 0 < B) (hK : 0 < K) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hstep_pos : 0 < taylorExpNegLoStepQ (lo / (K : ℚ)))
    (hlo_chk : 1 ≤ B * (taylorExpNegLoStepQ (lo / (K : ℚ))) ^ K)
    (hhi_chk : B ≤ taylorExpLoQ K hi) :
    (lo : ℝ) ≤ Real.log (B : ℝ) ∧ Real.log (B : ℝ) ≤ (hi : ℝ) := by
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  constructor
  · have h1 := taylorExpNegLo_pow_le_exp_neg hK hlo hstep_pos
    have h2 : (1 : ℝ) ≤ (B : ℝ) * ((taylorExpNegLoStepQ (lo / (K : ℚ)) : ℝ)) ^ K := by
      exact_mod_cast hlo_chk
    have h3 : (1 : ℝ) ≤ (B : ℝ) * Real.exp (-(lo : ℝ)) :=
      h2.trans (mul_le_mul_of_nonneg_left h1 hBR.le)
    have h4 : Real.exp (lo : ℝ) ≤ (B : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (lo : ℝ)).le
      rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
      exact hmul
    exact (Real.le_log_iff_exp_le hBR).mpr h4
  · have h1 : (B : ℝ) ≤ (taylorExpLoQ K hi : ℝ) := by exact_mod_cast hhi_chk
    exact (Real.log_le_iff_le_exp hBR).mpr (h1.trans (taylorExpLoQ_le_exp hK hhi))

private theorem hiQuarticQ_cast (t : ℚ) : ((hiQuarticQ t : ℚ) : ℝ) = hiQuarticR (t : ℝ) := by
  unfold hiQuarticQ hiQuarticR; push_cast; rfl

private theorem psiQuarticQ_cast (t : ℚ) : ((psiQuarticQ t : ℚ) : ℝ) = psiQuarticR (t : ℝ) := by
  unfold psiQuarticQ psiQuarticR; push_cast; rfl

private theorem hasDerivAt_hiQuarticR {t : ℝ} (ht : 0 < t) :
    HasDerivAt hiQuarticR (t ^ 7 * (64 + 111 * t + 49 * t ^ 2) / (1 + t) ^ 3) t := by
  have hq : 1 + t ≠ 0 := by linarith
  have hq2 : (1 + t) ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hd_num : HasDerivAt (fun x : ℝ => x ^ 8 * (8 + 7 * x)) (64 * t ^ 7 + 63 * t ^ 8) t := by
    have h1 : HasDerivAt (fun x : ℝ => 8 * x ^ 8 + 7 * x ^ 9)
        (8 * (8 * t ^ 7) + 7 * (9 * t ^ 8)) t :=
      ((hasDerivAt_pow 8 t).const_mul 8).add ((hasDerivAt_pow 9 t).const_mul 7)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)).congr_deriv ?_
    ring
  have hd_den : HasDerivAt (fun x : ℝ => (1 + x) ^ 2) (2 * (1 + t)) t := by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    exact (h1.pow 2).congr_deriv (by ring)
  unfold hiQuarticR
  refine (hd_num.div hd_den hq2).congr_deriv ?_
  field_simp [hq]; ring

theorem hiQuarticR_strictMono : StrictMonoOn hiQuarticR (Set.Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht => (hasDerivAt_hiQuarticR ht).continuousAt.continuousWithinAt)
    (fun t ht => by
      have ht' : 0 < t := interior_subset ht
      rw [(hasDerivAt_hiQuarticR ht').deriv]
      positivity)

private theorem hasDerivAt_psiQuarticR {t : ℝ} (ht : 0 < t) :
    HasDerivAt psiQuarticR
      (t ^ 6 * (448 + 1272 * t + 1218 * t ^ 2 + 392 * t ^ 3) / (1 + t) ^ 2) t := by
  have hq : 1 + t ≠ 0 := by linarith
  have hd_num : HasDerivAt (fun x : ℝ => x ^ 7 * (64 + 111 * x + 49 * x ^ 2))
      (448 * t ^ 6 + 888 * t ^ 7 + 441 * t ^ 8) t := by
    have h1 : HasDerivAt (fun x : ℝ => 64 * x ^ 7 + 111 * x ^ 8 + 49 * x ^ 9)
        (64 * (7 * t ^ 6) + 111 * (8 * t ^ 7) + 49 * (9 * t ^ 8)) t :=
      (((hasDerivAt_pow 7 t).const_mul 64).add ((hasDerivAt_pow 8 t).const_mul 111)).add
        ((hasDerivAt_pow 9 t).const_mul 49)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)).congr_deriv ?_
    ring
  have hd_den : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
  unfold psiQuarticR
  refine (hd_num.div hd_den hq).congr_deriv ?_
  field_simp [hq]; ring

theorem psiQuarticR_strictMono : StrictMonoOn psiQuarticR (Set.Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht => (hasDerivAt_psiQuarticR ht).continuousAt.continuousWithinAt)
    (fun t ht => by
      have ht' : 0 < t := interior_subset ht
      rw [(hasDerivAt_psiQuarticR ht').deriv]
      positivity)

private theorem div_one_add_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem u_rpow_eq_qdrt_rpow {n : ℕ} {u : ℝ} (hu0 : 0 < u) :
    u ^ ((2 : ℝ) / (n : ℝ)) = (qdrtPos u) ^ ((8 : ℝ) / (n : ℝ)) := by
  have ht0 : 0 < qdrtPos u := qdrtPos_pos hu0
  conv_lhs => rw [← pow_four_qdrtPos hu0.le]
  rw [← Real.rpow_natCast (qdrtPos u) 4, ← Real.rpow_mul ht0.le]
  congr 1; ring

/-- **Exact Calculus Pointwise Bound for `λ < 0` (`botCoordQuarticCalcNeg_ge`):**
For every `u ∈ (0, 1]`, `checkQuarticBotCalculusNeg = true` implies both
`cb * u^{2/n} ≤ q_quartic(u) * D^{w_quartic(u)}` and `ci * u^{2/n} ≤ D^{w_quartic(u)}`. -/
theorem botCoordQuarticCalcNeg_ge {n dNum dDen cbNum cbDen ciNum ciDen : ℕ}
    {cert : QuarticCalcNegCert}
    (hcalc : checkQuarticBotCalculusNeg n dNum dDen cbNum cbDen ciNum ciDen cert = true)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ((cbNum : ℝ) / (cbDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) ≤
        speedWeightQuartic u * ((dNum : ℝ) / (dDen : ℝ)) ^ rppWQuartic u ∧
    ((ciNum : ℝ) / (ciDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) ≤
        ((dNum : ℝ) / (dDen : ℝ)) ^ rppWQuartic u := by
  unfold checkQuarticBotCalculusNeg at hcalc
  simp only [decide_eq_true_eq] at hcalc
  rcases hcalc with ⟨hn, hdD, hdGe, hcbN, hcbD, hciN, hciD, hkMu, hkB, hkI,
    hmuLo0, hmuLoHi, hstepMuPos, hmuLoChk, hmuHiChk,
    htbL0, htbLR, htbR1, hhbL, hhbR, hboxB,
    htiL0, htiLR, htiR1, hhiL, hhiR, hboxI⟩
  set t : ℝ := qdrtPos u
  have ht0 : 0 < t := qdrtPos_pos hu0
  have ht1 : t ≤ 1 := (qdrtPos_mono hu1).trans_eq qdrtPos_one
  rw [u_rpow_eq_qdrt_rpow hu0, rppWQuartic_eq_rppWQuarticT hu0.le, speedWeightQuartic_eq_T_qdrt]
  set D : ℝ := (dNum : ℝ) / (dDen : ℝ)
  set cb : ℝ := (cbNum : ℝ) / (cbDen : ℝ)
  set ci : ℝ := (ciNum : ℝ) / (ciDen : ℝ)
  have hD_ge1 : 1 ≤ D := (one_le_div (Nat.cast_pos.mpr hdD)).mpr (by exact_mod_cast hdGe)
  have hD_pos : 0 < D := lt_of_lt_of_le one_pos hD_ge1
  have hcb_pos : 0 < cb := by dsimp [cb]; positivity
  have hci_pos : 0 < ci := by dsimp [ci]; positivity
  have hDQ_pos : (0 : ℚ) < (dNum : ℚ) / (dDen : ℚ) := by
    have : 0 < dNum := lt_of_lt_of_le hdD hdGe; positivity
  have hmu_br := log_bracket_of_taylor_q hDQ_pos hkMu hmuLo0 (hmuLo0.trans hmuLoHi)
    hstepMuPos hmuLoChk hmuHiChk
  set μ : ℝ := Real.log D
  have hμ_ge : (cert.muLo : ℝ) ≤ μ := by simpa [D, μ] using hmu_br.1
  have hμ_le : μ ≤ (cert.muHi : ℝ) := by simpa [D, μ] using hmu_br.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hDw_eq : ∀ x : ℝ, D ^ rppWQuarticT x = Real.exp (μ * rppWQuarticT x) := fun x => by
    rw [Real.rpow_def_of_pos hD_pos]
  -- Outer `cb` bound via `fb(x) = ln(1 + x) - (8/n) ln x + μ w(x)`
  have hcb_goal : cb * t ^ ((8 : ℝ) / (n : ℝ)) ≤ speedWeightQuarticT t * D ^ rppWQuarticT t := by
    let fb : ℝ → ℝ := fun x => Real.log (speedWeightQuarticT x) - (8 / (n : ℝ)) * Real.log x + μ * rppWQuarticT x
    have hfb_deriv : ∀ x : ℝ, 0 < x →
        HasDerivAt fb ((1 / ((n : ℝ) * x)) *
          ((n : ℝ) * x / (1 + x) + (n : ℝ) * μ * hiQuarticR x - 8)) x := by
      intro x hx
      have h1x : 1 + x ≠ 0 := by linarith
      have hdq : HasDerivAt (fun y => Real.log (speedWeightQuarticT y)) (1 / (1 + x)) x := by
        have hd1 : HasDerivAt speedWeightQuarticT 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
        refine (hd1.log (speedWeightQuarticT_pos hx.le).ne').congr_deriv ?_
        unfold speedWeightQuarticT; field_simp [h1x]
      have hdl := (Real.hasDerivAt_log hx.ne').const_mul (8 / (n : ℝ))
      have hdw := (hasDerivAt_rppWQuarticT hx.le).const_mul μ
      refine ((hdq.sub hdl).add hdw).congr_deriv ?_
      unfold hiQuarticR rppWQuarticTDeriv; field_simp [hn_pos.ne', hx.ne', h1x]; ring
    have hbox_at : ∀ x : ℝ, (cert.tbL : ℝ) ≤ x → x ≤ (cert.tbR : ℝ) →
        cb * x ^ ((8 : ℝ) / (n : ℝ)) ≤ speedWeightQuarticT x * D ^ rppWQuarticT x := by
      intro x hxL hxR
      have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast htbL0) hxL
      have htbL0R : (0 : ℝ) < (cert.tbL : ℝ) := by exact_mod_cast htbL0
      have htbR0R : (0 : ℝ) < (cert.tbR : ℝ) := lt_of_lt_of_le htbL0R (by exact_mod_cast htbLR)
      have hpow_le : (cb * (cert.tbR : ℝ) ^ ((8 : ℝ) / (n : ℝ))) ^ n ≤
          (speedWeightQuarticT (cert.tbL : ℝ) *
            (taylorExpLoQ cert.kB (cert.muLo * rppWQuarticTQ cert.tbL) : ℝ)) ^ n := by
        rw [mul_pow, mul_pow,
            ← Real.rpow_natCast ((cert.tbR : ℝ) ^ ((8 : ℝ) / (n : ℝ))) n,
            ← Real.rpow_mul htbR0R.le, div_mul_cancel₀ _ hn_pos.ne',
            show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            ← speedWeightQuarticTQ_cast]
        have hcast := Rat.cast_le (K := ℝ).mpr hboxB
        push_cast at hcast
        simpa [cb] using hcast
      have hexpB_le : (taylorExpLoQ cert.kB (cert.muLo * rppWQuarticTQ cert.tbL) : ℝ) ≤
          D ^ rppWQuarticT (cert.tbL : ℝ) := by
        have hw_nn : (0 : ℚ) ≤ cert.muLo * rppWQuarticTQ cert.tbL := by
          have : (0 : ℚ) ≤ rppWQuarticTQ cert.tbL := by
            unfold rppWQuarticTQ speedWeightQuarticTQ; have : (0 : ℚ) ≤ cert.tbL := htbL0.le; positivity
          exact mul_nonneg hmuLo0 this
        rw [hDw_eq]
        refine (taylorExpLoQ_le_exp hkB hw_nn).trans (Real.exp_le_exp.mpr ?_)
        rw [Rat.cast_mul, rppWQuarticTQ_cast]
        exact mul_le_mul_of_nonneg_right hμ_ge (rppWQuarticT_nonneg htbL0R.le)
      have hexpB_nn : (0 : ℝ) ≤ (taylorExpLoQ cert.kB (cert.muLo * rppWQuarticTQ cert.tbL) : ℝ) := by
        unfold taylorExpLoQ taylorExpLoStepQ; push_cast
        have hw_nn : (0 : ℝ) ≤ (cert.muLo : ℝ) * (rppWQuarticTQ cert.tbL : ℝ) := by
          rw [rppWQuarticTQ_cast]
          exact mul_nonneg (by exact_mod_cast hmuLo0) (rppWQuarticT_nonneg htbL0R.le)
        have harg : (0 : ℝ) ≤ ((cert.muLo : ℝ) * (rppWQuarticTQ cert.tbL : ℝ)) / (cert.kB : ℝ) := by positivity
        positivity
      have hcore : cb * (cert.tbR : ℝ) ^ ((8 : ℝ) / (n : ℝ)) ≤
          speedWeightQuarticT (cert.tbL : ℝ) * (taylorExpLoQ cert.kB (cert.muLo * rppWQuarticTQ cert.tbL) : ℝ) :=
        le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg (speedWeightQuarticT_pos htbL0R.le).le hexpB_nn) hpow_le
      calc cb * x ^ ((8 : ℝ) / (n : ℝ))
          ≤ cb * (cert.tbR : ℝ) ^ ((8 : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le hxR (by positivity)) hcb_pos.le
        _ ≤ speedWeightQuarticT (cert.tbL : ℝ) *
              (taylorExpLoQ cert.kB (cert.muLo * rppWQuarticTQ cert.tbL) : ℝ) := hcore
        _ ≤ speedWeightQuarticT x * D ^ rppWQuarticT x :=
            mul_le_mul (speedWeightQuarticT_mono hxL)
              (hexpB_le.trans (Real.rpow_le_rpow_of_exponent_le hD_ge1 (rppWQuarticT_mono htbL0R.le hxL)))
              hexpB_nn (speedWeightQuarticT_pos hx0.le).le
    have hlog_iff : ∀ x : ℝ, 0 < x →
        (cb * x ^ ((8 : ℝ) / (n : ℝ)) ≤ speedWeightQuarticT x * D ^ rppWQuarticT x ↔ Real.log cb ≤ fb x) := by
      intro x hx
      have hL : 0 < cb * x ^ ((8 : ℝ) / (n : ℝ)) := mul_pos hcb_pos (Real.rpow_pos_of_pos hx _)
      have hR : 0 < speedWeightQuarticT x * D ^ rppWQuarticT x :=
        mul_pos (speedWeightQuarticT_pos hx.le) (Real.rpow_pos_of_pos hD_pos _)
      rw [← Real.log_le_log_iff hL hR, Real.log_mul hcb_pos.ne' (Real.rpow_pos_of_pos hx _).ne',
          Real.log_rpow hx, Real.log_mul (speedWeightQuarticT_pos hx.le).ne' (Real.rpow_pos_of_pos hD_pos _).ne',
          hDw_eq, Real.log_exp]
      dsimp [fb]; constructor <;> intro h <;> linarith
    by_cases htL : t ≤ (cert.tbL : ℝ)
    · have htbL0R : (0 : ℝ) < (cert.tbL : ℝ) := by exact_mod_cast htbL0
      have hanti : AntitoneOn fb (Set.Ioc 0 (cert.tbL : ℝ)) :=
        antitoneOn_of_deriv_nonpos (convex_Ioc 0 _)
          (fun x hx => (hfb_deriv x hx.1).continuousAt.continuousWithinAt)
          (fun x hx => (hfb_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            have hx' := interior_subset hx
            rw [(hfb_deriv x hx'.1).deriv]
            have hfac : 0 ≤ 1 / ((n : ℝ) * x) := by have := hx'.1; positivity
            have hmono1 : (n : ℝ) * x / (1 + x) ≤ (n : ℝ) * (cert.tbL : ℝ) / (1 + (cert.tbL : ℝ)) := by
              simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left (div_one_add_mono hx'.1 hx'.2) hn_pos.le
            have hmono2 : (n : ℝ) * μ * hiQuarticR x ≤ (n : ℝ) * (cert.muHi : ℝ) * hiQuarticR (cert.tbL : ℝ) := by
              have hhi_le := hiQuarticR_strictMono.monotoneOn hx'.1 htbL0R hx'.2
              have hhi_nn : 0 ≤ hiQuarticR x := by unfold hiQuarticR; have := hx'.1; positivity
              exact mul_le_mul (mul_le_mul_of_nonneg_left hμ_le hn_pos.le) hhi_le hhi_nn
                (mul_nonneg hn_pos.le (by exact_mod_cast (hmuLo0.trans hmuLoHi)))
            have hhbLR : (n : ℝ) * (cert.tbL : ℝ) / (1 + (cert.tbL : ℝ)) +
                (n : ℝ) * (cert.muHi : ℝ) * hiQuarticR (cert.tbL : ℝ) ≤ 8 := by
              rw [← hiQuarticQ_cast]; exact_mod_cast hhbL
            exact mul_nonpos_of_nonneg_of_nonpos hfac (by linarith))
      have hge := hanti ⟨ht0, htL⟩ ⟨htbL0R, le_rfl⟩ htL
      have htbL_ok := (hlog_iff (cert.tbL : ℝ) htbL0R).mp
        (hbox_at (cert.tbL : ℝ) le_rfl (by exact_mod_cast htbLR))
      exact (hlog_iff t ht0).mpr (htbL_ok.trans hge)
    · push Not at htL
      by_cases htR : t ≤ (cert.tbR : ℝ)
      · exact hbox_at t htL.le htR
      · push Not at htR
        rcases hhbR with hR1 | hhbR_ge
        · exfalso
          have h1 : (cert.tbR : ℝ) = 1 := by exact_mod_cast hR1
          linarith
        · have htbL0R : (0 : ℝ) < (cert.tbL : ℝ) := by exact_mod_cast htbL0
          have htbR0 : (0 : ℝ) < (cert.tbR : ℝ) := lt_of_lt_of_le htbL0R (by exact_mod_cast htbLR)
          have hmono : MonotoneOn fb (Set.Icc (cert.tbR : ℝ) 1) :=
            monotoneOn_of_deriv_nonneg (convex_Icc _ 1)
              (fun x hx => (hfb_deriv x (lt_of_lt_of_le htbR0 hx.1)).continuousAt.continuousWithinAt)
              (fun x hx => (hfb_deriv x (lt_of_lt_of_le htbR0 (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                have hx' := interior_subset hx
                have hx0 : 0 < x := lt_of_lt_of_le htbR0 hx'.1
                rw [(hfb_deriv x hx0).deriv]
                have hfac : 0 ≤ 1 / ((n : ℝ) * x) := by positivity
                have hmono1 : (n : ℝ) * (cert.tbR : ℝ) / (1 + (cert.tbR : ℝ)) ≤ (n : ℝ) * x / (1 + x) := by
                  simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left (div_one_add_mono htbR0 hx'.1) hn_pos.le
                have hmono2 : (n : ℝ) * (cert.muLo : ℝ) * hiQuarticR (cert.tbR : ℝ) ≤ (n : ℝ) * μ * hiQuarticR x := by
                  have hhi_le := hiQuarticR_strictMono.monotoneOn htbR0 hx0 hx'.1
                  have hhi_nn : 0 ≤ hiQuarticR (cert.tbR : ℝ) := by unfold hiQuarticR; positivity
                  have hμ_nn : 0 ≤ μ := Real.log_nonneg hD_ge1
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hμ_ge hn_pos.le) hhi_le hhi_nn (by positivity)
                have hhbRR : (8 : ℝ) ≤ (n : ℝ) * (cert.tbR : ℝ) / (1 + (cert.tbR : ℝ)) +
                    (n : ℝ) * (cert.muLo : ℝ) * hiQuarticR (cert.tbR : ℝ) := by
                  rw [← hiQuarticQ_cast]; exact_mod_cast hhbR_ge
                exact mul_nonneg hfac (by linarith))
          have hge := hmono ⟨le_rfl, by exact_mod_cast htbR1⟩ ⟨htR.le, ht1⟩ htR.le
          have htbR_ok := (hlog_iff (cert.tbR : ℝ) htbR0).mp
            (hbox_at (cert.tbR : ℝ) (by exact_mod_cast htbLR) le_rfl)
          exact (hlog_iff t ht0).mpr (htbR_ok.trans hge)
  -- Inner `ci` bound via `fi(x) = -(8/n) ln x + μ w(x)`
  have hci_goal : ci * t ^ ((8 : ℝ) / (n : ℝ)) ≤ D ^ rppWQuarticT t := by
    let fi : ℝ → ℝ := fun x => -(8 / (n : ℝ)) * Real.log x + μ * rppWQuarticT x
    have hfi_deriv : ∀ x : ℝ, 0 < x →
        HasDerivAt fi ((1 / ((n : ℝ) * x)) * ((n : ℝ) * μ * hiQuarticR x - 8)) x := by
      intro x hx
      have h1x : 1 + x ≠ 0 := by linarith
      have hdl := (Real.hasDerivAt_log hx.ne').const_mul (-(8 / (n : ℝ)))
      have hdw := (hasDerivAt_rppWQuarticT hx.le).const_mul μ
      refine (hdl.add hdw).congr_deriv ?_
      unfold hiQuarticR rppWQuarticTDeriv; field_simp [hn_pos.ne', hx.ne', h1x]; ring
    have hbox_at : ∀ x : ℝ, (cert.tiL : ℝ) ≤ x → x ≤ (cert.tiR : ℝ) →
        ci * x ^ ((8 : ℝ) / (n : ℝ)) ≤ D ^ rppWQuarticT x := by
      intro x hxL hxR
      have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast htiL0) hxL
      have htiL0R : (0 : ℝ) < (cert.tiL : ℝ) := by exact_mod_cast htiL0
      have htiR0R : (0 : ℝ) < (cert.tiR : ℝ) := lt_of_lt_of_le htiL0R (by exact_mod_cast htiLR)
      have hpow_le : (ci * (cert.tiR : ℝ) ^ ((8 : ℝ) / (n : ℝ))) ^ n ≤
          (taylorExpLoQ cert.kI (cert.muLo * rppWQuarticTQ cert.tiL) : ℝ) ^ n := by
        rw [mul_pow,
            ← Real.rpow_natCast ((cert.tiR : ℝ) ^ ((8 : ℝ) / (n : ℝ))) n,
            ← Real.rpow_mul htiR0R.le, div_mul_cancel₀ _ hn_pos.ne',
            show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hcast := Rat.cast_le (K := ℝ).mpr hboxI
        push_cast at hcast
        simpa [ci] using hcast
      have hexpI_le : (taylorExpLoQ cert.kI (cert.muLo * rppWQuarticTQ cert.tiL) : ℝ) ≤
          D ^ rppWQuarticT (cert.tiL : ℝ) := by
        have hw_nn : (0 : ℚ) ≤ cert.muLo * rppWQuarticTQ cert.tiL := by
          have : (0 : ℚ) ≤ rppWQuarticTQ cert.tiL := by
            unfold rppWQuarticTQ speedWeightQuarticTQ; have : (0 : ℚ) ≤ cert.tiL := htiL0.le; positivity
          exact mul_nonneg hmuLo0 this
        rw [hDw_eq]
        refine (taylorExpLoQ_le_exp hkI hw_nn).trans (Real.exp_le_exp.mpr ?_)
        rw [Rat.cast_mul, rppWQuarticTQ_cast]
        exact mul_le_mul_of_nonneg_right hμ_ge (rppWQuarticT_nonneg htiL0R.le)
      have hexpI_nn : (0 : ℝ) ≤ (taylorExpLoQ cert.kI (cert.muLo * rppWQuarticTQ cert.tiL) : ℝ) := by
        unfold taylorExpLoQ taylorExpLoStepQ; push_cast
        have hw_nn : (0 : ℝ) ≤ (cert.muLo : ℝ) * (rppWQuarticTQ cert.tiL : ℝ) := by
          rw [rppWQuarticTQ_cast]
          exact mul_nonneg (by exact_mod_cast hmuLo0) (rppWQuarticT_nonneg htiL0R.le)
        have harg : (0 : ℝ) ≤ ((cert.muLo : ℝ) * (rppWQuarticTQ cert.tiL : ℝ)) / (cert.kI : ℝ) := by positivity
        positivity
      have hcore : ci * (cert.tiR : ℝ) ^ ((8 : ℝ) / (n : ℝ)) ≤
          (taylorExpLoQ cert.kI (cert.muLo * rppWQuarticTQ cert.tiL) : ℝ) :=
        le_of_pow_le_pow_left₀ hn.ne' hexpI_nn hpow_le
      calc ci * x ^ ((8 : ℝ) / (n : ℝ))
          ≤ ci * (cert.tiR : ℝ) ^ ((8 : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le hxR (by positivity)) hci_pos.le
        _ ≤ (taylorExpLoQ cert.kI (cert.muLo * rppWQuarticTQ cert.tiL) : ℝ) := hcore
        _ ≤ D ^ rppWQuarticT x :=
            hexpI_le.trans (Real.rpow_le_rpow_of_exponent_le hD_ge1 (rppWQuarticT_mono htiL0R.le hxL))
    have hlog_iff : ∀ x : ℝ, 0 < x →
        (ci * x ^ ((8 : ℝ) / (n : ℝ)) ≤ D ^ rppWQuarticT x ↔ Real.log ci ≤ fi x) := by
      intro x hx
      have hL : 0 < ci * x ^ ((8 : ℝ) / (n : ℝ)) := mul_pos hci_pos (Real.rpow_pos_of_pos hx _)
      have hR : 0 < D ^ rppWQuarticT x := Real.rpow_pos_of_pos hD_pos _
      rw [← Real.log_le_log_iff hL hR, Real.log_mul hci_pos.ne' (Real.rpow_pos_of_pos hx _).ne',
          Real.log_rpow hx, hDw_eq, Real.log_exp]
      dsimp [fi]; constructor <;> intro h <;> linarith
    by_cases htL : t ≤ (cert.tiL : ℝ)
    · have htiL0R : (0 : ℝ) < (cert.tiL : ℝ) := by exact_mod_cast htiL0
      have hanti : AntitoneOn fi (Set.Ioc 0 (cert.tiL : ℝ)) :=
        antitoneOn_of_deriv_nonpos (convex_Ioc 0 _)
          (fun x hx => (hfi_deriv x hx.1).continuousAt.continuousWithinAt)
          (fun x hx => (hfi_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            have hx' := interior_subset hx
            rw [(hfi_deriv x hx'.1).deriv]
            have hfac : 0 ≤ 1 / ((n : ℝ) * x) := by have := hx'.1; positivity
            have hmono2 : (n : ℝ) * μ * hiQuarticR x ≤ (n : ℝ) * (cert.muHi : ℝ) * hiQuarticR (cert.tiL : ℝ) := by
              have hhi_le := hiQuarticR_strictMono.monotoneOn hx'.1 htiL0R hx'.2
              have hhi_nn : 0 ≤ hiQuarticR x := by unfold hiQuarticR; have := hx'.1; positivity
              exact mul_le_mul (mul_le_mul_of_nonneg_left hμ_le hn_pos.le) hhi_le hhi_nn
                (mul_nonneg hn_pos.le (by exact_mod_cast (hmuLo0.trans hmuLoHi)))
            have hhiLR : (n : ℝ) * (cert.muHi : ℝ) * hiQuarticR (cert.tiL : ℝ) ≤ 8 := by
              rw [← hiQuarticQ_cast]; exact_mod_cast hhiL
            exact mul_nonpos_of_nonneg_of_nonpos hfac (by linarith))
      have hge := hanti ⟨ht0, htL⟩ ⟨htiL0R, le_rfl⟩ htL
      have htiL_ok := (hlog_iff (cert.tiL : ℝ) htiL0R).mp
        (hbox_at (cert.tiL : ℝ) le_rfl (by exact_mod_cast htiLR))
      exact (hlog_iff t ht0).mpr (htiL_ok.trans hge)
    · push Not at htL
      by_cases htR : t ≤ (cert.tiR : ℝ)
      · exact hbox_at t htL.le htR
      · push Not at htR
        rcases hhiR with hR1 | hhiR_ge
        · exfalso
          have h1 : (cert.tiR : ℝ) = 1 := by exact_mod_cast hR1
          linarith
        · have htiL0R : (0 : ℝ) < (cert.tiL : ℝ) := by exact_mod_cast htiL0
          have htiR0 : (0 : ℝ) < (cert.tiR : ℝ) := lt_of_lt_of_le htiL0R (by exact_mod_cast htiLR)
          have hmono : MonotoneOn fi (Set.Icc (cert.tiR : ℝ) 1) :=
            monotoneOn_of_deriv_nonneg (convex_Icc _ 1)
              (fun x hx => (hfi_deriv x (lt_of_lt_of_le htiR0 hx.1)).continuousAt.continuousWithinAt)
              (fun x hx => (hfi_deriv x (lt_of_lt_of_le htiR0 (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                have hx' := interior_subset hx
                have hx0 : 0 < x := lt_of_lt_of_le htiR0 hx'.1
                rw [(hfi_deriv x hx0).deriv]
                have hfac : 0 ≤ 1 / ((n : ℝ) * x) := by positivity
                have hmono2 : (n : ℝ) * (cert.muLo : ℝ) * hiQuarticR (cert.tiR : ℝ) ≤ (n : ℝ) * μ * hiQuarticR x := by
                  have hhi_le := hiQuarticR_strictMono.monotoneOn htiR0 hx0 hx'.1
                  have hhi_nn : 0 ≤ hiQuarticR (cert.tiR : ℝ) := by unfold hiQuarticR; positivity
                  have hμ_nn : 0 ≤ μ := Real.log_nonneg hD_ge1
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hμ_ge hn_pos.le) hhi_le hhi_nn (by positivity)
                have hhiRR : (8 : ℝ) ≤ (n : ℝ) * (cert.muLo : ℝ) * hiQuarticR (cert.tiR : ℝ) := by
                  rw [← hiQuarticQ_cast]; exact_mod_cast hhiR_ge
                exact mul_nonneg hfac (by linarith))
          have hge := hmono ⟨le_rfl, by exact_mod_cast htiR1⟩ ⟨htR.le, ht1⟩ htR.le
          have htiR_ok := (hlog_iff (cert.tiR : ℝ) htiR0).mp
            (hbox_at (cert.tiR : ℝ) (by exact_mod_cast htiLR) le_rfl)
          exact (hlog_iff t ht0).mpr (htiR_ok.trans hge)
  exact ⟨hcb_goal, hci_goal⟩

/-- **Exact Calculus Pointwise Bound for `λ ≥ 0` (`botCoordQuarticCalcPos_ge`):**
For every `u ∈ (0, 1]`, `checkQuarticBotCalculusPos = true` implies both
`cb * u^{2/n} * C^{w_quartic(u)} ≤ q_quartic(u)` and `ci * u^{2/n} * C^{w_quartic(u)} ≤ 1`. -/
theorem botCoordQuarticCalcPos_ge {n cNum cDen cbNum cbDen ciNum ciDen : ℕ}
    {cert : QuarticCalcPosCert}
    (hcalc : checkQuarticBotCalculusPos n cNum cDen cbNum cbDen ciNum ciDen cert = true)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ((cbNum : ℝ) / (cbDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) *
        ((cNum : ℝ) / (cDen : ℝ)) ^ rppWQuartic u ≤ speedWeightQuartic u ∧
    ((ciNum : ℝ) / (ciDen : ℝ)) * u ^ ((2 : ℝ) / (n : ℝ)) *
        ((cNum : ℝ) / (cDen : ℝ)) ^ rppWQuartic u ≤ 1 := by
  unfold checkQuarticBotCalculusPos at hcalc
  by_cases hbase :
      decide (
        0 < n ∧ 0 < cDen ∧ cDen ≤ cNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen ∧
        0 < cert.kLam ∧ 0 < cert.kB ∧
        0 ≤ cert.lamLo ∧ cert.lamLo ≤ cert.lamHi ∧
        0 < taylorExpNegLoStepQ (cert.lamLo / (cert.kLam : ℚ)) ∧
        1 ≤ ((cNum : ℚ) / (cDen : ℚ)) * (taylorExpNegLoStepQ (cert.lamLo / (cert.kLam : ℚ))) ^ cert.kLam ∧
        ((cNum : ℚ) / (cDen : ℚ)) ≤ taylorExpLoQ cert.kLam cert.lamHi ∧
        ciNum ^ 2 * cNum ≤ ciDen ^ 2 * cDen ∧
        cbNum ^ 2 * cNum ≤ 4 * cbDen ^ 2 * cDen ∧
        0 < cert.tL ∧ cert.tL ≤ cert.tR ∧ cert.tR ≤ 1) = true
  · simp only [hbase, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcalc
    rcases decide_eq_true_eq.mp hbase with ⟨hn, hcD, hcGe, hcbN, hcbD, hciN, hciD,
      hkLam, hkB, hlamLo0, hlamLoHi, hstepLamPos, hlamLoChk, hlamHiChk,
      hciPow, hcb1Pow, htL0, htLR, htR1⟩
    set t : ℝ := qdrtPos u
    have ht0 : 0 < t := qdrtPos_pos hu0
    have ht1 : t ≤ 1 := (qdrtPos_mono hu1).trans_eq qdrtPos_one
    rw [u_rpow_eq_qdrt_rpow hu0, rppWQuartic_eq_rppWQuarticT hu0.le, speedWeightQuartic_eq_T_qdrt]
    set C : ℝ := (cNum : ℝ) / (cDen : ℝ)
    set cb : ℝ := (cbNum : ℝ) / (cbDen : ℝ)
    set ci : ℝ := (ciNum : ℝ) / (ciDen : ℝ)
    have hC_ge1 : 1 ≤ C := (one_le_div (Nat.cast_pos.mpr hcD)).mpr (by exact_mod_cast hcGe)
    have hC_pos : 0 < C := lt_of_lt_of_le one_pos hC_ge1
    have hcb_pos : 0 < cb := by dsimp [cb]; positivity
    have hci_pos : 0 < ci := by dsimp [ci]; positivity
    have hCQ_pos : (0 : ℚ) < (cNum : ℚ) / (cDen : ℚ) := by
      have : 0 < cNum := lt_of_lt_of_le hcD hcGe; positivity
    have hlam_br := log_bracket_of_taylor_q hCQ_pos hkLam hlamLo0 (hlamLo0.trans hlamLoHi)
      hstepLamPos hlamLoChk hlamHiChk
    set lam : ℝ := Real.log C
    have hlam_ge : (cert.lamLo : ℝ) ≤ lam := by simpa [C, lam] using hlam_br.1
    have hlam_le : lam ≤ (cert.lamHi : ℝ) := by simpa [C, lam] using hlam_br.2
    have hlam_nn : 0 ≤ lam := Real.log_nonneg hC_ge1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    -- Exact `ci` bound at `t = 1` (`w(1) = 1/2`)
    have hci_goal : ci * t ^ ((8 : ℝ) / (n : ℝ)) * C ^ rppWQuarticT t ≤ 1 := by
      have ht_rpow : t ^ ((8 : ℝ) / (n : ℝ)) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by positivity)
      have hCw_le : C ^ rppWQuarticT t ≤ C ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hC_ge1 ((rppWQuarticT_mono ht0.le ht1).trans_eq rppWQuarticT_one)
      have hci_le : ci * C ^ (1 / 2 : ℝ) ≤ 1 := by
        have hpow : (ci * C ^ (1 / 2 : ℝ)) ^ 2 ≤ (1 : ℝ) ^ 2 := by
          rw [one_pow, mul_pow, ← Real.rpow_natCast (C ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hC_pos.le,
              show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
          dsimp [ci, C]
          rw [div_pow, div_mul_div_comm, div_le_one (by positivity)]
          have hcast : ((ciNum ^ 2 * cNum : ℕ) : ℝ) ≤ ((ciDen ^ 2 * cDen : ℕ) : ℝ) := by
            exact_mod_cast hciPow
          push_cast at hcast; linarith
        exact le_of_pow_le_pow_left₀ (by norm_num) zero_le_one hpow
      calc ci * t ^ ((8 : ℝ) / (n : ℝ)) * C ^ rppWQuarticT t
          ≤ ci * 1 * C ^ (1 / 2 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ht_rpow hci_pos.le) hCw_le
              (Real.rpow_nonneg hC_pos.le _) (by positivity)
        _ = ci * C ^ (1 / 2 : ℝ) := by ring
        _ ≤ 1 := hci_le
    -- Exact `cb` bound at `t = 1` (`q(1) = 2`, `w(1) = 1/2`)
    have hcb_at1 : cb * (1 : ℝ) ^ ((8 : ℝ) / (n : ℝ)) * C ^ rppWQuarticT 1 ≤ speedWeightQuarticT 1 := by
      rw [Real.one_rpow, mul_one, rppWQuarticT_one]
      have hq1 : speedWeightQuarticT 1 = 2 := by unfold speedWeightQuarticT; norm_num
      rw [hq1]
      have hpow : (cb * C ^ (1 / 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (C ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hC_pos.le,
            show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
        dsimp [cb, C]
        rw [div_pow, div_mul_div_comm, div_le_iff₀ (by positivity)]
        have hcast : ((cbNum ^ 2 * cNum : ℕ) : ℝ) ≤ ((4 * cbDen ^ 2 * cDen : ℕ) : ℝ) := by
          exact_mod_cast hcb1Pow
        push_cast at hcast; linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
    -- Main `cb` bound via `fp(x) = ln(1+x) - (8/n) ln x - lam w(x)` and `Phi(x) = n x/(1+x) - 8 - n lam h_i(x)`
    let fp : ℝ → ℝ := fun x => Real.log (speedWeightQuarticT x) - (8 / (n : ℝ)) * Real.log x - lam * rppWQuarticT x
    let Phi : ℝ → ℝ := fun x => (n : ℝ) * x / (1 + x) - 8 - (n : ℝ) * lam * hiQuarticR x
    have hCw_eq : ∀ x : ℝ, C ^ rppWQuarticT x = Real.exp (lam * rppWQuarticT x) := fun x => by
      rw [Real.rpow_def_of_pos hC_pos]
    have hlog_iff : ∀ x : ℝ, 0 < x →
        (cb * x ^ ((8 : ℝ) / (n : ℝ)) * C ^ rppWQuarticT x ≤ speedWeightQuarticT x ↔ Real.log cb ≤ fp x) := by
      intro x hx
      have hL : 0 < cb * x ^ ((8 : ℝ) / (n : ℝ)) * C ^ rppWQuarticT x :=
        mul_pos (mul_pos hcb_pos (Real.rpow_pos_of_pos hx _)) (Real.rpow_pos_of_pos hC_pos _)
      have hR : 0 < speedWeightQuarticT x := speedWeightQuarticT_pos hx.le
      rw [← Real.log_le_log_iff hL hR,
          Real.log_mul (mul_pos hcb_pos (Real.rpow_pos_of_pos hx _)).ne' (Real.rpow_pos_of_pos hC_pos _).ne',
          Real.log_mul hcb_pos.ne' (Real.rpow_pos_of_pos hx _).ne',
          Real.log_rpow hx, hCw_eq, Real.log_exp]
      dsimp [fp]; constructor <;> intro h <;> linarith
    have hfp_deriv : ∀ x : ℝ, 0 < x → HasDerivAt fp ((1 / ((n : ℝ) * x)) * Phi x) x := by
      intro x hx
      have h1x : 1 + x ≠ 0 := by linarith
      have hdq : HasDerivAt (fun y => Real.log (speedWeightQuarticT y)) (1 / (1 + x)) x := by
        have hd1 : HasDerivAt speedWeightQuarticT 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
        refine (hd1.log (speedWeightQuarticT_pos hx.le).ne').congr_deriv ?_
        unfold speedWeightQuarticT; field_simp [h1x]
      have hdl := (Real.hasDerivAt_log hx.ne').const_mul (8 / (n : ℝ))
      have hdw := (hasDerivAt_rppWQuarticT hx.le).const_mul lam
      refine ((hdq.sub hdl).sub hdw).congr_deriv ?_
      dsimp [Phi]; unfold hiQuarticR rppWQuarticTDeriv; field_simp [hn_pos.ne', hx.ne', h1x]
    have hPhi_deriv : ∀ x : ℝ, 0 < x →
        HasDerivAt Phi (((n : ℝ) / (1 + x) ^ 2) * (1 - lam * psiQuarticR x)) x := by
      intro x hx
      have h1x : 1 + x ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun y => (n : ℝ) * y / (1 + y)) ((n : ℝ) / (1 + x) ^ 2) x := by
        have hnum : HasDerivAt (fun y => (n : ℝ) * y) (n : ℝ) x := by
          simpa using (hasDerivAt_id x).const_mul (n : ℝ)
        have hden : HasDerivAt (fun y => 1 + y) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
        refine (hnum.div hden h1x).congr_deriv ?_
        field_simp [h1x]; ring
      have hd2 := (hasDerivAt_hiQuarticR hx).const_mul ((n : ℝ) * lam)
      refine ((hd1.sub (hasDerivAt_const x (8 : ℝ))).sub hd2).congr_deriv ?_
      unfold psiQuarticR; field_simp [h1x]; ring
    have hcb_goal : cb * t ^ ((8 : ℝ) / (n : ℝ)) * C ^ rppWQuarticT t ≤ speedWeightQuarticT t := by
      cases hmode : cert.isMonoDec
      · -- Mode 2 (`isMonoDec = false`): unique interior min bracket `[tL, tR]` + right endpoint `1`
        simp only [hmode, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcalc
        rcases hcalc with ⟨hpsiL, hPhiL, hPhiR, hstepBPos, hboxB⟩
        have htL0R : (0 : ℝ) < (cert.tL : ℝ) := by exact_mod_cast htL0
        have htR0R : (0 : ℝ) < (cert.tR : ℝ) := lt_of_lt_of_le htL0R (by exact_mod_cast htLR)
        have hbox_at : ∀ x : ℝ, (cert.tL : ℝ) ≤ x → x ≤ (cert.tR : ℝ) →
            cb * x ^ ((8 : ℝ) / (n : ℝ)) * C ^ rppWQuarticT x ≤ speedWeightQuarticT x := by
          intro x hxL hxR
          have hx0 : 0 < x := lt_of_lt_of_le htL0R hxL
          set stepB := taylorExpNegLoStepQ (cert.lamHi * rppWQuarticTQ cert.tR / (cert.kB : ℚ))
          have hstepBPosR : (0 : ℝ) < (stepB : ℝ) := by exact_mod_cast hstepBPos
          have hpow_le : (cb * (cert.tR : ℝ) ^ ((8 : ℝ) / (n : ℝ))) ^ n ≤
              (speedWeightQuarticT (cert.tL : ℝ) * (stepB : ℝ) ^ cert.kB) ^ n := by
            rw [mul_pow, mul_pow,
                ← Real.rpow_natCast ((cert.tR : ℝ) ^ ((8 : ℝ) / (n : ℝ))) n,
                ← Real.rpow_mul htR0R.le, div_mul_cancel₀ _ hn_pos.ne',
                show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                ← speedWeightQuarticTQ_cast]
            have hcast := Rat.cast_le (K := ℝ).mpr hboxB
            push_cast at hcast
            simpa [cb, stepB] using hcast
          have hcore : cb * (cert.tR : ℝ) ^ ((8 : ℝ) / (n : ℝ)) ≤
              speedWeightQuarticT (cert.tL : ℝ) * (stepB : ℝ) ^ cert.kB :=
            le_of_pow_le_pow_left₀ hn.ne'
              (mul_nonneg (speedWeightQuarticT_pos htL0R.le).le (pow_nonneg hstepBPosR.le _)) hpow_le
          have hw_nnQ : (0 : ℚ) ≤ cert.lamHi * rppWQuarticTQ cert.tR := by
            have : (0 : ℚ) ≤ rppWQuarticTQ cert.tR := by
              unfold rppWQuarticTQ speedWeightQuarticTQ; have : (0 : ℚ) ≤ cert.tR := (htL0.le.trans htLR); positivity
            exact mul_nonneg (hlamLo0.trans hlamLoHi) this
          have hstep_le : (stepB : ℝ) ^ cert.kB ≤ Real.exp (-((cert.lamHi * rppWQuarticTQ cert.tR : ℚ) : ℝ)) :=
            taylorExpNegLo_pow_le_exp_neg hkB hw_nnQ hstepBPos
          have hexp_le : C ^ rppWQuarticT x * (stepB : ℝ) ^ cert.kB ≤ 1 := by
            rw [hCw_eq]
            have h1 := mul_le_mul_of_nonneg_left hstep_le (Real.exp_pos (lam * rppWQuarticT x)).le
            rw [← Real.exp_add] at h1
            refine h1.trans (Real.exp_le_one_iff.mpr ?_)
            rw [Rat.cast_mul, rppWQuarticTQ_cast]
            have h2 : lam * rppWQuarticT x ≤ (cert.lamHi : ℝ) * rppWQuarticT (cert.tR : ℝ) :=
              mul_le_mul hlam_le (rppWQuarticT_mono hx0.le hxR) (rppWQuarticT_nonneg hx0.le)
                (by exact_mod_cast (hlamLo0.trans hlamLoHi))
            linarith
          have hstep1 : cb * x ^ ((8 : ℝ) / (n : ℝ)) ≤ speedWeightQuarticT x * (stepB : ℝ) ^ cert.kB :=
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le hxR (by positivity)) hcb_pos.le).trans
              (hcore.trans (mul_le_mul_of_nonneg_right (speedWeightQuarticT_mono hxL) (pow_nonneg hstepBPosR.le _)))
          calc cb * x ^ ((8 : ℝ) / (n : ℝ)) * C ^ rppWQuarticT x
              ≤ (speedWeightQuarticT x * (stepB : ℝ) ^ cert.kB) * C ^ rppWQuarticT x :=
                mul_le_mul_of_nonneg_right hstep1 (Real.rpow_nonneg hC_pos.le _)
            _ = speedWeightQuarticT x * (C ^ rppWQuarticT x * (stepB : ℝ) ^ cert.kB) := by ring
            _ ≤ speedWeightQuarticT x * 1 := mul_le_mul_of_nonneg_left hexp_le (speedWeightQuarticT_pos hx0.le).le
            _ = speedWeightQuarticT x := mul_one _
        by_cases htL : t ≤ (cert.tL : ℝ)
        · have hPhi_mono : MonotoneOn Phi (Set.Ioc 0 (cert.tL : ℝ)) :=
            monotoneOn_of_deriv_nonneg (convex_Ioc 0 _)
              (fun x hx => (hPhi_deriv x hx.1).continuousAt.continuousWithinAt)
              (fun x hx => (hPhi_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                have hx' := interior_subset hx
                rw [(hPhi_deriv x hx'.1).deriv]
                have hpsi_le := psiQuarticR_strictMono.monotoneOn hx'.1 htL0R hx'.2
                have hpsi_nn : 0 ≤ psiQuarticR x := by unfold psiQuarticR; have := hx'.1; positivity
                have hprod : lam * psiQuarticR x ≤ (cert.lamHi : ℝ) * psiQuarticR (cert.tL : ℝ) :=
                  mul_le_mul hlam_le hpsi_le hpsi_nn (by exact_mod_cast (hlamLo0.trans hlamLoHi))
                have hpsiLR : (cert.lamHi : ℝ) * psiQuarticR (cert.tL : ℝ) ≤ 1 := by
                  rw [← psiQuarticQ_cast]; exact_mod_cast hpsiL
                exact mul_nonneg (by positivity) (by linarith))
          have hPhi_tL : Phi (cert.tL : ℝ) ≤ 0 := by
            have h1 : (n : ℝ) * (cert.tL : ℝ) / (1 + (cert.tL : ℝ)) - 8 -
                (n : ℝ) * (cert.lamLo : ℝ) * hiQuarticR (cert.tL : ℝ) ≤ 0 := by
              rw [← hiQuarticQ_cast]; exact_mod_cast hPhiL
            have hhi_nn : 0 ≤ hiQuarticR (cert.tL : ℝ) := by unfold hiQuarticR; positivity
            have h2 : (n : ℝ) * (cert.lamLo : ℝ) * hiQuarticR (cert.tL : ℝ) ≤
                (n : ℝ) * lam * hiQuarticR (cert.tL : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_ge hn_pos.le) hhi_nn
            dsimp [Phi]; linarith
          have hanti : AntitoneOn fp (Set.Ioc 0 (cert.tL : ℝ)) :=
            antitoneOn_of_deriv_nonpos (convex_Ioc 0 _)
              (fun x hx => (hfp_deriv x hx.1).continuousAt.continuousWithinAt)
              (fun x hx => (hfp_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                have hx' := interior_subset hx
                rw [(hfp_deriv x hx'.1).deriv]
                exact mul_nonpos_of_nonneg_of_nonpos (by have := hx'.1; positivity)
                  ((hPhi_mono hx' ⟨htL0R, le_rfl⟩ hx'.2).trans hPhi_tL))
          have hge := hanti ⟨ht0, htL⟩ ⟨htL0R, le_rfl⟩ htL
          have htL_ok := (hlog_iff (cert.tL : ℝ) htL0R).mp
            (hbox_at (cert.tL : ℝ) le_rfl (by exact_mod_cast htLR))
          exact (hlog_iff t ht0).mpr (htL_ok.trans hge)
        · push Not at htL
          by_cases htR : t ≤ (cert.tR : ℝ)
          · exact hbox_at t htL.le htR
          · push Not at htR
            rcases hPhiR with hR1 | hPhiR_ge
            · exfalso
              have h1 : (cert.tR : ℝ) = 1 := by exact_mod_cast hR1
              linarith
            · have hPhi_tR : 0 ≤ Phi (cert.tR : ℝ) := by
                have h1 : 0 ≤ (n : ℝ) * (cert.tR : ℝ) / (1 + (cert.tR : ℝ)) - 8 -
                    (n : ℝ) * (cert.lamHi : ℝ) * hiQuarticR (cert.tR : ℝ) := by
                  rw [← hiQuarticQ_cast]; exact_mod_cast hPhiR_ge
                have hhi_nn : 0 ≤ hiQuarticR (cert.tR : ℝ) := by unfold hiQuarticR; positivity
                have h2 : (n : ℝ) * lam * hiQuarticR (cert.tR : ℝ) ≤
                    (n : ℝ) * (cert.lamHi : ℝ) * hiQuarticR (cert.tR : ℝ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_le hn_pos.le) hhi_nn
                dsimp [Phi]; linarith
              have hfp_cont : ContinuousOn fp (Set.Icc (cert.tR : ℝ) 1) :=
                fun x hx => (hfp_deriv x (lt_of_lt_of_le htR0R hx.1)).continuousAt.continuousWithinAt
              rcases isCompact_Icc.exists_isMinOn ⟨t, htR.le, ht1⟩ hfp_cont with ⟨x0, hx0_mem, hx0_min⟩
              have hmin_ge : min (fp (cert.tR : ℝ)) (fp 1) ≤ fp x0 := by
                by_cases hxL : x0 = (cert.tR : ℝ)
                · rw [hxL]; exact min_le_left _ _
                · by_cases hxR : x0 = 1
                  · rw [hxR]; exact min_le_right _ _
                  · have hx0_ltL : (cert.tR : ℝ) < x0 := lt_of_le_of_ne hx0_mem.1 (Ne.symm hxL)
                    have hx0_ltR : x0 < 1 := lt_of_le_of_ne hx0_mem.2 hxR
                    have hx0_pos : 0 < x0 := lt_trans htR0R hx0_ltL
                    have hderiv0 : deriv fp x0 = 0 :=
                      (hx0_min.isLocalMin (Icc_mem_nhds hx0_ltL hx0_ltR)).deriv_eq_zero
                    rw [(hfp_deriv x0 hx0_pos).deriv] at hderiv0
                    have hPhi0 : Phi x0 = 0 := (mul_eq_zero.mp hderiv0).resolve_left (by positivity)
                    by_cases hpsi0 : lam * psiQuarticR x0 < 1
                    · exfalso
                      have hPhi_smono : StrictMonoOn Phi (Set.Icc (cert.tR : ℝ) x0) :=
                        strictMonoOn_of_deriv_pos (convex_Icc _ _)
                          (fun x hx => (hPhi_deriv x (lt_of_lt_of_le htR0R hx.1)).continuousAt.continuousWithinAt)
                          (fun x hx => by
                            have hx' := interior_subset hx
                            have hxpos : 0 < x := lt_of_lt_of_le htR0R hx'.1
                            rw [(hPhi_deriv x hxpos).deriv]
                            have hps := psiQuarticR_strictMono.monotoneOn hxpos hx0_pos hx'.2
                            have h1 : lam * psiQuarticR x ≤ lam * psiQuarticR x0 :=
                              mul_le_mul_of_nonneg_left hps hlam_nn
                            exact mul_pos (by positivity) (by linarith))
                      have hlt := hPhi_smono ⟨le_rfl, hx0_ltL.le⟩ ⟨hx0_ltL.le, le_rfl⟩ hx0_ltL
                      linarith
                    · push Not at hpsi0
                      have hPhi_anti : AntitoneOn Phi (Set.Icc x0 1) :=
                        antitoneOn_of_deriv_nonpos (convex_Icc _ _)
                          (fun x hx => (hPhi_deriv x (lt_of_lt_of_le hx0_pos hx.1)).continuousAt.continuousWithinAt)
                          (fun x hx => (hPhi_deriv x (lt_of_lt_of_le hx0_pos (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
                          (fun x hx => by
                            have hx' := interior_subset hx
                            have hxpos : 0 < x := lt_of_lt_of_le hx0_pos hx'.1
                            rw [(hPhi_deriv x hxpos).deriv]
                            have hps := psiQuarticR_strictMono.monotoneOn hx0_pos hxpos hx'.1
                            have h1 : lam * psiQuarticR x0 ≤ lam * psiQuarticR x :=
                              mul_le_mul_of_nonneg_left hps hlam_nn
                            exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
                      have hfp_anti : AntitoneOn fp (Set.Icc x0 1) :=
                        antitoneOn_of_deriv_nonpos (convex_Icc _ _)
                          (fun x hx => (hfp_deriv x (lt_of_lt_of_le hx0_pos hx.1)).continuousAt.continuousWithinAt)
                          (fun x hx => (hfp_deriv x (lt_of_lt_of_le hx0_pos (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
                          (fun x hx => by
                            have hx' := interior_subset hx
                            have hxpos : 0 < x := lt_of_lt_of_le hx0_pos hx'.1
                            rw [(hfp_deriv x hxpos).deriv]
                            have hle0 : Phi x ≤ 0 := (hPhi_anti ⟨le_rfl, hx0_ltR.le⟩ hx' hx'.1).trans hPhi0.le
                            exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle0)
                      exact (min_le_right _ _).trans (hfp_anti ⟨le_rfl, hx0_ltR.le⟩ ⟨hx0_ltR.le, le_rfl⟩ hx0_ltR.le)
              have htR_ok := (hlog_iff (cert.tR : ℝ) htR0R).mp
                (hbox_at (cert.tR : ℝ) (by exact_mod_cast htLR) le_rfl)
              have h1_ok := (hlog_iff 1 one_pos).mp hcb_at1
              exact (hlog_iff t ht0).mpr ((le_min htR_ok h1_ok).trans (hmin_ge.trans (hx0_min ⟨htR.le, ht1⟩)))
      · -- Mode 1 (`isMonoDec = true`): `Phi ≤ 0` on all of `(0, 1]`, so `fp(t) ≥ fp(1)`
        simp only [hmode, ↓reduceIte, decide_eq_true_eq] at hcalc
        rcases hcalc with ⟨hpsiL, hpsiR, hPhiBox⟩
        have htL0R : (0 : ℝ) < (cert.tL : ℝ) := by exact_mod_cast htL0
        have htR0R : (0 : ℝ) < (cert.tR : ℝ) := lt_of_lt_of_le htL0R (by exact_mod_cast htLR)
        have hPhi_box : ∀ x : ℝ, (cert.tL : ℝ) ≤ x → x ≤ (cert.tR : ℝ) → Phi x ≤ 0 := by
          intro x hxL hxR
          have hx0 : 0 < x := lt_of_lt_of_le htL0R hxL
          have h1 : (n : ℝ) * x / (1 + x) ≤ (n : ℝ) * (cert.tR : ℝ) / (1 + (cert.tR : ℝ)) := by
            simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left (div_one_add_mono hx0 hxR) hn_pos.le
          have h2 : (n : ℝ) * (cert.lamLo : ℝ) * hiQuarticR (cert.tL : ℝ) ≤ (n : ℝ) * lam * hiQuarticR x := by
            have hhi_le := hiQuarticR_strictMono.monotoneOn htL0R hx0 hxL
            have hhi_nn : 0 ≤ hiQuarticR (cert.tL : ℝ) := by unfold hiQuarticR; positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_left hlam_ge hn_pos.le) hhi_le hhi_nn (by positivity)
          have hboxR : (n : ℝ) * (cert.tR : ℝ) / (1 + (cert.tR : ℝ)) - 8 -
              (n : ℝ) * (cert.lamLo : ℝ) * hiQuarticR (cert.tL : ℝ) ≤ 0 := by
            rw [← hiQuarticQ_cast]; exact_mod_cast hPhiBox
          dsimp [Phi]; linarith
        have hPhi_all : ∀ x : ℝ, 0 < x → x ≤ 1 → Phi x ≤ 0 := by
          intro x hx0 hx1
          by_cases hxL : x ≤ (cert.tL : ℝ)
          · have hPhi_mono : MonotoneOn Phi (Set.Ioc 0 (cert.tL : ℝ)) :=
              monotoneOn_of_deriv_nonneg (convex_Ioc 0 _)
                (fun y hy => (hPhi_deriv y hy.1).continuousAt.continuousWithinAt)
                (fun y hy => (hPhi_deriv y (interior_subset hy).1).differentiableAt.differentiableWithinAt)
                (fun y hy => by
                  have hy' := interior_subset hy
                  rw [(hPhi_deriv y hy'.1).deriv]
                  have hps := psiQuarticR_strictMono.monotoneOn hy'.1 htL0R hy'.2
                  have hps_nn : 0 ≤ psiQuarticR y := by unfold psiQuarticR; have := hy'.1; positivity
                  have hprod : lam * psiQuarticR y ≤ (cert.lamHi : ℝ) * psiQuarticR (cert.tL : ℝ) :=
                    mul_le_mul hlam_le hps hps_nn (by exact_mod_cast (hlamLo0.trans hlamLoHi))
                  have hpsiLR : (cert.lamHi : ℝ) * psiQuarticR (cert.tL : ℝ) ≤ 1 := by
                    rw [← psiQuarticQ_cast]; exact_mod_cast hpsiL
                  exact mul_nonneg (by positivity) (by linarith))
            exact (hPhi_mono ⟨hx0, hxL⟩ ⟨htL0R, le_rfl⟩ hxL).trans (hPhi_box (cert.tL : ℝ) le_rfl (by exact_mod_cast htLR))
          · push Not at hxL
            by_cases hxR : x ≤ (cert.tR : ℝ)
            · exact hPhi_box x hxL.le hxR
            · push Not at hxR
              rcases hpsiR with hR1 | hpsiR_ge
              · exfalso
                have : (cert.tR : ℝ) = 1 := by exact_mod_cast hR1
                linarith
              · have hPhi_anti : AntitoneOn Phi (Set.Icc (cert.tR : ℝ) 1) :=
                  antitoneOn_of_deriv_nonpos (convex_Icc _ 1)
                    (fun y hy => (hPhi_deriv y (lt_of_lt_of_le htR0R hy.1)).continuousAt.continuousWithinAt)
                    (fun y hy => (hPhi_deriv y (lt_of_lt_of_le htR0R (interior_subset hy).1)).differentiableAt.differentiableWithinAt)
                    (fun y hy => by
                      have hy' := interior_subset hy
                      have hypos : 0 < y := lt_of_lt_of_le htR0R hy'.1
                      rw [(hPhi_deriv y hypos).deriv]
                      have hps := psiQuarticR_strictMono.monotoneOn htR0R hypos hy'.1
                      have hps_nn : 0 ≤ psiQuarticR (cert.tR : ℝ) := by unfold psiQuarticR; positivity
                      have hprod : (cert.lamLo : ℝ) * psiQuarticR (cert.tR : ℝ) ≤ lam * psiQuarticR y :=
                        mul_le_mul hlam_ge hps hps_nn hlam_nn
                      have hpsiRR : (1 : ℝ) ≤ (cert.lamLo : ℝ) * psiQuarticR (cert.tR : ℝ) := by
                        rw [← psiQuarticQ_cast]; exact_mod_cast hpsiR_ge
                      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
                exact (hPhi_anti ⟨le_rfl, by exact_mod_cast htR1⟩ ⟨hxR.le, hx1⟩ hxR.le).trans
                  (hPhi_box (cert.tR : ℝ) (by exact_mod_cast htLR) le_rfl)
        have hfp_anti : AntitoneOn fp (Set.Ioc 0 1) :=
          antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
            (fun x hx => (hfp_deriv x hx.1).continuousAt.continuousWithinAt)
            (fun x hx => (hfp_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              have hx' := interior_subset hx
              rw [(hfp_deriv x hx'.1).deriv]
              exact mul_nonpos_of_nonneg_of_nonpos (by have := hx'.1; positivity) (hPhi_all x hx'.1 hx'.2))
        have h1_ok := (hlog_iff 1 one_pos).mp hcb_at1
        exact (hlog_iff t ht0).mpr (h1_ok.trans (hfp_anti ⟨ht0, ht1⟩ ⟨one_pos, le_rfl⟩ ht1))
    exact ⟨hcb_goal, hci_goal⟩
  · have hbf : _ = false := Bool.eq_false_iff.mpr hbase
    simp only [hbf, Bool.not_false, ↓reduceIte] at hcalc
    cases hcalc

/-! ### Direct-W & Schur-W Jensen Tail Checkers & Theorems for `Mix(.50, 1/4)` -/

/-- Tail checker for `DirectW` (`Mix(.50, 1/4)`) with `λ ≥ 0`. -/
def checkDirectWQuarticPosTail (n r : ℕ) (W_lo H_val : ℚ)
    (cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen : ℕ) : Bool :=
  let dLo : ℚ := W_lo - 1 / 2
  let rhs : ℚ := W_lo * ((R_lo_num : ℚ) / (R_lo_den : ℚ)) *
    ((cbNum : ℚ) / (cbDen : ℚ)) ^ (n - r) * ((ciNum : ℚ) / (ciDen : ℚ)) ^ (r - 1)
  decide (3 ≤ n ∧ 1 ≤ r ∧ r < n ∧ (1 / 2 : ℚ) ≤ W_lo ∧ 0 < H_val ∧ H_val ≤ rhs) &&
  checkRatLePowNat R_lo_num R_lo_den cNum cDen dLo

/-- Tail checker for `DirectW` (`Mix(.50, 1/4)`) with `λ < 0`. -/
def checkDirectWQuarticNegTail (n r : ℕ) (W_lo W_hi H_val : ℚ)
    (dNum dDen e_min_num e_min_den cbNum cbDen ciNum ciDen : ℕ) : Bool :=
  let dLo : ℚ := W_lo - 1 / 2
  let dHi : ℚ := W_hi - 1 / 2
  let rhs : ℚ := ((e_min_num : ℚ) / (e_min_den : ℚ)) *
    ((cbNum : ℚ) / (cbDen : ℚ)) ^ (n - r) * ((ciNum : ℚ) / (ciDen : ℚ)) ^ (r - 1)
  decide (3 ≤ n ∧ 1 ≤ r ∧ r < n ∧ (1 / 2 : ℚ) ≤ W_lo ∧ W_lo ≤ W_hi ∧ 0 < H_val ∧ H_val ≤ rhs) &&
  checkRatLeWDivPowNat e_min_num e_min_den dNum dDen W_lo dLo &&
  checkRatLeWDivPowNat e_min_num e_min_den dNum dDen W_hi dHi

/-- Tail checker for `SchurWJensen` (`Mix(.50, 1/4)`) with `λ ≥ 0`. -/
def checkSchurWJensenQuarticPosTail (n r : ℕ) (W_lo H_val : ℚ)
    (t0Num t0Den s2_lo_num s2_lo_den cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen : ℕ) : Bool :=
  let dLo : ℚ := W_lo - 1 / 2
  let t0 : ℚ := (t0Num : ℚ) / (t0Den : ℚ)
  let s2_lo : ℚ := (s2_lo_num : ℚ) / (s2_lo_den : ℚ)
  let s2_max : ℚ := 1 + jensenAlphaQuarticQ t0 * dLo - ((n - 1 : ℕ) : ℚ) * jensenBetaQuarticQ t0
  let rhs : ℚ := s2_lo * ((R_lo_num : ℚ) / (R_lo_den : ℚ)) *
    ((cbNum : ℚ) / (cbDen : ℚ)) ^ (n - 1 - r) * ((ciNum : ℚ) / (ciDen : ℚ)) ^ r
  decide (3 ≤ n ∧ 1 ≤ r ∧ r < n ∧ (1 / 2 : ℚ) ≤ W_lo ∧ 0 < H_val ∧
    0 < t0Den ∧ t0Num ≤ t0Den ∧ 0 < s2_lo_num ∧ 0 < s2_lo_den ∧
    s2_lo ≤ s2_max ∧ H_val ≤ rhs) &&
  checkRatLePowNat R_lo_num R_lo_den cNum cDen dLo

/-- Tail checker for `SchurWJensen` (`Mix(.50, 1/4)`) with `λ < 0`. -/
def checkSchurWJensenQuarticNegTail (n r : ℕ) (W_lo W_hi H_val : ℚ)
    (t0Num t0Den s2_lo_num s2_lo_den dNum dDen R_hi_num R_hi_den cbNum cbDen ciNum ciDen : ℕ) : Bool :=
  let dLo : ℚ := W_lo - 1 / 2
  let dHi : ℚ := W_hi - 1 / 2
  let t0 : ℚ := (t0Num : ℚ) / (t0Den : ℚ)
  let s2_lo : ℚ := (s2_lo_num : ℚ) / (s2_lo_den : ℚ)
  let s2_max : ℚ := 1 + jensenAlphaQuarticQ t0 * dLo - ((n - 1 : ℕ) : ℚ) * jensenBetaQuarticQ t0
  let rhs : ℚ := s2_lo * ((R_hi_num : ℚ) / (R_hi_den : ℚ)) *
    ((cbNum : ℚ) / (cbDen : ℚ)) ^ (n - 1 - r) * ((ciNum : ℚ) / (ciDen : ℚ)) ^ r
  decide (3 ≤ n ∧ 1 ≤ r ∧ r < n ∧ (1 / 2 : ℚ) ≤ W_lo ∧ W_lo ≤ W_hi ∧ 0 < H_val ∧
    0 < t0Den ∧ t0Num ≤ t0Den ∧ 0 < s2_lo_num ∧ 0 < s2_lo_den ∧
    s2_lo ≤ s2_max ∧ H_val ≤ rhs) &&
  checkRatLeWDivPowNat R_hi_num R_hi_den dNum dDen 1 dHi

private theorem rat_le_rpow_of_nat_q {rNum rDen bNum bDen : ℕ} {exp : ℚ}
    (hbPos : 0 < bDen) (hbGe : bDen ≤ bNum)
    (hchk : checkRatLePowNat rNum rDen bNum bDen exp = true) :
    ((rNum : ℝ) / (rDen : ℝ)) ≤ ((bNum : ℝ) / (bDen : ℝ)) ^ (exp : ℝ) := by
  unfold checkRatLePowNat at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨_, _, hexp0, hineq⟩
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

private theorem rat_le_w_mul_inv_rpow_of_nat_q {eNum eDen dNum dDen : ℕ} {wEnd exp : ℚ}
    (hdPos : 0 < dDen) (hdGe : dDen ≤ dNum)
    (hchk : checkRatLeWDivPowNat eNum eDen dNum dDen wEnd exp = true) :
    ((eNum : ℝ) / (eDen : ℝ)) ≤ (wEnd : ℝ) * ((dNum : ℝ) / (dDen : ℝ)) ^ (-(exp : ℝ)) := by
  unfold checkRatLeWDivPowNat at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨_, _, hwPos, hexp0, hineq⟩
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

private theorem fin_prod_split2_q {n a b : ℕ} (hab : a + b = n) (f : Fin n → ℝ) :
    (∏ i : Fin n, f i) =
      (∏ i : Fin a, f ⟨i.1, by omega⟩) * (∏ j : Fin b, f ⟨a + j.1, by omega⟩) := by
  have heq : n = a + b := hab.symm
  have h1 : (∏ i : Fin n, f i) = ∏ k : Fin (a + b), f ⟨k.1, by omega⟩ :=
    Fintype.prod_equiv (finCongr heq) _ _ (fun i => by simp)
  rw [h1, Fin.prod_univ_add]; rfl

private theorem fin_prod_split_direct_q {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) (f : Fin n → ℝ) :
    (∏ i : Fin n, f i) =
      f ⟨0, by omega⟩ *
      (∏ i : Fin (r - 1), f ⟨1 + i.1, by omega⟩) *
      (∏ j : Fin (n - r), f ⟨r + j.1, by omega⟩) := by
  have h1 := fin_prod_split2_q (a := r) (b := n - r) (by omega) f
  have h2 := fin_prod_split2_q (a := 1) (b := r - 1) (by omega) (fun i : Fin r => f ⟨i.1, by omega⟩)
  simp only [Fin.prod_univ_one] at h2; simpa [h2] using h1

private theorem fin_prod_split_schur_q {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) (f : Fin n → ℝ) :
    (∏ i : Fin n, f i) =
      f ⟨0, by omega⟩ *
      (∏ i : Fin r, f ⟨1 + i.1, by omega⟩) *
      (∏ j : Fin (n - 1 - r), f ⟨r + 1 + j.1, by omega⟩) := by
  have h1 := fin_prod_split2_q (a := r + 1) (b := n - 1 - r) (by omega) f
  have h2 := fin_prod_split2_q (a := 1) (b := r) (by omega) (fun i : Fin (r + 1) => f ⟨i.1, by omega⟩)
  simp only [Fin.prod_univ_one] at h2; simpa [h2] using h1

private theorem fin_sum_split_direct_q {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) (f : Fin n → ℝ) :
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

private theorem fin_sum_split_schur_q {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) (f : Fin n → ℝ) :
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

private theorem rpow_sum_eq_prod_rpow_q {ι : Type*} (s : Finset ι) (b : ℝ) (hb : 0 < b) (f : ι → ℝ) :
    b ^ (∑ i ∈ s, f i) = ∏ i ∈ s, b ^ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Real.rpow_add hb, ih]

private theorem sum_sq_ge_jensen_quartic {n : ℕ} (hn : 1 ≤ n) {t0 : ℚ} (ht0_nn : 0 ≤ t0)
    {W_lo : ℚ} {u : Fin n → ℝ} (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hWlo : (W_lo : ℝ) ≤ totalWQuartic u) :
    (1 + (jensenAlphaQuarticQ t0 : ℝ) * ((W_lo : ℝ) - 1 / 2) -
      ((n - 1 : ℕ) : ℝ) * (jensenBetaQuarticQ t0 : ℝ)) ≤ ∑ i : Fin n, u i ^ 2 := by
  have hα_eq : (jensenAlphaQuarticQ t0 : ℝ) =
      8 * (1 + (t0 : ℝ)) ^ 2 / (8 + 7 * (t0 : ℝ)) := by
    unfold jensenAlphaQuarticQ; push_cast; rfl
  have hβ_eq : (jensenBetaQuarticQ t0 : ℝ) = (t0 : ℝ) ^ 9 / (8 + 7 * (t0 : ℝ)) := by
    unfold jensenBetaQuarticQ; push_cast; rfl
  have hα_nn : 0 ≤ (jensenAlphaQuarticQ t0 : ℝ) := by
    rw [hα_eq]
    have : (0 : ℝ) ≤ (t0 : ℝ) := by exact_mod_cast ht0_nn
    positivity
  have hsplit_sq : ∑ i : Fin n, u i ^ 2 =
      1 + ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), u i ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => u i ^ 2) (Finset.mem_univ ⟨0, by omega⟩), hu0]
    norm_num
  have hsplit_W : totalWQuartic u - 1 / 2 =
      ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), rppWQuartic (u i) := by
    unfold totalWQuartic
    rw [← Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ ⟨0, by omega⟩),
        hu0, rppWQuartic_one]
    ring
  have hcard : (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsum_tang :
      (jensenAlphaQuarticQ t0 : ℝ) * (totalWQuartic u - 1 / 2) -
        ((n - 1 : ℕ) : ℝ) * (jensenBetaQuarticQ t0 : ℝ) ≤
      ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), u i ^ 2 := by
    rw [hsplit_W, Finset.mul_sum]
    have hconst : ((n - 1 : ℕ) : ℝ) * (jensenBetaQuarticQ t0 : ℝ) =
        ∑ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (jensenBetaQuarticQ t0 : ℝ) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [hconst, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hα_eq, hβ_eq]
    exact sq_ge_jensen_tangent_quartic (by exact_mod_cast ht0_nn) (hu i).1.le
  rw [hsplit_sq]
  have hmono := mul_le_mul_of_nonneg_left (show (W_lo : ℝ) - 1 / 2 ≤ totalWQuartic u - 1 / 2 by linarith) hα_nn
  linarith

private theorem calcPos_pars_q {n cNum cDen cbNum cbDen ciNum ciDen : ℕ} {cert : QuarticCalcPosCert}
    (hcalc : checkQuarticBotCalculusPos n cNum cDen cbNum cbDen ciNum ciDen cert = true) :
    0 < cDen ∧ cDen ≤ cNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen := by
  unfold checkQuarticBotCalculusPos at hcalc
  by_cases hb :
      decide (
        0 < n ∧ 0 < cDen ∧ cDen ≤ cNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen ∧
        0 < cert.kLam ∧ 0 < cert.kB ∧
        0 ≤ cert.lamLo ∧ cert.lamLo ≤ cert.lamHi ∧
        0 < taylorExpNegLoStepQ (cert.lamLo / (cert.kLam : ℚ)) ∧
        1 ≤ ((cNum : ℚ) / (cDen : ℚ)) * (taylorExpNegLoStepQ (cert.lamLo / (cert.kLam : ℚ))) ^ cert.kLam ∧
        ((cNum : ℚ) / (cDen : ℚ)) ≤ taylorExpLoQ cert.kLam cert.lamHi ∧
        ciNum ^ 2 * cNum ≤ ciDen ^ 2 * cDen ∧
        cbNum ^ 2 * cNum ≤ 4 * cbDen ^ 2 * cDen ∧
        0 < cert.tL ∧ cert.tL ≤ cert.tR ∧ cert.tR ≤ 1) = true
  · rcases decide_eq_true_eq.mp hb with ⟨_, h1, h2, h3, h4, h5, h6, _⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · have hbf : _ = false := Bool.eq_false_iff.mpr hb
    simp only [hbf, Bool.not_false, ↓reduceIte] at hcalc
    cases hcalc

private theorem calcNeg_pars_q {n dNum dDen cbNum cbDen ciNum ciDen : ℕ} {cert : QuarticCalcNegCert}
    (hcalc : checkQuarticBotCalculusNeg n dNum dDen cbNum cbDen ciNum ciDen cert = true) :
    0 < dDen ∧ dDen ≤ dNum ∧ 0 < cbNum ∧ 0 < cbDen ∧ 0 < ciNum ∧ 0 < ciDen := by
  unfold checkQuarticBotCalculusNeg at hcalc
  simp only [decide_eq_true_eq] at hcalc
  rcases hcalc with ⟨_, h1, h2, h3, h4, h5, h6, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Direct-W `λ ≥ 0` Exact-Calculus Theorem for `Mix(.50, 1/4)` (`direct_W_quartic_pos_of_calc`):** -/
theorem direct_W_quartic_pos_of_calc {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hrn : r < n)
    {W_lo H_val : ℚ} {cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen : ℕ}
    {cert : QuarticCalcPosCert}
    (hcalc : checkQuarticBotCalculusPos n cNum cDen cbNum cbDen ciNum ciDen cert = true)
    (htail : checkDirectWQuarticPosTail n r W_lo H_val cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hWlo : (W_lo : ℝ) ≤ totalWQuartic u) :
    (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) ≤
      totalWQuartic u * ∏ j : Fin (n - r), speedWeightQuartic (u ⟨r + j.1, by omega⟩) := by
  rcases calcPos_pars_q hcalc with ⟨hcD, hcGe, hcbN, hcbD, hciN, hciD⟩
  unfold checkDirectWQuarticPosTail at htail
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
  rcases htail with ⟨⟨_, _, _, hWlo_half, _, hHle⟩, hRlo_chk⟩
  set C : ℝ := (cNum : ℝ) / (cDen : ℝ)
  set cb : ℝ := (cbNum : ℝ) / (cbDen : ℝ)
  set ci : ℝ := (ciNum : ℝ) / (ciDen : ℝ)
  set R_lo : ℝ := (R_lo_num : ℝ) / (R_lo_den : ℝ)
  have hC_ge1 : 1 ≤ C := (one_le_div (Nat.cast_pos.mpr hcD)).mpr (by exact_mod_cast hcGe)
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos hC_ge1
  have hRlo_le : R_lo ≤ C ^ ((W_lo : ℝ) - 1 / 2) := by
    simpa [R_lo, C] using rat_le_rpow_of_nat_q hcD hcGe hRlo_chk
  have hC_mono : C ^ ((W_lo : ℝ) - 1 / 2) ≤ C ^ (totalWQuartic u - 1 / 2) :=
    Real.rpow_le_rpow_of_exponent_le hC_ge1 (by linarith)
  have hW_rest : totalWQuartic u - 1 / 2 =
      (∑ i : Fin (r - 1), rppWQuartic (u ⟨1 + i.1, by omega⟩)) +
      (∑ j : Fin (n - r), rppWQuartic (u ⟨r + j.1, by omega⟩)) := by
    have hs := fin_sum_split_direct_q hr hrn (fun i => rppWQuartic (u i))
    change (∑ i : Fin n, rppWQuartic (u i)) - 1 / 2 = _
    rw [hs, hu0, rppWQuartic_one]; ring
  have hpow_split : C ^ (totalWQuartic u - 1 / 2) =
      (∏ i : Fin (r - 1), C ^ rppWQuartic (u ⟨1 + i.1, by omega⟩)) *
      (∏ j : Fin (n - r), C ^ rppWQuartic (u ⟨r + j.1, by omega⟩)) := by
    rw [hW_rest, Real.rpow_add hC_pos, rpow_sum_eq_prod_rpow_q _ C hC_pos,
        rpow_sum_eq_prod_rpow_q _ C hC_pos]
  have hu_prod_split : (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) =
      (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
      (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) := by
    rw [rpow_prod_eq_prod_rpow_q _ _ (fun i _ => (hu i).1.le),
        fin_prod_split_direct_q hr hrn (fun i => (u i) ^ ((2 : ℝ) / (n : ℝ))),
        hu0, Real.one_rpow, one_mul]
  have hprod_in :
      ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
        (∏ i : Fin (r - 1), C ^ rppWQuartic (u ⟨1 + i.1, by omega⟩)) ≤ 1 := by
    have hpow : ci ^ (r - 1) = ∏ _i : Fin (r - 1), ci := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_one₀
      (fun i _ => mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
        (Real.rpow_nonneg hC_pos.le _))
      (fun i _ => (botCoordQuarticCalcPos_ge hcalc (hu _).1 (hu _).2).2)
  have hprod_out :
      cb ^ (n - r) * (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
        (∏ j : Fin (n - r), C ^ rppWQuartic (u ⟨r + j.1, by omega⟩)) ≤
      ∏ j : Fin (n - r), speedWeightQuartic (u ⟨r + j.1, by omega⟩) := by
    have hpow : cb ^ (n - r) = ∏ _j : Fin (n - r), cb := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀
      (fun j _ => mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
        (Real.rpow_nonneg hC_pos.le _))
      (fun j _ => (botCoordQuarticCalcPos_ge hcalc (hu _).1 (hu _).2).1)
  have hH_leR : (H_val : ℝ) ≤ (W_lo : ℝ) * R_lo * cb ^ (n - r) * ci ^ (r - 1) := by
    have hcast := Rat.cast_le (K := ℝ).mpr hHle
    simpa [R_lo, cb, ci] using hcast
  have hWlo_pos : (0 : ℝ) < (W_lo : ℝ) := by
    have h2 : (((1 / 2 : ℚ) : ℚ) : ℝ) ≤ (W_lo : ℝ) := Rat.cast_le.mpr hWlo_half
    push_cast at h2; linarith
  have hRlo_pos : 0 < R_lo := by
    unfold checkRatLePowNat at hRlo_chk; simp only [decide_eq_true_eq] at hRlo_chk
    rcases hRlo_chk with ⟨hRN, hRD, _, _⟩; dsimp [R_lo]; positivity
  have hprod_out_nn : 0 ≤ cb ^ (n - r) *
      (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
      (∏ j : Fin (n - r), C ^ rppWQuartic (u ⟨r + j.1, by omega⟩)) :=
    mul_nonneg (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hu _).1.le _))
      (Finset.prod_nonneg fun j _ => Real.rpow_nonneg hC_pos.le _)
  calc (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
      ≤ ((W_lo : ℝ) * R_lo * cb ^ (n - r) * ci ^ (r - 1)) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hH_leR (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ ≤ (totalWQuartic u * C ^ (totalWQuartic u - 1 / 2) * cb ^ (n - r) * ci ^ (r - 1)) *
          (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) := by
        have hWR := mul_le_mul hWlo (hRlo_le.trans hC_mono) hRlo_pos.le (by linarith)
        have h1 : (W_lo : ℝ) * R_lo * cb ^ (n - r) * ci ^ (r - 1) ≤
            totalWQuartic u * C ^ (totalWQuartic u - 1 / 2) * cb ^ (n - r) * ci ^ (r - 1) := by
          have : 0 ≤ cb ^ (n - r) * ci ^ (r - 1) := by positivity
          nlinarith
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ = totalWQuartic u *
          (ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
            (∏ i : Fin (r - 1), C ^ rppWQuartic (u ⟨1 + i.1, by omega⟩))) *
          (cb ^ (n - r) * (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
            (∏ j : Fin (n - r), C ^ rppWQuartic (u ⟨r + j.1, by omega⟩))) := by
        rw [hpow_split, hu_prod_split]; ring
    _ ≤ totalWQuartic u * 1 * ∏ j : Fin (n - r), speedWeightQuartic (u ⟨r + j.1, by omega⟩) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprod_in (by linarith)) hprod_out hprod_out_nn (by linarith)
    _ = totalWQuartic u * ∏ j : Fin (n - r), speedWeightQuartic (u ⟨r + j.1, by omega⟩) := by ring

/-- **Direct-W `λ < 0` Exact-Calculus Theorem for `Mix(.50, 1/4)` (`direct_W_quartic_neg_of_calc`):** -/
theorem direct_W_quartic_neg_of_calc {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hrn : r < n)
    {W_lo W_hi H_val : ℚ} {dNum dDen e_min_num e_min_den cbNum cbDen ciNum ciDen : ℕ}
    {cert : QuarticCalcNegCert}
    (hcalc : checkQuarticBotCalculusNeg n dNum dDen cbNum cbDen ciNum ciDen cert = true)
    (htail : checkDirectWQuarticNegTail n r W_lo W_hi H_val dNum dDen e_min_num e_min_den cbNum cbDen ciNum ciDen = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hWlo : (W_lo : ℝ) ≤ totalWQuartic u) (hWhi : totalWQuartic u ≤ (W_hi : ℝ)) :
    (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) ≤
      totalWQuartic u * ∏ j : Fin (n - r), speedWeightQuartic (u ⟨r + j.1, by omega⟩) := by
  rcases calcNeg_pars_q hcalc with ⟨hdD, hdGe, hcbN, hcbD, hciN, hciD⟩
  unfold checkDirectWQuarticNegTail at htail
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
  rcases htail with ⟨⟨⟨_, _, _, hWlo_half, _, _, hHle⟩, hElo⟩, hEhi⟩
  set D : ℝ := (dNum : ℝ) / (dDen : ℝ)
  set cb : ℝ := (cbNum : ℝ) / (cbDen : ℝ)
  set ci : ℝ := (ciNum : ℝ) / (ciDen : ℝ)
  set e_min : ℝ := (e_min_num : ℝ) / (e_min_den : ℝ)
  have hD_ge1 : 1 ≤ D := (one_le_div (Nat.cast_pos.mpr hdD)).mpr (by exact_mod_cast hdGe)
  have hD_pos : 0 < D := lt_of_lt_of_le one_pos hD_ge1
  have he_pos : 0 < e_min := by
    unfold checkRatLeWDivPowNat at hElo; simp only [decide_eq_true_eq] at hElo
    rcases hElo with ⟨heN, heD, _, _, _⟩; dsimp [e_min]; positivity
  have hWlo_pos : (0 : ℝ) < (W_lo : ℝ) := by
    have h2 : (((1 / 2 : ℚ) : ℚ) : ℝ) ≤ (W_lo : ℝ) := Rat.cast_le.mpr hWlo_half
    push_cast at h2; linarith
  have h_lo_r : e_min ≤ (W_lo : ℝ) * D ^ (-((W_lo : ℝ) - 1 / 2)) := by
    simpa [e_min, D] using rat_le_w_mul_inv_rpow_of_nat_q hdD hdGe hElo
  have h_hi_r : e_min ≤ (W_hi : ℝ) * D ^ (-((W_hi : ℝ) - 1 / 2)) := by
    simpa [e_min, D] using rat_le_w_mul_inv_rpow_of_nat_q hdD hdGe hEhi
  have hE_conc : e_min ≤ totalWQuartic u * D ^ (-(totalWQuartic u - 1 / 2)) := by
    have hshift : ∀ x : ℝ, D ^ (-(x - 7 / 10)) = D ^ (-(x - 1 / 2)) * D ^ ((1 : ℝ) / 5) := fun x => by
      rw [← Real.rpow_add hD_pos]; congr 1; ring
    have hD5_pos : 0 < D ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos hD_pos _
    have h_lo_7 : e_min * D ^ ((1 : ℝ) / 5) ≤ (W_lo : ℝ) * D ^ (-((W_lo : ℝ) - 7 / 10)) := by
      rw [hshift, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h_lo_r hD5_pos.le
    have h_hi_7 : e_min * D ^ ((1 : ℝ) / 5) ≤ (W_hi : ℝ) * D ^ (-((W_hi : ℝ) - 7 / 10)) := by
      rw [hshift, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h_hi_r hD5_pos.le
    have h7 := w_mul_inv_rpow_ge_min_endpoints hD_pos hWlo_pos hWlo hWhi (mul_pos he_pos hD5_pos) h_lo_7 h_hi_7
    rw [hshift, ← mul_assoc] at h7
    exact le_of_mul_le_mul_right h7 hD5_pos
  have hW_rest : totalWQuartic u - 1 / 2 =
      (∑ i : Fin (r - 1), rppWQuartic (u ⟨1 + i.1, by omega⟩)) +
      (∑ j : Fin (n - r), rppWQuartic (u ⟨r + j.1, by omega⟩)) := by
    have hs := fin_sum_split_direct_q hr hrn (fun i => rppWQuartic (u i))
    change (∑ i : Fin n, rppWQuartic (u i)) - 1 / 2 = _
    rw [hs, hu0, rppWQuartic_one]; ring
  have hDpow_split : D ^ (totalWQuartic u - 1 / 2) =
      (∏ i : Fin (r - 1), D ^ rppWQuartic (u ⟨1 + i.1, by omega⟩)) *
      (∏ j : Fin (n - r), D ^ rppWQuartic (u ⟨r + j.1, by omega⟩)) := by
    rw [hW_rest, Real.rpow_add hD_pos, rpow_sum_eq_prod_rpow_q _ D hD_pos,
        rpow_sum_eq_prod_rpow_q _ D hD_pos]
  have hu_prod_split : (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) =
      (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
      (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) := by
    rw [rpow_prod_eq_prod_rpow_q _ _ (fun i _ => (hu i).1.le),
        fin_prod_split_direct_q hr hrn (fun i => (u i) ^ ((2 : ℝ) / (n : ℝ))),
        hu0, Real.one_rpow, one_mul]
  have hprod_in :
      ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) ≤
        ∏ i : Fin (r - 1), D ^ rppWQuartic (u ⟨1 + i.1, by omega⟩) := by
    have hpow : ci ^ (r - 1) = ∏ _i : Fin (r - 1), ci := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
      (fun i _ => (botCoordQuarticCalcNeg_ge hcalc (hu _).1 (hu _).2).2)
  have hprod_out :
      cb ^ (n - r) * (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) ≤
        (∏ j : Fin (n - r), speedWeightQuartic (u ⟨r + j.1, by omega⟩)) *
          (∏ j : Fin (n - r), D ^ rppWQuartic (u ⟨r + j.1, by omega⟩)) := by
    have hpow : cb ^ (n - r) = ∏ _j : Fin (n - r), cb := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
      (fun j _ => (botCoordQuarticCalcNeg_ge hcalc (hu _).1 (hu _).2).1)
  have hprod_out_nn : 0 ≤ cb ^ (n - r) *
      (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hu _).1.le _)
  have hprod_in_nn : 0 ≤ ci ^ (r - 1) *
      (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hu _).1.le _)
  have hH_leR : (H_val : ℝ) ≤ e_min * cb ^ (n - r) * ci ^ (r - 1) := by
    have hcast := Rat.cast_le (K := ℝ).mpr hHle
    simpa [e_min, cb, ci] using hcast
  have hDinv_mul : D ^ (-(totalWQuartic u - 1 / 2)) * D ^ (totalWQuartic u - 1 / 2) = 1 := by
    rw [← Real.rpow_add hD_pos]; simp
  calc (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
      ≤ (e_min * cb ^ (n - r) * ci ^ (r - 1)) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hH_leR (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ ≤ (totalWQuartic u * D ^ (-(totalWQuartic u - 1 / 2))) *
          (ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) *
          (cb ^ (n - r) * (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) := by
        rw [hu_prod_split]
        have h1 : (e_min * cb ^ (n - r) * ci ^ (r - 1)) *
            ((∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
              (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) =
            e_min * (ci ^ (r - 1) * (∏ i : Fin (r - 1), (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) *
              (cb ^ (n - r) * (∏ j : Fin (n - r), (u ⟨r + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) := by ring
        rw [h1]
        have hnn := mul_nonneg hprod_in_nn hprod_out_nn
        nlinarith [hE_conc]
    _ ≤ (totalWQuartic u * D ^ (-(totalWQuartic u - 1 / 2))) *
          (∏ i : Fin (r - 1), D ^ rppWQuartic (u ⟨1 + i.1, by omega⟩)) *
          ((∏ j : Fin (n - r), speedWeightQuartic (u ⟨r + j.1, by omega⟩)) *
            (∏ j : Fin (n - r), D ^ rppWQuartic (u ⟨r + j.1, by omega⟩))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprod_in (mul_nonneg (by linarith) (Real.rpow_nonneg hD_pos.le _)))
          hprod_out hprod_out_nn
          (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hD_pos.le _))
            (Finset.prod_nonneg fun i _ => Real.rpow_nonneg hD_pos.le _))
    _ = totalWQuartic u * (D ^ (-(totalWQuartic u - 1 / 2)) * D ^ (totalWQuartic u - 1 / 2)) *
          ∏ j : Fin (n - r), speedWeightQuartic (u ⟨r + j.1, by omega⟩) := by
        rw [hDpow_split]; ring
    _ = totalWQuartic u * ∏ j : Fin (n - r), speedWeightQuartic (u ⟨r + j.1, by omega⟩) := by
        rw [hDinv_mul, mul_one]

/-- **Schur-W Jensen `λ ≥ 0` Exact-Calculus Theorem (`schur_W_jensen_quartic_pos_of_calc`):** -/
theorem schur_W_jensen_quartic_pos_of_calc {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hrn : r < n)
    {W_lo H_val : ℚ}
    {t0Num t0Den s2_lo_num s2_lo_den cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen : ℕ}
    {cert : QuarticCalcPosCert}
    (hcalc : checkQuarticBotCalculusPos n cNum cDen cbNum cbDen ciNum ciDen cert = true)
    (htail : checkSchurWJensenQuarticPosTail n r W_lo H_val t0Num t0Den s2_lo_num s2_lo_den
      cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hWlo : (W_lo : ℝ) ≤ totalWQuartic u) :
    (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) ≤
      (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), speedWeightQuartic (u ⟨r + 1 + j.1, by omega⟩) := by
  rcases calcPos_pars_q hcalc with ⟨hcD, hcGe, hcbN, hcbD, hciN, hciD⟩
  unfold checkSchurWJensenQuarticPosTail at htail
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
    rcases hRlo_chk with ⟨hRN, hRD, _, _⟩; dsimp [R_lo]; positivity
  have hs2_ge : s2_lo ≤ ∑ i : Fin n, u i ^ 2 := by
    have h1 := sum_sq_ge_jensen_quartic (by omega) (show (0 : ℚ) ≤ t0Q by dsimp [t0Q]; positivity) hu0 hu hWlo
    have h2 : s2_lo ≤ 1 + (jensenAlphaQuarticQ t0Q : ℝ) * ((W_lo : ℝ) - 1 / 2) -
        ((n - 1 : ℕ) : ℝ) * (jensenBetaQuarticQ t0Q : ℝ) := by
      have hcast := Rat.cast_le (K := ℝ).mpr hs2_le; simpa [s2_lo, t0Q] using hcast
    exact h2.trans h1
  have hRlo_le : R_lo ≤ C ^ (totalWQuartic u - 1 / 2) := by
    have h1 : R_lo ≤ C ^ ((W_lo : ℝ) - 1 / 2) := by
      simpa [R_lo, C] using rat_le_rpow_of_nat_q hcD hcGe hRlo_chk
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hC_ge1 (by linarith))
  have hW_rest : totalWQuartic u - 1 / 2 =
      (∑ i : Fin r, rppWQuartic (u ⟨1 + i.1, by omega⟩)) +
      (∑ j : Fin (n - 1 - r), rppWQuartic (u ⟨r + 1 + j.1, by omega⟩)) := by
    have hs := fin_sum_split_schur_q hr hrn (fun i => rppWQuartic (u i))
    change (∑ i : Fin n, rppWQuartic (u i)) - 1 / 2 = _
    rw [hs, hu0, rppWQuartic_one]; ring
  have hpow_split : C ^ (totalWQuartic u - 1 / 2) =
      (∏ i : Fin r, C ^ rppWQuartic (u ⟨1 + i.1, by omega⟩)) *
      (∏ j : Fin (n - 1 - r), C ^ rppWQuartic (u ⟨r + 1 + j.1, by omega⟩)) := by
    rw [hW_rest, Real.rpow_add hC_pos, rpow_sum_eq_prod_rpow_q _ C hC_pos,
        rpow_sum_eq_prod_rpow_q _ C hC_pos]
  have hu_prod_split : (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) =
      (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
      (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) := by
    rw [rpow_prod_eq_prod_rpow_q _ _ (fun i _ => (hu i).1.le),
        fin_prod_split_schur_q hr hrn (fun i => (u i) ^ ((2 : ℝ) / (n : ℝ))),
        hu0, Real.one_rpow, one_mul]
  have hprod_in :
      ci ^ r * (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
        (∏ i : Fin r, C ^ rppWQuartic (u ⟨1 + i.1, by omega⟩)) ≤ 1 := by
    have hpow : ci ^ r = ∏ _i : Fin r, ci := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_one₀
      (fun i _ => mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
        (Real.rpow_nonneg hC_pos.le _))
      (fun i _ => (botCoordQuarticCalcPos_ge hcalc (hu _).1 (hu _).2).2)
  have hprod_out :
      cb ^ (n - 1 - r) * (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
        (∏ j : Fin (n - 1 - r), C ^ rppWQuartic (u ⟨r + 1 + j.1, by omega⟩)) ≤
      ∏ j : Fin (n - 1 - r), speedWeightQuartic (u ⟨r + 1 + j.1, by omega⟩) := by
    have hpow : cb ^ (n - 1 - r) = ∏ _j : Fin (n - 1 - r), cb := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀
      (fun j _ => mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
        (Real.rpow_nonneg hC_pos.le _))
      (fun j _ => (botCoordQuarticCalcPos_ge hcalc (hu _).1 (hu _).2).1)
  have hprod_out_nn : 0 ≤ cb ^ (n - 1 - r) *
      (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
      (∏ j : Fin (n - 1 - r), C ^ rppWQuartic (u ⟨r + 1 + j.1, by omega⟩)) :=
    mul_nonneg (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hu _).1.le _))
      (Finset.prod_nonneg fun j _ => Real.rpow_nonneg hC_pos.le _)
  have hH_leR : (H_val : ℝ) ≤ s2_lo * R_lo * cb ^ (n - 1 - r) * ci ^ r := by
    have hcast := Rat.cast_le (K := ℝ).mpr hHle
    simpa [s2_lo, R_lo, cb, ci] using hcast
  have hs2_sum_nn : 0 ≤ ∑ i : Fin n, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  calc (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
      ≤ (s2_lo * R_lo * cb ^ (n - 1 - r) * ci ^ r) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hH_leR (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ ≤ ((∑ i : Fin n, u i ^ 2) * C ^ (totalWQuartic u - 1 / 2) * cb ^ (n - 1 - r) * ci ^ r) *
          (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) := by
        have hSR := mul_le_mul hs2_ge hRlo_le hRlo_pos.le hs2_sum_nn
        have h1 : s2_lo * R_lo * cb ^ (n - 1 - r) * ci ^ r ≤
            (∑ i : Fin n, u i ^ 2) * C ^ (totalWQuartic u - 1 / 2) * cb ^ (n - 1 - r) * ci ^ r := by
          have : 0 ≤ cb ^ (n - 1 - r) * ci ^ r := by positivity
          nlinarith
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ = (∑ i : Fin n, u i ^ 2) *
          (ci ^ r * (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
            (∏ i : Fin r, C ^ rppWQuartic (u ⟨1 + i.1, by omega⟩))) *
          (cb ^ (n - 1 - r) * (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
            (∏ j : Fin (n - 1 - r), C ^ rppWQuartic (u ⟨r + 1 + j.1, by omega⟩))) := by
        rw [hpow_split, hu_prod_split]; ring
    _ ≤ (∑ i : Fin n, u i ^ 2) * 1 * ∏ j : Fin (n - 1 - r), speedWeightQuartic (u ⟨r + 1 + j.1, by omega⟩) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprod_in hs2_sum_nn) hprod_out hprod_out_nn (by linarith)
    _ = (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), speedWeightQuartic (u ⟨r + 1 + j.1, by omega⟩) := by ring

/-- **Schur-W Jensen `λ < 0` Exact-Calculus Theorem (`schur_W_jensen_quartic_neg_of_calc`):** -/
theorem schur_W_jensen_quartic_neg_of_calc {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hrn : r < n)
    {W_lo W_hi H_val : ℚ}
    {t0Num t0Den s2_lo_num s2_lo_den dNum dDen R_hi_num R_hi_den cbNum cbDen ciNum ciDen : ℕ}
    {cert : QuarticCalcNegCert}
    (hcalc : checkQuarticBotCalculusNeg n dNum dDen cbNum cbDen ciNum ciDen cert = true)
    (htail : checkSchurWJensenQuarticNegTail n r W_lo W_hi H_val t0Num t0Den s2_lo_num s2_lo_den
      dNum dDen R_hi_num R_hi_den cbNum cbDen ciNum ciDen = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hWlo : (W_lo : ℝ) ≤ totalWQuartic u) (hWhi : totalWQuartic u ≤ (W_hi : ℝ)) :
    (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) ≤
      (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), speedWeightQuartic (u ⟨r + 1 + j.1, by omega⟩) := by
  rcases calcNeg_pars_q hcalc with ⟨hdD, hdGe, hcbN, hcbD, hciN, hciD⟩
  unfold checkSchurWJensenQuarticNegTail at htail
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
    rcases hRhi_chk with ⟨hRN, hRD, _, _, _⟩; dsimp [R_hi]; positivity
  have hs2_ge : s2_lo ≤ ∑ i : Fin n, u i ^ 2 := by
    have h1 := sum_sq_ge_jensen_quartic (by omega) (show (0 : ℚ) ≤ t0Q by dsimp [t0Q]; positivity) hu0 hu hWlo
    have h2 : s2_lo ≤ 1 + (jensenAlphaQuarticQ t0Q : ℝ) * ((W_lo : ℝ) - 1 / 2) -
        ((n - 1 : ℕ) : ℝ) * (jensenBetaQuarticQ t0Q : ℝ) := by
      have hcast := Rat.cast_le (K := ℝ).mpr hs2_le; simpa [s2_lo, t0Q] using hcast
    exact h2.trans h1
  have hRhi_le : R_hi ≤ D ^ (-(totalWQuartic u - 1 / 2)) := by
    have h1 : R_hi ≤ 1 * D ^ (-((W_hi : ℝ) - 1 / 2)) := by
      simpa [R_hi, D] using rat_le_w_mul_inv_rpow_of_nat_q hdD hdGe hRhi_chk
    rw [one_mul] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hD_ge1 (by linarith))
  have hW_rest : totalWQuartic u - 1 / 2 =
      (∑ i : Fin r, rppWQuartic (u ⟨1 + i.1, by omega⟩)) +
      (∑ j : Fin (n - 1 - r), rppWQuartic (u ⟨r + 1 + j.1, by omega⟩)) := by
    have hs := fin_sum_split_schur_q hr hrn (fun i => rppWQuartic (u i))
    change (∑ i : Fin n, rppWQuartic (u i)) - 1 / 2 = _
    rw [hs, hu0, rppWQuartic_one]; ring
  have hDpow_split : D ^ (totalWQuartic u - 1 / 2) =
      (∏ i : Fin r, D ^ rppWQuartic (u ⟨1 + i.1, by omega⟩)) *
      (∏ j : Fin (n - 1 - r), D ^ rppWQuartic (u ⟨r + 1 + j.1, by omega⟩)) := by
    rw [hW_rest, Real.rpow_add hD_pos, rpow_sum_eq_prod_rpow_q _ D hD_pos,
        rpow_sum_eq_prod_rpow_q _ D hD_pos]
  have hu_prod_split : (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) =
      (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
      (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) := by
    rw [rpow_prod_eq_prod_rpow_q _ _ (fun i _ => (hu i).1.le),
        fin_prod_split_schur_q hr hrn (fun i => (u i) ^ ((2 : ℝ) / (n : ℝ))),
        hu0, Real.one_rpow, one_mul]
  have hprod_in :
      ci ^ r * (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) ≤
        ∏ i : Fin r, D ^ rppWQuartic (u ⟨1 + i.1, by omega⟩) := by
    have hpow : ci ^ r = ∏ _i : Fin r, ci := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
      (fun i _ => (botCoordQuarticCalcNeg_ge hcalc (hu _).1 (hu _).2).2)
  have hprod_out :
      cb ^ (n - 1 - r) * (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) ≤
        (∏ j : Fin (n - 1 - r), speedWeightQuartic (u ⟨r + 1 + j.1, by omega⟩)) *
          (∏ j : Fin (n - 1 - r), D ^ rppWQuartic (u ⟨r + 1 + j.1, by omega⟩)) := by
    have hpow : cb ^ (n - 1 - r) = ∏ _j : Fin (n - 1 - r), cb := by simp
    rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hu _).1.le _))
      (fun j _ => (botCoordQuarticCalcNeg_ge hcalc (hu _).1 (hu _).2).1)
  have hprod_out_nn : 0 ≤ cb ^ (n - 1 - r) *
      (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hu _).1.le _)
  have hprod_in_nn : 0 ≤ ci ^ r *
      (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hu _).1.le _)
  have hH_leR : (H_val : ℝ) ≤ s2_lo * R_hi * cb ^ (n - 1 - r) * ci ^ r := by
    have hcast := Rat.cast_le (K := ℝ).mpr hHle
    simpa [s2_lo, R_hi, cb, ci] using hcast
  have hs2_sum_nn : 0 ≤ ∑ i : Fin n, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hDinv_mul : D ^ (-(totalWQuartic u - 1 / 2)) * D ^ (totalWQuartic u - 1 / 2) = 1 := by
    rw [← Real.rpow_add hD_pos]; simp
  calc (H_val : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
      ≤ (s2_lo * R_hi * cb ^ (n - 1 - r) * ci ^ r) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hH_leR (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)
    _ ≤ ((∑ i : Fin n, u i ^ 2) * D ^ (-(totalWQuartic u - 1 / 2))) *
          (ci ^ r * (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) *
          (cb ^ (n - 1 - r) * (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) := by
        rw [hu_prod_split]
        have h1 : (s2_lo * R_hi * cb ^ (n - 1 - r) * ci ^ r) *
            ((∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ))) *
              (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) =
            (s2_lo * R_hi) * (ci ^ r * (∏ i : Fin r, (u ⟨1 + i.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) *
              (cb ^ (n - 1 - r) * (∏ j : Fin (n - 1 - r), (u ⟨r + 1 + j.1, by omega⟩) ^ ((2 : ℝ) / (n : ℝ)))) := by ring
        rw [h1]
        have hSR := mul_le_mul hs2_ge hRhi_le hRhi_pos.le hs2_sum_nn
        have hnn := mul_nonneg hprod_in_nn hprod_out_nn
        nlinarith
    _ ≤ ((∑ i : Fin n, u i ^ 2) * D ^ (-(totalWQuartic u - 1 / 2))) *
          (∏ i : Fin r, D ^ rppWQuartic (u ⟨1 + i.1, by omega⟩)) *
          ((∏ j : Fin (n - 1 - r), speedWeightQuartic (u ⟨r + 1 + j.1, by omega⟩)) *
            (∏ j : Fin (n - 1 - r), D ^ rppWQuartic (u ⟨r + 1 + j.1, by omega⟩))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprod_in (mul_nonneg hs2_sum_nn (Real.rpow_nonneg hD_pos.le _)))
          hprod_out hprod_out_nn
          (mul_nonneg (mul_nonneg hs2_sum_nn (Real.rpow_nonneg hD_pos.le _))
            (Finset.prod_nonneg fun i _ => Real.rpow_nonneg hD_pos.le _))
    _ = (∑ i : Fin n, u i ^ 2) * (D ^ (-(totalWQuartic u - 1 / 2)) * D ^ (totalWQuartic u - 1 / 2)) *
          ∏ j : Fin (n - 1 - r), speedWeightQuartic (u ⟨r + 1 + j.1, by omega⟩) := by
        rw [hDpow_split]; ring
    _ = (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), speedWeightQuartic (u ⟨r + 1 + j.1, by omega⟩) := by
        rw [hDinv_mul, mul_one]

end ExactCalculusHWQuartic

/-! ## §3  Stage-2 `Lagrange-(C, E')` Theorem (Theorem 4.1) & Unimodal Rational Bracket Certifiers -/

section Stage2LagrangeQuartic

/-- **Strict Convexity of Endpoint Factor (`exp_linear_div_pow_le_max_endpoints`):**
For any `μ α β : ℝ`, `m : ℕ`, and `0 < W_lo ≤ W ≤ W_hi`, the function
`f(W) = μ (α W - β) - m log W` is convex on `(0, ∞)` (`f''(W) = m / W² ≥ 0`), hence
`exp(μ (α W - β)) / W^m ≤ max (exp(μ (α W_lo - β)) / W_lo^m) (exp(μ (α W_hi - β)) / W_hi^m)`. -/
theorem exp_linear_div_pow_le_max_endpoints {μ α β W_lo W W_hi : ℝ} {m : ℕ}
    (hWlo : 0 < W_lo) (hlo : W_lo ≤ W) (hhi : W ≤ W_hi) :
    Real.exp (μ * (α * W - β)) / W ^ m ≤
      max (Real.exp (μ * (α * W_lo - β)) / W_lo ^ m)
          (Real.exp (μ * (α * W_hi - β)) / W_hi ^ m) := by
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo hlo
  have hWhi_pos : 0 < W_hi := lt_of_lt_of_le hW_pos hhi
  let f : ℝ → ℝ := fun x => μ * (α * x - β) - (m : ℝ) * Real.log x
  have hexp_eq : ∀ x : ℝ, 0 < x → Real.exp (f x) = Real.exp (μ * (α * x - β)) / x ^ m := by
    intro x hx
    dsimp [f]
    have hml : Real.exp ((m : ℝ) * Real.log x) = x ^ m := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hx, Real.rpow_natCast]
    rw [Real.exp_sub, hml]
  have hf_le : f W ≤ max (f W_lo) (f W_hi) := by
    rcases eq_or_lt_of_le (hlo.trans hhi) with heq | hlt
    · have hWeq : W = W_lo := le_antisymm (hhi.trans heq.symm.le) hlo
      rw [hWeq]; exact le_max_left _ _
    · set θ : ℝ := (W - W_lo) / (W_hi - W_lo)
      have hden : 0 < W_hi - W_lo := sub_pos.mpr hlt
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlo) hden.le
      have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hhi W_lo)
      have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
      have hcomb : (1 - θ) * W_lo + θ * W_hi = W := by
        dsimp [θ]; field_simp [hden.ne']; ring
      have hlog_conc : (1 - θ) * Real.log W_lo + θ * Real.log W_hi ≤ Real.log W := by
        have h1 : Real.log W_lo - Real.log W ≤ W_lo / W - 1 := by
          rw [← Real.log_div hWlo.ne' hW_pos.ne']
          exact Real.log_le_sub_one_of_pos (div_pos hWlo hW_pos)
        have h2 : Real.log W_hi - Real.log W ≤ W_hi / W - 1 := by
          rw [← Real.log_div hWhi_pos.ne' hW_pos.ne']
          exact Real.log_le_sub_one_of_pos (div_pos hWhi_pos hW_pos)
        have h3 := add_le_add (mul_le_mul_of_nonneg_left h1 h1θ0) (mul_le_mul_of_nonneg_left h2 hθ0)
        have h4 : (1 - θ) * (W_lo / W - 1) + θ * (W_hi / W - 1) = 0 := by
          have : (1 - θ) * (W_lo / W - 1) + θ * (W_hi / W - 1) = ((1 - θ) * W_lo + θ * W_hi) / W - 1 := by ring
          rw [this, hcomb, div_self hW_pos.ne', sub_self]
        linarith
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hlin : μ * (α * W - β) = (1 - θ) * (μ * (α * W_lo - β)) + θ * (μ * (α * W_hi - β)) := by
        rw [← hcomb]; ring
      have hconv : f W ≤ (1 - θ) * f W_lo + θ * f W_hi := by
        dsimp [f]
        have hmul := mul_le_mul_of_nonneg_left hlog_conc hm_nn
        linarith
      have hmax1 : (1 - θ) * f W_lo ≤ (1 - θ) * max (f W_lo) (f W_hi) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) h1θ0
      have hmax2 : θ * f W_hi ≤ θ * max (f W_lo) (f W_hi) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0
      linarith
  rw [← hexp_eq W hW_pos, ← hexp_eq W_lo hWlo, ← hexp_eq W_hi hWhi_pos]
  rcases le_max_iff.mp hf_le with h1 | h2
  · exact le_max_of_le_left (Real.exp_le_exp.mpr h1)
  · exact le_max_of_le_right (Real.exp_le_exp.mpr h2)

/-- Core decoupled exponential-multiplier bound on any subset `S ⊆ Fin n` with
`∑_{i ∈ S} w_quartic(u i) ≤ B_w`:
`(∏_{i ∈ J ∩ S} u_i²) (∏_{i ∈ S \ J} u_i² / q_iⁿ) ≤ exp(μ B_w) * M_in^{|J ∩ S|} * M_out^{|S \ J|}`. -/
theorem prod_stage2_subset_le_lagrange {n : ℕ} {u : Fin n → ℝ}
    (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (S J : Finset (Fin n)) {μ B_w M_in M_out : ℝ}
    (hμ : 0 ≤ μ) (hBw : ∑ i ∈ S, rppWQuartic (u i) ≤ B_w)
    (hMin_nn : 0 ≤ M_in) (_hMout_nn : 0 ≤ M_out)
    (hMin : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 * Real.exp (-μ * rppWQuartic x) ≤ M_in)
    (hMout : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (x ^ 2 / (speedWeightQuartic x) ^ n) * Real.exp (-μ * rppWQuartic x) ≤ M_out) :
    (∏ i ∈ J ∩ S, (u i) ^ 2) * (∏ i ∈ S \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n) ≤
      Real.exp (μ * B_w) * M_in ^ (J ∩ S).card * M_out ^ (S \ J).card := by
  have hdisj : Disjoint (J ∩ S) (S \ J) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
  have hunion : (J ∩ S) ∪ (S \ J) = S := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hJ : x ∈ J <;> tauto
  have hsum_split : (∑ i ∈ J ∩ S, rppWQuartic (u i)) + (∑ i ∈ S \ J, rppWQuartic (u i)) =
      ∑ i ∈ S, rppWQuartic (u i) := by
    rw [← Finset.sum_union hdisj, hunion]
  have hprod_in : (∏ i ∈ J ∩ S, (u i) ^ 2) * (∏ i ∈ J ∩ S, Real.exp (-μ * rppWQuartic (u i))) ≤
      M_in ^ (J ∩ S).card := by
    rw [← Finset.prod_mul_distrib]
    calc ∏ i ∈ J ∩ S, ((u i) ^ 2 * Real.exp (-μ * rppWQuartic (u i)))
        ≤ ∏ _i ∈ J ∩ S, M_in :=
          Finset.prod_le_prod₀
            (fun i _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
            (fun i _ => hMin (u i) (hu i).1 (hu i).2)
      _ = M_in ^ (J ∩ S).card := by simp
  have hprod_out :
      (∏ i ∈ S \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n) *
        (∏ i ∈ S \ J, Real.exp (-μ * rppWQuartic (u i))) ≤ M_out ^ (S \ J).card := by
    rw [← Finset.prod_mul_distrib]
    calc ∏ i ∈ S \ J, (((u i) ^ 2 / (speedWeightQuartic (u i)) ^ n) * Real.exp (-μ * rppWQuartic (u i)))
        ≤ ∏ _i ∈ S \ J, M_out :=
          Finset.prod_le_prod₀
            (fun i _ => mul_nonneg (div_nonneg (sq_nonneg _) (pow_pos (speedWeightQuartic_pos _) n).le)
              (Real.exp_pos _).le)
            (fun i _ => hMout (u i) (hu i).1 (hu i).2)
      _ = M_out ^ (S \ J).card := by simp
  have hexp_in : ∏ i ∈ J ∩ S, Real.exp (-μ * rppWQuartic (u i)) =
      Real.exp (-μ * ∑ i ∈ J ∩ S, rppWQuartic (u i)) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
  have hexp_out : ∏ i ∈ S \ J, Real.exp (-μ * rppWQuartic (u i)) =
      Real.exp (-μ * ∑ i ∈ S \ J, rppWQuartic (u i)) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
  have hexp_mul_ge1 : 1 ≤ Real.exp (μ * B_w) *
      (Real.exp (-μ * ∑ i ∈ J ∩ S, rppWQuartic (u i)) *
        Real.exp (-μ * ∑ i ∈ S \ J, rppWQuartic (u i))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have h1 : μ * B_w + (-μ * ∑ i ∈ J ∩ S, rppWQuartic (u i) +
        -μ * ∑ i ∈ S \ J, rppWQuartic (u i)) = μ * (B_w - ∑ i ∈ S, rppWQuartic (u i)) := by
      rw [← hsum_split]; ring
    rw [h1]
    exact mul_nonneg hμ (sub_nonneg.mpr hBw)
  have hLHS_nn : 0 ≤ (∏ i ∈ J ∩ S, (u i) ^ 2) *
      (∏ i ∈ S \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n) :=
    mul_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _)
      (Finset.prod_nonneg fun i _ => div_nonneg (sq_nonneg _) (pow_pos (speedWeightQuartic_pos _) n).le)
  have hprod_comb := mul_le_mul hprod_in hprod_out
    (mul_nonneg (Finset.prod_nonneg fun i _ => div_nonneg (sq_nonneg _) (pow_pos (speedWeightQuartic_pos _) n).le)
      (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le))
    (pow_nonneg hMin_nn _)
  rw [hexp_in, hexp_out] at hprod_comb
  have hmul_exp := mul_le_mul_of_nonneg_left hprod_comb (Real.exp_pos (μ * B_w)).le
  calc (∏ i ∈ J ∩ S, (u i) ^ 2) * (∏ i ∈ S \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n)
      ≤ ((∏ i ∈ J ∩ S, (u i) ^ 2) * (∏ i ∈ S \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n)) *
          (Real.exp (μ * B_w) * (Real.exp (-μ * ∑ i ∈ J ∩ S, rppWQuartic (u i)) *
            Real.exp (-μ * ∑ i ∈ S \ J, rppWQuartic (u i)))) :=
        le_mul_of_one_le_right hLHS_nn hexp_mul_ge1
    _ = Real.exp (μ * B_w) *
          (((∏ i ∈ J ∩ S, (u i) ^ 2) * Real.exp (-μ * ∑ i ∈ J ∩ S, rppWQuartic (u i))) *
            ((∏ i ∈ S \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n) *
              Real.exp (-μ * ∑ i ∈ S \ J, rppWQuartic (u i)))) := by ring
    _ ≤ Real.exp (μ * B_w) * (M_in ^ (J ∩ S).card * M_out ^ (S \ J).card) := hmul_exp
    _ = Real.exp (μ * B_w) * M_in ^ (J ∩ S).card * M_out ^ (S \ J).card := by ring

/-- **Theorem 4.1 Part 1 (On `C`):** For every `μ_C ≥ 0` and valid upper bounds `M_in_C, M_out_C`,
`(1/W^k) (∏_{J ∩ C} u_i²) (∏_{C \ J} u_i²/q_iⁿ) ≤ max_{W ∈ {W_lo, W_hi}} (e^{μ_C ρ_hi W}/W^k) M_in_C^{r_C} M_out_C^{k - r_C}`. -/
theorem stage2_lagrange_on_C_quartic {n k : ℕ} {u : Fin n → ℝ}
    (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {W_lo W_hi ρ_hi μ_C M_in_C M_out_C : ℝ}
    (hWlo_pos : 0 < W_lo) (hW_lo : W_lo ≤ totalWQuartic u) (hW_hi : totalWQuartic u ≤ W_hi)
    (C J : Finset (Fin n)) (hk_eq : C.card = k)
    (hρ_le : classWeightShareQuartic u C ≤ ρ_hi)
    (hμC : 0 ≤ μ_C) (hMinC_nn : 0 ≤ M_in_C) (hMoutC_nn : 0 ≤ M_out_C)
    (hMinC : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 * Real.exp (-μ_C * rppWQuartic x) ≤ M_in_C)
    (hMoutC : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (x ^ 2 / (speedWeightQuartic x) ^ n) * Real.exp (-μ_C * rppWQuartic x) ≤ M_out_C) :
    let W := totalWQuartic u
    let r_C := (J ∩ C).card
    ((∏ i ∈ J ∩ C, (u i) ^ 2) * (∏ i ∈ C \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n)) / W ^ k ≤
      max (Real.exp (μ_C * (ρ_hi * W_lo)) / W_lo ^ k) (Real.exp (μ_C * (ρ_hi * W_hi)) / W_hi ^ k) *
        M_in_C ^ r_C * M_out_C ^ (k - r_C) := by
  intro W r_C
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo_pos hW_lo
  have hsumC : ∑ i ∈ C, rppWQuartic (u i) ≤ ρ_hi * W := by
    have hdiv : (∑ i ∈ C, rppWQuartic (u i)) / W ≤ ρ_hi := hρ_le
    exact (div_le_iff₀ hW_pos).mp hdiv
  have hcard_sdiff : (C \ J).card = k - r_C := by
    have h := Finset.card_sdiff_add_card_inter C J
    rw [hk_eq, Finset.inter_comm] at h; omega
  have hsub := prod_stage2_subset_le_lagrange hu C J hμC hsumC hMinC_nn hMoutC_nn hMinC hMoutC
  rw [hcard_sdiff] at hsub
  have hdiv := div_le_div_of_nonneg_right hsub (pow_pos hW_pos k).le
  have hrew : Real.exp (μ_C * (ρ_hi * W)) * M_in_C ^ r_C * M_out_C ^ (k - r_C) / W ^ k =
      (Real.exp (μ_C * (ρ_hi * W - 0)) / W ^ k) * (M_in_C ^ r_C * M_out_C ^ (k - r_C)) := by
    simp only [sub_zero]; ring
  rw [hrew] at hdiv
  have hend := exp_linear_div_pow_le_max_endpoints (μ := μ_C) (α := ρ_hi) (β := 0) (m := k)
    hWlo_pos hW_lo hW_hi
  simp only [sub_zero] at hend
  have hM_nn : 0 ≤ M_in_C ^ r_C * M_out_C ^ (k - r_C) :=
    mul_nonneg (pow_nonneg hMinC_nn _) (pow_nonneg hMoutC_nn _)
  calc ((∏ i ∈ J ∩ C, (u i) ^ 2) * (∏ i ∈ C \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n)) / W ^ k
      ≤ (Real.exp (μ_C * (ρ_hi * W - 0)) / W ^ k) * (M_in_C ^ r_C * M_out_C ^ (k - r_C)) := hdiv
    _ ≤ max (Real.exp (μ_C * (ρ_hi * W_lo)) / W_lo ^ k) (Real.exp (μ_C * (ρ_hi * W_hi)) / W_hi ^ k) *
          (M_in_C ^ r_C * M_out_C ^ (k - r_C)) := by
        simpa [sub_zero] using mul_le_mul_of_nonneg_right hend hM_nn
    _ = max (Real.exp (μ_C * (ρ_hi * W_lo)) / W_lo ^ k) (Real.exp (μ_C * (ρ_hi * W_hi)) / W_hi ^ k) *
          M_in_C ^ r_C * M_out_C ^ (k - r_C) := by ring

/-- **Theorem 4.1 Part 2 (On `Cᶜ`, General branch):** For every `μ_E ≥ 0`,
`(1/W^e) (∏_{J ∩ Cᶜ} u_i²) (∏_{Cᶜ \ J} u_i²/q_iⁿ) ≤ max_{W ∈ {W_lo, W_hi}} (e^{μ_E W}/W^e) M_in_E^{r_E} M_out_E^{e - r_E}`. -/
theorem stage2_lagrange_on_Cc_general_quartic {n k : ℕ} {u : Fin n → ℝ}
    (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {W_lo W_hi μ_E M_in_E M_out_E : ℝ}
    (hWlo_pos : 0 < W_lo) (hW_lo : W_lo ≤ totalWQuartic u) (hW_hi : totalWQuartic u ≤ W_hi)
    (C J : Finset (Fin n)) (hk_eq : C.card = k)
    (hμE : 0 ≤ μ_E) (hMinE_nn : 0 ≤ M_in_E) (hMoutE_nn : 0 ≤ M_out_E)
    (hMinE : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 * Real.exp (-μ_E * rppWQuartic x) ≤ M_in_E)
    (hMoutE : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (x ^ 2 / (speedWeightQuartic x) ^ n) * Real.exp (-μ_E * rppWQuartic x) ≤ M_out_E) :
    let W := totalWQuartic u
    let e := n - k
    let r_E := (J ∩ Cᶜ).card
    ((∏ i ∈ J ∩ Cᶜ, (u i) ^ 2) * (∏ i ∈ Cᶜ \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n)) / W ^ e ≤
      max (Real.exp (μ_E * W_lo) / W_lo ^ e) (Real.exp (μ_E * W_hi) / W_hi ^ e) *
        M_in_E ^ r_E * M_out_E ^ (e - r_E) := by
  intro W e r_E
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo_pos hW_lo
  have hsumCc : ∑ i ∈ Cᶜ, rppWQuartic (u i) ≤ W :=
    Finset.sum_le_univ_sum_of_nonneg fun i => rppWQuartic_nonneg (u i)
  have hCc_card : Cᶜ.card = e := by rw [Finset.card_compl, Fintype.card_fin, hk_eq]
  have hcard_sdiff : (Cᶜ \ J).card = e - r_E := by
    have h := Finset.card_sdiff_add_card_inter Cᶜ J
    rw [hCc_card, Finset.inter_comm] at h; omega
  have hsub := prod_stage2_subset_le_lagrange hu Cᶜ J hμE hsumCc hMinE_nn hMoutE_nn hMinE hMoutE
  rw [hcard_sdiff] at hsub
  have hdiv := div_le_div_of_nonneg_right hsub (pow_pos hW_pos e).le
  have hend := exp_linear_div_pow_le_max_endpoints (μ := μ_E) (α := 1) (β := 0) (m := e)
    hWlo_pos hW_lo hW_hi
  simp only [one_mul, sub_zero] at hend
  have hM_nn : 0 ≤ M_in_E ^ r_E * M_out_E ^ (e - r_E) :=
    mul_nonneg (pow_nonneg hMinE_nn _) (pow_nonneg hMoutE_nn _)
  have hrew : Real.exp (μ_E * W) * M_in_E ^ r_E * M_out_E ^ (e - r_E) / W ^ e =
      (Real.exp (μ_E * W) / W ^ e) * (M_in_E ^ r_E * M_out_E ^ (e - r_E)) := by ring
  rw [hrew] at hdiv
  calc ((∏ i ∈ J ∩ Cᶜ, (u i) ^ 2) * (∏ i ∈ Cᶜ \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n)) / W ^ e
      ≤ (Real.exp (μ_E * W) / W ^ e) * (M_in_E ^ r_E * M_out_E ^ (e - r_E)) := hdiv
    _ ≤ max (Real.exp (μ_E * W_lo) / W_lo ^ e) (Real.exp (μ_E * W_hi) / W_hi ^ e) *
          (M_in_E ^ r_E * M_out_E ^ (e - r_E)) := mul_le_mul_of_nonneg_right hend hM_nn
    _ = max (Real.exp (μ_E * W_lo) / W_lo ^ e) (Real.exp (μ_E * W_hi) / W_hi ^ e) *
          M_in_E ^ r_E * M_out_E ^ (e - r_E) := by ring

/-- **Theorem 4.1 Part 3 (On `Cᶜ`, Sharp branch `k₀ ∉ C`, `E' = Cᶜ \ {k₀}`):**
Splits into `k₀ ∈ J` (factoring `u_{k₀}² = 1`, exponents `r_E - 1, e - r_E`) vs
`k₀ ∉ J` (factoring `u_{k₀}² / q_{k₀}ⁿ = 2⁻ⁿ`, exponents `r_E, e - 1 - r_E`), with weight budget
`∑_{E'} w_i ≤ W - 1/2`. -/
theorem stage2_lagrange_on_Cc_sharp_quartic {n k : ℕ} {u : Fin n → ℝ}
    (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (k₀ : Fin n) (hk₀ : u k₀ = 1)
    {W_lo W_hi μ_E M_in_E M_out_E : ℝ}
    (hWlo_pos : 0 < W_lo) (hW_lo : W_lo ≤ totalWQuartic u) (hW_hi : totalWQuartic u ≤ W_hi)
    (C J : Finset (Fin n)) (hk_eq : C.card = k) (hk0_not_C : k₀ ∉ C)
    (hμE : 0 ≤ μ_E) (hMinE_nn : 0 ≤ M_in_E) (hMoutE_nn : 0 ≤ M_out_E)
    (hMinE : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 * Real.exp (-μ_E * rppWQuartic x) ≤ M_in_E)
    (hMoutE : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (x ^ 2 / (speedWeightQuartic x) ^ n) * Real.exp (-μ_E * rppWQuartic x) ≤ M_out_E) :
    let W := totalWQuartic u
    let e := n - k
    let r_E := (J ∩ Cᶜ).card
    let endE := max (Real.exp (μ_E * (W_lo - 1 / 2)) / W_lo ^ e)
                    (Real.exp (μ_E * (W_hi - 1 / 2)) / W_hi ^ e)
    ((∏ i ∈ J ∩ Cᶜ, (u i) ^ 2) * (∏ i ∈ Cᶜ \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n)) / W ^ e ≤
      if k₀ ∈ J then
        endE * M_in_E ^ (r_E - 1) * M_out_E ^ (e - r_E)
      else
        (1 / 2 : ℝ) ^ n * endE * M_in_E ^ r_E * M_out_E ^ (e - 1 - r_E) := by
  intro W e r_E endE
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo_pos hW_lo
  have hk0_Cc : k₀ ∈ Cᶜ := Finset.mem_compl.mpr hk0_not_C
  have hCc_card : Cᶜ.card = e := by rw [Finset.card_compl, Fintype.card_fin, hk_eq]
  set E' : Finset (Fin n) := Cᶜ.erase k₀
  have hE'_card : E'.card = e - 1 := by rw [Finset.card_erase_of_mem hk0_Cc, hCc_card]
  have hsumE' : ∑ i ∈ E', rppWQuartic (u i) ≤ W - 1 / 2 := by
    have hsub : E' ⊆ Finset.univ.erase k₀ := fun x hx =>
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
    have h2 : ∑ i ∈ Finset.univ.erase k₀, rppWQuartic (u i) = W - 1 / 2 := by
      dsimp [W]; unfold totalWQuartic
      rw [← Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀),
          hk₀, rppWQuartic_one]; ring
    linarith
  have hend : Real.exp (μ_E * (W - 1 / 2)) / W ^ e ≤ endE := by
    simpa [endE] using exp_linear_div_pow_le_max_endpoints (μ := μ_E) (α := 1) (β := 1 / 2) (m := e)
      hWlo_pos hW_lo hW_hi
  have hsubE' := prod_stage2_subset_le_lagrange hu E' J hμE hsumE' hMinE_nn hMoutE_nn hMinE hMoutE
  by_cases hk0J : k₀ ∈ J
  · simp only [hk0J, ↓reduceIte]
    have hJCc : J ∩ Cᶜ = insert k₀ (J ∩ E') := by
      ext x; simp only [E', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      by_cases hx : x = k₀
      · subst hx; simp [hk0J, hk0_Cc]
      · simp [hx]
    have hk0_not_JE' : k₀ ∉ J ∩ E' := fun h => (Finset.mem_erase.mp (Finset.mem_inter.mp h).2).1 rfl
    have hCcJ : Cᶜ \ J = E' \ J := by
      ext x; simp only [E', Finset.mem_sdiff, Finset.mem_erase]
      by_cases hx : x = k₀
      · subst hx; simp [hk0J]
      · simp [hx]
    have hcard_in : (J ∩ E').card = r_E - 1 := by
      have : r_E = (J ∩ E').card + 1 := by
        dsimp [r_E]; rw [hJCc, Finset.card_insert_of_notMem hk0_not_JE']
      omega
    have hcard_out : (E' \ J).card = e - r_E := by
      have h := Finset.card_sdiff_add_card_inter E' J
      rw [hE'_card, Finset.inter_comm, hcard_in] at h
      have hrE_pos : 1 ≤ r_E := Finset.card_pos.mpr ⟨k₀, Finset.mem_inter.mpr ⟨hk0J, hk0_Cc⟩⟩
      have hrE_le : r_E ≤ e := hCc_card ▸ Finset.card_le_card Finset.inter_subset_right
      omega
    rw [hJCc, Finset.prod_insert hk0_not_JE', hk₀, one_pow, one_mul, hCcJ]
    rw [hcard_in, hcard_out] at hsubE'
    have hdiv := div_le_div_of_nonneg_right hsubE' (pow_pos hW_pos e).le
    have hM_nn : 0 ≤ M_in_E ^ (r_E - 1) * M_out_E ^ (e - r_E) :=
      mul_nonneg (pow_nonneg hMinE_nn _) (pow_nonneg hMoutE_nn _)
    have hrew : Real.exp (μ_E * (W - 1 / 2)) * M_in_E ^ (r_E - 1) * M_out_E ^ (e - r_E) / W ^ e =
        (Real.exp (μ_E * (W - 1 / 2)) / W ^ e) * (M_in_E ^ (r_E - 1) * M_out_E ^ (e - r_E)) := by ring
    rw [hrew] at hdiv
    calc ((∏ i ∈ J ∩ E', (u i) ^ 2) * (∏ i ∈ E' \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n)) / W ^ e
        ≤ (Real.exp (μ_E * (W - 1 / 2)) / W ^ e) * (M_in_E ^ (r_E - 1) * M_out_E ^ (e - r_E)) := hdiv
      _ ≤ endE * (M_in_E ^ (r_E - 1) * M_out_E ^ (e - r_E)) := mul_le_mul_of_nonneg_right hend hM_nn
      _ = endE * M_in_E ^ (r_E - 1) * M_out_E ^ (e - r_E) := by ring
  · simp only [hk0J, ↓reduceIte]
    have hJCc : J ∩ Cᶜ = J ∩ E' := by
      ext x; simp only [E', Finset.mem_inter, Finset.mem_erase]
      by_cases hx : x = k₀
      · subst hx; simp [hk0J]
      · simp [hx]
    have hCcJ : Cᶜ \ J = insert k₀ (E' \ J) := by
      ext x; simp only [E', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      by_cases hx : x = k₀
      · subst hx; simp [hk0J, hk0_Cc]
      · simp [hx]
    have hk0_not_E'J : k₀ ∉ E' \ J := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
    have hcard_in : (J ∩ E').card = r_E := by dsimp [r_E]; rw [hJCc]
    have hcard_out : (E' \ J).card = e - 1 - r_E := by
      have h := Finset.card_sdiff_add_card_inter E' J
      rw [hE'_card, Finset.inter_comm, hcard_in] at h; omega
    have hk0_fac : (u k₀) ^ 2 / (speedWeightQuartic (u k₀)) ^ n = (1 / 2 : ℝ) ^ n := by
      rw [hk₀, speedWeightQuartic_one, one_pow, one_div, one_div, inv_pow]
    rw [hJCc, hCcJ, Finset.prod_insert hk0_not_E'J, hk0_fac]
    rw [hcard_in, hcard_out] at hsubE'
    have hdiv := div_le_div_of_nonneg_right hsubE' (pow_pos hW_pos e).le
    have hM_nn : 0 ≤ M_in_E ^ r_E * M_out_E ^ (e - 1 - r_E) :=
      mul_nonneg (pow_nonneg hMinE_nn _) (pow_nonneg hMoutE_nn _)
    have hrewD : Real.exp (μ_E * (W - 1 / 2)) * M_in_E ^ r_E * M_out_E ^ (e - 1 - r_E) / W ^ e =
        (Real.exp (μ_E * (W - 1 / 2)) / W ^ e) * (M_in_E ^ r_E * M_out_E ^ (e - 1 - r_E)) := by ring
    rw [hrewD] at hdiv
    have hE'_bound :
        ((∏ i ∈ J ∩ E', (u i) ^ 2) * (∏ i ∈ E' \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n)) / W ^ e ≤
          endE * M_in_E ^ r_E * M_out_E ^ (e - 1 - r_E) := by
      calc ((∏ i ∈ J ∩ E', (u i) ^ 2) * (∏ i ∈ E' \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n)) / W ^ e
          ≤ (Real.exp (μ_E * (W - 1 / 2)) / W ^ e) * (M_in_E ^ r_E * M_out_E ^ (e - 1 - r_E)) := hdiv
        _ ≤ endE * (M_in_E ^ r_E * M_out_E ^ (e - 1 - r_E)) := mul_le_mul_of_nonneg_right hend hM_nn
        _ = endE * M_in_E ^ r_E * M_out_E ^ (e - 1 - r_E) := by ring
    have hrew : (∏ i ∈ J ∩ E', u i ^ 2) * ((1 / 2 : ℝ) ^ n *
        ∏ i ∈ E' \ J, u i ^ 2 / speedWeightQuartic (u i) ^ n) / W ^ e =
        (1 / 2 : ℝ) ^ n * (((∏ i ∈ J ∩ E', u i ^ 2) *
          ∏ i ∈ E' \ J, u i ^ 2 / speedWeightQuartic (u i) ^ n) / W ^ e) := by ring
    rw [hrew]
    calc (1 / 2 : ℝ) ^ n * (((∏ i ∈ J ∩ E', u i ^ 2) *
            ∏ i ∈ E' \ J, u i ^ 2 / speedWeightQuartic (u i) ^ n) / W ^ e)
        ≤ (1 / 2 : ℝ) ^ n * (endE * M_in_E ^ r_E * M_out_E ^ (e - 1 - r_E)) :=
          mul_le_mul_of_nonneg_left hE'_bound (by positivity)
      _ = (1 / 2 : ℝ) ^ n * endE * M_in_E ^ r_E * M_out_E ^ (e - 1 - r_E) := by ring

/-- Algebraic factorization splitting the Stage-2 target `Π(u; J, C)` across `C` and `Cᶜ`. -/
private theorem stage2_lhs_split_C_Cc {n k : ℕ} {u : Fin n → ℝ}
    (hW_pos : 0 < totalWQuartic u)
    (C J : Finset (Fin n)) (hkn : k ≤ n) :
    let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
    let W : ℝ := totalWQuartic u
    let e : ℕ := n - k
    (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) =
      (((∏ i ∈ J ∩ C, (u i) ^ 2) * (∏ i ∈ C \ J, (u i) ^ 2 / (q i) ^ n)) / W ^ k) *
      (((∏ i ∈ J ∩ Cᶜ, (u i) ^ 2) * (∏ i ∈ Cᶜ \ J, (u i) ^ 2 / (q i) ^ n)) / W ^ e) := by
  intro q W e
  have hq_pos : ∀ i, 0 < q i := fun i => speedWeightQuartic_pos (u i)
  have hq_split : (∏ i : Fin n, q i) ^ n = (∏ i ∈ J, (q i) ^ n) * (∏ i ∈ Jᶜ, (q i) ^ n) := by
    have h1 : (∏ i : Fin n, q i) = (∏ i ∈ J, q i) * (∏ i ∈ Jᶜ, q i) := by
      rw [mul_comm]; exact (Finset.prod_compl_mul_prod J q).symm
    rw [h1, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  have hu_split : (∏ i : Fin n, (u i) ^ 2) = (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, (u i) ^ 2) := by
    rw [mul_comm]; exact (Finset.prod_compl_mul_prod J (fun i => (u i) ^ 2)).symm
  have hqJ_eq : (∏ j ∈ J, q j) ^ n = ∏ i ∈ J, (q i) ^ n := (Finset.prod_pow J n q).symm
  have hqJ_ne : (∏ i ∈ J, (q i) ^ n) ≠ 0 := (Finset.prod_pos fun i _ => pow_pos (hq_pos i) n).ne'
  have hqJc_ne : (∏ i ∈ Jᶜ, (q i) ^ n) ≠ 0 := (Finset.prod_pos fun i _ => pow_pos (hq_pos i) n).ne'
  have hW_ne : W ^ n ≠ 0 := (pow_pos hW_pos n).ne'
  have h1 : (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) =
      ((∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, (u i) ^ 2 / (q i) ^ n)) / W ^ n := by
    rw [hu_split, hq_split, hqJ_eq, Finset.prod_div_distrib]
    field_simp [hqJ_ne, hqJc_ne, hW_ne]
  have hJ_split : (∏ i ∈ J, (u i) ^ 2) = (∏ i ∈ J ∩ C, (u i) ^ 2) * (∏ i ∈ J ∩ Cᶜ, (u i) ^ 2) := by
    have hdisj : Disjoint (J ∩ C) (J ∩ Cᶜ) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
    have hu_eq : (J ∩ C) ∪ (J ∩ Cᶜ) = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
      by_cases hC : x ∈ C <;> tauto
    rw [← Finset.prod_union hdisj, hu_eq]
  have hJc_split : (∏ i ∈ Jᶜ, (u i) ^ 2 / (q i) ^ n) =
      (∏ i ∈ C \ J, (u i) ^ 2 / (q i) ^ n) * (∏ i ∈ Cᶜ \ J, (u i) ^ 2 / (q i) ^ n) := by
    have hdisj : Disjoint (C \ J) (Cᶜ \ J) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_compl.mp (Finset.mem_sdiff.mp h2).1) (Finset.mem_sdiff.mp h1).1
    have hu_eq : (C \ J) ∪ (Cᶜ \ J) = Jᶜ := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
      by_cases hC : x ∈ C <;> tauto
    rw [← Finset.prod_union hdisj, hu_eq]
  have hW_pow : W ^ n = W ^ k * W ^ e := by rw [← pow_add]; congr 1; dsimp [e]; omega
  rw [h1, hJ_split, hJc_split, hW_pow]
  field_simp [(pow_pos hW_pos k).ne', (pow_pos hW_pos e).ne']

/-- **Theorem 4.1 Combined General Branch (`stage2_lagrange_general_quartic`):**
Full decoupled 2-multiplier bound on `Π(u; J, C)` for ANY `μ_C, μ_E ≥ 0`. -/
theorem stage2_lagrange_general_quartic {n k : ℕ} {u : Fin n → ℝ}
    (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {W_lo W_hi ρ_hi μ_C μ_E M_in_C M_out_C M_in_E M_out_E : ℝ}
    (hWlo_pos : 0 < W_lo) (hW_lo : W_lo ≤ totalWQuartic u) (hW_hi : totalWQuartic u ≤ W_hi)
    (C J : Finset (Fin n)) (hk_eq : C.card = k) (hkn : k ≤ n)
    (hρ_le : classWeightShareQuartic u C ≤ ρ_hi)
    (hμC : 0 ≤ μ_C) (hMinC_nn : 0 ≤ M_in_C) (hMoutC_nn : 0 ≤ M_out_C)
    (hMinC : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 * Real.exp (-μ_C * rppWQuartic x) ≤ M_in_C)
    (hMoutC : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (x ^ 2 / (speedWeightQuartic x) ^ n) * Real.exp (-μ_C * rppWQuartic x) ≤ M_out_C)
    (hμE : 0 ≤ μ_E) (hMinE_nn : 0 ≤ M_in_E) (hMoutE_nn : 0 ≤ M_out_E)
    (hMinE : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 * Real.exp (-μ_E * rppWQuartic x) ≤ M_in_E)
    (hMoutE : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (x ^ 2 / (speedWeightQuartic x) ^ n) * Real.exp (-μ_E * rppWQuartic x) ≤ M_out_E) :
    let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
    let W : ℝ := totalWQuartic u
    let e : ℕ := n - k
    let r_C : ℕ := (J ∩ C).card
    let r_E : ℕ := (J ∩ Cᶜ).card
    (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) ≤
      (max (Real.exp (μ_C * (ρ_hi * W_lo)) / W_lo ^ k) (Real.exp (μ_C * (ρ_hi * W_hi)) / W_hi ^ k) *
        M_in_C ^ r_C * M_out_C ^ (k - r_C)) *
      (max (Real.exp (μ_E * W_lo) / W_lo ^ e) (Real.exp (μ_E * W_hi) / W_hi ^ e) *
        M_in_E ^ r_E * M_out_E ^ (e - r_E)) := by
  intro q W e r_C r_E
  have hW_pos : 0 < totalWQuartic u := lt_of_lt_of_le hWlo_pos hW_lo
  change (∏ j ∈ J, speedWeightQuartic (u j)) ^ n * (∏ i : Fin n, (u i) ^ 2) /
      ((∏ i : Fin n, speedWeightQuartic (u i)) ^ n * (totalWQuartic u) ^ n) ≤ _
  rw [stage2_lhs_split_C_Cc hW_pos C J hkn]
  have hC := stage2_lagrange_on_C_quartic hu hWlo_pos hW_lo hW_hi C J hk_eq hρ_le
    hμC hMinC_nn hMoutC_nn hMinC hMoutC
  have hE := stage2_lagrange_on_Cc_general_quartic hu hWlo_pos hW_lo hW_hi C J hk_eq
    hμE hMinE_nn hMoutE_nn hMinE hMoutE
  have hEnn : 0 ≤ ((∏ i ∈ J ∩ Cᶜ, (u i) ^ 2) *
      (∏ i ∈ Cᶜ \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n)) / (totalWQuartic u) ^ (n - k) :=
    div_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _)
      (Finset.prod_nonneg fun i _ => div_nonneg (sq_nonneg _) (pow_pos (speedWeightQuartic_pos _) n).le))
      (pow_pos hW_pos _).le
  have hC_rhs_nn : 0 ≤ max (Real.exp (μ_C * (ρ_hi * W_lo)) / W_lo ^ k)
      (Real.exp (μ_C * (ρ_hi * W_hi)) / W_hi ^ k) * M_in_C ^ (J ∩ C).card * M_out_C ^ (k - (J ∩ C).card) := by
    have h1 : 0 ≤ Real.exp (μ_C * (ρ_hi * W_lo)) / W_lo ^ k :=
      div_nonneg (Real.exp_pos _).le (pow_pos hWlo_pos k).le
    exact mul_nonneg (mul_nonneg (h1.trans (le_max_left _ _)) (pow_nonneg hMinC_nn _)) (pow_nonneg hMoutC_nn _)
  exact mul_le_mul hC hE hEnn hC_rhs_nn

/-- **Theorem 4.1 Combined Sharp Branch (`stage2_lagrange_sharp_quartic`):**
When `ρ_hi < (1 / 2) / W_hi`, automatically deduces `k₀ ∉ C` and couples `E' = Cᶜ \ {k₀}` via
`∑_{E'} w_i ≤ W - 1/2`, taking the max of the `k₀ ∈ J` and `k₀ ∉ J` sub-branches! -/
theorem stage2_lagrange_sharp_quartic {n k : ℕ} {u : Fin n → ℝ}
    (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (k₀ : Fin n) (hk₀ : u k₀ = 1)
    {W_lo W_hi ρ_hi μ_C μ_E M_in_C M_out_C M_in_E M_out_E : ℝ}
    (hWlo_pos : 0 < W_lo) (hW_lo : W_lo ≤ totalWQuartic u) (hW_hi : totalWQuartic u ≤ W_hi)
    (C J : Finset (Fin n)) (hk_eq : C.card = k) (hkn : k ≤ n)
    (hρ_le : classWeightShareQuartic u C ≤ ρ_hi)
    (hρ_lt_w : ρ_hi < (1 / 2 : ℝ) / W_hi)
    (hμC : 0 ≤ μ_C) (hMinC_nn : 0 ≤ M_in_C) (hMoutC_nn : 0 ≤ M_out_C)
    (hMinC : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 * Real.exp (-μ_C * rppWQuartic x) ≤ M_in_C)
    (hMoutC : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (x ^ 2 / (speedWeightQuartic x) ^ n) * Real.exp (-μ_C * rppWQuartic x) ≤ M_out_C)
    (hμE : 0 ≤ μ_E) (hMinE_nn : 0 ≤ M_in_E) (hMoutE_nn : 0 ≤ M_out_E)
    (hMinE : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 * Real.exp (-μ_E * rppWQuartic x) ≤ M_in_E)
    (hMoutE : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (x ^ 2 / (speedWeightQuartic x) ^ n) * Real.exp (-μ_E * rppWQuartic x) ≤ M_out_E) :
    let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
    let W : ℝ := totalWQuartic u
    let e : ℕ := n - k
    let r_C : ℕ := (J ∩ C).card
    let r_E : ℕ := (J ∩ Cᶜ).card
    let endC := max (Real.exp (μ_C * (ρ_hi * W_lo)) / W_lo ^ k)
                    (Real.exp (μ_C * (ρ_hi * W_hi)) / W_hi ^ k)
    let endE := max (Real.exp (μ_E * (W_lo - 1 / 2)) / W_lo ^ e)
                    (Real.exp (μ_E * (W_hi - 1 / 2)) / W_hi ^ e)
    (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) ≤
      (endC * M_in_C ^ r_C * M_out_C ^ (k - r_C)) *
      (if k₀ ∈ J then
        endE * M_in_E ^ (r_E - 1) * M_out_E ^ (e - r_E)
      else
        (1 / 2 : ℝ) ^ n * endE * M_in_E ^ r_E * M_out_E ^ (e - 1 - r_E)) := by
  intro q W e r_C r_E endC endE
  have hW_pos : 0 < totalWQuartic u := lt_of_lt_of_le hWlo_pos hW_lo
  have hWhi_pos : 0 < W_hi := lt_of_lt_of_le hW_pos hW_hi
  have hk0_not_C : k₀ ∉ C := by
    intro hk0C
    have hwk0 : (1 / 2 : ℝ) ≤ ∑ i ∈ C, rppWQuartic (u i) := by
      have := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0C
      simpa [hk₀, rppWQuartic_one] using this
    have hshare : (1 / 2 : ℝ) / W_hi ≤ classWeightShareQuartic u C := by
      unfold classWeightShareQuartic
      calc (1 / 2 : ℝ) / W_hi ≤ (1 / 2 : ℝ) / totalWQuartic u :=
            div_le_div_of_nonneg_left (by norm_num) hW_pos hW_hi
        _ ≤ (∑ i ∈ C, rppWQuartic (u i)) / totalWQuartic u :=
            div_le_div_of_nonneg_right hwk0 hW_pos.le
    linarith
  change (∏ j ∈ J, speedWeightQuartic (u j)) ^ n * (∏ i : Fin n, (u i) ^ 2) /
      ((∏ i : Fin n, speedWeightQuartic (u i)) ^ n * (totalWQuartic u) ^ n) ≤ _
  rw [stage2_lhs_split_C_Cc hW_pos C J hkn]
  have hC := stage2_lagrange_on_C_quartic hu hWlo_pos hW_lo hW_hi C J hk_eq hρ_le
    hμC hMinC_nn hMoutC_nn hMinC hMoutC
  have hE := stage2_lagrange_on_Cc_sharp_quartic hu k₀ hk₀ hWlo_pos hW_lo hW_hi C J hk_eq hk0_not_C
    hμE hMinE_nn hMoutE_nn hMinE hMoutE
  have hEnn : 0 ≤ ((∏ i ∈ J ∩ Cᶜ, (u i) ^ 2) *
      (∏ i ∈ Cᶜ \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n)) / (totalWQuartic u) ^ (n - k) :=
    div_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _)
      (Finset.prod_nonneg fun i _ => div_nonneg (sq_nonneg _) (pow_pos (speedWeightQuartic_pos _) n).le))
      (pow_pos hW_pos _).le
  have hC_rhs_nn : 0 ≤ max (Real.exp (μ_C * (ρ_hi * W_lo)) / W_lo ^ k)
      (Real.exp (μ_C * (ρ_hi * W_hi)) / W_hi ^ k) * M_in_C ^ (J ∩ C).card * M_out_C ^ (k - (J ∩ C).card) := by
    have h1 : 0 ≤ Real.exp (μ_C * (ρ_hi * W_lo)) / W_lo ^ k :=
      div_nonneg (Real.exp_pos _).le (pow_pos hWlo_pos k).le
    exact mul_nonneg (mul_nonneg (h1.trans (le_max_left _ _)) (pow_nonneg hMinC_nn _)) (pow_nonneg hMoutC_nn _)
  exact mul_le_mul hC hE hEnn hC_rhs_nn

/-! ### Unimodal 1-Variable Rational Bracket Certifiers for `M_in(μ)`, `M_out(μ)`, and Endpoints -/

/-- Monotone helper `h_out(t) = t⁸ (8 + 7 t) / (1 + t) = hiQuartic(t) * (1 + t)` for `M_out(μ)`. -/
def hOutQuarticQ (t : ℚ) : ℚ := t ^ 8 * (8 + 7 * t) / (1 + t)
noncomputable def hOutQuarticR (t : ℝ) : ℝ := t ^ 8 * (8 + 7 * t) / (1 + t)

private theorem hOutQuarticQ_cast (t : ℚ) : ((hOutQuarticQ t : ℚ) : ℝ) = hOutQuarticR (t : ℝ) := by
  unfold hOutQuarticQ hOutQuarticR; push_cast; rfl

theorem hOutQuarticR_strictMono : StrictMonoOn hOutQuarticR (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha1 : 0 < 1 + a := by linarith [Set.mem_Ioi.mp ha]
  have hb1 : 0 < 1 + b := by linarith [Set.mem_Ioi.mp hb]
  have heq : ∀ x : ℝ, 0 < x → hOutQuarticR x = hiQuarticR x * (1 + x) := fun x hx => by
    unfold hOutQuarticR hiQuarticR
    have h1x : 1 + x ≠ 0 := by linarith
    field_simp [h1x]
  rw [heq a ha, heq b hb]
  have h1 : hiQuarticR a < hiQuarticR b := hiQuarticR_strictMono ha hb hab
  have hhi_pos : 0 < hiQuarticR a := by unfold hiQuarticR; have := Set.mem_Ioi.mp ha; positivity
  nlinarith

/-- Zero-`Real.sqrt`, `decide +kernel`-checkable rational bracket certificate for
`M_in(μ) = sup_{u ∈ (0, 1]} u² exp(-μ w_quartic(u)) ≤ bound`. -/
structure LagrangeMinCert where
  mu : ℚ
  tL : ℚ
  tR : ℚ
  kExp : ℕ
  bound : ℚ
  deriving DecidableEq, Repr

/-- Pure-rational unimodal verifier for `M_in(μ) ≤ cert.bound`.
Uses `g_in'(t) = (1/t)(8 - μ * hiQuartic(t))` (strictly decreasing numerator in `t`) and
`exp(-μ w(tL)) ≤ 1 / taylorExpLoQ kExp (μ w(tL))`. -/
def checkLagrangeMinCert (cert : LagrangeMinCert) : Bool :=
  decide (
    0 ≤ cert.mu ∧ 0 < cert.kExp ∧ 0 < cert.bound ∧
    0 < cert.tL ∧ cert.tL ≤ cert.tR ∧ cert.tR ≤ 1 ∧
    cert.mu * hiQuarticQ cert.tL ≤ 8 ∧
    (cert.tR = 1 ∨ 8 ≤ cert.mu * hiQuarticQ cert.tR) ∧
    cert.tR ^ 8 ≤ cert.bound * taylorExpLoQ cert.kExp (cert.mu * rppWQuarticTQ cert.tL))

/-- **Soundness of `checkLagrangeMinCert` (`lagrangeMin_le_of_cert`):** -/
theorem lagrangeMin_le_of_cert {cert : LagrangeMinCert}
    (hchk : checkLagrangeMinCert cert = true) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u ^ 2 * Real.exp (-(cert.mu : ℝ) * rppWQuartic u) ≤ (cert.bound : ℝ) := by
  unfold checkLagrangeMinCert at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨hmu0, hkExp, hBpos, htL0, htLR, htR1, hLchk, hRchk, hbox⟩
  set t : ℝ := qdrtPos u
  have ht0 : 0 < t := qdrtPos_pos hu0
  have ht1 : t ≤ 1 := (qdrtPos_mono hu1).trans_eq qdrtPos_one
  have hu2 : u ^ 2 = t ^ 8 := by
    have h4 : t ^ 4 = u := pow_four_qdrtPos hu0.le
    calc u ^ 2 = (t ^ 4) ^ 2 := by rw [h4]
      _ = t ^ 8 := by ring
  rw [hu2, rppWQuartic_eq_rppWQuarticT hu0.le]
  set μ : ℝ := (cert.mu : ℝ)
  set B : ℝ := (cert.bound : ℝ)
  have hμ0 : 0 ≤ μ := by dsimp [μ]; exact_mod_cast hmu0
  have hB0 : 0 < B := by dsimp [B]; exact_mod_cast hBpos
  have htL0R : (0 : ℝ) < (cert.tL : ℝ) := by exact_mod_cast htL0
  have htR0R : (0 : ℝ) < (cert.tR : ℝ) := lt_of_lt_of_le htL0R (by exact_mod_cast htLR)
  have hbox_at : ∀ x : ℝ, (cert.tL : ℝ) ≤ x → x ≤ (cert.tR : ℝ) →
      x ^ 8 * Real.exp (-μ * rppWQuarticT x) ≤ B := by
    intro x hxL hxR
    have hx0 : 0 < x := lt_of_lt_of_le htL0R hxL
    have hw_nn : (0 : ℚ) ≤ cert.mu * rppWQuarticTQ cert.tL := by
      have : (0 : ℚ) ≤ rppWQuarticTQ cert.tL := by
        unfold rppWQuarticTQ speedWeightQuarticTQ; have : (0 : ℚ) ≤ cert.tL := htL0.le; positivity
      exact mul_nonneg hmu0 this
    have htay_le : (taylorExpLoQ cert.kExp (cert.mu * rppWQuarticTQ cert.tL) : ℝ) ≤
        Real.exp (μ * rppWQuarticT (cert.tL : ℝ)) := by
      simpa [μ, Rat.cast_mul, rppWQuarticTQ_cast] using taylorExpLoQ_le_exp hkExp hw_nn
    have hboxR : (cert.tR : ℝ) ^ 8 ≤ B * (taylorExpLoQ cert.kExp (cert.mu * rppWQuarticTQ cert.tL) : ℝ) := by
      dsimp [B]; exact_mod_cast hbox
    have h1 : (cert.tR : ℝ) ^ 8 ≤ B * Real.exp (μ * rppWQuarticT (cert.tL : ℝ)) :=
      hboxR.trans (mul_le_mul_of_nonneg_left htay_le hB0.le)
    have h2 : x ^ 8 ≤ B * Real.exp (μ * rppWQuarticT x) := by
      have hxpow : x ^ 8 ≤ (cert.tR : ℝ) ^ 8 := pow_le_pow_left₀ hx0.le hxR 8
      have hexp : Real.exp (μ * rppWQuarticT (cert.tL : ℝ)) ≤ Real.exp (μ * rppWQuarticT x) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (rppWQuarticT_mono htL0R.le hxL) hμ0)
      exact hxpow.trans (h1.trans (mul_le_mul_of_nonneg_left hexp hB0.le))
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-μ * rppWQuarticT x)).le
    have hcancel : B * Real.exp (μ * rppWQuarticT x) * Real.exp (-μ * rppWQuarticT x) = B := by
      rw [mul_assoc, ← Real.exp_add]; simp
    exact h3.trans_eq hcancel
  let g : ℝ → ℝ := fun x => 8 * Real.log x - μ * rppWQuarticT x
  have hg_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g ((1 / x) * (8 - μ * hiQuarticR x)) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hd1 := (Real.hasDerivAt_log hx.ne').const_mul 8
    have hd2 := (hasDerivAt_rppWQuarticT hx.le).const_mul μ
    refine (hd1.sub hd2).congr_deriv ?_
    unfold hiQuarticR rppWQuarticTDeriv; field_simp [hx.ne', h1x]
  have hlog_iff : ∀ x : ℝ, 0 < x → (x ^ 8 * Real.exp (-μ * rppWQuarticT x) ≤ B ↔ g x ≤ Real.log B) := by
    intro x hx
    have hL : 0 < x ^ 8 * Real.exp (-μ * rppWQuarticT x) := mul_pos (pow_pos hx 8) (Real.exp_pos _)
    rw [← Real.log_le_log_iff hL hB0, Real.log_mul (pow_pos hx 8).ne' (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp]
    dsimp [g]; constructor <;> intro h <;> linarith
  by_cases htL : t ≤ (cert.tL : ℝ)
  · have hmono : MonotoneOn g (Set.Ioc 0 (cert.tL : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ioc 0 _)
        (fun x hx => (hg_deriv x hx.1).continuousAt.continuousWithinAt)
        (fun x hx => (hg_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hx' := interior_subset hx
          rw [(hg_deriv x hx'.1).deriv]
          have hhi_le := hiQuarticR_strictMono.monotoneOn hx'.1 htL0R hx'.2
          have hLR : μ * hiQuarticR (cert.tL : ℝ) ≤ 8 := by
            dsimp [μ]; rw [← hiQuarticQ_cast]; exact_mod_cast hLchk
          exact mul_nonneg (by have := hx'.1; positivity)
            (by linarith [mul_le_mul_of_nonneg_left hhi_le hμ0]))
    have hle := hmono ⟨ht0, htL⟩ ⟨htL0R, le_rfl⟩ htL
    have htL_ok := (hlog_iff (cert.tL : ℝ) htL0R).mp (hbox_at (cert.tL : ℝ) le_rfl (by exact_mod_cast htLR))
    exact (hlog_iff t ht0).mpr (hle.trans htL_ok)
  · push Not at htL
    by_cases htR : t ≤ (cert.tR : ℝ)
    · exact hbox_at t htL.le htR
    · push Not at htR
      rcases hRchk with hR1 | hRge
      · exfalso
        have h1 : (cert.tR : ℝ) = 1 := by exact_mod_cast hR1
        linarith
      · have hanti : AntitoneOn g (Set.Icc (cert.tR : ℝ) 1) :=
          antitoneOn_of_deriv_nonpos (convex_Icc _ 1)
            (fun x hx => (hg_deriv x (lt_of_lt_of_le htR0R hx.1)).continuousAt.continuousWithinAt)
            (fun x hx => (hg_deriv x (lt_of_lt_of_le htR0R (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              have hx' := interior_subset hx
              have hx0 : 0 < x := lt_of_lt_of_le htR0R hx'.1
              rw [(hg_deriv x hx0).deriv]
              have hhi_le := hiQuarticR_strictMono.monotoneOn htR0R hx0 hx'.1
              have hRR : (8 : ℝ) ≤ μ * hiQuarticR (cert.tR : ℝ) := by
                dsimp [μ]; rw [← hiQuarticQ_cast]; exact_mod_cast hRge
              exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
                (by linarith [mul_le_mul_of_nonneg_left hhi_le hμ0]))
        have hle := hanti ⟨le_rfl, by exact_mod_cast htR1⟩ ⟨htR.le, ht1⟩ htR.le
        have htR_ok := (hlog_iff (cert.tR : ℝ) htR0R).mp (hbox_at (cert.tR : ℝ) (by exact_mod_cast htLR) le_rfl)
        exact (hlog_iff t ht0).mpr (hle.trans htR_ok)

/-- Zero-`Real.sqrt`, `decide +kernel`-checkable rational bracket certificate for
`M_out(μ) = sup_{u ∈ (0, 1]} (u² / q_quartic(u)ⁿ) exp(-μ w_quartic(u)) ≤ bound` (`n ≥ 8`). -/
structure LagrangeMoutCert where
  mu : ℚ
  tL : ℚ
  tR : ℚ
  kExp : ℕ
  bound : ℚ
  deriving DecidableEq, Repr

/-- Pure-rational unimodal verifier for `M_out(μ) ≤ cert.bound` (`n ≥ 8`).
Uses `g_out'(t) = (1/(t(1+t)))(8 - (n - 8) t - μ * hOutQuartic(t))` (strictly decreasing numerator). -/
def checkLagrangeMoutCert (n : ℕ) (cert : LagrangeMoutCert) : Bool :=
  decide (
    8 ≤ n ∧ 0 ≤ cert.mu ∧ 0 < cert.kExp ∧ 0 < cert.bound ∧
    0 < cert.tL ∧ cert.tL ≤ cert.tR ∧ cert.tR ≤ 1 ∧
    ((n - 8 : ℕ) : ℚ) * cert.tL + cert.mu * hOutQuarticQ cert.tL ≤ 8 ∧
    (cert.tR = 1 ∨ 8 ≤ ((n - 8 : ℕ) : ℚ) * cert.tR + cert.mu * hOutQuarticQ cert.tR) ∧
    cert.tR ^ 8 ≤ cert.bound * (1 + cert.tL) ^ n *
      taylorExpLoQ cert.kExp (cert.mu * rppWQuarticTQ cert.tL))

/-- **Soundness of `checkLagrangeMoutCert` (`lagrangeMout_le_of_cert`):** -/
theorem lagrangeMout_le_of_cert {n : ℕ} {cert : LagrangeMoutCert}
    (hchk : checkLagrangeMoutCert n cert = true) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    (u ^ 2 / (speedWeightQuartic u) ^ n) * Real.exp (-(cert.mu : ℝ) * rppWQuartic u) ≤
      (cert.bound : ℝ) := by
  unfold checkLagrangeMoutCert at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨hn8, hmu0, hkExp, hBpos, htL0, htLR, htR1, hLchk, hRchk, hbox⟩
  set t : ℝ := qdrtPos u
  have ht0 : 0 < t := qdrtPos_pos hu0
  have ht1 : t ≤ 1 := (qdrtPos_mono hu1).trans_eq qdrtPos_one
  have hu2 : u ^ 2 = t ^ 8 := by
    have h4 : t ^ 4 = u := pow_four_qdrtPos hu0.le
    calc u ^ 2 = (t ^ 4) ^ 2 := by rw [h4]
      _ = t ^ 8 := by ring
  rw [hu2, speedWeightQuartic_eq_T_qdrt, rppWQuartic_eq_rppWQuarticT hu0.le]
  set μ : ℝ := (cert.mu : ℝ)
  set B : ℝ := (cert.bound : ℝ)
  have hμ0 : 0 ≤ μ := by dsimp [μ]; exact_mod_cast hmu0
  have hB0 : 0 < B := by dsimp [B]; exact_mod_cast hBpos
  have htL0R : (0 : ℝ) < (cert.tL : ℝ) := by exact_mod_cast htL0
  have htR0R : (0 : ℝ) < (cert.tR : ℝ) := lt_of_lt_of_le htL0R (by exact_mod_cast htLR)
  have hn8_cast : ((n - 8 : ℕ) : ℝ) = (n : ℝ) - 8 := by rw [Nat.cast_sub hn8]; norm_num
  have hn8_nn : (0 : ℝ) ≤ (n : ℝ) - 8 := by rw [← hn8_cast]; exact Nat.cast_nonneg _
  have hbox_at : ∀ x : ℝ, (cert.tL : ℝ) ≤ x → x ≤ (cert.tR : ℝ) →
      (x ^ 8 / (speedWeightQuarticT x) ^ n) * Real.exp (-μ * rppWQuarticT x) ≤ B := by
    intro x hxL hxR
    have hx0 : 0 < x := lt_of_lt_of_le htL0R hxL
    have hw_nn : (0 : ℚ) ≤ cert.mu * rppWQuarticTQ cert.tL := by
      have : (0 : ℚ) ≤ rppWQuarticTQ cert.tL := by
        unfold rppWQuarticTQ speedWeightQuarticTQ; have : (0 : ℚ) ≤ cert.tL := htL0.le; positivity
      exact mul_nonneg hmu0 this
    have htay_le : (taylorExpLoQ cert.kExp (cert.mu * rppWQuarticTQ cert.tL) : ℝ) ≤
        Real.exp (μ * rppWQuarticT (cert.tL : ℝ)) := by
      simpa [μ, Rat.cast_mul, rppWQuarticTQ_cast] using taylorExpLoQ_le_exp hkExp hw_nn
    have hboxR : (cert.tR : ℝ) ^ 8 ≤
        B * (1 + (cert.tL : ℝ)) ^ n *
          (taylorExpLoQ cert.kExp (cert.mu * rppWQuarticTQ cert.tL) : ℝ) := by
      dsimp [B]; exact_mod_cast hbox
    have h1 : (cert.tR : ℝ) ^ 8 ≤
        B * (1 + (cert.tL : ℝ)) ^ n * Real.exp (μ * rppWQuarticT (cert.tL : ℝ)) :=
      hboxR.trans (mul_le_mul_of_nonneg_left htay_le (by positivity))
    have hxpow : x ^ 8 ≤ (cert.tR : ℝ) ^ 8 := pow_le_pow_left₀ hx0.le hxR 8
    have hqpow : (1 + (cert.tL : ℝ)) ^ n ≤ (1 + x) ^ n :=
      pow_le_pow_left₀ (by linarith) (by linarith) n
    have hexp : Real.exp (μ * rppWQuarticT (cert.tL : ℝ)) ≤ Real.exp (μ * rppWQuarticT x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (rppWQuarticT_mono htL0R.le hxL) hμ0)
    have h2 : x ^ 8 ≤ B * (1 + x) ^ n * Real.exp (μ * rppWQuarticT x) :=
      hxpow.trans (h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hqpow hB0.le) hexp
        (Real.exp_pos _).le (by positivity)))
    have hq_pos : 0 < (speedWeightQuarticT x) ^ n := pow_pos (speedWeightQuarticT_pos hx0.le) n
    have h3 : x ^ 8 / (speedWeightQuarticT x) ^ n ≤ B * Real.exp (μ * rppWQuarticT x) := by
      rw [div_le_iff₀ hq_pos]
      unfold speedWeightQuarticT
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-μ * rppWQuarticT x)).le
    have hcancel : B * Real.exp (μ * rppWQuarticT x) * Real.exp (-μ * rppWQuarticT x) = B := by
      rw [mul_assoc, ← Real.exp_add]; simp
    exact h4.trans_eq hcancel
  let g : ℝ → ℝ := fun x => 8 * Real.log x - (n : ℝ) * Real.log (1 + x) - μ * rppWQuarticT x
  have hg_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt g ((1 / (x * (1 + x))) * (8 - ((n : ℝ) - 8) * x - μ * hOutQuarticR x)) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hd1 := (Real.hasDerivAt_log hx.ne').const_mul 8
    have hd2 : HasDerivAt (fun y => (n : ℝ) * Real.log (1 + y)) ((n : ℝ) * (1 + x)⁻¹) x := by
      have hadd : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
      exact ((hadd.log h1x).const_mul (n : ℝ)).congr_deriv (by ring)
    have hd3 := (hasDerivAt_rppWQuarticT hx.le).const_mul μ
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    unfold hOutQuarticR rppWQuarticTDeriv; field_simp [hx.ne', h1x]; ring
  have hlog_iff : ∀ x : ℝ, 0 < x →
      ((x ^ 8 / (speedWeightQuarticT x) ^ n) * Real.exp (-μ * rppWQuarticT x) ≤ B ↔ g x ≤ Real.log B) := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith
    have hL : 0 < (x ^ 8 / (speedWeightQuarticT x) ^ n) * Real.exp (-μ * rppWQuarticT x) :=
      mul_pos (div_pos (pow_pos hx 8) (pow_pos (speedWeightQuarticT_pos hx.le) n)) (Real.exp_pos _)
    rw [← Real.log_le_log_iff hL hB0,
        Real.log_mul (div_pos (pow_pos hx 8) (pow_pos (speedWeightQuarticT_pos hx.le) n)).ne' (Real.exp_pos _).ne',
        Real.log_div (pow_pos hx 8).ne' (pow_pos (speedWeightQuarticT_pos hx.le) n).ne',
        Real.log_pow, Real.log_pow, Real.log_exp]
    dsimp [g]; unfold speedWeightQuarticT; constructor <;> intro h <;> linarith
  by_cases htL : t ≤ (cert.tL : ℝ)
  · have hmono : MonotoneOn g (Set.Ioc 0 (cert.tL : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ioc 0 _)
        (fun x hx => (hg_deriv x hx.1).continuousAt.continuousWithinAt)
        (fun x hx => (hg_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hx' := interior_subset hx
          rw [(hg_deriv x hx'.1).deriv]
          have h1 : ((n : ℝ) - 8) * x ≤ ((n : ℝ) - 8) * (cert.tL : ℝ) :=
            mul_le_mul_of_nonneg_left hx'.2 hn8_nn
          have h2 : μ * hOutQuarticR x ≤ μ * hOutQuarticR (cert.tL : ℝ) :=
            mul_le_mul_of_nonneg_left (hOutQuarticR_strictMono.monotoneOn hx'.1 htL0R hx'.2) hμ0
          have hLR : ((n : ℝ) - 8) * (cert.tL : ℝ) + μ * hOutQuarticR (cert.tL : ℝ) ≤ 8 := by
            dsimp [μ]; rw [← hn8_cast, ← hOutQuarticQ_cast]; exact_mod_cast hLchk
          exact mul_nonneg (by have := hx'.1; positivity) (by linarith))
    have hle := hmono ⟨ht0, htL⟩ ⟨htL0R, le_rfl⟩ htL
    have htL_ok := (hlog_iff (cert.tL : ℝ) htL0R).mp (hbox_at (cert.tL : ℝ) le_rfl (by exact_mod_cast htLR))
    exact (hlog_iff t ht0).mpr (hle.trans htL_ok)
  · push Not at htL
    by_cases htR : t ≤ (cert.tR : ℝ)
    · exact hbox_at t htL.le htR
    · push Not at htR
      rcases hRchk with hR1 | hRge
      · exfalso
        have h1 : (cert.tR : ℝ) = 1 := by exact_mod_cast hR1
        linarith
      · have hanti : AntitoneOn g (Set.Icc (cert.tR : ℝ) 1) :=
          antitoneOn_of_deriv_nonpos (convex_Icc _ 1)
            (fun x hx => (hg_deriv x (lt_of_lt_of_le htR0R hx.1)).continuousAt.continuousWithinAt)
            (fun x hx => (hg_deriv x (lt_of_lt_of_le htR0R (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              have hx' := interior_subset hx
              have hx0 : 0 < x := lt_of_lt_of_le htR0R hx'.1
              rw [(hg_deriv x hx0).deriv]
              have h1 : ((n : ℝ) - 8) * (cert.tR : ℝ) ≤ ((n : ℝ) - 8) * x :=
                mul_le_mul_of_nonneg_left hx'.1 hn8_nn
              have h2 : μ * hOutQuarticR (cert.tR : ℝ) ≤ μ * hOutQuarticR x :=
                mul_le_mul_of_nonneg_left (hOutQuarticR_strictMono.monotoneOn htR0R hx0 hx'.1) hμ0
              have hRR : (8 : ℝ) ≤ ((n : ℝ) - 8) * (cert.tR : ℝ) + μ * hOutQuarticR (cert.tR : ℝ) := by
                dsimp [μ]; rw [← hn8_cast, ← hOutQuarticQ_cast]; exact_mod_cast hRge
              exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
        have hle := hanti ⟨le_rfl, by exact_mod_cast htR1⟩ ⟨htR.le, ht1⟩ htR.le
        have htR_ok := (hlog_iff (cert.tR : ℝ) htR0R).mp (hbox_at (cert.tR : ℝ) (by exact_mod_cast htLR) le_rfl)
        exact (hlog_iff t ht0).mpr (hle.trans htR_ok)

/-- Pure-rational upper-bound checker for `exp(x) / W^m ≤ cap` (zero `Real.sqrt`). -/
def checkExpDivPowQ (kExp m : ℕ) (x W cap : ℚ) : Bool :=
  if x ≤ 0 then
    decide (0 < kExp ∧ 0 < W ∧ 0 < cap ∧ 1 ≤ cap * W ^ m * taylorExpLoQ kExp (-x))
  else
    let step := taylorExpNegLoStepQ (x / (kExp : ℚ))
    decide (0 < kExp ∧ 0 < W ∧ 0 < cap ∧ 0 < step ∧ 1 ≤ cap * W ^ m * step ^ kExp)

/-- Soundness of `checkExpDivPowQ`: `exp(x) / W^m ≤ cap`. -/
theorem exp_div_pow_le_of_checkExpDivPowQ {kExp m : ℕ} {x W cap : ℚ}
    (hchk : checkExpDivPowQ kExp m x W cap = true) :
    Real.exp (x : ℝ) / (W : ℝ) ^ m ≤ (cap : ℝ) := by
  unfold checkExpDivPowQ at hchk
  split_ifs at hchk with hx
  · simp only [decide_eq_true_eq] at hchk
    rcases hchk with ⟨hk, hW, hcap, hineq⟩
    have hWR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
    have hcapR : (0 : ℝ) < (cap : ℝ) := by exact_mod_cast hcap
    have htay := taylorExpLoQ_le_exp hk (neg_nonneg.mpr hx)
    have h1 : (1 : ℝ) ≤ (cap : ℝ) * (W : ℝ) ^ m * (taylorExpLoQ kExp (-x) : ℝ) := by
      exact_mod_cast hineq
    have h2 : (1 : ℝ) ≤ (cap : ℝ) * (W : ℝ) ^ m * Real.exp (-(x : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_left (by simpa using htay) (by positivity))
    rw [div_le_iff₀ (pow_pos hWR m)]
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (x : ℝ)).le
    have hcancel : (cap : ℝ) * (W : ℝ) ^ m * Real.exp (-(x : ℝ)) * Real.exp (x : ℝ) =
        (cap : ℝ) * (W : ℝ) ^ m := by
      rw [mul_assoc, ← Real.exp_add]; simp
    simpa [one_mul, hcancel] using h3
  · simp only [decide_eq_true_eq] at hchk
    rcases hchk with ⟨hk, hW, hcap, hstep_pos, hineq⟩
    have hx_pos : (0 : ℚ) < x := lt_of_not_ge hx
    have hWR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
    have hcapR : (0 : ℝ) < (cap : ℝ) := by exact_mod_cast hcap
    have htay := taylorExpNegLo_pow_le_exp_neg hk hx_pos.le hstep_pos
    have h1 : (1 : ℝ) ≤ (cap : ℝ) * (W : ℝ) ^ m *
        ((taylorExpNegLoStepQ (x / (kExp : ℚ)) : ℝ)) ^ kExp := by
      exact_mod_cast hineq
    have h2 : (1 : ℝ) ≤ (cap : ℝ) * (W : ℝ) ^ m * Real.exp (-(x : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_left htay (by positivity))
    rw [div_le_iff₀ (pow_pos hWR m)]
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (x : ℝ)).le
    have hcancel : (cap : ℝ) * (W : ℝ) ^ m * Real.exp (-(x : ℝ)) * Real.exp (x : ℝ) =
        (cap : ℝ) * (W : ℝ) ^ m := by
      rw [mul_assoc, ← Real.exp_add]; simp
    simpa [one_mul, hcancel] using h3

/-- Pure-rational certificate for the endpoint maximum
`max (exp(μ (α W_lo - β)) / W_lo^m) (exp(μ (α W_hi - β)) / W_hi^m) ≤ bound`. -/
structure ExpEndpointCert where
  kLo : ℕ
  kHi : ℕ
  bound : ℚ
  deriving DecidableEq, Repr

def checkExpEndpointCert (m : ℕ) (mu alpha beta W_lo W_hi : ℚ) (cert : ExpEndpointCert) : Bool :=
  checkExpDivPowQ cert.kLo m (mu * (alpha * W_lo - beta)) W_lo cert.bound &&
  checkExpDivPowQ cert.kHi m (mu * (alpha * W_hi - beta)) W_hi cert.bound

theorem exp_linear_div_pow_le_of_cert {m : ℕ} {mu alpha beta W_lo W_hi : ℚ}
    {cert : ExpEndpointCert}
    (hchk : checkExpEndpointCert m mu alpha beta W_lo W_hi cert = true) :
    max (Real.exp ((mu : ℝ) * ((alpha : ℝ) * (W_lo : ℝ) - (beta : ℝ))) / (W_lo : ℝ) ^ m)
        (Real.exp ((mu : ℝ) * ((alpha : ℝ) * (W_hi : ℝ) - (beta : ℝ))) / (W_hi : ℝ) ^ m) ≤
      (cert.bound : ℝ) := by
  unfold checkExpEndpointCert at hchk
  rw [Bool.and_eq_true] at hchk
  refine max_le ?_ ?_
  · simpa [Rat.cast_mul, Rat.cast_sub] using exp_div_pow_le_of_checkExpDivPowQ hchk.1
  · simpa [Rat.cast_mul, Rat.cast_sub] using exp_div_pow_le_of_checkExpDivPowQ hchk.2

/-- Complete pure-rational certificate for a single `(r_C, r_E)` split of Stage-2 `Lagrange-(C, E')`. -/
structure Stage2LagrangeSplitCert where
  minC : LagrangeMinCert
  moutC : LagrangeMoutCert
  endC : ExpEndpointCert
  minE : LagrangeMinCert
  moutE : LagrangeMoutCert
  endE : ExpEndpointCert
  deriving DecidableEq, Repr

/-- Pure-rational `decide +kernel` verifier for a Stage-2 `Lagrange-(C, E')` split bound
`Π(u; J, C) ≤ bound`. -/
def checkStage2LagrangeSplitCert (n k r_C r_E : ℕ) (isSharp : Bool)
    (W_lo W_hi rho_hi bound : ℚ) (cert : Stage2LagrangeSplitCert) : Bool :=
  let e : ℕ := n - k
  let cPart : ℚ := cert.endC.bound * cert.minC.bound ^ r_C * cert.moutC.bound ^ (k - r_C)
  let ePart : ℚ :=
    if isSharp then
      let bIn : ℚ :=
        if 1 ≤ r_E then cert.endE.bound * cert.minE.bound ^ (r_E - 1) * cert.moutE.bound ^ (e - r_E)
        else 0
      let bOut : ℚ :=
        if r_E ≤ e - 1 then
          (1 / 2 : ℚ) ^ n * cert.endE.bound * cert.minE.bound ^ r_E * cert.moutE.bound ^ (e - 1 - r_E)
        else 0
      max bIn bOut
    else
      cert.endE.bound * cert.minE.bound ^ r_E * cert.moutE.bound ^ (e - r_E)
  decide (k ≤ n ∧ 0 < W_lo ∧ W_lo ≤ W_hi ∧
    cert.minC.mu = cert.moutC.mu ∧ cert.minE.mu = cert.moutE.mu ∧
    (!isSharp ∨ rho_hi < 1 / (2 * W_hi)) ∧
    cPart * ePart ≤ bound) &&
  checkLagrangeMinCert cert.minC &&
  checkLagrangeMoutCert n cert.moutC &&
  checkExpEndpointCert k cert.minC.mu rho_hi 0 W_lo W_hi cert.endC &&
  checkLagrangeMinCert cert.minE &&
  checkLagrangeMoutCert n cert.moutE &&
  checkExpEndpointCert e cert.minE.mu 1 (if isSharp then 1 / 2 else 0) W_lo W_hi cert.endE

/-- **End-to-End Soundness of Pure-Rational Stage-2 `Lagrange-(C, E')` Split Certificate
(`stage2_lagrange_of_split_cert`):** -/
theorem stage2_lagrange_of_split_cert {n k r_C r_E : ℕ} {isSharp : Bool}
    {W_lo W_hi rho_hi bound : ℚ} {cert : Stage2LagrangeSplitCert}
    (hchk : checkStage2LagrangeSplitCert n k r_C r_E isSharp W_lo W_hi rho_hi bound cert = true)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (k₀ : Fin n) (hk₀ : u k₀ = 1)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic u) (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    (C J : Finset (Fin n)) (hk_eq : C.card = k)
    (hrC_eq : (J ∩ C).card = r_C) (hrE_eq : (J ∩ Cᶜ).card = r_E)
    (hρ_le : classWeightShareQuartic u C ≤ (rho_hi : ℝ)) :
    let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
    let W : ℝ := totalWQuartic u
    (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) ≤
      (bound : ℝ) := by
  unfold checkStage2LagrangeSplitCert at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hkn, hWloQ, hWleQ, hmuC_eq, hmuE_eq, hsharpCond, hprod_le⟩,
    hMinC_ok⟩, hMoutC_ok⟩, hEndC_ok⟩, hMinE_ok⟩, hMoutE_ok⟩, hEndE_ok⟩
  have hWloR : (0 : ℝ) < (W_lo : ℝ) := by exact_mod_cast hWloQ
  have hμC0 : (0 : ℝ) ≤ (cert.minC.mu : ℝ) := by
    unfold checkLagrangeMinCert at hMinC_ok; simp only [decide_eq_true_eq] at hMinC_ok
    exact_mod_cast hMinC_ok.1
  have hμE0 : (0 : ℝ) ≤ (cert.minE.mu : ℝ) := by
    unfold checkLagrangeMinCert at hMinE_ok; simp only [decide_eq_true_eq] at hMinE_ok
    exact_mod_cast hMinE_ok.1
  have hMinC_nn : (0 : ℝ) ≤ (cert.minC.bound : ℝ) := by
    unfold checkLagrangeMinCert at hMinC_ok; simp only [decide_eq_true_eq] at hMinC_ok
    exact_mod_cast hMinC_ok.2.2.1.le
  have hMoutC_nn : (0 : ℝ) ≤ (cert.moutC.bound : ℝ) := by
    unfold checkLagrangeMoutCert at hMoutC_ok; simp only [decide_eq_true_eq] at hMoutC_ok
    exact_mod_cast hMoutC_ok.2.2.2.1.le
  have hMinE_nn : (0 : ℝ) ≤ (cert.minE.bound : ℝ) := by
    unfold checkLagrangeMinCert at hMinE_ok; simp only [decide_eq_true_eq] at hMinE_ok
    exact_mod_cast hMinE_ok.2.2.1.le
  have hMoutE_nn : (0 : ℝ) ≤ (cert.moutE.bound : ℝ) := by
    unfold checkLagrangeMoutCert at hMoutE_ok; simp only [decide_eq_true_eq] at hMoutE_ok
    exact_mod_cast hMoutE_ok.2.2.2.1.le
  have hMinC : ∀ x : ℝ, 0 < x → x ≤ 1 →
      x ^ 2 * Real.exp (-(cert.minC.mu : ℝ) * rppWQuartic x) ≤ (cert.minC.bound : ℝ) :=
    fun _ hx0 hx1 => lagrangeMin_le_of_cert hMinC_ok hx0 hx1
  have hMoutC : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (x ^ 2 / (speedWeightQuartic x) ^ n) * Real.exp (-(cert.minC.mu : ℝ) * rppWQuartic x) ≤
        (cert.moutC.bound : ℝ) :=
    fun _ hx0 hx1 => by rw [hmuC_eq]; exact lagrangeMout_le_of_cert hMoutC_ok hx0 hx1
  have hMinE : ∀ x : ℝ, 0 < x → x ≤ 1 →
      x ^ 2 * Real.exp (-(cert.minE.mu : ℝ) * rppWQuartic x) ≤ (cert.minE.bound : ℝ) :=
    fun _ hx0 hx1 => lagrangeMin_le_of_cert hMinE_ok hx0 hx1
  have hMoutE : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (x ^ 2 / (speedWeightQuartic x) ^ n) * Real.exp (-(cert.minE.mu : ℝ) * rppWQuartic x) ≤
        (cert.moutE.bound : ℝ) :=
    fun _ hx0 hx1 => by rw [hmuE_eq]; exact lagrangeMout_le_of_cert hMoutE_ok hx0 hx1
  have hEndC : max (Real.exp ((cert.minC.mu : ℝ) * ((rho_hi : ℝ) * (W_lo : ℝ))) / (W_lo : ℝ) ^ k)
      (Real.exp ((cert.minC.mu : ℝ) * ((rho_hi : ℝ) * (W_hi : ℝ))) / (W_hi : ℝ) ^ k) ≤
      (cert.endC.bound : ℝ) := by
    simpa [sub_zero] using exp_linear_div_pow_le_of_cert hEndC_ok
  have hEndC_nn : (0 : ℝ) ≤ (cert.endC.bound : ℝ) := by
    have h0 : 0 ≤ Real.exp ((cert.minC.mu : ℝ) * ((rho_hi : ℝ) * (W_lo : ℝ))) / (W_lo : ℝ) ^ k :=
      div_nonneg (Real.exp_pos _).le (pow_pos hWloR k).le
    exact (h0.trans (le_max_left _ _)).trans hEndC
  have hC_step :
      max (Real.exp ((cert.minC.mu : ℝ) * ((rho_hi : ℝ) * (W_lo : ℝ))) / (W_lo : ℝ) ^ k)
          (Real.exp ((cert.minC.mu : ℝ) * ((rho_hi : ℝ) * (W_hi : ℝ))) / (W_hi : ℝ) ^ k) *
        (cert.minC.bound : ℝ) ^ r_C * (cert.moutC.bound : ℝ) ^ (k - r_C) ≤
      (cert.endC.bound : ℝ) * (cert.minC.bound : ℝ) ^ r_C * (cert.moutC.bound : ℝ) ^ (k - r_C) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hEndC (pow_nonneg hMinC_nn _))
      (pow_nonneg hMoutC_nn _)
  cases isSharp
  · simp only [Bool.false_eq_true, ↓reduceIte] at hprod_le hEndE_ok
    have hEndE : max (Real.exp ((cert.minE.mu : ℝ) * (W_lo : ℝ)) / (W_lo : ℝ) ^ (n - k))
        (Real.exp ((cert.minE.mu : ℝ) * (W_hi : ℝ)) / (W_hi : ℝ) ^ (n - k)) ≤
        (cert.endE.bound : ℝ) := by
      simpa [one_mul, sub_zero] using exp_linear_div_pow_le_of_cert hEndE_ok
    have hmain := stage2_lagrange_general_quartic hu hWloR hW_lo hW_hi C J hk_eq hkn hρ_le
      hμC0 hMinC_nn hMoutC_nn hMinC hMoutC hμE0 hMinE_nn hMoutE_nn hMinE hMoutE
    rw [hrC_eq, hrE_eq] at hmain
    have hE_step :
        max (Real.exp ((cert.minE.mu : ℝ) * (W_lo : ℝ)) / (W_lo : ℝ) ^ (n - k))
            (Real.exp ((cert.minE.mu : ℝ) * (W_hi : ℝ)) / (W_hi : ℝ) ^ (n - k)) *
          (cert.minE.bound : ℝ) ^ r_E * (cert.moutE.bound : ℝ) ^ (n - k - r_E) ≤
        (cert.endE.bound : ℝ) * (cert.minE.bound : ℝ) ^ r_E * (cert.moutE.bound : ℝ) ^ (n - k - r_E) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hEndE (pow_nonneg hMinE_nn _))
        (pow_nonneg hMoutE_nn _)
    have hE_nn : 0 ≤ max (Real.exp ((cert.minE.mu : ℝ) * (W_lo : ℝ)) / (W_lo : ℝ) ^ (n - k))
        (Real.exp ((cert.minE.mu : ℝ) * (W_hi : ℝ)) / (W_hi : ℝ) ^ (n - k)) *
        (cert.minE.bound : ℝ) ^ r_E * (cert.moutE.bound : ℝ) ^ (n - k - r_E) := by
      have h0 : 0 ≤ Real.exp ((cert.minE.mu : ℝ) * (W_lo : ℝ)) / (W_lo : ℝ) ^ (n - k) :=
        div_nonneg (Real.exp_pos _).le (pow_pos hWloR _).le
      exact mul_nonneg (mul_nonneg (h0.trans (le_max_left _ _)) (pow_nonneg hMinE_nn _)) (pow_nonneg hMoutE_nn _)
    have hprodR :
        ((cert.endC.bound : ℝ) * (cert.minC.bound : ℝ) ^ r_C * (cert.moutC.bound : ℝ) ^ (k - r_C)) *
        ((cert.endE.bound : ℝ) * (cert.minE.bound : ℝ) ^ r_E * (cert.moutE.bound : ℝ) ^ (n - k - r_E)) ≤
        (bound : ℝ) := by
      exact_mod_cast hprod_le
    exact hmain.trans ((mul_le_mul hC_step hE_step hE_nn
      (mul_nonneg (mul_nonneg hEndC_nn (pow_nonneg hMinC_nn _)) (pow_nonneg hMoutC_nn _))).trans hprodR)
  · simp only [Bool.not_true, Bool.false_eq_true, false_or, ↓reduceIte] at hsharpCond hprod_le hEndE_ok
    have hρ_lt_w : (rho_hi : ℝ) < (1 / 2 : ℝ) / (W_hi : ℝ) := by
      have hcast : (rho_hi : ℝ) < ((1 / (2 * W_hi) : ℚ) : ℝ) := by exact_mod_cast hsharpCond
      have hWhiR : (0 : ℝ) < (W_hi : ℝ) := lt_of_lt_of_le hWloR (by exact_mod_cast hWleQ)
      rw [show ((1 / (2 * W_hi) : ℚ) : ℝ) = (1 / 2 : ℝ) / (W_hi : ℝ) by push_cast; field_simp [hWhiR.ne']] at hcast
      exact hcast
    have hEndE :
        max (Real.exp ((cert.minE.mu : ℝ) * ((W_lo : ℝ) - 1 / 2)) / (W_lo : ℝ) ^ (n - k))
            (Real.exp ((cert.minE.mu : ℝ) * ((W_hi : ℝ) - 1 / 2)) / (W_hi : ℝ) ^ (n - k)) ≤
        (cert.endE.bound : ℝ) := by
      simpa [one_mul] using exp_linear_div_pow_le_of_cert hEndE_ok
    have hmain := stage2_lagrange_sharp_quartic hu k₀ hk₀ hWloR hW_lo hW_hi C J hk_eq hkn hρ_le hρ_lt_w
      hμC0 hMinC_nn hMoutC_nn hMinC hMoutC hμE0 hMinE_nn hMoutE_nn hMinE hMoutE
    rw [hrC_eq, hrE_eq] at hmain
    have hCc_card : Cᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hk_eq]
    have hk0_not_C : k₀ ∉ C := by
      intro hk0C
      have hW_pos : 0 < totalWQuartic u := lt_of_lt_of_le hWloR hW_lo
      have hwk0 : (1 / 2 : ℝ) ≤ ∑ i ∈ C, rppWQuartic (u i) := by
        have := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0C
        simpa [hk₀, rppWQuartic_one] using this
      have hshare : (1 / 2 : ℝ) / (W_hi : ℝ) ≤ classWeightShareQuartic u C := by
        unfold classWeightShareQuartic
        exact (div_le_div_of_nonneg_left (by norm_num) hW_pos hW_hi).trans
          (div_le_div_of_nonneg_right hwk0 hW_pos.le)
      linarith
    have hk0_Cc : k₀ ∈ Cᶜ := Finset.mem_compl.mpr hk0_not_C
    have hEndE_nn : 0 ≤ max (Real.exp ((cert.minE.mu : ℝ) * ((W_lo : ℝ) - 1 / 2)) / (W_lo : ℝ) ^ (n - k))
        (Real.exp ((cert.minE.mu : ℝ) * ((W_hi : ℝ) - 1 / 2)) / (W_hi : ℝ) ^ (n - k)) := by
      have h0 : 0 ≤ Real.exp ((cert.minE.mu : ℝ) * ((W_lo : ℝ) - 1 / 2)) / (W_lo : ℝ) ^ (n - k) :=
        div_nonneg (Real.exp_pos _).le (pow_pos hWloR _).le
      exact h0.trans (le_max_left _ _)
    set bInQ : ℚ :=
      if 1 ≤ r_E then cert.endE.bound * cert.minE.bound ^ (r_E - 1) * cert.moutE.bound ^ (n - k - r_E)
      else 0
    set bOutQ : ℚ :=
      if r_E ≤ n - k - 1 then
        (1 / 2 : ℚ) ^ n * cert.endE.bound * cert.minE.bound ^ r_E * cert.moutE.bound ^ (n - k - 1 - r_E)
      else 0
    have hprodR :
        ((cert.endC.bound : ℝ) * (cert.minC.bound : ℝ) ^ r_C * (cert.moutC.bound : ℝ) ^ (k - r_C)) *
        max (bInQ : ℝ) (bOutQ : ℝ) ≤ (bound : ℝ) := by
      have hcast : ((cert.endC.bound * cert.minC.bound ^ r_C * cert.moutC.bound ^ (k - r_C) *
          max bInQ bOutQ : ℚ) : ℝ) ≤ (bound : ℝ) := by exact_mod_cast hprod_le
      simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_max] using hcast
    by_cases hk0J : k₀ ∈ J
    · simp only [hk0J, ↓reduceIte] at hmain
      have hrE1 : 1 ≤ r_E := by
        rw [← hrE_eq]; exact Finset.card_pos.mpr ⟨k₀, Finset.mem_inter.mpr ⟨hk0J, hk0_Cc⟩⟩
      have hbIn_eq : (bInQ : ℝ) =
          (cert.endE.bound : ℝ) * (cert.minE.bound : ℝ) ^ (r_E - 1) * (cert.moutE.bound : ℝ) ^ (n - k - r_E) := by
        dsimp [bInQ]; simp only [hrE1, ↓reduceIte]; push_cast; rfl
      have hE_step :
          max (Real.exp ((cert.minE.mu : ℝ) * ((W_lo : ℝ) - 1 / 2)) / (W_lo : ℝ) ^ (n - k))
              (Real.exp ((cert.minE.mu : ℝ) * ((W_hi : ℝ) - 1 / 2)) / (W_hi : ℝ) ^ (n - k)) *
            (cert.minE.bound : ℝ) ^ (r_E - 1) * (cert.moutE.bound : ℝ) ^ (n - k - r_E) ≤
          max (bInQ : ℝ) (bOutQ : ℝ) := by
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hEndE (pow_nonneg hMinE_nn _))
          (pow_nonneg hMoutE_nn _)).trans ?_
        rw [← hbIn_eq]; exact le_max_left _ _
      exact hmain.trans ((mul_le_mul hC_step hE_step
        (mul_nonneg (mul_nonneg hEndE_nn (pow_nonneg hMinE_nn _)) (pow_nonneg hMoutE_nn _))
        (mul_nonneg (mul_nonneg hEndC_nn (pow_nonneg hMinC_nn _)) (pow_nonneg hMoutC_nn _))).trans hprodR)
    · simp only [hk0J, ↓reduceIte] at hmain
      have hrE_le : r_E ≤ n - k - 1 := by
        have hsub : J ∩ Cᶜ ⊆ Cᶜ.erase k₀ := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => hk0J (h ▸ (Finset.mem_inter.mp hx).1), (Finset.mem_inter.mp hx).2⟩
        have hcard := Finset.card_le_card hsub
        rw [hrE_eq, Finset.card_erase_of_mem hk0_Cc, hCc_card] at hcard; exact hcard
      have hbOut_eq : (bOutQ : ℝ) =
          (1 / 2 : ℝ) ^ n * (cert.endE.bound : ℝ) * (cert.minE.bound : ℝ) ^ r_E *
            (cert.moutE.bound : ℝ) ^ (n - k - 1 - r_E) := by
        dsimp [bOutQ]; simp only [hrE_le, ↓reduceIte]; push_cast; rfl
      have hE_step :
          (1 / 2 : ℝ) ^ n *
            max (Real.exp ((cert.minE.mu : ℝ) * ((W_lo : ℝ) - 1 / 2)) / (W_lo : ℝ) ^ (n - k))
                (Real.exp ((cert.minE.mu : ℝ) * ((W_hi : ℝ) - 1 / 2)) / (W_hi : ℝ) ^ (n - k)) *
            (cert.minE.bound : ℝ) ^ r_E * (cert.moutE.bound : ℝ) ^ (n - k - 1 - r_E) ≤
          max (bInQ : ℝ) (bOutQ : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hEndE (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n))
            (pow_nonneg hMinE_nn r_E))
          (pow_nonneg hMoutE_nn (n - k - 1 - r_E))
        exact h1.trans (by rw [← hbOut_eq]; exact le_max_right _ _)
      exact hmain.trans ((mul_le_mul hC_step hE_step
        (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hEndE_nn) (pow_nonneg hMinE_nn _))
          (pow_nonneg hMoutE_nn _))
        (mul_nonneg (mul_nonneg hEndC_nn (pow_nonneg hMinC_nn _)) (pow_nonneg hMoutC_nn _))).trans hprodR)

/-- `decide +kernel` smoke test: certifies `M_in(16)` and `M_out(16)` (`n = 17`) with pure rationals. -/
theorem smoke_checkLagrangeMinCert_ok :
    checkLagrangeMinCert ⟨16, (76 : ℚ) / 100, (77 : ℚ) / 100, 8, (1 : ℚ) / 20⟩ = true := by
  decide +kernel

theorem smoke_checkLagrangeMoutCert_ok :
    checkLagrangeMoutCert 17 ⟨16, (61 : ℚ) / 100, (62 : ℚ) / 100, 8, (1 : ℚ) / 100000⟩ = true := by
  decide +kernel

end Stage2LagrangeQuartic

/-! ## §4  Inductive Subset-GCD `Dmax` (§5.1) & Kernel-Checked Tables (`n = 11..20`) -/

section SubsetGcdDmax

/-- Bad-shift count upper bound `g * ⌊(2 (d / g) + n) / (n + 1)⌋` for divisor `g ∣ d`. -/
def badShiftNat (n d g : ℕ) : ℕ :=
  g * ((2 * (d / g) + n) / (n + 1))

/-- List GCD (`listGcd [] = 0`, `listGcd (x :: xs) = Nat.gcd x (listGcd xs)`). -/
def listGcd : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.gcd x (listGcd xs)

private theorem listGcd_dvd_of_mem {x : ℕ} : ∀ {xs : List ℕ}, x ∈ xs → listGcd xs ∣ x := by
  intro xs hx
  induction xs with
  | nil => cases hx
  | cons a tl ih =>
    simp only [listGcd]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.gcd_dvd_left _ (listGcd tl)
    · exact (Nat.gcd_dvd_right _ (listGcd tl)).trans (ih hmem)

private theorem listGcd_perm {xs₁ xs₂ : List ℕ} (h : xs₁.Perm xs₂) :
    listGcd xs₁ = listGcd xs₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [listGcd, ih]
  | swap x y tl =>
    simp only [listGcd]
    rw [← Nat.gcd_assoc, Nat.gcd_comm y x, Nat.gcd_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem exists_sublist_perm_of_perm {α : Type*} {xs₁ xs₂ : List α} (h : xs₁.Perm xs₂) :
    ∀ {sub₂ : List α}, sub₂.Sublist xs₂ → ∃ sub₁ : List α, sub₁.Sublist xs₁ ∧ sub₁.Perm sub₂ := by
  induction h with
  | nil =>
    intro sub₂ hsub
    cases hsub
    exact ⟨[], List.Sublist.slnil, List.Perm.nil⟩
  | cons x _ ih =>
    intro sub₂ hsub
    cases hsub with
    | cons _ hsub' =>
      rcases ih hsub' with ⟨sub₁, h1, hp⟩
      exact ⟨sub₁, List.Sublist.cons x h1, hp⟩
    | cons_cons _ hsub' =>
      rcases ih hsub' with ⟨sub₁, h1, hp⟩
      exact ⟨x :: sub₁, List.Sublist.cons_cons x h1, List.Perm.cons x hp⟩
  | swap x y tl =>
    intro sub₂ hsub
    cases hsub with
    | cons _ h1 =>
      cases h1 with
      | cons _ h2 => exact ⟨sub₂, List.Sublist.cons y (List.Sublist.cons x h2), List.Perm.refl _⟩
      | cons_cons _ h2 =>
        rename_i l'
        exact ⟨y :: l', List.Sublist.cons_cons y (List.Sublist.cons x h2), List.Perm.refl _⟩
    | cons_cons _ h1 =>
      rename_i l'
      cases h1 with
      | cons _ h2 =>
        exact ⟨x :: l', List.Sublist.cons y (List.Sublist.cons_cons x h2), List.Perm.refl _⟩
      | cons_cons _ h2 =>
        rename_i l''
        exact ⟨y :: x :: l'', List.Sublist.cons_cons y (List.Sublist.cons_cons x h2), List.Perm.swap x y l''⟩
  | trans _ _ ih1 ih2 =>
    intro sub₃ hsub₃
    rcases ih2 hsub₃ with ⟨sub₂, hsub₂, hp₂⟩
    rcases ih1 hsub₂ with ⟨sub₁, hsub₁, hp₁⟩
    exact ⟨sub₁, hsub₁, hp₁.trans hp₂⟩

/-- Mathematical subset-GCD invariant on a list `xs` of divisors: every nonempty sublist `sub`
of `xs` satisfies `listGcd sub ≤ prevCaps.getD (e - sub.length) 1`. -/
def SubsetGcdProp (prevCaps : List ℕ) (e : ℕ) (xs : List ℕ) : Prop :=
  ∀ sub : List ℕ, sub.Sublist xs → sub ≠ [] → listGcd sub ≤ prevCaps.getD (e - sub.length) 1

private theorem subsetGcdProp_perm {prevCaps : List ℕ} {e : ℕ} {xs₁ xs₂ : List ℕ}
    (hp : xs₁.Perm xs₂) (h1 : SubsetGcdProp prevCaps e xs₁) :
    SubsetGcdProp prevCaps e xs₂ := by
  intro sub₂ hsub₂ hne₂
  rcases exists_sublist_perm_of_perm hp hsub₂ with ⟨sub₁, hsub₁, hpsub⟩
  have hne₁ : sub₁ ≠ [] := by
    intro hempty; subst hempty
    exact hne₂ (List.Perm.nil_eq hpsub).symm
  have hlen : sub₁.length = sub₂.length := hpsub.length_eq
  rw [← listGcd_perm hpsub, ← hlen]
  exact h1 sub₁ hsub₁ hne₁

/-- Zero-allocation executable verifier checking `SubsetGcdProp prevCaps e xs` over all
`2^|xs| - 1` nonempty sublists of `xs`. -/
def allSublistsOk (prevCaps : List ℕ) (e : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], curLen, curGcd =>
    if curLen == 0 then true
    else decide (curGcd ≤ prevCaps.getD (e - curLen) 1)
  | x :: rest, curLen, curGcd =>
    allSublistsOk prevCaps e rest (curLen + 1) (Nat.gcd x curGcd) &&
    allSublistsOk prevCaps e rest curLen curGcd

private theorem allSublistsOk_eq_true_of_prop (prevCaps : List ℕ) (e : ℕ) :
    ∀ (xs : List ℕ) (curLen curGcd : ℕ),
      (∀ sub : List ℕ, sub.Sublist xs → 0 < sub.length + curLen →
        Nat.gcd (listGcd sub) curGcd ≤ prevCaps.getD (e - (sub.length + curLen)) 1) →
      allSublistsOk prevCaps e xs curLen curGcd = true := by
  intro xs
  induction xs with
  | nil =>
    intro curLen curGcd hprop
    unfold allSublistsOk
    cases curLen with
    | zero => rfl
    | succ k =>
      simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, decide_eq_true_eq]
      have h := hprop [] List.Sublist.slnil (by simp)
      simpa [listGcd] using h
  | cons x rest ih =>
    intro curLen curGcd hprop
    unfold allSublistsOk
    rw [Bool.and_eq_true]
    constructor
    · refine ih (curLen + 1) (Nat.gcd x curGcd) fun sub hsub hpos => ?_
      have h := hprop (x :: sub) (List.Sublist.cons_cons x hsub) (by simp)
      have hgcd : Nat.gcd (listGcd sub) (Nat.gcd x curGcd) = Nat.gcd (listGcd (x :: sub)) curGcd := by
        simp only [listGcd]
        rw [← Nat.gcd_assoc, Nat.gcd_comm (listGcd sub) x, Nat.gcd_assoc]
      have hlen : sub.length + (curLen + 1) = (x :: sub).length + curLen := by simp; omega
      rw [hgcd, hlen]
      exact h
    · refine ih curLen curGcd fun sub hsub hpos => ?_
      exact hprop sub (List.Sublist.cons x hsub) hpos

private theorem allSublistsOk_zero_of_prop {prevCaps : List ℕ} {e : ℕ} {xs : List ℕ}
    (h : SubsetGcdProp prevCaps e xs) :
    allSublistsOk prevCaps e xs 0 0 = true := by
  refine allSublistsOk_eq_true_of_prop prevCaps e xs 0 0 fun sub hsub hpos => ?_
  have hne : sub ≠ [] := by intro he; subst he; simp at hpos
  simpa using h sub hsub hne

/-- Insert `(g, b)` into a list sorted descending by `.2`. -/
def insertDescBySnd (p : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [p]
  | q :: qs => if q.2 ≤ p.2 then p :: q :: qs else q :: insertDescBySnd p qs

private theorem mem_insertDescBySnd {p x : ℕ × ℕ} :
    ∀ {qs : List (ℕ × ℕ)}, x ∈ insertDescBySnd p qs ↔ x = p ∨ x ∈ qs := by
  intro qs
  induction qs with
  | nil => simp [insertDescBySnd]
  | cons q tl ih =>
    unfold insertDescBySnd
    split_ifs
    · simp
    · simp only [List.mem_cons, ih]; tauto

private theorem pairwise_insertDescBySnd (p : ℕ × ℕ) :
    ∀ {qs : List (ℕ × ℕ)},
      qs.Pairwise (fun a b => b.2 ≤ a.2) →
      (insertDescBySnd p qs).Pairwise (fun a b => b.2 ≤ a.2) := by
  intro qs hpw
  induction qs with
  | nil => simp [insertDescBySnd]
  | cons q tl ih =>
    unfold insertDescBySnd
    rw [List.pairwise_cons] at hpw
    split_ifs with hle
    · rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr hpw⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact hle
      · exact (hpw.1 y hmem).trans hle
    · have hlt : p.2 ≤ q.2 := Nat.le_of_lt (Nat.lt_of_not_ge hle)
      rw [List.pairwise_cons]
      refine ⟨?_, ih hpw.2⟩
      intro y hy
      rcases mem_insertDescBySnd.mp hy with rfl | hmem
      · exact hlt
      · exact hpw.1 y hmem

/-- Enumerate all divisors `1 ≤ g ≤ bound` of `d` paired with `badShiftNat n d g`,
sorted descending by `badShiftNat n d g`. -/
def divisorBadPairsAux (n d : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | g + 1 =>
    let rest := divisorBadPairsAux n d g
    if d % (g + 1) == 0 then insertDescBySnd (g + 1, badShiftNat n d (g + 1)) rest
    else rest

def divisorBadPairs (n d maxG : ℕ) : List (ℕ × ℕ) :=
  divisorBadPairsAux n d (min maxG d)

private theorem divisorBadPairsAux_mem (n d : ℕ) :
    ∀ M g : ℕ, 1 ≤ g → g ≤ M → g ∣ d → (g, badShiftNat n d g) ∈ divisorBadPairsAux n d M := by
  intro M
  induction M with
  | zero => intro g hg1 hg0 _; omega
  | succ M ih =>
    intro g hg1 hgM hdvd
    unfold divisorBadPairsAux
    rcases Nat.lt_or_eq_of_le hgM with hlt | rfl
    · have hmem := ih g hg1 (Nat.le_of_lt_succ hlt) hdvd
      split_ifs
      · exact mem_insertDescBySnd.mpr (Or.inr hmem)
      · exact hmem
    · have hmod : (d % (M + 1) == 0) = true := by
        simpa [beq_iff_eq] using Nat.mod_eq_zero_of_dvd hdvd
      simp only [hmod, ↓reduceIte]
      exact mem_insertDescBySnd.mpr (Or.inl rfl)

private theorem divisorBadPairsAux_sorted (n d : ℕ) :
    ∀ M : ℕ, (divisorBadPairsAux n d M).Pairwise (fun a b => b.2 ≤ a.2) := by
  intro M
  induction M with
  | zero => simp [divisorBadPairsAux]
  | succ M ih =>
    unfold divisorBadPairsAux
    split_ifs
    · exact pairwise_insertDescBySnd _ ih
    · exact ih

/-- Checks `Nat.gcd g prev ≤ cap` for every `prev ∈ chosen`. -/
def pairGcdOk (cap g : ℕ) : List ℕ → Bool
  | [] => true
  | prev :: rest => decide (Nat.gcd g prev ≤ cap) && pairGcdOk cap g rest

private theorem pairGcdOk_eq_true_of_forall {cap g : ℕ} :
    ∀ {chosen : List ℕ}, (∀ prev ∈ chosen, Nat.gcd g prev ≤ cap) → pairGcdOk cap g chosen = true := by
  intro chosen h
  induction chosen with
  | nil => rfl
  | cons p tl ih =>
    unfold pairGcdOk
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h p (List.mem_cons_self ..), ih fun q hq => h q (List.mem_cons_of_mem p hq)⟩

/-- Branch-and-bound DFS refuting the existence of any `rem`-tuple from `avail` (with repetition)
completing `chosen` to a valid subset-GCD covering of `d` (`curSum + ∑ b_i ≥ d`). -/
def checkSubsetDmaxDfs (d : ℕ) (prevCaps : List ℕ) (e : ℕ) :
    ℕ → ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | 0, curSum, chosen, _ =>
    decide (curSum < d) || !(allSublistsOk prevCaps e chosen 0 0)
  | _ + 1, _, _, [] => true
  | rem + 1, curSum, chosen, (g, b) :: rest =>
    if curSum + (rem + 1) * b < d then true
    else
      let pickOk :=
        if 2 ≤ e then
          if pairGcdOk (prevCaps.getD (e - 2) 1) g chosen then
            checkSubsetDmaxDfs d prevCaps e rem (curSum + b) (g :: chosen) ((g, b) :: rest)
          else true
        else
          checkSubsetDmaxDfs d prevCaps e rem (curSum + b) (g :: chosen) ((g, b) :: rest)
      pickOk && checkSubsetDmaxDfs d prevCaps e (rem + 1) curSum chosen rest
termination_by rem _ _ avail => rem + avail.length

private theorem sum_snd_le_length_mul {b : ℕ} :
    ∀ {xs : List (ℕ × ℕ)}, (∀ p ∈ xs, p.2 ≤ b) → (xs.map Prod.snd).sum ≤ xs.length * b := by
  intro xs h
  induction xs with
  | nil => simp
  | cons p tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hp := h p (List.mem_cons_self ..)
    have htl := ih fun q hq => h q (List.mem_cons_of_mem p hq)
    omega

private theorem checkSubsetDmaxDfs_sound (d : ℕ) (prevCaps : List ℕ) (e : ℕ) :
    ∀ (fuel rem curSum : ℕ) (chosen : List ℕ) (avail : List (ℕ × ℕ)),
      rem + avail.length ≤ fuel →
      avail.Pairwise (fun a b => b.2 ≤ a.2) →
      checkSubsetDmaxDfs d prevCaps e rem curSum chosen avail = true →
      ∀ xs : List (ℕ × ℕ),
        xs.length = rem →
        (∀ p ∈ xs, p ∈ avail) →
        d ≤ curSum + (xs.map Prod.snd).sum →
        SubsetGcdProp prevCaps e (xs.map Prod.fst ++ chosen) →
        False := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem curSum chosen avail hfuel _ hchk xs hlen _ hsum hprop
    have hrem0 : rem = 0 := by omega
    subst hrem0
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hxs
    simp only [List.map_nil, List.sum_nil, add_zero, List.nil_append] at hsum hprop
    unfold checkSubsetDmaxDfs at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
    rcases hchk with hlt | hall
    · omega
    · rw [allSublistsOk_zero_of_prop hprop] at hall; cases hall
  | succ fuel ih =>
    intro rem curSum chosen avail hfuel hpw hchk xs hlen hmem hsum hprop
    cases rem with
    | zero =>
      have hxs : xs = [] := List.eq_nil_of_length_eq_zero hlen
      subst hxs
      simp only [List.map_nil, List.sum_nil, add_zero, List.nil_append] at hsum hprop
      unfold checkSubsetDmaxDfs at hchk
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
      rcases hchk with hlt | hall
      · omega
      · rw [allSublistsOk_zero_of_prop hprop] at hall; cases hall
    | succ rem' =>
      cases avail with
      | nil =>
        cases xs with
        | nil => simp at hlen
        | cons p _ => exact absurd (hmem p (List.mem_cons_self ..)) (by simp)
      | cons hd rest =>
        rcases hd with ⟨g, b⟩
        rw [List.pairwise_cons] at hpw
        have hle_b : ∀ p ∈ xs, p.2 ≤ b := fun p hp => by
          rcases List.mem_cons.mp (hmem p hp) with rfl | hr
          · exact le_rfl
          · exact hpw.1 p hr
        have hsum_le : (xs.map Prod.snd).sum ≤ (rem' + 1) * b := by
          simpa [hlen] using sum_snd_le_length_mul hle_b
        have hnot_prune : ¬ (curSum + (rem' + 1) * b < d) := by omega
        unfold checkSubsetDmaxDfs at hchk
        simp only [hnot_prune, ↓reduceIte, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hpick, hskip⟩
        by_cases hgb : (g, b) ∈ xs
        · set xs' := xs.erase (g, b)
          have hperm : xs.Perm ((g, b) :: xs') := List.perm_cons_erase hgb
          have hlen' : xs'.length = rem' := by
            have := hperm.length_eq; simp only [List.length_cons] at this; omega
          have hmem' : ∀ p ∈ xs', p ∈ (g, b) :: rest := fun p hp =>
            hmem p (List.mem_of_mem_erase hp)
          have hsum' : d ≤ (curSum + b) + (xs'.map Prod.snd).sum := by
            have hps : (xs.map Prod.snd).sum = ((g, b) :: xs' |>.map Prod.snd).sum :=
              (hperm.map Prod.snd).sum_eq
            simp only [List.map_cons, List.sum_cons] at hps
            omega
          have hperm_fst : (xs.map Prod.fst ++ chosen).Perm (xs'.map Prod.fst ++ (g :: chosen)) := by
            have h1 : (xs.map Prod.fst ++ chosen).Perm (((g, b) :: xs').map Prod.fst ++ chosen) :=
              (hperm.map Prod.fst).append_right chosen
            have h2 : (g :: (xs'.map Prod.fst ++ chosen)).Perm (xs'.map Prod.fst ++ (g :: chosen)) :=
              List.perm_middle.symm
            simpa only [List.map_cons, List.cons_append] using h1.trans h2
          have hprop' : SubsetGcdProp prevCaps e (xs'.map Prod.fst ++ (g :: chosen)) :=
            subsetGcdProp_perm hperm_fst hprop
          have hpick_dfs : checkSubsetDmaxDfs d prevCaps e rem' (curSum + b) (g :: chosen) ((g, b) :: rest) = true := by
            by_cases he2 : 2 ≤ e
            · simp only [he2, ↓reduceIte] at hpick
              have hpair_ok : pairGcdOk (prevCaps.getD (e - 2) 1) g chosen = true := by
                refine pairGcdOk_eq_true_of_forall fun prev hprev => ?_
                have hsub_ch : [g, prev].Sublist (g :: chosen) :=
                  List.Sublist.cons_cons g (List.singleton_sublist.mpr hprev)
                have hsub_all : [g, prev].Sublist (xs'.map Prod.fst ++ (g :: chosen)) :=
                  hsub_ch.trans (List.sublist_append_right _ _)
                have hg := hprop' [g, prev] hsub_all (by simp)
                simpa [listGcd] using hg
              simp only [hpair_ok, ↓reduceIte] at hpick
              exact hpick
            · simpa [he2] using hpick
          exact ih rem' (curSum + b) (g :: chosen) ((g, b) :: rest)
            (by simp only [List.length_cons] at hfuel ⊢; omega)
            (List.pairwise_cons.mpr hpw) hpick_dfs xs' hlen' hmem' hsum' hprop'
        · have hmem_rest : ∀ p ∈ xs, p ∈ rest := fun p hp =>
            (List.mem_cons.mp (hmem p hp)).resolve_left (fun heq => hgb (heq ▸ hp))
          exact ih (rem' + 1) curSum chosen rest
            (by simp only [List.length_cons] at hfuel; omega)
            hpw.2 hskip xs hlen hmem_rest hsum hprop

/-- Checks that `d` cannot be covered by `e` divisors `g_1, ..., g_e ∣ d` respecting `prevCaps`. -/
def checkSubsetDmaxD (n e : ℕ) (prevCaps : List ℕ) (d : ℕ) : Bool :=
  let cands := divisorBadPairs n d (prevCaps.getD (e - 1) 1)
  match cands with
  | [] => true
  | (_, b0) :: _ =>
    if e * b0 < d then true
    else checkSubsetDmaxDfs d prevCaps e e 0 [] cands

/-- Checks `checkSubsetDmaxD` across `dStart ≤ d < dStart + len`. -/
def checkSubsetDmaxRange (n e : ℕ) (prevCaps : List ℕ) (dStart : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
    checkSubsetDmaxD n e prevCaps dStart &&
      checkSubsetDmaxRange n e prevCaps (dStart + 1) len

private theorem checkSubsetDmaxRange_sound (n e : ℕ) (prevCaps : List ℕ) :
    ∀ len dStart : ℕ, checkSubsetDmaxRange n e prevCaps dStart len = true →
      ∀ d : ℕ, dStart ≤ d → d < dStart + len →
        checkSubsetDmaxD n e prevCaps d = true := by
  intro len
  induction len with
  | zero => intro _ _ _ hlo hhi; omega
  | succ len ih =>
    intro dStart hchk d hlo hhi
    unfold checkSubsetDmaxRange at hchk
    rw [Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact hchk.1
    · exact ih (dStart + 1) hchk.2 d hlt (by omega)

/-- Executable step verifier for Subset-GCD `Dmax(n, e)` given `prevCaps = [D_0, ..., D_{e-1}]`. -/
def checkSubsetDmaxStep (n e : ℕ) (prevCaps : List ℕ) (Dcur : ℕ) : Bool :=
  let Dprev := prevCaps.getD (e - 1) 1
  decide (0 < e ∧ e ≤ prevCaps.length ∧ 1 ≤ Dprev ∧ 1 ≤ Dcur ∧ 2 * e < n + 1) &&
    let upper := (e * n * Dprev) / (n + 1 - 2 * e) + 1
    checkSubsetDmaxRange n e prevCaps (Dcur + 1) (upper - Dcur)

/-- Executable table verifier for a full Subset-GCD `Dmax` table `tab = [D_0, D_1, ..., D_E]`. -/
def checkSubsetDmaxTableAux (n : ℕ) (tab : List ℕ) : ℕ → Bool
  | 0 => true
  | e + 1 =>
    checkSubsetDmaxTableAux n tab e &&
      if e = 0 then decide (tab.getD 0 1 = 1)
      else checkSubsetDmaxStep n e (tab.take e) (tab.getD e 1)

def checkSubsetDmaxTable (n : ℕ) (tab : List ℕ) : Bool :=
  decide (0 < tab.length) && checkSubsetDmaxTableAux n tab tab.length

private theorem checkSubsetDmaxTableAux_spec (n : ℕ) (tab : List ℕ) :
    ∀ m : ℕ, checkSubsetDmaxTableAux n tab m = true →
      (0 < m → tab.getD 0 1 = 1) ∧
      ∀ e : ℕ, 1 ≤ e → e < m → checkSubsetDmaxStep n e (tab.take e) (tab.getD e 1) = true := by
  intro m
  induction m with
  | zero => intro _; exact ⟨fun h => by omega, fun _ _ h => by omega⟩
  | succ m ih =>
    intro hchk
    unfold checkSubsetDmaxTableAux at hchk
    rw [Bool.and_eq_true] at hchk
    rcases ih hchk.1 with ⟨h0, hsteps⟩
    constructor
    · intro _
      cases m with
      | zero => simpa using hchk.2
      | succ m' => exact h0 (Nat.succ_pos m')
    · intro e he1 hem
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hem) with hlt | rfl
      · exact hsteps e he1 hlt
      · have hne : e ≠ 0 := by omega
        simpa [hne] using hchk.2

/-- **Inductive Subset-GCD `Dmax` Step Theorem (`gcd_le_subsetDmax_of_step`):**
If the conjecture holds below `n`, `v : Fin n → ℕ` is a positive counterexample (`¬ HasLR v`),
every subset `C'` of size `n - e'` (`e' < e`) has common divisors `≤ prevCaps.getD e' 1`, and
`checkSubsetDmaxStep n e prevCaps Dcur = true`, then any `d` dividing all speeds in a subset `C`
of size `n - e` satisfies `d ≤ Dcur`. -/
theorem gcd_le_subsetDmax_of_step {n e Dcur : ℕ} {prevCaps : List ℕ}
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (hce : ¬ HasLR v)
    (hstep : checkSubsetDmaxStep n e prevCaps Dcur = true)
    (hIH : ∀ e' < e, ∀ C' : Finset (Fin n), C'.card = n - e' →
      ∀ d' : ℕ, (∀ i ∈ C', d' ∣ v i) → d' ≤ prevCaps.getD e' 1)
    (C : Finset (Fin n)) (hC : C.card = n - e) (d : ℕ) (hdiv : ∀ i ∈ C, d ∣ v i) :
    d ≤ Dcur := by
  unfold checkSubsetDmaxStep at hstep
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
  rcases hstep with ⟨⟨he_pos, he_len, _, _, h2e⟩, hrange⟩
  set Dprev := prevCaps.getD (e - 1) 1
  have he_lt_n : e < n := by omega
  have hC_pos : 0 < C.card := by omega
  rcases Finset.card_pos.mp hC_pos with ⟨i₀, hi₀⟩
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (hdiv i₀ hi₀) (hv i₀)
  -- Build a lonely-runner time `τ` for `C.image v` (cardinality `< n`) via `hprev`
  let S_img : Finset ℕ := C.image v
  have hS_lt_n : S_img.card < n := lt_of_le_of_lt Finset.card_image_le (by omega)
  let eFin := S_img.equivFin
  let w_sub : Fin S_img.card → ℕ := fun k => (eFin.symm k).1
  have hw_inj : Function.Injective w_sub := fun a b hab => eFin.symm.injective (Subtype.ext hab)
  have hw_pos : ∀ k, 0 < w_sub k := by
    intro k
    rcases Finset.mem_image.mp (eFin.symm k).2 with ⟨i, _, hi⟩
    dsimp only [w_sub]; rw [← hi]; exact hv i
  obtain ⟨τ, hτ_pos, hτ_dist⟩ := hprev S_img.card hS_lt_n w_sub hw_inj hw_pos
  have hgap_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((S_img.card : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hS_lt_n.le)
  have hτ_good : ∀ i ∈ C, (1 : ℝ) / ((n : ℝ) + 1) ≤ distToInt ((v i : ℝ) * τ) := by
    intro i hi
    let k : Fin S_img.card := eFin ⟨v i, Finset.mem_image_of_mem v hi⟩
    have hk : w_sub k = v i := by simp only [w_sub, k, Equiv.symm_apply_apply]
    have hdi := hτ_dist k; rw [hk] at hdi; exact hgap_le.trans hdi
  -- Pigeonhole on `d` shifts `τ + r / d` (`r : Fin d`) covered by `Cᶜ`
  let bad : Fin n → Finset (Fin d) := fun j =>
    Finset.univ.filter fun r : Fin d =>
      distToInt ((v j : ℝ) * τ + (r : ℝ) * (v j : ℝ) / d) < 1 / ((n : ℝ) + 1)
  have hcover : (Finset.univ : Finset (Fin d)) ⊆ Cᶜ.biUnion bad := by
    intro r _
    let t : ℝ := τ + (r : ℝ) / d
    have ht_pos : 0 < t := add_pos_of_pos_of_nonneg hτ_pos (by positivity)
    have hnot : ¬ ∀ j : Fin n, (1 : ℝ) / ((n : ℝ) + 1) ≤ distToInt ((v j : ℝ) * t) :=
      fun hgood => hce ⟨t, ht_pos, hgood⟩
    rw [not_forall] at hnot
    rcases hnot with ⟨j, hj_bad⟩
    rw [not_le] at hj_bad
    have hj_compl : j ∈ Cᶜ := by
      rw [Finset.mem_compl]; intro hjC
      have hdiv_j : d ∣ v j := hdiv j hjC
      have hvj_eq : (v j : ℝ) * t = (v j : ℝ) * τ + ((r.1 * (v j / d) : ℕ) : ℝ) := by
        have hvd : (v j : ℝ) = (d : ℝ) * ((v j / d : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdiv_j).symm
        have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        dsimp only [t]; rw [mul_add]; congr 1; rw [hvd]; push_cast; field_simp [hdR]
      rw [hvj_eq, distToInt_add_natCast] at hj_bad
      exact absurd hj_bad (not_lt.mpr (hτ_good j hjC))
    refine Finset.mem_biUnion.mpr ⟨j, hj_compl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hvj_mul : (v j : ℝ) * t = (v j : ℝ) * τ + (r : ℝ) * (v j : ℝ) / d := by dsimp only [t]; ring
    rwa [← hvj_mul]
  have hsum_ge : d ≤ ∑ j ∈ Cᶜ, badShiftNat n d (Nat.gcd d (v j)) := by
    calc d = (Finset.univ : Finset (Fin d)).card := (Fintype.card_fin d).symm
      _ ≤ (Cᶜ.biUnion bad).card := Finset.card_le_card hcover
      _ ≤ ∑ j ∈ Cᶜ, (bad j).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Cᶜ, badShiftNat n d (Nat.gcd d (v j)) :=
          Finset.sum_le_sum fun j _ => GcdShiftGen.card_bad_shifts_le d (v j) n hd (hv j) ((v j : ℝ) * τ)
  have hCc_card : Cᶜ.card = e := by rw [Finset.card_compl, Fintype.card_fin, hC]; omega
  -- Every `j ∈ Cᶜ` has `Nat.gcd d (v j) ≤ Dprev`
  have hg_le_Dprev : ∀ j ∈ Cᶜ, Nat.gcd d (v j) ≤ Dprev := by
    intro j hj
    have hj_notC : j ∉ C := Finset.mem_compl.mp hj
    have hC'_card : (insert j C).card = n - (e - 1) := by
      rw [Finset.card_insert_of_notMem hj_notC, hC]; omega
    exact hIH (e - 1) (by omega) (insert j C) hC'_card (Nat.gcd d (v j)) fun i hi => by
      rcases Finset.mem_insert.mp hi with rfl | hiC
      · exact Nat.gcd_dvd_right d (v i)
      · exact (Nat.gcd_dvd_left d (v j)).trans (hdiv i hiC)
  set upper : ℕ := (e * n * Dprev) / (n + 1 - 2 * e) + 1
  by_cases hle_up : d ≤ upper
  · by_contra hgt
    have hd_lo : Dcur + 1 ≤ d := by omega
    have hd_hi : d < (Dcur + 1) + (upper - Dcur) := by omega
    have hDchk := checkSubsetDmaxRange_sound n e prevCaps (upper - Dcur) (Dcur + 1) hrange d hd_lo hd_hi
    -- Convert `Cᶜ` into a nodup list `L` and build the divisor-badShift list `xs`
    set L : List (Fin n) := Cᶜ.toList
    have hL_nodup : L.Nodup := Finset.nodup_toList Cᶜ
    have hL_len : L.length = e := by rw [Finset.length_toList, hCc_card]
    set xs : List (ℕ × ℕ) := L.map fun j => (Nat.gcd d (v j), badShiftNat n d (Nat.gcd d (v j)))
    have hxs_len : xs.length = e := by simp [xs, hL_len]
    have hxs_sum : d ≤ (xs.map Prod.snd).sum := by
      have hmap : xs.map Prod.snd = L.map (fun j => badShiftNat n d (Nat.gcd d (v j))) := by
        simp [xs, Function.comp]
      rw [hmap]
      have hsum_eq : (L.map (fun j => badShiftNat n d (Nat.gcd d (v j)))).sum =
          ∑ j ∈ Cᶜ, badShiftNat n d (Nat.gcd d (v j)) := by
        simp [L]
      rw [hsum_eq]; exact hsum_ge
    have hxs_mem : ∀ p ∈ xs, p ∈ divisorBadPairs n d Dprev := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨j, hjL, rfl⟩
      have hjCc : j ∈ Cᶜ := Finset.mem_toList.mp hjL
      have hg_pos : 1 ≤ Nat.gcd d (v j) := Nat.gcd_pos_of_pos_left (v j) hd
      have hg_dvd : Nat.gcd d (v j) ∣ d := Nat.gcd_dvd_left d (v j)
      have hg_min : Nat.gcd d (v j) ≤ min Dprev d :=
        le_min (hg_le_Dprev j hjCc) (Nat.le_of_dvd hd hg_dvd)
      exact divisorBadPairsAux_mem n d (min Dprev d) (Nat.gcd d (v j)) hg_pos hg_min hg_dvd
    have hxs_prop : SubsetGcdProp prevCaps e (xs.map Prod.fst ++ []) := by
      rw [List.append_nil]
      have hfst : xs.map Prod.fst = L.map (fun j => Nat.gcd d (v j)) := by
        simp [xs, Function.comp]
      rw [hfst]
      intro sub hsub hne
      rcases List.sublist_map_iff.mp hsub with ⟨subL, hsubL, rfl⟩
      have hsubL_ne : subL ≠ [] := fun h => hne (by simp [h])
      have hsubL_nodup : subL.Nodup := hL_nodup.sublist hsubL
      set S_sub : Finset (Fin n) := subL.toFinset
      have hS_card : S_sub.card = subL.length := List.toFinset_card_of_nodup hsubL_nodup
      have hS_sub_Cc : S_sub ⊆ Cᶜ := fun j hj =>
        Finset.mem_toList.mp (hsubL.subset (List.mem_toFinset.mp hj))
      have hS_disj : Disjoint C S_sub :=
        Finset.disjoint_right.mpr fun j hj => Finset.mem_compl.mp (hS_sub_Cc hj)
      have hS_pos : 1 ≤ S_sub.card := by
        rw [hS_card]; exact List.length_pos_of_ne_nil hsubL_ne
      have hS_le : S_sub.card ≤ e := hCc_card ▸ Finset.card_le_card hS_sub_Cc
      have hCS_card : (C ∪ S_sub).card = n - (e - S_sub.card) := by
        rw [Finset.card_union_of_disjoint hS_disj, hC]; omega
      have hdiv_CS : ∀ i ∈ C ∪ S_sub, listGcd (subL.map fun j => Nat.gcd d (v j)) ∣ v i := by
        intro i hi
        rcases Finset.mem_union.mp hi with hiC | hiS
        · rcases List.exists_mem_of_ne_nil subL hsubL_ne with ⟨j₀, hj₀⟩
          have hdvd_g0 : listGcd (subL.map fun j => Nat.gcd d (v j)) ∣ Nat.gcd d (v j₀) :=
            listGcd_dvd_of_mem (List.mem_map_of_mem hj₀)
          exact hdvd_g0.trans ((Nat.gcd_dvd_left d (v j₀)).trans (hdiv i hiC))
        · have hiL : i ∈ subL := List.mem_toFinset.mp hiS
          have hdvd_gi : listGcd (subL.map fun j => Nat.gcd d (v j)) ∣ Nat.gcd d (v i) :=
            listGcd_dvd_of_mem (List.mem_map_of_mem hiL)
          exact hdvd_gi.trans (Nat.gcd_dvd_right d (v i))
      have hbound := hIH (e - S_sub.card) (by omega) (C ∪ S_sub) hCS_card
        (listGcd (subL.map fun j => Nat.gcd d (v j))) hdiv_CS
      simpa [List.length_map, hS_card] using hbound
    -- Refute via `checkSubsetDmaxD`
    unfold checkSubsetDmaxD at hDchk
    set cands := divisorBadPairs n d Dprev
    have hpw : cands.Pairwise (fun a b => b.2 ≤ a.2) := divisorBadPairsAux_sorted n d (min Dprev d)
    cases hc : cands with
    | nil =>
      cases hxs_c : xs with
      | nil => simp [hxs_c] at hxs_len; omega
      | cons p _ =>
        have hp := hxs_mem p (by simp [hxs_c])
        rw [hc] at hp; cases hp
    | cons hd rest =>
      rcases hd with ⟨g0, b0⟩
      rw [hc] at hDchk hpw hxs_mem
      dsimp only at hDchk
      by_cases hfast : e * b0 < d
      · rw [List.pairwise_cons] at hpw
        have hle_b0 : ∀ p ∈ xs, p.2 ≤ b0 := fun p hp => by
          rcases List.mem_cons.mp (hxs_mem p hp) with rfl | hr
          · exact le_rfl
          · exact hpw.1 p hr
        have hsum_le := sum_snd_le_length_mul hle_b0
        rw [hxs_len] at hsum_le
        omega
      · simp only [hfast, ↓reduceIte] at hDchk
        exact checkSubsetDmaxDfs_sound d prevCaps e (e + ((g0, b0) :: rest).length) e 0 []
          ((g0, b0) :: rest) le_rfl hpw hDchk xs hxs_len hxs_mem (by simpa using hxs_sum) hxs_prop
  · -- `d > upper`: already impossible by elementary bad-shift arithmetic
    have hCc_ne : Cᶜ.Nonempty := Finset.card_pos.mp (hCc_card ▸ he_pos)
    obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image Cᶜ (fun j => badShiftNat n d (Nat.gcd d (v j))) hCc_ne
    have hsum_le_mul : ∑ j ∈ Cᶜ, badShiftNat n d (Nat.gcd d (v j)) ≤ e * badShiftNat n d (Nat.gcd d (v j₀)) := by
      calc ∑ j ∈ Cᶜ, badShiftNat n d (Nat.gcd d (v j))
          ≤ ∑ _j ∈ Cᶜ, badShiftNat n d (Nat.gcd d (v j₀)) := Finset.sum_le_sum fun j hj => hj₀_max j hj
        _ = e * badShiftNat n d (Nat.gcd d (v j₀)) := by rw [Finset.sum_const, smul_eq_mul, hCc_card]
    have hd_le_mul : d ≤ e * badShiftNat n d (Nat.gcd d (v j₀)) := hsum_ge.trans hsum_le_mul
    set g := Nat.gcd d (v j₀)
    have hgd : g ∣ d := Nat.gcd_dvd_left d (v j₀)
    have hg_le : g ≤ Dprev := hg_le_Dprev j₀ hj₀_mem
    have hden_pos : 0 < n + 1 - 2 * e := by omega
    have hdiv_lt : (e * n * Dprev) / (n + 1 - 2 * e) < d := by omega
    have hmul_lt : e * n * Dprev < d * (n + 1 - 2 * e) := (Nat.div_lt_iff_lt_mul hden_pos).mp hdiv_lt
    have hmul_sub : d * (n + 1 - 2 * e) + d * (2 * e) = d * (n + 1) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel h2e.le]
    have hub : 2 * e * d + e * n * Dprev < d * (n + 1) := by linarith
    set q : ℕ := d / g
    have hq_eq : g * q = d := Nat.mul_div_cancel' hgd
    have h1 : d * (n + 1) ≤ e * (g * ((2 * q + n) / (n + 1))) * (n + 1) :=
      Nat.mul_le_mul_right (n + 1) hd_le_mul
    have h2 : e * (g * ((2 * q + n) / (n + 1))) * (n + 1) =
        e * g * (((2 * q + n) / (n + 1)) * (n + 1)) := by ring
    have h3 : e * g * (((2 * q + n) / (n + 1)) * (n + 1)) ≤ e * g * (2 * q + n) :=
      Nat.mul_le_mul_left (e * g) (Nat.div_mul_le_self (2 * q + n) (n + 1))
    have h4 : e * g * (2 * q + n) = 2 * e * (g * q) + e * n * g := by ring
    have h5 : 2 * e * (g * q) + e * n * g ≤ 2 * e * d + e * n * Dprev := by
      rw [hq_eq]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left (e * n) hg_le) (2 * e * d)
    omega

/-- **Certified Subset-GCD `Dmax` Table Soundness (`gcd_le_subsetDmax_of_table`):**
Given any table `tab` passing `checkSubsetDmaxTable n tab = true`, any primitive positive
counterexample `v : Fin n → ℕ` (assuming `LonelyRunnerPosInt m (1/(m+1))` for all `m < n`)
satisfies `d ≤ tab.getD e 1` whenever `d` divides `n - e` coordinates of `v`. -/
theorem gcd_le_subsetDmax_of_table {n : ℕ}
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {tab : List ℕ} (htab : checkSubsetDmaxTable n tab = true) :
    ∀ e : ℕ, e < tab.length →
      ∀ C : Finset (Fin n), C.card = n - e →
      ∀ d : ℕ, (∀ i ∈ C, d ∣ v i) → d ≤ tab.getD e 1 := by
  unfold checkSubsetDmaxTable at htab
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htab
  rcases checkSubsetDmaxTableAux_spec n tab tab.length htab.2 with ⟨h0, hsteps⟩
  have htab0 : tab.getD 0 1 = 1 := h0 htab.1
  intro e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    intro he C hC d hdiv
    cases e with
    | zero =>
      have hC_univ : C = Finset.univ := Finset.eq_univ_of_card C (by simpa using hC)
      have hd_gcd : d ∣ speedGcd v := Finset.dvd_gcd fun i _ => hdiv i (hC_univ ▸ Finset.mem_univ i)
      rw [hprim] at hd_gcd
      rw [Nat.dvd_one.mp hd_gcd, htab0]
    | succ e' =>
      have hstep := hsteps (e' + 1) (Nat.succ_pos e') he
      refine gcd_le_subsetDmax_of_step hprev hv hce hstep ?_ C hC d hdiv
      intro k hk C' hC' d' hdiv'
      have htake : (tab.take (e' + 1)).getD k 1 = tab.getD k 1 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
      rw [htake]
      exact ih k hk (lt_trans hk he) C' hC' d' hdiv'

/-- Exact sharpened Subset-GCD `Dmax` tables for `n = 11..20` (§5.1):
- `n = 11`: `[1, 1, 2, 4, 14, 104]`
- `n = 12`: `[1, 1, 2, 4, 14, 63]`
- `n = 13, 14`: `[1, 1, 2, 4, 9, 36, 288]`
- `n = 15, 16`: `[1, 1, 2, 4, 9, 36, 180]`
- `n = 17, 18`: `[1, 1, 2, 4, 8, 24, 80]`
- `n = 19, 20`: `[1, 1, 2, 4, 8, 24, 72]` -/
def subsetDmaxTable (n : ℕ) : List ℕ :=
  match n with
  | 11 => [1, 1, 2, 4, 14, 104]
  | 12 => [1, 1, 2, 4, 14, 63]
  | 13 => [1, 1, 2, 4, 9, 36, 288]
  | 14 => [1, 1, 2, 4, 9, 36, 288]
  | 15 => [1, 1, 2, 4, 9, 36, 180]
  | 16 => [1, 1, 2, 4, 9, 36, 180]
  | 17 => [1, 1, 2, 4, 8, 24, 80]
  | 18 => [1, 1, 2, 4, 8, 24, 80]
  | 19 => [1, 1, 2, 4, 8, 24, 72]
  | 20 => [1, 1, 2, 4, 8, 24, 72]
  | _  => [1]

theorem checkSubsetDmaxTable_11_ok : checkSubsetDmaxTable 11 (subsetDmaxTable 11) = true := by decide +kernel
theorem checkSubsetDmaxTable_12_ok : checkSubsetDmaxTable 12 (subsetDmaxTable 12) = true := by decide +kernel
theorem checkSubsetDmaxTable_13_ok : checkSubsetDmaxTable 13 (subsetDmaxTable 13) = true := by decide +kernel
theorem checkSubsetDmaxTable_14_ok : checkSubsetDmaxTable 14 (subsetDmaxTable 14) = true := by decide +kernel
theorem checkSubsetDmaxTable_15_ok : checkSubsetDmaxTable 15 (subsetDmaxTable 15) = true := by decide +kernel
theorem checkSubsetDmaxTable_16_ok : checkSubsetDmaxTable 16 (subsetDmaxTable 16) = true := by decide +kernel
theorem checkSubsetDmaxTable_17_ok : checkSubsetDmaxTable 17 (subsetDmaxTable 17) = true := by decide +kernel
theorem checkSubsetDmaxTable_18_ok : checkSubsetDmaxTable 18 (subsetDmaxTable 18) = true := by decide +kernel
theorem checkSubsetDmaxTable_19_ok : checkSubsetDmaxTable 19 (subsetDmaxTable 19) = true := by decide +kernel
theorem checkSubsetDmaxTable_20_ok : checkSubsetDmaxTable 20 (subsetDmaxTable 20) = true := by decide +kernel

/-- Unified Subset-GCD `Dmax` certificate theorem for every `n ∈ [11, 20]`. -/
theorem checkSubsetDmaxTable_n_ok {n : ℕ} (hlo : 11 ≤ n) (hhi : n ≤ 20) :
    checkSubsetDmaxTable n (subsetDmaxTable n) = true := by
  interval_cases n
  · exact checkSubsetDmaxTable_11_ok
  · exact checkSubsetDmaxTable_12_ok
  · exact checkSubsetDmaxTable_13_ok
  · exact checkSubsetDmaxTable_14_ok
  · exact checkSubsetDmaxTable_15_ok
  · exact checkSubsetDmaxTable_16_ok
  · exact checkSubsetDmaxTable_17_ok
  · exact checkSubsetDmaxTable_18_ok
  · exact checkSubsetDmaxTable_19_ok
  · exact checkSubsetDmaxTable_20_ok

/-- Unified soundness theorem for `subsetDmaxTable n` (`11 ≤ n ≤ 20`). -/
theorem gcd_le_subsetDmax_n {n : ℕ} (hlo : 11 ≤ n) (hhi : n ≤ 20)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ∀ e : ℕ, e < (subsetDmaxTable n).length →
      ∀ C : Finset (Fin n), C.card = n - e →
      ∀ d : ℕ, (∀ i ∈ C, d ∣ v i) → d ≤ (subsetDmaxTable n).getD e 1 :=
  gcd_le_subsetDmax_of_table hprev hv hprim hce (checkSubsetDmaxTable_n_ok hlo hhi)

end SubsetGcdDmax

/-! ## §5  `W`-Coupled `th2` Tightening Helper (§5.2) -/

section WCoupledTh2

/-- `W`-coupled Stage-2 `th2` upper bound replacing naive `Q_max^j = 2^j` with
`qProdCapWQuartic M W_hi j = 2 * q_quartic(w⁻¹(min(1/2, (W_hi - 1/2)/(j - 1))))^{j - 1}`. -/
def th2QuarticW (M j : ℕ) (W_hi Fj etaSq : ℚ) : ℚ :=
  qProdCapWQuartic M W_hi j * (Fj / (j : ℚ)) ^ j / etaSq

/-- `th2QuarticW` always dominates (is `≤`) the naive `Q_max^j` bound. -/
theorem th2QuarticW_le_naive (M j : ℕ) {W_hi Fj etaSq : ℚ}
    (hFj : 0 ≤ Fj) (heta : 0 < etaSq) :
    th2QuarticW M j W_hi Fj etaSq ≤ (2 : ℚ) ^ j * (Fj / (j : ℚ)) ^ j / etaSq := by
  unfold th2QuarticW
  have hpow : (0 : ℚ) ≤ (Fj / (j : ℚ)) ^ j := by positivity
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (qProdCapWQuartic_le_pow_two M W_hi j) hpow) heta.le

/-- **3-Line `W`-Coupled Reciprocal `q`-Product Lower Bound (`inv_prod_qQuartic_subset_ge_of_totalW`):**
Directly replaces the naive `2^(-j) ≤ ∏ k ∈ J, (q k)⁻¹` step in `FlagDispatch.lean:1805`
with `(qProdCapWQuartic M W_hi j)⁻¹ ≤ ∏ k ∈ J, (q k)⁻¹`! -/
theorem inv_prod_qQuartic_subset_ge_of_totalW {n j M : ℕ} (hM : 0 < M)
    {W_hi : ℚ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (k₀ : Fin n) (hk₀ : u k₀ = 1) (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    (J : Finset (Fin n)) (hJ_card : J.card = j) :
    ((qProdCapWQuartic M W_hi j : ℝ))⁻¹ ≤ ∏ k ∈ J, (speedWeightQuartic (u k))⁻¹ := by
  rw [Finset.prod_inv_distrib]
  exact inv_anti₀ (Finset.prod_pos fun k _ => speedWeightQuartic_pos (u k))
    (prod_qQuartic_subset_le_of_totalW hM hu k₀ hk₀ hW_hi J hJ_card)

/-- **Stage-2 `W`-Coupled `th2` Tightening Lemma (`classWeightShareQuartic_le_th2_W`):**
Combines `inv_prod_qQuartic_subset_ge_of_totalW` with AM-GM on the `j` Gram–Schmidt norms
`∑ l : Fin j, tStar l ≤ Fj` to upgrade `classWeightShare ≤ d_div² * Q_max^j * (Fj / j)^j`
to `classWeightShare ≤ d_div² * qProdCapWQuartic M W_hi j * (Fj / j)^j`. -/
theorem classWeightShareQuartic_le_th2_W {n j M : ℕ} (hM : 0 < M) (hj : 1 ≤ j)
    {W_hi : ℚ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (k₀ : Fin n) (hk₀ : u k₀ = 1) (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    (C J : Finset (Fin n)) (hJ_card : J.card = j)
    {d_div : ℕ} (hd : 0 < d_div) {Fj : ℝ} {tStar : Fin j → ℝ}
    (htStar_nn : ∀ l : Fin j, 0 ≤ tStar l) (htStar_sum : ∑ l : Fin j, tStar l ≤ Fj)
    (hcauchy_binet :
      (∏ k ∈ J, (speedWeightQuartic (u k))⁻¹) *
          (classWeightShareQuartic u C / (d_div : ℝ) ^ 2) ≤
        ∏ l : Fin j, tStar l) :
    classWeightShareQuartic u C ≤
      (d_div : ℝ) ^ 2 * (qProdCapWQuartic M W_hi j : ℝ) * (Fj / (j : ℝ)) ^ j := by
  have hqCap_pos : (0 : ℝ) < (qProdCapWQuartic M W_hi j : ℝ) := by
    exact_mod_cast qProdCapWQuartic_pos M W_hi j
  have hinv := inv_prod_qQuartic_subset_ge_of_totalW hM hu k₀ hk₀ hW_hi J hJ_card
  have hshare_nn : 0 ≤ classWeightShareQuartic u C / (d_div : ℝ) ^ 2 := by
    unfold classWeightShareQuartic
    have hW_pos : 0 < totalWQuartic u :=
      Finset.sum_pos (fun i _ => rppWQuartic_pos (hu i).1) ⟨k₀, Finset.mem_univ k₀⟩
    exact div_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hW_pos.le) (sq_nonneg _)
  have hprod_ge : ((qProdCapWQuartic M W_hi j : ℝ))⁻¹ *
      (classWeightShareQuartic u C / (d_div : ℝ) ^ 2) ≤ ∏ l : Fin j, tStar l :=
    (mul_le_mul_of_nonneg_right hinv hshare_nn).trans hcauchy_binet
  have hne : (Finset.univ : Finset (Fin j)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have hamgm : ∏ l : Fin j, tStar l ≤ (Fj / (j : ℝ)) ^ j := by
    have h1 := prod_le_avg_pow_q (Finset.univ : Finset (Fin j)) hne tStar (fun l _ => htStar_nn l)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    exact h1.trans (pow_le_pow_left₀
      (div_nonneg (Finset.sum_nonneg fun l _ => htStar_nn l) hj_pos.le)
      (div_le_div_of_nonneg_right htStar_sum hj_pos.le) j)
  have h1 := mul_le_mul_of_nonneg_left (hprod_ge.trans hamgm) hqCap_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hqCap_pos.ne', one_mul] at h1
  have hd2_pos : (0 : ℝ) < (d_div : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hd)
  have h2 := (div_le_iff₀ hd2_pos).mp h1
  linarith

end WCoupledTh2

end LonelyRunner.QuarticSharpCore
