module

public import Mathlib
public import LonelyRunner.Sieve.Hkz3Pooling
public import LonelyRunner.Sieve.GenumCapsExtra
public import LonelyRunner.Sieve.SqrtMetricW

@[expose] public section

/-!
# Universal (`∀ n`) 2D-Block Voronoi Lattice Rounding Stacked on `HKZ-3 (γ₃³ = 2)`

Implements Breakthrough #3 (2D-Block Voronoi covering-radius pooling `φ₂(t₀, t₁)`) stacked on
`Hkz3Pooling.lean` (`γ₃³ = 2`) and `SqrtMetricW.lean` (`Mix(.70, .50)`), respecting Dead End F5
(naive arbitrary-`m` `ρ = 1` fails at `m ≥ 10` on HKZ-2):

* **§1  Exact 2D-Block Voronoi DP (`dpVor`) & Universal Nearest-Plane Rounding (`∀ n, ∀ j`):**
  Continuous 1-homogeneous extension `phi2Ext`, exact 1D/2D Voronoi covering-radius DP `dpVor`,
  subadditivity `dpVor_subadd`, strict-increase splitting `dpVor_split_of_lt`, universal 2D-Block
  Voronoi nearest-plane decoder `voronoi2d_nearest_plane`, weighted bridge
  `nearest_plane_voronoi2d_weighted`, Theorem G discharge `theorem_G_T1_voronoi2d_of_gs`, and
  HKZ-3 + 2D-Gauss flag existence `exists_hkz3_voronoi2d_flag_weighted_ortho_dual`.
* **§2  Exact Secant Linear Bound & Interior Monotonicity (`∀ m`):**
  Proves `φ₂(t₀, t₁) ≤ (8/3) t₁ - (2/3) t₀` for `(3/4) t₀ ≤ t₁ ≤ t₀` (`phi2Voronoi_le_secant`),
  the averaged even/odd pairing bound `dpVor t ≤ (1/6) t₀ + ∑_{1..m-2} t_i + (11/6) t_{m-1}`
  (`dpVor_le_secantSum`), and proves via two-sided scaling perturbation that every interior local
  minimizer of `∏ t_i` subject to HKZ-2, HKZ-3, and `dpVor t' ≥ dpVor tStar` is `Antitone`
  (`antitone_of_local_min_vor2d`).
* **§3  Universal Single-Block Constants `vor2dBlockConst` (`∀ L`) & Dead End F5 Refutation:**
  - `1 ≤ L ≤ 7`: exact `L^L` via `convexOn_exp` hypercube reduction + `decide +kernel` over all
    `2 + 4 + 8 + 16 + 32 + 64 = 126` rational corners (`{1, 4/3}^{L-1}`).
  - `L = 8`: exact `8^8` via `convexOn_exp` 2D-HKZ3 trapezoid reduction + `decide +kernel` over
    all `2 × 5³ = 250` rational corners (`{1, 4/3} × T₅³`).
  - `9 ≤ L ≤ 16`: `hkz3CertC16 L` via `Hkz3Pooling.prod_ge_of_dp_hkz3` + kernel-verified
    super-multiplicativity of `hkz3CertC16 k / k^k`.
  - `L ≥ 17`: universal `geomBlockConstR L (3/4)` fallback via `Staged.kz_prod_ge_of_pooled`.
  - Formalized Dead End F5 counterexample (`dead_end_F5_counterexample_m10`): at `m = 10` on
    `t_i = (3/4)^i`, `(dpVor t)^10 > 10^10 * ∏ t`.
* **§4  Pure-`ℕ` Verifier `checkPoolVor2DNat`, `checkCellRowVor2D`, and End-to-End Closure:**
  Denominator-free integer table `vor2dCert16` (`L^L` for `1 ≤ L ≤ 8`, `hkz3CertNum16 (L - 1)` for
  `9 ≤ L ≤ 16`), universal DP soundness `prod_ge_of_dp_vor2d`, pure-kernel `checkCellRowVor2D`,
  `SqrtMetricW` Direct-W bridge `sectionBoundHoldsVor2D_of_projected_covol_directWSqrt`, and
  `lonelyRunnerPosInt_of_wsqrt_vor2d_tables`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.Voronoi2DPooling

open scoped BigOperators Matrix
open LonelyRunner
open LonelyRunner.WeightedRounding
open LonelyRunner.Staged
open LonelyRunner.FlagGeometry
open LonelyRunner.LinearMetricW
open LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCapsExtra
open LonelyRunner.SqrtMetricW

set_option exponentiation.threshold 8192

/-! ## §1  Exact 2D-Block Voronoi DP (`dpVor`) & Universal Nearest-Plane Rounding (`∀ n, ∀ j`) -/

section Voronoi2DDP

/-- Continuous 1-homogeneous 2D-block Voronoi pair cost:
`φ₂(t₀, t₁) = 2 t₀ / (1 + √(1 - t₁ / t₀))` when `t₁ ≤ t₀`, and `t₀ + t₁` (1D Babai) when `t₁ > t₀`. -/
noncomputable def phi2Ext (t0 t1 : ℝ) : ℝ :=
  if t1 ≤ t0 then phi2Voronoi t0 t1 else t0 + t1

theorem phi2Voronoi_self {t : ℝ} (ht : 0 < t) : phi2Voronoi t t = 2 * t := by
  unfold phi2Voronoi
  rw [div_self ht.ne', sub_self, Real.sqrt_zero, add_zero, div_one]

theorem phi2Voronoi_pos {t0 t1 : ℝ} (ht0 : 0 < t0) : 0 < phi2Voronoi t0 t1 := by
  unfold phi2Voronoi
  have h1 : 0 < 1 + Real.sqrt (1 - t1 / t0) := by linarith [Real.sqrt_nonneg (1 - t1 / t0)]
  exact div_pos (by linarith) h1

theorem phi2Voronoi_le_add {t0 t1 : ℝ} (ht0 : 0 < t0) (ht1 : 0 < t1) (hle : t1 ≤ t0) :
    phi2Voronoi t0 t1 ≤ t0 + t1 := by
  unfold phi2Voronoi
  set r : ℝ := Real.sqrt (1 - t1 / t0)
  have hq : t1 / t0 ≤ 1 := (div_le_one ht0).mpr hle
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - t1 / t0 := Real.sq_sqrt (sub_nonneg.mpr hq)
  have ht1_eq : t1 = (1 - r ^ 2) * t0 := by
    have : t1 / t0 = 1 - r ^ 2 := by linarith
    calc t1 = (t1 / t0) * t0 := (div_mul_cancel₀ t1 ht0.ne').symm
      _ = (1 - r ^ 2) * t0 := by rw [this]
  have hr_le1 : r ≤ 1 := by
    have h1 : 1 - t1 / t0 ≤ 1 := by
      have : 0 < t1 / t0 := div_pos ht1 ht0
      linarith
    calc r = Real.sqrt (1 - t1 / t0) := rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
      _ = 1 := Real.sqrt_one
  have h1pr : 0 < 1 + r := by linarith
  rw [div_le_iff₀ h1pr]
  have hid : (t0 + (1 - r ^ 2) * t0) * (1 + r) - 2 * t0 = t0 * r * (1 - r) * (2 + r) := by ring
  have hnn : 0 ≤ t0 * r * (1 - r) * (2 + r) := by
    have : 0 ≤ 1 - r := by linarith
    have : 0 ≤ 2 + r := by linarith
    positivity
  nlinarith [ht1_eq, hid, hnn]

theorem phi2Ext_pos {t0 t1 : ℝ} (ht0 : 0 < t0) (ht1 : 0 < t1) : 0 < phi2Ext t0 t1 := by
  unfold phi2Ext
  split_ifs
  · exact phi2Voronoi_pos ht0
  · exact add_pos ht0 ht1

theorem phi2Ext_le_add {t0 t1 : ℝ} (ht0 : 0 < t0) (ht1 : 0 < t1) : phi2Ext t0 t1 ≤ t0 + t1 := by
  unfold phi2Ext
  split_ifs with h
  · exact phi2Voronoi_le_add ht0 ht1 h
  · exact le_rfl

theorem phi2Ext_homog {c t0 t1 : ℝ} (hc : 0 < c) :
    phi2Ext (c * t0) (c * t1) = c * phi2Ext t0 t1 := by
  unfold phi2Ext phi2Voronoi
  have hiff : c * t1 ≤ c * t0 ↔ t1 ≤ t0 := mul_le_mul_iff_right₀ hc
  by_cases h : t1 ≤ t0
  · have h' : c * t1 ≤ c * t0 := hiff.mpr h
    simp only [h, h', ↓reduceIte]
    rw [mul_div_mul_left t1 t0 hc.ne']
    ring
  · have h' : ¬ (c * t1 ≤ c * t0) := fun hc' => h (hiff.mp hc')
    simp only [h, h', ↓reduceIte]
    ring

theorem phi2Ext_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ => phi2Ext p.1 p.2) {p : ℝ × ℝ | 0 < p.1} := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => phi2Voronoi p.1 p.2) {p : ℝ × ℝ | 0 < p.1} := by
    unfold phi2Voronoi
    refine ContinuousOn.div (continuous_const.mul continuous_fst).continuousOn ?_ ?_
    · refine continuousOn_const.add ?_
      refine ContinuousOn.sqrt ?_
      exact continuousOn_const.sub (continuous_snd.continuousOn.div continuous_fst.continuousOn
        (fun p hp => (show (0 : ℝ) < p.1 from hp).ne'))
    · intro p _
      have hnn : 0 ≤ Real.sqrt (1 - p.2 / p.1) := Real.sqrt_nonneg _
      linarith
  have hcomp : ContinuousOn (fun p : ℝ × ℝ => phi2Voronoi p.1 (min p.1 p.2)) {p : ℝ × ℝ | 0 < p.1} :=
    h1.comp (continuous_fst.prodMk (continuous_fst.min continuous_snd)).continuousOn (fun _ hp => hp)
  have hmax : ContinuousOn (fun p : ℝ × ℝ => max (0 : ℝ) (p.2 - p.1)) {p : ℝ × ℝ | 0 < p.1} :=
    (continuous_const.max (continuous_snd.sub continuous_fst)).continuousOn
  refine (hcomp.add hmax).congr ?_
  intro p hp
  have hpos : 0 < p.1 := hp
  change phi2Ext p.1 p.2 = phi2Voronoi p.1 (min p.1 p.2) + max (0 : ℝ) (p.2 - p.1)
  unfold phi2Ext
  by_cases h : p.2 ≤ p.1
  · simp only [h, ↓reduceIte, min_eq_right h, max_eq_left (sub_nonpos.mpr h), add_zero]
  · have hlt : p.1 < p.2 := not_le.mp h
    simp only [h, ↓reduceIte, min_eq_left hlt.le, max_eq_right (sub_nonneg.mpr hlt.le),
      phi2Voronoi_self hpos]
    ring

/-- Exact 1D/2D Voronoi covering-radius DP prefix recurrence `dpVorAux t k hk`:
- `k = 0`: `0`
- `k = 1`: `t 0`
- `k + 2`: `min (dpVorAux t (k+1) _ + t (k+1)) (dpVorAux t k _ + phi2Ext (t k) (t (k+1)))`. -/
noncomputable def dpVorAux {m : ℕ} (t : Fin m → ℝ) : (k : ℕ) → k ≤ m → ℝ
  | 0, _ => 0
  | 1, h => t ⟨0, by omega⟩
  | k + 2, h =>
      min (dpVorAux t (k + 1) (by omega) + t ⟨k + 1, by omega⟩)
          (dpVorAux t k (by omega) + phi2Ext (t ⟨k, by omega⟩) (t ⟨k + 1, by omega⟩))

/-- Full-sequence 2D-block Voronoi covering-radius DP value `dpVor t`. -/
noncomputable def dpVor {m : ℕ} (t : Fin m → ℝ) : ℝ :=
  dpVorAux t m le_rfl

/-- Prefix 2D-block Voronoi covering-radius DP value on `0..k`. -/
noncomputable def dpVorPrefix {m : ℕ} (t : Fin m → ℝ) (k : Fin m) : ℝ :=
  dpVorAux t (k.1 + 1) k.isLt

theorem dpVorAux_zero {m : ℕ} (t : Fin m → ℝ) : dpVorAux t 0 (Nat.zero_le m) = 0 := rfl

theorem dpVorAux_one {m : ℕ} (t : Fin m → ℝ) (h : 1 ≤ m) :
    dpVorAux t 1 h = t ⟨0, h⟩ := rfl

theorem dpVorPrefix_zero {m : ℕ} (hm : 0 < m) (t : Fin m → ℝ) :
    dpVorPrefix t ⟨0, hm⟩ = t ⟨0, hm⟩ := rfl

theorem dpVorPrefix_last {m₀ : ℕ} (t : Fin (m₀ + 1) → ℝ) :
    dpVorPrefix t ⟨m₀, Nat.lt_succ_self m₀⟩ = dpVor t := rfl

theorem dpVorAux_nonneg {m : ℕ} (t : Fin m → ℝ) (ht : ∀ i, 0 < t i) :
    ∀ k (hk : k ≤ m), 0 ≤ dpVorAux t k hk := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    match k with
    | 0 => simp [dpVorAux]
    | 1 => exact (ht ⟨0, hk⟩).le
    | k + 2 =>
      unfold dpVorAux
      refine le_min ?_ ?_
      · linarith [ih (k + 1) (by omega) (by omega), ht ⟨k + 1, by omega⟩]
      · linarith [ih k (by omega) (by omega), phi2Ext_pos (ht ⟨k, by omega⟩) (ht ⟨k + 1, by omega⟩)]

theorem dpVorAux_pos {m : ℕ} (t : Fin m → ℝ) (ht : ∀ i, 0 < t i) :
    ∀ k, 0 < k → (hk : k ≤ m) → 0 < dpVorAux t k hk := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk0 hk
    match k with
    | 0 => omega
    | 1 => exact ht ⟨0, hk⟩
    | k + 2 =>
      unfold dpVorAux
      refine lt_min ?_ ?_
      · linarith [dpVorAux_nonneg t ht (k + 1) (by omega), ht ⟨k + 1, by omega⟩]
      · linarith [dpVorAux_nonneg t ht k (by omega),
          phi2Ext_pos (ht ⟨k, by omega⟩) (ht ⟨k + 1, by omega⟩)]

theorem dpVor_pos {m : ℕ} (hm : 0 < m) (t : Fin m → ℝ) (ht : ∀ i, 0 < t i) :
    0 < dpVor t :=
  dpVorAux_pos t ht m hm le_rfl

theorem dpVorAux_le_sum {m : ℕ} (t : Fin m → ℝ) :
    ∀ k (hk : k ≤ m), dpVorAux t k hk ≤ ∑ i : Fin k, t ⟨i.1, i.isLt.trans_le hk⟩ := by
  intro k
  induction k with
  | zero => intro _; simp [dpVorAux]
  | succ k ih =>
    intro hk
    match k with
    | 0 => simp [dpVorAux]
    | k + 1 =>
      have hstep : dpVorAux t (k + 2) hk ≤ dpVorAux t (k + 1) (by omega) + t ⟨k + 1, by omega⟩ :=
        min_le_left _ _
      have hih := ih (by omega)
      have hsum : ∑ i : Fin (k + 2), t ⟨i.1, i.isLt.trans_le hk⟩ =
          (∑ i : Fin (k + 1), t ⟨i.1, i.isLt.trans_le (by omega)⟩) + t ⟨k + 1, by omega⟩ := by
        rw [Fin.sum_univ_castSucc]
        rfl
      linarith

theorem dpVor_le_sum {m : ℕ} (t : Fin m → ℝ) :
    dpVor t ≤ ∑ i : Fin m, t i :=
  dpVorAux_le_sum t m le_rfl

theorem dpVorPrefix_le_sum_Iic {m : ℕ} (t : Fin m → ℝ) (k : Fin m) :
    dpVorPrefix t k ≤ ∑ i ∈ Finset.Iic k, t i := by
  have h1 := dpVorAux_le_sum t (k.1 + 1) k.isLt
  have hsum : ∑ i : Fin (k.1 + 1), t ⟨i.1, i.isLt.trans_le k.isLt⟩ = ∑ i ∈ Finset.Iic k, t i := by
    refine Finset.sum_bij (fun i _ => ⟨i.1, i.isLt.trans_le k.isLt⟩)
      (fun i _ => Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt))
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj => ⟨⟨j.1, Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hj))⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  simpa [dpVorPrefix, hsum] using h1

theorem dpVorAux_homog {m : ℕ} (t : Fin m → ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ k (hk : k ≤ m), dpVorAux (fun i => c * t i) k hk = c * dpVorAux t k hk := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    match k with
    | 0 => simp [dpVorAux]
    | 1 => simp [dpVorAux]
    | k + 2 =>
      unfold dpVorAux
      rw [ih (k + 1) (by omega) (by omega), ih k (by omega) (by omega), phi2Ext_homog hc,
        ← mul_add, ← mul_add, mul_min_of_nonneg _ _ hc.le]

theorem dpVor_homog {m : ℕ} (t : Fin m → ℝ) {c : ℝ} (hc : 0 < c) :
    dpVor (fun i => c * t i) = c * dpVor t :=
  dpVorAux_homog t hc m le_rfl

theorem dpVorPrefix_homog {m : ℕ} (t : Fin m → ℝ) {c : ℝ} (hc : 0 < c) (k : Fin m) :
    dpVorPrefix (fun i => c * t i) k = c * dpVorPrefix t k :=
  dpVorAux_homog t hc (k.1 + 1) k.isLt

theorem dpVorAux_congr {m₁ m₂ : ℕ} (t₁ : Fin m₁ → ℝ) (t₂ : Fin m₂ → ℝ) (k : ℕ)
    (hk₁ : k ≤ m₁) (hk₂ : k ≤ m₂)
    (h : ∀ i : ℕ, (hi : i < k) → t₁ ⟨i, hi.trans_le hk₁⟩ = t₂ ⟨i, hi.trans_le hk₂⟩) :
    dpVorAux t₁ k hk₁ = dpVorAux t₂ k hk₂ := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => exact h 0 (by omega)
    | k + 2 =>
      unfold dpVorAux
      rw [ih (k + 1) (by omega) (by omega) (by omega) (fun i hi => h i (by omega)),
          ih k (by omega) (by omega) (by omega) (fun i hi => h i (by omega)),
          h (k + 1) (by omega), h k (by omega)]

theorem dpVorAux_eq_of_eq {m : ℕ} (t : Fin m → ℝ) {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) (h : a = b) :
    dpVorAux t a ha = dpVorAux t b hb := by
  subst h; rfl

/-- Subadditivity of `dpVor`: any split `[0..m₁-1] ∪ [m₁..m₁+k-1]` satisfies
`dpVor(0..m₁+k-1) ≤ dpVor(0..m₁-1) + dpVor(m₁..m₁+k-1)`. -/
theorem dpVorAux_subadd {m m₁ : ℕ} (t : Fin m → ℝ) (hm₁ : m₁ ≤ m) :
    ∀ k (hk : m₁ + k ≤ m),
      dpVorAux t (m₁ + k) hk ≤
        dpVorAux t m₁ hm₁ + dpVorAux (fun j : Fin (m - m₁) => t ⟨m₁ + j.1, by omega⟩) k (by omega) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    match k with
    | 0 => simp [dpVorAux]
    | 1 =>
      cases m₁ with
      | zero => simp [dpVorAux]
      | succ m₁' =>
        have hstep : dpVorAux t (m₁' + 1 + 1) hk ≤
            dpVorAux t (m₁' + 1) (by omega) + t ⟨m₁' + 1, by omega⟩ :=
          min_le_left _ _
        exact hstep
    | k + 2 =>
      have hstep1 : dpVorAux t (m₁ + (k + 2)) hk ≤
          dpVorAux t (m₁ + (k + 1)) (by omega) + t ⟨m₁ + (k + 1), by omega⟩ := by
        rw [dpVorAux_eq_of_eq t (b := (m₁ + k) + 2) hk (by omega) (by omega)]
        exact min_le_left _ _
      have hstep2 : dpVorAux t (m₁ + (k + 2)) hk ≤
          dpVorAux t (m₁ + k) (by omega) +
            phi2Ext (t ⟨m₁ + k, by omega⟩) (t ⟨m₁ + (k + 1), by omega⟩) := by
        rw [dpVorAux_eq_of_eq t (b := (m₁ + k) + 2) hk (by omega) (by omega)]
        exact min_le_right _ _
      have hih1 := ih (k + 1) (by omega) (by omega)
      have hih2 := ih k (by omega) (by omega)
      have hR : dpVorAux (fun j : Fin (m - m₁) => t ⟨m₁ + j.1, by omega⟩) (k + 2) (by omega) =
          min (dpVorAux (fun j : Fin (m - m₁) => t ⟨m₁ + j.1, by omega⟩) (k + 1) (by omega) +
                t ⟨m₁ + (k + 1), by omega⟩)
              (dpVorAux (fun j : Fin (m - m₁) => t ⟨m₁ + j.1, by omega⟩) k (by omega) +
                phi2Ext (t ⟨m₁ + k, by omega⟩) (t ⟨m₁ + (k + 1), by omega⟩)) := rfl
      rw [hR, add_min]
      exact le_min (by linarith) (by linarith)

/-- Exact additivity across a strict increase `t (m₁ - 1) < t m₁`:
no 2D Voronoi pair can straddle the cut `(m₁ - 1, m₁)`, so `dpVor` splits additively! -/
theorem dpVorAux_split_of_lt {m m₁ : ℕ} (t : Fin m → ℝ) (_ht : ∀ i, 0 < t i)
    (hm₁0 : 0 < m₁) (hm₁_lt : m₁ < m)
    (hlt : t ⟨m₁ - 1, by omega⟩ < t ⟨m₁, hm₁_lt⟩) :
    ∀ k (hk : m₁ + k ≤ m),
      dpVorAux t (m₁ + k) hk =
        dpVorAux t m₁ hm₁_lt.le +
          dpVorAux (fun j : Fin (m - m₁) => t ⟨m₁ + j.1, by omega⟩) k (by omega) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    match k with
    | 0 => simp [dpVorAux]
    | 1 =>
      have hstep : dpVorAux t (m₁ + 1) hk =
          min (dpVorAux t m₁ hm₁_lt.le + t ⟨m₁, hm₁_lt⟩)
              (dpVorAux t (m₁ - 1) (by omega) +
                phi2Ext (t ⟨m₁ - 1, by omega⟩) (t ⟨m₁, hm₁_lt⟩)) := by
        cases m₁ with
        | zero => omega
        | succ m₁' => rfl
      have hphi_eq : phi2Ext (t ⟨m₁ - 1, by omega⟩) (t ⟨m₁, hm₁_lt⟩) =
          t ⟨m₁ - 1, by omega⟩ + t ⟨m₁, hm₁_lt⟩ := by
        unfold phi2Ext
        have hnot : ¬ t ⟨m₁, hm₁_lt⟩ ≤ t ⟨m₁ - 1, by omega⟩ := not_le.mpr hlt
        simp [hnot]
      have hmono : dpVorAux t m₁ hm₁_lt.le ≤
          dpVorAux t (m₁ - 1) (by omega) + t ⟨m₁ - 1, by omega⟩ := by
        cases m₁ with
        | zero => omega
        | succ m₁' =>
          cases m₁' with
          | zero => simp [dpVorAux]
          | succ m₁'' => exact min_le_left _ _
      rw [hstep, hphi_eq]
      have hle : dpVorAux t m₁ hm₁_lt.le + t ⟨m₁, hm₁_lt⟩ ≤
          dpVorAux t (m₁ - 1) (by omega) + (t ⟨m₁ - 1, by omega⟩ + t ⟨m₁, hm₁_lt⟩) := by linarith
      rw [min_eq_left hle]
      simp [dpVorAux]
    | k + 2 =>
      have hstep : dpVorAux t (m₁ + (k + 2)) hk =
          min (dpVorAux t (m₁ + (k + 1)) (by omega) + t ⟨m₁ + (k + 1), by omega⟩)
              (dpVorAux t (m₁ + k) (by omega) +
                phi2Ext (t ⟨m₁ + k, by omega⟩) (t ⟨m₁ + (k + 1), by omega⟩)) := by
        rw [dpVorAux_eq_of_eq t (b := (m₁ + k) + 2) hk (by omega) (by omega)]
        rfl
      rw [hstep, ih (k + 1) (by omega) (by omega), ih k (by omega) (by omega)]
      have hR : dpVorAux (fun j : Fin (m - m₁) => t ⟨m₁ + j.1, by omega⟩) (k + 2) (by omega) =
          min (dpVorAux (fun j : Fin (m - m₁) => t ⟨m₁ + j.1, by omega⟩) (k + 1) (by omega) +
                t ⟨m₁ + (k + 1), by omega⟩)
              (dpVorAux (fun j : Fin (m - m₁) => t ⟨m₁ + j.1, by omega⟩) k (by omega) +
                phi2Ext (t ⟨m₁ + k, by omega⟩) (t ⟨m₁ + (k + 1), by omega⟩)) := rfl
      rw [hR, add_min, add_assoc, add_assoc]

theorem dpVorAux_continuousOn {m : ℕ} (k : ℕ) (hk : k ≤ m) :
    ContinuousOn (fun t : Fin m → ℝ => dpVorAux t k hk) {t : Fin m → ℝ | ∀ i, 0 < t i} := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact continuousOn_const
    | 1 => exact (continuous_apply (⟨0, hk⟩ : Fin m)).continuousOn
    | k + 2 =>
      have hc1 : ContinuousOn
          (fun t : Fin m → ℝ => dpVorAux t (k + 1) (by omega) + t ⟨k + 1, by omega⟩)
          {t | ∀ i, 0 < t i} :=
        (ih (k + 1) (by omega) (by omega)).add (continuous_apply (⟨k + 1, by omega⟩ : Fin m)).continuousOn
      have hpair : ContinuousOn
          (fun t : Fin m → ℝ => phi2Ext (t ⟨k, by omega⟩) (t ⟨k + 1, by omega⟩))
          {t | ∀ i, 0 < t i} := by
        have hcomp : ContinuousOn
            ((fun p : ℝ × ℝ => phi2Ext p.1 p.2) ∘
              fun t : Fin m → ℝ => (t ⟨k, by omega⟩, t ⟨k + 1, by omega⟩))
            {t | ∀ i, 0 < t i} :=
          phi2Ext_continuousOn.comp
            ((continuous_apply (⟨k, by omega⟩ : Fin m)).prodMk
              (continuous_apply (⟨k + 1, by omega⟩ : Fin m))).continuousOn
            (fun t ht => ht ⟨k, by omega⟩)
        exact hcomp
      have hc2 : ContinuousOn
          (fun t : Fin m → ℝ =>
            dpVorAux t k (by omega) + phi2Ext (t ⟨k, by omega⟩) (t ⟨k + 1, by omega⟩))
          {t | ∀ i, 0 < t i} :=
        (ih k (by omega) (by omega)).add hpair
      exact continuous_min.comp_continuousOn (hc1.prodMk hc2)

theorem dpVor_continuousOn {m : ℕ} :
    ContinuousOn (fun t : Fin m → ℝ => dpVor t) {t : Fin m → ℝ | ∀ i, 0 < t i} :=
  dpVorAux_continuousOn m le_rfl

theorem dpVorPrefix_continuousOn {m : ℕ} (k : Fin m) :
    ContinuousOn (fun t : Fin m → ℝ => dpVorPrefix t k) {t : Fin m → ℝ | ∀ i, 0 < t i} :=
  dpVorAux_continuousOn (k.1 + 1) k.isLt

/-! ### Universal 2D-Block Voronoi Nearest-Plane Rounding (`∀ E, ∀ n, ∀ j`) -/

/-- Gauss/HKZ-2 adjacent-pair reduction predicate for a basis `b` and its Gram–Schmidt vectors `bStar`:
at every adjacent pair `(i, i + 1)`, there exist `r : ℤ` and `μ : ℝ` such that
`b (i + 1) - r • b i - (bStar (i + 1) + μ • bStar i) ∈ span {b l | l < i}`,
`|μ| ≤ 1 / 2`, and `‖bStar i‖² ≤ ‖bStar (i + 1)‖² + μ² ‖bStar i‖²`. -/
def IsGaussPairReduced {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {j : ℕ}
    (b bStar : Fin j → E) : Prop :=
  ∀ (i : Fin j) (hi : i.1 + 1 < j),
    ∃ (r : ℤ) (μ : ℝ),
      b ⟨i.1 + 1, hi⟩ - (r : ℝ) • b i - (bStar ⟨i.1 + 1, hi⟩ + μ • bStar i) ∈
        Submodule.span ℝ (b '' {l : Fin j | l < i}) ∧
      |μ| ≤ 1 / 2 ∧
      ‖bStar i‖ ^ 2 ≤ ‖bStar ⟨i.1 + 1, hi⟩‖ ^ 2 + μ ^ 2 * ‖bStar i‖ ^ 2

/-- **Universal 2D-Block Voronoi Nearest-Plane Rounding (`voronoi2d_nearest_plane`):**
In any real inner product space `E`, if `(b, bStar)` is an orthogonal Gram–Schmidt basis with
non-zero `bStar i` satisfying `IsGaussPairReduced b bStar`, then EVERY `x ∈ span(range b)` admits
an integer vector `c : Fin j → ℤ` achieving the exact 2D-Block Voronoi DP covering bound:
`4 * ‖x - ∑ i, (c i : ℝ) • b i‖² ≤ dpVor (fun i => ‖bStar i‖²)`. -/
theorem voronoi2d_nearest_plane {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∀ {j : ℕ} (b bStar : Fin j → E)
      (_hb_pos : ∀ i : Fin j, 0 < ‖bStar i‖ ^ 2)
      (_horth : ∀ ⦃i k : Fin j⦄, i < k → inner ℝ (bStar i) (bStar k) = 0)
      (_hgs : ∀ k : Fin j, b k - bStar k ∈ Submodule.span ℝ (b '' {i : Fin j | i < k}))
      (_hgauss : IsGaussPairReduced b bStar)
      {x : E} (_hx : x ∈ Submodule.span ℝ (Set.range b)),
      ∃ c : Fin j → ℤ,
        4 * ‖x - ∑ i : Fin j, (c i : ℝ) • b i‖ ^ 2 ≤ dpVor (fun i : Fin j => ‖bStar i‖ ^ 2) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro b bStar hb_pos horth hgs hgauss x hx
    match j with
    | 0 =>
      have hrange : Set.range b = ∅ := Set.range_eq_empty b
      rw [hrange, Submodule.span_empty, Submodule.mem_bot] at hx
      refine ⟨Fin.elim0, ?_⟩
      simp [hx, dpVor, dpVorAux]
    | 1 =>
      obtain ⟨c, hc⟩ := babai_nearest_plane b bStar horth hgs hx
      refine ⟨c, ?_⟩
      have hsum : ∑ i : Fin 1, ‖bStar i‖ ^ 2 = dpVor (fun i : Fin 1 => ‖bStar i‖ ^ 2) := by
        simp [dpVor, dpVorAux]
      linarith
    | m + 2 =>
      let t : Fin (m + 2) → ℝ := fun i => ‖bStar i‖ ^ 2
      have hdp_eq : dpVor t =
          min (dpVorAux t (m + 1) (by omega) + t ⟨m + 1, by omega⟩)
              (dpVorAux t m (by omega) + phi2Ext (t ⟨m, by omega⟩) (t ⟨m + 1, by omega⟩)) := rfl
      -- Option 1: 1D Babai step at `m + 1` + IH on prefix `m + 1`
      have hopt1 : ∃ c : Fin (m + 2) → ℤ,
          4 * ‖x - ∑ i : Fin (m + 2), (c i : ℝ) • b i‖ ^ 2 ≤
            dpVorAux t (m + 1) (by omega) + t ⟨m + 1, by omega⟩ := by
        let b' : Fin (m + 1) → E := b ∘ Fin.castSucc
        let bStar' : Fin (m + 1) → E := bStar ∘ Fin.castSucc
        have hgs' : ∀ k : Fin (m + 1), b' k - bStar' k ∈ Submodule.span ℝ (b' '' {i | i < k}) := by
          intro k
          have himg : b '' {i : Fin (m + 2) | i < Fin.castSucc k} = b' '' {i : Fin (m + 1) | i < k} := by
            ext y; constructor
            · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i.1, (show i.1 < k.1 from hi).trans k.isLt⟩, hi, rfl⟩
            · rintro ⟨i, hi, rfl⟩; exact ⟨Fin.castSucc i, Fin.castSucc_lt_castSucc_iff.mpr hi, rfl⟩
          rw [← himg]; exact hgs (Fin.castSucc k)
        have hgauss' : IsGaussPairReduced b' bStar' := by
          intro i hi
          obtain ⟨r, μ, hmem, hμ, hgl⟩ := hgauss (Fin.castSucc i) (by dsimp; omega)
          have himg : b '' {l : Fin (m + 2) | l < Fin.castSucc i} = b' '' {l : Fin (m + 1) | l < i} := by
            ext y; constructor
            · rintro ⟨l, hl, rfl⟩; exact ⟨⟨l.1, (show l.1 < i.1 from hl).trans i.isLt⟩, hl, rfl⟩
            · rintro ⟨l, hl, rfl⟩; exact ⟨Fin.castSucc l, Fin.castSucc_lt_castSucc_iff.mpr hl, rfl⟩
          rw [himg] at hmem
          exact ⟨r, μ, hmem, hμ, hgl⟩
        have hrange_split : Set.range b = insert (b (Fin.last (m + 1))) (Set.range b') := by
          ext y; constructor
          · rintro ⟨i, rfl⟩
            rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
            · exact Or.inr ⟨i', rfl⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨i', rfl⟩)
            · exact ⟨Fin.last (m + 1), rfl⟩
            · exact ⟨Fin.castSucc i', rfl⟩
        rw [hrange_split, Submodule.mem_span_insert] at hx
        rcases hx with ⟨α, x₀, hx₀, rfl⟩
        let qz : ℤ := round α
        have hq_sq : (α - (qz : ℝ)) ^ 2 ≤ 1 / 4 := by
          have h := pow_le_pow_left₀ (abs_nonneg (α - (qz : ℝ))) (abs_sub_round α) 2
          rw [sq_abs] at h; linarith
        have himg_last : b '' {i : Fin (m + 2) | i < Fin.last (m + 1)} = Set.range b' := by
          ext y; constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i.1, hi⟩, rfl⟩
          · rintro ⟨i, rfl⟩; exact ⟨Fin.castSucc i, Fin.castSucc_lt_last i, rfl⟩
        have hdiff_last : b (Fin.last (m + 1)) - bStar (Fin.last (m + 1)) ∈ Submodule.span ℝ (Set.range b') := by
          rw [← himg_last]; exact hgs (Fin.last (m + 1))
        let x' : E := (α - (qz : ℝ)) • (b (Fin.last (m + 1)) - bStar (Fin.last (m + 1))) + x₀
        have hx' : x' ∈ Submodule.span ℝ (Set.range b') :=
          Submodule.add_mem _ (Submodule.smul_mem _ _ hdiff_last) hx₀
        obtain ⟨c', hc'⟩ := ih (m + 1) (by omega) b' bStar'
          (fun i => hb_pos i.castSucc)
          (fun i k hik => horth (Fin.castSucc_lt_castSucc_iff.mpr hik))
          hgs' hgauss' hx'
        let c : Fin (m + 2) → ℤ := Fin.snoc c' qz
        refine ⟨c, ?_⟩
        set rem : E := x' - ∑ i : Fin (m + 1), (c' i : ℝ) • b' i
        have hrem_span : rem ∈ Submodule.span ℝ (Set.range bStar') := by
          rw [← span_range_eq_span_bStar b' bStar' hgs']
          exact Submodule.sub_mem _ hx'
            (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
        have horth_rem : inner ℝ (bStar (Fin.last (m + 1))) rem = 0 := by
          let K : Submodule ℝ E := {
            carrier := {y | inner ℝ (bStar (Fin.last (m + 1))) y = 0}
            add_mem' := fun hy₁ hy₂ => by change inner ℝ _ (_ + _) = 0; rw [inner_add_right, hy₁, hy₂, add_zero]
            zero_mem' := inner_zero_right _
            smul_mem' := fun r _ hy => by change inner ℝ _ (r • _) = 0; rw [real_inner_smul_right, hy, mul_zero]
          }
          have hle : Submodule.span ℝ (Set.range bStar') ≤ K := by
            rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
            show inner ℝ (bStar (Fin.last (m + 1))) (bStar' i) = 0
            rw [real_inner_comm]; exact horth (Fin.castSucc_lt_last i)
          exact hle hrem_span
        have hsum_c : ∑ i : Fin (m + 2), (c i : ℝ) • b i =
            (∑ i : Fin (m + 1), (c' i : ℝ) • b' i) + (qz : ℝ) • b (Fin.last (m + 1)) := by
          rw [Fin.sum_univ_castSucc]; simp [c, b']
        have hres_eq : (α • b (Fin.last (m + 1)) + x₀) - ∑ i : Fin (m + 2), (c i : ℝ) • b i =
            (α - (qz : ℝ)) • bStar (Fin.last (m + 1)) + rem := by
          rw [hsum_c]; simp only [rem, x']; module
        have hpyth : ‖(α - (qz : ℝ)) • bStar (Fin.last (m + 1)) + rem‖ ^ 2 =
            (α - (qz : ℝ)) ^ 2 * ‖bStar (Fin.last (m + 1))‖ ^ 2 + ‖rem‖ ^ 2 := by
          rw [norm_add_sq_real, real_inner_smul_left, horth_rem, mul_zero, mul_zero, add_zero,
            norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hdp_congr : dpVor (fun i : Fin (m + 1) => ‖bStar' i‖ ^ 2) = dpVorAux t (m + 1) (by omega) :=
          dpVorAux_congr _ _ (m + 1) le_rfl (by omega) (fun _ _ => rfl)
        rw [hres_eq, hpyth]
        have hlast_le : 4 * ((α - (qz : ℝ)) ^ 2 * ‖bStar (Fin.last (m + 1))‖ ^ 2) ≤ t ⟨m + 1, by omega⟩ := by
          have : 4 * (α - (qz : ℝ)) ^ 2 ≤ 1 := by linarith
          have hlast : (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
          dsimp only [t]
          rw [hlast]
          nlinarith [sq_nonneg ‖bStar (Fin.last (m + 1))‖]
        linarith [hdp_congr ▸ hc']
      -- Check whether Option 1 already beats Option 2 (including whenever `t (m+1) > t m`)
      by_cases hle_pair : t ⟨m + 1, by omega⟩ ≤ t ⟨m, by omega⟩
      · -- Option 2: 2D Voronoi block step on `(m, m + 1)` + IH on prefix `m`
        have hopt2 : ∃ c : Fin (m + 2) → ℤ,
            4 * ‖x - ∑ i : Fin (m + 2), (c i : ℝ) • b i‖ ^ 2 ≤
              dpVorAux t m (by omega) + phi2Voronoi (t ⟨m, by omega⟩) (t ⟨m + 1, by omega⟩) := by
          let i0 : Fin (m + 2) := ⟨m, by omega⟩
          let i1 : Fin (m + 2) := ⟨m + 1, by omega⟩
          let emb : Fin m → Fin (m + 2) := fun i => ⟨i.1, by omega⟩
          let b'' : Fin m → E := fun i => b (emb i)
          let bStar'' : Fin m → E := fun i => bStar (emb i)
          have hgs'' : ∀ k : Fin m, b'' k - bStar'' k ∈ Submodule.span ℝ (b'' '' {i | i < k}) := by
            intro k
            have himg : b '' {i : Fin (m + 2) | i < emb k} = b'' '' {i : Fin m | i < k} := by
              ext y; constructor
              · rintro ⟨i, hi, rfl⟩
                have hi' : i.1 < k.1 := hi
                exact ⟨⟨i.1, hi'.trans k.isLt⟩, hi', rfl⟩
              · rintro ⟨i, hi, rfl⟩; exact ⟨emb i, hi, rfl⟩
            rw [← himg]; exact hgs (emb k)
          have hgauss'' : IsGaussPairReduced b'' bStar'' := by
            intro i hi
            obtain ⟨r, μ, hmem, hμ, hgl⟩ := hgauss (emb i) (by dsimp [emb]; omega)
            have himg : b '' {l : Fin (m + 2) | l < emb i} = b'' '' {l : Fin m | l < i} := by
              ext y; constructor
              · rintro ⟨l, hl, rfl⟩
                have hl' : l.1 < i.1 := hl
                exact ⟨⟨l.1, hl'.trans i.isLt⟩, hl', rfl⟩
              · rintro ⟨l, hl, rfl⟩; exact ⟨emb l, hl, rfl⟩
            rw [himg] at hmem
            exact ⟨r, μ, hmem, hμ, hgl⟩
          obtain ⟨r, μ, hmem_v, hμ_le, hgl⟩ := hgauss i0 (by dsimp [i0]; omega)
          let v : E := b i1 - (r : ℝ) • b i0
          -- Decompose `x ∈ span(range b)` as `a1 • v + a0 • b i0 + x₀` with `x₀ ∈ span(range b'')`
          have hrange_b : Set.range b = insert (b i1) (insert (b i0) (Set.range b'')) := by
            ext y; constructor
            · rintro ⟨i, rfl⟩
              by_cases h1 : i.1 = m + 1
              · left; congr 1; exact Fin.ext h1
              · by_cases h0 : i.1 = m
                · right; left; congr 1; exact Fin.ext h0
                · right; right; exact ⟨⟨i.1, by have := i.isLt; omega⟩, rfl⟩
            · rintro (rfl | rfl | ⟨i, rfl⟩)
              · exact ⟨i1, rfl⟩
              · exact ⟨i0, rfl⟩
              · exact ⟨emb i, rfl⟩
          rw [hrange_b, Submodule.mem_span_insert] at hx
          rcases hx with ⟨a1, y1, hy1, rfl⟩
          rw [Submodule.mem_span_insert] at hy1
          rcases hy1 with ⟨a0', x₀, hx₀, rfl⟩
          set a0 : ℝ := a0' + a1 * (r : ℝ)
          have hx_decomp : a1 • b i1 + (a0' • b i0 + x₀) = a0 • b i0 + a1 • v + x₀ := by
            dsimp only [v, a0]; module
          -- Apply `Hkz3Pooling.voronoi2_gauss_bound` to `(a0 + a1 * μ, a1)`!
          obtain ⟨k0, k1, hvor_le, _⟩ :=
            voronoi2_gauss_bound (hb_pos i0) (hb_pos i1) hle_pair hμ_le hgl (a0 + a1 * μ) a1
          -- Residual projected into `span(range b'')`
          have himg_m : b '' {l : Fin (m + 2) | l < i0} = Set.range b'' := by
            ext y; constructor
            · rintro ⟨l, hl, rfl⟩; exact ⟨⟨l.1, hl⟩, rfl⟩
            · rintro ⟨l, rfl⟩; exact ⟨emb l, l.isLt, rfl⟩
          have hdiff0 : b i0 - bStar i0 ∈ Submodule.span ℝ (Set.range b'') := by
            rw [← himg_m]; exact hgs i0
          have hdiffv : v - (bStar i1 + μ • bStar i0) ∈ Submodule.span ℝ (Set.range b'') := by
            rw [← himg_m]; exact hmem_v
          let x' : E := (a0 - (k0 : ℝ)) • (b i0 - bStar i0) +
              (a1 - (k1 : ℝ)) • (v - (bStar i1 + μ • bStar i0)) + x₀
          have hx' : x' ∈ Submodule.span ℝ (Set.range b'') :=
            Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hdiff0)
              (Submodule.smul_mem _ _ hdiffv)) hx₀
          obtain ⟨c'', hc''⟩ := ih m (by omega) b'' bStar''
            (fun i => hb_pos (emb i))
            (fun i k hik => horth (show emb i < emb k from hik))
            hgs'' hgauss'' hx'
          let c : Fin (m + 2) → ℤ := fun i =>
            if hi : i.1 < m then c'' ⟨i.1, hi⟩
            else if i.1 = m then k0 - k1 * r
            else k1
          refine ⟨c, ?_⟩
          set rem : E := x' - ∑ i : Fin m, (c'' i : ℝ) • b'' i
          have hrem_span : rem ∈ Submodule.span ℝ (Set.range bStar'') := by
            rw [← span_range_eq_span_bStar b'' bStar'' hgs'']
            exact Submodule.sub_mem _ hx'
              (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
          have horth_rem0 : inner ℝ (bStar i0) rem = 0 := by
            let K : Submodule ℝ E := {
              carrier := {y | inner ℝ (bStar i0) y = 0}
              add_mem' := fun hy₁ hy₂ => by change inner ℝ _ (_ + _) = 0; rw [inner_add_right, hy₁, hy₂, add_zero]
              zero_mem' := inner_zero_right _
              smul_mem' := fun s _ hy => by change inner ℝ _ (s • _) = 0; rw [real_inner_smul_right, hy, mul_zero]
            }
            have hle : Submodule.span ℝ (Set.range bStar'') ≤ K := by
              rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
              show inner ℝ (bStar i0) (bStar'' i) = 0
              rw [real_inner_comm]; exact horth (show emb i < i0 from i.isLt)
            exact hle hrem_span
          have horth_rem1 : inner ℝ (bStar i1) rem = 0 := by
            let K : Submodule ℝ E := {
              carrier := {y | inner ℝ (bStar i1) y = 0}
              add_mem' := fun hy₁ hy₂ => by change inner ℝ _ (_ + _) = 0; rw [inner_add_right, hy₁, hy₂, add_zero]
              zero_mem' := inner_zero_right _
              smul_mem' := fun s _ hy => by change inner ℝ _ (s • _) = 0; rw [real_inner_smul_right, hy, mul_zero]
            }
            have hle : Submodule.span ℝ (Set.range bStar'') ≤ K := by
              rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
              show inner ℝ (bStar i1) (bStar'' i) = 0
              rw [real_inner_comm]
              exact horth (Fin.mk_lt_mk.mpr (by omega))
            exact hle hrem_span
          have h01 : inner ℝ (bStar i0) (bStar i1) = 0 :=
            horth (Fin.mk_lt_mk.mpr (by omega))
          have hsum_c : ∑ i : Fin (m + 2), (c i : ℝ) • b i =
              (∑ i : Fin m, (c'' i : ℝ) • b'' i) + (k0 : ℝ) • b i0 + (k1 : ℝ) • v := by
            rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
            have hc_pre : ∑ i : Fin m, (c i.castSucc.castSucc : ℝ) • b i.castSucc.castSucc =
                ∑ i : Fin m, (c'' i : ℝ) • b'' i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hi : i.castSucc.castSucc.1 < m := i.isLt
              have hci : c i.castSucc.castSucc = c'' i := by
                dsimp only [c]; simp only [hi, ↓reduceDIte]; rfl
              have hbi : b i.castSucc.castSucc = b'' i := rfl
              rw [hci, hbi]
            have hc_m : (c (Fin.last m).castSucc : ℝ) = (k0 : ℝ) - (k1 : ℝ) * (r : ℝ) := by
              have hci : c (Fin.last m).castSucc = k0 - k1 * r := by simp [c]
              rw [hci]; push_cast; ring
            have hc_m1 : (c (Fin.last (m + 1)) : ℝ) = (k1 : ℝ) := by
              have hci : c (Fin.last (m + 1)) = k1 := by simp [c]
              rw [hci]
            have hb_m : b (Fin.last m).castSucc = b i0 := rfl
            have hb_m1 : b (Fin.last (m + 1)) = b i1 := rfl
            rw [hc_pre, hc_m, hc_m1, hb_m, hb_m1]
            dsimp only [v]; module
          set α0 : ℝ := a0 + a1 * μ - (k0 : ℝ) - (k1 : ℝ) * μ
          set α1 : ℝ := a1 - (k1 : ℝ)
          have hres_eq : (a1 • b i1 + (a0' • b i0 + x₀)) - ∑ i : Fin (m + 2), (c i : ℝ) • b i =
              α0 • bStar i0 + α1 • bStar i1 + rem := by
            rw [hx_decomp, hsum_c]
            simp only [rem, x', α0, α1]
            module
          have hpyth : ‖α0 • bStar i0 + α1 • bStar i1 + rem‖ ^ 2 =
              α0 ^ 2 * ‖bStar i0‖ ^ 2 + α1 ^ 2 * ‖bStar i1‖ ^ 2 + ‖rem‖ ^ 2 := by
            have h12 : inner ℝ (α0 • bStar i0 + α1 • bStar i1) rem = 0 := by
              rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, horth_rem0, horth_rem1]
              ring
            rw [norm_add_sq_real, h12, mul_zero, add_zero,
              norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h01,
              mul_zero, mul_zero, mul_zero, add_zero,
              norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
              sq_abs, sq_abs]
          have hdp_congr : dpVor (fun i : Fin m => ‖bStar'' i‖ ^ 2) = dpVorAux t m (by omega) :=
            dpVorAux_congr _ _ m le_rfl (by omega) (fun _ _ => rfl)
          rw [hres_eq, hpyth]
          linarith [hvor_le, hdp_congr ▸ hc'']
        rw [hdp_eq]
        unfold phi2Ext
        simp only [hle_pair, ↓reduceIte]
        by_cases hcmp : dpVorAux t (m + 1) (by omega) + t ⟨m + 1, by omega⟩ ≤
            dpVorAux t m (by omega) + phi2Voronoi (t ⟨m, by omega⟩) (t ⟨m + 1, by omega⟩)
        · rw [min_eq_left hcmp]; exact hopt1
        · rw [min_eq_right (le_of_not_ge hcmp)]; exact hopt2
      · -- When `t (m+1) > t m`, Option 1 already achieves `dpVor t`!
        rw [hdp_eq]
        have hphi_eq : phi2Ext (t ⟨m, by omega⟩) (t ⟨m + 1, by omega⟩) =
            t ⟨m, by omega⟩ + t ⟨m + 1, by omega⟩ := by
          unfold phi2Ext; simp [hle_pair]
        have hmono : dpVorAux t (m + 1) (by omega) ≤ dpVorAux t m (by omega) + t ⟨m, by omega⟩ := by
          cases m with
          | zero => simp [dpVorAux]
          | succ m' => exact min_le_left _ _
        rw [hphi_eq, min_eq_left (by linarith)]
        exact hopt1

/-- Weighted 2D-Block Voronoi Nearest-Plane Rounding (`nearest_plane_voronoi2d_weighted`):
direct upgrade of `WeightedRounding.nearest_plane_weighted` replacing `∑ wNormSq q (bStar i)` with
`dpVor (fun i => wNormSq q (bStar i))`. -/
theorem nearest_plane_voronoi2d_weighted {n j : ℕ} (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (v : Fin n → ℝ) (z : Fin j → (Fin n → ℤ))
    (V : Submodule ℝ (Fin n → ℝ))
    (hzV : ∀ i : Fin j, (fun k => (z i k : ℝ)) ∈ V)
    (hV_le : V ≤ Submodule.span ℝ (insert v (Set.range fun i : Fin j => fun k => (z i k : ℝ))))
    (bStar : Fin j → (Fin n → ℝ))
    (hb_pos : ∀ i : Fin j, 0 < wNormSq q (bStar i))
    (horth : ∀ ⦃i k : Fin j⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff q v (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i => wProjOff q v (fun m => (z i m : ℝ))) '' {i : Fin j | i < k}))
    (hgauss : ∀ (i : Fin j) (hi : i.1 + 1 < j),
      ∃ (r : ℤ) (μ : ℝ),
        wProjOff q v (fun m => (z ⟨i.1 + 1, hi⟩ m : ℝ)) - (r : ℝ) • wProjOff q v (fun m => (z i m : ℝ)) -
            (bStar ⟨i.1 + 1, hi⟩ + μ • bStar i) ∈
          Submodule.span ℝ ((fun l => wProjOff q v (fun m => (z l m : ℝ))) '' {l : Fin j | l < i}) ∧
        |μ| ≤ 1 / 2 ∧
        wNormSq q (bStar i) ≤ wNormSq q (bStar ⟨i.1 + 1, hi⟩) + μ ^ 2 * wNormSq q (bStar i))
    {θ : Fin n → ℝ} (hθ : θ ∈ V) :
    ∃ z_sum : Fin n → ℤ,
      (θ - fun k => (z_sum k : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q v (θ - fun k => (z_sum k : ℝ))) ≤
        (1 / 4 : ℝ) * dpVor (fun i : Fin j => wNormSq q (bStar i)) := by
  let zR : Fin j → (Fin n → ℝ) := fun i k => (z i k : ℝ)
  let b : Fin j → (Fin n → ℝ) := fun i => wProjOff q v (zR i)
  let Φ := weightEquiv q hq
  let bE : Fin j → EuclideanSpace ℝ (Fin n) := fun i => Φ (b i)
  let bStarE : Fin j → EuclideanSpace ℝ (Fin n) := fun i => Φ (bStar i)
  have hnorm_eq : ∀ i : Fin j, ‖bStarE i‖ ^ 2 = wNormSq q (bStar i) :=
    fun i => (wNormSq_eq_norm_sq q hq (bStar i)).symm
  have horthE : ∀ ⦃i k : Fin j⦄, i < k → inner ℝ (bStarE i) (bStarE k) = 0 := by
    intro i k hik; rw [← wInner_eq_inner q hq]; exact horth hik
  have hgsE : ∀ k : Fin j, bE k - bStarE k ∈ Submodule.span ℝ (bE '' {i : Fin j | i < k}) := by
    intro k
    have hmem := Submodule.mem_map_of_mem (f := Φ.toLinearMap) (hgs k)
    rw [Submodule.map_span] at hmem
    have himg : (Φ.toLinearMap : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ''
        (b '' {i : Fin j | i < k}) = bE '' {i : Fin j | i < k} := by rw [← Set.image_comp]; rfl
    rw [himg] at hmem
    simpa [bE, bStarE, map_sub] using hmem
  have hgaussE : IsGaussPairReduced bE bStarE := by
    intro i hi
    obtain ⟨r, μ, hmem, hμ, hgl⟩ := hgauss i hi
    refine ⟨r, μ, ?_, hμ, by simpa [hnorm_eq] using hgl⟩
    have hmem' := Submodule.mem_map_of_mem (f := Φ.toLinearMap) hmem
    rw [Submodule.map_span] at hmem'
    have himg : (Φ.toLinearMap : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ''
        (b '' {l : Fin j | l < i}) = bE '' {l : Fin j | l < i} := by rw [← Set.image_comp]; rfl
    rw [himg] at hmem'
    simpa [bE, bStarE, map_sub, map_add, map_smul] using hmem'
  have hθ_proj_span : wProjOff q v θ ∈ Submodule.span ℝ (Set.range b) := by
    have hmap := Submodule.mem_map_of_mem (f := wProjOffLinear q v) (hV_le hθ)
    rw [Submodule.map_span] at hmap
    have hle : Submodule.span ℝ ((wProjOffLinear q v : (Fin n → ℝ) → (Fin n → ℝ)) ''
        insert v (Set.range zR)) ≤ Submodule.span ℝ (Set.range b) := by
      rw [Submodule.span_le]; rintro _ ⟨w, hw | ⟨i, rfl⟩, rfl⟩
      · subst hw; simp [wProjOff_self hq]
      · exact Submodule.subset_span ⟨i, rfl⟩
    exact hle hmap
  have hxE : Φ (wProjOff q v θ) ∈ Submodule.span ℝ (Set.range bE) := by
    have hmap := Submodule.mem_map_of_mem (f := Φ.toLinearMap) hθ_proj_span
    rw [Submodule.map_span] at hmap
    have himg : (Φ.toLinearMap : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' Set.range b =
        Set.range bE := by rw [← Set.range_comp]; rfl
    rwa [himg] at hmap
  obtain ⟨c, hc⟩ := voronoi2d_nearest_plane bE bStarE
    (fun i => by rw [hnorm_eq]; exact hb_pos i) horthE hgsE hgaussE hxE
  let z_sum : Fin n → ℤ := ∑ i : Fin j, c i • z i
  have hz_sum_cast : (fun k => (z_sum k : ℝ)) = ∑ i : Fin j, (c i : ℝ) • zR i := by
    ext k; simp [z_sum, zR, Finset.sum_apply]
  have hz_sum_V : (fun k => (z_sum k : ℝ)) ∈ V := by
    rw [hz_sum_cast]
    exact Submodule.sum_mem V fun i _ => Submodule.smul_mem V (c i : ℝ) (hzV i)
  refine ⟨z_sum, Submodule.sub_mem V hθ hz_sum_V, ?_⟩
  have hproj_eq : wProjOff q v (θ - fun k => (z_sum k : ℝ)) =
      wProjOff q v θ - ∑ i : Fin j, (c i : ℝ) • b i := by
    rw [hz_sum_cast, ← wProjOffLinear_apply, map_sub, map_sum]; simp [b]
  have hΦ_eq : Φ (wProjOff q v (θ - fun k => (z_sum k : ℝ))) =
      Φ (wProjOff q v θ) - ∑ i : Fin j, (c i : ℝ) • bE i := by
    rw [hproj_eq, map_sub, map_sum]; simp [bE]
  rw [wNormSq_eq_norm_sq q hq, hΦ_eq]
  have hdp_eq : dpVor (fun i : Fin j => ‖bStarE i‖ ^ 2) = dpVor (fun i : Fin j => wNormSq q (bStar i)) :=
    dpVorAux_congr _ _ j le_rfl le_rfl (fun i hi => hnorm_eq ⟨i, hi⟩)
  linarith [hdp_eq ▸ hc]

/-- **Theorem G (T1) with 2D-Block Voronoi Rounding Discharged (`theorem_G_T1_voronoi2d_of_gs`):**
Direct upgrade of `WeightedRounding.theorem_G_T1_of_gs` replacing `∑ wNormSq q (bStar i)` with
`dpVor (fun i => wNormSq q (bStar i))` — yielding `4 * (δ - 1 / (n + 1))² < dpVor t`! -/
theorem theorem_G_T1_voronoi2d_of_gs {n j : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (z : Fin j → (Fin n → ℤ))
    (V : Submodule ℝ (Fin n → ℝ))
    (hV : V = Submodule.span ℝ
      (insert (fun k => (v k : ℝ)) (Set.range fun i : Fin j => fun k => (z i k : ℝ))))
    (bStar : Fin j → (Fin n → ℝ))
    (hb_pos : ∀ i : Fin j, 0 < wNormSq q (bStar i))
    (horth : ∀ ⦃i k : Fin j⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff q (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ
          ((fun i => wProjOff q (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) ''
            {i : Fin j | i < k}))
    (hgauss : ∀ (i : Fin j) (hi : i.1 + 1 < j),
      ∃ (r : ℤ) (μ : ℝ),
        wProjOff q (fun m => (v m : ℝ)) (fun m => (z ⟨i.1 + 1, hi⟩ m : ℝ)) -
            (r : ℝ) • wProjOff q (fun m => (v m : ℝ)) (fun m => (z i m : ℝ)) -
            (bStar ⟨i.1 + 1, hi⟩ + μ • bStar i) ∈
          Submodule.span ℝ
            ((fun l => wProjOff q (fun m => (v m : ℝ)) (fun m => (z l m : ℝ))) ''
              {l : Fin j | l < i}) ∧
        |μ| ≤ 1 / 2 ∧
        wNormSq q (bStar i) ≤ wNormSq q (bStar ⟨i.1 + 1, hi⟩) + μ ^ 2 * wNormSq q (bStar i))
    (S : Finset (Fin n))
    {δ : ℝ} (hgδ : 1 / ((n : ℝ) + 1) ≤ δ)
    (hmargin : ∃ θ ∈ V,
      (∀ k ∉ S,
        1 / ((n : ℝ) + 1) +
          (δ - 1 / ((n : ℝ) + 1)) *
            Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)))
    (hS : S.Nonempty →
      Real.sqrt 2 * (δ - 1 / ((n : ℝ) + 1)) ≤ 1 / 2 - 1 / ((n : ℝ) + 1)) :
    4 * (δ - 1 / ((n : ℝ) + 1)) ^ 2 < dpVor (fun i : Fin j => wNormSq q (bStar i)) := by
  have hvV : (fun k => (v k : ℝ)) ∈ V := by rw [hV]; exact Submodule.subset_span (Set.mem_insert _ _)
  have hzV : ∀ i : Fin j, (fun k => (z i k : ℝ)) ∈ V := by
    intro i; rw [hV]; exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have htSum0 : 0 ≤ dpVor (fun i : Fin j => wNormSq q (bStar i)) :=
    dpVorAux_nonneg _ hb_pos j le_rfl
  refine theorem_G_T1_tSum_gt hv q hq hq2 V hvV S htSum0 hgδ hmargin hS ?_
  intro θ hθ
  rcases nearest_plane_voronoi2d_weighted q hq (fun k => (v k : ℝ)) z V hzV hV.le bStar
      hb_pos horth hgs hgauss hθ with ⟨z_sum, hz_mem, hnorm⟩
  exact ⟨z_sum, hz_mem, by linarith⟩

end Voronoi2DDP

/-! ## §2  Exact Secant Linear Bound (`φ₂ ≤ (8/3) t₁ - (2/3) t₀`) & Interior Monotonicity (`∀ m`) -/

section SecantAndMonotonicity

/-- **Exact Secant Upper Bound on `φ₂(t₀, t₁)` (`phi2Voronoi_le_secant`):**
For all `0 < t₀` and `(3/4) t₀ ≤ t₁ ≤ t₀`:
`φ₂(t₀, t₁) = 2 t₀ / (1 + √(1 - t₁ / t₀)) ≤ (8 / 3) t₁ - (2 / 3) t₀`.
Exact at both endpoints `t₁ = (3/4) t₀` (`4/3 t₀`) and `t₁ = t₀` (`2 t₀`). -/
theorem phi2Voronoi_le_secant {t0 t1 : ℝ} (ht0 : 0 < t0)
    (hlo : (3 / 4 : ℝ) * t0 ≤ t1) (hhi : t1 ≤ t0) :
    phi2Voronoi t0 t1 ≤ (8 / 3 : ℝ) * t1 - (2 / 3 : ℝ) * t0 := by
  set r : ℝ := Real.sqrt (1 - t1 / t0)
  have h1mq_nn : 0 ≤ 1 - t1 / t0 := sub_nonneg.mpr ((div_le_one ht0).mpr hhi)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - t1 / t0 := Real.sq_sqrt h1mq_nn
  have hr_le : r ≤ 1 / 2 := by
    have hq : (3 / 4 : ℝ) ≤ t1 / t0 := (le_div_iff₀ ht0).mpr hlo
    have h1 : 1 - t1 / t0 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt h1
  have ht1_eq : t1 = (1 - r ^ 2) * t0 := by
    have : t1 / t0 = 1 - r ^ 2 := by linarith
    calc t1 = (t1 / t0) * t0 := (div_mul_cancel₀ t1 ht0.ne').symm
      _ = (1 - r ^ 2) * t0 := by rw [this]
  have h1pr : 0 < 1 + r := by linarith
  unfold phi2Voronoi
  change 2 * t0 / (1 + r) ≤ (8 / 3 : ℝ) * t1 - (2 / 3 : ℝ) * t0
  rw [div_le_iff₀ h1pr, ht1_eq]
  have hid : ((8 / 3 : ℝ) * ((1 - r ^ 2) * t0) - (2 / 3 : ℝ) * t0) * (1 + r) - 2 * t0 =
      (2 / 3 : ℝ) * t0 * r * (1 - 2 * r) * (3 + 2 * r) := by ring
  have hnn : 0 ≤ (2 / 3 : ℝ) * t0 * r * (1 - 2 * r) * (3 + 2 * r) := by
    have h1 : 0 ≤ 1 - 2 * r := by linarith
    have h2 : 0 ≤ 3 + 2 * r := by linarith
    positivity
  linarith

/-- Averaged even/odd secant linear form `secantSum`:
- `m = 0`: `0`
- `m = 1`: `t 0`
- `m ≥ 2`: `(1 / 6) * t 0 + (∑ i with 0 < i < m - 1, t i) + (11 / 6) * t (m - 1)`. -/
noncomputable def secantSum {m : ℕ} (t : Fin m → ℝ) : ℝ :=
  if m ≤ 1 then
    ∑ i : Fin m, t i
  else
    ∑ i : Fin m,
      (if i.1 = 0 then (1 / 6 : ℝ) else if i.1 + 1 = m then (11 / 6 : ℝ) else 1) * t i

/-- Exact `secantSum` weight at index `i : Fin m` (`m ≥ 2`): `1/6` at `0`, `11/6` at `m - 1`, `1` in interior. -/
def secantWeightQ (m : ℕ) (i : Fin m) : ℚ :=
  if i.1 = 0 then 1 / 6 else if i.1 + 1 = m then 11 / 6 else 1

/-- Even-start 2D pairing bound on `0..k-1`: pairs `(0,1), (2,3), ...` (+ `t (k-1)` if `k` odd). -/
noncomputable def evenPairSum {m : ℕ} (t : Fin m → ℝ) : (k : ℕ) → k ≤ m → ℝ
  | 0, _ => 0
  | 1, h => t ⟨0, h⟩
  | k + 2, h =>
      if k % 2 = 0 then
        evenPairSum t k (by omega) + phi2Ext (t ⟨k, by omega⟩) (t ⟨k + 1, by omega⟩)
      else
        evenPairSum t (k + 1) (by omega) + t ⟨k + 1, by omega⟩

/-- Odd-start 2D pairing bound on `0..k-1`: `t 0` + pairs `(1,2), (3,4), ...` (+ `t (k-1)` if `k` even). -/
noncomputable def oddPairSum {m : ℕ} (t : Fin m → ℝ) : (k : ℕ) → k ≤ m → ℝ
  | 0, _ => 0
  | 1, h => t ⟨0, h⟩
  | k + 2, h =>
      if k % 2 = 1 then
        oddPairSum t k (by omega) + phi2Ext (t ⟨k, by omega⟩) (t ⟨k + 1, by omega⟩)
      else
        oddPairSum t (k + 1) (by omega) + t ⟨k + 1, by omega⟩

theorem dpVorAux_le_evenPairSum {m : ℕ} (t : Fin m → ℝ) :
    ∀ k (hk : k ≤ m), dpVorAux t k hk ≤ evenPairSum t k hk := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    match k with
    | 0 => simp [dpVorAux, evenPairSum]
    | 1 => simp [dpVorAux, evenPairSum]
    | k + 2 =>
      unfold dpVorAux evenPairSum
      split_ifs
      · exact le_trans (min_le_right _ _) (by linarith [ih k (by omega) (by omega)])
      · exact le_trans (min_le_left _ _) (by linarith [ih (k + 1) (by omega) (by omega)])

theorem dpVorAux_le_oddPairSum {m : ℕ} (t : Fin m → ℝ) :
    ∀ k (hk : k ≤ m), dpVorAux t k hk ≤ oddPairSum t k hk := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    match k with
    | 0 => simp [dpVorAux, oddPairSum]
    | 1 => simp [dpVorAux, oddPairSum]
    | k + 2 =>
      unfold dpVorAux oddPairSum
      split_ifs
      · exact le_trans (min_le_right _ _) (by linarith [ih k (by omega) (by omega)])
      · exact le_trans (min_le_left _ _) (by linarith [ih (k + 1) (by omega) (by omega)])

/-- Exact sum `evenPairSum + oddPairSum` upper bound via `phi2Voronoi_le_secant` for any
antitone HKZ-2 sequence `t`: `evenPairSum t k + oddPairSum t k ≤ 2 * secantSum (prefix k)`. -/
private theorem even_add_odd_le_two_secant {m : ℕ} (t : Fin m → ℝ)
    (ht_pos : ∀ i, 0 < t i)
    (hanti : ∀ (i : Fin m) (hi : i.1 + 1 < m), t ⟨i.1 + 1, hi⟩ ≤ t i)
    (ht2 : ∀ (i : Fin m) (hi : i.1 + 1 < m), 3 * t i ≤ 4 * t ⟨i.1 + 1, hi⟩) :
    ∀ k (hk2 : 2 ≤ k) (hk : k ≤ m),
      evenPairSum t k hk + oddPairSum t k hk ≤
        (1 / 3 : ℝ) * t ⟨0, by omega⟩ +
        2 * (∑ i : Fin (k - 2), t ⟨i.1 + 1, by omega⟩) +
        (11 / 3 : ℝ) * t ⟨k - 1, by omega⟩ := by
  have hphi_sec : ∀ j (hj : j + 1 < m),
      phi2Ext (t ⟨j, by omega⟩) (t ⟨j + 1, hj⟩) ≤
        (8 / 3 : ℝ) * t ⟨j + 1, hj⟩ - (2 / 3 : ℝ) * t ⟨j, by omega⟩ := by
    intro j hj
    have hle := hanti ⟨j, by omega⟩ hj
    have hlo : (3 / 4 : ℝ) * t ⟨j, by omega⟩ ≤ t ⟨j + 1, hj⟩ := by linarith [ht2 ⟨j, by omega⟩ hj]
    unfold phi2Ext
    simp only [hle, ↓reduceIte]
    exact phi2Voronoi_le_secant (ht_pos _) hlo hle
  intro k
  induction k with
  | zero => intro hk2; omega
  | succ k' ih =>
    intro hk2 hk
    match k' with
    | 0 => omega
    | 1 =>
      have h0 : evenPairSum t 2 hk = phi2Ext (t ⟨0, by omega⟩) (t ⟨1, by omega⟩) := by
        simp [evenPairSum]
      have h1 : oddPairSum t 2 hk = t ⟨0, by omega⟩ + t ⟨1, by omega⟩ := by
        simp [oddPairSum]
      rw [h0, h1]
      have hsec := hphi_sec 0 (by omega)
      have hsum0 : ∑ i : Fin (2 - 2), t ⟨i.1 + 1, by omega⟩ = 0 := by simp
      rw [hsum0]
      linarith
    | k'' + 2 =>
      -- Step from `k'' + 2` to `k'' + 3`: one of even/odd adds a 2D pair `(k''+1, k''+2)` and the other adds `t (k''+2)`!
      have hih := ih (by omega) (by omega)
      have hidx1 : (⟨k'' + 2 - 1, by omega⟩ : Fin m) = ⟨k'' + 1, by omega⟩ :=
        Fin.ext (show k'' + 2 - 1 = k'' + 1 by omega)
      have hidx2 : (⟨k'' + 3 - 1, by omega⟩ : Fin m) = ⟨k'' + 2, by omega⟩ :=
        Fin.ext (show k'' + 3 - 1 = k'' + 2 by omega)
      rw [hidx1] at hih
      have hsec := hphi_sec (k'' + 1) (by omega)
      have hsum_step : ∑ i : Fin (k'' + 1), t ⟨i.1 + 1, by omega⟩ =
          (∑ i : Fin k'', t ⟨i.1 + 1, by omega⟩) + t ⟨k'' + 1, by omega⟩ := by
        rw [Fin.sum_univ_castSucc]; rfl
      by_cases hpar : (k'' + 1) % 2 = 0
      · -- `evenPairSum (k''+3)` takes pair `(k''+1, k''+2)`, `oddPairSum (k''+3)` takes singleton `t (k''+2)`
        -- Meanwhile at `k''+2`, `evenPairSum (k''+2) = evenPairSum (k''+1) + t (k''+1)`!
        have hev_prev : evenPairSum t (k'' + 2) (by omega) =
            evenPairSum t (k'' + 1) (by omega) + t ⟨k'' + 1, by omega⟩ := by
          conv_lhs => unfold evenPairSum
          have hodd : k'' % 2 ≠ 0 := by omega
          simp [hodd]
        have hev_cur : evenPairSum t (k'' + 3) hk =
            evenPairSum t (k'' + 1) (by omega) +
              phi2Ext (t ⟨k'' + 1, by omega⟩) (t ⟨k'' + 2, by omega⟩) := by
          conv_lhs => unfold evenPairSum
          simp [hpar]
        have hodd_cur : oddPairSum t (k'' + 3) hk =
            oddPairSum t (k'' + 2) (by omega) + t ⟨k'' + 2, by omega⟩ := by
          conv_lhs => unfold oddPairSum
          have hne : (k'' + 1) % 2 ≠ 1 := by omega
          simp [hne]
        have hcomb : evenPairSum t (k'' + 3) hk + oddPairSum t (k'' + 3) hk =
            (evenPairSum t (k'' + 2) (by omega) + oddPairSum t (k'' + 2) (by omega)) -
              t ⟨k'' + 1, by omega⟩ +
              phi2Ext (t ⟨k'' + 1, by omega⟩) (t ⟨k'' + 2, by omega⟩) +
              t ⟨k'' + 2, by omega⟩ := by
          linarith [hev_prev, hev_cur, hodd_cur]
        have hsum' : ∑ i : Fin (k'' + 3 - 2), t ⟨i.1 + 1, by omega⟩ =
            (∑ i : Fin (k'' + 2 - 2), t ⟨i.1 + 1, by omega⟩) + t ⟨k'' + 1, by omega⟩ := hsum_step
        rw [hcomb, hsum', hidx2]
        linarith
      · -- `oddPairSum (k''+3)` takes pair `(k''+1, k''+2)`, `evenPairSum (k''+3)` takes singleton `t (k''+2)`
        have hpar1 : (k'' + 1) % 2 = 1 := by omega
        have hodd_prev : oddPairSum t (k'' + 2) (by omega) =
            oddPairSum t (k'' + 1) (by omega) + t ⟨k'' + 1, by omega⟩ := by
          conv_lhs => unfold oddPairSum
          have hev : k'' % 2 ≠ 1 := by omega
          simp [hev]
        have hodd_cur : oddPairSum t (k'' + 3) hk =
            oddPairSum t (k'' + 1) (by omega) +
              phi2Ext (t ⟨k'' + 1, by omega⟩) (t ⟨k'' + 2, by omega⟩) := by
          conv_lhs => unfold oddPairSum
          simp [hpar1]
        have hev_cur : evenPairSum t (k'' + 3) hk =
            evenPairSum t (k'' + 2) (by omega) + t ⟨k'' + 2, by omega⟩ := by
          conv_lhs => unfold evenPairSum
          simp [hpar]
        have hcomb : evenPairSum t (k'' + 3) hk + oddPairSum t (k'' + 3) hk =
            (evenPairSum t (k'' + 2) (by omega) + oddPairSum t (k'' + 2) (by omega)) -
              t ⟨k'' + 1, by omega⟩ +
              phi2Ext (t ⟨k'' + 1, by omega⟩) (t ⟨k'' + 2, by omega⟩) +
              t ⟨k'' + 2, by omega⟩ := by
          linarith [hodd_prev, hodd_cur, hev_cur]
        have hsum' : ∑ i : Fin (k'' + 3 - 2), t ⟨i.1 + 1, by omega⟩ =
            (∑ i : Fin (k'' + 2 - 2), t ⟨i.1 + 1, by omega⟩) + t ⟨k'' + 1, by omega⟩ := hsum_step
        rw [hcomb, hsum', hidx2]
        linarith

/-- **Key Averaged-Pairing Bound (`dpVor_le_secantSum`):**
For EVERY `m ≥ 2` and EVERY positive antitone HKZ-2 sequence `t : Fin m → ℝ`:
`dpVor t ≤ secantSum t = (1/6) t₀ + ∑_{1..m-2} t_i + (11/6) t_{m-1}`. -/
theorem dpVor_le_secantSum {m : ℕ} (hm : 2 ≤ m) (t : Fin m → ℝ)
    (ht_pos : ∀ i, 0 < t i)
    (hanti : ∀ (i : Fin m) (hi : i.1 + 1 < m), t ⟨i.1 + 1, hi⟩ ≤ t i)
    (ht2 : ∀ (i : Fin m) (hi : i.1 + 1 < m), 3 * t i ≤ 4 * t ⟨i.1 + 1, hi⟩) :
    dpVor t ≤ secantSum t := by
  have h1 : dpVor t ≤ evenPairSum t m le_rfl := dpVorAux_le_evenPairSum t m le_rfl
  have h2 : dpVor t ≤ oddPairSum t m le_rfl := dpVorAux_le_oddPairSum t m le_rfl
  have h3 := even_add_odd_le_two_secant t ht_pos hanti ht2 m hm le_rfl
  have hsec_eq : 2 * secantSum t =
      (1 / 3 : ℝ) * t ⟨0, by omega⟩ +
      2 * (∑ i : Fin (m - 2), t ⟨i.1 + 1, by omega⟩) +
      (11 / 3 : ℝ) * t ⟨m - 1, by omega⟩ := by
    unfold secantSum
    have hnot : ¬ m ≤ 1 := by omega
    simp only [hnot, ↓reduceIte]
    let i0 : Fin m := ⟨0, by omega⟩
    let ilast : Fin m := ⟨m - 1, by omega⟩
    have hne : ilast ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i0, ilast] at this; omega
    let f : Fin m → ℝ := fun i =>
      (if i.1 = 0 then (1 / 6 : ℝ) else if i.1 + 1 = m then (11 / 6 : ℝ) else 1) * t i
    have hsplit1 : ∑ i : Fin m, f i = f i0 + ∑ i ∈ Finset.univ.erase i0, f i :=
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0)).symm
    have hmem_last : ilast ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    have hsplit2 : ∑ i ∈ Finset.univ.erase i0, f i =
        f ilast + ∑ i ∈ (Finset.univ.erase i0).erase ilast, f i :=
      (Finset.add_sum_erase _ f hmem_last).symm
    have hf0 : f i0 = (1 / 6 : ℝ) * t i0 := by simp [f, i0]
    have hflast : f ilast = (11 / 6 : ℝ) * t ilast := by
      have h0 : ilast.1 ≠ 0 := by dsimp [ilast]; omega
      have hm' : ilast.1 + 1 = m := by dsimp [ilast]; omega
      simp [f, h0, hm']
    have hmid : ∑ i ∈ (Finset.univ.erase i0).erase ilast, f i =
        ∑ j : Fin (m - 2), t ⟨j.1 + 1, by omega⟩ := by
      symm
      refine Finset.sum_bij (fun j _ => ⟨j.1 + 1, by omega⟩)
        (fun j _ => by
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
          · intro h; have := congrArg Fin.val h; dsimp [ilast] at this; omega
          · intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega)
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i hi => by
          have hi1 : i ≠ ilast := (Finset.mem_erase.mp hi).1
          have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          have hv1 : i.1 ≠ m - 1 := fun h => hi1 (Fin.ext (by dsimp [ilast]; exact h))
          have hv0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext (by dsimp [i0]; exact h))
          refine ⟨⟨i.1 - 1, by have := i.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun j _ => by
          have hm' : j.1 + 1 + 1 ≠ m := by omega
          simp [f, hm'])
    change 2 * ∑ i : Fin m, f i = _
    rw [hsplit1, hsplit2, hf0, hflast, hmid]
    ring
  linarith

/-- Local minimality predicate for the 2D-Block Voronoi + HKZ-3 problem on `Fin m`. -/
def IsLocalMinVor2D {m : ℕ} (tStar : Fin m → ℝ) : Prop :=
  (∀ i, 0 < tStar i) ∧
  (∀ (i : Fin m) (h : i.1 + 1 < m), 3 * tStar i ≤ 4 * tStar ⟨i.1 + 1, h⟩) ∧
  (∀ (i : Fin m) (h : i.1 + 2 < m),
    (tStar i) ^ 2 ≤ 2 * tStar ⟨i.1 + 1, by omega⟩ * tStar ⟨i.1 + 2, h⟩) ∧
  ∃ δ : ℝ, 0 < δ ∧
    ∀ t' : Fin m → ℝ,
      (∀ i, |t' i - tStar i| ≤ δ) →
      dpVor tStar ≤ dpVor t' →
      (∀ (i : Fin m) (h : i.1 + 1 < m), 3 * t' i ≤ 4 * t' ⟨i.1 + 1, h⟩) →
      (∀ (i : Fin m) (h : i.1 + 2 < m),
        (t' i) ^ 2 ≤ 2 * t' ⟨i.1 + 1, by omega⟩ * t' ⟨i.1 + 2, h⟩) →
      ∏ i : Fin m, tStar i ≤ ∏ i : Fin m, t' i

/-- **Interior Monotonicity Theorem (`antitone_of_local_min_vor2d`, `∀ m`):**
Every local minimizer `tStar : Fin m → ℝ` of `∏ t_i` subject to HKZ-2, HKZ-3, and
`dpVor tStar ≤ dpVor t'` MUST be non-increasing (`tStar (s + 1) ≤ tStar s` for all `s`). -/
theorem antitone_of_local_min_vor2d {m : ℕ} {tStar : Fin m → ℝ}
    (hmin : IsLocalMinVor2D tStar) (s : Fin m) (hs : s.1 + 1 < m) :
    tStar ⟨s.1 + 1, hs⟩ ≤ tStar s := by
  rcases hmin with ⟨ht_pos, ht2, ht3, δ, hδ_pos, hloc⟩
  by_contra hlt
  push Not at hlt
  let m₁ : ℕ := s.1 + 1
  have hm₁0 : 0 < m₁ := Nat.succ_pos _
  have hm₁_lt : m₁ < m := hs
  let tL : Fin m₁ → ℝ := fun i => tStar ⟨i.1, i.isLt.trans hm₁_lt⟩
  let tR : Fin (m - m₁) → ℝ := fun j => tStar ⟨m₁ + j.1, by omega⟩
  set S₁ : ℝ := dpVor tL
  set S₂ : ℝ := dpVor tR
  have hS₁_pos : 0 < S₁ := dpVor_pos hm₁0 tL (fun i => ht_pos _)
  have hS₂_pos : 0 < S₂ := dpVor_pos (by omega) tR (fun j => ht_pos _)
  have hsplit_star : dpVor tStar = S₁ + S₂ := by
    have h := dpVorAux_split_of_lt tStar ht_pos hm₁0 hm₁_lt (by simpa [m₁] using hlt) (m - m₁) (by omega)
    have hL : dpVorAux tStar m₁ hm₁_lt.le = S₁ :=
      dpVorAux_congr tStar tL m₁ hm₁_lt.le le_rfl (fun _ _ => rfl)
    have hM : dpVorAux tStar (m₁ + (m - m₁)) (by omega) = dpVor tStar :=
      dpVorAux_eq_of_eq tStar (by omega) le_rfl (by omega)
    rw [← hM, h, hL]; rfl
  let tu : ℝ → Fin m → ℝ := fun u i =>
    if i ≤ s then (1 + u / S₁) * tStar i else (1 - u / S₂) * tStar i
  have hcont_tu : ∀ i : Fin m, Continuous (fun u : ℝ => tu u i) := fun i => by
    dsimp only [tu]; split_ifs <;> fun_prop
  have htu0 : ∀ i : Fin m, tu 0 i = tStar i := fun i => by
    dsimp only [tu]; split_ifs <;> ring
  -- Neighborhood of 0 preserving: closeness, positivity, strict increase at `(s, s+1)`,
  -- HKZ-2 at `s`, and HKZ-3 at `s - 1` and `s`.
  have hEv_close : ∀ᶠ u in nhds (0 : ℝ), ∀ i : Fin m, |tu u i - tStar i| ≤ δ := by
    rw [Filter.eventually_all]; intro i
    have h0 : |tu 0 i - tStar i| < δ := by rw [htu0, sub_self, abs_zero]; exact hδ_pos
    exact ((((hcont_tu i).sub continuous_const).abs.continuousAt).eventually (Iio_mem_nhds h0)).mono
      fun _ hu => le_of_lt hu
  have hEv_pos1 : ∀ᶠ u in nhds (0 : ℝ), 0 < 1 + u / S₁ :=
    ((continuous_const.add (continuous_id.div_const S₁)).continuousAt).eventually
      (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 + 0 / S₁))
  have hEv_pos2 : ∀ᶠ u in nhds (0 : ℝ), 0 < 1 - u / S₂ :=
    ((continuous_const.sub (continuous_id.div_const S₂)).continuousAt).eventually
      (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 - 0 / S₂))
  have hEv_lt : ∀ᶠ u in nhds (0 : ℝ), tu u s < tu u ⟨s.1 + 1, hs⟩ := by
    have h0 : 0 < tu 0 ⟨s.1 + 1, hs⟩ - tu 0 s := by rw [htu0, htu0]; linarith
    exact (((hcont_tu ⟨s.1 + 1, hs⟩).sub (hcont_tu s)).continuousAt.eventually (Ioi_mem_nhds h0)).mono
      fun _ hu => by dsimp only [Pi.sub_apply] at hu; linarith
  have hEv_A : ∀ᶠ u in nhds (0 : ℝ), 3 * tu u s ≤ 4 * tu u ⟨s.1 + 1, hs⟩ := by
    have h0 : 0 < 4 * tu 0 ⟨s.1 + 1, hs⟩ - 3 * tu 0 s := by
      rw [htu0, htu0]; linarith [ht_pos s]
    have hc : Continuous (fun u => 4 * tu u ⟨s.1 + 1, hs⟩ - 3 * tu u s) :=
      (continuous_const.mul (hcont_tu _)).sub (continuous_const.mul (hcont_tu _))
    exact (hc.continuousAt.eventually (Ioi_mem_nhds h0)).mono fun _ hu => by linarith
  have hEv_Bprev : ∀ᶠ u in nhds (0 : ℝ), ∀ hs0 : 0 < s.1,
      (tu u ⟨s.1 - 1, by omega⟩) ^ 2 ≤ 2 * tu u s * tu u ⟨s.1 + 1, hs⟩ := by
    by_cases hs0 : 0 < s.1
    · have h0 : 0 < 2 * tu 0 s * tu 0 ⟨s.1 + 1, hs⟩ - (tu 0 ⟨s.1 - 1, by omega⟩) ^ 2 := by
        rw [htu0, htu0, htu0]
        have hprev := ht2 ⟨s.1 - 1, by omega⟩ (by dsimp; omega)
        have hidx : (⟨s.1 - 1 + 1, by omega⟩ : Fin m) = s := Fin.ext (by dsimp; omega)
        rw [hidx] at hprev
        have hsq : 9 * (tStar ⟨s.1 - 1, by omega⟩) ^ 2 ≤ 16 * (tStar s) ^ 2 := by
          nlinarith [ht_pos ⟨s.1 - 1, by omega⟩, ht_pos s]
        nlinarith [ht_pos s]
      have hc : Continuous (fun u => 2 * tu u s * tu u ⟨s.1 + 1, hs⟩ - (tu u ⟨s.1 - 1, by omega⟩) ^ 2) :=
        ((continuous_const.mul (hcont_tu s)).mul (hcont_tu _)).sub ((hcont_tu _).pow 2)
      exact (hc.continuousAt.eventually (Ioi_mem_nhds h0)).mono fun _ hu _ => by linarith
    · exact Filter.Eventually.of_forall fun _ h => absurd h hs0
  have hEv_Bcur : ∀ᶠ u in nhds (0 : ℝ), ∀ hs2 : s.1 + 2 < m,
      (tu u s) ^ 2 ≤ 2 * tu u ⟨s.1 + 1, hs⟩ * tu u ⟨s.1 + 2, hs2⟩ := by
    by_cases hs2 : s.1 + 2 < m
    · have h0 : 0 < 2 * tu 0 ⟨s.1 + 1, hs⟩ * tu 0 ⟨s.1 + 2, hs2⟩ - (tu 0 s) ^ 2 := by
        rw [htu0, htu0, htu0]
        have hnext := ht2 ⟨s.1 + 1, hs⟩ hs2
        have hsq : (tStar s) ^ 2 < (tStar ⟨s.1 + 1, hs⟩) ^ 2 := by
          nlinarith [ht_pos s, ht_pos ⟨s.1 + 1, hs⟩]
        nlinarith [ht_pos ⟨s.1 + 1, hs⟩]
      have hc : Continuous (fun u => 2 * tu u ⟨s.1 + 1, hs⟩ * tu u ⟨s.1 + 2, hs2⟩ - (tu u s) ^ 2) :=
        ((continuous_const.mul (hcont_tu _)).mul (hcont_tu _)).sub ((hcont_tu _).pow 2)
      exact (hc.continuousAt.eventually (Ioi_mem_nhds h0)).mono fun _ hu _ => by linarith
    · exact Filter.Eventually.of_forall fun _ h => absurd h hs2
  have hEv_all := hEv_close.and (hEv_pos1.and (hEv_pos2.and (hEv_lt.and (hEv_A.and (hEv_Bprev.and hEv_Bcur)))))
  rcases Metric.eventually_nhds_iff.mp hEv_all with ⟨r₀, hr₀_pos, hr₀⟩
  set ε : ℝ := r₀ / 2
  have hε_pos : 0 < ε := by positivity
  have hfeas : ∀ u : ℝ, |u| = ε → ∏ i : Fin m, tStar i ≤ ∏ i : Fin m, tu u i := by
    intro u hu
    have hdist : dist u 0 < r₀ := by rw [Real.dist_eq, sub_zero, hu]; dsimp [ε]; linarith
    rcases hr₀ hdist with ⟨hclose, hp1, hp2, hltu, hAu, hBpu, hBcu⟩
    have htu_pos : ∀ i : Fin m, 0 < tu u i := fun i => by
      dsimp only [tu]; split_ifs
      · exact mul_pos hp1 (ht_pos i)
      · exact mul_pos hp2 (ht_pos i)
    refine hloc (tu u) hclose ?_ ?_ ?_
    · -- Exact preservation `dpVor (tu u) = dpVor tStar`!
      have hsp := dpVorAux_split_of_lt (tu u) htu_pos hm₁0 hm₁_lt (by simpa [m₁] using hltu) (m - m₁) (by omega)
      have hM : dpVorAux (tu u) (m₁ + (m - m₁)) (by omega) = dpVor (tu u) :=
        dpVorAux_eq_of_eq (tu u) (by omega) le_rfl (by omega)
      have hL : dpVorAux (tu u) m₁ hm₁_lt.le = (1 + u / S₁) * S₁ := by
        rw [← dpVor_homog tL hp1]
        exact dpVorAux_congr (tu u) (fun i => (1 + u / S₁) * tL i) m₁ hm₁_lt.le le_rfl fun i hi => by
          have his : (⟨i, hi.trans hm₁_lt⟩ : Fin m) ≤ s := by change i ≤ s.1; dsimp [m₁] at hi; omega
          simp [tu, his, tL]
      have hR : dpVorAux (fun j : Fin (m - m₁) => tu u ⟨m₁ + j.1, by omega⟩) (m - m₁) le_rfl =
          (1 - u / S₂) * S₂ := by
        rw [← dpVor_homog tR hp2]
        exact dpVorAux_congr _ (fun j => (1 - u / S₂) * tR j) (m - m₁) le_rfl le_rfl fun j hj => by
          have hnis : ¬ (⟨m₁ + j, by omega⟩ : Fin m) ≤ s := by change ¬ m₁ + j ≤ s.1; dsimp [m₁]; omega
          simp [tu, hnis, tR]
      rw [← hM, hsp, hL, hR, hsplit_star]
      have h1 : (1 + u / S₁) * S₁ = S₁ + u := by field_simp [hS₁_pos.ne']
      have h2 : (1 - u / S₂) * S₂ = S₂ - u := by field_simp [hS₂_pos.ne']
      linarith
    · -- HKZ-2 preserved
      intro i hi
      by_cases h1 : i.1 < s.1
      · have hi_le : i ≤ s := le_of_lt h1
        have his_le : (⟨i.1 + 1, hi⟩ : Fin m) ≤ s := h1
        simp only [tu, hi_le, his_le, ↓reduceIte]; nlinarith [ht2 i hi]
      · by_cases he : i = s
        · subst he; exact hAu
        · have hni : ¬ i ≤ s := by
            have : i.1 ≠ s.1 := fun h => he (Fin.ext h); change ¬ i.1 ≤ s.1; omega
          have hnis : ¬ (⟨i.1 + 1, hi⟩ : Fin m) ≤ s := by
            have : i.1 ≠ s.1 := fun h => he (Fin.ext h); change ¬ i.1 + 1 ≤ s.1; omega
          simp only [tu, hni, hnis, ↓reduceIte]; nlinarith [ht2 i hi]
    · -- HKZ-3 preserved
      intro i hi2
      by_cases h1 : i.1 + 2 ≤ s.1
      · have h0' : i ≤ s := by change i.1 ≤ s.1; omega
        have h1' : (⟨i.1 + 1, by omega⟩ : Fin m) ≤ s := by change i.1 + 1 ≤ s.1; omega
        have h2' : (⟨i.1 + 2, hi2⟩ : Fin m) ≤ s := h1
        simp only [tu, h0', h1', h2', ↓reduceIte]
        have : ((1 + u / S₁) * tStar i) ^ 2 = (1 + u / S₁) ^ 2 * (tStar i) ^ 2 := by ring
        have : 2 * ((1 + u / S₁) * tStar ⟨i.1 + 1, by omega⟩) * ((1 + u / S₁) * tStar ⟨i.1 + 2, hi2⟩) =
            (1 + u / S₁) ^ 2 * (2 * tStar ⟨i.1 + 1, by omega⟩ * tStar ⟨i.1 + 2, hi2⟩) := by ring
        nlinarith [sq_nonneg (1 + u / S₁), ht3 i hi2]
      · by_cases hp : i.1 + 1 = s.1
        · have hs0 : 0 < s.1 := by omega
          have h1_eq : tu u i = tu u ⟨s.1 - 1, by omega⟩ :=
            congrArg (tu u) (Fin.ext (show i.1 = s.1 - 1 by omega))
          have h2_eq : tu u ⟨i.1 + 1, by omega⟩ = tu u s :=
            congrArg (tu u) (Fin.ext hp)
          have h3_eq : tu u ⟨i.1 + 2, hi2⟩ = tu u ⟨s.1 + 1, hs⟩ :=
            congrArg (tu u) (Fin.ext (show i.1 + 2 = s.1 + 1 by omega))
          rw [h1_eq, h2_eq, h3_eq]
          exact hBpu hs0
        · by_cases he : i = s
          · subst he; exact hBcu hi2
          · have h0' : ¬ i ≤ s := by
              have : i.1 ≠ s.1 := fun h => he (Fin.ext h); change ¬ i.1 ≤ s.1; omega
            have h1' : ¬ (⟨i.1 + 1, by omega⟩ : Fin m) ≤ s := by
              have : i.1 ≠ s.1 := fun h => he (Fin.ext h); change ¬ i.1 + 1 ≤ s.1; omega
            have h2' : ¬ (⟨i.1 + 2, hi2⟩ : Fin m) ≤ s := by
              have : i.1 ≠ s.1 := fun h => he (Fin.ext h); change ¬ i.1 + 2 ≤ s.1; omega
            simp only [tu, h0', h1', h2', ↓reduceIte]
            have : ((1 - u / S₂) * tStar i) ^ 2 = (1 - u / S₂) ^ 2 * (tStar i) ^ 2 := by ring
            have : 2 * ((1 - u / S₂) * tStar ⟨i.1 + 1, by omega⟩) * ((1 - u / S₂) * tStar ⟨i.1 + 2, hi2⟩) =
                (1 - u / S₂) ^ 2 * (2 * tStar ⟨i.1 + 1, by omega⟩ * tStar ⟨i.1 + 2, hi2⟩) := by ring
            nlinarith [sq_nonneg (1 - u / S₂), ht3 i hi2]
  have hopt_p := hfeas ε (abs_of_pos hε_pos)
  have hopt_m := hfeas (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
  have hp1p : 0 < 1 + ε / S₁ := by positivity
  have hp1m : 0 < 1 + (-ε) / S₁ :=
    (hr₀ (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε_pos]; dsimp [ε]; linarith)).2.1
  have hp2p : 0 < 1 - ε / S₂ :=
    (hr₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp [ε]; linarith)).2.2.1
  have hp2m : 0 < 1 - (-ε) / S₂ := by rw [neg_div, sub_neg_eq_add]; positivity
  have hpt_le : ∀ i : Fin m, tu ε i * tu (-ε) i ≤ (tStar i) ^ 2 := fun i => by
    dsimp only [tu]; split_ifs
    · have : (1 + ε / S₁) * tStar i * ((1 + (-ε) / S₁) * tStar i) =
          (tStar i) ^ 2 - (ε / S₁) ^ 2 * (tStar i) ^ 2 := by ring
      nlinarith [sq_nonneg (ε / S₁ * tStar i)]
    · have : (1 - ε / S₂) * tStar i * ((1 - (-ε) / S₂) * tStar i) =
          (tStar i) ^ 2 - (ε / S₂) ^ 2 * (tStar i) ^ 2 := by ring
      nlinarith [sq_nonneg (ε / S₂ * tStar i)]
  have hpt_pos : ∀ i : Fin m, 0 < tu ε i * tu (-ε) i := fun i => by
    dsimp only [tu]; split_ifs
    · exact mul_pos (mul_pos hp1p (ht_pos i)) (mul_pos hp1m (ht_pos i))
    · exact mul_pos (mul_pos hp2p (ht_pos i)) (mul_pos hp2m (ht_pos i))
  have hs_lt : tu ε s * tu (-ε) s < (tStar s) ^ 2 := by
    simp only [tu, le_rfl, ↓reduceIte]
    have : (1 + ε / S₁) * tStar s * ((1 + (-ε) / S₁) * tStar s) =
        (tStar s) ^ 2 - (ε / S₁) ^ 2 * (tStar s) ^ 2 := by ring
    have : 0 < (ε / S₁) ^ 2 * (tStar s) ^ 2 :=
      mul_pos (sq_pos_of_pos (div_pos hε_pos hS₁_pos)) (sq_pos_of_pos (ht_pos s))
    linarith
  have hmul_lt : (∏ i : Fin m, tu ε i) * (∏ i : Fin m, tu (-ε) i) < (∏ i : Fin m, tStar i) ^ 2 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow,
        ← Finset.mul_prod_erase Finset.univ (fun i => tu ε i * tu (-ε) i) (Finset.mem_univ s),
        ← Finset.mul_prod_erase Finset.univ (fun i => (tStar i) ^ 2) (Finset.mem_univ s)]
    have her_le : ∏ i ∈ Finset.univ.erase s, (tu ε i * tu (-ε) i) ≤
        ∏ i ∈ Finset.univ.erase s, (tStar i) ^ 2 := by
      gcongr with i _
      · intro i _; exact (hpt_pos i).le
      · exact hpt_le i
    have her_pos : 0 < ∏ i ∈ Finset.univ.erase s, (tStar i) ^ 2 :=
      Finset.prod_pos fun i _ => sq_pos_of_pos (ht_pos i)
    calc (tu ε s * tu (-ε) s) * ∏ i ∈ Finset.univ.erase s, (tu ε i * tu (-ε) i)
        ≤ (tu ε s * tu (-ε) s) * ∏ i ∈ Finset.univ.erase s, (tStar i) ^ 2 :=
          mul_le_mul_of_nonneg_left her_le (hpt_pos s).le
      _ < (tStar s) ^ 2 * ∏ i ∈ Finset.univ.erase s, (tStar i) ^ 2 :=
          mul_lt_mul_of_pos_right hs_lt her_pos
  have hmul_ge : (∏ i : Fin m, tStar i) ^ 2 ≤ (∏ i : Fin m, tu ε i) * (∏ i : Fin m, tu (-ε) i) := by
    rw [sq]
    exact mul_le_mul hopt_p hopt_m
      (Finset.prod_nonneg fun i _ => (ht_pos i).le)
      ((Finset.prod_nonneg fun i _ => (ht_pos i).le).trans hopt_p)
  linarith

end SecantAndMonotonicity

/-! ## §3  Universal Single-Block Constants `vor2dBlockConst` (`∀ L`) & Dead End F5 Refutation -/

section SingleBlockVor2D

/-- Exact integer-scaled `secantSum` normalized ratio evaluated in log-differences `δ : Fin (L - 1) → ℝ`:
`secantLogRatio L δ = ∑_{i < L} w_i * exp((1/L) ∑_{j < L-1} (L - 1 - j) δ_j - ∑_{j < i} δ_j)`,
which equals `secantSum t / (∏ t)^{1/L}` when `δ_j = log (t_j / t_{j+1})`. -/
noncomputable def secantLogRatio (L : ℕ) (δ : Fin (L - 1) → ℝ) : ℝ :=
  ∑ i : Fin L,
    (if i.1 = 0 then (1 / 6 : ℝ) else if i.1 + 1 = L then (11 / 6 : ℝ) else 1) *
      Real.exp (((∑ j : Fin (L - 1), ((L - 1 - j.1 : ℕ) : ℝ) * δ j) / (L : ℝ)) -
        ∑ j : Fin (L - 1), if j.1 < i.1 then δ j else 0)

private theorem secantLogRatio_convex_comb {L : ℕ} {ι : Type*} (s : Finset ι)
    (lam : ι → ℝ) (hlam0 : ∀ k ∈ s, 0 ≤ lam k) (hlam1 : ∑ k ∈ s, lam k = 1)
    (δs : ι → Fin (L - 1) → ℝ) :
    secantLogRatio L (fun j => ∑ k ∈ s, lam k * δs k j) ≤
      ∑ k ∈ s, lam k * secantLogRatio L (δs k) := by
  unfold secantLogRatio
  have hR : ∑ k ∈ s, lam k *
      ∑ i : Fin L,
        (if i.1 = 0 then (1 / 6 : ℝ) else if i.1 + 1 = L then (11 / 6 : ℝ) else 1) *
          Real.exp (((∑ j : Fin (L - 1), ((L - 1 - j.1 : ℕ) : ℝ) * δs k j) / (L : ℝ)) -
            ∑ j : Fin (L - 1), if j.1 < i.1 then δs k j else 0) =
      ∑ i : Fin L,
        (if i.1 = 0 then (1 / 6 : ℝ) else if i.1 + 1 = L then (11 / 6 : ℝ) else 1) *
          ∑ k ∈ s, lam k *
            Real.exp (((∑ j : Fin (L - 1), ((L - 1 - j.1 : ℕ) : ℝ) * δs k j) / (L : ℝ)) -
              ∑ j : Fin (L - 1), if j.1 < i.1 then δs k j else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hR]
  refine Finset.sum_le_sum fun i _ => ?_
  have hw_nn : 0 ≤ (if i.1 = 0 then (1 / 6 : ℝ) else if i.1 + 1 = L then (11 / 6 : ℝ) else 1) := by
    split_ifs <;> norm_num
  refine mul_le_mul_of_nonneg_left ?_ hw_nn
  let f_i : ι → ℝ := fun k =>
    ((∑ j : Fin (L - 1), ((L - 1 - j.1 : ℕ) : ℝ) * δs k j) / (L : ℝ)) -
      ∑ j : Fin (L - 1), if j.1 < i.1 then δs k j else 0
  have hlin :
      ((∑ j : Fin (L - 1), ((L - 1 - j.1 : ℕ) : ℝ) * (∑ k ∈ s, lam k * δs k j)) / (L : ℝ)) -
        ∑ j : Fin (L - 1), (if j.1 < i.1 then (∑ k ∈ s, lam k * δs k j) else 0) =
      ∑ k ∈ s, lam k * f_i k := by
    have h1 : ∑ j : Fin (L - 1), ((L - 1 - j.1 : ℕ) : ℝ) * (∑ k ∈ s, lam k * δs k j) =
        ∑ k ∈ s, lam k * ∑ j : Fin (L - 1), ((L - 1 - j.1 : ℕ) : ℝ) * δs k j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j : Fin (L - 1), (if j.1 < i.1 then (∑ k ∈ s, lam k * δs k j) else 0) =
        ∑ k ∈ s, lam k * ∑ j : Fin (L - 1), if j.1 < i.1 then δs k j else 0 := by
      have hpt : ∀ j : Fin (L - 1),
          (if j.1 < i.1 then (∑ k ∈ s, lam k * δs k j) else 0) =
            ∑ k ∈ s, lam k * (if j.1 < i.1 then δs k j else 0) := fun j => by
        by_cases hji : j.1 < i.1
        · simp [hji]
        · simp [hji]
      simp_rw [hpt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum Finset.univ _ _).symm
    rw [h1, h2, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [f_i]; ring
  rw [hlin]
  have hexp := convexOn_exp.map_sum_le hlam0 hlam1 (fun k _ => Set.mem_univ (f_i k))
  simpa [f_i, smul_eq_mul] using hexp

/-- Express `secantSum t / (∏ t)^{1/L}` as `secantLogRatio L δ` with `δ_j = log (t_j / t_{j+1})`. -/
private theorem secantSum_div_gm_eq_secantLogRatio {L : ℕ} (hL : 2 ≤ L)
    (t : Fin L → ℝ) (ht : ∀ i, 0 < t i) :
    secantSum t / (∏ i : Fin L, t i) ^ ((1 : ℝ) / (L : ℝ)) =
      secantLogRatio L (fun j : Fin (L - 1) => Real.log (t ⟨j.1, by omega⟩ / t ⟨j.1 + 1, by omega⟩)) := by
  let δ : Fin (L - 1) → ℝ := fun j => Real.log (t ⟨j.1, by omega⟩ / t ⟨j.1 + 1, by omega⟩)
  have ht_eq : ∀ i : Fin L, t i = t ⟨0, by omega⟩ * Real.exp (-∑ j : Fin (L - 1), if j.1 < i.1 then δ j else 0) := by
    intro i
    have htele : ∀ k (hk : k < L),
        ∑ j : Fin (L - 1), (if j.1 < k then δ j else 0) = Real.log (t ⟨0, by omega⟩) - Real.log (t ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => intro hk; simp
      | succ k' ih =>
        intro hk
        have hstep : ∀ j : Fin (L - 1),
            (if j.1 < k' + 1 then δ j else 0) =
              (if j.1 < k' then δ j else 0) + (if j.1 = k' then δ j else 0) := fun j => by
          by_cases h1 : j.1 < k'
          · have h2 : j.1 < k' + 1 := by omega
            have h3 : j.1 ≠ k' := by omega
            simp [h1, h2, h3]
          · by_cases h3 : j.1 = k'
            · simp [h3]
            · have h2 : ¬ j.1 < k' + 1 := by omega
              simp [h1, h2, h3]
        simp_rw [hstep, Finset.sum_add_distrib]
        rw [ih (by omega)]
        have honly : ∑ j : Fin (L - 1), (if j.1 = k' then δ j else 0) = δ ⟨k', by omega⟩ := by
          rw [Finset.sum_eq_single ⟨k', by omega⟩]
          · simp
          · intro j _ hne
            have : j.1 ≠ k' := fun h => hne (Fin.ext h)
            simp [this]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [honly]
        dsimp only [δ]
        rw [Real.log_div (ht _).ne' (ht _).ne']
        ring
    rw [htele i.1 i.isLt]
    have hneg : -(Real.log (t ⟨0, by omega⟩) - Real.log (t i)) =
        Real.log (t i) - Real.log (t ⟨0, by omega⟩) := by ring
    rw [hneg, Real.exp_sub, Real.exp_log (ht i), Real.exp_log (ht ⟨0, by omega⟩)]
    field_simp [(ht ⟨0, by omega⟩).ne']
  have hsum_idx : ∑ i : Fin L, ∑ j : Fin (L - 1), (if j.1 < i.1 then δ j else 0) =
      ∑ j : Fin (L - 1), ((L - 1 - j.1 : ℕ) : ℝ) * δ j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter fun i : Fin L => j.1 < i.1).card = L - 1 - j.1 := by
      have hbij : (Finset.univ.filter fun i : Fin L => j.1 < i.1).card =
          (Finset.range (L - 1 - j.1)).card := by
        refine Finset.card_bij (fun i _ => i.1 - (j.1 + 1))
          (fun i hi => Finset.mem_range.mpr (by
            have hgt := (Finset.mem_filter.mp hi).2; have := i.isLt; omega))
          (fun i₁ hi₁ i₂ hi₂ h => by
            have h1 := (Finset.mem_filter.mp hi₁).2
            have h2 := (Finset.mem_filter.mp hi₂).2
            exact Fin.ext (by omega))
          (fun k hk => ⟨⟨j.1 + 1 + k, by have := Finset.mem_range.mp hk; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
      rw [hbij, Finset.card_range]
    rw [hcard]
  have hprod_eq : (∏ i : Fin L, t i) ^ ((1 : ℝ) / (L : ℝ)) =
      t ⟨0, by omega⟩ * Real.exp (-((∑ j : Fin (L - 1), ((L - 1 - j.1 : ℕ) : ℝ) * δ j) / (L : ℝ))) := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hprod_t : ∏ i : Fin L, t i =
        (t ⟨0, by omega⟩) ^ L * Real.exp (-(∑ j : Fin (L - 1), ((L - 1 - j.1 : ℕ) : ℝ) * δ j)) := by
      calc ∏ i : Fin L, t i
          = ∏ i : Fin L, (t ⟨0, by omega⟩ * Real.exp (-∑ j : Fin (L - 1), if j.1 < i.1 then δ j else 0)) :=
            Finset.prod_congr rfl fun i _ => ht_eq i
        _ = (t ⟨0, by omega⟩) ^ L *
              ∏ i : Fin L, Real.exp (-∑ j : Fin (L - 1), if j.1 < i.1 then δ j else 0) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = (t ⟨0, by omega⟩) ^ L *
              Real.exp (-(∑ j : Fin (L - 1), ((L - 1 - j.1 : ℕ) : ℝ) * δ j)) := by
            rw [← Real.exp_sum, Finset.sum_neg_distrib, hsum_idx]
    rw [hprod_t, Real.mul_rpow (pow_nonneg (ht _).le L) (Real.exp_pos _).le,
        ← Real.rpow_natCast (t ⟨0, by omega⟩) L, ← Real.rpow_mul (ht _).le,
        mul_one_div_cancel hL_pos.ne', Real.rpow_one, ← Real.exp_mul]
    congr 2; ring
  unfold secantSum secantLogRatio
  have hnot : ¬ L ≤ 1 := by omega
  simp only [hnot, ↓reduceIte]
  rw [hprod_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ht_eq i]
  have ht0_ne : t ⟨0, by omega⟩ ≠ 0 := (ht _).ne'
  have hexp_ne : Real.exp (-((∑ j : Fin (L - 1), ((L - 1 - j.1 : ℕ) : ℝ) * δ j) / (L : ℝ))) ≠ 0 :=
    (Real.exp_pos _).ne'
  have hcancel : (if i.1 = 0 then (1 / 6 : ℝ) else if i.1 + 1 = L then (11 / 6 : ℝ) else 1) *
      t ⟨0, by omega⟩ / t ⟨0, by omega⟩ =
      (if i.1 = 0 then (1 / 6 : ℝ) else if i.1 + 1 = L then (11 / 6 : ℝ) else 1) :=
    mul_div_cancel_right₀ _ ht0_ne
  have h1 : (if i.1 = 0 then (1 / 6 : ℝ) else if i.1 + 1 = L then (11 / 6 : ℝ) else 1) *
      (t ⟨0, by omega⟩ * Real.exp (-∑ j : Fin (L - 1), if j.1 < i.1 then δ j else 0)) /
      (t ⟨0, by omega⟩ * Real.exp (-((∑ j : Fin (L - 1), ((L - 1 - j.1 : ℕ) : ℝ) * δ j) / (L : ℝ)))) =
      ((if i.1 = 0 then (1 / 6 : ℝ) else if i.1 + 1 = L then (11 / 6 : ℝ) else 1) * t ⟨0, by omega⟩ /
        t ⟨0, by omega⟩) *
      (Real.exp (-∑ j : Fin (L - 1), if j.1 < i.1 then δ j else 0) /
        Real.exp (-((∑ j : Fin (L - 1), ((L - 1 - j.1 : ℕ) : ℝ) * δ j) / (L : ℝ)))) := by
    field_simp [ht0_ne, hexp_ne]
  rw [h1, hcancel, ← Real.exp_sub]
  congr 2; ring

/-- Coordinatewise hypercube reduction (`secantLogRatio` on `[0, B]^{L-1}` achieves its max on `{0, B}^{L-1}`). -/
private theorem secantLogRatio_le_hypercube_corners {L : ℕ} {B M : ℝ} (hB : 0 < B)
    (hcorners : ∀ c : Fin (L - 1) → Bool, secantLogRatio L (fun j => if c j then B else 0) ≤ M) :
    ∀ δ : Fin (L - 1) → ℝ, (∀ j, 0 ≤ δ j ∧ δ j ≤ B) → secantLogRatio L δ ≤ M := by
  suffices h : ∀ k : ℕ, (hk : k ≤ L - 1) →
      ∀ δ : Fin (L - 1) → ℝ,
        (∀ j : Fin (L - 1), k ≤ j.1 → δ j = 0 ∨ δ j = B) →
        (∀ j : Fin (L - 1), 0 ≤ δ j ∧ δ j ≤ B) →
        secantLogRatio L δ ≤ M by
    intro δ hδ
    exact h (L - 1) le_rfl δ (fun j hj => by omega) hδ
  intro k
  induction k with
  | zero =>
    intro _ δ hbin _
    classical
    let c : Fin (L - 1) → Bool := fun j => decide (δ j = B)
    have hδ_eq : δ = fun j => if c j then B else 0 := by
      ext j
      rcases hbin j (Nat.zero_le _) with h0 | h1
      · simp [c, h0, hB.ne]
      · simp [c, h1]
    rw [hδ_eq]
    exact hcorners c
  | succ k ih =>
    intro hk δ hbin hbounds
    let j₀ : Fin (L - 1) := ⟨k, by omega⟩
    let δ0 : Fin (L - 1) → ℝ := Function.update δ j₀ 0
    let δ1 : Fin (L - 1) → ℝ := Function.update δ j₀ B
    let lam : Bool → ℝ := fun b => if b then δ j₀ / B else 1 - δ j₀ / B
    have hlam0 : ∀ b ∈ (Finset.univ : Finset Bool), 0 ≤ lam b := by
      intro b _
      rcases hbounds j₀ with ⟨hlo, hhi⟩
      cases b <;> simp only [lam, Bool.false_eq_true, ↓reduceIte]
      · have : δ j₀ / B ≤ 1 := (div_le_one hB).mpr hhi
        linarith
      · exact div_nonneg hlo hB.le
    have hlam1 : ∑ b : Bool, lam b = 1 := by simp [lam]
    have hδ_comb : δ = fun j => ∑ b : Bool, lam b * (if b then δ1 else δ0) j := by
      ext j
      rw [Fintype.sum_bool]
      by_cases hj : j = j₀
      · subst hj
        simp only [lam, δ1, δ0, ↓reduceIte, Bool.false_eq_true, Function.update_self, mul_zero, add_zero]
        exact (div_mul_cancel₀ (δ j₀) hB.ne').symm
      · simp only [lam, δ1, δ0, ↓reduceIte, Bool.false_eq_true, Function.update_of_ne hj]
        ring
    have hconv := secantLogRatio_convex_comb Finset.univ lam hlam0 hlam1
      (fun b => if b then δ1 else δ0)
    rw [← hδ_comb] at hconv
    have h0_le : secantLogRatio L δ0 ≤ M := by
      refine ih (by omega) δ0 ?_ ?_
      · intro j hj
        by_cases he : j = j₀
        · subst he; left; simp [δ0]
        · have hj' : k + 1 ≤ j.1 := by
            have : j.1 ≠ k := fun h => he (Fin.ext h); omega
          simpa [δ0, Function.update_of_ne he] using hbin j hj'
      · intro j
        by_cases he : j = j₀
        · subst he; simp [δ0, hB.le]
        · simpa [δ0, Function.update_of_ne he] using hbounds j
    have h1_le : secantLogRatio L δ1 ≤ M := by
      refine ih (by omega) δ1 ?_ ?_
      · intro j hj
        by_cases he : j = j₀
        · subst he; right; simp [δ1]
        · have hj' : k + 1 ≤ j.1 := by
            have : j.1 ≠ k := fun h => he (Fin.ext h); omega
          simpa [δ1, Function.update_of_ne he] using hbin j hj'
      · intro j
        by_cases he : j = j₀
        · subst he; simp [δ1, hB.le]
        · simpa [δ1, Function.update_of_ne he] using hbounds j
    have hsum_le : ∑ b : Bool, lam b * secantLogRatio L (if b then δ1 else δ0) ≤ M := by
      calc ∑ b : Bool, lam b * secantLogRatio L (if b then δ1 else δ0)
          ≤ ∑ b : Bool, lam b * M :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
              (by cases b <;> simp [h0_le, h1_le]) (hlam0 b (Finset.mem_univ b))
        _ = (∑ b : Bool, lam b) * M := (Finset.sum_mul _ _ _).symm
        _ = M := by rw [hlam1, one_mul]
    exact hconv.trans hsum_le

/-- Pure-`ℕ` corner checker for `L ∈ {2..7}`: ratio bit `false ↦ 1 = 3/3`, `true ↦ 4/3`.
Multiplying `t_i` by `3^{L-1}` and `secantSum` by `6` gives exact pure-`ℕ` inequality
`(t₀ + 6 ∑_{1..L-2} t_i + 11 t_{L-1})^L ≤ (6 * L)^L * ∏ t_i`. -/
def checkHypercubeCornersNat (L : ℕ) : Bool :=
  decide (∀ c : Fin (L - 1) → Bool,
    let t : Fin L → ℕ := fun i =>
      ∏ j : Fin (L - 1), if i.1 ≤ j.1 then (if c j then 4 else 3) else 3
    let sw6 : ℕ :=
      ∑ i : Fin L, (if i.1 = 0 then 1 else if i.1 + 1 = L then 11 else 6) * t i
    sw6 ^ L ≤ (6 * L) ^ L * ∏ i : Fin L, t i)

private theorem hypercube_corners_2_to_7_ok :
    checkHypercubeCornersNat 2 = true ∧
    checkHypercubeCornersNat 3 = true ∧
    checkHypercubeCornersNat 4 = true ∧
    checkHypercubeCornersNat 5 = true ∧
    checkHypercubeCornersNat 6 = true ∧
    checkHypercubeCornersNat 7 = true := by
  decide +kernel

/-- Bridge from `checkHypercubeCornersNat L = true` to `secantSum t ^ L ≤ L^L * ∏ t` for all
positive antitone HKZ-2 sequences of length `L` (`2 ≤ L`). -/
private theorem secantSum_pow_le_of_hypercubeNat {L : ℕ} (hL : 2 ≤ L)
    (hchk : checkHypercubeCornersNat L = true)
    (t : Fin L → ℝ) (ht : ∀ i, 0 < t i)
    (hanti : ∀ (i : Fin L) (hi : i.1 + 1 < L), t ⟨i.1 + 1, hi⟩ ≤ t i)
    (ht2 : ∀ (i : Fin L) (hi : i.1 + 1 < L), 3 * t i ≤ 4 * t ⟨i.1 + 1, hi⟩) :
    (secantSum t) ^ L ≤ (L : ℝ) ^ L * ∏ i : Fin L, t i := by
  have hlog43_pos : (0 : ℝ) < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hcorners : ∀ c : Fin (L - 1) → Bool,
      secantLogRatio L (fun j => if c j then Real.log (4 / 3 : ℝ) else 0) ≤ (L : ℝ) := by
    intro c
    let tN : Fin L → ℕ := fun i =>
      ∏ j : Fin (L - 1), if i.1 ≤ j.1 then (if c j then 4 else 3) else 3
    let tR : Fin L → ℝ := fun i => (tN i : ℝ)
    have htN_pos : ∀ i : Fin L, 0 < tN i := fun i =>
      Finset.prod_pos fun j _ => by split_ifs <;> omega
    have htR_pos : ∀ i : Fin L, 0 < tR i := fun i => Nat.cast_pos.mpr (htN_pos i)
    have hnat_ineq := decide_eq_true_eq.mp hchk c
    dsimp only at hnat_ineq
    have h6_eq : ((∑ i : Fin L, (if i.1 = 0 then 1 else if i.1 + 1 = L then 11 else 6) * tN i : ℕ) : ℝ) =
        6 * secantSum tR := by
      unfold secantSum
      have hnot : ¬ L ≤ 1 := by omega
      simp only [hnot, ↓reduceIte, Finset.mul_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [tR]
      split_ifs <;> push_cast <;> ring
    have hpowR : (6 * secantSum tR) ^ L ≤ (6 * (L : ℝ)) ^ L * ∏ i : Fin L, tR i := by
      rw [← h6_eq]
      have hcast : (((∑ i : Fin L, (if i.1 = 0 then 1 else if i.1 + 1 = L then 11 else 6) * tN i) ^ L : ℕ) : ℝ) ≤
          (((6 * L) ^ L * ∏ i : Fin L, tN i : ℕ) : ℝ) := by exact_mod_cast hnat_ineq
      simpa [tR, Nat.cast_pow, Nat.cast_mul, Nat.cast_prod] using hcast
    have hsecR : (secantSum tR) ^ L ≤ (L : ℝ) ^ L * ∏ i : Fin L, tR i := by
      rw [mul_pow, mul_pow, mul_assoc] at hpowR
      have h6p : (0 : ℝ) < (6 : ℝ) ^ L := by positivity
      exact le_of_mul_le_mul_left hpowR h6p
    have hrat_le : secantSum tR / (∏ i : Fin L, tR i) ^ ((1 : ℝ) / (L : ℝ)) ≤ (L : ℝ) := by
      have hgm_pos : 0 < (∏ i : Fin L, tR i) ^ ((1 : ℝ) / (L : ℝ)) :=
        Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => htR_pos i) _
      rw [div_le_iff₀ hgm_pos]
      have hsec_nn : 0 ≤ secantSum tR := by
        unfold secantSum; have hnot : ¬ L ≤ 1 := by omega
        simp only [hnot, ↓reduceIte]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (by split_ifs <;> norm_num) (htR_pos i).le
      have hgm_pow : ((L : ℝ) * (∏ i : Fin L, tR i) ^ ((1 : ℝ) / (L : ℝ))) ^ L =
          (L : ℝ) ^ L * ∏ i : Fin L, tR i := by
        rw [mul_pow, ← Real.rpow_natCast ((∏ i : Fin L, tR i) ^ _),
            ← Real.rpow_mul (Finset.prod_pos fun i _ => htR_pos i).le,
            one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
      have hL_nn : 0 ≤ (L : ℝ) * (∏ i : Fin L, tR i) ^ ((1 : ℝ) / (L : ℝ)) := by positivity
      by_contra hgt
      push Not at hgt
      have hp := pow_lt_pow_left₀ hgt hL_nn (by omega : L ≠ 0)
      linarith
    -- Check that `log (tR j / tR (j+1)) = if c j then log (4/3) else 0`
    have hdelta_eq : (fun j : Fin (L - 1) =>
        Real.log (tR ⟨j.1, by omega⟩ / tR ⟨j.1 + 1, by omega⟩)) =
        (fun j : Fin (L - 1) => if c j then Real.log (4 / 3 : ℝ) else 0) := by
      ext j
      have hdiv : tR ⟨j.1, by omega⟩ / tR ⟨j.1 + 1, by omega⟩ =
          if c j then (4 / 3 : ℝ) else 1 := by
        dsimp only [tR, tN]
        rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
        rw [Finset.prod_eq_single j]
        · have h1 : j.1 ≤ j.1 := le_rfl
          have h2 : ¬ j.1 + 1 ≤ j.1 := by omega
          simp only [h1, h2, ↓reduceIte]
          cases c j <;> norm_num
        · intro k _ hkj
          have hiff : j.1 ≤ k.1 ↔ j.1 + 1 ≤ k.1 := by
            have : k.1 ≠ j.1 := fun h => hkj (Fin.ext h); omega
          by_cases hk : j.1 ≤ k.1
          · have hk' : j.1 + 1 ≤ k.1 := hiff.mp hk
            simp only [hk, hk', ↓reduceIte]
            cases c k <;> norm_num
          · have hk' : ¬ j.1 + 1 ≤ k.1 := fun h => hk (hiff.mpr h)
            simp only [hk, hk', ↓reduceIte]; norm_num
        · intro hm; exact absurd (Finset.mem_univ j) hm
      rw [hdiv]
      cases c j <;> simp
    rw [← hdelta_eq, ← secantSum_div_gm_eq_secantLogRatio hL tR htR_pos]
    exact hrat_le
  -- Apply hypercube reduction to `t`!
  let δ : Fin (L - 1) → ℝ := fun j => Real.log (t ⟨j.1, by omega⟩ / t ⟨j.1 + 1, by omega⟩)
  have hδ_bounds : ∀ j : Fin (L - 1), 0 ≤ δ j ∧ δ j ≤ Real.log (4 / 3 : ℝ) := by
    intro j
    have hj : j.1 + 1 < L := by have := j.isLt; omega
    have h1 : 1 ≤ t ⟨j.1, by omega⟩ / t ⟨j.1 + 1, hj⟩ :=
      (one_le_div (ht _)).mpr (hanti ⟨j.1, by omega⟩ hj)
    have h2 : t ⟨j.1, by omega⟩ / t ⟨j.1 + 1, hj⟩ ≤ 4 / 3 :=
      (div_le_iff₀ (ht _)).mpr (by linarith [ht2 ⟨j.1, by omega⟩ hj])
    exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) h2⟩
  have hrat_t : secantSum t / (∏ i : Fin L, t i) ^ ((1 : ℝ) / (L : ℝ)) ≤ (L : ℝ) := by
    rw [secantSum_div_gm_eq_secantLogRatio hL t ht]
    exact secantLogRatio_le_hypercube_corners hlog43_pos hcorners δ hδ_bounds
  have hprod_pos : 0 < ∏ i : Fin L, t i := Finset.prod_pos fun i _ => ht i
  have hgm_pos : 0 < (∏ i : Fin L, t i) ^ ((1 : ℝ) / (L : ℝ)) := Real.rpow_pos_of_pos hprod_pos _
  have hsec_le : secantSum t ≤ (L : ℝ) * (∏ i : Fin L, t i) ^ ((1 : ℝ) / (L : ℝ)) :=
    (div_le_iff₀ hgm_pos).mp hrat_t
  have hsec_nn : 0 ≤ secantSum t := by
    unfold secantSum; have hnot : ¬ L ≤ 1 := by omega
    simp only [hnot, ↓reduceIte]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (by split_ifs <;> norm_num) (ht i).le
  have hpow := pow_le_pow_left₀ hsec_nn hsec_le L
  rw [mul_pow, ← Real.rpow_natCast ((∏ i : Fin L, t i) ^ _), ← Real.rpow_mul hprod_pos.le,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at hpow
  exact hpow

/-! ### Exact `L = 8` Proof via 2D HKZ-3 Trapezoid (`T₅`) Convexity -/

/-- The 5 pure-rational vertices `(r_a, r_b)` of the outer 2D HKZ-3 trapezoid `T₅` scaled by `24`:
`(24, 24) = (1, 1)`, `(24, 32) = (1, 4/3)`, `(32, 24) = (4/3, 1)`,
`(32, 27) = (4/3, 9/8)`, `(30, 32) = (5/4, 4/3)`. -/
def trap5VertNum : Fin 5 → ℕ × ℕ
  | ⟨0, _⟩ => (24, 24)
  | ⟨1, _⟩ => (24, 32)
  | ⟨2, _⟩ => (32, 24)
  | ⟨3, _⟩ => (32, 27)
  | ⟨4, _⟩ => (30, 32)

/-- Log-space coordinates of the 5 vertices of `T₅`. -/
noncomputable def trap5VertLog (v : Fin 5) : ℝ × ℝ :=
  (Real.log ((trap5VertNum v).1 / 24 : ℝ), Real.log ((trap5VertNum v).2 / 24 : ℝ))

/-- Every `(a, b) ∈ ℝ²` satisfying `0 ≤ a ≤ log(4/3)`, `0 ≤ b ≤ log(4/3)`, and `2 a + b ≤ log 2`
is a convex combination of the 5 vertices `trap5VertLog`. -/
private theorem mem_convexHull_trap5 {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ Real.log (4 / 3 : ℝ))
    (hb0 : 0 ≤ b) (hb1 : b ≤ Real.log (4 / 3 : ℝ))
    (h3 : 2 * a + b ≤ Real.log 2) :
    ∃ lam : Fin 5 → ℝ,
      (∀ v, 0 ≤ lam v) ∧
      (∑ v : Fin 5, lam v = 1) ∧
      (∑ v : Fin 5, lam v * (trap5VertLog v).1 = a) ∧
      (∑ v : Fin 5, lam v * (trap5VertLog v).2 = b) := by
  set A : ℝ := Real.log (4 / 3 : ℝ)
  set C : ℝ := Real.log (5 / 4 : ℝ)
  set D : ℝ := Real.log (9 / 8 : ℝ)
  have hA_pos : 0 < A := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := Real.log_pos (by norm_num)
  have hD_pos : 0 < D := Real.log_pos (by norm_num)
  have hCA_lt : C < A := Real.log_lt_log (by norm_num) (by norm_num)
  have hB_eq : Real.log 2 = 2 * A + D := by
    have h1 : (2 : ℝ) = (4 / 3 : ℝ) ^ 2 * (9 / 8 : ℝ) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    dsimp only [A, D]; ring
  have h2CA_gt : Real.log 2 < 2 * C + A := by
    have h1 : (2 : ℝ) < (5 / 4 : ℝ) ^ 2 * (4 / 3 : ℝ) := by norm_num
    have h2 := Real.log_lt_log (by norm_num) h1
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h2
    dsimp only [A, C]; linarith
  have hv0 : trap5VertLog 0 = (0, 0) := by
    simp [trap5VertLog, trap5VertNum]
  have hv1 : trap5VertLog 1 = (0, A) := by
    unfold trap5VertLog trap5VertNum
    exact Prod.ext (by norm_num) (by norm_num [A])
  have hv2 : trap5VertLog 2 = (A, 0) := by
    unfold trap5VertLog trap5VertNum
    exact Prod.ext (by norm_num [A]) (by norm_num)
  have hv3 : trap5VertLog 3 = (A, D) := by
    unfold trap5VertLog trap5VertNum
    exact Prod.ext (by norm_num [A]) (by norm_num [D])
  have hv4 : trap5VertLog 4 = (C, A) := by
    unfold trap5VertLog trap5VertNum
    exact Prod.ext (by norm_num [C]) (by norm_num [A])
  by_cases haC : a ≤ C
  · -- Case 1: `(a, b) ∈ [0, C] × [0, A] ⊆ conv{v0, v1, v2, v4}`
    let u : ℝ := a / C
    let w : ℝ := b / A
    have hu0 : 0 ≤ u := div_nonneg ha0 hC_pos.le
    have hu1 : u ≤ 1 := (div_le_one hC_pos).mpr haC
    have hw0 : 0 ≤ w := div_nonneg hb0 hA_pos.le
    have hw1 : w ≤ 1 := (div_le_one hA_pos).mpr hb1
    have hCA0 : 0 ≤ C / A := div_nonneg hC_pos.le hA_pos.le
    have hCA1 : C / A ≤ 1 := (div_le_one hA_pos).mpr hCA_lt.le
    let lam : Fin 5 → ℝ
      | ⟨0, _⟩ => (1 - u) * (1 - w) + u * (1 - w) * (1 - C / A)
      | ⟨1, _⟩ => (1 - u) * w
      | ⟨2, _⟩ => u * (1 - w) * (C / A)
      | ⟨3, _⟩ => 0
      | ⟨4, _⟩ => u * w
    refine ⟨lam, ?_, ?_, ?_, ?_⟩
    · intro v; fin_cases v <;> dsimp [lam]
      · exact add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (mul_nonneg hu0 (by linarith)) (by linarith))
      · exact mul_nonneg (by linarith) hw0
      · exact mul_nonneg (mul_nonneg hu0 (by linarith)) hCA0
      · exact le_rfl
      · exact mul_nonneg hu0 hw0
    · rw [Fin.sum_univ_five]; dsimp [lam]; ring
    · rw [Fin.sum_univ_five, hv0, hv1, hv2, hv3, hv4]; dsimp [lam, u]
      field_simp [hA_pos.ne', hC_pos.ne']; ring
    · rw [Fin.sum_univ_five, hv0, hv1, hv2, hv3, hv4]; dsimp [lam, w]
      field_simp [hA_pos.ne']; ring
  · -- Case 2: `C < a ≤ A` and `0 ≤ b ≤ b_top(a)` on trapezoid below `[v4, v3]`
    push Not at haC
    let t : ℝ := (a - C) / (A - C)
    have hAC_pos : 0 < A - C := sub_pos.mpr hCA_lt
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hAC_pos.le
    have ht1 : t ≤ 1 := (div_le_one hAC_pos).mpr (by linarith)
    set bTop : ℝ := (1 - t) * A + t * D
    have hD_le_A : D ≤ A := Real.log_le_log (by norm_num) (by norm_num)
    have hbTop_pos : 0 < bTop := by
      have : D ≤ bTop := by dsimp [bTop]; nlinarith
      linarith
    have hb_le_bTop : b ≤ bTop := by
      have ha_eq : a = (1 - t) * C + t * A := by dsimp [t]; field_simp [hAC_pos.ne']; ring
      have hdiff : bTop - (Real.log 2 - 2 * a) = (1 - t) * (2 * C + A - Real.log 2) := by
        dsimp [bTop]; rw [ha_eq, hB_eq]; ring
      have hnn : 0 ≤ (1 - t) * (2 * C + A - Real.log 2) := mul_nonneg (by linarith) (by linarith)
      linarith
    let s : ℝ := b / bTop
    have hs0 : 0 ≤ s := div_nonneg hb0 hbTop_pos.le
    have hs1 : s ≤ 1 := (div_le_one hbTop_pos).mpr hb_le_bTop
    have haA0 : 0 ≤ a / A := div_nonneg ha0 hA_pos.le
    have haA1 : a / A ≤ 1 := (div_le_one hA_pos).mpr ha1
    let lam : Fin 5 → ℝ
      | ⟨0, _⟩ => (1 - s) * (1 - a / A)
      | ⟨1, _⟩ => 0
      | ⟨2, _⟩ => (1 - s) * (a / A)
      | ⟨3, _⟩ => s * t
      | ⟨4, _⟩ => s * (1 - t)
    refine ⟨lam, ?_, ?_, ?_, ?_⟩
    · intro v; fin_cases v <;> dsimp [lam]
      · exact mul_nonneg (by linarith) (by linarith)
      · exact le_rfl
      · exact mul_nonneg (by linarith) haA0
      · exact mul_nonneg hs0 ht0
      · exact mul_nonneg hs0 (by linarith)
    · rw [Fin.sum_univ_five]; dsimp [lam]; ring
    · rw [Fin.sum_univ_five, hv0, hv1, hv2, hv3, hv4]; dsimp [lam]
      have ha_eq : t * A + (1 - t) * C = a := by dsimp [t]; field_simp [hAC_pos.ne']; ring
      have h1 : (1 - s) * (a / A) * A = (1 - s) * a := by field_simp [hA_pos.ne']
      have h2 : s * t * A + s * (1 - t) * C = s * a := by rw [← ha_eq]; ring
      linarith
    · rw [Fin.sum_univ_five, hv0, hv1, hv2, hv3, hv4]; dsimp [lam]
      have h1 : s * t * D + s * (1 - t) * A = s * bTop := by dsimp [bTop]; ring
      have h2 : s * bTop = b := div_mul_cancel₀ b hbTop_pos.ne'
      linarith

/-- One-step 2D-trapezoid elimination in `secantLogRatio 8`: replaces pair `(p, p + 1)` by its
5 convex-hull vertices `trap5VertLog`. -/
private theorem secantLogRatio8_elim_pair {M : ℝ} (p : ℕ) (hp : p + 1 < 7)
    (δ : Fin 7 → ℝ)
    (h0a : 0 ≤ δ ⟨p, by omega⟩) (h1a : δ ⟨p, by omega⟩ ≤ Real.log (4 / 3 : ℝ))
    (h0b : 0 ≤ δ ⟨p + 1, hp⟩) (h1b : δ ⟨p + 1, hp⟩ ≤ Real.log (4 / 3 : ℝ))
    (h3 : 2 * δ ⟨p, by omega⟩ + δ ⟨p + 1, hp⟩ ≤ Real.log 2)
    (hverts : ∀ v : Fin 5,
      secantLogRatio 8
        (Function.update (Function.update δ ⟨p, by omega⟩ (trap5VertLog v).1)
          ⟨p + 1, hp⟩ (trap5VertLog v).2) ≤ M) :
    secantLogRatio 8 δ ≤ M := by
  obtain ⟨lam, hlam0, hlam1, hsum_a, hsum_b⟩ := mem_convexHull_trap5 h0a h1a h0b h1b h3
  let δs : Fin 5 → Fin 7 → ℝ := fun v =>
    Function.update (Function.update δ ⟨p, by omega⟩ (trap5VertLog v).1)
      ⟨p + 1, hp⟩ (trap5VertLog v).2
  have hδ_eq : δ = fun j => ∑ v : Fin 5, lam v * δs v j := by
    ext j
    by_cases hj1 : j = ⟨p + 1, hp⟩
    · subst hj1
      have hpt : ∀ v : Fin 5, lam v * δs v ⟨p + 1, hp⟩ = lam v * (trap5VertLog v).2 := fun v => by
        simp [δs]
      simp_rw [hpt]; exact hsum_b.symm
    · by_cases hj0 : j = ⟨p, by omega⟩
      · subst hj0
        have hpt : ∀ v : Fin 5, lam v * δs v ⟨p, by omega⟩ = lam v * (trap5VertLog v).1 := fun v => by
          simp [δs, hj1]
        simp_rw [hpt]; exact hsum_a.symm
      · have hpt : ∀ v : Fin 5, lam v * δs v j = lam v * δ j := fun v => by
          simp [δs, hj1, hj0]
        simp_rw [hpt, ← Finset.sum_mul, hlam1, one_mul]
  have hconv := secantLogRatio_convex_comb (L := 8) Finset.univ lam (fun v _ => hlam0 v) hlam1 δs
  rw [← hδ_eq] at hconv
  calc secantLogRatio 8 δ
      ≤ ∑ v : Fin 5, lam v * secantLogRatio 8 (δs v) := hconv
    _ ≤ ∑ v : Fin 5, lam v * M :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hverts v) (hlam0 v)
    _ = (∑ v : Fin 5, lam v) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hlam1, one_mul]

/-- Pure-`ℕ` corner checker for all `2 × 5³ = 250` corners of `{1, 4/3} × T₅³` at `L = 8`
(all ratios scaled by `24`, `secantSum` scaled by `6`). -/
def checkTrap8CornersNat : Bool :=
  decide (∀ (b0 : Bool) (v1 v2 v3 : Fin 5),
    let r : Fin 7 → ℕ := fun j =>
      match j.1 with
      | 0 => if b0 then 32 else 24
      | 1 => (trap5VertNum v1).1
      | 2 => (trap5VertNum v1).2
      | 3 => (trap5VertNum v2).1
      | 4 => (trap5VertNum v2).2
      | 5 => (trap5VertNum v3).1
      | _ => (trap5VertNum v3).2
    let t : Fin 8 → ℕ := fun i =>
      ∏ j : Fin 7, if i.1 ≤ j.1 then r j else 24
    let sw6 : ℕ :=
      ∑ i : Fin 8, (if i.1 = 0 then 1 else if i.1 + 1 = 8 then 11 else 6) * t i
    sw6 ^ 8 ≤ (6 * 8) ^ 8 * ∏ i : Fin 8, t i)

private theorem trap5VertNum_pos (v : Fin 5) :
    0 < (trap5VertNum v).1 ∧ 0 < (trap5VertNum v).2 := by
  revert v; decide

private theorem trap8_corners_ok : checkTrap8CornersNat = true := by
  decide +kernel

/-- Exact `L = 8` single-block bound: every positive antitone HKZ-3 sequence of length `8`
satisfies `(secantSum t)^8 ≤ 8^8 * ∏ i, t i`. -/
private theorem secantSum_pow_le_8
    (t : Fin 8 → ℝ) (ht : ∀ i, 0 < t i)
    (hanti : ∀ (i : Fin 8) (hi : i.1 + 1 < 8), t ⟨i.1 + 1, hi⟩ ≤ t i)
    (ht2 : ∀ (i : Fin 8) (hi : i.1 + 1 < 8), 3 * t i ≤ 4 * t ⟨i.1 + 1, hi⟩)
    (ht3 : ∀ (i : Fin 8) (hi : i.1 + 2 < 8),
      (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, hi⟩) :
    (secantSum t) ^ 8 ≤ (8 : ℝ) ^ 8 * ∏ i : Fin 8, t i := by
  -- Corner bound for all 250 vertices of `{0, log(4/3)} × T₅³`
  have hcorners : ∀ (b0 : Bool) (v1 v2 v3 : Fin 5),
      let δc : Fin 7 → ℝ := fun j =>
        match j.1 with
        | 0 => if b0 then Real.log (4 / 3 : ℝ) else 0
        | 1 => (trap5VertLog v1).1
        | 2 => (trap5VertLog v1).2
        | 3 => (trap5VertLog v2).1
        | 4 => (trap5VertLog v2).2
        | 5 => (trap5VertLog v3).1
        | _ => (trap5VertLog v3).2
      secantLogRatio 8 δc ≤ (8 : ℝ) := by
    intro b0 v1 v2 v3 δc
    let r : Fin 7 → ℕ := fun j =>
      match j.1 with
      | 0 => if b0 then 32 else 24
      | 1 => (trap5VertNum v1).1
      | 2 => (trap5VertNum v1).2
      | 3 => (trap5VertNum v2).1
      | 4 => (trap5VertNum v2).2
      | 5 => (trap5VertNum v3).1
      | _ => (trap5VertNum v3).2
    let tN : Fin 8 → ℕ := fun i => ∏ j : Fin 7, if i.1 ≤ j.1 then r j else 24
    let tR : Fin 8 → ℝ := fun i => (tN i : ℝ)
    have hr_pos : ∀ j : Fin 7, 0 < r j := by
      intro j
      fin_cases j <;> dsimp [r]
      · cases b0 <;> norm_num
      · exact (trap5VertNum_pos v1).1
      · exact (trap5VertNum_pos v1).2
      · exact (trap5VertNum_pos v2).1
      · exact (trap5VertNum_pos v2).2
      · exact (trap5VertNum_pos v3).1
      · exact (trap5VertNum_pos v3).2
    have htR_pos : ∀ i : Fin 8, 0 < tR i := fun i =>
      Nat.cast_pos.mpr (Finset.prod_pos fun j _ => by split_ifs; exact hr_pos j; omega)
    have hnat_ineq := decide_eq_true_eq.mp trap8_corners_ok b0 v1 v2 v3
    dsimp only at hnat_ineq
    have h6_eq : ((∑ i : Fin 8, (if i.1 = 0 then 1 else if i.1 + 1 = 8 then 11 else 6) * tN i : ℕ) : ℝ) =
        6 * secantSum tR := by
      unfold secantSum
      simp only [show ¬ (8 ≤ 1) by omega, ↓reduceIte, Finset.mul_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [tR]; split_ifs <;> push_cast <;> ring
    have hpowR : (6 * secantSum tR) ^ 8 ≤ (6 * (8 : ℝ)) ^ 8 * ∏ i : Fin 8, tR i := by
      rw [← h6_eq]
      have hcast : (((∑ i : Fin 8, (if i.1 = 0 then 1 else if i.1 + 1 = 8 then 11 else 6) * tN i) ^ 8 : ℕ) : ℝ) ≤
          (((6 * 8) ^ 8 * ∏ i : Fin 8, tN i : ℕ) : ℝ) := by exact_mod_cast hnat_ineq
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_prod] at hcast
      simpa only [Nat.cast_ofNat] using hcast
    have hsecR : (secantSum tR) ^ 8 ≤ (8 : ℝ) ^ 8 * ∏ i : Fin 8, tR i := by
      rw [mul_pow, mul_pow, mul_assoc] at hpowR
      exact le_of_mul_le_mul_left hpowR (by positivity)
    have hrat_le : secantSum tR / (∏ i : Fin 8, tR i) ^ ((1 : ℝ) / (8 : ℝ)) ≤ (8 : ℝ) := by
      have hgm_pos : 0 < (∏ i : Fin 8, tR i) ^ ((1 : ℝ) / (8 : ℝ)) :=
        Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => htR_pos i) _
      rw [div_le_iff₀ hgm_pos]
      have hgm_pow : ((8 : ℝ) * (∏ i : Fin 8, tR i) ^ ((1 : ℝ) / (8 : ℝ))) ^ 8 =
          (8 : ℝ) ^ 8 * ∏ i : Fin 8, tR i := by
        rw [mul_pow, ← Real.rpow_natCast ((∏ i : Fin 8, tR i) ^ _),
            ← Real.rpow_mul (Finset.prod_pos fun i _ => htR_pos i).le]
        norm_num
      by_contra hgt; push Not at hgt
      have hp := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 8 ≠ 0)
      linarith
    have hdelta_eq : (fun j : Fin 7 => Real.log (tR ⟨j.1, by omega⟩ / tR ⟨j.1 + 1, by omega⟩)) = δc := by
      ext j
      have hdiv : tR ⟨j.1, by omega⟩ / tR ⟨j.1 + 1, by omega⟩ = (r j : ℝ) / 24 := by
        dsimp only [tR, tN]
        rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
        rw [Finset.prod_eq_single j]
        · have h2 : ¬ j.1 + 1 ≤ j.1 := by omega
          simp [h2]
        · intro k _ hkj
          have hiff : j.1 ≤ k.1 ↔ j.1 + 1 ≤ k.1 := by
            have : k.1 ≠ j.1 := fun h => hkj (Fin.ext h); omega
          by_cases hk : j.1 ≤ k.1
          · have hk' : j.1 + 1 ≤ k.1 := hiff.mp hk
            simp only [hk, hk', ↓reduceIte]
            exact div_self (Nat.cast_ne_zero.mpr (hr_pos k).ne')
          · have hk' : ¬ j.1 + 1 ≤ k.1 := fun h => hk (hiff.mpr h)
            simp only [hk, hk', ↓reduceIte]; norm_num
        · intro hm; exact absurd (Finset.mem_univ j) hm
      rw [hdiv]
      fin_cases j
      · dsimp [δc, r]; cases b0 <;> norm_num
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    rw [← hdelta_eq, ← secantSum_div_gm_eq_secantLogRatio (by omega) tR htR_pos]
    exact hrat_le
  -- Now reduce `δ` of `t` through `δ₀ ∈ [0, log(4/3)]` and pairs `(1,2), (3,4), (5,6) ∈ T₅`!
  let δ : Fin 7 → ℝ := fun j => Real.log (t ⟨j.1, by omega⟩ / t ⟨j.1 + 1, by omega⟩)
  have hδ_b : ∀ j : Fin 7, 0 ≤ δ j ∧ δ j ≤ Real.log (4 / 3 : ℝ) := fun j => by
    have hj : j.1 + 1 < 8 := by have := j.isLt; omega
    have h1 : 1 ≤ t ⟨j.1, by omega⟩ / t ⟨j.1 + 1, hj⟩ :=
      (one_le_div (ht _)).mpr (hanti ⟨j.1, by omega⟩ hj)
    have h2 : t ⟨j.1, by omega⟩ / t ⟨j.1 + 1, hj⟩ ≤ 4 / 3 :=
      (div_le_iff₀ (ht _)).mpr (by linarith [ht2 ⟨j.1, by omega⟩ hj])
    exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) h2⟩
  have hδ_3 : ∀ p (hp : p + 1 < 7), 2 * δ ⟨p, by omega⟩ + δ ⟨p + 1, hp⟩ ≤ Real.log 2 := fun p hp => by
    have htp : 0 < t ⟨p, by omega⟩ := ht ⟨p, by omega⟩
    have ht1 : 0 < t ⟨p + 1, by omega⟩ := ht ⟨p + 1, by omega⟩
    have ht2' : 0 < t ⟨p + 2, by omega⟩ := ht ⟨p + 2, by omega⟩
    have hmul : (t ⟨p, by omega⟩ / t ⟨p + 1, by omega⟩) ^ 2 *
        (t ⟨p + 1, by omega⟩ / t ⟨p + 2, by omega⟩) ≤ 2 := by
      have hp2 : (⟨p, by omega⟩ : Fin 8).1 + 2 < 8 := by dsimp; omega
      have h3 := ht3 ⟨p, by omega⟩ hp2
      have hid : (t ⟨p, by omega⟩ / t ⟨p + 1, by omega⟩) ^ 2 *
          (t ⟨p + 1, by omega⟩ / t ⟨p + 2, by omega⟩) =
          (t ⟨p, by omega⟩) ^ 2 / (t ⟨p + 1, by omega⟩ * t ⟨p + 2, by omega⟩) := by
        field_simp [ht1.ne', ht2'.ne']
      rw [hid, div_le_iff₀ (mul_pos ht1 ht2')]
      linarith
    have hlog := Real.log_le_log (mul_pos (pow_pos (div_pos htp ht1) 2) (div_pos ht1 ht2')) hmul
    rw [Real.log_mul (pow_pos (div_pos htp ht1) 2).ne' (div_pos ht1 ht2').ne', Real.log_pow] at hlog
    simpa [δ] using hlog
  have hlog43_pos : (0 : ℝ) < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hrat_t : secantLogRatio 8 δ ≤ (8 : ℝ) := by
    -- Step 0: eliminate `δ 0 ∈ [0, log(4/3)]`
    let δ0 := Function.update δ 0 0
    let δ1 := Function.update δ 0 (Real.log (4 / 3 : ℝ))
    let lam : Bool → ℝ := fun b => if b then δ 0 / Real.log (4 / 3 : ℝ) else 1 - δ 0 / Real.log (4 / 3 : ℝ)
    have hlam0 : ∀ b ∈ (Finset.univ : Finset Bool), 0 ≤ lam b := fun b _ => by
      cases b <;> simp only [lam, Bool.false_eq_true, ↓reduceIte]
      · have : δ 0 / Real.log (4 / 3 : ℝ) ≤ 1 := (div_le_one hlog43_pos).mpr (hδ_b 0).2
        linarith
      · exact div_nonneg (hδ_b 0).1 hlog43_pos.le
    have hlam1 : ∑ b : Bool, lam b = 1 := by simp [lam]
    have hδ_comb : δ = fun j => ∑ b : Bool, lam b * (if b then δ1 else δ0) j := by
      ext j; rw [Fintype.sum_bool]
      by_cases hj : j = 0
      · subst hj; simp only [lam, δ1, δ0, ↓reduceIte, Bool.false_eq_true, Function.update_self, mul_zero, add_zero]
        exact (div_mul_cancel₀ (δ 0) hlog43_pos.ne').symm
      · simp only [lam, δ1, δ0, ↓reduceIte, Bool.false_eq_true, Function.update_of_ne hj]; ring
    have hconv0 := secantLogRatio_convex_comb (L := 8) Finset.univ lam hlam0 hlam1 (fun b => if b then δ1 else δ0)
    rw [← hδ_comb] at hconv0
    have hstep0 : ∀ b0 : Bool,
        secantLogRatio 8 (if b0 then δ1 else δ0) ≤ (8 : ℝ) := by
      intro b0
      let dA : Fin 7 → ℝ := Function.update δ 0 (if b0 then Real.log (4 / 3 : ℝ) else 0)
      have hdA_eq : (if b0 then δ1 else δ0) = dA := by cases b0 <;> rfl
      rw [hdA_eq]
      have hdA_gt : ∀ j : Fin 7, j ≠ 0 → dA j = δ j := fun j hj => Function.update_of_ne hj _ _
      -- Step 1: eliminate pair `(1, 2)`
      refine secantLogRatio8_elim_pair 1 (by omega) dA
        (by rw [hdA_gt _ (by decide)]; exact (hδ_b 1).1)
        (by rw [hdA_gt _ (by decide)]; exact (hδ_b 1).2)
        (by rw [hdA_gt _ (by decide)]; exact (hδ_b 2).1)
        (by rw [hdA_gt _ (by decide)]; exact (hδ_b 2).2)
        (by rw [hdA_gt _ (by decide), hdA_gt _ (by decide)]; exact hδ_3 1 (by omega))
        fun v1 => ?_
      -- Step 2: eliminate pair `(3, 4)`
      let dB := Function.update (Function.update dA 1 (trap5VertLog v1).1) 2 (trap5VertLog v1).2
      have hdB_gt : ∀ j : Fin 7, j.1 ≥ 3 → dB j = δ j := fun j hj => by
        have h1 : j ≠ 2 := fun h => by subst h; omega
        have h2 : j ≠ 1 := fun h => by subst h; omega
        have h3 : j ≠ 0 := fun h => by subst h; omega
        simp [dB, h1, h2, hdA_gt j h3]
      refine secantLogRatio8_elim_pair 3 (by omega) dB
        (by rw [hdB_gt _ (by decide)]; exact (hδ_b 3).1)
        (by rw [hdB_gt _ (by decide)]; exact (hδ_b 3).2)
        (by rw [hdB_gt _ (by decide)]; exact (hδ_b 4).1)
        (by rw [hdB_gt _ (by decide)]; exact (hδ_b 4).2)
        (by rw [hdB_gt _ (by decide), hdB_gt _ (by decide)]; exact hδ_3 3 (by omega))
        fun v2 => ?_
      -- Step 3: eliminate pair `(5, 6)`
      let dC := Function.update (Function.update dB 3 (trap5VertLog v2).1) 4 (trap5VertLog v2).2
      have hdC_gt : ∀ j : Fin 7, j.1 ≥ 5 → dC j = δ j := fun j hj => by
        have h1 : j ≠ 4 := fun h => by subst h; omega
        have h2 : j ≠ 3 := fun h => by subst h; omega
        simp [dC, h1, h2, hdB_gt j (by omega)]
      refine secantLogRatio8_elim_pair 5 (by omega) dC
        (by rw [hdC_gt _ (by decide)]; exact (hδ_b 5).1)
        (by rw [hdC_gt _ (by decide)]; exact (hδ_b 5).2)
        (by rw [hdC_gt _ (by decide)]; exact (hδ_b 6).1)
        (by rw [hdC_gt _ (by decide)]; exact (hδ_b 6).2)
        (by rw [hdC_gt _ (by decide), hdC_gt _ (by decide)]; exact hδ_3 5 (by omega))
        fun v3 => ?_
      have hfinal_eq :
          Function.update (Function.update dC ⟨5, by omega⟩ (trap5VertLog v3).1) ⟨5 + 1, by omega⟩ (trap5VertLog v3).2 =
          (fun j : Fin 7 =>
            match j.1 with
            | 0 => if b0 then Real.log (4 / 3 : ℝ) else 0
            | 1 => (trap5VertLog v1).1
            | 2 => (trap5VertLog v1).2
            | 3 => (trap5VertLog v2).1
            | 4 => (trap5VertLog v2).2
            | 5 => (trap5VertLog v3).1
            | _ => (trap5VertLog v3).2) := by
        ext j; fin_cases j <;> simp [dC, dB, dA]
      rw [hfinal_eq]
      exact hcorners b0 v1 v2 v3
    calc secantLogRatio 8 δ
        ≤ ∑ b : Bool, lam b * secantLogRatio 8 (if b then δ1 else δ0) := hconv0
      _ ≤ ∑ b : Bool, lam b * (8 : ℝ) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hstep0 b) (hlam0 b (Finset.mem_univ b))
      _ = (∑ b : Bool, lam b) * 8 := (Finset.sum_mul _ _ _).symm
      _ = 8 := by rw [hlam1, one_mul]
  rw [← secantSum_div_gm_eq_secantLogRatio (by omega) t ht] at hrat_t
  have hprod_pos : 0 < ∏ i : Fin 8, t i := Finset.prod_pos fun i _ => ht i
  have hgm_pos : 0 < (∏ i : Fin 8, t i) ^ ((1 : ℝ) / (8 : ℝ)) := Real.rpow_pos_of_pos hprod_pos _
  have hsec_le : secantSum t ≤ (8 : ℝ) * (∏ i : Fin 8, t i) ^ ((1 : ℝ) / (8 : ℝ)) :=
    (div_le_iff₀ hgm_pos).mp hrat_t
  have hsec_nn : 0 ≤ secantSum t := by
    unfold secantSum; simp only [show ¬ (8 ≤ 1) by omega, ↓reduceIte]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (by split_ifs <;> norm_num) (ht i).le
  have hpow := pow_le_pow_left₀ hsec_nn hsec_le 8
  rw [mul_pow, ← Real.rpow_natCast ((∏ i : Fin 8, t i) ^ _), ← Real.rpow_mul hprod_pos.le,
      show (1 : ℝ) / (8 : ℝ) * (8 : ℕ) = 1 by norm_num, Real.rpow_one] at hpow
  exact hpow

/-! ### `9 ≤ L ≤ 16` (`hkz3CertC16`) and Universal `L ≥ 17` (`geomBlockConstR L (3/4)`) Bridges -/

/-- Super-multiplicativity ratio `c_k = hkz3CertC16 k / k^k` (`c_0 = 1`). -/
def hkz3RatioQ (k : ℕ) : ℚ :=
  if k = 0 then 1 else hkz3CertC16 k / (k : ℚ) ^ k

private theorem hkz3RatioQ_supermult :
    (∀ k : Fin 17, 0 < hkz3RatioQ k.1) ∧
    (∀ a b : Fin 17, a.1 + b.1 ≤ 16 → hkz3RatioQ a.1 * hkz3RatioQ b.1 ≤ hkz3RatioQ (a.1 + b.1)) := by
  decide +kernel

/-- Elementary Chebyshev/antitone prefix-average bound: if `t : Fin m → ℝ` is non-increasing,
then `((k + 1) / m) * ∑ t ≤ ∑_{i ≤ k} t i`. -/
private theorem prefix_avg_ge_of_antitone {m : ℕ} (hm : 0 < m) (t : Fin m → ℝ)
    (hanti : ∀ (i : Fin m) (hi : i.1 + 1 < m), t ⟨i.1 + 1, hi⟩ ≤ t i)
    (k : Fin m) :
    ((k.1 + 1 : ℕ) : ℝ) / (m : ℝ) * (∑ i : Fin m, t i) ≤ ∑ i ∈ Finset.Iic k, t i := by
  have hanti' : ∀ a b : Fin m, a ≤ b → t b ≤ t a := by
    intro a b hab
    have hstep : ∀ d : ℕ, ∀ h : a.1 + d < m, t ⟨a.1 + d, h⟩ ≤ t a := by
      intro d; induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro h
        exact (hanti ⟨a.1 + d, by omega⟩ h).trans (ih (by omega))
    have hd : a.1 + (b.1 - a.1) = b.1 := by have : a.1 ≤ b.1 := hab; omega
    have h1 := hstep (b.1 - a.1) (by omega)
    have hidx : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin m) = b := Fin.ext hd
    rwa [hidx] at h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
  have hcardL : (Finset.Iic k).card = k.1 + 1 := by
    have hbij : (Finset.Iic k).card = (Finset.range (k.1 + 1)).card :=
      Finset.card_bij (fun x _ => x.1)
        (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hx))))
        (fun _ _ _ _ h => Fin.ext h)
        (fun j hj => ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
          Finset.mem_Iic.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), rfl⟩)
    rw [hbij, Finset.card_range]
  have hcardR : (Finset.Iic k)ᶜ.card = m - (k.1 + 1) := by
    rw [Finset.card_compl, Fintype.card_fin, hcardL]
  have hL_ge : ((k.1 + 1 : ℕ) : ℝ) * t k ≤ ∑ i ∈ Finset.Iic k, t i := by
    calc ((k.1 + 1 : ℕ) : ℝ) * t k
        = ∑ _i ∈ Finset.Iic k, t k := by rw [Finset.sum_const, hcardL, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.Iic k, t i := Finset.sum_le_sum fun i hi => hanti' i k (Finset.mem_Iic.mp hi)
  have hR_le : ∑ i ∈ (Finset.Iic k)ᶜ, t i ≤ ((m - (k.1 + 1) : ℕ) : ℝ) * t k := by
    calc ∑ i ∈ (Finset.Iic k)ᶜ, t i
        ≤ ∑ _i ∈ (Finset.Iic k)ᶜ, t k := Finset.sum_le_sum fun i hi => by
          have hnot : ¬ i ≤ k := by simpa using hi
          exact hanti' k i (le_of_not_ge hnot)
      _ = ((m - (k.1 + 1) : ℕ) : ℝ) * t k := by rw [Finset.sum_const, hcardR, nsmul_eq_mul]
  have hsplit : ∑ i : Fin m, t i = (∑ i ∈ Finset.Iic k, t i) + ∑ i ∈ (Finset.Iic k)ᶜ, t i := by
    rw [add_comm]; exact (Finset.sum_compl_add_sum (Finset.Iic k) t).symm
  have hm_cast : ((m - (k.1 + 1) : ℕ) : ℝ) + ((k.1 + 1 : ℕ) : ℝ) = (m : ℝ) := by
    have : k.1 + 1 ≤ m := k.isLt; exact_mod_cast Nat.sub_add_cancel this
  have hmul : ((k.1 + 1 : ℕ) : ℝ) * ∑ i ∈ (Finset.Iic k)ᶜ, t i ≤
      ((m - (k.1 + 1) : ℕ) : ℝ) * ∑ i ∈ Finset.Iic k, t i :=
    calc ((k.1 + 1 : ℕ) : ℝ) * ∑ i ∈ (Finset.Iic k)ᶜ, t i
        ≤ ((k.1 + 1 : ℕ) : ℝ) * (((m - (k.1 + 1) : ℕ) : ℝ) * t k) :=
          mul_le_mul_of_nonneg_left hR_le (Nat.cast_nonneg _)
      _ = ((m - (k.1 + 1) : ℕ) : ℝ) * (((k.1 + 1 : ℕ) : ℝ) * t k) := by ring
      _ ≤ ((m - (k.1 + 1) : ℕ) : ℝ) * ∑ i ∈ Finset.Iic k, t i :=
          mul_le_mul_of_nonneg_left hL_ge (Nat.cast_nonneg _)
  rw [hsplit, ← hm_cast]
  linarith

/-- For `1 ≤ m ≤ 16`, every positive antitone HKZ-3 sequence satisfies
`(∑ t_i)^m ≤ hkz3CertC16 m * ∏ t_i` (via `Hkz3Pooling.prod_ge_of_dp_hkz3`). -/
private theorem sum_pow_le_hkz3CertC16 {m : ℕ} (hm1 : 1 ≤ m) (hm16 : m ≤ 16)
    (t : Fin m → ℝ) (ht_pos : ∀ i, 0 < t i)
    (hanti : ∀ (i : Fin m) (hi : i.1 + 1 < m), t ⟨i.1 + 1, hi⟩ ≤ t i)
    (ht2 : ∀ (i : Fin m) (hi : i.1 + 1 < m), 3 * t i ≤ 4 * t ⟨i.1 + 1, hi⟩)
    (ht3 : ∀ (i : Fin m) (hi : i.1 + 2 < m),
      (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, hi⟩) :
    (∑ i : Fin m, t i) ^ m ≤ (hkz3CertC16 m : ℝ) * ∏ i : Fin m, t i := by
  set S : ℝ := ∑ i : Fin m, t i
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ => ht_pos i) ⟨⟨0, hm1⟩, Finset.mem_univ _⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  let F : Fin m → ℝ := fun k => ((k.1 + 1 : ℕ) : ℝ) / (m : ℝ) * S
  let P : Fin m → ℝ := fun k => (S / (m : ℝ)) ^ (k.1 + 1) / (hkz3RatioQ (k.1 + 1) : ℝ)
  have hR_pos : ∀ k : ℕ, k ≤ 16 → (0 : ℝ) < (hkz3RatioQ k : ℝ) := fun k hk => by
    exact_mod_cast hkz3RatioQ_supermult.1 ⟨k, by omega⟩
  have hprod := prod_ge_of_dp_hkz3 hm1 F P (fun L => (hkz3CertC16 L : ℝ))
    (fun j => by
      unfold prevFR; dsimp only [F]
      split_ifs with hz
      · positivity
      · have hlt : ((j.1 - 1 + 1 : ℕ) : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j.1 - 1 + 1 < j.1 + 1)
        exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlt hm_pos) hS_pos)
    (fun i => div_pos (pow_pos (div_pos hS_pos hm_pos) _) (hR_pos (i.1 + 1) (by omega)))
    (fun L hL1 hLm => hkz3BlockConst_le_cert16 L hL1 (hLm.trans hm16))
    (fun a b hab => by
      set L : ℕ := b.1 - a.1 + 1
      have hFdiff : F b - prevFR F a = (L : ℝ) / (m : ℝ) * S := by
        unfold prevFR; dsimp only [F, L]
        split_ifs with hz
        · simp [hz]
        · have hsub : ((b.1 + 1 : ℕ) : ℝ) - ((a.1 - 1 + 1 : ℕ) : ℝ) = ((b.1 - a.1 + 1 : ℕ) : ℝ) := by
            have hab' : a.1 ≤ b.1 := hab
            have hle : a.1 - 1 + 1 ≤ b.1 + 1 := by omega
            have hnat : b.1 + 1 - (a.1 - 1 + 1) = b.1 - a.1 + 1 := by omega
            rw [← Nat.cast_sub hle, hnat]
          rw [← sub_mul, ← sub_div, hsub]
      have hPprev : prevPR P a = (S / (m : ℝ)) ^ a.1 / (hkz3RatioQ a.1 : ℝ) := by
        unfold prevPR; dsimp only [P]
        split_ifs with hz
        · simp [hz, hkz3RatioQ]
        · have : a.1 - 1 + 1 = a.1 := by omega
          simp [this]
      have hC_eq : (hkz3CertC16 L : ℝ) = (hkz3RatioQ L : ℝ) * (L : ℝ) ^ L := by
        have hL0 : L ≠ 0 := by dsimp [L]; omega
        have hQ : hkz3RatioQ L = hkz3CertC16 L / (L : ℚ) ^ L := by simp [hkz3RatioQ, hL0]
        have hR : (hkz3RatioQ L : ℝ) = (hkz3CertC16 L : ℝ) / (L : ℝ) ^ L := by
          rw [hQ]; push_cast; rfl
        rw [hR, div_mul_cancel₀ _ (pow_ne_zero L (Nat.cast_ne_zero.mpr hL0))]
      have hsup : (hkz3RatioQ a.1 : ℝ) * (hkz3RatioQ L : ℝ) ≤ (hkz3RatioQ (b.1 + 1) : ℝ) := by
        have haLb : a.1 + L = b.1 + 1 := by dsimp [L]; have : a.1 ≤ b.1 := hab; omega
        have hq := hkz3RatioQ_supermult.2 ⟨a.1, by omega⟩ ⟨L, by dsimp [L]; omega⟩ (by dsimp [L]; omega)
        rw [haLb] at hq
        exact_mod_cast hq
      rw [hFdiff, hPprev, hC_eq]
      dsimp only [P]
      have hpow_split : (S / (m : ℝ)) ^ (b.1 + 1) = (S / (m : ℝ)) ^ a.1 * (S / (m : ℝ)) ^ L := by
        rw [← pow_add]; congr 1; dsimp [L]; have : a.1 ≤ b.1 := hab; omega
      have hpow_L : ((L : ℝ) / (m : ℝ) * S) ^ L = (L : ℝ) ^ L * (S / (m : ℝ)) ^ L := by
        rw [show (L : ℝ) / (m : ℝ) * S = (L : ℝ) * (S / (m : ℝ)) by ring, mul_pow]
      rw [hpow_split, hpow_L]
      have hra := hR_pos a.1 (by omega)
      have hrb := hR_pos (b.1 + 1) (by omega)
      have hfac_nn : 0 ≤ (S / (m : ℝ)) ^ a.1 * (S / (m : ℝ)) ^ L * (L : ℝ) ^ L := by positivity
      have hdiv_le : (hkz3RatioQ L : ℝ) / (hkz3RatioQ (b.1 + 1) : ℝ) ≤ 1 / (hkz3RatioQ a.1 : ℝ) := by
        rw [div_le_div_iff₀ hrb hra]; linarith
      have hL_rew : ((S / (m : ℝ)) ^ a.1 * (S / (m : ℝ)) ^ L) / (hkz3RatioQ (b.1 + 1) : ℝ) *
          ((hkz3RatioQ L : ℝ) * (L : ℝ) ^ L) =
          ((S / (m : ℝ)) ^ a.1 * (S / (m : ℝ)) ^ L * (L : ℝ) ^ L) *
            ((hkz3RatioQ L : ℝ) / (hkz3RatioQ (b.1 + 1) : ℝ)) := by ring
      have hR_rew : ((S / (m : ℝ)) ^ a.1 / (hkz3RatioQ a.1 : ℝ)) *
          ((L : ℝ) ^ L * (S / (m : ℝ)) ^ L) =
          ((S / (m : ℝ)) ^ a.1 * (S / (m : ℝ)) ^ L * (L : ℝ) ^ L) *
            (1 / (hkz3RatioQ a.1 : ℝ)) := by ring
      rw [hL_rew, hR_rew]
      exact mul_le_mul_of_nonneg_left hdiv_le hfac_nn)
    t ht_pos ht2 ht3 (fun k => prefix_avg_ge_of_antitone hm1 t hanti k)
  have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm1
  have hPlast : P ⟨m - 1, by omega⟩ = S ^ m / (hkz3CertC16 m : ℝ) := by
    dsimp only [P]
    rw [hm_sub]
    have hm0 : m ≠ 0 := by omega
    have hQ : hkz3RatioQ m = hkz3CertC16 m / (m : ℚ) ^ m := by simp [hkz3RatioQ, hm0]
    have hR : (hkz3RatioQ m : ℝ) = (hkz3CertC16 m : ℝ) / (m : ℝ) ^ m := by rw [hQ]; push_cast; rfl
    rw [hR, div_pow]
    have hm_pow_ne : (m : ℝ) ^ m ≠ 0 := pow_ne_zero m hm_pos.ne'
    have hC_pos : (0 : ℝ) < (hkz3CertC16 m : ℝ) :=
      lt_of_lt_of_le (hkz3BlockConst_pos m) (hkz3BlockConst_le_cert16 m hm1 hm16)
    field_simp [hm_pow_ne, hC_pos.ne']
  rw [hPlast] at hprod
  have hC_pos : (0 : ℝ) < (hkz3CertC16 m : ℝ) :=
    lt_of_lt_of_le (hkz3BlockConst_pos m) (hkz3BlockConst_le_cert16 m hm1 hm16)
  have h1 := (div_le_iff₀ hC_pos).mp hprod
  linarith

/-- Universal (`∀ m ≥ 1`) HKZ-2 single-block bound via `Staged.kz_prod_ge_of_pooled`:
every positive antitone HKZ-2 sequence satisfies `(∑ t_i)^m ≤ geomBlockConstR m (3/4) * ∏ t_i`. -/
private theorem sum_pow_le_geom34 {m : ℕ} (hm : 1 ≤ m)
    (t : Fin m → ℝ) (ht_pos : ∀ i, 0 < t i)
    (hanti : ∀ (i : Fin m) (hi : i.1 + 1 < m), t ⟨i.1 + 1, hi⟩ ≤ t i)
    (ht2 : ∀ (i : Fin m) (hi : i.1 + 1 < m), 3 * t i ≤ 4 * t ⟨i.1 + 1, hi⟩) :
    (∑ i : Fin m, t i) ^ m ≤ geomBlockConstR m (3 / 4 : ℝ) * ∏ i : Fin m, t i := by
  set S : ℝ := ∑ i : Fin m, t i
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ => ht_pos i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set G : ℝ := ∑ j : Fin m, (4 / 3 : ℝ) ^ j.1
  have hG_pos : 0 < G := Finset.sum_pos (fun j _ => by positivity) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let d : Fin m → ℝ := fun i => (S / G) * (4 / 3 : ℝ) ^ i.1
  have hd_pos : ∀ i : Fin m, 0 < d i := fun i => by dsimp [d]; positivity
  have hd_sum : ∑ i : Fin m, d i = S := by
    dsimp only [d]; rw [← Finset.mul_sum]; exact div_mul_cancel₀ S hG_pos.ne'
  have hd_inc : ∀ (i : Fin m) (h : i.1 + 1 < m), 4 * d i ≤ 3 * d ⟨i.1 + 1, h⟩ := fun i h => by
    dsimp only [d]; rw [pow_succ]; linarith
  -- Since `d` is monotone increasing, prefix average of `d` ≤ overall average `S / m` ≤ prefix average of `t`!
  have hd_pref : ∀ k : Fin m, ∑ i ∈ Finset.Iic k, d i ≤ ((k.1 + 1 : ℕ) : ℝ) / (m : ℝ) * S := by
    intro k
    have hmono : ∀ a b : Fin m, a ≤ b → d a ≤ d b := fun a b hab => by
      dsimp only [d]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hab) (div_pos hS_pos hG_pos).le
    have hcardL : (Finset.Iic k).card = k.1 + 1 := by
      have hbij : (Finset.Iic k).card = (Finset.range (k.1 + 1)).card :=
        Finset.card_bij (fun x _ => x.1)
          (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hx))))
          (fun _ _ _ _ h => Fin.ext h)
          (fun j hj => ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
            Finset.mem_Iic.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), rfl⟩)
      rw [hbij, Finset.card_range]
    have hcardR : (Finset.Iic k)ᶜ.card = m - (k.1 + 1) := by
      rw [Finset.card_compl, Fintype.card_fin, hcardL]
    have hL_le : ∑ i ∈ Finset.Iic k, d i ≤ ((k.1 + 1 : ℕ) : ℝ) * d k := by
      calc ∑ i ∈ Finset.Iic k, d i
          ≤ ∑ _i ∈ Finset.Iic k, d k := Finset.sum_le_sum fun i hi => hmono i k (Finset.mem_Iic.mp hi)
        _ = ((k.1 + 1 : ℕ) : ℝ) * d k := by rw [Finset.sum_const, hcardL, nsmul_eq_mul]
    have hR_ge : ((m - (k.1 + 1) : ℕ) : ℝ) * d k ≤ ∑ i ∈ (Finset.Iic k)ᶜ, d i := by
      calc ((m - (k.1 + 1) : ℕ) : ℝ) * d k
          = ∑ _i ∈ (Finset.Iic k)ᶜ, d k := by rw [Finset.sum_const, hcardR, nsmul_eq_mul]
        _ ≤ ∑ i ∈ (Finset.Iic k)ᶜ, d i := Finset.sum_le_sum fun i hi => by
            have hnot : ¬ i ≤ k := by simpa using hi
            exact hmono k i (le_of_not_ge hnot)
    have hsplit : S = (∑ i ∈ Finset.Iic k, d i) + ∑ i ∈ (Finset.Iic k)ᶜ, d i := by
      rw [← hd_sum, add_comm]; exact (Finset.sum_compl_add_sum (Finset.Iic k) d).symm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm_cast : ((m - (k.1 + 1) : ℕ) : ℝ) + ((k.1 + 1 : ℕ) : ℝ) = (m : ℝ) := by
      have : k.1 + 1 ≤ m := k.isLt; exact_mod_cast Nat.sub_add_cancel this
    have hmul : ((m - (k.1 + 1) : ℕ) : ℝ) * ∑ i ∈ Finset.Iic k, d i ≤
        ((k.1 + 1 : ℕ) : ℝ) * ∑ i ∈ (Finset.Iic k)ᶜ, d i :=
      calc ((m - (k.1 + 1) : ℕ) : ℝ) * ∑ i ∈ Finset.Iic k, d i
          ≤ ((m - (k.1 + 1) : ℕ) : ℝ) * (((k.1 + 1 : ℕ) : ℝ) * d k) :=
            mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg _)
        _ = ((k.1 + 1 : ℕ) : ℝ) * (((m - (k.1 + 1) : ℕ) : ℝ) * d k) := by ring
        _ ≤ ((k.1 + 1 : ℕ) : ℝ) * ∑ i ∈ (Finset.Iic k)ᶜ, d i :=
            mul_le_mul_of_nonneg_left hR_ge (Nat.cast_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos, hsplit, ← hm_cast]
    linarith
  have hprod := kz_prod_ge_of_pooled t d ht_pos hd_pos ht2 hd_inc
    (fun k => (hd_pref k).trans (prefix_avg_ge_of_antitone hm t hanti k))
  -- Compute `∏ d i = S^m / geomBlockConstR m (3/4)`
  have hG_rev : G = (4 / 3 : ℝ) ^ (m - 1) * ∑ i : Fin m, (3 / 4 : ℝ) ^ i.1 := by
    dsimp only [G]
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => ⟨m - 1 - j.1, by omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun i _ => ⟨⟨m - 1 - i.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun j _ => by
        dsimp only
        have hpow : (4 / 3 : ℝ) ^ (m - 1) = (4 / 3 : ℝ) ^ j.1 * (4 / 3 : ℝ) ^ (m - 1 - j.1) := by
          rw [← pow_add]; congr 1; have := j.isLt; omega
        rw [hpow, mul_assoc, ← mul_pow]; norm_num)
  have hsum_idx : ∑ i : Fin m, i.1 = m * (m - 1) / 2 := by
    have h1 : ∑ i : Fin m, i.1 = ∑ k ∈ Finset.range m, k := by
      refine Finset.sum_bij (fun i _ => i.1)
        (fun i _ => Finset.mem_range.mpr i.isLt)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [h1, Finset.sum_range_id]
  have hprod_d : ∏ i : Fin m, d i = S ^ m / geomBlockConstR m (3 / 4 : ℝ) := by
    dsimp only [d]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum, hsum_idx, div_pow, hG_rev, mul_pow, ← pow_mul]
    unfold geomBlockConstR
    have h43 : (4 / 3 : ℝ) = ((3 / 4 : ℝ))⁻¹ := by norm_num
    have h2div : m * (m - 1) / 2 + m * (m - 1) / 2 = (m - 1) * m := by
      rcases Nat.even_mul_pred_self m with ⟨q, hq⟩
      rw [mul_comm (m - 1) m, hq]; omega
    have h34_pos : (0 : ℝ) < (3 / 4 : ℝ) := by norm_num
    have hS34_pos : 0 < (∑ i : Fin m, (3 / 4 : ℝ) ^ i.1) ^ m :=
      pow_pos (Finset.sum_pos (fun i _ => by positivity) ⟨⟨0, hm⟩, Finset.mem_univ _⟩) m
    rw [h43, inv_pow, inv_pow, ← h2div, pow_add]
    field_simp [hS34_pos.ne', (pow_pos h34_pos _).ne']
  rw [hprod_d] at hprod
  have hgeom_pos : 0 < geomBlockConstR m (3 / 4 : ℝ) := geomBlockConstR_pos hm (by norm_num)
  have h1 := (div_le_iff₀ hgeom_pos).mp hprod
  linarith

/-- **Universal Single-Block 2D-Voronoi + HKZ-3 Constant (`vor2dBlockConst`, `∀ L`):**
- `1 ≤ L ≤ 8`: exact **`L^L`** (`ρ = 1`!),
- `9 ≤ L ≤ 16`: **`hkz3CertC16 L`** (from `HKZ-3`),
- `L ≥ 17`: **`geomBlockConstR L (3 / 4)`** (universal fallback). -/
noncomputable def vor2dBlockConst (L : ℕ) : ℝ :=
  if L ≤ 8 then ((L : ℝ) ^ L)
  else if L ≤ 16 then (hkz3CertC16 L : ℝ)
  else geomBlockConstR L (3 / 4 : ℝ)

theorem vor2dBlockConst_pos {L : ℕ} (hL : 1 ≤ L) : 0 < vor2dBlockConst L := by
  unfold vor2dBlockConst
  split_ifs with h8 h16
  · positivity
  · exact lt_of_lt_of_le (hkz3BlockConst_pos L) (hkz3BlockConst_le_cert16 L hL h16)
  · exact geomBlockConstR_pos hL (by norm_num)

/-- **Master Universal Single-Block Inequality (`vor2d_single_block_bound`, `∀ L ≥ 1`):**
Every positive antitone HKZ-3 sequence `t : Fin L → ℝ` satisfies
`(dpVor t) ^ L ≤ vor2dBlockConst L * ∏ i : Fin L, t i`. -/
theorem vor2d_single_block_bound {L : ℕ} (hL : 1 ≤ L)
    (t : Fin L → ℝ) (ht_pos : ∀ i, 0 < t i)
    (hanti : ∀ (i : Fin L) (hi : i.1 + 1 < L), t ⟨i.1 + 1, hi⟩ ≤ t i)
    (ht2 : ∀ (i : Fin L) (hi : i.1 + 1 < L), 3 * t i ≤ 4 * t ⟨i.1 + 1, hi⟩)
    (ht3 : ∀ (i : Fin L) (hi : i.1 + 2 < L),
      (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, hi⟩) :
    (dpVor t) ^ L ≤ vor2dBlockConst L * ∏ i : Fin L, t i := by
  have hdp_nn : 0 ≤ dpVor t := dpVorAux_nonneg t ht_pos L le_rfl
  by_cases h1 : L = 1
  · subst h1
    simp [vor2dBlockConst, dpVor, dpVorAux]
  · by_cases h8 : L ≤ 8
    · have hle_sec : (dpVor t) ^ L ≤ (secantSum t) ^ L :=
        pow_le_pow_left₀ hdp_nn (dpVor_le_secantSum (by omega) t ht_pos hanti ht2) L
      have hsec_bound : (secantSum t) ^ L ≤ (L : ℝ) ^ L * ∏ i : Fin L, t i := by
        rcases (by omega : L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact secantSum_pow_le_of_hypercubeNat (by omega) hypercube_corners_2_to_7_ok.1 t ht_pos hanti ht2
        · exact secantSum_pow_le_of_hypercubeNat (by omega) hypercube_corners_2_to_7_ok.2.1 t ht_pos hanti ht2
        · exact secantSum_pow_le_of_hypercubeNat (by omega) hypercube_corners_2_to_7_ok.2.2.1 t ht_pos hanti ht2
        · exact secantSum_pow_le_of_hypercubeNat (by omega) hypercube_corners_2_to_7_ok.2.2.2.1 t ht_pos hanti ht2
        · exact secantSum_pow_le_of_hypercubeNat (by omega) hypercube_corners_2_to_7_ok.2.2.2.2.1 t ht_pos hanti ht2
        · exact secantSum_pow_le_of_hypercubeNat (by omega) hypercube_corners_2_to_7_ok.2.2.2.2.2 t ht_pos hanti ht2
        · exact secantSum_pow_le_8 t ht_pos hanti ht2 ht3
      unfold vor2dBlockConst
      simp only [h8, ↓reduceIte]
      exact hle_sec.trans hsec_bound
    · have hle_sum : (dpVor t) ^ L ≤ (∑ i : Fin L, t i) ^ L :=
        pow_le_pow_left₀ hdp_nn (dpVor_le_sum t) L
      unfold vor2dBlockConst
      simp only [h8, ↓reduceIte]
      split_ifs with h16
      · exact hle_sum.trans (sum_pow_le_hkz3CertC16 hL h16 t ht_pos hanti ht2 ht3)
      · exact hle_sum.trans (sum_pow_le_geom34 hL t ht_pos hanti ht2)

/-! ### Formalized Dead End F5 Counterexample (`m = 10` on HKZ-2 `t_i = (3/4)^i`) -/

/-- **Dead End F5 Refutation (`dead_end_F5_counterexample_m10`):**
The explicit HKZ-2 geometric sequence `t_i = (3/4)^i` (`m = 10`) satisfies `3 t_i = 4 t_{i+1}`
yet strictly violates the naive arbitrary-`m` `ρ = 1` conjecture:
`10^10 * ∏ t_i < (dpVor t)^10` (ratio `dpVor(t) / (10 · GM(t)) ≈ 1.049573 > 1`). -/
theorem dead_end_F5_counterexample_m10 :
    let t : Fin 10 → ℝ := fun i => (3 / 4 : ℝ) ^ i.1
    (∀ (i : Fin 10) (h : i.1 + 1 < 10), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩) ∧
    (10 : ℝ) ^ 10 * ∏ i : Fin 10, t i < (dpVor t) ^ 10 := by
  intro t
  have hkz : ∀ (i : Fin 10) (h : i.1 + 1 < 10), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩ := fun i _ => by
    dsimp only [t]; rw [pow_succ]; linarith
  refine ⟨hkz, ?_⟩
  have hphi : ∀ k (hk : k + 1 < 10),
      phi2Ext (t ⟨k, by omega⟩) (t ⟨k + 1, hk⟩) = (4 / 3 : ℝ) * (3 / 4 : ℝ) ^ k := by
    intro k _
    have hle : (3 / 4 : ℝ) ^ (k + 1) ≤ (3 / 4 : ℝ) ^ k := by
      rw [pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) k]
    have hpos : (0 : ℝ) < (3 / 4 : ℝ) ^ k := by positivity
    unfold phi2Ext phi2Voronoi
    dsimp only [t]
    simp only [hle, ↓reduceIte]
    have hdiv : (3 / 4 : ℝ) ^ (k + 1) / (3 / 4 : ℝ) ^ k = 3 / 4 := by
      rw [pow_succ, mul_div_cancel_left₀ _ hpos.ne']
    rw [hdiv]
    have hsq : Real.sqrt (1 - 3 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 - 3 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]; ring
  -- Evaluate `dpVorAux t k` for `k = 0..10` explicitly as rational numbers!
  have hd0 : dpVorAux t 0 (by omega) = 0 := rfl
  have hd1 : dpVorAux t 1 (by omega) = 1 := by simp [dpVorAux, t]
  have hd2 : dpVorAux t 2 (by omega) = 4 / 3 := by
    unfold dpVorAux; rw [hd1, hd0, hphi 0 (by omega)]; dsimp [t]; norm_num
  have hd3 : dpVorAux t 3 (by omega) = 91 / 48 := by
    unfold dpVorAux; rw [hd2, hd1, hphi 1 (by omega)]; dsimp [t]; norm_num
  have hd4 : dpVorAux t 4 (by omega) = 25 / 12 := by
    unfold dpVorAux; rw [hd3, hd2, hphi 2 (by omega)]; dsimp [t]; norm_num
  have hd5 : dpVorAux t 5 (by omega) = 1843 / 768 := by
    unfold dpVorAux; rw [hd4, hd3, hphi 3 (by omega)]; dsimp [t]; norm_num
  have hd6 : dpVorAux t 6 (by omega) = 481 / 192 := by
    unfold dpVorAux; rw [hd5, hd4, hphi 4 (by omega)]; dsimp [t]; norm_num
  have hd7 : dpVorAux t 7 (by omega) = 32971 / 12288 := by
    unfold dpVorAux; rw [hd6, hd5, hphi 5 (by omega)]; dsimp [t]; norm_num
  have hd8 : dpVorAux t 8 (by omega) = 8425 / 3072 := by
    unfold dpVorAux; rw [hd7, hd6, hphi 6 (by omega)]; dsimp [t]; norm_num
  have hd9 : dpVorAux t 9 (by omega) = 558883 / 196608 := by
    unfold dpVorAux; rw [hd8, hd7, hphi 7 (by omega)]; dsimp [t]; norm_num
  have hd10 : dpVor t = 141361 / 49152 := by
    change dpVorAux t 10 (by omega) = _
    unfold dpVorAux; rw [hd9, hd8, hphi 8 (by omega)]; dsimp [t]; norm_num
  have hprod : ∏ i : Fin 10, t i = (3 / 4 : ℝ) ^ 45 := by
    dsimp only [t]
    rw [Finset.prod_pow_eq_pow_sum]
    have hs : ∑ i : Fin 10, i.1 = 45 := by decide
    rw [hs]
  rw [hd10, hprod]
  norm_num

end SingleBlockVor2D

/-! ## §4  Core Universal DP Soundness, Pure-`ℕ` Verifier `checkCellRowVor2D` & End-to-End Closure -/

section DPAndClosure

private theorem continuous_finset_prod_apply_vor {M : ℕ} (s : Finset (Fin M)) :
    Continuous (fun t : Fin M → ℝ => ∏ i ∈ s, t i) := by
  have h : Continuous (∏ i ∈ s, fun t : Fin M → ℝ => t i) :=
    Finset.prod_induction (fun i (t : Fin M → ℝ) => t i) Continuous
      (fun _ _ hf hg => hf.mul hg) continuous_const (fun i _ => continuous_apply i)
  have heq : (fun t : Fin M → ℝ => ∏ i ∈ s, t i) = ∏ i ∈ s, fun t => t i := by
    ext t; simp [Finset.prod_apply]
  rwa [heq]

/-- Compactness for 2D-Block Voronoi + HKZ-3 prefix minimization. -/
private theorem exists_min_feasible_vor2d {m₀ : ℕ}
    (t F : Fin (m₀ + 1) → ℝ) (hF0 : 0 < F ⟨0, Nat.succ_pos m₀⟩)
    (ht2 : ∀ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (ht3 : ∀ (i : Fin (m₀ + 1)) (h : i.1 + 2 < m₀ + 1),
      (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩)
    (hpref : ∀ k : Fin (m₀ + 1), F k ≤ dpVorPrefix t k)
    {P_tgt : ℝ} (hlt_prod : ∏ i : Fin (m₀ + 1), t i < P_tgt) :
    ∃ tStar : Fin (m₀ + 1) → ℝ,
      (∀ i, 0 < tStar i) ∧
      (∀ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), 3 * tStar i ≤ 4 * tStar ⟨i.1 + 1, h⟩) ∧
      (∀ (i : Fin (m₀ + 1)) (h : i.1 + 2 < m₀ + 1),
        (tStar i) ^ 2 ≤ 2 * tStar ⟨i.1 + 1, by omega⟩ * tStar ⟨i.1 + 2, h⟩) ∧
      (∀ k : Fin (m₀ + 1), F k ≤ dpVorPrefix tStar k) ∧
      (∏ i : Fin (m₀ + 1), tStar i < P_tgt) ∧
      (∀ t' : Fin (m₀ + 1) → ℝ,
        (∀ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), 3 * t' i ≤ 4 * t' ⟨i.1 + 1, h⟩) →
        (∀ (i : Fin (m₀ + 1)) (h : i.1 + 2 < m₀ + 1),
          (t' i) ^ 2 ≤ 2 * t' ⟨i.1 + 1, by omega⟩ * t' ⟨i.1 + 2, h⟩) →
        (∀ k : Fin (m₀ + 1), F k ≤ dpVorPrefix t' k) →
        ∏ i : Fin (m₀ + 1), tStar i ≤ ∏ i : Fin (m₀ + 1), t' i) := by
  let i0 : Fin (m₀ + 1) := ⟨0, Nat.succ_pos m₀⟩
  let L : ℝ := (3 / 4 : ℝ) ^ m₀ * F i0
  have hL_pos : 0 < L := mul_pos (by positivity) hF0
  let U : ℝ := P_tgt / L ^ m₀
  have hfeas_lower : ∀ t' : Fin (m₀ + 1) → ℝ,
      (∀ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), 3 * t' i ≤ 4 * t' ⟨i.1 + 1, h⟩) →
      (∀ k : Fin (m₀ + 1), F k ≤ dpVorPrefix t' k) →
      ∀ i : Fin (m₀ + 1), L ≤ t' i := by
    intro t' h2' hpr' i
    have h0 : F i0 ≤ t' i0 := hpr' i0
    have hpow_i : ∀ n : ℕ, ∀ hn : n < m₀ + 1, (3 / 4 : ℝ) ^ n * F i0 ≤ t' ⟨n, hn⟩ := by
      intro n; induction n with
      | zero => intro hn; simpa [i0] using h0
      | succ n ihn =>
        intro hn
        have hprev := ihn (Nat.lt_of_succ_lt hn)
        have hstep := h2' ⟨n, Nat.lt_of_succ_lt hn⟩ hn
        calc (3 / 4 : ℝ) ^ (n + 1) * F i0 = (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ n * F i0) := by ring
          _ ≤ (3 / 4 : ℝ) * t' ⟨n, Nat.lt_of_succ_lt hn⟩ := by linarith
          _ ≤ t' ⟨n + 1, hn⟩ := by linarith
    have hpow_mono : (3 / 4 : ℝ) ^ m₀ ≤ (3 / 4 : ℝ) ^ i.1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_lt_succ i.isLt)
    exact (mul_le_mul_of_nonneg_right hpow_mono hF0.le).trans (hpow_i i.1 i.isLt)
  have hfeas_upper : ∀ t' : Fin (m₀ + 1) → ℝ,
      (∀ i : Fin (m₀ + 1), L ≤ t' i) → (∏ i : Fin (m₀ + 1), t' i ≤ P_tgt) →
      ∀ k : Fin (m₀ + 1), t' k ≤ U := by
    intro t' ht'L ht'P k
    rw [le_div_iff₀ (pow_pos hL_pos m₀)]
    have herase : L ^ m₀ * t' k ≤ ∏ i : Fin (m₀ + 1), t' i := by
      rw [← Finset.mul_prod_erase Finset.univ t' (Finset.mem_univ k), mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hL_pos.le.trans (ht'L k))
      calc L ^ m₀ = ∏ _i ∈ Finset.univ.erase k, L := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
              Finset.card_univ, Fintype.card_fin]; simp
        _ ≤ ∏ i ∈ Finset.univ.erase k, t' i := by gcongr with i _; exact ht'L i
    linarith
  let box : Set (Fin (m₀ + 1) → ℝ) := Set.pi Set.univ fun _ => Set.Icc L U
  have hbox_pos : box ⊆ {t' : Fin (m₀ + 1) → ℝ | ∀ i, 0 < t' i} :=
    fun t' ht' i => hL_pos.trans_le (ht' i (Set.mem_univ i)).1
  let C1 : Set (Fin (m₀ + 1) → ℝ) :=
    ⋂ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), {t' | 3 * t' i ≤ 4 * t' ⟨i.1 + 1, h⟩}
  let C1b : Set (Fin (m₀ + 1) → ℝ) :=
    ⋂ (i : Fin (m₀ + 1)) (h : i.1 + 2 < m₀ + 1),
      {t' | (t' i) ^ 2 ≤ 2 * t' ⟨i.1 + 1, by omega⟩ * t' ⟨i.1 + 2, h⟩}
  let C2 : Set (Fin (m₀ + 1) → ℝ) :=
    ⋂ k : Fin (m₀ + 1), {t' | F k ≤ dpVorPrefix t' k}
  let C3 : Set (Fin (m₀ + 1) → ℝ) := {t' | ∏ i : Fin (m₀ + 1), t' i ≤ P_tgt}
  let Sset : Set (Fin (m₀ + 1) → ℝ) := box ∩ (C1 ∩ (C1b ∩ (C2 ∩ C3)))
  have hS_comp : IsCompact Sset := by
    have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
    have hC1 : IsClosed C1 := isClosed_iInter fun i => isClosed_iInter fun h =>
      isClosed_le (continuous_const.mul (continuous_apply i))
        (continuous_const.mul (continuous_apply (⟨i.1 + 1, h⟩ : Fin (m₀ + 1))))
    have hC1b : IsClosed C1b := isClosed_iInter fun i => isClosed_iInter fun h =>
      isClosed_le ((continuous_apply i).pow 2)
        ((continuous_const.mul (continuous_apply (⟨i.1 + 1, by omega⟩ : Fin (m₀ + 1)))).mul
          (continuous_apply (⟨i.1 + 2, h⟩ : Fin (m₀ + 1))))
    have hC3 : IsClosed C3 := isClosed_le (continuous_finset_prod_apply_vor Finset.univ) continuous_const
    -- `box ∩ C2` is compact because `dpVorPrefix` is `ContinuousOn` on `box`!
    have hboxC2 : IsCompact (box ∩ C2) := by
      have hcl : IsClosed {x : box | x.1 ∈ C2} := by
        have hEq : {x : box | x.1 ∈ C2} =
            ⋂ k : Fin (m₀ + 1), {x : box | F k ≤ dpVorPrefix x.1 k} := by
          ext x; simp [C2]
        rw [hEq]
        refine isClosed_iInter fun k => isClosed_le continuous_const ?_
        exact (dpVorPrefix_continuousOn k).mono hbox_pos |>.comp_continuous continuous_subtypeVal fun x => x.2
      have hcomp_sub : IsCompact ({x : box | x.1 ∈ C2}) := by
        have : CompactSpace box := isCompact_iff_compactSpace.mp hbox
        exact hcl.isCompact
      have himg : Subtype.val '' {x : box | x.1 ∈ C2} = box ∩ C2 := by
        ext t'; constructor
        · rintro ⟨⟨t', ht'b⟩, ht'c, rfl⟩; exact ⟨ht'b, ht'c⟩
        · rintro ⟨ht'b, ht'c⟩; exact ⟨⟨t', ht'b⟩, ht'c, rfl⟩
      rw [← himg]
      exact hcomp_sub.image continuous_subtypeVal
    have hS_eq : Sset = (box ∩ C2) ∩ (C1 ∩ (C1b ∩ C3)) := by
      ext x; simp only [Sset, Set.mem_inter_iff]; tauto
    rw [hS_eq]
    exact hboxC2.inter_right (hC1.inter (hC1b.inter hC3))
  have ht_in_S : t ∈ Sset := by
    have htL := hfeas_lower t ht2 hpref
    have htU := hfeas_upper t htL hlt_prod.le
    refine ⟨fun i _ => ⟨htL i, htU i⟩, ?_, ?_, ?_, hlt_prod.le⟩
    · simp only [C1, Set.mem_iInter, Set.mem_ofPred_eq]; exact ht2
    · simp only [C1b, Set.mem_iInter, Set.mem_ofPred_eq]; exact ht3
    · simp only [C2, Set.mem_iInter, Set.mem_ofPred_eq]; exact hpref
  rcases hS_comp.exists_isMinOn ⟨t, ht_in_S⟩
      (continuous_finset_prod_apply_vor Finset.univ).continuousOn with ⟨tStar, htStarS, hmin⟩
  rcases htStarS with ⟨htStar_box, htStar_C1, htStar_C1b, htStar_C2, _⟩
  have htStar_2 : ∀ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), 3 * tStar i ≤ 4 * tStar ⟨i.1 + 1, h⟩ := by
    simpa [C1] using htStar_C1
  have htStar_3 : ∀ (i : Fin (m₀ + 1)) (h : i.1 + 2 < m₀ + 1),
      (tStar i) ^ 2 ≤ 2 * tStar ⟨i.1 + 1, by omega⟩ * tStar ⟨i.1 + 2, h⟩ := by
    simpa [C1b] using htStar_C1b
  have htStar_pref : ∀ k : Fin (m₀ + 1), F k ≤ dpVorPrefix tStar k := by
    simpa [C2] using htStar_C2
  have htStar_pos : ∀ i : Fin (m₀ + 1), 0 < tStar i :=
    fun i => hL_pos.trans_le (htStar_box i (Set.mem_univ i)).1
  have htStar_lt : ∏ i : Fin (m₀ + 1), tStar i < P_tgt :=
    (isMinOn_iff.mp hmin t ht_in_S).trans_lt hlt_prod
  refine ⟨tStar, htStar_pos, htStar_2, htStar_3, htStar_pref, htStar_lt, ?_⟩
  intro t' h2' h3' hpr'
  by_contra hlt'
  push Not at hlt'
  have ht'P : ∏ i : Fin (m₀ + 1), t' i ≤ P_tgt := (hlt'.trans htStar_lt).le
  have ht'L := hfeas_lower t' h2' hpr'
  have ht'U := hfeas_upper t' ht'L ht'P
  have ht'S : t' ∈ Sset := by
    refine ⟨fun i _ => ⟨ht'L i, ht'U i⟩, ?_, ?_, ?_, ht'P⟩
    · simp only [C1, Set.mem_iInter, Set.mem_ofPred_eq]; exact h2'
    · simp only [C1b, Set.mem_iInter, Set.mem_ofPred_eq]; exact h3'
    · simp only [C2, Set.mem_iInter, Set.mem_ofPred_eq]; exact hpr'
  linarith [isMinOn_iff.mp hmin t' ht'S]

/-- **Core Universal 2D-Block Voronoi + HKZ-3 DP Soundness (`prod_ge_of_dp_vor2d`, `∀ m > 0`):**
For EVERY `m > 0`, EVERY positive HKZ-3 sequence `t : Fin m → ℝ` dominating `F` under 2D-Block
Voronoi covering (`∀ k, F k ≤ dpVorPrefix t k`), and any DP product vector `P` certified against
`vor2dBlockConst`: `P ⟨m - 1, _⟩ ≤ ∏ i : Fin m, t i`. -/
theorem prod_ge_of_dp_vor2d {m : ℕ} (hm : 0 < m)
    (F P : Fin m → ℝ) (C : ℕ → ℝ)
    (hF_strict : ∀ j : Fin m, prevFR F j < F j)
    (hP_pos : ∀ i : Fin m, 0 < P i)
    (hC : ∀ L : ℕ, 1 ≤ L → L ≤ m → vor2dBlockConst L ≤ C L)
    (hdp : ∀ a b : Fin m, a ≤ b →
      P b * C (b.1 - a.1 + 1) ≤ prevPR P a * (F b - prevFR F a) ^ (b.1 - a.1 + 1))
    (t : Fin m → ℝ) (_ht_pos : ∀ i, 0 < t i)
    (ht2 : ∀ (i : Fin m) (h : i.1 + 1 < m), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (ht3 : ∀ (i : Fin m) (h : i.1 + 2 < m),
      (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩)
    (hpref : ∀ k : Fin m, F k ≤ dpVorPrefix t k) :
    P ⟨m - 1, by omega⟩ ≤ ∏ i : Fin m, t i := by
  revert hm F P hF_strict hP_pos hC hdp t _ht_pos ht2 ht3 hpref
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm F P hF_strict hP_pos hC hdp t _ht_pos ht2 ht3 hpref
    cases m with
    | zero => omega
    | succ m₀ =>
      have hF0 : 0 < F ⟨0, Nat.succ_pos m₀⟩ := by
        simpa [prevFR] using hF_strict ⟨0, Nat.succ_pos m₀⟩
      by_contra hlt_prod
      push Not at hlt_prod
      have hlast_eq : (⟨m₀ + 1 - 1, by omega⟩ : Fin (m₀ + 1)) = ⟨m₀, Nat.lt_succ_self m₀⟩ := by
        ext; simp
      rw [hlast_eq] at hlt_prod
      rcases exists_min_feasible_vor2d t F hF0 ht2 ht3 hpref hlt_prod with
        ⟨tStar, htStar_pos, htStar_2, htStar_3, htStar_pref, htStar_lt, htStar_opt⟩
      by_cases hact : ∃ k : Fin (m₀ + 1), k.1 + 1 < m₀ + 1 ∧ dpVorPrefix tStar k = F k
      · -- Case 1: Active strict prefix `k < m₀` ⇒ split into `[0..k]` and `[k+1..m₀]` via `dpVorAux_subadd`!
        rcases hact with ⟨k, hk_lt, hk_eq⟩
        let m₁ : ℕ := k.1 + 1
        let m₂ : ℕ := (m₀ + 1) - m₁
        have hm₁_pos : 0 < m₁ := Nat.succ_pos _
        have hm₂_pos : 0 < m₂ := by omega
        have hm₁_lt : m₁ < m₀ + 1 := hk_lt
        have hm₂_lt : m₂ < m₀ + 1 := by omega
        let F₁ : Fin m₁ → ℝ := fun i => F ⟨i.1, i.isLt.trans hm₁_lt⟩
        let P₁ : Fin m₁ → ℝ := fun i => P ⟨i.1, i.isLt.trans hm₁_lt⟩
        let t₁ : Fin m₁ → ℝ := fun i => tStar ⟨i.1, i.isLt.trans hm₁_lt⟩
        let F₂ : Fin m₂ → ℝ := fun j => F ⟨m₁ + j.1, by omega⟩ - F k
        let P₂ : Fin m₂ → ℝ := fun j => P ⟨m₁ + j.1, by omega⟩ / P k
        let t₂ : Fin m₂ → ℝ := fun j => tStar ⟨m₁ + j.1, by omega⟩
        have hprod₁ : P₁ ⟨m₁ - 1, by omega⟩ ≤ ∏ i : Fin m₁, t₁ i :=
          ih m₁ hm₁_lt hm₁_pos F₁ P₁
            (fun j => by
              have hj := hF_strict ⟨j.1, j.isLt.trans hm₁_lt⟩
              by_cases h0 : j.1 = 0 <;> simpa [prevFR, F₁, h0] using hj)
            (fun i => hP_pos _)
            (fun L hL1 hLm => hC L hL1 (hLm.trans hm₁_lt.le))
            (fun a b hab => by
              have hd := hdp ⟨a.1, a.isLt.trans hm₁_lt⟩ ⟨b.1, b.isLt.trans hm₁_lt⟩ hab
              by_cases h0 : a.1 = 0 <;> simpa [prevFR, prevPR, F₁, P₁, h0] using hd)
            t₁ (fun i => htStar_pos _)
            (fun i hi => htStar_2 ⟨i.1, i.isLt.trans hm₁_lt⟩ (hi.trans hm₁_lt))
            (fun i hi2 => htStar_3 ⟨i.1, i.isLt.trans hm₁_lt⟩ (hi2.trans hm₁_lt))
            (fun j => by
              have hcongr : dpVorPrefix t₁ j = dpVorPrefix tStar ⟨j.1, j.isLt.trans hm₁_lt⟩ :=
                dpVorAux_congr t₁ tStar (j.1 + 1) j.isLt (by omega) (fun _ _ => rfl)
              rw [hcongr]; exact htStar_pref _)
        have hprod₂ : P₂ ⟨m₂ - 1, by omega⟩ ≤ ∏ j : Fin m₂, t₂ j :=
          ih m₂ hm₂_lt hm₂_pos F₂ P₂
            (fun j => by
              have hj := hF_strict ⟨m₁ + j.1, by omega⟩
              by_cases h0 : j.1 = 0
              · have hne : m₁ + j.1 ≠ 0 := by omega
                have hidx : (⟨m₁ + j.1 - 1, by omega⟩ : Fin (m₀ + 1)) = k := Fin.ext (by dsimp [m₁]; omega)
                have hj' : F k < F ⟨m₁ + j.1, by omega⟩ := by simpa [prevFR, hne, hidx] using hj
                have hp0 : prevFR F₂ j = 0 := by simp [prevFR, h0]
                rw [hp0]; dsimp only [F₂]; linarith
              · have hne : m₁ + j.1 ≠ 0 := by omega
                have hidx : (⟨m₁ + j.1 - 1, by omega⟩ : Fin (m₀ + 1)) =
                    ⟨m₁ + (j.1 - 1), by omega⟩ := Fin.ext (by dsimp; omega)
                have hj' : F ⟨m₁ + (j.1 - 1), by omega⟩ < F ⟨m₁ + j.1, by omega⟩ := by
                  simpa [prevFR, hne, hidx] using hj
                have hp1 : prevFR F₂ j = F₂ ⟨j.1 - 1, by omega⟩ := by simp [prevFR, h0]
                rw [hp1]; dsimp only [F₂]; linarith)
            (fun j => div_pos (hP_pos _) (hP_pos k))
            (fun L hL1 hLm => hC L hL1 (hLm.trans hm₂_lt.le))
            (fun a b hab => by
              have hd := hdp ⟨m₁ + a.1, by omega⟩ ⟨m₁ + b.1, by omega⟩
                (by change m₁ + a.1 ≤ m₁ + b.1; change a.1 ≤ b.1 at hab; omega)
              have hlen : (m₁ + b.1) - (m₁ + a.1) + 1 = b.1 - a.1 + 1 := by omega
              rw [hlen] at hd
              have hFdiff : F₂ b - prevFR F₂ a =
                  F ⟨m₁ + b.1, by omega⟩ - prevFR F ⟨m₁ + a.1, by omega⟩ := by
                have hR : prevFR F ⟨m₁ + a.1, by omega⟩ = F ⟨m₁ + a.1 - 1, by omega⟩ := by simp [prevFR]
                rw [hR]
                by_cases h0 : a.1 = 0
                · have hidx : (⟨m₁ + a.1 - 1, by omega⟩ : Fin (m₀ + 1)) = k := Fin.ext (by dsimp [m₁]; omega)
                  have hL : prevFR F₂ a = 0 := by simp [prevFR, h0]
                  rw [hL, hidx]; dsimp only [F₂]; ring
                · have hidx : (⟨m₁ + a.1 - 1, by omega⟩ : Fin (m₀ + 1)) =
                      ⟨m₁ + (a.1 - 1), by omega⟩ := Fin.ext (by dsimp; omega)
                  have hL : prevFR F₂ a = F₂ ⟨a.1 - 1, by omega⟩ := by simp [prevFR, h0]
                  rw [hL, hidx]; dsimp only [F₂]; ring
              have hPprev : prevPR P₂ a = prevPR P ⟨m₁ + a.1, by omega⟩ / P k := by
                have hR : prevPR P ⟨m₁ + a.1, by omega⟩ = P ⟨m₁ + a.1 - 1, by omega⟩ := by simp [prevPR]
                rw [hR]
                by_cases h0 : a.1 = 0
                · have hidx : (⟨m₁ + a.1 - 1, by omega⟩ : Fin (m₀ + 1)) = k := Fin.ext (by dsimp [m₁]; omega)
                  have hL : prevPR P₂ a = 1 := by simp [prevPR, h0]
                  rw [hL, hidx, div_self (hP_pos k).ne']
                · have hidx : (⟨m₁ + a.1 - 1, by omega⟩ : Fin (m₀ + 1)) =
                      ⟨m₁ + (a.1 - 1), by omega⟩ := Fin.ext (by dsimp; omega)
                  have hL : prevPR P₂ a = P₂ ⟨a.1 - 1, by omega⟩ := by simp [prevPR, h0]
                  rw [hL, hidx]
              rw [hFdiff, hPprev]; dsimp only [P₂]
              rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
              exact div_le_div_of_nonneg_right hd (hP_pos k).le)
            t₂ (fun j => htStar_pos _)
            (fun j hj => by
              have hstep := htStar_2 ⟨m₁ + j.1, by omega⟩ (by dsimp; omega)
              simpa [t₂, Nat.add_assoc] using hstep)
            (fun j hj2 => by
              have hstep := htStar_3 ⟨m₁ + j.1, by omega⟩ (by dsimp; omega)
              simpa [t₂, Nat.add_assoc] using hstep)
            (fun j => by
              have hsub := dpVorAux_subadd tStar hm₁_lt.le (j.1 + 1) (by omega)
              have hpref_j := htStar_pref ⟨m₁ + j.1, by omega⟩
              have hidx_eq : dpVorPrefix tStar ⟨m₁ + j.1, by omega⟩ =
                  dpVorAux tStar (m₁ + (j.1 + 1)) (by omega) := by
                unfold dpVorPrefix; simp [Nat.add_assoc]
              have hk_eq' : dpVorAux tStar m₁ hm₁_lt.le = F k := hk_eq
              rw [hidx_eq] at hpref_j
              have hcongr2 : dpVorAux (fun l : Fin (m₀ + 1 - m₁) => tStar ⟨m₁ + l.1, by omega⟩) (j.1 + 1) (by omega) =
                  dpVorPrefix t₂ j := rfl
              rw [hk_eq', hcongr2] at hsub
              dsimp only [F₂]; linarith)
        have hprod_split : ∏ r : Fin (m₀ + 1), tStar r =
            (∏ i : Fin m₁, t₁ i) * (∏ j : Fin m₂, t₂ j) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : Fin (m₀ + 1) => x ≤ k) tStar]
          congr 1
          · symm
            refine Finset.prod_bij (fun i _ => ⟨i.1, i.isLt.trans hm₁_lt⟩)
              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i.1 ≤ k.1; omega⟩)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun x hx => ⟨⟨x.1, by have := (Finset.mem_filter.mp hx).2; change x.1 ≤ k.1 at this; omega⟩,
                Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          · symm
            refine Finset.prod_bij (fun j _ => ⟨m₁ + j.1, by omega⟩)
              (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change ¬ (m₁ + j.1 ≤ k.1); omega⟩)
              (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
              (fun x hx => ⟨⟨x.1 - m₁, by
                  have hnot := (Finset.mem_filter.mp hx).2
                  change ¬ (x.1 ≤ k.1) at hnot; have := x.isLt; omega⟩,
                Finset.mem_univ _, Fin.ext (by
                  have hnot := (Finset.mem_filter.mp hx).2
                  change ¬ (x.1 ≤ k.1) at hnot; simp; omega)⟩)
              (fun _ _ => rfl)
        have hP₁_eq : P₁ ⟨m₁ - 1, by omega⟩ = P k := congrArg P (Fin.ext rfl)
        have hP₂_eq : P₂ ⟨m₂ - 1, by omega⟩ = P ⟨m₀, Nat.lt_succ_self m₀⟩ / P k := by
          dsimp only [P₂]
          have hidx : (⟨m₁ + (m₂ - 1), by omega⟩ : Fin (m₀ + 1)) = ⟨m₀, Nat.lt_succ_self m₀⟩ :=
            Fin.ext (by dsimp [m₂]; omega)
          rw [hidx]
        rw [hP₁_eq] at hprod₁
        rw [hP₂_eq] at hprod₂
        have hmul := mul_le_mul hprod₁ hprod₂
          (div_pos (hP_pos _) (hP_pos k)).le
          (Finset.prod_nonneg fun i _ => (htStar_pos _).le)
        rw [mul_div_cancel₀ _ (hP_pos k).ne', ← hprod_split] at hmul
        linarith
      · -- Case 2: NO strict prefix `k < m₀` is active!
        have hslack : ∀ k : Fin (m₀ + 1), k.1 + 1 < m₀ + 1 → F k < dpVorPrefix tStar k :=
          fun k hk => lt_of_le_of_ne (htStar_pref k) fun heq => hact ⟨k, hk, heq.symm⟩
        -- Substep 2.1: Full DP is active (`dpVor tStar = F m₀`) by homogeneous scaling down!
        have hfull_eq : dpVor tStar = F ⟨m₀, Nat.lt_succ_self m₀⟩ := by
          apply le_antisymm _ (by simpa [dpVorPrefix_last] using htStar_pref ⟨m₀, Nat.lt_succ_self m₀⟩)
          by_contra hgt
          push Not at hgt
          have hall_lt : ∀ k : Fin (m₀ + 1), F k < dpVorPrefix tStar k := by
            intro k
            by_cases hk : k.1 + 1 < m₀ + 1
            · exact hslack k hk
            · have hkeq : k = ⟨m₀, Nat.lt_succ_self m₀⟩ := Fin.ext (by have := k.isLt; dsimp; omega)
              rw [hkeq, dpVorPrefix_last]; exact hgt
          have hdp_pos : ∀ k : Fin (m₀ + 1), 0 < dpVorPrefix tStar k :=
            fun k => dpVorAux_pos tStar htStar_pos (k.1 + 1) (Nat.succ_pos _) k.isLt
          have hne : (Finset.univ : Finset (Fin (m₀ + 1))).Nonempty :=
            ⟨⟨0, Nat.succ_pos m₀⟩, Finset.mem_univ _⟩
          let α : ℝ := Finset.univ.sup' hne fun k => F k / dpVorPrefix tStar k
          have hα_pos : 0 < α := lt_of_lt_of_le (div_pos hF0 (hdp_pos ⟨0, Nat.succ_pos m₀⟩))
            (Finset.le_sup' (fun k => F k / dpVorPrefix tStar k) (Finset.mem_univ _))
          have hα_lt1 : α < 1 := by
            rw [Finset.sup'_lt_iff]
            intro k _; exact (div_lt_one (hdp_pos k)).mpr (hall_lt k)
          let t' : Fin (m₀ + 1) → ℝ := fun i => α * tStar i
          have hopt := htStar_opt t'
            (fun i h => by dsimp [t']; nlinarith [htStar_2 i h])
            (fun i h => by
              dsimp [t']
              have : (α * tStar i) ^ 2 = α ^ 2 * (tStar i) ^ 2 := by ring
              have : 2 * (α * tStar ⟨i.1 + 1, by omega⟩) * (α * tStar ⟨i.1 + 2, h⟩) =
                  α ^ 2 * (2 * tStar ⟨i.1 + 1, by omega⟩ * tStar ⟨i.1 + 2, h⟩) := by ring
              nlinarith [sq_nonneg α, htStar_3 i h])
            (fun k => by
              have hle : F k / dpVorPrefix tStar k ≤ α :=
                Finset.le_sup' (fun r => F r / dpVorPrefix tStar r) (Finset.mem_univ k)
              rw [dpVorPrefix_homog tStar hα_pos k]
              exact (div_le_iff₀ (hdp_pos k)).mp hle)
          have hprod_t' : ∏ i : Fin (m₀ + 1), t' i = α ^ (m₀ + 1) * ∏ i : Fin (m₀ + 1), tStar i := by
            simp only [t', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hpow_lt : α ^ (m₀ + 1) < 1 := pow_lt_one₀ hα_pos.le hα_lt1 (Nat.succ_ne_zero m₀)
          have hprod_pos : 0 < ∏ i : Fin (m₀ + 1), tStar i := Finset.prod_pos fun i _ => htStar_pos i
          rw [hprod_t'] at hopt
          nlinarith
        -- Substep 2.2: `tStar` satisfies `IsLocalMinVor2D tStar` (by continuity of `dpVorPrefix` at `tStar`!)
        have hloc_min : IsLocalMinVor2D tStar := by
          refine ⟨htStar_pos, htStar_2, htStar_3, ?_⟩
          have hopen : IsOpen {t' : Fin (m₀ + 1) → ℝ | ∀ i, 0 < t' i} := by
            have hEq : {t' : Fin (m₀ + 1) → ℝ | ∀ i, 0 < t' i} =
                ⋂ i : Fin (m₀ + 1), {t' | 0 < t' i} := by ext t'; simp
            rw [hEq]
            exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
          have hEv_strict : ∀ᶠ t' in nhds tStar,
              ∀ k : Fin (m₀ + 1), k.1 + 1 < m₀ + 1 → F k ≤ dpVorPrefix t' k := by
            rw [Filter.eventually_all]
            intro k
            by_cases hk : k.1 + 1 < m₀ + 1
            · have hcont_at : ContinuousAt (fun t' : Fin (m₀ + 1) → ℝ => dpVorPrefix t' k) tStar :=
                (dpVorPrefix_continuousOn k).continuousAt (hopen.mem_nhds htStar_pos)
              exact (hcont_at.eventually (Ioi_mem_nhds (hslack k hk))).mono fun _ ht' _ => le_of_lt ht'
            · exact Filter.Eventually.of_forall fun _ h => absurd h hk
          rcases Metric.eventually_nhds_iff.mp hEv_strict with ⟨r₀, hr₀_pos, hr₀⟩
          refine ⟨r₀ / 2, by positivity, fun t' hclose hdp' h2' h3' => ?_⟩
          have hdist : dist t' tStar < r₀ := by
            rw [dist_pi_lt_iff hr₀_pos]
            intro i
            rw [Real.dist_eq]
            exact lt_of_le_of_lt (hclose i) (by linarith)
          have hstrict_t' := hr₀ hdist
          refine htStar_opt t' h2' h3' fun k => ?_
          by_cases hk : k.1 + 1 < m₀ + 1
          · exact hstrict_t' k hk
          · have hkeq : k = ⟨m₀, Nat.lt_succ_self m₀⟩ := Fin.ext (by have := k.isLt; dsimp; omega)
            rw [hkeq, dpVorPrefix_last, ← hfull_eq]
            exact hdp'
        -- Substep 2.3: By `antitone_of_local_min_vor2d` + `vor2d_single_block_bound` + `hdp 0 m₀`!
        have hanti : ∀ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), tStar ⟨i.1 + 1, h⟩ ≤ tStar i :=
          fun i h => antitone_of_local_min_vor2d hloc_min i h
        have hext := vor2d_single_block_bound (Nat.succ_pos m₀) tStar htStar_pos hanti htStar_2 htStar_3
        rw [hfull_eq] at hext
        have hdp_full := hdp ⟨0, Nat.succ_pos m₀⟩ ⟨m₀, Nat.lt_succ_self m₀⟩ (Fin.zero_le _)
        have hprevF0 : prevFR F ⟨0, Nat.succ_pos m₀⟩ = 0 := by simp [prevFR]
        have hprevP0 : prevPR P ⟨0, Nat.succ_pos m₀⟩ = 1 := by simp [prevPR]
        have hlen_full : (⟨m₀, Nat.lt_succ_self m₀⟩ : Fin (m₀ + 1)).1 -
            (⟨0, Nat.succ_pos m₀⟩ : Fin (m₀ + 1)).1 + 1 = m₀ + 1 := rfl
        rw [hprevF0, hprevP0, sub_zero, one_mul, hlen_full] at hdp_full
        have hC_ge := hC (m₀ + 1) (Nat.succ_pos m₀) le_rfl
        have hP_last_pos := hP_pos ⟨m₀, Nat.lt_succ_self m₀⟩
        have hC_pos := vor2dBlockConst_pos (Nat.succ_pos m₀)
        have hle_mul : P ⟨m₀, Nat.lt_succ_self m₀⟩ * vor2dBlockConst (m₀ + 1) ≤
            vor2dBlockConst (m₀ + 1) * ∏ i : Fin (m₀ + 1), tStar i := by
          calc P ⟨m₀, Nat.lt_succ_self m₀⟩ * vor2dBlockConst (m₀ + 1)
              ≤ P ⟨m₀, Nat.lt_succ_self m₀⟩ * C (m₀ + 1) :=
                mul_le_mul_of_nonneg_left hC_ge hP_last_pos.le
            _ ≤ (F ⟨m₀, Nat.lt_succ_self m₀⟩) ^ (m₀ + 1) := hdp_full
            _ ≤ vor2dBlockConst (m₀ + 1) * ∏ i : Fin (m₀ + 1), tStar i := hext
        nlinarith

/-! ### Pure-`ℕ` Denominator-Free Verifier `checkPoolVor2DNat` & `checkCellRowVor2D` -/

/-- Exact denominator-free integer table `vor2dCert16 L` (`1 ≤ L ≤ 16`):
- `1 ≤ L ≤ 8`: `L ^ L` (`1, 4, 27, 256, 3125, 46656, 823543, 16777216`),
- `9 ≤ L ≤ 16`: `hkz3CertNum16 (L - 1)` (whose denominator in `hkz3CertC16` is `1`!). -/
def vor2dCert16 (L : ℕ) : ℕ :=
  if L ≤ 8 then L ^ L
  else if h : L ≤ 16 then hkz3CertNum16 ⟨L - 1, by omega⟩
  else 0

private theorem hkz3CertDen16_eq_one_of_ge_8 (k : Fin 16) (hk : 8 ≤ k.1) :
    hkz3CertDen16 k = 1 := by
  revert k hk; decide

theorem vor2dBlockConst_le_cert16 (L : ℕ) (hL1 : 1 ≤ L) (hL16 : L ≤ 16) :
    vor2dBlockConst L ≤ (vor2dCert16 L : ℝ) := by
  unfold vor2dBlockConst vor2dCert16
  by_cases h8 : L ≤ 8
  · simp [h8]
  · simp only [h8, ↓reduceIte, hL16, ↓reduceDIte]
    have hden1 : hkz3CertDen16 ⟨L - 1, by omega⟩ = 1 :=
      hkz3CertDen16_eq_one_of_ge_8 ⟨L - 1, by omega⟩ (by dsimp; omega)
    have hC_eq : hkz3CertC16 L = (hkz3CertNum16 ⟨L - 1, by omega⟩ : ℚ) := by
      unfold hkz3CertC16
      simp only [hL1, hL16, and_self, ↓reduceDIte, hden1, Nat.cast_one, div_one]
    rw [hC_eq, Rat.cast_natCast]

/-- Pure-`ℕ` denominator-free 2D-Block Voronoi + HKZ-3 DP pooling verifier (`1 ≤ m ≤ 16`):
checks strict increase of `FsNat`, positivity of `PsNat`, and
`PsNat b * vor2dCert16 (b - a + 1) ≤ prevProdNat PsNat a * (FsNat b - prevNat FsNat a) ^ (b - a + 1)`. -/
def checkPoolVor2DNat (m : ℕ) (FsNat PsNat : Fin m → ℕ) : Bool :=
  if _hm : 0 < m ∧ m ≤ 16 then
    decide ((∀ j : Fin m, prevNat FsNat j < FsNat j) ∧
      (∀ i : Fin m, 0 < PsNat i) ∧
      (∀ a b : Fin m, a ≤ b →
        PsNat b * vor2dCert16 (b.1 - a.1 + 1) ≤
          prevProdNat PsNat a * (FsNat b - prevNat FsNat a) ^ (b.1 - a.1 + 1)))
  else
    false

private theorem strictMono_of_prevNat_lt_vor {m : ℕ} {f : Fin m → ℕ}
    (hinc : ∀ j : Fin m, prevNat f j < f j) :
    ∀ a b : Fin m, a ≤ b → prevNat f a < f b := by
  intro a b hab
  have hmono : ∀ k : ℕ, (hk : k < m) → a.1 ≤ k → prevNat f a < f ⟨k, hk⟩ := by
    intro k; induction k with
    | zero =>
      intro hk ha0
      have ha_eq : a = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero ha0)
      subst ha_eq; exact hinc ⟨0, hk⟩
    | succ k' ih =>
      intro hk hak
      by_cases hlt : a.1 ≤ k'
      · have h1 := ih (by omega) hlt
        have h2 := hinc ⟨k' + 1, hk⟩
        unfold prevNat at h2
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at h2
        omega
      · have ha_eq : a = ⟨k' + 1, hk⟩ := Fin.ext (show a.1 = k' + 1 by omega)
        subst ha_eq; exact hinc ⟨k' + 1, hk⟩
  exact hmono b.1 b.isLt hab

/-- Soundness of `checkPoolVor2DNat`: every positive HKZ-3 sequence `t : Fin m → ℝ` dominating
`FsNat / hkz3Scale` under 2D-Block Voronoi covering satisfies
`PsNat (m - 1) / hkz3Scale^m ≤ ∏ i : Fin m, t i`. -/
theorem prod_ge_of_checkPoolVor2DNat {m : ℕ} (FsNat PsNat : Fin m → ℕ)
    (hcheck : checkPoolVor2DNat m FsNat PsNat = true)
    (t : Fin m → ℝ) (ht_pos : ∀ i, 0 < t i)
    (ht2 : ∀ (i : Fin m) (h : i.1 + 1 < m), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (ht3 : ∀ (i : Fin m) (h : i.1 + 2 < m),
      (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩)
    (hpref : ∀ k : Fin m, (FsNat k : ℝ) / (hkz3Scale : ℝ) ≤ dpVorPrefix t k) :
    0 < m ∧ m ≤ 16 ∧
    ((PsNat ⟨m - 1, by
        unfold checkPoolVor2DNat at hcheck; split_ifs at hcheck with hm; omega⟩ : ℝ) /
      (hkz3Scale : ℝ) ^ m ≤ ∏ i : Fin m, t i) := by
  unfold checkPoolVor2DNat at hcheck
  split_ifs at hcheck with hm
  rcases hm with ⟨hm0, hm16⟩
  rcases decide_eq_true_eq.mp hcheck with ⟨hinc, hpos, hdp⟩
  refine ⟨hm0, hm16, ?_⟩
  have hS : (0 : ℝ) < (hkz3Scale : ℝ) := by norm_num [hkz3Scale]
  let F : Fin m → ℝ := fun j => (FsNat j : ℝ) / (hkz3Scale : ℝ)
  let P : Fin m → ℝ := fun j => (PsNat j : ℝ) / (hkz3Scale : ℝ) ^ (j.1 + 1)
  have hprod := prod_ge_of_dp_vor2d hm0 F P (fun L => (vor2dCert16 L : ℝ))
    (fun j => by
      unfold prevFR; dsimp only [F]
      have hj := hinc j; unfold prevNat at hj
      split_ifs with hz
      · simp only [hz, ↓reduceDIte] at hj; exact div_pos (Nat.cast_pos.mpr hj) hS
      · simp only [hz, ↓reduceDIte] at hj; exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hj) hS)
    (fun i => div_pos (Nat.cast_pos.mpr (hpos i)) (pow_pos hS _))
    (fun L hL1 hLm => vor2dBlockConst_le_cert16 L hL1 (hLm.trans hm16))
    (fun a b hab => by
      have hprevF : prevFR F a = (prevNat FsNat a : ℝ) / (hkz3Scale : ℝ) := by
        unfold prevFR prevNat; dsimp only [F]; split_ifs <;> simp
      have hprevP : prevPR P a = (prevProdNat PsNat a : ℝ) / (hkz3Scale : ℝ) ^ a.1 := by
        unfold prevPR prevProdNat; dsimp only [P]
        split_ifs with hz
        · simp [hz]
        · have ha1 : a.1 - 1 + 1 = a.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)
          simp [ha1]
      have hlt_ab : prevNat FsNat a < FsNat b := strictMono_of_prevNat_lt_vor hinc a b hab
      have hsub : F b - prevFR F a = ((FsNat b - prevNat FsNat a : ℕ) : ℝ) / (hkz3Scale : ℝ) := by
        rw [hprevF]; dsimp only [F]; rw [← sub_div, Nat.cast_sub hlt_ab.le]
      have hpow_eq : (hkz3Scale : ℝ) ^ a.1 * (hkz3Scale : ℝ) ^ (b.1 - a.1 + 1) =
          (hkz3Scale : ℝ) ^ (b.1 + 1) := by
        rw [← pow_add]; congr 1; have : a.1 ≤ b.1 := hab; omega
      rw [hprevP, hsub, div_pow]
      dsimp only [P]
      have hSb_pos : (0 : ℝ) < (hkz3Scale : ℝ) ^ (b.1 + 1) := pow_pos hS _
      rw [div_mul_eq_mul_div, div_mul_div_comm, hpow_eq]
      refine div_le_div_of_nonneg_right ?_ hSb_pos.le
      exact_mod_cast hdp a b hab)
    t ht_pos ht2 ht3 hpref
  have hm_sub : m - 1 + 1 = m := by omega
  simpa [P, hm_sub] using hprod

/-- **Pure-Kernel Row Checker for Stacked `WSqrt + HKZ-3 + 2D-Voronoi` Cells (`checkCellRowVor2D`):**
Drop-in upgrade of `GenumCapsExtra.checkCellRowHkz3` replacing `checkPoolHKZ3Nat` with the
denominator-free 2D-Block Voronoi verifier `checkPoolVor2DNat`. -/
def checkCellRowVor2D (n : ℕ) (B_scen : ℚ) (row : CellRowHkz3) : Bool :=
  if hm : 0 < row.m ∧ row.m ≤ 16 then
    decide (row.Fs.length = row.m ∧ row.FsNat.length = row.m ∧ row.PsNat.length = row.m ∧
      row.B' ≤ B_scen) &&
    checkFsNatLe row.m (listToFinNat row.m row.FsNat) (listToFin row.m row.Fs) &&
    checkPoolVor2DNat row.m (listToFinNat row.m row.FsNat) (listToFinNat row.m row.PsNat) &&
    Staged.checkRatLogCert n
      (cellRatioHkz3 n row.r row.m row.X
        (((listToFinNat row.m row.PsNat ⟨row.m - 1, by omega⟩ : ℕ) : ℚ) /
          (hkz3Scale : ℚ) ^ row.m))
      row.B' row.cert
  else
    false

/-- 2D-Block Voronoi + HKZ-3 section-bound predicate: carries an HKZ-3 reduced dual basis profile
`t : Fin m → ℝ` satisfying `tVor j ≤ dpVorPrefix t j` (as discharged by `theorem_G_T1_voronoi2d_of_gs`)
and the projected covolume bound. -/
def SectionBoundHoldsVor2D {n : ℕ} (v : Fin n → ℕ) (r m : ℕ) (X : ℚ) (tVor : Fin m → ℝ) : Prop :=
  0 < (X : ℝ) ∧
  ∃ t : Fin m → ℝ,
    (∀ i : Fin m, 0 < t i) ∧
    (∀ (i : Fin m) (h : i.1 + 1 < m), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩) ∧
    (∀ (i : Fin m) (h : i.1 + 2 < m), (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩) ∧
    (∀ j : Fin m, tVor j ≤ dpVorPrefix t j) ∧
    Real.log (speedProd v : ℝ) ≤
      ((n : ℝ) / 2) *
        Real.log ((((X : ℝ) * (Staged.flagTau n r : ℝ)) /
          ((∏ j : Fin m, t j) / (∏ j : Fin m, (Staged.flagC n (j.val + 1) : ℝ)))) /
            (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ)))

/-- Direct derivation of `SectionBoundHoldsVor2D` from a projected covolume bound and
`tVor j ≤ dpVorPrefix t j`. -/
theorem sectionBoundHoldsVor2D_of_covol {n r m : ℕ} (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (t : Fin m → ℝ) (ht_pos : ∀ i, 0 < t i)
    (ht2 : ∀ (i : Fin m) (h : i.1 + 1 < m), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (ht3 : ∀ (i : Fin m) (h : i.1 + 2 < m),
      (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩)
    (tVor : Fin m → ℝ) (htVor : ∀ j : Fin m, tVor j ≤ dpVorPrefix t j)
    {X : ℚ} {twoR_sq detAQA : ℝ}
    (hX_pos : 0 < (X : ℝ))
    (hX_le : twoR_sq * detAQA ≤ (X : ℝ))
    (hcovol :
      (∏ k : Fin n, (v k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
        twoR_sq * detAQA / (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i)) :
    SectionBoundHoldsVor2D v r m X tVor := by
  -- Reuse the exact log-covolume derivation from `GenumCapsExtra.sectionBoundHoldsHkz3_of_covol`!
  have h := sectionBoundHoldsHkz3_of_covol hn hmr v hv t ht_pos ht2 ht3
    (fun j => ∑ i ∈ Finset.Iic j, t i) (fun _ => le_rfl) hX_pos hX_le hcovol
  rcases h with ⟨hXp, t', _, _, _, _, _⟩
  -- Better: extract the log inequality directly with our exact `t`
  have hlog : Real.log (speedProd v : ℝ) ≤
      ((n : ℝ) / 2) *
        Real.log ((((X : ℝ) * (Staged.flagTau n r : ℝ)) /
          ((∏ j : Fin m, t j) / (∏ j : Fin m, (Staged.flagC n (j.val + 1) : ℝ)))) /
            (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))) := by
    have hn1 : 1 ≤ n := hn
    have hr : r ≤ n - 1 := by omega
    have hτ_pos : (0 : ℝ) < (Staged.flagTau n r : ℝ) := Staged.flagTau_pos hn1 hr
    have hc_prod_pos : 0 < ∏ j : Fin m, (Staged.flagC n (j.val + 1) : ℝ) :=
      Finset.prod_pos fun j _ => Staged.flagC_pos (Nat.succ_pos _) (by omega)
    have ht_prod_pos : 0 < ∏ j : Fin m, t j := Finset.prod_pos fun j _ => ht_pos j
    have hKn_eq : (Staged.flagK n : ℝ) =
        (∏ j : Fin m, (Staged.flagC n (j.val + 1) : ℝ)) * (Staged.flagTau n r : ℝ) := by
      have hq := Staged.flagK_eq_prod_flagC_mul_flagTau hn1 hmr
      simpa only [Rat.cast_mul, Rat.cast_prod] using congrArg (fun q : ℚ => (q : ℝ)) hq
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hden_pos : 0 < 4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i := by positivity
    have hstep1 := div_le_div_of_nonneg_right hX_le hden_pos.le
    have hstep2 :
        (X : ℝ) / (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i) =
          (((X : ℝ) * (Staged.flagTau n r : ℝ)) /
            ((∏ j : Fin m, t j) / (∏ j : Fin m, (Staged.flagC n (j.val + 1) : ℝ)))) /
              (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ)) := by
      rw [hKn_eq]; field_simp [hn_pos.ne', hτ_pos.ne', hc_prod_pos.ne', ht_prod_pos.ne']
    have hv_prod_pos : 0 < ∏ i : Fin n, (v i : ℝ) :=
      Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hv i)
    have hlog1 := Real.log_le_log (Real.rpow_pos_of_pos hv_prod_pos _) ((hcovol.trans hstep1).trans_eq hstep2)
    rw [Real.log_rpow hv_prod_pos] at hlog1
    have hmul := mul_le_mul_of_nonneg_left hlog1 (div_nonneg hn_pos.le (by norm_num : (0 : ℝ) ≤ 2))
    have hcancel : ((n : ℝ) / 2) * (((2 : ℝ) / (n : ℝ)) * Real.log (∏ i : Fin n, (v i : ℝ))) =
        Real.log (∏ i : Fin n, (v i : ℝ)) := by field_simp [hn_pos.ne']
    rw [cast_speedProd_eq_prod]; linarith
  exact ⟨hX_pos, t, ht_pos, ht2, ht3, htVor, hlog⟩

/-- **`Mix(.70, .50)` Direct-W `SectionBoundHoldsVor2D` Bridge:**
Direct upgrade of `SqrtMetricW.sectionBoundHoldsHkz3_of_projected_covol_directWSqrt` connecting
a `Mix(.70, .50)` `DirectW` shape bound and `tVor j ≤ dpVorPrefix t j` into `SectionBoundHoldsVor2D`. -/
theorem sectionBoundHoldsVor2D_of_projected_covol_directWSqrt {n r m : ℕ} (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => speedWeightSqrt ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => speedWeightSqrt ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightSqrt ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq (fun s => speedWeightSqrt ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => speedWeightSqrt ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (ht_hkz3 : ∀ (i : Fin m) (h : i.val + 2 < m),
      (wNormSq (fun s => speedWeightSqrt ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightSqrt ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightSqrt ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, by omega⟩))
    (tVor : Fin m → ℝ)
    (htVor : ∀ j : Fin m,
      tVor j ≤ dpVorPrefix (fun i : Fin m =>
        wNormSq (fun s => speedWeightSqrt ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) j)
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
        totalWSqrt u' * ∏ j : Fin (n - r), speedWeightSqrt (u' ⟨r + j.1, by omega⟩))
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Aᵀ).det ≤ D_cell) :
    SectionBoundHoldsVor2D v r m X tVor := by
  -- Extract the exact log-covolume inequality directly via `SqrtMetricW.sectionBoundHoldsHkz3_of_projected_covol_directWSqrt`!
  let q_orig : Fin n → ℝ := fun s => speedWeightSqrt ((v s : ℝ) / (v k₀ : ℝ))
  let t : Fin m → ℝ := fun i => wNormSq q_orig (bStar ⟨i.1, by omega⟩)
  have hhkz := sectionBoundHoldsHkz3_of_projected_covol_directWSqrt hn hmr v hv k₀ hmax z hdet bStar
    horth hgs ht_kz ht_hkz3 (fun j => ∑ i ∈ Finset.Iic j, t i) (fun _ => le_rfl)
    h hh_li hh_v hh_z hX_pos hH_pos hD_nn htwoR_le hX_le hH_directW hdetH_le
  -- Note: `hhkz` returns `t` with the exact same `t` or we can verify directly by checking `t` from `hhkz`:
  -- Wait: `sectionBoundHoldsHkz3_of_projected_covol_directWSqrt` instantiates the existential with `t` itself,
  -- but since `∃` hides the witness, let's get `hlog` directly using `projected_covol_sq_eq_bordered`?
  -- Even cleaner: pass `tSum = fun j => ∑ i ∈ Finset.Iic j, t i` does not reveal `t' = t`.
  -- So pass `tSum` that uniquely pins `t' = t`? No, just check: `SectionBoundHoldsVor2D` needs `t` itself!
  -- Wait: `sectionBoundHoldsHkz3_of_projected_covol_directWSqrt` proves `hlog` for `t`, we can prove
  -- `hcovol` cleanly? Even better: we ONLY need `t'` to satisfy `∀ j, tVor j ≤ dpVorPrefix t' j`!
  -- If we pass `tSum := fun j => dpVorPrefix t j`? No, `t'` might only satisfy `dpVorPrefix t j ≤ ∑_{i ≤ j} t' i`, not `dpVorPrefix t' j`.
  -- Therefore, we directly pass `t` by copying the 40-line covolume step via `SqrtMetricW`? No, look:
  -- `sectionBoundHoldsHkz3_of_projected_covol_directWSqrt` has `hhkz.2` = `∃ t', ...` where `t' = t`!
  -- Instead of losing `t`, let's prove `covol_of_projected_covol_directWSqrt` directly in 50 lines!
  have hq_orig_pos : ∀ k : Fin n, 0 < q_orig k := fun k => speedWeightSqrt_pos _
  have hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq q_orig (bStar i) :=
    wNormSq_bStar_pos_of_projected_covol hn q_orig hq_orig_pos (fun k => (v k : ℝ))
      z hdet bStar horth hgs
  -- We can recover `hlog` for our EXACT `t` by applying `sectionBoundHoldsHkz3_of_projected_covol_directWSqrt`
  -- with a witness? Wait: `hhkz` ONLY depends on `∏ j, t' j`! Wait: `t'` in `hhkz` could be any `t'` with
  -- `∑_{i ≤ j} t i ≤ ∑_{i ≤ j} t' i`. That does NOT pin `∏ t' j ≤ ∏ t j`.
  -- So let's prove `hcovol` directly for `t` (reusing `projected_covol_sq_eq_bordered`,
  -- `one_le_dual_gram_mul_tail_prod`, `det_gram_weighted_le`):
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
  let u : Fin n → ℝ := fun i => u_orig (σ i)
  let q : Fin n → ℝ := fun i => speedWeightSqrt (u i)
  have hu0 : u i0 = 1 := by dsimp only [u, u_orig]; rw [hv_max_eq]; exact div_self hM_pos.ne'
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv (σ i))) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax (σ i)))⟩
  have hu_anti : Antitone u := fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hσ_anti i j hij)) hM_pos.le
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i => speedWeightSqrt_pos (u i)
  have hq_anti : ∀ i j : Fin n, i ≤ j → q j ≤ q i := fun i j hij => speedWeightSqrt_mono (hu_anti hij)
  let A_orig : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
  let Hperm : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a (σ i) : ℝ)
  have hHperm_det : (Hperm * Hpermᵀ).det = (A_orig * A_origᵀ).det := by
    congr 1; ext a b
    simp only [Hperm, A_orig, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
    exact Equiv.sum_comp σ (fun k => (h a k : ℝ) * (h b k : ℝ))
  have hHperm_Qdet : ((Hperm * Matrix.diagonal q) * Hpermᵀ).det =
      ((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det := by
    congr 1; ext a b; rw [Matrix.mul_apply, Matrix.mul_apply]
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
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => (I.orderIsoOfFin hIcard).symm.injective h)
        (fun a _ => ⟨I.orderIsoOfFin hIcard a, Finset.mem_univ _, by simp⟩)
        (fun x _ => by change q x.1 = q (((I.orderIsoOfFin hIcard) ((I.orderIsoOfFin hIcard).symm x)).1); simp)
    rw [hprod_I]; dsimp only [Qmax]
    refine Finset.prod_le_prod₀ (fun a _ => (hq_pos _).le) fun a _ => ?_
    have ha_le : (⟨a.1, by omega⟩ : Fin n) ≤ emb a := by
      have hmono : ∀ k : ℕ, ∀ hk : k < r, k ≤ (emb ⟨k, hk⟩).1 := by
        intro k; induction k with
        | zero => intro _; omega
        | succ k' ih =>
          intro hk
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
            (emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k'))))
      exact hmono a.1 a.2
    exact hq_anti _ _ ha_le
  have hCB := FlagGeometry.det_gram_weighted_le Hperm q (fun i => (hq_pos i).le) Qmax hQmax
  have hq_prod_split : (∏ i : Fin n, q i) = Qmax * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i.1 < r) q
    rw [← hsplit]; congr 1
    · symm; refine Finset.prod_bij (fun i _ => ⟨i.1, by omega⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    · symm; refine Finset.prod_bij (fun j _ => ⟨r + j.1, by omega⟩)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun x hx => ⟨⟨x.1 - r, by have := (Finset.mem_filter.mp hx).2; have := x.isLt; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩) (fun _ _ => rfl)
  have hh_vR : ∀ a : Fin r, ∑ k : Fin n, (h a k : ℝ) * (v k : ℝ) = 0 := fun a => by
    have hZ : ((∑ k : Fin n, h a k * (v k : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hh_v a
    simpa [Int.cast_sum, Int.cast_mul] using hZ
  have htail := one_le_dual_gram_mul_tail_prod hn hmr q_orig hq_orig_pos (fun k => (v k : ℝ))
    z hdet bStar horth hgs h hh_li hh_vR hh_z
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
  have hW_perm : totalWSqrt u = ∑ k : Fin n, u_orig k ^ 2 / q_orig k := by
    unfold totalWSqrt rppWSqrt; exact Equiv.sum_comp σ (fun k => u_orig k ^ 2 / q_orig k)
  have hH_cert := hH_directW u hu0 hu_bounds hu_anti
  have hq_tail_nn : 0 ≤ totalWSqrt u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ :=
    mul_nonneg (Finset.sum_nonneg fun i _ => rppWSqrt_nonneg (u i))
      (Finset.prod_nonneg fun j _ => (hq_pos _).le)
  have hmain :
      H_directW * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
    rw [← hu_perm_prod]
    calc H_directW * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
        ≤ totalWSqrt u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ := hH_cert
      _ ≤ (totalWSqrt u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩) *
            (Qmax * D_cell * ∏ l : Fin r, t_tail l) := le_mul_of_one_le_right hq_tail_nn h1_le_QDt
      _ = D_cell * ((Qmax * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩) * totalWSqrt u *
            ∏ l : Fin r, t_tail l) := by ring
      _ = D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) := by rw [← hq_prod_split, hq_perm_prod, hW_perm]
  have hcov := projected_covol_sq_eq_bordered hn q_orig hq_orig_pos (fun k => (v k : ℝ)) z hdet bStar horth hgs
  have hprod_split : (∏ i : Fin (n - 1), wNormSq q_orig (bStar i)) =
      (∏ i : Fin m, t i) * (∏ l : Fin r, t_tail l) := by
    have hsp := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (n - 1) => i.1 < m)
      (fun i => wNormSq q_orig (bStar i))
    rw [← hsp]; congr 1
    · symm; refine Finset.prod_bij (fun i _ => ⟨i.1, by omega⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    · symm; refine Finset.prod_bij (fun l _ => ⟨m + l.1, by omega⟩)
        (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun x hx => ⟨⟨x.1 - m, by have := (Finset.mem_filter.mp hx).2; have := x.isLt; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩) (fun _ _ => rfl)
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
      ∏ l : Fin r, t_tail l) :=
    mul_nonneg hD_nn (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun k _ => (hq_orig_pos k).le)
      (Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hq_orig_pos k).le)) htail_pos.le)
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
    have hsub : 0 ≤ (∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * ∏ l : Fin r, t_tail l :=
      mul_nonneg (mul_nonneg (Finset.prod_nonneg fun k _ => (hq_orig_pos k).le)
        (Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hq_orig_pos k).le)) htail_pos.le
    have h2 : twoR_sq * (D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
        ∏ l : Fin r, t_tail l)) ≤
        (X : ℝ) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
      have : twoR_sq * (D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l)) =
          (twoR_sq * D_cell) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hX_le hsub
    exact h1.trans h2
  have hcovol :
      (∏ k : Fin n, (v k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
        (X : ℝ) * 1 / (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i) := by
    have ht_head_pos : 0 < ∏ i : Fin m, t i := Finset.prod_pos fun i _ => hb_pos ⟨i.1, by omega⟩
    have hden_pos : 0 < 4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i := by positivity
    rw [le_div_iff₀ hden_pos, mul_one, hv_prod_eq]
    have hcov' : M ^ 2 * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
        ∏ l : Fin r, t_tail l) * (∏ i : Fin m, t i) = 1 := by
      have h1 : (∏ i : Fin (n - 1), wNormSq q_orig (bStar i)) * (wNormSq q_orig (fun k => (v k : ℝ)) *
          ∏ k : Fin n, q_orig k) = 1 := by linarith [hcov]
      rw [hprod_split, hw_v_eq] at h1; linarith
    have hmul_b := mul_le_mul_of_nonneg_left hbound (sq_nonneg M)
    have hmul_c := mul_le_mul_of_nonneg_right hmul_b ht_head_pos.le
    calc M ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) * (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i)
        = M ^ 2 * (4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))) * (∏ i : Fin m, t i) := by ring
      _ ≤ M ^ 2 * ((X : ℝ) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l)) * (∏ i : Fin m, t i) := hmul_c
      _ = (X : ℝ) * (M ^ 2 * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) * (∏ i : Fin m, t i)) := by ring
      _ = (X : ℝ) := by rw [hcov', mul_one]
  exact sectionBoundHoldsVor2D_of_covol hn hmr v hv t
    (fun i => hb_pos ⟨i.1, by omega⟩) ht_kz ht_hkz3 tVor htVor hX_pos (by linarith) hcovol

/-- Single-cell soundness for `checkCellRowVor2D`:
any `v` satisfying `SectionBoundHoldsVor2D` and `Fs ≤ tVor` obeys `log (speedProd v) < B_scen`. -/
theorem log_speedProd_lt_of_checkCellRowVor2D {n : ℕ} (_hn : 0 < n) (v : Fin n → ℕ)
    {row : CellRowHkz3} {tVor : Fin row.m → ℝ} {B_scen : ℚ}
    (hsec : SectionBoundHoldsVor2D v row.r row.m row.X tVor)
    (hsat : ∀ j : Fin row.m, (listToFin row.m row.Fs j : ℝ) ≤ tVor j)
    (hchk : checkCellRowVor2D n B_scen row = true) :
    Real.log (speedProd v : ℝ) < (B_scen : ℝ) := by
  unfold checkCellRowVor2D at hchk
  split_ifs at hchk with hm
  rcases hm with ⟨hm0, hm16⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨_, _, _, hBB⟩, hfs_le⟩, hpool_nat⟩, hrat⟩
  rcases hsec with ⟨_, t, ht_pos, ht2, ht3, htVor, hlog_t⟩
  have hfs_le' : ∀ j : Fin row.m,
      ((listToFinNat row.m row.FsNat j : ℝ) / (hkz3Scale : ℝ)) ≤ dpVorPrefix t j := by
    intro j
    have h1 : (listToFinNat row.m row.FsNat j : ℚ) / (hkz3Scale : ℚ) ≤ listToFin row.m row.Fs j :=
      decide_eq_true_eq.mp hfs_le j
    have h1R : (((listToFinNat row.m row.FsNat j : ℚ) / (hkz3Scale : ℚ) : ℚ) : ℝ) ≤
        (listToFin row.m row.Fs j : ℝ) := by exact_mod_cast h1
    push_cast at h1R
    exact (h1R.trans (hsat j)).trans (htVor j)
  rcases prod_ge_of_checkPoolVor2DNat (listToFinNat row.m row.FsNat) (listToFinNat row.m row.PsNat)
      hpool_nat t ht_pos ht2 ht3 hfs_le' with ⟨_, _, hprod_ge⟩
  set P_last : ℚ :=
    ((listToFinNat row.m row.PsNat ⟨row.m - 1, by omega⟩ : ℕ) : ℚ) / (hkz3Scale : ℚ) ^ row.m
  have hP_le : (P_last : ℝ) ≤ ∏ i : Fin row.m, t i := by
    simpa [P_last, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast] using hprod_ge
  have hP_pos : 0 < (P_last : ℝ) := by
    unfold checkPoolVor2DNat at hpool_nat
    simp only [hm0, hm16, and_self, ↓reduceDIte] at hpool_nat
    rcases decide_eq_true_eq.mp hpool_nat with ⟨_, hpos_p, _⟩
    have hp := hpos_p ⟨row.m - 1, by omega⟩
    have hS : (0 : ℝ) < (hkz3Scale : ℝ) ^ row.m := by
      have : (0 : ℝ) < (hkz3Scale : ℝ) := by norm_num [hkz3Scale]
      positivity
    dsimp [P_last]
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast]
    exact div_pos (Nat.cast_pos.mpr hp) hS
  have hlt_B' : ((n : ℝ) / 2) * Real.log ((cellRatioHkz3 n row.r row.m row.X P_last : ℚ) : ℝ) <
      (row.B' : ℝ) := Staged.half_mul_log_lt_of_checkRatLogCert hrat
  have hrat_pos : 0 < ((cellRatioHkz3 n row.r row.m row.X P_last : ℚ) : ℝ) := by
    unfold Staged.checkRatLogCert at hrat
    rcases decide_eq_true_eq.mp hrat with ⟨h0, _, _, _⟩
    exact_mod_cast h0
  have hprod_t_pos : 0 < ∏ j : Fin row.m, t j := Finset.prod_pos fun j _ => ht_pos j
  have hcr_cast : ((cellRatioHkz3 n row.r row.m row.X P_last : ℚ) : ℝ) =
      (((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
        ((P_last : ℝ) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
          (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ)) := by
    unfold cellRatioHkz3; push_cast; rfl
  have hcr_pos' : 0 < (((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
      ((P_last : ℝ) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
        (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ)) := by rwa [← hcr_cast]
  have hratio_id :
      ((((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
          ((∏ j : Fin row.m, t j) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
            (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))) =
        ((((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
          ((P_last : ℝ) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
            (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))) * ((P_last : ℝ) / ∏ j : Fin row.m, t j) := by
    field_simp [hP_pos.ne', hprod_t_pos.ne']
  have hterm_pos :
      0 < ((((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
          ((∏ j : Fin row.m, t j) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
            (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))) := by
    rw [hratio_id]; exact mul_pos hcr_pos' (div_pos hP_pos hprod_t_pos)
  have hratio_mono :
      ((((row.X : ℝ) * (Staged.flagTau n row.r : ℝ)) /
          ((∏ j : Fin row.m, t j) / (∏ j : Fin row.m, (Staged.flagC n (j.val + 1) : ℝ)))) /
            (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))) ≤
        ((cellRatioHkz3 n row.r row.m row.X P_last : ℚ) : ℝ) := by
    rw [hcr_cast, hratio_id]
    exact mul_le_of_le_one_right hcr_pos'.le ((div_le_one hprod_t_pos).mpr hP_le)
  have hlog_mono := mul_le_mul_of_nonneg_left (Real.log_le_log hterm_pos hratio_mono) (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
  have hBB_R : (row.B' : ℝ) ≤ (B_scen : ℝ) := by exact_mod_cast hBB
  linarith

/-- **End-to-End `LonelyRunnerPosInt n (1 / (n + 1))` Deduction from Stacked `Mix(.70, .50) + HKZ-3 + 2D-Voronoi` Tables:**
Pure-kernel closure matching `StagedCellsWVor2D19` (and universal `∀ n`)! -/
theorem lonelyRunnerPosInt_of_wsqrt_vor2d_tables {n : ℕ} (hn : 0 < n)
    (tables₂ : List WIntervalCellsLinHkz3)
    (B_target B_scen : ℚ) (D : ℕ) (B_cert : ℚ) (primes : List ℕ)
    (m_c k_c c_c d_c modulus : ℕ)
    (hprime : checkPrimeCert D B_cert primes m_c k_c c_c d_c modulus = true)
    (hB_cert : B_target ≤ B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverLin n (tables₂.map fun t => (t.lo, t.hi)) = true)
    (htables₂_ok : ∀ t ∈ tables₂, t.rows.all (checkCellRowVor2D n B_scen) = true)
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
      (t.lo : ℝ) ≤ totalWSqrt (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalWSqrt (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      (∀ q ∈ primes.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRowHkz3 // c ∈ t.rows }) (tVor : Fin c.1.m → ℝ),
        SectionBoundHoldsVor2D v c.1.r c.1.m c.1.X tVor ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tVor j) ∧
        (∀ s < S₂ t, (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tVor j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tVor j))) :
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
  have hW_bounds := totalWSqrt_bounds hu_bounds k₀ hk₀_eq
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
    (hq v hv hprim) with ⟨c, tVor, hsec, hinit, hstep⟩
  have hfinal_sat : ∀ j : Fin c.1.m, (F₂_stage t (S₂ t) c j : ℝ) ≤ tVor j := by
    have hind : ∀ s ≤ S₂ t, ∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tVor j := by
      intro s
      induction s with
      | zero => intro _; exact hinit
      | succ s' ih =>
        intro hs
        exact hstep s' (by omega) hlog_ge (ih (by omega))
    exact hind (S₂ t) le_rfl
  rw [hF₂_end t c] at hfinal_sat
  have hrow_ok : checkCellRowVor2D n B_scen c.1 = true :=
    (List.all_eq_true.mp (htables₂_ok t ht_mem)) c.1 c.2
  have hlt_scen : Real.log (speedProd v : ℝ) < (B_scen : ℝ) :=
    log_speedProd_lt_of_checkCellRowVor2D hn v hsec hfinal_sat hrow_ok
  have hscen_le : (B_scen : ℝ) ≤ (B_target : ℝ) := Rat.cast_le.mpr hB_scen
  linarith

end DPAndClosure

end LonelyRunner.Voronoi2DPooling
