module

public import Mathlib
public import LonelyRunner.Sieve.WeightedRounding
public import LonelyRunner.Sieve.StagedClosure
public import LonelyRunner.Sieve.TorusRppClosure

@[expose] public section

/-!
# Extended T7 (`Budget.AllOK`) and Lemma R++ (`RppAllOK`) Budget Tables (`n = 15..20`)

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24662550`), specifically `lean/LRC17/LonelyRunner/BudgetTables.lean`
and `lean/LRC17/LonelyRunner/RppBound.lean` / `Budget.lean`, extended across `n = 15..20`
(`k = 16..21`) and upgraded with Lemma R++ (`withinRppQ`, `phiUpQ`, `rppRadQ`).

Contains:
* **§1 Computable `RppWithinBudget` and `RppAllOK`**: exact rational test mirroring
  `WeightedRounding.Budget.AllOK` with `withinQ` replaced by `TorusRpp.withinRppQ` at
  grid resolution `M`, proved equivalent to the real square-root inequalities (`RppAllOK_iff`)
  and implied by `Budget.AllOK` (`rppAllOK_of_allOK`).
* **§2 Unconditional Soundness Bridges**:
  - `margin_with_coloops_sum_le_of_withinRppQ`: `withinRppQ` analog of
    `WeightedRounding.margin_with_coloops_sum_le`;
  - `flagMargin_indep_polytope_of_rppAllOK`: Edmonds independence-polytope domination of
    `flagMargin` under `RppAllOK` (`_one` and `_speeds` specializations included);
  - `theorem_G_T1_flagFdelta_lt_of_rppAllOK` (and `_margin`, `_of_base`, `_of_convex`):
    bridges from `RppAllOK` + torus margins (`HasTorusMargins` / Lemma W+) to
    `((Staged.flagFdelta n j a : ℚ) : ℝ) < ∑ i, wNormSq q (bStar i)`.
* **§3 Exact Pure-`ℕ` Kernel Decision Equivalences**: cross-multiplied integer equivalents of
  `Budget.AllOK` and `RppAllOK` (`allOKNat`, `rppAllOKNat`, `rppPassTableFast`,
  `rppAllOKNatMaxCheck`) proved sound against `Budget.AllOK` and `RppAllOK` for fast
  pure-kernel `decide +kernel` verification.
* **§4 Kernel-Verified Tables (`n = 15..20`, `M = 16`)**: `tableA_{15..20}`, `tableB_{15..20}`,
  `tableRppA_{15..20}`, `tableRppB_{15..20}` and their `*_none` complements, with `*_pass`,
  `*_max`, and `*_none_fails` all verified by `decide +kernel`.

All proofs use standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`
and zero `native_decide`.
-/

namespace LonelyRunner.BudgetTablesExt

open scoped BigOperators
open LonelyRunner.WeightedRounding
open LonelyRunner.TorusRpp

/-! ## §1  Computable `RppWithinBudget` & `RppAllOK` -/

section RppBudget

/-- R++ budget condition at level `j` for a flat of size `k` and rank `ρ`, at grid resolution
`M`: `2 * g * k + 2 * R * √(rppRadQ n j k ρ M) ≤ ρ`. -/
def RppWithinBudget (n j : ℕ) (g R : ℝ) (k ρ M : ℕ) : Prop :=
  2 * g * (k : ℝ) + 2 * R * Real.sqrt ((rppRadQ n j k ρ M : ℚ) : ℝ) ≤ (ρ : ℝ)

/-- Correctness of `TorusRpp.withinRppQ` against `RppWithinBudget`. -/
theorem withinRppQ_iff (n j : ℕ) (g R : ℚ) (hR : 0 ≤ R) (k ρ M : ℕ) :
    withinRppQ n j g R k ρ M = true ↔ RppWithinBudget n j (g : ℝ) (R : ℝ) k ρ M := by
  unfold withinRppQ RppWithinBudget
  rw [decide_eq_true_eq]
  have hR' : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hrad' : (0 : ℝ) ≤ ((rppRadQ n j k ρ M : ℚ) : ℝ) := by
    exact_mod_cast rppRadQ_nonneg n j k ρ M
  rw [Budget.sqrt_budget_iff _ _ _ _ hR' hrad']
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Exact rational Lemma R++ budget test for `(n, j, s)` at `σ = a/8`, resolution `M`, and
non-coloop rank threshold `ρmin`. Mirrors `WeightedRounding.Budget.AllOK` condition-for-condition
with `withinQ` replaced by `TorusRpp.withinRppQ`. -/
def RppAllOK (ρmin n j s a M : ℕ) : Prop :=
  0 < M ∧
  2 < Budget.den n j a ∧
  (∀ ρ ∈ Finset.Icc ρmin (j - s + 1), ∀ k ∈ Finset.Icc 1 (n - j - 2 + ρ),
      withinRppQ n j (Budget.gq n) (Budget.Rq n j a) k ρ M = true) ∧
  withinRppQ n j (Budget.gq n) (Budget.Rq n j a) (n - s) (j - s + 1) M = true ∧
  (1 ≤ s → 2 * Budget.Rq n j a ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2)

instance (ρmin n j s a M : ℕ) : Decidable (RppAllOK ρmin n j s a M) := by
  unfold RppAllOK; infer_instance

/-- Correctness of `RppAllOK` against the real (square-root) R++ budget inequalities. -/
theorem RppAllOK_iff (ρmin n j s a M : ℕ) (hn : 1 ≤ n) :
    RppAllOK ρmin n j s a M ↔
      (0 < M ∧
       2 < Budget.den n j a ∧
       (∀ ρ k : ℕ, ρmin ≤ ρ → ρ ≤ j - s + 1 → 1 ≤ k → k ≤ n - j - 2 + ρ →
          RppWithinBudget n j ((Budget.gq n : ℚ) : ℝ) ((Budget.Rq n j a : ℚ) : ℝ) k ρ M) ∧
       RppWithinBudget n j ((Budget.gq n : ℚ) : ℝ) ((Budget.Rq n j a : ℚ) : ℝ)
          (n - s) (j - s + 1) M ∧
       (1 ≤ s → Real.sqrt 2 * ((Budget.Rq n j a : ℚ) : ℝ) ≤
          1 / 2 - ((Budget.gq n : ℚ) : ℝ))) := by
  constructor
  · rintro ⟨hM, h0, h1, h2, h3⟩
    have hR := Budget.Rq_nonneg h0
    have hR' : (0 : ℝ) ≤ ((Budget.Rq n j a : ℚ) : ℝ) := by exact_mod_cast hR
    refine ⟨hM, h0, ?_, (withinRppQ_iff n j _ _ hR _ _ M).mp h2, ?_⟩
    · intro ρ k hρ1 hρ2 hk1 hk2
      exact (withinRppQ_iff n j _ _ hR _ _ M).mp
        (h1 ρ (Finset.mem_Icc.mpr ⟨hρ1, hρ2⟩) k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩))
    · intro hs
      rw [Budget.sqrt2_iff _ _ hR' (Budget.half_sub_gq_nonneg hn)]
      have h4 := h3 hs
      simpa using (Rat.cast_le (K := ℝ)).mpr h4
  · rintro ⟨hM, h0, h1, h2, h3⟩
    have hR := Budget.Rq_nonneg h0
    have hR' : (0 : ℝ) ≤ ((Budget.Rq n j a : ℚ) : ℝ) := by exact_mod_cast hR
    refine ⟨hM, h0, ?_, (withinRppQ_iff n j _ _ hR _ _ M).mpr h2, ?_⟩
    · intro ρ hρ k hk
      rw [Finset.mem_Icc] at hρ hk
      exact (withinRppQ_iff n j _ _ hR _ _ M).mpr (h1 ρ k hρ.1 hρ.2 hk.1 hk.2)
    · intro hs
      have h4 := (Budget.sqrt2_iff _ _ hR' (Budget.half_sub_gq_nonneg hn)).mp (h3 hs)
      exact (Rat.cast_le (K := ℝ)).mp (by simpa using h4)

/-- `withinQ` implies `withinRppQ` at every positive grid resolution `M` since
`rppRadQ n j k ρ M ≤ 2 * k * min ρ j`. -/
theorem withinRppQ_of_withinQ (n j : ℕ) (g R : ℚ) (k ρ M : ℕ) (_hM : 0 < M)
    (hw : Budget.withinQ g R k ρ (min ρ j)) :
    withinRppQ n j g R k ρ M = true := by
  unfold Budget.withinQ at hw
  unfold withinRppQ
  rw [decide_eq_true_eq]
  refine ⟨hw.1, ?_⟩
  have hrad_le : rppRadQ n j k ρ M ≤ 2 * (k : ℚ) * (min ρ j : ℚ) := by
    unfold rppRadQ
    exact min_le_left _ _
  have h4R2 : 0 ≤ 4 * R ^ 2 := by positivity
  calc
    4 * R ^ 2 * rppRadQ n j k ρ M
        ≤ 4 * R ^ 2 * (2 * (k : ℚ) * (min ρ j : ℚ)) := mul_le_mul_of_nonneg_left hrad_le h4R2
    _ = 8 * R ^ 2 * (k : ℚ) * (min ρ j : ℚ) := by ring
    _ ≤ ((ρ : ℚ) - 2 * g * (k : ℚ)) ^ 2 := by simpa only [Nat.cast_min] using hw.2

/-- Every standard `Budget.AllOK` pass automatically yields `RppAllOK` for every `0 < M`. -/
theorem rppAllOK_of_allOK (ρmin n j s a M : ℕ) (hM : 0 < M)
    (hok : Budget.AllOK ρmin n j s a) :
    RppAllOK ρmin n j s a M := by
  rcases hok with ⟨hden, hinter, hedge, hcol⟩
  refine ⟨hM, hden, ?_, withinRppQ_of_withinQ n j _ _ _ _ M hM hedge, hcol⟩
  intro ρ hρ k hk
  exact withinRppQ_of_withinQ n j _ _ _ _ M hM (hinter ρ hρ k hk)

/-- Monotonicity of `withinRppQ` in the rounding radius `R ≥ 0`. -/
theorem withinRppQ_mono_R {n j : ℕ} {g R₁ R₂ : ℚ} (hR1 : 0 ≤ R₁) (hR12 : R₁ ≤ R₂)
    {k ρ M : ℕ} (hw : withinRppQ n j g R₂ k ρ M = true) :
    withinRppQ n j g R₁ k ρ M = true := by
  unfold withinRppQ at hw ⊢
  rw [decide_eq_true_eq] at hw ⊢
  refine ⟨hw.1, ?_⟩
  have hsq : R₁ ^ 2 ≤ R₂ ^ 2 := pow_le_pow_left₀ hR1 hR12 2
  have hrad0 : 0 ≤ rppRadQ n j k ρ M := rppRadQ_nonneg n j k ρ M
  have hmul : 4 * R₁ ^ 2 * rppRadQ n j k ρ M ≤ 4 * R₂ ^ 2 * rppRadQ n j k ρ M := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hrad0
  exact hmul.trans hw.2

/-- Monotonicity of `Budget.withinQ` in `R ≥ 0`. -/
theorem withinQ_mono_R {g R₁ R₂ : ℚ} (hR1 : 0 ≤ R₁) (hR12 : R₁ ≤ R₂)
    {k ρ m : ℕ} (hw : Budget.withinQ g R₂ k ρ m) :
    Budget.withinQ g R₁ k ρ m := by
  unfold Budget.withinQ at hw ⊢
  refine ⟨hw.1, ?_⟩
  have hsq : R₁ ^ 2 ≤ R₂ ^ 2 := pow_le_pow_left₀ hR1 hR12 2
  have hmul : 8 * R₁ ^ 2 * (k : ℚ) * (m : ℚ) ≤ 8 * R₂ ^ 2 * (k : ℚ) * (m : ℚ) := by
    have hkm : (0 : ℚ) ≤ (k : ℚ) * (m : ℚ) := by positivity
    calc
      8 * R₁ ^ 2 * (k : ℚ) * (m : ℚ)
          = (8 * ((k : ℚ) * (m : ℚ))) * R₁ ^ 2 := by ring
      _ ≤ (8 * ((k : ℚ) * (m : ℚ))) * R₂ ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 8 * R₂ ^ 2 * (k : ℚ) * (m : ℚ) := by ring
  exact hmul.trans hw.2

/-- Monotonicity of `Budget.den` and `Budget.Rq` in the shift `a`. -/
theorem den_and_Rq_mono_a {n j a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) (hden₂ : 2 < Budget.den n j a₂) :
    2 < Budget.den n j a₁ ∧ 0 ≤ Budget.Rq n j a₁ ∧ Budget.Rq n j a₁ ≤ Budget.Rq n j a₂ := by
  have haq : (a₁ : ℚ) ≤ (a₂ : ℚ) := Nat.cast_le.mpr ha
  have hden_le : Budget.den n j a₂ ≤ Budget.den n j a₁ := by
    unfold Budget.den
    linarith
  have hden₁ : 2 < Budget.den n j a₁ := lt_of_lt_of_le hden₂ hden_le
  have hpos₂ : 0 < Budget.den n j a₂ := by linarith
  have hdelta_le : Budget.deltaq n j a₁ ≤ Budget.deltaq n j a₂ := by
    unfold Budget.deltaq
    exact one_div_le_one_div_of_le hpos₂ hden_le
  have hRq_le : Budget.Rq n j a₁ ≤ Budget.Rq n j a₂ := by
    unfold Budget.Rq
    linarith
  exact ⟨hden₁, Budget.Rq_nonneg hden₁, hRq_le⟩

/-- Downward monotonicity of `RppAllOK` in `(s, a)` once the new edge and coloop checks pass. -/
theorem rppAllOK_mono_s_a {ρmin n j s₁ s₂ a₁ a₂ M : ℕ}
    (hok : RppAllOK ρmin n j s₁ a₁ M) (hs : s₁ ≤ s₂) (ha : a₂ ≤ a₁)
    (hedge : withinRppQ n j (Budget.gq n) (Budget.Rq n j a₂) (n - s₂) (j - s₂ + 1) M = true)
    (hcol : 1 ≤ s₂ → 2 * Budget.Rq n j a₂ ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2) :
    RppAllOK ρmin n j s₂ a₂ M := by
  rcases hok with ⟨hM, hden₁, hinter, _, _⟩
  rcases den_and_Rq_mono_a ha hden₁ with ⟨hden₂, hR2_0, hR_le⟩
  refine ⟨hM, hden₂, ?_, hedge, hcol⟩
  intro ρ hρ k hk
  rw [Finset.mem_Icc] at hρ
  have hρ_sub : ρ ∈ Finset.Icc ρmin (j - s₁ + 1) :=
    Finset.mem_Icc.mpr ⟨hρ.1, hρ.2.trans (by omega)⟩
  exact withinRppQ_mono_R hR2_0 hR_le (hinter ρ hρ_sub k hk)

/-- Downward monotonicity of `Budget.AllOK` in `(s, a)` once the new edge and coloop checks pass. -/
theorem allOK_mono_s_a {ρmin n j s₁ s₂ a₁ a₂ : ℕ}
    (hok : Budget.AllOK ρmin n j s₁ a₁) (hs : s₁ ≤ s₂) (ha : a₂ ≤ a₁)
    (hedge : Budget.withinQ (Budget.gq n) (Budget.Rq n j a₂) (n - s₂) (j - s₂ + 1)
      (min (j - s₂ + 1) j))
    (hcol : 1 ≤ s₂ → 2 * Budget.Rq n j a₂ ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2) :
    Budget.AllOK ρmin n j s₂ a₂ := by
  rcases hok with ⟨hden₁, hinter, _, _⟩
  rcases den_and_Rq_mono_a ha hden₁ with ⟨hden₂, hR2_0, hR_le⟩
  refine ⟨hden₂, ?_, hedge, hcol⟩
  intro ρ hρ k hk
  rw [Finset.mem_Icc] at hρ
  have hρ_sub : ρ ∈ Finset.Icc ρmin (j - s₁ + 1) :=
    Finset.mem_Icc.mpr ⟨hρ.1, hρ.2.trans (by omega)⟩
  exact withinQ_mono_R hR2_0 hR_le (hinter ρ hρ_sub k hk)

end RppBudget

/-! ## §2  Unconditional Soundness Bridges (`RppAllOK` → Polytope & `Theorem G`) -/

section SoundnessBridges

/-- **R++ Margin Sum Bound with Coloops (`margin_with_coloops_sum_le_of_withinRppQ`):**
Splitting `E` into `E ∩ S` (coloops) and `E \ S` shows that `∑ k ∈ E, flagMargin k ≤ |E ∩ S| + ρ`
whenever `E \ S` has rank `≤ ρ` and `withinRppQ n j g R (E \ S).card ρ M = true`. -/
theorem margin_with_coloops_sum_le_of_withinRppQ {n j ρ M : ℕ} (hM_grid : 0 < M)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {M_scale : ℝ} (hM_scale : 0 < M_scale)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (M_scale • u) ∈ V)
    (hL_rank : Module.finrank ℝ ↥(V ⊓ wOrthogonal (fun i => speedWeight (u i)) (M_scale • u)) ≤ j)
    (S E : Finset (Fin n))
    (hES : Module.finrank ℝ (V.map (restrictToF (E \ S))) ≤ ρ)
    {g R : ℚ} (hR : 0 ≤ R)
    (hw : withinRppQ n j g R (E \ S).card ρ M = true) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
    let L := V ⊓ wOrthogonal q (M_scale • u)
    ∑ k ∈ E, flagMargin q hq L S (g : ℝ) (R : ℝ) k ≤ (((E ∩ S).card + ρ : ℕ) : ℝ) := by
  intro q hq L
  have hsplit :
      ∑ k ∈ E, flagMargin q hq L S (g : ℝ) (R : ℝ) k =
        (∑ k ∈ E ∩ S, flagMargin q hq L S (g : ℝ) (R : ℝ) k) +
          ∑ k ∈ E \ S, flagMargin q hq L S (g : ℝ) (R : ℝ) k := by
    have hcov : (E ∩ S) ∪ (E \ S) = E := by
      ext k
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hdisj : Disjoint (E ∩ S) (E \ S) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact (Finset.mem_sdiff.mp hk2).2 (Finset.mem_inter.mp hk1).2
    rw [← Finset.sum_union hdisj, hcov]
  have hon : ∑ k ∈ E ∩ S, flagMargin q hq L S (g : ℝ) (R : ℝ) k = ((E ∩ S).card : ℝ) := by
    have hcongr : ∀ k ∈ E ∩ S, flagMargin q hq L S (g : ℝ) (R : ℝ) k = 1 := by
      intro k hk
      unfold flagMargin
      simp [(Finset.mem_inter.mp hk).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hoff_eq :
      ∑ k ∈ E \ S, flagMargin q hq L S (g : ℝ) (R : ℝ) k =
        ∑ k ∈ E \ S, (2 * (g : ℝ) + 2 * (R : ℝ) * Real.sqrt (q k * leverageScore q hq L k)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold flagMargin
    simp [(Finset.mem_sdiff.mp hk).2]
  have hoff := margin_sum_le_of_withinRppQ hM_grid u hu hM_scale V hvV hL_rank (E \ S) hES hR hw
  rw [hsplit, hon, hoff_eq, Nat.cast_add]
  linarith

/-- For any nonzero vector `x ∈ V` and positive weights `q`, intersecting `V` with
`wOrthogonal q x` drops the dimension by at least `1`. -/
theorem finrank_inf_wOrthogonal_le {n j : ℕ} (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {x : Fin n → ℝ} (hxV : x ∈ V) (hx0 : x ≠ 0)
    (hV_dim : Module.finrank ℝ V = j + 1) :
    Module.finrank ℝ ↥(V ⊓ wOrthogonal q x) ≤ j := by
  have hlt : V ⊓ wOrthogonal q x < V := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro heq
    have hx_mem : x ∈ V ⊓ wOrthogonal q x := heq.symm ▸ hxV
    have hx_orth : wInner q x x = 0 := hx_mem.2
    exact hx0 ((wNormSq_eq_zero_iff hq).mp hx_orth)
  have hfin : Module.finrank ℝ ↥(V ⊓ wOrthogonal q x) < Module.finrank ℝ V :=
    Submodule.finrank_lt_finrank_of_lt hlt
  omega

/-- Any subspace `V` containing a strictly positive real vector `y` gives every nonempty subset
positive matroid rank (`1 ≤ matroidRank V F`). -/
theorem one_le_matroidRank_of_pos_real_mem {n : ℕ} (V : Submodule ℝ (Fin n → ℝ))
    {y : Fin n → ℝ} (hy_pos : ∀ i, 0 < y i) (hyV : y ∈ V)
    {F : Finset (Fin n)} (hF : F.Nonempty) :
    1 ≤ matroidRank V F := by
  rcases hF with ⟨i, hi⟩
  have hne : restrictToF F y ≠ 0 := by
    intro h0
    have hi0 := congrFun h0 ⟨i, hi⟩
    simp only [restrictToF, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hi0
    linarith [hy_pos i]
  have hnt : Nontrivial (V.map (restrictToF F)) :=
    ⟨⟨⟨restrictToF F y, Submodule.mem_map_of_mem hyV⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

/-- **R++ + `RppAllOK` + Edmonds Independence-Polytope Bridge (`flagMargin_indep_polytope_of_rppAllOK`):**
When `0 < M`, `dim V = j + 1`, `M_scale • u ∈ V` (`0 < u_i ≤ 1`, `0 < M_scale`), `S = coloopSet V`
has `S.card ≤ j`, every nonempty `F ⊆ Sᶜ` has `ρmin ≤ matroidRank V F`, and `RppAllOK ρmin n j s a M`
holds, `flagMargin` belongs to the independence polytope of `matroidRank V` and hence is dominated
coordinatewise by some `ℓ' ∈ convexHull ℝ (matroidBases V)`. -/
theorem flagMargin_indep_polytope_of_rppAllOK {n j ρmin a M : ℕ} (hn : 1 ≤ n)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {M_scale : ℝ} (hM_scale : 0 < M_scale)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (M_scale • u) ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hsj : (coloopSet V).card ≤ j)
    (hmin_rk : ∀ F ⊆ (coloopSet V)ᶜ, F.Nonempty → ρmin ≤ matroidRank V F)
    (hok : RppAllOK ρmin n j (coloopSet V).card a M) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
    let L := V ⊓ wOrthogonal q (M_scale • u)
    let S := coloopSet V
    let g := ((Budget.gq n : ℚ) : ℝ)
    let R_δ := ((Budget.Rq n j a : ℚ) : ℝ)
    ∃ ℓ' ∈ convexHull ℝ (matroidBases V),
      ∀ i : Fin n, flagMargin q hq L S g R_δ i ≤ ℓ' i := by
  intro q hq L S g R_δ
  rcases hok with ⟨hM, hden, hinter, hedge, _⟩
  have hRq_nonneg_q : 0 ≤ Budget.Rq n j a := Budget.Rq_nonneg hden
  have hRq_nonneg : 0 ≤ R_δ := by
    dsimp only [R_δ]
    exact_mod_cast hRq_nonneg_q
  have hg_nonneg : 0 ≤ g := by
    dsimp only [g, Budget.gq]
    positivity
  have hmu0 : M_scale • u ≠ 0 := by
    intro h0
    have hi0 := congrFun h0 ⟨0, hn⟩
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi0
    rcases hi0 with hM0 | hu0
    · exact hM_scale.ne' hM0
    · exact (hu ⟨0, hn⟩).1.ne' hu0
  have hL_dim : Module.finrank ℝ L ≤ j :=
    finrank_inf_wOrthogonal_le q hq V hvV hmu0 hV_dim
  have hj_le_n : j + 2 ≤ n := by
    unfold Budget.den at hden
    have ha0 : (0 : ℚ) ≤ (a : ℚ) / 8 := by positivity
    have hqn : ((j + 1 : ℕ) : ℚ) < (n : ℚ) := by push_cast; linarith
    have hjn : j + 1 < n := Nat.cast_lt.mp hqn
    omega
  refine indep_polytope_le_convex_bases V (flagMargin q hq L S g R_δ)
    (fun k => flagMargin_nonneg q hq L S hg_nonneg hRq_nonneg k) ?_
  intro E
  set F : Finset (Fin n) := E \ S
  set ρ : ℕ := matroidRank V F
  have hFE : F ⊆ Sᶜ := fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
  have hrank_E : matroidRank V E = (E ∩ S).card + ρ := matroidRank_union_coloops V E
  have hcr := matroidRank_compl_coloops V
  have hcompl_rk : matroidRank V Sᶜ = j - S.card + 1 := by
    dsimp only [S] at *
    rw [hV_dim] at hcr
    omega
  have hρ_le : ρ ≤ j - S.card + 1 := by
    rw [← hcompl_rk]
    exact matroidRank_mono V hFE
  by_cases hFne : F.Nonempty
  · have hF_pos : 1 ≤ F.card := hFne.card_pos
    have hw_F : withinRppQ n j (Budget.gq n) (Budget.Rq n j a) F.card ρ M = true := by
      rcases lt_or_eq_of_le hρ_le with hlt | heq
      · have ht7 := subspace_proper_flat_card_le V hV_dim rfl hsj hFE rfl hlt
        exact hinter ρ (Finset.mem_Icc.mpr ⟨hmin_rk F hFE hFne, hlt.le⟩)
          F.card (Finset.mem_Icc.mpr ⟨hF_pos, ht7.2⟩)
      · have hcard_le : F.card ≤ n - S.card := by
          calc
            F.card ≤ Sᶜ.card := Finset.card_le_card hFE
            _ = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
        rcases eq_or_lt_of_le hcard_le with hcard_eq | hcard_lt
        · rw [heq, hcard_eq]
          exact hedge
        · have hcard_sub : F.card ≤ n - j - 2 + ρ := by
            rw [heq]
            omega
          exact hinter ρ (Finset.mem_Icc.mpr ⟨hmin_rk F hFE hFne, heq.le⟩)
            F.card (Finset.mem_Icc.mpr ⟨hF_pos, hcard_sub⟩)
    have hsum_le := margin_with_coloops_sum_le_of_withinRppQ hM u hu hM_scale V hvV hL_dim S E
      (le_of_eq rfl) hRq_nonneg_q hw_F
    have hsum_le' :
        ∑ k ∈ E, flagMargin q hq L S g R_δ k ≤ (((E ∩ S).card + ρ : ℕ) : ℝ) := hsum_le
    rwa [← hrank_E] at hsum_le'
  · have hF_empty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFne
    have hES_eq : E ∩ S = E := by
      ext k
      simp only [Finset.mem_inter, and_iff_left_iff_imp]
      intro hkE
      by_contra hkS
      have hkF : k ∈ F := Finset.mem_sdiff.mpr ⟨hkE, hkS⟩
      rw [hF_empty] at hkF
      exact Finset.notMem_empty k hkF
    have hρ0 : ρ = 0 := by
      change matroidRank V F = 0
      rw [hF_empty]
      exact matroidRank_empty V
    have hcongr : ∀ k ∈ E, flagMargin q hq L S g R_δ k = 1 := by
      intro k hkE
      have hkS : k ∈ S := (Finset.mem_inter.mp (hES_eq.symm ▸ hkE)).2
      unfold flagMargin
      simp [hkS]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one,
      hrank_E, hES_eq, hρ0, add_zero]

/-- Specialization of `flagMargin_indep_polytope_of_rppAllOK` for `ρmin = 1`. -/
theorem flagMargin_indep_polytope_of_rppAllOK_one {n j a M : ℕ} (hn : 1 ≤ n)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {M_scale : ℝ} (hM_scale : 0 < M_scale)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (M_scale • u) ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hsj : (coloopSet V).card ≤ j)
    (hok : RppAllOK 1 n j (coloopSet V).card a M) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
    let L := V ⊓ wOrthogonal q (M_scale • u)
    let S := coloopSet V
    let g := ((Budget.gq n : ℚ) : ℝ)
    let R_δ := ((Budget.Rq n j a : ℚ) : ℝ)
    ∃ ℓ' ∈ convexHull ℝ (matroidBases V),
      ∀ i : Fin n, flagMargin q hq L S g R_δ i ≤ ℓ' i :=
  flagMargin_indep_polytope_of_rppAllOK hn u hu hM_scale V hvV hV_dim hsj
    (fun _ _ hF => one_le_matroidRank_of_pos_real_mem V
      (fun i => mul_pos hM_scale (hu i).1) hvV hF)
    hok

/-- Natural-speed wrapper for `flagMargin_indep_polytope_of_rppAllOK`: given `v : Fin n → ℕ`
with `∀ i, 0 < v i` and `(fun i => (v i : ℝ)) ∈ V`, normalizes by `M_scale = max_i v_i`. -/
theorem flagMargin_indep_polytope_of_rppAllOK_speeds {n j ρmin a M : ℕ} (hn : 1 ≤ n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun i => (v i : ℝ)) ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hsj : (coloopSet V).card ≤ j)
    (hmin_rk : ∀ F ⊆ (coloopSet V)ᶜ, F.Nonempty → ρmin ≤ matroidRank V F)
    (hok : RppAllOK ρmin n j (coloopSet V).card a M) :
    let M_scale : ℝ := ((Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ v : ℕ) : ℝ)
    let u : Fin n → ℝ := fun i => (v i : ℝ) / M_scale
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i =>
      speedWeight_pos
        (div_pos (Nat.cast_pos.mpr (hv_pos i))
          (Nat.cast_pos.mpr (lt_of_lt_of_le (hv_pos ⟨0, hn⟩)
            (Finset.le_sup' v (Finset.mem_univ ⟨0, hn⟩)))))
        ((div_le_one (Nat.cast_pos.mpr (lt_of_lt_of_le (hv_pos ⟨0, hn⟩)
            (Finset.le_sup' v (Finset.mem_univ ⟨0, hn⟩))))).mpr
          (Nat.cast_le.mpr (Finset.le_sup' v (Finset.mem_univ i))))
    let L := V ⊓ wOrthogonal q (fun i => (v i : ℝ))
    let S := coloopSet V
    let g := ((Budget.gq n : ℚ) : ℝ)
    let R_δ := ((Budget.Rq n j a : ℚ) : ℝ)
    ∃ ℓ' ∈ convexHull ℝ (matroidBases V),
      ∀ i : Fin n, flagMargin q hq L S g R_δ i ≤ ℓ' i := by
  intro M_scale u q hq L S g R_δ
  have hM_nat_pos : 0 < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ v :=
    lt_of_lt_of_le (hv_pos ⟨0, hn⟩) (Finset.le_sup' v (Finset.mem_univ ⟨0, hn⟩))
  have hM_pos : 0 < M_scale := Nat.cast_pos.mpr hM_nat_pos
  have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv_pos i)) hM_pos,
     (div_le_one hM_pos).mpr (Nat.cast_le.mpr (Finset.le_sup' v (Finset.mem_univ i)))⟩
  have hsmul : M_scale • u = fun i => (v i : ℝ) := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, u]
    field_simp [hM_pos.ne']
  have hvV' : (M_scale • u) ∈ V := by rwa [hsmul]
  have hmain := flagMargin_indep_polytope_of_rppAllOK hn u hu hM_pos V hvV' hV_dim hsj hmin_rk hok
  rcases hmain with ⟨ℓ', hℓ'_mem, hℓ'_le⟩
  refine ⟨ℓ', hℓ'_mem, fun i => ?_⟩
  have hLeq : V ⊓ wOrthogonal q (M_scale • u) = L := by rw [hsmul]
  convert hℓ'_le i using 2
  · exact hLeq.symm

/-- Extract an explicit torus margin point `θ ∈ V` (at translate `x₀ = 0`) from
`TorusRpp.HasTorusMargins V (flagMargin q hq L S g R_δ)`. -/
theorem exists_margin_of_hasTorusMargins {n : ℕ} (V : Submodule ℝ (Fin n → ℝ))
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (L : Submodule ℝ (Fin n → ℝ))
    (S : Finset (Fin n)) (g R_δ : ℝ)
    (htorus : HasTorusMargins V (flagMargin q hq L S g R_δ)) :
    ∃ θ ∈ V,
      (∀ k ∉ S,
        g + R_δ * Real.sqrt (q k * leverageScore q hq L k) ≤ dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)) := by
  rcases htorus 0 with ⟨θ, hθV, z, hdist⟩
  refine ⟨θ, hθV, ?_, ?_⟩
  · intro k hkS
    have h := hdist k
    have hdist_eq : dist1 ((0 : Fin n → ℝ) k + θ k + (z k : ℝ)) = dist1 (θ k) := by
      simp only [Pi.zero_apply, zero_add]
      exact dist1_add_int (θ k) (z k)
    rw [hdist_eq] at h
    unfold flagMargin at h
    simp only [hkS, ↓reduceIte] at h
    linarith
  · intro k hkS
    have h := hdist k
    have hdist_eq : dist1 ((0 : Fin n → ℝ) k + θ k + (z k : ℝ)) = dist1 (θ k) := by
      simp only [Pi.zero_apply, zero_add]
      exact dist1_add_int (θ k) (z k)
    rw [hdist_eq] at h
    unfold flagMargin at h
    simp only [hkS, ↓reduceIte] at h
    linarith

/-- **Nearest-plane `RppAllOK` → `Staged.flagFdelta` (Explicit Margin Form):**
R++ counterpart of `TorusRpp.theorem_G_T1_flagFdelta_lt_of_gs`. -/
theorem theorem_G_T1_flagFdelta_lt_of_rppAllOK_margin {n j : ℕ} (hn : 1 ≤ n) {v : Fin n → ℕ}
    (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (z : Fin j → (Fin n → ℤ))
    (V : Submodule ℝ (Fin n → ℝ))
    (hV : V = Submodule.span ℝ
      (insert (fun k => (v k : ℝ)) (Set.range fun i : Fin j => fun k => (z i k : ℝ))))
    (bStar : Fin j → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin j⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff q (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ
          ((fun i => wProjOff q (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) ''
            {i : Fin j | i < k}))
    (S : Finset (Fin n))
    {ρmin a M : ℕ} (hok : RppAllOK ρmin n j S.card a M)
    (hmargin : ∃ θ ∈ V,
      (∀ k ∉ S,
        1 / ((n : ℝ) + 1) +
          ((Budget.Rq n j a : ℚ) : ℝ) *
            Real.sqrt (q k * leverageScore q hq
              (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k))) :
    ((Staged.flagFdelta n j a : ℚ) : ℝ) < ∑ i : Fin j, wNormSq q (bStar i) := by
  rcases hok with ⟨_, hden, _, _, hcol⟩
  have hRq_nonneg : (0 : ℝ) ≤ ((Budget.Rq n j a : ℚ) : ℝ) := by
    exact_mod_cast Budget.Rq_nonneg hden
  have hRq_eq :
      ((Budget.Rq n j a : ℚ) : ℝ) =
        ((Budget.deltaq n j a : ℚ) : ℝ) - 1 / ((n : ℝ) + 1) := by
    unfold Budget.Rq Budget.gq
    push_cast
    ring
  have hgq_eq : ((Budget.gq n : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by
    unfold Budget.gq
    push_cast
    ring
  have hgδ : 1 / ((n : ℝ) + 1) ≤ ((Budget.deltaq n j a : ℚ) : ℝ) := by linarith
  rw [flagFdelta_cast_eq_budget]
  refine theorem_G_T1_tSum_gt_of_gs hv q hq hq2 z V hV bStar horth hgs S hgδ
    ?_ ?_
  · rwa [← hRq_eq]
  · intro hSne
    have hcard : 1 ≤ S.card := Finset.one_le_card.mpr hSne
    have hcoloop := (Budget.sqrt2_iff _ _ hRq_nonneg (Budget.half_sub_gq_nonneg hn)).mpr (by
      simpa using (Rat.cast_le (K := ℝ)).mpr (hcol hcard))
    rwa [hRq_eq, hgq_eq] at hcoloop

/-- **Nearest-plane `RppAllOK` + `HasTorusMargins` → `Staged.flagFdelta`:**
Discharges `hmargin` automatically from `HasTorusMargins V (flagMargin ...)` (matching
`TorusRpp.theorem_G_T3w_of_L3_plus`). -/
theorem theorem_G_T1_flagFdelta_lt_of_rppAllOK {n j : ℕ} (hn : 1 ≤ n) {v : Fin n → ℕ}
    (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (z : Fin j → (Fin n → ℤ))
    (V : Submodule ℝ (Fin n → ℝ))
    (hV : V = Submodule.span ℝ
      (insert (fun k => (v k : ℝ)) (Set.range fun i : Fin j => fun k => (z i k : ℝ))))
    (bStar : Fin j → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin j⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff q (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ
          ((fun i => wProjOff q (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) ''
            {i : Fin j | i < k}))
    (S : Finset (Fin n))
    {ρmin a M : ℕ} (hok : RppAllOK ρmin n j S.card a M)
    (htorus : HasTorusMargins V
      (flagMargin q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) S
        (1 / ((n : ℝ) + 1)) ((Budget.Rq n j a : ℚ) : ℝ))) :
    ((Staged.flagFdelta n j a : ℚ) : ℝ) < ∑ i : Fin j, wNormSq q (bStar i) :=
  theorem_G_T1_flagFdelta_lt_of_rppAllOK_margin hn hv q hq hq2 z V hV bStar horth hgs S hok
    (exists_margin_of_hasTorusMargins V q hq _ S _ _ htorus)

/-- **Unconditional Matroid-Base Discharge (`theorem_G_T1_flagFdelta_lt_of_rppAllOK_of_base`):**
When `flagMargin` is dominated by a single `{0, 1}` matroid base `b ∈ matroidBases V`, Lemma W+
(`TorusRpp.hasTorusMargins_of_matroid_base`) discharges `HasTorusMargins` unconditionally. -/
theorem theorem_G_T1_flagFdelta_lt_of_rppAllOK_of_base {n j : ℕ} (hn : 1 ≤ n) {v : Fin n → ℕ}
    (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (z : Fin j → (Fin n → ℤ))
    (V : Submodule ℝ (Fin n → ℝ))
    (hV : V = Submodule.span ℝ
      (insert (fun k => (v k : ℝ)) (Set.range fun i : Fin j => fun k => (z i k : ℝ))))
    (bStar : Fin j → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin j⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff q (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ
          ((fun i => wProjOff q (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) ''
            {i : Fin j | i < k}))
    (S : Finset (Fin n))
    {ρmin a M : ℕ} (hok : RppAllOK ρmin n j S.card a M)
    {b : Fin n → ℝ} (hb : b ∈ matroidBases V)
    (hdom : ∀ k : Fin n,
      flagMargin q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) S
        (1 / ((n : ℝ) + 1)) ((Budget.Rq n j a : ℚ) : ℝ) k ≤ b k) :
    ((Staged.flagFdelta n j a : ℚ) : ℝ) < ∑ i : Fin j, wNormSq q (bStar i) :=
  theorem_G_T1_flagFdelta_lt_of_rppAllOK hn hv q hq hq2 z V hV bStar horth hgs S hok
    ((hasTorusMargins_of_matroid_base V hb).mono hdom)

/-- **Full Polytope + Lemma W+ Bridge (`theorem_G_T1_flagFdelta_lt_of_rppAllOK_of_convex`):**
Combines `flagMargin_indep_polytope_of_rppAllOK_speeds` with Lemma W+ over `convexHull ℝ (matroidBases V)`
and `RppAllOK` to prove `((Staged.flagFdelta n j a : ℚ) : ℝ) < ∑ i, wNormSq q (bStar i)`. -/
theorem theorem_G_T1_flagFdelta_lt_of_rppAllOK_of_convex {n j ρmin a M : ℕ} (hn : 1 ≤ n)
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (z : Fin j → (Fin n → ℤ))
    (V : Submodule ℝ (Fin n → ℝ))
    (hV : V = Submodule.span ℝ
      (insert (fun k => (v k : ℝ)) (Set.range fun i : Fin j => fun k => (z i k : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hsj : (coloopSet V).card ≤ j)
    (hmin_rk : ∀ F ⊆ (coloopSet V)ᶜ, F.Nonempty → ρmin ≤ matroidRank V F)
    (hok : RppAllOK ρmin n j (coloopSet V).card a M)
    (hWplus : ∀ ℓ ∈ convexHull ℝ (matroidBases V), HasTorusMargins V ℓ)
    (bStar : Fin j → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin j⦄, i < k →
      let M_scale : ℝ := ((Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ v : ℕ) : ℝ)
      let q : Fin n → ℝ := fun m => speedWeight ((v m : ℝ) / M_scale)
      wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      let M_scale : ℝ := ((Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ v : ℕ) : ℝ)
      let q : Fin n → ℝ := fun m => speedWeight ((v m : ℝ) / M_scale)
      wProjOff q (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ
          ((fun i => wProjOff q (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) ''
            {i : Fin j | i < k})) :
    let M_scale : ℝ := ((Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ v : ℕ) : ℝ)
    let q : Fin n → ℝ := fun m => speedWeight ((v m : ℝ) / M_scale)
    ((Staged.flagFdelta n j a : ℚ) : ℝ) < ∑ i : Fin j, wNormSq q (bStar i) := by
  intro M_scale q
  have hM_pos : 0 < M_scale :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (hv.1 ⟨0, hn⟩) (Finset.le_sup' v (Finset.mem_univ ⟨0, hn⟩)))
  have hq : ∀ m, 0 < q m := fun m =>
    speedWeight_pos
      (div_pos (Nat.cast_pos.mpr (hv.1 m)) hM_pos)
      ((div_le_one hM_pos).mpr (Nat.cast_le.mpr (Finset.le_sup' v (Finset.mem_univ m))))
  have hq2 : ∀ m, q m ≤ 2 := fun m =>
    speedWeight_le_two
      (div_pos (Nat.cast_pos.mpr (hv.1 m)) hM_pos)
      ((div_le_one hM_pos).mpr (Nat.cast_le.mpr (Finset.le_sup' v (Finset.mem_univ m))))
  have hvV : (fun i => (v i : ℝ)) ∈ V := by
    rw [hV]
    exact Submodule.subset_span (Set.mem_insert _ _)
  rcases flagMargin_indep_polytope_of_rppAllOK_speeds hn hv.1 V hvV hV_dim hsj hmin_rk hok with
    ⟨ℓ', hℓ'_mem, hℓ'_dom⟩
  have htorus_ℓ' : HasTorusMargins V ℓ' := hWplus ℓ' hℓ'_mem
  have hgq_eq : ((Budget.gq n : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by
    unfold Budget.gq
    push_cast
    ring
  have htorus_margin :
      HasTorusMargins V
        (flagMargin q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) (coloopSet V)
          (1 / ((n : ℝ) + 1)) ((Budget.Rq n j a : ℚ) : ℝ)) := by
    refine htorus_ℓ'.mono (fun i => ?_)
    have h := hℓ'_dom i
    simpa only [hgq_eq] using h
  exact theorem_G_T1_flagFdelta_lt_of_rppAllOK hn hv q hq hq2 z V hV bStar horth hgs
    (coloopSet V) hok htorus_margin

end SoundnessBridges

/-! ## §3  Pure-`ℕ` Kernel Decision Equivalences & Table Soundness Helpers -/

section FastKernelDecision

/-! ### 3.1  `List.range` / `Finset.Icc` indexing helpers -/

private theorem ball_Icc_iff_range_asc {a b : ℕ} {P : ℕ → Prop} :
    (∀ x ∈ Finset.Icc a b, P x) ↔ ∀ i ∈ List.range (b + 1 - a), P (a + i) := by
  simp only [Finset.mem_Icc, List.mem_range]
  constructor
  · intro h i hi
    exact h (a + i) ⟨by omega, by omega⟩
  · intro h x hx
    have hxi := h (x - a) (by omega)
    have hax : a + (x - a) = x := by omega
    rwa [hax] at hxi

private theorem ball_Icc_iff_range_desc {a b : ℕ} {P : ℕ → Prop} :
    (∀ x ∈ Finset.Icc a b, P x) ↔ ∀ i ∈ List.range (b + 1 - a), P (b - i) := by
  simp only [Finset.mem_Icc, List.mem_range]
  constructor
  · intro h i hi
    exact h (b - i) ⟨by omega, by omega⟩
  · intro h x hx
    have hxi := h (b - x) (by omega)
    have hbx : b - (b - x) = x := by omega
    rwa [hbx] at hxi

private theorem ball_Icc_one_iff_range_asc {u : ℕ} {P : ℕ → Prop} :
    (∀ k ∈ Finset.Icc 1 u, P k) ↔ ∀ k0 ∈ List.range u, P (1 + k0) := by
  simpa using (ball_Icc_iff_range_asc (a := 1) (b := u) (P := P))

private theorem ball_Icc_one_iff_range_desc {u : ℕ} {P : ℕ → Prop} :
    (∀ k ∈ Finset.Icc 1 u, P k) ↔ ∀ k0 ∈ List.range u, P (u - k0) := by
  simpa using (ball_Icc_iff_range_desc (a := 1) (b := u) (P := P))

/-! ### 3.2  Rational denominator / `Rq` natural identities -/

theorem den_gt_two_iff (n j a : ℕ) :
    2 < Budget.den n j a ↔ 8 * j + a + 16 < 8 * (n + 1) := by
  unfold Budget.den
  constructor
  · intro h
    have hq : ((8 * j + a + 16 : ℕ) : ℚ) < ((8 * (n + 1) : ℕ) : ℚ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hq
  · intro h
    have hq : ((8 * j + a + 16 : ℕ) : ℚ) < ((8 * (n + 1) : ℕ) : ℚ) := Nat.cast_lt.mpr h
    push_cast at hq
    linarith

private theorem den_eq_of_gt_two {n j a : ℕ} (h : 8 * j + a + 16 < 8 * (n + 1)) :
    Budget.den n j a = ((8 * (n + 1) - (8 * j + a) : ℕ) : ℚ) / 8 := by
  have hle : 8 * j + a ≤ 8 * (n + 1) := by omega
  unfold Budget.den
  rw [Nat.cast_sub hle]
  push_cast
  ring

private theorem Rq_eq_of_gt_two {n j a : ℕ} (h : 8 * j + a + 16 < 8 * (n + 1)) :
    Budget.Rq n j a =
      ((8 * j + a : ℕ) : ℚ) /
        (((n + 1 : ℕ) : ℚ) * ((8 * (n + 1) - (8 * j + a) : ℕ) : ℚ)) := by
  have hle : 8 * j + a ≤ 8 * (n + 1) := by omega
  have hd8_pos : (0 : ℚ) < ((8 * (n + 1) - (8 * j + a) : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < 8 * (n + 1) - (8 * j + a))
  have hn1_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos n
  unfold Budget.Rq Budget.deltaq Budget.gq
  rw [den_eq_of_gt_two h]
  have hd_cast : ((8 * (n + 1) - (8 * j + a) : ℕ) : ℚ) =
      8 * ((n + 1 : ℕ) : ℚ) - ((8 * j + a : ℕ) : ℚ) := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  field_simp [hd8_pos.ne', hn1_pos.ne']
  rw [hd_cast]
  push_cast
  ring

private theorem coloop_iff_nat {n j a : ℕ} (h : 8 * j + a + 16 < 8 * (n + 1)) :
    2 * Budget.Rq n j a ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2 ↔
      8 * (8 * j + a) ^ 2 ≤ (n - 1) ^ 2 * (8 * (n + 1) - (8 * j + a)) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  set d8 : ℕ := 8 * (n + 1) - (8 * j + a)
  have hd8_pos : (0 : ℚ) < (d8 : ℚ) := by exact_mod_cast (by omega : 0 < d8)
  have hn1_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos n
  have hden_pos : (0 : ℚ) < 4 * ((n + 1 : ℕ) : ℚ) ^ 2 * (d8 : ℚ) ^ 2 := by positivity
  have hhalf_sub : 1 / 2 - Budget.gq n = ((n - 1 : ℕ) : ℚ) / (2 * ((n + 1 : ℕ) : ℚ)) := by
    unfold Budget.gq
    rw [Nat.cast_sub hn1]
    field_simp [hn1_pos.ne']
    push_cast
    ring
  rw [Rq_eq_of_gt_two h, hhalf_sub]
  change 2 * (((8 * j + a : ℕ) : ℚ) / (((n + 1 : ℕ) : ℚ) * (d8 : ℚ))) ^ 2 ≤
      (((n - 1 : ℕ) : ℚ) / (2 * ((n + 1 : ℕ) : ℚ))) ^ 2 ↔ _
  have h1 :
      2 * (((8 * j + a : ℕ) : ℚ) / (((n + 1 : ℕ) : ℚ) * (d8 : ℚ))) ^ 2 =
        ((8 * (8 * j + a) ^ 2 : ℕ) : ℚ) / (4 * ((n + 1 : ℕ) : ℚ) ^ 2 * (d8 : ℚ) ^ 2) := by
    field_simp [hd8_pos.ne', hn1_pos.ne']
    push_cast; ring
  have h2 :
      (((n - 1 : ℕ) : ℚ) / (2 * ((n + 1 : ℕ) : ℚ))) ^ 2 =
        (((n - 1) ^ 2 * d8 ^ 2 : ℕ) : ℚ) / (4 * ((n + 1 : ℕ) : ℚ) ^ 2 * (d8 : ℚ) ^ 2) := by
    push_cast
    field_simp [hd8_pos.ne', hn1_pos.ne']
    norm_num
  rw [h1, h2, div_le_div_iff_of_pos_right hden_pos]
  exact Nat.cast_le

/-! ### 3.3  Pure-`ℕ` evaluator for `Budget.AllOK` -/

/-- Pure-`ℕ` evaluator for `Budget.withinQ (Budget.gq n) (Budget.Rq n j a) k ρ m` when
`8 * j + a + 16 < 8 * (n + 1)`. -/
def withinNat (n j a k ρ m : ℕ) : Bool :=
  let n1 := n + 1
  if ρ * n1 < 2 * k then false
  else
    let d8 := 8 * n1 - (8 * j + a)
    let rNum := 8 * j + a
    decide (8 * rNum ^ 2 * k * m ≤ (ρ * n1 - 2 * k) ^ 2 * d8 ^ 2)

theorem withinQ_eq_withinNat {n j a : ℕ} (h : 8 * j + a + 16 < 8 * (n + 1)) (k ρ m : ℕ) :
    Budget.withinQ (Budget.gq n) (Budget.Rq n j a) k ρ m ↔ withinNat n j a k ρ m = true := by
  unfold Budget.withinQ withinNat
  dsimp only
  set d8 : ℕ := 8 * (n + 1) - (8 * j + a)
  have hd8_pos : (0 : ℚ) < (d8 : ℚ) := by exact_mod_cast (by omega : 0 < d8)
  have hn1_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos n
  have hcond1 :
      (2 * Budget.gq n * (k : ℚ) ≤ (ρ : ℚ)) ↔ 2 * k ≤ ρ * (n + 1) := by
    unfold Budget.gq
    have h1 : 2 * (1 / ((n : ℚ) + 1)) * (k : ℚ) = ((2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ) := by
      push_cast; ring
    have h2 : (ρ : ℚ) = ((ρ * (n + 1) : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ) := by
      push_cast; field_simp [hn1_pos.ne']
    rw [h1, h2, div_le_div_iff_of_pos_right hn1_pos]
    exact Nat.cast_le
  split_ifs with hlt
  · constructor
    · intro ⟨h2k, _⟩
      have h2k' := hcond1.mp h2k
      omega
    · intro hf
      simp at hf
  · have hk_le : 2 * k ≤ ρ * (n + 1) := Nat.le_of_not_lt hlt
    rw [decide_eq_true_eq]
    have hcond1_true : 2 * Budget.gq n * (k : ℚ) ≤ (ρ : ℚ) := hcond1.mpr hk_le
    simp only [hcond1_true, true_and]
    have hden_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) ^ 2 * (d8 : ℚ) ^ 2 := by positivity
    have hsub : (ρ : ℚ) - 2 * Budget.gq n * (k : ℚ) =
        ((ρ * (n + 1) - 2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ) := by
      unfold Budget.gq
      rw [Nat.cast_sub hk_le]
      field_simp [hn1_pos.ne']
      push_cast; ring
    rw [Rq_eq_of_gt_two h, hsub]
    have h1 :
        8 * (((8 * j + a : ℕ) : ℚ) / (((n + 1 : ℕ) : ℚ) * (d8 : ℚ))) ^ 2 * (k : ℚ) * (m : ℚ) =
          ((8 * (8 * j + a) ^ 2 * k * m : ℕ) : ℚ) / (((n + 1 : ℕ) : ℚ) ^ 2 * (d8 : ℚ) ^ 2) := by
      field_simp [hn1_pos.ne', hd8_pos.ne']
      push_cast; ring
    have h2 :
        (((ρ * (n + 1) - 2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ)) ^ 2 =
          (((ρ * (n + 1) - 2 * k) ^ 2 * d8 ^ 2 : ℕ) : ℚ) /
            (((n + 1 : ℕ) : ℚ) ^ 2 * (d8 : ℚ) ^ 2) := by
      push_cast; field_simp [hn1_pos.ne', hd8_pos.ne']
    change 8 * (((8 * j + a : ℕ) : ℚ) / (((n + 1 : ℕ) : ℚ) * (d8 : ℚ))) ^ 2 * (k : ℚ) * (m : ℚ) ≤
        (((ρ * (n + 1) - 2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ)) ^ 2 ↔ _
    rw [h1, h2, div_le_div_iff_of_pos_right hden_pos]
    exact Nat.cast_le

/-- Pure-`ℕ` evaluator for `Budget.AllOK`. -/
def allOKNat (ρmin n j s a : ℕ) : Bool :=
  let n1 := n + 1
  if 8 * n1 ≤ 8 * j + a + 16 then false
  else
    let d8 := 8 * n1 - (8 * j + a)
    ((List.range (j - s + 2 - ρmin)).all fun i =>
      let ρ := ρmin + i
      (List.range (n - j - 2 + ρ)).all fun k0 =>
        withinNat n j a (1 + k0) ρ (min ρ j)) &&
    withinNat n j a (n - s) (j - s + 1) (min (j - s + 1) j) &&
    (s == 0 || decide (8 * (8 * j + a) ^ 2 ≤ (n - 1) ^ 2 * d8 ^ 2))

def allOKMinRhoHint (ρmin n j s a : ℕ) : Bool :=
  if ρmin ≤ j - s + 1 then
    let kmax0 := n - j - 2 + ρmin
    (List.range kmax0).all fun k0 => withinNat n j a (kmax0 - k0) ρmin (min ρmin j)
  else true

/-- Fast-fail pure-`ℕ` evaluator for `¬ Budget.AllOK`. -/
def allOKNatMaxCheck (ρmin n j s a : ℕ) : Bool :=
  let n1 := n + 1
  if 8 * n1 ≤ 8 * j + a + 16 then false
  else
    let d8 := 8 * n1 - (8 * j + a)
    (s == 0 || decide (8 * (8 * j + a) ^ 2 ≤ (n - 1) ^ 2 * d8 ^ 2)) &&
    withinNat n j a (n - s) (j - s + 1) (min (j - s + 1) j) &&
    allOKMinRhoHint ρmin n j s a &&
    ((List.range (j - s + 2 - ρmin)).all fun i =>
      let ρ := j - s + 1 - i
      let kmax := n - j - 2 + ρ
      (List.range kmax).all fun k0 =>
        withinNat n j a (kmax - k0) ρ (min ρ j))

theorem allOK_iff_allOKNat (ρmin n j s a : ℕ) :
    Budget.AllOK ρmin n j s a ↔ allOKNat ρmin n j s a = true := by
  unfold Budget.AllOK allOKNat
  dsimp only
  rw [den_gt_two_iff]
  split_ifs with hlt
  · constructor
    · intro ⟨hgt, _⟩; omega
    · intro hf; simp at hf
  · have hgt : 8 * j + a + 16 < 8 * (n + 1) := Nat.lt_of_not_le hlt
    simp only [hgt, true_and, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    have hloop :
        (∀ ρ ∈ Finset.Icc ρmin (j - s + 1), ∀ k ∈ Finset.Icc 1 (n - j - 2 + ρ),
          Budget.withinQ (Budget.gq n) (Budget.Rq n j a) k ρ (min ρ j)) ↔
        (∀ i ∈ List.range (j - s + 2 - ρmin),
          ∀ k0 ∈ List.range (n - j - 2 + (ρmin + i)),
            withinNat n j a (1 + k0) (ρmin + i) (min (ρmin + i) j) = true) := by
      have h1 : (j - s + 1) + 1 - ρmin = j - s + 2 - ρmin := by omega
      rw [ball_Icc_iff_range_asc, h1]
      refine forall₂_congr fun i _ => ?_
      rw [ball_Icc_one_iff_range_asc]
      refine forall₂_congr fun k0 _ => ?_
      exact withinQ_eq_withinNat hgt _ _ _
    have hedge :
        Budget.withinQ (Budget.gq n) (Budget.Rq n j a) (n - s) (j - s + 1) (min (j - s + 1) j) ↔
          withinNat n j a (n - s) (j - s + 1) (min (j - s + 1) j) = true :=
      withinQ_eq_withinNat hgt _ _ _
    have hcol :
        (1 ≤ s → 2 * Budget.Rq n j a ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2) ↔
          (s = 0 ∨ 8 * (8 * j + a) ^ 2 ≤ (n - 1) ^ 2 * (8 * (n + 1) - (8 * j + a)) ^ 2) := by
      rw [coloop_iff_nat hgt]
      constructor
      · intro h
        by_cases hs : s = 0
        · exact Or.inl hs
        · exact Or.inr (h (Nat.one_le_iff_ne_zero.mpr hs))
      · rintro (rfl | h) hs
        · omega
        · exact h
    rw [hloop, hedge, hcol, and_assoc]

theorem allOK_iff_allOKNatMaxCheck (ρmin n j s a : ℕ) :
    Budget.AllOK ρmin n j s a ↔ allOKNatMaxCheck ρmin n j s a = true := by
  unfold Budget.AllOK allOKNatMaxCheck
  dsimp only
  rw [den_gt_two_iff]
  split_ifs with hlt
  · constructor
    · intro ⟨hgt, _⟩; omega
    · intro hf; simp at hf
  · have hgt : 8 * j + a + 16 < 8 * (n + 1) := Nat.lt_of_not_le hlt
    simp only [hgt, true_and, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    have hloop :
        (∀ ρ ∈ Finset.Icc ρmin (j - s + 1), ∀ k ∈ Finset.Icc 1 (n - j - 2 + ρ),
          Budget.withinQ (Budget.gq n) (Budget.Rq n j a) k ρ (min ρ j)) ↔
        (∀ i ∈ List.range (j - s + 2 - ρmin),
          ∀ k0 ∈ List.range (n - j - 2 + (j - s + 1 - i)),
            withinNat n j a (n - j - 2 + (j - s + 1 - i) - k0) (j - s + 1 - i)
              (min (j - s + 1 - i) j) = true) := by
      have h1 : (j - s + 1) + 1 - ρmin = j - s + 2 - ρmin := by omega
      rw [ball_Icc_iff_range_desc, h1]
      refine forall₂_congr fun i _ => ?_
      rw [ball_Icc_one_iff_range_desc]
      refine forall₂_congr fun k0 _ => ?_
      exact withinQ_eq_withinNat hgt _ _ _
    have hedge :
        Budget.withinQ (Budget.gq n) (Budget.Rq n j a) (n - s) (j - s + 1) (min (j - s + 1) j) ↔
          withinNat n j a (n - s) (j - s + 1) (min (j - s + 1) j) = true :=
      withinQ_eq_withinNat hgt _ _ _
    have hcol :
        (1 ≤ s → 2 * Budget.Rq n j a ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2) ↔
          (s = 0 ∨ 8 * (8 * j + a) ^ 2 ≤ (n - 1) ^ 2 * (8 * (n + 1) - (8 * j + a)) ^ 2) := by
      rw [coloop_iff_nat hgt]
      constructor
      · intro h
        by_cases hs : s = 0
        · exact Or.inl hs
        · exact Or.inr (h (Nat.one_le_iff_ne_zero.mpr hs))
      · rintro (rfl | h) hs
        · omega
        · exact h
    rw [hloop, hedge, hcol]
    constructor
    · rintro ⟨hL, hE, hC⟩
      refine ⟨⟨⟨hC, hE⟩, ?_⟩, hL⟩
      unfold allOKMinRhoHint
      split_ifs with hρmin
      · rw [List.all_eq_true]
        intro k0 hk0
        have hi_mem : j - s + 1 - ρmin ∈ List.range (j - s + 2 - ρmin) := by
          rw [List.mem_range]; omega
        have hsub : j - s + 1 - (j - s + 1 - ρmin) = ρmin := by omega
        have hL' := hL (j - s + 1 - ρmin) hi_mem k0 (by rwa [hsub])
        simpa only [hsub] using hL'
      · rfl
    · rintro ⟨⟨⟨hC, hE⟩, _⟩, hL⟩
      exact ⟨hL, hE, hC⟩

/-- `(s, a)`-compressed pure-`ℕ` checker for `Budget.AllOK` pass lists. -/
def allOKPassTableFast (ρmin : ℕ) :
    Option (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | none, (n, j, s, a) :: rest =>
    allOKNat ρmin n j s a && allOKPassTableFast ρmin (some (n, j, s, a)) rest
  | some (pn, pj, ps, pa), (n, j, s, a) :: rest =>
    if n == pn && j == pj && ps ≤ s && a ≤ pa then
      let n1 := n + 1
      let d8 := 8 * n1 - (8 * j + a)
      withinNat n j a (n - s) (j - s + 1) (min (j - s + 1) j) &&
      (s == 0 || decide (8 * (8 * j + a) ^ 2 ≤ (n - 1) ^ 2 * d8 ^ 2)) &&
      allOKPassTableFast ρmin (some (pn, pj, ps, pa)) rest
    else
      allOKNat ρmin n j s a && allOKPassTableFast ρmin (some (n, j, s, a)) rest

private theorem allOKPassTableFast_sound_aux (ρmin : ℕ) :
    ∀ (prev : Option (ℕ × ℕ × ℕ × ℕ)) (l : List (ℕ × ℕ × ℕ × ℕ)),
      (∀ p, prev = some p → Budget.AllOK ρmin p.1 p.2.1 p.2.2.1 p.2.2.2) →
      allOKPassTableFast ρmin prev l = true →
      ∀ e ∈ l, Budget.AllOK ρmin e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro prev l
  induction l generalizing prev with
  | nil =>
    intro _ _ e he
    cases he
  | cons hd tl ih =>
    rcases hd with ⟨n, j, s, a⟩
    intro hprev hfast e he
    rcases prev with _ | ⟨pn, pj, ps, pa⟩
    · simp only [allOKPassTableFast, Bool.and_eq_true] at hfast
      have hhd : Budget.AllOK ρmin n j s a := (allOK_iff_allOKNat ρmin n j s a).mpr hfast.1
      have htl := ih (some (n, j, s, a)) (fun p hp => by cases hp; exact hhd) hfast.2
      rcases List.mem_cons.mp he with rfl | hmem
      · exact hhd
      · exact htl e hmem
    · dsimp only [allOKPassTableFast] at hfast
      split_ifs at hfast with hcond
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond hfast
        rcases hcond with ⟨⟨⟨rfl, rfl⟩, hps⟩, hpa⟩
        have hprev_ok := hprev (n, j, ps, pa) rfl
        have hgt : 8 * j + a + 16 < 8 * (n + 1) := by
          have hden_pa : 8 * j + pa + 16 < 8 * (n + 1) := (den_gt_two_iff n j pa).mp hprev_ok.1
          omega
        have hedge :
            Budget.withinQ (Budget.gq n) (Budget.Rq n j a) (n - s) (j - s + 1)
              (min (j - s + 1) j) :=
          (withinQ_eq_withinNat hgt _ _ _).mpr hfast.1.1
        have hcol : 1 ≤ s → 2 * Budget.Rq n j a ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2 := by
          intro hs
          rw [coloop_iff_nat hgt]
          have h1 := hfast.1.2
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
          rcases h1 with rfl | hle
          · omega
          · exact hle
        have hhd := allOK_mono_s_a hprev_ok hps hpa hedge hcol
        have htl := ih (some (n, j, ps, pa)) hprev hfast.2
        rcases List.mem_cons.mp he with rfl | hmem
        · exact hhd
        · exact htl e hmem
      · simp only [Bool.and_eq_true] at hfast
        have hhd : Budget.AllOK ρmin n j s a := (allOK_iff_allOKNat ρmin n j s a).mpr hfast.1
        have htl := ih (some (n, j, s, a)) (fun p hp => by cases hp; exact hhd) hfast.2
        rcases List.mem_cons.mp he with rfl | hmem
        · exact hhd
        · exact htl e hmem

theorem allOKPassTableFast_sound (ρmin : ℕ) (l : List (ℕ × ℕ × ℕ × ℕ))
    (h : allOKPassTableFast ρmin none l = true) :
    ∀ e ∈ l, Budget.AllOK ρmin e.1 e.2.1 e.2.2.1 e.2.2.2 :=
  allOKPassTableFast_sound_aux ρmin none l (fun _ hp => by cases hp) h

theorem allOK_max_sound (ρmin : ℕ) (l : List (ℕ × ℕ × ℕ × ℕ))
    (h : l.all (fun e => e.2.2.2 == 24 || !allOKNatMaxCheck ρmin e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1)) = true) :
    ∀ e ∈ l, e.2.2.2 = 24 ∨ ¬ Budget.AllOK ρmin e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  rw [List.all_eq_true] at h
  intro e he
  have h1 := h e he
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
  rcases h1 with h24 | hfalse
  · exact Or.inl h24
  · right
    rw [allOK_iff_allOKNatMaxCheck]
    simp [hfalse]

theorem allOK_none_sound (ρmin : ℕ) (l : List (ℕ × ℕ × ℕ))
    (h : l.all (fun e => !allOKNatMaxCheck ρmin e.1 e.2.1 e.2.2 0) = true) :
    ∀ e ∈ l, ¬ Budget.AllOK ρmin e.1 e.2.1 e.2.2 0 := by
  rw [List.all_eq_true] at h
  intro e he
  have h1 := h e he
  simp only [Bool.not_eq_true'] at h1
  rw [allOK_iff_allOKNatMaxCheck]
  simp [h1]

/-! ### 3.4  Pure-`ℕ` evaluator for `phiUpQ`, `rppRadQ`, `withinRppQ`, and `RppAllOK` -/

/-- Natural numerator of `speedWeightQ (m / M)` with denominator `M ^ 2`. -/
def swN (M m : ℕ) : ℕ := M ^ 2 + 2 * M * m - m ^ 2

/-- Natural numerator of `max 0 (phiCellQ n j k ρ M m)`. -/
def phiCellNum (n j k ρ M m : ℕ) : ℕ :=
  let swB := swN M (m + 1)
  if ρ ≤ j then
    let denG := 2 * k * m ^ 2 + (n - k) * swN M m
    k * swB * (ρ * denG - 2 * k * m ^ 2)
  else
    k * swB * j

/-- Natural denominator of `max 0 (phiCellQ n j k ρ M m)`. -/
def phiCellDen (n j k ρ M m : ℕ) : ℕ :=
  if ρ ≤ j then M ^ 2 * (2 * k * m ^ 2 + (n - k) * swN M m) else M ^ 2

/-- Pure-`ℕ` `(num, den)` representation of `phiUpQ n j k ρ M`. -/
def phiCellMax (n j k ρ M : ℕ) : ℕ × ℕ :=
  if n ≤ k then (2 * k * min ρ j, 1)
  else
    (List.range M).foldl (fun (acc : ℕ × ℕ) m =>
      let cn := phiCellNum n j k ρ M m
      let cd := phiCellDen n j k ρ M m
      if acc.1 * cd ≤ cn * acc.2 then (cn, cd) else acc) (0, 1)

/-- Pure-`ℕ` `(num, den)` representation of `rppRadQ n j k ρ M`. -/
def rppRadNat (n j k ρ M : ℕ) : ℕ × ℕ :=
  let p := phiCellMax n j k ρ M
  let old := 2 * k * min ρ j
  if old * p.2 ≤ p.1 then (old, 1) else p

private theorem swN_pos {M m : ℕ} (hM : 0 < M) (hm : m ≤ M) :
    0 < swN M m ∧ ((swN M m : ℕ) : ℚ) = (M : ℚ) ^ 2 + 2 * (M : ℚ) * (m : ℚ) - (m : ℚ) ^ 2 := by
  have hm2 : m ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hm 2
  have hM2 : 0 < M ^ 2 := pow_pos hM 2
  have hle : m ^ 2 ≤ M ^ 2 + 2 * M * m := le_trans hm2 (Nat.le_add_right _ _)
  have hlt : m ^ 2 < M ^ 2 + 2 * M * m := by
    by_cases hm0 : m = 0
    · subst hm0; simpa using hM2
    · have hpos : 0 < 2 * M * m := Nat.mul_pos (Nat.mul_pos (by omega) hM) (Nat.pos_of_ne_zero hm0)
      omega
  unfold swN
  refine ⟨Nat.sub_pos_of_lt hlt, ?_⟩
  rw [Nat.cast_sub hle]
  push_cast
  ring

private theorem speedWeightQ_div_eq {M m : ℕ} (hM : 0 < M) (hm : m ≤ M) :
    speedWeightQ ((m : ℚ) / (M : ℚ)) = ((swN M m : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
  have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  unfold speedWeightQ
  rw [(swN_pos hM hm).2]
  field_simp [hM_pos.ne']
  push_cast
  ring

private theorem rppGQ_div_eq {n k M m : ℕ} (hkn : k < n) (hM : 0 < M) (hm : m ≤ M) :
    0 < 2 * k * m ^ 2 + (n - k) * swN M m ∧
      2 * k * m ^ 2 < 2 * k * m ^ 2 + (n - k) * swN M m ∧
      rppGQ n k ((m : ℚ) / (M : ℚ)) =
        ((2 * k * m ^ 2 : ℕ) : ℚ) / ((2 * k * m ^ 2 + (n - k) * swN M m : ℕ) : ℚ) := by
  have hsw := swN_pos hM hm
  have hnk : 0 < n - k := by omega
  have hprod : 0 < (n - k) * swN M m := Nat.mul_pos hnk hsw.1
  have hden_pos : 0 < 2 * k * m ^ 2 + (n - k) * swN M m := by omega
  have hnum_lt : 2 * k * m ^ 2 < 2 * k * m ^ 2 + (n - k) * swN M m := by omega
  refine ⟨hden_pos, hnum_lt, ?_⟩
  have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have hden_q_pos : (0 : ℚ) < ((2 * k * m ^ 2 + (n - k) * swN M m : ℕ) : ℚ) :=
    Nat.cast_pos.mpr hden_pos
  unfold rppGQ
  rw [speedWeightQ_div_eq hM hm]
  have hnk_cast : (n : ℚ) - (k : ℚ) = ((n - k : ℕ) : ℚ) := (Nat.cast_sub hkn.le).symm
  rw [hnk_cast]
  have hden_eq :
      2 * (k : ℚ) * ((m : ℚ) / (M : ℚ)) ^ 2 +
          ((n - k : ℕ) : ℚ) * (((swN M m : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ)) =
        ((2 * k * m ^ 2 + (n - k) * swN M m : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
    push_cast
    field_simp [hM_pos.ne']
  rw [hden_eq]
  push_cast
  field_simp [hM_pos.ne', hden_q_pos.ne']

private theorem max_zero_phiCellQ_eq {n j k ρ M m : ℕ}
    (hkn : k < n) (hM : 0 < M) (hm : m < M) :
    0 < phiCellDen n j k ρ M m ∧
      max (0 : ℚ) (phiCellQ n j k ρ M m) =
        ((phiCellNum n j k ρ M m : ℕ) : ℚ) / ((phiCellDen n j k ρ M m : ℕ) : ℚ) := by
  have hm_le : m ≤ M := hm.le
  have hm1_le : m + 1 ≤ M := hm
  have hswB := swN_pos hM hm1_le
  have hg := rppGQ_div_eq hkn hM hm_le
  set denG : ℕ := 2 * k * m ^ 2 + (n - k) * swN M m
  have hdenG_pos : (0 : ℚ) < (denG : ℚ) := Nat.cast_pos.mpr hg.1
  have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have hg_lt_one : rppGQ n k ((m : ℚ) / (M : ℚ)) < 1 := by
    rw [hg.2.2, div_lt_one hdenG_pos]
    exact Nat.cast_lt.mpr hg.2.1
  have hg_nonneg : 0 ≤ rppGQ n k ((m : ℚ) / (M : ℚ)) := by
    rw [hg.2.2]
    positivity
  have hcell_rw :
      phiCellQ n j k ρ M m =
        (k : ℚ) * (((swN M (m + 1) : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ)) *
          min ((ρ : ℚ) - rppGQ n k ((m : ℚ) / (M : ℚ))) (j : ℚ) := by
    unfold phiCellQ
    dsimp only
    have hb_cast : (((m : ℚ) + 1) / (M : ℚ)) = (((m + 1 : ℕ) : ℚ) / (M : ℚ)) := by
      push_cast; rfl
    rw [hb_cast, speedWeightQ_div_eq hM hm1_le]
  unfold phiCellNum phiCellDen
  split_ifs with hρj
  · refine ⟨mul_pos (pow_pos hM 2) hg.1, ?_⟩
    by_cases hρ0 : ρ = 0
    · subst hρ0
      simp only [zero_mul, Nat.zero_sub, mul_zero, Nat.cast_zero, zero_div]
      have hmin_nonpos : min ((0 : ℚ) - rppGQ n k ((m : ℚ) / (M : ℚ))) (j : ℚ) ≤ 0 :=
        (min_le_left _ _).trans (by linarith)
      have hcell_nonpos : phiCellQ n j k 0 M m ≤ 0 := by
        rw [hcell_rw]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hmin_nonpos
      exact max_eq_left hcell_nonpos
    · have hρ1 : 1 ≤ ρ := Nat.one_le_iff_ne_zero.mpr hρ0
      have hsub_ge : 2 * k * m ^ 2 ≤ ρ * denG := by
        calc
          2 * k * m ^ 2 ≤ denG := hg.2.1.le
          _ = 1 * denG := (one_mul _).symm
          _ ≤ ρ * denG := Nat.mul_le_mul_right denG hρ1
      have hsub_eq :
          (ρ : ℚ) - rppGQ n k ((m : ℚ) / (M : ℚ)) =
            ((ρ * denG - 2 * k * m ^ 2 : ℕ) : ℚ) / (denG : ℚ) := by
        rw [hg.2.2, Nat.cast_sub hsub_ge]
        push_cast
        field_simp [hdenG_pos.ne']
      have hle_j : (ρ : ℚ) - rppGQ n k ((m : ℚ) / (M : ℚ)) ≤ (j : ℚ) := by
        have hρj_q : (ρ : ℚ) ≤ (j : ℚ) := Nat.cast_le.mpr hρj
        linarith
      rw [hcell_rw, min_eq_left hle_j, hsub_eq]
      have hnonneg :
          0 ≤ (k : ℚ) * (((swN M (m + 1) : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ)) *
            (((ρ * denG - 2 * k * m ^ 2 : ℕ) : ℚ) / (denG : ℚ)) := by positivity
      rw [max_eq_right hnonneg]
      have hden_prod :
          ((M ^ 2 * (2 * k * m ^ 2 + (n - k) * swN M m) : ℕ) : ℚ) =
            ((M ^ 2 : ℕ) : ℚ) * (denG : ℚ) := by
        dsimp only [denG]
        push_cast
        ring
      rw [hden_prod]
      push_cast
      ring
  · refine ⟨pow_pos hM 2, ?_⟩
    have hj1 : j + 1 ≤ ρ := Nat.lt_of_not_le hρj
    have hgt_j : (j : ℚ) ≤ (ρ : ℚ) - rppGQ n k ((m : ℚ) / (M : ℚ)) := by
      have hj1_q : (j : ℚ) + 1 ≤ (ρ : ℚ) := by exact_mod_cast hj1
      linarith
    rw [hcell_rw, min_eq_right hgt_j]
    have hnonneg :
        0 ≤ (k : ℚ) * (((swN M (m + 1) : ℕ) : ℚ) / ((M ^ 2 : ℕ) : ℚ)) * (j : ℚ) := by positivity
    rw [max_eq_right hnonneg]
    push_cast
    ring

private theorem foldl_max_nat_eq (g : ℕ → ℚ) (f : ℕ → ℕ × ℕ) (l : List ℕ)
    (hf : ∀ m ∈ l, 0 < (f m).2 ∧ max (0 : ℚ) (g m) = ((f m).1 : ℚ) / ((f m).2 : ℚ)) :
    ∀ (init : ℕ × ℕ) (accQ : ℚ),
      0 < init.2 → 0 ≤ accQ → accQ = (init.1 : ℚ) / (init.2 : ℚ) →
      let res := l.foldl (fun (acc : ℕ × ℕ) m =>
        let p := f m
        if acc.1 * p.2 ≤ p.1 * acc.2 then p else acc) init
      0 < res.2 ∧
        l.foldl (fun acc m => max acc (g m)) accQ = (res.1 : ℚ) / (res.2 : ℚ) := by
  induction l with
  | nil =>
    intro init accQ hinit _ hacc
    exact ⟨hinit, hacc⟩
  | cons m rest ih =>
    intro init accQ hinit hacc0 hacc
    have hm := hf m (List.mem_cons_self)
    have hrest : ∀ x ∈ rest, 0 < (f x).2 ∧ max (0 : ℚ) (g x) = ((f x).1 : ℚ) / ((f x).2 : ℚ) :=
      fun x hx => hf x (List.mem_cons_of_mem m hx)
    simp only [List.foldl_cons]
    have hmax_zero : max accQ (g m) = max accQ (max (0 : ℚ) (g m)) := by
      rcases le_total (0 : ℚ) (g m) with hg | hg
      · rw [max_eq_right hg]
      · rw [max_eq_left hg, max_eq_left (hg.trans hacc0), max_eq_left hacc0]
    have hinit_pos : (0 : ℚ) < (init.2 : ℚ) := Nat.cast_pos.mpr hinit
    have hfm_pos : (0 : ℚ) < ((f m).2 : ℚ) := Nat.cast_pos.mpr hm.1
    have hcmp :
        accQ ≤ max (0 : ℚ) (g m) ↔ init.1 * (f m).2 ≤ (f m).1 * init.2 := by
      rw [hacc, hm.2, div_le_div_iff₀ hinit_pos hfm_pos]
      rw [← Nat.cast_mul (α := ℚ), ← Nat.cast_mul (α := ℚ)]
      exact Nat.cast_le
    split_ifs with hle
    · have hle_q : accQ ≤ max (0 : ℚ) (g m) := hcmp.mpr hle
      have hnew_eq : max accQ (g m) = ((f m).1 : ℚ) / ((f m).2 : ℚ) := by
        rw [hmax_zero, max_eq_right hle_q, hm.2]
      exact ih hrest (f m) (max accQ (g m)) hm.1 (hacc0.trans (le_max_left _ _)) hnew_eq
    · have hgt_q : max (0 : ℚ) (g m) ≤ accQ := le_of_not_ge (fun h => hle (hcmp.mp h))
      have hnew_eq : max accQ (g m) = (init.1 : ℚ) / (init.2 : ℚ) := by
        rw [hmax_zero, max_eq_left hgt_q, hacc]
      exact ih hrest init (max accQ (g m)) hinit (hacc0.trans (le_max_left _ _)) hnew_eq

theorem phiUpQ_eq_phiCellMax {n j k ρ M : ℕ} (hM : 0 < M) :
    0 < (phiCellMax n j k ρ M).2 ∧
      phiUpQ n j k ρ M = ((phiCellMax n j k ρ M).1 : ℚ) / ((phiCellMax n j k ρ M).2 : ℚ) := by
  unfold phiUpQ phiCellMax
  split_ifs with hnk
  · exact ⟨Nat.one_pos, by push_cast; simp⟩
  · have hkn : k < n := Nat.lt_of_not_le hnk
    exact foldl_max_nat_eq (phiCellQ n j k ρ M)
      (fun m => (phiCellNum n j k ρ M m, phiCellDen n j k ρ M m))
      (List.range M)
      (fun m hm => max_zero_phiCellQ_eq hkn hM (List.mem_range.mp hm))
      (0, 1) 0 Nat.one_pos le_rfl (by simp)

theorem rppRadQ_eq_rppRadNat {n j k ρ M : ℕ} (hM : 0 < M) :
    0 < (rppRadNat n j k ρ M).2 ∧
      rppRadQ n j k ρ M = ((rppRadNat n j k ρ M).1 : ℚ) / ((rppRadNat n j k ρ M).2 : ℚ) := by
  have hp := phiUpQ_eq_phiCellMax (n := n) (j := j) (k := k) (ρ := ρ) hM
  unfold rppRadQ rppRadNat
  dsimp only
  have hp2_pos : (0 : ℚ) < ((phiCellMax n j k ρ M).2 : ℚ) := Nat.cast_pos.mpr hp.1
  have hcmp :
      2 * (k : ℚ) * (min ρ j : ℚ) ≤ phiUpQ n j k ρ M ↔
        2 * k * min ρ j * (phiCellMax n j k ρ M).2 ≤ (phiCellMax n j k ρ M).1 := by
    rw [hp.2, le_div_iff₀ hp2_pos]
    exact_mod_cast Iff.rfl
  split_ifs with hle
  · refine ⟨Nat.one_pos, ?_⟩
    rw [min_eq_left (hcmp.mpr hle)]
    push_cast
    simp
  · refine ⟨hp.1, ?_⟩
    have hgt : phiUpQ n j k ρ M ≤ 2 * (k : ℚ) * (min ρ j : ℚ) :=
      le_of_not_ge (fun h => hle (hcmp.mp h))
    rw [min_eq_right hgt, hp.2]

/-- Pure-`ℕ` evaluator for `withinRppQ n j (Budget.gq n) (Budget.Rq n j a) k ρ M`. -/
def withinRppNat (n j a k ρ M : ℕ) : Bool :=
  let n1 := n + 1
  if ρ * n1 < 2 * k then false
  else
    let d8 := 8 * n1 - (8 * j + a)
    let rNum := 8 * j + a
    let rad := rppRadNat n j k ρ M
    decide (4 * rNum ^ 2 * rad.1 ≤ (ρ * n1 - 2 * k) ^ 2 * d8 ^ 2 * rad.2)

theorem withinRppQ_eq_withinRppNat {n j a : ℕ} (h : 8 * j + a + 16 < 8 * (n + 1))
    {M : ℕ} (hM : 0 < M) (k ρ : ℕ) :
    withinRppQ n j (Budget.gq n) (Budget.Rq n j a) k ρ M = withinRppNat n j a k ρ M := by
  apply Bool.eq_iff_iff.mpr
  unfold withinRppQ withinRppNat
  rw [decide_eq_true_eq]
  dsimp only
  set d8 : ℕ := 8 * (n + 1) - (8 * j + a)
  have hd8_pos : (0 : ℚ) < (d8 : ℚ) := by exact_mod_cast (by omega : 0 < d8)
  have hn1_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos n
  have hcond1 :
      (2 * Budget.gq n * (k : ℚ) ≤ (ρ : ℚ)) ↔ 2 * k ≤ ρ * (n + 1) := by
    unfold Budget.gq
    have h1 : 2 * (1 / ((n : ℚ) + 1)) * (k : ℚ) = ((2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ) := by
      push_cast; ring
    have h2 : (ρ : ℚ) = ((ρ * (n + 1) : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ) := by
      push_cast; field_simp [hn1_pos.ne']
    rw [h1, h2, div_le_div_iff_of_pos_right hn1_pos]
    exact Nat.cast_le
  split_ifs with hlt
  · constructor
    · intro ⟨h2k, _⟩
      have h2k' := hcond1.mp h2k
      omega
    · intro hf
      simp at hf
  · have hk_le : 2 * k ≤ ρ * (n + 1) := Nat.le_of_not_lt hlt
    rw [decide_eq_true_eq]
    have hcond1_true : 2 * Budget.gq n * (k : ℚ) ≤ (ρ : ℚ) := hcond1.mpr hk_le
    simp only [hcond1_true, true_and]
    have hrad := rppRadQ_eq_rppRadNat (n := n) (j := j) (k := k) (ρ := ρ) hM
    have hrad_den_pos : (0 : ℚ) < ((rppRadNat n j k ρ M).2 : ℚ) := Nat.cast_pos.mpr hrad.1
    have hden_pos :
        (0 : ℚ) < ((n + 1 : ℕ) : ℚ) ^ 2 * (d8 : ℚ) ^ 2 * ((rppRadNat n j k ρ M).2 : ℚ) := by
      positivity
    have hsub : (ρ : ℚ) - 2 * Budget.gq n * (k : ℚ) =
        ((ρ * (n + 1) - 2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ) := by
      unfold Budget.gq
      rw [Nat.cast_sub hk_le]
      field_simp [hn1_pos.ne']
      push_cast; ring
    rw [Rq_eq_of_gt_two h, hsub, hrad.2]
    set rn := (rppRadNat n j k ρ M).1
    set rd := (rppRadNat n j k ρ M).2
    have h1 :
        4 * (((8 * j + a : ℕ) : ℚ) / (((n + 1 : ℕ) : ℚ) * (d8 : ℚ))) ^ 2 *
            ((rn : ℚ) / (rd : ℚ)) =
          ((4 * (8 * j + a) ^ 2 * rn : ℕ) : ℚ) /
            (((n + 1 : ℕ) : ℚ) ^ 2 * (d8 : ℚ) ^ 2 * (rd : ℚ)) := by
      field_simp [hn1_pos.ne', hd8_pos.ne', hrad_den_pos.ne']
      push_cast; ring
    have h2 :
        (((ρ * (n + 1) - 2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ)) ^ 2 =
          (((ρ * (n + 1) - 2 * k) ^ 2 * d8 ^ 2 * rd : ℕ) : ℚ) /
            (((n + 1 : ℕ) : ℚ) ^ 2 * (d8 : ℚ) ^ 2 * (rd : ℚ)) := by
      push_cast; field_simp [hn1_pos.ne', hd8_pos.ne', hrad_den_pos.ne']
    change 4 * (((8 * j + a : ℕ) : ℚ) / (((n + 1 : ℕ) : ℚ) * (d8 : ℚ))) ^ 2 *
        ((rn : ℚ) / (rd : ℚ)) ≤
        (((ρ * (n + 1) - 2 * k : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ)) ^ 2 ↔ _
    rw [h1, h2, div_le_div_iff_of_pos_right hden_pos]
    exact Nat.cast_le

/-- Pure-`ℕ` evaluator for `RppAllOK`. -/
def rppAllOKNat (ρmin n j s a M : ℕ) : Bool :=
  let n1 := n + 1
  if 8 * n1 ≤ 8 * j + a + 16 then false
  else
    let d8 := 8 * n1 - (8 * j + a)
    decide (0 < M) &&
    ((List.range (j - s + 2 - ρmin)).all fun i =>
      let ρ := ρmin + i
      (List.range (n - j - 2 + ρ)).all fun k0 =>
        withinRppNat n j a (1 + k0) ρ M) &&
    withinRppNat n j a (n - s) (j - s + 1) M &&
    (s == 0 || decide (8 * (8 * j + a) ^ 2 ≤ (n - 1) ^ 2 * d8 ^ 2))

def rppMinRhoHint (ρmin n j s a M : ℕ) : Bool :=
  if ρmin ≤ j - s + 1 then
    let kmax0 := n - j - 2 + ρmin
    (List.range kmax0).all fun k0 => withinRppNat n j a (kmax0 - k0) ρmin M
  else true

/-- Fast-fail pure-`ℕ` evaluator for `¬ RppAllOK` (checks coloop, edge, and `ρmin` first). -/
def rppAllOKNatMaxCheck (ρmin n j s a M : ℕ) : Bool :=
  let n1 := n + 1
  if 8 * n1 ≤ 8 * j + a + 16 then false
  else
    let d8 := 8 * n1 - (8 * j + a)
    decide (0 < M) &&
    (s == 0 || decide (8 * (8 * j + a) ^ 2 ≤ (n - 1) ^ 2 * d8 ^ 2)) &&
    withinRppNat n j a (n - s) (j - s + 1) M &&
    rppMinRhoHint ρmin n j s a M &&
    ((List.range (j - s + 2 - ρmin)).all fun i =>
      let ρ := j - s + 1 - i
      let kmax := n - j - 2 + ρ
      (List.range kmax).all fun k0 =>
        withinRppNat n j a (kmax - k0) ρ M)

theorem rppAllOK_iff_rppAllOKNat (ρmin n j s a : ℕ) {M : ℕ} (hM : 0 < M) :
    RppAllOK ρmin n j s a M ↔ rppAllOKNat ρmin n j s a M = true := by
  unfold RppAllOK rppAllOKNat
  dsimp only
  rw [den_gt_two_iff]
  split_ifs with hlt
  · constructor
    · intro ⟨_, hgt, _⟩; omega
    · intro hf; simp at hf
  · have hgt : 8 * j + a + 16 < 8 * (n + 1) := Nat.lt_of_not_le hlt
    simp only [hM, hgt, true_and, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    have hloop :
        (∀ ρ ∈ Finset.Icc ρmin (j - s + 1), ∀ k ∈ Finset.Icc 1 (n - j - 2 + ρ),
          withinRppQ n j (Budget.gq n) (Budget.Rq n j a) k ρ M = true) ↔
        (∀ i ∈ List.range (j - s + 2 - ρmin),
          ∀ k0 ∈ List.range (n - j - 2 + (ρmin + i)),
            withinRppNat n j a (1 + k0) (ρmin + i) M = true) := by
      have h1 : (j - s + 1) + 1 - ρmin = j - s + 2 - ρmin := by omega
      rw [ball_Icc_iff_range_asc, h1]
      refine forall₂_congr fun i _ => ?_
      rw [ball_Icc_one_iff_range_asc]
      refine forall₂_congr fun k0 _ => ?_
      rw [withinRppQ_eq_withinRppNat hgt hM]
    have hedge :
        withinRppQ n j (Budget.gq n) (Budget.Rq n j a) (n - s) (j - s + 1) M = true ↔
          withinRppNat n j a (n - s) (j - s + 1) M = true := by
      rw [withinRppQ_eq_withinRppNat hgt hM]
    have hcol :
        (1 ≤ s → 2 * Budget.Rq n j a ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2) ↔
          (s = 0 ∨ 8 * (8 * j + a) ^ 2 ≤ (n - 1) ^ 2 * (8 * (n + 1) - (8 * j + a)) ^ 2) := by
      rw [coloop_iff_nat hgt]
      constructor
      · intro h
        by_cases hs : s = 0
        · exact Or.inl hs
        · exact Or.inr (h (Nat.one_le_iff_ne_zero.mpr hs))
      · rintro (rfl | h) hs
        · omega
        · exact h
    rw [hloop, hedge, hcol, and_assoc]

theorem rppAllOK_iff_rppAllOKNatMaxCheck (ρmin n j s a : ℕ) {M : ℕ} (hM : 0 < M) :
    RppAllOK ρmin n j s a M ↔ rppAllOKNatMaxCheck ρmin n j s a M = true := by
  unfold RppAllOK rppAllOKNatMaxCheck
  dsimp only
  rw [den_gt_two_iff]
  split_ifs with hlt
  · constructor
    · intro ⟨_, hgt, _⟩; omega
    · intro hf; simp at hf
  · have hgt : 8 * j + a + 16 < 8 * (n + 1) := Nat.lt_of_not_le hlt
    simp only [hM, hgt, true_and, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    have hloop :
        (∀ ρ ∈ Finset.Icc ρmin (j - s + 1), ∀ k ∈ Finset.Icc 1 (n - j - 2 + ρ),
          withinRppQ n j (Budget.gq n) (Budget.Rq n j a) k ρ M = true) ↔
        (∀ i ∈ List.range (j - s + 2 - ρmin),
          ∀ k0 ∈ List.range (n - j - 2 + (j - s + 1 - i)),
            withinRppNat n j a (n - j - 2 + (j - s + 1 - i) - k0) (j - s + 1 - i) M = true) := by
      have h1 : (j - s + 1) + 1 - ρmin = j - s + 2 - ρmin := by omega
      rw [ball_Icc_iff_range_desc, h1]
      refine forall₂_congr fun i _ => ?_
      rw [ball_Icc_one_iff_range_desc]
      refine forall₂_congr fun k0 _ => ?_
      rw [withinRppQ_eq_withinRppNat hgt hM]
    have hedge :
        withinRppQ n j (Budget.gq n) (Budget.Rq n j a) (n - s) (j - s + 1) M = true ↔
          withinRppNat n j a (n - s) (j - s + 1) M = true := by
      rw [withinRppQ_eq_withinRppNat hgt hM]
    have hcol :
        (1 ≤ s → 2 * Budget.Rq n j a ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2) ↔
          (s = 0 ∨ 8 * (8 * j + a) ^ 2 ≤ (n - 1) ^ 2 * (8 * (n + 1) - (8 * j + a)) ^ 2) := by
      rw [coloop_iff_nat hgt]
      constructor
      · intro h
        by_cases hs : s = 0
        · exact Or.inl hs
        · exact Or.inr (h (Nat.one_le_iff_ne_zero.mpr hs))
      · rintro (rfl | h) hs
        · omega
        · exact h
    rw [hloop, hedge, hcol]
    constructor
    · rintro ⟨hL, hE, hC⟩
      refine ⟨⟨⟨hC, hE⟩, ?_⟩, hL⟩
      unfold rppMinRhoHint
      split_ifs with hρmin
      · rw [List.all_eq_true]
        intro k0 hk0
        have hi_mem : j - s + 1 - ρmin ∈ List.range (j - s + 2 - ρmin) := by
          rw [List.mem_range]; omega
        have hsub : j - s + 1 - (j - s + 1 - ρmin) = ρmin := by omega
        have hL' := hL (j - s + 1 - ρmin) hi_mem k0 (by rwa [hsub])
        simpa only [hsub] using hL'
      · rfl
    · rintro ⟨⟨⟨hC, hE⟩, _⟩, hL⟩
      exact ⟨hL, hE, hC⟩

/-- `(s, a)`-compressed pure-`ℕ` checker for `RppAllOK` pass lists. -/
def rppPassTableFast (ρmin M : ℕ) :
    Option (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | none, (n, j, s, a) :: rest =>
    rppAllOKNat ρmin n j s a M && rppPassTableFast ρmin M (some (n, j, s, a)) rest
  | some (pn, pj, ps, pa), (n, j, s, a) :: rest =>
    if n == pn && j == pj && ps ≤ s && a ≤ pa then
      let n1 := n + 1
      let d8 := 8 * n1 - (8 * j + a)
      withinRppNat n j a (n - s) (j - s + 1) M &&
      (s == 0 || decide (8 * (8 * j + a) ^ 2 ≤ (n - 1) ^ 2 * d8 ^ 2)) &&
      rppPassTableFast ρmin M (some (pn, pj, ps, pa)) rest
    else
      rppAllOKNat ρmin n j s a M && rppPassTableFast ρmin M (some (n, j, s, a)) rest

private theorem rppPassTableFast_sound_aux (ρmin M : ℕ) (hM : 0 < M) :
    ∀ (prev : Option (ℕ × ℕ × ℕ × ℕ)) (l : List (ℕ × ℕ × ℕ × ℕ)),
      (∀ p, prev = some p → RppAllOK ρmin p.1 p.2.1 p.2.2.1 p.2.2.2 M) →
      rppPassTableFast ρmin M prev l = true →
      ∀ e ∈ l, RppAllOK ρmin e.1 e.2.1 e.2.2.1 e.2.2.2 M := by
  intro prev l
  induction l generalizing prev with
  | nil =>
    intro _ _ e he
    cases he
  | cons hd tl ih =>
    rcases hd with ⟨n, j, s, a⟩
    intro hprev hfast e he
    rcases prev with _ | ⟨pn, pj, ps, pa⟩
    · simp only [rppPassTableFast, Bool.and_eq_true] at hfast
      have hhd : RppAllOK ρmin n j s a M := (rppAllOK_iff_rppAllOKNat ρmin n j s a hM).mpr hfast.1
      have htl := ih (some (n, j, s, a)) (fun p hp => by cases hp; exact hhd) hfast.2
      rcases List.mem_cons.mp he with rfl | hmem
      · exact hhd
      · exact htl e hmem
    · dsimp only [rppPassTableFast] at hfast
      split_ifs at hfast with hcond
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond hfast
        rcases hcond with ⟨⟨⟨rfl, rfl⟩, hps⟩, hpa⟩
        have hprev_ok := hprev (n, j, ps, pa) rfl
        have hgt : 8 * j + a + 16 < 8 * (n + 1) := by
          have hden_pa : 8 * j + pa + 16 < 8 * (n + 1) := (den_gt_two_iff n j pa).mp hprev_ok.2.1
          omega
        have hedge :
            withinRppQ n j (Budget.gq n) (Budget.Rq n j a) (n - s) (j - s + 1) M = true := by
          rw [withinRppQ_eq_withinRppNat hgt hM]
          exact hfast.1.1
        have hcol : 1 ≤ s → 2 * Budget.Rq n j a ^ 2 ≤ (1 / 2 - Budget.gq n) ^ 2 := by
          intro hs
          rw [coloop_iff_nat hgt]
          have h1 := hfast.1.2
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
          rcases h1 with rfl | hle
          · omega
          · exact hle
        have hhd := rppAllOK_mono_s_a hprev_ok hps hpa hedge hcol
        have htl := ih (some (n, j, ps, pa)) hprev hfast.2
        rcases List.mem_cons.mp he with rfl | hmem
        · exact hhd
        · exact htl e hmem
      · simp only [Bool.and_eq_true] at hfast
        have hhd : RppAllOK ρmin n j s a M := (rppAllOK_iff_rppAllOKNat ρmin n j s a hM).mpr hfast.1
        have htl := ih (some (n, j, s, a)) (fun p hp => by cases hp; exact hhd) hfast.2
        rcases List.mem_cons.mp he with rfl | hmem
        · exact hhd
        · exact htl e hmem

theorem rppPassTableFast_sound (ρmin M : ℕ) (hM : 0 < M)
    (l : List (ℕ × ℕ × ℕ × ℕ))
    (h : rppPassTableFast ρmin M none l = true) :
    ∀ e ∈ l, RppAllOK ρmin e.1 e.2.1 e.2.2.1 e.2.2.2 M :=
  rppPassTableFast_sound_aux ρmin M hM none l (fun _ hp => by cases hp) h

theorem rppAllOK_max_sound (ρmin M : ℕ) (hM : 0 < M)
    (l : List (ℕ × ℕ × ℕ × ℕ))
    (h : l.all (fun e =>
      e.2.2.2 == 24 || !rppAllOKNatMaxCheck ρmin e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) M) = true) :
    ∀ e ∈ l, e.2.2.2 = 24 ∨ ¬ RppAllOK ρmin e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) M := by
  rw [List.all_eq_true] at h
  intro e he
  have h1 := h e he
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
  rcases h1 with h24 | hfalse
  · exact Or.inl h24
  · right
    rw [rppAllOK_iff_rppAllOKNatMaxCheck _ _ _ _ _ hM]
    simp [hfalse]

theorem rppAllOK_none_sound (ρmin M : ℕ) (hM : 0 < M)
    (l : List (ℕ × ℕ × ℕ))
    (h : l.all (fun e => !rppAllOKNatMaxCheck ρmin e.1 e.2.1 e.2.2 0 M) = true) :
    ∀ e ∈ l, ¬ RppAllOK ρmin e.1 e.2.1 e.2.2 0 M := by
  rw [List.all_eq_true] at h
  intro e he
  have h1 := h e he
  simp only [Bool.not_eq_true'] at h1
  rw [rppAllOK_iff_rppAllOKNatMaxCheck _ _ _ _ _ hM]
  simp [h1]

end FastKernelDecision

/-! ## §4  Kernel-Verified Budget & R++ Tables (`n = 15..20`, `M = 16`) -/

section VerifiedTables

/-! ### Tables for `n = 15` (`k = 16`, `M = 16`) -/

/-- Standard T7 Table A (`ρmin = 1`, `n = 15`): `(n, j, s, 8σ_max)`. -/
def tableA_15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 0, 0), (15, 12, 1, 0), (15, 12, 2, 0), (15, 12, 3, 0), (15, 12, 4, 0),
   (15, 12, 5, 0), (15, 12, 6, 0), (15, 12, 7, 0), (15, 12, 8, 0), (15, 12, 9, 0),
   (15, 12, 10, 0), (15, 12, 11, 0), (15, 13, 0, 2), (15, 13, 1, 1), (15, 13, 2, 1),
   (15, 13, 3, 1), (15, 13, 4, 1), (15, 13, 5, 1), (15, 13, 6, 1), (15, 13, 7, 0),
   (15, 13, 8, 0), (15, 13, 9, 0)]

/-- Triples failing standard T7 Table A at `σ = 0` (`n = 15`). -/
def tableA_15_none : List (ℕ × ℕ × ℕ) :=
  [(15, 1, 0), (15, 1, 1), (15, 2, 0), (15, 2, 1), (15, 2, 2), (15, 3, 0), (15, 3, 1),
   (15, 3, 2), (15, 3, 3), (15, 4, 0), (15, 4, 1), (15, 4, 2), (15, 4, 3), (15, 4, 4),
   (15, 5, 0), (15, 5, 1), (15, 5, 2), (15, 5, 3), (15, 5, 4), (15, 5, 5), (15, 6, 0),
   (15, 6, 1), (15, 6, 2), (15, 6, 3), (15, 6, 4), (15, 6, 5), (15, 6, 6), (15, 7, 0),
   (15, 7, 1), (15, 7, 2), (15, 7, 3), (15, 7, 4), (15, 7, 5), (15, 7, 6), (15, 7, 7),
   (15, 8, 0), (15, 8, 1), (15, 8, 2), (15, 8, 3), (15, 8, 4), (15, 8, 5), (15, 8, 6),
   (15, 8, 7), (15, 8, 8), (15, 9, 0), (15, 9, 1), (15, 9, 2), (15, 9, 3), (15, 9, 4),
   (15, 9, 5), (15, 9, 6), (15, 9, 7), (15, 9, 8), (15, 9, 9), (15, 10, 0), (15, 10, 1),
   (15, 10, 2), (15, 10, 3), (15, 10, 4), (15, 10, 5), (15, 10, 6), (15, 10, 7), (15, 10, 8),
   (15, 10, 9), (15, 10, 10), (15, 11, 0), (15, 11, 1), (15, 11, 2), (15, 11, 3), (15, 11, 4),
   (15, 11, 5), (15, 11, 6), (15, 11, 7), (15, 11, 8), (15, 11, 9), (15, 11, 10), (15, 11, 11),
   (15, 12, 12), (15, 13, 10), (15, 13, 11), (15, 13, 12), (15, 13, 13)]

/-- Standard T7 Table B (`ρmin = 2`, `n = 15`): `(n, j, s, 8σ_max)`. -/
def tableB_15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 21), (15, 2, 1, 10), (15, 3, 0, 22), (15, 3, 1, 22),
   (15, 3, 2, 13), (15, 4, 0, 23), (15, 4, 1, 23), (15, 4, 2, 23), (15, 4, 3, 14),
   (15, 5, 0, 22), (15, 5, 1, 22), (15, 5, 2, 22), (15, 5, 3, 22), (15, 5, 4, 15),
   (15, 6, 0, 20), (15, 6, 1, 20), (15, 6, 2, 20), (15, 6, 3, 20), (15, 6, 4, 20),
   (15, 6, 5, 14), (15, 7, 0, 18), (15, 7, 1, 18), (15, 7, 2, 18), (15, 7, 3, 18),
   (15, 7, 4, 18), (15, 7, 5, 18), (15, 7, 6, 12), (15, 8, 0, 16), (15, 8, 1, 16),
   (15, 8, 2, 16), (15, 8, 3, 16), (15, 8, 4, 16), (15, 8, 5, 16), (15, 8, 6, 16),
   (15, 8, 7, 10), (15, 9, 0, 13), (15, 9, 1, 13), (15, 9, 2, 13), (15, 9, 3, 13),
   (15, 9, 4, 13), (15, 9, 5, 13), (15, 9, 6, 13), (15, 9, 7, 13), (15, 9, 8, 8),
   (15, 10, 0, 11), (15, 10, 1, 11), (15, 10, 2, 11), (15, 10, 3, 11), (15, 10, 4, 11),
   (15, 10, 5, 11), (15, 10, 6, 11), (15, 10, 7, 11), (15, 10, 8, 11), (15, 10, 9, 5),
   (15, 11, 0, 8), (15, 11, 1, 8), (15, 11, 2, 8), (15, 11, 3, 8), (15, 11, 4, 8),
   (15, 11, 5, 8), (15, 11, 6, 8), (15, 11, 7, 8), (15, 11, 8, 8), (15, 11, 9, 8),
   (15, 11, 10, 3), (15, 12, 0, 5), (15, 12, 1, 5), (15, 12, 2, 5), (15, 12, 3, 5),
   (15, 12, 4, 5), (15, 12, 5, 5), (15, 12, 6, 5), (15, 12, 7, 5), (15, 12, 8, 5),
   (15, 12, 9, 5), (15, 12, 10, 3), (15, 12, 11, 0), (15, 13, 0, 2), (15, 13, 1, 1),
   (15, 13, 2, 1), (15, 13, 3, 1), (15, 13, 4, 1), (15, 13, 5, 1), (15, 13, 6, 1),
   (15, 13, 7, 0), (15, 13, 8, 0), (15, 13, 9, 0)]

/-- Triples failing standard T7 Table B at `σ = 0` (`n = 15`). -/
def tableB_15_none : List (ℕ × ℕ × ℕ) :=
  [(15, 1, 1), (15, 2, 2), (15, 3, 3), (15, 4, 4), (15, 5, 5), (15, 6, 6), (15, 7, 7),
   (15, 8, 8), (15, 9, 9), (15, 10, 10), (15, 11, 11), (15, 12, 12), (15, 13, 10), (15, 13, 11),
   (15, 13, 12), (15, 13, 13)]

/-- Lemma R++ Table A (`ρmin = 1`, `n = 15`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppA_15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 12, 0, 1), (15, 12, 1, 1), (15, 12, 2, 1), (15, 12, 3, 1), (15, 12, 4, 1),
   (15, 12, 5, 1), (15, 12, 6, 1), (15, 12, 7, 1), (15, 12, 8, 1), (15, 12, 9, 1),
   (15, 12, 10, 1), (15, 12, 11, 1), (15, 13, 0, 2), (15, 13, 1, 2), (15, 13, 2, 2),
   (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 1), (15, 13, 6, 1), (15, 13, 7, 1),
   (15, 13, 8, 1), (15, 13, 9, 0), (15, 13, 10, 0)]

/-- Triples failing R++ Table A at `σ = 0` (`n = 15`, `M = 16`). -/
def tableRppA_15_none : List (ℕ × ℕ × ℕ) :=
  [(15, 1, 0), (15, 1, 1), (15, 2, 0), (15, 2, 1), (15, 2, 2), (15, 3, 0), (15, 3, 1),
   (15, 3, 2), (15, 3, 3), (15, 4, 0), (15, 4, 1), (15, 4, 2), (15, 4, 3), (15, 4, 4),
   (15, 5, 0), (15, 5, 1), (15, 5, 2), (15, 5, 3), (15, 5, 4), (15, 5, 5), (15, 6, 0),
   (15, 6, 1), (15, 6, 2), (15, 6, 3), (15, 6, 4), (15, 6, 5), (15, 6, 6), (15, 7, 0),
   (15, 7, 1), (15, 7, 2), (15, 7, 3), (15, 7, 4), (15, 7, 5), (15, 7, 6), (15, 7, 7),
   (15, 8, 0), (15, 8, 1), (15, 8, 2), (15, 8, 3), (15, 8, 4), (15, 8, 5), (15, 8, 6),
   (15, 8, 7), (15, 8, 8), (15, 9, 0), (15, 9, 1), (15, 9, 2), (15, 9, 3), (15, 9, 4),
   (15, 9, 5), (15, 9, 6), (15, 9, 7), (15, 9, 8), (15, 9, 9), (15, 10, 0), (15, 10, 1),
   (15, 10, 2), (15, 10, 3), (15, 10, 4), (15, 10, 5), (15, 10, 6), (15, 10, 7), (15, 10, 8),
   (15, 10, 9), (15, 10, 10), (15, 11, 0), (15, 11, 1), (15, 11, 2), (15, 11, 3), (15, 11, 4),
   (15, 11, 5), (15, 11, 6), (15, 11, 7), (15, 11, 8), (15, 11, 9), (15, 11, 10), (15, 11, 11),
   (15, 12, 12), (15, 13, 11), (15, 13, 12), (15, 13, 13)]

/-- Lemma R++ Table B (`ρmin = 2`, `n = 15`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppB_15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 1, 0, 11), (15, 2, 0, 24), (15, 2, 1, 17), (15, 3, 0, 24), (15, 3, 1, 24),
   (15, 3, 2, 20), (15, 4, 0, 24), (15, 4, 1, 24), (15, 4, 2, 24), (15, 4, 3, 20),
   (15, 5, 0, 24), (15, 5, 1, 24), (15, 5, 2, 24), (15, 5, 3, 24), (15, 5, 4, 20),
   (15, 6, 0, 24), (15, 6, 1, 24), (15, 6, 2, 24), (15, 6, 3, 24), (15, 6, 4, 24),
   (15, 6, 5, 19), (15, 7, 0, 22), (15, 7, 1, 22), (15, 7, 2, 22), (15, 7, 3, 22),
   (15, 7, 4, 22), (15, 7, 5, 22), (15, 7, 6, 17), (15, 8, 0, 19), (15, 8, 1, 19),
   (15, 8, 2, 19), (15, 8, 3, 19), (15, 8, 4, 19), (15, 8, 5, 19), (15, 8, 6, 19),
   (15, 8, 7, 14), (15, 9, 0, 16), (15, 9, 1, 16), (15, 9, 2, 16), (15, 9, 3, 16),
   (15, 9, 4, 16), (15, 9, 5, 16), (15, 9, 6, 16), (15, 9, 7, 16), (15, 9, 8, 11),
   (15, 10, 0, 12), (15, 10, 1, 12), (15, 10, 2, 12), (15, 10, 3, 12), (15, 10, 4, 12),
   (15, 10, 5, 12), (15, 10, 6, 12), (15, 10, 7, 12), (15, 10, 8, 12), (15, 10, 9, 8),
   (15, 11, 0, 9), (15, 11, 1, 9), (15, 11, 2, 9), (15, 11, 3, 9), (15, 11, 4, 9),
   (15, 11, 5, 9), (15, 11, 6, 9), (15, 11, 7, 9), (15, 11, 8, 9), (15, 11, 9, 9),
   (15, 11, 10, 4), (15, 12, 0, 5), (15, 12, 1, 5), (15, 12, 2, 5), (15, 12, 3, 5),
   (15, 12, 4, 5), (15, 12, 5, 5), (15, 12, 6, 5), (15, 12, 7, 5), (15, 12, 8, 5),
   (15, 12, 9, 5), (15, 12, 10, 4), (15, 12, 11, 1), (15, 13, 0, 2), (15, 13, 1, 2),
   (15, 13, 2, 2), (15, 13, 3, 2), (15, 13, 4, 2), (15, 13, 5, 1), (15, 13, 6, 1),
   (15, 13, 7, 1), (15, 13, 8, 1), (15, 13, 9, 0), (15, 13, 10, 0)]

/-- Triples failing R++ Table B at `σ = 0` (`n = 15`, `M = 16`). -/
def tableRppB_15_none : List (ℕ × ℕ × ℕ) :=
  [(15, 1, 1), (15, 2, 2), (15, 3, 3), (15, 4, 4), (15, 5, 5), (15, 6, 6), (15, 7, 7),
   (15, 8, 8), (15, 9, 9), (15, 10, 10), (15, 11, 11), (15, 12, 12), (15, 13, 11), (15, 13, 12),
   (15, 13, 13)]

set_option maxRecDepth 200000 in
theorem tableA_15_pass :
    ∀ e ∈ tableA_15, WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 1 tableA_15 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_15_max :
    ∀ e ∈ tableA_15,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 1 tableA_15 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_15_none_fails :
    ∀ e ∈ tableA_15_none, ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 1 tableA_15_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_15_pass :
    ∀ e ∈ tableB_15, WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 2 tableB_15 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_15_max :
    ∀ e ∈ tableB_15,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 2 tableB_15 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_15_none_fails :
    ∀ e ∈ tableB_15_none, ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 2 tableB_15_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_15_pass :
    ∀ e ∈ tableRppA_15, RppAllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 1 16 (by norm_num) tableRppA_15 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_15_max :
    ∀ e ∈ tableRppA_15,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 1 16 (by norm_num) tableRppA_15 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_15_none_fails :
    ∀ e ∈ tableRppA_15_none, ¬ RppAllOK 1 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 1 16 (by norm_num) tableRppA_15_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_15_pass :
    ∀ e ∈ tableRppB_15, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 2 16 (by norm_num) tableRppB_15 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_15_max :
    ∀ e ∈ tableRppB_15,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 2 16 (by norm_num) tableRppB_15 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_15_none_fails :
    ∀ e ∈ tableRppB_15_none, ¬ RppAllOK 2 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 2 16 (by norm_num) tableRppB_15_none ?_
  decide +kernel

/-! ### Tables for `n = 16` (`k = 17`, `M = 16`) -/

/-- Standard T7 Table A (`ρmin = 1`, `n = 16`): `(n, j, s, 8σ_max)`. -/
def tableA_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 13, 0, 0), (16, 13, 1, 0), (16, 13, 2, 0), (16, 13, 3, 0), (16, 13, 4, 0),
   (16, 13, 5, 0), (16, 13, 6, 0), (16, 13, 7, 0), (16, 13, 8, 0), (16, 13, 9, 0),
   (16, 13, 10, 0), (16, 13, 11, 0), (16, 13, 12, 0), (16, 14, 0, 2), (16, 14, 1, 1),
   (16, 14, 2, 1), (16, 14, 3, 1), (16, 14, 4, 1), (16, 14, 5, 1), (16, 14, 6, 1),
   (16, 14, 7, 1), (16, 14, 8, 0), (16, 14, 9, 0), (16, 14, 10, 0)]

/-- Triples failing standard T7 Table A at `σ = 0` (`n = 16`). -/
def tableA_16_none : List (ℕ × ℕ × ℕ) :=
  [(16, 1, 0), (16, 1, 1), (16, 2, 0), (16, 2, 1), (16, 2, 2), (16, 3, 0), (16, 3, 1),
   (16, 3, 2), (16, 3, 3), (16, 4, 0), (16, 4, 1), (16, 4, 2), (16, 4, 3), (16, 4, 4),
   (16, 5, 0), (16, 5, 1), (16, 5, 2), (16, 5, 3), (16, 5, 4), (16, 5, 5), (16, 6, 0),
   (16, 6, 1), (16, 6, 2), (16, 6, 3), (16, 6, 4), (16, 6, 5), (16, 6, 6), (16, 7, 0),
   (16, 7, 1), (16, 7, 2), (16, 7, 3), (16, 7, 4), (16, 7, 5), (16, 7, 6), (16, 7, 7),
   (16, 8, 0), (16, 8, 1), (16, 8, 2), (16, 8, 3), (16, 8, 4), (16, 8, 5), (16, 8, 6),
   (16, 8, 7), (16, 8, 8), (16, 9, 0), (16, 9, 1), (16, 9, 2), (16, 9, 3), (16, 9, 4),
   (16, 9, 5), (16, 9, 6), (16, 9, 7), (16, 9, 8), (16, 9, 9), (16, 10, 0), (16, 10, 1),
   (16, 10, 2), (16, 10, 3), (16, 10, 4), (16, 10, 5), (16, 10, 6), (16, 10, 7), (16, 10, 8),
   (16, 10, 9), (16, 10, 10), (16, 11, 0), (16, 11, 1), (16, 11, 2), (16, 11, 3), (16, 11, 4),
   (16, 11, 5), (16, 11, 6), (16, 11, 7), (16, 11, 8), (16, 11, 9), (16, 11, 10), (16, 11, 11),
   (16, 12, 0), (16, 12, 1), (16, 12, 2), (16, 12, 3), (16, 12, 4), (16, 12, 5), (16, 12, 6),
   (16, 12, 7), (16, 12, 8), (16, 12, 9), (16, 12, 10), (16, 12, 11), (16, 12, 12), (16, 13, 13),
   (16, 14, 11), (16, 14, 12), (16, 14, 13), (16, 14, 14)]

/-- Standard T7 Table B (`ρmin = 2`, `n = 16`): `(n, j, s, 8σ_max)`. -/
def tableB_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 22), (16, 2, 1, 11), (16, 3, 0, 24), (16, 3, 1, 24),
   (16, 3, 2, 14), (16, 4, 0, 24), (16, 4, 1, 24), (16, 4, 2, 24), (16, 4, 3, 16),
   (16, 5, 0, 24), (16, 5, 1, 24), (16, 5, 2, 24), (16, 5, 3, 24), (16, 5, 4, 17),
   (16, 6, 0, 23), (16, 6, 1, 23), (16, 6, 2, 23), (16, 6, 3, 23), (16, 6, 4, 23),
   (16, 6, 5, 16), (16, 7, 0, 21), (16, 7, 1, 21), (16, 7, 2, 21), (16, 7, 3, 21),
   (16, 7, 4, 21), (16, 7, 5, 21), (16, 7, 6, 15), (16, 8, 0, 19), (16, 8, 1, 19),
   (16, 8, 2, 19), (16, 8, 3, 19), (16, 8, 4, 19), (16, 8, 5, 19), (16, 8, 6, 19),
   (16, 8, 7, 13), (16, 9, 0, 16), (16, 9, 1, 16), (16, 9, 2, 16), (16, 9, 3, 16),
   (16, 9, 4, 16), (16, 9, 5, 16), (16, 9, 6, 16), (16, 9, 7, 16), (16, 9, 8, 11),
   (16, 10, 0, 14), (16, 10, 1, 14), (16, 10, 2, 14), (16, 10, 3, 14), (16, 10, 4, 14),
   (16, 10, 5, 14), (16, 10, 6, 14), (16, 10, 7, 14), (16, 10, 8, 14), (16, 10, 9, 8),
   (16, 11, 0, 11), (16, 11, 1, 11), (16, 11, 2, 11), (16, 11, 3, 11), (16, 11, 4, 11),
   (16, 11, 5, 11), (16, 11, 6, 11), (16, 11, 7, 11), (16, 11, 8, 11), (16, 11, 9, 11),
   (16, 11, 10, 6), (16, 12, 0, 8), (16, 12, 1, 8), (16, 12, 2, 8), (16, 12, 3, 8),
   (16, 12, 4, 8), (16, 12, 5, 8), (16, 12, 6, 8), (16, 12, 7, 8), (16, 12, 8, 8),
   (16, 12, 9, 8), (16, 12, 10, 8), (16, 12, 11, 3), (16, 13, 0, 5), (16, 13, 1, 5),
   (16, 13, 2, 5), (16, 13, 3, 5), (16, 13, 4, 5), (16, 13, 5, 5), (16, 13, 6, 5),
   (16, 13, 7, 5), (16, 13, 8, 5), (16, 13, 9, 5), (16, 13, 10, 5), (16, 13, 11, 3),
   (16, 13, 12, 0), (16, 14, 0, 2), (16, 14, 1, 1), (16, 14, 2, 1), (16, 14, 3, 1),
   (16, 14, 4, 1), (16, 14, 5, 1), (16, 14, 6, 1), (16, 14, 7, 1), (16, 14, 8, 0),
   (16, 14, 9, 0), (16, 14, 10, 0)]

/-- Triples failing standard T7 Table B at `σ = 0` (`n = 16`). -/
def tableB_16_none : List (ℕ × ℕ × ℕ) :=
  [(16, 1, 1), (16, 2, 2), (16, 3, 3), (16, 4, 4), (16, 5, 5), (16, 6, 6), (16, 7, 7),
   (16, 8, 8), (16, 9, 9), (16, 10, 10), (16, 11, 11), (16, 12, 12), (16, 13, 13), (16, 14, 11),
   (16, 14, 12), (16, 14, 13), (16, 14, 14)]

/-- Lemma R++ Table A (`ρmin = 1`, `n = 16`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppA_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 12, 0, 0), (16, 12, 1, 0), (16, 12, 2, 0), (16, 12, 3, 0), (16, 12, 4, 0),
   (16, 12, 5, 0), (16, 12, 6, 0), (16, 12, 7, 0), (16, 12, 8, 0), (16, 12, 9, 0),
   (16, 12, 10, 0), (16, 12, 11, 0), (16, 13, 0, 1), (16, 13, 1, 1), (16, 13, 2, 1),
   (16, 13, 3, 1), (16, 13, 4, 1), (16, 13, 5, 1), (16, 13, 6, 1), (16, 13, 7, 1),
   (16, 13, 8, 1), (16, 13, 9, 1), (16, 13, 10, 1), (16, 13, 11, 1), (16, 13, 12, 1),
   (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2), (16, 14, 3, 2), (16, 14, 4, 2),
   (16, 14, 5, 1), (16, 14, 6, 1), (16, 14, 7, 1), (16, 14, 8, 1), (16, 14, 9, 1),
   (16, 14, 10, 0), (16, 14, 11, 0)]

/-- Triples failing R++ Table A at `σ = 0` (`n = 16`, `M = 16`). -/
def tableRppA_16_none : List (ℕ × ℕ × ℕ) :=
  [(16, 1, 0), (16, 1, 1), (16, 2, 0), (16, 2, 1), (16, 2, 2), (16, 3, 0), (16, 3, 1),
   (16, 3, 2), (16, 3, 3), (16, 4, 0), (16, 4, 1), (16, 4, 2), (16, 4, 3), (16, 4, 4),
   (16, 5, 0), (16, 5, 1), (16, 5, 2), (16, 5, 3), (16, 5, 4), (16, 5, 5), (16, 6, 0),
   (16, 6, 1), (16, 6, 2), (16, 6, 3), (16, 6, 4), (16, 6, 5), (16, 6, 6), (16, 7, 0),
   (16, 7, 1), (16, 7, 2), (16, 7, 3), (16, 7, 4), (16, 7, 5), (16, 7, 6), (16, 7, 7),
   (16, 8, 0), (16, 8, 1), (16, 8, 2), (16, 8, 3), (16, 8, 4), (16, 8, 5), (16, 8, 6),
   (16, 8, 7), (16, 8, 8), (16, 9, 0), (16, 9, 1), (16, 9, 2), (16, 9, 3), (16, 9, 4),
   (16, 9, 5), (16, 9, 6), (16, 9, 7), (16, 9, 8), (16, 9, 9), (16, 10, 0), (16, 10, 1),
   (16, 10, 2), (16, 10, 3), (16, 10, 4), (16, 10, 5), (16, 10, 6), (16, 10, 7), (16, 10, 8),
   (16, 10, 9), (16, 10, 10), (16, 11, 0), (16, 11, 1), (16, 11, 2), (16, 11, 3), (16, 11, 4),
   (16, 11, 5), (16, 11, 6), (16, 11, 7), (16, 11, 8), (16, 11, 9), (16, 11, 10), (16, 11, 11),
   (16, 12, 12), (16, 13, 13), (16, 14, 12), (16, 14, 13), (16, 14, 14)]

/-- Lemma R++ Table B (`ρmin = 2`, `n = 16`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppB_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 1, 0, 12), (16, 2, 0, 24), (16, 2, 1, 18), (16, 3, 0, 24), (16, 3, 1, 24),
   (16, 3, 2, 21), (16, 4, 0, 24), (16, 4, 1, 24), (16, 4, 2, 24), (16, 4, 3, 23),
   (16, 5, 0, 24), (16, 5, 1, 24), (16, 5, 2, 24), (16, 5, 3, 24), (16, 5, 4, 23),
   (16, 6, 0, 24), (16, 6, 1, 24), (16, 6, 2, 24), (16, 6, 3, 24), (16, 6, 4, 24),
   (16, 6, 5, 21), (16, 7, 0, 24), (16, 7, 1, 24), (16, 7, 2, 24), (16, 7, 3, 24),
   (16, 7, 4, 24), (16, 7, 5, 24), (16, 7, 6, 20), (16, 8, 0, 22), (16, 8, 1, 22),
   (16, 8, 2, 22), (16, 8, 3, 22), (16, 8, 4, 22), (16, 8, 5, 22), (16, 8, 6, 22),
   (16, 8, 7, 17), (16, 9, 0, 19), (16, 9, 1, 19), (16, 9, 2, 19), (16, 9, 3, 19),
   (16, 9, 4, 19), (16, 9, 5, 19), (16, 9, 6, 19), (16, 9, 7, 19), (16, 9, 8, 14),
   (16, 10, 0, 16), (16, 10, 1, 16), (16, 10, 2, 16), (16, 10, 3, 16), (16, 10, 4, 16),
   (16, 10, 5, 16), (16, 10, 6, 16), (16, 10, 7, 16), (16, 10, 8, 16), (16, 10, 9, 11),
   (16, 11, 0, 12), (16, 11, 1, 12), (16, 11, 2, 12), (16, 11, 3, 12), (16, 11, 4, 12),
   (16, 11, 5, 12), (16, 11, 6, 12), (16, 11, 7, 12), (16, 11, 8, 12), (16, 11, 9, 12),
   (16, 11, 10, 8), (16, 12, 0, 9), (16, 12, 1, 9), (16, 12, 2, 9), (16, 12, 3, 9),
   (16, 12, 4, 9), (16, 12, 5, 9), (16, 12, 6, 9), (16, 12, 7, 9), (16, 12, 8, 9),
   (16, 12, 9, 9), (16, 12, 10, 9), (16, 12, 11, 4), (16, 13, 0, 5), (16, 13, 1, 5),
   (16, 13, 2, 5), (16, 13, 3, 5), (16, 13, 4, 5), (16, 13, 5, 5), (16, 13, 6, 5),
   (16, 13, 7, 5), (16, 13, 8, 5), (16, 13, 9, 5), (16, 13, 10, 5), (16, 13, 11, 4),
   (16, 13, 12, 1), (16, 14, 0, 2), (16, 14, 1, 2), (16, 14, 2, 2), (16, 14, 3, 2),
   (16, 14, 4, 2), (16, 14, 5, 1), (16, 14, 6, 1), (16, 14, 7, 1), (16, 14, 8, 1),
   (16, 14, 9, 1), (16, 14, 10, 0), (16, 14, 11, 0)]

/-- Triples failing R++ Table B at `σ = 0` (`n = 16`, `M = 16`). -/
def tableRppB_16_none : List (ℕ × ℕ × ℕ) :=
  [(16, 1, 1), (16, 2, 2), (16, 3, 3), (16, 4, 4), (16, 5, 5), (16, 6, 6), (16, 7, 7),
   (16, 8, 8), (16, 9, 9), (16, 10, 10), (16, 11, 11), (16, 12, 12), (16, 13, 13), (16, 14, 12),
   (16, 14, 13), (16, 14, 14)]

set_option maxRecDepth 200000 in
theorem tableA_16_pass :
    ∀ e ∈ tableA_16, WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 1 tableA_16 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_16_max :
    ∀ e ∈ tableA_16,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 1 tableA_16 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_16_none_fails :
    ∀ e ∈ tableA_16_none, ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 1 tableA_16_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_16_pass :
    ∀ e ∈ tableB_16, WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 2 tableB_16 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_16_max :
    ∀ e ∈ tableB_16,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 2 tableB_16 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_16_none_fails :
    ∀ e ∈ tableB_16_none, ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 2 tableB_16_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_16_pass :
    ∀ e ∈ tableRppA_16, RppAllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 1 16 (by norm_num) tableRppA_16 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_16_max :
    ∀ e ∈ tableRppA_16,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 1 16 (by norm_num) tableRppA_16 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_16_none_fails :
    ∀ e ∈ tableRppA_16_none, ¬ RppAllOK 1 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 1 16 (by norm_num) tableRppA_16_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_16_pass :
    ∀ e ∈ tableRppB_16, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 2 16 (by norm_num) tableRppB_16 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_16_max :
    ∀ e ∈ tableRppB_16,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 2 16 (by norm_num) tableRppB_16 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_16_none_fails :
    ∀ e ∈ tableRppB_16_none, ¬ RppAllOK 2 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 2 16 (by norm_num) tableRppB_16_none ?_
  decide +kernel

/-! ### Tables for `n = 17` (`k = 18`, `M = 16`) -/

/-- Standard T7 Table A (`ρmin = 1`, `n = 17`): `(n, j, s, 8σ_max)`. -/
def tableA_17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 14, 0, 0), (17, 14, 1, 0), (17, 14, 2, 0), (17, 14, 3, 0), (17, 14, 4, 0),
   (17, 14, 5, 0), (17, 14, 6, 0), (17, 14, 7, 0), (17, 14, 8, 0), (17, 14, 9, 0),
   (17, 14, 10, 0), (17, 14, 11, 0), (17, 14, 12, 0), (17, 14, 13, 0), (17, 15, 0, 2),
   (17, 15, 1, 1), (17, 15, 2, 1), (17, 15, 3, 1), (17, 15, 4, 1), (17, 15, 5, 1),
   (17, 15, 6, 1), (17, 15, 7, 1), (17, 15, 8, 0), (17, 15, 9, 0), (17, 15, 10, 0),
   (17, 15, 11, 0)]

/-- Triples failing standard T7 Table A at `σ = 0` (`n = 17`). -/
def tableA_17_none : List (ℕ × ℕ × ℕ) :=
  [(17, 1, 0), (17, 1, 1), (17, 2, 0), (17, 2, 1), (17, 2, 2), (17, 3, 0), (17, 3, 1),
   (17, 3, 2), (17, 3, 3), (17, 4, 0), (17, 4, 1), (17, 4, 2), (17, 4, 3), (17, 4, 4),
   (17, 5, 0), (17, 5, 1), (17, 5, 2), (17, 5, 3), (17, 5, 4), (17, 5, 5), (17, 6, 0),
   (17, 6, 1), (17, 6, 2), (17, 6, 3), (17, 6, 4), (17, 6, 5), (17, 6, 6), (17, 7, 0),
   (17, 7, 1), (17, 7, 2), (17, 7, 3), (17, 7, 4), (17, 7, 5), (17, 7, 6), (17, 7, 7),
   (17, 8, 0), (17, 8, 1), (17, 8, 2), (17, 8, 3), (17, 8, 4), (17, 8, 5), (17, 8, 6),
   (17, 8, 7), (17, 8, 8), (17, 9, 0), (17, 9, 1), (17, 9, 2), (17, 9, 3), (17, 9, 4),
   (17, 9, 5), (17, 9, 6), (17, 9, 7), (17, 9, 8), (17, 9, 9), (17, 10, 0), (17, 10, 1),
   (17, 10, 2), (17, 10, 3), (17, 10, 4), (17, 10, 5), (17, 10, 6), (17, 10, 7), (17, 10, 8),
   (17, 10, 9), (17, 10, 10), (17, 11, 0), (17, 11, 1), (17, 11, 2), (17, 11, 3), (17, 11, 4),
   (17, 11, 5), (17, 11, 6), (17, 11, 7), (17, 11, 8), (17, 11, 9), (17, 11, 10), (17, 11, 11),
   (17, 12, 0), (17, 12, 1), (17, 12, 2), (17, 12, 3), (17, 12, 4), (17, 12, 5), (17, 12, 6),
   (17, 12, 7), (17, 12, 8), (17, 12, 9), (17, 12, 10), (17, 12, 11), (17, 12, 12), (17, 13, 0),
   (17, 13, 1), (17, 13, 2), (17, 13, 3), (17, 13, 4), (17, 13, 5), (17, 13, 6), (17, 13, 7),
   (17, 13, 8), (17, 13, 9), (17, 13, 10), (17, 13, 11), (17, 13, 12), (17, 13, 13), (17, 14, 14),
   (17, 15, 12), (17, 15, 13), (17, 15, 14), (17, 15, 15)]

/-- Standard T7 Table B (`ρmin = 2`, `n = 17`): `(n, j, s, 8σ_max)`. -/
def tableB_17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 24), (17, 2, 1, 12), (17, 3, 0, 24), (17, 3, 1, 24),
   (17, 3, 2, 16), (17, 4, 0, 24), (17, 4, 1, 24), (17, 4, 2, 24), (17, 4, 3, 18),
   (17, 5, 0, 24), (17, 5, 1, 24), (17, 5, 2, 24), (17, 5, 3, 24), (17, 5, 4, 18),
   (17, 6, 0, 24), (17, 6, 1, 24), (17, 6, 2, 24), (17, 6, 3, 24), (17, 6, 4, 24),
   (17, 6, 5, 18), (17, 7, 0, 24), (17, 7, 1, 24), (17, 7, 2, 24), (17, 7, 3, 24),
   (17, 7, 4, 24), (17, 7, 5, 24), (17, 7, 6, 17), (17, 8, 0, 22), (17, 8, 1, 22),
   (17, 8, 2, 22), (17, 8, 3, 22), (17, 8, 4, 22), (17, 8, 5, 22), (17, 8, 6, 22),
   (17, 8, 7, 16), (17, 9, 0, 19), (17, 9, 1, 19), (17, 9, 2, 19), (17, 9, 3, 19),
   (17, 9, 4, 19), (17, 9, 5, 19), (17, 9, 6, 19), (17, 9, 7, 19), (17, 9, 8, 14),
   (17, 10, 0, 17), (17, 10, 1, 17), (17, 10, 2, 17), (17, 10, 3, 17), (17, 10, 4, 17),
   (17, 10, 5, 17), (17, 10, 6, 17), (17, 10, 7, 17), (17, 10, 8, 17), (17, 10, 9, 11),
   (17, 11, 0, 14), (17, 11, 1, 14), (17, 11, 2, 14), (17, 11, 3, 14), (17, 11, 4, 14),
   (17, 11, 5, 14), (17, 11, 6, 14), (17, 11, 7, 14), (17, 11, 8, 14), (17, 11, 9, 14),
   (17, 11, 10, 9), (17, 12, 0, 11), (17, 12, 1, 11), (17, 12, 2, 11), (17, 12, 3, 11),
   (17, 12, 4, 11), (17, 12, 5, 11), (17, 12, 6, 11), (17, 12, 7, 11), (17, 12, 8, 11),
   (17, 12, 9, 11), (17, 12, 10, 11), (17, 12, 11, 6), (17, 13, 0, 8), (17, 13, 1, 8),
   (17, 13, 2, 8), (17, 13, 3, 8), (17, 13, 4, 8), (17, 13, 5, 8), (17, 13, 6, 8),
   (17, 13, 7, 8), (17, 13, 8, 8), (17, 13, 9, 8), (17, 13, 10, 8), (17, 13, 11, 8),
   (17, 13, 12, 3), (17, 14, 0, 4), (17, 14, 1, 4), (17, 14, 2, 4), (17, 14, 3, 4),
   (17, 14, 4, 4), (17, 14, 5, 4), (17, 14, 6, 4), (17, 14, 7, 4), (17, 14, 8, 4),
   (17, 14, 9, 4), (17, 14, 10, 4), (17, 14, 11, 4), (17, 14, 12, 3), (17, 14, 13, 0),
   (17, 15, 0, 2), (17, 15, 1, 1), (17, 15, 2, 1), (17, 15, 3, 1), (17, 15, 4, 1),
   (17, 15, 5, 1), (17, 15, 6, 1), (17, 15, 7, 1), (17, 15, 8, 0), (17, 15, 9, 0),
   (17, 15, 10, 0), (17, 15, 11, 0)]

/-- Triples failing standard T7 Table B at `σ = 0` (`n = 17`). -/
def tableB_17_none : List (ℕ × ℕ × ℕ) :=
  [(17, 1, 1), (17, 2, 2), (17, 3, 3), (17, 4, 4), (17, 5, 5), (17, 6, 6), (17, 7, 7),
   (17, 8, 8), (17, 9, 9), (17, 10, 10), (17, 11, 11), (17, 12, 12), (17, 13, 13), (17, 14, 14),
   (17, 15, 12), (17, 15, 13), (17, 15, 14), (17, 15, 15)]

/-- Lemma R++ Table A (`ρmin = 1`, `n = 17`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppA_17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 13, 0, 0), (17, 13, 1, 0), (17, 13, 2, 0), (17, 13, 3, 0), (17, 13, 4, 0),
   (17, 13, 5, 0), (17, 13, 6, 0), (17, 13, 7, 0), (17, 13, 8, 0), (17, 13, 9, 0),
   (17, 13, 10, 0), (17, 13, 11, 0), (17, 13, 12, 0), (17, 14, 0, 1), (17, 14, 1, 1),
   (17, 14, 2, 1), (17, 14, 3, 1), (17, 14, 4, 1), (17, 14, 5, 1), (17, 14, 6, 1),
   (17, 14, 7, 1), (17, 14, 8, 1), (17, 14, 9, 1), (17, 14, 10, 1), (17, 14, 11, 1),
   (17, 14, 12, 1), (17, 14, 13, 1), (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2),
   (17, 15, 3, 2), (17, 15, 4, 2), (17, 15, 5, 1), (17, 15, 6, 1), (17, 15, 7, 1),
   (17, 15, 8, 1), (17, 15, 9, 1), (17, 15, 10, 1), (17, 15, 11, 0), (17, 15, 12, 0)]

/-- Triples failing R++ Table A at `σ = 0` (`n = 17`, `M = 16`). -/
def tableRppA_17_none : List (ℕ × ℕ × ℕ) :=
  [(17, 1, 0), (17, 1, 1), (17, 2, 0), (17, 2, 1), (17, 2, 2), (17, 3, 0), (17, 3, 1),
   (17, 3, 2), (17, 3, 3), (17, 4, 0), (17, 4, 1), (17, 4, 2), (17, 4, 3), (17, 4, 4),
   (17, 5, 0), (17, 5, 1), (17, 5, 2), (17, 5, 3), (17, 5, 4), (17, 5, 5), (17, 6, 0),
   (17, 6, 1), (17, 6, 2), (17, 6, 3), (17, 6, 4), (17, 6, 5), (17, 6, 6), (17, 7, 0),
   (17, 7, 1), (17, 7, 2), (17, 7, 3), (17, 7, 4), (17, 7, 5), (17, 7, 6), (17, 7, 7),
   (17, 8, 0), (17, 8, 1), (17, 8, 2), (17, 8, 3), (17, 8, 4), (17, 8, 5), (17, 8, 6),
   (17, 8, 7), (17, 8, 8), (17, 9, 0), (17, 9, 1), (17, 9, 2), (17, 9, 3), (17, 9, 4),
   (17, 9, 5), (17, 9, 6), (17, 9, 7), (17, 9, 8), (17, 9, 9), (17, 10, 0), (17, 10, 1),
   (17, 10, 2), (17, 10, 3), (17, 10, 4), (17, 10, 5), (17, 10, 6), (17, 10, 7), (17, 10, 8),
   (17, 10, 9), (17, 10, 10), (17, 11, 0), (17, 11, 1), (17, 11, 2), (17, 11, 3), (17, 11, 4),
   (17, 11, 5), (17, 11, 6), (17, 11, 7), (17, 11, 8), (17, 11, 9), (17, 11, 10), (17, 11, 11),
   (17, 12, 0), (17, 12, 1), (17, 12, 2), (17, 12, 3), (17, 12, 4), (17, 12, 5), (17, 12, 6),
   (17, 12, 7), (17, 12, 8), (17, 12, 9), (17, 12, 10), (17, 12, 11), (17, 12, 12), (17, 13, 13),
   (17, 14, 14), (17, 15, 13), (17, 15, 14), (17, 15, 15)]

/-- Lemma R++ Table B (`ρmin = 2`, `n = 17`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppB_17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 1, 0, 13), (17, 2, 0, 24), (17, 2, 1, 19), (17, 3, 0, 24), (17, 3, 1, 24),
   (17, 3, 2, 23), (17, 4, 0, 24), (17, 4, 1, 24), (17, 4, 2, 24), (17, 4, 3, 24),
   (17, 5, 0, 24), (17, 5, 1, 24), (17, 5, 2, 24), (17, 5, 3, 24), (17, 5, 4, 24),
   (17, 6, 0, 24), (17, 6, 1, 24), (17, 6, 2, 24), (17, 6, 3, 24), (17, 6, 4, 24),
   (17, 6, 5, 24), (17, 7, 0, 24), (17, 7, 1, 24), (17, 7, 2, 24), (17, 7, 3, 24),
   (17, 7, 4, 24), (17, 7, 5, 24), (17, 7, 6, 23), (17, 8, 0, 24), (17, 8, 1, 24),
   (17, 8, 2, 24), (17, 8, 3, 24), (17, 8, 4, 24), (17, 8, 5, 24), (17, 8, 6, 24),
   (17, 8, 7, 20), (17, 9, 0, 23), (17, 9, 1, 23), (17, 9, 2, 23), (17, 9, 3, 23),
   (17, 9, 4, 23), (17, 9, 5, 23), (17, 9, 6, 23), (17, 9, 7, 23), (17, 9, 8, 18),
   (17, 10, 0, 19), (17, 10, 1, 19), (17, 10, 2, 19), (17, 10, 3, 19), (17, 10, 4, 19),
   (17, 10, 5, 19), (17, 10, 6, 19), (17, 10, 7, 19), (17, 10, 8, 19), (17, 10, 9, 15),
   (17, 11, 0, 16), (17, 11, 1, 16), (17, 11, 2, 16), (17, 11, 3, 16), (17, 11, 4, 16),
   (17, 11, 5, 16), (17, 11, 6, 16), (17, 11, 7, 16), (17, 11, 8, 16), (17, 11, 9, 16),
   (17, 11, 10, 11), (17, 12, 0, 12), (17, 12, 1, 12), (17, 12, 2, 12), (17, 12, 3, 12),
   (17, 12, 4, 12), (17, 12, 5, 12), (17, 12, 6, 12), (17, 12, 7, 12), (17, 12, 8, 12),
   (17, 12, 9, 12), (17, 12, 10, 12), (17, 12, 11, 8), (17, 13, 0, 9), (17, 13, 1, 9),
   (17, 13, 2, 9), (17, 13, 3, 9), (17, 13, 4, 9), (17, 13, 5, 9), (17, 13, 6, 9),
   (17, 13, 7, 9), (17, 13, 8, 9), (17, 13, 9, 9), (17, 13, 10, 9), (17, 13, 11, 9),
   (17, 13, 12, 4), (17, 14, 0, 5), (17, 14, 1, 5), (17, 14, 2, 5), (17, 14, 3, 5),
   (17, 14, 4, 5), (17, 14, 5, 5), (17, 14, 6, 5), (17, 14, 7, 5), (17, 14, 8, 5),
   (17, 14, 9, 5), (17, 14, 10, 5), (17, 14, 11, 5), (17, 14, 12, 4), (17, 14, 13, 1),
   (17, 15, 0, 2), (17, 15, 1, 2), (17, 15, 2, 2), (17, 15, 3, 2), (17, 15, 4, 2),
   (17, 15, 5, 1), (17, 15, 6, 1), (17, 15, 7, 1), (17, 15, 8, 1), (17, 15, 9, 1),
   (17, 15, 10, 1), (17, 15, 11, 0), (17, 15, 12, 0)]

/-- Triples failing R++ Table B at `σ = 0` (`n = 17`, `M = 16`). -/
def tableRppB_17_none : List (ℕ × ℕ × ℕ) :=
  [(17, 1, 1), (17, 2, 2), (17, 3, 3), (17, 4, 4), (17, 5, 5), (17, 6, 6), (17, 7, 7),
   (17, 8, 8), (17, 9, 9), (17, 10, 10), (17, 11, 11), (17, 12, 12), (17, 13, 13), (17, 14, 14),
   (17, 15, 13), (17, 15, 14), (17, 15, 15)]

set_option maxRecDepth 200000 in
theorem tableA_17_pass :
    ∀ e ∈ tableA_17, WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 1 tableA_17 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_17_max :
    ∀ e ∈ tableA_17,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 1 tableA_17 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_17_none_fails :
    ∀ e ∈ tableA_17_none, ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 1 tableA_17_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_17_pass :
    ∀ e ∈ tableB_17, WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 2 tableB_17 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_17_max :
    ∀ e ∈ tableB_17,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 2 tableB_17 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_17_none_fails :
    ∀ e ∈ tableB_17_none, ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 2 tableB_17_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_17_pass :
    ∀ e ∈ tableRppA_17, RppAllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 1 16 (by norm_num) tableRppA_17 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_17_max :
    ∀ e ∈ tableRppA_17,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 1 16 (by norm_num) tableRppA_17 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_17_none_fails :
    ∀ e ∈ tableRppA_17_none, ¬ RppAllOK 1 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 1 16 (by norm_num) tableRppA_17_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_17_pass :
    ∀ e ∈ tableRppB_17, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 2 16 (by norm_num) tableRppB_17 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_17_max :
    ∀ e ∈ tableRppB_17,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 2 16 (by norm_num) tableRppB_17 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_17_none_fails :
    ∀ e ∈ tableRppB_17_none, ¬ RppAllOK 2 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 2 16 (by norm_num) tableRppB_17_none ?_
  decide +kernel

/-! ### Tables for `n = 18` (`k = 19`, `M = 16`) -/

/-- Standard T7 Table A (`ρmin = 1`, `n = 18`): `(n, j, s, 8σ_max)`. -/
def tableA_18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 15, 0, 0), (18, 15, 1, 0), (18, 15, 2, 0), (18, 15, 3, 0), (18, 15, 4, 0),
   (18, 15, 5, 0), (18, 15, 6, 0), (18, 15, 7, 0), (18, 15, 8, 0), (18, 15, 9, 0),
   (18, 15, 10, 0), (18, 15, 11, 0), (18, 15, 12, 0), (18, 15, 13, 0), (18, 15, 14, 0),
   (18, 16, 0, 2), (18, 16, 1, 1), (18, 16, 2, 1), (18, 16, 3, 1), (18, 16, 4, 1),
   (18, 16, 5, 1), (18, 16, 6, 1), (18, 16, 7, 1), (18, 16, 8, 1), (18, 16, 9, 0),
   (18, 16, 10, 0), (18, 16, 11, 0), (18, 16, 12, 0)]

/-- Triples failing standard T7 Table A at `σ = 0` (`n = 18`). -/
def tableA_18_none : List (ℕ × ℕ × ℕ) :=
  [(18, 1, 0), (18, 1, 1), (18, 2, 0), (18, 2, 1), (18, 2, 2), (18, 3, 0), (18, 3, 1),
   (18, 3, 2), (18, 3, 3), (18, 4, 0), (18, 4, 1), (18, 4, 2), (18, 4, 3), (18, 4, 4),
   (18, 5, 0), (18, 5, 1), (18, 5, 2), (18, 5, 3), (18, 5, 4), (18, 5, 5), (18, 6, 0),
   (18, 6, 1), (18, 6, 2), (18, 6, 3), (18, 6, 4), (18, 6, 5), (18, 6, 6), (18, 7, 0),
   (18, 7, 1), (18, 7, 2), (18, 7, 3), (18, 7, 4), (18, 7, 5), (18, 7, 6), (18, 7, 7),
   (18, 8, 0), (18, 8, 1), (18, 8, 2), (18, 8, 3), (18, 8, 4), (18, 8, 5), (18, 8, 6),
   (18, 8, 7), (18, 8, 8), (18, 9, 0), (18, 9, 1), (18, 9, 2), (18, 9, 3), (18, 9, 4),
   (18, 9, 5), (18, 9, 6), (18, 9, 7), (18, 9, 8), (18, 9, 9), (18, 10, 0), (18, 10, 1),
   (18, 10, 2), (18, 10, 3), (18, 10, 4), (18, 10, 5), (18, 10, 6), (18, 10, 7), (18, 10, 8),
   (18, 10, 9), (18, 10, 10), (18, 11, 0), (18, 11, 1), (18, 11, 2), (18, 11, 3), (18, 11, 4),
   (18, 11, 5), (18, 11, 6), (18, 11, 7), (18, 11, 8), (18, 11, 9), (18, 11, 10), (18, 11, 11),
   (18, 12, 0), (18, 12, 1), (18, 12, 2), (18, 12, 3), (18, 12, 4), (18, 12, 5), (18, 12, 6),
   (18, 12, 7), (18, 12, 8), (18, 12, 9), (18, 12, 10), (18, 12, 11), (18, 12, 12), (18, 13, 0),
   (18, 13, 1), (18, 13, 2), (18, 13, 3), (18, 13, 4), (18, 13, 5), (18, 13, 6), (18, 13, 7),
   (18, 13, 8), (18, 13, 9), (18, 13, 10), (18, 13, 11), (18, 13, 12), (18, 13, 13), (18, 14, 0),
   (18, 14, 1), (18, 14, 2), (18, 14, 3), (18, 14, 4), (18, 14, 5), (18, 14, 6), (18, 14, 7),
   (18, 14, 8), (18, 14, 9), (18, 14, 10), (18, 14, 11), (18, 14, 12), (18, 14, 13), (18, 14, 14),
   (18, 15, 15), (18, 16, 13), (18, 16, 14), (18, 16, 15), (18, 16, 16)]

/-- Standard T7 Table B (`ρmin = 2`, `n = 18`): `(n, j, s, 8σ_max)`. -/
def tableB_18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 24), (18, 2, 1, 13), (18, 3, 0, 24), (18, 3, 1, 24),
   (18, 3, 2, 17), (18, 4, 0, 24), (18, 4, 1, 24), (18, 4, 2, 24), (18, 4, 3, 19),
   (18, 5, 0, 24), (18, 5, 1, 24), (18, 5, 2, 24), (18, 5, 3, 24), (18, 5, 4, 20),
   (18, 6, 0, 24), (18, 6, 1, 24), (18, 6, 2, 24), (18, 6, 3, 24), (18, 6, 4, 24),
   (18, 6, 5, 21), (18, 7, 0, 24), (18, 7, 1, 24), (18, 7, 2, 24), (18, 7, 3, 24),
   (18, 7, 4, 24), (18, 7, 5, 24), (18, 7, 6, 20), (18, 8, 0, 24), (18, 8, 1, 24),
   (18, 8, 2, 24), (18, 8, 3, 24), (18, 8, 4, 24), (18, 8, 5, 24), (18, 8, 6, 24),
   (18, 8, 7, 19), (18, 9, 0, 23), (18, 9, 1, 23), (18, 9, 2, 23), (18, 9, 3, 23),
   (18, 9, 4, 23), (18, 9, 5, 23), (18, 9, 6, 23), (18, 9, 7, 23), (18, 9, 8, 17),
   (18, 10, 0, 20), (18, 10, 1, 20), (18, 10, 2, 20), (18, 10, 3, 20), (18, 10, 4, 20),
   (18, 10, 5, 20), (18, 10, 6, 20), (18, 10, 7, 20), (18, 10, 8, 20), (18, 10, 9, 15),
   (18, 11, 0, 17), (18, 11, 1, 17), (18, 11, 2, 17), (18, 11, 3, 17), (18, 11, 4, 17),
   (18, 11, 5, 17), (18, 11, 6, 17), (18, 11, 7, 17), (18, 11, 8, 17), (18, 11, 9, 17),
   (18, 11, 10, 12), (18, 12, 0, 14), (18, 12, 1, 14), (18, 12, 2, 14), (18, 12, 3, 14),
   (18, 12, 4, 14), (18, 12, 5, 14), (18, 12, 6, 14), (18, 12, 7, 14), (18, 12, 8, 14),
   (18, 12, 9, 14), (18, 12, 10, 14), (18, 12, 11, 9), (18, 13, 0, 11), (18, 13, 1, 11),
   (18, 13, 2, 11), (18, 13, 3, 11), (18, 13, 4, 11), (18, 13, 5, 11), (18, 13, 6, 11),
   (18, 13, 7, 11), (18, 13, 8, 11), (18, 13, 9, 11), (18, 13, 10, 11), (18, 13, 11, 11),
   (18, 13, 12, 6), (18, 14, 0, 8), (18, 14, 1, 8), (18, 14, 2, 8), (18, 14, 3, 8),
   (18, 14, 4, 8), (18, 14, 5, 8), (18, 14, 6, 8), (18, 14, 7, 8), (18, 14, 8, 8),
   (18, 14, 9, 8), (18, 14, 10, 8), (18, 14, 11, 8), (18, 14, 12, 8), (18, 14, 13, 3),
   (18, 15, 0, 4), (18, 15, 1, 4), (18, 15, 2, 4), (18, 15, 3, 4), (18, 15, 4, 4),
   (18, 15, 5, 4), (18, 15, 6, 4), (18, 15, 7, 4), (18, 15, 8, 4), (18, 15, 9, 4),
   (18, 15, 10, 4), (18, 15, 11, 4), (18, 15, 12, 4), (18, 15, 13, 3), (18, 15, 14, 0),
   (18, 16, 0, 2), (18, 16, 1, 1), (18, 16, 2, 1), (18, 16, 3, 1), (18, 16, 4, 1),
   (18, 16, 5, 1), (18, 16, 6, 1), (18, 16, 7, 1), (18, 16, 8, 1), (18, 16, 9, 0),
   (18, 16, 10, 0), (18, 16, 11, 0), (18, 16, 12, 0)]

/-- Triples failing standard T7 Table B at `σ = 0` (`n = 18`). -/
def tableB_18_none : List (ℕ × ℕ × ℕ) :=
  [(18, 1, 1), (18, 2, 2), (18, 3, 3), (18, 4, 4), (18, 5, 5), (18, 6, 6), (18, 7, 7),
   (18, 8, 8), (18, 9, 9), (18, 10, 10), (18, 11, 11), (18, 12, 12), (18, 13, 13), (18, 14, 14),
   (18, 15, 15), (18, 16, 13), (18, 16, 14), (18, 16, 15), (18, 16, 16)]

/-- Lemma R++ Table A (`ρmin = 1`, `n = 18`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppA_18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 14, 0, 0), (18, 14, 1, 0), (18, 14, 2, 0), (18, 14, 3, 0), (18, 14, 4, 0),
   (18, 14, 5, 0), (18, 14, 6, 0), (18, 14, 7, 0), (18, 14, 8, 0), (18, 14, 9, 0),
   (18, 14, 10, 0), (18, 14, 11, 0), (18, 14, 12, 0), (18, 14, 13, 0), (18, 15, 0, 1),
   (18, 15, 1, 1), (18, 15, 2, 1), (18, 15, 3, 1), (18, 15, 4, 1), (18, 15, 5, 1),
   (18, 15, 6, 1), (18, 15, 7, 1), (18, 15, 8, 1), (18, 15, 9, 1), (18, 15, 10, 1),
   (18, 15, 11, 1), (18, 15, 12, 1), (18, 15, 13, 1), (18, 15, 14, 1), (18, 16, 0, 2),
   (18, 16, 1, 2), (18, 16, 2, 2), (18, 16, 3, 2), (18, 16, 4, 2), (18, 16, 5, 1),
   (18, 16, 6, 1), (18, 16, 7, 1), (18, 16, 8, 1), (18, 16, 9, 1), (18, 16, 10, 1),
   (18, 16, 11, 1), (18, 16, 12, 0), (18, 16, 13, 0)]

/-- Triples failing R++ Table A at `σ = 0` (`n = 18`, `M = 16`). -/
def tableRppA_18_none : List (ℕ × ℕ × ℕ) :=
  [(18, 1, 0), (18, 1, 1), (18, 2, 0), (18, 2, 1), (18, 2, 2), (18, 3, 0), (18, 3, 1),
   (18, 3, 2), (18, 3, 3), (18, 4, 0), (18, 4, 1), (18, 4, 2), (18, 4, 3), (18, 4, 4),
   (18, 5, 0), (18, 5, 1), (18, 5, 2), (18, 5, 3), (18, 5, 4), (18, 5, 5), (18, 6, 0),
   (18, 6, 1), (18, 6, 2), (18, 6, 3), (18, 6, 4), (18, 6, 5), (18, 6, 6), (18, 7, 0),
   (18, 7, 1), (18, 7, 2), (18, 7, 3), (18, 7, 4), (18, 7, 5), (18, 7, 6), (18, 7, 7),
   (18, 8, 0), (18, 8, 1), (18, 8, 2), (18, 8, 3), (18, 8, 4), (18, 8, 5), (18, 8, 6),
   (18, 8, 7), (18, 8, 8), (18, 9, 0), (18, 9, 1), (18, 9, 2), (18, 9, 3), (18, 9, 4),
   (18, 9, 5), (18, 9, 6), (18, 9, 7), (18, 9, 8), (18, 9, 9), (18, 10, 0), (18, 10, 1),
   (18, 10, 2), (18, 10, 3), (18, 10, 4), (18, 10, 5), (18, 10, 6), (18, 10, 7), (18, 10, 8),
   (18, 10, 9), (18, 10, 10), (18, 11, 0), (18, 11, 1), (18, 11, 2), (18, 11, 3), (18, 11, 4),
   (18, 11, 5), (18, 11, 6), (18, 11, 7), (18, 11, 8), (18, 11, 9), (18, 11, 10), (18, 11, 11),
   (18, 12, 0), (18, 12, 1), (18, 12, 2), (18, 12, 3), (18, 12, 4), (18, 12, 5), (18, 12, 6),
   (18, 12, 7), (18, 12, 8), (18, 12, 9), (18, 12, 10), (18, 12, 11), (18, 12, 12), (18, 13, 0),
   (18, 13, 1), (18, 13, 2), (18, 13, 3), (18, 13, 4), (18, 13, 5), (18, 13, 6), (18, 13, 7),
   (18, 13, 8), (18, 13, 9), (18, 13, 10), (18, 13, 11), (18, 13, 12), (18, 13, 13), (18, 14, 14),
   (18, 15, 15), (18, 16, 14), (18, 16, 15), (18, 16, 16)]

/-- Lemma R++ Table B (`ρmin = 2`, `n = 18`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppB_18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 1, 0, 13), (18, 2, 0, 24), (18, 2, 1, 20), (18, 3, 0, 24), (18, 3, 1, 24),
   (18, 3, 2, 24), (18, 4, 0, 24), (18, 4, 1, 24), (18, 4, 2, 24), (18, 4, 3, 24),
   (18, 5, 0, 24), (18, 5, 1, 24), (18, 5, 2, 24), (18, 5, 3, 24), (18, 5, 4, 24),
   (18, 6, 0, 24), (18, 6, 1, 24), (18, 6, 2, 24), (18, 6, 3, 24), (18, 6, 4, 24),
   (18, 6, 5, 24), (18, 7, 0, 24), (18, 7, 1, 24), (18, 7, 2, 24), (18, 7, 3, 24),
   (18, 7, 4, 24), (18, 7, 5, 24), (18, 7, 6, 24), (18, 8, 0, 24), (18, 8, 1, 24),
   (18, 8, 2, 24), (18, 8, 3, 24), (18, 8, 4, 24), (18, 8, 5, 24), (18, 8, 6, 24),
   (18, 8, 7, 24), (18, 9, 0, 24), (18, 9, 1, 24), (18, 9, 2, 24), (18, 9, 3, 24),
   (18, 9, 4, 24), (18, 9, 5, 24), (18, 9, 6, 24), (18, 9, 7, 24), (18, 9, 8, 21),
   (18, 10, 0, 23), (18, 10, 1, 23), (18, 10, 2, 23), (18, 10, 3, 23), (18, 10, 4, 23),
   (18, 10, 5, 23), (18, 10, 6, 23), (18, 10, 7, 23), (18, 10, 8, 23), (18, 10, 9, 18),
   (18, 11, 0, 20), (18, 11, 1, 20), (18, 11, 2, 20), (18, 11, 3, 20), (18, 11, 4, 20),
   (18, 11, 5, 20), (18, 11, 6, 20), (18, 11, 7, 20), (18, 11, 8, 20), (18, 11, 9, 20),
   (18, 11, 10, 15), (18, 12, 0, 16), (18, 12, 1, 16), (18, 12, 2, 16), (18, 12, 3, 16),
   (18, 12, 4, 16), (18, 12, 5, 16), (18, 12, 6, 16), (18, 12, 7, 16), (18, 12, 8, 16),
   (18, 12, 9, 16), (18, 12, 10, 16), (18, 12, 11, 12), (18, 13, 0, 12), (18, 13, 1, 12),
   (18, 13, 2, 12), (18, 13, 3, 12), (18, 13, 4, 12), (18, 13, 5, 12), (18, 13, 6, 12),
   (18, 13, 7, 12), (18, 13, 8, 12), (18, 13, 9, 12), (18, 13, 10, 12), (18, 13, 11, 12),
   (18, 13, 12, 8), (18, 14, 0, 9), (18, 14, 1, 9), (18, 14, 2, 9), (18, 14, 3, 9),
   (18, 14, 4, 9), (18, 14, 5, 9), (18, 14, 6, 9), (18, 14, 7, 9), (18, 14, 8, 9),
   (18, 14, 9, 9), (18, 14, 10, 9), (18, 14, 11, 9), (18, 14, 12, 9), (18, 14, 13, 4),
   (18, 15, 0, 5), (18, 15, 1, 5), (18, 15, 2, 5), (18, 15, 3, 5), (18, 15, 4, 5),
   (18, 15, 5, 5), (18, 15, 6, 5), (18, 15, 7, 5), (18, 15, 8, 5), (18, 15, 9, 5),
   (18, 15, 10, 5), (18, 15, 11, 5), (18, 15, 12, 5), (18, 15, 13, 4), (18, 15, 14, 1),
   (18, 16, 0, 2), (18, 16, 1, 2), (18, 16, 2, 2), (18, 16, 3, 2), (18, 16, 4, 2),
   (18, 16, 5, 1), (18, 16, 6, 1), (18, 16, 7, 1), (18, 16, 8, 1), (18, 16, 9, 1),
   (18, 16, 10, 1), (18, 16, 11, 1), (18, 16, 12, 0), (18, 16, 13, 0)]

/-- Triples failing R++ Table B at `σ = 0` (`n = 18`, `M = 16`). -/
def tableRppB_18_none : List (ℕ × ℕ × ℕ) :=
  [(18, 1, 1), (18, 2, 2), (18, 3, 3), (18, 4, 4), (18, 5, 5), (18, 6, 6), (18, 7, 7),
   (18, 8, 8), (18, 9, 9), (18, 10, 10), (18, 11, 11), (18, 12, 12), (18, 13, 13), (18, 14, 14),
   (18, 15, 15), (18, 16, 14), (18, 16, 15), (18, 16, 16)]

set_option maxRecDepth 200000 in
theorem tableA_18_pass :
    ∀ e ∈ tableA_18, WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 1 tableA_18 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_18_max :
    ∀ e ∈ tableA_18,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 1 tableA_18 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_18_none_fails :
    ∀ e ∈ tableA_18_none, ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 1 tableA_18_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_18_pass :
    ∀ e ∈ tableB_18, WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 2 tableB_18 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_18_max :
    ∀ e ∈ tableB_18,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 2 tableB_18 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_18_none_fails :
    ∀ e ∈ tableB_18_none, ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 2 tableB_18_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_18_pass :
    ∀ e ∈ tableRppA_18, RppAllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 1 16 (by norm_num) tableRppA_18 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_18_max :
    ∀ e ∈ tableRppA_18,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 1 16 (by norm_num) tableRppA_18 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_18_none_fails :
    ∀ e ∈ tableRppA_18_none, ¬ RppAllOK 1 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 1 16 (by norm_num) tableRppA_18_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_18_pass :
    ∀ e ∈ tableRppB_18, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 2 16 (by norm_num) tableRppB_18 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_18_max :
    ∀ e ∈ tableRppB_18,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 2 16 (by norm_num) tableRppB_18 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_18_none_fails :
    ∀ e ∈ tableRppB_18_none, ¬ RppAllOK 2 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 2 16 (by norm_num) tableRppB_18_none ?_
  decide +kernel

/-! ### Tables for `n = 19` (`k = 20`, `M = 16`) -/

/-- Standard T7 Table A (`ρmin = 1`, `n = 19`): `(n, j, s, 8σ_max)`. -/
def tableA_19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 16, 0, 0), (19, 16, 1, 0), (19, 16, 2, 0), (19, 16, 3, 0), (19, 16, 4, 0),
   (19, 16, 5, 0), (19, 16, 6, 0), (19, 16, 7, 0), (19, 16, 8, 0), (19, 16, 9, 0),
   (19, 16, 10, 0), (19, 16, 11, 0), (19, 16, 12, 0), (19, 16, 13, 0), (19, 16, 14, 0),
   (19, 16, 15, 0), (19, 17, 0, 2), (19, 17, 1, 1), (19, 17, 2, 1), (19, 17, 3, 1),
   (19, 17, 4, 1), (19, 17, 5, 1), (19, 17, 6, 1), (19, 17, 7, 1), (19, 17, 8, 1),
   (19, 17, 9, 1), (19, 17, 10, 0), (19, 17, 11, 0), (19, 17, 12, 0), (19, 17, 13, 0)]

/-- Triples failing standard T7 Table A at `σ = 0` (`n = 19`). -/
def tableA_19_none : List (ℕ × ℕ × ℕ) :=
  [(19, 1, 0), (19, 1, 1), (19, 2, 0), (19, 2, 1), (19, 2, 2), (19, 3, 0), (19, 3, 1),
   (19, 3, 2), (19, 3, 3), (19, 4, 0), (19, 4, 1), (19, 4, 2), (19, 4, 3), (19, 4, 4),
   (19, 5, 0), (19, 5, 1), (19, 5, 2), (19, 5, 3), (19, 5, 4), (19, 5, 5), (19, 6, 0),
   (19, 6, 1), (19, 6, 2), (19, 6, 3), (19, 6, 4), (19, 6, 5), (19, 6, 6), (19, 7, 0),
   (19, 7, 1), (19, 7, 2), (19, 7, 3), (19, 7, 4), (19, 7, 5), (19, 7, 6), (19, 7, 7),
   (19, 8, 0), (19, 8, 1), (19, 8, 2), (19, 8, 3), (19, 8, 4), (19, 8, 5), (19, 8, 6),
   (19, 8, 7), (19, 8, 8), (19, 9, 0), (19, 9, 1), (19, 9, 2), (19, 9, 3), (19, 9, 4),
   (19, 9, 5), (19, 9, 6), (19, 9, 7), (19, 9, 8), (19, 9, 9), (19, 10, 0), (19, 10, 1),
   (19, 10, 2), (19, 10, 3), (19, 10, 4), (19, 10, 5), (19, 10, 6), (19, 10, 7), (19, 10, 8),
   (19, 10, 9), (19, 10, 10), (19, 11, 0), (19, 11, 1), (19, 11, 2), (19, 11, 3), (19, 11, 4),
   (19, 11, 5), (19, 11, 6), (19, 11, 7), (19, 11, 8), (19, 11, 9), (19, 11, 10), (19, 11, 11),
   (19, 12, 0), (19, 12, 1), (19, 12, 2), (19, 12, 3), (19, 12, 4), (19, 12, 5), (19, 12, 6),
   (19, 12, 7), (19, 12, 8), (19, 12, 9), (19, 12, 10), (19, 12, 11), (19, 12, 12), (19, 13, 0),
   (19, 13, 1), (19, 13, 2), (19, 13, 3), (19, 13, 4), (19, 13, 5), (19, 13, 6), (19, 13, 7),
   (19, 13, 8), (19, 13, 9), (19, 13, 10), (19, 13, 11), (19, 13, 12), (19, 13, 13), (19, 14, 0),
   (19, 14, 1), (19, 14, 2), (19, 14, 3), (19, 14, 4), (19, 14, 5), (19, 14, 6), (19, 14, 7),
   (19, 14, 8), (19, 14, 9), (19, 14, 10), (19, 14, 11), (19, 14, 12), (19, 14, 13), (19, 14, 14),
   (19, 15, 0), (19, 15, 1), (19, 15, 2), (19, 15, 3), (19, 15, 4), (19, 15, 5), (19, 15, 6),
   (19, 15, 7), (19, 15, 8), (19, 15, 9), (19, 15, 10), (19, 15, 11), (19, 15, 12), (19, 15, 13),
   (19, 15, 14), (19, 15, 15), (19, 16, 16), (19, 17, 14), (19, 17, 15), (19, 17, 16), (19, 17, 17)]

/-- Standard T7 Table B (`ρmin = 2`, `n = 19`): `(n, j, s, 8σ_max)`. -/
def tableB_19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 24), (19, 2, 1, 14), (19, 3, 0, 24), (19, 3, 1, 24),
   (19, 3, 2, 18), (19, 4, 0, 24), (19, 4, 1, 24), (19, 4, 2, 24), (19, 4, 3, 21),
   (19, 5, 0, 24), (19, 5, 1, 24), (19, 5, 2, 24), (19, 5, 3, 24), (19, 5, 4, 22),
   (19, 6, 0, 24), (19, 6, 1, 24), (19, 6, 2, 24), (19, 6, 3, 24), (19, 6, 4, 24),
   (19, 6, 5, 23), (19, 7, 0, 24), (19, 7, 1, 24), (19, 7, 2, 24), (19, 7, 3, 24),
   (19, 7, 4, 24), (19, 7, 5, 24), (19, 7, 6, 22), (19, 8, 0, 24), (19, 8, 1, 24),
   (19, 8, 2, 24), (19, 8, 3, 24), (19, 8, 4, 24), (19, 8, 5, 24), (19, 8, 6, 24),
   (19, 8, 7, 21), (19, 9, 0, 24), (19, 9, 1, 24), (19, 9, 2, 24), (19, 9, 3, 24),
   (19, 9, 4, 24), (19, 9, 5, 24), (19, 9, 6, 24), (19, 9, 7, 24), (19, 9, 8, 20),
   (19, 10, 0, 23), (19, 10, 1, 23), (19, 10, 2, 23), (19, 10, 3, 23), (19, 10, 4, 23),
   (19, 10, 5, 23), (19, 10, 6, 23), (19, 10, 7, 23), (19, 10, 8, 23), (19, 10, 9, 18),
   (19, 11, 0, 20), (19, 11, 1, 20), (19, 11, 2, 20), (19, 11, 3, 20), (19, 11, 4, 20),
   (19, 11, 5, 20), (19, 11, 6, 20), (19, 11, 7, 20), (19, 11, 8, 20), (19, 11, 9, 20),
   (19, 11, 10, 15), (19, 12, 0, 17), (19, 12, 1, 17), (19, 12, 2, 17), (19, 12, 3, 17),
   (19, 12, 4, 17), (19, 12, 5, 17), (19, 12, 6, 17), (19, 12, 7, 17), (19, 12, 8, 17),
   (19, 12, 9, 17), (19, 12, 10, 17), (19, 12, 11, 12), (19, 13, 0, 14), (19, 13, 1, 14),
   (19, 13, 2, 14), (19, 13, 3, 14), (19, 13, 4, 14), (19, 13, 5, 14), (19, 13, 6, 14),
   (19, 13, 7, 14), (19, 13, 8, 14), (19, 13, 9, 14), (19, 13, 10, 14), (19, 13, 11, 14),
   (19, 13, 12, 9), (19, 14, 0, 11), (19, 14, 1, 11), (19, 14, 2, 11), (19, 14, 3, 11),
   (19, 14, 4, 11), (19, 14, 5, 11), (19, 14, 6, 11), (19, 14, 7, 11), (19, 14, 8, 11),
   (19, 14, 9, 11), (19, 14, 10, 11), (19, 14, 11, 11), (19, 14, 12, 11), (19, 14, 13, 6),
   (19, 15, 0, 8), (19, 15, 1, 8), (19, 15, 2, 8), (19, 15, 3, 8), (19, 15, 4, 8),
   (19, 15, 5, 8), (19, 15, 6, 8), (19, 15, 7, 8), (19, 15, 8, 8), (19, 15, 9, 8),
   (19, 15, 10, 8), (19, 15, 11, 8), (19, 15, 12, 8), (19, 15, 13, 8), (19, 15, 14, 3),
   (19, 16, 0, 4), (19, 16, 1, 4), (19, 16, 2, 4), (19, 16, 3, 4), (19, 16, 4, 4),
   (19, 16, 5, 4), (19, 16, 6, 4), (19, 16, 7, 4), (19, 16, 8, 4), (19, 16, 9, 4),
   (19, 16, 10, 4), (19, 16, 11, 4), (19, 16, 12, 4), (19, 16, 13, 4), (19, 16, 14, 3),
   (19, 16, 15, 0), (19, 17, 0, 2), (19, 17, 1, 1), (19, 17, 2, 1), (19, 17, 3, 1),
   (19, 17, 4, 1), (19, 17, 5, 1), (19, 17, 6, 1), (19, 17, 7, 1), (19, 17, 8, 1),
   (19, 17, 9, 1), (19, 17, 10, 0), (19, 17, 11, 0), (19, 17, 12, 0), (19, 17, 13, 0)]

/-- Triples failing standard T7 Table B at `σ = 0` (`n = 19`). -/
def tableB_19_none : List (ℕ × ℕ × ℕ) :=
  [(19, 1, 1), (19, 2, 2), (19, 3, 3), (19, 4, 4), (19, 5, 5), (19, 6, 6), (19, 7, 7),
   (19, 8, 8), (19, 9, 9), (19, 10, 10), (19, 11, 11), (19, 12, 12), (19, 13, 13), (19, 14, 14),
   (19, 15, 15), (19, 16, 16), (19, 17, 14), (19, 17, 15), (19, 17, 16), (19, 17, 17)]

/-- Lemma R++ Table A (`ρmin = 1`, `n = 19`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppA_19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 15, 0, 0), (19, 15, 1, 0), (19, 15, 2, 0), (19, 15, 3, 0), (19, 15, 4, 0),
   (19, 15, 5, 0), (19, 15, 6, 0), (19, 15, 7, 0), (19, 15, 8, 0), (19, 15, 9, 0),
   (19, 15, 10, 0), (19, 15, 11, 0), (19, 15, 12, 0), (19, 15, 13, 0), (19, 15, 14, 0),
   (19, 16, 0, 1), (19, 16, 1, 1), (19, 16, 2, 1), (19, 16, 3, 1), (19, 16, 4, 1),
   (19, 16, 5, 1), (19, 16, 6, 1), (19, 16, 7, 1), (19, 16, 8, 1), (19, 16, 9, 1),
   (19, 16, 10, 1), (19, 16, 11, 1), (19, 16, 12, 1), (19, 16, 13, 1), (19, 16, 14, 1),
   (19, 16, 15, 1), (19, 17, 0, 2), (19, 17, 1, 2), (19, 17, 2, 2), (19, 17, 3, 2),
   (19, 17, 4, 2), (19, 17, 5, 1), (19, 17, 6, 1), (19, 17, 7, 1), (19, 17, 8, 1),
   (19, 17, 9, 1), (19, 17, 10, 1), (19, 17, 11, 1), (19, 17, 12, 0), (19, 17, 13, 0),
   (19, 17, 14, 0)]

/-- Triples failing R++ Table A at `σ = 0` (`n = 19`, `M = 16`). -/
def tableRppA_19_none : List (ℕ × ℕ × ℕ) :=
  [(19, 1, 0), (19, 1, 1), (19, 2, 0), (19, 2, 1), (19, 2, 2), (19, 3, 0), (19, 3, 1),
   (19, 3, 2), (19, 3, 3), (19, 4, 0), (19, 4, 1), (19, 4, 2), (19, 4, 3), (19, 4, 4),
   (19, 5, 0), (19, 5, 1), (19, 5, 2), (19, 5, 3), (19, 5, 4), (19, 5, 5), (19, 6, 0),
   (19, 6, 1), (19, 6, 2), (19, 6, 3), (19, 6, 4), (19, 6, 5), (19, 6, 6), (19, 7, 0),
   (19, 7, 1), (19, 7, 2), (19, 7, 3), (19, 7, 4), (19, 7, 5), (19, 7, 6), (19, 7, 7),
   (19, 8, 0), (19, 8, 1), (19, 8, 2), (19, 8, 3), (19, 8, 4), (19, 8, 5), (19, 8, 6),
   (19, 8, 7), (19, 8, 8), (19, 9, 0), (19, 9, 1), (19, 9, 2), (19, 9, 3), (19, 9, 4),
   (19, 9, 5), (19, 9, 6), (19, 9, 7), (19, 9, 8), (19, 9, 9), (19, 10, 0), (19, 10, 1),
   (19, 10, 2), (19, 10, 3), (19, 10, 4), (19, 10, 5), (19, 10, 6), (19, 10, 7), (19, 10, 8),
   (19, 10, 9), (19, 10, 10), (19, 11, 0), (19, 11, 1), (19, 11, 2), (19, 11, 3), (19, 11, 4),
   (19, 11, 5), (19, 11, 6), (19, 11, 7), (19, 11, 8), (19, 11, 9), (19, 11, 10), (19, 11, 11),
   (19, 12, 0), (19, 12, 1), (19, 12, 2), (19, 12, 3), (19, 12, 4), (19, 12, 5), (19, 12, 6),
   (19, 12, 7), (19, 12, 8), (19, 12, 9), (19, 12, 10), (19, 12, 11), (19, 12, 12), (19, 13, 0),
   (19, 13, 1), (19, 13, 2), (19, 13, 3), (19, 13, 4), (19, 13, 5), (19, 13, 6), (19, 13, 7),
   (19, 13, 8), (19, 13, 9), (19, 13, 10), (19, 13, 11), (19, 13, 12), (19, 13, 13), (19, 14, 0),
   (19, 14, 1), (19, 14, 2), (19, 14, 3), (19, 14, 4), (19, 14, 5), (19, 14, 6), (19, 14, 7),
   (19, 14, 8), (19, 14, 9), (19, 14, 10), (19, 14, 11), (19, 14, 12), (19, 14, 13), (19, 14, 14),
   (19, 15, 15), (19, 16, 16), (19, 17, 15), (19, 17, 16), (19, 17, 17)]

/-- Lemma R++ Table B (`ρmin = 2`, `n = 19`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppB_19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 1, 0, 14), (19, 2, 0, 24), (19, 2, 1, 21), (19, 3, 0, 24), (19, 3, 1, 24),
   (19, 3, 2, 24), (19, 4, 0, 24), (19, 4, 1, 24), (19, 4, 2, 24), (19, 4, 3, 24),
   (19, 5, 0, 24), (19, 5, 1, 24), (19, 5, 2, 24), (19, 5, 3, 24), (19, 5, 4, 24),
   (19, 6, 0, 24), (19, 6, 1, 24), (19, 6, 2, 24), (19, 6, 3, 24), (19, 6, 4, 24),
   (19, 6, 5, 24), (19, 7, 0, 24), (19, 7, 1, 24), (19, 7, 2, 24), (19, 7, 3, 24),
   (19, 7, 4, 24), (19, 7, 5, 24), (19, 7, 6, 24), (19, 8, 0, 24), (19, 8, 1, 24),
   (19, 8, 2, 24), (19, 8, 3, 24), (19, 8, 4, 24), (19, 8, 5, 24), (19, 8, 6, 24),
   (19, 8, 7, 24), (19, 9, 0, 24), (19, 9, 1, 24), (19, 9, 2, 24), (19, 9, 3, 24),
   (19, 9, 4, 24), (19, 9, 5, 24), (19, 9, 6, 24), (19, 9, 7, 24), (19, 9, 8, 24),
   (19, 10, 0, 24), (19, 10, 1, 24), (19, 10, 2, 24), (19, 10, 3, 24), (19, 10, 4, 24),
   (19, 10, 5, 24), (19, 10, 6, 24), (19, 10, 7, 24), (19, 10, 8, 24), (19, 10, 9, 22),
   (19, 11, 0, 23), (19, 11, 1, 23), (19, 11, 2, 23), (19, 11, 3, 23), (19, 11, 4, 23),
   (19, 11, 5, 23), (19, 11, 6, 23), (19, 11, 7, 23), (19, 11, 8, 23), (19, 11, 9, 23),
   (19, 11, 10, 19), (19, 12, 0, 20), (19, 12, 1, 20), (19, 12, 2, 20), (19, 12, 3, 20),
   (19, 12, 4, 20), (19, 12, 5, 20), (19, 12, 6, 20), (19, 12, 7, 20), (19, 12, 8, 20),
   (19, 12, 9, 20), (19, 12, 10, 20), (19, 12, 11, 15), (19, 13, 0, 16), (19, 13, 1, 16),
   (19, 13, 2, 16), (19, 13, 3, 16), (19, 13, 4, 16), (19, 13, 5, 16), (19, 13, 6, 16),
   (19, 13, 7, 16), (19, 13, 8, 16), (19, 13, 9, 16), (19, 13, 10, 16), (19, 13, 11, 16),
   (19, 13, 12, 12), (19, 14, 0, 12), (19, 14, 1, 12), (19, 14, 2, 12), (19, 14, 3, 12),
   (19, 14, 4, 12), (19, 14, 5, 12), (19, 14, 6, 12), (19, 14, 7, 12), (19, 14, 8, 12),
   (19, 14, 9, 12), (19, 14, 10, 12), (19, 14, 11, 12), (19, 14, 12, 12), (19, 14, 13, 8),
   (19, 15, 0, 9), (19, 15, 1, 9), (19, 15, 2, 9), (19, 15, 3, 9), (19, 15, 4, 9),
   (19, 15, 5, 9), (19, 15, 6, 9), (19, 15, 7, 9), (19, 15, 8, 9), (19, 15, 9, 9),
   (19, 15, 10, 9), (19, 15, 11, 9), (19, 15, 12, 9), (19, 15, 13, 9), (19, 15, 14, 4),
   (19, 16, 0, 5), (19, 16, 1, 5), (19, 16, 2, 5), (19, 16, 3, 5), (19, 16, 4, 5),
   (19, 16, 5, 5), (19, 16, 6, 5), (19, 16, 7, 5), (19, 16, 8, 5), (19, 16, 9, 5),
   (19, 16, 10, 5), (19, 16, 11, 5), (19, 16, 12, 5), (19, 16, 13, 5), (19, 16, 14, 4),
   (19, 16, 15, 1), (19, 17, 0, 2), (19, 17, 1, 2), (19, 17, 2, 2), (19, 17, 3, 2),
   (19, 17, 4, 2), (19, 17, 5, 1), (19, 17, 6, 1), (19, 17, 7, 1), (19, 17, 8, 1),
   (19, 17, 9, 1), (19, 17, 10, 1), (19, 17, 11, 1), (19, 17, 12, 0), (19, 17, 13, 0),
   (19, 17, 14, 0)]

/-- Triples failing R++ Table B at `σ = 0` (`n = 19`, `M = 16`). -/
def tableRppB_19_none : List (ℕ × ℕ × ℕ) :=
  [(19, 1, 1), (19, 2, 2), (19, 3, 3), (19, 4, 4), (19, 5, 5), (19, 6, 6), (19, 7, 7),
   (19, 8, 8), (19, 9, 9), (19, 10, 10), (19, 11, 11), (19, 12, 12), (19, 13, 13), (19, 14, 14),
   (19, 15, 15), (19, 16, 16), (19, 17, 15), (19, 17, 16), (19, 17, 17)]

set_option maxRecDepth 200000 in
theorem tableA_19_pass :
    ∀ e ∈ tableA_19, WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 1 tableA_19 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_19_max :
    ∀ e ∈ tableA_19,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 1 tableA_19 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_19_none_fails :
    ∀ e ∈ tableA_19_none, ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 1 tableA_19_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_19_pass :
    ∀ e ∈ tableB_19, WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 2 tableB_19 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_19_max :
    ∀ e ∈ tableB_19,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 2 tableB_19 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_19_none_fails :
    ∀ e ∈ tableB_19_none, ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 2 tableB_19_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_19_pass :
    ∀ e ∈ tableRppA_19, RppAllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 1 16 (by norm_num) tableRppA_19 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_19_max :
    ∀ e ∈ tableRppA_19,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 1 16 (by norm_num) tableRppA_19 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_19_none_fails :
    ∀ e ∈ tableRppA_19_none, ¬ RppAllOK 1 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 1 16 (by norm_num) tableRppA_19_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_19_pass :
    ∀ e ∈ tableRppB_19, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 2 16 (by norm_num) tableRppB_19 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_19_max :
    ∀ e ∈ tableRppB_19,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 2 16 (by norm_num) tableRppB_19 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_19_none_fails :
    ∀ e ∈ tableRppB_19_none, ¬ RppAllOK 2 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 2 16 (by norm_num) tableRppB_19_none ?_
  decide +kernel

/-! ### Tables for `n = 20` (`k = 21`, `M = 16`) -/

/-- Standard T7 Table A (`ρmin = 1`, `n = 20`): `(n, j, s, 8σ_max)`. -/
def tableA_20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 17, 0, 0), (20, 17, 1, 0), (20, 17, 2, 0), (20, 17, 3, 0), (20, 17, 4, 0),
   (20, 17, 5, 0), (20, 17, 6, 0), (20, 17, 7, 0), (20, 17, 8, 0), (20, 17, 9, 0),
   (20, 17, 10, 0), (20, 17, 11, 0), (20, 17, 12, 0), (20, 17, 13, 0), (20, 17, 14, 0),
   (20, 17, 15, 0), (20, 17, 16, 0), (20, 18, 0, 2), (20, 18, 1, 1), (20, 18, 2, 1),
   (20, 18, 3, 1), (20, 18, 4, 1), (20, 18, 5, 1), (20, 18, 6, 1), (20, 18, 7, 1),
   (20, 18, 8, 1), (20, 18, 9, 1), (20, 18, 10, 0), (20, 18, 11, 0), (20, 18, 12, 0),
   (20, 18, 13, 0), (20, 18, 14, 0)]

/-- Triples failing standard T7 Table A at `σ = 0` (`n = 20`). -/
def tableA_20_none : List (ℕ × ℕ × ℕ) :=
  [(20, 1, 0), (20, 1, 1), (20, 2, 0), (20, 2, 1), (20, 2, 2), (20, 3, 0), (20, 3, 1),
   (20, 3, 2), (20, 3, 3), (20, 4, 0), (20, 4, 1), (20, 4, 2), (20, 4, 3), (20, 4, 4),
   (20, 5, 0), (20, 5, 1), (20, 5, 2), (20, 5, 3), (20, 5, 4), (20, 5, 5), (20, 6, 0),
   (20, 6, 1), (20, 6, 2), (20, 6, 3), (20, 6, 4), (20, 6, 5), (20, 6, 6), (20, 7, 0),
   (20, 7, 1), (20, 7, 2), (20, 7, 3), (20, 7, 4), (20, 7, 5), (20, 7, 6), (20, 7, 7),
   (20, 8, 0), (20, 8, 1), (20, 8, 2), (20, 8, 3), (20, 8, 4), (20, 8, 5), (20, 8, 6),
   (20, 8, 7), (20, 8, 8), (20, 9, 0), (20, 9, 1), (20, 9, 2), (20, 9, 3), (20, 9, 4),
   (20, 9, 5), (20, 9, 6), (20, 9, 7), (20, 9, 8), (20, 9, 9), (20, 10, 0), (20, 10, 1),
   (20, 10, 2), (20, 10, 3), (20, 10, 4), (20, 10, 5), (20, 10, 6), (20, 10, 7), (20, 10, 8),
   (20, 10, 9), (20, 10, 10), (20, 11, 0), (20, 11, 1), (20, 11, 2), (20, 11, 3), (20, 11, 4),
   (20, 11, 5), (20, 11, 6), (20, 11, 7), (20, 11, 8), (20, 11, 9), (20, 11, 10), (20, 11, 11),
   (20, 12, 0), (20, 12, 1), (20, 12, 2), (20, 12, 3), (20, 12, 4), (20, 12, 5), (20, 12, 6),
   (20, 12, 7), (20, 12, 8), (20, 12, 9), (20, 12, 10), (20, 12, 11), (20, 12, 12), (20, 13, 0),
   (20, 13, 1), (20, 13, 2), (20, 13, 3), (20, 13, 4), (20, 13, 5), (20, 13, 6), (20, 13, 7),
   (20, 13, 8), (20, 13, 9), (20, 13, 10), (20, 13, 11), (20, 13, 12), (20, 13, 13), (20, 14, 0),
   (20, 14, 1), (20, 14, 2), (20, 14, 3), (20, 14, 4), (20, 14, 5), (20, 14, 6), (20, 14, 7),
   (20, 14, 8), (20, 14, 9), (20, 14, 10), (20, 14, 11), (20, 14, 12), (20, 14, 13), (20, 14, 14),
   (20, 15, 0), (20, 15, 1), (20, 15, 2), (20, 15, 3), (20, 15, 4), (20, 15, 5), (20, 15, 6),
   (20, 15, 7), (20, 15, 8), (20, 15, 9), (20, 15, 10), (20, 15, 11), (20, 15, 12), (20, 15, 13),
   (20, 15, 14), (20, 15, 15), (20, 16, 0), (20, 16, 1), (20, 16, 2), (20, 16, 3), (20, 16, 4),
   (20, 16, 5), (20, 16, 6), (20, 16, 7), (20, 16, 8), (20, 16, 9), (20, 16, 10), (20, 16, 11),
   (20, 16, 12), (20, 16, 13), (20, 16, 14), (20, 16, 15), (20, 16, 16), (20, 17, 17), (20, 18, 15),
   (20, 18, 16), (20, 18, 17), (20, 18, 18)]

/-- Standard T7 Table B (`ρmin = 2`, `n = 20`): `(n, j, s, 8σ_max)`. -/
def tableB_20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 24), (20, 2, 1, 15), (20, 3, 0, 24), (20, 3, 1, 24),
   (20, 3, 2, 19), (20, 4, 0, 24), (20, 4, 1, 24), (20, 4, 2, 24), (20, 4, 3, 22),
   (20, 5, 0, 24), (20, 5, 1, 24), (20, 5, 2, 24), (20, 5, 3, 24), (20, 5, 4, 24),
   (20, 6, 0, 24), (20, 6, 1, 24), (20, 6, 2, 24), (20, 6, 3, 24), (20, 6, 4, 24),
   (20, 6, 5, 24), (20, 7, 0, 24), (20, 7, 1, 24), (20, 7, 2, 24), (20, 7, 3, 24),
   (20, 7, 4, 24), (20, 7, 5, 24), (20, 7, 6, 24), (20, 8, 0, 24), (20, 8, 1, 24),
   (20, 8, 2, 24), (20, 8, 3, 24), (20, 8, 4, 24), (20, 8, 5, 24), (20, 8, 6, 24),
   (20, 8, 7, 24), (20, 9, 0, 24), (20, 9, 1, 24), (20, 9, 2, 24), (20, 9, 3, 24),
   (20, 9, 4, 24), (20, 9, 5, 24), (20, 9, 6, 24), (20, 9, 7, 24), (20, 9, 8, 22),
   (20, 10, 0, 24), (20, 10, 1, 24), (20, 10, 2, 24), (20, 10, 3, 24), (20, 10, 4, 24),
   (20, 10, 5, 24), (20, 10, 6, 24), (20, 10, 7, 24), (20, 10, 8, 24), (20, 10, 9, 21),
   (20, 11, 0, 24), (20, 11, 1, 24), (20, 11, 2, 24), (20, 11, 3, 24), (20, 11, 4, 24),
   (20, 11, 5, 24), (20, 11, 6, 24), (20, 11, 7, 24), (20, 11, 8, 24), (20, 11, 9, 24),
   (20, 11, 10, 18), (20, 12, 0, 21), (20, 12, 1, 21), (20, 12, 2, 21), (20, 12, 3, 21),
   (20, 12, 4, 21), (20, 12, 5, 21), (20, 12, 6, 21), (20, 12, 7, 21), (20, 12, 8, 21),
   (20, 12, 9, 21), (20, 12, 10, 21), (20, 12, 11, 16), (20, 13, 0, 17), (20, 13, 1, 17),
   (20, 13, 2, 17), (20, 13, 3, 17), (20, 13, 4, 17), (20, 13, 5, 17), (20, 13, 6, 17),
   (20, 13, 7, 17), (20, 13, 8, 17), (20, 13, 9, 17), (20, 13, 10, 17), (20, 13, 11, 17),
   (20, 13, 12, 13), (20, 14, 0, 14), (20, 14, 1, 14), (20, 14, 2, 14), (20, 14, 3, 14),
   (20, 14, 4, 14), (20, 14, 5, 14), (20, 14, 6, 14), (20, 14, 7, 14), (20, 14, 8, 14),
   (20, 14, 9, 14), (20, 14, 10, 14), (20, 14, 11, 14), (20, 14, 12, 14), (20, 14, 13, 9),
   (20, 15, 0, 11), (20, 15, 1, 11), (20, 15, 2, 11), (20, 15, 3, 11), (20, 15, 4, 11),
   (20, 15, 5, 11), (20, 15, 6, 11), (20, 15, 7, 11), (20, 15, 8, 11), (20, 15, 9, 11),
   (20, 15, 10, 11), (20, 15, 11, 11), (20, 15, 12, 11), (20, 15, 13, 11), (20, 15, 14, 6),
   (20, 16, 0, 8), (20, 16, 1, 8), (20, 16, 2, 8), (20, 16, 3, 8), (20, 16, 4, 8),
   (20, 16, 5, 8), (20, 16, 6, 8), (20, 16, 7, 8), (20, 16, 8, 8), (20, 16, 9, 8),
   (20, 16, 10, 8), (20, 16, 11, 8), (20, 16, 12, 8), (20, 16, 13, 8), (20, 16, 14, 8),
   (20, 16, 15, 3), (20, 17, 0, 4), (20, 17, 1, 4), (20, 17, 2, 4), (20, 17, 3, 4),
   (20, 17, 4, 4), (20, 17, 5, 4), (20, 17, 6, 4), (20, 17, 7, 4), (20, 17, 8, 4),
   (20, 17, 9, 4), (20, 17, 10, 4), (20, 17, 11, 4), (20, 17, 12, 4), (20, 17, 13, 4),
   (20, 17, 14, 4), (20, 17, 15, 3), (20, 17, 16, 0), (20, 18, 0, 2), (20, 18, 1, 1),
   (20, 18, 2, 1), (20, 18, 3, 1), (20, 18, 4, 1), (20, 18, 5, 1), (20, 18, 6, 1),
   (20, 18, 7, 1), (20, 18, 8, 1), (20, 18, 9, 1), (20, 18, 10, 0), (20, 18, 11, 0),
   (20, 18, 12, 0), (20, 18, 13, 0), (20, 18, 14, 0)]

/-- Triples failing standard T7 Table B at `σ = 0` (`n = 20`). -/
def tableB_20_none : List (ℕ × ℕ × ℕ) :=
  [(20, 1, 1), (20, 2, 2), (20, 3, 3), (20, 4, 4), (20, 5, 5), (20, 6, 6), (20, 7, 7),
   (20, 8, 8), (20, 9, 9), (20, 10, 10), (20, 11, 11), (20, 12, 12), (20, 13, 13), (20, 14, 14),
   (20, 15, 15), (20, 16, 16), (20, 17, 17), (20, 18, 15), (20, 18, 16), (20, 18, 17), (20, 18, 18)]

/-- Lemma R++ Table A (`ρmin = 1`, `n = 20`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppA_20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 16, 0, 0), (20, 16, 1, 0), (20, 16, 2, 0), (20, 16, 3, 0), (20, 16, 4, 0),
   (20, 16, 5, 0), (20, 16, 6, 0), (20, 16, 7, 0), (20, 16, 8, 0), (20, 16, 9, 0),
   (20, 16, 10, 0), (20, 16, 11, 0), (20, 16, 12, 0), (20, 16, 13, 0), (20, 16, 14, 0),
   (20, 16, 15, 0), (20, 17, 0, 1), (20, 17, 1, 1), (20, 17, 2, 1), (20, 17, 3, 1),
   (20, 17, 4, 1), (20, 17, 5, 1), (20, 17, 6, 1), (20, 17, 7, 1), (20, 17, 8, 1),
   (20, 17, 9, 1), (20, 17, 10, 1), (20, 17, 11, 1), (20, 17, 12, 1), (20, 17, 13, 1),
   (20, 17, 14, 1), (20, 17, 15, 1), (20, 17, 16, 1), (20, 18, 0, 2), (20, 18, 1, 2),
   (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 1), (20, 18, 5, 1), (20, 18, 6, 1),
   (20, 18, 7, 1), (20, 18, 8, 1), (20, 18, 9, 1), (20, 18, 10, 1), (20, 18, 11, 1),
   (20, 18, 12, 1), (20, 18, 13, 0), (20, 18, 14, 0), (20, 18, 15, 0)]

/-- Triples failing R++ Table A at `σ = 0` (`n = 20`, `M = 16`). -/
def tableRppA_20_none : List (ℕ × ℕ × ℕ) :=
  [(20, 1, 0), (20, 1, 1), (20, 2, 0), (20, 2, 1), (20, 2, 2), (20, 3, 0), (20, 3, 1),
   (20, 3, 2), (20, 3, 3), (20, 4, 0), (20, 4, 1), (20, 4, 2), (20, 4, 3), (20, 4, 4),
   (20, 5, 0), (20, 5, 1), (20, 5, 2), (20, 5, 3), (20, 5, 4), (20, 5, 5), (20, 6, 0),
   (20, 6, 1), (20, 6, 2), (20, 6, 3), (20, 6, 4), (20, 6, 5), (20, 6, 6), (20, 7, 0),
   (20, 7, 1), (20, 7, 2), (20, 7, 3), (20, 7, 4), (20, 7, 5), (20, 7, 6), (20, 7, 7),
   (20, 8, 0), (20, 8, 1), (20, 8, 2), (20, 8, 3), (20, 8, 4), (20, 8, 5), (20, 8, 6),
   (20, 8, 7), (20, 8, 8), (20, 9, 0), (20, 9, 1), (20, 9, 2), (20, 9, 3), (20, 9, 4),
   (20, 9, 5), (20, 9, 6), (20, 9, 7), (20, 9, 8), (20, 9, 9), (20, 10, 0), (20, 10, 1),
   (20, 10, 2), (20, 10, 3), (20, 10, 4), (20, 10, 5), (20, 10, 6), (20, 10, 7), (20, 10, 8),
   (20, 10, 9), (20, 10, 10), (20, 11, 0), (20, 11, 1), (20, 11, 2), (20, 11, 3), (20, 11, 4),
   (20, 11, 5), (20, 11, 6), (20, 11, 7), (20, 11, 8), (20, 11, 9), (20, 11, 10), (20, 11, 11),
   (20, 12, 0), (20, 12, 1), (20, 12, 2), (20, 12, 3), (20, 12, 4), (20, 12, 5), (20, 12, 6),
   (20, 12, 7), (20, 12, 8), (20, 12, 9), (20, 12, 10), (20, 12, 11), (20, 12, 12), (20, 13, 0),
   (20, 13, 1), (20, 13, 2), (20, 13, 3), (20, 13, 4), (20, 13, 5), (20, 13, 6), (20, 13, 7),
   (20, 13, 8), (20, 13, 9), (20, 13, 10), (20, 13, 11), (20, 13, 12), (20, 13, 13), (20, 14, 0),
   (20, 14, 1), (20, 14, 2), (20, 14, 3), (20, 14, 4), (20, 14, 5), (20, 14, 6), (20, 14, 7),
   (20, 14, 8), (20, 14, 9), (20, 14, 10), (20, 14, 11), (20, 14, 12), (20, 14, 13), (20, 14, 14),
   (20, 15, 0), (20, 15, 1), (20, 15, 2), (20, 15, 3), (20, 15, 4), (20, 15, 5), (20, 15, 6),
   (20, 15, 7), (20, 15, 8), (20, 15, 9), (20, 15, 10), (20, 15, 11), (20, 15, 12), (20, 15, 13),
   (20, 15, 14), (20, 15, 15), (20, 16, 16), (20, 17, 17), (20, 18, 16), (20, 18, 17), (20, 18, 18)]

/-- Lemma R++ Table B (`ρmin = 2`, `n = 20`, `M = 16`): `(n, j, s, 8σ_max)`. -/
def tableRppB_20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 1, 0, 14), (20, 2, 0, 24), (20, 2, 1, 22), (20, 3, 0, 24), (20, 3, 1, 24),
   (20, 3, 2, 24), (20, 4, 0, 24), (20, 4, 1, 24), (20, 4, 2, 24), (20, 4, 3, 24),
   (20, 5, 0, 24), (20, 5, 1, 24), (20, 5, 2, 24), (20, 5, 3, 24), (20, 5, 4, 24),
   (20, 6, 0, 24), (20, 6, 1, 24), (20, 6, 2, 24), (20, 6, 3, 24), (20, 6, 4, 24),
   (20, 6, 5, 24), (20, 7, 0, 24), (20, 7, 1, 24), (20, 7, 2, 24), (20, 7, 3, 24),
   (20, 7, 4, 24), (20, 7, 5, 24), (20, 7, 6, 24), (20, 8, 0, 24), (20, 8, 1, 24),
   (20, 8, 2, 24), (20, 8, 3, 24), (20, 8, 4, 24), (20, 8, 5, 24), (20, 8, 6, 24),
   (20, 8, 7, 24), (20, 9, 0, 24), (20, 9, 1, 24), (20, 9, 2, 24), (20, 9, 3, 24),
   (20, 9, 4, 24), (20, 9, 5, 24), (20, 9, 6, 24), (20, 9, 7, 24), (20, 9, 8, 24),
   (20, 10, 0, 24), (20, 10, 1, 24), (20, 10, 2, 24), (20, 10, 3, 24), (20, 10, 4, 24),
   (20, 10, 5, 24), (20, 10, 6, 24), (20, 10, 7, 24), (20, 10, 8, 24), (20, 10, 9, 24),
   (20, 11, 0, 24), (20, 11, 1, 24), (20, 11, 2, 24), (20, 11, 3, 24), (20, 11, 4, 24),
   (20, 11, 5, 24), (20, 11, 6, 24), (20, 11, 7, 24), (20, 11, 8, 24), (20, 11, 9, 24),
   (20, 11, 10, 22), (20, 12, 0, 23), (20, 12, 1, 23), (20, 12, 2, 23), (20, 12, 3, 23),
   (20, 12, 4, 23), (20, 12, 5, 23), (20, 12, 6, 23), (20, 12, 7, 23), (20, 12, 8, 23),
   (20, 12, 9, 23), (20, 12, 10, 23), (20, 12, 11, 19), (20, 13, 0, 20), (20, 13, 1, 20),
   (20, 13, 2, 20), (20, 13, 3, 20), (20, 13, 4, 20), (20, 13, 5, 20), (20, 13, 6, 20),
   (20, 13, 7, 20), (20, 13, 8, 20), (20, 13, 9, 20), (20, 13, 10, 20), (20, 13, 11, 20),
   (20, 13, 12, 15), (20, 14, 0, 16), (20, 14, 1, 16), (20, 14, 2, 16), (20, 14, 3, 16),
   (20, 14, 4, 16), (20, 14, 5, 16), (20, 14, 6, 16), (20, 14, 7, 16), (20, 14, 8, 16),
   (20, 14, 9, 16), (20, 14, 10, 16), (20, 14, 11, 16), (20, 14, 12, 16), (20, 14, 13, 12),
   (20, 15, 0, 12), (20, 15, 1, 12), (20, 15, 2, 12), (20, 15, 3, 12), (20, 15, 4, 12),
   (20, 15, 5, 12), (20, 15, 6, 12), (20, 15, 7, 12), (20, 15, 8, 12), (20, 15, 9, 12),
   (20, 15, 10, 12), (20, 15, 11, 12), (20, 15, 12, 12), (20, 15, 13, 12), (20, 15, 14, 8),
   (20, 16, 0, 9), (20, 16, 1, 9), (20, 16, 2, 9), (20, 16, 3, 9), (20, 16, 4, 9),
   (20, 16, 5, 9), (20, 16, 6, 9), (20, 16, 7, 9), (20, 16, 8, 9), (20, 16, 9, 9),
   (20, 16, 10, 9), (20, 16, 11, 9), (20, 16, 12, 9), (20, 16, 13, 9), (20, 16, 14, 9),
   (20, 16, 15, 4), (20, 17, 0, 5), (20, 17, 1, 5), (20, 17, 2, 5), (20, 17, 3, 5),
   (20, 17, 4, 5), (20, 17, 5, 5), (20, 17, 6, 5), (20, 17, 7, 5), (20, 17, 8, 5),
   (20, 17, 9, 5), (20, 17, 10, 5), (20, 17, 11, 5), (20, 17, 12, 5), (20, 17, 13, 5),
   (20, 17, 14, 5), (20, 17, 15, 4), (20, 17, 16, 1), (20, 18, 0, 2), (20, 18, 1, 2),
   (20, 18, 2, 2), (20, 18, 3, 2), (20, 18, 4, 1), (20, 18, 5, 1), (20, 18, 6, 1),
   (20, 18, 7, 1), (20, 18, 8, 1), (20, 18, 9, 1), (20, 18, 10, 1), (20, 18, 11, 1),
   (20, 18, 12, 1), (20, 18, 13, 0), (20, 18, 14, 0), (20, 18, 15, 0)]

/-- Triples failing R++ Table B at `σ = 0` (`n = 20`, `M = 16`). -/
def tableRppB_20_none : List (ℕ × ℕ × ℕ) :=
  [(20, 1, 1), (20, 2, 2), (20, 3, 3), (20, 4, 4), (20, 5, 5), (20, 6, 6), (20, 7, 7),
   (20, 8, 8), (20, 9, 9), (20, 10, 10), (20, 11, 11), (20, 12, 12), (20, 13, 13), (20, 14, 14),
   (20, 15, 15), (20, 16, 16), (20, 17, 17), (20, 18, 16), (20, 18, 17), (20, 18, 18)]

set_option maxRecDepth 200000 in
theorem tableA_20_pass :
    ∀ e ∈ tableA_20, WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 1 tableA_20 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_20_max :
    ∀ e ∈ tableA_20,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 1 tableA_20 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableA_20_none_fails :
    ∀ e ∈ tableA_20_none, ¬ WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 1 tableA_20_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_20_pass :
    ∀ e ∈ tableB_20, WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  refine allOKPassTableFast_sound 2 tableB_20 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_20_max :
    ∀ e ∈ tableB_20,
      e.2.2.2 = 24 ∨ ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) := by
  refine allOK_max_sound 2 tableB_20 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableB_20_none_fails :
    ∀ e ∈ tableB_20_none, ¬ WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2 0 := by
  refine allOK_none_sound 2 tableB_20_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_20_pass :
    ∀ e ∈ tableRppA_20, RppAllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 1 16 (by norm_num) tableRppA_20 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_20_max :
    ∀ e ∈ tableRppA_20,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 1 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 1 16 (by norm_num) tableRppA_20 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppA_20_none_fails :
    ∀ e ∈ tableRppA_20_none, ¬ RppAllOK 1 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 1 16 (by norm_num) tableRppA_20_none ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_20_pass :
    ∀ e ∈ tableRppB_20, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  refine rppPassTableFast_sound 2 16 (by norm_num) tableRppB_20 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_20_max :
    ∀ e ∈ tableRppB_20,
      e.2.2.2 = 24 ∨ ¬ RppAllOK 2 e.1 e.2.1 e.2.2.1 (e.2.2.2 + 1) 16 := by
  refine rppAllOK_max_sound 2 16 (by norm_num) tableRppB_20 ?_
  decide +kernel

set_option maxRecDepth 200000 in
theorem tableRppB_20_none_fails :
    ∀ e ∈ tableRppB_20_none, ¬ RppAllOK 2 e.1 e.2.1 e.2.2 0 16 := by
  refine rppAllOK_none_sound 2 16 (by norm_num) tableRppB_20_none ?_
  decide +kernel


end VerifiedTables

/-! ## §5  Combined Tables (`n = 15..20`) & Real Square-Root Examples -/

section CombinedTables

def tableA : List (ℕ × ℕ × ℕ × ℕ) :=
  tableA_15 ++ tableA_16 ++ tableA_17 ++ tableA_18 ++ tableA_19 ++ tableA_20

def tableB : List (ℕ × ℕ × ℕ × ℕ) :=
  tableB_15 ++ tableB_16 ++ tableB_17 ++ tableB_18 ++ tableB_19 ++ tableB_20

def tableRppA : List (ℕ × ℕ × ℕ × ℕ) :=
  tableRppA_15 ++ tableRppA_16 ++ tableRppA_17 ++ tableRppA_18 ++ tableRppA_19 ++ tableRppA_20

def tableRppB : List (ℕ × ℕ × ℕ × ℕ) :=
  tableRppB_15 ++ tableRppB_16 ++ tableRppB_17 ++ tableRppB_18 ++ tableRppB_19 ++ tableRppB_20

theorem tableA_pass :
    ∀ e ∈ tableA, WeightedRounding.Budget.AllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [tableA, List.mem_append] at he
  rcases he with (((((h15 | h16) | h17) | h18) | h19) | h20)
  · exact tableA_15_pass e h15
  · exact tableA_16_pass e h16
  · exact tableA_17_pass e h17
  · exact tableA_18_pass e h18
  · exact tableA_19_pass e h19
  · exact tableA_20_pass e h20

theorem tableB_pass :
    ∀ e ∈ tableB, WeightedRounding.Budget.AllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [tableB, List.mem_append] at he
  rcases he with (((((h15 | h16) | h17) | h18) | h19) | h20)
  · exact tableB_15_pass e h15
  · exact tableB_16_pass e h16
  · exact tableB_17_pass e h17
  · exact tableB_18_pass e h18
  · exact tableB_19_pass e h19
  · exact tableB_20_pass e h20

theorem tableRppA_pass :
    ∀ e ∈ tableRppA, RppAllOK 1 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  intro e he
  simp only [tableRppA, List.mem_append] at he
  rcases he with (((((h15 | h16) | h17) | h18) | h19) | h20)
  · exact tableRppA_15_pass e h15
  · exact tableRppA_16_pass e h16
  · exact tableRppA_17_pass e h17
  · exact tableRppA_18_pass e h18
  · exact tableRppA_19_pass e h19
  · exact tableRppA_20_pass e h20

theorem tableRppB_pass :
    ∀ e ∈ tableRppB, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 16 := by
  intro e he
  simp only [tableRppB, List.mem_append] at he
  rcases he with (((((h15 | h16) | h17) | h18) | h19) | h20)
  · exact tableRppB_15_pass e h15
  · exact tableRppB_16_pass e h16
  · exact tableRppB_17_pass e h17
  · exact tableRppB_18_pass e h18
  · exact tableRppB_19_pass e h19
  · exact tableRppB_20_pass e h20

/-- Example instantiation of a kernel-verified `RppAllOK` entry into the real square-root
inequalities (`RppWithinBudget`) on `(n, j, s, a, M) = (16, 12, 0, 0, 16)` (which fails `AllOK`
even at `σ = 0`). -/
theorem example_rpp_16_12_0 :
    ∀ ρ k : ℕ, 1 ≤ ρ → ρ ≤ 12 - 0 + 1 → 1 ≤ k → k ≤ 16 - 12 - 2 + ρ →
      RppWithinBudget 16 12 ((WeightedRounding.Budget.gq 16 : ℚ) : ℝ)
        ((WeightedRounding.Budget.Rq 16 12 0 : ℚ) : ℝ) k ρ 16 :=
  ((RppAllOK_iff 1 16 12 0 0 16 (by norm_num)).mp
    (tableRppA_16_pass (16, 12, 0, 0) (by decide))).2.2.1

end CombinedTables

/-! ## §6  Targeted Lemma R++ (`M = 64`, `ρmin = 2`) Upgrade Tables (`n = 15..20`) -/

section RppM64Upgrades

/-- Targeted `M = 64` (`ρmin = 2`) upgrade tuples for `n = 15` (`j = 4, a = 21`). -/
def tableRppB_M64_15 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 4, 0, 21), (15, 4, 1, 21), (15, 4, 2, 21), (15, 4, 3, 21)]

set_option maxRecDepth 200000 in
theorem tableRppB_M64_15_pass :
    ∀ e ∈ tableRppB_M64_15, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 := by
  refine rppPassTableFast_sound 2 64 (by norm_num) tableRppB_M64_15 ?_
  decide +kernel

/-- Targeted `M = 64` (`ρmin = 2`) upgrade tuples for `n = 16`
(`(j, a) ∈ {(2, 19), (3, 22), (6, 22), (9, 15)}`). -/
def tableRppB_M64_16 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 2, 0, 19), (16, 2, 1, 19),
   (16, 3, 0, 22), (16, 3, 1, 22), (16, 3, 2, 22),
   (16, 6, 0, 22), (16, 6, 1, 22), (16, 6, 2, 22), (16, 6, 3, 22), (16, 6, 4, 22),
   (16, 6, 5, 22),
   (16, 9, 0, 15), (16, 9, 1, 15), (16, 9, 2, 15), (16, 9, 3, 15), (16, 9, 4, 15),
   (16, 9, 5, 15), (16, 9, 6, 15), (16, 9, 7, 15), (16, 9, 8, 15)]

set_option maxRecDepth 200000 in
theorem tableRppB_M64_16_pass :
    ∀ e ∈ tableRppB_M64_16, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 := by
  refine rppPassTableFast_sound 2 64 (by norm_num) tableRppB_M64_16 ?_
  decide +kernel

/-- Targeted `M = 64` (`ρmin = 2`) upgrade tuples for `n = 17`
(`(j, a) ∈ {(2, 20), (3, 24), (8, 21), (11, 12)}`). -/
def tableRppB_M64_17 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 2, 0, 20), (17, 2, 1, 20),
   (17, 3, 0, 24), (17, 3, 1, 24), (17, 3, 2, 24),
   (17, 8, 0, 21), (17, 8, 1, 21), (17, 8, 2, 21), (17, 8, 3, 21), (17, 8, 4, 21),
   (17, 8, 5, 21), (17, 8, 6, 21), (17, 8, 7, 21),
   (17, 11, 0, 12), (17, 11, 1, 12), (17, 11, 2, 12), (17, 11, 3, 12), (17, 11, 4, 12),
   (17, 11, 5, 12), (17, 11, 6, 12), (17, 11, 7, 12), (17, 11, 8, 12), (17, 11, 9, 12),
   (17, 11, 10, 12)]

set_option maxRecDepth 200000 in
theorem tableRppB_M64_17_pass :
    ∀ e ∈ tableRppB_M64_17, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 := by
  refine rppPassTableFast_sound 2 64 (by norm_num) tableRppB_M64_17 ?_
  decide +kernel

/-- Targeted `M = 64` (`ρmin = 2`) upgrade tuples for `n = 18` (`j = 2, a = 21`). -/
def tableRppB_M64_18 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18, 2, 0, 21), (18, 2, 1, 21)]

set_option maxRecDepth 200000 in
theorem tableRppB_M64_18_pass :
    ∀ e ∈ tableRppB_M64_18, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 := by
  refine rppPassTableFast_sound 2 64 (by norm_num) tableRppB_M64_18 ?_
  decide +kernel

/-- Targeted `M = 64` (`ρmin = 2`) upgrade tuples for `n = 19` (`j = 2, a = 22`). -/
def tableRppB_M64_19 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19, 2, 0, 22), (19, 2, 1, 22)]

set_option maxRecDepth 200000 in
theorem tableRppB_M64_19_pass :
    ∀ e ∈ tableRppB_M64_19, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 := by
  refine rppPassTableFast_sound 2 64 (by norm_num) tableRppB_M64_19 ?_
  decide +kernel

/-- Targeted `M = 64` (`ρmin = 2`) upgrade tuples for `n = 20`
(`(j, a) ∈ {(2, 23), (11, 23), (13, 16)}`). -/
def tableRppB_M64_20 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20, 2, 0, 23), (20, 2, 1, 23),
   (20, 11, 0, 23), (20, 11, 1, 23), (20, 11, 2, 23), (20, 11, 3, 23), (20, 11, 4, 23),
   (20, 11, 5, 23), (20, 11, 6, 23), (20, 11, 7, 23), (20, 11, 8, 23), (20, 11, 9, 23),
   (20, 11, 10, 23),
   (20, 13, 0, 16), (20, 13, 1, 16), (20, 13, 2, 16), (20, 13, 3, 16), (20, 13, 4, 16),
   (20, 13, 5, 16), (20, 13, 6, 16), (20, 13, 7, 16), (20, 13, 8, 16), (20, 13, 9, 16),
   (20, 13, 10, 16), (20, 13, 11, 16), (20, 13, 12, 16)]

set_option maxRecDepth 200000 in
theorem tableRppB_M64_20_pass :
    ∀ e ∈ tableRppB_M64_20, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 := by
  refine rppPassTableFast_sound 2 64 (by norm_num) tableRppB_M64_20 ?_
  decide +kernel

def tableRppB_M64_upgrades : List (ℕ × ℕ × ℕ × ℕ) :=
  tableRppB_M64_15 ++ tableRppB_M64_16 ++ tableRppB_M64_17 ++
    tableRppB_M64_18 ++ tableRppB_M64_19 ++ tableRppB_M64_20

theorem tableRppB_M64_upgrades_pass :
    ∀ e ∈ tableRppB_M64_upgrades, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 64 := by
  intro e he
  simp only [tableRppB_M64_upgrades, List.mem_append] at he
  rcases he with (((((h15 | h16) | h17) | h18) | h19) | h20)
  · exact tableRppB_M64_15_pass e h15
  · exact tableRppB_M64_16_pass e h16
  · exact tableRppB_M64_17_pass e h17
  · exact tableRppB_M64_18_pass e h18
  · exact tableRppB_M64_19_pass e h19
  · exact tableRppB_M64_20_pass e h20

end RppM64Upgrades

/-! ## §7  Targeted Lemma R++ (`M = 128`, `ρmin = 2`) Upgrade Tables (`n = 15..20`) -/

section RppM128Upgrades

/-- Targeted `M = 128` (`ρmin = 2`) upgrade tuples across `n = 15..20` (`s = j - 1`;
smaller `s` values already pass at `M = 16` in `tableRppB_pass`). -/
def tableRppB_M128_upgrades : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 2, 1, 18), (16, 8, 7, 18), (18, 6, 5, 28), (18, 10, 9, 19), (19, 5, 4, 31), (20, 2, 1, 24)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem tableRppB_M128_upgrades_pass :
    ∀ e ∈ tableRppB_M128_upgrades, RppAllOK 2 e.1 e.2.1 e.2.2.1 e.2.2.2 128 := by
  refine rppPassTableFast_sound 2 128 (by norm_num) tableRppB_M128_upgrades ?_
  decide +kernel

end RppM128Upgrades

end LonelyRunner.BudgetTablesExt
