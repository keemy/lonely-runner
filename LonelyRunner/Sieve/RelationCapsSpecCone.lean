module

public import LonelyRunner.Sieve.RelationCapsCore
public import LonelyRunner.Sieve.RelationRankLow
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

/-!
# Universal Spectral-Cone (`|S| = 3, 5`) Algebraic `scCap` Upgrade (Theorem 3C)

Formalizes **Theorem 3C** (`ideas/AUDIT_campaign_a_5_10_nats.md` §3.3 & §5.2):
1. **Part 1 — Fischer Support-`|S|` Inequality:**
   For the normalized Gram matrix `M = D^{-1/2} G D^{-1/2} > 0` (`M_{ii} = 1`), every principal
   submatrix `M_S` (`k = |S| ≥ 2`) satisfies `det(M_S) ≥ det(M) ≥ D_0`, yielding
   `λ_S * ((k - λ_S) / (k - 1))^(k - 1) ≥ D_0` for `λ_S = w / ∑_{i ∈ S} s_i c_i^2`.
2. **Part 2 — Rank-1 Spectral-Cone Bound:**
   Via symmetric eigendecomposition (`Matrix.IsHermitian.spectral_theorem`),
   `(λ_2 - λ_1) (u_1 · y)^2 ≥ λ_2 ‖y‖^2 - yᵀ M y`.
   Combining `q_1 λ_1 + q_2 λ_2 ≤ 1` with `∑ λ_i = j` via weighted AM-GM gives an exact
   zero-duality-gap integer certificate `coneCertHolds` certifying `(u_1 · y)^2 ≥ q` and hence
   `(u' · c)^2 ≥ θ^2` for a sub-unit vector `‖u'‖_2 ≤ 1`.
3. **Part 3 — Spherical Packing for `|S| = 5` & `|S| = 3`:**
   - `|S| = 5`: Cauchy–Schwarz packing `m (θ^2 - 4) ≤ 1`, giving `≤ 2` vectors whenever `θ^2 > 4.50`
     (and `≤ 2 ⌊1/(θ^2 - 4)⌋` for `θ^2 > 4`).
   - `|S| = 3`: Signed Pool-Adjacent-Violators (PAV) Abel-summation majorization + exact
     dominance/conflict branch-and-bound (`coneWt3BnB`), certifying the lookup table
     `coneWt3Cap (j : ℕ) (num den : ℕ) : ℕ` for `j = 3..11` via `decide +kernel`.
4. **Part 4 — Kernel-Verified Universal `scCapCone{12..20}` Tables (`k = 13..21`):**
   Complete profile verifier `checkProfileSCCone` / `checkProfileSCConeFast`, soundness theorem
   `rankR_profile_det_le_of_checkCone`, and unconditional Gram-determinant theorems
   `rankR_det_le_scCapCone{12..20}`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `native_decide`, and zero warnings.
-/

namespace LonelyRunner.RelationCapsSpecCone

open scoped Matrix BigOperators
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.RelationCaps

/-! ## §1. Part 1 — Fischer Support-`|S|` Inequality -/

section FischerSupport

/-- Normalized Gram matrix determinant equals `(gramMat h).det / ∏ s i`. -/
lemma gramMat_normalized_det {j a : ℕ} (h : Fin j → Fin a → ℝ) (s : Fin j → ℝ)
    (hs_pos : ∀ i, 0 < s i) :
    (gramMat (fun i => (1 / Real.sqrt (s i)) • h i)).det =
      (gramMat h).det / ∏ i : Fin j, s i := by
  let e : Fin j → Fin a → ℝ := fun i => (1 / Real.sqrt (s i)) • h i
  let D : Matrix (Fin j) (Fin j) ℝ := Matrix.diagonal (fun i => 1 / Real.sqrt (s i))
  have hE : (Matrix.of e : Matrix (Fin j) (Fin a) ℝ) = D * Matrix.of h := by
    ext i t; simp [e, D, Matrix.diagonal_mul]
  have hgm_of : ∀ (f : Fin j → Fin a → ℝ), gramMat f = Matrix.of f * (Matrix.of f)ᵀ := fun f => by
    ext a₁ a₂; simp [gramMat, dotVec, Matrix.mul_apply]
  change (gramMat e).det = _
  rw [hgm_of e, hgm_of h, hE, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.of h),
    ← Matrix.mul_assoc, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  have hprod_sq : (∏ i : Fin j, 1 / Real.sqrt (s i)) * (∏ i : Fin j, 1 / Real.sqrt (s i)) =
      (∏ i : Fin j, s i)⁻¹ := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [one_div, ← mul_inv, Real.mul_self_sqrt (le_of_lt (hs_pos i))]
  calc (∏ i, 1 / Real.sqrt (s i)) * (Matrix.of h * (Matrix.of h)ᵀ).det * (∏ i, 1 / Real.sqrt (s i))
      = ((∏ i, 1 / Real.sqrt (s i)) * (∏ i, 1 / Real.sqrt (s i))) * (Matrix.of h * (Matrix.of h)ᵀ).det := by ring
    _ = (Matrix.of h * (Matrix.of h)ᵀ).det / ∏ i, s i := by rw [hprod_sq, div_eq_inv_mul]

/-- Normalized vectors have unit `normSq`. -/
lemma normSq_normalized {a : ℕ} (v : Fin a → ℝ) {s : ℝ} (hs_pos : 0 < s) (hs_eq : normSq v = s) :
    normSq ((1 / Real.sqrt s) • v) = 1 := by
  unfold normSq dotVec
  have h1 : ∑ t : Fin a, ((1 / Real.sqrt s) • v) t * ((1 / Real.sqrt s) • v) t =
      (1 / Real.sqrt s) ^ 2 * normSq v := by
    unfold normSq dotVec; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, hs_eq, one_div, inv_pow, Real.sq_sqrt (le_of_lt hs_pos), inv_mul_cancel₀ (ne_of_gt hs_pos)]

/-- **Theorem 3C Part 1a (Fischer Support-`|S|` Principal Submatrix Inequality):**
For any family of unit vectors `e : Fin j → Fin a → ℝ` (`normSq (e i) = 1`) and any subset
`S : Finset (Fin j)` with cardinality `k = S.card` and enumeration `enum : Fin k ↪ Fin j`
onto `S`, we have `det(M) ≤ det(M_S)`. -/
theorem fischer_support_det_le {j a k : ℕ} (e : Fin j → Fin a → ℝ)
    (he_norm : ∀ i : Fin j, normSq (e i) = 1)
    (S : Finset (Fin j)) (hcard : S.card = k)
    (enum : Fin k ↪ Fin j) (henum : ∀ idx : Fin k, enum idx ∈ S) :
    (gramMat e).det ≤ (gramMat (fun idx : Fin k => e (enum idx))).det := by
  classical
  have hk_le : k ≤ j := by
    rw [← hcard]; exact le_trans (Finset.card_le_univ S) (by simp)
  -- Extend `enum : Fin k ↪ Fin j` to a permutation `σ : Equiv.Perm (Fin j)` mapping `< k` to `S`.
  have hS_img : Finset.univ.image enum = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hx; exact henum idx
    · rw [Finset.card_image_of_injective _ enum.injective, Finset.card_univ, Fintype.card_fin, hcard]
  let Sc : Finset (Fin j) := Finset.univ \ S
  have hSc_card : Sc.card = j - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hcard]
  let enumC : Fin (j - k) ≃ Sc := (Fintype.equivFinOfCardEq (by simp [hSc_card])).symm
  let f : Fin j → Fin j := fun idx =>
    if h : idx.1 < k then enum ⟨idx.1, h⟩
    else (enumC ⟨idx.1 - k, by omega⟩).1
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ heq
    dsimp only [f] at heq
    by_cases h1 : a₁.1 < k <;> by_cases h2 : a₂.1 < k
    · simp only [h1, h2, ↓reduceDIte] at heq
      have h' := enum.injective heq
      exact Fin.ext (by simpa using congrArg Fin.val h')
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hm1 : enum ⟨a₁.1, h1⟩ ∈ S := henum _
      have hm2 : (enumC ⟨a₂.1 - k, by omega⟩).1 ∉ S := (Finset.mem_sdiff.mp (enumC _).2).2
      rw [heq] at hm1; exact absurd hm1 hm2
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hm2 : enum ⟨a₂.1, h2⟩ ∈ S := henum _
      have hm1 : (enumC ⟨a₁.1 - k, by omega⟩).1 ∉ S := (Finset.mem_sdiff.mp (enumC _).2).2
      rw [← heq] at hm2; exact absurd hm2 hm1
    · simp only [h1, h2, ↓reduceDIte] at heq
      have h' := enumC.injective (Subtype.ext heq)
      exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
  let σ : Equiv.Perm (Fin j) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hdet_perm : (gramMat (fun idx => e (σ idx))).det = (gramMat e).det := by
    have hsub : gramMat (fun idx => e (σ idx)) = (gramMat e).submatrix σ σ := by ext x y; rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hfisch := gramMat_det_le_prefix_mul_suffix hk_le (fun idx => e (σ idx))
  have hsuf : ∏ m ∈ Finset.univ.filter (fun m : Fin j => k ≤ m.1), normSq (e (σ m)) = 1 :=
    Finset.prod_eq_one fun m _ => he_norm (σ m)
  rw [hsuf, mul_one, hdet_perm] at hfisch
  have hpre : (fun idx : Fin k => e (σ ⟨idx.1, by omega⟩)) = fun idx : Fin k => e (enum idx) := by
    funext idx; change e (f ⟨idx.1, by omega⟩) = e (enum idx); simp [f, idx.2]
  rw [hpre] at hfisch
  exact hfisch

/-- **Theorem 3C Part 1b (Fischer Support-`|S|` Eigenvalue Bound):**
If `c : Fin j → ℝ` has support `S = {i | c i ≠ 0}` of size `k ≥ 2`, `normSq (∑ i, c i • h i) ≤ w`,
and `0 < w < ∑_{i ∈ S} s i * (c i)^2`, then
`(w / sumSC2) * ((k - w / sumSC2) / (k - 1))^(k - 1) ≥ (gramMat h).det / ∏ s i`. -/
theorem fischer_support_lambda_bound {j a : ℕ}
    (h : Fin j → Fin a → ℝ) (s : Fin j → ℝ) (hs_pos : ∀ i, 0 < s i)
    (hs_eq : ∀ i, normSq (h i) = s i)
    (c : Fin j → ℝ)
    {w : ℝ} (hw_pos : 0 < w)
    (hnorm_le : normSq (∑ i : Fin j, c i • h i) ≤ w)
    (hk2 : 2 ≤ (Finset.univ.filter fun i : Fin j => c i ≠ 0).card)
    (hlt : w < ∑ i : Fin j, s i * (c i) ^ 2) :
    let k := (Finset.univ.filter fun i : Fin j => c i ≠ 0).card
    let sumSC2 := ∑ i : Fin j, s i * (c i) ^ 2
    let lamS := w / sumSC2
    (gramMat h).det / ∏ i : Fin j, s i ≤ lamS * (((k : ℝ) - lamS) / ((k : ℝ) - 1)) ^ (k - 1) := by
  classical
  set S := Finset.univ.filter fun i : Fin j => c i ≠ 0
  set k := S.card
  set sumSC2 := ∑ i : Fin j, s i * (c i) ^ 2
  set lamS := w / sumSC2
  have hsum_pos : 0 < sumSC2 := lt_trans hw_pos hlt
  have hlam_pos : 0 < lamS := div_pos hw_pos hsum_pos
  have hlam_lt1 : lamS < 1 := (div_lt_one hsum_pos).mpr hlt
  let eqv : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [k])).symm
  let enum : Fin k ↪ Fin j := ⟨fun idx => (eqv idx).1, fun a₁ a₂ heq => eqv.injective (Subtype.ext heq)⟩
  let e : Fin j → Fin a → ℝ := fun i => (1 / Real.sqrt (s i)) • h i
  have he_norm : ∀ i, normSq (e i) = 1 := fun i => normSq_normalized (h i) (hs_pos i) (hs_eq i)
  have hfisch_det : (gramMat h).det / ∏ i : Fin j, s i ≤
      (gramMat (fun idx : Fin k => h (enum idx))).det / ∏ idx : Fin k, s (enum idx) := by
    rw [← gramMat_normalized_det h s hs_pos,
        ← gramMat_normalized_det (fun idx => h (enum idx)) (fun idx => s (enum idx)) (fun idx => hs_pos _)]
    exact fischer_support_det_le e he_norm S rfl enum (fun idx => (eqv idx).2)
  have hcomb_eq : (∑ idx : Fin k, c (enum idx) • h (enum idx)) = ∑ i : Fin j, c i • h i := by
    have hsum_S : ∑ i : Fin j, c i • h i = ∑ i ∈ S, c i • h i := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro i _ hi
      have h0 : c i = 0 := by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [h0]
    rw [hsum_S]
    refine Finset.sum_bij (fun idx _ => enum idx) (fun idx _ => (eqv idx).2)
      (fun _ _ _ _ heq => enum.injective heq)
      (fun i hi => ⟨eqv.symm ⟨i, hi⟩, Finset.mem_univ _, by change (eqv (eqv.symm ⟨i, hi⟩)).1 = i; simp⟩)
      (fun _ _ => rfl)
  have hsumSC2_eq : ∑ idx : Fin k, s (enum idx) * (c (enum idx)) ^ 2 = sumSC2 := by
    have hsum_S : sumSC2 = ∑ i ∈ S, s i * (c i) ^ 2 := by
      dsimp only [sumSC2]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro i _ hi
      have h0 : c i = 0 := by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [h0]
    rw [hsum_S]
    refine Finset.sum_bij (fun idx _ => enum idx) (fun idx _ => (eqv idx).2)
      (fun _ _ _ _ heq => enum.injective heq)
      (fun i hi => ⟨eqv.symm ⟨i, hi⟩, Finset.mem_univ _, by change (eqv (eqv.symm ⟨i, hi⟩)).1 = i; simp⟩)
      (fun _ _ => rfl)
  -- Contradiction via `weighted_sq_le_of_det_ratio` with a slightly larger `ℓ ∈ (lamS, 1]`!
  dsimp only
  by_contra hbad
  push Not at hbad
  let f : ℝ → ℝ := fun t => t * (((k : ℝ) - t) / ((k : ℝ) - 1)) ^ (k - 1)
  have hf_cont : Continuous f := by fun_prop
  have hlt_det : f lamS < (gramMat (fun idx : Fin k => h (enum idx))).det / ∏ idx : Fin k, s (enum idx) :=
    lt_of_lt_of_le hbad hfisch_det
  have hev := (hf_cont.continuousAt.eventually (gt_mem_nhds hlt_det))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε_pos, hε⟩ := hev
  set δ := min (ε / 2) ((1 - lamS) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  set ℓ := lamS + δ
  have hℓ_pos : 0 < ℓ := by linarith
  have hℓ_le1 : ℓ ≤ 1 := by
    have : δ ≤ (1 - lamS) / 2 := min_le_right _ _
    linarith
  have hdist : dist ℓ lamS < ε := by
    rw [Real.dist_eq, show ℓ - lamS = δ by ring, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hfℓ : f ℓ < (gramMat (fun idx : Fin k => h (enum idx))).det / ∏ idx : Fin k, s (enum idx) := hε hdist
  have hwq := weighted_sq_le_of_det_ratio (by omega : 1 ≤ k)
    (fun idx => h (enum idx)) (fun idx => s (enum idx)) (fun idx => hs_pos _) (fun idx => hs_eq _)
    hℓ_pos hℓ_le1 (Or.inr (le_of_lt hfℓ)) (fun idx => c (enum idx))
  rw [hcomb_eq, hsumSC2_eq] at hwq
  have hlw : w < ℓ * sumSC2 := by
    have : lamS * sumSC2 = w := div_mul_cancel₀ w (ne_of_gt hsum_pos)
    nlinarith
  linarith

/-- Exact integer Fischer support-`k` feasibility predicate:
`T * sumSC2^k * (k - 1)^(k - 1) ≤ w * (k * sumSC2 - w)^(k - 1) * p` (true if `k ≤ 1` or `w ≥ sumSC2`). -/
def fischerSupportOk (k w sumSC2 T p : ℕ) : Bool :=
  if k ≤ 1 || sumSC2 ≤ w then true
  else decide (T * sumSC2 ^ k * (k - 1) ^ (k - 1) ≤ w * (k * sumSC2 - w) ^ (k - 1) * p)

/-- Soundness of `fischerSupportOk`: every integer combination `c : Fin j → ℤ` with
`normSq (∑ c_i h_i) ≤ w` and `(gramMat h).det / ∏ s_i ≥ T / p` passes `fischerSupportOk`. -/
theorem fischerSupportOk_sound {j a : ℕ}
    (h : Fin j → Fin a → ℝ) (s : Fin j → ℕ) (hs_pos : ∀ i, 0 < s i)
    (hs_eq : ∀ i, normSq (h i) = (s i : ℝ))
    {T p w : ℕ} (hp_pos : 0 < p) (hw_pos : 0 < w)
    (hratio : (T : ℝ) / (p : ℝ) ≤ (gramMat h).det / ∏ i : Fin j, (s i : ℝ))
    (c : Fin j → ℤ)
    (hnorm_le : normSq (∑ i : Fin j, (c i : ℝ) • h i) ≤ (w : ℝ)) :
    let k := (Finset.univ.filter fun i : Fin j => c i ≠ 0).card
    let sumSC2 := ∑ i : Fin j, s i * (c i).natAbs ^ 2
    fischerSupportOk k w sumSC2 T p = true := by
  classical
  dsimp only [fischerSupportOk]
  set k := (Finset.univ.filter fun i : Fin j => c i ≠ 0).card
  set sumSC2 := ∑ i : Fin j, s i * (c i).natAbs ^ 2
  split_ifs with htriv
  · rfl
  simp only [decide_eq_true_eq]
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at htriv
  have hk2 : 2 ≤ k := by omega
  have hw_lt : w < sumSC2 := by omega
  have hfil_eq : (Finset.univ.filter fun i : Fin j => (c i : ℝ) ≠ 0) =
      Finset.univ.filter fun i : Fin j => c i ≠ 0 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Int.cast_eq_zero]
  have hsum_cast : ∑ i : Fin j, (s i : ℝ) * (c i : ℝ) ^ 2 = (sumSC2 : ℝ) := by
    dsimp only [sumSC2]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  have hfb := fischer_support_lambda_bound h (fun i => (s i : ℝ))
    (fun i => Nat.cast_pos.mpr (hs_pos i)) hs_eq (fun i => (c i : ℝ))
    (Nat.cast_pos.mpr hw_pos) hnorm_le (by rwa [hfil_eq]) (by rw [hsum_cast]; exact_mod_cast hw_lt)
  rw [hfil_eq, hsum_cast] at hfb
  have hle : (T : ℝ) / (p : ℝ) ≤
      ((w : ℝ) / (sumSC2 : ℝ)) * (((k : ℝ) - (w : ℝ) / (sumSC2 : ℝ)) / ((k : ℝ) - 1)) ^ (k - 1) :=
    le_trans hratio hfb
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hsumR : (0 : ℝ) < (sumSC2 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1R : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hdenR : (0 : ℝ) < (sumSC2 : ℝ) ^ k * ((k : ℝ) - 1) ^ (k - 1) := by positivity
  have hrew : ((w : ℝ) / (sumSC2 : ℝ)) * (((k : ℝ) - (w : ℝ) / (sumSC2 : ℝ)) / ((k : ℝ) - 1)) ^ (k - 1) =
      ((w : ℝ) * ((k : ℝ) * (sumSC2 : ℝ) - (w : ℝ)) ^ (k - 1)) / ((sumSC2 : ℝ) ^ k * ((k : ℝ) - 1) ^ (k - 1)) := by
    have hdiv : ((k : ℝ) - (w : ℝ) / (sumSC2 : ℝ)) / ((k : ℝ) - 1) =
        ((k : ℝ) * (sumSC2 : ℝ) - (w : ℝ)) / ((sumSC2 : ℝ) * ((k : ℝ) - 1)) := by
      field_simp [ne_of_gt hsumR, ne_of_gt hk1R]
    have hpow : (sumSC2 : ℝ) ^ k = (sumSC2 : ℝ) * (sumSC2 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hdiv, div_pow, mul_pow, hpow]; ring
  rw [hrew, div_le_div_iff₀ hpR hdenR] at hle
  have hcast_lhs : ((T * sumSC2 ^ k * (k - 1) ^ (k - 1) : ℕ) : ℝ) =
      (T : ℝ) * ((sumSC2 : ℝ) ^ k * ((k : ℝ) - 1) ^ (k - 1)) := by
    push_cast; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcast_rhs : ((w * (k * sumSC2 - w) ^ (k - 1) * p : ℕ) : ℝ) =
      ((w : ℝ) * ((k : ℝ) * (sumSC2 : ℝ) - (w : ℝ)) ^ (k - 1)) * (p : ℝ) := by
    have hw_le_ks : w ≤ k * sumSC2 := by nlinarith
    push_cast; rw [Nat.cast_sub hw_le_ks]; push_cast; ring
  have hR : ((T * sumSC2 ^ k * (k - 1) ^ (k - 1) : ℕ) : ℝ) ≤
      ((w * (k * sumSC2 - w) ^ (k - 1) * p : ℕ) : ℝ) := by
    rw [hcast_lhs, hcast_rhs]; exact hle
  exact_mod_cast hR

end FischerSupport

/-! ## §2. Part 2 — Rank-1 Spectral-Cone Bound & AM-GM Dual Certificate -/

section SpectralCone

/-- Quadratic form of a Gram matrix equals `normSq (∑ i, y i • e i)`. -/
lemma gramMat_quadForm_eq_normSq {j a : ℕ} (e : Fin j → Fin a → ℝ) (y : Fin j → ℝ) :
    ∑ i : Fin j, ∑ k : Fin j, y i * gramMat e i k * y k = normSq (∑ i : Fin j, y i • e i) := by
  unfold gramMat normSq dotVec
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ i : Fin j, ∑ k : Fin j, y i * (∑ t : Fin a, e i t * e k t) * y k
      = ∑ i : Fin j, ∑ k : Fin j, ∑ t : Fin a, (y i * e i t) * (y k * e k t) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ t : Fin a, ∑ i : Fin j, ∑ k : Fin j, (y i * e i t) * (y k * e k t) := by
          calc ∑ i : Fin j, ∑ k : Fin j, ∑ t : Fin a, (y i * e i t) * (y k * e k t)
              = ∑ i : Fin j, ∑ t : Fin a, ∑ k : Fin j, (y i * e i t) * (y k * e k t) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ t : Fin a, ∑ i : Fin j, ∑ k : Fin j, (y i * e i t) * (y k * e k t) :=
                  Finset.sum_comm
    _ = ∑ t : Fin a, (∑ i : Fin j, y i * e i t) * (∑ k : Fin j, y k * e k t) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

/-- `gramMat e` is symmetric (`IsHermitian`) and `PosDef` whenever `e` is linearly independent. -/
lemma gramMat_posDef_of_linearIndependent {j a : ℕ} {e : Fin j → Fin a → ℝ}
    (he_li : LinearIndependent ℝ e) : (gramMat e).PosDef := by
  have hH : (gramMat e).IsHermitian := by
    ext i k; simp [gramMat, dotVec, mul_comm]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hH, fun y hy => ?_⟩
  have hq : star y ⬝ᵥ (gramMat e).mulVec y = normSq (∑ i : Fin j, y i • e i) := by
    rw [← gramMat_quadForm_eq_normSq]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hq]
  have hne : (∑ i : Fin j, y i • e i) ≠ 0 := by
    intro h0
    apply hy
    funext i
    exact Fintype.linearIndependent_iff.mp he_li y h0 i
  have hnn : 0 ≤ normSq (∑ i : Fin j, y i • e i) := normSq_nonneg _
  have hne0 : normSq (∑ i : Fin j, y i • e i) ≠ 0 := by
    intro h0
    apply hne; funext t
    have ht : ((∑ i : Fin j, y i • e i) t) * ((∑ i : Fin j, y i • e i) t) = 0 := by
      have hge := Finset.single_le_sum (f := fun s : Fin a =>
          (∑ i : Fin j, y i • e i) s * (∑ i : Fin j, y i • e i) s)
        (fun s _ => mul_self_nonneg _) (Finset.mem_univ t)
      have hnn_t := mul_self_nonneg ((∑ i : Fin j, y i • e i) t)
      change ∑ s : Fin a, (∑ i : Fin j, y i • e i) s * (∑ i : Fin j, y i • e i) s = 0 at h0
      linarith
    exact mul_self_eq_zero.mp ht
  exact lt_of_le_of_ne hnn (Ne.symm hne0)

/-- **Theorem 3C Part 2a (Rank-1 Spectral-Cone Inequality via `Matrix.IsHermitian.spectral_theorem`):**
For any `j ≥ 2` and positive-definite symmetric matrix `M : Matrix (Fin j) (Fin j) ℝ` with
`M.trace = j`, there exist eigenvalues `0 < λ₁ ≤ λ₂`, remaining eigenvalues `μ : Fin (j - 2) → ℝ`
with `∀ m, λ₂ ≤ μ m`, and a unit eigenvector `u₁ : Fin j → ℝ` (`∑ i, (u₁ i)^2 = 1`) such that:
1. `λ₁ + λ₂ + ∑ m, μ m = j`,
2. `λ₁ * λ₂ * ∏ m, μ m = M.det`,
3. for every `y : Fin j → ℝ`,
   `(λ₂ - λ₁) * (∑ i, u₁ i * y i)^2 ≥ λ₂ * (∑ i, (y i)^2) - ∑ i, ∑ k, y i * M i k * y k`. -/
theorem spectral_cone_rank1_ineq {j : ℕ} (hj2 : 2 ≤ j)
    {M : Matrix (Fin j) (Fin j) ℝ} (hM : M.PosDef) (htr : M.trace = (j : ℝ)) :
    ∃ (lam1 lam2 : ℝ) (μ : Fin (j - 2) → ℝ) (u1 : Fin j → ℝ),
      0 < lam1 ∧ lam1 ≤ lam2 ∧ (∀ m : Fin (j - 2), lam2 ≤ μ m) ∧
      (∑ i : Fin j, (u1 i) ^ 2 = 1) ∧
      (lam1 + lam2 + ∑ m : Fin (j - 2), μ m = (j : ℝ)) ∧
      (lam1 * lam2 * ∏ m : Fin (j - 2), μ m = M.det) ∧
      (∀ y : Fin j → ℝ,
        lam2 * (∑ i : Fin j, (y i) ^ 2) - (∑ i : Fin j, ∑ k : Fin j, y i * M i k * y k) ≤
          (lam2 - lam1) * (∑ i : Fin j, u1 i * y i) ^ 2) := by
  classical
  have hH : M.IsHermitian := hM.isHermitian
  let ev : Fin j → ℝ := hH.eigenvalues
  have hev_pos : ∀ i : Fin j, 0 < ev i := fun i => hM.eigenvalues_pos i
  -- Sort the eigenvalues in nondecreasing order via `Tuple.sort ev : Equiv.Perm (Fin j)`.
  let σ : Equiv.Perm (Fin j) := Tuple.sort ev
  have hmono : Monotone (ev ∘ σ) := Tuple.monotone_sort ev
  let lam1 : ℝ := ev (σ ⟨0, by omega⟩)
  let lam2 : ℝ := ev (σ ⟨1, by omega⟩)
  let μ : Fin (j - 2) → ℝ := fun m => ev (σ ⟨m.1 + 2, by omega⟩)
  let b := hH.eigenvectorBasis
  let u1 : Fin j → ℝ := fun i => (b (σ ⟨0, by omega⟩)).ofLp i
  have hlam1_pos : 0 < lam1 := hev_pos _
  have hlam12 : lam1 ≤ lam2 := hmono (Fin.mk_le_mk.mpr (by omega))
  have hμ_ge : ∀ m : Fin (j - 2), lam2 ≤ μ m := fun m =>
    hmono (Fin.mk_le_mk.mpr (by omega))
  have hu1_norm : ∑ i : Fin j, (u1 i) ^ 2 = 1 := by
    have hn : ‖b (σ ⟨0, by omega⟩)‖ = 1 := b.orthonormal.1 _
    have hsq : ‖b (σ ⟨0, by omega⟩)‖ ^ 2 = ∑ i : Fin j, (u1 i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [u1, Real.norm_eq_abs, sq_abs]
    linarith [show ‖b (σ ⟨0, by omega⟩)‖ ^ 2 = 1 by rw [hn]; ring]
  have htr_ev : ∑ i : Fin j, ev (σ i) = (j : ℝ) := by
    have h1 := hH.trace_eq_sum_eigenvalues
    rw [htr] at h1
    have hperm : ∑ i : Fin j, ev (σ i) = ∑ i : Fin j, ev i := Equiv.sum_comp σ ev
    rw [hperm]; simpa [ev] using h1.symm
  have hdet_ev : ∏ i : Fin j, ev (σ i) = M.det := by
    have h1 := hH.det_eq_prod_eigenvalues
    have hperm : ∏ i : Fin j, ev (σ i) = ∏ i : Fin j, ev i := Equiv.prod_comp σ ev
    rw [hperm]; simpa [ev] using h1.symm
  have hsum_split : lam1 + lam2 + ∑ m : Fin (j - 2), μ m = ∑ i : Fin j, ev (σ i) := by
    have h0 : (⟨0, by omega⟩ : Fin j) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin j))]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0.symm, Finset.mem_univ (⟨1, by omega⟩ : Fin j)⟩)]
    rw [add_assoc]; congr 1; congr 1
    refine Finset.sum_bij (fun (m : Fin (j - 2)) _ => (⟨m.1 + 2, by omega⟩ : Fin j))
      (fun m _ => Finset.mem_erase.mpr ⟨by simp, Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩⟩)
      (fun a₁ _ a₂ _ heq => Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
      (fun i hi => by
        have hne1 : i ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hi).1
        have hne0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hi2 : 2 ≤ i.1 := by
          have : i.1 ≠ 0 := fun h => hne0 (Fin.ext h)
          have : i.1 ≠ 1 := fun h => hne1 (Fin.ext h)
          omega
        exact ⟨⟨i.1 - 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun _ _ => rfl)
  have hprod_split : lam1 * lam2 * ∏ m : Fin (j - 2), μ m = ∏ i : Fin j, ev (σ i) := by
    have h0 : (⟨0, by omega⟩ : Fin j) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin j))]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h0.symm, Finset.mem_univ (⟨1, by omega⟩ : Fin j)⟩)]
    rw [mul_assoc]; congr 1; congr 1
    refine Finset.prod_bij (fun (m : Fin (j - 2)) _ => (⟨m.1 + 2, by omega⟩ : Fin j))
      (fun m _ => Finset.mem_erase.mpr ⟨by simp, Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩⟩)
      (fun a₁ _ a₂ _ heq => Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
      (fun i hi => by
        have hne1 : i ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hi).1
        have hne0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hi2 : 2 ≤ i.1 := by
          have : i.1 ≠ 0 := fun h => hne0 (Fin.ext h)
          have : i.1 ≠ 1 := fun h => hne1 (Fin.ext h)
          omega
        exact ⟨⟨i.1 - 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun _ _ => rfl)
  refine ⟨lam1, lam2, μ, u1, hlam1_pos, hlam12, hμ_ge, hu1_norm,
    hsum_split.trans htr_ev, hprod_split.trans hdet_ev, fun y => ?_⟩
  -- Spectral expansion of `yᵀ M y` via `hH.spectral_theorem`!
  let yE : EuclideanSpace ℝ (Fin j) := WithLp.toLp 2 y
  let z : Fin j → ℝ := fun a => ∑ i : Fin j, (b (σ a)).ofLp i * y i
  -- Parseval identity: `∑ a, (z a)^2 = ∑ i, (y i)^2`.
  have hz_inner : ∀ a : Fin j, z a = @inner ℝ _ _ (b (σ a)) yE := fun a => by
    simp only [z, yE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, mul_comm]
  have hparseval : ∑ a : Fin j, (z a) ^ 2 = ∑ i : Fin j, (y i) ^ 2 := by
    have h1 : ∑ a : Fin j, (z a) ^ 2 = ∑ a : Fin j, ‖@inner ℝ _ _ (b a) yE‖ ^ 2 := by
      have hperm : ∑ a : Fin j, (z a) ^ 2 = ∑ a : Fin j, (@inner ℝ _ _ (b (σ a)) yE) ^ 2 :=
        Finset.sum_congr rfl fun a _ => by rw [hz_inner]
      rw [hperm, Equiv.sum_comp σ (fun a => (@inner ℝ _ _ (b a) yE) ^ 2)]
      refine Finset.sum_congr rfl fun a _ => by simp [Real.norm_eq_abs, sq_abs]
    rw [h1, b.sum_sq_norm_inner_right yE, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by simp [yE, Real.norm_eq_abs, sq_abs]
  -- Spectral quadratic form identity: `∑ i, ∑ k, y i * M i k * y k = ∑ a, ev (σ a) * (z a)^2`.
  have hspec_quad : ∑ i : Fin j, ∑ k : Fin j, y i * M i k * y k = ∑ a : Fin j, ev (σ a) * (z a) ^ 2 := by
    have hst := hH.spectral_theorem
    have hM_entry : ∀ i k : Fin j, M i k = ∑ a : Fin j, ev a * (b a).ofLp i * (b a).ofLp k := fun i k => by
      let U : Matrix (Fin j) (Fin j) ℝ := hH.eigenvectorUnitary
      have hM_mul : M = U * Matrix.diagonal ev * Uᵀ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hst
      rw [hM_mul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      have hU : ∀ t : Fin j, U t a = (b a).ofLp t := fun t =>
        Matrix.IsHermitian.eigenvectorUnitary_apply hH t a
      rw [hU i, hU k]; ring
    calc ∑ i : Fin j, ∑ k : Fin j, y i * M i k * y k
        = ∑ i : Fin j, ∑ k : Fin j, ∑ a : Fin j, ev a * ((b a).ofLp i * y i) * ((b a).ofLp k * y k) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
            rw [hM_entry i k, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a : Fin j, ev a * (∑ i : Fin j, (b a).ofLp i * y i) * (∑ k : Fin j, (b a).ofLp k * y k) := by
            have hswap : ∑ i : Fin j, ∑ a : Fin j, ∑ k : Fin j,
                  ev a * ((b a).ofLp i * y i) * ((b a).ofLp k * y k) =
                ∑ a : Fin j, ∑ i : Fin j, ∑ k : Fin j,
                  ev a * ((b a).ofLp i * y i) * ((b a).ofLp k * y k) := Finset.sum_comm
            calc ∑ i : Fin j, ∑ k : Fin j, ∑ a : Fin j,
                    ev a * ((b a).ofLp i * y i) * ((b a).ofLp k * y k)
                = ∑ i : Fin j, ∑ a : Fin j, ∑ k : Fin j,
                    ev a * ((b a).ofLp i * y i) * ((b a).ofLp k * y k) :=
                    Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ a : Fin j, ∑ i : Fin j, ∑ k : Fin j,
                    ev a * ((b a).ofLp i * y i) * ((b a).ofLp k * y k) := hswap
              _ = ∑ a : Fin j, ev a * (∑ i : Fin j, (b a).ofLp i * y i) * (∑ k : Fin j, (b a).ofLp k * y k) := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    symm
                    rw [Finset.mul_sum (a := ev a), Finset.sum_mul]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Finset.mul_sum]
      _ = ∑ a : Fin j, ev a * (∑ i : Fin j, (b a).ofLp i * y i) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a : Fin j, ev (σ a) * (z a) ^ 2 := by
            symm; exact Equiv.sum_comp σ (fun a => ev a * (∑ i : Fin j, (b a).ofLp i * y i) ^ 2)
  rw [hspec_quad, ← hparseval]
  have hge_rest : ∀ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin j),
      lam2 * (z a) ^ 2 ≤ ev (σ a) * (z a) ^ 2 := fun a ha => by
    have ha0 : a ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp ha).1
    have ha1 : (⟨1, by omega⟩ : Fin j) ≤ a := Fin.mk_le_mk.mpr (by
      have : a.1 ≠ 0 := fun h => ha0 (Fin.ext h); omega)
    exact mul_le_mul_of_nonneg_right (hmono ha1) (sq_nonneg _)
  have hsum_ge : lam1 * (z ⟨0, by omega⟩) ^ 2 + lam2 * ∑ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin j), (z a) ^ 2 ≤
      ∑ a : Fin j, ev (σ a) * (z a) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun a => ev (σ a) * (z a) ^ 2) (Finset.mem_univ (⟨0, by omega⟩ : Fin j)),
        Finset.mul_sum]
    exact add_le_add_right (Finset.sum_le_sum hge_rest) _
  have hsplit_z : (z ⟨0, by omega⟩) ^ 2 + ∑ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin j), (z a) ^ 2 =
      ∑ a : Fin j, (z a) ^ 2 :=
    Finset.add_sum_erase Finset.univ (fun a => (z a) ^ 2) (Finset.mem_univ (⟨0, by omega⟩ : Fin j))
  have hz0 : z ⟨0, by omega⟩ = ∑ i : Fin j, u1 i * y i := rfl
  rw [← hz0]
  nlinarith

/-- Pure-`ℕ` structural doubling search for an upper bound `hi` on the positive root `m*` of
`A * m^2 + BM_pos * m = C1M + BM_neg * m` (zero `Nat.sqrt` calls for fast kernel reduction). -/
def coneRootBracket (A BM_pos BM_neg C1M : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, hi => (lo, hi)
  | fuel + 1, lo, hi =>
    if A * hi * hi + BM_pos * hi ≤ C1M + BM_neg * hi then
      coneRootBracket A BM_pos BM_neg C1M fuel hi (hi * 2)
    else (lo, hi)

/-- Pure-`ℕ` structural binary search for `⌊m*⌋` on `[lo, hi]`. -/
def coneRootSearch (A BM_pos BM_neg C1M : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if A * mid * mid + BM_pos * mid ≤ C1M + BM_neg * mid then
        coneRootSearch A BM_pos BM_neg C1M fuel mid hi
      else
        coneRootSearch A BM_pos BM_neg C1M fuel lo mid

/-- Exact AM-GM dual certificate for the Rank-1 Spectral-Cone Bound (Theorem 3C Part 2b):
checks whether `∃ m ∈ {m0, m0 + 1}` (`μ = m / 1000`) proving
`((μ + j) / j)^j < (1 + μ q₁) (1 + μ q₂) (T / p)`. -/
def coneCertHolds (j sNum sDen qNum qDen T p : ℕ) : Bool :=
  if j ≤ 2 || sNum ≤ sDen || qNum == 0 || sNum * qDen ≤ qNum * sDen then false
  else
    let D := 2 * sDen * qDen
    let S_D := 2 * sNum * qDen
    let q_D := 2 * qNum * sDen
    let q1 := if S_D ≤ 2 * q_D then q_D else S_D / 2
    let q2 := if S_D ≤ 2 * q_D then S_D - q_D else S_D / 2
    let M : ℕ := 1000
    let A : ℕ := (j - 2) * q1 * q2
    let bPos : ℕ := (j - 1) * S_D * D
    let bNeg : ℕ := 2 * j * q1 * q2
    let BM_pos : ℕ := if bNeg ≤ bPos then (bPos - bNeg) * M else 0
    let BM_neg : ℕ := if bPos < bNeg then (bNeg - bPos) * M else 0
    let C1M : ℕ := j * (S_D - D) * D * (M * M)
    let (lo, hi) := coneRootBracket A BM_pos BM_neg C1M 24 0 1024
    let m0 : ℕ := coneRootSearch A BM_pos BM_neg C1M 26 lo hi
    let MD := M * D
    let Mj := M * j
    let MjPow := Mj ^ j
    let checkM (m : ℕ) : Bool :=
      decide ((m + Mj) ^ j * (MD * MD) * p < MjPow * (MD + m * q1) * (MD + m * q2) * T)
    checkM m0 || checkM (m0 + 1)

/-- **Soundness of `coneCertHolds` (Zero-Duality-Gap Weighted AM-GM Proof):**
If `coneCertHolds j sNum sDen qNum qDen T p = true`, and `M` has eigenvalues
`0 < λ₁ ≤ λ₂ ≤ μ_m` with `λ₁ + λ₂ + ∑ μ_m = j`, `λ₁ λ₂ ∏ μ_m ≥ T / p`, and
`(λ₂ - λ₁) (u₁ · y)^2 ≥ λ₂ (sNum / sDen) - 1`, then `(u₁ · y)^2 ≥ qNum / qDen`! -/
theorem cone_dot_sq_ge_of_cert {j sNum sDen qNum qDen T p : ℕ}
    (hp_pos : 0 < p) (hsDen_pos : 0 < sDen) (hqDen_pos : 0 < qDen)
    (hcert : coneCertHolds j sNum sDen qNum qDen T p = true)
    {lam1 lam2 : ℝ} {μ : Fin (j - 2) → ℝ}
    (hlam1_pos : 0 < lam1) (hlam12 : lam1 ≤ lam2) (hμ_ge : ∀ m, lam2 ≤ μ m)
    (htr : lam1 + lam2 + ∑ m : Fin (j - 2), μ m = (j : ℝ))
    (hdet : (T : ℝ) / (p : ℝ) ≤ lam1 * lam2 * ∏ m : Fin (j - 2), μ m)
    {dotSq : ℝ}
    (hcone : lam2 * ((sNum : ℝ) / (sDen : ℝ)) - 1 ≤ (lam2 - lam1) * dotSq) :
    (qNum : ℝ) / (qDen : ℝ) ≤ dotSq := by
  unfold coneCertHolds at hcert
  by_cases hguard : (j ≤ 2 || sNum ≤ sDen || qNum == 0 || sNum * qDen ≤ qNum * sDen) = true
  · rw [hguard] at hcert; simp only [↓reduceIte, Bool.false_eq_true] at hcert
  have hgf : (j ≤ 2 || sNum ≤ sDen || qNum == 0 || sNum * qDen ≤ qNum * sDen) = false :=
    Bool.eq_false_iff.mpr hguard
  rw [hgf] at hcert
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hcert
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hgf
  obtain ⟨⟨⟨hj3_n, hs_gt_n⟩, hq_ne0⟩, hq_lt_s_n⟩ := hgf
  have hj3 : 3 ≤ j := by omega
  have hs_gt : sDen < sNum := by omega
  have hq_lt_s : qNum * sDen < sNum * qDen := by omega
  set D := 2 * sDen * qDen
  set S_D := 2 * sNum * qDen
  set q_D := 2 * qNum * sDen
  set q1 := if S_D ≤ 2 * q_D then q_D else S_D / 2
  set q2 := if S_D ≤ 2 * q_D then S_D - q_D else S_D / 2
  have hD_pos : 0 < D := by positivity
  have hS_even : 2 * (S_D / 2) = S_D := by
    dsimp only [S_D]; rw [mul_assoc]; omega
  have hq1_add_q2 : q1 + q2 = S_D := by
    dsimp only [q1, q2]
    split_ifs with h
    · have : q_D < S_D := by dsimp only [q_D, S_D]; nlinarith
      omega
    · omega
  -- Extract the witness `m : ℕ` from `hcert`.
  have hm_ex : ∃ m : ℕ, (m + 1000 * j) ^ j * (1000 * D * (1000 * D)) * p <
      (1000 * j) ^ j * (1000 * D + m * q1) * (1000 * D + m * q2) * T := by
    rcases hcert with h1 | h2
    · exact ⟨_, h1⟩
    · exact ⟨_, h2⟩
  obtain ⟨m, hm_ineq⟩ := hm_ex
  -- Suppose for contradiction `dotSq < qNum / qDen`.
  by_contra hlt
  push Not at hlt
  -- Step 1: Deduce `(q_D / D) * lam1 + ((S_D - q_D) / D) * lam2 ≤ 1`, hence `(q1/D) * lam1 + (q2/D) * lam2 ≤ 1`.
  have hlin0 : ((qNum : ℝ) / (qDen : ℝ)) * lam1 +
      ((sNum : ℝ) / (sDen : ℝ) - (qNum : ℝ) / (qDen : ℝ)) * lam2 ≤ 1 := by
    have hdiff_nn : 0 ≤ lam2 - lam1 := sub_nonneg.mpr hlam12
    have hmul : (lam2 - lam1) * dotSq ≤ (lam2 - lam1) * ((qNum : ℝ) / (qDen : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hlt) hdiff_nn
    linarith
  have hD_R : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hS_ratio : (S_D : ℝ) / (D : ℝ) = (sNum : ℝ) / (sDen : ℝ) := by
    dsimp only [S_D, D]; push_cast
    have h1 : (sDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (qDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [h1, h2]
  have hq_ratio : (q_D : ℝ) / (D : ℝ) = (qNum : ℝ) / (qDen : ℝ) := by
    dsimp only [q_D, D]; push_cast
    have h1 : (sDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (qDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [h1, h2]
  have hlin : ((q1 : ℝ) / (D : ℝ)) * lam1 + ((q2 : ℝ) / (D : ℝ)) * lam2 ≤ 1 := by
    dsimp only [q1, q2]
    split_ifs with h
    · have hqD_le : q_D ≤ S_D := by dsimp only [q_D, S_D]; nlinarith
      have hsub : ((S_D - q_D : ℕ) : ℝ) / (D : ℝ) = (sNum : ℝ) / (sDen : ℝ) - (qNum : ℝ) / (qDen : ℝ) := by
        rw [Nat.cast_sub hqD_le, sub_div, hS_ratio, hq_ratio]
      rw [hq_ratio, hsub]; exact hlin0
    · have hhalf : ((S_D / 2 : ℕ) : ℝ) / (D : ℝ) = ((sNum : ℝ) / (sDen : ℝ)) / 2 := by
        have h1 : (2 : ℝ) * ((S_D / 2 : ℕ) : ℝ) = (S_D : ℝ) := by exact_mod_cast hS_even
        rw [← hS_ratio]; linarith [show ((S_D / 2 : ℕ) : ℝ) / (D : ℝ) = (S_D : ℝ) / (D : ℝ) / 2 by
          rw [← h1]; ring]
      rw [hhalf]
      have h2q : 2 * ((qNum : ℝ) / (qDen : ℝ)) ≤ (sNum : ℝ) / (sDen : ℝ) := by
        have hlt2 : 2 * q_D < S_D := by omega
        have hlt2R : 2 * (q_D : ℝ) < (S_D : ℝ) := by exact_mod_cast hlt2
        have hdiv := div_lt_div_of_pos_right hlt2R hD_R
        rw [mul_div_assoc, hq_ratio, hS_ratio] at hdiv
        linarith
      have hdiff : 0 ≤ (lam2 - lam1) * ((sNum : ℝ) / (sDen : ℝ) / 2 - (qNum : ℝ) / (qDen : ℝ)) :=
        mul_nonneg (sub_nonneg.mpr hlam12) (by linarith)
      linarith
  -- Step 2: Apply `j`-term AM-GM to `((1 + α q1/D) lam1, (1 + α q2/D) lam2, μ_0, ..., μ_{j-3})`
  -- where `α = (m : ℝ) / 1000 ≥ 0`!
  let α : ℝ := (m : ℝ) / 1000
  have hα_nn : 0 ≤ α := by positivity
  let a1 : ℝ := 1 + α * ((q1 : ℝ) / (D : ℝ))
  let a2 : ℝ := 1 + α * ((q2 : ℝ) / (D : ℝ))
  have ha1_pos : 0 < a1 := by dsimp only [a1]; positivity
  have ha2_pos : 0 < a2 := by dsimp only [a2]; positivity
  let z : Fin j → ℝ := fun i =>
    if i.1 = 0 then a1 * lam1
    else if i.1 = 1 then a2 * lam2
    else μ ⟨i.1 - 2, by omega⟩
  have hz_nn : ∀ i : Fin j, 0 ≤ z i := fun i => by
    dsimp only [z]
    split_ifs
    · exact le_of_lt (mul_pos ha1_pos hlam1_pos)
    · exact le_of_lt (mul_pos ha2_pos (lt_of_lt_of_le hlam1_pos hlam12))
    · exact le_of_lt (lt_of_lt_of_le (lt_of_lt_of_le hlam1_pos hlam12) (hμ_ge _))
  have hz_sum : ∑ i : Fin j, z i = a1 * lam1 + a2 * lam2 + ∑ m' : Fin (j - 2), μ m' := by
    have h01 : (⟨0, by omega⟩ : Fin j) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin j))]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ (⟨1, by omega⟩ : Fin j)⟩)]
    have hz0 : z ⟨0, by omega⟩ = a1 * lam1 := by simp [z]
    have hz1 : z ⟨1, by omega⟩ = a2 * lam2 := by simp [z]
    rw [hz0, hz1, add_assoc]; congr 1; congr 1
    refine Finset.sum_bij (fun i hi =>
        let hne1 : i ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hi).1
        let hne0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        (⟨i.1 - 2, by
          have : i.1 ≠ 0 := fun h => hne0 (Fin.ext h)
          have : i.1 ≠ 1 := fun h => hne1 (Fin.ext h)
          omega⟩ : Fin (j - 2)))
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ ha₁ a₂ ha₂ heq => by
        have hne1a : a₁.1 ≠ 1 := fun h => (Finset.mem_erase.mp ha₁).1 (Fin.ext h)
        have hne0a : a₁.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha₁).2).1 (Fin.ext h)
        have hne1b : a₂.1 ≠ 1 := fun h => (Finset.mem_erase.mp ha₂).1 (Fin.ext h)
        have hne0b : a₂.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha₂).2).1 (Fin.ext h)
        have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
      (fun m' _ => ⟨⟨m'.1 + 2, by omega⟩,
        Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun i hi => by
        have hne1 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hne0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
        simp [z, hne0, hne1])
  have hz_prod : ∏ i : Fin j, z i = a1 * a2 * (lam1 * lam2 * ∏ m' : Fin (j - 2), μ m') := by
    have h01 : (⟨0, by omega⟩ : Fin j) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin j))]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ (⟨1, by omega⟩ : Fin j)⟩)]
    have hz0 : z ⟨0, by omega⟩ = a1 * lam1 := by simp [z]
    have hz1 : z ⟨1, by omega⟩ = a2 * lam2 := by simp [z]
    rw [hz0, hz1]
    have hrest : ∏ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin j)).erase ⟨1, by omega⟩, z i =
        ∏ m' : Fin (j - 2), μ m' := by
      refine Finset.prod_bij (fun i hi =>
          let hne1 : i ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hi).1
          let hne0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          (⟨i.1 - 2, by
            have : i.1 ≠ 0 := fun h => hne0 (Fin.ext h)
            have : i.1 ≠ 1 := fun h => hne1 (Fin.ext h)
            omega⟩ : Fin (j - 2)))
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ ha₁ a₂ ha₂ heq => by
          have hne1a : a₁.1 ≠ 1 := fun h => (Finset.mem_erase.mp ha₁).1 (Fin.ext h)
          have hne0a : a₁.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha₁).2).1 (Fin.ext h)
          have hne1b : a₂.1 ≠ 1 := fun h => (Finset.mem_erase.mp ha₂).1 (Fin.ext h)
          have hne0b : a₂.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha₂).2).1 (Fin.ext h)
          have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
        (fun m' _ => ⟨⟨m'.1 + 2, by omega⟩,
          Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun i hi => by
          have hne1 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          have hne0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
          simp [z, hne0, hne1])
    rw [hrest]; ring
  have hsum_le : ∑ i : Fin j, z i ≤ α + (j : ℝ) := by
    rw [hz_sum]
    have : a1 * lam1 + a2 * lam2 + ∑ m' : Fin (j - 2), μ m' =
        α * (((q1 : ℝ) / (D : ℝ)) * lam1 + ((q2 : ℝ) / (D : ℝ)) * lam2) +
        (lam1 + lam2 + ∑ m' : Fin (j - 2), μ m') := by dsimp only [a1, a2]; ring
    rw [this, htr]
    nlinarith
  -- Standard `j`-term AM-GM: `∏ z_i ≤ ((∑ z_i) / j)^j ≤ ((α + j) / j)^j`.
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin j => (1 : ℝ) / (j : ℝ)) z
    (fun _ _ => by positivity) (by simp [ne_of_gt hj_pos]) (fun i _ => hz_nn i)
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hz_nn i) _) ham j
  have hlhs : (∏ i : Fin j, z i ^ ((1 : ℝ) / (j : ℝ))) ^ j = ∏ i : Fin j, z i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hz_nn i)]
    simp [ne_of_gt hj_pos]
  have hrhs : ∑ i : Fin j, (1 : ℝ) / (j : ℝ) * z i ≤ (α + (j : ℝ)) / (j : ℝ) := by
    rw [← Finset.mul_sum, one_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hsum_le (le_of_lt hj_pos)
  rw [hlhs] at hpow
  have hprod_ub : a1 * a2 * ((T : ℝ) / (p : ℝ)) ≤ ((α + (j : ℝ)) / (j : ℝ)) ^ j := by
    calc a1 * a2 * ((T : ℝ) / (p : ℝ))
        ≤ a1 * a2 * (lam1 * lam2 * ∏ m' : Fin (j - 2), μ m') :=
            mul_le_mul_of_nonneg_left hdet (le_of_lt (mul_pos ha1_pos ha2_pos))
      _ = ∏ i : Fin j, z i := hz_prod.symm
      _ ≤ (∑ i : Fin j, (1 : ℝ) / (j : ℝ) * z i) ^ j := hpow
      _ ≤ ((α + (j : ℝ)) / (j : ℝ)) ^ j :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hz_nn i)) hrhs j
  -- Contradicts `hm_ineq`!
  have hm_R : (((m + 1000 * j : ℕ) : ℝ) ^ j) * ((1000 * D : ℕ) : ℝ) ^ 2 * (p : ℝ) <
      ((1000 * j : ℕ) : ℝ) ^ j * ((1000 * D + m * q1 : ℕ) : ℝ) * ((1000 * D + m * q2 : ℕ) : ℝ) * (T : ℝ) := by
    have h1 : (((m + 1000 * j) ^ j * (1000 * D * (1000 * D)) * p : ℕ) : ℝ) <
        (((1000 * j) ^ j * (1000 * D + m * q1) * (1000 * D + m * q2) * T : ℕ) : ℝ) := by
      exact_mod_cast hm_ineq
    push_cast at h1 ⊢
    linarith
  have ha1_eq : a1 = ((1000 * D + m * q1 : ℕ) : ℝ) / (1000 * (D : ℝ)) := by
    dsimp only [a1, α]; push_cast; field_simp [ne_of_gt hD_R]
  have ha2_eq : a2 = ((1000 * D + m * q2 : ℕ) : ℝ) / (1000 * (D : ℝ)) := by
    dsimp only [a2, α]; push_cast; field_simp [ne_of_gt hD_R]
  have hαj_eq : (α + (j : ℝ)) / (j : ℝ) = ((m + 1000 * j : ℕ) : ℝ) / ((1000 * j : ℕ) : ℝ) := by
    dsimp only [α]; push_cast; field_simp [ne_of_gt hj_pos]
  rw [ha1_eq, ha2_eq, hαj_eq, div_pow] at hprod_ub
  have hden_pos : (0 : ℝ) < ((1000 * D : ℕ) : ℝ) ^ 2 * (p : ℝ) * ((1000 * j : ℕ) : ℝ) ^ j := by
    have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
    positivity
  have hmul_ub := mul_le_mul_of_nonneg_right hprod_ub (le_of_lt hden_pos)
  have hL_simp : (((1000 * D + m * q1 : ℕ) : ℝ) / (1000 * (D : ℝ))) *
      (((1000 * D + m * q2 : ℕ) : ℝ) / (1000 * (D : ℝ))) * ((T : ℝ) / (p : ℝ)) *
      (((1000 * D : ℕ) : ℝ) ^ 2 * (p : ℝ) * ((1000 * j : ℕ) : ℝ) ^ j) =
      ((1000 * j : ℕ) : ℝ) ^ j * ((1000 * D + m * q1 : ℕ) : ℝ) * ((1000 * D + m * q2 : ℕ) : ℝ) * (T : ℝ) := by
    have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hDne : (D : ℝ) ≠ 0 := ne_of_gt hD_R
    push_cast; field_simp [hpne, hDne]
  have hR_simp : (((m + 1000 * j : ℕ) : ℝ) ^ j / ((1000 * j : ℕ) : ℝ) ^ j) *
      (((1000 * D : ℕ) : ℝ) ^ 2 * (p : ℝ) * ((1000 * j : ℕ) : ℝ) ^ j) =
      (((m + 1000 * j : ℕ) : ℝ) ^ j) * ((1000 * D : ℕ) : ℝ) ^ 2 * (p : ℝ) := by
    have hjne : ((1000 * j : ℕ) : ℝ) ^ j ≠ 0 := by positivity
    field_simp [hjne]
  rw [hL_simp, hR_simp] at hmul_ub
  linarith

end SpectralCone

/-! ## §3. Part 3 — Spherical Packing for `|S| = 5` & `|S| = 3` -/

section SphericalPacking

/-- Helper: integer dot product of two `Fin j → ℤ` vectors. -/
def intDot {j : ℕ} (c₁ c₂ : Fin j → ℤ) : ℤ :=
  ∑ i : Fin j, c₁ i * c₂ i

/-- Any two distinct unit-entry vectors `c₁, c₂ ∈ {-1, 0, 1}^j` with `l1Weight = s` satisfy
`c₁ · c₂ ≤ s - 1`. -/
lemma intDot_le_sub_one_of_ne {j s : ℕ} {c₁ c₂ : Fin j → ℤ}
    (h1_box : ∀ i, c₁ i = -1 ∨ c₁ i = 0 ∨ c₁ i = 1)
    (h2_box : ∀ i, c₂ i = -1 ∨ c₂ i = 0 ∨ c₂ i = 1)
    (h1_wt : l1Weight c₁ = s) (h2_wt : l1Weight c₂ = s)
    (hne : c₁ ≠ c₂) :
    intDot c₁ c₂ ≤ (s : ℤ) - 1 := by
  classical
  have hle_pt : ∀ i : Fin j, c₁ i * c₂ i ≤ ((c₁ i).natAbs : ℤ) := fun i => by
    rcases h1_box i with h | h | h <;> rcases h2_box i with h' | h' | h' <;> simp [h, h']
  have hsum_eq : ∑ i : Fin j, ((c₁ i).natAbs : ℤ) = (s : ℤ) := by
    rw [← h1_wt]; unfold l1Weight; push_cast; rfl
  -- Since `c₁ ≠ c₂` and both have the same weight `s`, there must be a coordinate where
  -- `c₁ i * c₂ i ≤ (c₁ i).natAbs - 1`.
  have hex : ∃ i : Fin j, c₁ i * c₂ i + 1 ≤ ((c₁ i).natAbs : ℤ) := by
    by_contra hall; push Not at hall
    apply hne; funext i
    have h1 : ∀ k : Fin j, c₁ k ≠ 0 → c₂ k = c₁ k := fun k hk => by
      have hlt := hall k
      rcases h1_box k with h | h | h <;> rcases h2_box k with h' | h' | h' <;> simp [h, h'] at hk hlt ⊢
    -- Hence `supp c₁ ⊆ supp c₂`, and since both have card `s`, `supp c₁ = supp c₂`!
    have hsub : supp c₁ ⊆ supp c₂ := fun k hk => by
      have hk0 : c₁ k ≠ 0 := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h1 k hk0]; exact hk0⟩
    have hc1 : (supp c₁).card = s := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr h1_box), h1_wt]
    have hc2 : (supp c₂).card = s := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr h2_box), h2_wt]
    have hsupp_eq : supp c₁ = supp c₂ := Finset.eq_of_subset_of_card_le hsub (by omega)
    by_cases hi : c₁ i = 0
    · have hin : i ∉ supp c₁ := by simp [supp, hi]
      rw [hsupp_eq] at hin
      have hi2 : c₂ i = 0 := by simpa [supp] using hin
      rw [hi, hi2]
    · exact (h1 i hi).symm
  obtain ⟨i0, hi0⟩ := hex
  unfold intDot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hrest : ∑ i ∈ Finset.univ.erase i0, c₁ i * c₂ i ≤ ∑ i ∈ Finset.univ.erase i0, ((c₁ i).natAbs : ℤ) :=
    Finset.sum_le_sum fun i _ => hle_pt i
  have htot := Finset.add_sum_erase Finset.univ (fun i => ((c₁ i).natAbs : ℤ)) (Finset.mem_univ i0)
  rw [hsum_eq] at htot
  linarith

/-- **Theorem 3C Part 3a (General `|S| = 5` Spherical-Packing Bound):**
For any sub-unit vector `u : Fin j → ℝ` (`∑ (u i)^2 ≤ 1`) and any `θ^2 = num / den > 4`,
the number of weight-5 vectors `c ∈ {-1, 0, 1}^j` with `(u · c)^2 ≥ num / den` is at most
`2 * (den / (num - 4 * den))` (and `0` if `num > 5 * den`). -/
theorem card_wt5_cone_le {j num den : ℕ} (hden : 0 < den)
    {u : Fin j → ℝ} (hu : ∑ i : Fin j, (u i) ^ 2 ≤ 1)
    (C : Finset (Fin j → ℤ))
    (hC : ∀ c ∈ C, (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) ∧ l1Weight c = 5 ∧
      (num : ℝ) / (den : ℝ) ≤ (∑ i : Fin j, u i * (c i : ℝ)) ^ 2) :
    (5 * den < num → C.card = 0) ∧
    (4 * den < num → C.card ≤ 2 * (den / (num - 4 * den))) := by
  classical
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  constructor
  · intro h5
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro c hc
    obtain ⟨hbox, hwt, hdot⟩ := hC c hc
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun i => (c i : ℝ))
    have hcsq : ∑ i : Fin j, (c i : ℝ) ^ 2 = 5 := by
      have : ∑ i : Fin j, (c i : ℝ) ^ 2 = (l1Weight c : ℝ) := by
        unfold l1Weight; push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases hbox i with h | h | h <;> simp [h]
      rw [this, hwt]; norm_num
    rw [hcsq] at hcs
    have h5R : (5 : ℝ) < (num : ℝ) / (den : ℝ) := by
      rw [lt_div_iff₀ hdenR]; exact_mod_cast h5
    linarith
  · intro h4
    -- Choose one sign representative `c` per `±`-pair with `0 ≤ ∑ u_i c_i`!
    let signRep (c : Fin j → ℤ) : Fin j → ℤ :=
      if 0 ≤ ∑ i : Fin j, u i * (c i : ℝ) then c else -c
    let P : Finset (Fin j → ℤ) := C.image signRep
    have hC_le_2P : C.card ≤ 2 * P.card := by
      have hsub : C ⊆ P.biUnion fun p => ({p, -p} : Finset (Fin j → ℤ)) := fun c hc => by
        refine Finset.mem_biUnion.mpr ⟨signRep c, Finset.mem_image.mpr ⟨c, hc, rfl⟩, ?_⟩
        dsimp only [signRep]; split_ifs <;> simp
      calc C.card ≤ (P.biUnion fun p => ({p, -p} : Finset (Fin j → ℤ))).card := Finset.card_le_card hsub
        _ ≤ ∑ p ∈ P, ({p, -p} : Finset (Fin j → ℤ)).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ P, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
        _ = 2 * P.card := by simp [mul_comm]
    by_cases hP0 : P.card = 0
    · omega
    have hP_pos : 0 < P.card := Nat.pos_of_ne_zero hP0
    have hP_prop : ∀ p ∈ P, (∀ i, p i = -1 ∨ p i = 0 ∨ p i = 1) ∧ l1Weight p = 5 ∧
        Real.sqrt ((num : ℝ) / (den : ℝ)) ≤ ∑ i : Fin j, u i * (p i : ℝ) := fun p hp => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hbox, hwt, hdot⟩ := hC c hc
      dsimp only [signRep]
      split_ifs with hsgn
      · exact ⟨hbox, hwt, by rw [← Real.sqrt_sq hsgn]; exact Real.sqrt_le_sqrt hdot⟩
      · have hneg_box : ∀ i, (-c) i = -1 ∨ (-c) i = 0 ∨ (-c) i = 1 := fun i => by
          rcases hbox i with h | h | h <;> simp [h]
        have hneg_wt : l1Weight (-c) = 5 := by
          simpa [l1Weight, Int.natAbs_neg] using hwt
        have hneg_dot : ∑ i : Fin j, u i * ((-c) i : ℝ) = -(∑ i : Fin j, u i * (c i : ℝ)) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by simp
        have hnn : 0 ≤ ∑ i : Fin j, u i * ((-c) i : ℝ) := by rw [hneg_dot]; linarith
        refine ⟨hneg_box, hneg_wt, ?_⟩
        rw [← Real.sqrt_sq hnn]
        exact Real.sqrt_le_sqrt (by rw [hneg_dot, neg_sq]; exact hdot)
    -- Sum `v = ∑ p ∈ P, p`: `(P.card * √(num/den))^2 ≤ (u · v)^2 ≤ ‖u‖^2 ‖v‖^2 ≤ 5 |P| + 4 |P|(|P| - 1)`.
    let v : Fin j → ℝ := fun i => ∑ p ∈ P, (p i : ℝ)
    have huv : (P.card : ℝ) * Real.sqrt ((num : ℝ) / (den : ℝ)) ≤ ∑ i : Fin j, u i * v i := by
      have hswap : ∑ i : Fin j, u i * v i = ∑ p ∈ P, ∑ i : Fin j, u i * (p i : ℝ) := by
        simp only [v, Finset.mul_sum]; exact Finset.sum_comm
      rw [hswap]
      calc (P.card : ℝ) * Real.sqrt ((num : ℝ) / (den : ℝ))
          = ∑ _p ∈ P, Real.sqrt ((num : ℝ) / (den : ℝ)) := by simp
        _ ≤ ∑ p ∈ P, ∑ i : Fin j, u i * (p i : ℝ) := Finset.sum_le_sum fun p hp => (hP_prop p hp).2.2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    have hnormv : ∑ i : Fin j, (v i) ^ 2 ≤ 4 * (P.card : ℝ) ^ 2 + (P.card : ℝ) := by
      have hexp : ∑ i : Fin j, (v i) ^ 2 = ∑ p ∈ P, ∑ q ∈ P, (intDot p q : ℝ) := by
        calc ∑ i : Fin j, (v i) ^ 2
            = ∑ i : Fin j, (∑ p ∈ P, (p i : ℝ)) * (∑ q ∈ P, (q i : ℝ)) :=
                Finset.sum_congr rfl fun i _ => by rw [sq]
          _ = ∑ i : Fin j, ∑ p ∈ P, ∑ q ∈ P, (p i : ℝ) * (q i : ℝ) :=
                Finset.sum_congr rfl fun i _ => by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
          _ = ∑ p ∈ P, ∑ q ∈ P, ∑ i : Fin j, (p i : ℝ) * (q i : ℝ) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = ∑ p ∈ P, ∑ q ∈ P, (intDot p q : ℝ) := by
                refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                unfold intDot; push_cast; rfl
      rw [hexp]
      have hrow : ∀ p ∈ P, ∑ q ∈ P, (intDot p q : ℝ) ≤ 4 * (P.card : ℝ) + 1 := fun p hp => by
        rw [← Finset.add_sum_erase _ _ hp]
        have hdiag : (intDot p p : ℝ) = 5 := by
          unfold intDot; push_cast
          have : ∑ i : Fin j, (p i : ℝ) * (p i : ℝ) = (l1Weight p : ℝ) := by
            unfold l1Weight; push_cast
            refine Finset.sum_congr rfl fun i _ => ?_
            rcases (hP_prop p hp).1 i with h | h | h <;> simp [h]
          rw [this, (hP_prop p hp).2.1]; norm_num
        have hoff : ∑ q ∈ P.erase p, (intDot p q : ℝ) ≤ ((P.erase p).card : ℝ) * 4 := by
          calc ∑ q ∈ P.erase p, (intDot p q : ℝ)
              ≤ ∑ _q ∈ P.erase p, (4 : ℝ) := Finset.sum_le_sum fun q hq => by
                  have hne : p ≠ q := (Finset.ne_of_mem_erase hq).symm
                  have hle := intDot_le_sub_one_of_ne (hP_prop p hp).1 (hP_prop q (Finset.mem_of_mem_erase hq)).1
                    (hP_prop p hp).2.1 (hP_prop q (Finset.mem_of_mem_erase hq)).2.1 hne
                  exact_mod_cast hle
            _ = ((P.erase p).card : ℝ) * 4 := by simp
        rw [Finset.card_erase_of_mem hp, Nat.cast_sub (by omega : 1 ≤ P.card)] at hoff
        push_cast at hoff
        linarith
      calc ∑ p ∈ P, ∑ q ∈ P, (intDot p q : ℝ)
          ≤ ∑ _p ∈ P, (4 * (P.card : ℝ) + 1) := Finset.sum_le_sum hrow
        _ = 4 * (P.card : ℝ) ^ 2 + (P.card : ℝ) := by simp; ring
    have hsq_lb : (P.card : ℝ) ^ 2 * ((num : ℝ) / (den : ℝ)) ≤ (∑ i : Fin j, u i * v i) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) huv 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
      exact h1
    have hnormv_nn : 0 ≤ ∑ i : Fin j, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcomb : (P.card : ℝ) ^ 2 * ((num : ℝ) / (den : ℝ)) ≤ 4 * (P.card : ℝ) ^ 2 + (P.card : ℝ) := by
      nlinarith
    have hP_posR : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP_pos
    have hlin_R : (P.card : ℝ) * ((num : ℝ) / (den : ℝ) - 4) ≤ 1 := by nlinarith
    have hnat_R : ((P.card * (num - 4 * den) : ℕ) : ℝ) ≤ (den : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hlin_R (le_of_lt hdenR)
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 4 * den ≤ num)]
      push_cast
      have : ((num : ℝ) / (den : ℝ) - 4) * (den : ℝ) = (num : ℝ) - 4 * (den : ℝ) := by
        field_simp [ne_of_gt hdenR]
      linarith [show (P.card : ℝ) * ((num : ℝ) / (den : ℝ) - 4) * (den : ℝ) =
        (P.card : ℝ) * ((num : ℝ) - 4 * (den : ℝ)) by rw [mul_assoc, this]]
    have hnat : P.card * (num - 4 * den) ≤ den := by exact_mod_cast hnat_R
    have hdiv : P.card ≤ den / (num - 4 * den) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < num - 4 * den)).mpr hnat
    omega

/-- **Theorem 3C Part 3a Corollary (`|S| = 5` Single-Pair Cone Cap):**
Whenever `θ^2 > 4.50` (`9 * den < 2 * num`), at most ONE pair `±c` (`≤ 2` weight-5 vectors total!)
lies in the spectral cone. -/
theorem card_wt5_cone_le_two {j num den : ℕ} (hden : 0 < den) (h45 : 9 * den < 2 * num)
    {u : Fin j → ℝ} (hu : ∑ i : Fin j, (u i) ^ 2 ≤ 1)
    (C : Finset (Fin j → ℤ))
    (hC : ∀ c ∈ C, (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) ∧ l1Weight c = 5 ∧
      (num : ℝ) / (den : ℝ) ≤ (∑ i : Fin j, u i * (c i : ℝ)) ^ 2) :
    C.card ≤ 2 := by
  have h1 := (card_wt5_cone_le hden hu C hC).2 (by omega)
  have hdiv : den / (num - 4 * den) ≤ 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
  omega

/-- Certified `|S| = 5` spherical-packing threshold table (`(q100, cap)` sorted descending). -/
def coneWt5Thresh : List (ℕ × ℕ) :=
  [(501, 0), (451, 2), (434, 4), (426, 6), (421, 8), (417, 10), (410, 20)]

theorem card_wt5_cone_le_of_thresh {j q100 cap : ℕ}
    (hmem : (q100, cap) ∈ coneWt5Thresh)
    {u : Fin j → ℝ} (hu : ∑ i : Fin j, (u i) ^ 2 ≤ 1)
    (C : Finset (Fin j → ℤ))
    (hC : ∀ c ∈ C, (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) ∧ l1Weight c = 5 ∧
      (q100 : ℝ) / 100 ≤ (∑ i : Fin j, u i * (c i : ℝ)) ^ 2) :
    C.card ≤ cap := by
  have h := card_wt5_cone_le (num := q100) (den := 100) (by omega) hu C hC
  simp only [coneWt5Thresh, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h0 := h.1 (by omega); omega
  · exact le_trans (h.2 (by omega)) (by decide)
  · exact le_trans (h.2 (by omega)) (by decide)
  · exact le_trans (h.2 (by omega)) (by decide)
  · exact le_trans (h.2 (by omega)) (by decide)
  · exact le_trans (h.2 (by omega)) (by decide)
  · exact le_trans (h.2 (by omega)) (by decide)

/-! ### Signed Pool-Adjacent-Violators (PAV) & Exact `|S| = 3` Spherical-Packing Table -/

/-- One pass of Pool-Adjacent-Violators merging adjacent blocks `(n1, w1)` and `(n2, w2)`
whenever `n1 / w1 < n2 / w2` (i.e. `n1 * w2 < n2 * w1`). -/
def pavMergeStep : List (ℤ × ℕ) → List (ℤ × ℕ)
  | [] => []
  | [b] => [b]
  | (n1, w1) :: (n2, w2) :: rest =>
    if n1 * (w2 : ℤ) < n2 * (w1 : ℤ) then
      (n1 + n2, w1 + w2) :: rest
    else
      (n1, w1) :: pavMergeStep ((n2, w2) :: rest)

/-- Single-pass `O(j)` Pool-Adjacent-Violators stack push:
maintains `st` in reverse spatial order (rightmost block at head) and merges with the top
block whenever `top.1 / top.2 < b.1 / b.2`. -/
def pavPush (b : ℤ × ℕ) : List (ℤ × ℕ) → List (ℤ × ℕ)
  | [] => [b]
  | top :: rest =>
    if top.1 * (b.2 : ℤ) < b.1 * (top.2 : ℤ) then
      pavPush (top.1 + b.1, top.2 + b.2) rest
    else
      b :: top :: rest

/-- Single-pass `O(j)` Pool-Adjacent-Violators isotonic regression on `List ℤ`. -/
def pavStackAux : List ℤ → List (ℤ × ℕ) → List (ℤ × ℕ)
  | [], st => st.reverse
  | x :: xs, st => pavStackAux xs (pavPush (x, 1) st)

/-- Compute the PAV block partition of a signed vector `c : List ℤ` in `O(j)` single pass. -/
def pavBlocks (c : List ℤ) : List (ℤ × ℕ) :=
  pavStackAux c []

/-- Exact `27720`-scaled squared L2 norm of the clamped nonnegative PAV projection
(`27720 = lcm(1..11)`, exact for all `j ≤ 11` with zero `ℚ`/`gcd` overhead!). -/
def pavSq27720 (c : List ℤ) : ℕ :=
  (pavBlocks c).foldl (fun acc b =>
    if 0 < b.1 then acc + b.1.toNat * b.1.toNat * (27720 / b.2) else acc) 0

/-- Exact real PAV squared norm `∑_{b, b.1 > 0} (b.1 : ℝ)^2 / (b.2 : ℝ)`. -/
noncomputable def pavSqR (bs : List (ℤ × ℕ)) : ℝ :=
  (bs.map fun b => if 0 < b.1 then ((b.1 : ℝ) ^ 2) / (b.2 : ℝ) else 0).sum

/-- Expand a block list `(n, w)` into its piecewise-constant vector of length `∑ w`. -/
noncomputable def expandBlocks (bs : List (ℤ × ℕ)) : List ℝ :=
  bs.flatMap fun b => List.replicate b.2 ((b.1 : ℝ) / (b.2 : ℝ))

/-- Clamped nonnegative expansion `max(avg, 0)`. -/
noncomputable def expandBlocksPos (bs : List (ℤ × ℕ)) : List ℝ :=
  bs.flatMap fun b => List.replicate b.2 (max ((b.1 : ℝ) / (b.2 : ℝ)) 0)

private lemma expandBlocks_len (bs : List (ℤ × ℕ)) :
    (expandBlocks bs).length = (bs.map Prod.snd).sum := by
  induction bs with
  | nil => simp [expandBlocks]
  | cons b rest _ => simp [expandBlocks]

private lemma expandBlocksPos_len (bs : List (ℤ × ℕ)) :
    (expandBlocksPos bs).length = (bs.map Prod.snd).sum := by
  induction bs with
  | nil => simp [expandBlocksPos]
  | cons b rest _ => simp [expandBlocksPos]

private lemma pavMergeStep_sum_w (bs : List (ℤ × ℕ)) :
    ((pavMergeStep bs).map Prod.snd).sum = (bs.map Prod.snd).sum := by
  match bs with
  | [] => rfl
  | [_] => rfl
  | (n1, w1) :: (n2, w2) :: rest =>
    unfold pavMergeStep
    split_ifs
    · simp [Nat.add_assoc]
    · simp only [List.map_cons, List.sum_cons]
      have ih := pavMergeStep_sum_w ((n2, w2) :: rest)
      simp only [List.map_cons, List.sum_cons] at ih
      omega

private lemma pavMergeStep_pos_w (bs : List (ℤ × ℕ)) (hw : ∀ b ∈ bs, 0 < b.2) :
    ∀ b ∈ pavMergeStep bs, 0 < b.2 := by
  match bs with
  | [] => intro _ h; cases h
  | [b] => exact hw
  | (n1, w1) :: (n2, w2) :: rest =>
    unfold pavMergeStep
    split_ifs
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hrest
      · have h1 := hw (n1, w1) (by simp); have h2 := hw (n2, w2) (by simp); dsimp at h1 h2 ⊢; omega
      · exact hw b (by simp [hrest])
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hrest
      · exact hw (n1, w1) (by simp)
      · exact pavMergeStep_pos_w ((n2, w2) :: rest) (fun x hx => hw x (by simp [hx])) b hrest

/-- Every `pavMergeStep` preserves or increases EVERY prefix sum of `expandBlocks`! -/
private lemma pavMergeStep_prefix_le (bs : List (ℤ × ℕ)) (hw : ∀ b ∈ bs, 0 < b.2) :
    ∀ t : ℕ, ((expandBlocks bs).take t).sum ≤ ((expandBlocks (pavMergeStep bs)).take t).sum := by
  match bs with
  | [] => intro _; simp [pavMergeStep]
  | [_] => intro _; simp [pavMergeStep]
  | (n1, w1) :: (n2, w2) :: rest =>
    intro t
    unfold pavMergeStep
    split_ifs with hlt
    · -- Merged `(n1, w1)` and `(n2, w2)` into `(n1 + n2, w1 + w2)` where `n1/w1 < n2/w2`!
      have hw1 : (0 : ℝ) < (w1 : ℝ) := Nat.cast_pos.mpr (hw (n1, w1) (by simp))
      have hw2 : (0 : ℝ) < (w2 : ℝ) := Nat.cast_pos.mpr (hw (n2, w2) (by simp))
      have hw12 : (0 : ℝ) < ((w1 + w2 : ℕ) : ℝ) := by push_cast; linarith
      have havg_mid1 : (n1 : ℝ) / (w1 : ℝ) < ((n1 + n2 : ℤ) : ℝ) / ((w1 + w2 : ℕ) : ℝ) := by
        rw [div_lt_div_iff₀ hw1 hw12]
        push_cast; nlinarith [show (n1 : ℝ) * (w2 : ℝ) < (n2 : ℝ) * (w1 : ℝ) by exact_mod_cast hlt]
      have havg_mid2 : ((n1 + n2 : ℤ) : ℝ) / ((w1 + w2 : ℕ) : ℝ) < (n2 : ℝ) / (w2 : ℝ) := by
        rw [div_lt_div_iff₀ hw12 hw2]
        push_cast; nlinarith [show (n1 : ℝ) * (w2 : ℝ) < (n2 : ℝ) * (w1 : ℝ) by exact_mod_cast hlt]
      have hL : expandBlocks ((n1, w1) :: (n2, w2) :: rest) =
          (List.replicate w1 ((n1 : ℝ) / (w1 : ℝ)) ++ List.replicate w2 ((n2 : ℝ) / (w2 : ℝ))) ++ expandBlocks rest := by
        simp [expandBlocks, List.append_assoc]
      have hR : expandBlocks ((n1 + n2, w1 + w2) :: rest) =
          List.replicate (w1 + w2) (((n1 + n2 : ℤ) : ℝ) / ((w1 + w2 : ℕ) : ℝ)) ++ expandBlocks rest := by
        simp [expandBlocks]
      simp only [hL, hR, List.take_append, List.sum_append, List.length_append, List.length_replicate]
      refine add_le_add ?_ (le_refl ((expandBlocks rest).take (t - (w1 + w2))).sum)
      rw [List.take_replicate, List.take_replicate, List.take_replicate,
          List.sum_replicate, List.sum_replicate, List.sum_replicate]
      simp only [nsmul_eq_mul]
      by_cases ht1 : t ≤ w1
      · rw [min_eq_left ht1, show t - w1 = 0 by omega, min_eq_left (Nat.zero_le _),
            min_eq_left (by omega : t ≤ w1 + w2)]
        simp only [Nat.cast_zero, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_left (le_of_lt havg_mid1) (Nat.cast_nonneg t)
      · by_cases ht2 : t ≤ w1 + w2
        · rw [min_eq_right (by omega : w1 ≤ t), min_eq_left (by omega : t - w1 ≤ w2), min_eq_left ht2]
          have hsub : ((t - w1 : ℕ) : ℝ) = (t : ℝ) - (w1 : ℝ) := by rw [Nat.cast_sub (by omega)]
          rw [hsub]
          have hcancel1 : (w1 : ℝ) * ((n1 : ℝ) / (w1 : ℝ)) = (n1 : ℝ) := mul_div_cancel₀ _ (ne_of_gt hw1)
          have hcancel_tot : ((w1 + w2 : ℕ) : ℝ) * (((n1 + n2 : ℤ) : ℝ) / ((w1 + w2 : ℕ) : ℝ)) = (n1 : ℝ) + (n2 : ℝ) := by
            rw [mul_div_cancel₀ _ (ne_of_gt hw12)]; push_cast; rfl
          have htR : (t : ℝ) ≤ (w1 : ℝ) + (w2 : ℝ) := by exact_mod_cast ht2
          have hcancel2 : (w2 : ℝ) * ((n2 : ℝ) / (w2 : ℝ)) = (n2 : ℝ) := mul_div_cancel₀ _ (ne_of_gt hw2)
          push_cast at hcancel_tot havg_mid2 ⊢
          nlinarith [mul_le_mul_of_nonneg_left (le_of_lt havg_mid2) (show 0 ≤ (w1 : ℝ) + (w2 : ℝ) - (t : ℝ) by linarith)]
        · rw [min_eq_right (by omega : w1 ≤ t), min_eq_right (by omega : w2 ≤ t - w1),
              min_eq_right (by omega : w1 + w2 ≤ t)]
          rw [mul_div_cancel₀ _ (ne_of_gt hw1), mul_div_cancel₀ _ (ne_of_gt hw2),
              mul_div_cancel₀ _ (ne_of_gt hw12)]
          push_cast; exact le_rfl
    · have hL : expandBlocks ((n1, w1) :: (n2, w2) :: rest) =
          List.replicate w1 ((n1 : ℝ) / (w1 : ℝ)) ++ expandBlocks ((n2, w2) :: rest) := by
        simp [expandBlocks]
      have hR : expandBlocks ((n1, w1) :: pavMergeStep ((n2, w2) :: rest)) =
          List.replicate w1 ((n1 : ℝ) / (w1 : ℝ)) ++ expandBlocks (pavMergeStep ((n2, w2) :: rest)) := by
        simp [expandBlocks]
      rw [hL, hR, List.take_append, List.take_append, List.sum_append, List.sum_append]
      exact add_le_add_right (pavMergeStep_prefix_le ((n2, w2) :: rest)
        (fun x hx => hw x (by simp [hx])) (t - (List.replicate w1 ((n1 : ℝ) / (w1 : ℝ))).length)) _

private lemma pavPush_spec :
    ∀ (st : List (ℤ × ℕ)) (b : ℤ × ℕ),
      0 < b.2 → (∀ x ∈ st, 0 < x.2) →
      ((pavPush b st).reverse.map Prod.snd).sum = ((st.reverse ++ [b]).map Prod.snd).sum ∧
      (∀ x ∈ (pavPush b st).reverse, 0 < x.2) ∧
      (∀ t : ℕ, ((expandBlocks (st.reverse ++ [b])).take t).sum ≤
        ((expandBlocks (pavPush b st).reverse).take t).sum) := by
  intro st
  induction st with
  | nil =>
    intro b hb _
    refine ⟨rfl, fun x hx => ?_, fun _ => le_rfl⟩
    simp only [pavPush, List.reverse_cons, List.reverse_nil, List.nil_append, List.mem_singleton] at hx
    rwa [hx]
  | cons top rest ih =>
    intro b hb hst
    have htop : 0 < top.2 := hst top (by simp)
    have hrest : ∀ x ∈ rest, 0 < x.2 := fun x hx => hst x (by simp [hx])
    unfold pavPush
    split_ifs with hlt
    · obtain ⟨hsum, hpos, hpre⟩ := ih (top.1 + b.1, top.2 + b.2) (by omega) hrest
      refine ⟨?_, hpos, fun t => ?_⟩
      · rw [hsum]
        simp [List.map_append, List.sum_append]
      · have hstep : ((expandBlocks ((top :: rest).reverse ++ [b])).take t).sum ≤
            ((expandBlocks (rest.reverse ++ [(top.1 + b.1, top.2 + b.2)])).take t).sum := by
          have h1 : (top :: rest).reverse ++ [b] = rest.reverse ++ [top, b] := by
            simp [List.append_assoc]
          have h2 : expandBlocks (rest.reverse ++ [top, b]) =
              expandBlocks rest.reverse ++ expandBlocks [top, b] := by
            simp [expandBlocks]
          have h3 : expandBlocks (rest.reverse ++ [(top.1 + b.1, top.2 + b.2)]) =
              expandBlocks rest.reverse ++ expandBlocks [(top.1 + b.1, top.2 + b.2)] := by
            simp [expandBlocks]
          rw [h1, h2, h3, List.take_append, List.take_append, List.sum_append, List.sum_append]
          refine add_le_add_right ?_ _
          have hm : pavMergeStep [top, b] = [(top.1 + b.1, top.2 + b.2)] := by
            simp [pavMergeStep, hlt]
          rw [← hm]
          exact pavMergeStep_prefix_le [top, b] (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> assumption) _
        exact le_trans hstep (hpre t)
    · refine ⟨by simp [List.append_assoc], ?_, fun _ => by simp [List.append_assoc]⟩
      intro x hx
      simp only [List.mem_reverse, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx'
      · exact hb
      · exact htop
      · exact hrest x hx'

private lemma pavStackAux_spec :
    ∀ (xs : List ℤ) (st : List (ℤ × ℕ)),
      (∀ x ∈ st, 0 < x.2) →
      ((pavStackAux xs st).map Prod.snd).sum = ((st.reverse ++ xs.map fun x => (x, 1)).map Prod.snd).sum ∧
      (∀ x ∈ pavStackAux xs st, 0 < x.2) ∧
      (∀ t : ℕ, ((expandBlocks (st.reverse ++ xs.map fun x => (x, 1))).take t).sum ≤
        ((expandBlocks (pavStackAux xs st)).take t).sum) := by
  intro xs
  induction xs with
  | nil =>
    intro st hst
    exact ⟨by simp [pavStackAux], fun x hx => hst x (List.mem_reverse.mp hx), fun _ => by simp [pavStackAux]⟩
  | cons x rest ih =>
    intro st hst
    obtain ⟨hsum1, hpos1, hpre1⟩ := pavPush_spec st (x, 1) Nat.zero_lt_one hst
    obtain ⟨hsum2, hpos2, hpre2⟩ := ih (pavPush (x, 1) st) (fun y hy => hpos1 y (List.mem_reverse.mpr hy))
    refine ⟨?_, hpos2, fun t => ?_⟩
    · change ((pavStackAux rest (pavPush (x, 1) st)).map Prod.snd).sum = _
      rw [hsum2, List.map_append, List.sum_append, hsum1]
      simp [List.map_append, List.sum_append, Nat.add_assoc]
    · change _ ≤ ((expandBlocks (pavStackAux rest (pavPush (x, 1) st))).take t).sum
      refine le_trans ?_ (hpre2 t)
      have h1 : st.reverse ++ (x :: rest).map (fun a => (a, 1)) =
          (st.reverse ++ [(x, 1)]) ++ rest.map (fun a => (a, 1)) := by
        simp [List.append_assoc]
      have h2 : expandBlocks ((st.reverse ++ [(x, 1)]) ++ rest.map (fun a => (a, 1))) =
          expandBlocks (st.reverse ++ [(x, 1)]) ++ expandBlocks (rest.map (fun a => (a, 1))) := by
        simp [expandBlocks]
      have h3 : expandBlocks ((pavPush (x, 1) st).reverse ++ rest.map (fun a => (a, 1))) =
          expandBlocks (pavPush (x, 1) st).reverse ++ expandBlocks (rest.map (fun a => (a, 1))) := by
        simp [expandBlocks]
      rw [h1, h2, h3, List.take_append, List.take_append, List.sum_append, List.sum_append]
      have hlen_eq : (expandBlocks (st.reverse ++ [(x, 1)])).length =
          (expandBlocks (pavPush (x, 1) st).reverse).length := by
        rw [expandBlocks_len, expandBlocks_len, hsum1]
      rw [hlen_eq]
      exact add_le_add_left (hpre1 t) _

private lemma expandBlocksPos_sq_sum (bs : List (ℤ × ℕ)) (hw : ∀ b ∈ bs, 0 < b.2) :
    ((expandBlocksPos bs).map fun x => x ^ 2).sum = pavSqR bs := by
  induction bs with
  | nil => simp [expandBlocksPos, pavSqR]
  | cons b rest ih =>
    have hL : expandBlocksPos (b :: rest) =
        List.replicate b.2 (max ((b.1 : ℝ) / (b.2 : ℝ)) 0) ++ expandBlocksPos rest := rfl
    have hR : pavSqR (b :: rest) =
        (if 0 < b.1 then ((b.1 : ℝ) ^ 2) / (b.2 : ℝ) else 0) + pavSqR rest := rfl
    rw [hL, hR, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, ih (fun x hx => hw x (by simp [hx]))]
    congr 1
    have hwb : (0 : ℝ) < (b.2 : ℝ) := Nat.cast_pos.mpr (hw b (by simp))
    by_cases hb : 0 < b.1
    · simp only [hb, ↓reduceIte]
      have hpos : 0 ≤ (b.1 : ℝ) / (b.2 : ℝ) := by
        have : (0 : ℝ) < (b.1 : ℝ) := Int.cast_pos.mpr hb
        positivity
      rw [max_eq_left hpos, div_pow]
      field_simp [ne_of_gt hwb]
    · simp only [hb, ↓reduceIte]
      have hle0 : (b.1 : ℝ) / (b.2 : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.mp hb) (le_of_lt hwb)
      rw [max_eq_right hle0]; ring

/-- Abel summation (summation by parts) for a nonnegative nonincreasing vector `v`:
if every prefix sum of `c` is `≤` the corresponding prefix sum of `y`, then `c · v ≤ y · v`. -/
private lemma sum_mul_le_of_prefix_le :
    ∀ {j : ℕ} (c y v : Fin j → ℝ),
      Antitone v → (∀ i, 0 ≤ v i) →
      (∀ t : ℕ, (∑ i ∈ Finset.univ.filter (fun i : Fin j => i.1 < t), c i) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin j => i.1 < t), y i) →
      ∑ i : Fin j, c i * v i ≤ ∑ i : Fin j, y i * v i
  | 0, _, _, _, _, _, _ => by simp
  | 1, c, y, v, _, hv0, hpre => by
    simp only [Fin.sum_univ_one]
    have h1 := hpre 1
    have hf : (Finset.univ.filter fun i : Fin 1 => i.1 < 1) = Finset.univ := by ext i; simp
    rw [hf] at h1
    simp only [Fin.sum_univ_one] at h1
    exact mul_le_mul_of_nonneg_right h1 (hv0 0)
  | j + 2, c, y, v, hanti, hv0, hpre => by
    -- Subtract `v (last)` from all `v i`, reducing to `j + 1`!
    let last : Fin (j + 2) := ⟨j + 1, by omega⟩
    let v' : Fin (j + 1) → ℝ := fun i => v ⟨i.1, by omega⟩ - v last
    have hv'_anti : Antitone v' := fun a b hab => by
      dsimp only [v']
      exact sub_le_sub_right (hanti (Fin.mk_le_mk.mpr hab)) _
    have hv'_nn : ∀ i : Fin (j + 1), 0 ≤ v' i := fun i =>
      sub_nonneg.mpr (hanti (Fin.mk_le_mk.mpr (by omega)))
    have hpre' : ∀ t : ℕ,
        (∑ i ∈ Finset.univ.filter (fun i : Fin (j + 1) => i.1 < t), c ⟨i.1, by omega⟩) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin (j + 1) => i.1 < t), y ⟨i.1, by omega⟩ := fun t => by
      have hbij : ∀ (f : Fin (j + 2) → ℝ),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (j + 1) => i.1 < t), f ⟨i.1, by omega⟩ =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (j + 2) => i.1 < min t (j + 1)), f i := fun f => by
        refine Finset.sum_bij (fun i _ => (⟨i.1, by omega⟩ : Fin (j + 2)))
          (fun i hi => by
            have h1 := (Finset.mem_filter.mp hi).2; have h2 := i.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_min.mpr ⟨h1, h2⟩⟩)
          (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun i hi => by
            have h1 := Nat.lt_min.mp (Finset.mem_filter.mp hi).2
            exact ⟨⟨i.1, h1.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hbij c, hbij y]
      exact hpre (min t (j + 1))
    have ih := sum_mul_le_of_prefix_le (fun i : Fin (j + 1) => c ⟨i.1, by omega⟩)
      (fun i : Fin (j + 1) => y ⟨i.1, by omega⟩) v' hv'_anti hv'_nn hpre'
    have htot := hpre (j + 2)
    have hf_all : (Finset.univ.filter fun i : Fin (j + 2) => i.1 < j + 2) = Finset.univ := by
      ext i; simp
    rw [hf_all] at htot
    have hrew : ∀ (f : Fin (j + 2) → ℝ),
        ∑ i : Fin (j + 2), f i * v i =
        (∑ i : Fin (j + 1), f ⟨i.1, by omega⟩ * v' i) + (∑ i : Fin (j + 2), f i) * v last := fun f => by
      have hsplit : ∑ i : Fin (j + 2), f i * v i =
          (∑ i : Fin (j + 1), f i.castSucc * v i.castSucc) + f last * v last :=
        Fin.sum_univ_castSucc (fun i => f i * v i)
      have hsplit2 : ∑ i : Fin (j + 2), f i = (∑ i : Fin (j + 1), f i.castSucc) + f last :=
        Fin.sum_univ_castSucc f
      rw [hsplit, hsplit2, add_mul]
      have h1 : ∑ i : Fin (j + 1), f i.castSucc * v i.castSucc =
          (∑ i : Fin (j + 1), f ⟨i.1, by omega⟩ * v' i) + (∑ i : Fin (j + 1), f i.castSucc) * v last := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hcs : i.castSucc = ⟨i.1, by omega⟩ := rfl
        rw [hcs]; dsimp only [v']; ring
      rw [h1]; ring
    rw [hrew c, hrew y]
    exact add_le_add ih (mul_le_mul_of_nonneg_right htot (hv0 last))

/-- **Signed PAV Majorization Theorem (`dot_sq_le_pavSq27720`):**
For any `j ≤ 11`, nonnegative nonincreasing `v : Fin j → ℝ` with `∑ (v i)^2 ≤ 1`,
and any signed integer vector `c : Fin j → ℤ`, if `0 ≤ ∑ (c i : ℝ) * v i`, then
`27720 * (∑ i, (c i : ℝ) * v i)^2 ≤ pavSq27720 (List.ofFn c)`. -/
theorem dot_sq_le_pavSq27720 {j : ℕ} (hj11 : j ≤ 11)
    {v : Fin j → ℝ} (hanti : Antitone v) (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∑ i : Fin j, (v i) ^ 2 ≤ 1)
    (c : Fin j → ℤ) (hdot_nn : 0 ≤ ∑ i : Fin j, (c i : ℝ) * v i) :
    (27720 : ℝ) * (∑ i : Fin j, (c i : ℝ) * v i) ^ 2 ≤ (pavSq27720 (List.ofFn c) : ℝ) := by
  let bs0 : List (ℤ × ℕ) := (List.ofFn c).map fun x => (x, 1)
  obtain ⟨hsum_w, hpos_w, hpre_bs⟩ := pavStackAux_spec (List.ofFn c) [] (fun _ h => by cases h)
  let bs := pavBlocks (List.ofFn c)
  change (27720 : ℝ) * _ ≤ _
  have hbs_eq : bs = pavStackAux (List.ofFn c) [] := rfl
  simp only [List.reverse_nil, List.nil_append] at hsum_w hpre_bs
  rw [← hbs_eq] at hsum_w hpos_w hpre_bs
  change (bs.map Prod.snd).sum = (bs0.map Prod.snd).sum at hsum_w
  change ∀ t : ℕ, ((expandBlocks bs0).take t).sum ≤ ((expandBlocks bs).take t).sum at hpre_bs
  have hlen_y : (expandBlocksPos bs).length = j := by
    rw [expandBlocksPos_len, hsum_w]
    dsimp only [bs0]; rw [List.map_map]
    have hm : List.map (Prod.snd ∘ fun x : ℤ => (x, 1)) (List.ofFn c) = List.replicate j 1 := by
      apply List.ext_getElem <;> simp
    rw [hm]; simp
  let y : Fin j → ℝ := fun i => (expandBlocksPos bs)[i.1]'(by omega)
  have hpre_c : ∀ t : ℕ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin j => i.1 < t), (c i : ℝ)) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin j => i.1 < t), y i := fun t => by
    have hL : (∑ i ∈ Finset.univ.filter (fun i : Fin j => i.1 < t), (c i : ℝ)) =
        ((expandBlocks bs0).take t).sum := by
      have hexp0 : expandBlocks bs0 = List.ofFn (fun i : Fin j => (c i : ℝ)) := by
        have hflat : ∀ l : List ℤ, expandBlocks (l.map fun x => (x, 1)) = l.map (fun x : ℤ => (x : ℝ)) := by
          intro l; induction l with
          | nil => rfl
          | cons a as iha =>
            change List.replicate 1 ((a : ℝ) / (1 : ℕ)) ++ expandBlocks (as.map fun x => (x, 1)) = (a : ℝ) :: as.map _
            rw [iha]; simp
        rw [hflat, List.map_ofFn]; rfl
      rw [hexp0]
      have htake : (List.ofFn (fun i : Fin j => (c i : ℝ))).take t =
          List.ofFn (fun i : Fin (min t j) => (c ⟨i.1, by omega⟩ : ℝ)) := by
        apply List.ext_getElem <;> simp
      rw [htake, List.sum_ofFn]
      refine Finset.sum_bij (fun i hi => (⟨i.1, Nat.lt_min.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩⟩ : Fin (min t j)))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun i _ => ⟨⟨i.1, (Nat.lt_min.mp i.2).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Nat.lt_min.mp i.2).1⟩, rfl⟩)
        (fun _ _ => rfl)
    have hR : (∑ i ∈ Finset.univ.filter (fun i : Fin j => i.1 < t), y i) =
        ((expandBlocksPos bs).take t).sum := by
      have hy_ofFn : expandBlocksPos bs = List.ofFn y := by
        apply List.ext_getElem (by simp [hlen_y])
        intro i hi1 _; simp [y]
      rw [hy_ofFn]
      have htake : (List.ofFn y).take t = List.ofFn (fun i : Fin (min t j) => y ⟨i.1, by omega⟩) := by
        apply List.ext_getElem <;> simp
      rw [htake, List.sum_ofFn]
      refine Finset.sum_bij (fun i hi => (⟨i.1, Nat.lt_min.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩⟩ : Fin (min t j)))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun i _ => ⟨⟨i.1, (Nat.lt_min.mp i.2).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Nat.lt_min.mp i.2).1⟩, rfl⟩)
        (fun _ _ => rfl)
    have hpos_le : ((expandBlocks bs).take t).sum ≤ ((expandBlocksPos bs).take t).sum := by
      have hpt : ∀ (l : List (ℤ × ℕ)) (k : ℕ), ((expandBlocks l).take k).sum ≤ ((expandBlocksPos l).take k).sum := by
        intro l; induction l with
        | nil => intro k; simp [expandBlocks, expandBlocksPos]
        | cons b rest ihl =>
          intro k
          simp only [expandBlocks, expandBlocksPos, List.flatMap_cons, List.take_append,
            List.sum_append, List.length_replicate, List.take_replicate, List.sum_replicate, nsmul_eq_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)) (ihl _)
      exact hpt bs t
    rw [hL, hR]
    exact le_trans (hpre_bs t) hpos_le
  have habel := sum_mul_le_of_prefix_le (fun i => (c i : ℝ)) y v hanti hv0 hpre_c
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y v
  have hy_sq : ∑ i : Fin j, (y i) ^ 2 = pavSqR bs := by
    rw [← expandBlocksPos_sq_sum bs hpos_w]
    have hy_ofFn : expandBlocksPos bs = List.ofFn y := by
      apply List.ext_getElem (by simp [hlen_y])
      intro i hi1 _; simp [y]
    rw [hy_ofFn, List.map_ofFn, List.sum_ofFn]; rfl
  have hdot_sq_le : (∑ i : Fin j, (c i : ℝ) * v i) ^ 2 ≤ pavSqR bs := by
    have h1 := pow_le_pow_left₀ hdot_nn habel 2
    have hysq_nn : 0 ≤ ∑ i : Fin j, (y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hy_sq] at hcs hysq_nn
    nlinarith
  -- Finally, since every block weight `b.2 ∈ {1..11}` divides `27720`, `27720 * pavSqR bs = pavSq27720`!
  have hdvd : ∀ b ∈ bs, b.2 ∣ 27720 := fun b hb => by
    have hpos := hpos_w b hb
    have hle_j : b.2 ≤ j := by
      have h1 : b.2 ≤ (bs.map Prod.snd).sum := List.le_sum_of_mem (List.mem_map_of_mem hb)
      have h2 : (bs0.map Prod.snd).sum = j := by
        dsimp only [bs0]; rw [List.map_map]
        have hm : List.map (Prod.snd ∘ fun x : ℤ => (x, 1)) (List.ofFn c) = List.replicate j 1 := by
          apply List.ext_getElem <;> simp
        rw [hm]; simp
      omega
    have hle11 : b.2 ≤ 11 := le_trans hle_j hj11
    interval_cases b.2 <;> decide
  have hscale : (27720 : ℝ) * pavSqR bs = (pavSq27720 (List.ofFn c) : ℝ) := by
    unfold pavSq27720
    have hfold : ∀ (l : List (ℤ × ℕ)) (init : ℕ),
        (∀ b ∈ l, 0 < b.2 ∧ b.2 ∣ 27720) →
        ((l.foldl (fun acc b => if 0 < b.1 then acc + b.1.toNat * b.1.toNat * (27720 / b.2) else acc) init : ℕ) : ℝ) =
        (init : ℝ) + (27720 : ℝ) * pavSqR l := by
      intro l; induction l with
      | nil => intro init _; simp [pavSqR]
      | cons b rest ihl =>
        intro init hl
        rw [List.foldl_cons, ihl _ (fun x hx => hl x (by simp [hx]))]
        simp only [pavSqR, List.map_cons, List.sum_cons, mul_add]
        have ⟨hbp, hbdvd⟩ := hl b (by simp)
        by_cases hpos : 0 < b.1
        · simp only [hpos, ↓reduceIte, Nat.cast_add, Nat.cast_mul]
          have htoNat : ((b.1.toNat : ℕ) : ℝ) = (b.1 : ℝ) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg (le_of_lt hpos)]
          have hdiv : ((27720 / b.2 : ℕ) : ℝ) = (27720 : ℝ) / (b.2 : ℝ) := by
            rw [Nat.cast_div hbdvd (Nat.cast_ne_zero.mpr (by omega))]; norm_num
          rw [htoNat, hdiv]; ring
        · simp [hpos]
    have h0 := hfold bs 0 (fun b hb => ⟨hpos_w b hb, hdvd b hb⟩)
    simpa using h0.symm
  rw [← hscale]
  nlinarith

/-- Signed-triple item for `|S| = 3`: `(isPPM, i, k, l)` with `i < k < l < j`,
representing `v_i + v_k + v_l` (`isPPM = false`) or `v_i + v_k - v_l` (`isPPM = true`). -/
abbrev ConeItem := Bool × ℕ × ℕ × ℕ

/-- Signed coefficient vector `Fin j → ℤ` of a `ConeItem`. -/
def itemVec (j : ℕ) (it : ConeItem) : List ℤ :=
  let (isPPM, i, k, l) := it
  (List.range j).map fun idx =>
    (if idx == i then (1 : ℤ) else 0) +
    (if idx == k then (1 : ℤ) else 0) +
    (if idx == l then (if isPPM then (-1 : ℤ) else (1 : ℤ)) else 0)

/-- Dominance relation on `ConeItem`: `itemDominates a b = true` implies `a · v ≥ b · v`
for every nonnegative nonincreasing vector `v_0 ≥ ... ≥ v_{j-1} ≥ 0`. -/
def itemDominates (a b : ConeItem) : Bool :=
  let (ka, ia, ka2, la) := a
  let (kb, ib, kb2, lb) := b
  match ka, kb with
  | false, false => decide (ia ≤ ib ∧ ka2 ≤ kb2 ∧ la ≤ lb)
  | true, true => decide (ia ≤ ib ∧ ka2 ≤ kb2 ∧ lb ≤ la)
  | false, true => decide (ia ≤ ib ∧ ka2 ≤ kb2)
  | true, false => false

/-- Pointwise addition of two equal-length `List ℤ` vectors. -/
def vecAddZ (a b : List ℤ) : List ℤ :=
  List.zipWith (· + ·) a b

/-- Boolean validity check for a `ConeItem`: `i < k < l < j`. -/
def itemValidB (j : ℕ) (it : ConeItem) : Bool :=
  let (_, i, k, l) := it
  decide (i < k ∧ k < l ∧ l < j)

/-- Enumerate all valid `ConeItem`s for dimension `j`. -/
def allConeItems (j : ℕ) : List ConeItem :=
  (List.range j).flatMap fun i =>
    ((List.range j).drop (i + 1)).flatMap fun k =>
      ((List.range j).drop (k + 1)).flatMap fun l =>
        [(false, i, k, l), (true, i, k, l)]

/-- Compact kernel-verified dominance + signed-PAV proof tree for `|S| = 3` spherical packing. -/
inductive Wt3Proof where
  | triv : Wt3Proof
  | contra : Wt3Proof
  | conflict (a b : ConeItem) (skipA skipB : Wt3Proof) : Wt3Proof
  | dropBad (u : ConeItem) (next : Wt3Proof) : Wt3Proof
  | split (u : ConeItem) (take skip : Wt3Proof) : Wt3Proof
  deriving Repr, DecidableEq

/-- Pure-kernel checker for a `Wt3Proof` certificate at `(j, q100, capPairs)`. -/
def checkWt3ProofAux (j q100 capPairs : ℕ) :
    Wt3Proof → List ConeItem → ℕ → List ℤ → Bool
  | .triv, avail, chosenCnt, _ => decide (chosenCnt + avail.length ≤ capPairs)
  | .contra, _, chosenCnt, chosenSum =>
      decide (100 * pavSq27720 chosenSum < 27720 * chosenCnt * chosenCnt * q100)
  | .conflict a b skipA skipB, avail, chosenCnt, chosenSum =>
      itemValidB j a && itemValidB j b && (a != b) &&
      decide (100 * pavSq27720 (vecAddZ (itemVec j a) (itemVec j b)) < 27720 * 4 * q100) &&
      checkWt3ProofAux j q100 capPairs skipA (avail.filter fun q => !itemDominates a q) chosenCnt chosenSum &&
      checkWt3ProofAux j q100 capPairs skipB (avail.filter fun q => !itemDominates b q) chosenCnt chosenSum
  | .dropBad u next, avail, chosenCnt, chosenSum =>
      itemValidB j u && (avail.contains u) &&
      decide (100 * pavSq27720 (vecAddZ chosenSum (itemVec j u)) < 27720 * (chosenCnt + 1) * (chosenCnt + 1) * q100) &&
      checkWt3ProofAux j q100 capPairs next (avail.filter fun q => !itemDominates u q) chosenCnt chosenSum
  | .split u take skip, avail, chosenCnt, chosenSum =>
      itemValidB j u && (avail.contains u) &&
      checkWt3ProofAux j q100 capPairs take (avail.filter fun q => q != u) (chosenCnt + 1) (vecAddZ chosenSum (itemVec j u)) &&
      checkWt3ProofAux j q100 capPairs skip (avail.filter fun q => !itemDominates u q) chosenCnt chosenSum

/-- Top-level pure-kernel verifier for `|S| = 3` at `(j, q100, cap)` (`θ^2 ≥ q100/100`). -/
def checkWt3Cert (j q100 cap : ℕ) (pf : Wt3Proof) : Bool :=
  if j < 3 then true
  else if q100 ≤ 100 then decide (8 * Nat.choose j 3 ≤ cap)
  else if 300 < q100 then true
  else if 250 < q100 then decide (2 ≤ cap)
  else checkWt3ProofAux j q100 (cap / 2) pf (allConeItems j) 0 (List.replicate j 0)

/-- Certified `|S| = 3` spherical-packing lookup table `(q100, cap)` sorted descending by `q100`,
mirroring `tools/wbounds/src/sc_caps.rs::cone_wt3_table`. -/
def coneWt3Table (j : ℕ) : List (ℕ × ℕ) :=
  match j with
  | 3 => [(201, 2), (120, 4)]
  | 4 => [(251, 2), (234, 4), (226, 6), (151, 8), (135, 10), (120, 14)]
  | 5 => [(251, 2), (234, 4), (226, 6), (201, 8), (185, 12), (135, 20), (120, 26)]
  | 6 => [(251, 2), (234, 4), (226, 6), (201, 8), (185, 16), (151, 20), (120, 40)]
  | 7 => [(251, 2), (234, 4), (226, 6), (201, 10), (175, 20), (170, 22), (151, 30), (135, 40), (130, 50), (120, 70)]
  | 8 => [(251, 2), (234, 4), (226, 6), (220, 10), (201, 12), (170, 24), (165, 30), (160, 32), (140, 42), (135, 44), (130, 62), (125, 70), (120, 72)]
  | 9 => [(251, 2), (234, 4), (226, 6), (220, 10), (201, 14), (170, 28), (165, 30), (160, 32), (155, 42), (151, 44), (135, 56), (130, 74), (125, 84), (120, 88)]
  | 10 => [(251, 2), (234, 4), (226, 6), (220, 10), (201, 16), (165, 32), (160, 34), (155, 42), (151, 46), (145, 58), (135, 72), (130, 86), (125, 100), (120, 108)]
  | 11 => [(251, 2), (234, 4), (226, 6), (220, 10), (201, 18), (160, 36), (155, 42), (151, 46), (145, 66), (135, 90), (130, 98), (125, 116), (120, 128)]
  | _ => []

def coneWt3Certs_3 : List (ℕ × ℕ × Wt3Proof) := [
  (201, 2, (.dropBad (true,0,1,2) .triv)),
  (120, 4, .triv),
]

def coneWt3Certs_4 : List (ℕ × ℕ × Wt3Proof) := [
  (251, 2, .triv),
  (234, 4, (.dropBad (true,0,1,3) (.dropBad (false,0,2,3) .triv))),
  (226, 6, (.dropBad (true,0,1,3) (.dropBad (false,1,2,3) .triv))),
  (151, 8, (.dropBad (true,0,2,3) (.conflict (true,0,1,3) (false,0,2,3) .triv .triv))),
  (135, 10, (.dropBad (true,1,2,3) (.conflict (true,0,1,2) (true,0,2,3) (.conflict (true,0,2,3) (false,1,2,3) .triv .triv) (.conflict (true,0,1,2) (false,1,2,3) .triv .triv)))),
  (120, 14, (.conflict (true,0,1,2) (true,1,2,3) .triv .triv)),
]

def coneWt3Certs_5 : List (ℕ × ℕ × Wt3Proof) := [
  (251, 2, .triv),
  (234, 4, (.dropBad (false,0,1,4) (.dropBad (false,0,2,3) .triv))),
  (226, 6, (.dropBad (false,0,2,4) (.dropBad (true,0,1,4) (.dropBad (false,1,2,3) (.conflict (false,0,1,4) (false,0,2,3) .triv .triv))))),
  (201, 8, (.dropBad (false,0,2,4) (.dropBad (true,0,1,4) (.conflict (false,0,1,4) (false,0,2,3) .triv .triv)))),
  (185, 12, (.dropBad (true,0,2,4) (.dropBad (false,1,2,4) (.conflict (true,0,1,4) (false,0,2,3) (.conflict (false,0,2,4) (false,1,2,3) .triv .triv) .triv)))),
  (135, 20, (.dropBad (true,1,2,4) (.dropBad (true,0,3,4) (.conflict (true,0,1,3) (false,0,3,4) (.conflict (true,0,1,4) (false,1,3,4) .triv .triv) (.conflict (true,0,1,2) (false,0,2,4) (.conflict (true,0,2,3) (false,1,2,3) .triv .triv) .triv))))),
  (120, 26, (.dropBad (true,1,3,4) (.conflict (true,0,2,4) (false,1,3,4) .triv (.conflict (false,0,3,4) (true,1,2,4) (.conflict (true,0,1,2) (true,1,2,4) .triv .triv) (.conflict (true,0,2,3) (true,0,3,4) .triv .triv))))),
]

def coneWt3Certs_6 : List (ℕ × ℕ × Wt3Proof) := [
  (251, 2, .triv),
  (234, 4, (.dropBad (false,0,1,4) (.dropBad (false,0,2,3) .triv))),
  (226, 6, (.dropBad (false,0,1,5) (.dropBad (false,0,2,4) (.dropBad (false,1,2,3) (.conflict (false,0,1,4) (false,0,2,3) .triv .triv))))),
  (201, 8, (.dropBad (false,0,2,4) (.dropBad (true,0,1,5) (.conflict (false,0,1,4) (false,0,2,3) .triv .triv)))),
  (185, 16, (.dropBad (false,0,2,5) (.dropBad (false,1,2,4) (.conflict (true,0,1,5) (false,0,2,3) .triv .triv)))),
  (151, 20, (.dropBad (true,0,2,5) (.dropBad (false,1,3,5) (.conflict (true,0,1,5) (false,0,2,5) (.conflict (false,0,2,5) (false,1,3,4) (.conflict (false,0,1,5) (false,2,3,4) .triv .triv) (.conflict (false,0,3,5) (false,1,2,4) (.conflict (false,0,3,4) (false,1,2,5) .triv .triv) (.conflict (false,0,4,5) (false,1,2,3) .triv .triv))) (.conflict (true,0,1,4) (false,0,2,4) (.conflict (true,0,1,5) (false,1,2,4) (.conflict (false,0,1,5) (false,2,3,4) .triv .triv) .triv) .triv))))),
  (120, 40, (.dropBad (true,1,3,5) (.conflict (true,0,2,5) (false,1,3,5) (.conflict (true,0,1,4) (false,2,3,4) (.conflict (true,0,1,5) (false,2,3,5) .triv .triv) .triv) (.conflict (false,0,3,5) (true,1,2,5) (.conflict (true,0,2,4) (false,1,3,4) .triv (.conflict (true,0,1,2) (false,1,2,5) .triv .triv)) (.conflict (true,0,2,4) (false,1,3,4) (.conflict (true,0,1,4) (false,2,3,4) .triv (.conflict (true,0,3,5) (false,1,2,5) .triv .triv)) (.conflict (true,0,2,3) (true,0,3,5) (.conflict (true,0,3,5) (false,1,2,5) .triv (.conflict (true,0,2,4) (true,0,4,5) .triv .triv)) .triv)))))),
]

def coneWt3Certs_7 : List (ℕ × ℕ × Wt3Proof) := [
  (251, 2, .triv),
  (234, 4, (.dropBad (false,0,1,4) (.dropBad (false,0,2,3) .triv))),
  (226, 6, (.dropBad (false,0,1,5) (.dropBad (false,0,2,4) (.dropBad (false,1,2,3) (.conflict (false,0,1,4) (false,0,2,3) .triv .triv))))),
  (201, 10, (.dropBad (false,0,2,4) (.dropBad (true,0,1,6) (.conflict (false,0,1,4) (false,0,2,3) .triv .triv)))),
  (175, 20, (.dropBad (false,1,2,5) (.dropBad (true,0,2,6) (.dropBad (false,0,3,6) (.conflict (true,0,1,6) (false,0,2,4) (.conflict (false,0,2,5) (false,1,2,3) (.conflict (false,0,1,5) (false,1,2,4) .triv .triv) (.conflict (false,0,1,6) (false,0,3,4) .triv .triv)) (.conflict (true,0,1,3) (false,0,2,3) .triv .triv)))))),
  (170, 22, (.dropBad (false,1,2,5) (.dropBad (true,0,2,6) (.dropBad (false,0,3,6) (.conflict (true,0,1,6) (false,0,2,4) (.conflict (false,0,2,5) (false,1,2,4) (.conflict (false,0,1,5) (false,1,3,4) .triv .triv) (.conflict (false,0,2,6) (false,0,3,4) (.conflict (false,0,3,5) (false,1,2,3) .triv .triv) .triv)) (.conflict (true,0,1,3) (false,0,2,3) .triv .triv)))))),
  (151, 30, (.dropBad (true,0,2,6) (.dropBad (false,1,3,5) (.conflict (true,0,1,6) (false,1,2,4) (.conflict (false,0,3,5) (false,1,2,4) (.conflict (false,0,2,5) (false,1,3,4) .triv .triv) (.conflict (false,0,4,5) (false,1,2,3) .triv .triv)) (.conflict (true,0,1,6) (false,0,3,5) (.conflict (false,0,4,5) (false,1,2,3) .triv .triv) (.conflict (true,0,1,4) (false,0,2,4) .triv .triv)))))),
  (135, 40, (.dropBad (false,1,3,6) (.dropBad (true,0,3,6) (.dropBad (true,1,2,6) (.conflict (true,0,1,5) (false,0,4,5) (.conflict (false,0,2,6) (false,1,3,5) (.conflict (false,0,1,6) (false,2,3,5) .triv .triv) (.conflict (false,0,3,6) (false,1,2,5) .triv (.conflict (true,0,1,6) (false,0,4,6) .triv .triv))) (.conflict (true,0,1,4) (false,1,3,4) (.conflict (false,0,2,6) (false,1,3,5) .triv (.conflict (true,0,2,6) (false,1,3,4) .triv .triv)) (.conflict (true,0,1,3) (false,0,3,4) (.conflict (true,0,2,5) (false,1,2,5) .triv .triv) (.conflict (true,0,2,4) (false,1,2,4) .triv .triv)))))))),
  (130, 50, (.dropBad (true,1,3,6) (.dropBad (false,2,4,6) (.dropBad (true,0,4,6) (.conflict (true,0,2,6) (false,1,3,4) (.conflict (true,0,1,6) (false,2,3,4) (.conflict (false,0,4,6) (false,2,3,5) (.conflict (false,0,3,6) (false,2,4,5) .triv .triv) (.conflict (false,0,5,6) (false,2,3,4) .triv .triv)) (.conflict (true,0,1,5) (false,1,3,5) (.conflict (true,0,1,6) (false,1,3,6) .triv .triv) .triv)) (.conflict (false,0,3,4) (true,1,2,6) (.conflict (true,0,1,2) (true,0,2,6) .triv .triv) (.conflict (true,0,2,5) (false,0,4,5) (.conflict (true,0,2,6) (false,0,4,6) .triv .triv) (.conflict (true,0,1,3) (true,0,3,6) .triv .triv)))))))),
  (120, 70, (.dropBad (true,1,3,6) (.conflict (true,0,2,6) (false,1,3,5) (.conflict (true,0,1,6) (false,2,3,5) .triv .triv) (.conflict (true,0,3,6) (false,1,2,5) .triv .triv)))),
]

def coneWt3Certs_8 : List (ℕ × ℕ × Wt3Proof) := [
  (251, 2, .triv),
  (234, 4, (.dropBad (false,0,1,4) (.dropBad (false,0,2,3) .triv))),
  (226, 6, (.dropBad (false,0,1,5) (.dropBad (false,0,2,4) (.dropBad (false,1,2,3) (.conflict (false,0,1,4) (false,0,2,3) .triv .triv))))),
  (220, 10, (.dropBad (false,0,2,4) (.dropBad (false,0,1,7) (.conflict (false,0,1,4) (false,0,2,3) .triv .triv)))),
  (201, 12, (.dropBad (false,0,2,4) (.dropBad (true,0,1,7) (.conflict (false,0,1,4) (false,0,2,3) .triv .triv)))),
  (170, 24, (.dropBad (false,0,3,6) (.dropBad (false,1,2,5) (.dropBad (true,0,2,7) (.conflict (true,0,1,7) (false,0,2,4) (.conflict (false,0,2,5) (false,1,2,4) (.conflict (false,0,1,5) (false,1,3,4) .triv .triv) (.conflict (false,0,1,7) (false,0,3,4) (.conflict (false,0,2,6) (false,0,3,4) .triv .triv) .triv)) (.conflict (true,0,1,3) (false,0,2,3) .triv .triv)))))),
  (165, 30, (.dropBad (false,1,2,6) (.dropBad (true,0,2,7) (.dropBad (false,1,3,5) (.dropBad (false,0,3,7) (.conflict (true,0,1,7) (false,0,2,4) (.conflict (false,0,1,6) (false,1,2,4) .triv (.conflict (false,0,1,7) (false,0,3,5) (.conflict (false,0,3,6) (false,1,2,3) .triv .triv) .triv)) .triv)))))),
  (160, 32, (.dropBad (false,1,2,6) (.dropBad (true,0,2,7) (.dropBad (false,1,3,5) (.dropBad (false,0,3,7) (.conflict (true,0,1,7) (false,0,2,5) (.conflict (false,0,2,6) (false,1,2,4) (.conflict (false,0,2,5) (false,1,3,4) .triv .triv) (.conflict (false,0,2,7) (false,0,3,5) (.conflict (false,0,4,5) (false,1,2,3) .triv .triv) .triv)) (.conflict (false,0,1,7) (false,1,2,4) .triv .triv))))))),
  (140, 42, (.dropBad (false,1,3,6) (.dropBad (true,0,3,7) (.dropBad (true,1,2,7) (.conflict (false,0,2,6) (false,1,3,4) (.conflict (true,0,1,7) (false,1,3,5) (.conflict (false,0,1,6) (false,2,3,4) .triv .triv) (.conflict (true,0,1,4) (false,0,3,4) .triv .triv)) (.conflict (true,0,1,5) (false,0,3,5) (.conflict (false,0,4,6) (false,1,2,3) (.conflict (false,0,3,4) (false,1,2,6) .triv (.conflict (true,0,1,6) (false,0,3,6) .triv .triv)) (.conflict (true,0,1,7) (false,0,3,7) .triv .triv)) (.conflict (true,0,1,4) (false,1,2,4) (.conflict (true,0,1,6) (false,1,2,6) .triv .triv) (.conflict (true,0,1,2) (false,0,2,3) (.conflict (true,0,1,4) (false,0,3,4) .triv (.conflict (true,0,1,3) (false,1,2,3) .triv .triv)) .triv)))))))),
  (135, 44, (.dropBad (false,1,3,6) (.dropBad (true,0,3,7) (.dropBad (true,1,2,7) (.conflict (false,0,2,7) (false,1,3,4) (.conflict (false,0,2,6) (false,1,3,5) (.conflict (false,0,1,7) (false,2,3,4) .triv (.conflict (true,0,1,4) (false,1,3,4) .triv .triv)) (.conflict (true,0,1,5) (false,0,4,5) (.conflict (false,0,3,6) (false,1,2,5) .triv .triv) (.conflict (true,0,1,3) (false,0,3,4) (.conflict (false,0,1,7) (false,2,3,4) .triv .triv) .triv))) (.conflict (true,0,1,5) (false,0,4,5) (.conflict (false,0,3,7) (false,1,2,4) (.conflict (false,0,3,6) (false,1,2,5) (.conflict (false,0,3,5) (false,1,2,6) .triv .triv) (.conflict (true,0,1,6) (false,0,4,6) .triv .triv)) (.conflict (true,0,1,7) (false,0,4,7) .triv (.conflict (true,0,1,6) (false,0,4,6) .triv .triv))) (.conflict (true,0,1,3) (false,0,3,4) (.conflict (true,0,2,5) (false,1,2,5) (.conflict (false,0,3,5) (false,1,2,6) (.conflict (true,0,2,6) (false,1,2,6) .triv .triv) (.conflict (true,0,2,6) (false,0,3,6) (.conflict (false,0,3,6) (false,1,2,5) .triv .triv) .triv)) (.conflict (true,0,2,5) (false,0,3,5) (.conflict (true,0,2,6) (false,0,3,6) .triv .triv) .triv)) (.conflict (true,0,2,5) (false,1,2,5) (.conflict (true,0,1,2) (false,0,2,4) (.conflict (true,0,2,6) (false,1,2,6) .triv .triv) .triv) (.conflict (true,0,1,2) (false,0,2,4) (.conflict (true,0,2,3) (false,1,2,3) .triv .triv) .triv))))))))),
  (130, 62, (.dropBad (false,1,3,7) (.dropBad (true,0,4,7) (.dropBad (false,2,4,6) (.conflict (true,0,2,7) (false,1,3,4) (.conflict (false,0,2,7) (false,1,3,5) (.conflict (true,0,1,7) (false,2,3,4) .triv (.conflict (true,0,1,5) (false,1,3,5) .triv .triv)) (.conflict (false,0,3,7) (false,1,2,5) .triv .triv)) (.conflict (false,0,3,7) (false,1,2,5) (.conflict (false,0,3,4) (true,1,2,7) (.conflict (true,0,1,2) (false,0,2,7) .triv .triv) (.conflict (true,0,2,5) (false,0,4,5) .triv .triv)) (.conflict (true,0,2,6) (false,0,4,6) .triv (.conflict (true,0,1,3) (false,0,3,7) .triv .triv)))))))),
  (125, 70, (.dropBad (false,1,4,7) (.dropBad (true,1,3,7) (.dropBad (true,0,5,7) (.conflict (true,0,2,7) (false,1,3,5) (.conflict (false,0,2,7) (false,1,4,5) (.conflict (false,0,1,7) (false,2,4,5) .triv .triv) (.conflict (false,0,4,7) (false,1,2,5) (.conflict (true,0,1,7) (false,2,3,5) .triv .triv) .triv)) (.conflict (true,0,3,7) (false,1,2,5) (.conflict (false,0,4,5) (false,1,2,7) (.conflict (false,0,3,5) (true,1,2,7) .triv .triv) (.conflict (true,0,2,6) (false,0,5,6) .triv .triv)) (.conflict (true,0,2,4) (false,0,4,5) (.conflict (true,0,2,6) (false,0,5,6) .triv (.conflict (true,0,1,3) (false,1,3,4) .triv .triv)) .triv))))))),
  (120, 72, (.dropBad (false,1,4,7) (.dropBad (true,1,3,7) (.dropBad (true,0,6,7) (.conflict (true,0,2,7) (false,1,3,5) (.conflict (true,0,1,7) (false,2,3,5) (.conflict (false,0,3,7) (false,1,4,5) (.conflict (false,0,1,7) (false,3,4,5) .triv .triv) .triv) (.conflict (false,0,4,7) (false,1,3,5) (.conflict (true,0,1,4) (false,1,4,5) .triv .triv) .triv)) (.conflict (true,0,3,7) (false,1,2,5) (.conflict (false,0,3,5) (true,1,2,7) .triv (.conflict (true,0,2,5) (false,0,5,6) .triv .triv)) (.conflict (true,0,2,5) (false,0,5,6) (.conflict (false,0,5,7) (false,1,3,4) .triv (.conflict (true,0,5,7) (false,1,2,3) .triv .triv)) (.conflict (true,0,2,4) (false,0,4,6) (.conflict (true,0,1,4) (false,2,3,4) .triv .triv) .triv)))))))),
]

def coneWt3Certs_9 : List (ℕ × ℕ × Wt3Proof) := [
  (251, 2, .triv),
  (234, 4, (.dropBad (false,0,1,4) (.dropBad (false,0,2,3) .triv))),
  (226, 6, (.dropBad (false,0,1,5) (.dropBad (false,0,2,4) (.dropBad (false,1,2,3) (.conflict (false,0,1,4) (false,0,2,3) .triv .triv))))),
  (220, 10, (.dropBad (false,0,2,4) (.dropBad (false,0,1,7) (.conflict (false,0,1,4) (false,0,2,3) .triv .triv)))),
  (201, 14, (.dropBad (false,0,2,4) (.dropBad (true,0,1,8) (.conflict (false,0,1,4) (false,0,2,3) .triv .triv)))),
  (170, 28, (.dropBad (false,0,3,6) (.dropBad (false,1,2,5) (.dropBad (false,0,2,8) (.conflict (false,0,1,8) (false,0,2,4) (.conflict (false,0,2,5) (false,1,2,4) .triv (.conflict (false,0,1,7) (false,0,3,4) .triv .triv)) (.conflict (true,0,1,3) (false,0,2,3) .triv .triv)))))),
  (165, 30, (.dropBad (false,0,3,7) (.dropBad (false,1,2,6) (.dropBad (true,0,2,8) (.dropBad (false,1,3,5) (.conflict (false,0,1,8) (false,0,3,4) (.conflict (false,0,1,6) (false,1,2,4) .triv (.conflict (false,0,1,7) (false,0,3,5) (.conflict (false,0,3,6) (false,1,2,3) .triv .triv) .triv)) (.conflict (true,0,1,8) (false,0,2,4) (.conflict (false,0,1,6) (false,1,2,4) .triv .triv) (.conflict (true,0,1,3) (false,0,2,3) .triv .triv)))))))),
  (160, 32, (.dropBad (false,0,3,7) (.dropBad (false,1,2,6) (.dropBad (true,0,2,8) (.dropBad (false,1,3,5) (.conflict (true,0,1,8) (false,0,2,5) (.conflict (false,0,2,6) (false,1,2,4) (.conflict (false,0,1,7) (false,1,2,4) .triv .triv) (.conflict (false,0,1,8) (false,0,3,5) (.conflict (false,0,2,7) (false,0,3,5) (.conflict (false,0,4,5) (false,1,2,3) .triv .triv) .triv) .triv)) (.conflict (false,0,1,7) (false,1,2,4) .triv (.conflict (true,0,1,3) (false,0,2,3) .triv .triv)))))))),
  (155, 42, (.dropBad (false,1,3,5) (.dropBad (true,0,2,8) (.dropBad (false,0,3,8) (.dropBad (false,1,2,7) (.conflict (true,0,1,8) (false,0,3,5) (.conflict (false,0,4,5) (false,1,2,3) (.conflict (false,0,2,7) (false,1,2,4) .triv .triv) (.conflict (false,0,2,8) (false,0,3,5) (.split (false,0,1,2) (.split (false,0,1,3) (.split (false,0,1,4) (.split (false,0,1,5) (.split (false,0,2,3) (.split (false,0,2,4) (.split (false,0,1,6) (.split (false,0,2,5) (.split (false,0,3,4) (.split (false,0,2,6) (.split (false,0,3,5) (.split (false,0,1,7) (.split (false,0,3,6) (.split (false,0,4,5) (.split (false,0,2,7) (.split (false,0,4,6) (.split (false,0,3,7) (.split (false,0,4,7) (.split (false,0,5,6) (.split (false,0,5,7) (.split (false,0,1,8) (.dropBad (false,0,6,7) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv)) (.conflict (true,0,1,8) (false,1,2,4) .triv (.conflict (true,0,1,5) (false,0,2,5) .triv .triv)))))))),
  (151, 44, (.dropBad (false,1,3,5) (.dropBad (true,0,2,8) (.dropBad (false,0,4,8) (.dropBad (false,1,2,8) (.conflict (true,0,1,8) (false,0,3,5) (.conflict (false,0,3,5) (false,1,2,4) .triv (.conflict (false,0,2,8) (false,0,4,6) (.conflict (false,0,4,5) (false,1,2,3) .triv .triv) .triv)) (.conflict (true,0,1,8) (false,1,2,4) .triv .triv))))))),
  (135, 56, (.dropBad (false,1,3,6) (.dropBad (true,0,3,8) (.dropBad (true,1,2,8) (.conflict (false,0,3,6) (false,1,2,5) (.conflict (false,0,2,7) (false,1,3,4) (.conflict (false,0,1,7) (false,2,3,4) .triv .triv) (.conflict (true,0,2,5) (false,1,2,5) (.conflict (true,0,1,3) (false,0,3,4) (.conflict (false,0,3,4) (false,1,2,7) .triv .triv) (.conflict (true,0,2,7) (false,1,2,7) .triv .triv)) (.conflict (true,0,1,3) (false,0,3,4) .triv .triv))) (.conflict (true,0,1,6) (false,0,4,6) (.conflict (false,0,4,7) (false,1,2,3) (.conflict (false,0,2,7) (false,1,3,4) .triv .triv) (.conflict (true,0,1,8) (false,0,4,8) .triv .triv)) (.conflict (true,0,1,3) (false,0,3,4) (.conflict (true,0,2,6) (false,0,3,6) (.conflict (false,0,2,7) (false,1,3,4) .triv .triv) (.conflict (false,0,2,7) (false,1,3,4) .triv .triv)) .triv))))))),
  (130, 74, (.dropBad (false,1,3,7) (.dropBad (true,0,4,8) (.dropBad (false,2,4,6) (.conflict (false,0,3,7) (false,1,2,5) (.conflict (true,0,2,8) (false,1,3,4) (.conflict (true,0,1,8) (false,2,3,4) .triv (.conflict (true,0,1,5) (false,1,3,5) .triv .triv)) (.conflict (false,0,3,4) (true,1,2,8) (.conflict (true,0,1,2) (false,0,2,7) .triv .triv) (.conflict (true,0,2,5) (false,0,4,5) .triv .triv))) (.conflict (true,0,2,6) (false,0,4,6) (.conflict (true,0,1,5) (false,0,5,7) (.conflict (false,0,5,7) (false,1,2,3) .triv .triv) (.conflict (true,0,1,3) (false,0,3,7) .triv .triv)) (.conflict (true,0,1,3) (false,0,3,7) (.conflict (true,0,3,8) (false,1,2,4) .triv .triv) .triv))))))),
  (125, 84, (.dropBad (false,1,3,8) (.dropBad (false,1,4,7) (.dropBad (true,0,5,8) (.conflict (false,0,2,8) (false,1,3,5) (.conflict (false,0,1,8) (false,2,3,5) (.conflict (false,0,2,7) (false,1,4,5) .triv .triv) .triv) (.conflict (false,0,3,8) (false,1,2,5) (.conflict (false,0,3,5) (false,1,2,8) .triv (.conflict (true,0,2,6) (false,0,5,6) .triv .triv)) (.conflict (true,0,2,6) (false,0,5,6) (.conflict (true,0,2,8) (false,0,5,8) .triv .triv) (.conflict (true,0,2,4) (false,0,4,5) (.conflict (true,0,1,3) (false,1,3,4) (.conflict (true,0,1,4) (false,2,3,4) .triv .triv) (.conflict (true,0,1,2) (false,1,2,4) .triv .triv)) .triv)))))))),
  (120, 88, (.dropBad (false,1,4,7) (.dropBad (true,1,3,8) (.dropBad (true,0,6,8) (.conflict (true,0,2,8) (false,1,3,5) (.conflict (false,0,3,7) (false,1,4,5) (.conflict (false,0,1,8) (false,2,4,5) .triv .triv) (.conflict (false,0,4,7) (false,1,3,5) .triv .triv)) (.conflict (true,0,3,8) (false,1,2,5) (.conflict (false,0,4,5) (false,1,2,8) (.conflict (false,0,3,5) (true,1,2,8) .triv .triv) (.conflict (true,0,2,5) (false,0,5,6) (.conflict (false,0,5,8) (false,1,2,4) .triv .triv) .triv)) (.conflict (true,0,2,5) (false,0,5,6) (.conflict (true,0,2,7) (false,0,6,7) .triv (.conflict (false,0,5,8) (false,1,2,4) .triv (.conflict (true,0,5,8) (false,1,2,3) .triv .triv))) (.conflict (true,0,2,4) (false,0,4,6) (.conflict (true,0,1,4) (false,2,3,4) .triv .triv) .triv)))))))),
]

def coneWt3Certs_10 : List (ℕ × ℕ × Wt3Proof) := [
  (251, 2, .triv),
  (234, 4, (.dropBad (false,0,1,4) (.dropBad (false,0,2,3) .triv))),
  (226, 6, (.dropBad (false,0,1,5) (.dropBad (false,0,2,4) (.dropBad (false,1,2,3) (.conflict (false,0,1,4) (false,0,2,3) .triv .triv))))),
  (220, 10, (.dropBad (false,0,2,4) (.dropBad (false,0,1,7) (.conflict (false,0,1,4) (false,0,2,3) .triv .triv)))),
  (201, 16, (.dropBad (false,0,2,4) (.dropBad (true,0,1,9) (.conflict (false,0,1,4) (false,0,2,3) .triv .triv)))),
  (165, 32, (.dropBad (false,0,3,7) (.dropBad (false,1,2,6) (.dropBad (false,0,2,9) (.dropBad (false,1,3,5) (.conflict (false,0,1,9) (false,0,2,5) (.conflict (false,0,1,6) (false,1,2,4) .triv (.conflict (false,0,1,7) (false,0,3,5) .triv .triv)) (.conflict (true,0,1,9) (false,0,2,4) .triv (.conflict (true,0,1,3) (false,0,2,3) .triv .triv)))))))),
  (160, 34, (.dropBad (false,0,3,7) (.dropBad (false,1,2,6) (.dropBad (true,0,2,9) (.dropBad (false,1,3,5) (.conflict (true,0,1,9) (false,0,2,5) (.conflict (false,0,2,6) (false,1,2,4) (.conflict (false,0,1,7) (false,1,2,4) .triv .triv) (.conflict (false,0,1,8) (false,0,3,5) (.conflict (false,0,2,7) (false,0,3,5) .triv .triv) .triv)) (.conflict (false,0,1,7) (false,1,2,4) .triv (.conflict (true,0,1,3) (false,0,2,3) (.conflict (true,0,1,9) (false,0,3,4) .triv .triv) .triv)))))))),
  (155, 42, (.dropBad (false,0,3,8) (.dropBad (false,1,3,5) (.dropBad (true,0,2,9) (.dropBad (false,1,2,7) (.conflict (true,0,1,9) (false,0,3,5) (.conflict (false,0,4,5) (false,1,2,3) (.conflict (false,0,2,7) (false,1,2,4) .triv .triv) (.conflict (false,0,2,8) (false,0,3,5) (.conflict (false,0,1,9) (false,0,3,6) (.split (false,0,1,2) (.split (false,0,1,3) (.split (false,0,1,4) (.split (false,0,1,5) (.split (false,0,2,3) (.split (false,0,2,4) (.split (false,0,1,6) (.split (false,0,2,5) (.split (false,0,3,4) (.split (false,0,2,6) (.split (false,0,3,5) (.split (false,0,1,7) (.split (false,0,3,6) (.split (false,0,4,5) (.split (false,0,2,7) (.split (false,0,4,6) (.split (false,0,3,7) (.split (false,0,4,7) (.split (false,0,5,6) (.split (false,0,5,7) (.split (false,0,1,8) (.dropBad (false,0,6,7) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv)) (.conflict (true,0,1,9) (false,1,2,4) (.conflict (false,0,2,7) (false,1,2,4) .triv .triv) (.conflict (true,0,1,5) (false,0,2,5) .triv .triv)))))))),
  (151, 46, (.dropBad (false,1,3,5) (.dropBad (true,0,2,9) (.dropBad (false,0,4,8) (.dropBad (false,1,2,8) (.dropBad (false,0,3,9) (.conflict (true,0,1,9) (false,0,3,5) (.conflict (false,0,3,5) (false,1,2,4) .triv (.conflict (false,0,2,8) (false,0,4,6) (.conflict (false,0,4,5) (false,1,2,3) .triv .triv) .triv)) (.conflict (true,0,1,9) (false,1,2,4) .triv (.conflict (true,0,1,5) (false,0,2,5) .triv .triv))))))))),
  (145, 58, (.dropBad (false,1,3,6) (.dropBad (true,0,3,9) (.dropBad (true,1,2,9) (.dropBad (false,0,5,9) (.conflict (false,0,3,6) (false,1,2,4) (.conflict (false,0,2,6) (false,1,3,4) (.conflict (false,0,1,9) (false,1,3,5) .triv .triv) (.conflict (true,0,1,5) (false,1,2,5) (.conflict (true,0,1,9) (false,1,2,6) .triv .triv) (.conflict (true,0,1,4) (false,0,3,4) (.conflict (true,0,1,5) (false,0,3,5) .triv .triv) (.conflict (true,0,1,3) (false,1,2,3) .triv (.conflict (true,0,1,2) (false,0,2,3) .triv .triv))))) (.conflict (true,0,1,9) (false,0,3,7) (.conflict (false,0,2,9) (false,0,5,7) (.conflict (false,0,4,6) (false,1,2,3) .triv .triv) .triv) (.conflict (true,0,1,5) (false,0,3,5) (.conflict (true,0,2,9) (false,0,3,6) .triv .triv) (.conflict (true,0,1,2) (false,0,2,3) (.conflict (true,0,1,4) (false,0,3,4) .triv (.conflict (true,0,1,3) (false,1,2,3) .triv .triv)) .triv))))))))),
  (135, 72, (.dropBad (false,1,3,6) (.dropBad (true,0,3,9) (.dropBad (true,1,2,9) (.conflict (false,0,3,7) (false,1,2,4) (.conflict (false,0,2,7) (false,1,3,4) (.conflict (false,0,2,6) (false,1,3,5) .triv .triv) (.conflict (false,0,3,5) (false,1,2,6) (.conflict (true,0,2,6) (false,1,2,6) .triv .triv) (.conflict (true,0,1,5) (false,0,4,5) .triv .triv))) (.conflict (true,0,1,7) (false,0,4,7) (.conflict (true,0,1,9) (false,0,4,9) (.conflict (false,0,4,7) (false,1,2,3) .triv .triv) .triv) (.conflict (true,0,2,6) (false,0,3,6) .triv .triv))))))),
  (130, 86, (.dropBad (false,1,3,7) (.dropBad (true,0,4,9) (.dropBad (false,2,4,6) (.conflict (false,0,3,7) (false,1,2,5) (.conflict (true,0,2,9) (false,1,3,4) (.conflict (false,0,2,7) (false,1,3,5) .triv .triv) (.conflict (false,0,3,4) (true,1,2,9) (.conflict (true,0,1,2) (false,0,2,7) .triv .triv) .triv)) (.conflict (true,0,2,7) (false,0,4,7) (.conflict (true,0,1,6) (false,0,6,7) (.conflict (false,0,5,7) (false,1,2,3) .triv .triv) (.conflict (true,0,1,4) (false,0,4,7) .triv .triv)) (.conflict (true,0,1,3) (false,0,3,7) (.conflict (true,0,3,9) (false,1,2,4) .triv .triv) .triv))))))),
  (125, 100, (.dropBad (false,1,3,8) (.dropBad (false,1,4,7) (.dropBad (true,0,5,9) (.conflict (false,0,3,8) (false,1,2,5) (.conflict (false,0,2,8) (false,1,3,5) (.conflict (false,0,1,8) (false,2,3,5) .triv .triv) (.conflict (false,0,3,5) (false,1,2,8) .triv .triv)) (.conflict (true,0,2,7) (false,0,5,7) (.conflict (false,0,5,8) (false,1,2,3) .triv .triv) (.conflict (true,0,2,4) (false,0,4,5) (.conflict (true,0,1,3) (false,1,3,4) (.conflict (true,0,2,6) (false,0,5,6) .triv (.conflict (true,0,1,4) (false,2,3,4) .triv .triv)) (.conflict (true,0,2,6) (false,0,5,6) .triv (.conflict (true,0,1,2) (false,1,2,4) .triv .triv))) .triv))))))),
  (120, 108, (.dropBad (false,1,4,7) (.dropBad (false,1,3,9) (.dropBad (true,0,6,9) (.conflict (false,0,3,9) (false,1,2,5) (.conflict (false,0,2,9) (false,1,3,5) (.conflict (false,0,3,7) (false,1,4,5) .triv .triv) (.conflict (false,0,4,5) (false,1,2,8) .triv .triv)) (.conflict (true,0,2,5) (false,0,5,6) (.conflict (true,0,2,7) (false,0,6,7) (.conflict (false,0,5,9) (false,1,2,3) .triv .triv) (.conflict (false,0,5,9) (false,1,2,3) .triv .triv)) (.conflict (true,0,2,4) (false,0,4,6) .triv .triv))))))),
]

def coneWt3Certs_11 : List (ℕ × ℕ × Wt3Proof) := [
  (251, 2, .triv),
  (234, 4, (.dropBad (false,0,1,4) (.dropBad (false,0,2,3) .triv))),
  (226, 6, (.dropBad (false,0,1,5) (.dropBad (false,0,2,4) (.dropBad (false,1,2,3) (.conflict (false,0,1,4) (false,0,2,3) .triv .triv))))),
  (220, 10, (.dropBad (false,0,2,4) (.dropBad (false,0,1,7) (.conflict (false,0,1,4) (false,0,2,3) .triv .triv)))),
  (201, 18, (.dropBad (false,0,2,4) (.dropBad (true,0,1,10) (.conflict (false,0,1,4) (false,0,2,3) .triv .triv)))),
  (160, 36, (.dropBad (false,0,3,7) (.dropBad (false,1,2,6) (.dropBad (true,0,2,10) (.dropBad (false,1,3,5) (.conflict (true,0,1,10) (false,0,2,5) (.conflict (false,0,1,8) (false,0,3,5) (.conflict (false,0,2,6) (false,1,2,4) .triv .triv) (.conflict (false,0,1,7) (false,1,2,4) .triv (.split (false,0,1,2) (.split (false,0,1,3) (.split (false,0,1,4) (.split (false,0,1,5) (.split (false,0,1,6) (.split (false,0,2,3) (.split (false,0,1,7) (.split (false,0,2,4) (.split (false,0,1,8) (.split (false,0,2,5) (.split (false,0,2,6) (.split (false,0,1,9) (.split (false,0,2,7) (.split (false,0,2,8) (.split (false,0,1,10) (.split (false,0,2,9) (.split (false,0,2,10) (.split (false,0,3,4) (.dropBad (false,1,2,3) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv))) (.conflict (false,0,1,7) (false,1,2,4) .triv (.conflict (true,0,1,3) (false,0,2,3) (.conflict (true,0,1,10) (false,0,3,4) .triv (.conflict (true,0,1,4) (false,0,2,4) .triv .triv)) .triv)))))))),
  (155, 42, (.dropBad (false,0,3,8) (.dropBad (false,1,3,5) (.dropBad (true,0,2,10) (.dropBad (false,1,2,7) (.conflict (true,0,1,10) (false,0,3,5) (.conflict (false,0,4,5) (false,1,2,3) (.conflict (false,0,2,7) (false,1,2,4) (.conflict (false,0,2,5) (false,1,3,4) .triv .triv) (.conflict (false,0,2,8) (false,0,3,5) .triv .triv)) (.conflict (false,0,1,9) (false,0,3,6) (.conflict (false,0,2,8) (false,0,3,5) (.split (false,0,1,2) (.split (false,0,1,3) (.split (false,0,1,4) (.split (false,0,1,5) (.split (false,0,2,3) (.split (false,0,2,4) (.split (false,0,1,6) (.split (false,0,2,5) (.split (false,0,3,4) (.split (false,0,2,6) (.split (false,0,3,5) (.split (false,0,1,7) (.split (false,0,3,6) (.split (false,0,4,5) (.split (false,0,2,7) (.split (false,0,4,6) (.split (false,0,3,7) (.split (false,0,4,7) (.split (false,0,5,6) (.split (false,0,5,7) (.split (false,0,1,8) (.dropBad (false,0,6,7) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv) .triv)) (.conflict (false,0,1,10) (false,1,2,4) (.conflict (false,0,2,7) (false,1,2,4) .triv .triv) (.conflict (true,0,1,6) (false,0,2,6) (.conflict (true,0,1,10) (false,0,2,8) .triv .triv) (.conflict (true,0,1,4) (false,0,2,4) .triv .triv))))))))),
  (151, 46, (.dropBad (false,1,3,5) (.dropBad (true,0,2,10) (.dropBad (false,0,4,8) (.dropBad (false,1,2,8) (.dropBad (false,0,3,9) (.conflict (true,0,1,10) (false,0,3,5) (.conflict (false,0,3,5) (false,1,2,4) (.conflict (false,0,2,8) (false,1,2,5) .triv .triv) (.conflict (false,0,2,8) (false,0,4,6) (.conflict (false,0,4,5) (false,1,2,3) .triv (.conflict (false,0,1,10) (false,0,4,7) .triv .triv)) (.conflict (false,0,2,9) (false,0,3,6) .triv .triv))) (.conflict (true,0,1,10) (false,1,2,4) (.conflict (false,0,2,8) (false,1,2,5) .triv .triv) (.conflict (true,0,1,6) (false,0,2,6) .triv .triv))))))))),
  (145, 66, (.dropBad (false,1,3,6) (.dropBad (true,0,3,10) (.dropBad (false,0,5,9) (.dropBad (true,1,2,10) (.dropBad (false,0,4,10) (.conflict (false,0,3,6) (false,1,2,4) (.conflict (true,0,2,10) (false,1,2,5) (.conflict (false,0,2,6) (false,1,3,4) (.conflict (false,0,1,9) (false,1,3,5) .triv .triv) (.conflict (true,0,1,10) (false,1,2,6) .triv .triv)) (.conflict (true,0,1,4) (false,0,3,4) (.conflict (false,0,2,6) (false,1,3,4) .triv (.conflict (true,0,1,5) (false,0,3,5) .triv .triv)) (.conflict (true,0,1,3) (false,1,2,3) .triv (.conflict (true,0,1,2) (false,0,2,3) .triv .triv)))) (.conflict (true,0,1,10) (false,0,3,7) (.conflict (false,0,2,9) (false,0,5,7) .triv .triv) (.conflict (true,0,1,5) (false,0,3,5) (.conflict (true,0,2,10) (false,0,3,6) .triv .triv) (.conflict (true,0,1,2) (false,0,2,3) (.conflict (true,0,1,4) (false,0,3,4) .triv (.conflict (true,0,1,3) (false,1,2,3) .triv .triv)) .triv)))))))))),
  (135, 90, (.dropBad (false,1,3,6) (.dropBad (true,0,3,10) (.dropBad (true,1,2,10) (.conflict (false,0,4,7) (false,1,2,3) (.conflict (false,0,2,7) (false,1,3,4) .triv (.conflict (false,0,3,6) (false,1,2,5) .triv (.conflict (true,0,2,6) (false,0,3,6) .triv .triv))) (.conflict (true,0,1,8) (false,0,4,8) (.conflict (true,0,1,10) (false,0,4,10) .triv .triv) (.conflict (true,0,1,5) (false,0,4,5) .triv .triv))))))),
  (130, 98, (.dropBad (false,1,3,7) (.dropBad (true,0,4,10) (.dropBad (false,2,4,6) (.conflict (false,0,3,7) (false,1,2,5) (.conflict (false,0,3,5) (false,1,2,7) (.conflict (false,0,3,4) (false,1,2,10) (.conflict (true,0,1,2) (false,0,2,7) .triv .triv) .triv) (.conflict (false,0,2,7) (false,1,3,5) .triv .triv)) (.conflict (true,0,2,10) (false,0,5,8) (.conflict (true,0,1,8) (false,0,7,8) (.conflict (false,0,5,7) (false,1,2,3) .triv .triv) (.conflict (true,0,1,5) (false,0,5,7) .triv .triv)) (.conflict (true,0,2,6) (false,0,4,6) (.conflict (true,0,1,4) (false,0,4,7) (.conflict (false,0,3,10) (false,1,2,4) .triv .triv) .triv) (.conflict (true,0,1,3) (false,0,3,7) (.conflict (false,0,3,10) (false,1,2,4) .triv .triv) .triv)))))))),
  (125, 116, (.dropBad (false,1,3,8) (.dropBad (true,0,5,10) (.dropBad (false,1,4,7) (.conflict (false,0,3,8) (false,1,2,5) (.conflict (false,0,2,8) (false,1,3,5) .triv (.conflict (false,0,3,5) (false,1,2,8) .triv .triv)) (.conflict (true,0,2,8) (false,0,5,8) (.conflict (true,0,2,10) (false,0,5,10) .triv (.conflict (false,0,5,8) (false,1,2,3) .triv .triv)) (.conflict (true,0,2,4) (false,0,4,5) (.conflict (true,0,2,6) (false,0,5,6) .triv (.conflict (true,0,1,3) (false,1,3,4) (.conflict (true,0,1,4) (false,2,3,4) .triv .triv) (.conflict (true,0,1,2) (false,1,2,4) .triv .triv))) .triv))))))),
  (120, 128, (.dropBad (false,1,4,7) (.dropBad (false,1,3,9) (.dropBad (true,0,6,10) (.conflict (false,0,3,9) (false,1,2,5) (.conflict (false,0,2,9) (false,1,3,5) (.conflict (false,0,1,9) (false,2,3,5) .triv .triv) (.conflict (false,0,3,5) (false,1,2,9) .triv .triv)) (.conflict (true,0,2,7) (false,0,6,7) (.conflict (true,0,2,9) (false,0,6,9) .triv .triv) (.conflict (true,0,2,5) (false,0,5,6) (.conflict (false,0,5,9) (false,1,2,3) .triv .triv) .triv))))))),
]

def coneWt3Certs (j : ℕ) : List (ℕ × ℕ × Wt3Proof) :=
  match j with
  | 3 => coneWt3Certs_3
  | 4 => coneWt3Certs_4
  | 5 => coneWt3Certs_5
  | 6 => coneWt3Certs_6
  | 7 => coneWt3Certs_7
  | 8 => coneWt3Certs_8
  | 9 => coneWt3Certs_9
  | 10 => coneWt3Certs_10
  | 11 => coneWt3Certs_11
  | _ => []

/-- Kernel check for one row `j` of `coneWt3Table` against its `Wt3Proof` certificates. -/
def checkConeWt3Row (j : ℕ) : Bool :=
  ((coneWt3Certs j).map fun x => (x.1, x.2.1)) == coneWt3Table j &&
  (coneWt3Certs j).all fun (q100, cap, pf) => checkWt3Cert j q100 cap pf

/-- Kernel check for all rows `j = 3..11` of `coneWt3Table`. -/
def checkConeWt3Table : Bool :=
  [3, 4, 5, 6, 7, 8, 9, 10, 11].all checkConeWt3Row

/-- Kernel verification of all 86 entries of `coneWt3Table` (`j = 3..11`) via signed PAV certificates! -/
theorem coneWt3Table_ok : checkConeWt3Table = true := by decide +kernel

/-- Certified rational lookup function `coneWt3Cap (j num den : ℕ) : ℕ`:
returns the sharpest certified upper bound on `|{c ∈ {-1,0,1}^j : ‖c‖₁ = 3, (u · c)^2 ≥ num/den}|`. -/
def coneWt3Cap (j num den : ℕ) : ℕ :=
  if j < 3 then 0
  else if den == 0 then 8 * Nat.choose j 3
  else if 3 * den < num then 0
  else
    let rec go : List (ℕ × ℕ) → ℕ
      | [] => 8 * Nat.choose j 3
      | (q100, cap) :: rest =>
        if q100 * den ≤ num * 100 then cap else go rest
    go (coneWt3Table j)

private def itemValid (j : ℕ) (it : ConeItem) : Prop :=
  it.2.1 < it.2.2.1 ∧ it.2.2.1 < it.2.2.2 ∧ it.2.2.2 < j

private def itemVecFn (j : ℕ) (it : ConeItem) (idx : Fin j) : ℤ :=
  let (isPPM, i, k, l) := it
  (if idx.1 == i then (1 : ℤ) else 0) +
  (if idx.1 == k then (1 : ℤ) else 0) +
  (if idx.1 == l then (if isPPM then (-1 : ℤ) else (1 : ℤ)) else 0)

private noncomputable def itemDot {j : ℕ} (v : Fin j → ℝ) (it : ConeItem) : ℝ :=
  ∑ idx : Fin j, (itemVecFn j it idx : ℝ) * v idx

private lemma itemVec_eq_ofFn (j : ℕ) (it : ConeItem) :
    itemVec j it = List.ofFn (itemVecFn j it) := by
  rcases it with ⟨isPPM, i, k, l⟩
  apply List.ext_getElem (by simp [itemVec])
  intro idx h1 h2
  simp [itemVec, itemVecFn]

private lemma itemVec_length (j : ℕ) (it : ConeItem) :
    (itemVec j it).length = j := by
  rw [itemVec_eq_ofFn, List.length_ofFn]

private lemma itemDot_eq {j : ℕ} (v : Fin j → ℝ) {isPPM : Bool} {i k l : ℕ}
    (hv : itemValid j (isPPM, i, k, l)) :
    itemDot v (isPPM, i, k, l) =
      v ⟨i, by dsimp [itemValid] at hv; omega⟩ + v ⟨k, by dsimp [itemValid] at hv; omega⟩ +
      (if isPPM then -v ⟨l, by dsimp [itemValid] at hv; omega⟩ else v ⟨l, by dsimp [itemValid] at hv; omega⟩) := by
  dsimp only [itemValid] at hv
  rcases hv with ⟨hik, hkl, hlj⟩
  unfold itemDot itemVecFn
  have h1 : ∀ idx : Fin j,
      (((if idx.1 == i then (1 : ℤ) else 0) + (if idx.1 == k then (1 : ℤ) else 0) +
        (if idx.1 == l then (if isPPM then (-1 : ℤ) else (1 : ℤ)) else 0) : ℤ) : ℝ) * v idx =
      (if idx = ⟨i, by omega⟩ then v idx else 0) +
      (if idx = ⟨k, by omega⟩ then v idx else 0) +
      (if idx = ⟨l, by omega⟩ then (if isPPM then -v idx else v idx) else 0) := fun idx => by
    have hEq : ∀ (m : ℕ) (hm : m < j), (idx.1 == m) = decide (idx = ⟨m, hm⟩) := fun m hm => by
      by_cases h : idx = ⟨m, hm⟩
      · subst h; simp
      · have hne : idx.1 ≠ m := fun h1 => h (Fin.ext h1)
        simp [h, hne]
    rw [hEq i (by omega), hEq k (by omega), hEq l (by omega)]
    push_cast
    rw [add_mul, add_mul]
    congr 1
    · congr 1
      · by_cases h : idx = ⟨i, by omega⟩ <;> simp [h]
      · by_cases h : idx = ⟨k, by omega⟩ <;> simp [h]
    · cases isPPM <;> by_cases h : idx = ⟨l, by omega⟩ <;> simp [h]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma itemDot_le_of_dominates {j : ℕ} {v : Fin j → ℝ}
    (hanti : Antitone v) (hv_nn : ∀ idx : Fin j, 0 ≤ v idx)
    {a b : ConeItem} (ha : itemValid j a) (hb : itemValid j b)
    (hdom : itemDominates a b = true) :
    itemDot v b ≤ itemDot v a := by
  rcases a with ⟨ka, ia, ka2, la⟩
  rcases b with ⟨kb, ib, kb2, lb⟩
  rw [itemDot_eq v ha, itemDot_eq v hb]
  dsimp only [itemValid] at ha hb
  rcases ha with ⟨_, _, _⟩
  rcases hb with ⟨_, _, _⟩
  cases ka <;> cases kb <;> simp only [itemDominates, decide_eq_true_eq, Bool.false_eq_true] at hdom
  · rcases hdom with ⟨h1, h2, h3⟩
    have hi : v ⟨ib, by omega⟩ ≤ v ⟨ia, by omega⟩ := hanti (Fin.mk_le_mk.mpr h1)
    have hk : v ⟨kb2, by omega⟩ ≤ v ⟨ka2, by omega⟩ := hanti (Fin.mk_le_mk.mpr h2)
    have hl : v ⟨lb, by omega⟩ ≤ v ⟨la, by omega⟩ := hanti (Fin.mk_le_mk.mpr h3)
    simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  · rcases hdom with ⟨h1, h2⟩
    have hi : v ⟨ib, by omega⟩ ≤ v ⟨ia, by omega⟩ := hanti (Fin.mk_le_mk.mpr h1)
    have hk : v ⟨kb2, by omega⟩ ≤ v ⟨ka2, by omega⟩ := hanti (Fin.mk_le_mk.mpr h2)
    have hla : 0 ≤ v ⟨la, by omega⟩ := hv_nn _
    have hlb : 0 ≤ v ⟨lb, by omega⟩ := hv_nn _
    simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  · rcases hdom with ⟨h1, h2, h3⟩
    have hi : v ⟨ib, by omega⟩ ≤ v ⟨ia, by omega⟩ := hanti (Fin.mk_le_mk.mpr h1)
    have hk : v ⟨kb2, by omega⟩ ≤ v ⟨ka2, by omega⟩ := hanti (Fin.mk_le_mk.mpr h2)
    have hl : v ⟨la, by omega⟩ ≤ v ⟨lb, by omega⟩ := hanti (Fin.mk_le_mk.mpr h3)
    simp only [↓reduceIte]; linarith

private lemma vecAddZ_spec {j : ℕ} {a b : List ℤ} (ha : a.length = j) (hb : b.length = j) :
    (vecAddZ a b).length = j ∧
    ∀ t : Fin j, (vecAddZ a b).getD t.1 0 = a.getD t.1 0 + b.getD t.1 0 := by
  refine ⟨by simp [vecAddZ, ha, hb], fun t => ?_⟩
  simp [vecAddZ, List.getD_eq_getElem?_getD, show t.1 < a.length by omega,
    show t.1 < b.length by omega]

private lemma list_eq_ofFn_of_getD {j : ℕ} {s : List ℤ} {c : Fin j → ℤ}
    (hlen : s.length = j) (hget : ∀ t : Fin j, s.getD t.1 0 = c t) :
    s = List.ofFn c := by
  apply List.ext_getElem (by simp [hlen])
  intro idx h1 h2
  have hlt : idx < j := by omega
  have hg := hget ⟨idx, hlt⟩
  simpa [List.getD_eq_getElem?_getD, h1] using hg

private lemma pavSq27720_finset_sum_ge {j : ℕ} (hj : j ≤ 11) {v : Fin j → ℝ}
    (hanti : Antitone v) (hv_nn : ∀ i : Fin j, 0 ≤ v i) (hv_norm : ∑ i : Fin j, (v i) ^ 2 ≤ 1)
    {q100 : ℕ} {θ : ℝ} (hθ_nn : 0 ≤ θ) (hθ_sq : (q100 : ℝ) / 100 ≤ θ ^ 2)
    (T : Finset ConeItem) (hT : ∀ it ∈ T, θ ≤ itemDot v it)
    {s : List ℤ} (hs_len : s.length = j)
    (hs_get : ∀ t : Fin j, s.getD t.1 0 = ∑ it ∈ T, itemVecFn j it t) :
    27720 * T.card * T.card * q100 ≤ 100 * pavSq27720 s := by
  let c : Fin j → ℤ := fun t => ∑ it ∈ T, itemVecFn j it t
  have hs_eq : s = List.ofFn c := list_eq_ofFn_of_getD hs_len hs_get
  have hdot : (T.card : ℝ) * θ ≤ ∑ t : Fin j, (c t : ℝ) * v t := by
    have hswap : ∑ t : Fin j, (c t : ℝ) * v t = ∑ it ∈ T, itemDot v it := by
      simp only [c, itemDot, Int.cast_sum, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hswap]
    calc (T.card : ℝ) * θ = ∑ _it ∈ T, θ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ it ∈ T, itemDot v it := Finset.sum_le_sum fun it hit => hT it hit
  have hdot_nn : 0 ≤ ∑ t : Fin j, (c t : ℝ) * v t := le_trans (mul_nonneg (Nat.cast_nonneg _) hθ_nn) hdot
  have hpav := dot_sq_le_pavSq27720 hj hanti hv_nn hv_norm c hdot_nn
  rw [← hs_eq] at hpav
  have hsq : ((T.card : ℝ) * θ) ^ 2 ≤ (∑ t : Fin j, (c t : ℝ) * v t) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hθ_nn) hdot 2
  have hreal : (27720 : ℝ) * (T.card : ℝ) * (T.card : ℝ) * (q100 : ℝ) ≤
      100 * (pavSq27720 s : ℝ) := by
    have hmul : (T.card : ℝ) * (T.card : ℝ) * ((q100 : ℝ) / 100) ≤ ((T.card : ℝ) * θ) ^ 2 := by
      have : ((T.card : ℝ) * θ) ^ 2 = (T.card : ℝ) * (T.card : ℝ) * θ ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hθ_sq (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    nlinarith
  exact_mod_cast hreal

private lemma itemValid_of_B {j : ℕ} {it : ConeItem} (h : itemValidB j it = true) :
    itemValid j it := by
  rcases it with ⟨_, i, k, l⟩
  simpa [itemValidB, itemValid] using h

private lemma checkWt3ProofAux_sound {j : ℕ} (hj : j ≤ 11) {v : Fin j → ℝ}
    (hanti : Antitone v) (hv_nn : ∀ i : Fin j, 0 ≤ v i) (hv_norm : ∑ i : Fin j, (v i) ^ 2 ≤ 1)
    {q100 capPairs : ℕ} {θ : ℝ} (hθ_nn : 0 ≤ θ) (hθ_sq : (q100 : ℝ) / 100 ≤ θ ^ 2)
    (Sat : Finset ConeItem)
    (hSat_valid : ∀ it ∈ Sat, itemValid j it)
    (hSat_dot : ∀ it ∈ Sat, θ ≤ itemDot v it)
    (hSat_closed : ∀ it : ConeItem, itemValid j it → θ ≤ itemDot v it → it ∈ Sat) :
    ∀ (pf : Wt3Proof) (avail : List ConeItem) (chosenCnt : ℕ) (chosenSum : List ℤ)
      (chosen : Finset ConeItem),
      chosen ⊆ Sat →
      chosen.card = chosenCnt →
      chosenSum.length = j →
      (∀ t : Fin j, chosenSum.getD t.1 0 = ∑ it ∈ chosen, itemVecFn j it t) →
      (∀ it ∈ avail, it ∉ chosen) →
      (∀ it ∈ Sat, it ∉ chosen → it ∈ avail) →
      checkWt3ProofAux j q100 capPairs pf avail chosenCnt chosenSum = true →
      Sat.card ≤ capPairs := by
  intro pf
  induction pf with
  | triv =>
    intro avail chosenCnt chosenSum chosen hsub hcard _ _ _ hcover hchk
    simp only [checkWt3ProofAux, decide_eq_true_eq] at hchk
    have hdiff_sub : Sat \ chosen ⊆ avail.toFinset := fun it hit => by
      rw [Finset.mem_sdiff] at hit
      exact List.mem_toFinset.mpr (hcover it hit.1 hit.2)
    have hdiff_le : (Sat \ chosen).card ≤ avail.length :=
      le_trans (Finset.card_le_card hdiff_sub) (List.toFinset_card_le avail)
    have hpart : Sat.card = chosen.card + (Sat \ chosen).card := by
      rw [Finset.card_sdiff_of_subset hsub]
      have := Finset.card_le_card hsub; omega
    omega
  | contra =>
    intro avail chosenCnt chosenSum chosen hsub hcard hsum_len hsum_get _ _ hchk
    simp only [checkWt3ProofAux, decide_eq_true_eq] at hchk
    have hge := pavSq27720_finset_sum_ge hj hanti hv_nn hv_norm hθ_nn hθ_sq
      chosen (fun x hx => hSat_dot x (hsub hx)) hsum_len hsum_get
    rw [hcard] at hge
    omega
  | conflict a b skipA skipB ihA ihB =>
    intro avail chosenCnt chosenSum chosen hsub hcard hsum_len hsum_get hav_disj hcover hchk
    simp only [checkWt3ProofAux, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨haB, hbB⟩, hne⟩, hlt⟩, hchkA⟩, hchkB⟩
    have ha_val : itemValid j a := itemValid_of_B haB
    have hb_val : itemValid j b := itemValid_of_B hbB
    by_cases ha_sat : a ∈ Sat
    · by_cases hb_sat : b ∈ Sat
      · have hpair_add := vecAddZ_spec (itemVec_length j a) (itemVec_length j b)
        have hpair_card : ({a, b} : Finset ConeItem).card = 2 := Finset.card_pair hne
        have hge := pavSq27720_finset_sum_ge hj hanti hv_nn hv_norm hθ_nn hθ_sq
          ({a, b} : Finset ConeItem)
          (fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hSat_dot x ha_sat
            · exact hSat_dot x hb_sat)
          hpair_add.1 (fun t => by
            rw [hpair_add.2 t, Finset.sum_pair hne, itemVec_eq_ofFn, itemVec_eq_ofFn]
            simp [List.getD_eq_getElem?_getD, t.2])
        rw [hpair_card] at hge
        omega
      · refine ihB _ chosenCnt chosenSum chosen hsub hcard hsum_len hsum_get
          (fun q hq => hav_disj q (List.mem_of_mem_filter hq)) ?_ hchkB
        intro it hit hnot
        refine List.mem_filter.mpr ⟨hcover it hit hnot, ?_⟩
        rw [Bool.not_eq_true']
        by_contra hdom
        have hdom_t : itemDominates b it = true := Bool.eq_true_of_not_eq_false hdom
        exact hb_sat (hSat_closed b hb_val (le_trans (hSat_dot it hit)
          (itemDot_le_of_dominates hanti hv_nn hb_val (hSat_valid it hit) hdom_t)))
    · refine ihA _ chosenCnt chosenSum chosen hsub hcard hsum_len hsum_get
        (fun q hq => hav_disj q (List.mem_of_mem_filter hq)) ?_ hchkA
      intro it hit hnot
      refine List.mem_filter.mpr ⟨hcover it hit hnot, ?_⟩
      rw [Bool.not_eq_true']
      by_contra hdom
      have hdom_t : itemDominates a it = true := Bool.eq_true_of_not_eq_false hdom
      exact ha_sat (hSat_closed a ha_val (le_trans (hSat_dot it hit)
        (itemDot_le_of_dominates hanti hv_nn ha_val (hSat_valid it hit) hdom_t)))
  | dropBad u next ih =>
    intro avail chosenCnt chosenSum chosen hsub hcard hsum_len hsum_get hav_disj hcover hchk
    simp only [checkWt3ProofAux, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨huB, hu_memB⟩, hlt⟩, hchkN⟩
    have hu_val : itemValid j u := itemValid_of_B huB
    have hu_mem : u ∈ avail := by simpa [List.contains_iff_mem] using hu_memB
    have hu_disj : u ∉ chosen := hav_disj u hu_mem
    have hu_nsat : u ∉ Sat := by
      intro hu_sat
      have hnew_spec := vecAddZ_spec hsum_len (itemVec_length j u)
      have hcard' : (insert u chosen).card = chosenCnt + 1 := by
        rw [Finset.card_insert_of_notMem hu_disj, hcard]
      have hge := pavSq27720_finset_sum_ge hj hanti hv_nn hv_norm hθ_nn hθ_sq
        (insert u chosen) (fun x hx => hSat_dot x (Finset.insert_subset hu_sat hsub hx))
        hnew_spec.1 (fun t => by
          rw [hnew_spec.2 t, hsum_get t, Finset.sum_insert hu_disj, itemVec_eq_ofFn]
          have hof : (List.ofFn (itemVecFn j u)).getD t.1 0 = itemVecFn j u t := by
            simp [List.getD_eq_getElem?_getD, t.2]
          rw [hof]; ring)
      rw [hcard'] at hge
      omega
    refine ih _ chosenCnt chosenSum chosen hsub hcard hsum_len hsum_get
      (fun q hq => hav_disj q (List.mem_of_mem_filter hq)) ?_ hchkN
    intro it hit hnot
    refine List.mem_filter.mpr ⟨hcover it hit hnot, ?_⟩
    rw [Bool.not_eq_true']
    by_contra hdom
    have hdom_t : itemDominates u it = true := Bool.eq_true_of_not_eq_false hdom
    exact hu_nsat (hSat_closed u hu_val (le_trans (hSat_dot it hit)
      (itemDot_le_of_dominates hanti hv_nn hu_val (hSat_valid it hit) hdom_t)))
  | split u take skip ihT ihS =>
    intro avail chosenCnt chosenSum chosen hsub hcard hsum_len hsum_get hav_disj hcover hchk
    simp only [checkWt3ProofAux, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨huB, hu_memB⟩, hchkT⟩, hchkS⟩
    have hu_val : itemValid j u := itemValid_of_B huB
    have hu_mem : u ∈ avail := by simpa [List.contains_iff_mem] using hu_memB
    have hu_disj : u ∉ chosen := hav_disj u hu_mem
    by_cases hu_sat : u ∈ Sat
    · let chosen' := insert u chosen
      have hnew_spec := vecAddZ_spec hsum_len (itemVec_length j u)
      refine ihT _ (chosenCnt + 1) (vecAddZ chosenSum (itemVec j u)) chosen'
        (Finset.insert_subset hu_sat hsub)
        (by rw [Finset.card_insert_of_notMem hu_disj, hcard])
        hnew_spec.1 (fun t => by
          rw [hnew_spec.2 t, hsum_get t, Finset.sum_insert hu_disj, itemVec_eq_ofFn]
          have hof : (List.ofFn (itemVecFn j u)).getD t.1 0 = itemVecFn j u t := by
            simp [List.getD_eq_getElem?_getD, t.2]
          rw [hof]; ring)
        (fun q hq hmem => by
          rw [List.mem_filter] at hq
          simp only [bne_iff_ne] at hq
          rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact hq.2 rfl
          · exact hav_disj q hq.1 hmem')
        (fun it hit hnot => by
          have hnot0 : it ∉ chosen := fun h => hnot (Finset.mem_insert_of_mem h)
          have hne : it ≠ u := fun h => hnot (h ▸ Finset.mem_insert_self _ _)
          exact List.mem_filter.mpr ⟨hcover it hit hnot0, bne_iff_ne.mpr hne⟩)
        hchkT
    · refine ihS _ chosenCnt chosenSum chosen hsub hcard hsum_len hsum_get
        (fun q hq => hav_disj q (List.mem_of_mem_filter hq)) ?_ hchkS
      intro it hit hnot
      refine List.mem_filter.mpr ⟨hcover it hit hnot, ?_⟩
      rw [Bool.not_eq_true']
      by_contra hdom
      have hdom_t : itemDominates u it = true := Bool.eq_true_of_not_eq_false hdom
      exact hu_sat (hSat_closed u hu_val (le_trans (hSat_dot it hit)
        (itemDot_le_of_dominates hanti hv_nn hu_val (hSat_valid it hit) hdom_t)))

private lemma card_wt3_cone_le_trivial {j : ℕ} (C : Finset (Fin j → ℤ))
    (hC_tern : ∀ c ∈ C, ∀ i : Fin j, c i = -1 ∨ c i = 0 ∨ c i = 1)
    (hC_wt : ∀ c ∈ C, ∑ i : Fin j, (c i).natAbs = 3) :
    C.card ≤ 8 * Nat.choose j 3 := by
  classical
  -- Each weight-3 ternary vector is determined by its 3-element support `S` and its sign tuple on `S`.
  let supp : (Fin j → ℤ) → Finset (Fin j) := fun c => Finset.univ.filter (fun i => c i ≠ 0)
  have hsupp_card : ∀ c ∈ C, (supp c).card = 3 := fun c hc => by
    have hwt := hC_wt c hc
    have heq : ∑ i : Fin j, (c i).natAbs = (supp c).card := by
      dsimp only [supp]; rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hC_tern c hc i with h | h | h <;> simp [h]
    omega
  -- Map `c ↦ (supp c, Finset.univ.filter (fun i => c i = 1))` into `Σ S ∈ powersetCard 3 univ, S.powerset`!
  let T : Finset (Σ S : Finset (Fin j), Finset (Fin j)) :=
    (Finset.univ.powersetCard 3).sigma (fun S => S.powerset)
  have hT_card : T.card = 8 * Nat.choose j 3 := by
    dsimp only [T]; rw [Finset.card_sigma]
    have hconst : ∀ S ∈ (Finset.univ : Finset (Fin j)).powersetCard 3, S.powerset.card = 8 := fun S hS => by
      rw [Finset.card_powerset, (Finset.mem_powersetCard.mp hS).2]; norm_num
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [← hT_card]
  refine Finset.card_le_card_of_injOn (fun c => ⟨supp c, Finset.univ.filter (fun i => c i = 1)⟩) ?_ ?_
  · intro c hc
    dsimp only [T]
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset]
    refine ⟨⟨Finset.subset_univ _, hsupp_card c hc⟩, ?_⟩
    intro i hi
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  · intro c1 hc1 c2 hc2 heq
    have h1 : supp c1 = supp c2 := congrArg Sigma.fst heq
    have h2 : Finset.univ.filter (fun i => c1 i = 1) = Finset.univ.filter (fun i => c2 i = 1) := by
      have := eq_of_heq (Sigma.mk.inj heq).2
      exact this
    funext i
    have hi_supp : (c1 i ≠ 0) ↔ (c2 i ≠ 0) := by
      have := Finset.ext_iff.mp h1 i
      simpa [supp] using this
    have hi_one : (c1 i = 1) ↔ (c2 i = 1) := by
      have := Finset.ext_iff.mp h2 i
      simpa using this
    rcases hC_tern c1 hc1 i with h | h | h <;> rcases hC_tern c2 hc2 i with h' | h' | h' <;>
      simp [h, h'] at hi_supp hi_one ⊢

private lemma card_wt3_cone_le_two_of_gt_250 {j : ℕ} (u : Fin j → ℝ)
    (hu : ∑ i : Fin j, (u i) ^ 2 ≤ 1)
    {q100 : ℕ} (hq : 250 < q100)
    (C : Finset (Fin j → ℤ))
    (hC_tern : ∀ c ∈ C, ∀ i : Fin j, c i = -1 ∨ c i = 0 ∨ c i = 1)
    (hC_wt : ∀ c ∈ C, ∑ i : Fin j, (c i).natAbs = 3)
    (hC_cone : ∀ c ∈ C, (q100 : ℝ) / 100 ≤ (∑ i : Fin j, u i * (c i : ℝ)) ^ 2) :
    C.card ≤ 2 := by
  classical
  have hqR : (25 / 10 : ℝ) < (q100 : ℝ) / 100 := by
    have : (251 : ℝ) ≤ (q100 : ℝ) := by exact_mod_cast hq
    linarith
  have hpair : ∀ c1 ∈ C, ∀ c2 ∈ C, c2 = c1 ∨ c2 = -c1 := by
    intro c1 hc1 c2 hc2
    by_contra hne
    push Not at hne
    rcases hne with ⟨hne1, hne2⟩
    have hsq : ∀ c ∈ C, ∑ i : Fin j, ((c i : ℝ)) ^ 2 = 3 := fun c hc => by
      have h1 : ∀ i : Fin j, ((c i : ℝ)) ^ 2 = ((c i).natAbs : ℝ) := fun i => by
        rcases hC_tern c hc i with h | h | h <;> simp [h]
      simp_rw [h1, ← Nat.cast_sum, hC_wt c hc]; norm_num
    have hdot_le : |∑ i : Fin j, (c1 i : ℝ) * (c2 i : ℝ)| ≤ 2 := by
      have hne_pos : ∃ i : Fin j, c1 i ≠ c2 i := by
        by_contra hall; push Not at hall; exact hne1 (funext fun i => (hall i).symm)
      have hne_neg : ∃ i : Fin j, c1 i ≠ -c2 i := by
        by_contra hall; push Not at hall
        exact hne2 (funext fun i => by have := hall i; simp only [Pi.neg_apply]; omega)
      have hlt_pos : ∑ i : Fin j, (c1 i : ℝ) * (c2 i : ℝ) < 3 := by
        by_contra hge; push Not at hge
        have heq_all : ∀ i : Fin j, (c1 i : ℝ) * (c2 i : ℝ) = ((c1 i).natAbs : ℝ) := by
          intro i
          by_contra hne_i
          have hstrict : (c1 i : ℝ) * (c2 i : ℝ) < ((c1 i).natAbs : ℝ) := by
            rcases hC_tern c1 hc1 i with h | h | h <;> rcases hC_tern c2 hc2 i with h' | h' | h' <;>
              simp [h, h'] at hne_i ⊢
          have hle_all : ∀ k : Fin j, (c1 k : ℝ) * (c2 k : ℝ) ≤ ((c1 k).natAbs : ℝ) := fun k => by
            rcases hC_tern c1 hc1 k with h | h | h <;> rcases hC_tern c2 hc2 k with h' | h' | h' <;>
              simp [h, h']
          have hlt := Finset.sum_lt_sum (fun k _ => hle_all k) ⟨i, Finset.mem_univ i, hstrict⟩
          rw [← Nat.cast_sum, hC_wt c1 hc1] at hlt; norm_num at hlt; linarith
        have hwt_eq : ∑ i : Fin j, ((c2 i).natAbs : ℝ) = ∑ i : Fin j, ((c1 i).natAbs : ℝ) := by
          rw [← Nat.cast_sum, ← Nat.cast_sum, hC_wt c1 hc1, hC_wt c2 hc2]
        have hle2 : ∀ i : Fin j, ((c1 i).natAbs : ℝ) ≤ ((c2 i).natAbs : ℝ) := fun i => by
          have hi := heq_all i
          rcases hC_tern c1 hc1 i with h | h | h <;> rcases hC_tern c2 hc2 i with h' | h' | h' <;>
            simp [h, h'] at hi ⊢
        obtain ⟨i0, hi0⟩ := hne_pos
        have hi0_eq := heq_all i0
        rcases hC_tern c1 hc1 i0 with h | h | h <;> rcases hC_tern c2 hc2 i0 with h' | h' | h' <;>
          simp [h, h'] at hi0 hi0_eq
        all_goals (try norm_num at hi0_eq)
        all_goals
          have hlt := Finset.sum_lt_sum (fun k _ => hle2 k)
            ⟨i0, Finset.mem_univ i0, by simp [h, h']⟩
          linarith
      have hgt_neg : -3 < ∑ i : Fin j, (c1 i : ℝ) * (c2 i : ℝ) := by
        by_contra hle; push Not at hle
        have heq_all : ∀ i : Fin j, -((c1 i : ℝ) * (c2 i : ℝ)) = ((c1 i).natAbs : ℝ) := by
          intro i
          by_contra hne_i
          have hstrict : -((c1 i : ℝ) * (c2 i : ℝ)) < ((c1 i).natAbs : ℝ) := by
            rcases hC_tern c1 hc1 i with h | h | h <;> rcases hC_tern c2 hc2 i with h' | h' | h' <;>
              simp [h, h'] at hne_i ⊢
          have hle_all : ∀ k : Fin j, -((c1 k : ℝ) * (c2 k : ℝ)) ≤ ((c1 k).natAbs : ℝ) := fun k => by
            rcases hC_tern c1 hc1 k with h | h | h <;> rcases hC_tern c2 hc2 k with h' | h' | h' <;>
              simp [h, h']
          have hlt := Finset.sum_lt_sum (fun k _ => hle_all k) ⟨i, Finset.mem_univ i, hstrict⟩
          rw [Finset.sum_neg_distrib, ← Nat.cast_sum, hC_wt c1 hc1] at hlt; norm_num at hlt; linarith
        have hwt_eq : ∑ i : Fin j, ((c2 i).natAbs : ℝ) = ∑ i : Fin j, ((c1 i).natAbs : ℝ) := by
          rw [← Nat.cast_sum, ← Nat.cast_sum, hC_wt c1 hc1, hC_wt c2 hc2]
        have hle2 : ∀ i : Fin j, ((c1 i).natAbs : ℝ) ≤ ((c2 i).natAbs : ℝ) := fun i => by
          have hi := heq_all i
          rcases hC_tern c1 hc1 i with h | h | h <;> rcases hC_tern c2 hc2 i with h' | h' | h' <;>
            simp [h, h'] at hi ⊢
        obtain ⟨i0, hi0⟩ := hne_neg
        have hi0_eq := heq_all i0
        rcases hC_tern c1 hc1 i0 with h | h | h <;> rcases hC_tern c2 hc2 i0 with h' | h' | h' <;>
          simp [h, h'] at hi0 hi0_eq
        all_goals (try norm_num at hi0_eq)
        all_goals
          have hlt := Finset.sum_lt_sum (fun k _ => hle2 k)
            ⟨i0, Finset.mem_univ i0, by simp [h, h']⟩
          linarith
      have hint : ∑ i : Fin j, (c1 i : ℝ) * (c2 i : ℝ) = ((∑ i : Fin j, c1 i * c2 i : ℤ) : ℝ) := by
        push_cast; rfl
      rw [hint] at hlt_pos hgt_neg ⊢
      have hz1 : ∑ i : Fin j, c1 i * c2 i < 3 := by exact_mod_cast hlt_pos
      have hz2 : -3 < ∑ i : Fin j, c1 i * c2 i := by exact_mod_cast hgt_neg
      rw [abs_le]
      constructor
      · exact_mod_cast (by omega : (-2 : ℤ) ≤ ∑ i : Fin j, c1 i * c2 i)
      · exact_mod_cast (by omega : ∑ i : Fin j, c1 i * c2 i ≤ 2)
    let a1 := ∑ i : Fin j, u i * (c1 i : ℝ)
    let a2 := ∑ i : Fin j, u i * (c2 i : ℝ)
    have ha1 : (25 / 10 : ℝ) < a1 ^ 2 := lt_of_lt_of_le hqR (hC_cone c1 hc1)
    have ha2 : (25 / 10 : ℝ) < a2 ^ 2 := lt_of_lt_of_le hqR (hC_cone c2 hc2)
    have hcs_add : (a1 + a2) ^ 2 ≤ 10 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun i => (c1 i : ℝ) + (c2 i : ℝ))
      have hsum_eq : ∑ i : Fin j, u i * ((c1 i : ℝ) + (c2 i : ℝ)) = a1 + a2 := by
        simp only [a1, a2, mul_add, Finset.sum_add_distrib]
      have hnorm : ∑ i : Fin j, ((c1 i : ℝ) + (c2 i : ℝ)) ^ 2 ≤ 10 := by
        have hexp : ∑ i : Fin j, ((c1 i : ℝ) + (c2 i : ℝ)) ^ 2 =
            (∑ i : Fin j, ((c1 i : ℝ)) ^ 2) + (∑ i : Fin j, ((c2 i : ℝ)) ^ 2) +
              2 * ∑ i : Fin j, (c1 i : ℝ) * (c2 i : ℝ) := by
          simp_rw [add_sq, mul_assoc]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
        rw [hexp, hsq c1 hc1, hsq c2 hc2]
        linarith [(abs_le.mp hdot_le).2]
      rw [hsum_eq] at h1
      have hnn : 0 ≤ ∑ i : Fin j, ((c1 i : ℝ) + (c2 i : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    have hcs_sub : (a1 - a2) ^ 2 ≤ 10 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun i => (c1 i : ℝ) - (c2 i : ℝ))
      have hsum_eq : ∑ i : Fin j, u i * ((c1 i : ℝ) - (c2 i : ℝ)) = a1 - a2 := by
        simp only [a1, a2, mul_sub, Finset.sum_sub_distrib]
      have hnorm : ∑ i : Fin j, ((c1 i : ℝ) - (c2 i : ℝ)) ^ 2 ≤ 10 := by
        have hexp : ∑ i : Fin j, ((c1 i : ℝ) - (c2 i : ℝ)) ^ 2 =
            (∑ i : Fin j, ((c1 i : ℝ)) ^ 2) + (∑ i : Fin j, ((c2 i : ℝ)) ^ 2) -
              2 * ∑ i : Fin j, (c1 i : ℝ) * (c2 i : ℝ) := by
          simp_rw [sub_sq, mul_assoc]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          ring
        rw [hexp, hsq c1 hc1, hsq c2 hc2]
        linarith [(abs_le.mp hdot_le).1]
      rw [hsum_eq] at h1
      have hnn : 0 ≤ ∑ i : Fin j, ((c1 i : ℝ) - (c2 i : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    have hbig : 10 < (a1 + a2) ^ 2 ∨ 10 < (a1 - a2) ^ 2 := by
      by_cases hprod : 0 ≤ a1 * a2
      · left; nlinarith [sq_nonneg (a1 - a2)]
      · right; nlinarith [sq_nonneg (a1 + a2)]
    rcases hbig with h | h <;> linarith
  by_cases hne : C.Nonempty
  · obtain ⟨c0, hc0⟩ := hne
    have hsub : C ⊆ ({c0, -c0} : Finset (Fin j → ℤ)) := fun c hc => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hpair c0 hc0 c hc
    exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- **Part 3b Soundness Theorem (`card_wt3_cone_le_of_cert`):**
Whenever `checkWt3Cert j q100 cap pf = true` (`j ≤ 11`), any sub-unit vector `u ∈ ℝ^j` (`‖u‖² ≤ 1`)
has at most `cap` weight-3 ternary vectors `c ∈ {-1, 0, 1}^j` satisfying `(u · c)^2 ≥ q100 / 100`. -/
theorem card_wt3_cone_le_of_cert {j : ℕ} (hj : j ≤ 11) (u : Fin j → ℝ)
    (hu : ∑ i : Fin j, (u i) ^ 2 ≤ 1)
    {q100 cap : ℕ} {pf : Wt3Proof} (hchk : checkWt3Cert j q100 cap pf = true)
    (C : Finset (Fin j → ℤ))
    (hC_tern : ∀ c ∈ C, ∀ i : Fin j, c i = -1 ∨ c i = 0 ∨ c i = 1)
    (hC_wt : ∀ c ∈ C, ∑ i : Fin j, (c i).natAbs = 3)
    (hC_cone : ∀ c ∈ C, (q100 : ℝ) / 100 ≤ (∑ i : Fin j, u i * (c i : ℝ)) ^ 2) :
    C.card ≤ cap := by
  classical
  unfold checkWt3Cert at hchk
  split_ifs at hchk with hj3 hq100 hq300 hq250
  · have htriv := card_wt3_cone_le_trivial C hC_tern hC_wt
    rw [Nat.choose_eq_zero_of_lt hj3] at htriv; omega
  · simp only [decide_eq_true_eq] at hchk
    exact le_trans (card_wt3_cone_le_trivial C hC_tern hC_wt) hchk
  · have hemp : C = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun i => (c i : ℝ))
      have hsq : ∑ i : Fin j, ((c i : ℝ)) ^ 2 = 3 := by
        have h1 : ∀ i : Fin j, ((c i : ℝ)) ^ 2 = ((c i).natAbs : ℝ) := fun i => by
          rcases hC_tern c hc i with h | h | h <;> simp [h]
        simp_rw [h1, ← Nat.cast_sum, hC_wt c hc]; norm_num
      rw [hsq] at hcs
      have hcone := hC_cone c hc
      have hqR : (3 : ℝ) < (q100 : ℝ) / 100 := by
        have : (301 : ℝ) ≤ (q100 : ℝ) := by exact_mod_cast hq300
        linarith
      nlinarith
    rw [hemp]; simp
  · simp only [decide_eq_true_eq] at hchk
    exact le_trans (card_wt3_cone_le_two_of_gt_250 u hu hq250 C hC_tern hC_wt hC_cone) hchk
  · -- Main BnB regime: `3 ≤ j ≤ 11`, `100 < q100 ≤ 250`!
    push Not at hj3 hq100 hq300 hq250
    -- Sort `|u|` descending via `Tuple.sort`:
    let σ : Equiv.Perm (Fin j) := Tuple.sort (fun i => -|u i|)
    let v : Fin j → ℝ := fun i => |u (σ i)|
    have hanti : Antitone v := fun a b hab => by
      have hm := Tuple.monotone_sort (fun i => -|u i|) hab
      dsimp only [Function.comp_apply] at hm
      linarith
    have hv_nn : ∀ i : Fin j, 0 ≤ v i := fun i => abs_nonneg _
    have hv_norm : ∑ i : Fin j, (v i) ^ 2 ≤ 1 := by
      have h1 : ∑ i : Fin j, (v i) ^ 2 = ∑ i : Fin j, (u (σ i)) ^ 2 :=
        Finset.sum_congr rfl fun i _ => sq_abs _
      rw [h1, Equiv.sum_comp σ (fun i => (u i) ^ 2)]
      exact hu
    have hv_le1 : ∀ i : Fin j, v i ≤ 1 := fun i => by
      have hsq : (v i) ^ 2 ≤ 1 := le_trans
        (Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ i)) hv_norm
      nlinarith [hv_nn i]
    let θ : ℝ := Real.sqrt ((q100 : ℝ) / 100)
    have hθ_nn : 0 ≤ θ := Real.sqrt_nonneg _
    have hθ_sq : (q100 : ℝ) / 100 ≤ θ ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
    have hθ_gt1 : 1 < θ := by
      have hq1 : (1 : ℝ) < (q100 : ℝ) / 100 := by
        have : (101 : ℝ) ≤ (q100 : ℝ) := by exact_mod_cast hq100
        linarith
      nlinarith [Real.sq_sqrt (show 0 ≤ (q100 : ℝ) / 100 by positivity)]
    -- Enumerate all valid `ConeItem`s (`allConeItems j`) and filter to `Sat`:
    have hdrop : ∀ a x : ℕ, x ∈ (List.range j).drop (a + 1) → a < x ∧ x < j := fun a x hx => by
      rw [List.mem_iff_getElem] at hx
      obtain ⟨idx, hidx, rfl⟩ := hx
      simp only [List.getElem_drop, List.getElem_range]
      simp only [List.length_drop, List.length_range] at hidx
      omega
    have hmem_drop : ∀ a x : ℕ, a < x → x < j → x ∈ (List.range j).drop (a + 1) := fun a x hax hxj => by
      rw [List.mem_iff_getElem]
      exact ⟨x - (a + 1), by simp; omega, by simp; omega⟩
    have hall_iff : ∀ it : ConeItem, it ∈ allConeItems j ↔ itemValid j it := by
      intro ⟨isPPM, i, k, l⟩
      simp only [allConeItems, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false, itemValid]
      constructor
      · rintro ⟨i', hi', k', hk', l', hl', heq⟩
        have hk_bd := hdrop i' k' hk'; have hl_bd := hdrop k' l' hl'
        rcases heq with heq | heq <;> cases heq <;> omega
      · rintro ⟨hik, hkl, hlj⟩
        refine ⟨i, by omega, k, hmem_drop i k hik (by omega), l, hmem_drop k l hkl hlj, ?_⟩
        cases isPPM <;> simp
    let Sat : Finset ConeItem := (allConeItems j).toFinset.filter (fun it => θ ≤ itemDot v it)
    have hSat_valid : ∀ it ∈ Sat, itemValid j it := fun it hit =>
      (hall_iff it).mp (List.mem_toFinset.mp (Finset.mem_filter.mp hit).1)
    have hSat_dot : ∀ it ∈ Sat, θ ≤ itemDot v it := fun it hit => (Finset.mem_filter.mp hit).2
    have hSat_closed : ∀ it : ConeItem, itemValid j it → θ ≤ itemDot v it → it ∈ Sat := fun it hv hd =>
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((hall_iff it).mpr hv), hd⟩
    -- Apply `checkWt3ProofAux_sound` to get `Sat.card ≤ cap / 2`:
    have hSat_le : Sat.card ≤ cap / 2 := by
      refine checkWt3ProofAux_sound hj hanti hv_nn hv_norm hθ_nn hθ_sq Sat hSat_valid hSat_dot hSat_closed
        pf (allConeItems j) 0 (List.replicate j 0) ∅ (Finset.empty_subset _) Finset.card_empty
        (List.length_replicate)
        (fun t => by simp [List.getD_eq_getElem?_getD, t.2])
        (fun _ _ => Finset.notMem_empty _)
        (fun it hit _ => (hall_iff it).mpr (hSat_valid it hit))
        hchk
    -- Finally map `C` injectively into `D ⊆ (univ ×ˢ Sat).image φ`, giving `C.card ≤ 2 * Sat.card ≤ cap`!
    let sgn : Fin j → ℤ := fun i => if 0 ≤ u (σ i) then 1 else -1
    have hsgn_eq : ∀ i : Fin j, (sgn i : ℝ) * v i = u (σ i) := fun i => by
      dsimp only [sgn, v]
      split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    let f : (Fin j → ℤ) → (Fin j → ℤ) := fun c i => sgn i * c (σ i)
    have hf_inj : Function.Injective f := by
      intro c1 c2 heq
      funext k
      have hk := congrFun heq (σ.symm k)
      dsimp only [f] at hk
      rw [Equiv.apply_symm_apply] at hk
      dsimp only [sgn] at hk
      split_ifs at hk <;> omega
    let D : Finset (Fin j → ℤ) := C.image f
    have hD_card : D.card = C.card := Finset.card_image_of_injective C hf_inj
    let φ : Bool × ConeItem → (Fin j → ℤ) := fun p t =>
      (if p.1 then (-1 : ℤ) else 1) * itemVecFn j p.2 t
    have hD_sub : D ⊆ ((Finset.univ : Finset Bool) ×ˢ Sat).image φ := by
      intro d hd
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      have hd_tern : ∀ i : Fin j, f c i = -1 ∨ f c i = 0 ∨ f c i = 1 := fun i => by
        dsimp only [f, sgn]
        rcases hC_tern c hc (σ i) with h | h | h <;> split_ifs <;> simp [h]
      have hd_wt : ∑ i : Fin j, (f c i).natAbs = 3 := by
        have h1 : ∀ i : Fin j, (f c i).natAbs = (c (σ i)).natAbs := fun i => by
          dsimp only [f, sgn]; split_ifs <;> simp
        simp_rw [h1]
        rw [Equiv.sum_comp σ (fun i => (c i).natAbs)]
        exact hC_wt c hc
      have hd_dot : (q100 : ℝ) / 100 ≤ (∑ i : Fin j, (f c i : ℝ) * v i) ^ 2 := by
        have h1 : ∑ i : Fin j, (f c i : ℝ) * v i = ∑ i : Fin j, u i * (c i : ℝ) := by
          calc ∑ i : Fin j, (f c i : ℝ) * v i
              = ∑ i : Fin j, u (σ i) * (c (σ i) : ℝ) := Finset.sum_congr rfl fun i _ => by
                  dsimp only [f]; push_cast; rw [← hsgn_eq i]; ring
            _ = ∑ i : Fin j, u i * (c i : ℝ) := Equiv.sum_comp σ (fun i => u i * (c i : ℝ))
        rw [h1]; exact hC_cone c hc
      -- Extract the 3-element support `{i, k, l}` with `i < k < l`:
      let S : Finset (Fin j) := Finset.univ.filter (fun i => f c i ≠ 0)
      have hS_card : S.card = 3 := by
        have heq : ∑ i : Fin j, (f c i).natAbs = S.card := by
          dsimp only [S]; rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases hd_tern i with h | h | h <;> simp [h]
        omega
      obtain ⟨a, b, e, hab, hae, hbe, hS_eq⟩ := Finset.card_eq_three.mp hS_card
      have hex_ord : ∃ i k l : Fin j, i < k ∧ k < l ∧ S = {i, k, l} := by
        by_cases h1 : a < b
        · by_cases h2 : b < e
          · exact ⟨a, b, e, h1, h2, hS_eq⟩
          · have hbe' : e < b := lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm hbe)
            by_cases h3 : a < e
            · exact ⟨a, e, b, h3, hbe', by rw [hS_eq]; ext x; simp; tauto⟩
            · have hae' : e < a := lt_of_le_of_ne (le_of_not_gt h3) (Ne.symm hae)
              exact ⟨e, a, b, hae', h1, by rw [hS_eq]; ext x; simp; tauto⟩
        · have hab' : b < a := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm hab)
          by_cases h2 : a < e
          · exact ⟨b, a, e, hab', h2, by rw [hS_eq]; ext x; simp; tauto⟩
          · have hae' : e < a := lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm hae)
            by_cases h3 : b < e
            · exact ⟨b, e, a, h3, hae', by rw [hS_eq]; ext x; simp; tauto⟩
            · have hbe' : e < b := lt_of_le_of_ne (le_of_not_gt h3) (Ne.symm hbe)
              exact ⟨e, b, a, hbe', hab', by rw [hS_eq]; ext x; simp; tauto⟩
      obtain ⟨i, k, l, hik, hkl, hS_ord⟩ := hex_ord
      have hzero : ∀ t : Fin j, t ≠ i → t ≠ k → t ≠ l → f c t = 0 := fun t hti htk htl => by
        by_contra hne0
        have hmem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne0⟩
        rw [hS_ord] at hmem
        simp [hti, htk, htl] at hmem
      have hi_nz : f c i ≠ 0 := (Finset.mem_filter.mp (hS_ord ▸ by simp : i ∈ S)).2
      have hk_nz : f c k ≠ 0 := (Finset.mem_filter.mp (hS_ord ▸ by simp : k ∈ S)).2
      have hl_nz : f c l ≠ 0 := (Finset.mem_filter.mp (hS_ord ▸ by simp : l ∈ S)).2
      have hsum_3 : ∑ t : Fin j, (f c t : ℝ) * v t =
          (f c i : ℝ) * v i + (f c k : ℝ) * v k + (f c l : ℝ) * v l := by
        have hsub_s : ∑ t : Fin j, (f c t : ℝ) * v t = ∑ t ∈ S, (f c t : ℝ) * v t := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
          have h0 : f c t = 0 := by
            by_contra hne0; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne0⟩)
          simp [h0]
        rw [hsub_s, hS_ord, Finset.sum_insert (by simp [ne_of_lt hik, ne_of_lt (lt_trans hik hkl)]),
          Finset.sum_insert (by simp [ne_of_lt hkl]), Finset.sum_singleton]
        ring
      have hvi_ge : v k ≤ v i := hanti (le_of_lt hik)
      have hvk_ge : v l ≤ v k := hanti (le_of_lt hkl)
      have hvi_le : v i ≤ 1 := hv_le1 i
      have hvk_le : v k ≤ 1 := hv_le1 k
      have hvl_nn : 0 ≤ v l := hv_nn l
      have hq1 : (1 : ℝ) < (q100 : ℝ) / 100 := by
        have : (101 : ℝ) ≤ (q100 : ℝ) := by exact_mod_cast hq100
        linarith
      -- Case-split on the 8 sign combinations of `(f c i, f c k, f c l) ∈ {-1, 1}^3`:
      have hfi_s : f c i = 1 ∨ f c i = -1 := by rcases hd_tern i with h | h | h <;> tauto
      have hfk_s : f c k = 1 ∨ f c k = -1 := by rcases hd_tern k with h | h | h <;> tauto
      have hfl_s : f c l = 1 ∨ f c l = -1 := by rcases hd_tern l with h | h | h <;> tauto
      rw [hsum_3] at hd_dot
      have hmk : ∀ (neg isPPM : Bool),
          (∀ t : Fin j, f c t = (if neg then (-1 : ℤ) else 1) * itemVecFn j (isPPM, i.1, k.1, l.1) t) →
          θ ≤ itemDot v (isPPM, i.1, k.1, l.1) →
          f c ∈ ((Finset.univ : Finset Bool) ×ˢ Sat).image φ := fun neg isPPM hfun hdot_it => by
        have hval : itemValid j (isPPM, i.1, k.1, l.1) := ⟨hik, hkl, l.2⟩
        refine Finset.mem_image.mpr ⟨(neg, (isPPM, i.1, k.1, l.1)),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, hSat_closed _ hval hdot_it⟩, ?_⟩
        funext t; exact (hfun t).symm
      have hfun_eq : ∀ (neg isPPM : Bool),
          f c i = (if neg then -1 else 1) →
          f c k = (if neg then -1 else 1) →
          f c l = (if neg then -1 else 1) * (if isPPM then -1 else 1) →
          ∀ t : Fin j, f c t = (if neg then (-1 : ℤ) else 1) * itemVecFn j (isPPM, i.1, k.1, l.1) t := by
        intro neg isPPM hi' hk' hl' t
        have hik_ne : i.1 ≠ k.1 := Fin.val_ne_of_ne (ne_of_lt hik)
        have hil_ne : i.1 ≠ l.1 := Fin.val_ne_of_ne (ne_of_lt (lt_trans hik hkl))
        have hkl_ne : k.1 ≠ l.1 := Fin.val_ne_of_ne (ne_of_lt hkl)
        by_cases hti : t = i
        · subst hti; simp [itemVecFn, hi', hik_ne, hil_ne]
        · by_cases htk : t = k
          · subst htk; simp [itemVecFn, hk', hik_ne.symm, hkl_ne]
          · by_cases htl : t = l
            · subst htl; simp [itemVecFn, hl', hil_ne.symm, hkl_ne.symm]
            · have h0 := hzero t hti htk htl
              have h1 : t.1 ≠ i.1 := fun h => hti (Fin.ext h)
              have h2 : t.1 ≠ k.1 := fun h => htk (Fin.ext h)
              have h3 : t.1 ≠ l.1 := fun h => htl (Fin.ext h)
              simp [itemVecFn, h0, h1, h2, h3]
      have hθ_sq_eq : θ ^ 2 = (q100 : ℝ) / 100 := Real.sq_sqrt (by positivity)
      rcases hfi_s with hfi | hfi <;> rcases hfk_s with hfk | hfk <;> rcases hfl_s with hfl | hfl
      · -- (+, +, +)
        refine hmk false false (hfun_eq false false (by simp [hfi]) (by simp [hfk]) (by simp [hfl])) ?_
        rw [itemDot_eq v ⟨hik, hkl, l.2⟩]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hfi, hfk, hfl] at hd_dot; norm_num at hd_dot
        have hpos : 0 ≤ v i + v k + v l := by linarith only [hvi_ge, hvk_ge, hvl_nn]
        nlinarith only [hd_dot, hθ_sq_eq, hpos, hθ_nn]
      · -- (+, +, -)
        refine hmk false true (hfun_eq false true (by simp [hfi]) (by simp [hfk]) (by simp [hfl])) ?_
        rw [itemDot_eq v ⟨hik, hkl, l.2⟩]; simp only [↓reduceIte]
        rw [hfi, hfk, hfl] at hd_dot; norm_num at hd_dot
        have hpos : 0 ≤ v i + v k + -v l := by linarith only [hvi_ge, hvk_ge, hvl_nn]
        nlinarith only [hd_dot, hθ_sq_eq, hpos, hθ_nn]
      · -- (+, -, +): impossible since `0 ≤ v_i - v_k + v_l ≤ v_i ≤ 1`!
        rw [hfi, hfk, hfl] at hd_dot; norm_num at hd_dot
        nlinarith only [hd_dot, hvi_ge, hvk_ge, hvi_le, hvl_nn, hq1]
      · -- (+, -, -): impossible since `-1 ≤ -v_k ≤ v_i - v_k - v_l ≤ v_i ≤ 1`!
        rw [hfi, hfk, hfl] at hd_dot; norm_num at hd_dot
        nlinarith only [hd_dot, hvi_ge, hvk_ge, hvi_le, hvk_le, hvl_nn, hq1]
      · -- (-, +, +): impossible!
        rw [hfi, hfk, hfl] at hd_dot; norm_num at hd_dot
        nlinarith only [hd_dot, hvi_ge, hvk_ge, hvi_le, hvk_le, hvl_nn, hq1]
      · -- (-, +, -): impossible!
        rw [hfi, hfk, hfl] at hd_dot; norm_num at hd_dot
        nlinarith only [hd_dot, hvi_ge, hvk_ge, hvi_le, hvl_nn, hq1]
      · -- (-, -, +) = -(+, +, -)
        refine hmk true true (hfun_eq true true (by simp [hfi]) (by simp [hfk]) (by simp [hfl])) ?_
        rw [itemDot_eq v ⟨hik, hkl, l.2⟩]; simp only [↓reduceIte]
        rw [hfi, hfk, hfl] at hd_dot; norm_num at hd_dot
        have hpos : 0 ≤ v i + v k + -v l := by linarith only [hvi_ge, hvk_ge, hvl_nn]
        nlinarith only [hd_dot, hθ_sq_eq, hpos, hθ_nn]
      · -- (-, -, -) = -(+, +, +)
        refine hmk true false (hfun_eq true false (by simp [hfi]) (by simp [hfk]) (by simp [hfl])) ?_
        rw [itemDot_eq v ⟨hik, hkl, l.2⟩]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hfi, hfk, hfl] at hd_dot; norm_num at hd_dot
        have hpos : 0 ≤ v i + v k + v l := by linarith only [hvi_ge, hvk_ge, hvl_nn]
        nlinarith only [hd_dot, hθ_sq_eq, hpos, hθ_nn]
    calc C.card = D.card := hD_card.symm
      _ ≤ (((Finset.univ : Finset Bool) ×ˢ Sat).image φ).card := Finset.card_le_card hD_sub
      _ ≤ ((Finset.univ : Finset Bool) ×ˢ Sat).card := Finset.card_image_le
      _ = 2 * Sat.card := by simp [Finset.card_product]
      _ ≤ 2 * (cap / 2) := Nat.mul_le_mul_left 2 hSat_le
      _ ≤ cap := by omega

/-- Every entry `(q100, cap) ∈ coneWt3Table j` (`3 ≤ j ≤ 11`) has a verified `Wt3Proof`. -/
theorem coneWt3Table_mem_cert {j q100 cap : ℕ} (hmem : (q100, cap) ∈ coneWt3Table j) :
    ∃ pf : Wt3Proof, checkWt3Cert j q100 cap pf = true := by
  have hj_mem : j ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11] := by
    match j with
    | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => simp
    | 0 | 1 | 2 | _ + 12 => simp [coneWt3Table] at hmem
  have hrow : checkConeWt3Row j = true := List.all_eq_true.mp coneWt3Table_ok j hj_mem
  simp only [checkConeWt3Row, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrow
  rcases hrow with ⟨heq, hall⟩
  rw [← heq] at hmem
  obtain ⟨⟨q', c', pf⟩, hmem_c, hpair⟩ := List.mem_map.mp hmem
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  exact ⟨pf, hall (q', c', pf) hmem_c⟩

/-- **Part 3b Table Soundness (`card_wt3_cone_le_of_table_mem`):**
For any entry `(q100, cap) ∈ coneWt3Table j` (`j ≤ 11`), every sub-unit `u : Fin j → ℝ`
has at most `cap` weight-3 ternary vectors in the cone `(u · c)^2 ≥ q100 / 100`. -/
theorem card_wt3_cone_le_of_table_mem {j : ℕ} (hj : j ≤ 11) (u : Fin j → ℝ)
    (hu : ∑ i : Fin j, (u i) ^ 2 ≤ 1)
    {q100 cap : ℕ} (hmem : (q100, cap) ∈ coneWt3Table j)
    (C : Finset (Fin j → ℤ))
    (hC_tern : ∀ c ∈ C, ∀ i : Fin j, c i = -1 ∨ c i = 0 ∨ c i = 1)
    (hC_wt : ∀ c ∈ C, ∑ i : Fin j, (c i).natAbs = 3)
    (hC_cone : ∀ c ∈ C, (q100 : ℝ) / 100 ≤ (∑ i : Fin j, u i * (c i : ℝ)) ^ 2) :
    C.card ≤ cap := by
  obtain ⟨pf, hpf⟩ := coneWt3Table_mem_cert hmem
  exact card_wt3_cone_le_of_cert hj u hu hpf C hC_tern hC_wt hC_cone

/-- **Part 3b Lookup Soundness (`card_wt3_cone_le_coneWt3Cap`):**
For any rational threshold `num / den` (`0 < den`, `j ≤ 11`), every sub-unit `u : Fin j → ℝ`
has at most `coneWt3Cap j num den` weight-3 ternary vectors in the cone `(u · c)^2 ≥ num / den`. -/
theorem card_wt3_cone_le_coneWt3Cap {j : ℕ} (hj : j ≤ 11) (u : Fin j → ℝ)
    (hu : ∑ i : Fin j, (u i) ^ 2 ≤ 1)
    {num den : ℕ} (hden : 0 < den)
    (C : Finset (Fin j → ℤ))
    (hC_tern : ∀ c ∈ C, ∀ i : Fin j, c i = -1 ∨ c i = 0 ∨ c i = 1)
    (hC_wt : ∀ c ∈ C, ∑ i : Fin j, (c i).natAbs = 3)
    (hC_cone : ∀ c ∈ C, (num : ℝ) / (den : ℝ) ≤ (∑ i : Fin j, u i * (c i : ℝ)) ^ 2) :
    C.card ≤ coneWt3Cap j num den := by
  unfold coneWt3Cap
  have hden_ne : (den == 0) = false := beq_false_of_ne (by omega)
  split_ifs with hj3 hden0 h3
  · have htriv := card_wt3_cone_le_trivial C hC_tern hC_wt
    rw [Nat.choose_eq_zero_of_lt hj3] at htriv; omega
  · simp [hden_ne] at hden0
  · have hemp : C = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun i => (c i : ℝ))
      have hsq : ∑ i : Fin j, ((c i : ℝ)) ^ 2 = 3 := by
        have h1 : ∀ i : Fin j, ((c i : ℝ)) ^ 2 = ((c i).natAbs : ℝ) := fun i => by
          rcases hC_tern c hc i with h | h | h <;> simp [h]
        simp_rw [h1, ← Nat.cast_sum, hC_wt c hc]; norm_num
      rw [hsq] at hcs
      have hcone := hC_cone c hc
      have hgt3 : (3 : ℝ) < (num : ℝ) / (den : ℝ) := by
        rw [lt_div_iff₀ (Nat.cast_pos.mpr hden)]
        exact_mod_cast h3
      nlinarith
    rw [hemp]; simp
  · suffices hgo : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p ∈ coneWt3Table j) →
        C.card ≤ coneWt3Cap.go j num den l by
      exact hgo (coneWt3Table j) (fun _ h => h)
    intro l
    induction l with
    | nil =>
      intro _; unfold coneWt3Cap.go; exact card_wt3_cone_le_trivial C hC_tern hC_wt
    | cons p rest ih =>
      intro hl
      rcases p with ⟨q100, cap⟩
      unfold coneWt3Cap.go
      split_ifs with hle
      · refine card_wt3_cone_le_of_table_mem hj u hu (hl (q100, cap) (by simp)) C hC_tern hC_wt ?_
        intro c hc
        have hqle : (q100 : ℝ) / 100 ≤ (num : ℝ) / (den : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 100) (Nat.cast_pos.mpr hden)]
          exact_mod_cast hle
        exact le_trans hqle (hC_cone c hc)
      · exact ih (fun x hx => hl x (by simp [hx]))

end SphericalPacking


/-! ## Part 4: Universal Spectral-Cone Profile Verifier & Verified `scCapCone{12..20}` Tables -/

section ProfileVerifierCone

/-- Minimum of two positive-count accumulators (`0` sentinel when count is `0`). -/
def minPos (cntA minA cntB minB : ℕ) : ℕ :=
  if cntA == 0 then minB else if cntB == 0 then minA else min minA minB

/-- Merge two 6-bucket spectral-cone counters `(c1, w3, w3m, w5, w5m, co)` with multiplicity `mult`. -/
def mergeConeAcc (a b : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (mult : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let (c1, w3, w3m, w5, w5m, co) := a
  let (a1, a3, a3m, a5, a5m, ao) := b
  (c1 + mult * a1,
   w3 + mult * a3, minPos w3 w3m a3 a3m,
   w5 + mult * a5, minPos w5 w5m a5 a5m,
   co + mult * ao)

/-- Inner coefficient loop for `countOddSpecConeAux` (exact mirror of `sc_caps.rs::count_odd_spec_cone_aux`). -/
def countOddSpecConeLoop (si : ℕ) (rest : List ℕ) (L rem w T p suppK sumSC2 : ℕ)
    (par allUnit : Bool)
    (recFn : ℕ → ℕ → ℕ → Bool → Bool → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    ℕ → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | 0, _, acc => acc
  | fuel + 1, c, acc =>
    let term := L * si * c * c
    if term ≤ rem && c * c * T * si ≤ w * p then
      let sub := recFn (rem - term) (suppK + 1) (sumSC2 + si * c * c)
        (xor par (c % 2 == 1)) (allUnit && (c == 1))
      countOddSpecConeLoop si rest L rem w T p suppK sumSC2 par allUnit recFn
        fuel (c + 1) (mergeConeAcc acc sub 2)
    else acc

/-- Split odd-combination counter for Theorem 3C:
returns `(cnt_s1, wt3_cnt, wt3_min_sum, wt5_cnt, wt5_min_sum, cnt_other)` with
Fischer support-`|S|` pruning (`fischerSupportOk`) applied to all `suppK ≥ 2` vectors. -/
def countOddSpecConeAux :
    List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | [], _, _, w, T, p, suppK, sumSC2, par, allUnit =>
    if !par then (0, 0, 0, 0, 0, 0)
    else if suppK == 1 then (1, 0, 0, 0, 0, 0)
    else if !fischerSupportOk suppK w sumSC2 T p then (0, 0, 0, 0, 0, 0)
    else if suppK == 3 && allUnit then (0, 1, sumSC2, 0, 0, 0)
    else if suppK == 5 && allUnit then (0, 0, 0, 1, sumSC2, 0)
    else (0, 0, 0, 0, 0, 1)
  | si :: rest, L, rem, w, T, p, suppK, sumSC2, par, allUnit =>
    let acc0 := countOddSpecConeAux rest L rem w T p suppK sumSC2 par allUnit
    countOddSpecConeLoop si rest L rem w T p suppK sumSC2 par allUnit
      (fun rem' sK' sSC' par' u' => countOddSpecConeAux rest L rem' w T p sK' sSC' par' u')
      rem 1 acc0

def wt3ConeScan (jw w3m sMax w T p : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], cur => cur
  | (q100, cap) :: rest, cur =>
    if cur ≤ cap then wt3ConeScan jw w3m sMax w T p rest cur
    else if coneCertHolds jw w3m w (q100 * sMax) (100 * w) T p then cap
    else wt3ConeScan jw w3m sMax w T p rest cur

def wt3ConeCap (jw w3 w3m sMax w T p : ℕ) : ℕ :=
  if w3 == 0 || w3m ≤ w then w3
  else
    let tbl := coneWt3Table jw
    match tbl.getLast? with
    | none => w3
    | some (qLo, _) =>
      if coneCertHolds jw w3m w (qLo * sMax) (100 * w) T p then
        wt3ConeScan jw w3m sMax w T p tbl w3
      else w3

def wt5ConeScan (jw w5m sMax w T p : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], cur => cur
  | (q100, cap) :: rest, cur =>
    if cur ≤ cap then wt5ConeScan jw w5m sMax w T p rest cur
    else if coneCertHolds jw w5m w (q100 * sMax) (100 * w) T p then cap
    else wt5ConeScan jw w5m sMax w T p rest cur

def wt5ConeCap (jw w5 w5m sMax w T p : ℕ) : ℕ :=
  if w5 == 0 || w5m ≤ w || jw < 5 then w5
  else if coneCertHolds jw w5m w (451 * sMax) (100 * w) T p then
    if coneCertHolds jw w5m w (501 * sMax) (100 * w) T p then 0
    else min w5 2
  else if coneCertHolds jw w5m w (410 * sMax) (100 * w) T p then
    wt5ConeScan jw w5m sMax w T p coneWt5Thresh w5
  else w5

/-- Top-level Theorem 3C odd-combination count bound (Fischer + Rank-1 Spectral-Cone for `|S| = 3, 5`),
mirroring `tools/wbounds/src/sc_caps.rs::count_odd_spec_cone`. -/
def countOddSpecCone (s : List ℕ) (L w T p : ℕ) : ℕ :=
  let jw := s.length
  if jw == 0 then 0
  else
    let sMax := s.getD (jw - 1) 0
    let (c1, w3, w3m, w5, w5m, co) := countOddSpecConeAux s L (1000 * w) w T p 0 0 false true
    let w3c := wt3ConeCap jw w3 w3m sMax w T p
    let w5c := wt5ConeCap jw w5 w5m sMax w T p
    c1 + w3c + w5c + co

/-- Check a single nondecreasing odd weight sequence `s` using Theorem 3C (`countOddSpecCone`). -/
def checkSeqProfileSCCone (a T dNum dDen : ℕ) (s : List ℕ) : Bool :=
  let p := s.foldl (· * ·) 1
  if p ≤ T then true
  else
    let nOdd := if a % 2 == 1 then a else a - 1
    let rhs := dNum * 2 ^ nOdd
    if r6AbelSum nOdd dNum dDen (cumKBound a s) ≤ rhs then true
    else if 4 * T < p then checkSeqRR_20 a T dNum dDen s
    else
      let r := s.length
      let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
      let Md1 : ℕ → ℕ := fun w =>
        let jw := (s.filter (· ≤ w)).length
        let cu := cumKBound a s w
        if jw == 0 then 0
        else
          let L := Ls.getD jw 0
          if L == 0 then cu
          else min cu (countOddSpecCone (s.take jw) L w T p)
      decide (r6AbelSum nOdd dNum dDen Md1 ≤ rhs) || checkSeqRR_20 a T dNum dDen s

/-- Recursive descending DFS verifying ALL greedy odd-weight sequences `s` of length `r`
with `∑ s ≥ a`, `p > T`, and `s[r-2] < a` (when `a` is odd), using Theorem 3C. -/
def checkProfileSCConeAux (r a T dNum dDen nOdd : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, sumSf, prodSf, acc =>
    if sumSf < a || prodSf ≤ T then true
    else
      if a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a then true
      else checkSeqProfileSCCone a T dNum dDen acc
  | rem + 1, maxW, sumSf, prodSf, acc =>
    if prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a then true
    else
      let cnt := (maxW - 1) / 2
      (List.range cnt).all fun i =>
        let w := maxW - 2 * i
        checkProfileSCConeAux r a T dNum dDen nOdd rem w (sumSf + w) (prodSf * w) (w :: acc)

/-- Top-level Theorem 3C profile verifier for `(n, r, a, T)` at `rieszDelta n ≥ dNum / dDen`. -/
def checkProfileSCCone (r a T dNum dDen : ℕ) : Bool :=
  let nOdd := if a % 2 == 1 then a else a - 1
  checkProfileSCConeAux r a T dNum dDen nOdd r nOdd 0 1 []

/-- Fast precomputed Abel accumulator for Theorem 3C (`countOddSpecCone`). -/
def abelSCConeFastAux (a : ℕ) (s Ls : List ℕ) (T p : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, abelAcc => abelAcc
  | (w, b0, b1, coeff) :: rest, supAcc, abelAcc =>
    let ju := RelationCaps.countLe w s
    if ju == 0 then
      abelSCConeFastAux a s Ls T p rest supAcc abelAcc
    else
      let twoC := 2 * hyperplaneCapFromB01 (a - ju) b0 b1
      let supAcc' := supAcc + min (2 ^ ju) twoC
      let cu := min (2 ^ ju) supAcc'
      let L := Ls.getD ju 0
      let mw := if L == 0 then cu else min cu (countOddSpecCone (s.take ju) L w T p)
      abelSCConeFastAux a s Ls T p rest supAcc' (abelAcc + mw * coeff)

def checkSeqProfileSCConeFast (a T dNum dDen rhs p : ℕ)
    (pre : List (ℕ × ℕ × ℕ × ℕ)) (s : List ℕ) : Bool :=
  if p ≤ T then true
  else if abelPureKFastAux a s pre 0 0 ≤ rhs then true
  else if 4 * T < p then checkSeqRR_20 a T dNum dDen s
  else
    let r := s.length
    let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
    if abelSCFastAux a s Ls T p pre 0 0 ≤ rhs then true
    else decide (abelSCConeFastAux a s Ls T p pre 0 0 ≤ rhs) || checkSeqRR_20 a T dNum dDen s

def checkProfileSCConeAuxFast (r a T dNum dDen rhs : ℕ)
    (pre : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, sumSf, prodSf, acc =>
    if sumSf < a || prodSf ≤ T then true
    else
      if a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a then true
      else checkSeqProfileSCConeFast a T dNum dDen rhs prodSf pre acc
  | rem + 1, maxW, sumSf, prodSf, acc =>
    if prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a then true
    else if decide (rem + 1 ≤ 2) && decide (abelPureKFastAux a (List.replicate (rem + 1) 3 ++ acc) pre 0 0 ≤ rhs) then true
    else
      let cnt := (maxW - 1) / 2
      (List.range cnt).all fun i =>
        let w := maxW - 2 * i
        checkProfileSCConeAuxFast r a T dNum dDen rhs pre rem w (sumSf + w) (prodSf * w) (w :: acc)

/-- Fast kernel-verified Theorem 3C profile verifier equivalent to `checkProfileSCCone`. -/
def checkProfileSCConeFast (r a T dNum dDen : ℕ) : Bool :=
  let nOdd := if a % 2 == 1 then a else a - 1
  let rhs := dNum * 2 ^ nOdd
  let pre := mkOddPrecomp a nOdd dNum dDen
  checkProfileSCConeAuxFast r a T dNum dDen rhs pre r nOdd 0 1 []

/-- Check `checkProfileSCConeFast r a (capFn r a) dNum dDen` across all `a ∈ {r + 1, ..., n}`. -/
def checkCapRowRangeCone (n r dNum dDen : ℕ) (capFn : ℕ → ℕ → ℕ) : Bool :=
  ((List.range (n + 1)).drop (r + 1)).all fun a =>
    checkProfileSCConeFast r a (capFn r a) dNum dDen

/-! ### Soundness of `countOddSpecConeAux` & `countOddSpecCone` -/

private lemma minPos_le_left {cntA minA cntB minB x : ℕ}
    (hcnt : 0 < cntA) (hmin : minA ≤ x) : minPos cntA minA cntB minB ≤ x := by
  unfold minPos
  have hne : (cntA == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · exact hmin
  · exact le_trans (min_le_left _ _) hmin

private lemma minPos_le_right {cntA minA cntB minB x : ℕ}
    (hcnt : 0 < cntB) (hmin : minB ≤ x) : minPos cntA minA cntB minB ≤ x := by
  unfold minPos
  have hne : (cntB == 0) = false := beq_false_of_ne (by omega)
  by_cases hA : cntA = 0
  · simp [hA]; exact hmin
  · have hAne : (cntA == 0) = false := beq_false_of_ne hA
    simp only [hAne, hne, Bool.false_eq_true, ↓reduceIte]
    exact le_trans (min_le_right _ _) hmin

private lemma countOddSpecConeAux_ge_card :
    ∀ (j : ℕ) (s : Fin j → ℕ) (_hs_pos : ∀ i, 0 < s i)
      (L rem w T p suppK sumSC2 : ℕ) (_hL_pos : 0 < L) (par allUnit : Bool)
      (C : Finset (Fin j → ℤ)),
      (∀ c ∈ C,
        (∑ i : Fin j, (c i).natAbs) % 2 = (if par then 0 else 1) ∧
        L * (∑ i : Fin j, s i * (c i).natAbs ^ 2) ≤ rem ∧
        (∀ i : Fin j, (c i).natAbs ^ 2 * T * s i ≤ w * p) ∧
        (suppK + (Finset.univ.filter fun i : Fin j => c i ≠ 0).card = 1 ∨
         fischerSupportOk (suppK + (Finset.univ.filter fun i : Fin j => c i ≠ 0).card) w
           (sumSC2 + ∑ i : Fin j, s i * (c i).natAbs ^ 2) T p = true)) →
      let res := countOddSpecConeAux (List.ofFn s) L rem w T p suppK sumSC2 par allUnit
      let suppOf : (Fin j → ℤ) → ℕ := fun c => suppK + (Finset.univ.filter fun i : Fin j => c i ≠ 0).card
      let sumOf : (Fin j → ℤ) → ℕ := fun c => sumSC2 + ∑ i : Fin j, s i * (c i).natAbs ^ 2
      let unitOf : (Fin j → ℤ) → Prop := fun c => allUnit = true ∧ ∀ i : Fin j, (c i).natAbs ≤ 1
      let C1 := C.filter fun c => suppOf c = 1
      let C3 := C.filter fun c => suppOf c = 3 ∧ unitOf c
      let C5 := C.filter fun c => suppOf c = 5 ∧ unitOf c
      let Co := C.filter fun c => suppOf c ≠ 1 ∧ ¬ (suppOf c = 3 ∧ unitOf c) ∧ ¬ (suppOf c = 5 ∧ unitOf c)
      C1.card ≤ res.1 ∧
      C3.card ≤ res.2.1 ∧ (∀ c ∈ C3, res.2.2.1 ≤ sumOf c) ∧ (C3.Nonempty → 0 < res.2.1) ∧
      C5.card ≤ res.2.2.2.1 ∧ (∀ c ∈ C5, res.2.2.2.2.1 ≤ sumOf c) ∧ (C5.Nonempty → 0 < res.2.2.2.1) ∧
      Co.card ≤ res.2.2.2.2.2 := by
  intro j
  induction j with
  | zero =>
    intro s _ L rem w T p suppK sumSC2 _ par allUnit C hC
    classical
    simp only [List.ofFn_zero, countOddSpecConeAux, Finset.univ_eq_empty, Finset.filter_empty,
      Finset.card_empty, add_zero, Finset.sum_empty]
    have hcard_le1 : C.card ≤ 1 := by
      calc C.card ≤ (Finset.univ : Finset (Fin 0 → ℤ)).card := Finset.card_le_univ C
        _ = 1 := by simp
    cases par
    · -- `par = false`: `0 % 2 = 1` impossible, so `C = ∅`!
      have hemp : C = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc; have h1 := (hC c hc).1; simp at h1
      subst hemp; simp
    · -- `par = true`:
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hs1 : suppK = 1
      · simp only [hs1, beq_self_eq_true, ↓reduceIte]
        refine ⟨le_trans (Finset.card_filter_le _ _) hcard_le1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have : C.filter (fun c => 1 = 3 ∧ (allUnit = true ∧ ∀ i : Fin 0, (c i).natAbs ≤ 1)) = ∅ := by
            ext c; simp
          rw [this]; simp
        · intro c hc; simp at hc
        · intro hne; obtain ⟨c, hc⟩ := hne; simp at hc
        · have : C.filter (fun c => 1 = 5 ∧ (allUnit = true ∧ ∀ i : Fin 0, (c i).natAbs ≤ 1)) = ∅ := by
            ext c; simp
          rw [this]; simp
        · intro c hc; simp at hc
        · intro hne; obtain ⟨c, hc⟩ := hne; simp at hc
        · rw [Finset.filter_false_of_mem (fun _ _ h => h.1 rfl)]; simp
      · have hs1b : (suppK == 1) = false := beq_false_of_ne hs1
        simp only [hs1b, Bool.false_eq_true, ↓reduceIte]
        by_cases hfisch : fischerSupportOk suppK w sumSC2 T p = true
        · simp only [hfisch, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases h3u : suppK = 3 ∧ allUnit = true
          · rcases h3u with ⟨rfl, rfl⟩
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
            refine ⟨by simp [hs1], le_trans (Finset.card_filter_le _ _) hcard_le1,
              fun _ _ => le_rfl, fun _ => Nat.zero_lt_one, by simp, fun c hc => by simp at hc,
              fun hne => by obtain ⟨c, hc⟩ := hne; simp at hc, ?_⟩
            rw [Finset.filter_false_of_mem (fun _ _ h => by simp at h)]; simp
          · have h3b : (suppK == 3 && allUnit) = false := by
              cases allUnit
              · simp
              · simp only [Bool.and_true, beq_eq_false_iff_ne]; intro h; exact h3u ⟨h, rfl⟩
            simp only [h3b, Bool.false_eq_true, ↓reduceIte]
            by_cases h5u : suppK = 5 ∧ allUnit = true
            · rcases h5u with ⟨rfl, rfl⟩
              simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
              refine ⟨by simp [hs1], by simp, fun c hc => by simp at hc,
                fun hne => by obtain ⟨c, hc⟩ := hne; simp at hc,
                le_trans (Finset.card_filter_le _ _) hcard_le1,
                fun _ _ => le_rfl, fun _ => Nat.zero_lt_one, ?_⟩
              rw [Finset.filter_false_of_mem (fun _ _ h => by simp at h)]; simp
            · have h5b : (suppK == 5 && allUnit) = false := by
                cases allUnit
                · simp
                · simp only [Bool.and_true, beq_eq_false_iff_ne]; intro h; exact h5u ⟨h, rfl⟩
              simp only [h5b, Bool.false_eq_true, ↓reduceIte]
              refine ⟨by simp [hs1], ?_, ?_, ?_, ?_, ?_, ?_, le_trans (Finset.card_filter_le _ _) hcard_le1⟩
              · rw [Finset.filter_false_of_mem (fun _ _ h => h3u ⟨h.1, h.2.1⟩)]; simp
              · intro c hc; simp only [Finset.mem_filter] at hc; exact absurd ⟨hc.2.1, hc.2.2.1⟩ h3u
              · intro hne; obtain ⟨c, hc⟩ := hne; simp only [Finset.mem_filter] at hc; exact absurd ⟨hc.2.1, hc.2.2.1⟩ h3u
              · rw [Finset.filter_false_of_mem (fun _ _ h => h5u ⟨h.1, h.2.1⟩)]; simp
              · intro c hc; simp only [Finset.mem_filter] at hc; exact absurd ⟨hc.2.1, hc.2.2.1⟩ h5u
              · intro hne; obtain ⟨c, hc⟩ := hne; simp only [Finset.mem_filter] at hc; exact absurd ⟨hc.2.1, hc.2.2.1⟩ h5u
        · have hemp : C = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro c hc
            rcases (hC c hc).2.2.2 with h1 | h2
            · exact hs1 h1
            · exact hfisch h2
          subst hemp; simp [hfisch]
  | succ j ih =>
    intro s hs_pos L rem w T p suppK sumSC2 hL_pos par allUnit C hC
    classical
    let s0 : ℕ := s 0
    let sRest : Fin j → ℕ := fun i => s i.succ
    have hs0_pos : 0 < s0 := hs_pos 0
    have hsRest_pos : ∀ i : Fin j, 0 < sRest i := fun i => hs_pos i.succ
    have hL_s0_pos : 0 < L * s0 := Nat.mul_pos hL_pos hs0_pos
    have hofFn : List.ofFn s = s0 :: List.ofFn sRest := List.ofFn_succ
    dsimp only
    rw [hofFn]
    unfold countOddSpecConeAux
    -- Helper relating `suppOf`, `sumOf`, `unitOf` for `c : Fin (j + 1) → ℤ` and `cRest := fun i => c i.succ`:
    have hsupp_split : ∀ c : Fin (j + 1) → ℤ,
        (Finset.univ.filter fun i : Fin (j + 1) => c i ≠ 0).card =
        (if c 0 ≠ 0 then 1 else 0) + (Finset.univ.filter fun i : Fin j => c i.succ ≠ 0).card := fun c => by
      have h1 : (Finset.univ.filter fun i : Fin (j + 1) => c i ≠ 0).card =
          ∑ i : Fin (j + 1), if c i ≠ 0 then 1 else 0 := by rw [Finset.card_filter]
      have h2 : (Finset.univ.filter fun i : Fin j => c i.succ ≠ 0).card =
          ∑ i : Fin j, if c i.succ ≠ 0 then 1 else 0 := by rw [Finset.card_filter]
      rw [h1, h2, Fin.sum_univ_succ]
    have hsum_split : ∀ c : Fin (j + 1) → ℤ,
        ∑ i : Fin (j + 1), s i * (c i).natAbs ^ 2 =
        s0 * (c 0).natAbs ^ 2 + ∑ i : Fin j, sRest i * (c i.succ).natAbs ^ 2 := fun c =>
      Fin.sum_univ_succ _
    have hpar_split : ∀ c : Fin (j + 1) → ℤ,
        ∑ i : Fin (j + 1), (c i).natAbs = (c 0).natAbs + ∑ i : Fin j, (c i.succ).natAbs := fun c =>
      Fin.sum_univ_succ _
    let suppOf : (Fin (j + 1) → ℤ) → ℕ := fun c => suppK + (Finset.univ.filter fun i : Fin (j + 1) => c i ≠ 0).card
    let sumOf : (Fin (j + 1) → ℤ) → ℕ := fun c => sumSC2 + ∑ i : Fin (j + 1), s i * (c i).natAbs ^ 2
    let unitOf : (Fin (j + 1) → ℤ) → Prop := fun c => allUnit = true ∧ ∀ i : Fin (j + 1), (c i).natAbs ≤ 1
    -- Define the 4-bucket predicate `AccValid (S : Finset (Fin (j + 1) → ℤ)) (acc : ℕ×ℕ×ℕ×ℕ×ℕ×ℕ) : Prop`:
    let AccValid : Finset (Fin (j + 1) → ℤ) → (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Prop := fun S acc =>
      let S1 := S.filter fun c => suppOf c = 1
      let S3 := S.filter fun c => suppOf c = 3 ∧ unitOf c
      let S5 := S.filter fun c => suppOf c = 5 ∧ unitOf c
      let So := S.filter fun c => suppOf c ≠ 1 ∧ ¬ (suppOf c = 3 ∧ unitOf c) ∧ ¬ (suppOf c = 5 ∧ unitOf c)
      S1.card ≤ acc.1 ∧
      S3.card ≤ acc.2.1 ∧ (∀ c ∈ S3, acc.2.2.1 ≤ sumOf c) ∧ (S3.Nonempty → 0 < acc.2.1) ∧
      S5.card ≤ acc.2.2.2.1 ∧ (∀ c ∈ S5, acc.2.2.2.2.1 ≤ sumOf c) ∧ (S5.Nonempty → 0 < acc.2.2.2.1) ∧
      So.card ≤ acc.2.2.2.2.2
    -- Slice `C0 := {c ∈ C | c 0 = 0}` satisfies `AccValid C0 acc0`:
    let acc0 := countOddSpecConeAux (List.ofFn sRest) L rem w T p suppK sumSC2 par allUnit
    have hC0 : AccValid (C.filter fun c => (c 0).natAbs = 0) acc0 := by
      let C0 := C.filter fun c => (c 0).natAbs = 0
      let proj : (Fin (j + 1) → ℤ) → (Fin j → ℤ) := fun c i => c i.succ
      have hproj_inj : Set.InjOn proj C0 := by
        intro a ha b hb heq
        funext i
        cases i using Fin.cases with
        | zero =>
          have ha0 : a 0 = 0 := Int.natAbs_eq_zero.mp (Finset.mem_filter.mp ha).2
          have hb0 : b 0 = 0 := Int.natAbs_eq_zero.mp (Finset.mem_filter.mp hb).2
          rw [ha0, hb0]
        | succ k => exact congrFun heq k
      let D := C0.image proj
      have hD_cond : ∀ d ∈ D,
          (∑ i : Fin j, (d i).natAbs) % 2 = (if par then 0 else 1) ∧
          L * (∑ i : Fin j, sRest i * (d i).natAbs ^ 2) ≤ rem ∧
          (∀ i : Fin j, (d i).natAbs ^ 2 * T * sRest i ≤ w * p) ∧
          (suppK + (Finset.univ.filter fun i : Fin j => d i ≠ 0).card = 1 ∨
           fischerSupportOk (suppK + (Finset.univ.filter fun i : Fin j => d i ≠ 0).card) w
             (sumSC2 + ∑ i : Fin j, sRest i * (d i).natAbs ^ 2) T p = true) := by
        intro d hd
        obtain ⟨c, hc0, rfl⟩ := Finset.mem_image.mp hd
        have hc := (Finset.mem_filter.mp hc0).1
        have hcz : c 0 = 0 := Int.natAbs_eq_zero.mp (Finset.mem_filter.mp hc0).2
        obtain ⟨h1, h2, h3, h4⟩ := hC c hc
        rw [hpar_split c, hcz] at h1
        rw [hsum_split c, hcz] at h2 h4
        rw [hsupp_split c, hcz] at h4
        simp only [Int.natAbs_zero, zero_add, ne_eq, not_true_eq_false, ↓reduceIte,
          Nat.zero_pow (by omega : 0 < 2), mul_zero] at h1 h2 h4
        exact ⟨h1, h2, fun i => h3 i.succ, h4⟩
      have hih := ih sRest hsRest_pos L rem w T p suppK sumSC2 hL_pos par allUnit D hD_cond
      dsimp only [AccValid]
      have hprop_eq : ∀ c ∈ C0,
          suppOf c = suppK + (Finset.univ.filter fun i : Fin j => proj c i ≠ 0).card ∧
          sumOf c = sumSC2 + ∑ i : Fin j, sRest i * (proj c i).natAbs ^ 2 ∧
          (unitOf c ↔ (allUnit = true ∧ ∀ i : Fin j, (proj c i).natAbs ≤ 1)) := fun c hc0 => by
        have hcz : c 0 = 0 := Int.natAbs_eq_zero.mp (Finset.mem_filter.mp hc0).2
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [suppOf, proj]; rw [hsupp_split c, hcz]; simp
        · dsimp only [sumOf, proj]; rw [hsum_split c, hcz]; simp
        · dsimp only [unitOf, proj]; constructor
          · rintro ⟨hu, hall⟩; exact ⟨hu, fun i => hall i.succ⟩
          · rintro ⟨hu, hall⟩; refine ⟨hu, fun i => ?_⟩
            cases i using Fin.cases with
            | zero => simp [hcz]
            | succ k => exact hall k
      have hcard_sub : ∀ (P : (Fin (j + 1) → ℤ) → Prop) (Q : (Fin j → ℤ) → Prop) [DecidablePred P] [DecidablePred Q],
          (∀ c ∈ C0, P c ↔ Q (proj c)) → (C0.filter P).card ≤ (D.filter Q).card := by
        intro P Q _ _ hiff
        have hsub : (C0.filter P).image proj ⊆ D.filter Q := by
          intro d hd
          obtain ⟨c, hcP, rfl⟩ := Finset.mem_image.mp hd
          have hc0 := (Finset.mem_filter.mp hcP).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem proj hc0, (hiff c hc0).mp (Finset.mem_filter.mp hcP).2⟩
        have hinj : Set.InjOn proj (C0.filter P) := hproj_inj.mono (Finset.filter_subset _ _)
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hsub
      refine ⟨le_trans (hcard_sub _ _ fun c hc => by rw [(hprop_eq c hc).1]) hih.1,
        le_trans (hcard_sub _ _ fun c hc => by rw [(hprop_eq c hc).1, (hprop_eq c hc).2.2]) hih.2.1,
        fun c hc => by
          have hc0 := (Finset.mem_filter.mp hc).1
          have hcond := (Finset.mem_filter.mp hc).2
          rw [(hprop_eq c hc0).2.1]
          exact hih.2.2.1 (proj c) (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem proj hc0,
            ⟨(hprop_eq c hc0).1.symm.trans hcond.1, (hprop_eq c hc0).2.2.mp hcond.2⟩⟩),
        fun hne => by
          obtain ⟨c, hc⟩ := hne
          have hc0 := (Finset.mem_filter.mp hc).1
          have hcond := (Finset.mem_filter.mp hc).2
          exact hih.2.2.2.1 ⟨proj c, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem proj hc0,
            ⟨(hprop_eq c hc0).1.symm.trans hcond.1, (hprop_eq c hc0).2.2.mp hcond.2⟩⟩⟩,
        le_trans (hcard_sub _ _ fun c hc => by rw [(hprop_eq c hc).1, (hprop_eq c hc).2.2]) hih.2.2.2.2.1,
        fun c hc => by
          have hc0 := (Finset.mem_filter.mp hc).1
          have hcond := (Finset.mem_filter.mp hc).2
          rw [(hprop_eq c hc0).2.1]
          exact hih.2.2.2.2.2.1 (proj c) (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem proj hc0,
            ⟨(hprop_eq c hc0).1.symm.trans hcond.1, (hprop_eq c hc0).2.2.mp hcond.2⟩⟩),
        fun hne => by
          obtain ⟨c, hc⟩ := hne
          have hc0 := (Finset.mem_filter.mp hc).1
          have hcond := (Finset.mem_filter.mp hc).2
          exact hih.2.2.2.2.2.2.1 ⟨proj c, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem proj hc0,
            ⟨(hprop_eq c hc0).1.symm.trans hcond.1, (hprop_eq c hc0).2.2.mp hcond.2⟩⟩⟩,
        le_trans (hcard_sub _ _ fun c hc => by rw [(hprop_eq c hc).1, (hprop_eq c hc).2.2]) hih.2.2.2.2.2.2.2⟩
    -- For any `k ≥ 1`, slice `Ck := {c ∈ C | (c 0).natAbs = k}` satisfies `AccValid Ck (2 * sub)` when feasible!
    have hCk_step : ∀ (k : ℕ), 1 ≤ k →
        let term := L * s0 * k * k
        term ≤ rem → k * k * T * s0 ≤ w * p →
        ∀ (S : Finset (Fin (j + 1) → ℤ)) (acc : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ),
          AccValid S acc → Disjoint S (C.filter fun c => (c 0).natAbs = k) →
          let sub := countOddSpecConeAux (List.ofFn sRest) L (rem - term) w T p
            (suppK + 1) (sumSC2 + s0 * k * k) (xor par (k % 2 == 1)) (allUnit && (k == 1))
          AccValid (S ∪ C.filter fun c => (c 0).natAbs = k) (mergeConeAcc acc sub 2) := by
      intro k hk1 term hterm hcoord S acc hS hdisj sub
      let Ck := C.filter fun c => (c 0).natAbs = k
      let CkP := Ck.filter fun c => c 0 = (k : ℤ)
      let CkN := Ck.filter fun c => c 0 = -(k : ℤ)
      have hCk_union : Ck = CkP ∪ CkN := by
        ext c; simp only [CkP, CkN, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hc
          have habs : (c 0).natAbs = k := (Finset.mem_filter.mp hc).2
          rcases Int.natAbs_eq (c 0) with h | h
          · exact Or.inl ⟨hc, by omega⟩
          · exact Or.inr ⟨hc, by omega⟩
        · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
      let proj : (Fin (j + 1) → ℤ) → (Fin j → ℤ) := fun c i => c i.succ
      have hslice_sub : ∀ (sign : ℤ) (hsgn : sign.natAbs = k) (A : Finset (Fin (j + 1) → ℤ)),
          A ⊆ Ck → (∀ c ∈ A, c 0 = sign) → AccValid A sub := by
        intro sign hsgn A hA_sub hA0
        have hinj : Set.InjOn proj A := by
          intro a ha b hb heq; funext i
          cases i using Fin.cases with
          | zero => rw [hA0 a ha, hA0 b hb]
          | succ m => exact congrFun heq m
        let D := A.image proj
        have hsign_nz : sign ≠ 0 := fun h => by rw [h] at hsgn; simp at hsgn; omega
        have hD_cond : ∀ d ∈ D,
            (∑ i : Fin j, (d i).natAbs) % 2 = (if xor par (k % 2 == 1) then 0 else 1) ∧
            L * (∑ i : Fin j, sRest i * (d i).natAbs ^ 2) ≤ rem - term ∧
            (∀ i : Fin j, (d i).natAbs ^ 2 * T * sRest i ≤ w * p) ∧
            (suppK + 1 + (Finset.univ.filter fun i : Fin j => d i ≠ 0).card = 1 ∨
             fischerSupportOk (suppK + 1 + (Finset.univ.filter fun i : Fin j => d i ≠ 0).card) w
               (sumSC2 + s0 * k * k + ∑ i : Fin j, sRest i * (d i).natAbs ^ 2) T p = true) := by
          intro d hd
          obtain ⟨c, hcA, rfl⟩ := Finset.mem_image.mp hd
          have hc := (Finset.mem_filter.mp (hA_sub hcA)).1
          have hc0 : c 0 = sign := hA0 c hcA
          obtain ⟨h1, h2, h3, h4⟩ := hC c hc
          rw [hpar_split c, hc0, hsgn] at h1
          rw [hsum_split c, hc0, hsgn] at h2 h4
          rw [hsupp_split c, hc0] at h4
          simp only [hsign_nz, ne_eq, not_false_eq_true, ↓reduceIte] at h4
          refine ⟨?_, ?_, fun i => h3 i.succ, ?_⟩
          · dsimp only [proj]
            cases par <;> by_cases hk2 : k % 2 = 1
            · simp [hk2, xor] at h1 ⊢; omega
            · have hk2f : (k % 2 == 1) = false := beq_false_of_ne hk2
              simp [hk2f, xor] at h1 ⊢; omega
            · simp [hk2, xor] at h1 ⊢; omega
            · have hk2f : (k % 2 == 1) = false := beq_false_of_ne hk2
              simp [hk2f, xor] at h1 ⊢; omega
          · have hmul : L * (s0 * k ^ 2 + ∑ i : Fin j, sRest i * (c i.succ).natAbs ^ 2) =
                term + L * ∑ i : Fin j, sRest i * (c i.succ).natAbs ^ 2 := by
              dsimp only [term]; ring
            rw [hmul] at h2
            exact Nat.le_sub_of_add_le' h2
          · have hsk : suppK + (1 + (Finset.univ.filter fun i : Fin j => c i.succ ≠ 0).card) =
                suppK + 1 + (Finset.univ.filter fun i : Fin j => c i.succ ≠ 0).card := by omega
            have hss : sumSC2 + (s0 * k ^ 2 + ∑ i : Fin j, sRest i * (c i.succ).natAbs ^ 2) =
                sumSC2 + s0 * k * k + ∑ i : Fin j, sRest i * (c i.succ).natAbs ^ 2 := by ring
            rw [hsk, hss] at h4; exact h4
        have hih := ih sRest hsRest_pos L (rem - term) w T p (suppK + 1) (sumSC2 + s0 * k * k)
          hL_pos (xor par (k % 2 == 1)) (allUnit && (k == 1)) D hD_cond
        have hprop_eq : ∀ c ∈ A,
            suppOf c = suppK + 1 + (Finset.univ.filter fun i : Fin j => proj c i ≠ 0).card ∧
            sumOf c = sumSC2 + s0 * k * k + ∑ i : Fin j, sRest i * (proj c i).natAbs ^ 2 ∧
            (unitOf c ↔ ((allUnit && (k == 1)) = true ∧ ∀ i : Fin j, (proj c i).natAbs ≤ 1)) := fun c hcA => by
          have hc0 : c 0 = sign := hA0 c hcA
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [suppOf, proj]; rw [hsupp_split c, hc0]; simp [hsign_nz]; omega
          · dsimp only [sumOf, proj]; rw [hsum_split c, hc0, hsgn]; ring
          · dsimp only [unitOf, proj]; simp only [Bool.and_eq_true, beq_iff_eq]; constructor
            · rintro ⟨hu, hall⟩
              have h0 := hall 0; rw [hc0, hsgn] at h0
              exact ⟨⟨hu, by omega⟩, fun i => hall i.succ⟩
            · rintro ⟨⟨hu, hk_eq⟩, hall⟩
              refine ⟨hu, fun i => ?_⟩
              cases i using Fin.cases with
              | zero => rw [hc0, hsgn]; omega
              | succ m => exact hall m
        have hcard_sub : ∀ (P : (Fin (j + 1) → ℤ) → Prop) (Q : (Fin j → ℤ) → Prop) [DecidablePred P] [DecidablePred Q],
            (∀ c ∈ A, P c ↔ Q (proj c)) → (A.filter P).card ≤ (D.filter Q).card := by
          intro P Q _ _ hiff
          have hsub' : (A.filter P).image proj ⊆ D.filter Q := by
            intro d hd
            obtain ⟨c, hcP, rfl⟩ := Finset.mem_image.mp hd
            have hcA := (Finset.mem_filter.mp hcP).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem proj hcA, (hiff c hcA).mp (Finset.mem_filter.mp hcP).2⟩
          rw [← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
          exact Finset.card_le_card hsub'
        refine ⟨le_trans (hcard_sub _ _ fun c hc => by rw [(hprop_eq c hc).1]) hih.1,
          le_trans (hcard_sub _ _ fun c hc => by rw [(hprop_eq c hc).1, (hprop_eq c hc).2.2]) hih.2.1,
          fun c hc => by
            have hcA := (Finset.mem_filter.mp hc).1
            have hcond := (Finset.mem_filter.mp hc).2
            rw [(hprop_eq c hcA).2.1]
            exact hih.2.2.1 (proj c) (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem proj hcA,
              ⟨(hprop_eq c hcA).1.symm.trans hcond.1, (hprop_eq c hcA).2.2.mp hcond.2⟩⟩),
          fun hne => by
            obtain ⟨c, hc⟩ := hne
            have hcA := (Finset.mem_filter.mp hc).1
            have hcond := (Finset.mem_filter.mp hc).2
            exact hih.2.2.2.1 ⟨proj c, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem proj hcA,
              ⟨(hprop_eq c hcA).1.symm.trans hcond.1, (hprop_eq c hcA).2.2.mp hcond.2⟩⟩⟩,
          le_trans (hcard_sub _ _ fun c hc => by rw [(hprop_eq c hc).1, (hprop_eq c hc).2.2]) hih.2.2.2.2.1,
          fun c hc => by
            have hcA := (Finset.mem_filter.mp hc).1
            have hcond := (Finset.mem_filter.mp hc).2
            rw [(hprop_eq c hcA).2.1]
            exact hih.2.2.2.2.2.1 (proj c) (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem proj hcA,
              ⟨(hprop_eq c hcA).1.symm.trans hcond.1, (hprop_eq c hcA).2.2.mp hcond.2⟩⟩),
          fun hne => by
            obtain ⟨c, hc⟩ := hne
            have hcA := (Finset.mem_filter.mp hc).1
            have hcond := (Finset.mem_filter.mp hc).2
            exact hih.2.2.2.2.2.2.1 ⟨proj c, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem proj hcA,
              ⟨(hprop_eq c hcA).1.symm.trans hcond.1, (hprop_eq c hcA).2.2.mp hcond.2⟩⟩⟩,
          le_trans (hcard_sub _ _ fun c hc => by rw [(hprop_eq c hc).1, (hprop_eq c hc).2.2]) hih.2.2.2.2.2.2.2⟩
      have hP := hslice_sub (k : ℤ) (Int.natAbs_natCast k) CkP (Finset.filter_subset _ _) (fun _ hc => (Finset.mem_filter.mp hc).2)
      have hN := hslice_sub (-(k : ℤ)) (by simp) CkN (Finset.filter_subset _ _) (fun _ hc => (Finset.mem_filter.mp hc).2)
      -- Combine `S`, `CkP`, `CkN` into `S ∪ Ck` against `mergeConeAcc acc sub 2`:
      change AccValid (S ∪ Ck) (mergeConeAcc acc sub 2)
      rcases acc with ⟨c1, w3, w3m, w5, w5m, co⟩
      rcases sub with ⟨a1, a3, a3m, a5, a5m, ao⟩
      dsimp only [AccValid, mergeConeAcc] at hS hP hN ⊢
      have hcard_union : ∀ (P : (Fin (j + 1) → ℤ) → Prop) [DecidablePred P],
          ((S ∪ Ck).filter P).card ≤ (S.filter P).card + (CkP.filter P).card + (CkN.filter P).card := fun P _ => by
        rw [Finset.filter_union, hCk_union, Finset.filter_union]
        calc (S.filter P ∪ (CkP.filter P ∪ CkN.filter P)).card
            ≤ (S.filter P).card + (CkP.filter P ∪ CkN.filter P).card := Finset.card_union_le _ _
          _ ≤ (S.filter P).card + ((CkP.filter P).card + (CkN.filter P).card) :=
              Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = (S.filter P).card + (CkP.filter P).card + (CkN.filter P).card := by omega
      refine ⟨by have := hcard_union (fun c => suppOf c = 1); omega,
        by have := hcard_union (fun c => suppOf c = 3 ∧ unitOf c); omega,
        fun c hc => by
          rw [Finset.filter_union, hCk_union, Finset.filter_union] at hc
          simp only [Finset.mem_union] at hc
          rcases hc with h1 | h2 | h3
          · exact minPos_le_left (hS.2.2.2.1 ⟨c, h1⟩) (hS.2.2.1 c h1)
          · exact minPos_le_right (hP.2.2.2.1 ⟨c, h2⟩) (hP.2.2.1 c h2)
          · exact minPos_le_right (hN.2.2.2.1 ⟨c, h3⟩) (hN.2.2.1 c h3),
        fun hne => by
          obtain ⟨c, hc⟩ := hne
          rw [Finset.filter_union, hCk_union, Finset.filter_union] at hc
          simp only [Finset.mem_union] at hc
          rcases hc with h1 | h2 | h3
          · have := hS.2.2.2.1 ⟨c, h1⟩; omega
          · have := hP.2.2.2.1 ⟨c, h2⟩; omega
          · have := hN.2.2.2.1 ⟨c, h3⟩; omega,
        by have := hcard_union (fun c => suppOf c = 5 ∧ unitOf c); omega,
        fun c hc => by
          rw [Finset.filter_union, hCk_union, Finset.filter_union] at hc
          simp only [Finset.mem_union] at hc
          rcases hc with h1 | h2 | h3
          · exact minPos_le_left (hS.2.2.2.2.2.2.1 ⟨c, h1⟩) (hS.2.2.2.2.2.1 c h1)
          · exact minPos_le_right (hP.2.2.2.2.2.2.1 ⟨c, h2⟩) (hP.2.2.2.2.2.1 c h2)
          · exact minPos_le_right (hN.2.2.2.2.2.2.1 ⟨c, h3⟩) (hN.2.2.2.2.2.1 c h3),
        fun hne => by
          obtain ⟨c, hc⟩ := hne
          rw [Finset.filter_union, hCk_union, Finset.filter_union] at hc
          simp only [Finset.mem_union] at hc
          rcases hc with h1 | h2 | h3
          · have := hS.2.2.2.2.2.2.1 ⟨c, h1⟩; omega
          · have := hP.2.2.2.2.2.2.1 ⟨c, h2⟩; omega
          · have := hN.2.2.2.2.2.2.1 ⟨c, h3⟩; omega,
        by have := hcard_union (fun c => suppOf c ≠ 1 ∧ ¬ (suppOf c = 3 ∧ unitOf c) ∧ ¬ (suppOf c = 5 ∧ unitOf c)); omega⟩
    -- Induction on `fuel` for `countOddSpecConeLoop`:
    have hloop : ∀ (fuel k : ℕ) (acc : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ),
        1 ≤ k →
        (∀ c ∈ C, (c 0).natAbs < k + fuel) →
        AccValid (C.filter fun c => (c 0).natAbs < k) acc →
        AccValid C (countOddSpecConeLoop s0 (List.ofFn sRest) L rem w T p suppK sumSC2 par allUnit
          (fun rem' sK' sSC' par' u' => countOddSpecConeAux (List.ofFn sRest) L rem' w T p sK' sSC' par' u')
          fuel k acc) := by
      intro fuel
      induction fuel with
      | zero =>
        intro k acc _ hlt hacc
        have heq : C.filter (fun c => (c 0).natAbs < k) = C :=
          Finset.filter_true_of_mem fun c hc => by simpa using hlt c hc
        rw [heq] at hacc; exact hacc
      | succ fuel ihL =>
        intro k acc hk1 hlt hacc
        unfold countOddSpecConeLoop
        dsimp only
        by_cases hcond : L * s0 * k * k ≤ rem ∧ k * k * T * s0 ≤ w * p
        · have hcondB : (decide (L * s0 * k * k ≤ rem) && decide (k * k * T * s0 ≤ w * p)) = true := by
            simp [hcond.1, hcond.2]
          simp only [hcondB, ↓reduceIte]
          have hdisj : Disjoint (C.filter fun c => (c 0).natAbs < k) (C.filter fun c => (c 0).natAbs = k) := by
            rw [Finset.disjoint_left]; intro c h1 h2
            have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; omega
          have hunion : C.filter (fun c => (c 0).natAbs < k + 1) =
              C.filter (fun c => (c 0).natAbs < k) ∪ C.filter (fun c => (c 0).natAbs = k) := by
            ext c; simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨hc, hlt'⟩
              by_cases hklt : (c 0).natAbs < k
              · exact Or.inl ⟨hc, hklt⟩
              · exact Or.inr ⟨hc, by omega⟩
            · rintro (⟨hc, hlt'⟩ | ⟨hc, heq'⟩) <;> exact ⟨hc, by omega⟩
          have hacc' := hCk_step k hk1 hcond.1 hcond.2 _ acc hacc hdisj
          rw [← hunion] at hacc'
          exact ihL (k + 1) _ (by omega) (fun c hc => by have := hlt c hc; omega) hacc'
        · have hcondF : (decide (L * s0 * k * k ≤ rem) && decide (k * k * T * s0 ≤ w * p)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
          simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
          -- No `c ∈ C` can have `(c 0).natAbs ≥ k`!
          have heq : C.filter (fun c => (c 0).natAbs < k) = C := by
            refine Finset.filter_true_of_mem fun c hc => ?_
            by_contra hge; push Not at hge
            obtain ⟨_, h2, h3, _⟩ := hC c hc
            have hterm_c : L * s0 * (c 0).natAbs * (c 0).natAbs ≤ rem := by
              have h1 : s0 * (c 0).natAbs ^ 2 ≤ ∑ i : Fin (j + 1), s i * (c i).natAbs ^ 2 := by
                rw [hsum_split c]; exact Nat.le_add_right _ _
              have hmul := Nat.mul_le_mul_left L h1
              have heq2 : L * (s0 * (c 0).natAbs ^ 2) = L * s0 * (c 0).natAbs * (c 0).natAbs := by ring
              omega
            have hcoord_c : (c 0).natAbs * (c 0).natAbs * T * s0 ≤ w * p := by
              have h0 : (c 0).natAbs ^ 2 * T * s0 ≤ w * p := h3 0
              have heq2 : (c 0).natAbs ^ 2 * T * s0 = (c 0).natAbs * (c 0).natAbs * T * s0 := by ring
              omega
            have hsq : k * k ≤ (c 0).natAbs * (c 0).natAbs := Nat.mul_le_mul hge hge
            have h1 : L * s0 * k * k ≤ rem := by
              have : L * s0 * k * k = (L * s0) * (k * k) := by ring
              have : L * s0 * (c 0).natAbs * (c 0).natAbs = (L * s0) * ((c 0).natAbs * (c 0).natAbs) := by ring
              have := Nat.mul_le_mul_left (L * s0) hsq
              omega
            have h2' : k * k * T * s0 ≤ w * p := by
              have : k * k * T * s0 = (k * k) * (T * s0) := by ring
              have : (c 0).natAbs * (c 0).natAbs * T * s0 = ((c 0).natAbs * (c 0).natAbs) * (T * s0) := by ring
              have := Nat.mul_le_mul_right (T * s0) hsq
              omega
            exact hcond ⟨h1, h2'⟩
          rw [heq] at hacc; exact hacc
    have hlt_all : ∀ c ∈ C, (c 0).natAbs < 1 + rem := fun c hc => by
      have h2 := (hC c hc).2.1
      have h1 : s0 * (c 0).natAbs ^ 2 ≤ ∑ i : Fin (j + 1), s i * (c i).natAbs ^ 2 := by
        rw [hsum_split c]; exact Nat.le_add_right _ _
      have hmul : L * s0 * (c 0).natAbs ^ 2 ≤ rem := by
        have := Nat.mul_le_mul_left L h1
        have heq2 : L * (s0 * (c 0).natAbs ^ 2) = L * s0 * (c 0).natAbs ^ 2 := by ring
        omega
      have hle_sq : (c 0).natAbs ≤ (c 0).natAbs ^ 2 := by
        rw [sq]; exact Nat.le_mul_self _
      have h1_le : (c 0).natAbs ^ 2 ≤ L * s0 * (c 0).natAbs ^ 2 :=
        Nat.le_mul_of_pos_left _ hL_s0_pos
      omega
    have hC0' : AccValid (C.filter fun c => (c 0).natAbs < 1) acc0 := by
      have heq : (C.filter fun c => (c 0).natAbs < 1) = (C.filter fun c => (c 0).natAbs = 0) := by
        ext c; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hc, h⟩ => ⟨hc, by omega⟩, fun ⟨hc, h⟩ => ⟨hc, by omega⟩⟩
      rw [heq]; exact hC0
    exact hloop rem 1 acc0 le_rfl hlt_all hC0'

/-- **Complete Soundness of `countOddSpecCone` (`countOddSpecCone_ge_card`):**
Combines Theorem 3C Part 1 (Fischer support-`|S|`), Part 2 (Rank-1 Spectral-Cone), and
Part 3 (`|S| = 5` Cauchy-Schwarz & `|S| = 3` certified signed-PAV table) to upper-bound `C.card`! -/
theorem countOddSpecCone_ge_card {j a : ℕ} (hj1 : 1 ≤ j)
    (hjf : Fin j → Fin a → ℤ) (s : Fin j → ℕ)
    (hs_pos : ∀ i, 0 < s i)
    (hs_mono : ∀ i1 i2 : Fin j, i1 ≤ i2 → s i1 ≤ s i2)
    (hs_eq : ∀ i, normSq (vecR (hjf i)) = (s i : ℝ))
    (hjf_li : LinearIndependent ℝ (fun i => vecR (hjf i)))
    {L w T p : ℕ} (hL_pos : 0 < L) (hw_pos : 0 < w) (hp_pos : 0 < p)
    (hratio : (T : ℝ) / (p : ℝ) ≤ (gramMat (fun i => vecR (hjf i))).det / ∏ i : Fin j, (s i : ℝ))
    (C : Finset (Fin j → ℤ))
    (hC : ∀ c ∈ C,
      (∑ i : Fin j, (c i).natAbs) % 2 = 1 ∧
      L * (∑ i : Fin j, s i * (c i).natAbs ^ 2) ≤ 1000 * w ∧
      (∀ i : Fin j, (c i).natAbs ^ 2 * T * s i ≤ w * p) ∧
      normSq (∑ i : Fin j, (c i : ℝ) • vecR (hjf i)) ≤ (w : ℝ)) :
    C.card ≤ countOddSpecCone (List.ofFn s) L w T p := by
  classical
  have hC_aux : ∀ c ∈ C,
      (∑ i : Fin j, (c i).natAbs) % 2 = (if false then 0 else 1) ∧
      L * (∑ i : Fin j, s i * (c i).natAbs ^ 2) ≤ 1000 * w ∧
      (∀ i : Fin j, (c i).natAbs ^ 2 * T * s i ≤ w * p) ∧
      (0 + (Finset.univ.filter fun i : Fin j => c i ≠ 0).card = 1 ∨
       fischerSupportOk (0 + (Finset.univ.filter fun i : Fin j => c i ≠ 0).card) w
         (0 + ∑ i : Fin j, s i * (c i).natAbs ^ 2) T p = true) := fun c hc => by
    obtain ⟨h1, h2, h3, h4⟩ := hC c hc
    refine ⟨h1, h2, h3, Or.inr ?_⟩
    simpa only [zero_add] using fischerSupportOk_sound (fun i => vecR (hjf i)) s hs_pos hs_eq hp_pos hw_pos hratio c h4
  have haux := countOddSpecConeAux_ge_card j s hs_pos L (1000 * w) w T p 0 0 hL_pos false true C hC_aux
  unfold countOddSpecCone
  simp only [List.length_ofFn, show (j == 0) = false from beq_false_of_ne (by omega),
    Bool.false_eq_true, ↓reduceIte]
  let res := countOddSpecConeAux (List.ofFn s) L (1000 * w) w T p 0 0 false true
  let suppOf : (Fin j → ℤ) → ℕ := fun c => (Finset.univ.filter fun i : Fin j => c i ≠ 0).card
  let sumOf : (Fin j → ℤ) → ℕ := fun c => ∑ i : Fin j, s i * (c i).natAbs ^ 2
  let unitOf : (Fin j → ℤ) → Prop := fun c => ∀ i : Fin j, (c i).natAbs ≤ 1
  let C1 := C.filter fun c => suppOf c = 1
  let C3 := C.filter fun c => suppOf c = 3 ∧ unitOf c
  let C5 := C.filter fun c => suppOf c = 5 ∧ unitOf c
  let Co := C.filter fun c => suppOf c ≠ 1 ∧ ¬ (suppOf c = 3 ∧ unitOf c) ∧ ¬ (suppOf c = 5 ∧ unitOf c)
  have hC1_le : C1.card ≤ res.1 := by simpa [res, C1, suppOf] using haux.1
  have hC3_le : C3.card ≤ res.2.1 := by simpa [res, C3, suppOf, unitOf] using haux.2.1
  have hC3_min : ∀ c ∈ C3, res.2.2.1 ≤ sumOf c := by simpa [res, C3, suppOf, sumOf, unitOf] using haux.2.2.1
  have hC5_le : C5.card ≤ res.2.2.2.1 := by simpa [res, C5, suppOf, unitOf] using haux.2.2.2.2.1
  have hC5_min : ∀ c ∈ C5, res.2.2.2.2.1 ≤ sumOf c := by simpa [res, C5, suppOf, sumOf, unitOf] using haux.2.2.2.2.2.1
  have hCo_le : Co.card ≤ res.2.2.2.2.2 := by simpa [res, Co, suppOf, unitOf] using haux.2.2.2.2.2.2.2
  have hpart : C.card ≤ C1.card + C3.card + C5.card + Co.card := by
    have hsub : C ⊆ C1 ∪ (C3 ∪ (C5 ∪ Co)) := by
      intro c hc
      simp only [C1, C3, C5, Co, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : suppOf c = 1
      · exact Or.inl ⟨hc, h1⟩
      · by_cases h3 : suppOf c = 3 ∧ unitOf c
        · exact Or.inr (Or.inl ⟨hc, h3⟩)
        · by_cases h5 : suppOf c = 5 ∧ unitOf c
          · exact Or.inr (Or.inr (Or.inl ⟨hc, h5⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hc, h1, h3, h5⟩))
    calc C.card ≤ (C1 ∪ (C3 ∪ (C5 ∪ Co))).card := Finset.card_le_card hsub
      _ ≤ C1.card + (C3 ∪ (C5 ∪ Co)).card := Finset.card_union_le _ _
      _ ≤ C1.card + (C3.card + (C5 ∪ Co).card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ C1.card + (C3.card + (C5.card + Co.card)) := Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
      _ = C1.card + C3.card + C5.card + Co.card := by omega
  let sMax : ℕ := (List.ofFn s).getD (j - 1) 0
  have hsMax_eq : sMax = s ⟨j - 1, by omega⟩ := by
    simp [sMax, List.getD_eq_getElem?_getD, show j - 1 < j by omega]
  have hsMax_pos : 0 < sMax := by rw [hsMax_eq]; exact hs_pos _
  have hs_le_max : ∀ i : Fin j, s i ≤ sMax := fun i => by
    rw [hsMax_eq]; exact hs_mono i ⟨j - 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
  -- Spectral-cone helper for `j ≥ 2`: constructs `u' : Fin j → ℝ` (`∑ (u' i)^2 ≤ 1`) such that
  -- whenever `coneCertHolds j sMin w (q100 * sMax) (100 * w) T p = true`, any `c ∈ C` with
  -- `sMin ≤ sumOf c` satisfies `q100 / 100 ≤ (u' · c)^2`!
  have hcone_vec : 2 ≤ j → ∃ u' : Fin j → ℝ,
      (∑ i : Fin j, (u' i) ^ 2 ≤ 1) ∧
      ∀ (sMin q100 : ℕ), coneCertHolds j sMin w (q100 * sMax) (100 * w) T p = true →
        ∀ c ∈ C, sMin ≤ sumOf c → (q100 : ℝ) / 100 ≤ (∑ i : Fin j, u' i * (c i : ℝ)) ^ 2 := by
    intro hj2
    let e : Fin j → Fin a → ℝ := fun i => (1 / Real.sqrt (s i : ℝ)) • vecR (hjf i)
    have he_norm : ∀ i : Fin j, normSq (e i) = 1 := fun i =>
      normSq_normalized (vecR (hjf i)) (Nat.cast_pos.mpr (hs_pos i)) (hs_eq i)
    have he_li : LinearIndependent ℝ e := by
      rw [Fintype.linearIndependent_iff]
      intro f hf i
      have hf' : ∑ k : Fin j, (f k * (1 / Real.sqrt (s k : ℝ))) • vecR (hjf k) = 0 := by
        convert hf using 1
        refine Finset.sum_congr rfl fun k _ => by dsimp only [e]; rw [mul_smul]
      have h0 := Fintype.linearIndependent_iff.mp hjf_li _ hf' i
      have hpos : (0 : ℝ) < 1 / Real.sqrt (s i : ℝ) := by
        have : (0 : ℝ) < (s i : ℝ) := Nat.cast_pos.mpr (hs_pos i)
        positivity
      rcases mul_eq_zero.mp h0 with h | h
      · exact h
      · exact absurd h (ne_of_gt hpos)
    let M : Matrix (Fin j) (Fin j) ℝ := gramMat e
    have hM_pd : M.PosDef := gramMat_posDef_of_linearIndependent he_li
    have hM_tr : M.trace = (j : ℝ) := by
      simp only [Matrix.trace, Matrix.diag, M, gramMat, Matrix.of_apply]
      have hdiag : ∀ i : Fin j, dotVec (e i) (e i) = 1 := fun i => he_norm i
      simp [hdiag]
    have hM_det : M.det = (gramMat (fun i => vecR (hjf i))).det / ∏ i : Fin j, (s i : ℝ) :=
      gramMat_normalized_det (fun i => vecR (hjf i)) (fun i => (s i : ℝ)) (fun i => Nat.cast_pos.mpr (hs_pos i))
    obtain ⟨lam1, lam2, μ, u1, hlam1_pos, hlam12, hμ_ge, hu1_norm, htr_ev, hdet_ev, hspec⟩ :=
      spectral_cone_rank1_ineq hj2 hM_pd hM_tr
    let u' : Fin j → ℝ := fun i => u1 i * Real.sqrt ((s i : ℝ) / (sMax : ℝ))
    refine ⟨u', ?_, ?_⟩
    · calc ∑ i : Fin j, (u' i) ^ 2
          = ∑ i : Fin j, (u1 i) ^ 2 * ((s i : ℝ) / (sMax : ℝ)) := Finset.sum_congr rfl fun i _ => by
              dsimp only [u']; rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ ≤ ∑ i : Fin j, (u1 i) ^ 2 * 1 := Finset.sum_le_sum fun i _ => by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              rw [div_le_one (Nat.cast_pos.mpr hsMax_pos)]
              exact_mod_cast hs_le_max i
        _ = 1 := by simp [hu1_norm]
    · intro sMin q100 hcert c hc hsMin_le
      let y : Fin j → ℝ := fun i => (c i : ℝ) * Real.sqrt ((s i : ℝ) / (w : ℝ))
      have hwR : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw_pos
      have hsMaxR : (0 : ℝ) < (sMax : ℝ) := Nat.cast_pos.mpr hsMax_pos
      have hy_quad : ∑ i : Fin j, ∑ k : Fin j, y i * M i k * y k ≤ 1 := by
        rw [gramMat_quadForm_eq_normSq e y]
        have hlin : (∑ i : Fin j, y i • e i) = (1 / Real.sqrt (w : ℝ)) • ∑ i : Fin j, (c i : ℝ) • vecR (hjf i) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [y, e]
          rw [smul_smul, smul_smul]
          congr 1
          have hsi_pos : (0 : ℝ) < (s i : ℝ) := Nat.cast_pos.mpr (hs_pos i)
          rw [Real.sqrt_div (le_of_lt hsi_pos)]
          field_simp [ne_of_gt (Real.sqrt_pos.mpr hsi_pos), ne_of_gt (Real.sqrt_pos.mpr hwR)]
        rw [hlin]
        have hnorm_smul : normSq ((1 / Real.sqrt (w : ℝ)) • ∑ i : Fin j, (c i : ℝ) • vecR (hjf i)) =
            (1 / (w : ℝ)) * normSq (∑ i : Fin j, (c i : ℝ) • vecR (hjf i)) := by
          let z : Fin a → ℝ := ∑ i : Fin j, (c i : ℝ) • vecR (hjf i)
          change normSq ((1 / Real.sqrt (w : ℝ)) • z) = (1 / (w : ℝ)) * normSq z
          unfold normSq dotVec
          simp only [Pi.smul_apply, smul_eq_mul]
          calc ∑ t : Fin a, (1 / Real.sqrt (w : ℝ) * z t) * (1 / Real.sqrt (w : ℝ) * z t)
              = ∑ t : Fin a, ((1 / Real.sqrt (w : ℝ)) ^ 2) * (z t * z t) :=
                  Finset.sum_congr rfl fun t _ => by ring
            _ = (1 / Real.sqrt (w : ℝ)) ^ 2 * ∑ t : Fin a, z t * z t := (Finset.mul_sum _ _ _).symm
            _ = (1 / (w : ℝ)) * ∑ t : Fin a, z t * z t := by rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hwR)]
        rw [hnorm_smul]
        have h4 := (hC c hc).2.2.2
        have hmul := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 1 / (w : ℝ))
        have hw1 : (1 / (w : ℝ)) * (w : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hwR)
        linarith
      have hy_norm : (sMin : ℝ) / (w : ℝ) ≤ ∑ i : Fin j, (y i) ^ 2 := by
        have h1 : ∑ i : Fin j, (y i) ^ 2 = (sumOf c : ℝ) / (w : ℝ) := by
          dsimp only [y, sumOf]
          push_cast
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hcsq : ((c i).natAbs : ℝ) ^ 2 = (c i : ℝ) ^ 2 := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
          rw [hcsq]; ring
        rw [h1, div_le_div_iff_of_pos_right hwR]
        exact_mod_cast hsMin_le
      have hlam2_pos : 0 < lam2 := lt_of_lt_of_le hlam1_pos hlam12
      have hcone_y : lam2 * ((sMin : ℝ) / (w : ℝ)) - 1 ≤ (lam2 - lam1) * (∑ i : Fin j, u1 i * y i) ^ 2 := by
        have hsp := hspec y
        have hmul := mul_le_mul_of_nonneg_left hy_norm (le_of_lt hlam2_pos)
        linarith
      have hdot_y := cone_dot_sq_ge_of_cert hp_pos hw_pos (by omega : 0 < 100 * w) hcert
        hlam1_pos hlam12 hμ_ge htr_ev (by rw [hdet_ev, hM_det]; exact hratio) hcone_y
      have hdot_rel : (∑ i : Fin j, u1 i * y i) ^ 2 = ((sMax : ℝ) / (w : ℝ)) * (∑ i : Fin j, u' i * (c i : ℝ)) ^ 2 := by
        have hlin : ∑ i : Fin j, u1 i * y i = Real.sqrt ((sMax : ℝ) / (w : ℝ)) * ∑ i : Fin j, u' i * (c i : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [y, u']
          have hsq_mul : Real.sqrt ((sMax : ℝ) / (w : ℝ)) * Real.sqrt ((s i : ℝ) / (sMax : ℝ)) =
              Real.sqrt ((s i : ℝ) / (w : ℝ)) := by
            rw [← Real.sqrt_mul (by positivity)]
            congr 1; field_simp [ne_of_gt hsMaxR]
          calc u1 i * ((c i : ℝ) * Real.sqrt ((s i : ℝ) / (w : ℝ)))
              = u1 i * (c i : ℝ) * (Real.sqrt ((sMax : ℝ) / (w : ℝ)) * Real.sqrt ((s i : ℝ) / (sMax : ℝ))) := by
                  rw [hsq_mul]; ring
            _ = Real.sqrt ((sMax : ℝ) / (w : ℝ)) * (u1 i * Real.sqrt ((s i : ℝ) / (sMax : ℝ)) * (c i : ℝ)) := by ring
        rw [hlin, mul_pow, Real.sq_sqrt (by positivity)]
      rw [hdot_rel] at hdot_y
      have hcast_q : ((q100 * sMax : ℕ) : ℝ) / ((100 * w : ℕ) : ℝ) =
          ((sMax : ℝ) / (w : ℝ)) * ((q100 : ℝ) / 100) := by
        push_cast; ring
      rw [hcast_q] at hdot_y
      exact le_of_mul_le_mul_left hdot_y (by positivity)
  -- Bound `C3.card ≤ wt3ConeCap j res.2.1 res.2.2.1 sMax w T p`:
  have hC3_cap : C3.card ≤ wt3ConeCap j res.2.1 res.2.2.1 sMax w T p := by
    unfold wt3ConeCap
    by_cases htriv : (res.2.1 == 0 || res.2.2.1 ≤ w) = true
    · simp only [htriv, ↓reduceIte]; exact hC3_le
    simp only [htriv, Bool.false_eq_true, ↓reduceIte]
    cases hlast : (coneWt3Table j).getLast? with
    | none => exact hC3_le
    | some pLo =>
      rcases pLo with ⟨qLo, capLo⟩
      dsimp only
      by_cases hlo : coneCertHolds j res.2.2.1 w (qLo * sMax) (100 * w) T p = true
      · simp only [hlo, ↓reduceIte]
        have hj_range : 3 ≤ j ∧ j ≤ 11 := by
          by_contra hbad
          have hnil : coneWt3Table j = [] := by
            unfold coneWt3Table
            split <;> first | rfl | omega
          rw [hnil] at hlast; simp at hlast
        obtain ⟨u', hu'_norm, hu'_cert⟩ := hcone_vec (by omega)
        have hC3_tern : ∀ c ∈ C3, ∀ i : Fin j, c i = -1 ∨ c i = 0 ∨ c i = 1 := fun c hc i => by
          have hu := (Finset.mem_filter.mp hc).2.2 i
          rcases Int.natAbs_eq (c i) with h | h <;> omega
        have hC3_wt : ∀ c ∈ C3, ∑ i : Fin j, (c i).natAbs = 3 := fun c hc => by
          have hsupp := (Finset.mem_filter.mp hc).2.1
          have heq : ∑ i : Fin j, (c i).natAbs = suppOf c := by
            dsimp only [suppOf]; rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            rcases hC3_tern c hc i with h | h | h <;> simp [h]
          omega
        suffices hscan : ∀ (l : List (ℕ × ℕ)) (cur : ℕ),
            (∀ x ∈ l, x ∈ coneWt3Table j) → C3.card ≤ cur →
            C3.card ≤ wt3ConeScan j res.2.2.1 sMax w T p l cur by
          exact hscan (coneWt3Table j) res.2.1 (fun _ h => h) hC3_le
        intro l
        induction l with
        | nil => intro cur _ hcur; exact hcur
        | cons x rest ihl =>
          intro cur hl hcur
          rcases x with ⟨q100, cap⟩
          unfold wt3ConeScan
          split_ifs with hle hcert
          · exact ihl cur (fun y hy => hl y (by simp [hy])) hcur
          · refine card_wt3_cone_le_of_table_mem hj_range.2 u' hu'_norm (hl (q100, cap) (by simp))
              C3 hC3_tern hC3_wt (fun c hc => hu'_cert res.2.2.1 q100 hcert c
                (Finset.mem_filter.mp hc).1 (hC3_min c hc))
          · exact ihl cur (fun y hy => hl y (by simp [hy])) hcur
      · simp only [hlo, Bool.false_eq_true, ↓reduceIte]; exact hC3_le
  -- Bound `C5.card ≤ wt5ConeCap j res.2.2.2.1 res.2.2.2.2.1 sMax w T p`:
  have hC5_cap : C5.card ≤ wt5ConeCap j res.2.2.2.1 res.2.2.2.2.1 sMax w T p := by
    unfold wt5ConeCap
    by_cases htriv : (res.2.2.2.1 == 0 || res.2.2.2.2.1 ≤ w || j < 5) = true
    · simp only [htriv, ↓reduceIte]; exact hC5_le
    simp only [htriv, Bool.false_eq_true, ↓reduceIte]
    have hj5 : 5 ≤ j := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at htriv; omega
    obtain ⟨u', hu'_norm, hu'_cert⟩ := hcone_vec (by omega)
    have hC5_tern : ∀ c ∈ C5, ∀ i : Fin j, c i = -1 ∨ c i = 0 ∨ c i = 1 := fun c hc i => by
      have hu := (Finset.mem_filter.mp hc).2.2 i
      rcases Int.natAbs_eq (c i) with h | h <;> omega
    have hC5_wt : ∀ c ∈ C5, l1Weight c = 5 := fun c hc => by
      have hsupp := (Finset.mem_filter.mp hc).2.1
      have heq : l1Weight c = suppOf c := by
        dsimp only [l1Weight, suppOf]; rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases hC5_tern c hc i with h | h | h <;> simp [h]
      omega
    have hC5_thresh : ∀ (q100 cap : ℕ), (q100, cap) ∈ coneWt5Thresh →
        coneCertHolds j res.2.2.2.2.1 w (q100 * sMax) (100 * w) T p = true →
        C5.card ≤ cap := fun q100 cap hmem hcert =>
      card_wt5_cone_le_of_thresh hmem hu'_norm C5 fun c hc =>
        ⟨hC5_tern c hc, hC5_wt c hc,
         hu'_cert res.2.2.2.2.1 q100 hcert c (Finset.mem_filter.mp hc).1 (hC5_min c hc)⟩
    split_ifs with h451 h501 h410
    · exact hC5_thresh 501 0 (by decide) h501
    · exact le_min hC5_le (hC5_thresh 451 2 (by decide) h451)
    · suffices hscan : ∀ (l : List (ℕ × ℕ)) (cur : ℕ),
          (∀ x ∈ l, x ∈ coneWt5Thresh) → C5.card ≤ cur →
          C5.card ≤ wt5ConeScan j res.2.2.2.2.1 sMax w T p l cur by
        exact hscan coneWt5Thresh res.2.2.2.1 (fun _ h => h) hC5_le
      intro l
      induction l with
      | nil => intro cur _ hcur; exact hcur
      | cons x rest ihl =>
        intro cur hl hcur
        rcases x with ⟨q100, cap⟩
        unfold wt5ConeScan
        split_ifs with hle hcert
        · exact ihl cur (fun y hy => hl y (by simp [hy])) hcur
        · exact hC5_thresh q100 cap (hl (q100, cap) (by simp)) hcert
        · exact ihl cur (fun y hy => hl y (by simp [hy])) hcur
    · exact hC5_le
  change C.card ≤ res.1 + wt3ConeCap j res.2.1 res.2.2.1 sMax w T p +
      wt5ConeCap j res.2.2.2.1 res.2.2.2.2.1 sMax w T p + res.2.2.2.2.2
  omega

/-! ### Self-Contained Helpers Mirroring `RelationCapsCore` Private Lemmas for `checkProfileSCCone` -/

private lemma foldl_mul_eq_prod_sc (l : List ℕ) : l.foldl (· * ·) 1 = l.prod := by
  have h1 : ∀ (xs : List ℕ) (init : ℕ), xs.foldl (· * ·) init = init * xs.prod := by
    intro xs; induction xs with
    | nil => intro init; simp
    | cons x t ih => intro init; rw [List.foldl_cons, ih, List.prod_cons, mul_assoc]
  rw [h1, one_mul]

private lemma list_prod_le_pow_sc (l : List ℕ) (M : ℕ) (hM : ∀ w ∈ l, w ≤ M) :
    l.prod ≤ M ^ l.length := by
  induction l with
  | nil => simp
  | cons w ws ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (hM w (by simp)) (ih (fun u hu => hM u (by simp [hu])))

private lemma list_sum_le_mul_sc (l : List ℕ) (M : ℕ) (hM : ∀ w ∈ l, w ≤ M) :
    l.sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons w ws ih =>
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    have hle := hM w (by simp)
    have ih' := ih (fun u hu => hM u (by simp [hu]))
    omega

private lemma normSq_eq_l1Weight_of_ternary_sc {n : ℕ} {x : Fin n → ℤ}
    (hx : ∀ i, x i = -1 ∨ x i = 0 ∨ x i = 1) :
    normSq (vecR x) = (l1Weight x : ℝ) := by
  unfold normSq dotVec l1Weight vecR
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hx i with h | h | h <;> simp [h]

private lemma ternary_eq_zero_of_l1Weight_le_two_sc {a : ℕ} {v : Fin a → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {z : Fin a → ℤ} (hz : z ∈ ternaryRels v) (hw : l1Weight z ≤ 2) : z = 0 := by
  have hbox := (mem_ternaryRels.mp hz).1
  have horth := (mem_ternaryRels.mp hz).2
  by_contra hne
  have hex : ∃ i, z i ≠ 0 := by by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hi1 : (z i).natAbs = 1 := by rcases hbox i with h | h | h <;> simp_all
  have hother : ∑ j ∈ Finset.univ.erase i, (z j).natAbs ≤ 1 := by
    have hsum := Finset.add_sum_erase Finset.univ (fun j => (z j).natAbs) (Finset.mem_univ i)
    unfold l1Weight at hw; omega
  by_cases h0 : ∑ j ∈ Finset.univ.erase i, (z j).natAbs = 0
  · have hzj : ∀ j ≠ i, z j = 0 := fun j hj => by
      have hle := Finset.single_le_sum (f := fun k => (z k).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      exact Int.natAbs_eq_zero.mp (by omega)
    have hsum1 : ∑ j : Fin a, z j * (v j : ℤ) = z i * (v i : ℤ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hz0 : ∑ j ∈ Finset.univ.erase i, z j * (v j : ℤ) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hzj j (Finset.ne_of_mem_erase hj), zero_mul]
      rw [hz0, add_zero]
    rw [hsum1] at horth
    have hvi : (v i : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (ne_of_gt (hv_pos i))
    rcases mul_eq_zero.mp horth with hz_zero | hv_zero
    · exact hi hz_zero
    · exact hvi hv_zero
  · have h1 : ∑ j ∈ Finset.univ.erase i, (z j).natAbs = 1 := by omega
    obtain ⟨j, hj, hzj_pos⟩ : ∃ j ∈ Finset.univ.erase i, 0 < (z j).natAbs := by
      by_contra hall; push Not at hall
      have : ∑ j ∈ Finset.univ.erase i, (z j).natAbs = 0 :=
        Finset.sum_eq_zero fun k hk => Nat.eq_zero_of_le_zero (by have := hall k hk; omega)
      omega
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hj1 : (z j).natAbs = 1 := by rcases hbox j with h | h | h <;> simp_all
    have hrest : ∀ k ∈ (Finset.univ.erase i).erase j, z k = 0 := fun k hk => by
      have hsum_j := Finset.add_sum_erase (Finset.univ.erase i) (fun m => (z m).natAbs) hj
      have hk_le := Finset.single_le_sum (f := fun m => (z m).natAbs) (fun _ _ => Nat.zero_le _) hk
      exact Int.natAbs_eq_zero.mp (by omega)
    have hsum2 : ∑ k : Fin a, z k * (v k : ℤ) = z i * (v i : ℤ) + z j * (v j : ℤ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj]
      have hz0 : ∑ k ∈ (Finset.univ.erase i).erase j, z k * (v k : ℤ) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hrest k hk, zero_mul]
      rw [hz0, add_zero]
    rw [hsum2] at horth
    have hvi_pos : 0 < v i := hv_pos i
    have hvj_pos : 0 < v j := hv_pos j
    have hv_ne : v i ≠ v j := fun heq => hji (hv_inj heq).symm
    rcases hbox i with hi' | hi' | hi' <;> rcases hbox j with hj' | hj' | hj' <;>
      simp [hi', hj'] at hi hj1 horth <;> omega

private lemma filter_le_length_iff_mono_sc {r : ℕ} (sFn : Fin r → ℕ)
    (hs_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → sFn k1 ≤ sFn k2) (w : ℕ) :
    let jw := ((List.ofFn sFn).filter (· ≤ w)).length
    jw ≤ r ∧ ∀ k : Fin r, k.1 < jw ↔ sFn k ≤ w := by
  classical
  let s := List.ofFn sFn
  set jw := (s.filter (· ≤ w)).length
  have hjw_le : jw ≤ r := by
    have h1 := List.length_filter_le (fun x => decide (x ≤ w)) s
    simpa [s, List.length_ofFn] using h1
  have hlen_eq : jw = (Finset.univ.filter fun k : Fin r => sFn k ≤ w).card := by
    have hs_eq : s = (List.finRange r).map sFn := by
      apply List.ext_getElem (by simp [s])
      intro i hi1 hi2; simp [s]
    dsimp only [jw]
    rw [hs_eq, List.filter_map, List.length_map]
    change ((List.finRange r).filter fun k => decide (sFn k ≤ w)).length = _
    have hnodup : ((List.finRange r).filter (fun k => decide (sFn k ≤ w))).Nodup :=
      (List.nodup_finRange r).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext k; simp
  refine ⟨hjw_le, fun k => ?_⟩
  let A := Finset.univ.filter fun m : Fin r => sFn m ≤ w
  have hA_down : ∀ m1 m2 : Fin r, m1 ≤ m2 → m2 ∈ A → m1 ∈ A := fun m1 m2 hle hm2 => by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hm2 ⊢
    exact le_trans (hs_mono m1 m2 hle) hm2
  have hk_lt_r : k.1 < r := k.2
  constructor
  · intro hk_lt
    by_contra hk_gt
    have hsub : A ⊆ Finset.univ.filter (fun m : Fin r => m.1 < k.1) := fun m hm => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hmk; push Not at hmk
      have hmem : k ∈ A := hA_down k m (Fin.mk_le_mk.mpr hmk) hm
      exact hk_gt (Finset.mem_filter.mp hmem).2
    have hcard_le : A.card ≤ k.1 := by
      have h1 : (Finset.univ.filter (fun m : Fin r => m.1 < k.1)).card = k.1 := by
        have hbij : (Finset.univ.filter (fun m : Fin r => m.1 < k.1)).card = (Finset.univ : Finset (Fin k.1)).card :=
          Finset.card_bij (fun m hm => (⟨m.1, (Finset.mem_filter.mp hm).2⟩ : Fin k.1))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
        simpa using hbij
      exact le_trans (Finset.card_le_card hsub) (le_of_eq h1)
    rw [hlen_eq] at hk_lt; dsimp only [A] at hcard_le; omega
  · intro hsk
    have hsub : Finset.univ.filter (fun m : Fin r => m.1 ≤ k.1) ⊆ A := fun m hm =>
      hA_down m k (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hm).2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk⟩)
    have hcard_ge : k.1 + 1 ≤ A.card := by
      have h1 : (Finset.univ.filter (fun m : Fin r => m.1 ≤ k.1)).card = k.1 + 1 := by
        have hbij : (Finset.univ.filter (fun m : Fin r => m.1 ≤ k.1)).card = (Finset.univ : Finset (Fin (k.1 + 1))).card :=
          Finset.card_bij (fun m hm => (⟨m.1, by have := (Finset.mem_filter.mp hm).2; omega⟩ : Fin (k.1 + 1)))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun b _ => ⟨⟨b.1, by have hb := b.2; have hk := k.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have hb := b.2; omega⟩, rfl⟩)
        simpa using hbij
      exact le_trans (le_of_eq h1.symm) (Finset.card_le_card hsub)
    rw [hlen_eq]; dsimp only [A] at hcard_ge; omega

private lemma checkProfileSCConeAux_spec (r a T dNum dDen nOdd : ℕ) :
    ∀ (rem maxW sumSf prodSf : ℕ) (acc : List ℕ),
      Odd maxW →
      checkProfileSCConeAux r a T dNum dDen nOdd rem maxW sumSf prodSf acc = true →
      ∀ pre : List ℕ,
        pre.length = rem →
        (∀ w ∈ pre, Odd w ∧ 3 ≤ w ∧ w ≤ maxW) →
        pre.Pairwise (· ≤ ·) →
        (pre ++ acc).length = r →
        sumSf = acc.sum →
        prodSf = acc.prod →
        a ≤ (pre ++ acc).sum →
        T < (pre ++ acc).prod →
        ¬ (a % 2 == 1 && 2 ≤ r && (pre ++ acc).getD (r - 2) 0 == a) →
        checkSeqProfileSCCone a T dNum dDen (pre ++ acc) = true := by
  intro rem
  induction rem with
  | zero =>
    intro maxW sumSf prodSf acc _ hchk pre hpre_len _ _ _ hsum hprod ha hT hno2
    cases pre with
    | nil =>
      unfold checkProfileSCConeAux at hchk
      rw [List.nil_append] at ha hT hno2 ⊢
      have ha' : a ≤ sumSf := by simpa [hsum] using ha
      have hT' : T < prodSf := by simpa [hprod] using hT
      have h1 : (sumSf < a || prodSf ≤ T) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hchk
      have h2 : (a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a) = false :=
        Bool.eq_false_iff.mpr hno2
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hchk
      exact hchk
    | cons _ _ => simp at hpre_len
  | succ rem ih =>
    intro maxW sumSf prodSf acc hmaxW_odd hchk pre hpre_len hpre_w hpre_pw hs_len hsum hprod ha hT hno2
    unfold checkProfileSCConeAux at hchk
    have hnot_prune : (prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      have hpre_prod : pre.prod ≤ maxW ^ (rem + 1) := by
        simpa [hpre_len] using list_prod_le_pow_sc pre maxW (fun u hu => (hpre_w u hu).2.2)
      have hpre_sum : pre.sum ≤ (rem + 1) * maxW := by
        simpa [hpre_len] using list_sum_le_mul_sc pre maxW (fun u hu => (hpre_w u hu).2.2)
      have hs_prod_eq : (pre ++ acc).prod = prodSf * pre.prod := by
        rw [List.prod_append, hprod, mul_comm]
      have hs_sum_eq : (pre ++ acc).sum = sumSf + pre.sum := by
        rw [List.sum_append, hsum, add_comm]
      constructor
      · have hle : (pre ++ acc).prod ≤ prodSf * maxW ^ (rem + 1) := by
          rw [hs_prod_eq]; exact Nat.mul_le_mul_left _ hpre_prod
        omega
      · have hle : (pre ++ acc).sum ≤ sumSf + (rem + 1) * maxW := by
          rw [hs_sum_eq]; exact Nat.add_le_add_left hpre_sum _
        omega
    simp only [hnot_prune, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at hchk
    have hpre_ne : pre ≠ [] := by intro h; rw [h] at hpre_len; simp at hpre_len
    obtain ⟨pre', w_last, hpre_cat⟩ := List.eq_nil_or_concat pre |>.resolve_left hpre_ne
    rw [List.concat_eq_append] at hpre_cat
    subst hpre_cat
    have hpre'_len : pre'.length = rem := by simp at hpre_len; exact hpre_len
    obtain ⟨hw_odd, hw_ge3, hw_le⟩ := hpre_w w_last (by simp)
    have hi_ex : ∃ i < (maxW - 1) / 2, w_last = maxW - 2 * i := by
      obtain ⟨m, rfl⟩ := hmaxW_odd
      obtain ⟨k, rfl⟩ := hw_odd
      refine ⟨m - k, ?_, ?_⟩ <;> omega
    obtain ⟨i, hi_lt, hw_eq⟩ := hi_ex
    have hchk_rec := hchk i hi_lt
    change checkProfileSCConeAux r a T dNum dDen nOdd rem (maxW - 2 * i)
      (sumSf + (maxW - 2 * i)) (prodSf * (maxW - 2 * i)) ((maxW - 2 * i) :: acc) = true at hchk_rec
    rw [← hw_eq] at hchk_rec
    have hpre'_pw : pre'.Pairwise (· ≤ ·) := (List.pairwise_append.mp hpre_pw).1
    have hpre'_le_last : ∀ u ∈ pre', u ≤ w_last := fun u hu =>
      (List.pairwise_append.mp hpre_pw).2.2 _ hu _ (by simp)
    have hpre'_w : ∀ u ∈ pre', Odd u ∧ 3 ≤ u ∧ u ≤ w_last := fun u hu => by
      have hu' := hpre_w u (by simp [hu])
      exact ⟨hu'.1, hu'.2.1, hpre'_le_last u hu⟩
    have hrec := ih w_last (sumSf + w_last) (prodSf * w_last) (w_last :: acc) hw_odd hchk_rec pre'
      hpre'_len hpre'_w hpre'_pw (by simpa [List.append_assoc] using hs_len)
      (by rw [List.sum_cons, hsum, add_comm]) (by rw [List.prod_cons, hprod, mul_comm])
      (by simpa [List.append_assoc] using ha) (by simpa [List.append_assoc] using hT)
      (by simpa [List.append_assoc] using hno2)
    simpa [List.append_assoc] using hrec

private lemma odd_ternary_prefix_le_two_pow_sc {a r : ℕ} {v : Fin a → ℕ}
    {h : Fin r → Fin a → ℤ}
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_orth : ∀ k : Fin r, ∑ i : Fin a, h k i * (v i : ℤ) = 0)
    (S : Finset (Fin a → ℤ))
    (hS_odd : ∀ x ∈ S, x ∈ ternaryRels v ∧ Odd (l1Weight x))
    (hS_uniq : ∀ x ∈ S, ∀ y ∈ S, suppVec x = suppVec y → x = y ∨ x = -y)
    (j : ℕ) (hj1 : 1 ≤ j) (hjr : j ≤ r)
    (hS_span : ∀ x ∈ S, vecQ x ∈ Submodule.span ℚ
      (Set.range fun k : Fin j => vecQ (h ⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩))) :
    S.card ≤ 2 ^ j := by
  let hjf : Fin j → Fin a → ℤ := fun k => h ⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩
  have hjf_li : LinearIndependent ℚ (fun k => vecQ (hjf k)) :=
    hh_li.comp (fun k : Fin j => (⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩ : Fin r))
      (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
  exact odd_ternary_in_span_card_le_two_pow hj1 (v := v) (h := hjf)
    hjf_li (fun k => hh_orth ⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩) S hS_odd hS_span hS_uniq

private lemma foldl_max_ge_mem_sc {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hge : ∀ (xs : List ℕ) (z : ℕ), z ≤ xs.foldl max z := by
        intro xs; induction xs with
        | nil => intro z; exact le_rfl
        | cons a as iha => intro z; rw [List.foldl_cons]; exact le_trans (le_max_left z a) (iha _)
      exact le_trans (le_max_right init x) (hge ys _)
    · exact ih hmem

private lemma hyperplane_div_mono_sc {b0 b1 c1 c2 q : ℕ}
    (hb : b1 ≤ b0) (hc2 : 1 ≤ c2) (hc12 : c2 ≤ c1)
    (hq : q * 2 ^ (c1 - 1) + (2 ^ (c1 - 1) - 1) * b0 ≤ (2 ^ c1 - 1) * b1) :
    q * 2 ^ (c2 - 1) + (2 ^ (c2 - 1) - 1) * b0 ≤ (2 ^ c2 - 1) * b1 := by
  set m := 2 ^ (c1 - c2)
  have hm1 : 1 ≤ m := Nat.one_le_pow _ 2 (by omega)
  have hp1 : 2 ^ (c1 - 1) = m * 2 ^ (c2 - 1) := by
    dsimp only [m]; rw [← pow_add]; congr 1; omega
  have hp2 : 2 ^ c1 = 2 * 2 ^ (c1 - 1) := by
    conv_lhs => rw [show c1 = (c1 - 1) + 1 by omega, pow_succ, mul_comm]
  have hp2' : 2 ^ c2 = 2 * 2 ^ (c2 - 1) := by
    conv_lhs => rw [show c2 = (c2 - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hp2] at hq
  rw [hp2']
  have hp_pos1 : 1 ≤ 2 ^ (c1 - 1) := Nat.one_le_pow _ 2 (by omega)
  have hp_pos2 : 1 ≤ 2 ^ (c2 - 1) := Nat.one_le_pow _ 2 (by omega)
  zify [hp_pos1, hp_pos2, show 1 ≤ 2 * 2 ^ (c1 - 1) by omega, show 1 ≤ 2 * 2 ^ (c2 - 1) by omega] at hq ⊢
  have hp1z : (2 : ℤ) ^ (c1 - 1) = (m : ℤ) * (2 : ℤ) ^ (c2 - 1) := by exact_mod_cast hp1
  rw [hp1z] at hq
  have hbz : (b1 : ℤ) ≤ (b0 : ℤ) := by exact_mod_cast hb
  have hm1z : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm1
  have hd : (m : ℤ) * ((q : ℤ) * (2 : ℤ) ^ (c2 - 1) + (2 : ℤ) ^ (c2 - 1) * (b0 : ℤ) -
      2 * (2 : ℤ) ^ (c2 - 1) * (b1 : ℤ)) ≤ (b0 : ℤ) - (b1 : ℤ) := by linarith
  by_cases hneg : (q : ℤ) * (2 : ℤ) ^ (c2 - 1) + (2 : ℤ) ^ (c2 - 1) * (b0 : ℤ) -
      2 * (2 : ℤ) ^ (c2 - 1) * (b1 : ℤ) ≤ 0
  · linarith
  · push Not at hneg
    have h1 : (q : ℤ) * (2 : ℤ) ^ (c2 - 1) + (2 : ℤ) ^ (c2 - 1) * (b0 : ℤ) -
        2 * (2 : ℤ) ^ (c2 - 1) * (b1 : ℤ) ≤
        (m : ℤ) * ((q : ℤ) * (2 : ℤ) ^ (c2 - 1) + (2 : ℤ) ^ (c2 - 1) * (b0 : ℤ) -
          2 * (2 : ℤ) ^ (c2 - 1) * (b1 : ℤ)) := by nlinarith
    linarith

private lemma hyperplaneCapFromB01_mono_sc {b0 b1 c1 c2 : ℕ} (hb : b1 ≤ b0) (hle : c2 ≤ c1) :
    hyperplaneCapFromB01 c1 b0 b1 ≤ hyperplaneCapFromB01 c2 b0 b1 := by
  unfold hyperplaneCapFromB01
  by_cases hc2 : c2 = 0
  · subst hc2
    by_cases hc1 : c1 = 0
    · subst hc1; simp
    · simp only [beq_self_eq_true, ↓reduceIte, hc1, beq_iff_eq]
      exact le_trans (min_le_left _ _) hb
  · have hc1 : c1 ≠ 0 := by omega
    simp only [hc1, hc2, beq_iff_eq, ↓reduceIte]
    refine le_min (min_le_left _ _) ?_
    set d1 := min c1 20
    set d2 := min c2 20
    have hd2 : 1 ≤ d2 := by omega
    have hd12 : d2 ≤ d1 := by omega
    set q := ((2 ^ d1 - 1) * b1 - (2 ^ (d1 - 1) - 1) * b0) / 2 ^ (d1 - 1)
    by_cases hsub : (2 ^ (d1 - 1) - 1) * b0 ≤ (2 ^ d1 - 1) * b1
    · have hq_mul : q * 2 ^ (d1 - 1) ≤ (2 ^ d1 - 1) * b1 - (2 ^ (d1 - 1) - 1) * b0 :=
        Nat.div_mul_le_self ((2 ^ d1 - 1) * b1 - (2 ^ (d1 - 1) - 1) * b0) (2 ^ (d1 - 1))
      have hq_ineq : q * 2 ^ (d1 - 1) + (2 ^ (d1 - 1) - 1) * b0 ≤ (2 ^ d1 - 1) * b1 := by omega
      have hq2 := hyperplane_div_mono_sc hb hd2 hd12 hq_ineq
      have hq2' : q * 2 ^ (d2 - 1) ≤ (2 ^ d2 - 1) * b1 - (2 ^ (d2 - 1) - 1) * b0 := by omega
      have hdiv := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (by positivity : 2 ^ (d2 - 1) ≠ 0))).mpr hq2'
      exact le_trans (min_le_right _ _) hdiv
    · have hq0 : q = 0 := by
        dsimp only [q]
        have hzero : (2 ^ d1 - 1) * b1 - (2 ^ (d1 - 1) - 1) * b0 = 0 := by omega
        rw [hzero]; simp
      exact le_trans (min_le_right _ _) (by rw [hq0]; exact Nat.zero_le _)

private lemma card_powersetCard_even_inter_sc {a u : ℕ} (T : Finset (Fin a)) :
    ((Finset.univ : Finset (Fin a)).powersetCard u |>.filter
      fun S => Even (S ∩ T).card).card = codim1Sum a u T.card := by
  classical
  set k := T.card
  let A := ((Finset.univ : Finset (Fin a)).powersetCard u).filter fun S => Even (S ∩ T).card
  let fib : ℕ → Finset (Finset (Fin a)) := fun i =>
    A.filter fun S => (S ∩ T).card = 2 * i
  have hpart : A = (Finset.range (min k u / 2 + 1)).biUnion fib := by
    ext S; simp only [A, fib, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hSu, hEv⟩
      obtain ⟨m, hm⟩ := hEv
      have hle_k : (S ∩ T).card ≤ k := Finset.card_le_card Finset.inter_subset_right
      have hle_u : (S ∩ T).card ≤ u := hSu ▸ Finset.card_le_card Finset.inter_subset_left
      refine ⟨m, by omega, ⟨hSu, ⟨m, hm⟩⟩, by omega⟩
    · rintro ⟨_, _, ⟨hSu, hEv⟩, _⟩; exact ⟨hSu, hEv⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (min k u / 2 + 1) : Set ℕ) fib := by
    intro i _ j _ hij; change Disjoint (fib i) (fib j)
    rw [Finset.disjoint_left]; intro S h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  have hfib_card : ∀ i ∈ Finset.range (min k u / 2 + 1),
      (fib i).card = Nat.choose k (2 * i) * Nat.choose (a - k) (u - 2 * i) := by
    intro i hi
    have hi_le : 2 * i ≤ u := by have := Finset.mem_range.mp hi; omega
    let B := T.powersetCard (2 * i) ×ˢ (Finset.univ \ T).powersetCard (u - 2 * i)
    have hcardB : B.card = Nat.choose k (2 * i) * Nat.choose (a - k) (u - 2 * i) := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
      have hc : (Finset.univ \ T).card = a - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]
      rw [hc]
    rw [← hcardB]
    have hsplit_union : ∀ S : Finset (Fin a), (S ∩ T) ∪ (S \ T) = S := fun S => by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    refine Finset.card_bij (fun S _ => (S ∩ T, S \ T)) ?_ ?_ ?_
    · intro S hS
      have hSA := (Finset.mem_filter.mp hS).1
      have hSt := (Finset.mem_filter.mp hS).2
      have hSu := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSA).1).2
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_right, hSt⟩, ⟨fun x hx => by
        rw [Finset.mem_sdiff] at hx ⊢; exact ⟨Finset.mem_univ x, hx.2⟩, ?_⟩⟩
      have hdisjST : Disjoint (S ∩ T) (S \ T) := Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hsum := Finset.card_union_of_disjoint hdisjST
      rw [hsplit_union S, hSu, hSt] at hsum; dsimp only; omega
    · intro S1 _ S2 _ heq
      have h1 : S1 ∩ T = S2 ∩ T := congrArg Prod.fst heq
      have h2 : S1 \ T = S2 \ T := congrArg Prod.snd heq
      rw [← hsplit_union S1, ← hsplit_union S2, h1, h2]
    · rintro ⟨P, Q⟩ hPQ
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hPQ
      rcases hPQ with ⟨⟨hPT, hPcard⟩, ⟨hQT, hQcard⟩⟩
      have hdisjPQ : Disjoint P Q := Finset.disjoint_left.mpr fun x hxP hxQ =>
        (Finset.mem_sdiff.mp (hQT hxQ)).2 (hPT hxP)
      have hint : (P ∪ Q) ∩ T = P := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxP | hxQ, hxT⟩
          · exact hxP
          · exact absurd hxT (Finset.mem_sdiff.mp (hQT hxQ)).2
        · intro hxP; exact ⟨Or.inl hxP, hPT hxP⟩
      have hsdiff : (P ∪ Q) \ T = Q := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxP | hxQ, hxT⟩
          · exact absurd (hPT hxP) hxT
          · exact hxQ
        · intro hxQ; exact ⟨Or.inr hxQ, (Finset.mem_sdiff.mp (hQT hxQ)).2⟩
      refine ⟨P ∪ Q, ?_, Prod.ext hint hsdiff⟩
      simp only [fib, A, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisjPQ, hPcard, hQcard]; omega
      · rw [hint, hPcard]; exact ⟨i, by omega⟩
      · rw [hint, hPcard]
  change A.card = codim1Sum a u k
  rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib_card]
  unfold codim1Sum
  induction (min k u / 2 + 1) with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

private lemma card_supps_le_hyperplaneOddWtCap_sc {a r j u : ℕ} {v : Fin a → ℕ}
    {h : Fin r → Fin a → ℤ}
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_orth : ∀ k : Fin r, ∑ i : Fin a, h k i * (v i : ℤ) = 0)
    (hj1 : 1 ≤ j) (hjr : j ≤ r) (hja : j ≤ a) (hu_odd : Odd u)
    (Ku : Finset (Fin a → ℤ))
    (hKu_ter : ∀ x ∈ Ku, x ∈ ternaryRels v ∧ l1Weight x = u)
    (hKu_span : ∀ x ∈ Ku, vecQ x ∈ Submodule.span ℚ
      (Set.range fun k : Fin j => vecQ (h ⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩))) :
    (Ku.image supp).card ≤ hyperplaneOddWtCap a (a - j) u := by
  classical
  set supps := Ku.image supp
  set b0 := Nat.choose a u
  set b1 := min (maxWtCodim1 a u) b0
  have hsupps_sub : supps ⊆ (Finset.univ : Finset (Fin a)).powersetCard u := by
    intro S hS; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hKu_ter x hx).1).1)]
    exact (hKu_ter x hx).2
  have hsupps_le_b0 : supps.card ≤ b0 := by simpa [b0] using Finset.card_le_card hsupps_sub
  by_cases hcod0 : a - j = 0
  · unfold hyperplaneOddWtCap hyperplaneCapFromB01; simp [hcod0]; exact hsupps_le_b0
  by_cases hemp : supps = ∅
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  have hne : supps.Nonempty := Finset.ne_empty_iff_nonempty.mp hemp
  obtain ⟨S0, hS0⟩ := hne
  obtain ⟨x0, hx0, _⟩ := Finset.mem_image.mp hS0
  have hua : u ≤ a := by
    have := (Finset.mem_powersetCard.mp (hsupps_sub hS0)).2
    have hle := Finset.card_le_card (Finset.subset_univ S0)
    simpa [this] using hle
  let hjf : Fin j → Fin a → ℤ := fun k => h ⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩
  have hjf_li : LinearIndependent ℚ (fun k => vecQ (hjf k)) :=
    hh_li.comp (fun k : Fin j => (⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩ : Fin r))
      (fun a1 b1 hab => Fin.ext (by simpa using congrArg Fin.val hab))
  obtain ⟨b, _, _, _, _, _, _, hsat, _, _⟩ := exists_saturated_basis_with_index hja hjf_li
    (fun k => hh_orth ⟨k.1, Nat.lt_of_lt_of_le k.2 hjr⟩)
  let L : (Fin a → ZMod 2) →ₗ[ZMod 2] (Fin j → ZMod 2) :=
    { toFun := fun w k => ∑ i : Fin a, w i * (b k i : ZMod 2)
      map_add' := fun w1 w2 => by ext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  let Kperp : Submodule (ZMod 2) (Fin a → ZMod 2) := LinearMap.ker L
  set C := Module.finrank (ZMod 2) Kperp
  have hC_ge : a - j ≤ C := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank (ZMod 2) (Fin a → ZMod 2) = a := by simp
    have hrng : Module.finrank (ZMod 2) (LinearMap.range L) ≤ j := by
      have h1 := Submodule.finrank_le (LinearMap.range L); simpa using h1
    have hker : Module.finrank (ZMod 2) (LinearMap.ker L) = C := rfl
    omega
  have hC_pos : 1 ≤ C := by omega
  let U : Finset (Fin a → ZMod 2) := Finset.univ.filter fun w => w ∈ Kperp
  have hU_card : U.card = 2 ^ C := by
    have h1 : U.card = Fintype.card Kperp := by rw [Fintype.card_subtype]
    rw [h1, Module.card_eq_pow_finrank (K := ZMod 2) (V := Kperp)]; simp [C]
  have h0_mem_U : (0 : Fin a → ZMod 2) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Kperp.zero_mem⟩
  have hU_erase_card : (U.erase 0).card = 2 ^ C - 1 := by rw [Finset.card_erase_of_mem h0_mem_U, hU_card]
  have horth_supp : ∀ x ∈ Ku, ∀ w ∈ U, ∑ i ∈ supp x, w i = 0 := by
    intro x hx w hw
    have hwK : w ∈ Kperp := (Finset.mem_filter.mp hw).2
    obtain ⟨c, hc⟩ := hsat x (hKu_span x hx)
    have hsum1 : ∑ i ∈ supp x, w i = ∑ i : Fin a, w i * (x i : ZMod 2) := by
      unfold supp; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases (mem_ternaryRels.mp (hKu_ter x hx).1).1 i with h1 | h1 | h1 <;> simp [h1]
    rw [hsum1]
    have hsum2 : ∑ i : Fin a, w i * (x i : ZMod 2) =
        ∑ k : Fin j, (c k : ZMod 2) * (∑ i : Fin a, w i * (b k i : ZMod 2)) := by
      have hxi : ∀ i : Fin a, (x i : ZMod 2) = ∑ k : Fin j, (c k : ZMod 2) * (b k i : ZMod 2) := fun i => by
        have h1 := congrFun hc i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
        rw [h1]; push_cast; rfl
      calc ∑ i : Fin a, w i * (x i : ZMod 2)
          = ∑ i : Fin a, ∑ k : Fin j, (c k : ZMod 2) * (w i * (b k i : ZMod 2)) :=
            Finset.sum_congr rfl fun i _ => by rw [hxi i, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin j, ∑ i : Fin a, (c k : ZMod 2) * (w i * (b k i : ZMod 2)) := Finset.sum_comm
        _ = ∑ k : Fin j, (c k : ZMod 2) * (∑ i : Fin a, w i * (b k i : ZMod 2)) :=
            Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    rw [hsum2]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk0 : L w k = 0 := congrFun (LinearMap.mem_ker.mp hwK) k
    change (c k : ZMod 2) * L w k = 0; rw [hk0, mul_zero]
  have h1_not_U : (fun _ : Fin a => (1 : ZMod 2)) ∉ U := by
    intro h1U
    have h0 := horth_supp x0 hx0 (fun _ => 1) h1U
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h0
    have hcard0 : (supp x0).card = u := by
      rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hKu_ter x0 hx0).1).1)]
      exact (hKu_ter x0 hx0).2
    rw [hcard0] at h0; obtain ⟨m, rfl⟩ := hu_odd; push_cast at h0
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add] at h0; exact one_ne_zero h0
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hadd2 : ∀ z : ZMod 2, z + z = 0 := by decide
  let AllU := (Finset.univ : Finset (Fin a)).powersetCard u
  have hH_le_b1 : ∀ w ∈ U.erase 0, (AllU.filter fun S => ∑ i ∈ S, w i = 0).card ≤ b1 := by
    intro w hw
    have hwU := (Finset.mem_erase.mp hw).2
    have hw0 := (Finset.mem_erase.mp hw).1
    have hw1 : w ≠ fun _ => 1 := fun heq => h1_not_U (heq ▸ hwU)
    let Tw := Finset.univ.filter fun i : Fin a => w i ≠ 0
    have hk_pos : 1 ≤ Tw.card := by
      have hex : ∃ i, w i ≠ 0 := by by_contra hno; push Not at hno; exact hw0 (funext hno)
      obtain ⟨i, hi⟩ := hex
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hk_lt : Tw.card < a := by
      have hex : ∃ i, w i = 0 := by
        by_contra hno; push Not at hno
        apply hw1; funext i
        rcases hz2 (w i) with h0 | h1
        · exact absurd h0 (hno i)
        · exact h1
      obtain ⟨i, hi⟩ := hex
      have hss : Tw ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun heq => by
          have hmem : i ∈ Tw := heq.symm ▸ Finset.mem_univ i
          exact (Finset.mem_filter.mp hmem).2 hi⟩
      simpa using Finset.card_lt_card hss
    have heq_fil : (AllU.filter fun S => ∑ i ∈ S, w i = 0) =
        AllU.filter fun S => Even (S ∩ Tw).card := by
      ext S; simp only [Finset.mem_filter]
      have hsum_eq : ∑ i ∈ S, w i = ((S ∩ Tw).card : ZMod 2) := by
        have h1 : ∑ i ∈ S, w i = ∑ i ∈ S ∩ Tw, (1 : ZMod 2) := by
          rw [← Finset.sum_subset Finset.inter_subset_left]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hwi := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
            rcases hz2 (w i) with h0 | h1
            · exact absurd h0 hwi
            · exact h1
          · intro i hi hnot; by_contra hne0
            exact hnot (Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩⟩)
        rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      constructor <;> rintro ⟨hS, hcond⟩ <;> refine ⟨hS, ?_⟩
      · rw [hsum_eq, ZMod.natCast_eq_zero_iff] at hcond; exact even_iff_two_dvd.mpr hcond
      · rw [hsum_eq, ZMod.natCast_eq_zero_iff]; exact even_iff_two_dvd.mp hcond
    refine le_min ?_ (by simpa [AllU, b0] using Finset.card_le_card (Finset.filter_subset _ AllU))
    rw [heq_fil, card_powersetCard_even_inter_sc Tw]
    unfold maxWtCodim1
    have hcond_f : (a ≤ 1 || u > a) = false := by
      simp [decide_eq_false (by omega : ¬ a ≤ 1), decide_eq_false (by omega : ¬ u > a)]
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
    have hmem : codim1Sum a u Tw.card ∈ ((List.range (a - 1)).map fun i => codim1Sum a u (i + 1)) := by
      rw [List.mem_map]; exact ⟨Tw.card - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩
    exact foldl_max_ge_mem_sc hmem
  have hsupps_le_b1 : supps.card ≤ b1 := by
    have hUne : (U.erase 0).Nonempty := Finset.card_pos.mp (by
      rw [hU_erase_card]; have : 2 ≤ 2 ^ C := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hC_pos); omega)
    obtain ⟨w, hw⟩ := hUne
    have hsub : supps ⊆ AllU.filter fun S => ∑ i ∈ S, w i = 0 := fun S hS => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_filter.mpr ⟨hsupps_sub hS, horth_supp x hx w (Finset.mem_erase.mp hw).2⟩
    exact le_trans (Finset.card_le_card hsub) (hH_le_b1 w hw)
  let P := ((U.erase 0) ×ˢ AllU).filter fun p => ∑ i ∈ p.2, p.1 i = 0
  have hP_upper : P.card ≤ (2 ^ C - 1) * b1 := by
    have h1 : P.card = ∑ w ∈ U.erase 0, (AllU.filter fun S => ∑ i ∈ S, w i = 0).card := by
      have hbi : P = (U.erase 0).biUnion fun w => (AllU.filter fun S => ∑ i ∈ S, w i = 0).image (fun S => (w, S)) := by
        ext ⟨w, S⟩; simp [P]; tauto
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun w _ => Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.snd h
      · intro w1 _ w2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (congrArg Prod.fst heq).symm
    rw [h1]
    calc ∑ w ∈ U.erase 0, (AllU.filter fun S => ∑ i ∈ S, w i = 0).card
        ≤ ∑ _w ∈ U.erase 0, b1 := Finset.sum_le_sum hH_le_b1
      _ = (2 ^ C - 1) * b1 := by rw [Finset.sum_const, smul_eq_mul, hU_erase_card]
  have hP_lower : supps.card * 2 ^ (C - 1) + (2 ^ (C - 1) - 1) * b0 ≤ P.card := by
    have h1 : P.card = ∑ S ∈ AllU, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card := by
      have hbi : P = AllU.biUnion fun S => ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).image (fun w => (w, S)) := by
        ext ⟨w, S⟩; simp [P]; tauto
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun S _ => Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h
      · intro S1 _ S2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (congrArg Prod.snd heq).symm
    have hfib_in : ∀ S ∈ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card = 2 ^ C - 1 := by
      intro S hS; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
      rw [Finset.filter_true_of_mem fun w hw => horth_supp x hx w (Finset.mem_erase.mp hw).2, hU_erase_card]
    have hfib_any : ∀ S ∈ AllU, 2 ^ (C - 1) - 1 ≤ ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card := by
      intro S _
      by_cases hall : ∀ w ∈ U, ∑ i ∈ S, w i = 0
      · rw [Finset.filter_true_of_mem fun w hw => hall w (Finset.mem_erase.mp hw).2, hU_erase_card]
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : C - 1 ≤ C); omega
      · push Not at hall; obtain ⟨w0, hw0U, hw0ne⟩ := hall
        have hw0_1 : ∑ i ∈ S, w0 i = 1 := by rcases hz2 (∑ i ∈ S, w0 i) with h | h; exact absurd h hw0ne; exact h
        let U0 := U.filter fun w => ∑ i ∈ S, w i = 0
        let U1 := U.filter fun w => ∑ i ∈ S, w i = 1
        have hdisj01 : Disjoint U0 U1 := Finset.disjoint_left.mpr fun w h1 h2 => by
          have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
          rw [e1] at e2; exact zero_ne_one e2
        have hunion01 : U0 ∪ U1 = U := by
          ext w; simp only [U0, U1, Finset.mem_union, Finset.mem_filter]; constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; rcases hz2 (∑ i ∈ S, w i) with hs | hs; exact Or.inl ⟨h, hs⟩; exact Or.inr ⟨h, hs⟩
        have hcard_eq : U0.card = U1.card := by
          refine Finset.card_bij (fun w _ => w + w0) ?_ ?_ ?_
          · intro w hw
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Kperp.add_mem (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2 (Finset.mem_filter.mp hw0U).2⟩, ?_⟩
            simp only [Pi.add_apply, Finset.sum_add_distrib, (Finset.mem_filter.mp hw).2, hw0_1, zero_add]
          · intro w1 _ w2 _ heq; exact add_right_cancel heq
          · intro w hw
            refine ⟨w + w0, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Kperp.add_mem (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2 (Finset.mem_filter.mp hw0U).2⟩, ?_⟩, ?_⟩
            · simp only [Pi.add_apply, Finset.sum_add_distrib, (Finset.mem_filter.mp hw).2, hw0_1]; decide
            · funext i; simp only [Pi.add_apply]; rw [add_assoc, hadd2 (w0 i), add_zero]
        have hU0_card : U0.card = 2 ^ (C - 1) := by
          have hsum := Finset.card_union_of_disjoint hdisj01
          rw [hunion01, hU_card, hcard_eq] at hsum
          have hp2 : 2 ^ C = 2 * 2 ^ (C - 1) := by conv_lhs => rw [show C = (C - 1) + 1 by omega, pow_succ, mul_comm]
          omega
        have h0_U0 : (0 : Fin a → ZMod 2) ∈ U0 := Finset.mem_filter.mpr ⟨h0_mem_U, by simp⟩
        have heq_er : (U.erase 0).filter (fun w => ∑ i ∈ S, w i = 0) = U0.erase 0 := by
          ext w; simp only [U0, Finset.mem_filter, Finset.mem_erase]; tauto
        rw [heq_er, Finset.card_erase_of_mem h0_U0, hU0_card]
    rw [h1]
    have hsplitA : AllU = supps ∪ (AllU \ supps) := (Finset.union_sdiff_of_subset hsupps_sub).symm
    have hsum_split : ∑ S ∈ AllU, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card =
        (∑ S ∈ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card) +
        (∑ S ∈ AllU \ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card) := by
      conv_lhs => rw [hsplitA]
      exact Finset.sum_union Finset.disjoint_sdiff
    rw [hsum_split]
    have hAllU_card : AllU.card = b0 := by
      dsimp only [AllU, b0]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hsdiff_card : (AllU \ supps).card = b0 - supps.card := by
      rw [Finset.card_sdiff_of_subset hsupps_sub, hAllU_card]
    have hsum1 : ∑ S ∈ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card =
        supps.card * (2 ^ C - 1) := by rw [Finset.sum_congr rfl hfib_in, Finset.sum_const, smul_eq_mul]
    have hsum2 : (b0 - supps.card) * (2 ^ (C - 1) - 1) ≤
        ∑ S ∈ AllU \ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card := by
      calc (b0 - supps.card) * (2 ^ (C - 1) - 1)
          = ∑ _S ∈ AllU \ supps, (2 ^ (C - 1) - 1) := by rw [Finset.sum_const, smul_eq_mul, hsdiff_card]
        _ ≤ ∑ S ∈ AllU \ supps, ((U.erase 0).filter fun w => ∑ i ∈ S, w i = 0).card :=
            Finset.sum_le_sum fun S hS => hfib_any S (Finset.mem_sdiff.mp hS).1
    have hp2 : 2 ^ C = 2 * 2 ^ (C - 1) := by conv_lhs => rw [show C = (C - 1) + 1 by omega, pow_succ, mul_comm]
    have hp_pos : 1 ≤ 2 ^ (C - 1) := Nat.one_le_pow _ 2 (by omega)
    have hstep : supps.card * 2 ^ (C - 1) + (2 ^ (C - 1) - 1) * b0 =
        supps.card * (2 ^ C - 1) + (b0 - supps.card) * (2 ^ (C - 1) - 1) := by
      rw [hp2]; zify [hsupps_le_b0, hp_pos, show 1 ≤ 2 * 2 ^ (C - 1) by omega]; ring
    omega
  have hmain : supps.card * 2 ^ (C - 1) + (2 ^ (C - 1) - 1) * b0 ≤ (2 ^ C - 1) * b1 :=
    le_trans hP_lower hP_upper
  unfold hyperplaneOddWtCap hyperplaneCapFromB01
  simp only [hcod0, beq_iff_eq, ↓reduceIte]
  refine le_min hsupps_le_b1 ?_
  set c := min (a - j) 20
  have hred := hyperplane_div_mono_sc (min_le_right _ _ : b1 ≤ b0) (by omega : 1 ≤ c) (by omega : c ≤ C) hmain
  have hred' : supps.card * 2 ^ (c - 1) ≤ (2 ^ c - 1) * b1 - (2 ^ (c - 1) - 1) * b0 :=
    Nat.le_sub_of_add_le hred
  exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (by positivity : 2 ^ (c - 1) ≠ 0))).mpr hred'

private lemma card_K_le_cumKBound_sc {a r : ℕ} {v : Fin a → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (K : Finset (Fin a → ℤ))
    (hK_sub : K ⊆ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hK_uniq : ∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → x = y ∨ x = -y)
    (w : ℕ) :
    (K.filter fun x => l1Weight x ≤ w).card ≤
      cumKBound a (List.ofFn fun k => l1Weight (h k)) w := by
  classical
  let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
  let sFn : Fin r → ℕ := fun k => l1Weight (h k)
  let s : List ℕ := List.ofFn sFn
  have hh_orth : ∀ k : Fin r, ∑ i : Fin a, h k i * (v i : ℤ) = 0 :=
    fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).2
  have hO_ge3 : ∀ x ∈ O, 3 ≤ l1Weight x := fun x hx => by
    by_contra hlt
    have h0 := ternary_eq_zero_of_l1Weight_le_two_sc hv_pos hv_inj (Finset.mem_filter.mp hx).1 (by omega)
    have ho := (Finset.mem_filter.mp hx).2; rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
  have hprefix_span : ∀ u (x : Fin a → ℤ), x ∈ O → l1Weight x ≤ u →
      ∀ (ju : ℕ) (hju_eq : ju = ((List.ofFn sFn).filter (· ≤ u)).length) (hju_le : ju ≤ r),
        vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin ju =>
          vecQ (h ⟨k.1, Nat.lt_of_lt_of_le k.2 hju_le⟩)) := by
    intro u x hxO hxu ju hju_eq hju_le
    obtain ⟨_, hju_iff⟩ := filter_le_length_iff_mono_sc sFn hh_mono u
    by_cases hju_r : ju = r
    · have hsp := hh_span x hxO
      rw [Submodule.mem_span_range_iff_exists_fun] at hsp ⊢
      obtain ⟨c, hc⟩ := hsp
      refine ⟨fun k => c ⟨k.1, by omega⟩, ?_⟩
      rw [← hc]
      refine Finset.sum_bij (fun k _ => (⟨k.1, Nat.lt_of_lt_of_le k.2 hju_le⟩ : Fin r))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    · have hju_lt : ju < r := by omega
      by_contra hnmem
      have hgre := hh_greedy ⟨ju, hju_lt⟩ x hxO (by intro hmem; apply hnmem; simpa using hmem)
      have hnot_lt : ¬ (⟨ju, hju_lt⟩ : Fin r).1 < ju := by simp
      have hgt : u < sFn ⟨ju, hju_lt⟩ := by
        by_contra hle
        have hlt := (hju_iff ⟨ju, hju_lt⟩).mpr (by omega)
        rw [← hju_eq] at hlt; exact hnot_lt hlt
      change sFn ⟨ju, hju_lt⟩ ≤ l1Weight x at hgre; omega
  have hK_empty_of_zero : ∀ u, (s.filter (· ≤ u)).length = 0 →
      (K.filter fun x => l1Weight x ≤ u) = ∅ := by
    intro u hu0; rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
    have hxO := hK_sub (Finset.mem_filter.mp hx).1
    have hsp := hprefix_span u x hxO (Finset.mem_filter.mp hx).2 0 hu0.symm (Nat.zero_le r)
    rw [Submodule.mem_span_range_iff_exists_fun] at hsp; obtain ⟨c, hc⟩ := hsp
    have hx0' : x = 0 := funext fun i => Int.cast_eq_zero.mp (congrFun (by rw [← hc]; simp : vecQ x = 0) i)
    have hge3 := hO_ge3 x hxO; rw [hx0'] at hge3; simp [l1Weight] at hge3
  unfold cumKBound
  set jw := (s.filter (· ≤ w)).length with hjw_eq
  have hjw_le : jw ≤ r := (filter_le_length_iff_mono_sc sFn hh_mono w).1
  dsimp only
  by_cases hj0 : jw = 0
  · change (K.filter fun x => l1Weight x ≤ w).card ≤ if jw == 0 then 0 else _
    simp only [hj0, beq_self_eq_true, ↓reduceIte]
    rw [hK_empty_of_zero w hj0, Finset.card_empty]
  change (K.filter fun x => l1Weight x ≤ w).card ≤ if jw == 0 then 0 else _
  simp only [hj0, beq_iff_eq, ↓reduceIte]
  have hjw_pos : 1 ≤ jw := Nat.pos_of_ne_zero hj0
  let Kw := K.filter fun x => l1Weight x ≤ w
  have hle_2pow : Kw.card ≤ 2 ^ jw :=
    odd_ternary_prefix_le_two_pow_sc hh_li hh_orth Kw
      (fun x hx => let hxO := hK_sub (Finset.mem_filter.mp hx).1; ⟨(Finset.mem_filter.mp hxO).1, (Finset.mem_filter.mp hxO).2⟩)
      (fun x hx y hy => hK_uniq x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
      jw hjw_pos hjw_le
      (fun x hx => hprefix_span w x (hK_sub (Finset.mem_filter.mp hx).1) (Finset.mem_filter.mp hx).2 jw hjw_eq hjw_le)
  let ws := (List.range ((w - 1) / 2)).map (fun i => 2 * i + 3)
  have hfold_add : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
      l.foldl (fun acc u => acc + f u) init = init + (l.map f).sum := by
    intro l f; induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
  let layerFn : ℕ → ℕ := fun u =>
    let ju := (s.filter (· ≤ u)).length
    if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)
  have hfold_eq : ws.foldl (fun acc u =>
      let ju := (s.filter (· ≤ u)).length
      if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) 0 =
      (ws.map layerFn).sum := by
    have heq_f : (fun acc u =>
        let ju := (s.filter (· ≤ u)).length
        if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) =
        (fun acc u => acc + layerFn u) := by
      funext acc u; dsimp only [layerFn]; split_ifs <;> omega
    rw [heq_f, hfold_add, zero_add]
  have hlayer_bd : ∀ i ∈ Finset.range ((w - 1) / 2),
      (K.filter fun x => l1Weight x = 2 * i + 3).card ≤ layerFn (2 * i + 3) := by
    intro i _
    let u := 2 * i + 3
    let Ku := K.filter fun x => l1Weight x = u
    set ju := (s.filter (· ≤ u)).length with hju_eq
    change Ku.card ≤ if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)
    by_cases hju0 : ju = 0
    · simp only [hju0, beq_self_eq_true, ↓reduceIte]
      have hemp : Ku = ∅ := by
        have hsub : Ku ⊆ K.filter (fun x => l1Weight x ≤ u) := fun x hx =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, le_of_eq (Finset.mem_filter.mp hx).2⟩
        rw [hK_empty_of_zero u hju0] at hsub; exact Finset.subset_empty.mp hsub
      rw [hemp, Finset.card_empty]
    simp only [hju0, beq_iff_eq, ↓reduceIte]
    have hju_pos : 1 ≤ ju := Nat.pos_of_ne_zero hju0
    have hju_le : ju ≤ r := (filter_le_length_iff_mono_sc sFn hh_mono u).1
    have hra : r ≤ a := by have h1 := hh_li.fintype_card_le_finrank; simp at h1; exact h1
    refine le_min ?_ ?_
    · exact odd_ternary_prefix_le_two_pow_sc hh_li hh_orth Ku
        (fun x hx => let hxO := hK_sub (Finset.mem_filter.mp hx).1; ⟨(Finset.mem_filter.mp hxO).1, (Finset.mem_filter.mp hxO).2⟩)
        (fun x hx y hy => hK_uniq x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
        ju hju_pos hju_le
        (fun x hx => hprefix_span u x (hK_sub (Finset.mem_filter.mp hx).1)
          (le_of_eq (Finset.mem_filter.mp hx).2) ju hju_eq hju_le)
    · let supps := Ku.image supp
      have hpart : Ku.card = ∑ S ∈ supps, (Ku.filter fun x => supp x = S).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; constructor
          · intro hx; exact Finset.mem_biUnion.mpr ⟨supp x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
          · intro hx; obtain ⟨S, _, hx_fil⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_filter.mp hx_fil).1
        · intro S1 _ S2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro x hx1 hx2; exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
      have hfib : ∀ S ∈ supps, (Ku.filter fun x => supp x = S).card ≤ 2 := fun S hS => by
        obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hS
        have hsub : (Ku.filter fun x => supp x = supp x0) ⊆ ({x0, -x0} : Finset (Fin a → ℤ)) := by
          intro y hy
          have hyK := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
          have hy_supp := (Finset.mem_filter.mp hy).2
          have hsv : suppVec y = suppVec (x0 : Fin a → ℤ) := by
            funext idx
            have hy_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub hyK)).1).1 idx
            have hx_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp (hK_sub (Finset.mem_filter.mp hx0).1)).1).1 idx
            have heq_mem : idx ∈ supp y ↔ idx ∈ supp x0 := by rw [hy_supp]
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at heq_mem
            rcases hy_ter with h1 | h1 | h1 <;> rcases hx_ter with h2 | h2 | h2 <;> simp_all [suppVec]
          rcases hK_uniq y hyK x0 (Finset.mem_filter.mp hx0).1 hsv with rfl | rfl <;> simp
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      have hsupps_le : supps.card ≤ hyperplaneOddWtCap a (a - ju) u :=
        card_supps_le_hyperplaneOddWtCap_sc hh_li hh_orth hju_pos hju_le (le_trans hju_le hra)
          ⟨i + 1, by dsimp [u]; omega⟩ Ku
          (fun x hx => ⟨(Finset.mem_filter.mp (hK_sub (Finset.mem_filter.mp hx).1)).1, (Finset.mem_filter.mp hx).2⟩)
          (fun x hx => hprefix_span u x (hK_sub (Finset.mem_filter.mp hx).1)
            (le_of_eq (Finset.mem_filter.mp hx).2) ju hju_eq hju_le)
      calc Ku.card = ∑ S ∈ supps, (Ku.filter fun x => supp x = S).card := hpart
        _ ≤ ∑ _S ∈ supps, 2 := Finset.sum_le_sum hfib
        _ = 2 * supps.card := by simp [mul_comm]
        _ ≤ 2 * hyperplaneOddWtCap a (a - ju) u := Nat.mul_le_mul_left 2 hsupps_le
  have hKw_sub : Kw ⊆ (Finset.range ((w - 1) / 2)).biUnion fun i => K.filter fun x => l1Weight x = 2 * i + 3 := by
    intro x hx
    have hxK := (Finset.mem_filter.mp hx).1; have hxw := (Finset.mem_filter.mp hx).2
    have hxO := hK_sub hxK; have hge3 := hO_ge3 x hxO
    obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hxO).2
    exact Finset.mem_biUnion.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hxK, by omega⟩⟩
  have hsum_map : (ws.map layerFn).sum = ∑ i ∈ Finset.range ((w - 1) / 2), layerFn (2 * i + 3) := by
    dsimp only [ws]; rw [List.map_map]
    induction ((w - 1) / 2) with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp [Function.comp_def]
  have hle_sup : Kw.card ≤ (ws.map layerFn).sum := by
    rw [hsum_map]
    calc Kw.card ≤ ((Finset.range ((w - 1) / 2)).biUnion fun i => K.filter fun x => l1Weight x = 2 * i + 3).card :=
          Finset.card_le_card hKw_sub
      _ ≤ ∑ i ∈ Finset.range ((w - 1) / 2), (K.filter fun x => l1Weight x = 2 * i + 3).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.range ((w - 1) / 2), layerFn (2 * i + 3) := Finset.sum_le_sum hlayer_bd
  dsimp only [s, sFn, ws] at hfold_eq; simp only [beq_iff_eq] at hfold_eq; rw [hfold_eq]
  exact le_min hle_2pow hle_sup

/-- **Complete Soundness of `checkProfileSCCone` (`rankR_profile_det_le_of_checkCone`):**
Drop-in Theorem 3C upgrade of `RelationCaps.rankR_profile_det_le_of_check`. -/
theorem rankR_profile_det_le_of_checkCone {a r T dNum dDen : ℕ}
    (hr1 : 1 ≤ r) (hra : r + 1 ≤ a) (hdNum : 0 < dNum) (hdDen : 0 < dDen)
    (hchk : checkProfileSCCone r a T dNum dDen = true)
    {δ : ℝ} (hδ : (dNum : ℝ) / (dDen : ℝ) ≤ δ)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : δ <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (T : ℝ) := by
  classical
  let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
  let sFn : Fin r → ℕ := fun k => l1Weight (h k)
  let s : List ℕ := List.ofFn sFn
  let p : ℕ := ∏ k : Fin r, sFn k
  let nOdd : ℕ := if a % 2 == 1 then a else a - 1
  have hO_wt : ∀ x ∈ O, Odd (l1Weight x) ∧ 3 ≤ l1Weight x ∧ l1Weight x ≤ nOdd := fun x hx => by
    have hx_ter := (Finset.mem_filter.mp hx).1
    have hx_odd := (Finset.mem_filter.mp hx).2
    have hge3 : 3 ≤ l1Weight x := by
      by_contra hlt
      have h0 := ternary_eq_zero_of_l1Weight_le_two_sc hv_pos hv_inj hx_ter (by omega)
      rw [h0] at hx_odd; simp [l1Weight] at hx_odd
    have hle_a : l1Weight x ≤ a := by
      rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp hx_ter).1)]
      exact le_trans (Finset.card_le_univ _) (by simp)
    have hle_nOdd : l1Weight x ≤ nOdd := by
      dsimp only [nOdd]
      by_cases ha : a % 2 = 1
      · simp [ha]; exact hle_a
      · have hne : l1Weight x ≠ a := by intro heq; obtain ⟨m, hm⟩ := hx_odd; omega
        simp [ha]; omega
    exact ⟨hx_odd, hge3, hle_nOdd⟩
  have h3a : 3 ≤ a := by
    have h0 := hO_wt (h ⟨0, hr1⟩) (hh_O ⟨0, hr1⟩)
    dsimp only [nOdd] at h0; split_ifs at h0 <;> omega
  have hnOdd_odd : Odd nOdd := by
    dsimp only [nOdd]; by_cases ha : a % 2 = 1
    · simp only [ha, beq_self_eq_true, ↓reduceIte]; exact ⟨a / 2, by omega⟩
    · simp only [ha, beq_iff_eq, ↓reduceIte]; exact ⟨(a - 2) / 2, by omega⟩
  have hnOdd_ge3 : 3 ≤ nOdd := by dsimp only [nOdd]; by_cases ha : a % 2 = 1 <;> simp [ha] <;> omega
  have hh_orth : ∀ k : Fin r, ∑ i : Fin a, h k i * (v i : ℤ) = 0 :=
    fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).2
  have hh_liR : LinearIndependent ℝ (fun k => vecR (h k)) := linearIndependent_real_of_rat hh_li
  have hhad_h : (gramMat (fun k => vecR (h k))).det ≤ (p : ℝ) := by
    have h1 := gramMat_det_le_prod_normSq (fun k => vecR (h k))
    have hnorm : ∀ k : Fin r, normSq (vecR (h k)) = (sFn k : ℝ) := fun k =>
      normSq_eq_l1Weight_of_ternary_sc (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).1
    simp only [hnorm] at h1; simpa [p] using h1
  by_cases hpT : p ≤ T
  · refine ⟨h, hh_liR, hh_orth, rfl, le_trans hhad_h ?_⟩; exact_mod_cast hpT
  have hT_lt_p : T < p := by omega
  obtain ⟨b, d, hd1, hb_liQ, hb_orth, _, hb_spanR, _, hdet_eq, hprim⟩ :=
    exists_saturated_basis_with_index (by omega : r ≤ a) hh_li hh_orth
  have hb_liR : LinearIndependent ℝ (fun k => vecR (b k)) := linearIndependent_real_of_rat hb_liQ
  by_cases hdet_b : (gramMat (fun k => vecR (b k))).det ≤ (T : ℝ)
  · exact ⟨b, hb_liR, hb_orth, hb_spanR, hdet_b⟩
  by_cases hex_full : ∃ g : Fin r → Fin a → ℤ,
      (∀ k, g k ∈ ternaryRels v) ∧ LinearIndependent ℝ (fun k => vecR (g k)) ∧
      Submodule.span ℝ (Set.range fun k => vecR (g k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (g k))).det ≤ (T : ℝ)
  · obtain ⟨g, hg_rels, hg_liR, hg_spanR, hg_det⟩ := hex_full
    exact ⟨g, hg_liR, fun k => (mem_ternaryRels.mp (hg_rels k)).2, hg_spanR, hg_det⟩
  have hno_det_full : ∀ g : Fin r → Fin a → ℤ,
      (∀ k, g k ∈ ternaryRels v) → LinearIndependent ℝ (fun k => vecR (g k)) →
      Submodule.span ℝ (Set.range fun k => vecR (g k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) →
      (T : ℝ) < (gramMat (fun k => vecR (g k))).det := fun g hg1 hg2 hg3 => by
    by_contra hle; exact hex_full ⟨g, hg1, hg2, hg3, not_lt.mp hle⟩
  exfalso
  have hdet_b_gt : (T : ℝ) < (gramMat (fun k => vecR (b k))).det := lt_of_not_ge hdet_b
  have ha_le_sum : a ≤ s.sum := by
    have hcov : (Finset.univ : Finset (Fin a)) ⊆ Finset.univ.biUnion (fun k : Fin r => supp (h k)) := by
      intro i _; obtain ⟨k, hk⟩ := hh_full i
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    have hcard : a ≤ ∑ k : Fin r, (supp (h k)).card := by
      calc a = (Finset.univ : Finset (Fin a)).card := by simp
        _ ≤ (Finset.univ.biUnion (fun k : Fin r => supp (h k))).card := Finset.card_le_card hcov
        _ ≤ ∑ k : Fin r, (supp (h k)).card := Finset.card_biUnion_le
    have hsupp_eq : ∀ k : Fin r, (supp (h k)).card = sFn k := fun k =>
      supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).1)
    simp only [hsupp_eq] at hcard; dsimp only [s]; simpa [List.sum_ofFn] using hcard
  have hno_two_full : ¬ (a % 2 == 1 && 2 ≤ r && s.getD (r - 2) 0 == a) := by
    intro hbad
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbad
    obtain ⟨⟨ha_odd, hr2⟩, hs_r2⟩ := hbad
    have hr2_lt : r - 2 < r := by omega
    have hr1_lt : r - 1 < r := by omega
    have h_r2_eq : sFn ⟨r - 2, hr2_lt⟩ = a := by
      simpa [s, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hr2_lt] using hs_r2
    have h_r1_eq : sFn ⟨r - 1, hr1_lt⟩ = a := by
      have hge := hh_mono ⟨r - 2, hr2_lt⟩ ⟨r - 1, hr1_lt⟩ (Fin.mk_le_mk.mpr (by omega))
      have hle : sFn ⟨r - 1, hr1_lt⟩ ≤ a := by
        dsimp only [sFn]
        rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨r - 1, hr1_lt⟩)).1).1)]
        exact le_trans (Finset.card_le_univ _) (by simp)
      change sFn ⟨r - 2, hr2_lt⟩ ≤ sFn ⟨r - 1, hr1_lt⟩ at hge; omega
    have hfull_supp : ∀ {z : Fin a → ℤ}, z ∈ ternaryRels v → l1Weight z = a → suppVec z = fun _ => (1 : ZMod 2) := by
      intro z hz hwa
      have hcard : (supp z).card = a := by
        rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp hz).1)]; exact hwa
      have hsub : supp z = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hcard)
      funext i
      have hne : z i ≠ 0 := (Finset.mem_filter.mp (hsub ▸ Finset.mem_univ i : i ∈ supp z)).2
      rcases (mem_ternaryRels.mp hz).1 i with h | h | h
      · simp [suppVec, h]
      · exact absurd h hne
      · simp [suppVec, h]
    have hsupp_eq : suppVec (h ⟨r - 2, hr2_lt⟩) = suppVec (h ⟨r - 1, hr1_lt⟩) := by
      rw [hfull_supp (Finset.mem_filter.mp (hh_O ⟨r - 2, hr2_lt⟩)).1 h_r2_eq,
          hfull_supp (Finset.mem_filter.mp (hh_O ⟨r - 1, hr1_lt⟩)).1 h_r1_eq]
    let Ssub : Submodule ℚ (Fin a → ℚ) :=
      Submodule.span ℚ (Set.range fun k : Fin (r - 1) => vecQ (h ⟨k.1, by omega⟩))
    have hz1_mem : (fun i => (h ⟨r - 2, hr2_lt⟩ i : ℚ)) ∈ Ssub :=
      Submodule.subset_span ⟨⟨r - 2, by omega⟩, rfl⟩
    have hz2_nmem : (fun i => (h ⟨r - 1, hr1_lt⟩ i : ℚ)) ∉ Ssub := by
      intro hmem; rw [Submodule.mem_span_range_iff_exists_fun] at hmem; obtain ⟨c, hc⟩ := hmem
      let diff : Fin r → ℚ := fun k => (if hk : k.1 < r - 1 then c ⟨k.1, hk⟩ else 0) - if k.1 = r - 1 then 1 else 0
      have hcomb : ∑ k : Fin r, diff k • vecQ (h k) = 0 := by
        have hL : ∑ k : Fin r, (if hk : k.1 < r - 1 then c ⟨k.1, hk⟩ else 0) • vecQ (h k) = vecQ (h ⟨r - 1, hr1_lt⟩) := by
          have hL_eq : vecQ (h ⟨r - 1, hr1_lt⟩) = ∑ k : Fin (r - 1), c k • vecQ (h ⟨k.1, by omega⟩) := by
            funext t; simpa [vecQ, Finset.sum_apply] using (congrFun hc t).symm
          rw [hL_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r => k.1 < r - 1)]
          have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < r - 1),
              (if hk : k.1 < r - 1 then c ⟨k.1, hk⟩ else 0) • vecQ (h k) = 0 :=
            Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
          rw [h0, add_zero]
          refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin (r - 1)))
            (fun _ _ => Finset.mem_univ _) (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
            (fun k hk => by simp [(Finset.mem_filter.mp hk).2])
        have hR : ∑ k : Fin r, (if k.1 = r - 1 then (1 : ℚ) else 0) • vecQ (h k) = vecQ (h ⟨r - 1, hr1_lt⟩) := by
          rw [Finset.sum_eq_single ⟨r - 1, hr1_lt⟩]
          · simp
          · intro k _ hne; have hne' : k.1 ≠ r - 1 := fun heq => hne (Fin.ext heq); simp [hne']
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hsub : ∑ k : Fin r, diff k • vecQ (h k) =
            (∑ k : Fin r, (if hk : k.1 < r - 1 then c ⟨k.1, hk⟩ else 0) • vecQ (h k)) -
            (∑ k : Fin r, (if k.1 = r - 1 then (1 : ℚ) else 0) • vecQ (h k)) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by dsimp only [diff]; rw [sub_smul]
        rw [hsub, hL, hR, sub_self]
      have hd0 := Fintype.linearIndependent_iff.mp hh_li diff hcomb ⟨r - 1, hr1_lt⟩
      simp [diff] at hd0
    obtain ⟨x, hx_rel, hx_odd, hx_wt, hx_nmem⟩ := RankFourBounds.greedy_no_two_full_odd_rows hv_pos hv_inj Ssub
      (Finset.mem_filter.mp (hh_O ⟨r - 2, hr2_lt⟩)).1 (Finset.mem_filter.mp (hh_O ⟨r - 1, hr1_lt⟩)).1
      (Finset.mem_filter.mp (hh_O ⟨r - 2, hr2_lt⟩)).2 hsupp_eq hz1_mem hz2_nmem
    have hgre := hh_greedy ⟨r - 1, hr1_lt⟩ x (Finset.mem_filter.mpr ⟨hx_rel, hx_odd⟩) hx_nmem
    change sFn ⟨r - 1, hr1_lt⟩ ≤ l1Weight x at hgre
    change l1Weight x + 3 ≤ sFn ⟨r - 2, hr2_lt⟩ at hx_wt
    omega
  have hs_pw : s.Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    simp only [s, List.length_ofFn] at hi hj; simp only [s, List.getElem_ofFn]
    exact hh_mono ⟨i, hi⟩ ⟨j, hj⟩ (Fin.mk_le_mk.mpr (le_of_lt hij))
  have hs_prod_eq : s.prod = p := by simpa [s, p] using List.prod_ofFn
  have hchk_seq : checkSeqProfileSCCone a T dNum dDen s = true := by
    unfold checkProfileSCCone at hchk
    have hspec := checkProfileSCConeAux_spec r a T dNum dDen nOdd r nOdd 0 1 [] hnOdd_odd hchk s
      (by simp [s]) (fun w hw => by rw [List.mem_ofFn] at hw; obtain ⟨k, rfl⟩ := hw; exact hO_wt (h k) (hh_O k))
      hs_pw (by simp [s]) (by simp) (by simp) (by simpa using ha_le_sum) (by simpa [hs_prod_eq] using hT_lt_p) (by simpa using hno_two_full)
    simpa using hspec
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  obtain ⟨K, hK_sub, hK_uniq, hK_impl⟩ := universal_support_dedup_riesz_le hv_pos hv_inj hδ0
  have hK_uniq' : ∀ x ∈ K, ∀ y ∈ K, suppVec x = suppVec y → x = y ∨ x = -y := fun x hx y hy hsp => by
    rcases hK_uniq x hx y hy hsp with rfl | hne
    · exact Or.inl rfl
    · right; rw [hne, neg_neg]
  have hK_gt : δ < ∑ x ∈ K, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
    by_contra hle; exact absurd (hK_impl (not_lt.mp hle)) (not_le.mpr hriesz)
  have hprefix_span : ∀ w (x : Fin a → ℤ), x ∈ O → l1Weight x ≤ w →
      let jw := ((List.ofFn sFn).filter (· ≤ w)).length
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin jw => vecQ (h ⟨k.1, by
        have := (filter_le_length_iff_mono_sc sFn hh_mono w).1; omega⟩)) := by
    intro w x hxO hxw jw
    obtain ⟨hjw_le, hjw_iff⟩ := filter_le_length_iff_mono_sc sFn hh_mono w
    change jw ≤ r at hjw_le
    by_cases hjw_r : jw = r
    · have hsp := hh_span x hxO; rw [Submodule.mem_span_range_iff_exists_fun] at hsp ⊢
      obtain ⟨c, hc⟩ := hsp; refine ⟨fun k => c ⟨k.1, by omega⟩, ?_⟩; rw [← hc]
      refine Finset.sum_bij (fun k _ => (⟨k.1, by omega⟩ : Fin r)) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    · have hjw_lt : jw < r := by omega
      by_contra hnmem
      have hgre := hh_greedy ⟨jw, hjw_lt⟩ x hxO (by intro hmem; apply hnmem; simpa using hmem)
      have hgt : w < sFn ⟨jw, hjw_lt⟩ := by
        by_contra hle; exact (by simp : ¬ (⟨jw, hjw_lt⟩ : Fin r).1 < jw) ((hjw_iff ⟨jw, hjw_lt⟩).mpr (by omega))
      change sFn ⟨jw, hjw_lt⟩ ≤ l1Weight x at hgre; omega
  have hcap_cum : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd →
      (K.filter fun x => l1Weight x ≤ w).card ≤ cumKBound a s w := fun w _ _ _ =>
    card_K_le_cumKBound_sc hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy K hK_sub hK_uniq' w
  unfold checkSeqProfileSCCone at hchk_seq
  have hfold_p : s.foldl (· * ·) 1 = p := by rw [foldl_mul_eq_prod_sc, hs_prod_eq]
  rw [hfold_p] at hchk_seq
  have hp_not_le : ¬ p ≤ T := by omega
  simp only [hp_not_le, ↓reduceIte] at hchk_seq
  change (if r6AbelSum nOdd dNum dDen (cumKBound a s) ≤ dNum * 2 ^ nOdd then true
    else if 4 * T < p then checkSeqRR_20 a T dNum dDen s
    else _) = true at hchk_seq
  by_cases hcum : r6AbelSum nOdd dNum dDen (cumKBound a s) ≤ dNum * 2 ^ nOdd
  · have hle := r6AbelSum_le_riesz hnOdd_ge3 hnOdd_odd hdNum hdDen hδ K
      (fun x hx => hO_wt x (hK_sub hx)) (cumKBound a s) hcap_cum hcum
    linarith
  simp only [hcum, ↓reduceIte] at hchk_seq
  by_cases hrr : checkSeqRR_20 a T dNum dDen s = true
  · have hle := checkSeqRR_20_sound hr1 (by omega : r ≤ a) hdDen hδ0 hδ
      hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy hno_det_full hrr
    linarith
  by_cases h4T : 4 * T < p
  · simp [h4T, hrr] at hchk_seq
  simp only [h4T, ↓reduceIte, hrr, Bool.or_false, decide_eq_true_eq] at hchk_seq
  have hp_le_4T : p ≤ 4 * T := by omega
  have hp_posN : 0 < p := Finset.prod_pos fun k _ => by
    have := (hO_wt (h k) (hh_O k)).2.1; dsimp only [sFn]; omega
  have hd_eq1 : d = 1 := by
    have hT_pos : 0 < T := by omega
    have hsq : ((d : ℝ) ^ 2) * (T : ℝ) < (4 : ℝ) * (T : ℝ) := by
      have h1 : ((d : ℝ) ^ 2) * (T : ℝ) < ((d : ℝ) ^ 2) * (gramMat (fun k => vecR (b k))).det :=
        mul_lt_mul_of_pos_left hdet_b_gt (by positivity)
      have h2 : (gramMat (fun k => vecR (h k))).det ≤ (4 : ℝ) * (T : ℝ) :=
        le_trans hhad_h (by exact_mod_cast hp_le_4T)
      linarith [hdet_eq]
    have hsq_nat : d * d < 4 := by
      have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
      have h1 : (d : ℝ) ^ 2 < 4 := by nlinarith
      have h2 : ((d * d : ℕ) : ℝ) < ((4 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    nlinarith
  have hdetH_gt_T : (T : ℝ) < (gramMat (fun k => vecR (h k))).det := by
    rw [hdet_eq, hd_eq1]; simpa using hdet_b_gt
  set Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
  let Md1 : ℕ → ℕ := fun w =>
    let jw := (s.filter (· ≤ w)).length
    let cu := cumKBound a s w
    if jw == 0 then 0
    else
      let L := Ls.getD jw 0
      if L == 0 then cu
      else min cu (countOddSpecCone (s.take jw) L w T p)
  have hcap_d1 : ∀ w, Odd w → 3 ≤ w → w ≤ nOdd →
      (K.filter fun x => l1Weight x ≤ w).card ≤ Md1 w := fun w hw_odd hw3 hw_le => by
    have hcu := hcap_cum w hw_odd hw3 hw_le
    dsimp only [Md1]
    set jw := ((List.ofFn sFn).filter (· ≤ w)).length with hjw_def
    have hjw_le : jw ≤ r := (filter_le_length_iff_mono_sc sFn hh_mono w).1
    have hjw_s : (s.filter (· ≤ w)).length = jw := rfl
    change (K.filter fun x => l1Weight x ≤ w).card ≤
      if (s.filter (· ≤ w)).length == 0 then 0 else
      let L := Ls.getD (s.filter (· ≤ w)).length 0
      if L == 0 then cumKBound a s w
      else min (cumKBound a s w) (countOddSpecCone (s.take (s.filter (· ≤ w)).length) L w T p)
    rw [hjw_s]
    by_cases hj0 : jw = 0
    · simp only [hj0, beq_self_eq_true, ↓reduceIte]
      have h0 : cumKBound a s w = 0 := by unfold cumKBound; rw [hjw_s]; simp [hj0]
      omega
    simp only [hj0, beq_iff_eq, ↓reduceIte]
    have hgetL_eq : Ls.getD jw 0 = r6EigL jw p T := by
      dsimp only [Ls]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      simp [hj0]
    set L := Ls.getD jw 0
    by_cases hL0 : L = 0
    · simp only [hL0, ↓reduceIte]; exact hcu
    simp only [hL0, ↓reduceIte]
    refine le_min hcu ?_
    have hL_pos : 0 < L := Nat.pos_of_ne_zero hL0
    have hL_ok : r6EigOk jw p T L = true := by rw [hgetL_eq]; exact r6EigL_ok (by omega) p T
    let hjf : Fin jw → Fin a → ℤ := fun k => h ⟨k.1, by have := k.2; omega⟩
    let s' : Fin jw → ℕ := fun k => sFn ⟨k.1, by have := k.2; omega⟩
    have htake_eq : s.take jw = List.ofFn s' := by
      apply List.ext_getElem (by simp [s, s', hjw_le])
      intro i hi1 hi2; simp only [s, s', List.getElem_take, List.getElem_ofFn]
    rw [htake_eq]
    have hdet_pre : (T : ℝ) < (gramMat (fun k => vecR (hjf k))).det *
        ∏ k ∈ Finset.univ.filter (fun k : Fin r => jw ≤ k.1), (sFn k : ℝ) := by
      have hfisch := gramMat_det_le_prefix_mul_suffix hjw_le (fun k => vecR (h k))
      have hnorm : ∀ k : Fin r, normSq (vecR (h k)) = (sFn k : ℝ) := fun k =>
        normSq_eq_l1Weight_of_ternary_sc (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).1
      simp only [hnorm] at hfisch
      exact lt_of_lt_of_le hdetH_gt_T hfisch
    have hprod_split : (∏ k : Fin jw, (s' k : ℝ)) *
        (∏ k ∈ Finset.univ.filter (fun k : Fin r => jw ≤ k.1), (sFn k : ℝ)) = (p : ℝ) := by
      have hpre_eq : (∏ k : Fin jw, (s' k : ℝ)) =
          ∏ k ∈ Finset.univ.filter (fun k : Fin r => ¬ (jw ≤ k.1)), (sFn k : ℝ) := by
        refine Finset.prod_bij (fun k _ => (⟨k.1, by omega⟩ : Fin r))
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun k hk => ⟨⟨k.1, by have := (Finset.mem_filter.mp hk).2; omega⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hpre_eq, mul_comm, Finset.prod_filter_mul_prod_filter_not]; dsimp only [p]; push_cast; rfl
    have hs'_pos : ∀ k : Fin jw, 0 < s' k := fun k => by
      have := (hO_wt (h ⟨k.1, by omega⟩) (hh_O ⟨k.1, by omega⟩)).2.1; dsimp only [s', sFn]; omega
    have hs'_posR : ∀ k : Fin jw, (0 : ℝ) < (s' k : ℝ) := fun k => Nat.cast_pos.mpr (hs'_pos k)
    have hprod_pre_pos : (0 : ℝ) < ∏ k : Fin jw, (s' k : ℝ) := Finset.prod_pos fun k _ => hs'_posR k
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_posN
    have hratio : (T : ℝ) / (p : ℝ) ≤ (gramMat (fun k => vecR (hjf k))).det / ∏ k : Fin jw, (s' k : ℝ) := by
      rw [div_le_div_iff₀ hp_pos hprod_pre_pos]
      have h1 := mul_le_mul_of_nonneg_left (le_of_lt hdet_pre) (le_of_lt hprod_pre_pos)
      calc (T : ℝ) * ∏ k : Fin jw, (s' k : ℝ) = (∏ k : Fin jw, (s' k : ℝ)) * (T : ℝ) := mul_comm _ _
        _ ≤ (∏ k : Fin jw, (s' k : ℝ)) * ((gramMat (fun k => vecR (hjf k))).det *
              ∏ k ∈ Finset.univ.filter (fun k : Fin r => jw ≤ k.1), (sFn k : ℝ)) := h1
        _ = (gramMat (fun k => vecR (hjf k))).det *
              ((∏ k : Fin jw, (s' k : ℝ)) * ∏ k ∈ Finset.univ.filter (fun k : Fin r => jw ≤ k.1), (sFn k : ℝ)) := by ring
        _ = (gramMat (fun k => vecR (hjf k))).det * (p : ℝ) := by rw [hprod_split]
    unfold r6EigOk at hL_ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hL_ok
    have hℓ_pos : (0 : ℝ) < (L : ℝ) / 1000 := by positivity
    have hℓ_le1 : (L : ℝ) / 1000 ≤ 1 := by
      have : (L : ℝ) ≤ 1000 := by exact_mod_cast hL_ok.1
      linarith
    have hη : jw = 1 ∨ ((L : ℝ) / 1000) * (((jw : ℝ) - (L : ℝ) / 1000) / ((jw : ℝ) - 1)) ^ (jw - 1) ≤
        (gramMat (fun k => vecR (hjf k))).det / ∏ k : Fin jw, (s' k : ℝ) := by
      by_cases hj1 : jw = 1
      · exact Or.inl hj1
      right
      have hineq : L * (1000 * jw - L) ^ (jw - 1) * p ≤ T * 1000 ^ jw * (jw - 1) ^ (jw - 1) :=
        hL_ok.2.resolve_left hj1
      have hj2 : 2 ≤ jw := by omega
      have hineqR : ((L : ℝ) * ((1000 * jw - L : ℕ) : ℝ) ^ (jw - 1)) * (p : ℝ) ≤
          (T : ℝ) * (1000 : ℝ) ^ jw * ((jw - 1 : ℕ) : ℝ) ^ (jw - 1) := by exact_mod_cast hineq
      have hsub1 : ((1000 * jw - L : ℕ) : ℝ) = 1000 * (jw : ℝ) - (L : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hsub2 : ((jw - 1 : ℕ) : ℝ) = (jw : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hsub1, hsub2] at hineqR
      have hj1_pos : (0 : ℝ) < (jw : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (jw : ℝ) := by exact_mod_cast hj2
        linarith
      have hden_pos : (0 : ℝ) < (1000 : ℝ) ^ jw * ((jw : ℝ) - 1) ^ (jw - 1) := by positivity
      have hle_Tp : ((L : ℝ) / 1000) * (((jw : ℝ) - (L : ℝ) / 1000) / ((jw : ℝ) - 1)) ^ (jw - 1) ≤ (T : ℝ) / (p : ℝ) := by
        have hrewrite : ((L : ℝ) / 1000) * (((jw : ℝ) - (L : ℝ) / 1000) / ((jw : ℝ) - 1)) ^ (jw - 1) =
            ((L : ℝ) * (1000 * (jw : ℝ) - (L : ℝ)) ^ (jw - 1)) / ((1000 : ℝ) ^ jw * ((jw : ℝ) - 1) ^ (jw - 1)) := by
          have h1000 : (1000 : ℝ) ^ jw = 1000 * (1000 : ℝ) ^ (jw - 1) := by
            conv_lhs => rw [show jw = (jw - 1) + 1 by omega, pow_succ, mul_comm]
          have hdiv : ((jw : ℝ) - (L : ℝ) / 1000) / ((jw : ℝ) - 1) =
              (1000 * (jw : ℝ) - (L : ℝ)) / (1000 * ((jw : ℝ) - 1)) := by field_simp [ne_of_gt hj1_pos]
          rw [hdiv, div_pow, mul_pow, h1000]; ring
        rw [hrewrite, div_le_div_iff₀ hden_pos hp_pos]; linarith
      exact le_trans hle_Tp hratio
    let Kw := K.filter fun x => l1Weight x ≤ w
    have hcoef_ex : ∀ x ∈ Kw, ∃ c : Fin jw → ℤ, x = ∑ k : Fin jw, c k • hjf k := fun x hx => by
      have hxO := hK_sub (Finset.mem_filter.mp hx).1
      obtain ⟨cr, hcr⟩ := hprim hd_eq1 x (hh_span x hxO)
      have hsp := hprefix_span w x hxO (Finset.mem_filter.mp hx).2
      rw [Submodule.mem_span_range_iff_exists_fun] at hsp; obtain ⟨cq, hcq⟩ := hsp
      have hcr_zero : ∀ k : Fin r, jw ≤ k.1 → cr k = 0 := fun k hk => by
        let diff : Fin r → ℚ := fun a => (cr a : ℚ) - if ha : a.1 < jw then cq ⟨a.1, ha⟩ else 0
        have hcomb : ∑ a : Fin r, diff a • vecQ (h a) = 0 := by
          have hL : ∑ a : Fin r, (cr a : ℚ) • vecQ (h a) = vecQ x := by
            funext i; rw [hcr]; simp [vecQ, Finset.sum_apply]
          have hR : ∑ a : Fin r, (if ha : a.1 < jw then cq ⟨a.1, ha⟩ else 0) • vecQ (h a) = vecQ x := by
            rw [← hcq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin r => a.1 < jw)]
            have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin r => ¬ a.1 < jw),
                (if ha : a.1 < jw then cq ⟨a.1, ha⟩ else 0) • vecQ (h a) = 0 :=
              Finset.sum_eq_zero fun a ha => by simp [(Finset.mem_filter.mp ha).2]
            rw [h0, add_zero]
            refine Finset.sum_bij (fun a ha => (⟨a.1, (Finset.mem_filter.mp ha).2⟩ : Fin jw))
              (fun _ _ => Finset.mem_univ _) (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
              (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
              (fun a ha => by simp [(Finset.mem_filter.mp ha).2])
          have hsub : ∑ a : Fin r, diff a • vecQ (h a) =
              (∑ a : Fin r, (cr a : ℚ) • vecQ (h a)) -
              (∑ a : Fin r, (if ha : a.1 < jw then cq ⟨a.1, ha⟩ else 0) • vecQ (h a)) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => by dsimp only [diff]; rw [sub_smul]
          rw [hsub, hL, hR, sub_self]
        have hd0 := Fintype.linearIndependent_iff.mp hh_li diff hcomb k
        have hnot : ¬ k.1 < jw := by omega
        simp only [diff, hnot, ↓reduceDIte, sub_zero] at hd0; exact Int.cast_eq_zero.mp hd0
      refine ⟨fun k => cr ⟨k.1, by omega⟩, ?_⟩
      rw [hcr, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin r => a.1 < jw)]
      have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin r => ¬ a.1 < jw), cr a • h a = 0 :=
        Finset.sum_eq_zero fun a ha => by rw [hcr_zero a (by have := (Finset.mem_filter.mp ha).2; omega), zero_smul]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun a ha => (⟨a.1, (Finset.mem_filter.mp ha).2⟩ : Fin jw))
        (fun _ _ => Finset.mem_univ _) (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩) (fun _ _ => rfl)
    let Cset : Finset (Fin jw → ℤ) := Kw.attach.image fun x => (hcoef_ex x.1 x.2).choose
    have hcard_eq : Kw.card = Cset.card := by
      have h1 : Cset.card = Kw.attach.card := Finset.card_image_of_injOn fun x _ y _ heq => by
        apply Subtype.ext; rw [(hcoef_ex x.1 x.2).choose_spec, (hcoef_ex y.1 y.2).choose_spec, heq]
      rw [h1, Finset.card_attach]
    rw [hcard_eq]
    have hnorm_hjf : ∀ k : Fin jw, normSq (vecR (hjf k)) = (s' k : ℝ) := fun k =>
      normSq_eq_l1Weight_of_ternary_sc (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).1).1
    have hjf_liR : LinearIndependent ℝ (fun k => vecR (hjf k)) :=
      hh_liR.comp (fun k : Fin jw => (⟨k.1, by omega⟩ : Fin r))
        (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    have hs'_mono : ∀ k1 k2 : Fin jw, k1 ≤ k2 → s' k1 ≤ s' k2 := fun k1 k2 hk =>
      hh_mono ⟨k1.1, by omega⟩ ⟨k2.1, by omega⟩ (Fin.mk_le_mk.mpr hk)
    refine countOddSpecCone_ge_card (by omega) hjf s' hs'_pos hs'_mono hnorm_hjf hjf_liR
      hL_pos (by omega) hp_posN hratio Cset fun c hc => ?_
    obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hc
    let c := (hcoef_ex x hx).choose
    have hx_eq : x = ∑ k : Fin jw, c k • hjf k := (hcoef_ex x hx).choose_spec
    have hxO := hK_sub (Finset.mem_filter.mp hx).1
    have hwx : l1Weight x ≤ w := (Finset.mem_filter.mp hx).2
    have hcomb_eq : (∑ k : Fin jw, (c k : ℝ) • vecR (hjf k)) = vecR x := by
      funext i; rw [hx_eq]; simp [vecR, Finset.sum_apply]
    have hpar : (∑ k : Fin jw, (c k).natAbs) % 2 = 1 := by
      have hsum_mod : ((∑ i : Fin a, x i : ℤ) : ZMod 2) = 1 := by
        have hx_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
        have hm : ((∑ i : Fin a, x i : ℤ) : ZMod 2) = ((l1Weight x : ℕ) : ZMod 2) := by
          unfold l1Weight; push_cast; exact Finset.sum_congr rfl fun i _ => by rcases hx_ter i with h' | h' | h' <;> simp [h']
        rw [hm]; obtain ⟨m, hm'⟩ := (Finset.mem_filter.mp hxO).2
        rw [hm']; push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, zero_mul, zero_add]
      have hsum_eq : ((∑ i : Fin a, x i : ℤ) : ZMod 2) = ((∑ k : Fin jw, (c k).natAbs : ℕ) : ZMod 2) := by
        have hZ : (∑ i : Fin a, x i : ℤ) = ∑ k : Fin jw, c k * (∑ i : Fin a, hjf k i) := by
          conv_lhs => rw [hx_eq]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        rw [hZ]; push_cast; refine Finset.sum_congr rfl fun k _ => ?_
        have hodd_k : ((∑ i : Fin a, hjf k i : ℤ) : ZMod 2) = 1 := by
          have hk_ter := (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).1).1
          have hm : ((∑ i : Fin a, hjf k i : ℤ) : ZMod 2) = ((l1Weight (hjf k) : ℕ) : ZMod 2) := by
            unfold l1Weight; push_cast; exact Finset.sum_congr rfl fun i _ => by
              dsimp only [hjf]; rcases hk_ter i with h' | h' | h' <;> rw [h'] <;> decide
          rw [hm]; obtain ⟨m, hm'⟩ := (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).2
          rw [hm']; push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
          rw [h2, zero_mul, zero_add]
        rw [← Int.cast_sum, hodd_k, mul_one]
        rcases Int.natAbs_eq (c k) with h' | h'
        · conv_lhs => rw [h']
          rw [Int.cast_natCast]
        · conv_lhs => rw [h']
          rw [Int.cast_neg, Int.cast_natCast]
          have hneg : ∀ z : ZMod 2, -z = z := by decide
          exact hneg _
      have hsum_mod' : ((∑ k : Fin jw, (c k).natAbs : ℕ) : ZMod 2) = 1 := hsum_eq ▸ hsum_mod
      have hdiv : ¬ (2 ∣ ∑ k : Fin jw, (c k).natAbs) := fun h2 => by
        have h0 : ((∑ k : Fin jw, (c k).natAbs : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ 2).mpr h2
        rw [h0] at hsum_mod'; exact zero_ne_one hsum_mod'
      omega
    have hnorm_le : normSq (∑ k : Fin jw, (c k : ℝ) • vecR (hjf k)) ≤ (w : ℝ) := by
      rw [hcomb_eq, normSq_eq_l1Weight_of_ternary_sc (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1]
      exact_mod_cast hwx
    have hquad : L * (∑ k : Fin jw, s' k * (c k).natAbs ^ 2) ≤ 1000 * w := by
      have hwq := weighted_sq_le_of_det_ratio (by omega : 1 ≤ jw)
        (fun k => vecR (hjf k)) (fun k => (s' k : ℝ)) hs'_posR hnorm_hjf hℓ_pos hℓ_le1 hη (fun k => (c k : ℝ))
      have hsq_eq : ∑ k : Fin jw, (s' k : ℝ) * (c k : ℝ) ^ 2 = ((∑ k : Fin jw, s' k * (c k).natAbs ^ 2 : ℕ) : ℝ) := by
        push_cast; refine Finset.sum_congr rfl fun k _ => ?_; congr 1
        have hsq : ((c k).natAbs : ℝ) ^ 2 = (c k : ℝ) ^ 2 := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
        exact hsq.symm
      rw [hsq_eq] at hwq
      have h1000 : ((L * (∑ k : Fin jw, s' k * (c k).natAbs ^ 2) : ℕ) : ℝ) ≤ ((1000 * w : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; linarith
      exact_mod_cast h1000
    have hcoord : ∀ i : Fin jw, (c i).natAbs ^ 2 * T * s' i ≤ w * p := fun i => by
      let cr : Fin r → ℝ := fun k => if hk : k.1 < jw then (c ⟨k.1, hk⟩ : ℝ) else 0
      have hcr := coeff_sq_le_of_gram_det (fun k => vecR (h k)) cr ⟨i.1, by omega⟩
      have hcombr : (∑ k : Fin r, cr k • vecR (h k)) = vecR x := by
        funext t; rw [hx_eq]
        simp only [vecR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r => k.1 < jw)]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.1 < jw), cr k * (h k t : ℝ) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [cr, (Finset.mem_filter.mp hk).2]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin jw))
          (fun _ _ => Finset.mem_univ _) (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
          (fun k hk => by simp [cr, (Finset.mem_filter.mp hk).2, hjf])
      rw [hcombr, normSq_eq_l1Weight_of_ternary_sc (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1] at hcr
      have hci : cr ⟨i.1, by omega⟩ = (c i : ℝ) := by simp [cr, i.2]
      rw [hci] at hcr
      have hnorm : ∀ k : Fin r, normSq (vecR (h k)) = (sFn k : ℝ) := fun k =>
        normSq_eq_l1Weight_of_ternary_sc (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).1
      simp only [hnorm] at hcr
      have hprod_erase : (s' i : ℝ) * ∏ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin r), (sFn k : ℝ) = (p : ℝ) := by
        dsimp only [s', p]; push_cast
        exact Finset.mul_prod_erase Finset.univ (fun k => (sFn k : ℝ)) (Finset.mem_univ _)
      have hmul := mul_le_mul_of_nonneg_left hcr (le_of_lt (hs'_posR i))
      have hR : ((c i).natAbs ^ 2 * T * s' i : ℝ) ≤ (w : ℝ) * (p : ℝ) := by
        have hcsq : ((c i).natAbs ^ 2 : ℝ) = (c i : ℝ) ^ 2 := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
        have hwxR : (l1Weight x : ℝ) ≤ (w : ℝ) := by exact_mod_cast hwx
        have h1 : (s' i : ℝ) * ((c i : ℝ) ^ 2 * (T : ℝ)) ≤ (s' i : ℝ) * ((c i : ℝ) ^ 2 * (gramMat (fun k => vecR (h k))).det) := by gcongr
        have h2 : (s' i : ℝ) * ((l1Weight x : ℝ) * ∏ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin r), (sFn k : ℝ)) ≤ (w : ℝ) * (p : ℝ) := by
          calc (s' i : ℝ) * ((l1Weight x : ℝ) * ∏ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin r), (sFn k : ℝ))
              = (l1Weight x : ℝ) * ((s' i : ℝ) * ∏ k ∈ Finset.univ.erase (⟨i.1, by omega⟩ : Fin r), (sFn k : ℝ)) := by ring
            _ = (l1Weight x : ℝ) * (p : ℝ) := by rw [hprod_erase]
            _ ≤ (w : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hwxR (le_of_lt hp_pos)
        rw [hcsq]; linarith
      exact_mod_cast hR
    exact ⟨hpar, hquad, hcoord, hnorm_le⟩
  have hchk_seq' : r6AbelSum nOdd dNum dDen Md1 ≤ dNum * 2 ^ nOdd := by
    have hlen_s : s.length = r := List.length_ofFn
    simpa only [nOdd, s, Ls, hlen_s] using hchk_seq
  have hle := r6AbelSum_le_riesz hnOdd_ge3 hnOdd_odd hdNum hdDen hδ K
    (fun x hx => hO_wt x (hK_sub hx)) Md1 hcap_d1 hchk_seq'
  linarith

/-! ### Fast-to-Spec Equivalence (`checkProfileSCCone_of_fast`) -/

private lemma pascalRow_len_sc (n : ℕ) : (pascalRow n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pascalRow, pascalStep, ih]

private lemma pascalRow_getD_sc (n k : ℕ) : (pascalRow n).getD k 0 = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k with | zero => rfl | succ k => simp [pascalRow]
  | succ n ih =>
    simp only [pascalRow, pascalStep]
    have hlen : (pascalRow n).length = n + 1 := pascalRow_len_sc n
    have hget : ∀ (l1 l2 : List ℕ) (m : ℕ), l1.length = l2.length →
        (List.zipWith (· + ·) l1 l2).getD m 0 = l1.getD m 0 + l2.getD m 0 := by
      intro l1; induction l1 with
      | nil => intro l2 m hl; cases l2 <;> simp_all
      | cons a l1 ih1 =>
        intro l2 m hl; cases l2 with
        | nil => simp at hl
        | cons b l2 =>
          cases m with
          | zero => simp
          | succ m => simpa using ih1 l2 m (by simpa using hl)
    rw [hget _ _ k (by simp [hlen])]
    have hL : (pascalRow n ++ [0]).getD k 0 = (pascalRow n).getD k 0 := by
      by_cases hk : k < n + 1
      · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hlen, hk]
      · have h1 : (pascalRow n).length ≤ k := by omega
        by_cases hk1 : k = n + 1
        · subst hk1; simp [List.getD_eq_getElem?_getD, hlen]
        · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h1,
            List.getElem?_eq_none (by simp; omega : ([0] : List ℕ).length ≤ k - (pascalRow n).length),
            List.getElem?_eq_none h1]
    rw [hL]
    cases k with
    | zero =>
      have h0 := ih 0; rw [Nat.choose_zero_right] at h0; simpa [List.getD_eq_getElem?_getD] using h0
    | succ k =>
      rw [List.getD_cons_succ, ih (k + 1), ih k, ← Nat.succ_eq_add_one k, Nat.choose_succ_succ n k]; omega

private lemma pascalTable_getD_sc (a n k : ℕ) (hn : n ≤ a) :
    ((pascalTable a).getD n []).getD k 0 = Nat.choose n k := by
  unfold pascalTable
  have hget : ((List.range (a + 1)).map pascalRow).getD n [] = pascalRow n := by
    simp [List.getD_eq_getElem?_getD, show n < a + 1 by omega]
  rw [hget, pascalRow_getD_sc]

private lemma countLe_eq_sc (w : ℕ) (s : List ℕ) :
    RelationCaps.countLe w s = (s.filter (· ≤ w)).length := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    simp only [RelationCaps.countLe, List.filter_cons]
    by_cases h : x ≤ w <;> simp [h, ih]; omega

private lemma maxWtCodim1Fast_eq_sc (a w : ℕ) :
    maxWtCodim1Fast (pascalTable a) a w = maxWtCodim1 a w := by
  unfold maxWtCodim1Fast maxWtCodim1
  split_ifs with h
  · rfl
  · congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi_lt : i < a - 1 := List.mem_range.mp hi
    unfold codim1SumFast codim1Sum; dsimp only; congr 1
    refine List.map_congr_left fun j _ => ?_
    rw [pascalTable_getD_sc a (i + 1) (2 * j) (by omega),
        pascalTable_getD_sc a (a - (i + 1)) (w - 2 * j) (by omega)]

private def supSumPrefixSC (a : ℕ) (s : List ℕ) (k : ℕ) : ℕ :=
  ((List.range k).map fun i =>
    let u := 2 * i + 3
    let ju := (s.filter (· ≤ u)).length
    if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)).sum

private lemma r6AbelSum_eq_map_sum_sc (nOdd dNum dDen : ℕ) (M : ℕ → ℕ) :
    ((List.range ((nOdd - 1) / 2)).map fun i =>
      let w := 2 * i + 3
      M w * abelWeightCoeff nOdd dNum dDen w).sum =
    r6AbelSum nOdd dNum dDen M := by
  unfold r6AbelSum
  have hfold_add : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
      l.foldl (fun acc w => acc + f w) init = init + (l.map f).sum := by
    intro l f; induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
  let f : ℕ → ℕ := fun w => M w * abelWeightCoeff nOdd dNum dDen w
  have heq : (fun acc w => if w < nOdd then acc + M w * (3 * dNum + (3 * w - 2) * dDen) * 2 ^ (nOdd - w - 2)
        else acc + M w * (dNum + w * dDen)) = fun acc w => acc + f w := by
    funext acc w; dsimp only [f, abelWeightCoeff]; split_ifs <;> ring_nf
  dsimp only; rw [heq, hfold_add, zero_add, List.map_map]; rfl

private lemma cumKBound_eq_supSum_sc (a : ℕ) (s : List ℕ) (k : ℕ) :
    cumKBound a s (2 * k + 3) =
      let jw := (s.filter (· ≤ 2 * k + 3)).length
      if jw == 0 then 0 else min (2 ^ jw) (supSumPrefixSC a s (k + 1)) := by
  unfold cumKBound supSumPrefixSC
  have h1 : (2 * k + 3 - 1) / 2 = k + 1 := by omega
  rw [h1]
  have hfold_add : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
      l.foldl (fun acc u => acc + f u) init = init + (l.map f).sum := by
    intro l f; induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
  let f : ℕ → ℕ := fun u =>
    let ju := (s.filter (· ≤ u)).length
    if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)
  have heq : (fun acc u =>
      let ju := (s.filter (· ≤ u)).length
      if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) =
      fun acc u => acc + f u := by
    funext acc u; dsimp only [f]; split_ifs <;> omega
  dsimp only; rw [heq, hfold_add, zero_add, List.map_map]; rfl

private lemma list_range_drop_cons_sc {n k : ℕ} (hk : k < n) :
    (List.range n).drop k = k :: (List.range n).drop (k + 1) := by
  have hklen : k < (List.range n).length := by simp [hk]
  rw [← List.getElem_cons_drop hklen]; simp

private lemma abelPureKFast_eq_sc (a nOdd dNum dDen : ℕ) (s : List ℕ) :
    abelPureKFastAux a s (mkOddPrecomp a nOdd dNum dDen) 0 0 =
      r6AbelSum nOdd dNum dDen (cumKBound a s) := by
  have hgen : ∀ m k supAcc abelAcc, k + m = (nOdd - 1) / 2 →
      supAcc = supSumPrefixSC a s k →
      abelPureKFastAux a s ((mkOddPrecomp a nOdd dNum dDen).drop k) supAcc abelAcc =
        abelAcc + (((List.range ((nOdd - 1) / 2)).drop k).map fun i =>
          let w := 2 * i + 3
          cumKBound a s w * abelWeightCoeff nOdd dNum dDen w).sum := by
    intro m; induction m with
    | zero =>
      intro k supAcc abelAcc hkm _
      have hk : (nOdd - 1) / 2 ≤ k := by omega
      rw [List.drop_eq_nil_of_le (by simpa [mkOddPrecomp] using hk), List.drop_eq_nil_of_le (by simpa using hk)]
      simp [abelPureKFastAux]
    | succ m ih =>
      intro k supAcc abelAcc hkm hsup
      have hk_lt : k < (nOdd - 1) / 2 := by omega
      have hdropR := list_range_drop_cons_sc hk_lt
      have hdropP : (mkOddPrecomp a nOdd dNum dDen).drop k =
          (2 * k + 3, ((pascalTable a).getD a []).getD (2 * k + 3) 0,
            min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3)) (((pascalTable a).getD a []).getD (2 * k + 3) 0),
            abelWeightCoeff nOdd dNum dDen (2 * k + 3)) :: (mkOddPrecomp a nOdd dNum dDen).drop (k + 1) := by
        dsimp only [mkOddPrecomp]; rw [← List.map_drop, hdropR, List.map_cons, List.map_drop]
      rw [hdropP, hdropR, List.map_cons, List.sum_cons]; dsimp only [abelPureKFastAux]
      have hju_eq := countLe_eq_sc (2 * k + 3) s
      have hcap_eq : hyperplaneCapFromB01 (a - RelationCaps.countLe (2 * k + 3) s)
            (((pascalTable a).getD a []).getD (2 * k + 3) 0)
            (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3)) (((pascalTable a).getD a []).getD (2 * k + 3) 0)) =
          hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3) := by
        rw [hju_eq, pascalTable_getD_sc a a (2 * k + 3) le_rfl, maxWtCodim1Fast_eq_sc a (2 * k + 3)]; rfl
      have hsup_succ :
          (if RelationCaps.countLe (2 * k + 3) s == 0 then supAcc
           else supAcc + min (2 ^ RelationCaps.countLe (2 * k + 3) s)
             (2 * hyperplaneCapFromB01 (a - RelationCaps.countLe (2 * k + 3) s)
               (((pascalTable a).getD a []).getD (2 * k + 3) 0)
               (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3)) (((pascalTable a).getD a []).getD (2 * k + 3) 0)))) =
            supSumPrefixSC a s (k + 1) := by
        rw [hsup, hcap_eq, hju_eq]; unfold supSumPrefixSC
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        by_cases h0 : (s.filter (· ≤ 2 * k + 3)).length = 0 <;> simp [h0]
      have hcum_eq : cumKBound a s (2 * k + 3) =
          let ju := RelationCaps.countLe (2 * k + 3) s
          if ju == 0 then 0
          else min (2 ^ ju) (supAcc + min (2 ^ ju)
            (2 * hyperplaneCapFromB01 (a - ju)
              (((pascalTable a).getD a []).getD (2 * k + 3) 0)
              (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3)) (((pascalTable a).getD a []).getD (2 * k + 3) 0)))) := by
        dsimp only; rw [cumKBound_eq_supSum_sc, hcap_eq, hju_eq, hsup]
        by_cases hj0 : (s.filter (· ≤ 2 * k + 3)).length = 0
        · simp [hj0]
        · have hs1 : supSumPrefixSC a s (k + 1) =
              supSumPrefixSC a s k + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
                (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)) := by
            unfold supSumPrefixSC
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; simp [hj0]
          simp [hj0, hs1]
      by_cases hj0 : (RelationCaps.countLe (2 * k + 3) s == 0) = true
      · simp only [hj0, ↓reduceIte] at hsup_succ hcum_eq ⊢
        rw [ih (k + 1) supAcc abelAcc (by omega) hsup_succ, hcum_eq, zero_mul, zero_add]
      · simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hsup_succ hcum_eq ⊢
        rw [ih (k + 1) _ _ (by omega) hsup_succ, hcum_eq, add_assoc]
  have h0 := hgen ((nOdd - 1) / 2) 0 0 0 (by simp) (by simp [supSumPrefixSC])
  simp only [List.drop_zero, zero_add] at h0; rw [h0]
  exact r6AbelSum_eq_map_sum_sc nOdd dNum dDen (cumKBound a s)

private lemma abelSCConeFast_eq (a nOdd dNum dDen T p : ℕ) (s Ls : List ℕ) :
    abelSCConeFastAux a s Ls T p (mkOddPrecomp a nOdd dNum dDen) 0 0 =
      r6AbelSum nOdd dNum dDen (fun w =>
        let jw := (s.filter (· ≤ w)).length
        let cu := cumKBound a s w
        if jw == 0 then 0
        else
          let L := Ls.getD jw 0
          if L == 0 then cu
          else min cu (countOddSpecCone (s.take jw) L w T p)) := by
  let Md1 : ℕ → ℕ := fun w =>
    let jw := (s.filter (· ≤ w)).length
    let cu := cumKBound a s w
    if jw == 0 then 0
    else
      let L := Ls.getD jw 0
      if L == 0 then cu
      else min cu (countOddSpecCone (s.take jw) L w T p)
  have hgen : ∀ m k supAcc abelAcc, k + m = (nOdd - 1) / 2 →
      supAcc = supSumPrefixSC a s k →
      abelSCConeFastAux a s Ls T p ((mkOddPrecomp a nOdd dNum dDen).drop k) supAcc abelAcc =
        abelAcc + (((List.range ((nOdd - 1) / 2)).drop k).map fun i =>
          let w := 2 * i + 3
          Md1 w * abelWeightCoeff nOdd dNum dDen w).sum := by
    intro m; induction m with
    | zero =>
      intro k supAcc abelAcc hkm _
      have hk : (nOdd - 1) / 2 ≤ k := by omega
      rw [List.drop_eq_nil_of_le (by simpa [mkOddPrecomp] using hk), List.drop_eq_nil_of_le (by simpa using hk)]
      simp [abelSCConeFastAux]
    | succ m ih =>
      intro k supAcc abelAcc hkm hsup
      have hk_lt : k < (nOdd - 1) / 2 := by omega
      have hdropR := list_range_drop_cons_sc hk_lt
      have hdropP : (mkOddPrecomp a nOdd dNum dDen).drop k =
          (2 * k + 3, ((pascalTable a).getD a []).getD (2 * k + 3) 0,
            min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3)) (((pascalTable a).getD a []).getD (2 * k + 3) 0),
            abelWeightCoeff nOdd dNum dDen (2 * k + 3)) :: (mkOddPrecomp a nOdd dNum dDen).drop (k + 1) := by
        dsimp only [mkOddPrecomp]; rw [← List.map_drop, hdropR, List.map_cons, List.map_drop]
      rw [hdropP, hdropR, List.map_cons, List.sum_cons]; dsimp only [abelSCConeFastAux]
      have hju_eq := countLe_eq_sc (2 * k + 3) s
      have hcap_eq : hyperplaneCapFromB01 (a - RelationCaps.countLe (2 * k + 3) s)
            (((pascalTable a).getD a []).getD (2 * k + 3) 0)
            (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3)) (((pascalTable a).getD a []).getD (2 * k + 3) 0)) =
          hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3) := by
        rw [hju_eq, pascalTable_getD_sc a a (2 * k + 3) le_rfl, maxWtCodim1Fast_eq_sc a (2 * k + 3)]; rfl
      have hsup_succ :
          (if RelationCaps.countLe (2 * k + 3) s == 0 then supAcc
           else supAcc + min (2 ^ RelationCaps.countLe (2 * k + 3) s)
             (2 * hyperplaneCapFromB01 (a - RelationCaps.countLe (2 * k + 3) s)
               (((pascalTable a).getD a []).getD (2 * k + 3) 0)
               (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3)) (((pascalTable a).getD a []).getD (2 * k + 3) 0)))) =
            supSumPrefixSC a s (k + 1) := by
        rw [hsup, hcap_eq, hju_eq]; unfold supSumPrefixSC
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        by_cases h0 : (s.filter (· ≤ 2 * k + 3)).length = 0 <;> simp [h0]
      have hcum_eq : cumKBound a s (2 * k + 3) =
          let ju := RelationCaps.countLe (2 * k + 3) s
          if ju == 0 then 0
          else min (2 ^ ju) (supAcc + min (2 ^ ju)
            (2 * hyperplaneCapFromB01 (a - ju)
              (((pascalTable a).getD a []).getD (2 * k + 3) 0)
              (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3)) (((pascalTable a).getD a []).getD (2 * k + 3) 0)))) := by
        dsimp only; rw [cumKBound_eq_supSum_sc, hcap_eq, hju_eq, hsup]
        by_cases hj0 : (s.filter (· ≤ 2 * k + 3)).length = 0
        · simp [hj0]
        · have hs1 : supSumPrefixSC a s (k + 1) =
              supSumPrefixSC a s k + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
                (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)) := by
            unfold supSumPrefixSC
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; simp [hj0]
          simp [hj0, hs1]
      by_cases hj0 : (RelationCaps.countLe (2 * k + 3) s == 0) = true
      · simp only [hj0, ↓reduceIte] at hsup_succ ⊢
        have hMd0 : Md1 (2 * k + 3) = 0 := by dsimp only [Md1]; rw [← hju_eq]; simp [hj0]
        rw [ih (k + 1) supAcc abelAcc (by omega) hsup_succ, hMd0, zero_mul, zero_add]
      · simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hsup_succ hcum_eq ⊢
        have hMd_eq : Md1 (2 * k + 3) =
            let ju := RelationCaps.countLe (2 * k + 3) s
            let cu := min (2 ^ ju) (supAcc + min (2 ^ ju)
              (2 * hyperplaneCapFromB01 (a - ju)
                (((pascalTable a).getD a []).getD (2 * k + 3) 0)
                (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3)) (((pascalTable a).getD a []).getD (2 * k + 3) 0))))
            let L := Ls.getD ju 0
            if L == 0 then cu else min cu (countOddSpecCone (s.take ju) L (2 * k + 3) T p) := by
          dsimp only [Md1]; rw [← hju_eq, hcum_eq]; simp [hj0]
        rw [ih (k + 1) _ _ (by omega) hsup_succ, hMd_eq, add_assoc]
  have h0 := hgen ((nOdd - 1) / 2) 0 0 0 (by simp) (by simp [supSumPrefixSC])
  simp only [List.drop_zero, zero_add] at h0; rw [h0]
  exact r6AbelSum_eq_map_sum_sc nOdd dNum dDen Md1

private lemma cumKBound_mono_filter_sc (a : ℕ) {s1 s2 : List ℕ}
    (hs : ∀ u, (s1.filter (· ≤ u)).length ≤ (s2.filter (· ≤ u)).length) (w : ℕ) :
    cumKBound a s1 w ≤ cumKBound a s2 w := by
  unfold cumKBound
  have hfold_mono : ∀ (l : List ℕ) (f1 f2 : ℕ → ℕ) (i1 i2 : ℕ),
      i1 ≤ i2 → (∀ x, f1 x ≤ f2 x) →
      l.foldl (fun acc u => acc + f1 u) i1 ≤ l.foldl (fun acc u => acc + f2 u) i2 := by
    intro l f1 f2; induction l with
    | nil => intro i1 i2 hi _; exact hi
    | cons x xs ih => intro i1 i2 hi hf; exact ih _ _ (Nat.add_le_add hi (hf x)) hf
  let f1 : ℕ → ℕ := fun u =>
    let ju := (s1.filter (· ≤ u)).length
    if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)
  let f2 : ℕ → ℕ := fun u =>
    let ju := (s2.filter (· ≤ u)).length
    if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)
  have hf : ∀ u, f1 u ≤ f2 u := fun u => by
    dsimp only [f1, f2]; have hu := hs u
    by_cases h1 : (s1.filter (· ≤ u)).length = 0
    · simp [h1]
    · have h2 : (s2.filter (· ≤ u)).length ≠ 0 := by omega
      simp only [h1, h2, beq_iff_eq, ↓reduceIte]
      exact min_le_min (Nat.pow_le_pow_right (by omega) hu)
        (Nat.mul_le_mul_left 2 (hyperplaneCapFromB01_mono_sc (min_le_right _ _) (Nat.sub_le_sub_left hu a)))
  have hsup1 : ((List.range ((w - 1) / 2)).map (fun i => 2 * i + 3)).foldl (fun acc u =>
      let ju := (s1.filter (· ≤ u)).length
      if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) 0 ≤
      ((List.range ((w - 1) / 2)).map (fun i => 2 * i + 3)).foldl (fun acc u =>
        let ju := (s2.filter (· ≤ u)).length
        if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) 0 := by
    have he1 : (fun acc u => let ju := (s1.filter (· ≤ u)).length
        if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) = fun acc u => acc + f1 u := by
      funext acc u; dsimp only [f1]; split_ifs <;> omega
    have he2 : (fun acc u => let ju := (s2.filter (· ≤ u)).length
        if ju == 0 then acc else acc + min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) u)) = fun acc u => acc + f2 u := by
      funext acc u; dsimp only [f2]; split_ifs <;> omega
    rw [he1, he2]; exact hfold_mono _ f1 f2 0 0 le_rfl hf
  by_cases hw1 : (s1.filter (· ≤ w)).length = 0
  · simp [hw1]
  · have hw2 : (s2.filter (· ≤ w)).length ≠ 0 := by have := hs w; omega
    simp only [hw1, hw2, beq_iff_eq, ↓reduceIte]
    simp only [beq_iff_eq] at hsup1
    exact min_le_min (Nat.pow_le_pow_right (by omega) (hs w)) hsup1

private lemma filter_append_replicate_three_sc {rem : ℕ} (w : ℕ) (hw : 3 ≤ w) (acc : List ℕ) (u : ℕ) :
    (((List.replicate rem 3 ++ (w :: acc)).filter (· ≤ u)).length) ≤
      (((List.replicate (rem + 1) 3 ++ acc).filter (· ≤ u)).length) := by
  simp only [List.filter_append, List.length_append, List.filter_cons, List.replicate_succ]
  by_cases hwu : w ≤ u
  · have h3u : 3 ≤ u := by omega
    simp [hwu, h3u]; omega
  · simp only [hwu, decide_false, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp

private lemma r6AbelSum_mono_sc {nOdd dNum dDen : ℕ} {M1 M2 : ℕ → ℕ}
    (hM : ∀ w, M1 w ≤ M2 w) :
    r6AbelSum nOdd dNum dDen M1 ≤ r6AbelSum nOdd dNum dDen M2 := by
  unfold r6AbelSum
  have hfold : ∀ (l : List ℕ) (f1 f2 : ℕ → ℕ) (i1 i2 : ℕ),
      i1 ≤ i2 → (∀ x, f1 x ≤ f2 x) →
      l.foldl (fun acc w => acc + f1 w) i1 ≤ l.foldl (fun acc w => acc + f2 w) i2 := by
    intro l f1 f2; induction l with
    | nil => intro i1 i2 hi _; exact hi
    | cons x xs ih => intro i1 i2 hi hf; exact ih _ _ (Nat.add_le_add hi (hf x)) hf
  let f1 : ℕ → ℕ := fun w => M1 w * abelWeightCoeff nOdd dNum dDen w
  let f2 : ℕ → ℕ := fun w => M2 w * abelWeightCoeff nOdd dNum dDen w
  have he1 : (fun acc w => if w < nOdd then acc + M1 w * (3 * dNum + (3 * w - 2) * dDen) * 2 ^ (nOdd - w - 2)
      else acc + M1 w * (dNum + w * dDen)) = fun acc w => acc + f1 w := by
    funext acc w; dsimp only [f1, abelWeightCoeff]; split_ifs <;> ring_nf
  have he2 : (fun acc w => if w < nOdd then acc + M2 w * (3 * dNum + (3 * w - 2) * dDen) * 2 ^ (nOdd - w - 2)
      else acc + M2 w * (dNum + w * dDen)) = fun acc w => acc + f2 w := by
    funext acc w; dsimp only [f2, abelWeightCoeff]; split_ifs <;> ring_nf
  dsimp only; rw [he1, he2]
  exact hfold _ f1 f2 0 0 le_rfl fun w => Nat.mul_le_mul_right _ (hM w)

private lemma checkProfileSCConeAux_true_of_pureK_le (r a T dNum dDen nOdd : ℕ)
    (hnOdd : nOdd = if a % 2 == 1 then a else a - 1) :
    ∀ rem maxW sumSf prodSf acc,
      r6AbelSum nOdd dNum dDen (cumKBound a (List.replicate rem 3 ++ acc)) ≤ dNum * 2 ^ nOdd →
      checkProfileSCConeAux r a T dNum dDen nOdd rem maxW sumSf prodSf acc = true := by
  intro rem; induction rem with
  | zero =>
    intro maxW sumSf prodSf acc hpure
    unfold checkProfileSCConeAux
    by_cases hskip : (sumSf < a || prodSf ≤ T) = true
    · simp [hskip]
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      by_cases hodd : (a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a) = true
      · simp only [hodd, ↓reduceIte]
      · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
        unfold checkSeqProfileSCCone
        simp only [List.replicate_zero, List.nil_append] at hpure
        dsimp only; rw [← hnOdd]
        by_cases hpT : acc.foldl (· * ·) 1 ≤ T <;> simp [hpT, hpure]
  | succ rem ih =>
    intro maxW sumSf prodSf acc hpure
    unfold checkProfileSCConeAux
    by_cases hpr : (prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a) = true
    · simp [hpr]
    · simp only [hpr, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
      intro i hi
      have hi_lt : i < (maxW - 1) / 2 := List.mem_range.mp hi
      have hw3 : 3 ≤ maxW - 2 * i := by omega
      refine ih (maxW - 2 * i) (sumSf + (maxW - 2 * i)) (prodSf * (maxW - 2 * i)) ((maxW - 2 * i) :: acc) ?_
      exact le_trans (r6AbelSum_mono_sc (cumKBound_mono_filter_sc a (filter_append_replicate_three_sc _ hw3 acc))) hpure

private lemma wt3ConeScan_le (jw w3m sMax w T p : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (cur : ℕ), wt3ConeScan jw w3m sMax w T p l cur ≤ cur
  | [], _ => le_rfl
  | (q100, cap) :: rest, cur => by
    unfold wt3ConeScan; split_ifs with hle _
    · exact wt3ConeScan_le jw w3m sMax w T p rest cur
    · omega
    · exact wt3ConeScan_le jw w3m sMax w T p rest cur

private lemma wt3ConeCap_le (jw w3 w3m sMax w T p : ℕ) :
    wt3ConeCap jw w3 w3m sMax w T p ≤ w3 := by
  unfold wt3ConeCap
  split_ifs
  · exact le_rfl
  · dsimp only
    cases (coneWt3Table jw).getLast? with
    | none => exact le_rfl
    | some pLo =>
      rcases pLo with ⟨qLo, capLo⟩
      dsimp only
      split_ifs
      · exact wt3ConeScan_le jw w3m sMax w T p _ w3
      · exact le_rfl

private lemma wt5ConeScan_le (jw w5m sMax w T p : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (cur : ℕ), wt5ConeScan jw w5m sMax w T p l cur ≤ cur
  | [], _ => le_rfl
  | (q100, cap) :: rest, cur => by
    unfold wt5ConeScan; split_ifs with hle _
    · exact wt5ConeScan_le jw w5m sMax w T p rest cur
    · omega
    · exact wt5ConeScan_le jw w5m sMax w T p rest cur

private lemma wt5ConeCap_le (jw w5 w5m sMax w T p : ℕ) :
    wt5ConeCap jw w5 w5m sMax w T p ≤ w5 := by
  unfold wt5ConeCap; split_ifs
  · exact le_rfl
  · exact Nat.zero_le _
  · exact min_le_left _ _
  · exact wt5ConeScan_le jw w5m sMax w T p _ w5
  · exact le_rfl

private def coneAccSum (acc : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  acc.1 + acc.2.1 + acc.2.2.2.1 + acc.2.2.2.2.2

private lemma coneAccSum_merge (a b : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (m : ℕ) :
    coneAccSum (mergeConeAcc a b m) = coneAccSum a + m * coneAccSum b := by
  rcases a with ⟨a1, a3, a3m, a5, a5m, ao⟩
  rcases b with ⟨b1, b3, b3m, b5, b5m, bo⟩
  simp only [mergeConeAcc, coneAccSum]; ring

private lemma countOddSpecConeAux_sum_le_r6 (s : List ℕ) :
    ∀ (L rem w T p suppK sumSC2 : ℕ) (par allUnit : Bool),
      coneAccSum (countOddSpecConeAux s L rem w T p suppK sumSC2 par allUnit) ≤
        r6CountOddAux s L rem w T p par := by
  induction s with
  | nil =>
    intro L rem w T p suppK sumSC2 par allUnit
    unfold countOddSpecConeAux r6CountOddAux
    cases par
    · simp [coneAccSum]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp [coneAccSum]
  | cons si rest ih =>
    intro L rem w T p suppK sumSC2 par allUnit
    unfold countOddSpecConeAux r6CountOddAux
    have hloop : ∀ (fuel c : ℕ) (accC : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (accR : ℕ),
        coneAccSum accC ≤ accR →
        coneAccSum (countOddSpecConeLoop si rest L rem w T p suppK sumSC2 par allUnit
          (fun rem' sK' sSC' par' u' => countOddSpecConeAux rest L rem' w T p sK' sSC' par' u')
          fuel c accC) ≤
        r6CountLoop (fun r par' => r6CountOddAux rest L r w T p par') L si rem w T p par fuel c accR := by
      intro fuel; induction fuel with
      | zero => intro _ _ _ hle; exact hle
      | succ fuel ihL =>
        intro c accC accR hle
        unfold countOddSpecConeLoop r6CountLoop
        dsimp only
        split_ifs
        · refine ihL (c + 1) _ _ ?_
          rw [coneAccSum_merge]
          exact Nat.add_le_add hle (Nat.mul_le_mul_left 2 (ih L _ w T p _ _ _ _))
        · exact hle
    exact hloop rem 1 _ _ (ih L rem w T p suppK sumSC2 par allUnit)

private lemma countOddSpecCone_le_r6 (s : List ℕ) (L w T p : ℕ) :
    countOddSpecCone s L w T p ≤ r6CountOddAux s L (1000 * w) w T p false := by
  unfold countOddSpecCone
  dsimp only
  split_ifs with h0
  · exact Nat.zero_le _
  · rcases hres : countOddSpecConeAux s L (1000 * w) w T p 0 0 false true with ⟨c1, w3, w3m, w5, w5m, co⟩
    dsimp only
    have h3 := wt3ConeCap_le s.length w3 w3m (s.getD (s.length - 1) 0) w T p
    have h5 := wt5ConeCap_le s.length w5 w5m (s.getD (s.length - 1) 0) w T p
    have hsum := countOddSpecConeAux_sum_le_r6 s L (1000 * w) w T p 0 0 false true
    rw [hres] at hsum
    dsimp only [coneAccSum] at hsum
    omega

private lemma abelSCConeFastAux_le_abelSCFastAux (a : ℕ) (s Ls : List ℕ) (T p : ℕ)
    (pre : List (ℕ × ℕ × ℕ × ℕ)) :
    ∀ supAcc acc1 acc2, acc1 ≤ acc2 →
      abelSCConeFastAux a s Ls T p pre supAcc acc1 ≤ abelSCFastAux a s Ls T p pre supAcc acc2 := by
  induction pre with
  | nil => intro _ _ _ hle; exact hle
  | cons entry rest ih =>
    intro supAcc acc1 acc2 hle
    rcases entry with ⟨w, b0, b1, coeff⟩
    unfold abelSCConeFastAux abelSCFastAux
    dsimp only
    by_cases hj0 : (RelationCaps.countLe w s == 0) = true
    · simp only [hj0, ↓reduceIte]
      exact ih supAcc acc1 acc2 hle
    · simp only [hj0, Bool.false_eq_true, ↓reduceIte]
      refine ih _ _ _ (Nat.add_le_add hle (Nat.mul_le_mul_right coeff ?_))
      by_cases hL0 : (Ls.getD (RelationCaps.countLe w s) 0 == 0) = true
      · simp only [hL0, ↓reduceIte]; exact le_rfl
      · simp only [hL0, Bool.false_eq_true, ↓reduceIte]
        exact min_le_min le_rfl (countOddSpecCone_le_r6 (s.take (RelationCaps.countLe w s)) (Ls.getD (RelationCaps.countLe w s) 0) w T p)

theorem checkProfileSCCone_of_fast {r a T dNum dDen : ℕ}
    (h : checkProfileSCConeFast r a T dNum dDen = true) :
    checkProfileSCCone r a T dNum dDen = true := by
  unfold checkProfileSCConeFast at h; unfold checkProfileSCCone
  set nOdd := if a % 2 == 1 then a else a - 1
  have haux : ∀ rem maxW sumSf prodSf acc,
      prodSf = acc.prod →
      checkProfileSCConeAuxFast r a T dNum dDen (dNum * 2 ^ nOdd)
        (mkOddPrecomp a nOdd dNum dDen) rem maxW sumSf prodSf acc = true →
      checkProfileSCConeAux r a T dNum dDen nOdd rem maxW sumSf prodSf acc = true := by
    intro rem; induction rem with
    | zero =>
      intro maxW sumSf prodSf acc hprod hf
      unfold checkProfileSCConeAuxFast at hf; unfold checkProfileSCConeAux
      by_cases hskip : (sumSf < a || prodSf ≤ T) = true
      · simp [hskip]
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        by_cases hodd : (a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a) = true
        · simp only [hodd, ↓reduceIte]
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hf ⊢
          unfold checkSeqProfileSCConeFast at hf; unfold checkSeqProfileSCCone
          have hfp : acc.foldl (· * ·) 1 = prodSf := by rw [foldl_mul_eq_prod_sc, hprod]
          dsimp only at hf ⊢; rw [hfp]
          have hno : (if a % 2 == 1 then a else a - 1) = nOdd := rfl
          rw [hno, abelPureKFast_eq_sc, abelSCConeFast_eq a nOdd dNum dDen T prodSf acc] at *
          by_cases h1 : prodSf ≤ T
          · simp [h1]
          · by_cases h2 : r6AbelSum nOdd dNum dDen (cumKBound a acc) ≤ dNum * 2 ^ nOdd
            · simp [h1, h2]
            · by_cases h3 : 4 * T < prodSf
              · simpa [h1, h2, h3] using hf
              · simp only [h1, h2, h3, ↓reduceIte] at hf ⊢
                by_cases hsc : abelSCFastAux a acc ((List.range (acc.length + 1)).map fun j => if j == 0 then 0 else r6EigL j prodSf T) T prodSf (mkOddPrecomp a nOdd dNum dDen) 0 0 ≤ dNum * 2 ^ nOdd
                · have hle := abelSCConeFastAux_le_abelSCFastAux a acc
                    ((List.range (acc.length + 1)).map fun j => if j == 0 then 0 else r6EigL j prodSf T) T prodSf
                    (mkOddPrecomp a nOdd dNum dDen) 0 0 0 le_rfl
                  rw [abelSCConeFast_eq a nOdd dNum dDen T prodSf acc] at hle
                  rw [Bool.or_eq_true, decide_eq_true_eq]
                  exact Or.inl (le_trans hle hsc)
                · simp only [hsc, ↓reduceIte] at hf
                  exact hf
    | succ rem ih =>
      intro maxW sumSf prodSf acc hprod hf
      unfold checkProfileSCConeAuxFast at hf; unfold checkProfileSCConeAux
      by_cases hpr : (prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a) = true
      · simp [hpr]
      · simp only [hpr, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        by_cases hpk : (decide (rem + 1 ≤ 2) &&
            decide (abelPureKFastAux a (List.replicate (rem + 1) 3 ++ acc)
              (mkOddPrecomp a nOdd dNum dDen) 0 0 ≤ dNum * 2 ^ nOdd)) = true
        · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hpk
          rw [abelPureKFast_eq_sc] at hpk
          have hres := checkProfileSCConeAux_true_of_pureK_le r a T dNum dDen nOdd rfl (rem + 1) maxW sumSf prodSf acc hpk.2
          unfold checkProfileSCConeAux at hres
          simpa only [hpr, Bool.false_eq_true, ↓reduceIte] using hres
        · simp only [hpk, Bool.false_eq_true, ↓reduceIte] at hf
          rw [List.all_eq_true] at hf ⊢
          intro i hi
          refine ih (maxW - 2 * i) (sumSf + (maxW - 2 * i)) (prodSf * (maxW - 2 * i)) ((maxW - 2 * i) :: acc) ?_ (hf i hi)
          rw [List.prod_cons, hprod, mul_comm]
  exact haux r nOdd 0 1 [] rfl h

lemma checkProfileSCCone_of_rowRange {n r dNum dDen a : ℕ} {capFn : ℕ → ℕ → ℕ}
    (hrow : checkCapRowRangeCone n r dNum dDen capFn = true) (hra : r + 1 ≤ a) (han : a ≤ n) :
    checkProfileSCCone r a (capFn r a) dNum dDen = true := by
  unfold checkCapRowRangeCone at hrow
  have ha : a ∈ (List.range (n + 1)).drop (r + 1) :=
    List.mem_iff_getElem.mpr ⟨a - (r + 1), by simp; omega, by simp; omega⟩
  exact checkProfileSCCone_of_fast (List.all_eq_true.mp hrow a ha)

/-! ### Ultra-Fast Kernel Verifier (`checkProfileSCConeUltra`: Precomputed `caps`, Sorted `peelLe`, Early-Exit Pure-K Tail & Early-Break DFS) -/

/-- Precompute `(w, caps[0..r], abelWeightCoeff)` once per `(r, a)` where
`caps[ju] = min (2^ju) (2 * hyperplaneCapFromB01 (a - ju) b0 b1)`. -/
def mkOddPrecompUltra (r a nOdd dNum dDen : ℕ) : List (ℕ × List ℕ × ℕ) :=
  let pt := pascalTable a
  let comb := pt.getD a []
  (List.range ((nOdd - 1) / 2)).map fun i =>
    let w := 2 * i + 3
    let b0 := comb.getD w 0
    let b1 := min (maxWtCodim1Fast pt a w) b0
    let caps := (List.range (r + 1)).map fun ju =>
      if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneCapFromB01 (a - ju) b0 b1)
    (w, caps, abelWeightCoeff nOdd dNum dDen w)

/-- Peel elements `≤ w` from the front of a nondecreasing list `s`. -/
def peelLe (w : ℕ) : List ℕ → ℕ → ℕ × List ℕ
  | [], acc => (acc, [])
  | x :: xs, acc => if x ≤ w then peelLe w xs (acc + 1) else (acc, x :: xs)

/-- `O(r + nOdd)` pure-K Abel check with precomputed `caps`, sorted `peelLe`, and early fail on `rhs < abelAcc'`. -/
def abelPureKUltra (rhs : ℕ) : List (ℕ × List ℕ × ℕ) → List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, abelAcc => decide (abelAcc ≤ rhs)
  | (w, caps, coeff) :: rest, sRem, juPrev, supAcc, abelAcc =>
    let (cnt, sNext) := peelLe w sRem 0
    let ju := juPrev + cnt
    if ju == 0 then
      abelPureKUltra rhs rest sNext 0 supAcc abelAcc
    else
      let supAcc' := supAcc + caps.getD ju 0
      let mw := min (2 ^ ju) supAcc'
      let abelAcc' := abelAcc + mw * coeff
      if rhs < abelAcc' then false
      else abelPureKUltra rhs rest sNext ju supAcc' abelAcc'

/-- Lazy Theorem 3C Abel check: exits early whenever the zero-cost `pureK` tail already satisfies `≤ rhs`,
caches `(lastJu, lastL)`, and uses `r6CountOddAux` (`useCone = false`) or `countOddSpecCone` (`useCone = true`). -/
def abelLazyUltra (sFull : List ℕ) (T p rhs : ℕ) (useCone : Bool) :
    List (ℕ × List ℕ × ℕ) → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, abelAcc, _, _ => decide (abelAcc ≤ rhs)
  | (w, caps, coeff) :: rest, sRem, juPrev, supAcc, abelAcc, lastJu, lastL =>
    let (cnt, sNext) := peelLe w sRem 0
    let ju := juPrev + cnt
    if ju == 0 then
      abelLazyUltra sFull T p rhs useCone rest sNext 0 supAcc abelAcc lastJu lastL
    else
      let supAcc' := supAcc + caps.getD ju 0
      let cu := min (2 ^ ju) supAcc'
      let accWithCu := abelAcc + cu * coeff
      if abelPureKUltra rhs rest sNext ju supAcc' accWithCu then true
      else
        let L := if ju == lastJu then lastL else r6EigL ju p T
        let mw :=
          if L == 0 then cu
          else if !useCone then min cu (r6CountOddAux (sFull.take ju) L (1000 * w) w T p false)
          else min cu (countOddSpecCone (sFull.take ju) L w T p)
        let abelAcc' := abelAcc + mw * coeff
        if rhs < abelAcc' then false
        else abelLazyUltra sFull T p rhs useCone rest sNext ju supAcc' abelAcc' ju L

def checkSeqProfileSCConeUltra (a T dNum dDen rhs p : ℕ)
    (pre : List (ℕ × List ℕ × ℕ)) (s : List ℕ) : Bool :=
  if p ≤ T then true
  else if abelPureKUltra rhs pre s 0 0 0 then true
  else if 4 * T < p then checkSeqRR_20 a T dNum dDen s
  else if abelLazyUltra s T p rhs false pre s 0 0 0 0 0 then true
  else abelLazyUltra s T p rhs true pre s 0 0 0 0 0 || checkSeqRR_20 a T dNum dDen s

/-- Structural descending `w`-loop breaking immediately when `prodSf * w^(rem+1) ≤ T` or `sumSf + (rem+1) * w < a`. -/
def dfsGoUltra (step : ℕ → Bool) (rem a T sumSf prodSf : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, w =>
    if prodSf * w ^ (rem + 1) ≤ T || sumSf + (rem + 1) * w < a then true
    else if !step w then false
    else dfsGoUltra step rem a T sumSf prodSf k (w - 2)

def checkProfileSCConeAuxUltra (r a T dNum dDen rhs : ℕ)
    (pre : List (ℕ × List ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, sumSf, prodSf, acc =>
    if sumSf < a || prodSf ≤ T then true
    else
      if a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a then true
      else checkSeqProfileSCConeUltra a T dNum dDen rhs prodSf pre acc
  | rem + 1, maxW, sumSf, prodSf, acc =>
    if prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a then true
    else if decide (rem + 1 ≤ 2) && abelPureKUltra rhs pre (List.replicate (rem + 1) 3 ++ acc) 0 0 0 then true
    else
      dfsGoUltra (fun w => checkProfileSCConeAuxUltra r a T dNum dDen rhs pre rem w (sumSf + w) (prodSf * w) (w :: acc))
        rem a T sumSf prodSf ((maxW - 1) / 2) maxW

/-- Ultra-fast kernel-verified Theorem 3C profile verifier equivalent to `checkProfileSCCone`. -/
def checkProfileSCConeUltra (r a T dNum dDen : ℕ) : Bool :=
  let nOdd := if a % 2 == 1 then a else a - 1
  let rhs := dNum * 2 ^ nOdd
  let pre := mkOddPrecompUltra r a nOdd dNum dDen
  checkProfileSCConeAuxUltra r a T dNum dDen rhs pre r nOdd 0 1 []

/-- Check `checkProfileSCConeUltra r a (capFn r a) dNum dDen` across all `a ∈ {aLo, ..., aHi}`. -/
def checkCapARangeConeUltra (aLo aHi r dNum dDen : ℕ) (capFn : ℕ → ℕ → ℕ) : Bool :=
  ((List.range (aHi + 1)).drop aLo).all fun a =>
    checkProfileSCConeUltra r a (capFn r a) dNum dDen

/-- Check `checkProfileSCConeUltra r a (capFn r a) dNum dDen` across all `a ∈ {r + 1, ..., n}`. -/
def checkCapRowRangeConeUltra (n r dNum dDen : ℕ) (capFn : ℕ → ℕ → ℕ) : Bool :=
  checkCapARangeConeUltra (r + 1) n r dNum dDen capFn

private lemma peelLe_eq (w : ℕ) (sRem : List ℕ) (hs : sRem.Pairwise (· ≤ ·)) (acc : ℕ) :
    (peelLe w sRem acc).1 = acc + (sRem.filter (· ≤ w)).length ∧
    (peelLe w sRem acc).2 = sRem.filter (fun x => !(decide (x ≤ w))) := by
  induction sRem generalizing acc with
  | nil => simp [peelLe]
  | cons x xs ih =>
    have hx_le : ∀ y ∈ xs, x ≤ y := (List.pairwise_cons.mp hs).1
    have hxs : xs.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hs).2
    unfold peelLe
    by_cases hxw : x ≤ w
    · simp only [hxw, ↓reduceIte, List.filter_cons, decide_true, List.length_cons, Bool.not_true]
      obtain ⟨h1, h2⟩ := ih hxs (acc + 1)
      exact ⟨by omega, h2⟩
    · simp only [hxw, ↓reduceIte, List.filter_cons, decide_false, Bool.not_false]
      have hfil0 : xs.filter (· ≤ w) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by have := hx_le y hy; simp; omega
      have hfil1 : xs.filter (fun y => !(decide (y ≤ w))) = xs :=
        List.filter_eq_self.mpr fun y hy => by have := hx_le y hy; simp; omega
      simp [hfil0, hfil1]

private lemma filter_step_le_length (s : List ℕ) {wPrev w : ℕ} (hle : wPrev ≤ w) :
    (s.filter (· ≤ wPrev)).length +
      ((s.filter (fun x => !(decide (x ≤ wPrev)))).filter (· ≤ w)).length =
    (s.filter (· ≤ w)).length := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases h1 : x ≤ wPrev
    · have h2 : x ≤ w := le_trans h1 hle
      simp only [h1, h2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · by_cases h2 : x ≤ w
      · simp only [h1, h2, decide_false, decide_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.filter_cons]
        omega
      · simp only [h1, h2, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
        exact ih

private lemma filter_step_gt_eq (s : List ℕ) {wPrev w : ℕ} (hle : wPrev ≤ w) :
    (s.filter (fun x => !(decide (x ≤ wPrev)))).filter (fun x => !(decide (x ≤ w))) =
    s.filter (fun x => !(decide (x ≤ w))) := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases h1 : x ≤ wPrev
    · have h2 : x ≤ w := le_trans h1 hle
      simp [h1, h2, ih]
    · by_cases h2 : x ≤ w
      · simp [h1, h2, ih]
      · simp [h1, h2, ih]

private lemma mkOddPrecompUltra_caps_getD (r a w ju : ℕ) (hju : ju ≤ r) :
    (((List.range (r + 1)).map fun j =>
        if j == 0 then 0 else min (2 ^ j) (2 * hyperplaneCapFromB01 (a - j)
          (((pascalTable a).getD a []).getD w 0)
          (min (maxWtCodim1Fast (pascalTable a) a w) (((pascalTable a).getD a []).getD w 0)))).getD ju 0) =
      if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneOddWtCap a (a - ju) w) := by
  have hlt : ju < r + 1 := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
  change (if ju == 0 then 0 else min (2 ^ ju) (2 * hyperplaneCapFromB01 (a - ju)
    (((pascalTable a).getD a []).getD w 0)
    (min (maxWtCodim1Fast (pascalTable a) a w) (((pascalTable a).getD a []).getD w 0)))) = _
  rw [pascalTable_getD_sc a a w le_rfl, maxWtCodim1Fast_eq_sc a w]; split_ifs <;> rfl

private lemma abelPureKUltra_sound_aux {r a nOdd dNum dDen rhs : ℕ} {s : List ℕ}
    (hs_len : s.length ≤ r) (hs_sort : s.Pairwise (· ≤ ·)) :
    ∀ m k sRem juPrev supAcc abelAcc,
      k + m = (nOdd - 1) / 2 →
      sRem = s.filter (fun x => !(decide (x ≤ 2 * k + 1))) →
      juPrev = (s.filter (· ≤ 2 * k + 1)).length →
      supAcc = supSumPrefixSC a s k →
      abelPureKUltra rhs ((mkOddPrecompUltra r a nOdd dNum dDen).drop k) sRem juPrev supAcc abelAcc = true →
      abelAcc + (((List.range ((nOdd - 1) / 2)).drop k).map fun i =>
        let w := 2 * i + 3
        cumKBound a s w * abelWeightCoeff nOdd dNum dDen w).sum ≤ rhs := by
  intro m; induction m with
  | zero =>
    intro k sRem juPrev supAcc abelAcc hkm _ _ _ hret
    have hk : (nOdd - 1) / 2 ≤ k := by omega
    rw [List.drop_eq_nil_of_le (by simpa [mkOddPrecompUltra] using hk)] at hret
    rw [List.drop_eq_nil_of_le (by simpa using hk)]
    simp only [abelPureKUltra, decide_eq_true_eq] at hret
    simpa using hret
  | succ m ih =>
    intro k sRem juPrev supAcc abelAcc hkm hsRem hjuPrev hsup hret
    have hk_lt : k < (nOdd - 1) / 2 := by omega
    have hdropR := list_range_drop_cons_sc hk_lt
    have hdropP : (mkOddPrecompUltra r a nOdd dNum dDen).drop k =
        (2 * k + 3,
          (List.range (r + 1)).map (fun j =>
            if j == 0 then 0 else min (2 ^ j) (2 * hyperplaneCapFromB01 (a - j)
              (((pascalTable a).getD a []).getD (2 * k + 3) 0)
              (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3))
                (((pascalTable a).getD a []).getD (2 * k + 3) 0)))),
          abelWeightCoeff nOdd dNum dDen (2 * k + 3)) ::
          (mkOddPrecompUltra r a nOdd dNum dDen).drop (k + 1) := by
      dsimp only [mkOddPrecompUltra]; rw [← List.map_drop, hdropR, List.map_cons, List.map_drop]
    rw [hdropP] at hret; unfold abelPureKUltra at hret
    rw [hdropR, List.map_cons, List.sum_cons]
    have hsRem_sort : sRem.Pairwise (· ≤ ·) := hsRem ▸ hs_sort.filter _
    obtain ⟨hpeel1, hpeel2⟩ := peelLe_eq (2 * k + 3) sRem hsRem_sort 0
    rcases hpeel_eq : peelLe (2 * k + 3) sRem 0 with ⟨cnt, sNext⟩
    rw [hpeel_eq] at hpeel1 hpeel2; dsimp only at hpeel1 hpeel2
    have hju_eq : juPrev + cnt = (s.filter (· ≤ 2 * k + 3)).length := by
      rw [hpeel1, zero_add, hjuPrev, hsRem]
      exact filter_step_le_length s (by omega)
    have hsNext_eq : sNext = s.filter (fun x => !(decide (x ≤ 2 * k + 3))) := by
      rw [hpeel2, hsRem]; exact filter_step_gt_eq s (by omega)
    have hju_le_r : (s.filter (· ≤ 2 * k + 3)).length ≤ r :=
      le_trans (List.length_filter_le _ _) hs_len
    have hk3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    dsimp only at hret
    rw [hpeel_eq] at hret
    dsimp only at hret
    rw [hju_eq, hsNext_eq] at hret
    by_cases hj0 : ((s.filter (· ≤ 2 * k + 3)).length == 0) = true
    · simp only [hj0, ↓reduceIte] at hret
      have hju0 : (s.filter (· ≤ 2 * k + 3)).length = 0 := by simpa using hj0
      have hsup1 : supAcc = supSumPrefixSC a s (k + 1) := by
        rw [hsup]; unfold supSumPrefixSC
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        simp [hju0]
      have hcum0 : cumKBound a s (2 * k + 3) = 0 := by rw [cumKBound_eq_supSum_sc]; simp [hju0]
      have hstep := ih (k + 1) _ 0 supAcc abelAcc (by omega)
        (by rw [hk3]) (by rw [hk3, hju0]) hsup1 hret
      dsimp only; rw [hcum0, zero_mul, zero_add]; exact hstep
    · simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hret
      have hju_nz : (s.filter (· ≤ 2 * k + 3)).length ≠ 0 := by simpa using hj0
      have hcap := mkOddPrecompUltra_caps_getD r a (2 * k + 3) (s.filter (· ≤ 2 * k + 3)).length hju_le_r
      simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hcap
      rw [hcap] at hret
      have hsup1 : supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
            (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)) =
          supSumPrefixSC a s (k + 1) := by
        rw [hsup]; unfold supSumPrefixSC
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        simp [hju_nz]
      have hcum_eq : cumKBound a s (2 * k + 3) =
          min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
            (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
              (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3))) := by
        rw [cumKBound_eq_supSum_sc, hsup1]; simp [hju_nz]
      by_cases hov : rhs < abelAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
          (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
            (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3))) *
          abelWeightCoeff nOdd dNum dDen (2 * k + 3)
      · simp [hov] at hret
      · simp only [hov, ↓reduceIte] at hret
        have hstep := ih (k + 1) _ _ _ _ (by omega) (by rw [hk3]) (by rw [hk3]) hsup1 hret
        dsimp only; rw [hcum_eq, ← add_assoc]; exact hstep

private lemma abelPureKUltra_sound {r a nOdd dNum dDen rhs : ℕ} {s : List ℕ}
    (hs_len : s.length ≤ r) (hs_sort : s.Pairwise (· ≤ ·)) (hs3 : ∀ x ∈ s, 3 ≤ x)
    (hret : abelPureKUltra rhs (mkOddPrecompUltra r a nOdd dNum dDen) s 0 0 0 = true) :
    r6AbelSum nOdd dNum dDen (cumKBound a s) ≤ rhs := by
  have hf0 : s.filter (· ≤ 1) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by have := hs3 x hx; simp; omega
  have hf1 : s.filter (fun x => !(decide (x ≤ 1))) = s :=
    List.filter_eq_self.mpr fun x hx => by have := hs3 x hx; simp; omega
  have h0 := abelPureKUltra_sound_aux (nOdd := nOdd) hs_len hs_sort ((nOdd - 1) / 2) 0 s 0 0 0
    (by simp) (by simpa using hf1.symm) (by simp [hf0]) (by simp [supSumPrefixSC]) (by simpa using hret)
  simp only [List.drop_zero, zero_add] at h0
  rw [← r6AbelSum_eq_map_sum_sc]
  exact h0

private lemma abelLazyUltra_sound {r a nOdd dNum dDen T p rhs : ℕ} {s : List ℕ} {useCone : Bool}
    (hs_len : s.length = r) (hs_sort : s.Pairwise (· ≤ ·)) (hs3 : ∀ x ∈ s, 3 ≤ x)
    (hret : abelLazyUltra s T p rhs useCone (mkOddPrecompUltra r a nOdd dNum dDen) s 0 0 0 0 0 = true) :
    let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
    r6AbelSum nOdd dNum dDen (fun w =>
      let jw := (s.filter (· ≤ w)).length
      let cu := cumKBound a s w
      if jw == 0 then 0
      else
        let L := Ls.getD jw 0
        if L == 0 then cu
        else min cu (countOddSpecCone (s.take jw) L w T p)) ≤ rhs := by
  let Ls := (List.range (r + 1)).map (fun j => if j == 0 then 0 else r6EigL j p T)
  let Md1 : ℕ → ℕ := fun w =>
    let jw := (s.filter (· ≤ w)).length
    let cu := cumKBound a s w
    if jw == 0 then 0
    else
      let L := Ls.getD jw 0
      if L == 0 then cu
      else min cu (countOddSpecCone (s.take jw) L w T p)
  have hMd1_le_cum : ∀ w, Md1 w ≤ cumKBound a s w := fun w => by
    dsimp only [Md1]
    split_ifs with h1 h2
    · exact Nat.zero_le _
    · exact le_rfl
    · exact min_le_left _ _
  have hgen : ∀ m k sRem juPrev supAcc abelAcc lastJu lastL,
      k + m = (nOdd - 1) / 2 →
      sRem = s.filter (fun x => !(decide (x ≤ 2 * k + 1))) →
      juPrev = (s.filter (· ≤ 2 * k + 1)).length →
      supAcc = supSumPrefixSC a s k →
      (lastJu = 0 ∨ lastL = r6EigL lastJu p T) →
      abelLazyUltra s T p rhs useCone ((mkOddPrecompUltra r a nOdd dNum dDen).drop k)
        sRem juPrev supAcc abelAcc lastJu lastL = true →
      abelAcc + (((List.range ((nOdd - 1) / 2)).drop k).map fun i =>
        let w := 2 * i + 3
        Md1 w * abelWeightCoeff nOdd dNum dDen w).sum ≤ rhs := by
    intro m; induction m with
    | zero =>
      intro k sRem juPrev supAcc abelAcc lastJu lastL hkm _ _ _ _ hret
      have hk : (nOdd - 1) / 2 ≤ k := by omega
      rw [List.drop_eq_nil_of_le (by simpa [mkOddPrecompUltra] using hk)] at hret
      rw [List.drop_eq_nil_of_le (by simpa using hk)]
      simp only [abelLazyUltra, decide_eq_true_eq] at hret
      simpa using hret
    | succ m ih =>
      intro k sRem juPrev supAcc abelAcc lastJu lastL hkm hsRem hjuPrev hsup hlast hret
      have hk_lt : k < (nOdd - 1) / 2 := by omega
      have hdropR := list_range_drop_cons_sc hk_lt
      have hdropP : (mkOddPrecompUltra r a nOdd dNum dDen).drop k =
          (2 * k + 3,
            (List.range (r + 1)).map (fun j =>
              if j == 0 then 0 else min (2 ^ j) (2 * hyperplaneCapFromB01 (a - j)
                (((pascalTable a).getD a []).getD (2 * k + 3) 0)
                (min (maxWtCodim1Fast (pascalTable a) a (2 * k + 3))
                  (((pascalTable a).getD a []).getD (2 * k + 3) 0)))),
            abelWeightCoeff nOdd dNum dDen (2 * k + 3)) ::
            (mkOddPrecompUltra r a nOdd dNum dDen).drop (k + 1) := by
        dsimp only [mkOddPrecompUltra]; rw [← List.map_drop, hdropR, List.map_cons, List.map_drop]
      rw [hdropP] at hret; unfold abelLazyUltra at hret
      rw [hdropR, List.map_cons, List.sum_cons]
      have hsRem_sort : sRem.Pairwise (· ≤ ·) := hsRem ▸ hs_sort.filter _
      obtain ⟨hpeel1, hpeel2⟩ := peelLe_eq (2 * k + 3) sRem hsRem_sort 0
      rcases hpeel_eq : peelLe (2 * k + 3) sRem 0 with ⟨cnt, sNext⟩
      rw [hpeel_eq] at hpeel1 hpeel2; dsimp only at hpeel1 hpeel2
      have hju_eq : juPrev + cnt = (s.filter (· ≤ 2 * k + 3)).length := by
        rw [hpeel1, zero_add, hjuPrev, hsRem]
        exact filter_step_le_length s (by omega)
      have hsNext_eq : sNext = s.filter (fun x => !(decide (x ≤ 2 * k + 3))) := by
        rw [hpeel2, hsRem]; exact filter_step_gt_eq s (by omega)
      have hju_le_r : (s.filter (· ≤ 2 * k + 3)).length ≤ r :=
        le_trans (List.length_filter_le _ _) (le_of_eq hs_len)
      have hk3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      dsimp only at hret
      rw [hpeel_eq] at hret
      dsimp only at hret
      rw [hju_eq, hsNext_eq] at hret
      by_cases hj0 : ((s.filter (· ≤ 2 * k + 3)).length == 0) = true
      · simp only [hj0, ↓reduceIte] at hret
        have hju0 : (s.filter (· ≤ 2 * k + 3)).length = 0 := by simpa using hj0
        have hsup1 : supAcc = supSumPrefixSC a s (k + 1) := by
          rw [hsup]; unfold supSumPrefixSC
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          simp [hju0]
        have hMd0 : Md1 (2 * k + 3) = 0 := by dsimp only [Md1]; simp [hju0]
        have hstep := ih (k + 1) _ 0 supAcc abelAcc lastJu lastL (by omega)
          (by rw [hk3]) (by rw [hk3, hju0]) hsup1 hlast hret
        dsimp only; rw [hMd0, zero_mul, zero_add]; exact hstep
      · simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hret
        have hju_nz : (s.filter (· ≤ 2 * k + 3)).length ≠ 0 := by simpa using hj0
        have hcap := mkOddPrecompUltra_caps_getD r a (2 * k + 3) (s.filter (· ≤ 2 * k + 3)).length hju_le_r
        simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hcap
        rw [hcap] at hret
        have hsup1 : supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
              (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)) =
            supSumPrefixSC a s (k + 1) := by
          rw [hsup]; unfold supSumPrefixSC
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          simp [hju_nz]
        have hcum_eq : cumKBound a s (2 * k + 3) =
            min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
              (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
                (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3))) := by
          rw [cumKBound_eq_supSum_sc, hsup1]; simp [hju_nz]
        set cu := min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
          (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
            (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)))
        by_cases hearly : abelPureKUltra rhs ((mkOddPrecompUltra r a nOdd dNum dDen).drop (k + 1))
            (s.filter (fun x => !(decide (x ≤ 2 * k + 3)))) (s.filter (· ≤ 2 * k + 3)).length
            (supAcc + min (2 ^ (s.filter (· ≤ 2 * k + 3)).length)
              (2 * hyperplaneOddWtCap a (a - (s.filter (· ≤ 2 * k + 3)).length) (2 * k + 3)))
            (abelAcc + cu * abelWeightCoeff nOdd dNum dDen (2 * k + 3)) = true
        · have hpk := abelPureKUltra_sound_aux (le_of_eq hs_len) hs_sort m (k + 1) _ _ _ _
            (by omega) (by rw [hk3]) (by rw [hk3]) hsup1 hearly
          have htail_le : (((List.range ((nOdd - 1) / 2)).drop (k + 1)).map fun i =>
              Md1 (2 * i + 3) * abelWeightCoeff nOdd dNum dDen (2 * i + 3)).sum ≤
            (((List.range ((nOdd - 1) / 2)).drop (k + 1)).map fun i =>
              cumKBound a s (2 * i + 3) * abelWeightCoeff nOdd dNum dDen (2 * i + 3)).sum := by
            clear hpk hearly hret hlast ih
            induction ((List.range ((nOdd - 1) / 2)).drop (k + 1)) with
            | nil => simp
            | cons x xs ihxs =>
              simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add (Nat.mul_le_mul_right _ (hMd1_le_cum _)) ihxs
          have hhd_le : Md1 (2 * k + 3) ≤ cu := by rw [← hcum_eq]; exact hMd1_le_cum _
          have hmul_le := Nat.mul_le_mul_right (abelWeightCoeff nOdd dNum dDen (2 * k + 3)) hhd_le
          dsimp only at hpk ⊢; omega
        · simp only [hearly, Bool.false_eq_true, ↓reduceIte] at hret
          set ju := (s.filter (· ≤ 2 * k + 3)).length
          have hL_eq : (if ju == lastJu then lastL else r6EigL ju p T) = r6EigL ju p T := by
            by_cases hje : (ju == lastJu) = true
            · have heq : ju = lastJu := by simpa using hje
              simp only [hje, ↓reduceIte]
              rcases hlast with h0 | hL
              · omega
              · rw [hL, heq]
            · simp [hje]
          have hLs_get : Ls.getD ju 0 = r6EigL ju p T := by
            dsimp only [Ls]
            have hlt : ju < r + 1 := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
            change (if (ju == 0) = true then 0 else r6EigL ju p T) = r6EigL ju p T
            have hne : (ju == 0) = false := beq_false_of_ne hju_nz
            simp [hne]
          rw [hL_eq] at hret
          set L := r6EigL ju p T
          set mw := if L == 0 then cu
            else if !useCone then min cu (r6CountOddAux (s.take ju) L (1000 * (2 * k + 3)) (2 * k + 3) T p false)
            else min cu (countOddSpecCone (s.take ju) L (2 * k + 3) T p)
          have hMd_le_mw : Md1 (2 * k + 3) ≤ mw := by
            dsimp only [Md1, mw]
            have hju_beq_f : ((s.filter (· ≤ 2 * k + 3)).length == 0) = false := beq_false_of_ne hju_nz
            simp only [hju_beq_f, Bool.false_eq_true, ↓reduceIte]
            change (if (Ls.getD ju 0 == 0) = true then cumKBound a s (2 * k + 3)
              else min (cumKBound a s (2 * k + 3)) (countOddSpecCone (s.take ju) (Ls.getD ju 0) (2 * k + 3) T p)) ≤ _
            rw [hLs_get, hcum_eq]
            by_cases hL0 : (L == 0) = true
            · simp [hL0]
            · simp only [hL0, Bool.false_eq_true, ↓reduceIte]
              cases useCone
              · simp only [Bool.not_false, ↓reduceIte]
                exact min_le_min le_rfl (countOddSpecCone_le_r6 (s.take ju) L (2 * k + 3) T p)
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact le_rfl
          by_cases hov : rhs < abelAcc + mw * abelWeightCoeff nOdd dNum dDen (2 * k + 3)
          · simp [hov] at hret
          · simp only [hov, ↓reduceIte] at hret
            have hstep := ih (k + 1) _ _ _ _ ju L (by omega) (by rw [hk3]) (by rw [hk3]) hsup1 (Or.inr rfl) hret
            have hmul_le := Nat.mul_le_mul_right (abelWeightCoeff nOdd dNum dDen (2 * k + 3)) hMd_le_mw
            dsimp only at hstep ⊢; omega
  have hf0 : s.filter (· ≤ 1) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by have := hs3 x hx; simp; omega
  have hf1 : s.filter (fun x => !(decide (x ≤ 1))) = s :=
    List.filter_eq_self.mpr fun x hx => by have := hs3 x hx; simp; omega
  have h0 := hgen ((nOdd - 1) / 2) 0 s 0 0 0 0 0 (by simp)
    (by simpa using hf1.symm) (by simp [hf0]) (by simp [supSumPrefixSC]) (Or.inl rfl) (by simpa using hret)
  simp only [List.drop_zero, zero_add] at h0
  dsimp only
  rw [← r6AbelSum_eq_map_sum_sc]
  exact h0

private lemma checkProfileSCConeAux_true_of_pruned {r a T dNum dDen nOdd rem w sumSf prodSf : ℕ}
    {acc : List ℕ} (hpr : prodSf * w ^ (rem + 1) ≤ T ∨ sumSf + (rem + 1) * w < a) :
    checkProfileSCConeAux r a T dNum dDen nOdd rem w (sumSf + w) (prodSf * w) (w :: acc) = true := by
  cases rem with
  | zero =>
    unfold checkProfileSCConeAux
    rcases hpr with h1 | h2
    · have h1' : prodSf * w ≤ T := by simpa using h1
      simp [h1']
    · have h2' : sumSf + w < a := by omega
      simp [h2']
  | succ rem' =>
    unfold checkProfileSCConeAux
    have hpow : prodSf * w * w ^ (rem' + 1) = prodSf * w ^ (rem' + 1 + 1) := by ring
    have hsum : sumSf + w + (rem' + 1) * w = sumSf + (rem' + 1 + 1) * w := by ring
    rw [hpow, hsum]
    rcases hpr with h1 | h2
    · simp [h1]
    · simp [h2]

private lemma dfsGoUltra_spec (step : ℕ → Bool) (rem a T sumSf prodSf : ℕ) :
    ∀ k maxW,
      dfsGoUltra step rem a T sumSf prodSf k maxW = true →
      ∀ i < k,
        (prodSf * (maxW - 2 * i) ^ (rem + 1) ≤ T ∨ sumSf + (rem + 1) * (maxW - 2 * i) < a) ∨
        step (maxW - 2 * i) = true := by
  intro k; induction k with
  | zero => intro _ _ i hi; omega
  | succ k ih =>
    intro maxW hgo i hi
    unfold dfsGoUltra at hgo
    by_cases hbr : (prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a) = true
    · left
      have hw_le : maxW - 2 * i ≤ maxW := Nat.sub_le _ _
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbr
      rcases hbr with h1 | h2
      · left; exact le_trans (Nat.mul_le_mul_left prodSf (Nat.pow_le_pow_left hw_le _)) h1
      · right; exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw_le) sumSf) h2
    · simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hgo
      by_cases hst : step maxW = true
      · simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgo
        cases i with
        | zero => right; simpa using hst
        | succ i' =>
          have hsub : maxW - 2 * (i' + 1) = (maxW - 2) - 2 * i' := by omega
          rw [hsub]
          exact ih (maxW - 2) hgo i' (by omega)
      · have hstf : step maxW = false := Bool.eq_false_iff.mpr hst
        simp [hstf] at hgo

theorem checkProfileSCCone_of_ultra {r a T dNum dDen : ℕ}
    (h : checkProfileSCConeUltra r a T dNum dDen = true) :
    checkProfileSCCone r a T dNum dDen = true := by
  unfold checkProfileSCConeUltra at h; unfold checkProfileSCCone
  set nOdd := if a % 2 == 1 then a else a - 1
  have haux : ∀ rem maxW sumSf prodSf acc,
      rem + acc.length = r →
      prodSf = acc.prod →
      acc.Pairwise (· ≤ ·) →
      (∀ x ∈ acc, maxW ≤ x) →
      (∀ x ∈ acc, 3 ≤ x) →
      checkProfileSCConeAuxUltra r a T dNum dDen (dNum * 2 ^ nOdd)
        (mkOddPrecompUltra r a nOdd dNum dDen) rem maxW sumSf prodSf acc = true →
      checkProfileSCConeAux r a T dNum dDen nOdd rem maxW sumSf prodSf acc = true := by
    intro rem; induction rem with
    | zero =>
      intro maxW sumSf prodSf acc hlen hprod hsort _ h3 hu
      unfold checkProfileSCConeAuxUltra at hu; unfold checkProfileSCConeAux
      by_cases hskip : (sumSf < a || prodSf ≤ T) = true
      · simp [hskip]
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hu ⊢
        by_cases hodd : (a % 2 == 1 && 2 ≤ r && acc.getD (r - 2) 0 == a) = true
        · simp only [hodd, ↓reduceIte]
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hu ⊢
          unfold checkSeqProfileSCConeUltra at hu; unfold checkSeqProfileSCCone
          have hfp : acc.foldl (· * ·) 1 = prodSf := by rw [foldl_mul_eq_prod_sc, hprod]
          have hacc_len : acc.length = r := by omega
          dsimp only at hu ⊢; rw [hfp]
          have hno : (if a % 2 == 1 then a else a - 1) = nOdd := rfl
          rw [hno]
          by_cases h1 : prodSf ≤ T
          · simp [h1]
          · simp only [h1, ↓reduceIte] at hu ⊢
            by_cases hpk : abelPureKUltra (dNum * 2 ^ nOdd) (mkOddPrecompUltra r a nOdd dNum dDen) acc 0 0 0 = true
            · have hpk' := abelPureKUltra_sound (le_of_eq hacc_len) hsort h3 hpk
              simp [hpk']
            · simp only [hpk, Bool.false_eq_true, ↓reduceIte] at hu
              by_cases h2 : r6AbelSum nOdd dNum dDen (cumKBound a acc) ≤ dNum * 2 ^ nOdd
              · simp [h2]
              · simp only [h2, ↓reduceIte]
                by_cases h3' : 4 * T < prodSf
                · simpa [h3'] using hu
                · simp only [h3', ↓reduceIte] at hu ⊢
                  by_cases hl0 : abelLazyUltra acc T prodSf (dNum * 2 ^ nOdd) false
                      (mkOddPrecompUltra r a nOdd dNum dDen) acc 0 0 0 0 0 = true
                  · have hl0' := abelLazyUltra_sound hacc_len hsort h3 hl0
                    rw [hacc_len, Bool.or_eq_true, decide_eq_true_eq]
                    exact Or.inl hl0'
                  · simp only [hl0, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hu
                    rw [hacc_len, Bool.or_eq_true, decide_eq_true_eq]
                    rcases hu with hl1 | hrr
                    · exact Or.inl (abelLazyUltra_sound hacc_len hsort h3 hl1)
                    · exact Or.inr hrr
    | succ rem ih =>
      intro maxW sumSf prodSf acc hlen hprod hsort hmax h3 hu
      unfold checkProfileSCConeAuxUltra at hu; unfold checkProfileSCConeAux
      by_cases hpr : (prodSf * maxW ^ (rem + 1) ≤ T || sumSf + (rem + 1) * maxW < a) = true
      · simp [hpr]
      · simp only [hpr, Bool.false_eq_true, ↓reduceIte] at hu ⊢
        by_cases hpk : (decide (rem + 1 ≤ 2) &&
            abelPureKUltra (dNum * 2 ^ nOdd) (mkOddPrecompUltra r a nOdd dNum dDen)
              (List.replicate (rem + 1) 3 ++ acc) 0 0 0) = true
        · rw [Bool.and_eq_true, decide_eq_true_eq] at hpk
          have hrep_len : (List.replicate (rem + 1) 3 ++ acc).length ≤ r := by simp; omega
          have hrep_sort : (List.replicate (rem + 1) 3 ++ acc).Pairwise (· ≤ ·) := by
            rw [List.pairwise_append]
            refine ⟨by simp [List.pairwise_replicate], hsort, fun x hx y hy => ?_⟩
            have hx3 : x = 3 := (List.mem_replicate.mp hx).2
            rw [hx3]; exact h3 y hy
          have hrep_3 : ∀ x ∈ List.replicate (rem + 1) 3 ++ acc, 3 ≤ x := fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · rw [(List.mem_replicate.mp h1).2]
            · exact h3 x h2
          have hpk' := abelPureKUltra_sound hrep_len hrep_sort hrep_3 hpk.2
          have hres := checkProfileSCConeAux_true_of_pureK_le r a T dNum dDen nOdd rfl (rem + 1) maxW sumSf prodSf acc hpk'
          unfold checkProfileSCConeAux at hres
          simpa only [hpr, Bool.false_eq_true, ↓reduceIte] using hres
        · simp only [hpk, Bool.false_eq_true, ↓reduceIte] at hu
          rw [List.all_eq_true]
          intro i hi
          have hi_lt : i < (maxW - 1) / 2 := List.mem_range.mp hi
          rcases dfsGoUltra_spec _ rem a T sumSf prodSf ((maxW - 1) / 2) maxW hu i hi_lt with hpr_i | hstep_i
          · exact checkProfileSCConeAux_true_of_pruned hpr_i
          · set w := maxW - 2 * i
            have hw3 : 3 ≤ w := by omega
            have hw_le_max : w ≤ maxW := Nat.sub_le _ _
            refine ih w (sumSf + w) (prodSf * w) (w :: acc) (by simp; omega)
              (by rw [List.prod_cons, hprod, mul_comm])
              (List.pairwise_cons.mpr ⟨fun y hy => le_trans hw_le_max (hmax y hy), hsort⟩)
              (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact le_rfl; exact le_trans hw_le_max (hmax y hy'))
              (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact hw3; exact h3 y hy')
              hstep_i
  exact haux r nOdd 0 1 [] (by simp) rfl List.Pairwise.nil (by simp) (by simp) h

lemma checkProfileSCCone_of_aRangeUltra {aLo aHi r dNum dDen a : ℕ} {capFn : ℕ → ℕ → ℕ}
    (hrow : checkCapARangeConeUltra aLo aHi r dNum dDen capFn = true) (hlo : aLo ≤ a) (hhi : a ≤ aHi) :
    checkProfileSCCone r a (capFn r a) dNum dDen = true := by
  unfold checkCapARangeConeUltra at hrow
  have ha : a ∈ (List.range (aHi + 1)).drop aLo :=
    List.mem_iff_getElem.mpr ⟨a - aLo, by simp; omega, by simp; omega⟩
  exact checkProfileSCCone_of_ultra (List.all_eq_true.mp hrow a ha)

lemma checkProfileSCCone_of_rowRangeUltra {n r dNum dDen a : ℕ} {capFn : ℕ → ℕ → ℕ}
    (hrow : checkCapRowRangeConeUltra n r dNum dDen capFn = true) (hra : r + 1 ≤ a) (han : a ≤ n) :
    checkProfileSCCone r a (capFn r a) dNum dDen = true :=
  checkProfileSCCone_of_aRangeUltra hrow hra han

end ProfileVerifierCone

/-! ## Part 4b: Kernel-Verified Universal `scCapCone{12..20}` Tables (`k = 13..21`) -/

section VerifiedConeCaps

/-- Degree-6 `rieszDelta` lower bound at `n = 12` (`2230 / 1000`). -/
theorem rieszDelta_twelve_ge : (((2230 / 1000 : ℚ)) : ℝ) ≤ rieszDelta 12 := by
  refine rieszDelta_ge_of_hi (n := 12)
    (x_hi := 6283186 / 13000000) (d_lo := 2230 / 1000) (by omega)
    (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
  have hpi := Real.pi_lt_d6
  push_cast; linarith

/-- Kernel-verified Theorem 3C Spectral-Cone Gram-determinant caps (`n = 12`, `k = 13`, `r = 3..9`, `a = r+1..12`),
computed at `rieszDelta 12 >= 2230/1000`. -/
def scCapCone12 (r a : ℕ) : ℕ :=
  match r with
  | 3 => lookupCap a [(4, 27), (5, 45), (6, 50), (7, 63), (8, 63), (9, 81), (10, 81), (11, 99), (12, 99)]
  | 4 => lookupCap a [(5, 135), (6, 375), (7, 525), (8, 658), (9, 675), (10, 729), (11, 891), (12, 1089)]
  | 5 => lookupCap a [(6, 3125), (7, 3276), (8, 4913), (9, 6387), (10, 8834), (11, 8834), (12, 11979)]
  | 6 => lookupCap a [(7, 21875), (8, 36015), (9, 52639), (10, 79506), (11, 117514), (12, 131769)]
  | 7 => lookupCap a [(8, 252105), (9, 408217), (10, 715547), (11, 1312334), (12, 1732874)]
  | 8 => lookupCap a [(9, 3376899), (10, 6439923), (11, 11811006), (12, 19061605)]
  | 9 => lookupCap a [(10, 57959304), (11, 108064335), (12, 209677651)]
  | _ => 0

/-- Kernel-verified Theorem 3C Spectral-Cone Gram-determinant caps (`n = 13`, `k = 14`, `r = 3..9`, `a = r+1..13`),
computed at `rieszDelta 13 >= 3097/1000`. -/
def scCapCone13 (r a : ℕ) : ℕ :=
  match r with
  | 3 => lookupCap a [(4, 27), (5, 45), (6, 45), (7, 63), (8, 63), (9, 70), (10, 70), (11, 77), (12, 77), (13, 80)]
  | 4 => lookupCap a [(5, 135), (6, 247), (7, 346), (8, 441), (9, 567), (10, 729), (11, 891), (12, 999), (13, 1053)]
  | 5 => lookupCap a [(6, 1875), (7, 2625), (8, 3853), (9, 4953), (10, 6561), (11, 8019), (12, 10981), (13, 13524)]
  | 6 => lookupCap a [(7, 16379), (8, 26966), (9, 44217), (10, 59049), (11, 84561), (12, 131769), (13, 152959)]
  | 7 => lookupCap a [(8, 188762), (9, 371839), (10, 531441), (11, 930168), (12, 1506976), (13, 1712997)]
  | 8 => lookupCap a [(9, 2862808), (10, 4782969), (11, 9853776), (12, 19061605), (13, 22527351)]
  | 9 => lookupCap a [(10, 43046721), (11, 101601435), (12, 209677651), (13, 247800860)]
  | _ => 0

/-- Kernel-verified Theorem 3C Spectral-Cone Gram-determinant caps (`n = 14`, `k = 15`, `r = 3..9`, `a = r+1..14`),
computed at `rieszDelta 14 >= 4066/1000`. -/
def scCapCone14 (r a : ℕ) : ℕ :=
  match r with
  | 3 => lookupCap a [(4, 27), (5, 45), (6, 45), (7, 45), (8, 45), (9, 45), (10, 45), (11, 45), (12, 0), (13, 0), (14, 0)]
  | 4 => lookupCap a [(5, 135), (6, 225), (7, 315), (8, 360), (9, 463), (10, 463), (11, 495), (12, 495), (13, 585), (14, 585)]
  | 5 => lookupCap a [(6, 1234), (7, 2142), (8, 2752), (9, 4202), (10, 5669), (11, 5718), (12, 5718), (13, 6435), (14, 7605)]
  | 6 => lookupCap a [(7, 16066), (8, 21609), (9, 37816), (10, 51019), (11, 62356), (12, 76213), (13, 80831), (14, 98865)]
  | 7 => lookupCap a [(8, 158474), (9, 309741), (10, 459166), (11, 668204), (12, 944054), (13, 1158918), (14, 1285245)]
  | 8 => lookupCap a [(9, 2711458), (10, 4132486), (11, 7350241), (12, 15944050), (13, 16576735), (14, 19061605)]
  | 9 => lookupCap a [(10, 37192367), (11, 67615767), (12, 175384541), (13, 215497548), (14, 352288711)]
  | _ => 0

/-- Kernel-verified Theorem 3C Spectral-Cone Gram-determinant caps (`n = 15`, `k = 16`, `r = 4..9`, `a = r+1..15`),
computed at `rieszDelta 15 >= 5137/1000`. -/
def scCapCone15 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 225), (7, 280), (8, 360), (9, 360), (10, 360), (11, 360), (12, 360), (13, 360), (14, 360), (15, 360)]
  | 5 => lookupCap a [(6, 1234), (7, 1727), (8, 2518), (9, 3465), (10, 3465), (11, 3960), (12, 3960), (13, 4680), (14, 4680), (15, 5396)]
  | 6 => lookupCap a [(7, 10706), (8, 17626), (9, 31181), (10, 41316), (11, 50133), (12, 53236), (13, 62915), (14, 62915), (15, 70194)]
  | 7 => lookupCap a [(8, 123379), (9, 264711), (10, 371839), (11, 551463), (12, 819927), (13, 819927), (14, 946312), (15, 1127591)]
  | 8 => lookupCap a [(9, 2230263), (10, 3346545), (11, 5690262), (12, 15944050), (13, 15944050), (14, 15944050), (15, 16913858)]
  | 9 => lookupCap a [(10, 30118897), (11, 51546446), (12, 175384541), (13, 207272639), (14, 352288711), (15, 352288711)]
  | _ => 0

/-- Kernel-verified Theorem 3C Spectral-Cone Gram-determinant caps (`n = 16`, `k = 17`, `r = 4..9`, `a = r+1..16`),
computed at `rieszDelta 16 >= 6308/1000`. -/
def scCapCone16 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 166), (7, 232), (8, 280), (9, 280), (10, 280), (11, 280), (12, 280), (13, 280), (14, 280), (15, 280), (16, 280)]
  | 5 => lookupCap a [(6, 1125), (7, 1676), (8, 2518), (9, 2554), (10, 3238), (11, 3238), (12, 3238), (13, 3640), (14, 3640), (15, 4200), (16, 4200)]
  | 6 => lookupCap a [(7, 10706), (8, 17626), (9, 29413), (10, 41315), (11, 41834), (12, 41834), (13, 42086), (14, 47316), (15, 54595), (16, 62995)]
  | 7 => lookupCap a [(8, 123379), (9, 264711), (10, 371839), (11, 487155), (12, 654733), (13, 654733), (14, 654733), (15, 709734), (16, 944912)]
  | 8 => lookupCap a [(9, 1893700), (10, 3346545), (11, 4693851), (12, 15944050), (13, 15944050), (14, 15944050), (15, 15944050), (16, 15944050)]
  | 9 => lookupCap a [(10, 30118897), (11, 45457338), (12, 175384541), (13, 207272639), (14, 218618810), (15, 352288711), (16, 352288711)]
  | _ => 0

/-- Kernel-verified Theorem 3C Spectral-Cone Gram-determinant caps (`n = 17`, `k = 18`, `r = 4..11`, `a = r+1..17`),
computed at `rieszDelta 17 >= 7581/1000`. -/
def scCapCone17 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 166), (7, 214), (8, 214), (9, 214), (10, 214), (11, 214), (12, 214), (13, 214), (14, 214), (15, 214), (16, 214), (17, 214)]
  | 5 => lookupCap a [(6, 1125), (7, 1495), (8, 1799), (9, 2518), (10, 2518), (11, 2552), (12, 2552), (13, 2777), (14, 2777), (15, 3204), (16, 3204), (17, 3631)]
  | 6 => lookupCap a [(7, 10706), (8, 13719), (9, 29314), (10, 34190), (11, 34190), (12, 34190), (13, 34190), (14, 39197), (15, 41643), (16, 48050), (17, 54456)]
  | 7 => lookupCap a [(8, 104914), (9, 263818), (10, 371829), (11, 454458), (12, 503474), (13, 503474), (14, 509553), (15, 587945), (16, 720741), (17, 816840)]
  | 8 => lookupCap a [(9, 1852972), (10, 3346461), (11, 4141522), (12, 15944050), (13, 15944050), (14, 15944050), (15, 15944050), (16, 15944050), (17, 15944050)]
  | 9 => lookupCap a [(10, 30118145), (11, 42641985), (12, 175384541), (13, 207272639), (14, 209677651), (15, 239160737), (16, 239160737), (17, 271048835)]
  | 10 => lookupCap a [(11, 405928360), (12, 1929229941), (13, 2279999022), (14, 2725809459), (15, 9891420534), (16, 9891420534), (17, 9891420534)]
  | 11 => lookupCap a [(12, 21221529351), (13, 25079989233), (14, 35435522955), (15, 148371308004), (16, 148371308004), (17, 205094381560)]
  | _ => 0

/-- Kernel-verified Theorem 3C Spectral-Cone Gram-determinant caps (`n = 18`, `k = 19`, `r = 4..11`, `a = r+1..18`),
computed at `rieszDelta 18 >= 8956/1000`. -/
def scCapCone18 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 166), (7, 203), (8, 203), (9, 203), (10, 203), (11, 203), (12, 203), (13, 203), (14, 203), (15, 203), (16, 203), (17, 203), (18, 203)]
  | 5 => lookupCap a [(6, 829), (7, 1495), (8, 1799), (9, 2518), (10, 2518), (11, 2518), (12, 2518), (13, 2628), (14, 2628), (15, 3032), (16, 3032), (17, 3436), (18, 3436)]
  | 6 => lookupCap a [(7, 8633), (8, 12963), (9, 25408), (10, 29314), (11, 29314), (12, 29314), (13, 32734), (14, 34158), (15, 39413), (16, 45477), (17, 51540), (18, 58412)]
  | 7 => lookupCap a [(8, 90741), (9, 228667), (10, 307707), (11, 376087), (12, 401187), (13, 401187), (14, 444052), (15, 512368), (16, 682146), (17, 773099), (18, 993003)]
  | 8 => lookupCap a [(9, 1852972), (10, 2769363), (11, 4090221), (12, 11093560), (13, 15944050), (14, 15944050), (15, 15944050), (16, 15944050), (17, 15944050), (18, 16881042)]
  | 9 => lookupCap a [(10, 24924259), (11, 36811986), (12, 126522918), (13, 207272639), (14, 207272639), (15, 239160737), (16, 239160737), (17, 271048835), (18, 286977705)]
  | 10 => lookupCap a [(11, 335463223), (12, 1391752098), (13, 2279999022), (14, 2694544298), (15, 9891420534), (16, 9891420534), (17, 9891420534), (18, 9891420534)]
  | 11 => lookupCap a [(12, 15309273074), (13, 25079989233), (14, 35029075871), (15, 148371308004), (16, 148371308004), (17, 168154149071), (18, 168154149071)]
  | _ => 0

/-- Kernel-verified Theorem 3C Spectral-Cone Gram-determinant caps (`n = 19`, `k = 20`, `r = 4..11`, `a = r+1..19`),
computed at `rieszDelta 19 >= 10431/1000`. -/
def scCapCone19 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 166), (7, 166), (8, 166), (9, 166), (10, 166), (11, 166), (12, 166), (13, 166), (14, 166), (15, 166), (16, 166), (17, 0), (18, 0), (19, 0)]
  | 5 => lookupCap a [(6, 829), (7, 1415), (8, 1676), (9, 2145), (10, 2145), (11, 2145), (12, 2145), (13, 2154), (14, 2154), (15, 2485), (16, 2485), (17, 2817), (18, 2817), (19, 3148)]
  | 6 => lookupCap a [(7, 8593), (8, 11726), (9, 22662), (10, 27278), (11, 27698), (12, 27698), (13, 27880), (14, 27998), (15, 36855), (16, 37275), (17, 42245), (18, 47878), (19, 53510)]
  | 7 => lookupCap a [(8, 82079), (9, 194206), (10, 298371), (11, 371829), (12, 376502), (13, 376502), (14, 425532), (15, 490998), (16, 637875), (17, 722925), (18, 813912), (19, 909667)]
  | 8 => lookupCap a [(9, 1586924), (10, 2685397), (11, 4090119), (12, 8618914), (13, 11093560), (14, 11093560), (15, 11093560), (16, 11093560), (17, 11093560), (18, 15785469), (19, 15785469)]
  | 9 => lookupCap a [(10, 24168572), (11, 36811986), (12, 101249043), (13, 175384541), (14, 207272639), (15, 207272639), (16, 207272639), (17, 207272639), (18, 268352973), (19, 299923911)]
  | 10 => lookupCap a [(11, 331307867), (12, 1329709922), (13, 2279999022), (14, 2694544298), (15, 8256205487), (16, 8256205487), (17, 8256205487), (18, 8256205487), (19, 8256205487)]
  | 11 => lookupCap a [(12, 14626809133), (13, 25079989233), (14, 35029075871), (15, 143849819204), (16, 148371308004), (17, 168154149071), (18, 168154149071), (19, 181215645871)]
  | _ => 0

/-- Kernel-verified Theorem 3C Spectral-Cone Gram-determinant caps (`n = 20`, `k = 21`, `r = 4..11`, `a = r+1..20`),
computed at `rieszDelta 20 >= 12008/1000`. -/
def scCapCone20 (r a : ℕ) : ℕ :=
  match r with
  | 4 => lookupCap a [(5, 135), (6, 135), (7, 166), (8, 166), (9, 166), (10, 166), (11, 166), (12, 166), (13, 166), (14, 166), (15, 166), (16, 166), (17, 0), (18, 0), (19, 0), (20, 0)]
  | 5 => lookupCap a [(6, 829), (7, 1218), (8, 1495), (9, 1799), (10, 1799), (11, 1823), (12, 1823), (13, 2154), (14, 2154), (15, 2485), (16, 2485), (17, 2817), (18, 2817), (19, 3148), (20, 3148)]
  | 6 => lookupCap a [(7, 8523), (8, 10465), (9, 19302), (10, 24651), (11, 24651), (12, 24651), (13, 24651), (14, 27998), (15, 32305), (16, 37275), (17, 42245), (18, 47878), (19, 53510), (20, 59806)]
  | 7 => lookupCap a [(8, 82079), (9, 172659), (10, 298371), (11, 371829), (12, 376502), (13, 376502), (14, 376502), (15, 419961), (16, 559120), (17, 633669), (18, 813912), (19, 909667), (20, 1136296)]
  | 8 => lookupCap a [(9, 1441201), (10, 2685333), (11, 4090119), (12, 7504725), (13, 8618914), (14, 8618914), (15, 8618914), (16, 8618914), (17, 9505025), (18, 13836500), (19, 15464323), (20, 21589618)]
  | 9 => lookupCap a [(10, 24167989), (11, 36811065), (12, 87068621), (13, 145876414), (14, 175384541), (15, 175384541), (16, 175384541), (17, 175384541), (18, 235220488), (19, 262893486), (20, 410202727)]
  | 10 => lookupCap a [(11, 331299585), (12, 1003020502), (13, 1896393379), (14, 2279999022), (15, 5909428270), (16, 5909428270), (17, 5909428270), (18, 5909428270), (19, 5909428270), (20, 7793851812)]
  | 11 => lookupCap a [(12, 12089447976), (13, 21777604680), (14, 29639987275), (15, 109915364292), (16, 128588466937), (17, 128588466937), (18, 128588466937), (19, 128588466937), (20, 148083184410)]
  | _ => 0


/-! ### Kernel Verification of All 69 Row Ranges (`scCapCone{12..20}`, 607 Entries, `k = 13..21`) -/

-- n = 12 (k = 13, r = 3..9, rieszDelta 12 >= 2230/1000)
theorem scCapCone12_r3_ok : checkCapRowRangeConeUltra 12 3 2230 1000 scCapCone12 = true := by decide +kernel
theorem scCapCone12_r4_ok : checkCapRowRangeConeUltra 12 4 2230 1000 scCapCone12 = true := by decide +kernel
theorem scCapCone12_r5_ok : checkCapRowRangeConeUltra 12 5 2230 1000 scCapCone12 = true := by decide +kernel
theorem scCapCone12_r6_ok : checkCapRowRangeConeUltra 12 6 2230 1000 scCapCone12 = true := by decide +kernel
theorem scCapCone12_r7_ok : checkCapRowRangeConeUltra 12 7 2230 1000 scCapCone12 = true := by decide +kernel
theorem scCapCone12_r8_ok : checkCapRowRangeConeUltra 12 8 2230 1000 scCapCone12 = true := by decide +kernel
theorem scCapCone12_r9_ok : checkCapRowRangeConeUltra 12 9 2230 1000 scCapCone12 = true := by decide +kernel

theorem checkProfileSCCone_scCapCone12 {r a : ℕ} (hrlo : 3 ≤ r) (hrhi : r ≤ 9) (hra : r + 1 ≤ a) (han : a ≤ 12) :
    checkProfileSCCone r a (scCapCone12 r a) 2230 1000 = true := by
  have hcases : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone12_r3_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone12_r4_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone12_r5_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone12_r6_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone12_r7_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone12_r8_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone12_r9_ok hra han

/-- Unconditional Theorem 3C Spectral-Cone Gram-determinant bound at `n = 12` (`k = 13`, `r ∈ 3..9`, `a ∈ r+1..12`). -/
theorem rankR_det_le_scCapCone12 {a r : ℕ} (hrlo : 3 ≤ r) (hrhi : r ≤ 9) (hra : r + 1 ≤ a) (han : a ≤ 12)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 12 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 12 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 12 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (scCapCone12 r a : ℝ) :=
  rankR_profile_det_le_of_checkCone (by omega) hra (by omega) (by omega)
    (checkProfileSCCone_scCapCone12 hrlo hrhi hra han)
    (by have h := rieszDelta_twelve_ge; push_cast at h; exact h)
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

-- n = 13 (k = 14, r = 3..9, rieszDelta 13 >= 3097/1000)
theorem scCapCone13_r3_ok : checkCapRowRangeConeUltra 13 3 3097 1000 scCapCone13 = true := by decide +kernel
theorem scCapCone13_r4_ok : checkCapRowRangeConeUltra 13 4 3097 1000 scCapCone13 = true := by decide +kernel
theorem scCapCone13_r5_ok : checkCapRowRangeConeUltra 13 5 3097 1000 scCapCone13 = true := by decide +kernel
theorem scCapCone13_r6_ok : checkCapRowRangeConeUltra 13 6 3097 1000 scCapCone13 = true := by decide +kernel
theorem scCapCone13_r7_ok : checkCapRowRangeConeUltra 13 7 3097 1000 scCapCone13 = true := by decide +kernel
theorem scCapCone13_r8_ok : checkCapRowRangeConeUltra 13 8 3097 1000 scCapCone13 = true := by decide +kernel
theorem scCapCone13_r9_ok : checkCapRowRangeConeUltra 13 9 3097 1000 scCapCone13 = true := by decide +kernel

theorem checkProfileSCCone_scCapCone13 {r a : ℕ} (hrlo : 3 ≤ r) (hrhi : r ≤ 9) (hra : r + 1 ≤ a) (han : a ≤ 13) :
    checkProfileSCCone r a (scCapCone13 r a) 3097 1000 = true := by
  have hcases : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone13_r3_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone13_r4_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone13_r5_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone13_r6_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone13_r7_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone13_r8_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone13_r9_ok hra han

/-- Unconditional Theorem 3C Spectral-Cone Gram-determinant bound at `n = 13` (`k = 14`, `r ∈ 3..9`, `a ∈ r+1..13`). -/
theorem rankR_det_le_scCapCone13 {a r : ℕ} (hrlo : 3 ≤ r) (hrhi : r ≤ 9) (hra : r + 1 ≤ a) (han : a ≤ 13)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 13 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 13 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 13 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (scCapCone13 r a : ℝ) :=
  rankR_profile_det_le_of_checkCone (by omega) hra (by omega) (by omega)
    (checkProfileSCCone_scCapCone13 hrlo hrhi hra han)
    (by have h := rieszDelta_thirteen_ge; push_cast at h; exact h)
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

-- n = 14 (k = 15, r = 3..9, rieszDelta 14 >= 4066/1000)
theorem scCapCone14_r3_ok : checkCapRowRangeConeUltra 14 3 4066 1000 scCapCone14 = true := by decide +kernel
theorem scCapCone14_r4_ok : checkCapRowRangeConeUltra 14 4 4066 1000 scCapCone14 = true := by decide +kernel
theorem scCapCone14_r5_ok : checkCapRowRangeConeUltra 14 5 4066 1000 scCapCone14 = true := by decide +kernel
theorem scCapCone14_r6_ok : checkCapRowRangeConeUltra 14 6 4066 1000 scCapCone14 = true := by decide +kernel
theorem scCapCone14_r7_ok : checkCapRowRangeConeUltra 14 7 4066 1000 scCapCone14 = true := by decide +kernel
theorem scCapCone14_r8_ok : checkCapRowRangeConeUltra 14 8 4066 1000 scCapCone14 = true := by decide +kernel
theorem scCapCone14_r9_ok : checkCapRowRangeConeUltra 14 9 4066 1000 scCapCone14 = true := by decide +kernel

theorem checkProfileSCCone_scCapCone14 {r a : ℕ} (hrlo : 3 ≤ r) (hrhi : r ≤ 9) (hra : r + 1 ≤ a) (han : a ≤ 14) :
    checkProfileSCCone r a (scCapCone14 r a) 4066 1000 = true := by
  have hcases : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone14_r3_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone14_r4_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone14_r5_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone14_r6_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone14_r7_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone14_r8_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone14_r9_ok hra han

/-- Unconditional Theorem 3C Spectral-Cone Gram-determinant bound at `n = 14` (`k = 15`, `r ∈ 3..9`, `a ∈ r+1..14`). -/
theorem rankR_det_le_scCapCone14 {a r : ℕ} (hrlo : 3 ≤ r) (hrhi : r ≤ 9) (hra : r + 1 ≤ a) (han : a ≤ 14)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 14 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 14 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 14 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (scCapCone14 r a : ℝ) :=
  rankR_profile_det_le_of_checkCone (by omega) hra (by omega) (by omega)
    (checkProfileSCCone_scCapCone14 hrlo hrhi hra han)
    (by have h := rieszDelta_fourteen_ge; push_cast at h; exact h)
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

-- n = 15 (k = 16, r = 4..9, rieszDelta 15 >= 5137/1000)
theorem scCapCone15_r4_ok : checkCapRowRangeConeUltra 15 4 5137 1000 scCapCone15 = true := by decide +kernel
theorem scCapCone15_r5_ok : checkCapRowRangeConeUltra 15 5 5137 1000 scCapCone15 = true := by decide +kernel
theorem scCapCone15_r6_ok : checkCapRowRangeConeUltra 15 6 5137 1000 scCapCone15 = true := by decide +kernel
theorem scCapCone15_r7_ok : checkCapRowRangeConeUltra 15 7 5137 1000 scCapCone15 = true := by decide +kernel
theorem scCapCone15_r8_ok : checkCapRowRangeConeUltra 15 8 5137 1000 scCapCone15 = true := by decide +kernel
theorem scCapCone15_r9_ok : checkCapRowRangeConeUltra 15 9 5137 1000 scCapCone15 = true := by decide +kernel

theorem checkProfileSCCone_scCapCone15 {r a : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 9) (hra : r + 1 ≤ a) (han : a ≤ 15) :
    checkProfileSCCone r a (scCapCone15 r a) 5137 1000 = true := by
  have hcases : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone15_r4_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone15_r5_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone15_r6_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone15_r7_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone15_r8_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone15_r9_ok hra han

/-- Unconditional Theorem 3C Spectral-Cone Gram-determinant bound at `n = 15` (`k = 16`, `r ∈ 4..9`, `a ∈ r+1..15`). -/
theorem rankR_det_le_scCapCone15 {a r : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 9) (hra : r + 1 ≤ a) (han : a ≤ 15)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 15 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 15 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 15 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (scCapCone15 r a : ℝ) :=
  rankR_profile_det_le_of_checkCone (by omega) hra (by omega) (by omega)
    (checkProfileSCCone_scCapCone15 hrlo hrhi hra han)
    (by have h := rieszDelta_fifteen_ge; push_cast at h; exact h)
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

-- n = 16 (k = 17, r = 4..9, rieszDelta 16 >= 6308/1000)
theorem scCapCone16_r4_ok : checkCapRowRangeConeUltra 16 4 6308 1000 scCapCone16 = true := by decide +kernel
theorem scCapCone16_r5_ok : checkCapRowRangeConeUltra 16 5 6308 1000 scCapCone16 = true := by decide +kernel
theorem scCapCone16_r6_ok : checkCapRowRangeConeUltra 16 6 6308 1000 scCapCone16 = true := by decide +kernel
theorem scCapCone16_r7_ok : checkCapRowRangeConeUltra 16 7 6308 1000 scCapCone16 = true := by decide +kernel
theorem scCapCone16_r8_ok : checkCapRowRangeConeUltra 16 8 6308 1000 scCapCone16 = true := by decide +kernel
theorem scCapCone16_r9_ok : checkCapRowRangeConeUltra 16 9 6308 1000 scCapCone16 = true := by decide +kernel

theorem checkProfileSCCone_scCapCone16 {r a : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 9) (hra : r + 1 ≤ a) (han : a ≤ 16) :
    checkProfileSCCone r a (scCapCone16 r a) 6308 1000 = true := by
  have hcases : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone16_r4_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone16_r5_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone16_r6_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone16_r7_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone16_r8_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone16_r9_ok hra han

/-- Unconditional Theorem 3C Spectral-Cone Gram-determinant bound at `n = 16` (`k = 17`, `r ∈ 4..9`, `a ∈ r+1..16`). -/
theorem rankR_det_le_scCapCone16 {a r : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 9) (hra : r + 1 ≤ a) (han : a ≤ 16)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 16 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 16 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 16 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (scCapCone16 r a : ℝ) :=
  rankR_profile_det_le_of_checkCone (by omega) hra (by omega) (by omega)
    (checkProfileSCCone_scCapCone16 hrlo hrhi hra han)
    (by have h := rieszDelta_sixteen_ge; push_cast at h; exact h)
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

-- n = 17 (k = 18, r = 4..11, rieszDelta 17 >= 7581/1000)
theorem scCapCone17_r4_ok : checkCapRowRangeConeUltra 17 4 7581 1000 scCapCone17 = true := by decide +kernel
theorem scCapCone17_r5_ok : checkCapRowRangeConeUltra 17 5 7581 1000 scCapCone17 = true := by decide +kernel
theorem scCapCone17_r6_ok : checkCapRowRangeConeUltra 17 6 7581 1000 scCapCone17 = true := by decide +kernel
theorem scCapCone17_r7_ok : checkCapRowRangeConeUltra 17 7 7581 1000 scCapCone17 = true := by decide +kernel
theorem scCapCone17_r8_ok : checkCapRowRangeConeUltra 17 8 7581 1000 scCapCone17 = true := by decide +kernel
theorem scCapCone17_r9_ok : checkCapRowRangeConeUltra 17 9 7581 1000 scCapCone17 = true := by decide +kernel
theorem scCapCone17_r10_ok : checkCapRowRangeConeUltra 17 10 7581 1000 scCapCone17 = true := by decide +kernel
theorem scCapCone17_r11_ok : checkCapRowRangeConeUltra 17 11 7581 1000 scCapCone17 = true := by decide +kernel

theorem checkProfileSCCone_scCapCone17 {r a : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 17) :
    checkProfileSCCone r a (scCapCone17 r a) 7581 1000 = true := by
  have hcases : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone17_r4_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone17_r5_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone17_r6_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone17_r7_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone17_r8_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone17_r9_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone17_r10_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone17_r11_ok hra han

/-- Unconditional Theorem 3C Spectral-Cone Gram-determinant bound at `n = 17` (`k = 18`, `r ∈ 4..11`, `a ∈ r+1..17`). -/
theorem rankR_det_le_scCapCone17 {a r : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 17)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 17 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 17 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 17 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (scCapCone17 r a : ℝ) :=
  rankR_profile_det_le_of_checkCone (by omega) hra (by omega) (by omega)
    (checkProfileSCCone_scCapCone17 hrlo hrhi hra han)
    (by have h := rieszDelta_seventeen_ge; push_cast at h; exact h)
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

-- n = 18 (k = 19, r = 4..11, rieszDelta 18 >= 8956/1000)
theorem scCapCone18_r4_ok : checkCapRowRangeConeUltra 18 4 8956 1000 scCapCone18 = true := by decide +kernel
theorem scCapCone18_r5_ok : checkCapRowRangeConeUltra 18 5 8956 1000 scCapCone18 = true := by decide +kernel
theorem scCapCone18_r6_ok : checkCapRowRangeConeUltra 18 6 8956 1000 scCapCone18 = true := by decide +kernel
theorem scCapCone18_r7_ok : checkCapRowRangeConeUltra 18 7 8956 1000 scCapCone18 = true := by decide +kernel
theorem scCapCone18_r8_ok : checkCapRowRangeConeUltra 18 8 8956 1000 scCapCone18 = true := by decide +kernel
theorem scCapCone18_r9_ok : checkCapRowRangeConeUltra 18 9 8956 1000 scCapCone18 = true := by decide +kernel
theorem scCapCone18_r10_ok : checkCapRowRangeConeUltra 18 10 8956 1000 scCapCone18 = true := by decide +kernel
theorem scCapCone18_r11_ok : checkCapRowRangeConeUltra 18 11 8956 1000 scCapCone18 = true := by decide +kernel

theorem checkProfileSCCone_scCapCone18 {r a : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 18) :
    checkProfileSCCone r a (scCapCone18 r a) 8956 1000 = true := by
  have hcases : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone18_r4_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone18_r5_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone18_r6_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone18_r7_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone18_r8_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone18_r9_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone18_r10_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone18_r11_ok hra han

/-- Unconditional Theorem 3C Spectral-Cone Gram-determinant bound at `n = 18` (`k = 19`, `r ∈ 4..11`, `a ∈ r+1..18`). -/
theorem rankR_det_le_scCapCone18 {a r : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 18)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 18 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 18 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 18 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (scCapCone18 r a : ℝ) :=
  rankR_profile_det_le_of_checkCone (by omega) hra (by omega) (by omega)
    (checkProfileSCCone_scCapCone18 hrlo hrhi hra han)
    (by have h := rieszDelta_eighteen_ge; push_cast at h; exact h)
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

-- n = 19 (k = 20, r = 4..11, rieszDelta 19 >= 10431/1000)
theorem scCapCone19_r4_ok : checkCapRowRangeConeUltra 19 4 10431 1000 scCapCone19 = true := by decide +kernel
theorem scCapCone19_r5_ok : checkCapRowRangeConeUltra 19 5 10431 1000 scCapCone19 = true := by decide +kernel
theorem scCapCone19_r6_ok : checkCapRowRangeConeUltra 19 6 10431 1000 scCapCone19 = true := by decide +kernel
theorem scCapCone19_r7_ok : checkCapRowRangeConeUltra 19 7 10431 1000 scCapCone19 = true := by decide +kernel
theorem scCapCone19_r8_ok : checkCapRowRangeConeUltra 19 8 10431 1000 scCapCone19 = true := by decide +kernel
theorem scCapCone19_r9_ok : checkCapRowRangeConeUltra 19 9 10431 1000 scCapCone19 = true := by decide +kernel
theorem scCapCone19_r10_ok : checkCapRowRangeConeUltra 19 10 10431 1000 scCapCone19 = true := by decide +kernel
theorem scCapCone19_r11_lo_ok : checkCapARangeConeUltra 12 16 11 10431 1000 scCapCone19 = true := by decide +kernel
theorem scCapCone19_r11_hi_ok : checkCapARangeConeUltra 17 19 11 10431 1000 scCapCone19 = true := by decide +kernel

theorem checkProfileSCCone_scCapCone19 {r a : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 19) :
    checkProfileSCCone r a (scCapCone19 r a) 10431 1000 = true := by
  have hcases : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone19_r4_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone19_r5_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone19_r6_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone19_r7_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone19_r8_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone19_r9_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone19_r10_ok hra han
  · by_cases h16 : a ≤ 16
    · exact checkProfileSCCone_of_aRangeUltra scCapCone19_r11_lo_ok (by omega) h16
    · exact checkProfileSCCone_of_aRangeUltra scCapCone19_r11_hi_ok (by omega) han

/-- Unconditional Theorem 3C Spectral-Cone Gram-determinant bound at `n = 19` (`k = 20`, `r ∈ 4..11`, `a ∈ r+1..19`). -/
theorem rankR_det_le_scCapCone19 {a r : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 19)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 19 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 19 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 19 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (scCapCone19 r a : ℝ) :=
  rankR_profile_det_le_of_checkCone (by omega) hra (by omega) (by omega)
    (checkProfileSCCone_scCapCone19 hrlo hrhi hra han)
    (by have h := rieszDelta_nineteen_ge; push_cast at h; exact h)
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

-- n = 20 (k = 21, r = 4..11, rieszDelta 20 >= 12008/1000)
theorem scCapCone20_r4_ok : checkCapRowRangeConeUltra 20 4 12008 1000 scCapCone20 = true := by decide +kernel
theorem scCapCone20_r5_ok : checkCapRowRangeConeUltra 20 5 12008 1000 scCapCone20 = true := by decide +kernel
theorem scCapCone20_r6_ok : checkCapRowRangeConeUltra 20 6 12008 1000 scCapCone20 = true := by decide +kernel
theorem scCapCone20_r7_ok : checkCapRowRangeConeUltra 20 7 12008 1000 scCapCone20 = true := by decide +kernel
theorem scCapCone20_r8_lo_ok : checkCapARangeConeUltra 9 15 8 12008 1000 scCapCone20 = true := by decide +kernel
theorem scCapCone20_r8_hi_ok : checkCapARangeConeUltra 16 20 8 12008 1000 scCapCone20 = true := by decide +kernel
theorem scCapCone20_r9_lo_ok : checkCapARangeConeUltra 10 15 9 12008 1000 scCapCone20 = true := by decide +kernel
theorem scCapCone20_r9_hi_ok : checkCapARangeConeUltra 16 20 9 12008 1000 scCapCone20 = true := by decide +kernel
theorem scCapCone20_r10_lo_ok : checkCapARangeConeUltra 11 16 10 12008 1000 scCapCone20 = true := by decide +kernel
theorem scCapCone20_r10_hi_ok : checkCapARangeConeUltra 17 20 10 12008 1000 scCapCone20 = true := by decide +kernel
theorem scCapCone20_r11_lo_ok : checkCapARangeConeUltra 12 16 11 12008 1000 scCapCone20 = true := by decide +kernel
theorem scCapCone20_r11_mid_ok : checkCapARangeConeUltra 17 18 11 12008 1000 scCapCone20 = true := by decide +kernel
theorem scCapCone20_r11_hi_ok : checkCapARangeConeUltra 19 20 11 12008 1000 scCapCone20 = true := by decide +kernel

theorem checkProfileSCCone_scCapCone20 {r a : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 20) :
    checkProfileSCCone r a (scCapCone20 r a) 12008 1000 = true := by
  have hcases : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone20_r4_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone20_r5_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone20_r6_ok hra han
  · exact checkProfileSCCone_of_rowRangeUltra scCapCone20_r7_ok hra han
  · by_cases h15 : a ≤ 15
    · exact checkProfileSCCone_of_aRangeUltra scCapCone20_r8_lo_ok (by omega) h15
    · exact checkProfileSCCone_of_aRangeUltra scCapCone20_r8_hi_ok (by omega) han
  · by_cases h15 : a ≤ 15
    · exact checkProfileSCCone_of_aRangeUltra scCapCone20_r9_lo_ok (by omega) h15
    · exact checkProfileSCCone_of_aRangeUltra scCapCone20_r9_hi_ok (by omega) han
  · by_cases h16 : a ≤ 16
    · exact checkProfileSCCone_of_aRangeUltra scCapCone20_r10_lo_ok (by omega) h16
    · exact checkProfileSCCone_of_aRangeUltra scCapCone20_r10_hi_ok (by omega) han
  · by_cases h16 : a ≤ 16
    · exact checkProfileSCCone_of_aRangeUltra scCapCone20_r11_lo_ok (by omega) h16
    · by_cases h18 : a ≤ 18
      · exact checkProfileSCCone_of_aRangeUltra scCapCone20_r11_mid_ok (by omega) h18
      · exact checkProfileSCCone_of_aRangeUltra scCapCone20_r11_hi_ok (by omega) han

/-- Unconditional Theorem 3C Spectral-Cone Gram-determinant bound at `n = 20` (`k = 21`, `r ∈ 4..11`, `a ∈ r+1..20`). -/
theorem rankR_det_le_scCapCone20 {a r : ℕ} (hrlo : 4 ≤ r) (hrhi : r ≤ 11) (hra : r + 1 ≤ a) (han : a ≤ 20)
    {v : Fin a → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hriesz : rieszDelta 20 <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta 20 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta 20 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))
    {h : Fin r → Fin a → ℤ}
    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :
    ∃ (b : Fin r → Fin a → ℤ),
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧
      (gramMat (fun k => vecR (b k))).det ≤ (scCapCone20 r a : ℝ) :=
  rankR_profile_det_le_of_checkCone (by omega) hra (by omega) (by omega)
    (checkProfileSCCone_scCapCone20 hrlo hrhi hra han)
    (by have h := rieszDelta_twenty_ge; push_cast at h; exact h)
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full

/-- Universal dominance of `scCapCone{17..20}` over baseline `scCap{17..20}` across every `(r, a)` cell. -/
theorem scCapCone_dominates_scCap :
    (((List.range 8).map (· + 4)).all fun r =>
      ((List.range 18).drop (r + 1)).all fun a => decide (scCapCone17 r a ≤ scCap17 r a)) &&
    (((List.range 8).map (· + 4)).all fun r =>
      ((List.range 19).drop (r + 1)).all fun a => decide (scCapCone18 r a ≤ scCap18 r a)) &&
    (((List.range 8).map (· + 4)).all fun r =>
      ((List.range 20).drop (r + 1)).all fun a => decide (scCapCone19 r a ≤ scCap19 r a)) &&
    (((List.range 8).map (· + 4)).all fun r =>
      ((List.range 21).drop (r + 1)).all fun a => decide (scCapCone20 r a ≤ scCap20 r a)) = true := by
  decide +kernel

/-- Certified verification of all Campaign A Audit §3.3 headline cap targets across `n = 17..20`. -/
theorem scCapCone_audit_targets :
    scCapCone17 6 11 ≤ 34190 ∧ scCapCone18 6 11 ≤ 29413 ∧ scCapCone19 6 11 ≤ 27698 ∧ scCapCone20 6 11 ≤ 24798 ∧
    scCapCone17 7 10 ≤ 371829 ∧ scCapCone18 7 10 ≤ 307707 ∧ scCapCone19 7 10 ≤ 298371 ∧ scCapCone20 7 10 ≤ 298371 ∧
    scCapCone17 7 11 ≤ 454458 ∧ scCapCone18 7 11 ≤ 376087 ∧ scCapCone19 7 11 ≤ 371829 ∧ scCapCone20 7 11 ≤ 371829 ∧
    scCapCone19 8 10 ≤ 2686337 ∧ scCapCone20 8 10 ≤ 2686337 := by
  decide +kernel

end VerifiedConeCaps

end LonelyRunner.RelationCapsSpecCone
